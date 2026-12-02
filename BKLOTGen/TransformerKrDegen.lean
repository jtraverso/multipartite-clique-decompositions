/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.TransformerKrValid

/-!
# Back-degeneracy and size of the concrete `K_r`-transformer

For a valid input, every vertex of the concrete transformer `T = I.toKT.T` has at most
`2 t = 2 (r - 1)` smaller neighbours (`natDegen_T`):

* a vertex `z ∈ Z e` has its smaller neighbours in `e ∪ φ(e) ∪ Z e` (its neighbours in the cliques
  of `F₁ x` are vertices of `S x`, which come after all the `Z e`), at most `t + 2` of them;
* a vertex `v ∈ S x` has its neighbours among `x`, `φ x`, the other vertices of the clique of
  `F₁ x` through `v` and those of its row.

All vertices of `T` lie below `top = zbase + (b + (t + 1) m)²` (`T_lt_top`). Together with the
results of `TransformerKrValid.lean` this is Claim 2 of Lemma 6.1 in the form used for the
greedy embedding (`concrete_transformer_embeddable`).
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen

namespace KInput

variable {t : ℕ} (I : KInput t)

/-- A bound for all vertices of the concrete transformer. -/
def top : ℕ := I.zbase + (I.b + (t + 1) * I.m) ^ 2

variable {I}

lemma zbase_le_top : I.zbase ≤ I.top := by
  unfold top; omega

lemma sc_lt_top {x i : ℕ} (hx : x < I.b) (hi : i < I.m) (j : Fin (t + 1)) :
    I.sc x j i < I.top := by
  have h1 : (t + 1) * (i + 1) ≤ (t + 1) * I.m := Nat.mul_le_mul_left _ hi
  have h2 : (t + 1) * (i + 1) = (t + 1) * i + (t + 1) := by ring
  have h3 := j.2
  have hmax : max x ((t + 1) * i + j) + 1 ≤ I.b + (t + 1) * I.m := by
    rcases le_total x ((t + 1) * i + j) with h | h
    · rw [max_eq_right h]; omega
    · rw [max_eq_left h]; omega
  have := (Nat.pair_lt_max_add_one_sq x ((t + 1) * i + j)).trans_le
    (Nat.pow_le_pow_left hmax 2)
  unfold sc top
  omega

variable (hv : I.Valid)
include hv

lemma lt_top_of_S {x v : ℕ} (hx : x ∈ supp I.H) (h : v ∈ I.S x) : v < I.top := by
  obtain ⟨i, hi, j, -, rfl⟩ := I.mem_S.1 h
  exact sc_lt_top (lt_b_of_X hv hx).1 hi j

lemma lt_top_of_lt_b {v : ℕ} (h : v < I.b) : v < I.top :=
  h.trans_le (I.b_le_zbase.trans zbase_le_top)

lemma lt_top_of_F₁ {x : ℕ} (hx : x ∈ supp I.H) {C : Finset ℕ} (hC : C ∈ I.F₁ x) {v : ℕ}
    (hvC : v ∈ C) : v < I.top := by
  rcases mem_union.1 ((F₁_good hv hx).sub C hC hvC) with h | h
  · exact lt_top_of_S hv hx h
  · exact (Zx_lt hv h).trans_le zbase_le_top

/-- All vertices of the concrete transformer lie below `top`. -/
theorem T_lt_top {f : Sym2 ℕ} (hf : f ∈ I.toKT.T) {v : ℕ} (hvf : v ∈ f) : v < I.top := by
  rcases T_cases hf with ⟨e, he, u, hu, w, hw, -, rfl⟩ | ⟨x, hx, C, hC, u, hu, w, hw, -, rfl⟩ |
    ⟨x, hx, C, hC, u, hu, w, hw, -, rfl⟩
  · have hZ : ∀ a ∈ e.toFinset ∪ I.Z e, a < I.top := by
      intro a ha
      rcases mem_union.1 ha with ha | ha
      · exact lt_top_of_lt_b hv (hv.lt_b e he a (Sym2.mem_toFinset.1 ha))
      · exact (lt_zbase_of_Z hv he ha).trans_le zbase_le_top
    rcases Sym2.mem_iff.1 hvf with rfl | rfl
    · exact hZ _ hu
    · exact hZ _ (mem_union_right _ hw)
  · have hC' : ∀ a ∈ insert (I.φ x) C, a < I.top := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact lt_top_of_lt_b hv (lt_b_of_X hv hx).2.1
      · exact lt_top_of_F₁ hv hx hC ha
    rcases Sym2.mem_iff.1 hvf with rfl | rfl
    · exact hC' _ hu
    · exact hC' _ (mem_insert_of_mem hw)
  · obtain ⟨i, hi, rfl⟩ := mem_F₂ hC
    have hC' : ∀ a ∈ insert x (I.row x i), a < I.top := by
      intro a ha
      rcases mem_insert.1 ha with rfl | ha
      · exact lt_top_of_lt_b hv (lt_b_of_X hv hx).1
      · exact lt_top_of_S hv hx (row_sub_S hi ha)
    rcases Sym2.mem_iff.1 hvf with rfl | rfl
    · exact hC' _ hu
    · exact hC' _ (mem_insert_of_mem hw)

/-- **Back-degeneracy `2 (r - 1)`** of the concrete transformer. -/
theorem natDegen_T : NatDegen (2 * t) I.toKT.T := by
  classical
  intro v
  have ht := hv.two_le
  have hback : ∀ u ∈ backNbrs I.toKT.T v, u < v ∧ s(u, v) ∈ I.toKT.T :=
    fun u hu => mem_backNbrs.1 hu
  by_cases hA : ∃ e ∈ I.H, v ∈ I.Z e
  · obtain ⟨e, he, hve⟩ := hA
    have hsub : backNbrs I.toKT.T v ⊆
        e.toFinset ∪ (e.map I.φ).toFinset ∪ (I.Z e).erase v := by
      intro u hu
      obtain ⟨huv, h⟩ := hback u hu
      have hne : u ≠ v := huv.ne
      rcases back_cases hv huv h with ⟨e', he', hv', hu'⟩ | ⟨x, hx, C, hC, hvC, hu'⟩ |
        ⟨x, hx, C, hC, hvC, -⟩
      · obtain rfl := Z_disj hve hv'
        rcases hu' with hu' | hu'
        · exact mem_union_left _ (mem_union_left _ (Sym2.mem_toFinset.2 hu'))
        · exact mem_union_right _ (mem_erase.2 ⟨hne, hu'⟩)
      · have hg := F₁_good hv hx
        have hvZx : v ∈ I.Zx x := by
          rcases mem_union.1 (hg.sub C hC hvC) with h' | h'
          · exact absurd (lt_zbase_of_Z hv he hve) (not_lt.2 (zbase_le_of_S h'))
          · exact h'
        obtain ⟨e', he', hxe', j, hj, hj'⟩ := I.mem_Zx.1 hvZx
        obtain rfl := Z_disj hve (I.mem_Z.2 ⟨j, hj, hj'⟩)
        rcases hu' with rfl | huC
        · exact mem_union_left _ (mem_union_right _
            (Sym2.mem_toFinset.2 (Sym2.mem_map.2 ⟨x, hxe', rfl⟩)))
        · exfalso
          rcases mem_union.1 (hg.sub C hC huC) with h' | h'
          · exact absurd ((lt_zbase_of_Z hv he hve).trans_le (zbase_le_of_S h'))
              (not_lt.2 huv.le)
          · exact hne (hg.zindep C hC u huC v hvC h' hvZx)
      · exact absurd (lt_zbase_of_Z hv he hve) (not_lt.2 (zbase_le_of_F₂ hC hvC))
    refine (card_le_card hsub).trans ?_
    have h1 := card_toFinset_le_two e
    have h2 := card_toFinset_le_two (e.map I.φ)
    have h3 : #((I.Z e).erase v) = t + 1 - 2 - 1 := by
      rw [card_erase_of_mem hve, card_Z hv he]
    have h4 := card_union_le (e.toFinset ∪ (e.map I.φ).toFinset) ((I.Z e).erase v)
    have h5 := card_union_le e.toFinset (e.map I.φ).toFinset
    omega
  · by_cases hB : ∃ x ∈ supp I.H, v ∈ I.S x
    · obtain ⟨x, hx, hvS⟩ := hB
      have hg := F₁_good hv hx
      obtain ⟨C₁, hC₁, hvC₁⟩ := hg.cov v (mem_union_left _ hvS)
      have hvrow : v ∈ I.row x (I.sidx v) := by
        obtain ⟨i, -, j, hj, rfl⟩ := I.mem_S.1 hvS
        rw [I.sidx_sc]
        exact I.mem_row.2 ⟨j, hj, rfl⟩
      have hsub : backNbrs I.toKT.T v ⊆
          {x, I.φ x} ∪ C₁.erase v ∪ (I.row x (I.sidx v)).erase v := by
        intro u hu
        obtain ⟨huv, h⟩ := hback u hu
        have hne : u ≠ v := huv.ne
        rcases back_cases hv huv h with ⟨e', he', hv', -⟩ | ⟨x', hx', C, hC, hvC, hu'⟩ |
          ⟨x', hx', C, hC, hvC, hu'⟩
        · exact absurd (lt_zbase_of_Z hv he' hv') (not_lt.2 (zbase_le_of_S hvS))
        · have hvS' : v ∈ I.S x' := by
            rcases mem_union.1 ((F₁_good hv hx').sub C hC hvC) with h' | h'
            · exact h'
            · exact absurd (Zx_lt hv h') (not_lt.2 (zbase_le_of_S hvS))
          obtain rfl := S_disj hvS' hvS
          have hCC : C = C₁ := by
            by_contra hne'
            exact Finset.disjoint_left.1 (hg.disj C hC C₁ hC₁ hne') hvC hvC₁
          subst hCC
          rcases hu' with rfl | huC
          · exact mem_union_left _ (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _)))
          · exact mem_union_left _ (mem_union_right _ (mem_erase.2 ⟨hne, huC⟩))
        · obtain ⟨i, hi, rfl⟩ := mem_F₂ hC
          obtain rfl := S_disj (row_sub_S hi hvC) hvS
          have hi' : I.sidx v = i := by
            obtain ⟨j, -, rfl⟩ := I.mem_row.1 hvC
            exact I.sidx_sc _ j i
          rw [hi']
          rcases hu' with rfl | huC
          · exact mem_union_left _ (mem_union_left _ (mem_insert_self _ _))
          · exact mem_union_right _ (mem_erase.2 ⟨hne, huC⟩)
      refine (card_le_card hsub).trans ?_
      have h1 : #({x, I.φ x} : Finset ℕ) ≤ 2 :=
        (card_insert_le _ _).trans (by rw [card_singleton])
      have h2 : #(C₁.erase v) = t - 1 := by rw [card_erase_of_mem hvC₁, hg.card C₁ hC₁]
      have h3 : #((I.row x (I.sidx v)).erase v) = t - 1 := by
        rw [card_erase_of_mem hvrow, card_row]
      have h4 := card_union_le ({x, I.φ x} ∪ C₁.erase v) ((I.row x (I.sidx v)).erase v)
      have h5 := card_union_le ({x, I.φ x} : Finset ℕ) (C₁.erase v)
      omega
    · have hsub : backNbrs I.toKT.T v ⊆ ∅ := by
        intro u hu
        exfalso
        obtain ⟨huv, h⟩ := hback u hu
        rcases back_cases hv huv h with ⟨e', he', hv', -⟩ | ⟨x', hx', C, hC, hvC, -⟩ |
          ⟨x', hx', C, hC, hvC, -⟩
        · exact hA ⟨e', he', hv'⟩
        · rcases mem_union.1 ((F₁_good hv hx').sub C hC hvC) with h' | h'
          · exact hB ⟨x', hx', h'⟩
          · obtain ⟨e', he', -, j, hj, hj'⟩ := I.mem_Zx.1 h'
            exact hA ⟨e', he', I.mem_Z.2 ⟨j, hj, hj'⟩⟩
        · obtain ⟨i, hi, rfl⟩ := mem_F₂ hC
          exact hB ⟨x', hx', row_sub_S hi hvC⟩
      exact (card_le_card hsub).trans (by rw [card_empty]; exact Nat.zero_le _)

/-- **Claim 2 of Lemma 6.1 for `K_r`, abstract form.** The concrete transformer is
`r`-partite (with the classes `cls`, extending `c`), every edge has an end `≥ b`, its
back-degeneracy is at most `2 (r - 1)`, and its vertices lie below `top`. -/
theorem concrete_transformer_embeddable :
    (∀ u v, s(u, v) ∈ I.toKT.T → I.cls u ≠ I.cls v) ∧ Touches I.b I.toKT.T ∧
      NatDegen (2 * t) I.toKT.T ∧ ∀ v ∈ supp I.toKT.T, v < I.top :=
  ⟨fun _ _ h => cross_T hv h, touches_T hv, natDegen_T hv, fun v hvT => by
    obtain ⟨f, hf, hvf⟩ := mem_supp.1 hvT
    exact T_lt_top hv hf hvf⟩

end KInput

end BKLOTGen
