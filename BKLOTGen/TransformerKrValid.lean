/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.TransformerKrData

/-!
# The concrete `K_r`-transformer is a transformer of bounded back-degeneracy

For a valid input `I` (`KInput.Valid`), the concrete data `I.toKT` satisfy the structural
conditions `KTData.SValid (t + 1)` (`KInput.sValid`), so `T = I.toKT.T` is an `(H, φ(H))`-transformer
for `K_{t+1}` (`KInput.concrete_transformer`). Moreover, for the greedy embedding into the host
graph (Claim 2 of Lemma 6.1, done for all the transformers of an absorber at once):

* every edge of `T` joins two different classes (`cross_T`), the classes of the roots being `c`;
* every edge of `T` has an end `≥ b` (`touches_T`), and all vertices of `T` are below `top`;
* every vertex has at most `2 t = 2 (r - 1)` smaller neighbours in `T` (`natDegen_T`): the smaller
  neighbours of `z ∈ Z e` lie in `e ∪ φ(e) ∪ Z e`, those of `v ∈ S x` among `x`, `φ x` and the
  other vertices of the cliques of `F₁ x` and `F₂ x` through `v`.

The degeneracy does not depend on `|H|`; this is what makes the threshold `1 - c_r` of the plan
independent of the size of the graphs to be absorbed.
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen

namespace KInput

variable {t : ℕ} {I : KInput t}

lemma card_toFinset_le_two (e : Sym2 ℕ) : #e.toFinset ≤ 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    refine (card_le_card (s := s(x, y).toFinset) (t := {x, y}) fun v hv => ?_).trans
      (card_insert_le _ _)
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> simp

lemma ecls_mk (x y : ℕ) : I.ecls s(x, y) = {I.c x, I.c y} := by
  ext j
  unfold ecls
  simp only [mem_image, Sym2.mem_toFinset, Sym2.mem_iff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨a, rfl | rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨x, Or.inl rfl, rfl⟩
    · exact ⟨y, Or.inr rfl, rfl⟩

variable (hv : I.Valid)
include hv

lemma card_Z {e : Sym2 ℕ} (he : e ∈ I.H) : #(I.Z e) = t + 1 - 2 := by
  unfold Z
  rw [card_image_of_injective _ (fun j j' h => (I.zc_inj h).2)]
  have hf : (univ.filter fun j => j ∉ I.ecls e) = univ \ I.ecls e := by
    ext j
    simp
  rw [hf, card_univ_diff, Fintype.card_fin]
  induction e using Sym2.ind with
  | _ x y => rw [ecls_mk, card_pair (hv.cross x y he)]

omit hv in
lemma card_row (x i : ℕ) : #(I.row x i) = t := by
  unfold row
  rw [card_image_of_injective _ (fun j j' h => (I.sc_inj h).2.1), card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin, Nat.add_sub_cancel]

lemma lt_b_of_X {x : ℕ} (hx : x ∈ supp I.H) : x < I.b ∧ I.φ x < I.b ∧ I.c (I.φ x) = I.c x := by
  obtain ⟨e, he, hxe⟩ := mem_supp.1 hx
  exact ⟨hv.lt_b e he x hxe, hv.φlt_b e he x hxe, hv.φc e he x hxe⟩

omit hv in
lemma b_le_of_Z {e : Sym2 ℕ} {z : ℕ} (hz : z ∈ I.Z e) : I.b ≤ z := by
  obtain ⟨j, -, rfl⟩ := I.mem_Z.1 hz
  exact I.b_le_zc e j

lemma lt_zbase_of_Z {e : Sym2 ℕ} (he : e ∈ I.H) {z : ℕ} (hz : z ∈ I.Z e) : z < I.zbase := by
  obtain ⟨j, -, rfl⟩ := I.mem_Z.1 hz
  exact I.zc_lt_zbase (hv.lt_b e he) j

omit hv in
lemma Z_sub_Zx {e : Sym2 ℕ} (he : e ∈ I.H) {x : ℕ} (hxe : x ∈ e) : I.Z e ⊆ I.Zx x := fun z hz =>
  I.mem_Zx.2 ⟨e, he, hxe, I.mem_Z.1 hz⟩

omit hv in
lemma Z_disj {e e' : Sym2 ℕ} {z : ℕ} (hz : z ∈ I.Z e) (hz' : z ∈ I.Z e') : e = e' := by
  obtain ⟨j, -, rfl⟩ := I.mem_Z.1 hz
  obtain ⟨j', -, h⟩ := I.mem_Z.1 hz'
  exact (I.zc_inj h).1.symm

omit hv in
lemma S_disj {x x' v : ℕ} (h : v ∈ I.S x) (h' : v ∈ I.S x') : x = x' := by
  obtain ⟨i, -, j, -, rfl⟩ := I.mem_S.1 h
  obtain ⟨i', -, j', -, h⟩ := I.mem_S.1 h'
  exact (I.sc_inj h).1.symm

lemma b_le_of_F₁ {x : ℕ} (hx : x ∈ supp I.H) {C : Finset ℕ} (hC : C ∈ I.F₁ x) {v : ℕ}
    (hvC : v ∈ C) : I.b ≤ v := by
  rcases mem_union.1 ((F₁_good hv hx).sub C hC hvC) with h | h
  · exact I.b_le_zbase.trans (zbase_le_of_S h)
  · obtain ⟨e, -, -, j, -, rfl⟩ := I.mem_Zx.1 h
    exact I.b_le_zc e j

omit hv in
lemma mem_F₂ {x : ℕ} {C : Finset ℕ} (hC : C ∈ I.F₂ x) : ∃ i < I.m, C = I.row x i := by
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hC
  exact ⟨i, mem_range.1 hi, rfl⟩

omit hv in
lemma row_sub_S {x i : ℕ} (hi : i < I.m) : I.row x i ⊆ I.S x :=
  subset_biUnion_of_mem (I.row x) (mem_range.2 hi)

omit hv in
lemma zbase_le_of_F₂ {x : ℕ} {C : Finset ℕ} (hC : C ∈ I.F₂ x) {v : ℕ} (hvC : v ∈ C) :
    I.zbase ≤ v := by
  obtain ⟨i, hi, rfl⟩ := mem_F₂ hC
  exact zbase_le_of_S (row_sub_S hi hvC)

lemma fresh_of_ge {w : ℕ} (hw : I.b ≤ w) : I.toKT.Fresh w := fun e he =>
  ⟨fun h => absurd (hv.lt_b e he w h) (not_lt.2 hw), fun h => by
    obtain ⟨a, ha, rfl⟩ := Sym2.mem_map.1 h
    exact absurd (hv.φlt_b e he a ha) (not_lt.2 hw)⟩

/-! ### The structural conditions -/

theorem sValid : I.toKT.SValid (t + 1) where
  ndiag := fun e he => by
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.mk_isDiag_iff]
      rintro rfl
      exact hv.cross x x he rfl
  ndiag' := fun e he => by
    induction e using Sym2.ind with
    | _ x y =>
      rw [Sym2.map_mk, Sym2.mk_isDiag_iff]
      intro h
      have h' : I.φ x = I.φ y := h
      apply hv.cross x y he
      rw [← hv.φc _ he x (Sym2.mem_mk_left x y), ← hv.φc _ he y (Sym2.mem_mk_right x y), h']
  endX := fun e he v hve => mem_supp.2 ⟨e, he, hve⟩
  Zfresh := fun e he z hz => fresh_of_ge hv (b_le_of_Z hz)
  Sfresh := fun x hx v hvS => fresh_of_ge hv (I.b_le_zbase.trans (zbase_le_of_S hvS))
  F₁sub := fun x hx C hC v hvC => by
    rcases mem_union.1 ((F₁_good hv hx).sub C hC hvC) with h | h
    · exact Or.inl h
    · right
      obtain ⟨e, he, hxe, j, hj, rfl⟩ := I.mem_Zx.1 h
      exact ⟨e, he, hxe, I.mem_Z.2 ⟨j, hj, rfl⟩⟩
  F₂sub := fun x hx C hC => by
    obtain ⟨i, hi, rfl⟩ := mem_F₂ hC
    exact row_sub_S hi
  F₁covZ := fun x hx e he hxe z hz =>
    (F₁_good hv hx).cov z (mem_union_right _ (Z_sub_Zx he hxe hz))
  F₁covS := fun x hx v hvS => (F₁_good hv hx).cov v (mem_union_left _ hvS)
  F₂covS := fun x hx v hvS => by
    obtain ⟨i, hi, j, hj, rfl⟩ := I.mem_S.1 hvS
    exact ⟨I.row x i, mem_image.2 ⟨i, mem_range.2 hi, rfl⟩, I.mem_row.2 ⟨j, hj, rfl⟩⟩
  Xsub := fun x hx => mem_supp.1 hx
  HH' := hv.HH'
  φinj := hv.φinj
  Zcard := fun e he => by
    rw [show I.toKT.Z e = I.Z e from rfl, card_Z hv he]
  Zdisj := fun e he e' he' hne => by
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact hne (Z_disj h1 h2)
  ZS := fun e he x hx => by
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact absurd (lt_zbase_of_Z hv he h1) (not_lt.2 (zbase_le_of_S h2))
  Sdisj := fun x hx y hy hxy => by
    rw [Finset.disjoint_left]
    intro v h1 h2
    exact hxy (S_disj h1 h2)
  F₁card := fun x hx C hC => by
    rw [(F₁_good hv hx).card C hC]
    omega
  F₂card := fun x hx C hC => by
    obtain ⟨i, -, rfl⟩ := mem_F₂ hC
    rw [card_row]
    omega
  F₁match := fun x hx => (F₁_good hv hx).disj
  F₂match := fun x hx C hC C' hC' hne => by
    obtain ⟨i, -, rfl⟩ := mem_F₂ hC
    obtain ⟨i', -, rfl⟩ := mem_F₂ hC'
    rw [Finset.disjoint_left]
    intro v h1 h2
    obtain ⟨j, -, rfl⟩ := I.mem_row.1 h1
    obtain ⟨j', -, h⟩ := I.mem_row.1 h2
    exact hne (by rw [(I.sc_inj h).2.2])
  F₁₂ := fun x hx C hC C' hC' => by
    obtain ⟨i, -, rfl⟩ := mem_F₂ hC'
    exact (F₁_good hv hx).rowle C hC i
  Zindep := fun x hx C hC e he e' he' hxe hxe' z hz z' hz' hzC hz'C =>
    (F₁_good hv hx).zindep C hC z hzC z' hz'C (Z_sub_Zx he hxe hz) (Z_sub_Zx he' hxe' hz')

/-- **The concrete transformer** is an `(H, φ(H))`-transformer for `K_{t+1}`. -/
theorem concrete_transformer :
    Disjoint I.toKT.T I.H ∧ Disjoint I.toKT.T I.toKT.H' ∧
      IsKDecomp (t + 1) (I.toKT.T ∪ I.H) I.toKT.fam ∧
      IsKDecomp (t + 1) (I.toKT.T ∪ I.toKT.H') I.toKT.fam' :=
  KTData.transformer_of_SValid (sValid hv) (by have := hv.two_le; omega)

/-! ### The edges of the transformer -/

omit hv in
lemma T_cases {f : Sym2 ℕ} (hf : f ∈ I.toKT.T) :
    (∃ e ∈ I.H, ∃ u ∈ e.toFinset ∪ I.Z e, ∃ w ∈ I.Z e, u ≠ w ∧ f = s(u, w)) ∨
    (∃ x ∈ supp I.H, ∃ C ∈ I.F₁ x, ∃ u ∈ insert (I.φ x) C, ∃ w ∈ C, u ≠ w ∧ f = s(u, w)) ∨
    (∃ x ∈ supp I.H, ∃ C ∈ I.F₂ x, ∃ u ∈ insert x C, ∃ w ∈ C, u ≠ w ∧ f = s(u, w)) := by
  rcases mem_union.1 hf with hA | hB
  · obtain ⟨hA, hnH⟩ := mem_sdiff.1 hA
    obtain ⟨e, he, hfe⟩ := mem_biUnion.1 hA
    rcases KTData.kE_edge_cases hfe with rfl | ⟨x, hxe, z, hz, hne, rfl⟩ |
      ⟨z, hz, z', hz', hne, rfl⟩
    · exact absurd he hnH
    · exact Or.inl ⟨e, he, x, mem_union_left _ (Sym2.mem_toFinset.2 hxe), z, hz, hne, rfl⟩
    · exact Or.inl ⟨e, he, z, mem_union_right _ hz, z', hz', hne, rfl⟩
  · obtain ⟨x, hx, hxB⟩ := mem_biUnion.1 hB
    rcases mem_union.1 hxB with h₁ | h₂
    · obtain ⟨C, hC, hfC⟩ := mem_biUnion.1 h₁
      rcases KTData.kE_insert_cases hfC with ⟨v, hvC, hne, rfl⟩ | ⟨u, hu, v, hv', huv, rfl⟩
      · exact Or.inr (Or.inl ⟨x, hx, C, hC, _, mem_insert_self _ _, v, hvC, hne, rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, C, hC, u, mem_insert_of_mem hu, v, hv', huv, rfl⟩)
    · obtain ⟨C, hC, hfC⟩ := mem_biUnion.1 h₂
      rcases KTData.kE_insert_cases hfC with ⟨v, hvC, hne, rfl⟩ | ⟨u, hu, v, hv', huv, rfl⟩
      · exact Or.inr (Or.inr ⟨x, hx, C, hC, _, mem_insert_self _ _, v, hvC, hne, rfl⟩)
      · exact Or.inr (Or.inr ⟨x, hx, C, hC, u, mem_insert_of_mem hu, v, hv', huv, rfl⟩)

/-- Every edge of the transformer joins two different classes. -/
theorem cross_T {u v : ℕ} (h : s(u, v) ∈ I.toKT.T) : I.cls u ≠ I.cls v := by
  -- in each clique the classes are pairwise different
  have hsym : ∀ {a b : ℕ}, I.cls a ≠ I.cls b → I.cls b ≠ I.cls a := fun h h' => h h'.symm
  suffices hs : ∀ a b, s(u, v) = s(a, b) → I.cls a ≠ I.cls b by exact hs u v rfl
  intro a b hab
  rcases T_cases h with ⟨e, he, a', ha', b', hb', hne, hf⟩ | ⟨x, hx, C, hC, a', ha', b', hb', hne, hf⟩ |
    ⟨x, hx, C, hC, a', ha', b', hb', hne, hf⟩
  · have hc : I.cls a' ≠ I.cls b' := by
      obtain ⟨j, hj, rfl⟩ := I.mem_Z.1 hb'
      rw [I.cls_zc (hv.lt_b e he)]
      rcases mem_union.1 ha' with ha | ha
      · have ha := Sym2.mem_toFinset.1 ha
        rw [I.cls_of_lt (hv.lt_b e he a' ha)]
        exact fun h => hj (h ▸ I.mem_ecls ha)
      · obtain ⟨j', -, rfl⟩ := I.mem_Z.1 ha
        rw [I.cls_zc (hv.lt_b e he)]
        exact fun h => hne (by rw [h])
    rw [hf] at hab
    rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hc
    · rw [← h1, ← h2]; exact hsym hc
  · have hg := F₁_good hv hx
    have hc : I.cls a' ≠ I.cls b' := by
      rcases mem_insert.1 ha' with rfl | ha
      · obtain ⟨-, hφ, hcφ⟩ := lt_b_of_X hv hx
        rw [I.cls_of_lt hφ, hcφ]
        exact fun h => hg.clsne C hC b' hb' h.symm
      · exact fun h => hne (hg.clsinj C hC a' ha b' hb' h)
    rw [hf] at hab
    rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hc
    · rw [← h1, ← h2]; exact hsym hc
  · obtain ⟨i, -, rfl⟩ := mem_F₂ hC
    have hc : I.cls a' ≠ I.cls b' := by
      obtain ⟨j, hj, rfl⟩ := I.mem_row.1 hb'
      rw [I.cls_sc]
      rcases mem_insert.1 ha' with rfl | ha
      · rw [I.cls_of_lt (lt_b_of_X hv hx).1]
        exact fun h => hj h.symm
      · obtain ⟨j', -, rfl⟩ := I.mem_row.1 ha
        rw [I.cls_sc]
        exact fun h => hne (by rw [h])
    rw [hf] at hab
    rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h1, ← h2]; exact hc
    · rw [← h1, ← h2]; exact hsym hc

/-- Every edge of the transformer has an end `≥ b`. -/
theorem touches_T : Touches I.b I.toKT.T := by
  intro f hf
  rcases T_cases hf with ⟨e, he, u, -, w, hw, -, rfl⟩ | ⟨x, hx, C, hC, u, -, w, hw, -, rfl⟩ |
    ⟨x, hx, C, hC, u, -, w, hw, -, rfl⟩
  · exact ⟨w, Sym2.mem_mk_right _ _, b_le_of_Z hw⟩
  · exact ⟨w, Sym2.mem_mk_right _ _, b_le_of_F₁ hv hx hC hw⟩
  · exact ⟨w, Sym2.mem_mk_right _ _, I.b_le_zbase.trans (zbase_le_of_F₂ hC hw)⟩

/-- The edges of `T` at a vertex, seen from the larger end. -/
lemma back_cases {u v : ℕ} (huv : u < v) (h : s(u, v) ∈ I.toKT.T) :
    (∃ e ∈ I.H, v ∈ I.Z e ∧ (u ∈ e ∨ u ∈ I.Z e)) ∨
    (∃ x ∈ supp I.H, ∃ C ∈ I.F₁ x, v ∈ C ∧ (u = I.φ x ∨ u ∈ C)) ∨
    (∃ x ∈ supp I.H, ∃ C ∈ I.F₂ x, v ∈ C ∧ (u = x ∨ u ∈ C)) := by
  rcases T_cases h with ⟨e, he, a, ha, w, hw, -, hf⟩ | ⟨x, hx, C, hC, a, ha, w, hw, -, hf⟩ |
    ⟨x, hx, C, hC, a, ha, w, hw, -, hf⟩
  · rcases Sym2.eq_iff.1 hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases mem_union.1 ha with ha | ha
      · exact Or.inl ⟨e, he, hw, Or.inl (Sym2.mem_toFinset.1 ha)⟩
      · exact Or.inl ⟨e, he, hw, Or.inr ha⟩
    · rcases mem_union.1 ha with ha | ha
      · exact absurd ((hv.lt_b e he _ (Sym2.mem_toFinset.1 ha)).trans_le (b_le_of_Z hw))
          (not_lt.2 huv.le)
      · exact Or.inl ⟨e, he, ha, Or.inr hw⟩
  · rcases Sym2.eq_iff.1 hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases mem_insert.1 ha with rfl | ha
      · exact Or.inr (Or.inl ⟨x, hx, C, hC, hw, Or.inl rfl⟩)
      · exact Or.inr (Or.inl ⟨x, hx, C, hC, hw, Or.inr ha⟩)
    · rcases mem_insert.1 ha with rfl | ha
      · exact absurd ((lt_b_of_X hv hx).2.1.trans_le (b_le_of_F₁ hv hx hC hw))
          (not_lt.2 huv.le)
      · exact Or.inr (Or.inl ⟨x, hx, C, hC, ha, Or.inr hw⟩)
  · rcases Sym2.eq_iff.1 hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases mem_insert.1 ha with rfl | ha
      · exact Or.inr (Or.inr ⟨u, hx, C, hC, hw, Or.inl rfl⟩)
      · exact Or.inr (Or.inr ⟨x, hx, C, hC, hw, Or.inr ha⟩)
    · rcases mem_insert.1 ha with rfl | ha
      · exact absurd ((lt_b_of_X hv hx).1.trans_le
          (I.b_le_zbase.trans (zbase_le_of_F₂ hC hw))) (not_lt.2 huv.le)
      · exact Or.inr (Or.inr ⟨x, hx, C, hC, ha, Or.inr hw⟩)

end KInput

end BKLOTGen
