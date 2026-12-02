/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.CliqueMatching

/-!
# Many edge-disjoint perfect `K_t`-matchings in dense balanced `t`-partite graphs

Let `W 0, …, W (t-1)` be pairwise disjoint sets of `m` vertices of `G` such that every vertex of a
set `W i` has at most `s` non-neighbours in every other `W j`. If `2 (t - 1) (s + q) ≤ m`, there
are `q` perfect `K_t`-matchings of the `W i` in `G` which are pairwise edge-disjoint.

The matchings are found one after the other by `exists_perfect_clique_matching` in `G` minus the
edges already used: since the classes are disjoint, every earlier matching uses, at a vertex `v` of
`W i`, a single edge into `W j`, so `v` has at most `s + q` non-neighbours left in `W j`.

These are the `K_{r-1}`-matchings `F¹ₓ, F²ₓ` of the transformers (Lemma 6.1 of
Barber–Kühn–Lo–Osthus–Taylor) and the spread matchings of the cover-down sweep (Lemma 9.1), at
high density (see `PLAN_THEOREM_1_1.md`).
-/

@[expose] public section

open Finset

namespace BKLOTGen

variable {α : Type*} [DecidableEq α]

/-- `F a` (`a < q`) are perfect `K_t`-matchings of the `W i` in `G`, pairwise edge-disjoint (two
cliques of different matchings never agree in two classes). -/
def IsCliqueMatchingFamily (G : SimpleGraph α) {t m q : ℕ} (W : Fin t → Finset α)
    (F : Fin q → Fin m → Fin t → α) : Prop :=
  (∀ a p i, F a p i ∈ W i) ∧ (∀ a i, Function.Injective fun p => F a p i) ∧
    (∀ a p i j, i ≠ j → G.Adj (F a p i) (F a p j)) ∧
    ∀ a b, a ≠ b → ∀ p p' i j, i ≠ j → F a p i = F b p' i → F a p j ≠ F b p' j

/-- `G` minus the edges of the cliques `F a p`. -/
def minusFamily (G : SimpleGraph α) {t m q : ℕ} (F : Fin q → Fin m → Fin t → α) :
    SimpleGraph α where
  Adj u v := G.Adj u v ∧ ∀ a p i j, ¬ (F a p i = u ∧ F a p j = v)
  symm := ⟨fun u v h => ⟨h.1.symm, fun a p i j h' => h.2 a p j i ⟨h'.2, h'.1⟩⟩⟩
  loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩

lemma card_nonadj_minusFamily {G : SimpleGraph α} [DecidableRel G.Adj] {t m q s : ℕ}
    {W : Fin t → Finset α} (hW : ∀ i, #(W i) = m)
    (hdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hs : ∀ i j : Fin t, i ≠ j → ∀ v ∈ W i, #{y ∈ W j | ¬ G.Adj v y} ≤ s)
    {F : Fin q → Fin m → Fin t → α} (hF : IsCliqueMatchingFamily G W F)
    [DecidableRel (minusFamily G F).Adj] (i j : Fin t) (hij : i ≠ j) (v : α) (hv : v ∈ W i) :
    #{y ∈ W j | ¬ (minusFamily G F).Adj v y} ≤ s + q := by
  -- the clique of `F a` through `v`
  have hsurj : ∀ a, ∃ p, F a p i = v := fun a =>
    perfect_clique_matching_surj hW (hF.1 a) (hF.2.1 a) i hv
  choose pa hpa using hsurj
  have hsub : ({y ∈ W j | ¬ (minusFamily G F).Adj v y} : Finset α) ⊆
      ({y ∈ W j | ¬ G.Adj v y} : Finset α) ∪ (univ : Finset (Fin q)).image fun a => F a (pa a) j := by
    intro y hy
    rw [mem_filter] at hy
    obtain ⟨hyW, hy⟩ := hy
    by_cases hG : G.Adj v y
    · -- the pair is an edge of some clique
      have : ¬ ∀ a p i' j', ¬ (F a p i' = v ∧ F a p j' = y) := fun h => hy ⟨hG, h⟩
      push_neg at this
      obtain ⟨a, p, i', j', h1, h2⟩ := this
      have hi' : i' = i := by
        by_contra hne
        exact Finset.disjoint_left.1 (hdisj i' i hne) (show v ∈ W i' from h1 ▸ hF.1 a p i') hv
      have hj' : j' = j := by
        by_contra hne
        exact Finset.disjoint_left.1 (hdisj j' j hne) (show y ∈ W j' from h2 ▸ hF.1 a p j') hyW
      rw [hi'] at h1
      rw [hj'] at h2
      have hp : p = pa a := hF.2.1 a i (h1.trans (hpa a).symm)
      subst hp
      exact mem_union_right _ (mem_image.2 ⟨a, mem_univ _, h2⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨hyW, hG⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h1 := hs i j hij v hv
  have h2 : #((univ : Finset (Fin q)).image fun a => F a (pa a) j) ≤ q :=
    card_image_le.trans (by simp)
  omega

/-- **Edge-disjoint perfect `K_t`-matchings**: if the `W i` are pairwise disjoint of size `m`,
every vertex misses at most `s` vertices of every other `W j`, and `2 (t - 1) (s + q) ≤ m`, there
are `q` pairwise edge-disjoint perfect `K_t`-matchings of the `W i` in `G`. -/
theorem exists_clique_matching_family (G : SimpleGraph α) [DecidableRel G.Adj] {t m s : ℕ}
    (W : Fin t → Finset α) (hW : ∀ i, #(W i) = m)
    (hdisj : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    (hs : ∀ i j : Fin t, i ≠ j → ∀ v ∈ W i, #{y ∈ W j | ¬ G.Adj v y} ≤ s) :
    ∀ q, 2 * (t - 1) * (s + q) ≤ m →
      ∃ F : Fin q → Fin m → Fin t → α, IsCliqueMatchingFamily G W F := by
  intro q
  induction q with
  | zero =>
    intro _
    exact ⟨fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0,
      fun a => a.elim0⟩
  | succ q ih =>
    intro hm
    classical
    have hm' : 2 * (t - 1) * (s + q) ≤ m :=
      le_trans (Nat.mul_le_mul_left _ (by omega)) hm
    obtain ⟨F, hF⟩ := ih hm'
    obtain ⟨f, hf1, hf2, hf3⟩ := exists_perfect_clique_matching (G := minusFamily G F) W hW
      (fun i j hij v hv => card_nonadj_minusFamily hW hdisj hs hF i j hij v hv) hm'
    refine ⟨Fin.snoc (α := fun _ => Fin m → Fin t → α) F f, ?_, ?_, ?_, ?_⟩
    · intro a p i
      rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]; exact hF.1 b p i
      · rw [Fin.snoc_last]; exact hf1 p i
    · intro a i
      rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]; exact hF.2.1 b i
      · rw [Fin.snoc_last]; exact hf2 i
    · intro a p i j hij
      rcases Fin.eq_castSucc_or_eq_last a with ⟨b, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc]; exact hF.2.2.1 b p i j hij
      · rw [Fin.snoc_last]; exact (hf3 p i j hij).1
    · intro a b hab p p' i j hij
      rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl <;>
        rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
      · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hF.2.2.2 a' b' (fun h => hab (by rw [h])) p p' i j hij
      · rw [Fin.snoc_castSucc, Fin.snoc_last]
        intro h1 h2
        exact (hf3 p' i j hij).2 a' p i j ⟨h1, h2⟩
      · rw [Fin.snoc_castSucc, Fin.snoc_last]
        intro h1 h2
        exact (hf3 p i j hij).2 b' p' i j ⟨h1.symm, h2.symm⟩
      · exact absurd rfl hab

end BKLOTGen
