/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.EmbeddingMany
public import BKLOTGen.KDecompAlg

/-!
# Host-side tools for embedding `r`-partite gadgets

The abstract gadgets (transformers, absorbers) are embedded into an `r`-partite host graph `G`
through the *augmented* graph `augR G part`, which also joins any two distinct vertices of the
same part: an `r`-partite gadget whose free vertices are sent into their parts has all its edges in
`G` (`image_subset_edgeFinset`). If every host vertex misses at most `s` vertices of every other
part, every set of at most `d` vertices has at least `n - d s - d - |X|` common neighbours in a part
outside a forbidden set `X` (`card_common_augR`), which is the room condition of the greedy
embedding (`BKLOT.exists_labelled_embedding`, `BKLOT.exists_many_embeddings`) for gadgets of
back-degeneracy `d`.

These generalize, from `Fin 3` to `Fin r` and from degeneracy `4` to `d`, the corresponding
statements of the triangle entry (`BKLOT.augG`, `BKLOT.card_common_aug`).
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen

variable {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ}

/-- `G` together with all pairs inside a part. -/
def augR (G : SimpleGraph W) (part : W → Fin r) : SimpleGraph W where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ part x = part y)
  symm := ⟨fun x y h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun x h => h.elim (fun h => G.loopless.irrefl x h) (fun h => h.1 rfl)⟩

instance (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin r) :
    DecidableRel (augR G part).Adj := fun x y => by
  unfold augR
  infer_instance

/-- **Common neighbourhoods in the augmented graph.** -/
theorem card_common_augR (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin r) {n s d : ℕ}
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n)
    (hnon : ∀ x (i : Fin r), i ≠ part x →
      #(univ.filter fun w => part w = i ∧ ¬ G.Adj x w) ≤ s)
    (S X : Finset W) (hS : #S ≤ d) (i : Fin r) :
    n - d * s - d - #X ≤
      #(commonNbrs (augR G part) S ∩ ((univ.filter fun w => part w = i) \ X)) := by
  classical
  have hN : #((S.filter fun x => part x ≠ i).biUnion
      fun x => univ.filter fun w => part w = i ∧ ¬ G.Adj x w) ≤ d * s := by
    refine card_biUnion_le.trans ?_
    calc ∑ x ∈ S.filter (fun x => part x ≠ i),
          #(univ.filter fun w => part w = i ∧ ¬ G.Adj x w)
        ≤ ∑ x ∈ S.filter (fun x => part x ≠ i), s :=
          sum_le_sum fun x hx => hnon x i (mem_filter.1 hx).2.symm
      _ = #(S.filter fun x => part x ≠ i) * s := by rw [sum_const, smul_eq_mul]
      _ ≤ d * s := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hS)
  have hsub : (univ.filter fun w => part w = i) \ (S ∪ X ∪ (S.filter fun x => part x ≠ i).biUnion
      fun x => univ.filter fun w => part w = i ∧ ¬ G.Adj x w) ⊆
      commonNbrs (augR G part) S ∩ ((univ.filter fun w => part w = i) \ X) := by
    intro w hw
    simp only [mem_sdiff, mem_union, not_or] at hw
    obtain ⟨hwP, ⟨hwS, hwX⟩, hwN⟩ := hw
    refine mem_inter.2 ⟨?_, mem_sdiff.2 ⟨hwP, hwX⟩⟩
    have hwi : part w = i := (mem_filter.1 hwP).2
    simp only [commonNbrs, mem_filter, mem_univ, true_and]
    intro x hx
    by_cases hxi : part x = i
    · exact Or.inr ⟨fun h => hwS (h ▸ hx), hxi.trans hwi.symm⟩
    · by_contra hn
      exact hwN (mem_biUnion.2 ⟨x, mem_filter.2 ⟨hx, hxi⟩,
        mem_filter.2 ⟨mem_univ _, hwi, fun h => hn (Or.inl h)⟩⟩)
  have h1 := card_le_card hsub
  have h2 := le_card_sdiff (S ∪ X ∪ (S.filter fun x => part x ≠ i).biUnion
      fun x => univ.filter fun w => part w = i ∧ ¬ G.Adj x w) (univ.filter fun w => part w = i)
  have h3 := card_union_le (S ∪ X) ((S.filter fun x => part x ≠ i).biUnion
      fun x => univ.filter fun w => part w = i ∧ ¬ G.Adj x w)
  have h4 := card_union_le S X
  have h5 := hpart i
  omega

/-- An `r`-partite gadget embedded into the augmented graph, with every vertex sent into its
part, lies in `G`. -/
theorem image_subset_edgeFinset {G : SimpleGraph W} [DecidableRel G.Adj] {part : W → Fin r}
    {A : Finset (Sym2 ℕ)} {cl : ℕ → Fin r} {f : ℕ → W}
    (hcross : ∀ u v, s(u, v) ∈ A → cl u ≠ cl v)
    (hpart : ∀ v ∈ supp A, part (f v) = cl v)
    (hedge : ∀ e ∈ A, Sym2.map f e ∈ (augR G part).edgeFinset) :
    A.image (Sym2.map f) ⊆ G.edgeFinset := by
  intro e' he'
  obtain ⟨e, he, rfl⟩ := mem_image.1 he'
  have h := hedge e he
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h ⊢
    rcases h with h | ⟨-, h⟩
    · exact h
    · rw [hpart u (mem_supp.2 ⟨_, he, Sym2.mem_mk_left _ _⟩),
        hpart v (mem_supp.2 ⟨_, he, Sym2.mem_mk_right _ _⟩)] at h
      exact absurd h (hcross u v he)

/-- A `K_r`-decomposition of an abstract edge set is carried to its image under a map injective on
its vertices. -/
theorem HasKDecomp.image_of_injOn {E : Finset (Sym2 ℕ)} {k : ℕ} (hk : 2 ≤ k)
    (h : HasKDecomp k E) {f : ℕ → W} (hf : Set.InjOn f {v | ∃ e ∈ E, v ∈ e}) :
    HasKDecomp k (E.image (Sym2.map f)) := by
  obtain ⟨D, hD⟩ := h
  refine ⟨_, hD.image (hf.mono ?_)⟩
  intro v hv
  obtain ⟨s, hs, hvs⟩ := mem_biUnion.1 (mem_coe.1 hv)
  -- a vertex of a clique of size `k ≥ 2` lies on an edge of the clique
  have h1 : 1 < #s := by rw [hD.1 s hs]; omega
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 h1
  obtain ⟨w, hws, hwv⟩ : ∃ w ∈ s, w ≠ v := by
    by_cases hav : a = v
    · exact ⟨b, hb, fun h => hab (hav.trans h.symm)⟩
    · exact ⟨a, ha, hav⟩
  exact ⟨s(v, w), kE_subset_of_mem hD hs (mem_kE_of hvs hws hwv.symm), Sym2.mem_mk_left _ _⟩

end BKLOTGen
