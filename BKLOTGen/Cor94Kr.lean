/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Cor93Kr

/-!
# Corollary 9.4 of BKLOT for `K_r`: covering the edges between the parts

Let `P 0, …, P (k-1)` be pairwise disjoint parts. Applying Corollary 9.3 for `K_r` (`cor93Kr`) to
each part `P i`, with the vertices of the earlier parts `P_{<i}` (`BKLOT.before P i`) as apices,
gives edge sets `M i` inside the parts such that the edges of `H` from earlier parts into `P i`
(`BKLOT.toPart H P i`), together with the `M i`, decompose into copies of `K_r`, and every vertex
`y` meets at most `(r - 2) d_H(y, P_{<i})` edges of `M i` (**`cor94Kr`**).
-/

@[expose] public section

open Finset

namespace BKLOTGen

variable {V : Type*} [DecidableEq V]

/-- **Corollary 9.4 for `K_r`** (`r = t + 1`). -/
theorem cor94Kr {H : Finset (Sym2 V)} {t : ℕ} (part : V → Fin (t + 1)) {P : ℕ → Finset V}
    {k : ℕ} (mx : ℕ → V → ℕ) {s s₁ Q : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hpart : ∀ i < k, ∀ x ∈ BKLOT.before P i, ∀ y ∈ BKLOT.nbIn H x (P i), part y ≠ part x)
    (hbal : ∀ i < k, ∀ x ∈ BKLOT.before P i, ∀ j, j ≠ part x →
      #((BKLOT.nbIn H x (P i)).filter (part · = j)) = mx i x)
    (hdense : ∀ i < k, ∀ x ∈ BKLOT.before P i, ∀ v ∈ BKLOT.nbIn H x (P i), ∀ j, j ≠ part x →
      j ≠ part v → #((BKLOT.nbIn H x (P i)).filter fun y => part y = j ∧ s(v, y) ∉ H) ≤ s)
    (hQ : 0 < Q) (hm : ∀ i < k, ∀ x ∈ BKLOT.before P i, 2 * (t - 1) * (s + s₁ + Q) ≤ mx i x)
    (hcodeg : ∀ i < k, ∀ x ∈ BKLOT.before P i, ∀ x' ∈ BKLOT.before P i, x ≠ x' →
      2 ^ (t - 1) * (1 / (Q : ℝ)) * (BKLOT.codeg H x x' (P i) : ℝ) ≤ q)
    (hpot : ∀ i < k,
      CSweep.pot (fun x => BKLOT.nbIn H x (P i)) q ∅ (BKLOT.before P i) < 2 ^ (s₁ + 1)) :
    ∃ M : ℕ → Finset (Sym2 V), (∀ i < k, M i ⊆ H ∧ ∀ e ∈ M i, ∀ v ∈ e, v ∈ P i) ∧
      HasKDecomp (t + 1) ((range k).biUnion fun i => BKLOT.toPart H P i ∪ M i) ∧
      ∀ i < k, ∀ y T, BKLOT.dg (M i) y T ≤ (t - 1) * BKLOT.dg H y (BKLOT.before P i) := by
  classical
  have hUW : ∀ i < k, Disjoint (BKLOT.before P i) (P i) := by
    intro i hi
    refine disjoint_left.2 fun x hx hxi => ?_
    obtain ⟨i', hi', hxi'⟩ := BKLOT.mem_before.1 hx
    exact disjoint_left.1 (hdisjP i' (by omega) i hi (by omega)) hxi' hxi
  have hex : ∀ i, ∃ GW : Finset (Sym2 V), i < k → (GW ⊆ H ∧ (∀ e ∈ GW, ∀ v ∈ e, v ∈ P i)) ∧
      HasKDecomp (t + 1) (BKLOT.toPart H P i ∪ GW) ∧
      ∀ y T, BKLOT.dg GW y T ≤ (t - 1) * BKLOT.dg H y (BKLOT.before P i) := by
    intro i
    by_cases hi : i < k
    · obtain ⟨GW, h1, h2, h3, h4⟩ := cor93Kr part (hUW i hi) (mx i) hq (hpart i hi) (hbal i hi)
        (hdense i hi) hQ (hm i hi) (hcodeg i hi) (hpot i hi)
      exact ⟨GW, fun _ => ⟨⟨h1, h2⟩, h3, h4⟩⟩
    · exact ⟨∅, fun h => absurd h hi⟩
  choose M hM using hex
  refine ⟨M, fun i hi => (hM i hi).1, ?_, fun i hi => (hM i hi).2.2⟩
  refine HasKDecomp.biUnion (fun i hi => (hM i (mem_range.1 hi)).2.1) ?_
  intro i hi i' hi' hne
  simp only [Function.onFun]
  have hik := mem_range.1 (mem_coe.1 hi)
  have hik' := mem_range.1 (mem_coe.1 hi')
  -- an edge of part `j` has an endpoint in `P j`, and every endpoint in `P_{≤ j}`
  have hloc : ∀ j < k, ∀ e ∈ BKLOT.toPart H P j ∪ M j,
      (∃ v ∈ e, v ∈ P j) ∧ ∀ v ∈ e, ∃ j' ≤ j, v ∈ P j' := by
    intro j hj e he
    rcases mem_union.1 he with he | he
    · obtain ⟨x, hx, he⟩ := mem_biUnion.1 he
      obtain ⟨u, hu, rfl⟩ := BKLOT.mem_star.1 he
      obtain ⟨j', hj', hxj'⟩ := BKLOT.mem_before.1 hx
      refine ⟨⟨u, Sym2.mem_mk_right _ _, BKLOT.nbIn_subset _ _ _ hu⟩, fun v hv => ?_⟩
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact ⟨j', hj'.le, hxj'⟩
      · exact ⟨j, le_rfl, BKLOT.nbIn_subset _ _ _ hu⟩
    · have hin := (hM j hj).1.2 e he
      induction e using Sym2.ind with
      | _ a b =>
        exact ⟨⟨a, Sym2.mem_mk_left _ _, hin a (Sym2.mem_mk_left _ _)⟩,
          fun v hv => ⟨j, le_rfl, hin v hv⟩⟩
  refine disjoint_left.2 fun e h1 h2 => ?_
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨⟨v, hv, hvi'⟩, -⟩ := hloc i' hik' e h2
    obtain ⟨j', hj', hvj'⟩ := (hloc i hik e h1).2 v hv
    exact disjoint_left.1 (hdisjP j' (by omega) i' hik' (by omega)) hvj' hvi'
  · obtain ⟨⟨v, hv, hvi⟩, -⟩ := hloc i hik e h1
    obtain ⟨j', hj', hvj'⟩ := (hloc i' hik' e h2).2 v hv
    exact disjoint_left.1 (hdisjP j' (by omega) i hik (by omega)) hvj' hvi

end BKLOTGen
