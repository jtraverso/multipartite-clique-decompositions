/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.EdgeExistsKr

/-!
# Units: copies with absorbers for each of their options (for `K_r`)

Given `ℓ` edge-disjoint copies `J_s` in `G` and, for each, `M` options `O_s(t) ⊆ J_s` (with
`O_s(0) = J_s`), all `K_r`-divisible, Lemma 6.6 (`exists_absorbers_Kr_rho`, in `G` without the
copies and without the pairs inside a part) gives an absorber for every option. The unit `Q_s` is
`J_s` with its absorbers. The units are edge-disjoint, lie in `G`, have no edge inside a part
outside the copies, and `Q_s - Y` has a `K_r`-decomposition whenever `J_s - Y` is one of the
options. This is the construction of Proposition 10.7, used again for degree balancing
(Proposition 10.11).
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen.Bal

variable {W : Type*} [Fintype W] [DecidableEq W] {s : ℕ}

open ThK in
/-- **Units of copies and absorbers.** -/
theorem exists_unitsK (hs : 1 ≤ s) (G : SimpleGraph W) [DecidableRel G.Adj]
    (part : W → Fin (s + 2)) (P : ℕ → Finset W) {k n ℓ M σ cm Δ Bv θ : ℕ} (w₀ : W)
    (hG3 : ∀ x y, G.Adj x y → part x ≠ part y)
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n)
    (hcover : ∀ j : Fin (s + 2), Vortex.cls part univ j =
      (range k).biUnion fun i => Vortex.cls part (P i) j)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hσ : ∀ x (v : KV k s), part x ≠ v.2 →
      #((cellK part P v).filter fun w => ¬ G.Adj x w) ≤ σ)
    (hcm : ∀ v : KV k s, #(cellK part P v) ≤ cm)
    (J : ℕ → Finset (Sym2 W)) (hJG : ∀ t < ℓ, J t ⊆ G.edgeFinset)
    (hJd : ∀ t < ℓ, ∀ t' < ℓ, t ≠ t' → Disjoint (J t) (J t'))
    (hJdeg : ∀ x, edeg ((range ℓ).biUnion J) x ≤ Δ)
    (O : ℕ → ℕ → Finset (Sym2 W)) (hMpos : 0 < M) (hO0 : ∀ t, O t 0 = J t)
    (hOJ : ∀ t < ℓ, ∀ u < M, O t u ⊆ J t)
    (hOv : ∀ t < ℓ, ∀ u < M, #(vset (O t u)) ≤ Bv)
    (hOdiv : ∀ t < ℓ, ∀ u < M, ∀ x (j j' : Fin (s + 2)), j ≠ part x → j' ≠ part x →
      dg (O t u) x (Vortex.cls part univ j) = dg (O t u) x (Vortex.cls part univ j'))
    (hθ : 0 < θ)
    (hroom : 2 * (s + 1) * (θ + absBoundK (s + 1) Bv (Bv ^ 2) (Bv ^ 2) +
        M * Δ * absBoundK (s + 1) Bv (Bv ^ 2) (Bv ^ 2)) +
      2 * (ℓ * M) * absBoundK (s + 1) Bv (Bv ^ 2) (Bv ^ 2) ^ 2 / θ +
        absBoundK (s + 1) Bv (Bv ^ 2) (Bv ^ 2) <
      n - 2 * (s + 1) * (k * σ + cm + Δ) - 2 * (s + 1) - Bv) :
    ∃ Q : ℕ → Finset (Sym2 W),
      (∀ t < ℓ, J t ⊆ Q t) ∧ (∀ t < ℓ, Q t ⊆ G.edgeFinset) ∧
      (∀ t < ℓ, ∀ t' < ℓ, t ≠ t' → Disjoint (Q t) (Q t')) ∧
      (∀ t < ℓ, ∀ u < M, ∀ Y ⊆ J t, J t \ Y = O t u → HasKDecomp (s + 2) (Q t \ Y)) ∧
      (∀ t < ℓ, ∀ x y, s(x, y) ∈ Q t → s(x, y) ∉ J t → ¬ ∃ a < k, x ∈ P a ∧ y ∈ P a) ∧
      ∀ x, edeg ((range ℓ).biUnion Q) x ≤
        Δ + (θ + absBoundK (s + 1) Bv (Bv ^ 2) (Bv ^ 2) +
          M * Δ * absBoundK (s + 1) Bv (Bv ^ 2) (Bv ^ 2)) := by
  classical
  set U := (range ℓ).biUnion J with hU
  have hJU : ∀ t < ℓ, J t ⊆ U := fun t ht => subset_biUnion_of_mem J (mem_range.2 ht)
  set Hab : ℕ → Finset (Sym2 W) := fun i => O (i / M) (i % M) with hHab
  have hdiv_lt : ∀ i < ℓ * M, i / M < ℓ := fun i hi =>
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
  have hHabJ : ∀ i < ℓ * M, Hab i ⊆ J (i / M) := fun i hi =>
    hOJ _ (hdiv_lt i hi) _ (Nat.mod_lt _ hMpos)
  have hHabG : ∀ i < ℓ * M, Hab i ⊆ G.edgeFinset := fun i hi =>
    (hHabJ i hi).trans (hJG _ (hdiv_lt i hi))
  set G' := delEdges (Theta.sepG G P k) U with hG'
  have hnon : ∀ x (i : Fin (s + 1 + 1)), i ≠ part x →
      #(univ.filter fun w => part w = i ∧ ¬ G'.Adj x w) ≤ k * σ + cm + Δ :=
    fun x i hi => card_nonadj_sep G part P U hcover hdisjP hσ hcm hJdeg x i hi
  have hcopies := card_copies_le J hJd hJdeg
  have hρ : ∀ x, #((range (ℓ * M)).filter fun i => x ∈ vset (Hab i)) ≤ M * Δ := by
    intro x
    have hsub : (range (ℓ * M)).filter (fun i => x ∈ vset (Hab i)) ⊆
        (range (ℓ * M)).filter (fun i => x ∈ vset (O (i / M) (i % M) ∩ J (i / M))) := by
      intro i hi
      obtain ⟨hi, hx⟩ := mem_filter.1 hi
      refine mem_filter.2 ⟨hi, ?_⟩
      rw [inter_eq_left.2 (hHabJ i (mem_range.1 hi))]
      exact hx
    refine (card_le_card hsub).trans (card_opts_le hMpos J
      (fun i => O (i / M) (i % M) ∩ J (i / M)) (fun i => inter_subset_right) hcopies x)
  obtain ⟨A, hAG, -, hAd, hAHd, hAdd, hAdeg⟩ := exists_absorbers_Kr_rho (t := s + 1) (by omega)
    G' part (n := n) (s := k * σ + cm + Δ) (m := ℓ * M) (k := Bv) (θ := θ) (ρ := M * Δ) w₀
    hpart hnon Hab
    (fun i hi x y h => hG3 x y (SimpleGraph.mem_edgeFinset.1 (hHabG i hi h)))
    (fun i hi x _ j j' hj hj' => by
      rw [card_vset_filter_eq_dgK, card_vset_filter_eq_dgK]
      exact hOdiv _ (hdiv_lt i hi) _ (Nat.mod_lt _ hMpos) x _ _ hj hj')
    (fun i hi => hOv _ (hdiv_lt i hi) _ (Nat.mod_lt _ hMpos)) hθ hρ hroom
  have hdm : ∀ t u, u < M → (t * M + u) / M = t ∧ (t * M + u) % M = u := by
    intro t u hu
    rw [Nat.add_comm (t * M) u]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hu, Nat.zero_add]
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  have hidx : ∀ t < ℓ, ∀ u < M, t * M + u < ℓ * M := by
    intro t ht u hu
    calc t * M + u < t * M + M := by omega
      _ = (t + 1) * M := (Nat.succ_mul t M).symm
      _ ≤ ℓ * M := Nat.mul_le_mul_right _ ht
  have hHabst : ∀ t u, u < M → Hab (t * M + u) = O t u := by
    intro t u hu
    simp only [hHab, (hdm t u hu).1, (hdm t u hu).2]
  have hAU : ∀ i < ℓ * M, Disjoint (A i) U := fun i hi =>
    disjoint_left.2 fun e he heU => (mem_edgeFinset_delEdges (hAG i hi he)).2 heU
  have hAsep : ∀ i < ℓ * M, ∀ x y, s(x, y) ∈ A i → ¬ ∃ a < k, x ∈ P a ∧ y ∈ P a := by
    intro i hi x y h
    have := (mem_edgeFinset_delEdges (hAG i hi h)).1
    exact (SimpleGraph.mem_edgeFinset.1 this).2
  set AA : ℕ → Finset (Sym2 W) := fun t => (range M).biUnion fun u => A (t * M + u) with hAA
  have hAAd : ∀ t < ℓ, ∀ t' < ℓ, ∀ u < M, ∀ u' < M, (t, u) ≠ (t', u') →
      Disjoint (A (t * M + u)) (A (t' * M + u')) := by
    intro t ht t' ht' u hu u' hu' hne
    refine hAdd _ (hidx t ht u hu) _ (hidx t' ht' u' hu') fun h => hne ?_
    obtain ⟨h1, h2⟩ := idx_inj hu hu' h
    rw [h1, h2]
  have hJAA : ∀ t < ℓ, ∀ t' < ℓ, Disjoint (J t) (AA t') := by
    intro t ht t' ht'
    rw [disjoint_biUnion_right]
    intro u hu
    exact ((hAU _ (hidx t' ht' u (mem_range.1 hu))).mono_right (hJU t ht)).symm
  refine ⟨fun t => J t ∪ AA t, fun t _ => subset_union_left, fun t ht => ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.1 he with he | he
    · exact hJG t ht he
    · obtain ⟨u, hu, he⟩ := mem_biUnion.1 he
      have := (mem_edgeFinset_delEdges (hAG _ (hidx t ht u (mem_range.1 hu)) he)).1
      induction e using Sym2.ind with
      | _ a b => exact SimpleGraph.mem_edgeFinset.2 (SimpleGraph.mem_edgeFinset.1 this).1
  · intro t ht t' ht' hne
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hJd t ht t' ht' hne, hJAA t ht t' ht'⟩,
      disjoint_union_right.2 ⟨(hJAA t' ht' t ht).symm, ?_⟩⟩
    rw [disjoint_biUnion_left]
    intro u hu
    rw [disjoint_biUnion_right]
    intro u' hu'
    exact hAAd t ht t' ht' u (mem_range.1 hu) u' (mem_range.1 hu')
      fun h => hne (congrArg Prod.fst h)
  · intro t ht u hu Y hY hJY
    have hset : (J t ∪ AA t) \ Y = O t u ∪ AA t := by
      rw [← hJY]
      ext e
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hY'⟩
        · exact Or.inl ⟨h, hY'⟩
        · exact Or.inr h
      · rintro (⟨h, hY'⟩ | h)
        · exact ⟨Or.inl h, hY'⟩
        · exact ⟨Or.inr h, fun hY' => disjoint_left.1 (hJAA t ht t ht) (hY hY') h⟩
    rw [hset]
    refine hasKDecomp_unit hu (fun u ht' => hAd _ (hidx t ht u ht'))
      (fun u hu u' hu' hne => hAAd t ht t ht u hu u' hu' fun h => hne (congrArg Prod.snd h))
      (fun u' hu' => ((hAU _ (hidx t ht u' hu')).mono_right
        ((hOJ t ht u hu).trans (hJU t ht))).symm) ?_
    have := hAHd _ (hidx t ht u hu)
    rwa [hHabst t u hu] at this
  · intro t ht x y h hJ
    rcases mem_union.1 h with h | h
    · exact absurd h hJ
    · obtain ⟨u, hu, h⟩ := mem_biUnion.1 h
      exact hAsep _ (hidx t ht u (mem_range.1 hu)) x y h
  · intro x
    have hsub : (range ℓ).biUnion (fun t => J t ∪ AA t) ⊆ U ∪ (range (ℓ * M)).biUnion A := by
      intro e he
      obtain ⟨t, ht, he⟩ := mem_biUnion.1 he
      rcases mem_union.1 he with he | he
      · exact mem_union_left _ (hJU t (mem_range.1 ht) he)
      · obtain ⟨u, hu, he⟩ := mem_biUnion.1 he
        exact mem_union_right _ (mem_biUnion.2 ⟨_, mem_range.2
          (hidx t (mem_range.1 ht) u (mem_range.1 hu)), he⟩)
    exact (edeg_mono hsub x).trans ((edeg_union_le _ _ x).trans
      (Nat.add_le_add (hJdeg x) (hAdeg x)))

end BKLOTGen.Bal
