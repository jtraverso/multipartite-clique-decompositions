/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.ThetaKrCount
public import BKLOTGen.AbsorbersKrRho
public import BKLOTGen.Cor93Kr
public import BKLOT.EdgeExists

/-!
# Edge balancing for `K_r` (Propositions 10.5 and 10.6 of BKLOT): copies and counting

* `exists_theta_copies`: Lemma 5.2 for `θ` — `ℓ` edge-disjoint labelled copies of `θ(S₀)` in `G`
  (back-degeneracy `r - 1`).
* `edge_balance_count`: for a `K_r`-divisible `H` satisfying (P2), whose excess multigraph is a
  sum of `ℓ' ≤ ℓ` irreducible multigraphs `I_s` (Proposition 10.3), adding the parts
  `J_s - θ(I_s)` makes the number of edges between two cells of different classes depend only
  on their parts (Proposition 10.5 summed over `s`).
* `hasKDecomp_unit`, `hasKDecomp_sdiff_units`: the decomposition bookkeeping of Proposition 10.6.
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen.Bal

variable {W : Type*} [Fintype W] [DecidableEq W] {s k : ℕ}

theorem MGK.val_add (m m' : MGK k s) (v u : KV k s) :
    (m + m').val v u = m.val v u + m'.val v u := by
  unfold MGK.val; split_ifs <;> simp

theorem MGK.val_sum (I : ℕ → MGK k s) (n : ℕ) (v u : KV k s) :
    (∑ t ∈ range n, I t).val v u = ∑ t ∈ range n, (I t).val v u := by
  induction n with
  | zero => simp [MGK.val]
  | succ n ih => rw [sum_range_succ, sum_range_succ, MGK.val_add, ih]

theorem MGK.sum_range_getD (L : List (MGK k s)) : ∑ t ∈ range L.length, L.getD t 0 = L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    exact add_comm _ _

/-- The excess multiplicity plus the minimum is the number of edges. -/
theorem eAB_eq_excessK (part : W → Fin (s + 2)) (P : ℕ → Finset W) (H : Finset (Sym2 W))
    {α β : KV k s} (hc : α.2 ≠ β.2) :
    eAB H (cellK part P α) (cellK part P β) =
      (excessK part P k H).val α β + pminK part P H α.1 β.1 := by
  rw [excessK_val part P H hc]
  have := pminK_le part P H α.1 β.1 hc
  unfold cellK
  omega

/-- The constant multigraph. -/
def NcstK (k s N : ℕ) : MGK k s := fun _ => N

theorem val_NcstK_sub {N : ℕ} {I : MGK k s} {α β : KV k s} (hc : α.2 ≠ β.2) :
    (NcstK k s N - I).val α β = N - I.val α β := by
  unfold MGK.val NcstK
  split_ifs with h1 h2
  · rfl
  · rfl
  · omega

theorem cellK_disjoint {part : W → Fin (s + 2)} {P : ℕ → Finset W}
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i')) :
    ∀ v v' : KV k s, v ≠ v' → Disjoint (cellK part P v) (cellK part P v') := by
  intro v v' hne
  refine disjoint_left.2 fun w hw hw' => hne ?_
  have h1 := Vortex.part_of_mem_cls hw
  have h2 := Vortex.part_of_mem_cls hw'
  have hP : v.1 = v'.1 := by
    by_contra h
    exact disjoint_left.1 (hdisjP v.1 v.1.isLt v'.1 v'.1.isLt (fun h' => h (Fin.ext h')))
      (Vortex.cls_subset _ _ _ hw) (Vortex.cls_subset _ _ _ hw')
  exact Prod.ext hP (h1.symm.trans h2)

namespace ThK

/-- The cells of the labels, as gadget labels. -/
noncomputable def cellL (part : W → Fin (s + 2)) (P : ℕ → Finset W) (x : ℕ) : Finset W :=
  (glab (k := k) (s := s) x).elim ∅ (cellK part P)

/-- **Lemma 5.2 for `θ`**: `ℓ` edge-disjoint copies of `θ` (the blocks `S₀`) in `G`, compatible
with the labels, with maximum degree at most `θ + B`. -/
theorem exists_theta_copies (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin (s + 2))
    (P : ℕ → Finset W) {S₀ : Finset ((KV k s × KV k s) × ℕ)} (hS₀ : Ok S₀)
    {ℓ θ B σ c₀ : ℕ} (hθ : 0 < θ) (w₀ : W) (hB : #(supp (Th S₀)) ≤ B)
    (hσ : ∀ x (v : KV k s), part x ≠ v.2 →
      #((cellK part P v).filter fun w => ¬ G.Adj x w) ≤ σ)
    (hc₀ : ∀ v : KV k s, c₀ ≤ #(cellK part P v))
    (hroom : (s + 1) * (θ + B + 0 * B) + 2 * ℓ * B ^ 2 / θ + B < c₀ - (s + 1) * (σ + 1)) :
    ∃ f : ℕ → ℕ → W, (∀ t < ℓ, IsEmb part P S₀ (f t)) ∧
      (∀ t < ℓ, (Th S₀).image (Sym2.map (f t)) ⊆ G.edgeFinset) ∧
      (∀ t < ℓ, ∀ t' < ℓ, t ≠ t' → Disjoint ((Th S₀).image (Sym2.map (f t)))
        ((Th S₀).image (Sym2.map (f t')))) ∧
      ∀ x, edeg ((range ℓ).biUnion fun t => (Th S₀).image (Sym2.map (f t))) x ≤
        θ + B + 0 * B := by
  classical
  let g : ℕ → Gadget W := fun _ => ⟨Th S₀, 0, fun _ => w₀, cellL (k := k) part P⟩
  have hroot : ∀ x, rootCount g ℓ x ≤ 0 := by
    intro x
    refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ hx => ?_)).le
    obtain ⟨v, hv, -⟩ := mem_image.1 hx
    exact absurd (mem_filter.1 hv).2 (Nat.not_lt_zero _)
  have hL : ∀ x ∈ supp (Th S₀), ∀ v, glab (k := k) (s := s) x = some v →
      cellL (k := k) part P x = cellK part P v := by
    intro x _ v hv
    simp [cellL, hv]
  obtain ⟨f, hemb, hdisj, hdeg⟩ := exists_many_embeddings (augR G part) (d := s + 1) (B := B)
    (ρ := 0) (m := ℓ) hθ g (fun _ _ => natDegen_Th hS₀) (fun _ _ => loopless_Th hS₀)
    (fun _ _ => touches_Th S₀) (fun _ _ u _ _ _ hu => absurd hu (Nat.not_lt_zero _))
    (fun _ _ => hB) hroot (by
      intro i _ v hv _ S hS
      obtain ⟨u, hu⟩ := glab_some hv
      show _ < #(commonNbrs (augR G part) S ∩ cellL (k := k) part P v)
      rw [hL v hv u hu]
      have hT : ∀ w ∈ cellK part P u, part w = u.2 := fun w hw => Vortex.part_of_mem_cls hw
      have h1 := card_common_augR_cell G part hT (fun x hx => hσ x u hx) S
      have h2 := hc₀ u
      have h3 : #S * (σ + 1) ≤ (s + 1) * (σ + 1) := Nat.mul_le_mul_right _ hS
      omega)
  refine ⟨f, fun t ht => ⟨(hemb t ht).2.2.1, fun x hx v hv => ?_⟩, fun t ht => ?_, hdisj, hdeg⟩
  · have := (hemb t ht).2.1 x hx (Nat.zero_le _)
    rwa [show (g t).L x = cellK part P v from hL x hx v hv] at this
  · intro z hz
    obtain ⟨e, he, rfl⟩ := mem_image.1 hz
    have hadj := (hemb t ht).2.2.2 e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨va, vb, ha, hb, hne⟩ := cross_Th hS₀ he
      have hsa : a ∈ supp (Th S₀) := mem_supp.2 ⟨_, he, Sym2.mem_mk_left _ _⟩
      have hsb : b ∈ supp (Th S₀) := mem_supp.2 ⟨_, he, Sym2.mem_mk_right _ _⟩
      have hfa : f t a ∈ cellK part P va := by
        have := (hemb t ht).2.1 a hsa (Nat.zero_le _)
        rwa [show (g t).L a = cellK part P va from hL a hsa va ha] at this
      have hfb : f t b ∈ cellK part P vb := by
        have := (hemb t ht).2.1 b hsb (Nat.zero_le _)
        rwa [show (g t).L b = cellK part P vb from hL b hsb vb hb] at this
      rw [Sym2.map_mk] at hadj ⊢
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hadj ⊢
      rcases hadj with h | ⟨-, h⟩
      · exact h
      · exact absurd ((Vortex.part_of_mem_cls hfa).symm.trans
          (h.trans (Vortex.part_of_mem_cls hfb))) hne

/-- **Propositions 10.5 and 10.6, the counting.** -/
theorem edge_balance_count (hs : 1 ≤ s) (part : W → Fin (s + 2)) (P : ℕ → Finset W)
    {N ℓ D c : ℕ} (hN : ∀ I : MGK k s, I.Irreducible → I ≤ NcstK k s N)
    (hcell : ∀ v v' : KV k s, v ≠ v' → Disjoint (cellK part P v) (cellK part P v'))
    (f : ℕ → ℕ → W) (hf : ∀ t < ℓ, IsEmb part P (bl 0 (NcstK k s N)) (f t))
    (hJd : ∀ t < ℓ, ∀ t' < ℓ, t ≠ t' →
      Disjoint ((Th (bl 0 (NcstK k s N))).image (Sym2.map (f t)))
        ((Th (bl 0 (NcstK k s N))).image (Sym2.map (f t'))))
    (H : Finset (Sym2 W))
    (hHJ : ∀ t < ℓ, Disjoint H ((Th (bl 0 (NcstK k s N))).image (Sym2.map (f t))))
    (hcover : ∀ j : Fin (s + 2), Vortex.cls part univ j =
      (range k).biUnion fun i => Vortex.cls part (P i) j)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hdiv : ∀ v, ∀ j j', j ≠ part v → j' ≠ part v →
      dg H v (Vortex.cls part univ j) = dg H v (Vortex.cls part univ j'))
    (hcs : ∀ v : KV k s, #(cellK part P v) ≤ c)
    (hP2 : ∀ (i : Fin k) (v : W) (j j' : Fin (s + 2)), j ≠ part v → j' ≠ part v →
      dg H v (Vortex.cls part (P i) j) ≤ dg H v (Vortex.cls part (P i) j') + D)
    (hℓ : (s + 2) ^ 2 * k ^ 2 * (3 * (D * c)) ≤ ℓ) :
    ∃ ℓ' ≤ ℓ, ∃ I : ℕ → MGK k s, (∀ t < ℓ', (I t).Irreducible) ∧ ∃ g : Fin k → Fin k → ℕ,
      ∀ α β : KV k s, α.2 ≠ β.2 →
        eAB (H ∪ (range ℓ').biUnion fun t =>
            (Th (bl (I t) (NcstK k s N))).image (Sym2.map (f t)))
          (cellK part P α) (cellK part P β) = g α.1 β.1 := by
  obtain ⟨L, hL, hsum, hlen⟩ := excessK_decomp part P hs H hcover hdisjP hdiv hcs hP2
  set ℓ' := L.length
  set I : ℕ → MGK k s := fun t => L.getD t 0 with hI
  have hIrr : ∀ t < ℓ', (I t).Irreducible := fun t ht => by
    simp only [hI, List.getD_eq_getElem _ _ ht]
    exact hL _ (List.getElem_mem ht)
  have hℓ' : ℓ' ≤ ℓ := hlen.trans hℓ
  have hIN : ∀ t < ℓ', I t ≤ NcstK k s N := fun t ht => hN _ (hIrr t ht)
  have hsub : ∀ t < ℓ', bl (I t) (NcstK k s N) ⊆ bl 0 (NcstK k s N) := fun t ht =>
    bl_mono (fun _ => Nat.zero_le _) le_rfl
  set Y : ℕ → Finset (Sym2 W) := fun t => (Th (bl (I t) (NcstK k s N))).image (Sym2.map (f t))
  have hYJ : ∀ t < ℓ', Y t ⊆ (Th (bl 0 (NcstK k s N))).image (Sym2.map (f t)) := fun t ht =>
    image_subset_image (Th_mono (hsub t ht))
  have hYd : ((range ℓ' : Finset ℕ) : Set ℕ).PairwiseDisjoint Y := by
    intro t ht t' ht' hne
    have ht := mem_range.1 (mem_coe.1 ht)
    have ht' := mem_range.1 (mem_coe.1 ht')
    exact (hJd t (by omega) t' (by omega) hne).mono (hYJ t ht) (hYJ t' ht')
  have hHY : Disjoint H ((range ℓ').biUnion Y) := by
    rw [disjoint_biUnion_right]
    intro t ht
    have ht := mem_range.1 ht
    exact (hHJ t (by omega)).mono_right (hYJ t ht)
  refine ⟨ℓ', hℓ', I, hIrr, fun i₁ i₂ => pminK part P H i₁ i₂ +
    ∑ t ∈ range ℓ', (Epart (mult (bl (I t) (NcstK k s N))) i₁ i₂ + N), fun α β hc => ?_⟩
  rw [eAB_union hHY, eAB_biUnion hYd, eAB_eq_excessK part P H hc]
  have hpiece : ∀ t ∈ range ℓ', eAB (Y t) (cellK part P α) (cellK part P β) + (I t).val α β =
      Epart (mult (bl (I t) (NcstK k s N))) α.1 β.1 + N := by
    intro t ht
    have ht := mem_range.1 ht
    rw [eAB_J (ord_bl 0 (NcstK k s N)) (hf t (by omega)) hcell (hsub t ht) hc, val_mult_bl,
      val_NcstK_sub hc]
    have hle : (I t).val α β ≤ N := by
      have := MGK.val_le (hIN t ht) α β
      have h2 : (NcstK k s N).val α β ≤ N := by
        unfold MGK.val NcstK; split_ifs <;> omega
      omega
    omega
  have hsumv : ∑ t ∈ range ℓ', (I t).val α β = (excessK part P k H).val α β := by
    rw [← MGK.val_sum, show ∑ t ∈ range ℓ', I t = L.sum from MGK.sum_range_getD L, hsum]
  have htot : ∑ t ∈ range ℓ', eAB (Y t) (cellK part P α) (cellK part P β) +
      (excessK part P k H).val α β =
        ∑ t ∈ range ℓ', (Epart (mult (bl (I t) (NcstK k s N))) α.1 β.1 + N) := by
    rw [← hsumv, ← sum_add_distrib]
    exact sum_congr rfl hpiece
  show _ = pminK part P H α.1 β.1 +
    ∑ t ∈ range ℓ', (Epart (mult (bl (I t) (NcstK k s N))) α.1 β.1 + N)
  omega

end ThK

/-- A unit: a core with absorbers, one of which absorbs the core. -/
theorem hasKDecomp_unit {r : ℕ} {K : Finset (Sym2 W)} {A : ℕ → Finset (Sym2 W)} {M t₀ : ℕ}
    (ht₀ : t₀ < M) (hA : ∀ t < M, HasKDecomp r (A t))
    (hAd : ∀ t < M, ∀ t' < M, t ≠ t' → Disjoint (A t) (A t'))
    (hKA : ∀ t < M, Disjoint K (A t)) (hK : HasKDecomp r (A t₀ ∪ K)) :
    HasKDecomp r (K ∪ (range M).biUnion A) := by
  classical
  have hset : K ∪ (range M).biUnion A = (A t₀ ∪ K) ∪ ((range M).erase t₀).biUnion A := by
    ext e
    simp only [mem_union, mem_biUnion, mem_range, mem_erase]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · exact Or.inl (Or.inr h)
      · by_cases htt : t = t₀
        · subst htt; exact Or.inl (Or.inl h)
        · exact Or.inr ⟨t, ⟨htt, ht⟩, h⟩
    · rintro ((h | h) | ⟨t, ⟨-, ht⟩, h⟩)
      · exact Or.inr ⟨t₀, ht₀, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, ht, h⟩
  rw [hset]
  refine HasKDecomp.union hK (HasKDecomp.biUnion (fun t ht => hA t
    (mem_range.1 (mem_erase.1 ht).2)) fun t ht t' ht' hne => hAd t
    (mem_range.1 (mem_erase.1 ht).2) t' (mem_range.1 (mem_erase.1 ht').2) hne) ?_
  rw [disjoint_biUnion_right]
  intro t ht
  obtain ⟨htt, ht⟩ := mem_erase.1 ht
  exact disjoint_union_left.2 ⟨hAd t₀ ht₀ t (mem_range.1 ht) (Ne.symm htt),
    hKA t (mem_range.1 ht)⟩

/-- **Proposition 10.6, the decomposition.** -/
theorem hasKDecomp_sdiff_units {r ℓ ℓ' : ℕ} (hℓ' : ℓ' ≤ ℓ) (Q Y : ℕ → Finset (Sym2 W))
    (hQd : ∀ t < ℓ, ∀ t' < ℓ, t ≠ t' → Disjoint (Q t) (Q t'))
    (hYQ : ∀ t < ℓ', Y t ⊆ Q t)
    (hQ : ∀ t < ℓ, HasKDecomp r (Q t)) (hQY : ∀ t < ℓ', HasKDecomp r (Q t \ Y t)) :
    (range ℓ').biUnion Y ⊆ (range ℓ).biUnion Q ∧
      HasKDecomp r ((range ℓ).biUnion Q \ (range ℓ').biUnion Y) := by
  classical
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨t, ht, hz⟩ := mem_biUnion.1 hz
    have ht := mem_range.1 ht
    exact mem_biUnion.2 ⟨t, mem_range.2 (by omega), hYQ t ht hz⟩
  have hset : (range ℓ).biUnion Q \ (range ℓ').biUnion Y =
      (range ℓ).biUnion fun t => if t < ℓ' then Q t \ Y t else Q t := by
    ext z
    simp only [mem_sdiff, mem_biUnion, mem_range, not_exists, not_and]
    constructor
    · rintro ⟨⟨t, ht, hz⟩, hY⟩
      refine ⟨t, ht, ?_⟩
      split_ifs with h
      · exact mem_sdiff.2 ⟨hz, hY t h⟩
      · exact hz
    · rintro ⟨t, ht, hz⟩
      have hzQ : z ∈ Q t := by
        split_ifs at hz
        · exact (mem_sdiff.1 hz).1
        · exact hz
      refine ⟨⟨t, ht, hzQ⟩, fun t' ht' hzY => ?_⟩
      have htt : t' = t := by
        by_contra hne
        exact disjoint_left.1 (hQd t' (by omega) t ht hne) (hYQ t' ht' hzY) hzQ
      subst htt
      rw [if_pos ht'] at hz
      exact (mem_sdiff.1 hz).2 hzY
  rw [hset]
  refine HasKDecomp.biUnion (fun t ht => ?_) (fun t ht t' ht' hne => ?_)
  · have ht := mem_range.1 ht
    split_ifs with h
    · exact hQY t h
    · exact hQ t ht
  · have ht := mem_range.1 (mem_coe.1 ht)
    have ht' := mem_range.1 (mem_coe.1 ht')
    have hsub : ∀ u, (if u < ℓ' then Q u \ Y u else Q u) ⊆ Q u := fun u => by
      split_ifs
      · exact sdiff_subset
      · exact le_rfl
    exact (hQd t ht t' ht' hne).mono (hsub t) (hsub t')

end BKLOTGen.Bal
