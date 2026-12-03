/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Cor75Exists

/-!
# VortexPart (Section 7 of BKLOT for `nc` classes)

Re-statement for `part : W → Fin nc` of the class-dependent declarations of the `r = 3` files `BKLOT.Partition71`, `BKLOT.PartitionSeq`, `BKLOT.PartitionSeqDeg`; the class-free declarations are used from the required dependency.
-/

@[expose] public section

open Finset

namespace BKLOTGen.Vortex

variable {W : Type*} [Fintype W] [DecidableEq W] {nc : ℕ}

/-- The vertices of `U` in class `j`. -/
def cls (part : W → Fin nc) (U : Finset W) (j : Fin nc) : Finset W := U.filter fun w => part w = j

theorem cls_subset (part : W → Fin nc) (U : Finset W) (j : Fin nc) : cls part U j ⊆ U :=
  filter_subset _ _

theorem part_of_mem_cls {part : W → Fin nc} {U : Finset W} {j : Fin nc} {w : W}
    (h : w ∈ cls part U j) : part w = j := (mem_filter.1 h).2

/-- **Proposition 7.1 for `nc`-partite graphs, one level.** A set `U` with `N` vertices in each class
splits into `k` parts, each with the same number `(BKLOT.eqSizes N k)[i]` of vertices in every class, in
which every vertex `v ∈ U` has in each class its proportional share of neighbours up to `θN`. -/
theorem exists_kpartition (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin nc)
    (U : Finset W) {N k : ℕ} (hU : ∀ j, #(cls part U j) = N) (hk : 0 < k) (hkN : k ≤ N)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hroom : 2 * ((#U * 2 : ℕ) : ℝ) < (θ ^ 2 * ((N / k : ℕ) : ℝ) / 32) ^ 2) :
    ∃ P : ℕ → Finset W,
      (∀ i < k, P i ⊆ U) ∧ (∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i')) ∧
      (∀ a ∈ U, ∃ i < k, a ∈ P i) ∧
      (∀ i < k, ∀ j, #(cls part (P i) j) = (BKLOT.eqSizes N k).getD i 0) ∧
      ∀ i < k, ∀ j, ∀ v ∈ U, |(#((cls part (P i) j).filter (G.Adj v)) : ℝ) -
        #((cls part U j).filter (G.Adj v)) * #(cls part (P i) j) / N| ≤ θ * N := by
  classical
  have key : ∀ j : Fin nc, ∃ Ps : List (Finset W),
      List.Forall₂ (fun Q c => Q.card = c) Ps (BKLOT.eqSizes N k) ∧
      (∀ Q ∈ Ps, Q ⊆ cls part U j) ∧ (∀ a ∈ cls part U j, ∃ Q ∈ Ps, a ∈ Q) ∧
      Ps.Pairwise (fun Q Q' => Disjoint Q Q') ∧
      ∀ Q ∈ Ps, ∀ v ∈ U, |(#(Q.filter (G.Adj v)) : ℝ) -
        #((cls part U j).filter (G.Adj v)) * #Q / N| ≤ θ * N := by
    intro j
    have h := BKLOT.exists_degree_split G (cls part U j) U hk (by rw [hU j]; exact hkN) hθ0 hθ1
      (by rw [hU j]; exact hroom)
    rw [hU j] at h
    exact h
  choose Ps hsz hsub hcov hdisj hdeg using key
  have hlen : ∀ j, (Ps j).length = k := fun j => by
    rw [(hsz j).length_eq, BKLOT.eqSizes_length N hk]
  let P : ℕ → Finset W := fun i => univ.biUnion fun j => (Ps j).getD i ∅
  have hget : ∀ j, ∀ i < k, (Ps j).getD i ∅ ∈ Ps j := fun j i hi => by
    rw [List.getD_eq_getElem _ _ (by rw [hlen j]; exact hi)]
    exact List.getElem_mem _
  have hclsP : ∀ i < k, ∀ j, cls part (P i) j = (Ps j).getD i ∅ := by
    intro i hi j
    ext w
    simp only [cls, P, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j', hw⟩, hwj⟩
      have := part_of_mem_cls (hsub j' _ (hget j' i hi) hw)
      rw [this] at hwj
      rwa [← hwj]
    · intro hw
      exact ⟨⟨j, hw⟩, part_of_mem_cls (hsub j _ (hget j i hi) hw)⟩
  refine ⟨P, fun i hi => ?_, fun i hi i' hi' hne => ?_, fun a ha => ?_, fun i hi j => ?_,
    fun i hi j v hv => ?_⟩
  · intro w hw
    obtain ⟨j, -, hw⟩ := mem_biUnion.1 hw
    exact cls_subset part U j (hsub j _ (hget j i hi) hw)
  · refine disjoint_left.2 fun w hw hw' => ?_
    obtain ⟨j, -, hw⟩ := mem_biUnion.1 hw
    obtain ⟨j', -, hw'⟩ := mem_biUnion.1 hw'
    have h1 := part_of_mem_cls (hsub j _ (hget j i hi) hw)
    have h2 := part_of_mem_cls (hsub j' _ (hget j' i' hi') hw')
    rw [h1] at h2
    subst h2
    rw [List.getD_eq_getElem _ _ (by rw [hlen j]; exact hi)] at hw
    rw [List.getD_eq_getElem _ _ (by rw [hlen j]; exact hi')] at hw'
    have hpw := List.pairwise_iff_getElem.1 (hdisj j)
    rcases lt_or_gt_of_ne hne with h | h
    · exact disjoint_left.1 (hpw i i' _ _ h) hw hw'
    · exact disjoint_left.1 (hpw i' i _ _ h) hw' hw
  · have haj : a ∈ cls part U (part a) := mem_filter.2 ⟨ha, rfl⟩
    obtain ⟨Q, hQ, haQ⟩ := hcov _ a haj
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hQ
    have hik : i < k := hlen (part a) ▸ hi
    refine ⟨i, hik, mem_biUnion.2 ⟨part a, mem_univ _, ?_⟩⟩
    rwa [List.getD_eq_getElem _ _ hi]
  · rw [hclsP i hi j]
    have hik : i < (Ps j).length := by rw [hlen j]; exact hi
    have hik' : i < (BKLOT.eqSizes N k).length := by rw [BKLOT.eqSizes_length N hk]; exact hi
    rw [List.getD_eq_getElem _ _ hik, List.getD_eq_getElem _ _ hik']
    have := (hsz j).get hik hik'
    simpa using this
  · rw [hclsP i hi j]
    exact hdeg j _ (hget j i hi) v hv

theorem card_eq_mul_cls {part : W → Fin nc} {X : Finset W} {N : ℕ}
    (hX : ∀ j, #(cls part X j) = N) : #X = nc * N := by
  rw [card_eq_sum_card_fiberwise (f := part) (t := univ) (fun _ _ => mem_univ _)]
  simp only [cls] at hX
  simp [hX]

/-- **Partition sequences.** -/
theorem exists_partSeq (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin nc)
    {n k : ℕ} (hk : 2 ≤ k) (hn : ∀ j, #(cls part univ j) = n) (θ : ℕ → ℝ) :
    ∀ ℓ : ℕ, (∀ q < ℓ, 0 < θ q ∧ θ q ≤ 1) →
      (∀ q < ℓ, ∀ N : ℕ, (n : ℝ) / k ^ q - 2 ≤ N → (N : ℝ) ≤ n / k ^ q + 2 →
        2 * k ≤ N ∧ 2 * ((nc * N * 2 : ℕ) : ℝ) < (θ q ^ 2 * ((N / k : ℕ) : ℝ) / 32) ^ 2) →
      ∃ Pt : ℕ → ℕ → Finset W, Pt 0 0 = univ ∧
        (∀ q ≤ ℓ, ∀ i < k ^ q, ∃ N : ℕ, (∀ j, #(cls part (Pt q i) j) = N) ∧
          (n : ℝ) / k ^ q - 2 ≤ N ∧ (N : ℝ) ≤ n / k ^ q + 2) ∧
        ∀ q < ℓ, ∀ i < k ^ q,
          (∀ r < k, Pt (q + 1) (k * i + r) ⊆ Pt q i) ∧
          (∀ r < k, ∀ r' < k, r ≠ r' → Disjoint (Pt (q + 1) (k * i + r)) (Pt (q + 1) (k * i + r'))) ∧
          (∀ a ∈ Pt q i, ∃ r < k, a ∈ Pt (q + 1) (k * i + r)) ∧
          (∀ N, (∀ j, #(cls part (Pt q i) j) = N) →
            ∀ r < k, ∀ j, #(cls part (Pt (q + 1) (k * i + r)) j) = (BKLOT.eqSizes N k).getD r 0) ∧
          ∀ r < k, ∀ j, ∀ v ∈ Pt q i,
            |(#((cls part (Pt (q + 1) (k * i + r)) j).filter (G.Adj v)) : ℝ) -
              #((cls part (Pt q i) j).filter (G.Adj v)) * #(cls part (Pt (q + 1) (k * i + r)) j) /
                #(cls part (Pt q i) j)| ≤ θ q * #(cls part (Pt q i) j) := by
  classical
  have hk0 : 0 < k := by omega
  intro ℓ
  induction ℓ with
  | zero =>
    intro _ _
    refine ⟨fun _ _ => univ, rfl, fun q hq i hi => ?_, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
    obtain rfl : q = 0 := Nat.le_zero.1 hq
    exact ⟨n, hn, by simp, by simp⟩
  | succ ℓ ih =>
    intro hθ hroom
    obtain ⟨Pt, h0, hsize, hsplit⟩ := ih (fun q hq => hθ q (by omega))
      (fun q hq => hroom q (by omega))
    -- split every part of level `ℓ`
    have hex : ∀ i, ∃ C : ℕ → Finset W, i < k ^ ℓ →
        (∀ r < k, C r ⊆ Pt ℓ i) ∧ (∀ r < k, ∀ r' < k, r ≠ r' → Disjoint (C r) (C r')) ∧
        (∀ a ∈ Pt ℓ i, ∃ r < k, a ∈ C r) ∧
        (∀ N, (∀ j, #(cls part (Pt ℓ i) j) = N) → ∀ r < k, ∀ j,
          #(cls part (C r) j) = (BKLOT.eqSizes N k).getD r 0) ∧
        ∀ r < k, ∀ j, ∀ v ∈ Pt ℓ i,
          |(#((cls part (C r) j).filter (G.Adj v)) : ℝ) -
            #((cls part (Pt ℓ i) j).filter (G.Adj v)) * #(cls part (C r) j) /
              #(cls part (Pt ℓ i) j)| ≤ θ ℓ * #(cls part (Pt ℓ i) j) := by
      intro i
      by_cases hi : i < k ^ ℓ
      · obtain ⟨N, hN, hN1, hN2⟩ := hsize ℓ le_rfl i hi
        obtain ⟨h2k, hr⟩ := hroom ℓ (by omega) N hN1 hN2
        obtain ⟨C, hsub, hdisj, hcov, hsz, hdeg⟩ := exists_kpartition G part (Pt ℓ i) hN hk0
          (by omega) (hθ ℓ (by omega)).1 (hθ ℓ (by omega)).2
          (by rw [card_eq_mul_cls hN]; exact hr)
        refine ⟨C, fun _ => ⟨hsub, hdisj, hcov, fun N' hN' r hr' j => ?_, fun r hr' j v hv => ?_⟩⟩
        · have : N' = N := by rw [← hN' j, hN j]
          subst this
          exact hsz r hr' j
        · rw [hN j]
          exact hdeg r hr' j v hv
      · exact ⟨fun _ => ∅, fun h => absurd h hi⟩
    choose C hC using hex
    let Pt' : ℕ → ℕ → Finset W := fun q t => if q ≤ ℓ then Pt q t else C (t / k) (t % k)
    have hlow : ∀ q ≤ ℓ, Pt' q = Pt q := fun q hq => by
      funext t
      simp only [Pt', if_pos hq]
    have hnew : ∀ i r, r < k → Pt' (ℓ + 1) (k * i + r) = C i r := fun i r hr => by
      simp only [Pt', if_neg (by omega : ¬ ℓ + 1 ≤ ℓ)]
      have hm : (k * i + r) % k = r := by
        rw [Nat.add_comm, mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt hr, add_zero, hm]
    refine ⟨Pt', by rw [hlow 0 (Nat.zero_le _)]; exact h0, fun q hq i hi => ?_, fun q hq i hi => ?_⟩
    · rcases Nat.lt_or_ge q (ℓ + 1) with hq' | hq'
      · rw [hlow q (by omega)]
        exact hsize q (by omega) i hi
      · obtain rfl : q = ℓ + 1 := by omega
        -- the child `i = k (i / k) + i % k`
        have hik : i / k < k ^ ℓ := by
          rw [Nat.div_lt_iff_lt_mul hk0, ← pow_succ]
          exact hi
        have hrk : i % k < k := Nat.mod_lt _ hk0
        have hidx : Pt' (ℓ + 1) i = C (i / k) (i % k) := by
          simp only [Pt', if_neg (by omega : ¬ ℓ + 1 ≤ ℓ)]
        obtain ⟨N, hN, hN1, hN2⟩ := hsize ℓ le_rfl (i / k) hik
        refine ⟨(BKLOT.eqSizes N k).getD (i % k) 0, fun j => ?_, ?_⟩
        · rw [hidx]
          exact ((hC (i / k) hik).2.2.2.1 N hN (i % k) hrk j)
        · exact BKLOT.child_size_bounds hk hN1 hN2 (BKLOT.getD_eqSizes_mem hk0 hrk)
    · rcases Nat.lt_or_ge q ℓ with hq' | hq'
      · rw [hlow q (by omega), hlow (q + 1) (by omega)]
        exact hsplit q hq' i hi
      · obtain rfl : q = ℓ := by omega
        rw [hlow q le_rfl]
        obtain ⟨h1, h2, h3, h4, h5⟩ := hC i hi
        refine ⟨fun r hr => ?_, fun r hr r' hr' hne => ?_, fun a ha => ?_, fun N hN r hr j => ?_,
          fun r hr j v hv => ?_⟩
        · rw [hnew i r hr]; exact h1 r hr
        · rw [hnew i r hr, hnew i r' hr']; exact h2 r hr r' hr' hne
        · obtain ⟨r, hr, har⟩ := h3 a ha
          exact ⟨r, hr, by rw [hnew i r hr]; exact har⟩
        · rw [hnew i r hr]; exact h4 N hN r hr j
        · rw [hnew i r hr]; exact h5 r hr j v hv

/-- **Densities along a partition sequence.** -/
theorem partSeq_rd (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin nc)
    {n k ℓ : ℕ} (hk : 2 ≤ k) (θ : ℕ → ℝ) (hθ : ∀ q < ℓ, 0 < θ q ∧ θ q ≤ 1)
    (hroom : ∀ q < ℓ, ∀ N : ℕ, (n : ℝ) / k ^ q - 2 ≤ N → (N : ℝ) ≤ n / k ^ q + 2 → 2 * k ≤ N)
    (Pt : ℕ → ℕ → Finset W) (h0 : Pt 0 0 = univ)
    (hsize : ∀ q ≤ ℓ, ∀ i < k ^ q, ∃ N : ℕ, (∀ j, #(cls part (Pt q i) j) = N) ∧
      (n : ℝ) / k ^ q - 2 ≤ N ∧ (N : ℝ) ≤ n / k ^ q + 2)
    (hsub : ∀ q < ℓ, ∀ i < k ^ q, ∀ r < k, Pt (q + 1) (k * i + r) ⊆ Pt q i)
    (hsz : ∀ q < ℓ, ∀ i < k ^ q, ∀ N, (∀ j, #(cls part (Pt q i) j) = N) →
      ∀ r < k, ∀ j, #(cls part (Pt (q + 1) (k * i + r)) j) = (BKLOT.eqSizes N k).getD r 0)
    (hdeg : ∀ q < ℓ, ∀ i < k ^ q, ∀ r < k, ∀ j, ∀ v ∈ Pt q i,
      |(#((cls part (Pt (q + 1) (k * i + r)) j).filter (G.Adj v)) : ℝ) -
        #((cls part (Pt q i) j).filter (G.Adj v)) * #(cls part (Pt (q + 1) (k * i + r)) j) /
          #(cls part (Pt q i) j)| ≤ θ q * #(cls part (Pt q i) j)) :
    ∀ q ≤ ℓ, ∀ i < k ^ q, ∀ v ∈ Pt q i, ∀ j,
      |BKLOT.rd G v (cls part (Pt q i) j) - BKLOT.rd G v (cls part univ j)| ≤
        2 * k * ∑ p ∈ range q, θ p := by
  have hk0 : 0 < k := by omega
  intro q
  induction q with
  | zero =>
    intro _ i hi v _ j
    obtain rfl : i = 0 := by simpa using hi
    simp [h0]
  | succ q ih =>
    intro hq i hi v hv j
    obtain ⟨a, r, hr, rfl⟩ : ∃ a r, r < k ∧ i = k * a + r :=
      ⟨i / k, i % k, Nat.mod_lt _ hk0, (Nat.div_add_mod i k).symm⟩
    have ha : a < k ^ q := by
      have : k * a < k * k ^ q := by
        calc k * a ≤ k * a + r := Nat.le_add_right _ _
          _ < k ^ (q + 1) := hi
          _ = k * k ^ q := by rw [pow_succ, mul_comm]
      exact Nat.lt_of_mul_lt_mul_left this
    have hva : v ∈ Pt q a := hsub q (by omega) a ha r hr hv
    have hIH := ih (by omega) a ha v hva j
    obtain ⟨N, hN, hN1, hN2⟩ := hsize q (by omega) a ha
    have h2k := hroom q (by omega) N hN1 hN2
    have hc := hsz q (by omega) a ha N hN r hr j
    have hcN : N / k ≤ (BKLOT.eqSizes N k).getD r 0 := by
      rcases BKLOT.getD_eqSizes_mem (N := N) hk0 hr with h | h <;> rw [h]
      exact Nat.le_succ _
    have hNc : N ≤ 2 * k * (BKLOT.eqSizes N k).getD r 0 := by
      have h1 := Nat.div_add_mod N k
      have h2 := Nat.mod_lt N hk0
      have h3 : k * (N / k) ≤ k * (BKLOT.eqSizes N k).getD r 0 := Nat.mul_le_mul_left _ hcN
      nlinarith
    have hstep := BKLOT.ratio_step (dc := (#((cls part (Pt (q + 1) (k * a + r)) j).filter (G.Adj v)) : ℝ))
      (dX := (#((cls part (Pt q a) j).filter (G.Adj v)) : ℝ))
      (c := (#(cls part (Pt (q + 1) (k * a + r)) j) : ℝ)) (N := (#(cls part (Pt q a) j) : ℝ))
      (k := (k : ℝ)) (θ := θ q)
      (by rw [hc]; exact_mod_cast (Nat.div_pos (by omega) hk0).trans_le hcN)
      (by rw [hN j]; exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hk0)
      (by rw [hc, hN j]; exact_mod_cast hNc) (hdeg q (by omega) a ha r hr j v hva)
      (hθ q (by omega)).1.le
    rw [Finset.sum_range_succ, mul_add]
    unfold BKLOT.rd at hIH ⊢
    calc _ ≤ |(#((cls part (Pt (q + 1) (k * a + r)) j).filter (G.Adj v)) : ℝ) /
            #(cls part (Pt (q + 1) (k * a + r)) j) -
            (#((cls part (Pt q a) j).filter (G.Adj v)) : ℝ) / #(cls part (Pt q a) j)| +
          |(#((cls part (Pt q a) j).filter (G.Adj v)) : ℝ) / #(cls part (Pt q a) j) -
            (#((cls part univ j).filter (G.Adj v)) : ℝ) / #(cls part univ j)| := abs_sub_le _ _ _
      _ ≤ 2 * k * θ q + 2 * k * ∑ p ∈ range q, θ p := add_le_add hstep hIH
      _ = _ := by ring

end BKLOTGen.Vortex
