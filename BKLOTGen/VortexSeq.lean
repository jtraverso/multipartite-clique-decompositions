/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.VortexPart

/-!
# VortexSeq (Section 7 of BKLOT for `nc` classes)

Re-statement for `part : W → Fin nc` of the class-dependent declarations of the `r = 3` files `BKLOT.PartitionSeqMain`, `BKLOT.PartSeqStruct`, `BKLOT.PartSeqChild`; the class-free declarations are used from the required dependency.
-/

@[expose] public section

open Finset

namespace BKLOTGen.Vortex

/-- The size conditions of a level hold for the schedule when the bottom parts are large. -/
theorem room_thetaSched {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {nc n k ℓ q N : ℕ} (hnc : 1 ≤ nc) (hk : 16 ≤ k)
    (hq : q < ℓ) (hbig : 2 ^ 25 * ((nc : ℝ) * (k : ℝ) ^ 6) / α ^ 4 ≤ (n : ℝ) / k ^ ℓ)
    (hN1 : (n : ℝ) / k ^ q - 2 ≤ N) (hN2 : (N : ℝ) ≤ n / k ^ q + 2) :
    2 * k ≤ N ∧
      2 * ((nc * N * 2 : ℕ) : ℝ) < (BKLOT.thetaSched α k ℓ q ^ 2 * ((N / k : ℕ) : ℝ) / 32) ^ 2 := by
  have hkR : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨d, rfl⟩ : ∃ d, ℓ = q + (d + 1) := ⟨ℓ - q - 1, by omega⟩
  set x : ℝ := (n : ℝ) / k ^ q with hx
  -- `x ≥ M k^{d+1}` and `k^{d+1} ≥ 16^{d+1}`
  have hxM : 2 ^ 25 * ((nc : ℝ) * (k : ℝ) ^ 6) / α ^ 4 * (k : ℝ) ^ (d + 1) ≤ x := by
    have e : x = (n : ℝ) / k ^ (q + (d + 1)) * (k : ℝ) ^ (d + 1) := by
      rw [hx, pow_add]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hbig (by positivity)
  have h16 : (16 : ℝ) ^ (d + 1) ≤ (k : ℝ) ^ (d + 1) := pow_le_pow_left₀ (by norm_num) hkR _
  have hM16 : (2 : ℝ) ^ 25 * ((nc : ℝ) * (k : ℝ) ^ 6) / α ^ 4 * 16 ^ (d + 1) ≤ x :=
    le_trans (mul_le_mul_of_nonneg_left h16 (by positivity)) hxM
  have hθ4 : BKLOT.thetaSched α k (q + (d + 1)) q ^ 4 * 16 ^ (d + 1) = (α / (4 * k)) ^ 4 := by
    unfold BKLOT.thetaSched
    rw [show q + (d + 1) - q = d + 1 by omega, mul_pow, ← pow_mul, mul_assoc]
    have e : ((1 : ℝ) / 2) ^ ((d + 1) * 4) * 16 ^ (d + 1) = 1 := by
      rw [mul_comm (d + 1) 4, pow_mul, ← mul_pow]
      norm_num
    rw [e, mul_one]
  -- `θ⁴ x ≥ 2^17 k²`
  have hθx : 2 ^ 17 * ((nc : ℝ) * (k : ℝ) ^ 2) ≤ BKLOT.thetaSched α k (q + (d + 1)) q ^ 4 * x := by
    have h1 := mul_le_mul_of_nonneg_left hM16
      (by positivity : (0 : ℝ) ≤ BKLOT.thetaSched α k (q + (d + 1)) q ^ 4)
    have h2 : BKLOT.thetaSched α k (q + (d + 1)) q ^ 4 * (2 ^ 25 * ((nc : ℝ) * (k : ℝ) ^ 6) / α ^ 4 * 16 ^ (d + 1)) =
        2 ^ 17 * ((nc : ℝ) * (k : ℝ) ^ 2) := by
      rw [show BKLOT.thetaSched α k (q + (d + 1)) q ^ 4 * (2 ^ 25 * ((nc : ℝ) * (k : ℝ) ^ 6) / α ^ 4 * 16 ^ (d + 1)) =
        (BKLOT.thetaSched α k (q + (d + 1)) q ^ 4 * 16 ^ (d + 1)) * (2 ^ 25 * ((nc : ℝ) * (k : ℝ) ^ 6) / α ^ 4) by ring,
        hθ4]
      field_simp
      ring
    linarith
  -- `x` is large
  have hncR : (1 : ℝ) ≤ nc := by exact_mod_cast hnc
  have hxbig : 2 ^ 25 * (k : ℝ) ^ 6 ≤ x := by
    have hk6p : (0 : ℝ) < (k : ℝ) ^ 6 := pow_pos hk0 6
    have h0 : (2 : ℝ) ^ 25 * (k : ℝ) ^ 6 ≤ 2 ^ 25 * ((nc : ℝ) * (k : ℝ) ^ 6) := by nlinarith
    have h1 : (2 : ℝ) ^ 25 * ((nc : ℝ) * (k : ℝ) ^ 6) ≤
        2 ^ 25 * ((nc : ℝ) * (k : ℝ) ^ 6) / α ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      have : α ^ 4 ≤ 1 := pow_le_one₀ hα.le hα1
      have : (0 : ℝ) ≤ 2 ^ 25 * ((nc : ℝ) * (k : ℝ) ^ 6) := by positivity
      nlinarith
    have h2 : (1 : ℝ) ≤ 16 ^ (d + 1) := one_le_pow₀ (by norm_num)
    have h3 : (0 : ℝ) ≤ 2 ^ 25 * ((nc : ℝ) * (k : ℝ) ^ 6) / α ^ 4 := by positivity
    nlinarith [hM16, h1, h2]
  have hk6 : 16 * (k : ℝ) ≤ (k : ℝ) ^ 6 := by
    have h5 : (16 : ℝ) ≤ k ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hkR 5)
    calc 16 * (k : ℝ) ≤ k ^ 5 * k := by nlinarith
      _ = k ^ 6 := by ring
  have hxk : 8 * (k : ℝ) + 8 ≤ x := by nlinarith
  have hNR : (2 : ℝ) * k ≤ N := by linarith
  refine ⟨by exact_mod_cast hNR, ?_⟩
  -- `⌊N/k⌋ ≥ x/(2k)` and `N ≤ 2x`
  have hfl : x / (2 * k) ≤ ((N / k : ℕ) : ℝ) := by
    have := Nat.lt_mul_div_succ N (by omega : 0 < k)
    have h : (N : ℝ) < k * ((N / k : ℕ) + 1) := by exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hN2x : (N : ℝ) ≤ 2 * x := by linarith
  set θ := BKLOT.thetaSched α k (q + (d + 1)) q
  have hθ0 : 0 < θ := BKLOT.thetaSched_pos hα (by omega) _ _
  have hx0 : 0 < x := by linarith
  have hfl0 : 0 ≤ x / (2 * k) := by positivity
  have key : (θ ^ 2 * (x / (2 * k)) / 32) ^ 2 ≤ (θ ^ 2 * ((N / k : ℕ) : ℝ) / 32) ^ 2 := by
    gcongr
  refine lt_of_lt_of_le ?_ key
  push_cast
  have e : (θ ^ 2 * (x / (2 * k)) / 32) ^ 2 = θ ^ 4 * x * x / (4096 * k ^ 2) := by
    field_simp
    ring
  rw [e, lt_div_iff₀ (by positivity)]
  have hncN : (nc : ℝ) * N ≤ nc * (2 * x) := mul_le_mul_of_nonneg_left hN2x (by linarith)
  have hK : (0 : ℝ) < 4096 * k ^ 2 := by positivity
  have h1 : 2 * ((nc : ℝ) * N * 2) * (4096 * k ^ 2) ≤ 8 * (nc * x) * (4096 * k ^ 2) := by
    have : 2 * ((nc : ℝ) * N * 2) ≤ 8 * (nc * x) := by linarith
    exact mul_le_mul_of_nonneg_right this hK.le
  have hncx : (0 : ℝ) < nc * x := by positivity
  have h2 : 8 * (nc * x) * (4096 * k ^ 2) < 2 ^ 17 * ((nc : ℝ) * k ^ 2) * x := by
    have : 8 * (nc * x) * (4096 * k ^ 2) = 2 ^ 15 * ((nc : ℝ) * k ^ 2) * x := by ring
    rw [this]
    have : (0 : ℝ) < (nc : ℝ) * k ^ 2 * x := by positivity
    nlinarith
  have h3 : 2 ^ 17 * ((nc : ℝ) * k ^ 2) * x ≤ θ ^ 4 * x * x :=
    mul_le_mul_of_nonneg_right hθx hx0.le
  linarith

variable {W : Type*} [Fintype W] [DecidableEq W] {nc : ℕ}

/-- **Lemma 7.2 for `nc`-partite graphs.** -/
theorem exists_partSeq_main (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin nc)
    {n k ℓ : ℕ} (hk : 16 ≤ k) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hn : ∀ j, #(cls part univ j) = n) (hnc : 1 ≤ nc)
    (hbig : 2 ^ 25 * ((nc : ℝ) * (k : ℝ) ^ 6) / α ^ 4 ≤ (n : ℝ) / k ^ ℓ) :
    ∃ Pt : ℕ → ℕ → Finset W, Pt 0 0 = univ ∧
      (∀ q ≤ ℓ, ∀ i < k ^ q, ∃ N : ℕ, (∀ j, #(cls part (Pt q i) j) = N) ∧
        (n : ℝ) / k ^ q - 2 ≤ N ∧ (N : ℝ) ≤ n / k ^ q + 2) ∧
      (∀ q < ℓ, ∀ i < k ^ q,
        (∀ r < k, Pt (q + 1) (k * i + r) ⊆ Pt q i) ∧
        (∀ r < k, ∀ r' < k, r ≠ r' → Disjoint (Pt (q + 1) (k * i + r)) (Pt (q + 1) (k * i + r'))) ∧
        (∀ a ∈ Pt q i, ∃ r < k, a ∈ Pt (q + 1) (k * i + r)) ∧
        (∀ N, (∀ j, #(cls part (Pt q i) j) = N) →
          ∀ r < k, ∀ j, #(cls part (Pt (q + 1) (k * i + r)) j) = (BKLOT.eqSizes N k).getD r 0)) ∧
      ∀ q ≤ ℓ, ∀ i < k ^ q, ∀ v ∈ Pt q i, ∀ j,
        |BKLOT.rd G v (cls part (Pt q i) j) - BKLOT.rd G v (cls part univ j)| ≤ α / 2 := by
  have hk0 : 0 < k := by omega
  have hroom := fun q (hq : q < ℓ) N h1 h2 => room_thetaSched (N := N) hα hα1 hnc hk hq hbig h1 h2
  obtain ⟨Pt, h0, hsize, hsplit⟩ := exists_partSeq G part (by omega : 2 ≤ k) hn
    (BKLOT.thetaSched α k ℓ) ℓ
    (fun q _ => ⟨BKLOT.thetaSched_pos hα hk0 _ _, BKLOT.thetaSched_le_one hα hα1 (by omega) _ _⟩) hroom
  have hrd := partSeq_rd G part (by omega : 2 ≤ k) (BKLOT.thetaSched α k ℓ)
    (fun q _ => ⟨BKLOT.thetaSched_pos hα hk0 _ _, BKLOT.thetaSched_le_one hα hα1 (by omega) _ _⟩)
    (fun q hq N h1 h2 => (hroom q hq N h1 h2).1) Pt h0 hsize
    (fun q hq i hi => (hsplit q hq i hi).1) (fun q hq i hi => (hsplit q hq i hi).2.2.2.1)
    (fun q hq i hi => (hsplit q hq i hi).2.2.2.2)
  refine ⟨Pt, h0, hsize, fun q hq i hi => ⟨(hsplit q hq i hi).1, (hsplit q hq i hi).2.1,
    (hsplit q hq i hi).2.2.1, (hsplit q hq i hi).2.2.2.1⟩, fun q hq i hi v hv j => ?_⟩
  exact (hrd q hq i hi v hv j).trans (BKLOT.sum_thetaSched hα hk0 hq)

/-- **Lemma 7.2 for `nc`-partite graphs, with the densities into the children.** -/
theorem exists_partSeq_full (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin nc)
    {n k ℓ : ℕ} (hk : 16 ≤ k) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hn : ∀ j, #(cls part univ j) = n) (hnc : 1 ≤ nc)
    (hbig : 2 ^ 25 * ((nc : ℝ) * (k : ℝ) ^ 6) / α ^ 4 ≤ (n : ℝ) / k ^ ℓ) :
    ∃ Pt : ℕ → ℕ → Finset W, Pt 0 0 = univ ∧
      (∀ q ≤ ℓ, ∀ i < k ^ q, ∃ N : ℕ, (∀ j, #(cls part (Pt q i) j) = N) ∧
        (n : ℝ) / k ^ q - 2 ≤ N ∧ (N : ℝ) ≤ n / k ^ q + 2) ∧
      (∀ q ≤ ℓ, (∀ i < k ^ q, ∀ i' < k ^ q, i ≠ i' → Disjoint (Pt q i) (Pt q i')) ∧
        ∀ v, ∃ i < k ^ q, v ∈ Pt q i) ∧
      (∀ q < ℓ, ∀ i < k ^ q,
        (∀ r < k, Pt (q + 1) (k * i + r) ⊆ Pt q i) ∧
        (∀ r < k, ∀ r' < k, r ≠ r' → Disjoint (Pt (q + 1) (k * i + r)) (Pt (q + 1) (k * i + r'))) ∧
        (∀ a ∈ Pt q i, ∃ r < k, a ∈ Pt (q + 1) (k * i + r)) ∧
        (∀ N, (∀ j, #(cls part (Pt q i) j) = N) →
          ∀ r < k, ∀ j, #(cls part (Pt (q + 1) (k * i + r)) j) = (BKLOT.eqSizes N k).getD r 0) ∧
        ∀ r < k, ∀ v ∈ Pt q i, ∀ j,
          |BKLOT.rd G v (cls part (Pt (q + 1) (k * i + r)) j) - BKLOT.rd G v (cls part univ j)| ≤ α / 2) ∧
      ∀ q ≤ ℓ, ∀ i < k ^ q, ∀ v ∈ Pt q i, ∀ j,
        |BKLOT.rd G v (cls part (Pt q i) j) - BKLOT.rd G v (cls part univ j)| ≤ α / 2 := by
  have hk0 : 0 < k := by omega
  have hroom := fun q (hq : q < ℓ) N h1 h2 => room_thetaSched (N := N) hα hα1 hnc hk hq hbig h1 h2
  obtain ⟨Pt, h0, hsize, hsplit⟩ := exists_partSeq G part (by omega : 2 ≤ k) hn
    (BKLOT.thetaSched α k ℓ) ℓ
    (fun q _ => ⟨BKLOT.thetaSched_pos hα hk0 _ _, BKLOT.thetaSched_le_one hα hα1 (by omega) _ _⟩) hroom
  have hθ := fun q (_ : q < ℓ) => (⟨BKLOT.thetaSched_pos hα hk0 ℓ q, BKLOT.thetaSched_le_one hα hα1
    (by omega) ℓ q⟩ : 0 < BKLOT.thetaSched α k ℓ q ∧ BKLOT.thetaSched α k ℓ q ≤ 1)
  have hrd := partSeq_rd G part (by omega : 2 ≤ k) (BKLOT.thetaSched α k ℓ) hθ
    (fun q hq N h1 h2 => (hroom q hq N h1 h2).1) Pt h0 hsize
    (fun q hq i hi => (hsplit q hq i hi).1) (fun q hq i hi => (hsplit q hq i hi).2.2.2.1)
    (fun q hq i hi => (hsplit q hq i hi).2.2.2.2)
  have hlev := BKLOT.partSeq_levels hk0 h0 (fun q hq i hi => (hsplit q hq i hi).1)
    (fun q hq i hi => (hsplit q hq i hi).2.1) (fun q hq i hi => (hsplit q hq i hi).2.2.1)
  refine ⟨Pt, h0, hsize, hlev, fun q hq i hi => ⟨(hsplit q hq i hi).1, (hsplit q hq i hi).2.1,
    (hsplit q hq i hi).2.2.1, (hsplit q hq i hi).2.2.2.1, fun r hr v hv j => ?_⟩,
    fun q hq i hi v hv j => (hrd q hq i hi v hv j).trans (BKLOT.sum_thetaSched hα hk0 hq)⟩
  -- one more refinement step from the parent
  obtain ⟨N, hN, hN1, hN2⟩ := hsize q hq.le i hi
  have h2k := (hroom q hq N hN1 hN2).1
  have hc := (hsplit q hq i hi).2.2.2.1 N hN r hr j
  have hcN : N / k ≤ (BKLOT.eqSizes N k).getD r 0 := by
    rcases BKLOT.getD_eqSizes_mem (N := N) hk0 hr with h | h <;> rw [h]
    exact Nat.le_succ _
  have hNc : N ≤ 2 * k * (BKLOT.eqSizes N k).getD r 0 := by
    have h1 := Nat.div_add_mod N k
    have h2 := Nat.mod_lt N hk0
    have h3 : k * (N / k) ≤ k * (BKLOT.eqSizes N k).getD r 0 := Nat.mul_le_mul_left _ hcN
    nlinarith
  have hstep := BKLOT.ratio_step (dc := (#((cls part (Pt (q + 1) (k * i + r)) j).filter (G.Adj v)) : ℝ))
    (dX := (#((cls part (Pt q i) j).filter (G.Adj v)) : ℝ))
    (c := (#(cls part (Pt (q + 1) (k * i + r)) j) : ℝ)) (N := (#(cls part (Pt q i) j) : ℝ))
    (k := (k : ℝ)) (θ := BKLOT.thetaSched α k ℓ q)
    (by rw [hc]; exact_mod_cast (Nat.div_pos (by omega) hk0).trans_le hcN)
    (by rw [hN j]; exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hk0)
    (by rw [hc, hN j]; exact_mod_cast hNc) ((hsplit q hq i hi).2.2.2.2 r hr j v hv)
    (hθ q hq).1.le
  have hpar := hrd q hq.le i hi v hv j
  have hsum := BKLOT.sum_thetaSched hα hk0 (q := q + 1) (ℓ := ℓ) (by omega)
  rw [sum_range_succ, mul_add] at hsum
  unfold BKLOT.rd at hpar ⊢
  calc _ ≤ |(#((cls part (Pt (q + 1) (k * i + r)) j).filter (G.Adj v)) : ℝ) /
          #(cls part (Pt (q + 1) (k * i + r)) j) -
          (#((cls part (Pt q i) j).filter (G.Adj v)) : ℝ) / #(cls part (Pt q i) j)| +
        |(#((cls part (Pt q i) j).filter (G.Adj v)) : ℝ) / #(cls part (Pt q i) j) -
          (#((cls part univ j).filter (G.Adj v)) : ℝ) / #(cls part univ j)| := abs_sub_le _ _ _
    _ ≤ 2 * k * BKLOT.thetaSched α k ℓ q + 2 * k * ∑ p ∈ range q, BKLOT.thetaSched α k ℓ p :=
        add_le_add hstep hpar
    _ ≤ α / 2 := by linarith

end BKLOTGen.Vortex
