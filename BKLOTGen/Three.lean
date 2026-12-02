/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Thresholds
public import BKLOT.Thm11

/-!
# Corollary 1.6 for triangles without the extra hypothesis `3/4 ≤ δ`

The registered entry `triangle-decompositions-tripartite` (PALOMAR-2026-11-01-000005, required at
a pinned commit) proves `BKLOT.cor16_of_fracThresholdLE : FracThresholdLE δ → 3/4 ≤ δ → Cor16 δ`.
The hypothesis `3/4 ≤ δ` follows from `FracThresholdLE δ` by Proposition 3.1 for `r = 3`
(`fracThreshold_lower`). The general-`r` notions at `r = 3` agree with the tripartite notions of
that entry.
-/

@[expose] public section

open SimpleGraph Finset

namespace BKLOTGen

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma fin3_other (p i : Fin 3) (h : i ≠ p) : i = p + 1 ∨ i = p - 1 := by
  revert p i; decide

lemma fin3_succ_ne (p : Fin 3) : p + 1 ≠ p := by revert p; decide

lemma fin3_pred_ne (p : Fin 3) : p - 1 ≠ p := by revert p; decide

lemma isKrDivisible_three_iff (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin 3) :
    IsKrDivisible G part ↔ ABLP.IsK3Divisible G part := by
  constructor
  · intro h v
    exact h v _ _ (fin3_succ_ne _) (fin3_pred_ne _)
  · intro h v i j hi hj
    have hv : degTo G part v (part v + 1) = degTo G part v (part v - 1) := h v
    rcases fin3_other _ _ hi with rfl | rfl <;> rcases fin3_other _ _ hj with rfl | rfl
    · rfl
    · exact hv
    · exact hv.symm
    · rfl

lemma isDenseDivisible_three_iff (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin 3)
    (n : ℕ) (δ : ℝ) : IsDenseDivisible G part n δ ↔ BKLOT.IsDenseDivisible G part n δ := by
  unfold IsDenseDivisible BKLOT.IsDenseDivisible
  rw [isKrDivisible_three_iff]
  rfl

/-- **Corollary 1.6 for `r = 3`**, with no hypothesis on `δ` besides the fractional threshold. -/
theorem cor16_three {δ : ℝ} (h : FracThresholdLE 3 δ) : Cor16 3 δ := by
  have hδ : 3 / 4 ≤ δ := by
    have := fracThreshold_lower (r := 3) le_rfl h
    norm_num at this; linarith
  have hB : BKLOT.FracThresholdLE δ := by
    intro ε hε
    obtain ⟨n₀, hn₀⟩ := h ε hε
    exact ⟨n₀, fun W _ _ G _ part n hn hD =>
      hn₀ W G part n hn ((isDenseDivisible_three_iff G part n _).2 hD)⟩
  have hC := BKLOT.cor16_of_fracThresholdLE hB hδ
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := hC ε hε
  exact ⟨n₀, fun W _ _ G _ part n hn hD =>
    hn₀ W G part n hn ((isDenseDivisible_three_iff G part n _).1 hD)⟩

/-- Corollary 1.6 for `r = 3` with the fractional bound of Allsop–Bowtell–Lesgourgues–Petrova. -/
theorem cor16_three_ablp : Cor16 3 (769 / 1000 - 1 / 20000) := by
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := BKLOT.cor16_ablp ε hε
  exact ⟨n₀, fun W _ _ G _ part n hn hD =>
    hn₀ W G part n hn ((isDenseDivisible_three_iff G part n _).1 hD)⟩

end BKLOTGen
