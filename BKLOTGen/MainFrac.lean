/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.FATMain
public import BKLOTGen.MainKr
public import MontgomerySolution

/-!
# Corollary 1.6, Theorem 1.2 (ii) and Theorem 1.4 for `K_r`, unconditionally

* `approxThresholdLE_of_frac'`: fractional ⇒ approximate (`FA.approxThresholdLE_of_frac`);
* `corollary_1_6'`: Corollary 1.6 for `r ≥ 3` above `1 - 1/(16 r)`;
* `fracThresholdLE_montgomery`: Montgomery's theorem (registered entry
  `jtraverso/montgomery-fractional-clique-decompositions`, `Montgomery2016.theorem_1_1`) gives
  `δ̂*_{K_r} ≤ 1 - 1/(10⁶ r³)`;
* `theorem_1_2_ii'`: `Cor16 r (1 - 1/(10⁶ r³))` for `r ≥ 3`;
* `theorem_1_4'`: completion of `r - 2` mutually orthogonal partial Latin squares with usage
  below `9/(10⁷ r³)`.
-/

@[expose] public section

open Finset

namespace BKLOTGen

/-- **Theorem 1.5 (fractional ⇒ approximate)** in threshold form. -/
theorem approxThresholdLE_of_frac' {r : ℕ} (hr : 3 ≤ r) {δ : ℝ} (h : FracThresholdLE r δ)
    {η : ℝ} (hη : 0 < η) : ApproxThresholdLE r η δ :=
  FA.approxThresholdLE_of_frac hr h hη

/-- **Corollary 1.6** for `K_r`, `r ≥ 3`, above `1 - 1/(16 r)`. -/
theorem corollary_1_6' {r : ℕ} (hr : 3 ≤ r) {δ : ℝ} (hδ : 1 - 1 / (16 * (r : ℝ)) ≤ δ)
    (h : FracThresholdLE r δ) : Cor16 r δ :=
  cor16_of_approxKr hr hδ fun _ hη => FA.approxThresholdLE_of_frac hr h hη

/-- **Montgomery**: `δ̂*_{K_r} ≤ 1 - 1/(10⁶ r³)` for `r ≥ 3`. -/
theorem fracThresholdLE_montgomery {r : ℕ} (hr : 3 ≤ r) :
    FracThresholdLE r (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) := by
  intro ε hε
  refine ⟨0, fun W _ _ G _ part n _ hD => ?_⟩
  obtain ⟨hp, hdiv, hn, hdeg⟩ := hD
  obtain ⟨w, hw⟩ := Montgomery2016.theorem_1_1 r n hr G part hp hn hdiv (fun v j hj => by
    have h := hdeg v j hj
    have e : (#{u | part u = j ∧ G.Adj v u} : ℝ) = Montgomery2016.degTo G part v j := by
      unfold Montgomery2016.degTo
      congr 2
      ext u
      simp [and_comm]
    rw [e] at h
    have : (0 : ℝ) ≤ ε * n := by positivity
    nlinarith)
  exact ⟨w, hw.1, hw.2⟩

/-- **Theorem 1.2 (ii)** (with the `+ ε` of `Cor16`): for `r ≥ 3`, every large `K_r`-divisible
`r`-partite graph with parts of size `n` and minimum partite degree at least
`(1 - 1/(10⁶ r³) + ε) n` has a `K_r`-decomposition. -/
theorem theorem_1_2_ii' {r : ℕ} (hr : 3 ≤ r) : Cor16 r (1 - 1 / (10 ^ 6 * (r : ℝ) ^ 3)) :=
  corollary_1_6' hr (one_sub_le_of_le (by
    have : (3 : ℝ) ≤ r := by exact_mod_cast hr
    linarith)) (fracThresholdLE_montgomery hr)

/-- **Theorem 1.4** for `r = k + 2 ≥ 3`: `r - 2` mutually orthogonal partial Latin squares with
usage below `9/(10⁷ r³)` can be completed. -/
theorem theorem_1_4' {k : ℕ} (hk : 1 ≤ k) :
    MOLSCompletable k (9 / (10 ^ 7 * ((k : ℝ) + 2) ^ 3)) :=
  theorem_1_4_of_approx' hk fun _ hη => FA.approxThresholdLE_of_frac (by omega)
    (by
      have := fracThresholdLE_montgomery (r := k + 2) (by omega)
      push_cast at this
      exact this) hη

end BKLOTGen
