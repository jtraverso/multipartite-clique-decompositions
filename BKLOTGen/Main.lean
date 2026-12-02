/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.MOLS
public import BKLOTGen.Three

/-!
# Theorem 1.4 and Corollary 3.2 for every `r = k + 2`

`molsCompletable_of_cor16'`: if `α ≥ 1`, `(k + 1) α c + 1/α ≤ 1` and `α c ≤ 1 - δ`, then
`Cor16 (k + 2) δ` gives `MOLSCompletable k c`. The threshold for the greedy step is
`θ = ⌈α (c - ε) n⌉`; vertices of usage `≥ θ` are avoided (at most `n/α` of them in each part),
and every completed vertex has usage at most `θ`, so the complement has minimum partite degree at
least `n - θ ≥ (δ + α ε / 2) n` for large `n`.
-/

@[expose] public section

open SimpleGraph Finset

namespace BKLOTGen

variable {k : ℕ}

lemma usage_nonneg_bound {n : ℕ} {L : Fin k → Fin n → Fin n → Option (Fin n)} {b : ℝ}
    (hU : MOLSUsageLE L b) (hn : 1 ≤ n) : 0 ≤ b :=
  (Nat.cast_nonneg _).trans (hU.1 ⟨0, hn⟩)

lemma molsCompletable_of_nonpos {c : ℝ} (hc : c ≤ 0) : MOLSCompletable k c := by
  intro ε hε
  refine ⟨1, fun n hn L _ hU => ?_⟩
  have h0 := usage_nonneg_bound hU hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

lemma fullMolsCompletable_of_nonpos {c : ℝ} (hc : c ≤ 0) : FullMOLSCompletable k c := by
  intro ε hε
  refine ⟨1, fun n hn L _ _ hU => ?_⟩
  have h0 := usage_nonneg_bound hU hn
  have : (0 : ℝ) < n := by exact_mod_cast hn
  nlinarith

/-- The count condition of the greedy step, from the real inequalities. -/
lemma count_real {k : ℕ} {α c ε : ℝ} {n θ : ℕ} {C : ℕ} (hα : 1 ≤ α) (hε : 0 < ε)
    (h1 : (k + 1) * α * c + 1 / α ≤ 1) (hX : 0 ≤ (c - ε) * n)
    (hθ1 : α * ((c - ε) * n) ≤ θ) (hθ2 : (θ : ℝ) < α * ((c - ε) * n) + 1) (hθ : 1 ≤ θ)
    (hC : (C : ℝ) ≤ n * ((c - ε) * n)) :
    C + θ * ((k + 1) * (θ - 1)) < θ * n := by
  have hα0 : 0 < α := by linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hT : (1 : ℝ) ≤ θ := by exact_mod_cast hθ
  have hXc : (c - ε) * n ≤ c * n := by nlinarith
  -- `|C| ≤ n X ≤ n θ / α`
  have hA : (C : ℝ) ≤ n * θ / α := by
    have : (c - ε) * n ≤ θ / α := by rw [le_div_iff₀ hα0]; linarith
    calc (C : ℝ) ≤ n * ((c - ε) * n) := hC
      _ ≤ n * (θ / α) := mul_le_mul_of_nonneg_left this hn0
      _ = n * θ / α := by ring
  -- `θ (k + 1) (θ - 1) < θ (k + 1) α c n`
  have hB : (θ : ℝ) * ((k + 1) * (θ - 1)) < θ * ((k + 1) * (α * c * n)) := by
    have h3 : (θ : ℝ) - 1 < α * c * n := by nlinarith
    have hk : (0 : ℝ) < k + 1 := by positivity
    have := mul_lt_mul_of_pos_left h3 hk
    exact mul_lt_mul_of_pos_left this (by linarith)
  have hD : n * θ / α + θ * ((k + 1) * (α * c * n)) ≤ (θ : ℝ) * n := by
    have hTn : (0 : ℝ) ≤ θ * n := by positivity
    have : n * θ / α + θ * ((k + 1) * (α * c * n)) =
        (θ : ℝ) * n * ((k + 1) * α * c + 1 / α) := by ring
    rw [this]
    calc (θ : ℝ) * n * ((k + 1) * α * c + 1 / α) ≤ θ * n * 1 :=
          mul_le_mul_of_nonneg_left h1 hTn
      _ = θ * n := mul_one _
  have hθnat : ((θ - 1 : ℕ) : ℝ) = θ - 1 := by rw [Nat.cast_sub hθ]; simp
  have : ((C + θ * ((k + 1) * (θ - 1)) : ℕ) : ℝ) < ((θ * n : ℕ) : ℝ) := by
    push_cast [hθnat]
    linarith
  exact_mod_cast this

/-- **Section 3.2** (Barber–Kühn–Lo–Osthus–Taylor): the greedy extension. -/
theorem molsCompletable_of_cor16' {α c δ : ℝ} (hα : 1 ≤ α)
    (h1 : (k + 1) * α * c + 1 / α ≤ 1) (h2 : α * c ≤ 1 - δ) (h : Cor16 (k + 2) δ) :
    MOLSCompletable k c := by
  intro ε hε
  have hα0 : 0 < α := by linarith
  obtain ⟨n₁, hn₁⟩ := h (α * ε / 2) (by positivity)
  refine ⟨n₁ + ⌈2 / (α * ε)⌉₊ + 1, fun n hn L hL hU => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hX : 0 ≤ (c - ε) * n := usage_nonneg_bound hU hn1
  set θ := ⌈α * ((c - ε) * n)⌉₊ with hθdef
  have hXα : 0 ≤ α * ((c - ε) * n) := by positivity
  have hθ1 : α * ((c - ε) * n) ≤ θ := Nat.le_ceil _
  have hθ2 : (θ : ℝ) < α * ((c - ε) * n) + 1 := Nat.ceil_lt_add_one hXα
  have huse0 : ∀ a x, use (cells L) (g₀ L) a x ≤ θ := by
    intro a x
    have h3 := use_init_le hU a x
    have : (use (cells L) (g₀ L) a x : ℝ) ≤ θ := by nlinarith
    exact_mod_cast this
  -- the completed partial cliques
  obtain ⟨g, hE, hA, hUg, htot⟩ : ∃ g, Ext (g₀ L) g ∧ Agree (cells L) g ∧
      (∀ a x, use (cells L) g a x ≤ θ) ∧ ∀ c ∈ cells L, ∀ a, (g c a).isSome := by
    by_cases hC : (cells L).Nonempty
    · obtain ⟨c₀, hc₀⟩ := hC
      have hθ : 1 ≤ θ := by
        have : 1 ≤ use (cells L) (g₀ L) (rowP k) c₀.1 :=
          card_pos.2 ⟨c₀, mem_filter.2 ⟨hc₀, g₀_row L c₀⟩⟩
        exact this.trans (huse0 _ _)
      have hcount := count_real (k := k) (C := #(cells L)) hα hε h1 hX hθ1 hθ2 hθ
        (card_cells_le hU)
      refine greedy (cells L) θ ?_ (g₀ L) (agree_init hL) huse0
      simpa using hcount
    · rw [not_nonempty_iff_eq_empty] at hC
      exact ⟨g₀ L, Ext.refl _, agree_init hL, huse0, by simp [hC]⟩
  refine finish hE hA htot hUg (δ' := δ + α * ε / 2) ?_ fun G _ hG =>
    hn₁ (Fin (k + 2) × Fin n) G Prod.fst n (by omega) hG
  -- degree bound
  have hn2 : 2 / (α * ε) ≤ n := by
    have := Nat.le_ceil (2 / (α * ε))
    have : (⌈2 / (α * ε)⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈2 / (α * ε)⌉₊ ≤ n)
    linarith
  have hn3 : 2 ≤ α * ε * n := by
    rw [div_le_iff₀ (by positivity)] at hn2; linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [mul_le_mul_of_nonneg_right h2 hn0]

/-- **Corollary 3.2**: `σ_r ≥ (1 - δ)/4` for `r = k + 2 ≥ 3`. -/
theorem corollary_3_2' (hk : 1 ≤ k) {δ : ℝ} (h : Cor16 (k + 2) δ) :
    MOLSCompletable k ((1 - δ) / 4) := by
  by_cases hδ : 1 < δ
  · exact molsCompletable_of_nonpos (by linarith)
  push_neg at hδ
  have hlow := cor16_lower (r := k + 2) (by omega) h
  push_cast at hlow
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h3 : 0 < (k : ℝ) + 2 + 1 := by positivity
  refine molsCompletable_of_cor16' (α := 2) (by norm_num) ?_ (by linarith) h
  -- `(k + 1)(1 - δ) ≤ 1` since `1 - δ ≤ 1/(k + 3)`
  have h4 : 1 - δ ≤ 1 / ((k : ℝ) + 2 + 1) := by linarith
  have h5 : ((k : ℝ) + 1) * (1 - δ) ≤ 1 := by
    rw [le_div_iff₀ h3] at h4
    nlinarith [sub_nonneg.2 hδ]
  linarith

/-- **Corollary 3.2, full cells**: if every cell is empty or full, `σ_r ≥ 1 - δ`. -/
theorem corollary_3_2_full' {δ : ℝ} (h : Cor16 (k + 2) δ) : FullMOLSCompletable k (1 - δ) := by
  intro ε hε
  obtain ⟨n₁, hn₁⟩ := h ε hε
  refine ⟨n₁ + 1, fun n hn L hL hF hU => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hX : 0 ≤ (1 - δ - ε) * n := usage_nonneg_bound hU hn1
  set θ := ⌊(1 - δ - ε) * n⌋₊ with hθdef
  have hθ : (θ : ℝ) ≤ (1 - δ - ε) * n := Nat.floor_le hX
  have huse : ∀ a x, use (cells L) (g₀ L) a x ≤ θ := fun a x =>
    Nat.le_floor (use_init_le hU a x)
  have htot : ∀ c ∈ cells L, ∀ a, (g₀ L c a).isSome := by
    intro c hc a
    simp only [cells, mem_filter, mem_univ, true_and] at hc
    obtain ⟨m, hm⟩ := hc
    rcases part_cases a with rfl | rfl | ⟨m', rfl⟩
    · simp [g₀_row]
    · simp [g₀_col]
    · rw [g₀_sym]; exact hF m m' _ _ hm
  refine finish (Ext.refl _) (agree_init hL) htot huse (δ' := δ + ε) ?_ fun G _ hG =>
    hn₁ (Fin (k + 2) × Fin n) G Prod.fst n (by omega) hG
  nlinarith

/-- **Theorem 1.4 from Theorem 1.2 (ii)**: `c_r = 9/(10⁷ r³)` for `r = k + 2`. -/
theorem theorem_1_4_of_cor16' (h : Cor16 (k + 2) (1 - 1 / (10 ^ 6 * ((k : ℝ) + 2) ^ 3))) :
    MOLSCompletable k (9 / (10 ^ 7 * ((k : ℝ) + 2) ^ 3)) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  set R : ℝ := (k : ℝ) + 2 with hR
  have hR2 : 2 ≤ R := by linarith
  have hR3 : 0 < R ^ 3 := by positivity
  refine molsCompletable_of_cor16' (α := 10 / 9) (by norm_num) ?_ ?_ h
  · have e : ((k : ℝ) + 1) * (10 / 9) * (9 / (10 ^ 7 * R ^ 3)) + 1 / (10 / 9) =
        (k + 1) / (10 ^ 6 * R ^ 3) + 9 / 10 := by ring
    rw [e]
    have : ((k : ℝ) + 1) / (10 ^ 6 * R ^ 3) ≤ 1 / 10 := by
      rw [div_le_iff₀ (by positivity)]
      have hR1 : (1 : ℝ) ≤ R ^ 2 := by nlinarith
      have : R ≤ R ^ 3 := by
        have := mul_le_mul_of_nonneg_left hR1 (by linarith : (0 : ℝ) ≤ R)
        nlinarith
      nlinarith
    linarith
  · apply le_of_eq
    ring

/-- **Theorem 1.4 for `r = 3`** above a fractional threshold. -/
theorem theorem_1_4_three' {δ : ℝ} (h : FracThresholdLE 3 δ) : MOLSCompletable 1 (1 - δ) := by
  have hF := corollary_3_2_full' (k := 1) (cor16_three h)
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := hF ε hε
  exact ⟨n₀, fun n hn L hL hU => hn₀ n hn L hL
    (fun m m' i j h => by rwa [Subsingleton.elim m' m]) hU⟩

/-- **Theorem 1.4 for `r = 3`, unconditional** (Allsop–Bowtell–Lesgourgues–Petrova bound). -/
theorem theorem_1_4_three_ablp' : MOLSCompletable 1 (231 / 1000 + 1 / 20000) := by
  have hF := corollary_3_2_full' (k := 1) cor16_three_ablp
  intro ε hε
  obtain ⟨n₀, hn₀⟩ := hF ε hε
  refine ⟨n₀, fun n hn L hL hU => hn₀ n hn L hL
    (fun m m' i j h => by rwa [Subsingleton.elim m' m]) ?_⟩
  convert hU using 2
  ring

end BKLOTGen
