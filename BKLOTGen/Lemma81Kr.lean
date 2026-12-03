/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Lemma81KrCore
public import BKLOT.Lemma81

/-!
# Lemma 8.1 for `K_r` (`r = t + 1`) under `1 - 1/(16 r) ≤ δ`

Let `δ̂^η_{K_r} ≤ δ` (`ApproxThresholdLE (t+1) η δ`) for a suitable `η = η(t, ε, γ) > 0`, and
`1 - 1/(16 (t+1)) ≤ δ`. For `1/n ≪ α ≪ γ, ε`, every `(t+1)`-partite edge set `G` with parts of size
`n`, minimum partite degree at least `(δ + ε) n` and `|d(v, V_j) - d(v, V_j')| ≤ α n` contains `H`
with `Δ(H) ≤ γ n` such that `G - H` has a `K_{t+1}`-decomposition.

The proof replaces the regularity argument of the paper (Propositions 8.2–8.4, 8.8): a robust
random reserve `R` (`exists_reserve81Kr`) is set aside, a subgraph of small maximum degree is
removed to make the rest divisible (Proposition 8.9, `Vortex.exists_divisible_removal`), the rest is
approximately decomposed (`exists_approx_packingKr`), and the stars of the vertices of large
leftover degree are covered by cliques `{b} ∪ C` with `C` a `K_t` of the reserve
(`exists_star_families`, `core81Kr`).
-/

@[expose] public section

open Finset

namespace BKLOTGen.ResKr

-- the parameter bookkeeping is a long elaboration
set_option maxHeartbeats 4000000 in
/-- **Lemma 8.1 for `K_r`** (`r = t + 1 ≥ 3`, density `1 - 1/(16 r)`). -/
theorem lemma81Kr {t : ℕ} (ht : 2 ≤ t) {δ : ℝ} (hδ : 1 - 1 / (16 * ((t : ℝ) + 1)) ≤ δ)
    {ε γ : ℝ} (hε : 0 < ε) (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ (ApproxThresholdLE (t + 1) η δ →
    ∃ α : ℝ, 0 < α ∧ ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
      (part : W → Fin (t + 1)) (G : Finset (Sym2 W)) (n : ℕ), n₀ ≤ n →
      (∀ j, #(Vortex.cl part j) = n) → (∀ x y, s(x, y) ∈ G → part x ≠ part y) →
      (∀ v j j', j ≠ part v → j' ≠ part v →
        (Vortex.dcl part G v j : ℝ) ≤ Vortex.dcl part G v j' + α * n) →
      (∀ v j, j ≠ part v → (δ + ε) * n ≤ Vortex.dcl part G v j) →
      ∃ H ⊆ G, HasKDecomp (t + 1) (G \ H) ∧ ∀ v, (BKLOT.edeg H v : ℝ) ≤ γ * n) := by
  have hT2 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hT0 : (0 : ℝ) ≤ t := by positivity
  set κ : ℝ := min (min ε γ) (1 / 4) with hκ
  have hκ0 : 0 < κ := lt_min (lt_min hε hγ) (by norm_num)
  have hκε : κ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hκγ : κ ≤ γ := (min_le_left _ _).trans (min_le_right _ _)
  have hκ4 : κ ≤ 1 / 4 := min_le_right _ _
  set c₀ : ℝ := κ / (16 * ((t : ℝ) + 1)) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  have hc₀T : ((t : ℝ) + 1) * c₀ = κ / 16 := by rw [hc₀]; field_simp
  have hc₀1 : c₀ ≤ 1 / 192 := by nlinarith
  have hc₀ε : 48 * c₀ ≤ ε := by nlinarith
  have hc₀le1 : c₀ ≤ 1 := by linarith
  set η : ℝ := c₀ ^ (t + 1) / (64 * t * ((t : ℝ) + 1)) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨η, hη0, fun happ => ?_⟩
  obtain ⟨N₁, hN₁⟩ := exists_reserve81Kr t (ρ := c₀) (g := c₀ / ((t : ℝ) + 1))
    (β := c₀ / 1024) hc₀0 hc₀le1 (by positivity) (by positivity)
  obtain ⟨N₂, hN₂⟩ := exists_approx_packingKr happ (ε := ε / 2) (by positivity)
  refine ⟨c₀ / 1024, by positivity, max (max N₁ N₂) (⌈1024 * ((t : ℝ) + 1) ^ 2 / c₀⌉₊ + 33),
    fun W _ _ part G n hn hcl hG3 hbal hmin => ?_⟩
  classical
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnbig' : ((⌈1024 * ((t : ℝ) + 1) ^ 2 / c₀⌉₊ + 33 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast le_trans (le_max_right _ _) hn
  push_cast at hnbig'
  have hnbig : 1024 * ((t : ℝ) + 1) ^ 2 ≤ c₀ * n := by
    have := Nat.le_ceil (1024 * ((t : ℝ) + 1) ^ 2 / c₀)
    have h2 : 1024 * ((t : ℝ) + 1) ^ 2 / c₀ ≤ n := by linarith
    rw [div_le_iff₀ hc₀0] at h2
    linarith
  have hcn : 1024 ≤ c₀ * n := by nlinarith
  have hn33 : (33 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) ⌈1024 * ((t : ℝ) + 1) ^ 2 / c₀⌉₊]
  have hn33' : 33 ≤ n := by exact_mod_cast hn33
  have hnR : (0 : ℝ) < n := by linarith
  have hn0 : 0 < n := by omega
  have hc₀n : c₀ * n ≤ n / 192 := by nlinarith
  have hdclle : ∀ (X : Finset (Sym2 W)) v j, (Vortex.dcl part X v j : ℝ) ≤ n := fun X v j => by
    exact_mod_cast dclK_le part X hcl v j
  have hδ48 : 47 / 48 ≤ δ := by
    have : 1 / (16 * ((t : ℝ) + 1)) ≤ 1 / 48 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hδn : 47 / 48 * (n : ℝ) ≤ δ * n := mul_le_mul_of_nonneg_right hδ48 hnR.le
  have hεn : 48 * c₀ * n ≤ ε * n := mul_le_mul_of_nonneg_right hc₀ε hnR.le
  -- Step 1: the reserve
  obtain ⟨R, hRG, hrob, hRdeg⟩ := hN₁ W part G n hnN₁ hcl
  have hRle : ∀ v j, (Vortex.dcl part R v j : ℝ) ≤ c₀ * n + c₀ / 1024 * n := fun v j => by
    have h1 := (abs_lt.1 (hRdeg v j)).2
    have h2 := mul_le_mul_of_nonneg_left (hdclle G v j) hc₀0.le
    linarith
  -- Step 2: making the rest divisible
  set G₁ := G \ R with hG₁
  have hG₁split : ∀ v j, (Vortex.dcl part G₁ v j : ℝ) =
      Vortex.dcl part G v j - Vortex.dcl part R v j := fun v j => by
    rw [← dclK_sdiff_add part hRG v j]; push_cast; ring
  set D : ℕ := ⌈(3 / 4 + c₀ / 2) * n⌉₊ with hD
  set a : ℕ := ⌊3 * (c₀ / 1024) * n⌋₊ with ha
  set c : ℕ := ⌊c₀ / 16 * n⌋₊ with hc
  have hDle : ∀ v j, j ≠ part v → D ≤ Vortex.dcl part G₁ v j := fun v j hj => by
    refine Nat.ceil_le.2 ?_
    rw [hG₁split]
    have := hmin v j hj
    have := hRle v j
    linarith
  have hD34 : 3 * n ≤ 4 * D := by
    have h1 : (3 / 4 + c₀ / 2) * n ≤ (D : ℝ) := Nat.le_ceil _
    have h2 : (3 * n : ℝ) ≤ 4 * D := by nlinarith
    exact_mod_cast h2
  have hbal₁ : ∀ v j j', j ≠ part v → j' ≠ part v →
      Vortex.dcl part G₁ v j ≤ Vortex.dcl part G₁ v j' + a := by
    intro v j j' hj hj'
    have hreal : (Vortex.dcl part G₁ v j : ℝ) - Vortex.dcl part G₁ v j' ≤ 3 * (c₀ / 1024) * n := by
      rw [hG₁split, hG₁split]
      have h1 := hbal v j j' hj hj'
      have h2 := abs_lt.1 (hRdeg v j)
      have h3 := abs_lt.1 (hRdeg v j')
      have h4 := mul_le_mul_of_nonneg_left
        (show (Vortex.dcl part G v j : ℝ) - Vortex.dcl part G v j' ≤ c₀ / 1024 * n by linarith)
        (show (0 : ℝ) ≤ 1 - c₀ by linarith)
      have h5 : 0 ≤ c₀ * (c₀ / 1024 * n) := by positivity
      linarith
    by_cases hle : Vortex.dcl part G₁ v j ≤ Vortex.dcl part G₁ v j'
    · omega
    · have hk : ((Vortex.dcl part G₁ v j - Vortex.dcl part G₁ v j' : ℕ) : ℝ) ≤
          3 * (c₀ / 1024) * n := by
        rw [Nat.cast_sub (by omega)]; exact hreal
      have := Nat.le_floor hk
      omega
  have hc_lo : c₀ / 16 * n - 1 < (c : ℝ) := by
    have := Nat.lt_floor_add_one (c₀ / 16 * n); linarith
  have hc_hi : (c : ℝ) ≤ c₀ / 16 * n := Nat.floor_le (by positivity)
  have ha_hi : (a : ℝ) ≤ 3 * (c₀ / 1024) * n := Nat.floor_le (by positivity)
  have hca : 2 * a + 1 ≤ c := by
    have h' : ((2 * a + 1 : ℕ) : ℝ) < ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact Nat.lt_succ_iff.1 (Nat.cast_lt.1 h')
  have hc0 : 0 < c := by omega
  have h32 : 32 * (c + a + (a + 1)) ≤ n := by
    have : (32 * (c + a + (a + 1)) : ℝ) ≤ n := by
      have : (c + a + (a + 1) : ℝ) ≤ 2 * c := by
        exact_mod_cast (by omega : c + a + (a + 1) ≤ 2 * c)
      linarith
    exact_mod_cast this
  obtain ⟨H₁, hH₁, hdiv₁, hH₁le⟩ := Vortex.exists_divisible_removal part G₁ hcl hn0
    (fun x y h => hG3 x y (mem_sdiff.1 h).1) hDle hbal₁
    (BKLOT.hroom81 (by omega) hca hc0 h32 hD34)
  have hhi : ((c + a + (a + 1) : ℕ) : ℝ) ≤ c₀ / 8 * n := by
    have : c + a + (a + 1) ≤ 2 * c := by omega
    have : ((c + a + (a + 1) : ℕ) : ℝ) ≤ 2 * c := by exact_mod_cast this
    linarith
  -- Step 3: the approximate decomposition
  set G' := G₁ \ H₁ with hG'
  have hG'split : ∀ v j, (Vortex.dcl part G' v j : ℝ) =
      Vortex.dcl part G₁ v j - Vortex.dcl part H₁ v j := fun v j => by
    rw [← dclK_sdiff_add part hH₁ v j]; push_cast; ring
  have hG'G : G' ⊆ G := sdiff_subset.trans sdiff_subset
  obtain ⟨P, hP1, hP2, hP3, hP4⟩ := hN₂ W part G' n hnN₂ hcl
    (fun x y h => hG3 x y (hG'G h)) hdiv₁ (fun v j hj => by
      rw [hG'split, hG₁split]
      have h1 := hmin v j hj
      have h2 := hRle v j
      have h3 : (Vortex.dcl part H₁ v j : ℝ) ≤ c₀ / 8 * n :=
        le_trans (by exact_mod_cast hH₁le v j) hhi
      linarith)
  -- Step 4: the vertices of large leftover degree
  set L := G' \ P.biUnion kE with hL
  set θ : ℕ := ⌊c₀ / 8 * n⌋₊ with hθ
  set B := univ.filter fun v => θ < BKLOT.edeg L v with hBdef
  have hLloop : ∀ e ∈ L, ¬ e.IsDiag := by
    intro e he hd
    induction e using Sym2.ind with
    | _ u w =>
      rw [Sym2.mk_isDiag_iff] at hd
      subst hd
      exact hG3 u u (hG'G (mem_sdiff.1 he).1) rfl
  have hθ1 : c₀ / 8 * n < (θ + 1 : ℝ) := Nat.lt_floor_add_one _
  have hθle : (θ : ℝ) ≤ c₀ / 8 * n := Nat.floor_le (by positivity)
  have hBc : (#B : ℝ) * (c₀ / 8 * n) ≤ 2 * (η * (n : ℝ) ^ 2) := by
    have hsum : (θ + 1) * #B ≤ 2 * #L := by
      rw [← BKLOT.sum_edeg L hLloop]
      calc (θ + 1) * #B = ∑ _v ∈ B, (θ + 1) := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ B, BKLOT.edeg L v := sum_le_sum fun v hv => (mem_filter.1 hv).2
        _ ≤ ∑ v, BKLOT.edeg L v := sum_le_sum_of_subset (subset_univ _)
    have hsumR : ((θ : ℝ) + 1) * #B ≤ 2 * (η * (n : ℝ) ^ 2) := by
      have : (((θ + 1) * #B : ℕ) : ℝ) ≤ ((2 * #L : ℕ) : ℝ) := by exact_mod_cast hsum
      push_cast at this
      linarith
    have := mul_le_mul_of_nonneg_left hθ1.le (Nat.cast_nonneg (α := ℝ) #B)
    linarith
  have hη' : 64 * (t : ℝ) * ((t : ℝ) + 1) * η = c₀ ^ (t + 1) := by
    rw [hη]; field_simp
  have hBt : (#B : ℝ) * (4 * t * ((t : ℝ) + 1)) ≤ c₀ ^ t * n := by
    have h1 := mul_le_mul_of_nonneg_left hBc
      (show (0 : ℝ) ≤ 32 * t * ((t : ℝ) + 1) by positivity)
    have key : (#B : ℝ) * (4 * t * ((t : ℝ) + 1)) * (c₀ * n) ≤ c₀ ^ t * n * (c₀ * n) := by
      calc (#B : ℝ) * (4 * t * ((t : ℝ) + 1)) * (c₀ * n)
          = 32 * t * ((t : ℝ) + 1) * (#B * (c₀ / 8 * n)) := by ring
        _ ≤ 32 * t * ((t : ℝ) + 1) * (2 * (η * (n : ℝ) ^ 2)) := h1
        _ = (64 * (t : ℝ) * ((t : ℝ) + 1) * η) * (n : ℝ) ^ 2 := by ring
        _ = c₀ ^ t * n * (c₀ * n) := by rw [hη', pow_succ]; ring
    exact le_of_mul_le_mul_right key (by positivity)
  have hpow : c₀ ^ t * n ≤ c₀ * n :=
    mul_le_mul_of_nonneg_right (pow_le_of_le_one hc₀0.le hc₀le1 (by omega)) hnR.le
  have hB0 : (0 : ℝ) ≤ #B := Nat.cast_nonneg _
  have hBsmall : ((t : ℝ) + 1) * #B ≤ c₀ * n / 8 := by
    have h := mul_nonneg (mul_nonneg hB0 (show (0 : ℝ) ≤ (t : ℝ) + 1 by positivity))
      (show (0 : ℝ) ≤ 4 * t - 8 by linarith)
    nlinarith
  -- the parameters of the core
  set D₀ : ℕ := ⌈(δ + ε) * n⌉₊ with hD₀
  set s₀ : ℕ := n - D₀ with hs₀
  set d : ℕ := ⌈c₀ / ((t : ℝ) + 1) * n⌉₊ with hd
  set A : ℕ := ⌊c₀ / 1024 * n⌋₊ with hA
  set bR : ℕ := ⌊c₀ * n + c₀ / 1024 * n⌋₊ with hbR
  have hD₀le : ∀ v j, j ≠ part v → D₀ ≤ Vortex.dcl part G v j := fun v j hj =>
    Nat.ceil_le.2 (hmin v j hj)
  have hnon : ∀ v j, j ≠ part v → n ≤ Vortex.dcl part G v j + s₀ := fun v j hj => by
    have := hD₀le v j hj
    omega
  have hbalN : ∀ v j j', j ≠ part v → j' ≠ part v →
      Vortex.dcl part G v j ≤ Vortex.dcl part G v j' + A := by
    intro v j j' hj hj'
    by_cases hle : Vortex.dcl part G v j ≤ Vortex.dcl part G v j'
    · omega
    · have hk : ((Vortex.dcl part G v j - Vortex.dcl part G v j' : ℕ) : ℝ) ≤ c₀ / 1024 * n := by
        rw [Nat.cast_sub (by omega)]
        have := hbal v j j' hj hj'
        linarith
      have := Nat.le_floor hk
      omega
  have hRN : ∀ v j, Vortex.dcl part R v j ≤ bR := fun v j => Nat.le_floor (hRle v j)
  have hδ2 : (1 - δ) * (16 * ((t : ℝ) + 1)) ≤ 1 := by
    have h := hδ
    rw [sub_le_comm] at h
    exact (le_div_iff₀ (by positivity)).1 (by simpa using h)
  have hs₀R : (s₀ : ℝ) * (16 * ((t : ℝ) + 1)) ≤ n := by
    by_cases hD₀n : D₀ ≤ n
    · have e : (s₀ : ℝ) = n - D₀ := by rw [hs₀, Nat.cast_sub hD₀n]
      have h1 : (δ + ε) * n ≤ (D₀ : ℝ) := Nat.le_ceil _
      have h2 : (s₀ : ℝ) ≤ n - (δ + ε) * n := by rw [e]; linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 16 * ((t : ℝ) + 1) by positivity)
      have h4 := mul_le_mul_of_nonneg_left hδ2 hnR.le
      have h5 : 0 ≤ ε * n * ((t : ℝ) + 1) := by positivity
      nlinarith
    · have : s₀ = 0 := by omega
      rw [this]
      simp only [Nat.cast_zero, zero_mul]
      exact hnR.le
  have hm : 4 * ((t - 1) * s₀) + #B + s₀ ≤ n := by
    have hreal : (4 * (((t : ℝ) - 1) * s₀) + #B + s₀ : ℝ) ≤ n := by
      have hs0 : (0 : ℝ) ≤ s₀ := Nat.cast_nonneg _
      have h1 : (0 : ℝ) ≤ s₀ * t := by positivity
      have h2 : (0 : ℝ) ≤ #B * t := by positivity
      nlinarith
    have : ((4 * ((t - 1) * s₀) + #B + s₀ : ℕ) : ℝ) ≤ n := by
      push_cast [Nat.cast_sub (by omega : 1 ≤ t)]
      exact hreal
    exact_mod_cast this
  have hd_lo : c₀ / ((t : ℝ) + 1) * n ≤ (d : ℝ) := Nat.le_ceil _
  have hd_hi : (d : ℝ) < c₀ / ((t : ℝ) + 1) * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hgn : c₀ / ((t : ℝ) + 1) * n * ((t : ℝ) + 1) = c₀ * n := by field_simp
  have hρd : 4 * (((t - 1) * #B : ℕ) : ℝ) ≤ c₀ ^ (t - 1) * d := by
    have e0 : c₀ ^ t = c₀ ^ (t - 1) * c₀ := by
      rw [← pow_succ]; congr 1; omega
    have e1 : c₀ ^ (t - 1) * (c₀ / ((t : ℝ) + 1) * n) * ((t : ℝ) + 1) = c₀ ^ t * n := by
      rw [e0]; field_simp
    have e2 := mul_le_mul_of_nonneg_left hd_lo (show (0 : ℝ) ≤ c₀ ^ (t - 1) by positivity)
    have h3 : (4 * ((t : ℝ) - 1) * #B) * ((t : ℝ) + 1) ≤
        (c₀ ^ (t - 1) * (c₀ / ((t : ℝ) + 1) * n)) * ((t : ℝ) + 1) := by
      rw [e1]
      have h2 : (0 : ℝ) ≤ #B * t := by positivity
      nlinarith
    have h4 := le_of_mul_le_mul_right h3 (by positivity)
    push_cast [Nat.cast_sub (by omega : 1 ≤ t)]
    linarith
  have hHN : ∀ v j, Vortex.dcl part H₁ v j ≤ c + a + (a + 1) := hH₁le
  obtain ⟨H, hHG, hHdec, hout, hin⟩ := core81Kr (by omega) part (G := G) (R := R) (H₁ := H₁)
    (D := P) (B := B) (n := n) (s₀ := s₀) (A := A) (d := d) (θ := θ) (bR := bR)
    (bH := c + a + (a + 1)) hc₀0 hc₀le1 hG3 hnon hcl hbalN hRG hrob hH₁ hP1 hP2 hP3
    (fun v hv => by
      simp only [hBdef, mem_filter, mem_univ, true_and, not_lt] at hv
      exact hv)
    hm hρd hRN hHN
  refine ⟨H, hHG, hHdec, fun v => ?_⟩
  have hκn : ((t : ℝ) + 1) * c₀ * n = κ * n / 16 := by rw [hc₀T]; ring
  have hκγn : κ * n ≤ γ * n := mul_le_mul_of_nonneg_right hκγ hnR.le
  have hTc : 0 ≤ (t : ℝ) * (c₀ * n) := by positivity
  by_cases hvB : v ∈ B
  · -- a vertex of large leftover degree
    have h := hin v hvB
    have hR' : (BKLOT.edeg H v : ℝ) ≤ #B + t * (#B + A + ((t : ℝ) - 1) * d) := by
      have := (Nat.cast_le (α := ℝ)).2 h
      push_cast [Nat.cast_sub (by omega : 1 ≤ t)] at this
      exact this
    have hA' : (A : ℝ) ≤ c₀ / 1024 * n := Nat.floor_le (by positivity)
    have e1 : ((t : ℝ) - 1) * d ≤ c₀ * n + ((t : ℝ) - 1) := by
      have h1 := mul_le_mul_of_nonneg_left hd_hi.le (show (0 : ℝ) ≤ (t : ℝ) - 1 by linarith)
      have h2 : ((t : ℝ) - 1) * (c₀ / ((t : ℝ) + 1) * n) ≤ c₀ * n := by
        have : 0 ≤ c₀ / ((t : ℝ) + 1) * n := by positivity
        nlinarith
      linarith
    have e2 := mul_le_mul_of_nonneg_left e1 hT0
    have e3 := mul_le_mul_of_nonneg_left hA' hT0
    have e4 : (t : ℝ) * ((t : ℝ) - 1) ≤ c₀ * n / 1024 := by nlinarith
    nlinarith
  · -- the other vertices
    have h := hout v hvB
    have hR' : (BKLOT.edeg H v : ℝ) ≤ ((t : ℝ) + 1) * (bR + (c + a + (a + 1) : ℕ)) + θ +
        ((t : ℝ) + 1) * #B := by
      have := (Nat.cast_le (α := ℝ)).2 h
      push_cast at this ⊢
      exact this
    have hbR' : (bR : ℝ) ≤ c₀ * n + c₀ / 1024 * n := Nat.floor_le (by positivity)
    have e1 := mul_le_mul_of_nonneg_left (add_le_add hbR' hhi)
      (show (0 : ℝ) ≤ (t : ℝ) + 1 by positivity)
    nlinarith

end BKLOTGen.ResKr
