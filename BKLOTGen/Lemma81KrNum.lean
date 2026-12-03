/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.ReserveDegKr
public import BKLOTGen.DivRemovalKr

/-!
# Lemma 8.1 for `K_r`: the reserve exists for large `n`

The union bound of `exists_robust_reserve_deg` for the robustness tests (exponent `Θ(n²)`) and
the degree tests `(v, V_j)` (exponent `Θ(n)`) holds for `n ≥ n₀(t, ρ, g, β)`:

* `count_small`: `J (N+1)^{JN+1} 2^N e^{-a n²} + 2 K² n e^{-b n} < 1` for `N = K n` and `n` large
  (via `log y ≤ ε y + |log ε|`);
* `theta_le_exp`: the robustness exponent with `d ≥ g n` and `|E| ≤ N²` is at least
  `a n²`;
* `exists_reserve81Kr`: a reserve `R ⊆ G` that is robust for `J = t - 1`, `d = ⌈g n⌉`, and has
  `|d_R(v, V_j) - ρ d_G(v, V_j)| < β n` for every vertex `v` and class `j`.
-/

@[expose] public section

open Finset

namespace BKLOTGen.ResKr

theorem log_le_eps {y : ℝ} (hy : 0 < y) {ε : ℝ} (hε : 0 < ε) :
    Real.log y ≤ ε * y + |Real.log ε| := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hε hy)
  rw [Real.log_mul hε.ne' hy.ne'] at h
  have := neg_abs_le (Real.log ε)
  linarith

/-- The union bound of the reserve is small for large `n`. -/
theorem count_small (J K : ℕ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ n₀ : ℕ, ∀ n N : ℕ, n₀ ≤ n → N = K * n →
      (J * ((N : ℝ) + 1) ^ (J * N + 1) * 2 ^ N : ℝ) * Real.exp (-(a * n ^ 2)) +
        2 * ((K : ℝ) * K * n) * Real.exp (-(b * n)) < 1 := by
  set ε : ℝ := a / (2 * ((J * K + 1) * (K + 1))) with hε
  have hε0 : 0 < ε := by positivity
  set L : ℝ := |Real.log ε| with hL
  have hL0 : 0 ≤ L := abs_nonneg _
  set c : ℝ := J + (J * K + 1) * L + K + 1 with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨⌈2 * c / a⌉₊ + ⌈8 * (K : ℝ) ^ 2 / b ^ 2⌉₊ + 1, fun n N hn hN => ?_⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < n := by linarith
  have hnA : 2 * c / a ≤ n := by
    have h1 := Nat.le_ceil (2 * c / a)
    have h2 : (⌈2 * c / a⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈2 * c / a⌉₊ ≤ n)
    linarith
  have hnB : 8 * (K : ℝ) ^ 2 / b ^ 2 < n := by
    have h1 := Nat.le_ceil (8 * (K : ℝ) ^ 2 / b ^ 2)
    have h2 : ((⌈8 * (K : ℝ) ^ 2 / b ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast (by omega : ⌈8 * (K : ℝ) ^ 2 / b ^ 2⌉₊ + 1 ≤ n)
    push_cast at h2
    linarith
  have hNR : (N : ℝ) = K * n := by rw [hN]; push_cast; ring
  -- the robustness term
  have hA : (J * ((N : ℝ) + 1) ^ (J * N + 1) * 2 ^ N : ℝ) * Real.exp (-(a * n ^ 2)) < 1 / 2 := by
    have hy : (0 : ℝ) < N + 1 := by positivity
    have e1 : ((N : ℝ) + 1) ^ (J * N + 1) =
        Real.exp (((J * N + 1 : ℕ) : ℝ) * Real.log (N + 1)) := by
      rw [Real.exp_nat_mul, Real.exp_log hy]
    have e2 : (2 : ℝ) ^ N ≤ Real.exp N := by
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ N ≤ Real.exp 1 ^ N := pow_le_pow_left₀ (by norm_num) h2 N
        _ = Real.exp N := by rw [← Real.exp_nat_mul, mul_one]
    have e3 : (J : ℝ) ≤ Real.exp J := by linarith [Real.add_one_le_exp (J : ℝ)]
    have hN1 : (N : ℝ) + 1 ≤ (K + 1) * n := by rw [hNR]; nlinarith
    have hlog : Real.log (N + 1) ≤ ε * ((K + 1) * n) + L := by
      have h := log_le_eps hy hε0
      rw [← hL] at h
      have := mul_le_mul_of_nonneg_left hN1 hε0.le
      linarith
    have hJN : (((J * N + 1 : ℕ)) : ℝ) ≤ (J * K + 1) * n := by
      push_cast
      rw [hNR]
      nlinarith
    have hlog0 : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    have hprod : (((J * N + 1 : ℕ)) : ℝ) * Real.log (N + 1) ≤
        ((J * K + 1) * n) * (ε * ((K + 1) * n) + L) :=
      mul_le_mul hJN hlog hlog0 (by positivity)
    have hden : (2 * ((J * K + 1) * (K + 1)) : ℝ) ≠ 0 := by positivity
    have hεK : ε * ((J * K + 1) * (K + 1)) = a / 2 := by
      rw [hε, div_mul_eq_mul_div, div_eq_div_iff hden (by norm_num)]
      ring
    have hεe : ((J * K + 1) * n) * (ε * ((K + 1) * n) + L) =
        a / 2 * n ^ 2 + (J * K + 1) * L * n := by
      linear_combination (n : ℝ) ^ 2 * hεK
    have hlin : (J : ℝ) + (J * K + 1) * L * n + N + 1 ≤ c * n := by
      rw [hNR, hc]
      nlinarith [mul_le_mul_of_nonneg_left hn1 (Nat.cast_nonneg J : (0 : ℝ) ≤ J)]
    have hcn : c * n ≤ a / 2 * n ^ 2 := by
      have h := (div_le_iff₀ ha).1 hnA
      nlinarith [mul_le_mul_of_nonneg_left h hn0.le]
    have hexp : (J : ℝ) + (((J * N + 1 : ℕ)) : ℝ) * Real.log (N + 1) + N + -(a * n ^ 2) ≤ -1 := by
      linarith
    calc (J * ((N : ℝ) + 1) ^ (J * N + 1) * 2 ^ N : ℝ) * Real.exp (-(a * n ^ 2))
        ≤ Real.exp J * Real.exp (((J * N + 1 : ℕ) : ℝ) * Real.log (N + 1)) * Real.exp N *
            Real.exp (-(a * n ^ 2)) := by
          rw [e1]
          gcongr
      _ = Real.exp (J + ((J * N + 1 : ℕ) : ℝ) * Real.log (N + 1) + N + -(a * n ^ 2)) := by
          rw [Real.exp_add, Real.exp_add, Real.exp_add]
      _ ≤ Real.exp (-1) := Real.exp_le_exp.2 hexp
      _ < 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div, div_lt_div_iff₀ (Real.exp_pos 1) (by norm_num)]
          linarith [Real.exp_one_gt_d9]
  -- the degree term
  have hB : 2 * ((K : ℝ) * K * n) * Real.exp (-(b * n)) < 1 / 2 := by
    have hbn : 0 ≤ b * n := by positivity
    have hexp : (b * n) ^ 2 / 2 ≤ Real.exp (b * n) := by
      have := Real.pow_div_factorial_le_exp (b * n) hbn 2
      simpa [Nat.factorial] using this
    have hpos := Real.exp_pos (b * n)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ hpos]
    have h8 : 8 * (K : ℝ) ^ 2 < n * b ^ 2 := (div_lt_iff₀ (by positivity)).1 hnB
    have : 2 * ((K : ℝ) * K * n) < 1 / 2 * ((b * n) ^ 2 / 2) := by
      nlinarith [mul_lt_mul_of_pos_right h8 hn0]
    linarith
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_le_sq (E : Finset (Sym2 V)) : #E ≤ Fintype.card V ^ 2 := by
  have hsub : E ⊆ (univ : Finset (V × V)).image (fun p : V × V => s(p.1, p.2)) := by
    intro e _
    induction e using Sym2.ind with
    | _ a b => exact mem_image.2 ⟨(a, b), mem_univ _, rfl⟩
  calc #E ≤ #((univ : Finset (V × V)).image (fun p : V × V => s(p.1, p.2))) := card_le_card hsub
    _ ≤ #(univ : Finset (V × V)) := card_image_le
    _ = Fintype.card V ^ 2 := by rw [card_univ, Fintype.card_prod, sq]

/-- The robustness exponent for `d ≥ g n`. -/
theorem theta_le_exp (E : Finset (Sym2 V)) {ρ : ℝ} (h0 : 0 < ρ) {J d n K : ℕ} {g : ℝ}
    (hg : 0 < g) (hn : 0 < n) (hcard : Fintype.card V = K * n) (hd : g * n ≤ d) :
    theta E ρ J d ≤ Real.exp (-((ρ ^ J * g ^ 2 / 4) ^ 2 /
      (2 * ((K : ℝ) ^ 2 + ρ ^ J * g ^ 2 / 4)) * n ^ 2)) := by
  unfold theta
  set x₁ : ℝ := ρ ^ J * g ^ 2 / 4 with hx₁
  have hx₁0 : 0 < x₁ := by positivity
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hx : x₁ * n ^ 2 ≤ ρ ^ J * (d : ℝ) ^ 2 / 4 := by
    have h1 : (g * n) ^ 2 ≤ (d : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hd 2
    have h2 : ρ ^ J * (g * n) ^ 2 ≤ ρ ^ J * (d : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : x₁ * n ^ 2 = ρ ^ J * (g * n) ^ 2 / 4 := by rw [hx₁]; ring
    rw [h3]
    linarith
  have hE : (#E : ℝ) ≤ (K : ℝ) ^ 2 * n ^ 2 := by
    have h := card_le_sq E
    rw [hcard] at h
    have h' : ((#E : ℕ) : ℝ) ≤ (((K * n) ^ 2 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith [show ((K : ℝ) * n) ^ 2 = (K : ℝ) ^ 2 * n ^ 2 by ring]
  calc Real.exp (-((ρ ^ J * (d : ℝ) ^ 2 / 4) ^ 2 / (2 * (#E + ρ ^ J * (d : ℝ) ^ 2 / 4))))
      ≤ Real.exp (-((x₁ * n ^ 2) ^ 2 / (2 * (#E + x₁ * n ^ 2)))) :=
        Coins.exp_tail_mono (Nat.cast_nonneg _) (by positivity) hx
    _ ≤ Real.exp (-((x₁ * n ^ 2) ^ 2 / (2 * ((K : ℝ) ^ 2 * n ^ 2 + x₁ * n ^ 2)))) :=
        Coins.exp_tail_mono_K (Nat.cast_nonneg _) (by positivity) hE
    _ = _ := by
        congr 2
        rw [div_mul_eq_mul_div (x₁ ^ 2), div_eq_div_iff (by positivity) (by positivity)]
        rw [hx₁]
        ring

theorem card_eq_of_cl {nc n : ℕ} (part : V → Fin nc) (hcl : ∀ j, #(Vortex.cl part j) = n) :
    Fintype.card V = nc * n := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := part) (t := univ) fun _ _ => mem_univ _]
  calc ∑ b, #{a | part a = b} = ∑ _b : Fin nc, n := sum_congr rfl fun j _ => hcl j
    _ = nc * n := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- **The reserve of Lemma 8.1 for `K_r`.** -/
theorem exists_reserve81Kr (t : ℕ) {ρ g β : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hg : 0 < g)
    (hβ : 0 < β) :
    ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (part : W → Fin (t + 1))
      (G : Finset (Sym2 W)) (n : ℕ), n₀ ≤ n → (∀ j, #(Vortex.cl part j) = n) →
      ∃ R ⊆ G, Robust G R ρ (t - 1) ⌈g * n⌉₊ ∧
        ∀ v j, |(Vortex.dcl part R v j : ℝ) - ρ * Vortex.dcl part G v j| < β * n := by
  set x₁ : ℝ := ρ ^ (t - 1) * g ^ 2 / 4 with hx₁
  set a : ℝ := x₁ ^ 2 / (2 * (((t + 1 : ℕ) : ℝ) ^ 2 + x₁)) with ha
  set b : ℝ := β ^ 2 / (2 * (((t + 1 : ℕ) : ℝ) + β)) with hb
  have ha0 : 0 < a := by positivity
  have hb0 : 0 < b := by positivity
  obtain ⟨n₁, hn₁⟩ := count_small (t - 1) (t + 1) ha0 hb0
  refine ⟨n₁ + 1, fun W _ _ part G n hn hcl => ?_⟩
  have hn0 : 0 < n := by omega
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  have hcard : Fintype.card W = (t + 1) * n := card_eq_of_cl part hcl
  have hd1 : 1 ≤ ⌈g * n⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  set 𝒮 : Finset (W × Finset W) :=
    (univ : Finset (W × Fin (t + 1))).image fun p => (p.1, Vortex.cl part p.2) with h𝒮
  have h𝒮c : (#𝒮 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) * n := by
    have h1 : #𝒮 ≤ (t + 1) * (t + 1) * n := by
      calc #𝒮 ≤ #(univ : Finset (W × Fin (t + 1))) := card_image_le
        _ = (t + 1) * (t + 1) * n := by
            rw [card_univ, Fintype.card_prod, hcard, Fintype.card_fin]; ring
    exact_mod_cast h1
  have hθ : theta G ρ (t - 1) ⌈g * n⌉₊ ≤ Real.exp (-(a * n ^ 2)) := by
    have := theta_le_exp G hρ0 (J := t - 1) (d := ⌈g * n⌉₊) hg hn0 hcard (Nat.le_ceil _)
    rw [← hx₁] at this
    exact this
  have hτ : Real.exp (-((β * n) ^ 2 / (2 * (Fintype.card W + β * n)))) = Real.exp (-(b * n)) := by
    congr 2
    rw [hcard, hb]
    push_cast
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hcount : ((t - 1 : ℕ) * (Fintype.card W + 1) ^ ((t - 1) * Fintype.card W + 1) *
      2 ^ Fintype.card W : ℝ) * theta G ρ (t - 1) ⌈g * n⌉₊ +
      2 * #𝒮 * Real.exp (-((β * n) ^ 2 / (2 * (Fintype.card W + β * n)))) < 1 := by
    have h := hn₁ n (Fintype.card W) (by omega) hcard
    rw [hτ]
    have hpos : (0 : ℝ) ≤ ((t - 1 : ℕ) * (Fintype.card W + 1) ^ ((t - 1) * Fintype.card W + 1) *
        2 ^ Fintype.card W : ℝ) := by positivity
    have h1 := mul_le_mul_of_nonneg_left hθ hpos
    have h2 : 2 * (#𝒮 : ℝ) * Real.exp (-(b * n)) ≤
        2 * (((t + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) * n) * Real.exp (-(b * n)) := by
      gcongr
    linarith
  obtain ⟨R, hRG, hrob, hdeg⟩ := exists_robust_reserve_deg G hρ0 hρ1 hd1 𝒮
    (by positivity : (0 : ℝ) < β * n) hcount
  exact ⟨R, hRG, hrob, fun v j => hdeg (v, Vortex.cl part j) (mem_image.2 ⟨(v, j), mem_univ _, rfl⟩)⟩

end BKLOTGen.ResKr
