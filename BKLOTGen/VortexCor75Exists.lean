/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.VortexCor75

/-!
# VortexCor75Exists (Section 7 of BKLOT for `nc` classes)

Re-statement for `part : W → Fin nc` of the class-dependent declarations of the `r = 3` files `BKLOT.Cor75Exists`; the class-free declarations are used from the required dependency.
-/

@[expose] public section

open Finset

namespace BKLOTGen.Vortex

variable {W : Type*} [Fintype W] [DecidableEq W] {nc : ℕ}

/-- **Partition sequences with reserve graphs.** -/
theorem exists_cor75 (part : W → Fin nc) (G : SimpleGraph W) [DecidableRel G.Adj]
    {n k ℓ : ℕ} {α ε ρ : ℝ} (hk : 16 ≤ k) (hα : 0 < α) (hαε : α ≤ ε) (hαρ : α ≤ ρ / 128)
    (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32)
    (hn : ∀ j, #(cls part univ j) = n) (hn0 : 0 < n) (hnc : 1 ≤ nc)
    (hdiv : ∀ v, ∀ j j', j ≠ part v → j' ≠ part v →
      #((cls part univ j).filter (G.Adj v)) = #((cls part univ j').filter (G.Adj v)))
    (hdeg : ∀ v, ∀ j, j ≠ part v → (3 / 4 + ε) * n ≤ #((cls part univ j).filter (G.Adj v)))
    (hbig1 : 2 ^ 25 * ((nc : ℝ) * (k : ℝ) ^ 6) / α ^ 4 ≤ (n : ℝ) / k ^ ℓ)
    (hbig2 : 600 * 16 ^ 5 * ((k : ℝ) + 1) / (α / (4 * nc * k)) ^ 10 + 3 ≤ (n : ℝ) / k ^ ℓ)
    (hbig3 : 2 * (k : ℝ) + 128 / α + 2 ≤ (n : ℝ) / k ^ ℓ) :
    ∃ (Pt : ℕ → ℕ → Finset W) (R : ℕ → Finset (Sym2 W)), Pt 0 0 = univ ∧
      Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε) (ρ := ρ)
        (γ := α / (4 * nc * k)) Pt R := by
  classical
  have hk0 : 0 < k := by omega
  have hkR : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hα1 : α ≤ 1 := by linarith
  have hncR : (1 : ℝ) ≤ nc := by exact_mod_cast hnc
  have hncR0 : (nc : ℝ) ≠ 0 := by positivity
  have hD : (0 : ℝ) < 4 * nc * k := by positivity
  have hD16 : (64 : ℝ) ≤ 4 * nc * k := by nlinarith
  have hγ0 : 0 < α / (4 * nc * k) := div_pos hα hD
  have hγ1 : α / (4 * nc * k) ≤ 1 := by
    rw [div_le_one hD]; linarith
  obtain ⟨Pt, h0, hsize, hlev, hsplit, hin⟩ := exists_partSeq_full G part hk hα hα1 hn hnc hbig1
  -- the sizes of all parts are at least `n/k^ℓ - 2`
  have hpow : ∀ q ≤ ℓ, (n : ℝ) / k ^ ℓ ≤ (n : ℝ) / k ^ q := fun q hq =>
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (pow_le_pow_right₀ (by linarith) hq)
  have hsizeN : ∀ q ≤ ℓ, ∀ i < k ^ q, ∃ N : ℕ, (∀ j, #(cls part (Pt q i) j) = N) ∧
      (n : ℝ) / k ^ ℓ - 2 ≤ N ∧ (N : ℝ) ≤ n / k ^ q + 2 := by
    intro q hq i hi
    obtain ⟨N, hN, h1, h2⟩ := hsize q hq i hi
    exact ⟨N, hN, by linarith [hpow q hq], h2⟩
  -- Lemma 7.4
  have hbigR : ∀ p, 1 ≤ p → p ≤ ℓ → ∀ i < k ^ (p - 1),
      600 * 16 ^ 5 * ((k : ℝ) + 1) / (α / (4 * nc * k)) ^ 10 < #(Pt (p - 1) i) := by
    intro p hp1 hp2 i hi
    obtain ⟨N, hN, h1, -⟩ := hsizeN (p - 1) (by omega) i hi
    rw [card_eq_mul_cls hN]
    push_cast
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have : 0 < 600 * 16 ^ 5 * ((k : ℝ) + 1) / (α / (4 * nc * k)) ^ 10 :=
      div_pos (by positivity) (pow_pos hγ0 10)
    have : (N : ℝ) ≤ nc * N := by nlinarith
    linarith
  have hfam : ∀ p, 1 ≤ p → p ≤ ℓ → ∀ i < k ^ (p - 1),
      k * nc + #(Pt (p - 2) (i / k)) * nc ≤ k * #(Pt (p - 1) i) ^ 2 := by
    intro p hp1 hp2 i hi
    have hik : i / k < k ^ (p - 2) := by
      rcases Nat.lt_or_ge p 2 with hp | hp
      · obtain rfl : p = 1 := by omega
        simp only [Nat.sub_self, pow_zero, Nat.lt_one_iff] at hi
        simp [hi]
      · rw [Nat.div_lt_iff_lt_mul hk0, ← pow_succ, show p - 2 + 1 = p - 1 by omega]; exact hi
    obtain ⟨N, hN, h1, h2⟩ := hsize (p - 1) (by omega) i hi
    obtain ⟨N'', hN'', h1'', h2''⟩ := hsize (p - 2) (by omega) (i / k) hik
    have h1' := hpow (p - 1) (by omega)
    rw [card_eq_mul_cls hN, card_eq_mul_cls hN'']
    -- `N'' ≤ k (N + 2) + 2` and `N ≥ 4`
    have hN4 : (4 : ℝ) ≤ N := by
      have : (2 : ℝ) * k ≥ 32 := by linarith
      have : (0 : ℝ) ≤ 128 / α := by positivity
      linarith
    have hNN : (N'' : ℝ) ≤ k * (N + 2) + 2 := by
      have e : (n : ℝ) / k ^ (p - 2) ≤ k * ((n : ℝ) / k ^ (p - 1)) := by
        rcases Nat.lt_or_ge p 2 with hp | hp
        · obtain rfl : p = 1 := by omega
          norm_num
          have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
          nlinarith
        · have : (k : ℝ) ^ (p - 1) = k ^ (p - 2) * k := by
            rw [← pow_succ, show p - 2 + 1 = p - 1 by omega]
          rw [this, div_mul_eq_div_div, mul_div_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]
      have : (n : ℝ) / k ^ (p - 1) ≤ N + 2 := by linarith
      nlinarith
    have hA : (k : ℝ) + k * N + 2 * k + 2 ≤ k * N ^ 2 := by nlinarith
    have e1 : (k : ℝ) * nc ≤ k * nc ^ 2 := by nlinarith
    have e2 : (nc : ℝ) ^ 2 * N'' ≤ nc ^ 2 * (k * (N + 2) + 2) :=
      mul_le_mul_of_nonneg_left hNN (by positivity)
    have e3 : (nc : ℝ) ^ 2 * (k + k * N + 2 * k + 2) ≤ nc ^ 2 * (k * N ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have hR : ((k * nc + nc * N'' * nc : ℕ) : ℝ) ≤ ((k * (nc * N) ^ 2 : ℕ) : ℝ) := by
      push_cast
      nlinarith [e1, e2, e3]
    exact_mod_cast hR
  obtain ⟨R, hR⟩ := exists_reserve_seq part G.edgeFinset Pt (K := k) hρ0.le (by linarith)
    hγ0 hγ1 (fun q hq => (hlev q hq).1) (fun q hq i hi => (hsplit q hq i hi).1) hbigR hfam ℓ le_rfl
  refine ⟨Pt, R, h0, ⟨hk, hα, hα1, hαε, hαρ, hρ0, hρ, hγ0.le, le_of_eq (by field_simp), hn, hn0,
    hdiv, hdeg, fun q hq i hi => ?_, hlev, fun q hq i hi => (hsplit q hq i hi).1,
    fun q hq i hi => (hsplit q hq i hi).2.2.2.1, fun q hq i hi => (hsplit q hq i hi).2.2.2.2,
    hin, hR⟩⟩
  obtain ⟨N, hN, h1, -⟩ := hsizeN q hq i hi
  refine ⟨N, hN, ?_, ?_⟩
  · have : (2 * k : ℝ) ≤ N := by
      have : (0 : ℝ) ≤ 128 / α := by positivity
      linarith
    exact_mod_cast this
  · linarith

end BKLOTGen.Vortex
