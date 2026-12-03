/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Lemma101Kr
public import BKLOTGen.BalanceKrArith
public import BKLOT.Balance101

/-!
# Lemma 10.1 for `K_r` with explicit asymptotics

`BKLOTGen.Bal.exists_balancingK` is stated with arithmetic room conditions. Here all its
parameters are chosen (`BKLOTGen.Bal.BalK`): for `k` parts with `8 r ≤ k ε` whose cells have
`⌊n/k⌋` or `⌊n/k⌋ + 1` vertices, in which every vertex misses at most `(1/4 - ε)(n/k + 1)/r`
vertices of each cell of another class, and for every `γ₂ > 0`, there is `γ₁ > 0` such that for
large `n` there is a balancing graph of maximum degree at most `γ₂ n` that balances every
divisible `H` whose cell degrees differ by at most `γ₁ n`.
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen.Bal

open ThK

-- the bookkeeping of the parameters is a long elaboration
set_option maxHeartbeats 4000000 in
/-- **Lemma 10.1 for `K_r` with explicit asymptotics.** -/
theorem exists_balancingK_asymp (s : ℕ) (hs : 1 ≤ s) (k : ℕ) (hk : 1 ≤ k) {ε γ₂ : ℝ}
    (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hkε : 8 * ((s : ℝ) + 2) ≤ k * ε) (hγ₂ : 0 < γ₂) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
      [DecidableRel G.Adj] (part : W → Fin (s + 2)) (P : ℕ → Finset W) (n : ℕ), n₀ ≤ n →
      (∀ x y, G.Adj x y → part x ≠ part y) →
      (∀ i, #(univ.filter fun w => part w = i) = n) →
      (∀ j : Fin (s + 2), Vortex.cls part univ j =
        (range k).biUnion fun i => Vortex.cls part (P i) j) →
      (∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i')) →
      (∀ i < k, ∀ j, n / k ≤ #(Vortex.cls part (P i) j) ∧
        #(Vortex.cls part (P i) j) ≤ n / k + 1) →
      (∀ i < k, ∀ x (j : Fin (s + 2)), part x ≠ j →
        ((s : ℝ) + 2) * #((Vortex.cls part (P i) j).filter fun w => ¬ G.Adj x w) ≤
          (1 / 4 - ε) * ((n : ℝ) / k + 1)) →
      ∃ B : Finset (Sym2 W), B ⊆ G.edgeFinset ∧ HasKDecomp (s + 2) B ∧
        (∀ x, (edeg B x : ℝ) ≤ γ₂ * n) ∧
        (∀ i < k, ∀ x ∈ P i, ∀ j j', j ≠ part x → j' ≠ part x →
          dg B x (Vortex.cls part (P i) j) = dg B x (Vortex.cls part (P i) j')) ∧
        ∀ H : Finset (Sym2 W), Disjoint H B →
          (∀ v, ∀ j j', j ≠ part v → j' ≠ part v →
            dg H v (Vortex.cls part univ j) = dg H v (Vortex.cls part univ j')) →
          (∀ (i : Fin k) (v : W) (j j' : Fin (s + 2)), j ≠ part v → j' ≠ part v →
            (dg H v (Vortex.cls part (P i) j) : ℝ) ≤ dg H v (Vortex.cls part (P i) j') + γ₁ * n) →
          ∃ B' ⊆ B, HasKDecomp (s + 2) (B \ B') ∧
            ∀ a < k, ∀ b < k, a < b → ∀ v ∈ P a, ∀ c c' : Fin (s + 2), c ≠ part v →
              c' ≠ part v →
              dg (H ∪ B') v (Vortex.cls part (P b) c) =
                dg (H ∪ B') v (Vortex.cls part (P b) c') := by
  classical
  obtain ⟨N, hNb⟩ := MGK.exists_bound k s
  have hN : ∀ I : MGK k s, I.Irreducible → I ≤ NcstK k s N := fun I hI e => hNb I hI e
  -- the constants
  obtain ⟨K, hK⟩ : ∃ x, x = B₁K k s N := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ x, x = AbK k s N := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ x, x = nOptK k s := ⟨_, rfl⟩
  obtain ⟨BD, hBD⟩ : ∃ x, x = BDK s := ⟨_, rfl⟩
  obtain ⟨AD, hAD⟩ : ∃ x, x = ADK s := ⟨_, rfl⟩
  have c1 := Nat.cast_nonneg (α := ℝ) K
  have c2 := Nat.cast_nonneg (α := ℝ) A
  have c3 := Nat.cast_nonneg (α := ℝ) O
  have c4 := Nat.cast_nonneg (α := ℝ) BD
  have c5 := Nat.cast_nonneg (α := ℝ) AD
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = K + A + O + BD + AD + k + ((s : ℝ) + 2) + 1 := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  have hKT : (K : ℝ) ≤ T := by rw [hT]; linarith
  have hAT : (A : ℝ) ≤ T := by rw [hT]; linarith
  have hOT : (O : ℝ) ≤ T := by rw [hT]; linarith
  have hBDT : (BD : ℝ) ≤ T := by rw [hT]; linarith
  have hADT : (AD : ℝ) ≤ T := by rw [hT]; linarith
  have hkT : (k : ℝ) ≤ T := by rw [hT]; linarith
  have hRT : (s : ℝ) + 2 ≤ T := by rw [hT]; linarith
  have hT0 : 0 < T := by linarith
  obtain ⟨γ', hγ'⟩ : ∃ x : ℝ, x = min ε γ₂ := ⟨_, rfl⟩
  have hγ'0 : 0 < γ' := hγ' ▸ lt_min hε hγ₂
  have hγ'ε : γ' ≤ ε := hγ' ▸ min_le_left _ _
  have hγ'γ : γ' ≤ γ₂ := hγ' ▸ min_le_right _ _
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈2 ^ 20 * T ^ 8 / γ'⌉₊ := ⟨_, rfl⟩
  have hqlo : 2 ^ 20 * T ^ 8 ≤ γ' * q := by
    have := Nat.le_ceil (2 ^ 20 * T ^ 8 / γ')
    rw [← hq, div_le_iff₀ hγ'0] at this
    linarith
  have hq1 : (1 : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ hT1
    have h2 : γ' * q ≤ 1 / 4 * q := mul_le_mul_of_nonneg_right (hγ'ε.trans hε4) (by positivity)
    nlinarith
  have hq0 : (0 : ℝ) < q := by linarith
  obtain ⟨a, ha⟩ : ∃ x : ℝ, x = γ' / (2 ^ 20 * T ^ 8 * (q : ℝ) ^ 4) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ x : ℝ, x = γ' / (2 ^ 10 * T ^ 3) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = 1 / (16 * T * (q : ℝ) ^ 2) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ x : ℝ, x = a * γ' / (2 ^ 10 * T ^ 8) := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have hd0 : 0 < d := by rw [hd]; positivity
  refine ⟨d, hd0, ⌈(k : ℝ) * (2 ^ 40 * T ^ 12 * ((q : ℝ) + 1) ^ 4 / γ')⌉₊ + 1,
    fun W _ _ G _ part P n hn hG3 hpart hcover hdisjP hsize hnon => ?_⟩
  -- the size
  have hk0R : (0 : ℝ) < k := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (n : ℝ) / k := ⟨_, rfl⟩
  have hny : (n : ℝ) = k * y := by rw [hy]; field_simp
  have hyY : 2 ^ 40 * T ^ 12 * ((q : ℝ) + 1) ^ 4 / γ' ≤ y := by
    have h1 := Nat.le_ceil ((k : ℝ) * (2 ^ 40 * T ^ 12 * ((q : ℝ) + 1) ^ 4 / γ'))
    have h2 : ((⌈(k : ℝ) * (2 ^ 40 * T ^ 12 * ((q : ℝ) + 1) ^ 4 / γ')⌉₊ + 1 : ℕ) : ℝ) ≤ n := by
      exact_mod_cast hn
    push_cast at h2
    rw [hy, le_div_iff₀ hk0R]
    linarith
  have hBK : BalK T k ((s : ℝ) + 2) γ' ε q a b c d y :=
    ⟨hT1, hk1, hkT, by linarith, hRT, hγ'0, hγ'ε, hε4, hkε, hq1, hqlo, ha, hb, hc, hd, hyY⟩
  have hy0 := hBK.y0
  have hn0 : (0 : ℝ) < n := by rw [hny]; positivity
  have hyn : y ≤ n := by rw [hny]; nlinarith
  have hkpos : 0 < k := hk
  -- the parameters
  obtain ⟨c₀, hc₀def⟩ : ∃ x : ℕ, x = n / k := ⟨_, rfl⟩
  obtain ⟨cm, hcmdef⟩ : ∃ x : ℕ, x = n / k + 1 := ⟨_, rfl⟩
  obtain ⟨σ, hσdef⟩ : ∃ x : ℕ, x = ⌊(1 / 4 - ε) * ((n : ℝ) / k + 1) / ((s : ℝ) + 2)⌋₊ :=
    ⟨_, rfl⟩
  obtain ⟨θ₁, hθ₁def⟩ : ∃ x : ℕ, x = ⌈a * n⌉₊ := ⟨_, rfl⟩
  obtain ⟨θ₃, hθ₃def⟩ : ∃ x : ℕ, x = ⌈b * n⌉₊ := ⟨_, rfl⟩
  obtain ⟨θr, hθrdef⟩ : ∃ x : ℕ, x = ⌈c * n⌉₊ := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ x : ℕ, x = ⌊d * n⌋₊ := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓdef⟩ : ∃ x : ℕ, x = (s + 2) ^ 2 * k ^ 2 * (3 * (D * cm)) := ⟨_, rfl⟩
  obtain ⟨RD, hRD⟩ : ∃ x : ℕ, x = rookDegK k s cm q := ⟨_, rfl⟩
  have hc₀R : y - 1 ≤ (c₀ : ℝ) := by rw [hc₀def, hy]; exact natCast_div_ge n k hkpos
  have hcmR : (cm : ℝ) ≤ y + 1 := by
    rw [hcmdef, hy]; push_cast
    have : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le
    linarith
  have hε14 : 0 ≤ 1 / 4 - ε := by linarith
  have hσR : ((s : ℝ) + 2) * σ ≤ (1 / 4 - ε) * (y + 1) := by
    have h1 : (σ : ℝ) ≤ (1 / 4 - ε) * ((n : ℝ) / k + 1) / ((s : ℝ) + 2) :=
      hσdef ▸ Nat.floor_le (by positivity)
    rw [le_div_iff₀ (by positivity)] at h1
    rw [← hy] at h1
    linarith
  have hσR' : ((s : ℝ) + 1) * (σ + 1) ≤ (y + 1) / 4 + T := by
    have h1 : ((s : ℝ) + 1) * σ ≤ ((s : ℝ) + 2) * σ :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h2 : (1 / 4 - ε) * (y + 1) ≤ (y + 1) / 4 := by nlinarith
    nlinarith
  have hθ₁lo : a * n ≤ θ₁ := hθ₁def ▸ Nat.le_ceil _
  have hθ₁hi : (θ₁ : ℝ) ≤ a * n + 1 := hθ₁def ▸ natCast_ceil_le (by positivity)
  have hθ₃lo : b * n ≤ θ₃ := hθ₃def ▸ Nat.le_ceil _
  have hθ₃hi : (θ₃ : ℝ) ≤ b * n + 1 := hθ₃def ▸ natCast_ceil_le (by have := hBK.b0; positivity)
  have hθrlo : c * n ≤ θr := hθrdef ▸ Nat.le_ceil _
  have hθrhi : (θr : ℝ) ≤ c * n + 1 := hθrdef ▸ natCast_ceil_le (by have := hBK.c0; positivity)
  have hDR : (D : ℝ) ≤ d * n := hDdef ▸ Nat.floor_le (by positivity)
  have hb0 := hBK.b0
  have hcc0 := hBK.c0
  have hθ₁0 : 0 < θ₁ := by
    have : (0 : ℝ) < θ₁ := lt_of_lt_of_le (by positivity) hθ₁lo
    exact_mod_cast this
  have hθ₃0 : 0 < θ₃ := by
    have : (0 : ℝ) < θ₃ := lt_of_lt_of_le (by positivity) hθ₃lo
    exact_mod_cast this
  have hθr0 : 0 < θr := by
    have : (0 : ℝ) < θr := lt_of_lt_of_le (by positivity) hθrlo
    exact_mod_cast this
  have hq0' : 0 < q := by exact_mod_cast hq0
  -- the main real bounds
  have hRk : ((s : ℝ) + 2) * k ≤ T ^ 2 := by nlinarith
  have hℓR : (ℓ : ℝ) ≤ 3 * T ^ 4 * (d * n) * (y + 1) := by
    rw [hℓdef]; push_cast
    have h1 : (D : ℝ) * cm ≤ d * n * (y + 1) :=
      mul_le_mul hDR hcmR (Nat.cast_nonneg _) (by positivity)
    have h2 : ((s : ℝ) + 2) ^ 2 * (k : ℝ) ^ 2 ≤ T ^ 4 := by
      have := mul_le_mul hRk hRk (by positivity) (by positivity)
      nlinarith
    have h3 : ((s : ℝ) + 2) ^ 2 * (k : ℝ) ^ 2 * (3 * ((D : ℝ) * cm)) ≤
        T ^ 4 * (3 * (d * n * (y + 1))) :=
      mul_le_mul h2 (by linarith) (by positivity) (by positivity)
    linarith
  set RDb : ℝ := T ^ 2 * (2 * (y + 1) / q + q + 1) with hRDb
  have hRDR : (RD : ℝ) ≤ RDb := by
    rw [hRD, rookDegK]
    push_cast
    have h1 : ((cm / q : ℕ) : ℝ) ≤ (cm : ℝ) / q := Nat.cast_div_le
    have h2 : (cm : ℝ) / q ≤ (y + 1) / q := div_le_div_of_nonneg_right hcmR hq0.le
    have h3 : (k : ℝ) * ((s : ℝ) + 2) ≤ T ^ 2 := by linarith
    have h4 : 2 * ((cm / q : ℕ) : ℝ) + q + 1 ≤ 2 * (y + 1) / q + q + 1 := by
      have : 2 * (y + 1) / q = 2 * ((y + 1) / q) := by ring
      rw [this]; linarith
    have h5 : (0 : ℝ) ≤ 2 * ((cm / q : ℕ) : ℝ) + q + 1 := by positivity
    calc (k : ℝ) * ((s : ℝ) + 2) * (2 * ((cm / q : ℕ) : ℝ) + q + 1)
        ≤ T ^ 2 * (2 * ((cm / q : ℕ) : ℝ) + q + 1) := mul_le_mul_of_nonneg_right h3 h5
      _ ≤ T ^ 2 * (2 * (y + 1) / q + q + 1) := mul_le_mul_of_nonneg_left h4 (by positivity)
  have hRDb0 : 0 ≤ RDb := by rw [hRDb]; positivity
  -- the rook terms
  have hrook1 : T ^ 4 * (2 * (y + 1) / q) ≤ γ' * (y + 1) / 2 ^ 19 := by
    have := hBK.rq' (Y := 2 * (y + 1)) (by positivity)
    have e : T ^ 4 * (2 * (y + 1) / q) = T ^ 4 * (2 * (y + 1)) / q := by ring
    rw [e]; linarith
  have hRDbT : T ^ 2 * RDb ≤ γ' * (y + 1) / 2 ^ 19 + T ^ 4 * (q + 1) := by
    rw [hRDb]
    have e : T ^ 2 * (T ^ 2 * (2 * (y + 1) / q + q + 1)) =
        T ^ 4 * (2 * (y + 1) / q) + T ^ 4 * (q + 1) := by ring
    rw [e]; linarith
  -- small terms in `a n`
  have han := hBK.an_small hny
  have han' : T * (a * n) ≤ γ' * y / 2 ^ 20 := by
    have : T * (a * n) ≤ T ^ 4 * (a * n) := mul_le_mul_of_nonneg_right
      (by have := hBK.Tpow (m₁ := 1) (m₂ := 4) (by norm_num); simpa using this) (by positivity)
    linarith
  have han'' : a * n ≤ γ' * y / 2 ^ 20 := by
    have : a * n ≤ T * (a * n) := le_mul_of_one_le_left (by positivity) hT1
    linarith
  -- the copies degree `Δe`
  set Δ1 : ℕ := θ₁ + K + 0 * K with hΔ1
  set De : ℕ := Δ1 + (θ₁ + A + O * Δ1 * A) with hDe
  have hΔ1R : (Δ1 : ℝ) ≤ a * n + 1 + T := by rw [hΔ1]; push_cast; linarith
  have hQ2R : ((θ₁ + A + O * Δ1 * A : ℕ) : ℝ) ≤ 3 * T ^ 2 * (a * n) + 7 * T ^ 3 := by
    push_cast
    have h1 : (O : ℝ) * Δ1 * A ≤ T * Δ1 * T := by gcongr
    have h2 : T * (Δ1 : ℝ) * T ≤ T * (a * n + 1 + T) * T := by gcongr
    have h3 : (θ₁ : ℝ) ≤ a * n + 1 := hθ₁hi
    have h4 : a * n ≤ T ^ 2 * (a * n) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hT1)
    have h5 : T ≤ T ^ 3 := by
      have := hBK.Tpow (m₁ := 1) (m₂ := 3) (by norm_num); simpa using this
    have h6 : T ^ 2 ≤ T ^ 3 := hBK.Tpow (by norm_num)
    have h7 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ hT1
    have h8 : 0 ≤ a * n := by positivity
    linarith
  have hDeR : (De : ℝ) ≤ 4 * T ^ 2 * (a * n) + 9 * T ^ 3 := by
    rw [hDe]; push_cast
    have := hQ2R; push_cast at this
    have h4 : a * n ≤ T ^ 2 * (a * n) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hT1)
    have h5 : T ≤ T ^ 3 := by
      have := hBK.Tpow (m₁ := 1) (m₂ := 3) (by norm_num); simpa using this
    have h7 : (1 : ℝ) ≤ T ^ 3 := one_le_pow₀ hT1
    linarith
  -- the copies degree `Δ₃`
  set D3 : ℕ := θ₃ + BD + 2 * RD * BD with hD3
  have hD3R : (D3 : ℝ) ≤ b * n + 1 + T + 2 * T * RDb := by
    rw [hD3]; push_cast
    have : (RD : ℝ) * BD ≤ RDb * T := mul_le_mul hRDR hBDT c4 hRDb0
    linarith
  have hbn := hBK.Tb_le (m := 3) le_rfl
  have hbnT : T * (b * n) ≤ γ' * n / 2 ^ 10 := hBK.bn_deg hn0.le
  have hbnT2 : T ^ 2 * (b * n) ≤ γ' * n / 2 ^ 10 := by
    have := mul_le_mul_of_nonneg_right (hBK.Tb_le (m := 2) (by norm_num)) hn0.le
    linarith
  have hbny : T * (b * n) ≤ γ' * y / 2 ^ 10 := hBK.bn_small hny
  -- the constants
  have hγ4 : γ' ≤ 1 / 4 := hγ'ε.trans hε4
  have hγy : γ' * y ≤ y / 4 := by
    have := mul_le_mul_of_nonneg_right hγ4 hy0.le; linarith
  have hq1' : (1 : ℝ) ≤ (q : ℝ) + 1 := by linarith
  have hq4 : (1 : ℝ) ≤ ((q : ℝ) + 1) ^ 4 := one_le_pow₀ hq1'
  set M : ℝ := T ^ 8 * ((q : ℝ) + 1) ^ 4 with hM
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hTQ : 2 ^ 38 * M ≤ 2 ^ 40 * T ^ 12 * ((q : ℝ) + 1) ^ 4 := by
    have h1 : T ^ 8 ≤ T ^ 12 := hBK.Tpow (by norm_num)
    have h2 : (0 : ℝ) ≤ ((q : ℝ) + 1) ^ 4 := by positivity
    have h3 := mul_le_mul_of_nonneg_right h1 h2
    have h4 : (0 : ℝ) ≤ T ^ 12 * ((q : ℝ) + 1) ^ 4 := by positivity
    rw [hM]; linarith
  have hCbig : ∀ C : ℝ, C ≤ 2 ^ 38 * M → C ≤ γ' * y := fun C hC => hBK.bigγ (hC.trans hTQ)
  have hT8M : T ^ 8 ≤ M := le_mul_of_one_le_right (by positivity) hq4
  have hTM : ∀ m ≤ 8, T ^ m ≤ M := fun m hm => (hBK.Tpow hm).trans hT8M
  have hM1 : 1 ≤ M := by have := hTM 0 (by norm_num); simpa using this
  have hT1M : T ≤ M := by have := hTM 1 (by norm_num); simpa using this
  have hT8qM : T ^ 8 * ((q : ℝ) + 1) ≤ M :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hq1' (by norm_num)) (by positivity)
  have hT4q4M : T ^ 4 * (q : ℝ) ^ 4 ≤ M := by
    have h1 : (q : ℝ) ^ 4 ≤ ((q : ℝ) + 1) ^ 4 := by gcongr; linarith
    exact mul_le_mul (hBK.Tpow (by norm_num)) h1 (by positivity) (by positivity)
  have hT3q2M : T ^ 3 * (q : ℝ) ^ 2 ≤ M := by
    have h1 : (q : ℝ) ^ 2 ≤ ((q : ℝ) + 1) ^ 4 := by
      have : (q : ℝ) ^ 2 ≤ ((q : ℝ) + 1) ^ 2 := by gcongr; linarith
      exact this.trans (pow_le_pow_right₀ hq1' (by norm_num))
    exact mul_le_mul (hBK.Tpow (by norm_num)) h1 (by positivity) (by positivity)
  have hq2M : (q : ℝ) ^ 2 ≤ M := by
    have : (q : ℝ) ^ 2 ≤ T ^ 3 * (q : ℝ) ^ 2 :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hT1)
    linarith
  have hT8q : T ^ 8 * (y + 1) / q ≤ γ' * (y + 1) / 2 ^ 20 := by
    rw [div_le_div_iff₀ hq0 (by norm_num)]
    have := mul_le_mul_of_nonneg_right hqlo (by positivity : (0 : ℝ) ≤ y + 1)
    linarith
  have hT8c : 2 ^ 12 * (T ^ 8 * ((q : ℝ) + 1)) ≤ γ' * y / 2 ^ 20 := by
    have := hCbig (2 ^ 32 * (T ^ 8 * ((q : ℝ) + 1))) (by linarith)
    linarith
  have hy1 : (1 : ℝ) ≤ y := hBK.big (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hT1)) hq4)
  have hn1 : (1 : ℝ) ≤ n := by linarith
  have hεn : 0 ≤ ε * n := by positivity
  have hεk : 0 ≤ ε * k := by positivity
  have hγn : γ' * n ≤ n / 4 := by
    have := mul_le_mul_of_nonneg_right hγ4 hn0.le; linarith
  have hγyn : γ' * y ≤ γ' * n := mul_le_mul_of_nonneg_left hyn hγ'0.le
  have hTT2 : T ≤ T ^ 2 := by have := hBK.Tpow (m₁ := 1) (m₂ := 2) (by norm_num); simpa using this
  have hT25 : T ^ 2 ≤ T ^ 5 := hBK.Tpow (by norm_num)
  have hT35 : T ^ 3 ≤ T ^ 5 := hBK.Tpow (by norm_num)
  have hT45 : T ^ 4 ≤ T ^ 5 := hBK.Tpow (by norm_num)
  have hT34 : T ^ 3 ≤ T ^ 4 := hBK.Tpow (by norm_num)
  have hT24 : T ^ 2 ≤ T ^ 4 := hBK.Tpow (by norm_num)
  have hT14 : T ≤ T ^ 4 := by have := hBK.Tpow (m₁ := 1) (m₂ := 4) (by norm_num); simpa using this
  -- the rook degree, weighted
  have hRDb6 : T ^ 6 * RDb ≤ γ' * (y + 1) / 2 ^ 19 + T ^ 8 * ((q : ℝ) + 1) := by
    rw [hRDb]
    have e : T ^ 6 * (T ^ 2 * (2 * (y + 1) / q + q + 1)) =
        2 * (T ^ 8 * (y + 1) / q) + T ^ 8 * ((q : ℝ) + 1) := by ring
    rw [e]; linarith
  have hRDbm : ∀ m ≤ 6, T ^ m * RDb ≤ T ^ 6 * RDb := fun m hm =>
    mul_le_mul_of_nonneg_right (hBK.Tpow hm) hRDb0
  have hR2 := hRDbm 2 (by norm_num)
  have hR3 := hRDbm 3 (by norm_num)
  -- the quotients of the copies of `θ(D)`
  have hbinv : 2 * T ^ 3 * RDb = (2 ^ 11 * T ^ 6 * RDb / γ') * b := by
    rw [hb]
    field_simp
  have hX3core : 2 ^ 11 * T ^ 6 * RDb / γ' ≤ (y + 1) / 2 ^ 8 + y / 2 ^ 20 := by
    rw [div_le_iff₀ hγ'0]
    have h0 : 0 ≤ γ' * y := by positivity
    linarith [hRDb6, hT8c]
  have hX3gen : ∀ (X : ℕ) (u : ℝ), (X : ℝ) ≤ u * ((2 * T ^ 3 * RDb) * n) → 0 ≤ u →
      (((X / θ₃ : ℕ) : ℝ)) ≤ u * ((y + 1) / 2 ^ 8 + y / 2 ^ 20) := by
    intro X u hX hu
    refine Nat.cast_div_le.trans ?_
    rw [div_le_iff₀ (by exact_mod_cast hθ₃0)]
    have h3 : (2 * T ^ 3 * RDb) * n ≤ ((y + 1) / 2 ^ 8 + y / 2 ^ 20) * (b * n) := by
      rw [hbinv, show (2 ^ 11 * T ^ 6 * RDb / γ') * b * n =
        (2 ^ 11 * T ^ 6 * RDb / γ') * (b * n) by ring]
      exact mul_le_mul_of_nonneg_right hX3core (by positivity)
    have h5 : ((y + 1) / 2 ^ 8 + y / 2 ^ 20) * (b * n) ≤
        ((y + 1) / 2 ^ 8 + y / 2 ^ 20) * θ₃ := mul_le_mul_of_nonneg_left hθ₃lo (by positivity)
    calc (X : ℝ) ≤ u * ((2 * T ^ 3 * RDb) * n) := hX
      _ ≤ u * (((y + 1) / 2 ^ 8 + y / 2 ^ 20) * θ₃) :=
          mul_le_mul_of_nonneg_left (h3.trans h5) hu
      _ = u * ((y + 1) / 2 ^ 8 + y / 2 ^ 20) * θ₃ := by ring
  -- the quotients of the copies of `θ(K(N))`
  have hTd6 : T ^ 7 * d ≤ a / 2 ^ 12 := hBK.Td
  have hX1gen : ∀ (X : ℕ), (X : ℝ) ≤ 6 * T ^ 7 * (d * n) * (y + 1) →
      (((X / θ₁ : ℕ) : ℝ)) ≤ 6 * (y + 1) / 2 ^ 12 := by
    intro X hX
    refine Nat.cast_div_le.trans ?_
    rw [div_le_iff₀ (by exact_mod_cast hθ₁0)]
    have h1 : 6 * T ^ 7 * (d * n) * (y + 1) = 6 * (T ^ 7 * d) * (n * (y + 1)) := by ring
    have h2 : 6 * (T ^ 7 * d) * (n * (y + 1)) ≤ 6 * (a / 2 ^ 12) * (n * (y + 1)) := by
      have := mul_le_mul_of_nonneg_right hTd6 (by positivity : (0 : ℝ) ≤ n * (y + 1))
      linarith
    have h3 : 6 * (a / 2 ^ 12) * (n * (y + 1)) = 6 * (y + 1) / 2 ^ 12 * (a * n) := by ring
    have h4 : 6 * (y + 1) / 2 ^ 12 * (a * n) ≤ 6 * (y + 1) / 2 ^ 12 * θ₁ :=
      mul_le_mul_of_nonneg_left hθ₁lo (by positivity)
    linarith
  have hs1T : (s : ℝ) + 1 ≤ T := by linarith
  have hs1k : ((s : ℝ) + 1) * k ≤ T ^ 2 := by
    have := mul_le_mul hs1T hkT (Nat.cast_nonneg _) hT0.le; linarith
  have hT3an : T ^ 3 * (a * n) ≤ T ^ 4 * (a * n) :=
    mul_le_mul_of_nonneg_right hT34 (by positivity)
  have hT2an : T ^ 2 * (a * n) ≤ T ^ 4 * (a * n) :=
    mul_le_mul_of_nonneg_right hT24 (by positivity)
  -- `(s+1) k σ` and `(s+1) cm`
  have hkσ : 2 * ((s : ℝ) + 1) * (k * σ) ≤ (1 / 2 - 2 * ε) * (n + k) := by
    have h1 : ((s : ℝ) + 1) * σ ≤ ((s : ℝ) + 2) * σ :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h2 : 2 * (k : ℝ) * (((s : ℝ) + 1) * σ) ≤ 2 * k * ((1 / 4 - ε) * (y + 1)) :=
      mul_le_mul_of_nonneg_left (h1.trans hσR) (by positivity)
    have e : (1 / 2 - 2 * ε) * (n + k) = 2 * k * ((1 / 4 - ε) * (y + 1)) := by rw [hny]; ring
    linarith
  have hcmε : 2 * ((s : ℝ) + 1) * cm ≤ ε * n / 4 + 2 * ((s : ℝ) + 2) := by
    have h1 : 8 * ((s : ℝ) + 2) * y ≤ k * ε * y := mul_le_mul_of_nonneg_right hkε hy0.le
    have h2 : ((s : ℝ) + 1) * cm ≤ ((s : ℝ) + 2) * (y + 1) :=
      mul_le_mul (by linarith) hcmR (Nat.cast_nonneg _) (by positivity)
    have e : k * ε * y = ε * n := by rw [hny]; ring
    linarith
  -- room 1
  have hroom₁ : (s + 1) * Δ1 + 2 * ℓ * K ^ 2 / θ₁ + K < c₀ - (s + 1) * (σ + 1) := by
    have hX := hX1gen (2 * ℓ * K ^ 2) (by
      push_cast
      have hK2 : (K : ℝ) ^ 2 ≤ T ^ 2 := by gcongr
      have h1 : 2 * (ℓ : ℝ) * K ^ 2 ≤ 2 * (3 * T ^ 4 * (d * n) * (y + 1)) * T ^ 2 := by gcongr
      have h2 : T ^ 6 ≤ T ^ 7 := hBK.Tpow (by norm_num)
      have h3 : 0 ≤ d * n * (y + 1) := by positivity
      have h4 : T ^ 6 * (d * n * (y + 1)) ≤ T ^ 7 * (d * n * (y + 1)) :=
        mul_le_mul_of_nonneg_right h2 h3
      linarith)
    have h : (((s + 1) * Δ1 + 2 * ℓ * K ^ 2 / θ₁ + K + (s + 1) * (σ + 1) : ℕ) : ℝ) < c₀ := by
      push_cast
      have h1 : ((s : ℝ) + 1) * Δ1 ≤ T * (a * n + 1 + T) := by gcongr
      have hC := hCbig (4 * T ^ 2 + 4) (by linarith [hTM 2 (by norm_num)])
      linarith
    have := Nat.cast_lt.1 h
    omega
  -- room 2
  have hroom₂ : 2 * (s + 1) * (θ₁ + A + O * Δ1 * A) + 2 * (ℓ * O) * A ^ 2 / θ₁ + A <
      n - 2 * (s + 1) * (k * σ + cm + Δ1) - 2 * (s + 1) - K := by
    have hX := hX1gen (2 * (ℓ * O) * A ^ 2) (by
      push_cast
      have hA2 : (A : ℝ) ^ 2 ≤ T ^ 2 := by gcongr
      have h1 : 2 * ((ℓ : ℝ) * O) * A ^ 2 ≤ 2 * (3 * T ^ 4 * (d * n) * (y + 1) * T) * T ^ 2 := by
        gcongr
      linarith)
    have h : ((2 * (s + 1) * (θ₁ + A + O * Δ1 * A) + 2 * (ℓ * O) * A ^ 2 / θ₁ + A +
        2 * (s + 1) * (k * σ + cm + Δ1) + 2 * (s + 1) + K : ℕ) : ℝ) < n := by
      have hQ := hQ2R
      push_cast at hQ ⊢
      have h1 : ((s : ℝ) + 1) * ((θ₁ : ℝ) + A + O * Δ1 * A) ≤
          T * (3 * T ^ 2 * (a * n) + 7 * T ^ 3) := by gcongr
      have h2 : ((s : ℝ) + 1) * Δ1 ≤ T * (a * n + 1 + T) := by gcongr
      have hC := hCbig (14 * T ^ 4 + 10 * T ^ 2 + 10 * T + k) (by
        linarith [hTM 4 (by norm_num), hTM 2 (by norm_num)])
      linarith
    have := Nat.cast_lt.1 h
    omega
  -- the copies of `θ(D)`: degrees
  have hθD3 : (θ₃ : ℝ) ≤ D3 := by
    have : θ₃ ≤ D3 := by rw [hD3, add_assoc]; exact Nat.le_add_right _ _
    exact_mod_cast this
  have hD30 : (0 : ℝ) ≤ D3 := Nat.cast_nonneg _
  have hTD3 : T * (D3 : ℝ) ≤ T * (b * n + 1 + T + 2 * T * RDb) :=
    mul_le_mul_of_nonneg_left hD3R hT0.le
  have hT2D3 : T ^ 2 * (D3 : ℝ) ≤ T ^ 2 * (b * n + 1 + T + 2 * T * RDb) :=
    mul_le_mul_of_nonneg_left hD3R (by positivity)
  -- room 3
  have hroom₃ : (s + 1) * D3 + 2 * ((s + 2) * n * RD) * BD ^ 2 / θ₃ + BD <
      c₀ - (s + 1) * (σ + De + 1) := by
    have hX := hX3gen (2 * ((s + 2) * n * RD) * BD ^ 2) 1 (by
      push_cast
      calc 2 * (((s : ℝ) + 2) * n * RD) * (BD : ℝ) ^ 2 ≤ 2 * (T * n * RDb) * T ^ 2 := by gcongr
        _ = 1 * ((2 * T ^ 3 * RDb) * n) := by ring) zero_le_one
    have h : (((s + 1) * D3 + 2 * ((s + 2) * n * RD) * BD ^ 2 / θ₃ + BD +
        (s + 1) * (σ + De + 1) : ℕ) : ℝ) < c₀ := by
      push_cast
      have h1 : ((s : ℝ) + 1) * D3 ≤ T * D3 := mul_le_mul_of_nonneg_right hs1T hD30
      have h2 : ((s : ℝ) + 1) * De ≤ T * (4 * T ^ 2 * (a * n) + 9 * T ^ 3) := by gcongr
      have hC := hCbig (10 * T ^ 4 + 4 * T ^ 2 + 4 * T + 2 * (T ^ 8 * ((q : ℝ) + 1)) + 2) (by
        linarith [hTM 4 (by norm_num), hTM 2 (by norm_num)])
      linarith
    have := Nat.cast_lt.1 h
    omega
  -- room 4
  have hroom₄ : 2 * (s + 1) * (θ₃ + AD + 2 * D3 * AD) + 2 * ((s + 2) * n * RD * 2) * AD ^ 2 / θ₃ +
      AD < n - 2 * (s + 1) * (k * (σ + De) + cm + D3) - 2 * (s + 1) - BD := by
    have hX := hX3gen (2 * ((s + 2) * n * RD * 2) * AD ^ 2) 2 (by
      push_cast
      calc 2 * (((s : ℝ) + 2) * n * RD * 2) * (AD : ℝ) ^ 2 ≤ 2 * (T * n * RDb * 2) * T ^ 2 := by
            gcongr
        _ = 2 * ((2 * T ^ 3 * RDb) * n) := by ring) zero_le_two
    have h : ((2 * (s + 1) * (θ₃ + AD + 2 * D3 * AD) + 2 * ((s + 2) * n * RD * 2) * AD ^ 2 / θ₃ +
        AD + 2 * (s + 1) * (k * (σ + De) + cm + D3) + 2 * (s + 1) + BD : ℕ) : ℝ) < n := by
      push_cast
      have h1 : ((s : ℝ) + 1) * ((θ₃ : ℝ) + AD + 2 * D3 * AD) ≤ T * (D3 + T + 2 * D3 * T) := by
        gcongr
      have h2 : ((s : ℝ) + 1) * k * De ≤ T ^ 2 * (4 * T ^ 2 * (a * n) + 9 * T ^ 3) := by gcongr
      have h3 : ((s : ℝ) + 1) * D3 ≤ T * D3 := mul_le_mul_of_nonneg_right hs1T hD30
      have hC := hCbig (20 * (T ^ 8 * ((q : ℝ) + 1)) + 40 * T ^ 5 + 20 * T + k) (by
        linarith [hTM 5 (by norm_num)])
      linarith
    have := Nat.cast_lt.1 h
    omega
  -- room r
  have hE : ((D : ℝ) + De) ≤ 5 * T ^ 2 * (a * n) + 9 * T ^ 3 := by
    have h1 : d * n ≤ a * n := mul_le_mul_of_nonneg_right hBK.d_le_a hn0.le
    have h2 : a * n ≤ T ^ 2 * (a * n) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hT1)
    linarith
  have hTqa : T ^ 3 * (q : ℝ) ^ 4 * a ≤ 1 / 2 ^ 22 := by
    have h1 : T ^ 8 * (q : ℝ) ^ 4 * a = γ' / 2 ^ 20 := by rw [ha]; field_simp
    have h2 : T ^ 3 * (q : ℝ) ^ 4 * a ≤ T ^ 8 * (q : ℝ) ^ 4 * a :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hBK.Tpow (by norm_num))
        (by positivity)) ha0.le
    linarith
  have hyk : (y + 1) / (k * y) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hk1 hy0.le
    linarith
  have hroomr : 2 * (θr + 3 + (D + De) * 3) + 2 * (cm * (D + De)) * 3 ^ 2 / θr + 3 <
      c₀ / q ^ 2 - 2 := by
    have hq2 : 0 < q ^ 2 := by positivity
    suffices hsuff : (2 * (θr + 3 + (D + De) * 3) + 2 * (cm * (D + De)) * 3 ^ 2 / θr + 3 + 3) *
        q ^ 2 ≤ c₀ by
      have := (Nat.le_div_iff_mul_le hq2).2 hsuff
      omega
    have hcn : c * n = k * y / (16 * T * (q : ℝ) ^ 2) := by rw [hc, hny]; ring
    have hX5 : ((2 * (cm * (D + De)) * 3 ^ 2 / θr : ℕ) : ℝ) * (q : ℝ) ^ 2 ≤
        (y + 1) / 2 ^ 11 + 5184 * (T ^ 4 * (q : ℝ) ^ 4) := by
      have hcn0 : 0 < c * n := by positivity
      have h1 : ((2 * (cm * (D + De)) * 3 ^ 2 / θr : ℕ) : ℝ) ≤
          18 * (y + 1) * (5 * T ^ 2 * (a * n) + 9 * T ^ 3) / (c * n) := by
        refine Nat.cast_div_le.trans ?_
        push_cast
        have hnum : 2 * ((cm : ℝ) * (D + De)) * 9 ≤
            18 * (y + 1) * (5 * T ^ 2 * (a * n) + 9 * T ^ 3) := by
          have := mul_le_mul hcmR hE (by positivity) (by positivity)
          linarith
        calc 2 * ((cm : ℝ) * (D + De)) * 9 / θr
            ≤ 18 * (y + 1) * (5 * T ^ 2 * (a * n) + 9 * T ^ 3) / θr := by gcongr
          _ ≤ 18 * (y + 1) * (5 * T ^ 2 * (a * n) + 9 * T ^ 3) / (c * n) :=
              div_le_div_of_nonneg_left (by positivity) hcn0 hθrlo
      have key : 18 * (y + 1) * (5 * T ^ 2 * (a * n) + 9 * T ^ 3) / (c * n) * (q : ℝ) ^ 2 =
          1440 * (T ^ 3 * (q : ℝ) ^ 4 * a) * (y + 1) +
            2592 * (T ^ 4 * (q : ℝ) ^ 4) * ((y + 1) / (k * y)) := by
        rw [hcn, hny]; field_simp; ring
      have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2)
      rw [key] at h2
      have h3 : 1440 * (T ^ 3 * (q : ℝ) ^ 4 * a) * (y + 1) ≤ 1440 * (1 / 2 ^ 22) * (y + 1) := by
        gcongr
      have h4 : 2592 * (T ^ 4 * (q : ℝ) ^ 4) * ((y + 1) / (k * y)) ≤
          2592 * (T ^ 4 * (q : ℝ) ^ 4) * 2 := by gcongr
      linarith
    have h : (((2 * (θr + 3 + (D + De) * 3) + 2 * (cm * (D + De)) * 3 ^ 2 / θr + 3 + 3) *
        q ^ 2 : ℕ) : ℝ) ≤ c₀ := by
      push_cast
      have h1 : (θr : ℝ) * (q : ℝ) ^ 2 ≤ y / 16 + (q : ℝ) ^ 2 := by
        have h2 : c * n * (q : ℝ) ^ 2 ≤ y / 16 := by
          rw [hcn]
          have e : k * y / (16 * T * (q : ℝ) ^ 2) * (q : ℝ) ^ 2 = k * y / (16 * T) := by
            field_simp
          rw [e, div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right hkT hy0.le
          linarith
        have := mul_le_mul_of_nonneg_right hθrhi (by positivity : (0 : ℝ) ≤ (q : ℝ) ^ 2)
        linarith
      have h2 : ((D : ℝ) + De) * (q : ℝ) ^ 2 ≤ (5 * T ^ 2 * (a * n) + 9 * T ^ 3) * (q : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hE (by positivity)
      have h3 : T ^ 2 * (a * n) * (q : ℝ) ^ 2 ≤ γ' * y / 2 ^ 20 := by
        have e : T ^ 2 * (a * n) * (q : ℝ) ^ 2 = T ^ 2 * k * (a * (q : ℝ) ^ 2 * y) := by
          rw [hny]; ring
        have h4 : T ^ 2 * k ≤ T ^ 5 := by
          have := mul_le_mul_of_nonneg_left hkT (by positivity : (0 : ℝ) ≤ T ^ 2)
          have h5 : T ^ 2 * T ≤ T ^ 5 := by
            have := hBK.Tpow (m₁ := 3) (m₂ := 5) (by norm_num)
            have e3 : T ^ 2 * T = T ^ 3 := by ring
            linarith
          linarith
        have h6 : 0 ≤ a * (q : ℝ) ^ 2 * y := by positivity
        have h7 := mul_le_mul_of_nonneg_right h4 h6
        have h8 := mul_le_mul_of_nonneg_right hBK.Taq hy0.le
        rw [e]
        have e2 : T ^ 5 * (a * (q : ℝ) ^ 2 * y) = T ^ 5 * a * (q : ℝ) ^ 2 * y := by ring
        linarith
      have hC := hCbig (20 * (q : ℝ) ^ 2 + 54 * (T ^ 3 * (q : ℝ) ^ 2) +
          5184 * (T ^ 4 * (q : ℝ) ^ 4) + 2) (by linarith)
      have hX5' := hX5
      push_cast at hX5'
      have hq20 : (0 : ℝ) ≤ (q : ℝ) ^ 2 := by positivity
      linarith
    exact_mod_cast h
  -- the maximum degree
  have hdegR : ((De + (D3 + (θ₃ + AD + 2 * D3 * AD)) : ℕ) : ℝ) ≤ γ₂ * n := by
    push_cast
    have h1 : (De : ℝ) ≤ 4 * T ^ 2 * (a * n) + 9 * T ^ 3 := hDeR
    have h2 : (D3 : ℝ) * AD ≤ D3 * T := mul_le_mul_of_nonneg_left hADT hD30
    have h3 : (D3 : ℝ) ≤ T * D3 := le_mul_of_one_le_left hD30 hT1
    have hC := hCbig (2 * (9 * T ^ 3 + 5 * T + 4 * T ^ 2 + 8 * (T ^ 8 * ((q : ℝ) + 1)))) (by
      linarith [hTM 3 (by norm_num), hTM 2 (by norm_num)])
    have hγn' : γ' * n ≤ γ₂ * n := mul_le_mul_of_nonneg_right hγ'γ hn0.le
    have hγ1 : γ' ≤ γ' * n := le_mul_of_one_le_right hγ'0.le hn1
    linarith
  -- applying Lemma 10.1
  have hne : (univ.filter fun w => part w = 0).Nonempty := by
    rw [← card_pos, hpart]
    exact_mod_cast hn0
  obtain ⟨w₀, -⟩ := hne
  have hσK : ∀ x (v : KV k s), part x ≠ v.2 →
      #((cellK part P v).filter fun w => ¬ G.Adj x w) ≤ σ := by
    intro x v hv
    rw [hσdef]
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by positivity)]
    have := hnon v.1 v.1.isLt x v.2 hv
    unfold cellK
    linarith
  have hc₀K : ∀ v : KV k s, c₀ ≤ #(cellK part P v) := fun v => hc₀def ▸ (hsize v.1 v.1.isLt v.2).1
  have hcmK : ∀ v : KV k s, #(cellK part P v) ≤ cm := fun v => hcmdef ▸ (hsize v.1 v.1.isLt v.2).2
  subst hRD hK hA hO hBD hAD
  obtain ⟨B, hBG, hBdec, hBdeg, hBloc, hBbal⟩ := exists_balancingK hs G part P (k := k) (n := n)
    (N := N) (ℓ := ℓ) (θ₁ := θ₁) (θ₂ := θ₁) (θ₃ := θ₃) (θ₄ := θ₃) (θr := θr) (q := q) (σ := σ)
    (c₀ := c₀) (cm := cm) (D := D) w₀ hG3 hpart hcover hdisjP hN hσK hc₀K hcmK hq0' hθ₁0 hθ₁0
    hθ₃0 hθ₃0 hθr0 hroom₁ hroom₂ hroom₃ hroom₄ hroomr (le_of_eq hℓdef.symm)
  refine ⟨B, hBG, hBdec, fun x => ?_, hBloc, fun H hHB hHdiv hHP2 => hBbal H hHB hHdiv ?_⟩
  · exact (Nat.cast_le.2 (hBdeg x)).trans hdegR
  · intro i v j j' hj hj'
    have h := hHP2 i v j j' hj hj'
    by_cases hle : dg H v (Vortex.cls part (P i) j) ≤ dg H v (Vortex.cls part (P i) j')
    · omega
    · have hk' : ((dg H v (Vortex.cls part (P i) j) - dg H v (Vortex.cls part (P i) j') : ℕ) :
          ℝ) ≤ d * n := by
        rw [Nat.cast_sub (by omega)]; linarith
      have := Nat.le_floor hk'
      rw [← hDdef] at this
      omega

end BKLOTGen.Bal
