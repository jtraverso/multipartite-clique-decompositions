/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Lemma112KrAux

/-!
# One step of the iteration of §11 for `K_r`

Let `L` be the current leftover: the edges of `G` inside the parts of level `q`, except for a set
`H` of edges crossing the parts of level `q + 1` (and avoiding `R_{q+1}`) of small maximum degree.
Inside a part `S = Pt q i`, Lemma 11.1 for `K_r` (with the children of `S` as partition, the
reserve `R_{q+1}` and `G₀` the edges inside the parts of level `q + 2` or in `R_{q+2}`) covers all
edges of `L` between the children of `S`, using a set `H_S` of edges inside the children which
cross the parts of level `q + 2` and avoid `R_{q+2}`. Its hypotheses come from Corollary 7.5 for
`nc = r` classes; the link density (f) comes from `Vortex.cor75_iv_Kr` and `1 - 1/(16 r) ≤ δ`.
-/

@[expose] public section

open Finset

namespace BKLOTGen

open BKLOT (dg nbIn codeg edeg crossE crossK insideE rd rd_mul_card dg_le_card dg_eq_of_agree
  dg_sdiff_le dg_le_edeg' mem_nbIn natCast_div_ge)
open Vortex (cls cls_subset part_of_mem_cls)

-- the proof is a long elaboration
set_option maxHeartbeats 8000000 in
/-- **One step of the iteration for `K_r`.** -/
theorem step112Kr {t : ℕ} (ht : 2 ≤ t) {δ : ℝ} (hδ : 1 - 1 / (16 * ((t : ℝ) + 1)) ≤ δ)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hδε : δ + ε ≤ 1) {k : ℕ}
    (hkT : 256 * ((t : ℝ) + 1) / ε ≤ k) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ≤ ε / (2 ^ (t + 40) * ((t : ℝ) + 1) ^ 4 * (k : ℝ) ^ 2)) :
    ∃ η : ℝ, 0 < η ∧ (ApproxThresholdLE (t + 1) η δ →
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ M₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
      [DecidableRel G.Adj] (part : W → Fin (t + 1)) (n ℓ : ℕ) (α γ : ℝ)
      (Pt : ℕ → ℕ → Finset W) (R : ℕ → Finset (Sym2 W)) (L H : Finset (Sym2 W)) (q i N : ℕ),
      α ≤ α₀ →
      Vortex.Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε) (ρ := ρ) (γ := γ)
        Pt R →
      (∀ x y, G.Adj x y → part x ≠ part y) →
      (∀ v (j : Fin (t + 1)), j ≠ part v → (δ + ε) * n ≤ #((cls part univ j).filter (G.Adj v))) →
      q < ℓ → i < k ^ q → (∀ j, #(cls part (Pt q i) j) = N) → M₀ ≤ N →
      (∀ e, e ∈ L ↔ e ∈ G.edgeFinset ∧ (∃ t < k ^ q, ∀ v ∈ e, v ∈ Pt q t) ∧ e ∉ H) →
      (∀ e ∈ H, e ∈ crossE Pt k (q + 1) G.edgeFinset ∧ e ∉ R (q + 1)) →
      (∀ v ∈ Pt q i, (edeg H v : ℝ) ≤ ε / 64 * N / k) →
      (∀ v j j', j ≠ part v → j' ≠ part v →
        dg L v (cls part univ j) = dg L v (cls part univ j')) →
      ∃ HS ⊆ insideE (Pt q i) L,
        (∀ e ∈ HS, (∃ r < k, ∀ v ∈ e, v ∈ Pt (q + 1) (k * i + r)) ∧
          (q + 1 < ℓ → e ∈ crossE Pt k (q + 2) G.edgeFinset ∧ e ∉ R (q + 2))) ∧
        HasKDecomp (t + 1)
          (crossK (fun r => Pt (q + 1) (k * i + r)) k (insideE (Pt q i) L) ∪ HS) ∧
        ∀ v, (edeg HS v : ℝ) ≤ 4 * ((t : ℝ) + 1) ^ 3 * ρ * N) := by
  have hT3 : (3 : ℝ) ≤ (t : ℝ) + 1 := by
    have : (2 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have hkε : 256 * ((t : ℝ) + 1) ≤ k * ε := by rwa [div_le_iff₀ hε] at hkT
  have hk : 256 / ε ≤ (k : ℝ) := by
    rw [div_le_iff₀ hε]; linarith
  have hk256 : (256 : ℝ) ≤ k := by
    refine le_trans ?_ hk
    rw [le_div_iff₀ hε]; linarith
  have hk1R : (1 : ℝ) ≤ k := by linarith
  have hk' : 64 * ((t : ℝ) + 1) / (ε / 4) ≤ (k : ℝ) := by
    have : 64 * ((t : ℝ) + 1) / (ε / 4) = 256 * ((t : ℝ) + 1) / ε := by field_simp; ring
    rw [this]; exact hkT
  have h2t : (2 : ℝ) ^ (t + 40) = 2 ^ (t + 32) * 2 ^ 8 := by rw [← pow_add]
  have hden : (4 : ℝ) * (2 ^ (t + 32) * ((t : ℝ) + 1) ^ 4 * k) ≤
      2 ^ (t + 40) * ((t : ℝ) + 1) ^ 4 * (k : ℝ) ^ 2 := by
    rw [h2t]
    have h0 : (0 : ℝ) ≤ 2 ^ (t + 32) * ((t : ℝ) + 1) ^ 4 * k := by positivity
    have : (4 : ℝ) ≤ 2 ^ 8 * k := by linarith
    nlinarith
  have hρ' : ρ ≤ ε / 4 / (2 ^ (t + 32) * ((t : ℝ) + 1) ^ 4 * k) := by
    refine hρ.trans ?_
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    exact mul_le_mul_of_nonneg_left hden hε.le
  have hρk : ρ * (2 ^ (t + 40) * ((t : ℝ) + 1) ^ 4 * (k : ℝ) ^ 2) ≤ ε := by
    rwa [le_div_iff₀ (by positivity)] at hρ
  have hbig2 : (2 : ℝ) ^ 31 * (k : ℝ) ^ 2 * (512 * ((t : ℝ) + 1) ^ 3) ≤
      2 ^ (t + 40) * ((t : ℝ) + 1) ^ 4 * (k : ℝ) ^ 2 := by
    have h1 : (2 : ℝ) ^ 40 ≤ 2 ^ (t + 40) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : ((t : ℝ) + 1) ^ 3 ≤ ((t : ℝ) + 1) ^ 4 :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    have h3 : (2 : ℝ) ^ 40 * ((t : ℝ) + 1) ^ 3 ≤ 2 ^ (t + 40) * ((t : ℝ) + 1) ^ 4 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)
    have e : (2 : ℝ) ^ 31 * (k : ℝ) ^ 2 * (512 * ((t : ℝ) + 1) ^ 3) =
        2 ^ 40 * ((t : ℝ) + 1) ^ 3 * (k : ℝ) ^ 2 := by ring
    rw [e]; exact h4
  have hρT : ρ * (512 * ((t : ℝ) + 1) ^ 3) * (k : ℝ) ^ 2 ≤ ε / 2 ^ 31 := by
    rw [le_div_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left hbig2 hρ0.le
    nlinarith
  have hρε64 : ρ ≤ ε / 64 := by
    have h1 : (1 : ℝ) ≤ 512 * ((t : ℝ) + 1) ^ 3 * (k : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((t : ℝ) + 1) ^ 3 := one_le_pow₀ (by linarith)
      have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk1R
      nlinarith
    have : ρ ≤ ρ * (512 * ((t : ℝ) + 1) ^ 3) * (k : ℝ) ^ 2 := by nlinarith
    have : ε / 2 ^ 31 ≤ ε / 64 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith
    linarith
  obtain ⟨η, hη, h111'⟩ := lemma111Kr_on ht hδ (ε := ε / 4) (by positivity) (by linarith)
    (by linarith) hk' hρ0 hρ'
  refine ⟨η, hη, fun happ => ?_⟩
  obtain ⟨α₁₁, hα₁₁, n₁₁, h111⟩ := h111' happ
  refine ⟨min (α₁₁ / 2) (min (ε / 64) (ρ * ε / 64)),
    lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    n₁₁ + ⌈2 ^ 20 * (k : ℝ) ^ 2 / ε⌉₊, fun W _ _ G _ part n ℓ α γ Pt R L H q i N hα h hG3 hdeg hq
      hi hN hMN hL hH hHdeg hLbal => ?_⟩
  classical
  have hαα : α ≤ α₁₁ / 2 := hα.trans (min_le_left _ _)
  have hαε : α ≤ ε / 64 := hα.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hαρε : α ≤ ρ * ε / 64 := hα.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hα0 : 0 < α := h.hα
  have hk0 := h.k_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hn11 : n₁₁ ≤ N := le_trans (Nat.le_add_right _ _) hMN
  have hNbig : 2 ^ 20 * (k : ℝ) ^ 2 / ε ≤ N := le_trans (Nat.le_ceil _)
    (by exact_mod_cast le_trans (Nat.le_add_left _ _) hMN)
  have hNk : 2 ^ 20 * (k : ℝ) / ε ≤ (N : ℝ) / k := by
    rw [le_div_iff₀ hkR]
    have : 2 ^ 20 * (k : ℝ) / ε * k = 2 ^ 20 * (k : ℝ) ^ 2 / ε := by ring
    linarith
  have hNk1 : (2 ^ 20 : ℝ) ≤ (N : ℝ) / k := by
    refine le_trans ?_ hNk
    rw [le_div_iff₀ hε]
    nlinarith
  set S := Pt q i with hS
  set C : ℕ → Finset W := fun r => Pt (q + 1) (k * i + r) with hC
  set E := insideE S L with hE
  set G0 : Finset (Sym2 W) := if q + 1 < ℓ then
    E.filter (fun e => (∃ t < k ^ (q + 2), ∀ v ∈ e, v ∈ Pt (q + 2) t) ∨ e ∈ R (q + 2)) else ∅
    with hG0
  set RS := insideE S (R (q + 1)) with hRS
  set dx : W → ℕ → Fin (t + 1) → ℝ := fun x r j =>
    dg (crossE Pt k (q + 1) G.edgeFinset) x (cls part (C r) j) with hdx
  -- membership facts
  have hLG : ∀ e ∈ L, e ∈ G.edgeFinset := fun e he => ((hL e).1 he).1
  have hCS : ∀ r < k, C r ⊆ S := fun r hr => h.child_sub hq hi hr
  have hmemE : ∀ x ∈ S, ∀ z ∈ S, (s(x, z) ∈ E ↔ s(x, z) ∈ L) := by
    intro x hx z hz
    simp only [hE, insideE, mem_filter]
    constructor
    · exact fun h' => h'.1
    · intro h'
      exact ⟨h', fun v hv => by rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption⟩
  have hLin : ∀ r < k, ∀ x ∈ C r, ∀ z ∈ C r, (s(x, z) ∈ L ↔ s(x, z) ∈ G.edgeFinset) := by
    intro r hr x hx z hz
    refine ⟨fun h' => hLG _ h', fun h' => (hL _).2 ⟨h', ⟨i, hi, fun v hv => ?_⟩, fun hH' => ?_⟩⟩
    · rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact hCS r hr hx
      · exact hCS r hr hz
    · have := (mem_filter.1 (hH _ hH').1).2 (k * i + r) (h.child_lt hi hr)
      exact this fun v hv => by rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption
  have hLS : ∀ x ∈ S, ∀ z ∈ S, s(x, z) ∈ G.edgeFinset → s(x, z) ∉ H → s(x, z) ∈ L := by
    intro x hx z hz hG' hH'
    refine (hL _).2 ⟨hG', ⟨i, hi, fun v hv => ?_⟩, hH'⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption
  -- sizes
  have hcsz := fun r (hr : r < k) j => h.child_size hq hi hN hr j
  have hcR : ∀ r < k, ∀ j, (N : ℝ) / k - 1 ≤ #(cls part (C r) j) ∧
      (#(cls part (C r) j) : ℝ) ≤ N / k + 1 := by
    intro r hr j
    obtain ⟨h1, h2⟩ := hcsz r hr j
    constructor
    · exact le_trans (natCast_div_ge N k hk0) (by exact_mod_cast h1)
    · have h3 : (#(cls part (C r) j) : ℝ) ≤ ((N / k : ℕ) : ℝ) + 1 := by exact_mod_cast h2
      have h4 : ((N / k : ℕ) : ℝ) ≤ N / k := Nat.cast_div_le
      linarith
  have hcpos : ∀ r < k, ∀ j, 0 < #(cls part (C r) j) := by
    intro r hr j
    have := (hcR r hr j).1
    have : (0 : ℝ) < #(cls part (C r) j) := by linarith
    exact_mod_cast this
  have hαcell : ∀ r < k, ∀ j, α * #(cls part (C r) j) ≤ α₁₁ * N / k := by
    intro r hr j
    have h1 := (hcR r hr j).2
    have h2 : (N : ℝ) / k + 1 ≤ 2 * (N / k) := by linarith
    have h3 : α * #(cls part (C r) j) ≤ α * (2 * (N / k)) := by
      have := mul_le_mul_of_nonneg_left (h1.trans h2) hα0.le
      linarith
    have h4 : α * (2 * (N / k)) ≤ α₁₁ / 2 * (2 * (N / k)) :=
      mul_le_mul_of_nonneg_right hαα (by positivity)
    have : α₁₁ / 2 * (2 * (N / k)) = α₁₁ * N / k := by ring
    linarith
  -- degrees of `G`
  have hrdV : ∀ v (j : Fin (t + 1)), j ≠ part v → δ + ε ≤ rd G v (cls part univ j) := by
    intro v j hj
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h.hn0
    rw [rd, h.hn j, le_div_iff₀ hn0]
    exact hdeg v j hj
  have hrdEq : ∀ v (j j' : Fin (t + 1)), j ≠ part v → j' ≠ part v →
      rd G v (cls part univ j) = rd G v (cls part univ j') := by
    intro v j j' hj hj'
    rw [rd, rd, h.hn j, h.hn j', h.hdiv v j j' hj hj']
  -- the application of Lemma 11.1
  have hadjG : ∀ x y, s(x, y) ∈ G.edgeFinset → G.Adj x y := fun x y h' => by
    rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h'
  have hnotX : ∀ e, (∃ r < k, ∀ v ∈ e, v ∈ C r) → e ∉ crossK C k E :=
    fun e ⟨r, hr, hall⟩ hX => (mem_filter.1 hX).2 r hr hall
  -- an edge of `E` inside a part of level `q + 1` lies inside a child
  have hinChild : ∀ e ∈ E, ∀ i' < k ^ (q + 1), (∀ v ∈ e, v ∈ Pt (q + 1) i') →
      ∃ r < k, ∀ v ∈ e, v ∈ C r := by
    intro e he i' hi' hall
    induction e using Sym2.ind with
    | _ a b =>
      have haS := (mem_filter.1 he).2 a (Sym2.mem_mk_left _ _)
      obtain ⟨r, hr, rfl⟩ := h.child_of_meet hq hi hi' haS (hall a (Sym2.mem_mk_left _ _))
      exact ⟨r, hr, hall⟩
  -- the edges of `G₀` lie inside the children
  have hG0in : ∀ e ∈ G0, e ∈ E ∧ ∃ r < k, ∀ v ∈ e, v ∈ C r := by
    intro e he
    by_cases hql : q + 1 < ℓ
    · rw [hG0, if_pos hql] at he
      obtain ⟨heE, hin⟩ := mem_filter.1 he
      refine ⟨heE, ?_⟩
      rcases hin with ⟨t, ht, hall⟩ | hR'
      · have hk0 := h.k_pos
        have ht' : t / k < k ^ (q + 1) := by
          rw [Nat.div_lt_iff_lt_mul hk0]
          calc t < k ^ (q + 2) := ht
            _ = k ^ (q + 1) * k := pow_succ k (q + 1)
        have hsub := h.hsub (q + 1) hql (t / k) ht' (t % k) (Nat.mod_lt _ hk0)
        rw [Nat.div_add_mod] at hsub
        exact hinChild e heE (t / k) ht' fun v hv => hsub (hall v hv)
      · obtain ⟨-, i', hi', hall⟩ := h.R_spec hql hR'
        exact hinChild e heE i' hi' hall
    · rw [hG0, if_neg hql] at he
      simp at he
  have hcls_sub : ∀ r < k, ∀ j, cls part (C r) j ⊆ S := fun r hr j =>
    (cls_subset _ _ _).trans (hCS r hr)
  -- degrees of `RS`
  have hRSdg : ∀ x ∈ S, ∀ T ⊆ S, dg RS x T = dg (R (q + 1)) x T := by
    intro x hx T hT
    refine dg_eq_of_agree fun z hz => ?_
    simp only [hRS, insideE, mem_filter]
    exact ⟨fun h' => h'.1, fun h' => ⟨h', fun v hv => by
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact hx
      · exact hT hz⟩⟩
  have hRSnb : ∀ x ∈ S, ∀ T ⊆ S, nbIn RS x T = nbIn (R (q + 1)) x T := by
    intro x hx T hT
    ext z
    simp only [mem_nbIn, hRS, insideE, mem_filter]
    constructor
    · rintro ⟨hz, h', -⟩; exact ⟨hz, h'⟩
    · rintro ⟨hz, h'⟩
      exact ⟨hz, h', fun v hv => by
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact hx
        · exact hT hz⟩
  -- degrees of `E` inside a child
  have hEin : ∀ r < k, ∀ y ∈ C r, ∀ T ⊆ C r, ∀ X : Finset (Sym2 W),
      (∀ z ∈ T, s(y, z) ∈ X ↔ s(y, z) ∈ E \ G0) → dg X y T = dg (E \ G0) y T :=
    fun r hr y hy T hT X hX => dg_eq_of_agree hX
  obtain ⟨HS, hHS, hdec, hdegS⟩ := h111 W part S C N E G0 RS dx hn11 hN
    (fun e he v hv => (mem_filter.1 he).2 v hv)
    (fun x y hxy => hG3 x y (hadjG x y (hLG _ (mem_filter.1 hxy).1)))
    (by
      intro v hv j j' hj hj'
      have key : ∀ c : Fin (t + 1), dg E v (cls part S c) = dg L v (cls part univ c) := by
        intro c
        unfold dg
        congr 1
        ext z
        simp only [mem_nbIn, cls, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨⟨-, hz⟩, he⟩; exact ⟨hz, (mem_filter.1 he).1⟩
        · rintro ⟨hz, he⟩
          obtain ⟨-, ⟨t, ht, hall⟩, -⟩ := (hL _).1 he
          have htv := h.part_unique hq.le ht hi (hall v (Sym2.mem_mk_left _ _)) hv
          subst htv
          have hzS : z ∈ S := hall z (Sym2.mem_mk_right _ _)
          exact ⟨⟨hzS, hz⟩, (hmemE v hv z hzS).2 he⟩
      rw [key, key]
      exact hLbal v j j' hj hj')
    (fun v hv => h.child_cover hq hi hv) hCS
    (fun r hr r' hr' hrr => h.child_disj hq hi hr hr' hrr)
    (fun r hr j => hcsz r hr j)
    (fun e he => mem_sdiff.2 ⟨(hG0in e he).1, hnotX e (hG0in e he).2⟩)
    (by
      intro e he
      obtain ⟨heR, hin⟩ := mem_filter.1 he
      obtain ⟨hX, -⟩ := h.R_spec hq heR
      have heG := (mem_filter.1 hX).1
      have heL : e ∈ L := (hL e).2 ⟨heG, ⟨i, hi, hin⟩, fun hH' => (hH e hH').2 heR⟩
      refine mem_filter.2 ⟨mem_filter.2 ⟨heL, hin⟩, fun r hr hall => ?_⟩
      exact (mem_filter.1 hX).2 (k * i + r) (h.child_lt hi hr) hall)
    (fun x r hr j => by simp only [hdx]; exact_mod_cast dg_le_card _ _ _)
    (by
      intro r hr x hx j j' hj hj'
      have hEG : ∀ c : Fin (t + 1), dg E x (cls part (C r) c) = dg G.edgeFinset x (cls part (C r) c) := by
        intro c
        refine dg_eq_of_agree fun z hz => ?_
        have hzC := cls_subset _ _ _ hz
        rw [hmemE x (hCS r hr hx) z (hCS r hr hzC), hLin r hr x hx z hzC]
      rw [hEG, hEG]
      have hlt := h.child_lt hi hr
      have h1 := h.hin (q + 1) (by omega) (k * i + r) hlt x hx j
      have h2 := h.hin (q + 1) (by omega) (k * i + r) hlt x hx j'
      have heq := hrdEq x j j' hj hj'
      have hsz := h.child_size_eq hq hi hN hr j j'
      have hpos := hcpos r hr j
      have e1 := rd_mul_card G x hpos
      have e2 := rd_mul_card G x (hsz ▸ hpos)
      rw [← hsz] at e2
      rw [← e1, ← e2]
      rw [abs_le] at h1 h2
      have hcR : (0 : ℝ) < #(cls part (C r) j) := by exact_mod_cast hpos
      have h3 : rd G x (cls part (C r) j) ≤ rd G x (cls part (C r) j') + α := by linarith
      have h4 := mul_le_mul_of_nonneg_right h3 hcR.le
      have h5 := hαcell r hr j
      linarith)
    (by
      intro r hr x hx j hj
      have hcS := hcls_sub r hr j
      have hpos := hcpos r hr j
      have hcRpos : (0 : ℝ) < #(cls part (C r) j) := by exact_mod_cast hpos
      obtain ⟨hclo, hchi⟩ := hcR r hr j
      -- the degree in `G`
      have h1 := h.hchild q hq i hi r hr x hx j
      rw [abs_le] at h1
      have h2 := hrdV x j hj
      have hdgG : (δ + ε - α / 2) * #(cls part (C r) j) ≤ dg G.edgeFinset x (cls part (C r) j) := by
        rw [← rd_mul_card G x hpos]
        exact mul_le_mul_of_nonneg_right (by linarith) hcRpos.le
      -- `G` versus `E`
      have hGE : dg G.edgeFinset x (cls part (C r) j) ≤ dg E x (cls part (C r) j) +
          dg H x (cls part (C r) j) := by
        unfold dg
        refine (card_le_card ?_).trans (card_union_le _ _)
        intro z hz
        obtain ⟨hzc, he⟩ := mem_nbIn.1 hz
        by_cases hzH : s(x, z) ∈ H
        · exact mem_union_right _ (mem_nbIn.2 ⟨hzc, hzH⟩)
        · exact mem_union_left _ (mem_nbIn.2 ⟨hzc, (hmemE x hx z (hcS hzc)).2
            (hLS x hx z (hcS hzc) he hzH)⟩)
      have hH' : (dg H x (cls part (C r) j) : ℝ) ≤ ε / 64 * N / k :=
        le_trans (by exact_mod_cast dg_le_edeg' H x _) (hHdeg x hx)
      have hEG0 := dg_sdiff_le E G0 x (cls part (C r) j)
      have hρε : ρ ≤ ε / 64 := hρε64
      -- the degree in `G₀`
      have hG0c : (dg G0 x (cls part (C r) j) : ℝ) ≤ (ε / 32 + ρ + α) * #(cls part (C r) j) := by
        by_cases hxC : x ∈ C r
        · by_cases hql : q + 1 < ℓ
          · set i₁ := k * i + r with hi₁
            have hi₁k : i₁ < k ^ (q + 1) := h.child_lt hi hr
            obtain ⟨r'', hr'', hxT⟩ := h.child_cover hql hi₁k hxC
            -- the classes of the child all have the same size
            have hN₁ : ∀ j', #(cls part (Pt (q + 1) i₁) j') = #(cls part (C r) j) := fun j' =>
              h.child_size_eq hq hi hN hr j' j
            have hTsz := (h.child_size hql hi₁k hN₁ hr'' j).2
            -- the grandchildren
            have hsubR : nbIn G0 x (cls part (C r) j) ⊆
                cls part (Pt (q + 2) (k * i₁ + r'')) j ∪
                  (range k).biUnion fun r' => nbIn (R (q + 2)) x (cls part (Pt (q + 2) (k * i₁ + r')) j) := by
              intro z hz
              obtain ⟨hzc, he⟩ := mem_nbIn.1 hz
              rw [hG0, if_pos hql] at he
              obtain ⟨-, hin⟩ := mem_filter.1 he
              have hzC : z ∈ Pt (q + 1) i₁ := cls_subset _ _ _ hzc
              have hzj : part z = j := part_of_mem_cls hzc
              rcases hin with ⟨t, ht, hall⟩ | hR'
              · have := h.part_unique (q := q + 2) (by omega) ht (h.child_lt hi₁k hr'')
                  (hall x (Sym2.mem_mk_left _ _)) hxT
                subst this
                exact mem_union_left _ (mem_filter.2 ⟨hall z (Sym2.mem_mk_right _ _), hzj⟩)
              · obtain ⟨r', hr', hzr'⟩ := h.child_cover hql hi₁k hzC
                exact mem_union_right _ (mem_biUnion.2 ⟨r', mem_range.2 hr',
                  mem_nbIn.2 ⟨mem_filter.2 ⟨hzr', hzj⟩, hR'⟩⟩)
            have hcard : dg G0 x (cls part (C r) j) ≤ #(cls part (Pt (q + 2) (k * i₁ + r'')) j) +
                ∑ r' ∈ range k, dg (R (q + 2)) x (cls part (Pt (q + 2) (k * i₁ + r')) j) := by
              unfold dg
              exact (card_le_card hsubR).trans ((card_union_le _ _).trans
                (Nat.add_le_add_left card_biUnion_le _))
            have hsumR : (∑ r' ∈ range k, (dg (R (q + 2)) x
                (cls part (Pt (q + 2) (k * i₁ + r')) j) : ℝ)) ≤
                (ρ + α) * ∑ r' ∈ range k, (#(cls part (Pt (q + 2) (k * i₁ + r')) j) : ℝ) := by
              rw [mul_sum]
              refine sum_le_sum fun r' hr' => ?_
              have h3 := Vortex.cor75_i h hql hi₁k hxC (mem_range.1 hr') j
              have h4 : (dg (crossE Pt k (q + 2) G.edgeFinset) x
                  (cls part (Pt (q + 2) (k * i₁ + r')) j) : ℝ) ≤
                  #(cls part (Pt (q + 2) (k * i₁ + r')) j) := by exact_mod_cast dg_le_card _ _ _
              have := mul_le_mul_of_nonneg_left h4 h.hρ0.le
              linarith
            have hsumC : (∑ r' ∈ range k, (#(cls part (Pt (q + 2) (k * i₁ + r')) j) : ℝ)) ≤
                #(cls part (C r) j) := by
              have : ∑ r' ∈ range k, #(cls part (Pt (q + 2) (k * i₁ + r')) j) ≤ #(cls part (C r) j) := by
                rw [← card_biUnion]
                · refine card_le_card fun z hz => ?_
                  obtain ⟨r', hr', hz'⟩ := mem_biUnion.1 hz
                  exact mem_filter.2 ⟨h.child_sub hql hi₁k (mem_range.1 hr') (mem_filter.1 hz').1,
                    (mem_filter.1 hz').2⟩
                · intro a ha b hb hab
                  exact disjoint_left.2 fun z h1' h2' => disjoint_left.1
                    (h.child_disj hql hi₁k (mem_range.1 ha) (mem_range.1 hb) hab)
                    (mem_filter.1 h1').1 (mem_filter.1 h2').1
              exact_mod_cast this
            have hT : (#(cls part (Pt (q + 2) (k * i₁ + r'')) j) : ℝ) ≤
                #(cls part (C r) j) / k + 1 := by
              have h5 : (#(cls part (Pt (q + 2) (k * i₁ + r'')) j) : ℝ) ≤
                  ((#(cls part (C r) j) / k : ℕ) : ℝ) + 1 := by exact_mod_cast hTsz
              have h6 : ((#(cls part (C r) j) / k : ℕ) : ℝ) ≤ #(cls part (C r) j) / k :=
                Nat.cast_div_le
              linarith
            have hTε : (#(cls part (C r) j) : ℝ) / k + 1 ≤ ε / 32 * #(cls part (C r) j) := by
              have h7 : (#(cls part (C r) j) : ℝ) / k ≤ ε / 256 * #(cls part (C r) j) := by
                rw [div_le_iff₀ hkR]
                have := (div_le_iff₀ hε).1 hk
                have := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℝ) #(cls part (C r) j))
                linarith
              have h8 : (1 : ℝ) ≤ ε / 64 * #(cls part (C r) j) := by
                have h9 : (2 ^ 20 : ℝ) ≤ ε * ((N : ℝ) / k) := by
                  have := (div_le_iff₀ hε).1 hNk
                  have : (1 : ℝ) ≤ k := by linarith
                  linarith
                have := mul_le_mul_of_nonneg_left hclo hε.le
                linarith
              linarith
            have hcard' : (dg G0 x (cls part (C r) j) : ℝ) ≤ #(cls part (Pt (q + 2) (k * i₁ + r'')) j) +
                ∑ r' ∈ range k, (dg (R (q + 2)) x (cls part (Pt (q + 2) (k * i₁ + r')) j) : ℝ) := by
              exact_mod_cast hcard
            have h10 : 0 ≤ ρ + α := by positivity
            have := mul_le_mul_of_nonneg_left hsumC h10
            linarith
          · rw [hG0, if_neg hql]
            have h0 : dg (∅ : Finset (Sym2 W)) x (cls part (C r) j) = 0 := by
              unfold dg nbIn
              rw [card_eq_zero, filter_eq_empty_iff]
              intro z _ hz
              exact Finset.notMem_empty _ hz
            rw [h0, Nat.cast_zero]
            have : 0 ≤ ε / 32 + ρ + α := by linarith [h.hρ0]
            exact mul_nonneg this (Nat.cast_nonneg _)
        · have : dg G0 x (cls part (C r) j) = 0 := by
            unfold dg nbIn
            rw [card_eq_zero, filter_eq_empty_iff]
            intro z hz he
            obtain ⟨-, r', hr', hall⟩ := hG0in _ he
            have hzr' := hall z (Sym2.mem_mk_right _ _)
            have hrr : r' = r := by
              by_contra hne
              exact disjoint_left.1 (h.child_disj hq hi hr' hr hne) hzr' (cls_subset _ _ _ hz)
            subst hrr
            exact hxC (hall x (Sym2.mem_mk_left _ _))
          rw [this, Nat.cast_zero]
          have : 0 ≤ ε / 32 + ρ + α := by linarith [h.hρ0]
          exact mul_nonneg this (Nat.cast_nonneg _)
      have hHc : ε / 64 * N / k ≤ ε / 32 * #(cls part (C r) j) := by
        have : ε / 64 * N / k = ε / 64 * (N / k) := by ring
        rw [this]
        have p1 := mul_le_mul_of_nonneg_left hclo hε.le
        have p2 : ε * 2 ≤ ε * ((N : ℝ) / k) := mul_le_mul_of_nonneg_left (by linarith) hε.le
        linarith
      have hE1 : (dg E x (cls part (C r) j) : ℝ) ≤ dg (E \ G0) x (cls part (C r) j) +
          dg G0 x (cls part (C r) j) := by exact_mod_cast hEG0
      have hE2 : (dg G.edgeFinset x (cls part (C r) j) : ℝ) ≤ dg E x (cls part (C r) j) +
          dg H x (cls part (C r) j) := by exact_mod_cast hGE
      have p1 : α * #(cls part (C r) j) ≤ ε / 64 * #(cls part (C r) j) :=
        mul_le_mul_of_nonneg_right hαε hcRpos.le
      have p2 : ρ * #(cls part (C r) j) ≤ ε / 64 * #(cls part (C r) j) :=
        mul_le_mul_of_nonneg_right hρε hcRpos.le
      linarith)
    (by
      intro r hr x hx j
      rw [hRSdg x hx _ (hcls_sub r hr j)]
      have h1 := Vortex.cor75_i h hq hi hx hr j
      have h2 := hαcell r hr j
      simp only [hdx]
      linarith)
    (by
      intro r hr x hx hxU j hj
      rw [hRSdg x hx _ (hcls_sub r hr j)]
      have h1 := Vortex.cor75_i_lower h hq hi hx hr j
      have hdgx : dg (crossE Pt k (q + 1) G.edgeFinset) x (cls part (C r) j) =
          dg G.edgeFinset x (cls part (C r) j) := by
        unfold dg; rw [h.nbIn_out hq hi hr hxU j]
      have hdgxR : (dg (crossE Pt k (q + 1) G.edgeFinset) x (cls part (C r) j) : ℝ) =
          dg G.edgeFinset x (cls part (C r) j) := by exact_mod_cast hdgx
      have hpos := hcpos r hr j
      have hcRpos : (0 : ℝ) < #(cls part (C r) j) := by exact_mod_cast hpos
      have h2 := h.hchild q hq i hi r hr x hx j
      rw [abs_le] at h2
      have h3 := hrdV x j hj
      have hdgG : (δ + ε - α / 2) * #(cls part (C r) j) ≤
          dg G.edgeFinset x (cls part (C r) j) := by
        rw [← rd_mul_card G x hpos]
        exact mul_le_mul_of_nonneg_right (by linarith) hcRpos.le
      have hδ34 : (3 / 4 : ℝ) ≤ δ := by
        have : 1 / (16 * ((t : ℝ) + 1)) ≤ 1 / 48 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have hαρ := h.hαρ
      have hαε' := h.hαε
      have p0 : (3 / 4 : ℝ) * #(cls part (C r) j) ≤ (δ + ε - α / 2) * #(cls part (C r) j) :=
        mul_le_mul_of_nonneg_right (by linarith) hcRpos.le
      have p1 : ρ * ((3 / 4) * #(cls part (C r) j)) ≤
          ρ * dg (crossE Pt k (q + 1) G.edgeFinset) x (cls part (C r) j) := by
        rw [hdgxR]
        exact mul_le_mul_of_nonneg_left (by linarith) hρ0.le
      have p2 : α * #(cls part (C r) j) ≤ ρ / 128 * #(cls part (C r) j) :=
        mul_le_mul_of_nonneg_right hαρ hcRpos.le
      linarith)
    (by
      intro r hr x hx y hy hxy j
      rw [codeg, hRSnb x hx _ (hcls_sub r hr j), hRSnb y hy _ (hcls_sub r hr j)]
      have h1 := Vortex.cor75_ii h hq hi hx hy hxy hr j
      have h2 := (hcR r hr j).2
      have h3 : α ≤ α₁₁ := by linarith
      have h4 : (ρ ^ 2 + α) * #(cls part (C r) j) ≤ (ρ ^ 2 + α₁₁) * (N / k + 1) :=
        mul_le_mul (by linarith) h2 (Nat.cast_nonneg _) (by positivity)
      unfold codeg at h1
      linarith)
    (by
      intro r hr x hx hxU j j' hj hj'
      rw [hRSdg x hx _ (hcls_sub r hr j), hRSdg x hx _ (hcls_sub r hr j')]
      have h1 := Vortex.cor75_iii h hq hi hx hr hr hxU hxU hj hj'
      have h2 := hαcell r hr j
      rw [abs_le] at h1
      have : 3 * α * #(cls part (C r) j) ≤ 3 * α₁₁ * N / k := by
        calc 3 * α * (#(cls part (C r) j) : ℝ) = 3 * (α * #(cls part (C r) j)) := by ring
          _ ≤ 3 * (α₁₁ * N / k) := by linarith
          _ = 3 * α₁₁ * N / k := by ring
      linarith)
    (by
      intro r hr x hx y hxU hyU j hj hjy
      have hyS := hCS r hr hyU
      rw [hRSnb x hx _ (hcls_sub r hr j)]
      have h1 := Vortex.cor75_iv_Kr h hq hi hx hr (j := j) hxU hyU
      have hag : dg (if q + 1 < ℓ then crossE Pt k (q + 2) G.edgeFinset \ R (q + 2) else
          G.edgeFinset) y (nbIn (R (q + 1)) x (cls part (C r) j)) =
          dg (E \ G0) y (nbIn (R (q + 1)) x (cls part (C r) j)) := by
        refine dg_eq_of_agree fun z hz => ?_
        have hzC : z ∈ C r := cls_subset _ _ _ (mem_nbIn.1 hz).1
        have hE' : s(y, z) ∈ E ↔ s(y, z) ∈ G.edgeFinset := by
          rw [hmemE y hyS z (hCS r hr hzC), hLin r hr y hyU z hzC]
        by_cases hql : q + 1 < ℓ
        · rw [if_pos hql, hG0, if_pos hql]
          simp only [mem_sdiff, mem_filter, BKLOT.crossE, hE']
          constructor
          · rintro ⟨⟨hG', hcr⟩, hR'⟩
            exact ⟨hG', fun ⟨_, h''⟩ => h''.elim (fun ⟨t, ht, hall⟩ => hcr t ht hall) hR'⟩
          · rintro ⟨hG', hn⟩
            exact ⟨⟨hG', fun t ht hall => hn ⟨hG', Or.inl ⟨t, ht, hall⟩⟩⟩,
              fun hR' => hn ⟨hG', Or.inr hR'⟩⟩
        · rw [if_neg hql, hG0, if_neg hql, sdiff_empty, hE']
      have hagR : (dg (if q + 1 < ℓ then crossE Pt k (q + 2) G.edgeFinset \ R (q + 2) else
          G.edgeFinset) y (nbIn (R (q + 1)) x (cls part (C r) j)) : ℝ) =
          dg (E \ G0) y (nbIn (R (q + 1)) x (cls part (C r) j)) := by exact_mod_cast hag
      have hpos := hcpos r hr j
      have hcRpos : (0 : ℝ) < #(cls part (C r) j) := by exact_mod_cast hpos
      have h2 := h.hchild q hq i hi r hr y hyS j
      rw [abs_le] at h2
      have h3 := hrdV y j hjy
      have hdgG : (δ + ε - α / 2) * #(cls part (C r) j) ≤
          #((cls part (C r) j).filter (G.Adj y)) := by
        have e := rd_mul_card G y hpos
        rw [BKLOT.dg_edgeFinset] at e
        rw [← e]
        exact mul_le_mul_of_nonneg_right (by linarith) hcRpos.le
      have hclo := (hcR r hr j).1
      set c : ℝ := (#(cls part (C r) j) : ℝ) with hc
      set F : ℝ := (#((cls part (C r) j).filter (G.Adj y)) : ℝ) with hF
      have hT0 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      have hc0 : 0 ≤ c := hcRpos.le
      have hnon : c - F ≤ (1 / (16 * ((t : ℝ) + 1)) - ε + α / 2) * c := by
        have : (1 - δ - ε + α / 2) * c ≤ (1 / (16 * ((t : ℝ) + 1)) - ε + α / 2) * c :=
          mul_le_mul_of_nonneg_right (by linarith) hc0
        nlinarith
      have f1 := mul_le_mul_of_nonneg_left hnon hρ0.le
      set w : ℝ := ρ * c / (8 * ((t : ℝ) + 1)) with hw
      have e1 : ρ * ((1 / (16 * ((t : ℝ) + 1)) - ε + α / 2) * c) =
          w / 2 - ρ * ε * c + ρ * α * c / 2 := by rw [hw]; field_simp; ring
      have e2 : ρ / (8 * ((t : ℝ) + 1)) * c = w := by rw [hw]; ring
      have hw0 : 0 ≤ w := by positivity
      have hεk : 8 ≤ ε * k := by
        have := (div_le_iff₀ hε).1 hk
        linarith
      have f2 : c / k ≤ ε * c / 8 := by
        rw [div_le_iff₀ hkR]
        have := mul_le_mul_of_nonneg_left hεk hc0
        nlinarith
      have hc8 : 1 ≤ ε * c / 8 := by
        have h4 : (2 ^ 20 : ℝ) ≤ ε * ((N : ℝ) / k) := by
          have := (div_le_iff₀ hε).1 hNk
          have : (1 : ℝ) ≤ k := by linarith
          nlinarith
        have := mul_le_mul_of_nonneg_left hclo hε.le
        nlinarith
      have f2' : ρ * (c / k) ≤ ρ * (ε * c / 8) := mul_le_mul_of_nonneg_left f2 hρ0.le
      have f3 : ρ * 1 ≤ ρ * (ε * c / 8) := mul_le_mul_of_nonneg_left hc8 hρ0.le
      have f4 : ρ ^ 2 * c ≤ ε / 64 * (ρ * c) := by
        have := mul_le_mul_of_nonneg_right hρε64 (by positivity : (0 : ℝ) ≤ ρ * c)
        nlinarith
      have f5 : ρ * α * c ≤ ρ * (ε / 64) * c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαε hρ0.le) hc0
      have f6 : α * c ≤ ρ * ε / 64 * c := mul_le_mul_of_nonneg_right hαρε hc0
      have hρεc : 0 ≤ ρ * ε * c := by positivity
      rw [e2, ← hagR]
      have g1 : ρ * (c / k + 1) = ρ * (c / k) + ρ * 1 := by ring
      linarith)
  refine ⟨HS, hHS.trans (sdiff_subset.trans sdiff_subset), fun e he => ⟨?_, fun hql => ?_⟩,
    hdec, hdegS⟩
  · obtain ⟨heEG, heX⟩ := mem_sdiff.1 (hHS he)
    obtain ⟨heE, -⟩ := mem_sdiff.1 heEG
    by_contra hcon
    push Not at hcon
    exact heX (mem_filter.2 ⟨heE, fun r hr hall => by
      obtain ⟨v, hv, hvC⟩ := hcon r hr
      exact hvC (hall v hv)⟩)
  · obtain ⟨heEG, -⟩ := mem_sdiff.1 (hHS he)
    obtain ⟨heE, heG0⟩ := mem_sdiff.1 heEG
    have heL := (mem_filter.1 heE).1
    rw [hG0, if_pos hql] at heG0
    refine ⟨mem_filter.2 ⟨hLG e heL, fun t ht hall => heG0 (mem_filter.2 ⟨heE, Or.inl
      ⟨t, ht, hall⟩⟩)⟩, fun hR' => heG0 (mem_filter.2 ⟨heE, Or.inr hR'⟩)⟩

end BKLOTGen
