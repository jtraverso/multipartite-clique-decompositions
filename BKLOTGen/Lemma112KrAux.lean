/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Lemma111KrOn
public import BKLOTGen.VortexCor75Exists
public import BKLOT.Lemma112

/-!
# The partition sequence seen from one part (`nc` classes)

Structural facts about the partition sequences of `Vortex.Cor75Hyp` (restated for `part : W → Fin nc`
from the `r = 3` entry): the children of a part cover it and are pairwise disjoint, their classes
have `⌊N/k⌋` or `⌊N/k⌋ + 1` vertices, an edge of the reserve `R_{q+1}` lies inside a part of level
`q`, the class sizes of level `q` are `n/k^q ± 2`, and the lower bound of Corollary 7.5 (i).
-/

@[expose] public section

open Finset

namespace BKLOTGen.Vortex

open BKLOT (dg nbIn codeg edeg crossE)

variable {W : Type*} [Fintype W] [DecidableEq W] {nc : ℕ} {part : W → Fin nc}
  {G : SimpleGraph W} [DecidableRel G.Adj] {n k ℓ : ℕ} {α ε ρ γ : ℝ} {Pt : ℕ → ℕ → Finset W}
  {R : ℕ → Finset (Sym2 W)}

section

variable (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε) (ρ := ρ) (γ := γ) Pt R)
include h

theorem Cor75Hyp.k_pos : 0 < k := by have := h.hk; omega

theorem Cor75Hyp.part_unique {q : ℕ} (hq : q ≤ ℓ) {i i' : ℕ} (hi : i < k ^ q) (hi' : i' < k ^ q)
    {v : W} (hv : v ∈ Pt q i) (hv' : v ∈ Pt q i') : i = i' := by
  by_contra hne
  exact disjoint_left.1 ((h.hlev q hq).1 i hi i' hi' hne) hv hv'

theorem Cor75Hyp.child_cover {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {v : W}
    (hv : v ∈ Pt q i) : ∃ r < k, v ∈ Pt (q + 1) (k * i + r) := by
  have hk0 := h.k_pos
  obtain ⟨i', hi', hvi'⟩ := (h.hlev (q + 1) hq).2 v
  have ha : i' / k < k ^ q := by
    rw [Nat.div_lt_iff_lt_mul hk0]
    calc i' < k ^ (q + 1) := hi'
      _ = k ^ q * k := pow_succ k q
  have hsub := h.hsub q hq (i' / k) ha (i' % k) (Nat.mod_lt _ hk0)
  rw [Nat.div_add_mod] at hsub
  have := h.part_unique hq.le ha hi (hsub hvi') hv
  refine ⟨i' % k, Nat.mod_lt _ hk0, ?_⟩
  rw [← this, Nat.div_add_mod]
  exact hvi'

theorem Cor75Hyp.child_disj {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {r r' : ℕ} (hr : r < k)
    (hr' : r' < k) (hrr : r ≠ r') :
    Disjoint (Pt (q + 1) (k * i + r)) (Pt (q + 1) (k * i + r')) :=
  (h.hlev (q + 1) hq).1 _ (h.child_lt hi hr) _ (h.child_lt hi hr') (by omega)

theorem Cor75Hyp.child_sub {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {r : ℕ} (hr : r < k) :
    Pt (q + 1) (k * i + r) ⊆ Pt q i := h.hsub q hq i hi r hr

theorem Cor75Hyp.child_size {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {N : ℕ}
    (hN : ∀ j, #(cls part (Pt q i) j) = N) {r : ℕ} (hr : r < k) (j : Fin nc) :
    N / k ≤ #(cls part (Pt (q + 1) (k * i + r)) j) ∧
      #(cls part (Pt (q + 1) (k * i + r)) j) ≤ N / k + 1 := by
  rw [h.hsz q hq i hi N hN r hr j]
  rcases BKLOT.getD_eqSizes_mem (N := N) h.k_pos hr with h' | h' <;> rw [h'] <;> omega

theorem Cor75Hyp.child_size_eq {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {N : ℕ}
    (hN : ∀ j, #(cls part (Pt q i) j) = N) {r : ℕ} (hr : r < k) (j j' : Fin nc) :
    #(cls part (Pt (q + 1) (k * i + r)) j) = #(cls part (Pt (q + 1) (k * i + r)) j') := by
  rw [h.hsz q hq i hi N hN r hr j, h.hsz q hq i hi N hN r hr j']

/-- An edge of `R_{q+1}` lies inside a part of level `q` and crosses the parts of level `q+1`. -/
theorem Cor75Hyp.R_spec {q : ℕ} (hq : q < ℓ) {e : Sym2 W} (he : e ∈ R (q + 1)) :
    e ∈ crossE Pt k (q + 1) G.edgeFinset ∧ ∃ i < k ^ q, ∀ v ∈ e, v ∈ Pt q i := by
  have := (h.hR (q + 1) (by omega) (by omega)).1 e he
  simpa using this

theorem Cor75Hyp.child_of_meet {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {i' : ℕ}
    (hi' : i' < k ^ (q + 1)) {v : W} (hv : v ∈ Pt q i) (hv' : v ∈ Pt (q + 1) i') :
    ∃ r < k, i' = k * i + r := by
  obtain ⟨r, hr, hvr⟩ := h.child_cover hq hi hv
  exact ⟨r, hr, h.part_unique hq hi' (h.child_lt hi hr) hv' hvr⟩

/-- **Corollary 7.5 (i), lower bound.** -/
theorem cor75_i_lower {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {x : W}
    (hx : x ∈ Pt q i) {r : ℕ} (hr : r < k) (j : Fin nc) :
    ρ * dg (crossE Pt k (q + 1) G.edgeFinset) x (cls part (Pt (q + 1) (k * i + r)) j) -
        α * #(cls part (Pt (q + 1) (k * i + r)) j) ≤
      (dg (R (q + 1)) x (cls part (Pt (q + 1) (k * i + r)) j) : ℝ) := by
  have h1 := (h.level hq hi hx hx hr j).1
  have h2 := (h.bound hq hi hr j).1
  have : (0 : ℝ) ≤ #(cls part (Pt (q + 1) (k * i + r)) j) := Nat.cast_nonneg _
  have := h.hα
  rw [abs_le] at h1
  nlinarith

/-- The class sizes of the parts of level `q` are `n / k^q ± 2`. -/
theorem Cor75Hyp.size_bounds (hnc : 0 < nc) (h0 : Pt 0 0 = univ) :
    ∀ q ≤ ℓ, ∀ t < k ^ q, ∀ N, (∀ j, #(cls part (Pt q t) j) = N) →
      (n : ℝ) / k ^ q - 2 ≤ N ∧ (N : ℝ) ≤ n / k ^ q + 2 := by
  have hk0 := h.k_pos
  have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast h.hk
  intro q
  induction q with
  | zero =>
    intro _ t ht N hN
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    have : N = n := by rw [← hN ⟨0, hnc⟩, h0, h.hn ⟨0, hnc⟩]
    subst this
    simp
  | succ q ih =>
    intro hq t ht N hN
    have ht' : t / k < k ^ q := by
      rw [Nat.div_lt_iff_lt_mul hk0]
      calc t < k ^ (q + 1) := ht
        _ = k ^ q * k := pow_succ k q
    obtain ⟨N', hN', -⟩ := h.hsize q (by omega) (t / k) ht'
    obtain ⟨hlo, hhi⟩ := ih (by omega) (t / k) ht' N' hN'
    have hc := h.child_size (by omega : q < ℓ) ht' hN' (Nat.mod_lt t hk0) ⟨0, hnc⟩
    rw [Nat.div_add_mod, hN ⟨0, hnc⟩] at hc
    have hkR : (0 : ℝ) < k := by linarith
    have hc1 : (N' : ℝ) / k - 1 ≤ N :=
      le_trans (BKLOT.natCast_div_ge N' k hk0) (by exact_mod_cast hc.1)
    have hc2 : (N : ℝ) ≤ N' / k + 1 := by
      have h1 : (N : ℝ) ≤ ((N' / k : ℕ) : ℝ) + 1 := by exact_mod_cast hc.2
      have h2 : ((N' / k : ℕ) : ℝ) ≤ N' / k := Nat.cast_div_le
      linarith
    have hpow : (n : ℝ) / k ^ (q + 1) = (n : ℝ) / k ^ q / k := by rw [pow_succ, div_div]
    rw [hpow]
    have h2k : 2 / (k : ℝ) ≤ 1 := by rw [div_le_one hkR]; linarith
    constructor
    · have : ((n : ℝ) / k ^ q - 2) / k ≤ N' / k := div_le_div_of_nonneg_right hlo hkR.le
      have e : ((n : ℝ) / k ^ q - 2) / k = (n : ℝ) / k ^ q / k - 2 / k := by ring
      linarith
    · have : (N' : ℝ) / k ≤ ((n : ℝ) / k ^ q + 2) / k := div_le_div_of_nonneg_right hhi hkR.le
      have e : ((n : ℝ) / k ^ q + 2) / k = (n : ℝ) / k ^ q / k + 2 / k := by ring
      linarith

end

end BKLOTGen.Vortex
