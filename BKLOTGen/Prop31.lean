/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Thresholds

/-!
# Proposition 3.1: the extremal graph for `n = (r - 1)(r + 1) t`

`m = (r + 1) t` and `q = 2 t - 1`, so that `(r + 1) q < 2 m` and every partite degree is
`(r - 2) m + q = r (r - 1) t - 1 = (1 - 1/(r+1)) n - 1`.
-/

@[expose] public section

open SimpleGraph Finset

namespace BKLOTGen

/-- **Proposition 3.1** (Barber–Kühn–Lo–Osthus–Taylor). -/
theorem prop31 (r t : ℕ) (hr : 3 ≤ r) (ht : 1 ≤ t) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (G : SimpleGraph W) (_ : DecidableRel G.Adj)
      (part : W → Fin r), IsPartite G part ∧ IsKrDivisible G part ∧
      (∀ i, #{v | part v = i} = (r - 1) * (r + 1) * t) ∧
      (∀ v i, i ≠ part v → #{u | part u = i ∧ G.Adj v u} + 1 = r * (r - 1) * t) ∧
      (¬ ∃ D, IsCliqueDecomp r G D) ∧ ¬ ∃ w, IsFracCliqueDecomp r G w := by
  set m := (r + 1) * t with hm
  set q := 2 * t - 1 with hq
  have hqm : q ≤ m := by
    rw [hm, hq]
    have : 2 * t ≤ (r + 1) * t := Nat.mul_le_mul_right t (by omega)
    omega
  have hlt : (r + 1) * q < 2 * m := by
    rw [hm, hq]
    obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
    rw [show 2 * (u + 1) - 1 = 2 * u + 1 by omega]
    nlinarith
  have hD := xGraph_isDenseDivisible (r := r) (m := m) (q := q) hqm (δ := 0)
    (by rw [zero_mul]; positivity)
  have hnf := xGraph_not_frac hr hlt
  refine ⟨XV r m, inferInstance, inferInstance, xGraph r m q, inferInstance, Prod.fst, hD.1,
    hD.2.1, fun i => by rw [hD.2.2.1 i, hm, mul_assoc], fun v i hi => ?_,
    fun ⟨D, hDd⟩ => hnf ⟨_, isFracCliqueDecomp_of_isCliqueDecomp hDd⟩, hnf⟩
  rw [xGraph_degTo hqm v hi, hm, hq]
  obtain ⟨u, rfl⟩ : ∃ u, t = u + 1 := ⟨t - 1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
  rw [show 2 * (u + 1) - 1 = 2 * u + 1 by omega, show s + 3 - 2 = s + 1 by omega,
    show s + 3 - 1 = s + 2 by omega]
  ring

end BKLOTGen
