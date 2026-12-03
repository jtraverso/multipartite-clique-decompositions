/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.VortexSeq

/-!
# VortexReserve (Section 7 of BKLOT for `nc` classes)

Re-statement for `part : W → Fin nc` of the class-dependent declarations of the `r = 3` files `BKLOT.Lemma74`; the class-free declarations are used from the required dependency.
-/

@[expose] public section

open Finset

namespace BKLOTGen.Vortex

variable {W : Type*} [Fintype W] [DecidableEq W] {nc : ℕ}

/-- The cells of the children of part `i` of level `p - 1`. -/
def childCells (part : W → Fin nc) (Pt : ℕ → ℕ → Finset W) (k p i : ℕ) : Finset (Finset W) :=
  (range k ×ˢ (univ : Finset (Fin nc))).image fun rj => cls part (Pt p (k * i + rj.1)) rj.2

/-- The test sets `N_{R_{p-1}}(x', S_j)`. -/
def nbrCells (part : W → Fin nc) (Pt : ℕ → ℕ → Finset W) (k p i : ℕ) (Rprev : Finset (Sym2 W)) :
    Finset (Finset W) :=
  (Pt (p - 2) (i / k) ×ˢ (univ : Finset (Fin nc))).image fun xj =>
    BKLOT.nbIn Rprev xj.1 (cls part (Pt (p - 1) i) xj.2)

/-- The properties of level `p`. -/
def LevelOK (part : W → Fin nc) (E : Finset (Sym2 W)) (Pt : ℕ → ℕ → Finset W) (k ℓ : ℕ)
    (ρ γ : ℝ) (Rp Rprev : Finset (Sym2 W)) (p : ℕ) : Prop :=
  (∀ e ∈ Rp, e ∈ BKLOT.crossE Pt k p E ∧ ∃ i < k ^ (p - 1), ∀ v ∈ e, v ∈ Pt (p - 1) i) ∧
  ∀ i < k ^ (p - 1), ∀ x ∈ Pt (p - 1) i, ∀ y ∈ Pt (p - 1) i,
    (∀ T ∈ childCells part Pt k p i,
      |(BKLOT.dg Rp x T : ℝ) - ρ * BKLOT.dg (BKLOT.crossE Pt k p E) x T| ≤ γ * #(Pt (p - 1) i) ∧
      (x ≠ y → (BKLOT.codeg Rp x y T : ℝ) ≤ ρ ^ 2 * BKLOT.codeg (BKLOT.crossE Pt k p E) x y T +
        γ * #(Pt (p - 1) i)) ∧
      |(BKLOT.dg (BKLOT.nextE Pt k ℓ p E) y (BKLOT.nbIn Rp x T) : ℝ) -
        ρ * BKLOT.dg (BKLOT.nextE Pt k ℓ p E) y (BKLOT.nbIn (BKLOT.crossE Pt k p E) x T)| ≤ γ * #(Pt (p - 1) i)) ∧
    ∀ T ∈ nbrCells part Pt k p i Rprev,
      |(BKLOT.dg Rp y T : ℝ) - ρ * BKLOT.dg (BKLOT.crossE Pt k p E) y T| ≤ γ * #(Pt (p - 1) i)

/-- **Lemma 7.4 for `nc`-partite graphs.** -/
theorem exists_reserve_seq (part : W → Fin nc) (E : Finset (Sym2 W)) (Pt : ℕ → ℕ → Finset W)
    {k ℓ K : ℕ} {ρ γ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hdisj : ∀ q ≤ ℓ, ∀ i < k ^ q, ∀ i' < k ^ q, i ≠ i' → Disjoint (Pt q i) (Pt q i'))
    (hsub : ∀ q < ℓ, ∀ i < k ^ q, ∀ r < k, Pt (q + 1) (k * i + r) ⊆ Pt q i)
    (hbig : ∀ p, 1 ≤ p → p ≤ ℓ → ∀ i < k ^ (p - 1),
      600 * 16 ^ 5 * ((K : ℝ) + 1) / γ ^ 10 < #(Pt (p - 1) i))
    (hfam : ∀ p, 1 ≤ p → p ≤ ℓ → ∀ i < k ^ (p - 1),
      k * nc + #(Pt (p - 2) (i / k)) * nc ≤ K * #(Pt (p - 1) i) ^ 2) :
    ∀ q ≤ ℓ, ∃ R : ℕ → Finset (Sym2 W), ∀ p, 1 ≤ p → p ≤ q →
      LevelOK part E Pt k ℓ ρ γ (R p) (R (p - 1)) p := by
  classical
  intro q
  induction q with
  | zero => intro _; exact ⟨fun _ => ∅, fun p h1 h2 => absurd h2 (by omega)⟩
  | succ q ih =>
    intro hq
    obtain ⟨R, hR⟩ := ih (by omega)
    -- the pieces of level `q + 1`, one inside each part of level `q`
    have hex : ∀ i, ∃ Ri : Finset (Sym2 W), i < k ^ q →
        Ri ⊆ BKLOT.insideE (Pt q i) (BKLOT.crossE Pt k (q + 1) E) ∧
        ∀ x ∈ Pt q i, ∀ y ∈ Pt q i,
          ∀ T ∈ childCells part Pt k (q + 1) i ∪ nbrCells part Pt k (q + 1) i (R q),
            |(BKLOT.dg Ri x T : ℝ) - ρ * BKLOT.dg (BKLOT.insideE (Pt q i) (BKLOT.crossE Pt k (q + 1) E)) x T| ≤
              γ * #(Pt q i) ∧
            (x ≠ y → (BKLOT.codeg Ri x y T : ℝ) ≤
              ρ ^ 2 * BKLOT.codeg (BKLOT.insideE (Pt q i) (BKLOT.crossE Pt k (q + 1) E)) x y T + γ * #(Pt q i)) ∧
            |(BKLOT.dg (BKLOT.nextE Pt k ℓ (q + 1) E) y (BKLOT.nbIn Ri x T) : ℝ) -
              ρ * BKLOT.dg (BKLOT.nextE Pt k ℓ (q + 1) E) y
                (BKLOT.nbIn (BKLOT.insideE (Pt q i) (BKLOT.crossE Pt k (q + 1) E)) x T)| ≤ γ * #(Pt q i) := by
      intro i
      by_cases hi : i < k ^ q
      · have hTS : ∀ T ∈ childCells part Pt k (q + 1) i ∪ nbrCells part Pt k (q + 1) i (R q),
            T ⊆ Pt q i := by
          intro T hT
          rcases mem_union.1 hT with hT | hT
          · obtain ⟨⟨r, j⟩, hrj, rfl⟩ := mem_image.1 hT
            exact (cls_subset _ _ _).trans (hsub q (by omega) i hi r (mem_range.1 (mem_product.1
              hrj).1))
          · obtain ⟨⟨x', j⟩, -, rfl⟩ := mem_image.1 hT
            exact (BKLOT.nbIn_subset _ _ _).trans (cls_subset _ _ _)
        have hcard : #(childCells part Pt k (q + 1) i ∪ nbrCells part Pt k (q + 1) i (R q)) ≤
            K * #(Pt q i) ^ 2 := by
          refine (card_union_le _ _).trans ?_
          have h1 : #(childCells part Pt k (q + 1) i) ≤ k * nc :=
            card_image_le.trans (by simp [card_product])
          have h2 : #(nbrCells part Pt k (q + 1) i (R q)) ≤ #(Pt (q + 1 - 2) (i / k)) * nc :=
            card_image_le.trans (by simp [card_product])
          have h3 := hfam (q + 1) (by omega) hq i (by simpa using hi)
          simp only [Nat.add_sub_cancel] at h3
          omega
        obtain ⟨Ri, hRi, hgood⟩ := BKLOT.exists_reserve (Pt q i)
          (BKLOT.insideE (Pt q i) (BKLOT.crossE Pt k (q + 1) E)) (BKLOT.nextE Pt k ℓ (q + 1) E)
          (childCells part Pt k (q + 1) i ∪ nbrCells part Pt k (q + 1) i (R q)) hρ0 hρ1 hγ hγ1
          (fun T hT => card_le_card (hTS T hT)) hcard
          (by simpa using hbig (q + 1) (by omega) hq i (by simpa using hi))
        exact ⟨Ri, fun _ => ⟨hRi, hgood⟩⟩
      · exact ⟨∅, fun h => absurd h hi⟩
    choose Ri hRi using hex
    let Rnew : Finset (Sym2 W) := (range (k ^ q)).biUnion Ri
    let R' : ℕ → Finset (Sym2 W) := fun p => if p ≤ q then R p else Rnew
    -- the statistics of `Rnew` at a vertex of part `i` are those of `Ri i`
    have hloc : ∀ i < k ^ q, ∀ x ∈ Pt q i, ∀ T ⊆ Pt q i, BKLOT.nbIn Rnew x T = BKLOT.nbIn (Ri i) x T := by
      intro i hi x hx T hT
      ext z
      simp only [BKLOT.mem_nbIn, Rnew, mem_biUnion, mem_range]
      constructor
      · rintro ⟨hz, i', hi', he⟩
        refine ⟨hz, ?_⟩
        have hin := ((hRi i' hi').1 he)
        simp only [BKLOT.insideE, mem_filter] at hin
        have hxi' : x ∈ Pt q i' := hin.2 x (Sym2.mem_mk_left _ _)
        by_cases hii : i = i'
        · rwa [hii]
        · exact absurd hxi' (disjoint_left.1 (hdisj q (by omega) i hi i' hi' hii) hx)
      · rintro ⟨hz, he⟩
        exact ⟨hz, i, hi, he⟩
    refine ⟨R', fun p hp1 hp2 => ?_⟩
    rcases Nat.lt_or_ge p (q + 1) with hp | hp
    · -- old levels are unchanged
      have e1 : R' p = R p := by simp only [R', if_pos (by omega : p ≤ q)]
      have e2 : R' (p - 1) = R (p - 1) := by simp only [R', if_pos (by omega : p - 1 ≤ q)]
      rw [e1, e2]
      exact hR p hp1 (by omega)
    · obtain rfl : p = q + 1 := by omega
      have e1 : R' (q + 1) = Rnew := by simp only [R', if_neg (by omega : ¬ q + 1 ≤ q)]
      have e2 : R' (q + 1 - 1) = R q := by
        simp only [Nat.add_sub_cancel, R', if_pos (le_refl q)]
      rw [e1, e2]
      unfold LevelOK
      simp only [Nat.add_sub_cancel]
      refine ⟨fun e he => ?_, fun i hi x hx y hy => ?_⟩
      · obtain ⟨i, hi, he⟩ := mem_biUnion.1 he
        have hin := (hRi i (mem_range.1 hi)).1 he
        simp only [BKLOT.insideE, mem_filter] at hin
        exact ⟨hin.1, i, mem_range.1 hi, hin.2⟩
      · obtain ⟨-, hgood⟩ := hRi i hi
        have hcross : ∀ z ∈ Pt q i, ∀ T ⊆ Pt q i,
            BKLOT.nbIn (BKLOT.insideE (Pt q i) (BKLOT.crossE Pt k (q + 1) E)) z T = BKLOT.nbIn (BKLOT.crossE Pt k (q + 1) E) z T :=
          fun z hz T hT => BKLOT.nbIn_insideE hz hT
        have hTS : ∀ T ∈ childCells part Pt k (q + 1) i ∪ nbrCells part Pt k (q + 1) i (R q),
            T ⊆ Pt q i := by
          intro T hT
          rcases mem_union.1 hT with hT | hT
          · obtain ⟨⟨r, j⟩, hrj, rfl⟩ := mem_image.1 hT
            exact (cls_subset _ _ _).trans (hsub q (by omega) i hi r (mem_range.1 (mem_product.1
              hrj).1))
          · obtain ⟨⟨x', j⟩, -, rfl⟩ := mem_image.1 hT
            exact (BKLOT.nbIn_subset _ _ _).trans (cls_subset _ _ _)
        refine ⟨fun T hT => ?_, fun T hT => ?_⟩
        · have hT' := mem_union_left (nbrCells part Pt k (q + 1) i (R q)) hT
          obtain ⟨g1, g2, g3⟩ := hgood x hx y hy T hT'
          have hT0 := hTS T hT'
          unfold BKLOT.dg at g1 g3 ⊢
          unfold BKLOT.codeg at g2 ⊢
          rw [hloc i hi x hx T hT0, hloc i hi y hy T hT0]
          rw [hcross x hx T hT0] at g1 g3
          rw [hcross x hx T hT0, hcross y hy T hT0] at g2
          exact ⟨g1, g2, g3⟩
        · have hT' := mem_union_right (childCells part Pt k (q + 1) i) hT
          obtain ⟨g1, -, -⟩ := hgood y hy y hy T hT'
          have hT0 := hTS T hT'
          unfold BKLOT.dg at g1 ⊢
          rw [hloc i hi y hy T hT0]
          rw [hcross y hy T hT0] at g1
          exact g1

end BKLOTGen.Vortex
