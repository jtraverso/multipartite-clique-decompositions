/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Lemma111Kr
public import BKLOT.Lemma111On

/-!
# Lemma 11.1 for `K_r` inside a part

`lemma111Kr` is stated for a partition of the whole vertex type. Here it is applied inside a set
`S` of vertices, partitioned into `C 0, …, C (k-1)`, by passing to the subtype `↥S` (the
class-free transfer lemmas `BKLOT.liftV_nbIn`, `BKLOT.codeg_restr`, `BKLOT.lift_crossK` of the
`r = 3` entry are used as they are).
-/

@[expose] public section

open Finset

namespace BKLOTGen

open BKLOT (dg nbIn codeg edeg crossK insideE restr lift liftV mem_liftV card_liftV dg_restr
  liftV_nbIn codeg_restr lift_crossK insideE_eq_self liftV_subtype liftV_univ mem_restr
  mem_restr' mem_lift lift_union restr_sdiff sym2_map_val_injective edeg_lift
  edeg_lift_of_not_mem)
open Vortex (cls)

variable {W : Type*} [Fintype W] [DecidableEq W] {S : Finset W}

theorem liftV_clsK {nc : ℕ} (part : W → Fin nc) (T : Finset S) (j : Fin nc) :
    liftV S (cls (fun x : S => part x.1) T j) = cls part (liftV S T) j := by
  ext v
  simp only [mem_liftV, cls, mem_filter]
  constructor
  · rintro ⟨h, hT, hp⟩; exact ⟨⟨h, hT⟩, hp⟩
  · rintro ⟨⟨h, hT⟩, hp⟩; exact ⟨h, hT, hp⟩

/-- **Lemma 11.1 for `K_r` inside a part.** -/
theorem lemma111Kr_on {t : ℕ} (ht : 2 ≤ t) {δ : ℝ} (hδ : 1 - 1 / (16 * ((t : ℝ) + 1)) ≤ δ)
    {ε : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4) (hδε : δ + ε ≤ 1) {k : ℕ}
    (hk : 64 * ((t : ℝ) + 1) / ε ≤ k) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ≤ ε / (2 ^ (t + 32) * ((t : ℝ) + 1) ^ 4 * k)) :
    ∃ η : ℝ, 0 < η ∧ (ApproxThresholdLE (t + 1) η δ →
    ∃ α : ℝ, 0 < α ∧ ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W]
      (part : W → Fin (t + 1)) (S : Finset W) (C : ℕ → Finset W) (n : ℕ)
      (E G0 R : Finset (Sym2 W)) (dx : W → ℕ → Fin (t + 1) → ℝ),
      n₀ ≤ n → (∀ j, #(cls part S j) = n) → (∀ e ∈ E, ∀ v ∈ e, v ∈ S) →
      (∀ x y, s(x, y) ∈ E → part x ≠ part y) →
      (∀ v ∈ S, ∀ j j', j ≠ part v → j' ≠ part v →
        dg E v (cls part S j) = dg E v (cls part S j')) →
      (∀ v ∈ S, ∃ i < k, v ∈ C i) → (∀ i < k, C i ⊆ S) →
      (∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (C i) (C i')) →
      (∀ i < k, ∀ j, n / k ≤ #(cls part (C i) j) ∧ #(cls part (C i) j) ≤ n / k + 1) →
      G0 ⊆ E \ crossK C k E → R ⊆ crossK C k E →
      (∀ x, ∀ i < k, ∀ j, dx x i j ≤ #(cls part (C i) j)) →
      (∀ i < k, ∀ x ∈ C i, ∀ j j', j ≠ part x → j' ≠ part x →
        (dg E x (cls part (C i) j) : ℝ) ≤ dg E x (cls part (C i) j') + α * n / k) →
      (∀ i < k, ∀ x ∈ S, ∀ (j : Fin (t + 1)), j ≠ part x →
        (δ + ε) * #(cls part (C i) j) ≤ dg (E \ G0) x (cls part (C i) j)) →
      (∀ i < k, ∀ x ∈ S, ∀ j, (dg R x (cls part (C i) j) : ℝ) ≤ ρ * dx x i j + α * n / k) →
      (∀ i < k, ∀ x ∈ S, x ∉ C i → ∀ j, j ≠ part x →
        ρ / 2 * #(cls part (C i) j) ≤ (dg R x (cls part (C i) j) : ℝ)) →
      (∀ i < k, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ j,
        (codeg R x y (cls part (C i) j) : ℝ) ≤ (ρ ^ 2 + α) * (n / k + 1)) →
      (∀ i < k, ∀ x ∈ S, x ∉ C i → ∀ j j', j ≠ part x → j' ≠ part x →
        (dg R x (cls part (C i) j) : ℝ) ≤ dg R x (cls part (C i) j') + 3 * α * n / k) →
      (∀ i < k, ∀ x ∈ S, ∀ y, x ∉ C i → y ∈ C i → ∀ j, j ≠ part x → j ≠ part y →
        (#(nbIn R x (cls part (C i) j)) : ℝ) ≤ dg (E \ G0) y (nbIn R x (cls part (C i) j)) +
          ρ / (8 * ((t : ℝ) + 1)) * #(cls part (C i) j)) →
      ∃ H ⊆ (E \ G0) \ crossK C k E, HasKDecomp (t + 1) (crossK C k E ∪ H) ∧
        ∀ v, (edeg H v : ℝ) ≤ 4 * ((t : ℝ) + 1) ^ 3 * ρ * n) := by
  obtain ⟨η, hη, h'⟩ := lemma111Kr ht hδ hε hε4 hδε hk hρ0 hρ
  refine ⟨η, hη, fun happ => ?_⟩
  obtain ⟨α, hα, n₀, h⟩ := h' happ
  refine ⟨α, hα, n₀, fun W _ _ part S C n E G0 R dx hn hcls hES hE3 hEdiv hcov hCS hdisj hsize
    hG0 hR hdx ha hb hc hc' hd he hf => ?_⟩
  classical
  set part' : S → Fin (t + 1) := fun x => part x.1 with hpart'
  set P' : ℕ → Finset S := fun i => (C i).subtype fun x => x ∈ S with hP'
  have hliftP : ∀ i < k, liftV S (P' i) = C i := fun i hi => liftV_subtype (hCS i hi)
  have hcell : ∀ i < k, ∀ j, liftV S (cls part' (P' i) j) = cls part (C i) j := fun i hi j => by
    rw [liftV_clsK, hliftP i hi]
  have hmemP : ∀ i < k, ∀ x : S, x ∈ P' i ↔ x.1 ∈ C i := fun i hi x => by
    simp only [hP', mem_subtype]
  have hEin : insideE S E = E := insideE_eq_self hES
  have hcrossE : lift S (crossK P' k (restr S E)) = crossK C k E := by
    rw [lift_crossK hCS, hEin]
  obtain ⟨H', hH'sub, hH'dec, hH'deg⟩ := h S part' n (restr S E) (restr S G0) (restr S R) P'
    (fun x i j => dx x.1 i j) hn
    (fun j => by
      rw [← card_liftV, liftV_clsK, liftV_univ]; exact hcls j)
    (fun x y hxy => hE3 x.1 y.1 (mem_restr.1 hxy))
    (fun v j j' hj hj' => by
      rw [dg_restr, dg_restr, liftV_clsK, liftV_clsK, liftV_univ]
      exact hEdiv v.1 v.2 j j' hj hj')
    (fun v => by
      obtain ⟨i, hi, hv⟩ := hcov v.1 v.2
      exact ⟨i, hi, (hmemP i hi v).2 hv⟩)
    (fun i hi i' hi' hii' => by
      refine disjoint_left.2 fun x h1 h2 => ?_
      exact disjoint_left.1 (hdisj i hi i' hi' hii') ((hmemP i hi x).1 h1)
        ((hmemP i' hi' x).1 h2))
    (fun i hi j => by rw [← card_liftV, hcell i hi j]; exact hsize i hi j)
    (by
      intro e he'
      have hm := (mem_restr'.1 he')
      obtain ⟨hE0, hX0⟩ := mem_sdiff.1 (hG0 hm)
      refine mem_sdiff.2 ⟨mem_restr'.2 hE0, fun hX => hX0 ?_⟩
      rw [← hcrossE]
      exact mem_lift.2 ⟨e, hX, rfl⟩)
    (by
      intro e he'
      have hm := hR (mem_restr'.1 he')
      rw [← hcrossE] at hm
      obtain ⟨f, hf, hfe⟩ := mem_lift.1 hm
      rwa [← sym2_map_val_injective hfe])
    (fun x i hi j => by rw [← card_liftV, hcell i hi j]; exact hdx x.1 i hi j)
    (fun i hi x hx j j' hj hj' => by
      rw [dg_restr, dg_restr, hcell i hi, hcell i hi]
      exact ha i hi x.1 ((hmemP i hi x).1 hx) j j' hj hj')
    (fun i hi x j hj => by
      rw [← restr_sdiff, dg_restr, hcell i hi, ← card_liftV, hcell i hi]
      exact hb i hi x.1 x.2 j hj)
    (fun i hi x j => by
      rw [dg_restr, hcell i hi]
      exact hc i hi x.1 x.2 j)
    (fun i hi x hx j hj => by
      rw [dg_restr, hcell i hi, ← card_liftV, hcell i hi]
      exact hc' i hi x.1 x.2 (fun h => hx ((hmemP i hi x).2 h)) j hj)
    (fun i hi x y hxy j => by
      rw [codeg_restr, hcell i hi]
      exact hd i hi x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h)) j)
    (fun i hi x hx j j' hj hj' => by
      rw [dg_restr, dg_restr, hcell i hi, hcell i hi]
      exact he i hi x.1 x.2 (fun h => hx ((hmemP i hi x).2 h)) j j' hj hj')
    (fun i hi x y hx hy j hjx hjy => by
      have e1 : #(nbIn (restr S R) x (cls part' (P' i) j)) = #(nbIn R x.1 (cls part (C i) j)) := by
        rw [← card_liftV, liftV_nbIn, hcell i hi]
      have e2 : dg (restr S E \ restr S G0) y (nbIn (restr S R) x (cls part' (P' i) j)) =
          dg (E \ G0) y.1 (nbIn R x.1 (cls part (C i) j)) := by
        rw [← restr_sdiff, dg_restr, liftV_nbIn, hcell i hi]
      have e3 : #(cls part' (P' i) j) = #(cls part (C i) j) := by rw [← card_liftV, hcell i hi]
      rw [e1, e2, e3]
      exact hf i hi x.1 x.2 y.1 (fun h => hx ((hmemP i hi x).2 h)) ((hmemP i hi y).1 hy) j hjx
        hjy)
  refine ⟨lift S H', fun e he' => ?_, ?_, fun v => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := mem_lift.1 he'
    obtain ⟨hf1, hf2⟩ := mem_sdiff.1 (hH'sub hf)
    rw [← restr_sdiff] at hf1
    refine mem_sdiff.2 ⟨mem_restr'.1 hf1, fun hX => hf2 ?_⟩
    rw [← hcrossE] at hX
    obtain ⟨g, hg, hge⟩ := mem_lift.1 hX
    rwa [← sym2_map_val_injective hge]
  · rw [← hcrossE, ← lift_union]
    exact hH'dec.liftK
  · by_cases hv : v ∈ S
    · rw [show v = (⟨v, hv⟩ : S).1 from rfl, edeg_lift]
      exact hH'deg ⟨v, hv⟩
    · rw [edeg_lift_of_not_mem _ hv]
      push_cast
      have : (0 : ℝ) ≤ ((t : ℝ) + 1) := by positivity
      positivity

end BKLOTGen
