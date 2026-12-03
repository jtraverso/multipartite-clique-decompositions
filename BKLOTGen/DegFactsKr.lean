/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.DegGadgetKr

/-!
# Proposition 10.8 of BKLOT for `K_r`

For a copy `D₁` of `θ(D_{x,y})` (labels `W¹, W² ↦ P a`, `W³ ↦ P b`, `a ≠ b`) and its part
`D₂ = θ(D^{j₂}_{x→y})`:
* **10.8(ii)** (`dg_D₁_localK`): every vertex of `P a` or `P b` has as many `D₁`-neighbours in all
  the cells of its own part of the classes other than its own;
* **10.8(iii)** (`dg_D₂K`): for `v ∈ P a` and classes `c, c'` other than its own,
  `d_{D₂}(v, U^b_c) - d_{D₂}(v, U^b_{c'})` is `-1` if `v = x`, `c = j₂`, `+1` if `v = y`, `c = j₂`
  (and symmetrically in `c'`), and `0` otherwise; stated without subtraction;
* a copy gives no neighbours to a vertex outside its parts, nor inside a set avoiding them
  (`dg_D_zeroK`).
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen.Bal

namespace ThK

variable {s k : ℕ} {W : Type*} [Fintype W] [DecidableEq W]

/-- A block on the edge `wu` exists when the multiplicity is positive. -/
theorem exists_block_of_val {S : Finset ((KV k s × KV k s) × ℕ)} {w u : KV k s}
    (h : 0 < (mult S).val w u) : ∃ p ∈ S, p.1 = (w, u) ∨ p.1 = (u, w) := by
  unfold MGK.val at h
  split_ifs at h with h1 h2
  · obtain ⟨p, hp⟩ := card_pos.1 h
    exact ⟨p, (mem_filter.1 hp).1, Or.inl (mem_filter.1 hp).2⟩
  · obtain ⟨p, hp⟩ := card_pos.1 h
    exact ⟨p, (mem_filter.1 hp).1, Or.inr (mem_filter.1 hp).2⟩
  · omega

/-- The endpoints of a block are in the support. -/
theorem kv_mem_supp {S : Finset ((KV k s × KV k s) × ℕ)} {p : (KV k s × KV k s) × ℕ}
    (hp : p ∈ S) : kv p.1.1 ∈ supp (Th S) ∧ kv p.1.2 ∈ supp (Th S) := by
  have h0 : s(kv p.1.1, loc p.1 p.2 (.inr (true, p.1.2.2))) ∈ Th S := by
    rw [← loc_false p.1 p.2]
    exact mk_mem_Th hp (adjT_inl.2 rfl)
  have h1 : s(kv p.1.2, loc p.1 p.2 (.inr (false, p.1.1.2))) ∈ Th S := by
    rw [← loc_true p.1 p.2]
    exact mk_mem_Th hp (adjT_inl.2 rfl)
  exact ⟨mem_supp.2 ⟨_, h0, Sym2.mem_mk_left _ _⟩, mem_supp.2 ⟨_, h1, Sym2.mem_mk_left _ _⟩⟩

theorem kv_mem_supp_of_val {S : Finset ((KV k s × KV k s) × ℕ)} {w u : KV k s}
    (h : 0 < (mult S).val w u) : kv w ∈ supp (Th S) := by
  obtain ⟨p, hp, hpe | hpe⟩ := exists_block_of_val h
  · have := (kv_mem_supp hp).1
    rwa [hpe] at this
  · have := (kv_mem_supp hp).2
    rwa [hpe] at this

theorem root₀_mem_supp {j₁ j₂ : Fin (s + 2)} (h12 : j₁ ≠ j₂) :
    j₁.val ∈ supp (Th (S₂ j₁ j₂)) := by
  rw [← kv_root₀]
  refine kv_mem_supp_of_val (u := (0, j₂)) ?_
  rw [show (mult (S₂ j₁ j₂)).val = (dMGK j₁ j₂).val from mult_zero_sub _, dMGK_val_root₀ h12]
  norm_num

theorem root₁_mem_supp {j₁ j₂ : Fin (s + 2)} (h12 : j₁ ≠ j₂) :
    s + 2 + j₁.val ∈ supp (Th (S₂ j₁ j₂)) := by
  rw [← kv_root₁]
  refine kv_mem_supp_of_val (u := (2, j₂)) ?_
  rw [show (mult (S₂ j₁ j₂)).val = (dMGK j₁ j₂).val from mult_zero_sub _, dMGK_val_y h12]
  simp

/-- Membership of the image of a labelled vertex in a cell of the part `b`. -/
theorem IsEmb.mem_cls_b {part : W → Fin (s + 2)} {P : ℕ → Finset W} {a b : ℕ}
    (hab : Disjoint (P a) (P b)) {S₀ : Finset ((KV 3 s × KV 3 s) × ℕ)} {f : ℕ → W}
    (hf : IsEmb part (Theta.Pab P a b) S₀ f) {S : Finset ((KV 3 s × KV 3 s) × ℕ)}
    (hS : S ⊆ S₀) (c : Fin (s + 2)) : ∀ y ∈ supp (Th S), ∀ v : KV 3 s,
      glab (k := 3) (s := s) y = some v →
      (f y ∈ Vortex.cls part (P b) c ↔ (v.1 : ℕ) = 2 ∧ v.2 = c) := by
  intro y hy v hv
  have hfy := hf.lab y (supp_mono (Th_mono hS) hy) v hv
  simp only [cellK, Theta.Pab] at hfy
  constructor
  · intro h
    by_cases h2 : (v.1 : ℕ) = 2
    · rw [if_pos h2] at hfy
      exact ⟨h2, (Vortex.part_of_mem_cls hfy).symm.trans (Vortex.part_of_mem_cls h)⟩
    · rw [if_neg h2] at hfy
      exact absurd (Vortex.cls_subset _ _ _ h)
        (disjoint_left.1 hab (Vortex.cls_subset _ _ _ hfy))
  · rintro ⟨h2, rfl⟩
    rwa [if_pos h2] at hfy

theorem sum_filter_eq_single (g : KV 3 s → ℕ) (c : Fin (s + 2)) :
    ∑ u ∈ univ.filter (fun u : KV 3 s => (u.1 : ℕ) = 2 ∧ u.2 = c), g u = g (2, c) := by
  rw [show (univ.filter fun u : KV 3 s => (u.1 : ℕ) = 2 ∧ u.2 = c) = {(2, c)} by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext (Fin.ext h1) h2
    · rintro rfl
      exact ⟨rfl, rfl⟩]
  exact sum_singleton _ _

theorem card_filter_other (x c : Fin (s + 2)) (hc : c ≠ x) (p : Prop) [Decidable p] :
    #(univ.filter fun c'' : Fin (s + 2) => c'' ≠ x ∧ (p ∧ c'' = c)) = if p then 1 else 0 := by
  by_cases hp : p
  · rw [if_pos hp, card_eq_one]
    refine ⟨c, ?_⟩
    ext c''
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · exact fun h => h.2.2
    · rintro rfl; exact ⟨hc, hp, rfl⟩
  · rw [if_neg hp, card_eq_zero, filter_eq_empty_iff]
    exact fun c'' _ h => hp h.2.1

/-- **Proposition 10.8(iii)** for `K_r`. -/
theorem dg_D₂K {part : W → Fin (s + 2)} {P : ℕ → Finset W} {a b : ℕ}
    (hab : Disjoint (P a) (P b)) {f : ℕ → W} {j₁ j₂ : Fin (s + 2)} (h12 : j₁ ≠ j₂)
    {S : Finset ((KV 3 s × KV 3 s) × ℕ)} (hf : IsEmb part (Theta.Pab P a b) S f)
    (hsub : S₂ j₁ j₂ ⊆ S) (v : W) (hv : v ∈ P a) (c c' : Fin (s + 2)) (hc : c ≠ part v)
    (hc' : c' ≠ part v) :
    dg ((Th (S₂ j₁ j₂)).image (Sym2.map f)) v (Vortex.cls part (P b) c) +
        (if v = f j₁.val ∧ c = j₂ then 1 else 0) +
        (if v = f (s + 2 + j₁.val) ∧ c' = j₂ then 1 else 0) =
      dg ((Th (S₂ j₁ j₂)).image (Sym2.map f)) v (Vortex.cls part (P b) c') +
        (if v = f j₁.val ∧ c' = j₂ then 1 else 0) +
        (if v = f (s + 2 + j₁.val) ∧ c = j₂ then 1 else 0) := by
  classical
  have hO : Ord (S₂ j₁ j₂) := ord_bl _ _
  have hinj := hf.mono hsub
  have hr₀ := root₀_mem_supp h12
  have hr₁ := root₁_mem_supp h12
  have hxy : f j₁.val ≠ f (s + 2 + j₁.val) := fun h => by
    have := hinj _ hr₀ _ hr₁ h
    omega
  by_cases hz : ∃ z ∈ supp (Th (S₂ j₁ j₂)), f z = v
  · obtain ⟨z, hz, rfl⟩ := hz
    rw [dg_image hinj hz, dg_image hinj hz]
    have hlab := hf.lab z (supp_mono (Th_mono hsub) hz)
    rcases supp_cases hz with ⟨w, rfl⟩ | ⟨p, hp, q, rfl⟩
    · rw [ncnt_kv hO w _ _ (hf.mem_cls_b hab hsub c), ncnt_kv hO w _ _ (hf.mem_cls_b hab hsub c'),
        sum_filter_eq_single, sum_filter_eq_single,
        show (mult (S₂ j₁ j₂)).val = (dMGK j₁ j₂).val from mult_zero_sub _]
      have hpw : part (f (kv w)) = w.2 := Vortex.part_of_mem_cls (hlab w (glab_kv w))
      by_cases h0 : w = (0, j₁)
      · subst h0
        rw [kv_root₀] at hc hc' hpw ⊢
        rw [dMGK_val_x, dMGK_val_x]
        simp only [hxy, false_and, if_false, true_and, Nat.add_zero]
        rw [hpw] at hc hc'
        by_cases h1 : c = j₂ <;> by_cases h2 : c' = j₂ <;> simp_all
      by_cases h1 : w = (1, j₁)
      · subst h1
        rw [kv_root₁] at hc hc' hpw ⊢
        rw [dMGK_val_y h12, dMGK_val_y h12]
        simp only [hxy.symm, false_and, if_false, true_and, Nat.add_zero]
        omega
      · have hne₀ : f (kv w) ≠ f j₁.val := fun h => h0 (kv_inj (by
          rw [kv_root₀]; exact hinj _ hz _ hr₀ h))
        have hne₁ : f (kv w) ≠ f (s + 2 + j₁.val) := fun h => h1 (kv_inj (by
          rw [kv_root₁]; exact hinj _ hz _ hr₁ h))
        have hw2 : (w.1 : ℕ) ≠ 2 := by
          intro h2
          have := hlab w (glab_kv w)
          simp only [cellK, Theta.Pab, if_pos h2] at this
          exact disjoint_left.1 hab hv (Vortex.cls_subset _ _ _ this)
        have hw2' : w.1 ≠ 2 := fun h => hw2 (by rw [h]; rfl)
        rw [dMGK_val_other w c hw2' h0 h1, dMGK_val_other w c' hw2' h0 h1]
        simp [hne₀, hne₁]
    · -- a private vertex
      have hge := base_ge (k := 3) p.1 p.2
      have hne₀ : f (base p.1 p.2 + off q.1 q.2) ≠ f j₁.val := fun h => by
        have := hinj _ hz _ hr₀ h
        omega
      have hne₁ : f (base p.1 p.2 + off q.1 q.2) ≠ f (s + 2 + j₁.val) := fun h => by
        have := hinj _ hz _ hr₁ h
        have := j₁.isLt
        omega
      simp only [hne₀, hne₁, false_and, if_false, Nat.add_zero]
      rw [ncnt_base hO.ok hp q _ _ (hf.mem_cls_b hab hsub c),
        ncnt_base hO.ok hp q _ _ (hf.mem_cls_b hab hsub c')]
      have hpa : part (f (base p.1 p.2 + off q.1 q.2)) = q.2 :=
        Vortex.part_of_mem_cls (hlab _ (glab_base p.1 p.2 q))
      rw [hpa] at hc hc'
      exact (card_filter_other q.2 c hc
        (((if !q.1 then p.1.2.1 else p.1.1.1 : Fin 3) : ℕ) = 2)).trans
        (card_filter_other q.2 c' hc' _).symm
  · push Not at hz
    rw [dg_image_out hz, dg_image_out hz]
    have hne₀ : v ≠ f j₁.val := fun h => hz _ hr₀ h.symm
    have hne₁ : v ≠ f (s + 2 + j₁.val) := fun h => hz _ hr₁ h.symm
    simp [hne₀, hne₁]

/-- The part labelling a vertex of `K_r(3)`. -/
def hpK (a b : ℕ) (u : KV 3 s) : ℕ := if (u.1 : ℕ) = 2 then b else a

theorem IsEmb.mem_cls_i {part : W → Fin (s + 2)} {P : ℕ → Finset W} {a b : ℕ}
    (hab : Disjoint (P a) (P b)) {S₀ : Finset ((KV 3 s × KV 3 s) × ℕ)} {f : ℕ → W}
    (hf : IsEmb part (Theta.Pab P a b) S₀ f) {S : Finset ((KV 3 s × KV 3 s) × ℕ)}
    (hS : S ⊆ S₀) {i : ℕ} (hi : i = a ∨ i = b) (c : Fin (s + 2)) :
    ∀ y ∈ supp (Th S), ∀ v : KV 3 s, glab (k := 3) (s := s) y = some v →
      (f y ∈ Vortex.cls part (P i) c ↔ hpK a b v = i ∧ v.2 = c) := by
  intro y hy v hv
  have hfy := hf.lab y (supp_mono (Th_mono hS) hy) v hv
  have hfy' : f y ∈ Vortex.cls part (P (hpK a b v)) v.2 := by
    simpa only [cellK, Theta.Pab, hpK, apply_ite P] using hfy
  constructor
  · intro h
    refine ⟨?_, (Vortex.part_of_mem_cls hfy').symm.trans (Vortex.part_of_mem_cls h)⟩
    by_contra hne
    have hpv : hpK a b v = a ∨ hpK a b v = b := by unfold hpK; split_ifs <;> simp
    have : Disjoint (P (hpK a b v)) (P i) := by
      rcases hpv with h1 | h1 <;> rcases hi with h2 | h2 <;> rw [h1, h2] at hne ⊢
      · exact absurd rfl hne
      · exact hab
      · exact hab.symm
      · exact absurd rfl hne
    exact disjoint_left.1 this (Vortex.cls_subset _ _ _ hfy') (Vortex.cls_subset _ _ _ h)
  · rintro ⟨h1, rfl⟩
    rwa [h1] at hfy'

/-- **Proposition 10.8(ii)** for `K_r`. -/
theorem dg_D₁_localK {part : W → Fin (s + 2)} {P : ℕ → Finset W} {a b : ℕ}
    (hab : Disjoint (P a) (P b)) {S : Finset ((KV 3 s × KV 3 s) × ℕ)} (hO : Ord S)
    (hval : ∀ w u : KV 3 s, w.2 ≠ u.2 → (mult S).val w u = 1) {f : ℕ → W}
    (hf : IsEmb part (Theta.Pab P a b) S f) {i : ℕ} (hi : i = a ∨ i = b) (v : W) (hv : v ∈ P i)
    (c c' : Fin (s + 2)) (hc : c ≠ part v) (hc' : c' ≠ part v) :
    dg ((Th S).image (Sym2.map f)) v (Vortex.cls part (P i) c) =
      dg ((Th S).image (Sym2.map f)) v (Vortex.cls part (P i) c') := by
  classical
  by_cases hz : ∃ z ∈ supp (Th S), f z = v
  · obtain ⟨z, hz, rfl⟩ := hz
    rw [dg_image hf.inj hz, dg_image hf.inj hz]
    have hown : ∀ u, glab (k := 3) (s := s) z = some u → hpK a b u = i ∧ u.2 = part (f z) :=
      fun u hu => ((hf.mem_cls_i hab le_rfl hi (part (f z))) z hz u hu).1
        (mem_filter.2 ⟨hv, rfl⟩)
    rcases supp_cases hz with ⟨w, rfl⟩ | ⟨p, hp', q, rfl⟩
    · obtain ⟨-, hw2⟩ := hown w (glab_kv w)
      rw [ncnt_kv hO w _ _ (hf.mem_cls_i hab le_rfl hi c),
        ncnt_kv hO w _ _ (hf.mem_cls_i hab le_rfl hi c')]
      rw [sum_congr rfl fun u hu => hval w u (by
          rw [(mem_filter.1 hu).2.2, hw2]; exact Ne.symm hc),
        sum_congr rfl fun u hu => hval w u (by
          rw [(mem_filter.1 hu).2.2, hw2]; exact Ne.symm hc')]
      simp only [sum_const, smul_eq_mul, Nat.mul_one]
      refine card_bij (fun u _ => (u.1, c')) (fun u hu => ?_) (fun u hu u' hu' h => ?_)
        (fun u hu => ?_)
      · obtain ⟨-, h1, -⟩ := mem_filter.1 hu
        exact mem_filter.2 ⟨mem_univ _, h1, rfl⟩
      · obtain ⟨-, -, h2⟩ := mem_filter.1 hu
        obtain ⟨-, -, h2'⟩ := mem_filter.1 hu'
        exact Prod.ext (Prod.mk.inj h).1 (h2.trans h2'.symm)
      · obtain ⟨-, h1, h2⟩ := mem_filter.1 hu
        exact ⟨(u.1, c), mem_filter.2 ⟨mem_univ _, h1, rfl⟩, Prod.ext rfl h2.symm⟩
    · obtain ⟨-, hpc⟩ := hown _ (glab_base p.1 p.2 q)
      rw [ncnt_base hO.ok hp' q _ _ (hf.mem_cls_i hab le_rfl hi c),
        ncnt_base hO.ok hp' q _ _ (hf.mem_cls_i hab le_rfl hi c')]
      have hq2 : (blab p.1 (.inr q)).2 = q.2 := rfl
      rw [← hpc, hq2] at hc hc'
      exact (card_filter_other q.2 c hc
        (hpK a b ((if !q.1 then p.1.2.1 else p.1.1.1), c) = i)).trans
        (card_filter_other q.2 c' hc' _).symm
  · push Not at hz
    rw [dg_image_out hz, dg_image_out hz]

/-- The vertices of a copy of `θ(D)` lie in its two parts. -/
theorem IsEmb.mem_parts {part : W → Fin (s + 2)} {P : ℕ → Finset W} {a b : ℕ}
    {S : Finset ((KV 3 s × KV 3 s) × ℕ)} {f : ℕ → W} (hf : IsEmb part (Theta.Pab P a b) S f)
    {z : ℕ} (hz : z ∈ supp (Th S)) : f z ∈ P a ∨ f z ∈ P b := by
  obtain ⟨u, hu⟩ := glab_some hz
  have h := hf.lab z hz u hu
  simp only [cellK, Theta.Pab] at h
  split_ifs at h
  · exact Or.inr (Vortex.cls_subset _ _ _ h)
  · exact Or.inl (Vortex.cls_subset _ _ _ h)

/-- A copy of `θ(D)` gives no neighbours to a vertex outside its parts, nor inside a set avoiding
them. -/
theorem dg_D_zeroK {part : W → Fin (s + 2)} {P : ℕ → Finset W} {a b : ℕ}
    {S S' : Finset ((KV 3 s × KV 3 s) × ℕ)} {f : ℕ → W} (hf : IsEmb part (Theta.Pab P a b) S f)
    (hS' : S' ⊆ S) (v : W) (T : Finset W)
    (h : (v ∉ P a ∧ v ∉ P b) ∨ ∀ y ∈ T, y ∉ P a ∧ y ∉ P b) :
    dg ((Th S').image (Sym2.map f)) v T = 0 := by
  refine card_eq_zero.2 (eq_empty_of_forall_notMem fun y hy => ?_)
  obtain ⟨hyT, hvy⟩ := mem_nbIn.1 hy
  obtain ⟨e, he, hev⟩ := mem_image.1 hvy
  induction e using Sym2.ind with
  | _ p r =>
    rw [Sym2.map_mk] at hev
    have hp := hf.mem_parts (supp_mono (Th_mono hS') (mem_supp.2 ⟨_, he, Sym2.mem_mk_left _ _⟩))
    have hr := hf.mem_parts (supp_mono (Th_mono hS') (mem_supp.2 ⟨_, he, Sym2.mem_mk_right _ _⟩))
    have hvp : v = f p ∨ v = f r := by
      rcases Sym2.eq_iff.1 hev with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    have hyp : y = f p ∨ y = f r := by
      rcases Sym2.eq_iff.1 hev with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact Or.inr h2.symm
      · exact Or.inl h1.symm
    rcases h with ⟨hva, hvb⟩ | hT
    · rcases hvp with rfl | rfl
      · rcases hp with h | h
        · exact hva h
        · exact hvb h
      · rcases hr with h | h
        · exact hva h
        · exact hvb h
    · obtain ⟨hya, hyb⟩ := hT y hyT
      rcases hyp with rfl | rfl
      · rcases hp with h | h
        · exact hya h
        · exact hyb h
      · rcases hr with h | h
        · exact hya h
        · exact hyb h

end ThK

end BKLOTGen.Bal
