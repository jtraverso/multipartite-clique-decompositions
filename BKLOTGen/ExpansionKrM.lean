/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.ExpansionKrValid

/-!
# The canonical graph `M_h` and the second transformer input `I₂` (Lemma 6.4 for `K_r`)

`M_h` (Section 6 of Barber–Kühn–Lo–Osthus–Taylor) is the `K_r`-expansion of the multigraph
obtained from a copy of `K_r` on the hubs `mv j` (one per class) by replacing each edge by `h`
parallel edges. The parallel copy `k` of the edge `mv i – mv i'` (type `p = (i, i')`, `i < i'`)
expands through the vertices `wv p k j` (`j` a class): `Mblock p k = xblk (mv i) (mv i') (wv p k)
i i'`.

Given an enumeration `idx` of the edges of `G` of each type onto `range h`, the map `φ₂` sending
`κ x ↦ mv (c x)` and `u e j ↦ wv (typ e) (idx e) j` (computed by decoding slots) identifies `Gin`
onto `M_h` (`image_expE_φ₂`, `Gin_φ₂inj`, `I₂_H'`). The second transformer input is
`I₂ = ⟨Gin, φ₂, I₁.cls, I₁.top⟩`: its fresh vertices lie above all vertices of the first
transformer, and its class function extends that of the first one (`I₂_valid`).
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen

/-- The types of edges: pairs of classes `(i, i')` with `i < i'`. -/
def typs (t : ℕ) : Finset (Fin (t + 1) × Fin (t + 1)) := univ.filter fun p => p.1 < p.2

/-- The data of `M_h`: hubs, expansion vertices and multiplicity. -/
structure KMData (t : ℕ) where
  /-- The hubs. -/
  mv : Fin (t + 1) → ℕ
  /-- The expansion vertices of the parallel copy `k` of the edge of type `p`. -/
  wv : Fin (t + 1) × Fin (t + 1) → ℕ → Fin (t + 1) → ℕ
  /-- The multiplicity. -/
  h : ℕ

namespace KMData

variable {t : ℕ} (M : KMData t)

/-- One block of `M_h`. -/
def Mblock (p : Fin (t + 1) × Fin (t + 1)) (k : ℕ) : Finset (Sym2 ℕ) :=
  xblk (M.mv p.1) (M.mv p.2) (M.wv p k) p.1 p.2

/-- The graph `M_h`. -/
def Mh : Finset (Sym2 ℕ) := (typs t).biUnion fun p => (range M.h).biUnion (M.Mblock p)

end KMData

/-- The edge encoded by a pair code. -/
def slotEdge (s : ℕ) : Sym2 ℕ := s((Nat.unpair s).1, (Nat.unpair s).2)

lemma slotEdge_pairCode (e : Sym2 ℕ) : slotEdge (pairCode e) = e := by
  unfold slotEdge
  rw [pairCode_eq, Nat.unpair_pair]
  simp only [mk_emin_emax]

namespace KEInput

variable {t : ℕ} (J : KEInput t) (M : KMData t) (idx : Sym2 ℕ → ℕ)

/-- The type of an edge: its two classes, in increasing order. -/
def typ (e : Sym2 ℕ) : Fin (t + 1) × Fin (t + 1) :=
  (min (J.c (emin e)) (J.c (emax e)), max (J.c (emin e)) (J.c (emax e)))

/-- The identification of `Gin` onto `M_h`, by decoding slots. -/
def φ₂ (v : ℕ) : ℕ :=
  if v < J.β then v
  else if (v - J.β) / (t + 1) < J.β then M.mv (J.rcls v)
  else if (v - J.β) / (t + 1) < J.β + J.β ^ 2 then
    M.wv (J.typ (slotEdge ((v - J.β) / (t + 1) - J.β))) (idx (slotEdge ((v - J.β) / (t + 1) - J.β)))
      (J.rcls v)
  else v

/-- The conditions on the data of `M_h` and on the enumeration of the edges of `G`. -/
structure KMValid : Prop where
  mv_lt : ∀ j, M.mv j < J.β
  wv_lt : ∀ p, ∀ k < M.h, ∀ j, M.wv p k j < J.β
  mv_cls : ∀ j, J.c (M.mv j) = j
  wv_cls : ∀ p, ∀ k < M.h, ∀ j, J.c (M.wv p k j) = j
  wv_inj : ∀ p p', ∀ k < M.h, ∀ k' < M.h, ∀ j j', M.wv p k j = M.wv p' k' j' →
    p = p' ∧ k = k' ∧ j = j'
  mv_ne_wv : ∀ i p, ∀ k < M.h, ∀ j, M.mv i ≠ M.wv p k j
  idx_lt : ∀ e ∈ J.G, idx e < M.h
  idx_inj : ∀ e ∈ J.G, ∀ e' ∈ J.G, J.typ e = J.typ e' → idx e = idx e' → e = e'
  idx_surj : ∀ p ∈ typs t, ∀ k < M.h, ∃ e ∈ J.G, J.typ e = p ∧ idx e = k

/-- The second transformer input: `Gin` identified onto `M_h` by `φ₂`. -/
def I₂ : KInput t := ⟨J.Gin, J.φ₂ M idx, J.I₁.cls, J.I₁.top⟩

variable {J M idx}

lemma φ₂_κ {x : ℕ} (hx : x < J.β) : J.φ₂ M idx (J.κ x) = M.mv (J.c x) := by
  unfold φ₂ κ
  rw [if_neg (not_lt.2 (J.β_le_cd x (J.c x))), cd_div, if_pos hx, rcls_cd]

lemma φ₂_u {e : Sym2 ℕ} (he : ∀ v ∈ e, v < J.β) (j : Fin (t + 1)) :
    J.φ₂ M idx (J.u e j) = M.wv (J.typ e) (idx e) j := by
  have hp := J.pairCode_lt_sq he
  unfold φ₂ u
  rw [if_neg (not_lt.2 (J.β_le_cd _ j)), cd_div, if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left, rcls_cd, slotEdge_pairCode]

lemma typ_mem (hv : J.EValid) {e : Sym2 ℕ} (he : e ∈ J.G) : J.typ e ∈ typs t :=
  mem_filter.2 ⟨mem_univ _, min_lt_max.2 (c_ne hv he)⟩

section valid

variable (hv : J.EValid) (hM : J.KMValid M idx)
include hv hM

/-- The image of the expansion of one edge is its block of `M_h`. -/
theorem image_expE_φ₂ {e : Sym2 ℕ} (he : e ∈ J.G) :
    (J.expE e).image (Sym2.map (J.φ₂ M idx)) = M.Mblock (J.typ e) (idx e) := by
  have hcomp : J.φ₂ M idx ∘ J.u e = M.wv (J.typ e) (idx e) :=
    funext fun j => φ₂_u (hv.lt_β e he) j
  have hinj : Function.Injective (M.wv (J.typ e) (idx e)) := fun j j' h =>
    (hM.wv_inj _ _ _ (hM.idx_lt e he) _ (hM.idx_lt e he) j j' h).2.2
  rw [expE_eq, image_xblk (by rw [hcomp]; exact hinj), hcomp, φ₂_κ (emin_lt hv he),
    φ₂_κ (emax_lt hv he)]
  unfold KMData.Mblock typ
  rcases lt_or_gt_of_ne (c_ne hv he) with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
  · rw [min_eq_right h.le, max_eq_left h.le, xblk_swap]

/-- `φ₂` is injective on the vertices of the expansion of one edge. -/
lemma φ₂_injOn_expE {e : Sym2 ℕ} (he : e ∈ J.G) : ∀ v w,
    ((∃ j, v = J.u e j) ∨ v = J.κ (emin e) ∨ v = J.κ (emax e)) →
    ((∃ j, w = J.u e j) ∨ w = J.κ (emin e) ∨ w = J.κ (emax e)) →
    J.φ₂ M idx v = J.φ₂ M idx w → v = w := by
  have hκ1 := φ₂_κ (M := M) (idx := idx) (emin_lt hv he)
  have hκ2 := φ₂_κ (M := M) (idx := idx) (emax_lt hv he)
  have hu := fun j => φ₂_u (M := M) (idx := idx) (hv.lt_β e he) j
  have hk := hM.idx_lt e he
  have hmm : ∀ i i', M.mv i = M.mv i' → i = i' := fun i i' h => by
    have := congrArg J.c h
    rwa [hM.mv_cls, hM.mv_cls] at this
  have hc := c_ne hv he
  intro v w hv' hw' h
  rcases hv' with ⟨j, rfl⟩ | rfl | rfl <;> rcases hw' with ⟨j', rfl⟩ | rfl | rfl
  · rw [hu, hu] at h
    rw [(hM.wv_inj _ _ _ hk _ hk _ _ h).2.2]
  · rw [hu, hκ1] at h; exact absurd h.symm (hM.mv_ne_wv _ _ _ hk _)
  · rw [hu, hκ2] at h; exact absurd h.symm (hM.mv_ne_wv _ _ _ hk _)
  · rw [hκ1, hu] at h; exact absurd h (hM.mv_ne_wv _ _ _ hk _)
  · rfl
  · rw [hκ1, hκ2] at h; exact absurd (hmm _ _ h) hc
  · rw [hκ2, hu] at h; exact absurd h (hM.mv_ne_wv _ _ _ hk _)
  · rw [hκ2, hκ1] at h; exact absurd (hmm _ _ h).symm hc
  · rfl

/-- `φ₂` is injective on the edges of `Gin`. -/
theorem Gin_φ₂inj : ∀ f ∈ J.Gin, ∀ f' ∈ J.Gin,
    f.map (J.φ₂ M idx) = f'.map (J.φ₂ M idx) → f = f' := by
  intro f hf f' hf' h
  obtain ⟨e, he, hfe⟩ := mem_Gin.1 hf
  obtain ⟨e', he', hfe'⟩ := mem_Gin.1 hf'
  obtain ⟨j, hj⟩ := exists_u_mem hfe
  have hmem : J.φ₂ M idx (J.u e j) ∈ f'.map (J.φ₂ M idx) := by
    rw [← h]
    exact Sym2.mem_map.2 ⟨_, hj, rfl⟩
  obtain ⟨w, hw, hwv⟩ := Sym2.mem_map.1 hmem
  have hee : e = e' := by
    rw [φ₂_u (hv.lt_β e he)] at hwv
    rcases mem_expE_vertex hfe' hw with ⟨j', rfl⟩ | rfl | rfl
    · rw [φ₂_u (hv.lt_β e' he')] at hwv
      obtain ⟨h1, h2, -⟩ := hM.wv_inj _ _ _ (hM.idx_lt e' he') _ (hM.idx_lt e he) _ _ hwv
      exact hM.idx_inj e he e' he' h1.symm h2.symm
    · rw [φ₂_κ (emin_lt hv he')] at hwv
      exact absurd hwv (hM.mv_ne_wv _ _ _ (hM.idx_lt e he) _)
    · rw [φ₂_κ (emax_lt hv he')] at hwv
      exact absurd hwv (hM.mv_ne_wv _ _ _ (hM.idx_lt e he) _)
  subst hee
  exact map_eq_imp_of_injOn (φ₂_injOn_expE hv hM he) (fun v hv' => mem_expE_vertex hfe hv')
    (fun v hv' => mem_expE_vertex hfe' hv') h

lemma φ₂_vals {f : Sym2 ℕ} (hf : f ∈ J.Gin) {v : ℕ} (hvf : v ∈ f) :
    J.φ₂ M idx v < J.β ∧ J.c (J.φ₂ M idx v) = J.cls0 v := by
  rcases Gin_vertex hf hvf with ⟨e, he, j, rfl⟩ | ⟨x, hx, rfl⟩
  · rw [φ₂_u (hv.lt_β e he), J.cls0_u]
    exact ⟨hM.wv_lt _ _ (hM.idx_lt e he) _, hM.wv_cls _ _ (hM.idx_lt e he) _⟩
  · rw [φ₂_κ (lt_supp hv hx), J.cls0_κ]
    exact ⟨hM.mv_lt _, hM.mv_cls _⟩

/-- The second graph of the second transformer is `M_h`. -/
theorem I₂_H' : (J.I₂ M idx).toKT.H' = M.Mh := by
  change J.Gin.image (Sym2.map (J.φ₂ M idx)) = M.Mh
  unfold Gin KMData.Mh
  rw [biUnion_image, biUnion_congr rfl (fun e he => image_expE_φ₂ hv hM he)]
  ext g
  simp only [mem_biUnion, mem_range]
  constructor
  · rintro ⟨e, he, hg⟩
    exact ⟨J.typ e, typ_mem hv he, idx e, hM.idx_lt e he, hg⟩
  · rintro ⟨p, hp, k, hk, hg⟩
    obtain ⟨e, he, rfl, rfl⟩ := hM.idx_surj p hp k hk
    exact ⟨e, he, hg⟩

end valid

/-- **`I₂` is a valid transformer input.** -/
theorem I₂_valid (ht : 2 ≤ t) (hv : J.KValid) (hM : J.KMValid M idx) : (J.I₂ M idx).Valid where
  two_le := ht
  lt_b := fun _ hf _ hvf => (Gin_lt_bnd hv.toEValid hf hvf).1.trans_le bnd_le_top
  φlt_b := fun _ hf _ hvf =>
    ((φ₂_vals hv.toEValid hM hf hvf).1.trans_le β_le_bnd).trans_le bnd_le_top
  cross := fun x y h => by
    show J.I₁.cls x ≠ J.I₁.cls y
    rw [I₁_cls (Gin_lt_bnd hv.toEValid h (Sym2.mem_mk_left x y)).1,
      I₁_cls (Gin_lt_bnd hv.toEValid h (Sym2.mem_mk_right x y)).1]
    exact Gin_cross hv.toEValid h
  φc := fun _ hf v hvf => by
    show J.I₁.cls (J.φ₂ M idx v) = J.I₁.cls v
    have h := φ₂_vals hv.toEValid hM hf hvf
    rw [I₁_cls (h.1.trans_le β_le_bnd), I₁_cls (Gin_lt_bnd hv.toEValid hf hvf).1,
      J.cls0_of_lt h.1, h.2]
  HH' := fun _ hf _ hf' v hvf h => by
    obtain ⟨w, hw, hwv⟩ := Sym2.mem_map.1 h
    have h1 : (J.I₂ M idx).φ w < J.β := (φ₂_vals hv.toEValid hM hf' hw).1
    have h2 := (Gin_lt_bnd hv.toEValid hf hvf).2
    rw [hwv] at h1
    omega
  φinj := Gin_φ₂inj hv.toEValid hM
  div := by
    intro x hx j j' hj hj'
    obtain ⟨f₀, hf₀, hxf₀⟩ := mem_supp.1 hx
    have hxb := (Gin_lt_bnd hv.toEValid hf₀ hxf₀).1
    have key : ∀ k, (J.I₂ M idx).H.filter (fun f => x ∈ f ∧ k ∈ (J.I₂ M idx).ecls f) =
        J.I₁.H.filter (fun f => x ∈ f ∧ k ∈ J.I₁.ecls f) := by
      intro k
      refine filter_congr fun f hf => ?_
      have hE : (J.I₂ M idx).ecls f = J.I₁.ecls f := by
        unfold KInput.ecls
        refine image_congr fun w hw => ?_
        show J.I₁.cls w = J.cls0 w
        exact I₁_cls (Gin_lt_bnd hv.toEValid hf (Sym2.mem_toFinset.1 (mem_coe.1 hw))).1
      rw [hE]
    rw [key, key]
    have hc : (J.I₂ M idx).c x = J.I₁.c x := I₁_cls hxb
    rw [hc] at hj hj'
    exact I₁_div hv x hx j j' hj hj'

end KEInput

end BKLOTGen
