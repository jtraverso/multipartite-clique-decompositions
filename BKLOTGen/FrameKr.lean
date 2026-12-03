/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.ExpansionKrM
public import BKLOT.AbsorberDegen
public import BKLOTGen.KDecompAlg

/-!
# Lemma 6.4 for `K_r`: the `(G, M_h)`-transformer `T_G = T₁ ∪ T₂ ∪ Gin ∪ Att`

`T₁` is the concrete transformer between `Gin` and `Gatt = G ∪ Att` (input `I₁`), `T₂` the one
between `Gin` and `M_h` (input `I₂`, fresh vertices above those of `T₁`). By
`IsKTransformer.compose64`, `T_G` is a `(G, M_h)`-transformer for `K_r` (`lemma64`) as soon as
`G` and `M_h` are edge-disjoint; all other disjointness conditions follow from the vertex ranges
(`Below`, `Touches`).

For the greedy embedding we also record that `T_G` is `r`-partite with respect to the class
function of `I₂` (`cross_TG`), that every edge has an end `≥ β` (`touches_TG`), that all its
vertices lie below `I₂.top` (`below_TG`) and that its back-degeneracy is at most `2 (r - 1)`
(`natDegen_TG`): the four pieces own disjoint ranges of larger ends (`[bnd, I₁.top)`,
`[I₁.top, ∞)`, the expansion vertices `u e j`, the attached vertices `a e j`), `Gin` and `Att`
have back-degeneracy `r - 1`.
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen

variable {t : ℕ}

/-- The concrete transformer is a `K_r`-transformer. -/
lemma KInput.isKTransformer {I : KInput t} (hv : I.Valid) :
    IsKTransformer (t + 1) I.toKT.T I.H I.toKT.H' := by
  obtain ⟨h1, h2, h3, h4⟩ := KInput.concrete_transformer hv
  exact ⟨h1, h2, ⟨_, h3⟩, ⟨_, h4⟩⟩

lemma vert_mem_kE {s : Finset ℕ} {g : Sym2 ℕ} (hg : g ∈ kE s) {z : ℕ} (hz : z ∈ g) : z ∈ s := by
  obtain ⟨p, hp, q, hq, -, rfl⟩ := mem_kE.1 hg
  rcases Sym2.mem_iff.1 hz with rfl | rfl
  · exact hp
  · exact hq

lemma xblk_vertex {x y : ℕ} {U : Fin (t + 1) → ℕ} {a b : Fin (t + 1)} {g : Sym2 ℕ}
    (hg : g ∈ xblk x y U a b) {v : ℕ} (hv : v ∈ g) : v = x ∨ v = y ∨ ∃ j, v = U j := by
  unfold xblk at hg
  rcases mem_union.1 hg with hg | hg
  · obtain ⟨j, -, rfl⟩ := mem_image.1 (vert_mem_kE (mem_erase.1 hg).2 hv)
    exact Or.inr (Or.inr ⟨j, rfl⟩)
  · rcases mem_insert.1 hg with rfl | hg
    · rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨b, rfl⟩)
    · rw [mem_singleton.1 hg] at hv
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨a, rfl⟩)

namespace KMData

variable (M : KMData t)

lemma mem_Mh {g : Sym2 ℕ} : g ∈ M.Mh ↔ ∃ p ∈ typs t, ∃ k < M.h, g ∈ M.Mblock p k := by
  unfold Mh
  simp only [mem_biUnion, mem_range]

variable {M}

lemma Mh_vertex {g : Sym2 ℕ} (hg : g ∈ M.Mh) {v : ℕ} (hv : v ∈ g) :
    (∃ i, v = M.mv i) ∨ ∃ p, ∃ k < M.h, ∃ j, v = M.wv p k j := by
  obtain ⟨p, -, k, hk, hg⟩ := (mem_Mh M).1 hg
  rcases xblk_vertex hg hv with h | h | ⟨j, h⟩
  · exact Or.inl ⟨_, h⟩
  · exact Or.inl ⟨_, h⟩
  · exact Or.inr ⟨p, k, hk, j, h⟩

end KMData

namespace KEInput

variable (J : KEInput t) (M : KMData t) (idx : Sym2 ℕ → ℕ)

/-- The transformer between `Gin` and `Gatt`. -/
noncomputable def T₁ : Finset (Sym2 ℕ) := J.I₁.toKT.T

/-- The transformer between `Gin` and `M_h`. -/
noncomputable def T₂ : Finset (Sym2 ℕ) := (J.I₂ M idx).toKT.T

/-- The `(G, M_h)`-transformer of Lemma 6.4. -/
noncomputable def TG : Finset (Sym2 ℕ) := J.T₁ ∪ J.T₂ M idx ∪ J.Gin ∪ J.Att

variable {J M idx}

lemma mem_Att {g : Sym2 ℕ} : g ∈ J.Att ↔ ∃ e ∈ J.G, g ∈ kE (J.attS e) := by
  unfold Att
  exact mem_biUnion

lemma touches_Gin : Touches J.β J.Gin := fun f hf => by
  obtain ⟨e, -, hfe⟩ := mem_Gin.1 hf
  obtain ⟨j, hj⟩ := exists_u_mem hfe
  exact ⟨_, hj, J.β_le_cd _ _⟩

lemma touches_Att : Touches J.β J.Att := fun g hg => by
  obtain ⟨e, -, hg⟩ := mem_Att.1 hg
  obtain ⟨j, hj⟩ := a_mem_of_kE_attS hg
  exact ⟨_, hj, J.β_le_cd _ _⟩

lemma κ_lt_u {x : ℕ} (hx : x < J.β) (e : Sym2 ℕ) (j : Fin (t + 1)) : J.κ x < J.u e j := by
  have h1 : (t + 1) * (x + 1) ≤ (t + 1) * (J.β + pairCode e) := Nat.mul_le_mul_left _ (by omega)
  have h2 : (t + 1) * (x + 1) = (t + 1) * x + (t + 1) := by ring
  have h3 := (J.c x).2
  unfold κ u cd
  omega

section evalid

variable (hv : J.EValid)
include hv

lemma below_G : Below J.β J.G := fun f hf v hvf => hv.lt_β f hf v hvf

lemma below_Gin : Below J.bnd J.Gin := fun _ hf _ hvf => (Gin_lt_bnd hv hf hvf).1

lemma below_Att : Below J.bnd J.Att := fun g hg v hvg => by
  obtain ⟨e, he, hg⟩ := mem_Att.1 hg
  rcases mem_attS.1 (vert_mem_kE hg hvg) with rfl | ⟨j, -, rfl⟩
  · exact (emin_lt hv he).trans_le β_le_bnd
  · exact a_lt_bnd hv he j

lemma disjoint_Gin_Att : Disjoint J.Gin J.Att := disjoint_left.2 fun g hin hatt => by
  obtain ⟨e, -, hg⟩ := mem_Att.1 hatt
  obtain ⟨j, hj⟩ := a_mem_of_kE_attS hg
  rcases Gin_vertex hin hj with ⟨e', he', j', h⟩ | ⟨x, hx, h⟩
  · exact J.u_ne_a (hv.lt_β e' he') j' j h.symm
  · exact J.κ_ne_a (lt_supp hv hx) e j h.symm

lemma hasKDecomp_Att : HasKDecomp (t + 1) J.Att := by
  refine ⟨J.G.image J.attS, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨e, he, rfl⟩ := mem_image.1 hs
    exact card_attS (emin_lt hv he)
  · intro s hs s' hs' hne
    obtain ⟨e, -, rfl⟩ := mem_image.1 hs
    obtain ⟨e', he', rfl⟩ := mem_image.1 hs'
    rw [Finset.disjoint_left]
    intro g hg hg'
    obtain ⟨j, hj⟩ := a_mem_of_kE_attS hg
    rcases mem_attS.1 (vert_mem_kE hg' hj) with h | ⟨j', -, h⟩
    · have := emin_lt hv he'
      rw [← h] at this
      exact absurd this (not_lt.2 (J.β_le_cd _ _))
    · exact hne (by rw [(J.a_inj h).1])
  · unfold Att
    rw [image_biUnion]

lemma Att_cross {x y : ℕ} (h : s(x, y) ∈ J.Att) : J.cls0 x ≠ J.cls0 y := by
  obtain ⟨e, he, hg⟩ := mem_Att.1 h
  obtain ⟨p, hp, q, hq, hpq, hpqe⟩ := mem_kE.1 hg
  refine cls_ne_of_eq (g := J.cls0) hpqe.symm ?_
  have hx := emin_lt hv he
  rcases mem_attS.1 hp with rfl | ⟨j, hj, rfl⟩ <;> rcases mem_attS.1 hq with rfl | ⟨j', hj', rfl⟩
  · exact absurd rfl hpq
  · rw [J.cls0_of_lt hx, J.cls0_a]; exact hj'.symm
  · rw [J.cls0_of_lt hx, J.cls0_a]; exact hj
  · rw [J.cls0_a, J.cls0_a]
    exact fun hjj => hpq (by rw [hjj])

/-- The larger end of an edge of `Gin` is an expansion vertex. -/
lemma Gin_larger {w v : ℕ} (hlt : w < v) (h : s(w, v) ∈ J.Gin) : ∃ e ∈ J.G, ∃ j, v = J.u e j := by
  rcases Gin_vertex h (Sym2.mem_mk_right w v) with h' | ⟨x, hx, rfl⟩
  · exact h'
  · rw [Sym2.eq_swap, mem_Gin_κ (lt_supp hv hx)] at h
    obtain ⟨y, -, rfl⟩ := h
    exact absurd hlt (not_lt.2 (κ_lt_u (lt_supp hv hx) _ _).le)

/-- The larger end of an edge of `Att` is an attached vertex. -/
lemma Att_larger {w v : ℕ} (hlt : w < v) (h : s(w, v) ∈ J.Att) :
    ∃ e ∈ J.G, ∃ j, j ≠ J.c (emin e) ∧ v = J.a e j := by
  obtain ⟨e, he, hg⟩ := mem_Att.1 h
  rcases mem_attS.1 (vert_mem_kE hg (Sym2.mem_mk_right w v)) with hv' | ⟨j, hj, hv'⟩
  · rcases mem_attS.1 (vert_mem_kE hg (Sym2.mem_mk_left w v)) with hw' | ⟨j', -, hw'⟩
    · omega
    · rw [← hw', hv'] at hlt
      exact absurd hlt (not_lt.2 ((emin_lt hv he).le.trans (J.β_le_cd _ _)))
  · exact ⟨e, he, j, hj, hv'.symm⟩

lemma natDegen_Gin : NatDegen t J.Gin := by
  intro v
  by_cases h : ∃ e ∈ J.G, ∃ j, v = J.u e j
  · obtain ⟨e, he, j, rfl⟩ := h
    have hsub : backNbrs J.Gin (J.u e j) ⊆ (univ.erase j).image (J.nbU e j) := by
      intro w hw
      obtain ⟨-, hw⟩ := mem_backNbrs.1 hw
      rw [Sym2.eq_swap, mem_Gin_u hv he, mem_expE_u hv he] at hw
      obtain ⟨j', hj', rfl⟩ := hw
      exact mem_image.2 ⟨j', mem_erase.2 ⟨hj', mem_univ _⟩, rfl⟩
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel]
  · have hempty : backNbrs J.Gin v = ∅ := eq_empty_of_forall_notMem fun w hw =>
      h (Gin_larger hv (mem_backNbrs.1 hw).1 (mem_backNbrs.1 hw).2)
    rw [hempty, card_empty]
    exact Nat.zero_le _

lemma natDegen_Att : NatDegen t J.Att := by
  intro v
  by_cases h : ∃ e ∈ J.G, ∃ j, j ≠ J.c (emin e) ∧ v = J.a e j
  · obtain ⟨e, he, j, hj, rfl⟩ := h
    have hsub : backNbrs J.Att (J.a e j) ⊆ (J.attS e).erase (J.a e j) := by
      intro w hw
      obtain ⟨hlt, hw⟩ := mem_backNbrs.1 hw
      obtain ⟨e', he', hg⟩ := mem_Att.1 hw
      have hee : e' = e := by
        rcases mem_attS.1 (vert_mem_kE hg (Sym2.mem_mk_right _ _)) with h | ⟨j', -, h⟩
        · have := emin_lt hv he'
          rw [← h] at this
          exact absurd this (not_lt.2 (J.β_le_cd _ _))
        · exact (J.a_inj h).1
      subst hee
      exact mem_erase.2 ⟨hlt.ne, vert_mem_kE hg (Sym2.mem_mk_left _ _)⟩
    refine (card_le_card hsub).trans ?_
    rw [card_erase_of_mem (mem_attS.2 (Or.inr ⟨j, hj, rfl⟩)), card_attS (emin_lt hv he),
      Nat.add_sub_cancel]
  · have hempty : backNbrs J.Att v = ∅ := eq_empty_of_forall_notMem fun w hw =>
      h (Att_larger hv (mem_backNbrs.1 hw).1 (mem_backNbrs.1 hw).2)
    rw [hempty, card_empty]
    exact Nat.zero_le _

end evalid

lemma below_Mh (hM : J.KMValid M idx) : Below J.β M.Mh := fun g hg v hvg => by
  rcases KMData.Mh_vertex hg hvg with ⟨i, rfl⟩ | ⟨p, k, hk, j, rfl⟩
  · exact hM.mv_lt i
  · exact hM.wv_lt p k hk j

section frame

variable (ht : 2 ≤ t) (hv : J.KValid) (hM : J.KMValid M idx)
include ht hv hM

lemma below_T₁ : Below J.I₁.top J.T₁ := fun _ hf _ hvf =>
  KInput.T_lt_top (I₁_valid ht hv) hf hvf

lemma touches_T₁ : Touches J.bnd J.T₁ := KInput.touches_T (I₁_valid ht hv)

lemma below_T₂ : Below (J.I₂ M idx).top (J.T₂ M idx) := fun _ hf _ hvf =>
  KInput.T_lt_top (I₂_valid ht hv hM) hf hvf

lemma touches_T₂ : Touches J.I₁.top (J.T₂ M idx) := KInput.touches_T (I₂_valid ht hv hM)

/-- **Lemma 6.4 for `K_r`**: `T_G` is a `(G, M_h)`-transformer. -/
theorem lemma64 (hGM : Disjoint J.G M.Mh) : IsKTransformer (t + 1) (J.TG M idx) J.G M.Mh := by
  have hv' := hv.toEValid
  have h1 := KInput.isKTransformer (I₁_valid ht hv)
  rw [I₁_H' hv'] at h1
  have h2 := KInput.isKTransformer (I₂_valid ht hv hM)
  rw [I₂_H' hv' hM] at h2
  have hGatt : Below J.bnd (J.G ∪ J.Att) := ((below_G hv').mono β_le_bnd).union (below_Att hv')
  exact IsKTransformer.compose64 (H := J.G) (Att := J.Att) (Gin := J.Gin) (M := M.Mh)
    (T₁ := J.T₁) (T₂ := J.T₂ M idx) h1 h2 (hasKDecomp_Att hv')
    (disjoint_of_below (below_G hv') touches_Att)
    (disjoint_of_below (below_T₁ ht hv hM) (touches_T₂ ht hv hM))
    (disjoint_of_below ((below_Mh hM).mono β_le_bnd) (touches_T₁ ht hv hM)).symm
    (disjoint_of_below (hGatt.mono bnd_le_top) (touches_T₂ ht hv hM)).symm
    (disjoint_union_right.2 ⟨(disjoint_of_below (below_G hv') touches_Gin).symm,
      disjoint_Gin_Att hv'⟩)
    (disjoint_of_below (below_Mh hM) touches_Gin).symm
    (disjoint_union_left.2 ⟨hGM, (disjoint_of_below (below_Mh hM) touches_Att).symm⟩)

lemma touches_TG : Touches J.β (J.TG M idx) :=
  (((touches_T₁ ht hv hM).anti β_le_bnd).union'
    ((touches_T₂ ht hv hM).anti (β_le_bnd.trans bnd_le_top))).union' touches_Gin |>.union'
    touches_Att

lemma below_TG : Below (J.I₂ M idx).top (J.TG M idx) := by
  have h12 : J.I₁.top ≤ (J.I₂ M idx).top := (J.I₂ M idx).b_le_zbase.trans KInput.zbase_le_top
  have hb : J.bnd ≤ (J.I₂ M idx).top := bnd_le_top.trans h12
  exact ((((below_T₁ ht hv hM).mono h12).union (below_T₂ ht hv hM)).union
    ((below_Gin hv.toEValid).mono hb)).union ((below_Att hv.toEValid).mono hb)

lemma cls₂_eq {v : ℕ} (h : v < J.bnd) : (J.I₂ M idx).cls v = J.cls0 v := by
  rw [(J.I₂ M idx).cls_of_lt (h.trans_le bnd_le_top)]
  exact I₁_cls h

/-- `T_G` is `r`-partite for the class function of `I₂`. -/
theorem cross_TG {x y : ℕ} (h : s(x, y) ∈ J.TG M idx) : (J.I₂ M idx).cls x ≠ (J.I₂ M idx).cls y := by
  have hv' := hv.toEValid
  unfold TG at h
  rcases mem_union.1 h with h | h
  · rcases mem_union.1 h with h | h
    · rcases mem_union.1 h with h | h
      · have hx := below_T₁ ht hv hM _ h x (Sym2.mem_mk_left x y)
        have hy := below_T₁ ht hv hM _ h y (Sym2.mem_mk_right x y)
        rw [(J.I₂ M idx).cls_of_lt hx, (J.I₂ M idx).cls_of_lt hy]
        exact KInput.cross_T (I₁_valid ht hv) h
      · exact KInput.cross_T (I₂_valid ht hv hM) h
    · rw [cls₂_eq ht hv hM (below_Gin hv' _ h x (Sym2.mem_mk_left x y)),
        cls₂_eq ht hv hM (below_Gin hv' _ h y (Sym2.mem_mk_right x y))]
      exact Gin_cross hv' h
  · rw [cls₂_eq ht hv hM (below_Att hv' _ h x (Sym2.mem_mk_left x y)),
      cls₂_eq ht hv hM (below_Att hv' _ h y (Sym2.mem_mk_right x y))]
    exact Att_cross hv' h

/-- `T_G` has back-degeneracy at most `2 (r - 1)`. -/
theorem natDegen_TG : NatDegen (2 * t) (J.TG M idx) := by
  have hv' := hv.toEValid
  have hmono : ∀ {E : Finset (Sym2 ℕ)}, NatDegen t E → NatDegen (2 * t) E :=
    fun h v => (h v).trans (by omega)
  have o1 := owns_of_range (touches_T₁ ht hv hM) (below_T₁ ht hv hM)
  have o2 := owns_of_touches (touches_T₂ ht hv hM)
  have o3 : Owns (fun v => ∃ e ∈ J.G, ∃ j, v = J.u e j) J.Gin := fun _ _ hlt h =>
    Gin_larger hv' hlt h
  have o4 : Owns (fun v => ∃ e ∈ J.G, ∃ j, j ≠ J.c (emin e) ∧ v = J.a e j) J.Att :=
    fun _ _ hlt h => Att_larger hv' hlt h
  have d12 := natDegen_union (KInput.natDegen_T (I₁_valid ht hv))
    (KInput.natDegen_T (I₂_valid ht hv hM)) o1 o2 (fun v h1 h2 => by
      have := h1.2
      have : J.I₁.top ≤ v := h2
      omega)
  have d123 := natDegen_union d12 (hmono (natDegen_Gin hv')) (o1.union o2) o3 (fun v h1 h2 => by
    obtain ⟨e, he, j, rfl⟩ := h2
    have hu := u_lt_bnd hv' he j
    rcases h1 with h1 | h1
    · exact absurd h1.1 (not_le.2 hu)
    · exact absurd (h1 : J.I₁.top ≤ _) (not_le.2 (hu.trans_le bnd_le_top)))
  exact natDegen_union d123 (hmono (natDegen_Att hv')) ((o1.union o2).union o3) o4
    (fun v h1 h2 => by
      obtain ⟨e, he, j, -, rfl⟩ := h2
      have ha := a_lt_bnd hv' he j
      rcases h1 with (h1 | h1) | ⟨e', he', j', h1⟩
      · exact absurd h1.1 (not_le.2 ha)
      · exact absurd (h1 : J.I₁.top ≤ _) (not_le.2 (ha.trans_le bnd_le_top))
      · exact J.u_ne_a (hv'.lt_β e' he') j' j h1.symm)

end frame

end KEInput

end BKLOTGen
