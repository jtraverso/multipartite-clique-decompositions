/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.AbsorberKrCount

/-!
# Lemma 6.5 for `K_r`: absorbers, built abstractly on `ℕ`

Let `G` be a `K_r`-divisible `r`-partite edge set below `β` (`r = t + 1`), and `h = hA` the common
number of edges of each type. Above `β` we place (classes extended by residues mod `r`, `cc`):

* the canonical graph `M_h` (`MA`): hubs `slt β j`, expansion vertices
  `slt (β + 1 + r² k + pcode p) j`, all below `JH.β = r (β + 1 + r² h)`;
* the `(G, M_h)`-transformer `T_G` of Lemma 6.4 for `G` (input `JH`), below `topA`;
* `h` vertex-disjoint copies of `K_r` (`KA`, vertices `kv k j = slt (topA + k) j`) and the
  `(h K_r, M_h)`-transformer of Lemma 6.4 for them (input `JK`, edges enumerated by clique,
  `idxK`).

By `IsKTransformer.absorber65`, `A = T_G ∪ T_K ∪ M_h ∪ h K_r` is a `K_r`-absorber for `G`
(`lemma65`, `exists_absorber`).
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen

/-- The vertex of slot `s` in the class `j`. -/
def slt (t s : ℕ) (j : Fin (t + 1)) : ℕ := (t + 1) * s + j

lemma slt_inj {t s s' : ℕ} {j j' : Fin (t + 1)} (h : slt t s j = slt t s' j') : s = s' ∧ j = j' := by
  obtain ⟨h1, h2⟩ := mul_add_inj j.2 j'.2 h
  exact ⟨h1, Fin.ext h2⟩

lemma le_slt (t s : ℕ) (j : Fin (t + 1)) : (t + 1) * s ≤ slt t s j := by
  unfold slt; omega

lemma slt_lt {t s s' : ℕ} (h : s < s') (j : Fin (t + 1)) : slt t s j < (t + 1) * s' := by
  have h1 : (t + 1) * (s + 1) ≤ (t + 1) * s' := Nat.mul_le_mul_left _ h
  have h2 : (t + 1) * (s + 1) = (t + 1) * s + (t + 1) := by ring
  have h3 := j.2
  unfold slt
  omega

lemma le_mul_succ (t s : ℕ) : s ≤ (t + 1) * s := Nat.le_mul_of_pos_left s (Nat.succ_pos t)

/-- The code of a type. -/
def pcode {t : ℕ} (p : Fin (t + 1) × Fin (t + 1)) : ℕ := (t + 1) * p.1 + p.2

lemma pcode_lt {t : ℕ} (p : Fin (t + 1) × Fin (t + 1)) : pcode p < (t + 1) ^ 2 := by
  have h1 : (t + 1) * (p.1 : ℕ) ≤ (t + 1) * t := Nat.mul_le_mul_left _ (by have := p.1.2; omega)
  have h2 : (t + 1) ^ 2 = (t + 1) * t + (t + 1) := by ring
  have h3 := p.2.2
  unfold pcode
  omega

lemma pcode_inj {t : ℕ} {p p' : Fin (t + 1) × Fin (t + 1)} (h : pcode p = pcode p') : p = p' := by
  obtain ⟨h1, h2⟩ := mul_add_inj p.2.2 p'.2.2 h
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

namespace KEInput

variable {t : ℕ} (J : KEInput t)

/-- The classes, extended above `β` by residues mod `r`. -/
def cc (v : ℕ) : Fin (t + 1) :=
  if v < J.β then J.c v else ⟨v % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩

/-- `G` with the extended classes. -/
def JH0 : KEInput t := ⟨J.G, J.cc, J.β⟩

/-- The common number of edges of each type. -/
def hA : ℕ := J.JH0.hcnt

/-- The canonical graph `M_h` of the absorber. -/
def MA : KMData t :=
  ⟨fun j => slt t J.β j, fun p k j => slt t (J.β + 1 + ((t + 1) ^ 2 * k + pcode p)) j, J.hA⟩

/-- `G` with the extended classes, with base above `M_h`. -/
def JH : KEInput t := ⟨J.G, J.cc, (t + 1) * (J.β + 1 + (t + 1) ^ 2 * J.hA)⟩

/-- A bound for the vertices of the `(G, M_h)`-transformer (independent of the enumeration). -/
def topA : ℕ := (J.JH.I₂ J.MA fun _ => 0).top

/-- The vertices of the copies of `K_r`. -/
def kv (k : ℕ) (j : Fin (t + 1)) : ℕ := slt t (J.topA + k) j

/-- The `k`-th copy of `K_r`. -/
def kcl (k : ℕ) : Finset ℕ := univ.image (J.kv k)

/-- The `h` vertex-disjoint copies `h K_r`. -/
def KA : Finset (Sym2 ℕ) := (range J.hA).biUnion fun k => kE (J.kcl k)

/-- `h K_r` with the extended classes. -/
def JK : KEInput t := ⟨J.KA, J.cc, (t + 1) * (J.topA + J.hA)⟩

/-- The enumeration of the edges of `h K_r` by clique. -/
def idxK (e : Sym2 ℕ) : ℕ := emin e / (t + 1) - J.topA

/-- **The absorber of Lemma 6.5.** -/
noncomputable def absorber (idx : Sym2 ℕ → ℕ) : Finset (Sym2 ℕ) :=
  J.JH.TG J.MA idx ∪ J.JK.TG J.MA J.idxK ∪ J.MA.Mh ∪ J.KA

variable {J}

lemma topA_eq (idx : Sym2 ℕ → ℕ) : (J.JH.I₂ J.MA idx).top = J.topA := rfl

lemma cc_lt {v : ℕ} (h : v < J.β) : J.cc v = J.c v := by
  unfold cc; rw [if_pos h]

lemma cc_slt {s : ℕ} (hs : J.β ≤ (t + 1) * s) (j : Fin (t + 1)) : J.cc (slt t s j) = j := by
  unfold cc
  rw [if_neg (not_lt.2 (hs.trans (le_slt t s j)))]
  apply Fin.ext
  show ((t + 1) * s + j) % (t + 1) = j
  exact mul_add_mod_eq j.2

lemma JH_β_ge : J.β ≤ J.JH.β := by
  have := le_mul_succ t (J.β + 1 + (t + 1) ^ 2 * J.hA)
  show J.β ≤ (t + 1) * (J.β + 1 + (t + 1) ^ 2 * J.hA)
  omega

lemma JHβ_le_topA : J.JH.β ≤ J.topA :=
  β_le_bnd.trans (bnd_le_top.trans ((J.JH.I₂ J.MA fun _ => 0).b_le_zbase.trans
    KInput.zbase_le_top))

lemma β_le_topA : J.β ≤ J.topA := JH_β_ge.trans JHβ_le_topA

lemma topA_le_JKβ : J.topA ≤ J.JK.β := by
  have := le_mul_succ t (J.topA + J.hA)
  show J.topA ≤ (t + 1) * (J.topA + J.hA)
  omega

lemma cc_kv (k : ℕ) (j : Fin (t + 1)) : J.cc (J.kv k j) = j :=
  cc_slt (β_le_topA.trans ((Nat.le_add_right _ _).trans (le_mul_succ t _))) j

lemma kv_inj {k k' : ℕ} {i i' : Fin (t + 1)} (h : J.kv k i = J.kv k' i') : k = k' ∧ i = i' := by
  obtain ⟨h1, h2⟩ := slt_inj h
  exact ⟨by omega, h2⟩

lemma topA_le_kv (k : ℕ) (j : Fin (t + 1)) : J.topA ≤ J.kv k j :=
  (Nat.le_add_right _ k).trans ((le_mul_succ t _).trans (le_slt t _ j))

lemma kv_lt {k : ℕ} (hk : k < J.hA) (j : Fin (t + 1)) : J.kv k j < J.JK.β :=
  slt_lt (by omega) j

lemma mem_kcl {k v : ℕ} : v ∈ J.kcl k ↔ ∃ i, v = J.kv k i := by
  unfold kcl
  rw [mem_image]
  simp only [mem_univ, true_and]
  exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩

lemma card_kcl (k : ℕ) : #(J.kcl k) = t + 1 := by
  unfold kcl
  rw [card_image_of_injective _ (fun i i' h => (kv_inj h).2), card_univ, Fintype.card_fin]

lemma mem_KA {e : Sym2 ℕ} :
    e ∈ J.KA ↔ ∃ k < J.hA, ∃ i j, i ≠ j ∧ e = s(J.kv k i, J.kv k j) := by
  unfold KA
  rw [mem_biUnion]
  constructor
  · rintro ⟨k, hk, he⟩
    obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_kE.1 he
    obtain ⟨i, rfl⟩ := mem_kcl.1 hp
    obtain ⟨j, rfl⟩ := mem_kcl.1 hq
    exact ⟨k, mem_range.1 hk, i, j, fun h => hpq (by rw [h]), rfl⟩
  · rintro ⟨k, hk, i, j, hij, rfl⟩
    exact ⟨k, mem_range.2 hk, mem_kE_of (mem_kcl.2 ⟨i, rfl⟩) (mem_kcl.2 ⟨j, rfl⟩)
      (fun h => hij (kv_inj h).2)⟩

lemma touches_KA : Touches J.topA J.KA := fun e he => by
  obtain ⟨k, -, i, j, -, rfl⟩ := mem_KA.1 he
  exact ⟨_, Sym2.mem_mk_left _ _, topA_le_kv k i⟩

lemma below_KA : Below J.JK.β J.KA := fun e he v hv => by
  obtain ⟨k, hk, i, j, -, rfl⟩ := mem_KA.1 he
  rcases Sym2.mem_iff.1 hv with rfl | rfl
  · exact kv_lt hk i
  · exact kv_lt hk j

lemma hasKDecomp_KA : HasKDecomp (t + 1) J.KA := by
  refine ⟨(range J.hA).image J.kcl, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨k, -, rfl⟩ := mem_image.1 hs
    exact card_kcl k
  · intro s hs s' hs' hne
    obtain ⟨k, -, rfl⟩ := mem_image.1 hs
    obtain ⟨k', -, rfl⟩ := mem_image.1 hs'
    rw [Finset.disjoint_left]
    intro g hg hg'
    obtain ⟨p, hp, q, -, -, rfl⟩ := mem_kE.1 hg
    obtain ⟨i, rfl⟩ := mem_kcl.1 hp
    obtain ⟨i', hi'⟩ := mem_kcl.1 (vert_mem_kE hg' (Sym2.mem_mk_left _ _))
    exact hne (by rw [(kv_inj hi').1])
  · unfold KA
    rw [image_biUnion]

lemma idxK_kv (k : ℕ) (i j : Fin (t + 1)) : J.idxK s(J.kv k i, J.kv k j) = k := by
  have key : ∀ l, J.kv k l / (t + 1) = J.topA + k := fun l => mul_add_div_eq l.2
  unfold idxK
  rw [emin_mk]
  rcases min_choice (J.kv k i) (J.kv k j) with h | h <;> rw [h, key] <;> omega

lemma typK (k : ℕ) (i j : Fin (t + 1)) : J.JK.typ s(J.kv k i, J.kv k j) = (min i j, max i j) := by
  rw [typ_mk]
  show (min (J.cc (J.kv k i)) (J.cc (J.kv k j)), max (J.cc (J.kv k i)) (J.cc (J.kv k j))) = _
  rw [cc_kv, cc_kv]

/-- The neighbours of a vertex of `h K_r`. -/
lemma mem_KA_kv {k : ℕ} (hk : k < J.hA) {i : Fin (t + 1)} {y : ℕ} :
    s(J.kv k i, y) ∈ J.KA ↔ ∃ j, j ≠ i ∧ y = J.kv k j := by
  rw [mem_KA]
  constructor
  · rintro ⟨k', -, i', j', hij, h⟩
    rcases Sym2.eq_iff.1 h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    · obtain ⟨rfl, rfl⟩ := kv_inj h1
      exact ⟨j', hij.symm, rfl⟩
    · obtain ⟨rfl, rfl⟩ := kv_inj h1
      exact ⟨i', hij, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨k, hk, i, j, hj.symm, rfl⟩

lemma JK_cross {x y : ℕ} (h : s(x, y) ∈ J.KA) : J.cc x ≠ J.cc y := by
  obtain ⟨k, -, i, j, hij, h⟩ := mem_KA.1 h
  refine cls_ne_of_eq (g := J.cc) h ?_
  rw [cc_kv, cc_kv]
  exact hij

/-- `h K_r` (with the extended classes) is a valid expansion input. -/
theorem JK_valid : J.JK.KValid where
  lt_β := fun e he v hv => below_KA e he v hv
  cross := fun _ _ h => JK_cross h
  div := by
    have key : ∀ x ∈ supp J.KA, ∀ j, j ≠ J.cc x →
        #(J.KA.filter fun e => x ∈ e ∧ j ∈ e.toFinset.image J.cc) = 1 := by
      intro x hx j hj
      rw [card_edges_cls hj, card_eq_one]
      obtain ⟨e, he, hxe⟩ := mem_supp.1 hx
      obtain ⟨k, hk, i₁, i₂, -, rfl⟩ := mem_KA.1 he
      have hxk : ∃ i, x = J.kv k i := by
        rcases Sym2.mem_iff.1 hxe with rfl | rfl
        · exact ⟨i₁, rfl⟩
        · exact ⟨i₂, rfl⟩
      obtain ⟨i, rfl⟩ := hxk
      rw [cc_kv] at hj
      refine ⟨J.kv k j, ?_⟩
      ext y
      rw [mem_filter, mem_singleton, mem_KA_kv hk]
      constructor
      · rintro ⟨-, ⟨j', -, rfl⟩, hcl⟩
        rw [cc_kv] at hcl
        rw [hcl]
      · rintro rfl
        exact ⟨mem_supp.2 ⟨_, (mem_KA_kv hk).2 ⟨j, hj, rfl⟩, Sym2.mem_mk_right _ _⟩,
          ⟨j, hj, rfl⟩, cc_kv k j⟩
    intro x hx j j' hj hj'
    exact (key x hx j hj).trans (key x hx j' hj').symm

section valid

variable (hv : J.KValid)
include hv

lemma G_lt {e : Sym2 ℕ} (he : e ∈ J.G) {v : ℕ} (hve : v ∈ e) : v < J.β := hv.lt_β e he v hve

/-- `G` with the extended classes is a valid expansion input. -/
theorem JH_valid : J.JH.KValid where
  lt_β := fun e he v hve => (G_lt hv he hve).trans_le JH_β_ge
  cross := fun x y h => by
    show J.cc x ≠ J.cc y
    rw [cc_lt (G_lt hv h (Sym2.mem_mk_left x y)), cc_lt (G_lt hv h (Sym2.mem_mk_right x y))]
    exact hv.cross x y h
  div := by
    intro x hx j j' hj hj'
    have hxβ : x < J.β := by
      obtain ⟨e, he, hxe⟩ := mem_supp.1 hx
      exact G_lt hv he hxe
    have key : ∀ k, J.G.filter (fun e => x ∈ e ∧ k ∈ e.toFinset.image J.cc) =
        J.G.filter (fun e => x ∈ e ∧ k ∈ e.toFinset.image J.c) := by
      intro k
      refine filter_congr fun e he => ?_
      have hE : e.toFinset.image J.cc = e.toFinset.image J.c :=
        image_congr fun w hw => cc_lt (G_lt hv he (Sym2.mem_toFinset.1 (mem_coe.1 hw)))
      rw [hE]
    show #(J.G.filter fun e => x ∈ e ∧ j ∈ e.toFinset.image J.cc) =
      #(J.G.filter fun e => x ∈ e ∧ j' ∈ e.toFinset.image J.cc)
    change j ≠ J.cc x at hj
    change j' ≠ J.cc x at hj'
    rw [cc_lt hxβ] at hj hj'
    rw [key, key]
    exact hv.div x hx j j' hj hj'

lemma JH_hcnt : J.JH.hcnt = J.hA := rfl

/-- There is an enumeration of the edges of `G` making `M_h` valid. -/
theorem exists_JH_idx (ht : 1 ≤ t) : ∃ idx, J.JH.KMValid J.MA idx := by
  obtain ⟨idx, h1, h2, h3⟩ := exists_idx (JH_valid hv) ht
  have hβ : ∀ s, J.β ≤ s → J.β ≤ (t + 1) * s := fun s hs => hs.trans (le_mul_succ t s)
  have hpk : ∀ (p : Fin (t + 1) × Fin (t + 1)) k, k < J.hA →
      (t + 1) ^ 2 * k + pcode p < (t + 1) ^ 2 * J.hA := by
    intro p k hk
    have h4 := pcode_lt p
    have h5 : (t + 1) ^ 2 * (k + 1) ≤ (t + 1) ^ 2 * J.hA := Nat.mul_le_mul_left _ hk
    have h6 : (t + 1) ^ 2 * (k + 1) = (t + 1) ^ 2 * k + (t + 1) ^ 2 := by ring
    omega
  refine ⟨idx, ⟨fun j => ?_, fun p k hk j => ?_, fun j => ?_, fun p k hk j => ?_,
    fun p p' k hk k' hk' j j' h => ?_, fun i p k hk j => ?_, h1, h2, h3⟩⟩
  · exact slt_lt (by omega) j
  · have := hpk p k hk
    exact slt_lt (by omega) j
  · exact cc_slt (hβ _ le_rfl) j
  · exact cc_slt (hβ _ (by omega)) j
  · obtain ⟨h7, h8⟩ := slt_inj h
    have h9 : (t + 1) ^ 2 * k + pcode p = (t + 1) ^ 2 * k' + pcode p' := by omega
    obtain ⟨h10, h11⟩ := mul_add_inj_of_lt (pcode_lt p) (pcode_lt p') h9
    exact ⟨pcode_inj h11, h10, h8⟩
  · intro h
    have := (slt_inj h).1
    omega

variable {idx : Sym2 ℕ → ℕ} (hM : J.JH.KMValid J.MA idx)
include hM

omit hv in
lemma below_MA : Below J.JH.β J.MA.Mh := below_Mh hM

omit hv in
lemma touches_MA : Touches J.β J.MA.Mh := fun g hg => by
  obtain ⟨p, -, k, hk, hg⟩ := (KMData.mem_Mh J.MA).1 hg
  have hlo : ∃ v ∈ g, True := by
    induction g using Sym2.ind with
    | _ x y => exact ⟨x, Sym2.mem_mk_left x y, trivial⟩
  obtain ⟨v, hv, -⟩ := hlo
  refine ⟨v, hv, ?_⟩
  rcases xblk_vertex hg hv with rfl | rfl | ⟨j, rfl⟩
  · exact (le_mul_succ t _).trans (le_slt t _ _)
  · exact (le_mul_succ t _).trans (le_slt t _ _)
  · exact le_trans (by omega) ((le_mul_succ t (J.β + 1 + ((t + 1) ^ 2 * k + pcode p))).trans
      (le_slt t _ j))

omit hv in
/-- `M_h` is valid for `h K_r` with the enumeration by clique. -/
theorem JK_mvalid : J.JK.KMValid J.MA J.idxK where
  mv_lt := fun j => (hM.mv_lt j).trans_le (JHβ_le_topA.trans topA_le_JKβ)
  wv_lt := fun p k hk j => (hM.wv_lt p k hk j).trans_le (JHβ_le_topA.trans topA_le_JKβ)
  mv_cls := hM.mv_cls
  wv_cls := hM.wv_cls
  wv_inj := hM.wv_inj
  mv_ne_wv := hM.mv_ne_wv
  idx_lt := fun e he => by
    obtain ⟨k, hk, i, j, -, rfl⟩ := mem_KA.1 he
    rw [idxK_kv]
    exact hk
  idx_inj := fun e he e' he' hte hi => by
    obtain ⟨k, -, i, j, hij, rfl⟩ := mem_KA.1 he
    obtain ⟨k', -, i', j', hij', rfl⟩ := mem_KA.1 he'
    rw [idxK_kv, idxK_kv] at hi
    subst hi
    rw [typK, typK] at hte
    rcases minmax_eq_iff hij hij' hte with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  idx_surj := fun p hp k hk => by
    have hlt : p.1 < p.2 := (mem_filter.1 hp).2
    refine ⟨s(J.kv k p.1, J.kv k p.2), mem_KA.2 ⟨k, hk, _, _, hlt.ne, rfl⟩, ?_, idxK_kv k _ _⟩
    rw [typK, min_eq_left hlt.le, max_eq_right hlt.le]

/-- **Lemma 6.5 for `K_r`**: the absorber. -/
theorem lemma65 (ht : 2 ≤ t) : IsKAbsorber (t + 1) (J.absorber idx) J.G := by
  have hJH := JH_valid hv
  have hJK : J.JK.KValid := JK_valid
  have hMK := JK_mvalid hM
  have bG : Below J.β J.G := fun e he v hve => G_lt hv he hve
  have dGM : Disjoint J.G J.MA.Mh := disjoint_of_below bG (touches_MA hM)
  have dKM : Disjoint J.KA J.MA.Mh :=
    (disjoint_of_below ((below_MA hM).mono JHβ_le_topA) touches_KA).symm
  have h' := lemma64 ht hJH hM dGM
  have h'' := lemma64 ht hJK hMK dKM
  have bTH : Below J.topA (J.JH.TG J.MA idx) := below_TG ht hJH hM
  have tTK : Touches J.topA (J.JK.TG J.MA J.idxK) := (touches_TG ht hJK hMK).anti topA_le_JKβ
  exact IsKTransformer.absorber65 h' h'' hasKDecomp_KA (disjoint_of_below bTH tTK)
    (disjoint_of_below bTH touches_KA)
    (disjoint_of_below bG (tTK.anti β_le_topA)).symm
    (disjoint_of_below bG (touches_KA.anti β_le_topA)) dGM dKM

end valid

/-- **Lemma 6.5 for `K_r`.** Every `r`-partite `K_r`-divisible edge set on `ℕ` has a
`K_r`-absorber. -/
theorem exists_absorber (ht : 2 ≤ t) (hv : J.KValid) : ∃ A, IsKAbsorber (t + 1) A J.G := by
  obtain ⟨idx, hM⟩ := exists_JH_idx hv (by omega)
  exact ⟨_, lemma65 hv hM ht⟩

end KEInput

end BKLOTGen
