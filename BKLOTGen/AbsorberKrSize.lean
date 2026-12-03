/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.AbsorberKrEmb

/-!
# The size of the absorber of Lemma 6.5 for `K_r`

All vertices of the absorber lie below the top of the `(h K_r, M_h)`-transformer, which is an
explicit monotone function `absBoundK t β h g` of the base `β`, the multiplicity `h` and the number
of edges `g` of `G` (`card_supp_absorber`). For edge sets on at most `k` vertices this gives the
uniform bound `absBoundK t k k² k²` used by the greedy embedding of many absorbers (Lemma 6.6).
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen

/-- `KEInput.bnd` as a function of `β`. -/
def bndF (t x : ℕ) : ℕ := x + (t + 1) * (x + 2 * x ^ 2)

/-- `KInput.top` as a function of `b` and `|H|`. -/
def topF (t b g : ℕ) : ℕ := (b + (t + 1) * b ^ 2) + (b + (t + 1) * (2 * t * (g + 1))) ^ 2

/-- A bound for the number of vertices of the absorber. -/
def absBoundK (t β h g : ℕ) : ℕ :=
  topF t (topF t (bndF t ((t + 1) * (topF t (topF t (bndF t
    ((t + 1) * (β + 1 + (t + 1) ^ 2 * h))) (((t + 1) ^ 2 + 2) * g)) (((t + 1) ^ 2 + 2) * g) + h)))
    (((t + 1) ^ 2 + 2) * (h * (t + 1) ^ 2))) (((t + 1) ^ 2 + 2) * (h * (t + 1) ^ 2))

lemma bndF_mono (t : ℕ) : Monotone (bndF t) := fun a b h => by unfold bndF; gcongr

lemma topF_mono {t b b' g g' : ℕ} (hb : b ≤ b') (hg : g ≤ g') : topF t b g ≤ topF t b' g' := by
  unfold topF; gcongr

lemma absBoundK_mono {t β β' h h' g g' : ℕ} (hβ : β ≤ β') (hh : h ≤ h') (hg : g ≤ g') :
    absBoundK t β h g ≤ absBoundK t β' h' g' := by
  unfold absBoundK
  have hg2 : ((t + 1) ^ 2 + 2) * (h * (t + 1) ^ 2) ≤ ((t + 1) ^ 2 + 2) * (h' * (t + 1) ^ 2) := by
    gcongr
  have hg1 : ((t + 1) ^ 2 + 2) * g ≤ ((t + 1) ^ 2 + 2) * g' := by gcongr
  refine topF_mono (topF_mono (bndF_mono t ?_) hg2) hg2
  have hA : (t + 1) * (β + 1 + (t + 1) ^ 2 * h) ≤ (t + 1) * (β' + 1 + (t + 1) ^ 2 * h') := by
    gcongr
  have := topF_mono (t := t) (topF_mono (t := t) (bndF_mono t hA) hg1) hg1
  gcongr

lemma KInput.top_eq {t : ℕ} (I : KInput t) : I.top = topF t I.b #I.H := rfl

lemma card_kE_le (s : Finset ℕ) : #(kE s) ≤ #s ^ 2 := by
  unfold kE
  refine card_image_le.trans ?_
  rw [offDiag_card, sq]
  exact Nat.sub_le _ _

lemma card_xblk_le {t : ℕ} (x y : ℕ) (U : Fin (t + 1) → ℕ) (a b : Fin (t + 1)) :
    #(xblk x y U a b) ≤ (t + 1) ^ 2 + 2 := by
  unfold xblk
  have h1 : #(univ.image U) ≤ t + 1 := card_image_le.trans (by rw [card_univ, Fintype.card_fin])
  have h2 := (card_kE_le (univ.image U)).trans (Nat.pow_le_pow_left h1 2)
  have h3 := card_erase_le (s := kE (univ.image U)) (a := s(U a, U b))
  have h4 : #({s(x, U b), s(y, U a)} : Finset (Sym2 ℕ)) ≤ 2 :=
    (card_insert_le _ _).trans (by rw [card_singleton])
  have h5 := card_union_le ((kE (univ.image U)).erase s(U a, U b)) {s(x, U b), s(y, U a)}
  omega

namespace KEInput

variable {t : ℕ} {J : KEInput t}

lemma card_Gin_le (J : KEInput t) : #J.Gin ≤ ((t + 1) ^ 2 + 2) * #J.G := by
  unfold Gin
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ ((t + 1) ^ 2 + 2) fun e _ => ?_).trans
    (by rw [smul_eq_mul, mul_comm]))
  rw [expE_eq]
  exact card_xblk_le _ _ _ _ _

lemma card_KA_le (J : KEInput t) : #J.KA ≤ J.hA * (t + 1) ^ 2 := by
  unfold KA
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ ((t + 1) ^ 2) fun k _ => ?_).trans
    (by rw [card_range, smul_eq_mul]))
  have := card_kE_le (J.kcl k)
  rwa [card_kcl] at this

lemma hA_le (J : KEInput t) : J.hA ≤ #J.G := card_filter_le _ _

lemma topA_le : J.topA ≤ topF t (topF t (bndF t ((t + 1) * (J.β + 1 + (t + 1) ^ 2 * J.hA)))
    (((t + 1) ^ 2 + 2) * #J.G)) (((t + 1) ^ 2 + 2) * #J.G) := by
  have hg := card_Gin_le J.JH
  show topF t (topF t (bndF t J.JH.β) #J.JH.Gin) #J.JH.Gin ≤ _
  exact topF_mono (topF_mono le_rfl hg) hg

lemma topK_le (idx : Sym2 ℕ → ℕ) :
    (J.JK.I₂ J.MA J.idxK).top ≤ absBoundK t J.β J.hA #J.G := by
  have hg : #J.JK.Gin ≤ ((t + 1) ^ 2 + 2) * (J.hA * (t + 1) ^ 2) :=
    (card_Gin_le J.JK).trans (Nat.mul_le_mul_left _ (card_KA_le J))
  show topF t (topF t (bndF t J.JK.β) #J.JK.Gin) #J.JK.Gin ≤ _
  unfold absBoundK
  refine topF_mono (topF_mono (bndF_mono t ?_) hg) hg
  show (t + 1) * (J.topA + J.hA) ≤ _
  have := topA_le (J := J)
  gcongr

variable {idx : Sym2 ℕ → ℕ}

lemma JKβ_le_topK : J.JK.β ≤ (J.JK.I₂ J.MA J.idxK).top :=
  β_le_bnd.trans (bnd_le_top.trans ((J.JK.I₂ J.MA J.idxK).b_le_zbase.trans KInput.zbase_le_top))

/-- **All vertices of the absorber lie below `absBoundK t β h |G|`.** -/
theorem card_supp_absorber (ht : 2 ≤ t) (hv : J.KValid) (hM : J.JH.KMValid J.MA idx) :
    #(supp (J.absorber idx)) ≤ absBoundK t J.β J.hA #J.G := by
  have hJH := JH_valid hv
  have hMK := JK_mvalid hM
  have hK := JKβ_le_topK (J := J)
  have h1 : J.topA ≤ (J.JK.I₂ J.MA J.idxK).top := topA_le_JKβ.trans hK
  have hb : Below (J.JK.I₂ J.MA J.idxK).top (J.absorber idx) := by
    unfold absorber
    exact (((below_TG ht hJH hM).mono h1).union (below_TG ht JK_valid hMK)).union
      ((below_MA hM).mono (JHβ_le_topA.trans h1)) |>.union (below_KA.mono hK)
  have hsub : supp (J.absorber idx) ⊆ range (J.JK.I₂ J.MA J.idxK).top := by
    intro v hv'
    obtain ⟨e, he, hve⟩ := mem_supp.1 hv'
    exact mem_range.2 (hb e he v hve)
  exact (card_le_card hsub).trans ((card_range _).le.trans (topK_le idx))

end KEInput

end BKLOTGen
