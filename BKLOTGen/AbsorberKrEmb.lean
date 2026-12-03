/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.AbsorberKr

/-!
# The absorber of Lemma 6.5 for `K_r` is embeddable

For the greedy embedding (Lemma 5.2) the abstract absorber `A` of `G` must be

* `r`-partite for a class function `clsA` extending the classes of `G` (`cross_absorber`,
  `clsA_lt_β`): below `JH.β` the extended classes `cc`, on `[JH.β, topA)` the classes of the
  `(G, M_h)`-transformer, above `topA` those of the `(h K_r, M_h)`-transformer (whose vertices
  below `topA` all lie in `M_h`, `JK_TG_vertex`);
* rooted at `G`: every edge has an end `≥ β` (`touches_absorber`);
* of back-degeneracy at most `2 (r - 1)` (`natDegen_absorber`): the four pieces own disjoint
  ranges of larger ends, `M_h` and `h K_r` have back-degeneracy at most `r + 1`.
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen

namespace KInput

variable {t : ℕ} {I : KInput t}

/-- Every vertex of the concrete transformer is a vertex of `H`, an image `φ x`, or fresh. -/
lemma T_vertex (hv : I.Valid) {f : Sym2 ℕ} (hf : f ∈ I.toKT.T) {v : ℕ} (hvf : v ∈ f) :
    v ∈ supp I.H ∨ (∃ x ∈ supp I.H, v = I.φ x) ∨ I.b ≤ v := by
  rcases T_cases hf with ⟨e, he, a, ha, w, hw, -, rfl⟩ | ⟨x, hx, C, hC, a, ha, w, hw, -, rfl⟩ |
    ⟨x, hx, C, hC, a, ha, w, hw, -, rfl⟩ <;> rcases Sym2.mem_iff.1 hvf with rfl | rfl
  · rcases mem_union.1 ha with ha | ha
    · exact Or.inl (mem_supp.2 ⟨e, he, Sym2.mem_toFinset.1 ha⟩)
    · exact Or.inr (Or.inr (b_le_of_Z ha))
  · exact Or.inr (Or.inr (b_le_of_Z hw))
  · rcases mem_insert.1 ha with rfl | ha
    · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
    · exact Or.inr (Or.inr (b_le_of_F₁ hv hx hC ha))
  · exact Or.inr (Or.inr (b_le_of_F₁ hv hx hC hw))
  · rcases mem_insert.1 ha with rfl | ha
    · exact Or.inl hx
    · exact Or.inr (Or.inr (I.b_le_zbase.trans (zbase_le_of_F₂ hC ha)))
  · exact Or.inr (Or.inr (I.b_le_zbase.trans (zbase_le_of_F₂ hC hw)))

end KInput

namespace KEInput

variable {t : ℕ} (J : KEInput t) (idx : Sym2 ℕ → ℕ)

/-- The classes of the absorber. -/
def clsA (v : ℕ) : Fin (t + 1) :=
  if v < J.JH.β then J.cc v
  else if v < J.topA then (J.JH.I₂ J.MA idx).cls v else (J.JK.I₂ J.MA J.idxK).cls v

variable {J idx}

lemma clsA_lt_JHβ {v : ℕ} (h : v < J.JH.β) : J.clsA idx v = J.cc v := by
  unfold clsA; rw [if_pos h]

lemma clsA_mid {v : ℕ} (h1 : J.JH.β ≤ v) (h2 : v < J.topA) :
    J.clsA idx v = (J.JH.I₂ J.MA idx).cls v := by
  unfold clsA; rw [if_neg (not_lt.2 h1), if_pos h2]

lemma clsA_top {v : ℕ} (h : J.topA ≤ v) : J.clsA idx v = (J.JK.I₂ J.MA J.idxK).cls v := by
  unfold clsA; rw [if_neg (not_lt.2 (JHβ_le_topA.trans h)), if_neg (not_lt.2 h)]

lemma clsA_lt_β {v : ℕ} (h : v < J.β) : J.clsA idx v = J.c v := by
  rw [clsA_lt_JHβ (h.trans_le JH_β_ge), cc_lt h]

lemma KA_ge {e : Sym2 ℕ} (he : e ∈ J.KA) {v : ℕ} (hv : v ∈ e) : J.topA ≤ v := by
  obtain ⟨k, -, i, j, -, rfl⟩ := mem_KA.1 he
  rcases Sym2.mem_iff.1 hv with rfl | rfl
  · exact topA_le_kv k i
  · exact topA_le_kv k j

lemma mv_lt_wv (i : Fin (t + 1)) (p : Fin (t + 1) × Fin (t + 1)) (k : ℕ) (j : Fin (t + 1)) :
    J.MA.mv i < J.MA.wv p k j :=
  (slt_lt (show J.β < J.β + 1 + ((t + 1) ^ 2 * k + pcode p) by omega) i).trans_le (le_slt t _ j)

/-- The larger end of an edge of `h K_r`, and its back-neighbours. -/
lemma natDegen_KA : NatDegen t J.KA := by
  intro v
  by_cases h : ∃ k < J.hA, ∃ i, v = J.kv k i
  · obtain ⟨k, hk, i, rfl⟩ := h
    have hsub : backNbrs J.KA (J.kv k i) ⊆ (J.kcl k).erase (J.kv k i) := by
      intro w hw
      obtain ⟨hlt, hw⟩ := mem_backNbrs.1 hw
      rw [Sym2.eq_swap, mem_KA_kv hk] at hw
      obtain ⟨j, -, rfl⟩ := hw
      exact mem_erase.2 ⟨hlt.ne, mem_kcl.2 ⟨j, rfl⟩⟩
    refine (card_le_card hsub).trans ?_
    rw [card_erase_of_mem (mem_kcl.2 ⟨i, rfl⟩), card_kcl, Nat.add_sub_cancel]
  · have hempty : backNbrs J.KA v = ∅ := eq_empty_of_forall_notMem fun w hw => by
      obtain ⟨k, hk, i, j, -, he⟩ := mem_KA.1 (mem_backNbrs.1 hw).2
      have hv' : v ∈ s(J.kv k i, J.kv k j) := by rw [← he]; exact Sym2.mem_mk_right w v
      rcases Sym2.mem_iff.1 hv' with h' | h'
      · exact h ⟨k, hk, i, h'⟩
      · exact h ⟨k, hk, j, h'⟩
    rw [hempty, card_empty]
    exact Nat.zero_le _

section emb

variable (ht : 2 ≤ t) (hv : J.KValid) (hM : J.JH.KMValid J.MA idx)
include ht hv hM

lemma c₁_eq {v : ℕ} (h : v < J.JH.β) : (J.JH.I₂ J.MA idx).cls v = J.cc v := by
  rw [cls₂_eq ht (JH_valid hv) hM (h.trans_le β_le_bnd)]
  exact J.JH.cls0_of_lt h

lemma c₂_eq {v : ℕ} (h : v < J.JK.β) : (J.JK.I₂ J.MA J.idxK).cls v = J.cc v := by
  rw [cls₂_eq ht JK_valid (JK_mvalid hM) (h.trans_le β_le_bnd)]
  exact J.JK.cls0_of_lt h

lemma clsA_JH {v : ℕ} (h : v < J.topA) : J.clsA idx v = (J.JH.I₂ J.MA idx).cls v := by
  by_cases h1 : v < J.JH.β
  · rw [clsA_lt_JHβ h1, c₁_eq ht hv hM h1]
  · exact clsA_mid (not_lt.1 h1) h

lemma clsA_JK {v : ℕ} (h : v < J.JH.β ∨ J.topA ≤ v) :
    J.clsA idx v = (J.JK.I₂ J.MA J.idxK).cls v := by
  rcases h with h | h
  · rw [clsA_lt_JHβ h, c₂_eq ht hv hM (h.trans_le (JHβ_le_topA.trans topA_le_JKβ))]
  · exact clsA_top h

omit ht hv in
lemma Mh_cross {x y : ℕ} (h : s(x, y) ∈ J.MA.Mh) : J.cc x ≠ J.cc y := by
  obtain ⟨p, hp, k, hk, hg⟩ := (KMData.mem_Mh J.MA).1 h
  have hinj : Function.Injective (J.MA.wv p k) := fun j j' h' => (hM.wv_inj _ _ _ hk _ hk _ _ h').2.2
  have hlt : p.1 < p.2 := (mem_filter.1 hp).2
  have hw : ∀ j, J.cc (J.MA.wv p k j) = j := fun j => hM.wv_cls p k hk j
  have hm : ∀ j, J.cc (J.MA.mv j) = j := fun j => hM.mv_cls j
  rcases (mem_xblk hinj).1 hg with ⟨j, j', hjj, -, -, h'⟩ | h' | h'
  · refine cls_ne_of_eq (g := J.cc) h' ?_
    rw [hw, hw]; exact hjj
  · refine cls_ne_of_eq (g := J.cc) h' ?_
    rw [hm, hw]; exact hlt.ne
  · refine cls_ne_of_eq (g := J.cc) h' ?_
    rw [hm, hw]; exact hlt.ne'

omit ht hv in
/-- The larger end of an edge of `M_h` is an expansion vertex. -/
lemma Mh_larger {w v : ℕ} (hlt : w < v) (h : s(w, v) ∈ J.MA.Mh) :
    ∃ p, ∃ k < J.hA, ∃ j, v = J.MA.wv p k j := by
  obtain ⟨p, -, k, hk, hg⟩ := (KMData.mem_Mh J.MA).1 h
  have hinj : Function.Injective (J.MA.wv p k) := fun j j' h' => (hM.wv_inj _ _ _ hk _ hk _ _ h').2.2
  rcases (mem_xblk hinj).1 hg with ⟨j, j', -, -, -, h'⟩ | h' | h'
  · rcases Sym2.eq_iff.1 h' with ⟨-, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨p, k, hk, j', rfl⟩
    · exact ⟨p, k, hk, j, rfl⟩
  · rcases Sym2.eq_iff.1 h' with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p, k, hk, _, rfl⟩
    · exact absurd hlt (not_lt.2 (mv_lt_wv _ _ _ _).le)
  · rcases Sym2.eq_iff.1 h' with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨p, k, hk, _, rfl⟩
    · exact absurd hlt (not_lt.2 (mv_lt_wv _ _ _ _).le)

omit ht hv in
lemma natDegen_Mh : NatDegen (t + 2) J.MA.Mh := by
  intro v
  by_cases h : ∃ p, ∃ k < J.hA, ∃ j, v = J.MA.wv p k j
  · obtain ⟨p, k, hk, j, rfl⟩ := h
    have hsub : backNbrs J.MA.Mh (J.MA.wv p k j) ⊆
        insert (J.MA.mv p.1) (insert (J.MA.mv p.2) ((univ.erase j).image (J.MA.wv p k))) := by
      intro w hw
      obtain ⟨hlt, hw⟩ := mem_backNbrs.1 hw
      obtain ⟨p', -, k', hk', hg⟩ := (KMData.mem_Mh J.MA).1 hw
      have hpk : p' = p ∧ k' = k := by
        rcases xblk_vertex hg (Sym2.mem_mk_right w _) with h' | h' | ⟨j', h'⟩
        · exact absurd h'.symm (hM.mv_ne_wv _ _ _ hk _)
        · exact absurd h'.symm (hM.mv_ne_wv _ _ _ hk _)
        · obtain ⟨h1, h2, -⟩ := hM.wv_inj _ _ _ hk _ hk' _ _ h'
          exact ⟨h1.symm, h2.symm⟩
      obtain ⟨rfl, rfl⟩ := hpk
      rcases xblk_vertex hg (Sym2.mem_mk_left w _) with rfl | rfl | ⟨j', rfl⟩
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · refine mem_insert_of_mem (mem_insert_of_mem (mem_image.2 ⟨j', mem_erase.2 ⟨?_, mem_univ _⟩,
          rfl⟩))
        rintro rfl
        exact hlt.ne rfl
    have hc : #((univ.erase j).image (J.MA.wv p k)) ≤ t := card_image_le.trans (by
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel])
    have h1 := card_insert_le (J.MA.mv p.2) ((univ.erase j).image (J.MA.wv p k))
    have h2 := card_insert_le (J.MA.mv p.1)
      (insert (J.MA.mv p.2) ((univ.erase j).image (J.MA.wv p k)))
    exact (card_le_card hsub).trans (by omega)
  · have hempty : backNbrs J.MA.Mh v = ∅ := eq_empty_of_forall_notMem fun w hw =>
      h (Mh_larger hM (mem_backNbrs.1 hw).1 (mem_backNbrs.1 hw).2)
    rw [hempty, card_empty]
    exact Nat.zero_le _

/-- Every vertex of the `(h K_r, M_h)`-transformer lies in `M_h` (below `JH.β`) or above `topA`. -/
lemma JK_TG_vertex {f : Sym2 ℕ} (hf : f ∈ J.JK.TG J.MA J.idxK) {v : ℕ} (hvf : v ∈ f) :
    v < J.JH.β ∨ J.topA ≤ v := by
  have hJK : J.JK.KValid := JK_valid
  have hMK := JK_mvalid hM
  have hβ : J.topA ≤ J.JK.β := topA_le_JKβ
  have hGin : ∀ x ∈ supp J.JK.Gin, J.topA ≤ x := fun x hx => by
    obtain ⟨g, hg, hxg⟩ := mem_supp.1 hx
    exact hβ.trans (Gin_lt_bnd hJK.toEValid hg hxg).2
  have hφ₁ : ∀ x ∈ supp J.JK.Gin, J.topA ≤ J.JK.φ₁ x := fun x hx => by
    obtain ⟨g, hg, hxg⟩ := mem_supp.1 hx
    rcases Gin_vertex hg hxg with ⟨e, he, j, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [J.JK.φ₁_u (hJK.lt_β e he)]
      split_ifs
      · exact KA_ge he (emin_mem e)
      · exact hβ.trans (J.JK.β_le_cd _ _)
    · rw [J.JK.φ₁_κ (lt_supp hJK.toEValid hy)]
      obtain ⟨e, he, hye⟩ := mem_supp.1 hy
      exact KA_ge he hye
  have hφ₂ : ∀ x ∈ supp J.JK.Gin, J.JK.φ₂ J.MA J.idxK x < J.JH.β := fun x hx => by
    obtain ⟨g, hg, hxg⟩ := mem_supp.1 hx
    rcases Gin_vertex hg hxg with ⟨e, he, j, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [φ₂_u (hJK.lt_β e he)]
      exact hM.wv_lt _ _ (hMK.idx_lt e he) _
    · rw [φ₂_κ (lt_supp hJK.toEValid hy)]
      exact hM.mv_lt _
  have hbnd : J.topA ≤ J.JK.bnd := hβ.trans β_le_bnd
  unfold TG at hf
  rcases mem_union.1 hf with hf | hf
  · rcases mem_union.1 hf with hf | hf
    · rcases mem_union.1 hf with hf | hf
      · rcases KInput.T_vertex (I₁_valid ht hJK) hf hvf with h | ⟨x, hx, rfl⟩ | h
        · exact Or.inr (hGin v h)
        · exact Or.inr (hφ₁ x hx)
        · exact Or.inr (hbnd.trans h)
      · rcases KInput.T_vertex (I₂_valid ht hJK hMK) hf hvf with h | ⟨x, hx, rfl⟩ | h
        · exact Or.inr (hGin v h)
        · exact Or.inl (hφ₂ x hx)
        · exact Or.inr ((hbnd.trans bnd_le_top).trans h)
    · exact Or.inr (hGin v (mem_supp.2 ⟨f, hf, hvf⟩))
  · obtain ⟨e, he, hg⟩ := mem_Att.1 hf
    rcases mem_attS.1 (vert_mem_kE hg hvf) with rfl | ⟨j, -, rfl⟩
    · exact Or.inr (KA_ge he (emin_mem e))
    · exact Or.inr (hβ.trans (J.JK.β_le_cd _ _))

/-- **The absorber is `r`-partite** for the classes `clsA`. -/
theorem cross_absorber {x y : ℕ} (h : s(x, y) ∈ J.absorber idx) :
    J.clsA idx x ≠ J.clsA idx y := by
  have hJH := JH_valid hv
  have hMK := JK_mvalid hM
  unfold absorber at h
  rcases mem_union.1 h with h | h
  · rcases mem_union.1 h with h | h
    · rcases mem_union.1 h with h | h
      · have bT := below_TG ht hJH hM
        rw [clsA_JH ht hv hM (bT _ h x (Sym2.mem_mk_left x y)),
          clsA_JH ht hv hM (bT _ h y (Sym2.mem_mk_right x y))]
        exact cross_TG ht hJH hM h
      · rw [clsA_JK ht hv hM (JK_TG_vertex ht hv hM h (Sym2.mem_mk_left x y)),
          clsA_JK ht hv hM (JK_TG_vertex ht hv hM h (Sym2.mem_mk_right x y))]
        exact cross_TG ht JK_valid hMK h
    · rw [clsA_lt_JHβ (below_MA hM _ h x (Sym2.mem_mk_left x y)),
        clsA_lt_JHβ (below_MA hM _ h y (Sym2.mem_mk_right x y))]
      exact Mh_cross hM h
  · have hx := KA_ge h (Sym2.mem_mk_left x y)
    have hy := KA_ge h (Sym2.mem_mk_right x y)
    rw [clsA_top hx, clsA_top hy, c₂_eq ht hv hM (below_KA _ h x (Sym2.mem_mk_left x y)),
      c₂_eq ht hv hM (below_KA _ h y (Sym2.mem_mk_right x y))]
    exact JK_cross h

/-- No edge of the absorber is a loop. -/
theorem absorber_loopless {e : Sym2 ℕ} (he : e ∈ J.absorber idx) : ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ x y =>
    intro hd
    rw [Sym2.mk_isDiag_iff] at hd
    subst hd
    exact cross_absorber ht hv hM he rfl

/-- Every edge of the absorber has an end `≥ β`. -/
theorem touches_absorber : Touches J.β (J.absorber idx) := by
  have hJH := JH_valid hv
  have hMK := JK_mvalid hM
  unfold absorber
  exact (((touches_TG ht hJH hM).anti JH_β_ge).union' ((touches_TG ht JK_valid hMK).anti
    (β_le_topA.trans topA_le_JKβ))).union' (touches_MA hM) |>.union' (touches_KA.anti β_le_topA)

/-- **The absorber has back-degeneracy at most `2 (r - 1)`.** -/
theorem natDegen_absorber : NatDegen (2 * t) (J.absorber idx) := by
  have hJH := JH_valid hv
  have hMK := JK_mvalid hM
  have o1 := owns_of_range (touches_TG ht hJH hM) (below_TG ht hJH hM)
  have o2 := owns_of_touches (touches_TG ht JK_valid hMK)
  have o3 := owns_of_range (touches_MA hM) (below_MA hM)
  have o4 := owns_of_range (touches_KA (J := J)) (below_KA (J := J))
  have h1 := JHβ_le_topA (J := J)
  have h2 := topA_le_JKβ (J := J)
  have h3 := topA_eq (J := J) idx
  have d12 := natDegen_union (natDegen_TG ht hJH hM) (natDegen_TG ht JK_valid hMK) o1 o2
    (fun v a b => by
      have := a.2
      have : J.JK.β ≤ v := b
      omega)
  have d123 := natDegen_union d12 (fun v => (natDegen_Mh hM v).trans (by omega)) (o1.union o2) o3
    (fun v a b => by
      have := b.2
      rcases a with a | a
      · have := a.1
        omega
      · have : J.JK.β ≤ v := a
        omega)
  unfold absorber
  exact natDegen_union d123 (fun v => (natDegen_KA v).trans (by omega)) ((o1.union o2).union o3) o4
    (fun v a b => by
      have := b.1
      have := b.2
      rcases a with (a | a) | a
      · have := a.2
        omega
      · have : J.JK.β ≤ v := a
        omega
      · have := a.2
        omega)

end emb

end KEInput

end BKLOTGen
