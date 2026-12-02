/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.TransformerKrDegen

/-!
# `K_r`-expansions and attachments (Section 6 of Barber–Kühn–Lo–Osthus–Taylor)

Let `G` be an `r`-partite edge set on `ℕ` (`r = t + 1`, classes `c`) with vertices below `β`.
Above `β` the vertex `cd s j = β + ((t + 1) s + j)` is the vertex of *slot* `s` in the class `j`
(class `(v - β) mod (t + 1)`, `cls0`). We place

* the copy `κ x = cd x (c x)` of each vertex `x < β`;
* the expansion vertices `u e j = cd (β + pairCode e) j` of each edge `e` (all classes `j`);
* the attached vertices `a e j = cd (β + β² + pairCode e) j`.

The *expansion* `Gin` of the copy of `G` replaces each copied edge `κ x κ y` (`x < y`) by the
clique on `{u e j}` minus the edge `u e (c x) u e (c y)`, plus the edges `κ x – u e (c y)` and
`κ y – u e (c x)`. The *attachment* `Gatt = G ∪ Att` adds to `G` the clique on `{x} ∪ {a e j :
j ≠ c x}` at the smaller end `x` of each edge `e`. The map `φ₁` sending `κ x ↦ x`,
`u e (c x) ↦ x` (`x` the smaller end of `e`) and `u e j ↦ a e j` otherwise identifies `Gin` onto
`Gatt` (Fact 6.3); its values are computed by decoding the slots (`φ₁_κ`, `φ₁_u`).
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen

/-- The smaller end of an edge. -/
def emin : Sym2 ℕ → ℕ := Sym2.lift ⟨fun x y => min x y, fun x y => min_comm x y⟩

/-- The larger end of an edge. -/
def emax : Sym2 ℕ → ℕ := Sym2.lift ⟨fun x y => max x y, fun x y => max_comm x y⟩

@[simp] lemma emin_mk (x y : ℕ) : emin s(x, y) = min x y := rfl

@[simp] lemma emax_mk (x y : ℕ) : emax s(x, y) = max x y := rfl

lemma mk_emin_emax (e : Sym2 ℕ) : s(emin e, emax e) = e := by
  induction e using Sym2.ind with
  | _ x y => exact mk_min_max x y

lemma pairCode_eq (e : Sym2 ℕ) : pairCode e = Nat.pair (emin e) (emax e) := by
  induction e using Sym2.ind with
  | _ x y => rfl

lemma emin_mem (e : Sym2 ℕ) : emin e ∈ e := by
  have h := Sym2.mem_mk_left (emin e) (emax e)
  rwa [mk_emin_emax] at h

lemma emax_mem (e : Sym2 ℕ) : emax e ∈ e := by
  have h := Sym2.mem_mk_right (emin e) (emax e)
  rwa [mk_emin_emax] at h

/-- The input of an expansion: an `r`-partite edge set below `β` with classes `c`. -/
structure KEInput (t : ℕ) where
  /-- The edges. -/
  G : Finset (Sym2 ℕ)
  /-- The classes. -/
  c : ℕ → Fin (t + 1)
  /-- A bound for the vertices of `G`. -/
  β : ℕ

namespace KEInput

variable {t : ℕ} (J : KEInput t)

/-- The vertex of slot `s` in the class `j`. -/
def cd (s : ℕ) (j : Fin (t + 1)) : ℕ := J.β + ((t + 1) * s + j)

/-- The copy of a vertex. -/
def κ (x : ℕ) : ℕ := J.cd x (J.c x)

/-- The expansion vertices of an edge. -/
def u (e : Sym2 ℕ) (j : Fin (t + 1)) : ℕ := J.cd (J.β + pairCode e) j

/-- The attached vertices of an edge. -/
def a (e : Sym2 ℕ) (j : Fin (t + 1)) : ℕ := J.cd (J.β + J.β ^ 2 + pairCode e) j

/-- A bound for all the vertices placed. -/
def bnd : ℕ := J.β + (t + 1) * (J.β + 2 * J.β ^ 2)

/-- The residue class of a vertex above `β`. -/
def rcls (v : ℕ) : Fin (t + 1) := ⟨(v - J.β) % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩

/-- The classes: `c` below `β`, residues above. -/
def cls0 (v : ℕ) : Fin (t + 1) := if v < J.β then J.c v else J.rcls v

/-- The expansion of one edge. -/
def expE (e : Sym2 ℕ) : Finset (Sym2 ℕ) :=
  (kE (univ.image (J.u e))).erase s(J.u e (J.c (emin e)), J.u e (J.c (emax e))) ∪
    {s(J.κ (emin e), J.u e (J.c (emax e))), s(J.κ (emax e), J.u e (J.c (emin e)))}

/-- The expansion of the copy of `G`. -/
def Gin : Finset (Sym2 ℕ) := J.G.biUnion J.expE

/-- The clique attached at the smaller end of `e`. -/
def attS (e : Sym2 ℕ) : Finset ℕ := insert (emin e) ((univ.erase (J.c (emin e))).image (J.a e))

/-- The attached cliques. -/
def Att : Finset (Sym2 ℕ) := J.G.biUnion fun e => kE (J.attS e)

/-- `G` with the attached cliques. -/
def Gatt : Finset (Sym2 ℕ) := J.G ∪ J.Att

/-- The identification of `Gin` onto `Gatt`, by decoding slots. -/
def φ₁ (v : ℕ) : ℕ :=
  if v < J.β then v
  else if (v - J.β) / (t + 1) < J.β then (v - J.β) / (t + 1)
  else if (v - J.β) / (t + 1) < J.β + J.β ^ 2 then
    (if J.rcls v = J.c (Nat.unpair ((v - J.β) / (t + 1) - J.β)).1 then
      (Nat.unpair ((v - J.β) / (t + 1) - J.β)).1
    else J.a s((Nat.unpair ((v - J.β) / (t + 1) - J.β)).1,
      (Nat.unpair ((v - J.β) / (t + 1) - J.β)).2) (J.rcls v))
  else v

/-! ### Codes -/

lemma cd_sub (s : ℕ) (j : Fin (t + 1)) : J.cd s j - J.β = (t + 1) * s + j := by
  unfold cd; omega

lemma β_le_cd (s : ℕ) (j : Fin (t + 1)) : J.β ≤ J.cd s j := by
  unfold cd; omega

lemma cd_div (s : ℕ) (j : Fin (t + 1)) : (J.cd s j - J.β) / (t + 1) = s := by
  rw [cd_sub, mul_add_div_eq j.2]

lemma cd_mod (s : ℕ) (j : Fin (t + 1)) : (J.cd s j - J.β) % (t + 1) = j := by
  rw [cd_sub, mul_add_mod_eq j.2]

lemma cd_inj {s s' : ℕ} {j j' : Fin (t + 1)} (h : J.cd s j = J.cd s' j') : s = s' ∧ j = j' := by
  unfold cd at h
  obtain ⟨h1, h2⟩ := mul_add_inj j.2 j'.2 (Nat.add_left_cancel h)
  exact ⟨h1, Fin.ext h2⟩

lemma rcls_cd (s : ℕ) (j : Fin (t + 1)) : J.rcls (J.cd s j) = j := Fin.ext (J.cd_mod s j)

lemma cls0_cd (s : ℕ) (j : Fin (t + 1)) : J.cls0 (J.cd s j) = j := by
  unfold cls0
  rw [if_neg (not_lt.2 (J.β_le_cd s j)), rcls_cd]

lemma cls0_of_lt {v : ℕ} (h : v < J.β) : J.cls0 v = J.c v := by
  unfold cls0
  rw [if_pos h]

lemma cd_lt_bnd {s : ℕ} (hs : s < J.β + 2 * J.β ^ 2) (j : Fin (t + 1)) : J.cd s j < J.bnd := by
  have h1 : (t + 1) * (s + 1) ≤ (t + 1) * (J.β + 2 * J.β ^ 2) := Nat.mul_le_mul_left _ hs
  have h2 : (t + 1) * (s + 1) = (t + 1) * s + (t + 1) := by ring
  have h3 := j.2
  unfold cd bnd
  omega

lemma pairCode_lt_sq {e : Sym2 ℕ} (he : ∀ v ∈ e, v < J.β) : pairCode e < J.β ^ 2 := by
  induction e using Sym2.ind with
  | _ x y => exact pairCode_lt (he x (Sym2.mem_mk_left x y)) (he y (Sym2.mem_mk_right x y))

lemma φ₁_lt {v : ℕ} (h : v < J.β) : J.φ₁ v = v := by
  unfold φ₁
  rw [if_pos h]

lemma φ₁_κ {x : ℕ} (hx : x < J.β) : J.φ₁ (J.κ x) = x := by
  unfold φ₁ κ
  rw [if_neg (not_lt.2 (J.β_le_cd x (J.c x))), cd_div, if_pos hx]

lemma φ₁_u {e : Sym2 ℕ} (he : ∀ v ∈ e, v < J.β) (j : Fin (t + 1)) :
    J.φ₁ (J.u e j) = if j = J.c (emin e) then emin e else J.a e j := by
  have hp := J.pairCode_lt_sq he
  unfold φ₁ u
  rw [if_neg (not_lt.2 (J.β_le_cd _ j)), cd_div, if_neg (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left, rcls_cd, pairCode_eq, Nat.unpair_pair]
  simp only [mk_emin_emax]

lemma cls0_κ (x : ℕ) : J.cls0 (J.κ x) = J.c x := J.cls0_cd x (J.c x)

lemma cls0_u (e : Sym2 ℕ) (j : Fin (t + 1)) : J.cls0 (J.u e j) = j := J.cls0_cd _ j

lemma cls0_a (e : Sym2 ℕ) (j : Fin (t + 1)) : J.cls0 (J.a e j) = j := J.cls0_cd _ j

lemma κ_inj {x y : ℕ} (h : J.κ x = J.κ y) : x = y := (J.cd_inj h).1

lemma u_inj {e e' : Sym2 ℕ} {j j' : Fin (t + 1)} (h : J.u e j = J.u e' j') : e = e' ∧ j = j' := by
  obtain ⟨h1, h2⟩ := J.cd_inj h
  exact ⟨pairCode_injective (Nat.add_left_cancel h1), h2⟩

lemma a_inj {e e' : Sym2 ℕ} {j j' : Fin (t + 1)} (h : J.a e j = J.a e' j') : e = e' ∧ j = j' := by
  obtain ⟨h1, h2⟩ := J.cd_inj h
  exact ⟨pairCode_injective (Nat.add_left_cancel h1), h2⟩

lemma κ_ne_u {x : ℕ} (hx : x < J.β) (e : Sym2 ℕ) (j : Fin (t + 1)) : J.κ x ≠ J.u e j := fun h => by
  have := (J.cd_inj h).1
  omega

lemma κ_ne_a {x : ℕ} (hx : x < J.β) (e : Sym2 ℕ) (j : Fin (t + 1)) : J.κ x ≠ J.a e j := fun h => by
  have := (J.cd_inj h).1
  omega

lemma u_ne_a {e e' : Sym2 ℕ} (he : ∀ v ∈ e, v < J.β) (j j' : Fin (t + 1)) :
    J.u e j ≠ J.a e' j' := fun h => by
  have := (J.cd_inj h).1
  have := J.pairCode_lt_sq he
  omega

end KEInput

end BKLOTGen
