/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.UnitsKr
public import BKLOT.DegHost

/-!
# The degree transfer gadget for `K_r` (Section 10.2 of BKLOT)

`D₀ = K_r(3)` has parts `W¹, W², W³` (here `0, 1, 2`), the first two labelled by the part `U¹` of a
`2`-partition and the third by `U²` (`BKLOT.Theta.Pab`). In `D_{x,y}` the vertex `w¹_{j₁}` is the
root `x` and `w²_{j₁}` the root `y`. For `j₂ ≠ j₁`, `D^{j₂}_{x→y}` (`dE j₁ j₂`) consists of the
cliques on `W¹ - w¹_{j₁}` and on `W³ - w³_{j₁}`, the edges `x w¹_{j₂}`, `x w³_j` and `y w¹_j`
(`j ≠ j₁, j₂`), and `y w³_{j₂}`: identifying `x` and `y` gives two copies of `K_r` sharing a vertex.
It is `K_r`-divisible (`dMGK_divisible`, by a case analysis valid for every `r`); in it `x` has one
neighbour in each cell of `U²` except the class `j₂`, `y` has one, of class `j₂`, and the other
vertices labelled `U¹` have none.

`θ(D)` is `Th` of the blocks of `K_r(3)`; `tauK j₁` moves the roots to `0` and `1`, and the
greedy embedding of many gadgets places edge-disjoint copies with prescribed roots
(`exists_D_copiesK`, Lemma 5.2).
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen.Bal

namespace ThK

variable {s : ℕ}

/-! ### The patterns on `K_r(3)` -/

/-- The edges of `D^{j₂}_{x→y}` (`x = (0, j₁)`, `y = (1, j₁)`). -/
def dE (j₁ j₂ : Fin (s + 2)) (v u : KV 3 s) : Prop :=
  (v.1 = 0 ∧ u.1 = 0 ∧ v.2 ≠ j₁ ∧ u.2 ≠ j₁) ∨
  (v.1 = 2 ∧ u.1 = 2 ∧ v.2 ≠ j₁ ∧ u.2 ≠ j₁) ∨
  (v = (0, j₁) ∧ (u = (0, j₂) ∨ (u.1 = 2 ∧ u.2 ≠ j₂))) ∨
  (u = (0, j₁) ∧ (v = (0, j₂) ∨ (v.1 = 2 ∧ v.2 ≠ j₂))) ∨
  (v = (1, j₁) ∧ ((u.1 = 0 ∧ u.2 ≠ j₂) ∨ u = (2, j₂))) ∨
  (u = (1, j₁) ∧ ((v.1 = 0 ∧ v.2 ≠ j₂) ∨ v = (2, j₂)))

instance (j₁ j₂ : Fin (s + 2)) (v u : KV 3 s) : Decidable (dE j₁ j₂ v u) := by
  unfold dE; infer_instance

theorem dE_symm {j₁ j₂ : Fin (s + 2)} {v u : KV 3 s} (h : dE j₁ j₂ v u) : dE j₁ j₂ u v := by
  unfold dE at h ⊢
  rcases h with h | h | h | h | h | h
  · exact Or.inl ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩
  · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

/-- The multigraph of `D^{j₂}_{x→y}`. -/
def dMGK (j₁ j₂ : Fin (s + 2)) : MGK 3 s := fun e =>
  if e.1.2 < e.2.2 ∧ dE j₁ j₂ e.1 e.2 then 1 else 0

/-- The multigraph of `D_{x,y}`: every edge of `K_r(3)` once. -/
def oneMGK : MGK 3 s := fun _ => 1

theorem dMGK_le_one (j₁ j₂ : Fin (s + 2)) : dMGK j₁ j₂ ≤ oneMGK := fun e => by
  simp only [dMGK, oneMGK]; split_ifs <;> omega

theorem val_dMGK (j₁ j₂ : Fin (s + 2)) (v u : KV 3 s) :
    (dMGK j₁ j₂).val v u = if v.2 ≠ u.2 ∧ dE j₁ j₂ v u then 1 else 0 := by
  unfold MGK.val dMGK
  by_cases h1 : v.2 < u.2
  · have hne : v.2 ≠ u.2 := h1.ne
    by_cases hd : dE j₁ j₂ v u
    · simp [h1, hd, hne]
    · simp [h1, hd, hne]
  · by_cases h2 : u.2 < v.2
    · have hne : v.2 ≠ u.2 := h2.ne'
      by_cases hd : dE j₁ j₂ v u
      · simp [h1, h2, hd, hne, dE_symm hd]
      · have hd' : ¬ dE j₁ j₂ u v := fun h => hd (dE_symm h)
        simp [h1, h2, hd, hne, hd']
    · have : v.2 = u.2 := le_antisymm (not_lt.1 h2) (not_lt.1 h1)
      simp [h1, h2, this]

theorem val_oneMGK (v u : KV 3 s) (h : v.2 ≠ u.2) : (oneMGK (s := s)).val v u = 1 := by
  unfold MGK.val oneMGK
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [h']
  · simp [h', not_lt.2 h'.le]

theorem oneMGK_divisible : (oneMGK (s := s)).Divisible := by
  intro v j j' hj hj'
  unfold MGK.deg
  rw [sum_congr rfl fun i _ => val_oneMGK v (i, j) (Ne.symm hj),
    sum_congr rfl fun i _ => val_oneMGK v (i, j') (Ne.symm hj')]

/-- The degree of a vertex of `D^{j₂}_{x→y}` into every other class. -/
def dDeg (j₁ : Fin (s + 2)) (v : KV 3 s) : ℕ :=
  if (v.1 = 1 ∧ v.2 ≠ j₁) ∨ (v.1 = 2 ∧ v.2 = j₁) then 0 else 1

theorem deg_dMGK {j₁ j₂ : Fin (s + 2)} (h12 : j₁ ≠ j₂) (v : KV 3 s) (c : Fin (s + 2))
    (hc : c ≠ v.2) : (dMGK j₁ j₂).deg v c = dDeg j₁ v := by
  obtain ⟨vi, vj⟩ := v
  simp only at hc
  unfold MGK.deg
  simp only [val_dMGK, Fin.sum_univ_three, ne_eq, Ne.symm hc, not_false_eq_true, true_and]
  fin_cases vi <;>
    simp only [dE, dDeg, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, false_and, and_false,
      true_and, false_or, or_false, ne_eq, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    by_cases h1 : vj = j₁ <;> by_cases h2 : c = j₁ <;> by_cases h3 : c = j₂ <;>
      by_cases h4 : vj = j₂ <;> simp_all

theorem dMGK_divisible {j₁ j₂ : Fin (s + 2)} (h12 : j₁ ≠ j₂) : (dMGK j₁ j₂).Divisible :=
  fun v j j' hj hj' => by rw [deg_dMGK h12 v j hj, deg_dMGK h12 v j' hj']

/-- The root `x = w¹_{j₁}` has one neighbour in each cell of `U²` except the classes `j₁, j₂`. -/
theorem dMGK_val_x {j₁ j₂ : Fin (s + 2)} (c : Fin (s + 2)) :
    (dMGK j₁ j₂).val (0, j₁) (2, c) = if c ≠ j₁ ∧ c ≠ j₂ then 1 else 0 := by
  rw [val_dMGK]
  by_cases h1 : c = j₁
  · subst h1; simp
  · by_cases h2 : c = j₂
    · subst h2; simp [dE, Ne.symm h1]
    · simp [dE, Ne.symm h1, h1, h2]

/-- The root `y = w²_{j₁}` has one neighbour in `U²`, of class `j₂`. -/
theorem dMGK_val_y {j₁ j₂ : Fin (s + 2)} (h12 : j₁ ≠ j₂) (c : Fin (s + 2)) :
    (dMGK j₁ j₂).val (1, j₁) (2, c) = if c = j₂ then 1 else 0 := by
  rw [val_dMGK]
  by_cases h2 : c = j₂
  · subst h2; simp [dE, h12]
  · by_cases h1 : c = j₁
    · subst h1; simp [h2]
    · simp [dE, h2]

/-- The other vertices labelled `U¹` have no neighbour in `U²`. -/
theorem dMGK_val_other {j₁ j₂ : Fin (s + 2)} (v : KV 3 s) (c : Fin (s + 2)) (hv2 : v.1 ≠ 2)
    (hx : v ≠ (0, j₁)) (hy : v ≠ (1, j₁)) : (dMGK j₁ j₂).val v (2, c) = 0 := by
  rw [val_dMGK, if_neg]
  rintro ⟨-, h⟩
  unfold dE at h
  simp only [Prod.mk.injEq, Fin.isValue, Fin.reduceEq, false_and, and_false, false_or,
    or_false] at h
  rcases h with h | h | h
  · exact hv2 h.1
  · exact hx h.1
  · exact hy h.1

theorem dMGK_val_root₀ {j₁ j₂ : Fin (s + 2)} (h12 : j₁ ≠ j₂) :
    (dMGK j₁ j₂).val (0, j₁) (0, j₂) = 1 := by
  rw [val_dMGK, if_pos ⟨h12, by simp [dE]⟩]

/-! ### The relabelling of the roots -/

/-- Moves the roots `j₁` and `r + j₁` to `0` and `1`. -/
def tauK (j₁ : Fin (s + 2)) : Equiv.Perm ℕ :=
  (Equiv.swap 0 j₁.val).trans (Equiv.swap 1 (s + 2 + j₁.val))

theorem tauK_apply (j₁ : Fin (s + 2)) (x : ℕ) :
    tauK j₁ x = Equiv.swap 1 (s + 2 + j₁.val) (Equiv.swap 0 j₁.val x) := rfl

theorem tauK_root₀ (j₁ : Fin (s + 2)) : tauK j₁ j₁.val = 0 := by
  have h1 : Equiv.swap 1 (s + 2 + j₁.val) 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [tauK_apply, Equiv.swap_apply_right, h1]

theorem tauK_root₁ (j₁ : Fin (s + 2)) : tauK j₁ (s + 2 + j₁.val) = 1 := by
  have h1 : Equiv.swap 0 j₁.val (s + 2 + j₁.val) = s + 2 + j₁.val :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [tauK_apply, h1, Equiv.swap_apply_right]

theorem tauK_ge (j₁ : Fin (s + 2)) {x : ℕ} (hx : 3 * (s + 2) ≤ x) : tauK j₁ x = x := by
  have := j₁.isLt
  have h1 : Equiv.swap 0 j₁.val x = x := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have h2 : Equiv.swap 1 (s + 2 + j₁.val) x = x :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [tauK_apply, h1, h2]

theorem tauK_symm_ge (j₁ : Fin (s + 2)) {x : ℕ} (hx : 3 * (s + 2) ≤ x) :
    (tauK j₁).symm x = x := by
  rw [Equiv.symm_apply_eq, tauK_ge j₁ hx]

theorem tauK_symm_lt (j₁ : Fin (s + 2)) {x : ℕ} (hx : x < 3 * (s + 2)) :
    (tauK j₁).symm x < 3 * (s + 2) := by
  by_contra h
  push Not at h
  have := tauK_ge j₁ h
  rw [Equiv.apply_symm_apply] at this
  omega

/-- Only the roots go below `2`. -/
theorem tauK_lt_two (j₁ : Fin (s + 2)) {x : ℕ} (h : tauK j₁ x < 2) :
    x = j₁.val ∨ x = s + 2 + j₁.val := by
  have := j₁.isLt
  rw [tauK_apply, Equiv.swap_apply_def, Equiv.swap_apply_def] at h
  split_ifs at h <;> omega

/-! ### `θ(D)` on `ℕ` -/

variable {k : ℕ}

/-- The other endpoint of an edge at a vertex of `K_r(k)` is private. -/
theorem private_of_kv {S : Finset ((KV k s × KV k s) × ℕ)} {u v : ℕ} (h : s(u, v) ∈ Th S)
    (hv : v < (s + 2) * k) : (s + 2) * k ≤ u := by
  obtain ⟨p, -, q, x, hz⟩ := exists_private h
  have hge := base_ge p.1 p.2
  rcases Sym2.eq_iff.1 hz with ⟨-, h2⟩ | ⟨h1, -⟩
  · omega
  · omega

/-- A private vertex has at most `r - 1` neighbours. -/
theorem card_nbrs_private {S : Finset ((KV k s × KV k s) × ℕ)} (hS : Ok S) {v : ℕ}
    (hv : (s + 2) * k ≤ v) (T : Finset ℕ) (hT : ∀ u ∈ T, s(u, v) ∈ Th S) : #T ≤ s + 1 := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  obtain ⟨p, hp, q, hvq⟩ : ∃ p ∈ S, ∃ q : Bool × Fin (s + 2), v = base p.1 p.2 + off q.1 q.2 := by
    obtain ⟨p, hp, q, x, hz⟩ := exists_private (hT u₀ hu₀)
    rcases Sym2.eq_iff.1 hz with ⟨-, h2⟩ | ⟨h1, h2⟩
    · exact ⟨p, hp, q, h2⟩
    · have hx : s(v, base p.1 p.2 + off q.1 q.2) ∈ Th S := by
        rw [← h1, Sym2.eq_swap]; exact hT u₀ hu₀
      obtain ⟨-, u', -, hv'⟩ := edge_block hx
      rcases u' with σ | q'
      · have := loc_inl_lt p.1 p.2 σ; omega
      · exact ⟨p, hp, q', hv'⟩
  calc #T ≤ #((univ.filter fun b => adjT p.1.1.2 p.1.2.2 (.inr q) b).image (loc p.1 p.2)) := by
        refine card_le_card fun u hu => ?_
        have h := hT u hu
        rw [hvq] at h
        obtain ⟨-, u', hu', rfl⟩ := edge_block h
        exact mem_image.2 ⟨u', mem_filter.2 ⟨mem_univ _, hu'⟩, rfl⟩
    _ ≤ _ := card_image_le
    _ ≤ s + 1 := card_nbr_inr_le (hS p hp) q.1 q.2

/-- The edges of `θ(D)` for blocks `S` of `K_r(3)`, with the roots moved to `0` and `1`. -/
def gD (j₁ : Fin (s + 2)) (S : Finset ((KV 3 s × KV 3 s) × ℕ)) : Finset (Sym2 ℕ) :=
  (Th S).image (Sym2.map (tauK j₁))

theorem mem_gD {j₁ : Fin (s + 2)} {S : Finset ((KV 3 s × KV 3 s) × ℕ)} {u v : ℕ} :
    s(u, v) ∈ gD j₁ S ↔ s((tauK j₁).symm u, (tauK j₁).symm v) ∈ Th S := by
  have hm : Sym2.map (tauK j₁) s((tauK j₁).symm u, (tauK j₁).symm v) = s(u, v) := by
    simp [Sym2.map_mk]
  rw [gD, ← hm, (Sym2.map.injective (tauK j₁).injective).mem_finset_image]

theorem natDegen_gD {j₁ : Fin (s + 2)} {S : Finset ((KV 3 s × KV 3 s) × ℕ)} (hS : Ok S) :
    NatDegen (s + 1) (gD j₁ S) := by
  intro v
  by_cases hv : v < 3 * (s + 2)
  · have hemp : backNbrs (gD j₁ S) v = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => ?_
      obtain ⟨huv, h⟩ := mem_backNbrs.1 hu
      rw [mem_gD] at h
      have hv' : (tauK j₁).symm v < (s + 2) * 3 := by
        have := tauK_symm_lt j₁ hv; rw [Nat.mul_comm]; exact this
      have h1 : (s + 2) * 3 ≤ (tauK j₁).symm u := private_of_kv h hv'
      have h2 : u = (tauK j₁).symm u :=
        (Equiv.apply_symm_apply _ u).symm.trans (tauK_ge j₁ (by omega))
      omega
    rw [hemp]
    simp
  · push Not at hv
    calc #(backNbrs (gD j₁ S) v) = #((backNbrs (gD j₁ S) v).image (tauK j₁).symm) :=
          (card_image_of_injective _ (tauK j₁).symm.injective).symm
      _ ≤ s + 1 := card_nbrs_private (k := 3) hS (v := v) (by omega) _ fun u hu => by
          obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
          have h := (mem_backNbrs.1 hu').2
          rw [mem_gD, tauK_symm_ge j₁ hv] at h
          exact h

theorem touches_gD (j₁ : Fin (s + 2)) {S : Finset ((KV 3 s × KV 3 s) × ℕ)} :
    Touches 2 (gD j₁ S) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_image.1 he
  obtain ⟨p, -, q, x, rfl⟩ := exists_private he'
  have hge := base_ge (k := 3) p.1 p.2
  refine ⟨base p.1 p.2 + off q.1 q.2, ?_, ?_⟩
  · rw [Sym2.map_mk, tauK_ge j₁ (x := base p.1 p.2 + off q.1 q.2) (by omega)]
    exact Sym2.mem_mk_right _ _
  · omega

theorem loopless_gD (j₁ : Fin (s + 2)) {S : Finset ((KV 3 s × KV 3 s) × ℕ)} (hS : Ok S) :
    ∀ e ∈ gD j₁ S, ¬ e.IsDiag := by
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_image.1 he
  rw [Sym2.isDiag_map (tauK j₁).injective]
  exact loopless_Th hS e' he'

theorem supp_gD (j₁ : Fin (s + 2)) (S : Finset ((KV 3 s × KV 3 s) × ℕ)) :
    supp (gD j₁ S) = (supp (Th S)).image (tauK j₁) := by
  ext v
  simp only [mem_supp, mem_image, gD]
  constructor
  · rintro ⟨e, ⟨e', he', rfl⟩, hv⟩
    obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.1 hv
    exact ⟨w, ⟨e', he', hw⟩, rfl⟩
  · rintro ⟨w, ⟨e', he', hw⟩, rfl⟩
    exact ⟨_, ⟨e', he', rfl⟩, Sym2.mem_map.2 ⟨w, hw, rfl⟩⟩

theorem card_supp_gD (j₁ : Fin (s + 2)) (S : Finset ((KV 3 s × KV 3 s) × ℕ)) :
    #(supp (gD j₁ S)) ≤ #(supp (Th S)) := by
  rw [supp_gD]
  exact card_image_le

/-! ### Copies in the host -/

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The blocks of `θ(D_{x,y})`. -/
def S₁ : Finset ((KV 3 s × KV 3 s) × ℕ) := bl 0 oneMGK

/-- The blocks of `θ(D^{j₂}_{x→y})`. -/
def S₂ (j₁ j₂ : Fin (s + 2)) : Finset ((KV 3 s × KV 3 s) × ℕ) := bl 0 (dMGK j₁ j₂)

theorem ord_S₁ : Ord (S₁ (s := s)) := ord_bl _ _

theorem S₂_sub (j₁ j₂ : Fin (s + 2)) : S₂ j₁ j₂ ⊆ S₁ := bl_mono le_rfl (dMGK_le_one j₁ j₂)

theorem S₁_eq (j₁ j₂ : Fin (s + 2)) : S₁ = S₂ j₁ j₂ ∪ bl (dMGK j₁ j₂) oneMGK :=
  (bl_union (lo := (0 : MGK 3 s)) (fun _ => Nat.zero_le _) (dMGK_le_one j₁ j₂)).symm

theorem S₂_disjoint (j₁ j₂ : Fin (s + 2)) : Disjoint (S₂ j₁ j₂) (bl (dMGK j₁ j₂) oneMGK) :=
  bl_disjoint

theorem mult_zero_sub (I : MGK 3 s) : (mult (bl 0 I)).val = I.val := by
  funext v u
  rw [val_mult_bl]
  congr 1

theorem divisible_S₁ : (mult (S₁ (s := s))).Divisible := divisible_mult_bl oneMGK_divisible

theorem divisible_S₂ {j₁ j₂ : Fin (s + 2)} (h12 : j₁ ≠ j₂) : (mult (S₂ j₁ j₂)).Divisible :=
  divisible_mult_bl (dMGK_divisible h12)

theorem divisible_S₁₂ {j₁ j₂ : Fin (s + 2)} (h12 : j₁ ≠ j₂) :
    (mult (bl (dMGK j₁ j₂) oneMGK)).Divisible := by
  intro v j j' hj hj'
  have h : ∀ j, (mult (bl (dMGK j₁ j₂) oneMGK)).deg v j = (oneMGK - dMGK j₁ j₂).deg v j :=
    fun j => by
      unfold MGK.deg
      exact sum_congr rfl fun i _ => by rw [val_mult_bl]
  rw [h, h]
  exact (oneMGK_divisible.sub (dMGK_divisible h12) (dMGK_le_one j₁ j₂)) v j j' hj hj'

theorem kv_root₀ (j₁ : Fin (s + 2)) : kv ((0, j₁) : KV 3 s) = j₁.val := by simp [kv]

theorem kv_root₁ (j₁ : Fin (s + 2)) : kv ((1, j₁) : KV 3 s) = s + 2 + j₁.val := by simp [kv]

/-- The data of one degree transfer gadget. -/
structure DSpecK (W : Type*) (s : ℕ) where
  /-- The part of the roots. -/
  a : ℕ
  /-- The other part. -/
  b : ℕ
  /-- The class of the roots. -/
  j₁ : Fin (s + 2)
  /-- The class whose degree is moved. -/
  j₂ : Fin (s + 2)
  /-- The root losing a neighbour of class `j₂`. -/
  x : W
  /-- The root gaining one. -/
  y : W

/-- The size bound of `θ(D)`. -/
def BDK (s : ℕ) : ℕ := (s + 2) * 3 + 2 * (s + 2) * ((s + 2) ^ 2 * 3 ^ 2 * 1)

theorem card_supp_S₁ : #(supp (Th (S₁ (s := s)))) ≤ BDK s :=
  (card_supp_Th _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (card_bl_le (k := 3) (s := s) 1)) _)

/-- The labels of the relabelled gadget. -/
noncomputable def cellD (part : W → Fin (s + 2)) (P : ℕ → Finset W) (d : DSpecK W s) (v : ℕ) :
    Finset W :=
  (glab (k := 3) (s := s) ((tauK d.j₁).symm v)).elim ∅ (cellK part (Theta.Pab P d.a d.b))

/-- **Lemma 5.2 for `θ(D)`**: edge-disjoint copies of `θ(D_{x,y})` with prescribed roots. -/
theorem exists_D_copiesK (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin (s + 2))
    (P : ℕ → Finset W) {S : Finset ((KV 3 s × KV 3 s) × ℕ)} (hS : Ok S)
    (hSB : #(supp (Th S)) ≤ BDK s) {m θ ρ σ c₀ : ℕ} (hθ : 0 < θ) (d : ℕ → DSpecK W s)
    (hxy : ∀ i < m, (d i).x ≠ (d i).y)
    (hxd : ∀ i < m, (d i).x ∈ Vortex.cls part (P (d i).a) (d i).j₁)
    (hyd : ∀ i < m, (d i).y ∈ Vortex.cls part (P (d i).a) (d i).j₁)
    (hρ : ∀ w, #((range m).filter fun i => w = (d i).x ∨ w = (d i).y) ≤ ρ)
    (hσ : ∀ i < m, ∀ x (c : ℕ) (j : Fin (s + 2)), (c = (d i).a ∨ c = (d i).b) → part x ≠ j →
      #((Vortex.cls part (P c) j).filter fun w => ¬ G.Adj x w) ≤ σ)
    (hc₀ : ∀ i < m, ∀ (c : ℕ) (j : Fin (s + 2)), (c = (d i).a ∨ c = (d i).b) →
      c₀ ≤ #(Vortex.cls part (P c) j))
    (hroom : (s + 1) * (θ + BDK s + ρ * BDK s) + 2 * m * BDK s ^ 2 / θ + BDK s <
      c₀ - (s + 1) * (σ + 1)) :
    ∃ f : ℕ → ℕ → W, (∀ i < m, IsEmb part (Theta.Pab P (d i).a (d i).b) S (f i)) ∧
      (∀ i < m, f i (d i).j₁.val = (d i).x ∧ f i (s + 2 + (d i).j₁.val) = (d i).y) ∧
      (∀ i < m, (Th S).image (Sym2.map (f i)) ⊆ G.edgeFinset) ∧
      (∀ i < m, ∀ i' < m, i ≠ i' → Disjoint ((Th S).image (Sym2.map (f i)))
        ((Th S).image (Sym2.map (f i')))) ∧
      ∀ w, edeg ((range m).biUnion fun i => (Th S).image (Sym2.map (f i))) w ≤
        θ + BDK s + ρ * BDK s := by
  classical
  let g : ℕ → Gadget W := fun i =>
    ⟨gD (d i).j₁ S, 2, fun u => if u = 0 then (d i).x else (d i).y, cellD part P (d i)⟩
  have hroot : ∀ x, rootCount g m x ≤ ρ := by
    intro x
    refine (card_le_card fun i hi => ?_).trans (hρ x)
    obtain ⟨hi, hx⟩ := mem_filter.1 hi
    refine mem_filter.2 ⟨hi, ?_⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    obtain ⟨-, hu2⟩ := mem_filter.1 hu
    show (if u = 0 then (d i).x else (d i).y) = (d i).x ∨
      (if u = 0 then (d i).x else (d i).y) = (d i).y
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hL : ∀ i, ∀ v ∈ supp (gD (d i).j₁ S), 2 ≤ v →
      ∃ u : KV 3 s, glab (k := 3) (s := s) ((tauK (d i).j₁).symm v) = some u ∧
        cellD part P (d i) v = cellK part (Theta.Pab P (d i).a (d i).b) u := by
    intro i v hv _
    rw [supp_gD] at hv
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
    obtain ⟨u, hu⟩ := glab_some hz
    refine ⟨u, by rw [Equiv.symm_apply_apply]; exact hu, ?_⟩
    simp [cellD, hu]
  obtain ⟨f', hemb, hdisj, hdeg⟩ := exists_many_embeddings (augR G part) (d := s + 1)
    (B := BDK s) (ρ := ρ) (m := m) hθ g (fun i _ => natDegen_gD hS)
    (fun i _ => loopless_gD _ hS) (fun i _ => touches_gD _) (fun i hi u _ v _ hu hv h => by
      simp only [g] at h
      interval_cases u <;> interval_cases v <;> simp_all [Ne.symm])
    (fun i _ => (card_supp_gD _ _).trans hSB) hroot (by
      intro i hi v hv hv2 S hS
      obtain ⟨u, hu, hLu⟩ := hL i v hv hv2
      show _ < #(commonNbrs (augR G part) S ∩ cellD part P (d i) v)
      rw [hLu]
      have hcell : ∃ c, (c = (d i).a ∨ c = (d i).b) ∧
          cellK part (Theta.Pab P (d i).a (d i).b) u = Vortex.cls part (P c) u.2 := by
        by_cases h2 : (u.1 : ℕ) = 2
        · exact ⟨(d i).b, Or.inr rfl, by simp only [cellK, Theta.Pab, if_pos h2]⟩
        · exact ⟨(d i).a, Or.inl rfl, by simp only [cellK, Theta.Pab, if_neg h2]⟩
      obtain ⟨c, hc, hce⟩ := hcell
      rw [hce]
      have hT : ∀ w ∈ Vortex.cls part (P c) u.2, part w = u.2 := fun w hw =>
        Vortex.part_of_mem_cls hw
      have h1 := card_common_augR_cell G part hT (fun x hx => hσ i hi x c u.2 hc hx) S
      have h2 := hc₀ i hi c u.2 hc
      have h3 : #S * (σ + 1) ≤ (s + 1) * (σ + 1) := Nat.mul_le_mul_right _ hS
      omega)
  have himg : ∀ i, (Th S).image (Sym2.map (f' i ∘ tauK (d i).j₁)) =
      (gD (d i).j₁ S).image (Sym2.map (f' i)) := by
    intro i
    rw [gD, image_image]
    congr 1
    funext e
    simp [Function.comp, Sym2.map_map]
  have hEmb : ∀ i < m, IsEmb part (Theta.Pab P (d i).a (d i).b) S (f' i ∘ tauK (d i).j₁) := by
    intro i hi
    refine ⟨fun x hx y hy h => ?_, fun x hx v hv => ?_⟩
    · have hx' : tauK (d i).j₁ x ∈ supp (gD (d i).j₁ S) := by
        rw [supp_gD]; exact mem_image_of_mem _ hx
      have hy' : tauK (d i).j₁ y ∈ supp (gD (d i).j₁ S) := by
        rw [supp_gD]; exact mem_image_of_mem _ hy
      exact (tauK (d i).j₁).injective ((hemb i hi).2.2.1 _ hx' _ hy' h)
    · have hx' : tauK (d i).j₁ x ∈ supp (gD (d i).j₁ S) := by
        rw [supp_gD]; exact mem_image_of_mem _ hx
      by_cases h2 : 2 ≤ tauK (d i).j₁ x
      · have := (hemb i hi).2.1 _ hx' h2
        simp only [g, cellD, Equiv.symm_apply_apply, hv, Option.elim] at this
        exact this
      · push Not at h2
        have hf₀ := (hemb i hi).1 _ h2
        simp only [Function.comp_apply, hf₀, g]
        rcases tauK_lt_two _ h2 with hx0 | hx1
        · have hv' : v = (0, (d i).j₁) := by
            rw [hx0, ← kv_root₀, glab_kv] at hv
            exact (Option.some_injective _ hv).symm
          rw [hx0, tauK_root₀, if_pos rfl, hv']
          exact hxd i hi
        · have hv' : v = (1, (d i).j₁) := by
            rw [hx1, ← kv_root₁, glab_kv] at hv
            exact (Option.some_injective _ hv).symm
          rw [hx1, tauK_root₁, if_neg one_ne_zero, hv']
          exact hyd i hi
  refine ⟨fun i => f' i ∘ tauK (d i).j₁, hEmb, fun i hi => ⟨?_, ?_⟩, fun i hi => ?_,
    fun i hi i' hi' hne => ?_, fun w => ?_⟩
  · show f' i (tauK (d i).j₁ (d i).j₁.val) = (d i).x
    rw [tauK_root₀, (hemb i hi).1 0 (by norm_num)]
    simp [g]
  · show f' i (tauK (d i).j₁ (s + 2 + (d i).j₁.val)) = (d i).y
    rw [tauK_root₁, (hemb i hi).1 1 (by norm_num)]
    simp [g]
  · intro e he
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    induction e' using Sym2.ind with
    | _ a b =>
      obtain ⟨va, vb, ha, hb, hne⟩ := cross_Th hS he'
      have hsa : a ∈ supp (Th S) := mem_supp.2 ⟨_, he', Sym2.mem_mk_left _ _⟩
      have hsb : b ∈ supp (Th S) := mem_supp.2 ⟨_, he', Sym2.mem_mk_right _ _⟩
      have hfa := (hEmb i hi).lab a hsa va ha
      have hfb := (hEmb i hi).lab b hsb vb hb
      have hτ : Sym2.map (tauK (d i).j₁) s(a, b) ∈ gD (d i).j₁ S := mem_image_of_mem _ he'
      have hadj := (hemb i hi).2.2.2 _ hτ
      simp only [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hadj ⊢
      rcases hadj with h | ⟨-, h⟩
      · exact h
      · exact absurd ((Vortex.part_of_mem_cls hfa).symm.trans
          (h.trans (Vortex.part_of_mem_cls hfb))) hne
  · show Disjoint ((Th S).image (Sym2.map (f' i ∘ tauK (d i).j₁)))
      ((Th S).image (Sym2.map (f' i' ∘ tauK (d i').j₁)))
    rw [himg, himg]
    exact hdisj i hi i' hi' hne
  · have : ((range m).biUnion fun i => (Th S).image (Sym2.map (f' i ∘ tauK (d i).j₁))) =
        usedEdges g f' m := by
      unfold usedEdges
      exact biUnion_congr rfl fun i _ => himg i
    show edeg ((range m).biUnion fun i => (Th S).image (Sym2.map (f' i ∘ tauK (d i).j₁))) w ≤ _
    rw [this]
    exact hdeg w

end ThK

end BKLOTGen.Bal
