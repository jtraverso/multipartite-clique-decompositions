/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.EdgeBalKr

/-!
# An edge balancing graph for `K_r` (Proposition 10.7 of BKLOT)

Embed `ℓ` edge-disjoint copies `J_s` of `θ(K(N))` (Lemma 5.2), and complete each copy to a *unit*
with absorbers (Lemma 6.6, `exists_absorbers_Kr_rho`, in `G` minus the copies and minus the pairs
inside a part) for every option: the whole copy, or the copy of `θ(I)` for an irreducible
divisible `I`. The union `B` of the units has a `K_r`-decomposition, is locally balanced
(Proposition 10.4(i): the absorbers have no edge inside a part) and has bounded maximum degree. For
a `K_r`-divisible `H` satisfying (P2), Proposition 10.3 decomposes its excess multigraph into
`ℓ' ≤ ℓ` irreducible `I_s`; adding `J_s - θ(I_s)` balances the edge counts
(`edge_balance_count`), and `B` minus the added parts still decomposes (Proposition 10.6).
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen.Bal

variable {W : Type*} [Fintype W] [DecidableEq W] {s k : ℕ}

namespace ThK

/-- The irreducible divisible multigraphs on `K_r(k)`. -/
noncomputable def IrrK (k s : ℕ) : Finset (MGK k s) :=
  (MGK.finite_irreducible (k := k) (s := s)).toFinset

theorem mem_IrrK {I : MGK k s} : I ∈ IrrK k s ↔ I.Irreducible := Set.Finite.mem_toFinset _

/-- The options of a unit: the whole copy (`none`), or the copy of `θ(I)`. -/
noncomputable def optL (k s : ℕ) : List (Option (MGK k s)) := none :: (IrrK k s).toList.map some

/-- The number of options. -/
noncomputable def nOptK (k s : ℕ) : ℕ := (optL k s).length

theorem nOptK_pos : 0 < nOptK k s := by simp [nOptK, optL]

theorem exists_optL {I : MGK k s} (hI : I ∈ IrrK k s) :
    ∃ t < nOptK k s, (optL k s).getD t none = some I := by
  obtain ⟨t, ht, hI⟩ := List.getElem_of_mem (Finset.mem_toList.2 hI)
  refine ⟨t + 1, ?_, ?_⟩
  · simp only [nOptK, optL, List.length_cons, List.length_map]
    omega
  · rw [optL, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
      List.getElem?_eq_getElem ht, hI]
    rfl

theorem optL_mem {t : ℕ} (o : Option (MGK k s)) (h : (optL k s).getD t none = o) :
    o = none ∨ ∃ I ∈ IrrK k s, o = some I := by
  subst h
  cases t with
  | zero => exact Or.inl rfl
  | succ t =>
    simp only [optL, List.getD_cons_succ]
    rw [List.getD_eq_getElem?_getD]
    rcases h : ((IrrK k s).toList.map some)[t]? with _ | o
    · exact Or.inl rfl
    · simp only [Option.getD_some]
      obtain ⟨hlt, ho⟩ := List.getElem?_eq_some_iff.1 h
      simp only [List.getElem_map] at ho
      exact Or.inr ⟨_, Finset.mem_toList.1 (List.getElem_mem _), ho.symm⟩

/-- The blocks of an option. -/
def optS (N : ℕ) : Option (MGK k s) → Finset ((KV k s × KV k s) × ℕ)
  | none => bl 0 (NcstK k s N)
  | some I => bl 0 I

theorem optS_sub {N : ℕ} (hN : ∀ I : MGK k s, I.Irreducible → I ≤ NcstK k s N)
    {o : Option (MGK k s)} (ho : o = none ∨ ∃ I ∈ IrrK k s, o = some I) :
    optS N o ⊆ bl 0 (NcstK k s N) := by
  rcases ho with rfl | ⟨I, hI, rfl⟩
  · exact le_rfl
  · exact bl_mono le_rfl (hN I (mem_IrrK.1 hI))

theorem divisible_NcstK (N : ℕ) : (NcstK k s N).Divisible := by
  intro v j j' hj hj'
  have h : ∀ j, j ≠ v.2 → (NcstK k s N).deg v j = k * N := by
    intro j hj
    unfold MGK.deg
    rw [sum_congr rfl fun i _ => (show (NcstK k s N).val v (i, j) = N by
      unfold MGK.val NcstK
      split_ifs with h1 h2
      · rfl
      · rfl
      · exact absurd (le_antisymm (not_lt.1 h2) (not_lt.1 h1)).symm hj)]
    simp
  rw [h j hj, h j' hj']

theorem divisible_mult_bl {I : MGK k s} (hI : I.Divisible) : (mult (bl 0 I)).Divisible := by
  intro v j j' hj hj'
  have hI0 : I - 0 = I := funext fun e => Nat.sub_zero _
  have h : ∀ j, (mult (bl 0 I)).deg v j = I.deg v j := fun j => by
    unfold MGK.deg
    exact sum_congr rfl fun i _ => by rw [val_mult_bl, hI0]
  rw [h, h]
  exact hI v j j' hj hj'

theorem divisible_optS {N : ℕ} {o : Option (MGK k s)}
    (ho : o = none ∨ ∃ I ∈ IrrK k s, o = some I) : (mult (optS N o)).Divisible := by
  rcases ho with rfl | ⟨I, hI, rfl⟩
  · exact divisible_mult_bl (divisible_NcstK N)
  · exact divisible_mult_bl (mem_IrrK.1 hI).2.1

/-- The size bound of a copy of `θ(K(N))`. -/
def B₁K (k s N : ℕ) : ℕ := (s + 2) * k + 2 * (s + 2) * ((s + 2) ^ 2 * k ^ 2 * N)

theorem card_supp_le (N : ℕ) : #(supp (Th (bl (k := k) (s := s) 0 (NcstK k s N)))) ≤ B₁K k s N :=
  (card_supp_Th _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (card_bl_le N)) _)

/-- The absorber size bound for a copy of `θ(K(N))`. -/
def AbK (k s N : ℕ) : ℕ := absBoundK (s + 1) (B₁K k s N) (B₁K k s N ^ 2) (B₁K k s N ^ 2)

/-- The maximum degree of the copies. -/
def Δ₁K (k s N θ₁ : ℕ) : ℕ := θ₁ + B₁K k s N + 0 * B₁K k s N

/-- The maximum degree of the edge balancing graph. -/
noncomputable def ΔeK (k s N θ₁ θ₂ : ℕ) : ℕ :=
  Δ₁K k s N θ₁ + (θ₂ + AbK k s N + nOptK k s * Δ₁K k s N θ₁ * AbK k s N)

open Classical in
/-- The pairs avoided by the absorbers: few non-neighbours in `G` minus the copies and the parts. -/
theorem card_nonadj_sep (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin (s + 2))
    (P : ℕ → Finset W) {σ cm Δ : ℕ} (U : Finset (Sym2 W))
    (hcover : ∀ j : Fin (s + 2), Vortex.cls part univ j =
      (range k).biUnion fun i => Vortex.cls part (P i) j)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hσ : ∀ x (v : KV k s), part x ≠ v.2 →
      #((cellK part P v).filter fun w => ¬ G.Adj x w) ≤ σ)
    (hcm : ∀ v : KV k s, #(cellK part P v) ≤ cm) (hU : ∀ x, edeg U x ≤ Δ)
    (x : W) (i : Fin (s + 2)) (hi : i ≠ part x) :
    #(univ.filter fun w => part w = i ∧ ¬ (delEdges (Theta.sepG G P k) U).Adj x w) ≤
      k * σ + cm + Δ := by
  set A1 := (univ : Finset (Fin k)).biUnion fun (a : Fin k) =>
    (cellK part P ((a, i) : KV k s)).filter fun w => ¬ G.Adj x w
  set A2 := ((univ : Finset (Fin k)).filter fun (a : Fin k) => x ∈ P a).biUnion
    fun (a : Fin k) => cellK part P ((a, i) : KV k s)
  set A3 := univ.filter fun w => s(x, w) ∈ U
  have hsub : (univ.filter fun w => part w = i ∧ ¬ (delEdges (Theta.sepG G P k) U).Adj x w) ⊆
      A1 ∪ A2 ∪ A3 := by
    intro w hw
    obtain ⟨-, hwi, hw⟩ := mem_filter.1 hw
    have hwcls : w ∈ Vortex.cls part univ i := by simp [Vortex.cls, hwi]
    rw [hcover i] at hwcls
    obtain ⟨a, ha, hwa⟩ := mem_biUnion.1 hwcls
    have ha' := mem_range.1 ha
    by_cases hG : G.Adj x w
    · by_cases hsame : ∃ i' < k, x ∈ P i' ∧ w ∈ P i'
      · obtain ⟨i', hi', hx', hw'⟩ := hsame
        have : i' = a := by
          by_contra hne
          exact disjoint_left.1 (hdisjP i' hi' a ha' hne) hw' (Vortex.cls_subset _ _ _ hwa)
        subst this
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨⟨i', hi'⟩,
          mem_filter.2 ⟨mem_univ _, hx'⟩, hwa⟩))
      · have hU' : s(x, w) ∈ U := by
          by_contra hn
          exact hw ⟨⟨hG, hsame⟩, hn⟩
        exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hU'⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨⟨a, ha'⟩, mem_univ _,
        mem_filter.2 ⟨hwa, hG⟩⟩))
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
    ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_))
  · refine card_biUnion_le.trans ?_
    calc ∑ a : Fin k, #((cellK part P ((a, i) : KV k s)).filter fun w => ¬ G.Adj x w)
        ≤ ∑ _a : Fin k, σ := sum_le_sum fun a _ => hσ x (a, i) (Ne.symm hi)
      _ = k * σ := by simp
  · refine card_biUnion_le.trans ?_
    have hle1 : #((univ : Finset (Fin k)).filter fun (a : Fin k) => x ∈ P a) ≤ 1 := by
      refine card_le_one.2 fun a ha b hb => ?_
      by_contra hne
      exact disjoint_left.1 (hdisjP a a.isLt b b.isLt (fun h => hne (Fin.ext h)))
        (mem_filter.1 ha).2 (mem_filter.1 hb).2
    calc ∑ a ∈ (univ : Finset (Fin k)).filter (fun (a : Fin k) => x ∈ P a),
          #(cellK part P ((a, i) : KV k s))
        ≤ ∑ _a ∈ (univ : Finset (Fin k)).filter (fun (a : Fin k) => x ∈ P a), cm :=
          sum_le_sum fun a _ => hcm _
      _ = #((univ : Finset (Fin k)).filter fun (a : Fin k) => x ∈ P a) * cm := by
          rw [sum_const, smul_eq_mul]
      _ ≤ 1 * cm := Nat.mul_le_mul_right _ hle1
      _ = cm := Nat.one_mul _
  · exact (card_nbrs_le_edeg U x).trans (hU x)

/-- The number of copies through a vertex is at most its degree in their union. -/
theorem card_copies_le {ℓ Δ : ℕ} (J : ℕ → Finset (Sym2 W))
    (hJd : ∀ t < ℓ, ∀ t' < ℓ, t ≠ t' → Disjoint (J t) (J t'))
    (hdeg : ∀ x, edeg ((range ℓ).biUnion J) x ≤ Δ) (x : W) :
    #((range ℓ).filter fun t => x ∈ vset (J t)) ≤ Δ := by
  refine le_trans ?_ (hdeg x)
  have hex : ∀ t, ∃ e : Sym2 W, t ∈ (range ℓ).filter (fun t => x ∈ vset (J t)) →
      e ∈ J t ∧ x ∈ e := by
    intro t
    by_cases ht : t ∈ (range ℓ).filter (fun t => x ∈ vset (J t))
    · obtain ⟨e, he, hxe⟩ := mem_vset.1 (mem_filter.1 ht).2
      exact ⟨e, fun _ => ⟨he, hxe⟩⟩
    · exact ⟨s(x, x), fun h => absurd h ht⟩
  choose e he using hex
  refine card_le_card_of_injOn e (fun t ht => ?_) (fun t ht t' ht' h => ?_)
  · have ht1 := mem_coe.1 ht
    obtain ⟨h1, h2⟩ := he t ht1
    exact mem_filter.2 ⟨mem_biUnion.2 ⟨t, (mem_filter.1 ht1).1, h1⟩, h2⟩
  · have ht1 := mem_coe.1 ht
    have ht1' := mem_coe.1 ht'
    by_contra hne
    have h2 : e t ∈ J t' := by rw [h]; exact (he t' ht1').1
    exact disjoint_left.1 (hJd t (mem_range.1 (mem_filter.1 ht1).1) t'
      (mem_range.1 (mem_filter.1 ht1').1) hne) (he t ht1).1 h2

/-- The graphs `Hab i ⊆ J (i / M)` meet a vertex at most `M` times per copy through it. -/
theorem card_opts_le {ℓ M Δ : ℕ} (hMpos : 0 < M) (J Hab : ℕ → Finset (Sym2 W))
    (hHabJ : ∀ i, Hab i ⊆ J (i / M))
    (hcopies : ∀ x, #((range ℓ).filter fun t => x ∈ vset (J t)) ≤ Δ) (x : W) :
    #((range (ℓ * M)).filter fun i => x ∈ vset (Hab i)) ≤ M * Δ := by
  refine (card_le_mul_card_image (f := fun i => i / M) _ M fun t ht => ?_).trans
    (Nat.mul_le_mul_left _ ((card_le_card fun t ht => ?_).trans (hcopies x)))
  · refine (card_le_card_of_injOn (fun i => i % M) (fun i hi => mem_range.2
      (Nat.mod_lt _ hMpos)) fun i hi i' hi' h => ?_).trans (card_range M).le
    obtain ⟨-, hi⟩ := mem_filter.1 hi
    obtain ⟨-, hi'⟩ := mem_filter.1 hi'
    rw [← Nat.div_add_mod i M, ← Nat.div_add_mod i' M, hi, hi']
    simp only at h
    rw [h]
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
    obtain ⟨hi, hx⟩ := mem_filter.1 hi
    exact mem_filter.2 ⟨mem_range.2 (Nat.div_lt_of_lt_mul (by
      rw [Nat.mul_comm]; exact mem_range.1 hi)), biUnion_subset_biUnion_of_subset_left _
        (hHabJ i) hx⟩

/-- **Proposition 10.7 for `K_r`**: an edge balancing graph. -/
theorem exists_edge_balancingK (hs : 1 ≤ s) (G : SimpleGraph W) [DecidableRel G.Adj]
    (part : W → Fin (s + 2)) (P : ℕ → Finset W) {n N ℓ θ₁ θ₂ σ c₀ cm : ℕ} (w₀ : W)
    (hG3 : ∀ x y, G.Adj x y → part x ≠ part y)
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n)
    (hcover : ∀ j : Fin (s + 2), Vortex.cls part univ j =
      (range k).biUnion fun i => Vortex.cls part (P i) j)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hN : ∀ I : MGK k s, I.Irreducible → I ≤ NcstK k s N)
    (hσ : ∀ x (v : KV k s), part x ≠ v.2 →
      #((cellK part P v).filter fun w => ¬ G.Adj x w) ≤ σ)
    (hc₀ : ∀ v : KV k s, c₀ ≤ #(cellK part P v)) (hcm : ∀ v : KV k s, #(cellK part P v) ≤ cm)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hroom₁ : (s + 1) * Δ₁K k s N θ₁ + 2 * ℓ * B₁K k s N ^ 2 / θ₁ + B₁K k s N <
      c₀ - (s + 1) * (σ + 1))
    (hroom₂ : 2 * (s + 1) * (θ₂ + AbK k s N + nOptK k s * Δ₁K k s N θ₁ * AbK k s N) +
      2 * (ℓ * nOptK k s) * AbK k s N ^ 2 / θ₂ + AbK k s N <
      n - 2 * (s + 1) * (k * σ + cm + Δ₁K k s N θ₁) - 2 * (s + 1) - B₁K k s N) :
    ∃ B : Finset (Sym2 W), B ⊆ G.edgeFinset ∧ HasKDecomp (s + 2) B ∧
      (∀ x, edeg B x ≤ ΔeK k s N θ₁ θ₂) ∧
      (∀ i < k, ∀ x ∈ P i, ∀ j j', j ≠ part x → j' ≠ part x →
        dg B x (Vortex.cls part (P i) j) = dg B x (Vortex.cls part (P i) j')) ∧
      ∀ (H : Finset (Sym2 W)) (D : ℕ), Disjoint H B →
        (∀ v, ∀ j j', j ≠ part v → j' ≠ part v →
          dg H v (Vortex.cls part univ j) = dg H v (Vortex.cls part univ j')) →
        (∀ (i : Fin k) (v : W) (j j' : Fin (s + 2)), j ≠ part v → j' ≠ part v →
          dg H v (Vortex.cls part (P i) j) ≤ dg H v (Vortex.cls part (P i) j') + D) →
        (s + 2) ^ 2 * k ^ 2 * (3 * (D * cm)) ≤ ℓ →
        ∃ B' ⊆ B, HasKDecomp (s + 2) (B \ B') ∧ ∃ g : Fin k → Fin k → ℕ,
          ∀ α β : KV k s, α.2 ≠ β.2 →
            eAB (H ∪ B') (cellK part P α) (cellK part P β) = g α.1 β.1 := by
  classical
  have hcell := cellK_disjoint (part := part) hdisjP
  set S₀ := bl (k := k) (s := s) 0 (NcstK k s N) with hS₀
  have hO : Ord S₀ := ord_bl _ _
  set M := nOptK k s with hM
  have hMpos : 0 < M := nOptK_pos
  set B₀ := B₁K k s N with hB₀
  -- the copies
  obtain ⟨f, hf, hfG, hfd, hfdeg⟩ := exists_theta_copies G part P hO.ok hθ₁ w₀ (card_supp_le N)
    hσ hc₀ hroom₁
  set J : ℕ → Finset (Sym2 W) := fun t => (Th S₀).image (Sym2.map (f t)) with hJ
  set U := (range ℓ).biUnion J with hU
  -- the graphs to absorb
  set opt : ℕ → Option (MGK k s) := fun t => (optL k s).getD t none with hopt
  have hoptm : ∀ t, opt t = none ∨ ∃ I ∈ IrrK k s, opt t = some I := fun t => optL_mem _ rfl
  set Hab : ℕ → Finset (Sym2 W) := fun i =>
    (Th (optS N (opt (i % M)))).image (Sym2.map (f (i / M))) with hHab
  have hHabJ : ∀ i, Hab i ⊆ J (i / M) := fun i =>
    image_subset_image (Th_mono (optS_sub hN (hoptm _)))
  have hHabG : ∀ i < ℓ * M, Hab i ⊆ G.edgeFinset := fun i hi =>
    (hHabJ i).trans (hfG _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)))
  -- the host graph of the absorbers
  set G' := delEdges (Theta.sepG G P k) U with hG'
  have hnon : ∀ x (i : Fin (s + 1 + 1)), i ≠ part x →
      #(univ.filter fun w => part w = i ∧ ¬ G'.Adj x w) ≤ k * σ + cm + Δ₁K k s N θ₁ :=
    fun x i hi => card_nonadj_sep G part P U hcover hdisjP hσ hcm hfdeg x i hi
  -- the vertices of the graphs to absorb
  have hvsetJ : ∀ t, vset (J t) ⊆ (supp (Th S₀)).image (f t) := by
    intro t x hx
    obtain ⟨e, he, hxe⟩ := mem_vset.1 hx
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hxe
    exact mem_image.2 ⟨y, mem_supp.2 ⟨e', he', hy⟩, rfl⟩
  have hvsetHab : ∀ i, vset (Hab i) ⊆ vset (J (i / M)) :=
    fun i => biUnion_subset_biUnion_of_subset_left _ (hHabJ i)
  have hk : ∀ i < ℓ * M, #(vset (Hab i)) ≤ B₀ := fun i _ =>
    (card_le_card ((hvsetHab i).trans (hvsetJ _))).trans (card_image_le.trans (card_supp_le N))
  have hρ : ∀ x, #((range (ℓ * M)).filter fun i => x ∈ vset (Hab i)) ≤
      M * Δ₁K k s N θ₁ :=
    card_opts_le hMpos J Hab hHabJ (card_copies_le J hfd hfdeg)
  -- the absorbers
  obtain ⟨A, hAG, hAH, hAd, hAHd, hAdd, hAdeg⟩ := exists_absorbers_Kr_rho (t := s + 1)
    (by omega) G' part (n := n) (s := k * σ + cm + Δ₁K k s N θ₁) (m := ℓ * M) (k := B₀)
    (θ := θ₂) (ρ := M * Δ₁K k s N θ₁) w₀ hpart hnon Hab
    (fun i hi x y h => hG3 x y (SimpleGraph.mem_edgeFinset.1 (hHabG i hi h)))
    (fun i hi x _ j j' hj hj' => by
      rw [card_vset_filter_eq_dgK, card_vset_filter_eq_dgK]
      have ht : i / M < ℓ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
      exact dg_J_cls hO (hf (i / M) ht) (optS_sub hN (hoptm _)) (divisible_optS (hoptm _)) x
        _ _ hj hj')
    hk hθ₂ hρ (by unfold AbK at hroom₂; exact hroom₂)
  -- indices
  have hdm : ∀ t u, u < M → (t * M + u) / M = t ∧ (t * M + u) % M = u := by
    intro t u hu
    rw [Nat.add_comm (t * M) u]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt hu, Nat.zero_add]
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  have hidx : ∀ t < ℓ, ∀ u < M, t * M + u < ℓ * M := by
    intro t ht u hu
    calc t * M + u < t * M + M := by omega
      _ = (t + 1) * M := (Nat.succ_mul t M).symm
      _ ≤ ℓ * M := Nat.mul_le_mul_right _ ht
  have hHabst : ∀ t u, u < M →
      Hab (t * M + u) = (Th (optS N (opt u))).image (Sym2.map (f t)) := by
    intro t u hu
    simp only [hHab, (hdm t u hu).1, (hdm t u hu).2]
  have hAU : ∀ i < ℓ * M, Disjoint (A i) U := fun i hi =>
    disjoint_left.2 fun e he heU => (mem_edgeFinset_delEdges (hAG i hi he)).2 heU
  have hAsep : ∀ i < ℓ * M, ∀ x y, s(x, y) ∈ A i → ¬ ∃ a < k, x ∈ P a ∧ y ∈ P a := by
    intro i hi x y h
    have := (mem_edgeFinset_delEdges (hAG i hi h)).1
    exact (SimpleGraph.mem_edgeFinset.1 this).2
  have hJU : ∀ t < ℓ, J t ⊆ U := fun t ht => subset_biUnion_of_mem J (mem_range.2 ht)
  -- the units
  set AA : ℕ → Finset (Sym2 W) := fun t => (range M).biUnion fun u => A (t * M + u) with hAA
  set Q : ℕ → Finset (Sym2 W) := fun t => J t ∪ AA t with hQ
  have hAAd : ∀ t < ℓ, ∀ t' < ℓ, ∀ u < M, ∀ u' < M, (t, u) ≠ (t', u') →
      Disjoint (A (t * M + u)) (A (t' * M + u')) := by
    intro t ht t' ht' u hu u' hu' hne
    refine hAdd _ (hidx t ht u hu) _ (hidx t' ht' u' hu') fun h => hne ?_
    obtain ⟨h1, h2⟩ := idx_inj hu hu' h
    rw [h1, h2]
  have hJAA : ∀ t < ℓ, ∀ t' < ℓ, Disjoint (J t) (AA t') := by
    intro t ht t' ht'
    rw [disjoint_biUnion_right]
    intro u hu
    exact ((hAU _ (hidx t' ht' u (mem_range.1 hu))).mono_right (hJU t ht)).symm
  have hQd : ∀ t < ℓ, ∀ t' < ℓ, t ≠ t' → Disjoint (Q t) (Q t') := by
    intro t ht t' ht' hne
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hfd t ht t' ht' hne, hJAA t ht t' ht'⟩,
      disjoint_union_right.2 ⟨(hJAA t' ht' t ht).symm, ?_⟩⟩
    rw [disjoint_biUnion_left]
    intro u hu
    rw [disjoint_biUnion_right]
    intro u' hu'
    exact hAAd t ht t' ht' u (mem_range.1 hu) u' (mem_range.1 hu')
      fun h => hne (congrArg Prod.fst h)
  have hunit : ∀ t < ℓ, ∀ (K : Finset (Sym2 W)), K ⊆ J t → ∀ u₀ < M,
      HasKDecomp (s + 2) (A (t * M + u₀) ∪ K) → HasKDecomp (s + 2) (K ∪ AA t) := by
    intro t ht K hK u₀ hu₀ hdec
    exact hasKDecomp_unit hu₀ (fun u hu => hAd _ (hidx t ht u hu))
      (fun u hu u' hu' hne => hAAd t ht t ht u hu u' hu' fun h => hne (congrArg Prod.snd h))
      (fun u hu => ((hAU _ (hidx t ht u hu)).mono_right ((hK.trans (hJU t ht)))).symm) hdec
  have hQdec : ∀ t < ℓ, HasKDecomp (s + 2) (Q t) := by
    intro t ht
    refine hunit t ht (J t) le_rfl 0 hMpos ?_
    have := hAHd _ (hidx t ht 0 hMpos)
    rwa [hHabst t 0 hMpos] at this
  refine ⟨(range ℓ).biUnion Q, ?_, HasKDecomp.biUnion (fun t ht => hQdec t (mem_range.1 ht))
    (fun t ht t' ht' hne => hQd t (mem_range.1 (mem_coe.1 ht)) t' (mem_range.1 (mem_coe.1 ht'))
      hne), fun x => ?_, ?_, ?_⟩
  · -- inside `G`
    intro e he
    obtain ⟨t, ht, he⟩ := mem_biUnion.1 he
    rcases mem_union.1 he with he | he
    · exact hfG t (mem_range.1 ht) he
    · obtain ⟨u, hu, he⟩ := mem_biUnion.1 he
      have := (mem_edgeFinset_delEdges (hAG _ (hidx t (mem_range.1 ht) u (mem_range.1 hu))
        he)).1
      induction e using Sym2.ind with
      | _ a b => exact SimpleGraph.mem_edgeFinset.2 (SimpleGraph.mem_edgeFinset.1 this).1
  · -- the maximum degree
    have hsub : (range ℓ).biUnion Q ⊆ U ∪ (range (ℓ * M)).biUnion A := by
      intro e he
      obtain ⟨t, ht, he⟩ := mem_biUnion.1 he
      rcases mem_union.1 he with he | he
      · exact mem_union_left _ (hJU t (mem_range.1 ht) he)
      · obtain ⟨u, hu, he⟩ := mem_biUnion.1 he
        exact mem_union_right _ (mem_biUnion.2 ⟨_, mem_range.2
          (hidx t (mem_range.1 ht) u (mem_range.1 hu)), he⟩)
    refine (edeg_mono hsub x).trans ((edeg_union_le _ _ x).trans
      ((Nat.add_le_add (hfdeg x) (hAdeg x)).trans ?_))
    unfold ΔeK AbK Δ₁K
    exact le_rfl
  · -- local balance
    intro i hi x hx j j' hj hj'
    have hpd : ((range ℓ : Finset ℕ) : Set ℕ).PairwiseDisjoint Q := fun t ht t' ht' hne =>
      hQd t (mem_range.1 (mem_coe.1 ht)) t' (mem_range.1 (mem_coe.1 ht')) hne
    have hAA0 : ∀ t < ℓ, ∀ jj, dg (AA t) x (Vortex.cls part (P i) jj) = 0 := by
      intro t ht jj
      refine card_eq_zero.2 (eq_empty_of_forall_notMem fun y hy => ?_)
      obtain ⟨hyT, hxy⟩ := mem_nbIn.1 hy
      obtain ⟨u, hu, hxy⟩ := mem_biUnion.1 hxy
      exact hAsep _ (hidx t ht u (mem_range.1 hu)) x y hxy
        ⟨i, hi, hx, Vortex.cls_subset _ _ _ hyT⟩
    have hQJ : ∀ t < ℓ, ∀ jj, dg (Q t) x (Vortex.cls part (P i) jj) =
        dg (J t) x (Vortex.cls part (P i) jj) := by
      intro t ht jj
      rw [dg_union (hJAA t ht t ht), hAA0 t ht jj, Nat.add_zero]
    have hNv : ∀ w u : KV k s, w.2 ≠ u.2 → (mult S₀).val w u = N := by
      intro w u hwu
      rw [val_mult_bl, val_NcstK_sub hwu]
      simp [MGK.val]
    have hxc : x ∈ cellK part P ((⟨i, hi⟩ : Fin k), part x) := mem_filter.2 ⟨hx, rfl⟩
    rw [dg_biUnion hpd, dg_biUnion hpd]
    refine sum_congr rfl fun t ht => ?_
    rw [hQJ t (mem_range.1 ht), hQJ t (mem_range.1 ht)]
    exact dg_J_cell hO (hf t (mem_range.1 ht)) hcell le_rfl hNv x hxc j j' hj hj'
  · -- edge balancing
    intro H D hHB hdivH hP2 hℓ
    have hHJ : ∀ t < ℓ, Disjoint H (J t) := fun t ht =>
      hHB.mono_right (subset_biUnion_of_mem Q (mem_range.2 ht) |>.trans' subset_union_left)
    obtain ⟨ℓ', hℓ', I, hIrr, g, hg⟩ := edge_balance_count hs part P hN hcell f hf hfd H hHJ
      hcover hdisjP hdivH hcm hP2 hℓ
    have hIN : ∀ t < ℓ', I t ≤ NcstK k s N := fun t ht => hN _ (hIrr t ht)
    set Y : ℕ → Finset (Sym2 W) := fun t => (Th (bl (I t) (NcstK k s N))).image (Sym2.map (f t))
      with hY
    set X : ℕ → Finset (Sym2 W) := fun t => (Th (bl 0 (I t))).image (Sym2.map (f t)) with hX
    have hYJ : ∀ t, Y t ⊆ J t := fun t =>
      image_subset_image (Th_mono (bl_mono (fun _ => Nat.zero_le _) le_rfl))
    have hXY : ∀ t < ℓ', J t = X t ∪ Y t ∧ Disjoint (X t) (Y t) := by
      intro t ht
      refine ⟨?_, ?_⟩
      · simp only [hJ, hX, hY, hS₀]
        rw [← image_union, ← Th_union, bl_union (lo := (0 : MGK k s)) (fun _ => Nat.zero_le _)
          (hIN t ht)]
      · exact disjoint_image_of_injOn (hf t (by omega)).inj
          (Th_mono (bl_mono le_rfl (hIN t ht)))
          (Th_mono (bl_mono (fun _ => Nat.zero_le _) le_rfl)) (Th_disjoint bl_disjoint)
    obtain ⟨hsub, hdec⟩ := hasKDecomp_sdiff_units hℓ' Q Y hQd
      (fun t ht => (hYJ t).trans subset_union_left) hQdec (fun t ht => by
        have ht' : t < ℓ := by omega
        obtain ⟨hJXY, hXYd⟩ := hXY t ht
        have hset : Q t \ Y t = X t ∪ AA t := by
          ext e
          simp only [hQ, mem_sdiff, mem_union]
          constructor
          · rintro ⟨h | h, hY'⟩
            · rw [hJXY] at h
              rcases mem_union.1 h with h | h
              · exact Or.inl h
              · exact absurd h hY'
            · exact Or.inr h
          · rintro (h | h)
            · exact ⟨Or.inl (hJXY ▸ mem_union_left _ h), disjoint_left.1 hXYd h⟩
            · refine ⟨Or.inr h, fun hY' => ?_⟩
              exact disjoint_left.1 (hJAA t ht' t ht') (hYJ t hY') h
        rw [hset]
        obtain ⟨tI, htI, hoI⟩ := exists_optL (mem_IrrK.2 (hIrr t ht))
        refine hunit t ht' (X t) (hJXY ▸ subset_union_left) tI htI ?_
        have := hAHd _ (hidx t ht' tI htI)
        rwa [hHabst t tI htI, show opt tI = some (I t) from hoI] at this)
    exact ⟨_, hsub, hdec, g, hg⟩

end ThK

end BKLOTGen.Bal
