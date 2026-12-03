/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.Lemma66Kr
public import BKLOTGen.VortexPart
public import BKLOT.EmbeddingMany

/-!
# Lemma 6.6 for `K_r` with few absorbers through each vertex

`exists_absorbers_Kr` bounds the degree of the union of the absorbers by `θ + B + m B`, which is
useless for the `Θ(n²)` absorbers of the balancing graph. As in the `r = 3` entry
(`BKLOT.exists_absorbers_rho`), the root count of the greedy embedding is the number of graphs
`Hᵢ` through a vertex, so the degree is at most `θ + B + ρ B` when every vertex lies in at most `ρ`
of the `Hᵢ` (`exists_absorbers_Kr_rho`).

Also: common neighbourhoods inside a set of one class in the augmented graph
(`card_common_augR_cell`) and the class degree of an edge set via its vertex set
(`card_vset_filter_eq_dgK`).
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Lemma 6.6 for `K_r`, root-count form.** -/
theorem exists_absorbers_Kr_rho {t : ℕ} (ht : 2 ≤ t) (G : SimpleGraph W) [DecidableRel G.Adj]
    (part : W → Fin (t + 1)) {n s m k θ ρ : ℕ} (w₀ : W)
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n)
    (hnon : ∀ x (i : Fin (t + 1)), i ≠ part x →
      #(univ.filter fun w => part w = i ∧ ¬ G.Adj x w) ≤ s)
    (H : ℕ → Finset (Sym2 W))
    (hcross : ∀ i < m, ∀ x y, s(x, y) ∈ H i → part x ≠ part y)
    (hdiv : ∀ i < m, ∀ x ∈ vset (H i), ∀ j j', j ≠ part x → j' ≠ part x →
      #((vset (H i)).filter fun y => s(x, y) ∈ H i ∧ part y = j) =
        #((vset (H i)).filter fun y => s(x, y) ∈ H i ∧ part y = j'))
    (hk : ∀ i < m, #(vset (H i)) ≤ k) (hθ : 0 < θ)
    (hρ : ∀ x, #((range m).filter fun i => x ∈ vset (H i)) ≤ ρ)
    (hroom : 2 * t * (θ + absBoundK t k (k ^ 2) (k ^ 2) + ρ * absBoundK t k (k ^ 2) (k ^ 2)) +
      2 * m * absBoundK t k (k ^ 2) (k ^ 2) ^ 2 / θ + absBoundK t k (k ^ 2) (k ^ 2) <
        n - 2 * t * s - 2 * t - k) :
    ∃ A : ℕ → Finset (Sym2 W),
      (∀ i < m, A i ⊆ G.edgeFinset) ∧ (∀ i < m, Disjoint (A i) (H i)) ∧
      (∀ i < m, HasKDecomp (t + 1) (A i)) ∧ (∀ i < m, HasKDecomp (t + 1) (A i ∪ H i)) ∧
      (∀ i < m, ∀ j < m, i ≠ j → Disjoint (A i) (A j)) ∧
      ∀ x, edeg ((range m).biUnion A) x ≤
        θ + absBoundK t k (k ^ 2) (k ^ 2) + ρ * absBoundK t k (k ^ 2) (k ^ 2) := by
  classical
  have hJ : ∀ i < m, (relabelK (H i) w₀ part).KValid := fun i hi =>
    relabelK_valid (hcross i hi) (hdiv i hi)
  have hex : ∀ i, ∃ idx : Sym2 ℕ → ℕ, i < m →
      (relabelK (H i) w₀ part).JH.KMValid (relabelK (H i) w₀ part).MA idx := by
    intro i
    by_cases hi : i < m
    · obtain ⟨idx, hM⟩ := KEInput.exists_JH_idx (hJ i hi) (by omega)
      exact ⟨idx, fun _ => hM⟩
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose idx hM using hex
  let g : ℕ → Gadget W := fun i =>
    ⟨(relabelK (H i) w₀ part).absorber (idx i), #(vset (H i)), dec (H i) w₀,
      fun v => (univ.filter fun w => part w = (relabelK (H i) w₀ part).clsA (idx i) v) \
        (range #(vset (H i))).image (dec (H i) w₀)⟩
  have hX : ∀ i < m, #((range #(vset (H i))).image (dec (H i) w₀)) ≤ k := fun i hi =>
    card_image_le.trans ((card_range _).le.trans (hk i hi))
  have hB : ∀ i < m, #(supp (g i).A) ≤ absBoundK t k (k ^ 2) (k ^ 2) := by
    intro i hi
    have hsupp : #(supp (relabelK (H i) w₀ part).G) ≤ k := by
      rw [supp_relabelK]
      exact card_image_le.trans (hk i hi)
    have hG : #(relabelK (H i) w₀ part).G ≤ k ^ 2 :=
      (card_le_supp_sq _).trans (Nat.pow_le_pow_left hsupp 2)
    exact (KEInput.card_supp_absorber ht (hJ i hi) (hM i hi)).trans
      (absBoundK_mono (hk i hi) ((KEInput.hA_le _).trans hG) hG)
  have hroot : ∀ x, rootCount g m x ≤ ρ := by
    intro x
    refine (card_le_card fun i hi => ?_).trans (hρ x)
    obtain ⟨hi, hx⟩ := mem_filter.1 hi
    refine mem_filter.2 ⟨hi, ?_⟩
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    exact dec_mem w₀ (mem_filter.1 hv).2
  obtain ⟨f, hemb, hdisj, hdeg⟩ := exists_many_embeddings (augR G part) (d := 2 * t)
    (B := absBoundK t k (k ^ 2) (k ^ 2)) (ρ := ρ) (m := m) hθ g
    (fun i hi => KEInput.natDegen_absorber ht (hJ i hi) (hM i hi))
    (fun i hi e he => KEInput.absorber_loopless ht (hJ i hi) (hM i hi) he)
    (fun i hi => KEInput.touches_absorber ht (hJ i hi) (hM i hi))
    (fun i hi u _ v _ hu hv h => dec_inj w₀ hu hv h) hB hroot
    (fun i hi v _ _ S hS => hroom.trans_le ((Nat.sub_le_sub_left (hX i hi) _).trans
      (card_common_augR G part hpart hnon S _ hS _)))
  have emb : ∀ i < m, _ := fun i hi =>
    embedded_absorberK (G := G) ht (hJ i hi) (hM i hi) (r := dec (H i) w₀) (f := f i)
      (fun u hu v hv h => dec_inj w₀ hu hv h) (fun u _ => rfl) (hemb i hi).1 (hemb i hi).2.1
      (hemb i hi).2.2.1 (hemb i hi).2.2.2
  refine ⟨fun i => (g i).A.image (Sym2.map (f i)), fun i hi => (emb i hi).1, fun i hi => ?_,
    fun i hi => (emb i hi).2.2.1, fun i hi => ?_, hdisj, hdeg⟩
  · have := (emb i hi).2.1
    rwa [image_relabelK] at this
  · have := (emb i hi).2.2.2
    rwa [image_relabelK] at this

/-- Common neighbourhoods inside a set of one class, in the augmented graph. -/
theorem card_common_augR_cell {r : ℕ} (G : SimpleGraph W) [DecidableRel G.Adj]
    (part : W → Fin r) {T : Finset W} {j : Fin r} (hT : ∀ w ∈ T, part w = j) {σ : ℕ}
    (hσ : ∀ x, part x ≠ j → #(T.filter fun w => ¬ G.Adj x w) ≤ σ) (S : Finset W) :
    #T ≤ #(commonNbrs (augR G part) S ∩ T) + #S * (σ + 1) := by
  classical
  have hsub : T ⊆ (commonNbrs (augR G part) S ∩ T) ∪
      S.biUnion fun x => T.filter fun w => ¬ (augR G part).Adj x w := by
    intro w hw
    by_cases h : ∀ x ∈ S, (augR G part).Adj x w
    · exact mem_union_left _ (mem_inter.2 ⟨by simpa [commonNbrs] using h, hw⟩)
    · push Not at h
      obtain ⟨x, hx, hxw⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨hw, hxw⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ?_
  calc ∑ x ∈ S, #(T.filter fun w => ¬ (augR G part).Adj x w) ≤ ∑ _x ∈ S, (σ + 1) := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : part x = j
        · refine (card_le_card (s := T.filter fun w => ¬ (augR G part).Adj x w)
            (t := {x}) fun w hw => ?_).trans (by simp)
          obtain ⟨hwT, hw⟩ := mem_filter.1 hw
          rw [mem_singleton]
          by_contra hne
          exact hw (Or.inr ⟨Ne.symm hne, hx.trans (hT w hwT).symm⟩)
        · refine (card_le_card fun w hw => ?_).trans ((hσ x hx).trans (Nat.le_succ σ))
          obtain ⟨hwT, hw⟩ := mem_filter.1 hw
          exact mem_filter.2 ⟨hwT, fun h => hw (Or.inl h)⟩
    _ = #S * (σ + 1) := by rw [sum_const, smul_eq_mul]

theorem card_vset_filter_eq_dgK {r : ℕ} (X : Finset (Sym2 W)) (part : W → Fin r) (x : W)
    (j : Fin r) :
    #((vset X).filter fun y => s(x, y) ∈ X ∧ part y = j) = dg X x (Vortex.cls part univ j) := by
  unfold dg nbIn Vortex.cls
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩; exact ⟨vert_mem h1 (Sym2.mem_mk_right _ _), h1, h2⟩

end BKLOTGen
