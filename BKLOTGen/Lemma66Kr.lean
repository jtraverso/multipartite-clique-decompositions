/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOTGen.AbsorberKrSize
public import BKLOTGen.KrHost
public import BKLOT.Relabel
public import BKLOT.AbsTriImage

/-!
# Lemma 6.6 for `K_r`: many edge-disjoint absorbers in a dense `r`-partite graph

An `r`-partite `K_r`-divisible edge set `H` of a host on a type `W` is relabelled onto `ℕ` by an
enumeration of its vertices (`relabelK`, using `BKLOT.enc`/`BKLOT.dec`); its abstract absorber
(Lemma 6.5, `KEInput.lemma65`) is `r`-partite for `clsA`, rooted at `H`, has back-degeneracy at most
`2 (r - 1)` and at most `absBoundK t k k² k²` vertices. All the absorbers are embedded at once by
the greedy embedding of many gadgets (`BKLOT.exists_many_embeddings`) into the augmented graph
`augR G part`, whose common neighbourhoods are large when every vertex misses at most `s`
vertices of every other part (`card_common_augR`). The images lie in `G`
(`image_subset_edgeFinset`) and their `K_r`-decompositions are transported
(`HasKDecomp.image_of_injOn`).

Compared with the article (density `1 - 1/(r+1) + ε`, via the multipartite Hajnal–Szemerédi
theorem inside Lemma 6.1), the room condition here needs `n - 2 (r-1) s` to exceed a constant
times the number of absorbers, i.e. density `1 - c` with `c < 1/(2(r-1))`.
-/

@[expose] public section

open Finset BKLOT

namespace BKLOTGen

variable {W : Type*} [DecidableEq W]

/-- An edge set relabelled onto `ℕ`, with the classes of its vertices. -/
noncomputable def relabelK {t : ℕ} (H : Finset (Sym2 W)) (w₀ : W) (part : W → Fin (t + 1)) :
    KEInput t :=
  ⟨H.image (Sym2.map (enc H)), fun i => part (dec H w₀ i), #(vset H)⟩

variable {t : ℕ} {H : Finset (Sym2 W)} {w₀ : W} {part : W → Fin (t + 1)}

lemma mem_relabelK_G {f : Sym2 ℕ} :
    f ∈ (relabelK H w₀ part).G ↔ ∃ x ∈ vset H, ∃ y ∈ vset H, s(x, y) ∈ H ∧
      f = s(enc H x, enc H y) := by
  change f ∈ H.image (Sym2.map (enc H)) ↔ _
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_image.1 h
    induction e using Sym2.ind with
    | _ p q =>
      exact ⟨p, vert_mem he (Sym2.mem_mk_left _ _), q, vert_mem he (Sym2.mem_mk_right _ _), he,
        rfl⟩
  · rintro ⟨x, -, y, -, h, rfl⟩
    exact mem_image.2 ⟨_, h, rfl⟩

lemma mk_enc_memK {x y : W} (hx : x ∈ vset H) (hy : y ∈ vset H) :
    s(enc H x, enc H y) ∈ (relabelK H w₀ part).G ↔ s(x, y) ∈ H := by
  rw [mem_relabelK_G]
  constructor
  · rintro ⟨p, hp, q, hq, hpq, h⟩
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rwa [enc_inj hx hp h1, enc_inj hy hq h2]
    · rwa [enc_inj hx hq h1, enc_inj hy hp h2, Sym2.eq_swap]
  · intro h
    exact ⟨x, hx, y, hy, h, rfl⟩

lemma supp_relabelK : supp (relabelK H w₀ part).G = (vset H).image (enc H) := by
  ext i
  simp only [mem_supp, mem_image]
  constructor
  · rintro ⟨f, hf, hif⟩
    obtain ⟨x, hx, y, hy, -, rfl⟩ := mem_relabelK_G.1 hf
    rcases Sym2.mem_iff.1 hif with rfl | rfl
    · exact ⟨x, hx, rfl⟩
    · exact ⟨y, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨e, he, hxe⟩ := mem_vset.1 hx
    induction e using Sym2.ind with
    | _ p q =>
      have hp := vert_mem he (Sym2.mem_mk_left _ _)
      have hq := vert_mem he (Sym2.mem_mk_right _ _)
      refine ⟨_, (mk_enc_memK (w₀ := w₀) (part := part) hp hq).2 he, ?_⟩
      rcases Sym2.mem_iff.1 hxe with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _

lemma relabelK_c {x : W} (hx : x ∈ vset H) : (relabelK H w₀ part).c (enc H x) = part x := by
  change part (dec H w₀ (enc H x)) = part x
  rw [dec_enc w₀ hx]

/-- The image of the relabelled edges under `dec` is `H`. -/
lemma image_relabelK : (relabelK H w₀ part).G.image (Sym2.map (dec H w₀)) = H := by
  change (H.image (Sym2.map (enc H))).image (Sym2.map (dec H w₀)) = H
  rw [image_image]
  refine (image_congr fun e he => ?_).trans image_id
  induction e using Sym2.ind with
  | _ p q =>
    simp only [Function.comp_apply, Sym2.map_mk, id]
    rw [dec_enc w₀ (vert_mem he (Sym2.mem_mk_left _ _)),
      dec_enc w₀ (vert_mem he (Sym2.mem_mk_right _ _))]

/-- **An `r`-partite `K_r`-divisible edge set relabels to a valid expansion input.** -/
theorem relabelK_valid (hcross : ∀ x y, s(x, y) ∈ H → part x ≠ part y)
    (hdiv : ∀ x ∈ vset H, ∀ j j', j ≠ part x → j' ≠ part x →
      #((vset H).filter fun y => s(x, y) ∈ H ∧ part y = j) =
        #((vset H).filter fun y => s(x, y) ∈ H ∧ part y = j')) :
    (relabelK H w₀ part).KValid where
  lt_β := fun e he v hv => by
    obtain ⟨x, hx, y, hy, -, rfl⟩ := mem_relabelK_G.1 he
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact enc_lt hx
    · exact enc_lt hy
  cross := fun i j h => by
    obtain ⟨x, hx, y, hy, hxy, he⟩ := mem_relabelK_G.1 h
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [relabelK_c hx, relabelK_c hy]
      exact hcross x y hxy
    · rw [relabelK_c hx, relabelK_c hy]
      exact (hcross x y hxy).symm
  div := fun i hi j j' hj hj' => by
    rw [card_edges_cls hj, card_edges_cls hj']
    have hi' := hi
    rw [supp_relabelK] at hi'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hi'
    rw [relabelK_c hx] at hj hj'
    have key : ∀ l : Fin (t + 1), (supp (relabelK H w₀ part).G).filter
        (fun y => s(enc H x, y) ∈ (relabelK H w₀ part).G ∧ (relabelK H w₀ part).c y = l) =
        ((vset H).filter fun y => s(x, y) ∈ H ∧ part y = l).image (enc H) := by
      intro l
      rw [supp_relabelK, filter_image]
      congr 1
      refine filter_congr fun y hy => ?_

      rw [mk_enc_memK hx hy, relabelK_c hy]
    rw [key j, key j', card_image_of_injOn (fun a ha b hb h => enc_inj (mem_filter.1 ha).1
      (mem_filter.1 hb).1 h), card_image_of_injOn (fun a ha b hb h => enc_inj
      (mem_filter.1 ha).1 (mem_filter.1 hb).1 h)]
    exact hdiv x hx j j' hj hj'

variable [Fintype W]

/-- **One embedded absorber.** -/
theorem embedded_absorberK {G : SimpleGraph W} [DecidableRel G.Adj] {J : KEInput t} (ht : 2 ≤ t)
    (hv : J.KValid) {idx : Sym2 ℕ → ℕ} (hM : J.JH.KMValid J.MA idx) {r f : ℕ → W}
    (hr_inj : ∀ u < J.β, ∀ v < J.β, r u = r v → u = v)
    (hr_cls : ∀ u < J.β, part (r u) = J.c u)
    (hroot : ∀ v, v < J.β → f v = r v)
    (hlab : ∀ v ∈ supp (J.absorber idx), J.β ≤ v →
      f v ∈ (univ.filter fun w => part w = J.clsA idx v) \ (range J.β).image r)
    (hinj : ∀ u ∈ supp (J.absorber idx), ∀ v ∈ supp (J.absorber idx), f u = f v → u = v)
    (hedge : ∀ e ∈ J.absorber idx, Sym2.map f e ∈ (augR G part).edgeFinset) :
    (J.absorber idx).image (Sym2.map f) ⊆ G.edgeFinset ∧
      Disjoint ((J.absorber idx).image (Sym2.map f)) (J.G.image (Sym2.map r)) ∧
      HasKDecomp (t + 1) ((J.absorber idx).image (Sym2.map f)) ∧
      HasKDecomp (t + 1) ((J.absorber idx).image (Sym2.map f) ∪ J.G.image (Sym2.map r)) := by
  have hA := KEInput.lemma65 hv hM ht
  have part_f : ∀ u ∈ supp (J.absorber idx), part (f u) = J.clsA idx u := by
    intro u hu
    by_cases hub : u < J.β
    · rw [hroot u hub, hr_cls u hub, KEInput.clsA_lt_β hub]
    · exact (mem_filter.1 (mem_sdiff.1 (hlab u hu (not_lt.1 hub))).1).2
  have key : ∀ x, (∃ e ∈ J.absorber idx ∪ J.G, x ∈ e) → x < J.β ∨ x ∈ supp (J.absorber idx) := by
    rintro x ⟨e, he, hxe⟩
    rcases mem_union.1 he with he | he
    · exact Or.inr (mem_supp.2 ⟨e, he, hxe⟩)
    · exact Or.inl (KEInput.G_lt hv he hxe)
  have cross : ∀ {u v}, u < J.β → v ∈ supp (J.absorber idx) → J.β ≤ v → f u ≠ f v := by
    intro u v hu hv' hbv h
    have := hlab v hv' hbv
    rw [← h, hroot u hu] at this
    exact (mem_sdiff.1 this).2 (mem_image.2 ⟨u, mem_range.2 hu, rfl⟩)
  have injU : Set.InjOn f {x | ∃ e ∈ J.absorber idx ∪ J.G, x ∈ e} := by
    intro u hu v hv' huv
    rcases lt_or_ge u J.β with hu' | hu' <;> rcases lt_or_ge v J.β with hv'' | hv''
    · rw [hroot u hu', hroot v hv''] at huv
      exact hr_inj u hu' v hv'' huv
    · exact absurd huv (cross hu' ((key v hv').resolve_left (not_lt.2 hv'')) hv'')
    · exact absurd huv.symm (cross hv'' ((key u hu).resolve_left (not_lt.2 hu')) hu')
    · exact hinj u ((key u hu).resolve_left (not_lt.2 hu')) v
        ((key v hv').resolve_left (not_lt.2 hv'')) huv
  have injA : Set.InjOn f {x | ∃ e ∈ J.absorber idx, x ∈ e} :=
    injU.mono fun x hx => by
      obtain ⟨e, he, hx⟩ := hx
      exact ⟨e, mem_union_left _ he, hx⟩
  have imgG : J.G.image (Sym2.map r) = J.G.image (Sym2.map f) := by
    refine image_congr fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.map_mk]
      rw [hroot u (KEInput.G_lt hv he (Sym2.mem_mk_left _ _)),
        hroot v (KEInput.G_lt hv he (Sym2.mem_mk_right _ _))]
  refine ⟨image_subset_edgeFinset (cl := J.clsA idx)
    (fun u v h => KEInput.cross_absorber ht hv hM h) part_f hedge, ?_,
    hA.2.1.image_of_injOn (by omega) injA, ?_⟩
  · rw [imgG]
    refine disjoint_left.2 fun e' ha hg => ?_
    obtain ⟨a, haA, rfl⟩ := mem_image.1 ha
    obtain ⟨b, hb, hba⟩ := mem_image.1 hg
    have := map_eq_of_injOn injU (mem_union_right _ hb) (mem_union_left _ haA) hba
    subst this
    exact disjoint_left.1 hA.1 haA hb
  · rw [imgG, ← image_union]
    exact hA.2.2.image_of_injOn (by omega) injU

/-- **Lemma 6.6 for `K_r`.** In an `r`-partite graph `G` (`r = t + 1 ≥ 3`) with parts of size `n`
in which every vertex misses at most `s` vertices of each other part, any `m` `r`-partite
`K_r`-divisible edge sets `Hᵢ` with at most `k` vertices each have edge-disjoint absorbers
`Aᵢ ⊆ G`: `Aᵢ` is edge-disjoint from `Hᵢ` and both `Aᵢ` and `Aᵢ ∪ Hᵢ` have `K_r`-decompositions.
Moreover every vertex meets at most `θ + B + m B` edges of the absorbers, `B = absBoundK t k k² k²`,
provided `n - 2 t s - 2 t - k` exceeds `2 t (θ + B + m B) + 2 m B² / θ + B`. -/
theorem exists_absorbers_Kr (ht : 2 ≤ t) (G : SimpleGraph W) [DecidableRel G.Adj]
    (part : W → Fin (t + 1)) {n s m k θ : ℕ} (w₀ : W)
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n)
    (hnon : ∀ x (i : Fin (t + 1)), i ≠ part x →
      #(univ.filter fun w => part w = i ∧ ¬ G.Adj x w) ≤ s)
    (H : ℕ → Finset (Sym2 W))
    (hcross : ∀ i < m, ∀ x y, s(x, y) ∈ H i → part x ≠ part y)
    (hdiv : ∀ i < m, ∀ x ∈ vset (H i), ∀ j j', j ≠ part x → j' ≠ part x →
      #((vset (H i)).filter fun y => s(x, y) ∈ H i ∧ part y = j) =
        #((vset (H i)).filter fun y => s(x, y) ∈ H i ∧ part y = j'))
    (hk : ∀ i < m, #(vset (H i)) ≤ k) (hθ : 0 < θ)
    (hroom : 2 * t * (θ + absBoundK t k (k ^ 2) (k ^ 2) + m * absBoundK t k (k ^ 2) (k ^ 2)) +
      2 * m * absBoundK t k (k ^ 2) (k ^ 2) ^ 2 / θ + absBoundK t k (k ^ 2) (k ^ 2) <
        n - 2 * t * s - 2 * t - k) :
    ∃ A : ℕ → Finset (Sym2 W),
      (∀ i < m, A i ⊆ G.edgeFinset) ∧ (∀ i < m, Disjoint (A i) (H i)) ∧
      (∀ i < m, HasKDecomp (t + 1) (A i)) ∧ (∀ i < m, HasKDecomp (t + 1) (A i ∪ H i)) ∧
      (∀ i < m, ∀ j < m, i ≠ j → Disjoint (A i) (A j)) ∧
      ∀ x, edeg ((range m).biUnion A) x ≤
        θ + absBoundK t k (k ^ 2) (k ^ 2) + m * absBoundK t k (k ^ 2) (k ^ 2) := by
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
  obtain ⟨f, hemb, hdisj, hdeg⟩ := exists_many_embeddings (augR G part) (d := 2 * t)
    (B := absBoundK t k (k ^ 2) (k ^ 2)) (ρ := m) (m := m) hθ g
    (fun i hi => KEInput.natDegen_absorber ht (hJ i hi) (hM i hi))
    (fun i hi e he => KEInput.absorber_loopless ht (hJ i hi) (hM i hi) he)
    (fun i hi => KEInput.touches_absorber ht (hJ i hi) (hM i hi))
    (fun i hi u _ v _ hu hv h => dec_inj w₀ hu hv h) hB
    (fun x => (card_filter_le _ _).trans (card_range m).le)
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

end BKLOTGen
