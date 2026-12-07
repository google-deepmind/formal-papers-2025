module

/-
Source paper attribution (adapted work):
  Adapted (AI-generated Lean 4 formalization) from: Xiangge Liu, Yong Lu, Caili Jia, Qiannan
  Zhou, Yue Cui, "Distance signless Laplacian spectral radius and tough graphs involving
  minimun degree", arXiv:2504.07501, https://arxiv.org/abs/2504.07501v2. Public domain dedication
  under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
  warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
  formalized in Lean 4; no endorsement by the original authors is implied. See
  README.md.
-/

public import Papers.arxiv_2504_07501.Defs

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Distance Signless Laplacian Spectral Lemmas for `arXiv:2504.07501`

Establishes the spectral comparison and lower-bound lemmas for the distance signless Laplacian
spectral radius and equitable quotient matrices used across `arXiv:2504.07501`, proved under
standard Lean axioms:
1. Spanning-subgraph reverse monotonicity, strict edge-addition/deletion monotonicity, and the
   separated-partition spanning-supergraph bridge to `SimpleGraph.joinCliqueUnion`.
2. Equality of spectral radii for nonnegative matrices and their equitable quotient matrices,
   together with characteristic-polynomial root comparison criteria for symmetric nonnegative
   matrices.
3. The Wiener index lower bound `4 * W(G) / n ≤ η₁(G)` with equality if and only if `G` is
   transmission-regular, and the derived edge-count lower bound `4 * (n - 1) - 4 * m / n ≤ η₁(G)`.
4. The complete-graph minimum `η₁(K_n) = 2 * n - 2 ≤ η₁(G)` for connected graphs of order `n ≥ 2`
   with equality if and only if `G = K_n`.

## Main declarations
- `Papers.arxiv_2504_07501.distSignlessLapSpectralRadius_anti_of_le`,
  `distSignlessLapSpectralRadius_lt_of_lt`, `distSignlessLapSpectralRadius_eq_iff_eq_of_le`,
  `distSignlessLapSpectralRadius_lt_deleteEdges_singleton`: spanning-subgraph and edge-deletion
  monotonicity of `SimpleGraph.distSignlessLapSpectralRadius`.
- `distSignlessLapSpectralRadius_joinCliqueUnion_le_of_isSeparatedComplementPartition`,
  `distSignlessLapSpectralRadius_eq_joinCliqueUnion_iff_of_isSeparatedComplementPartition`:
  spectral comparison between a connected graph and the clique-union join induced by a separated
  complement partition.
- `Papers.arxiv_2504_07501.realSpectralRadius_eq_of_isEquitablePartition`,
  `isGreatest_isRoot_charpoly_realSpectralRadius`,
  `lt_realSpectralRadius_of_charpoly_eval_lt_zero`,
  `lt_distSignlessLapSpectralRadius_of_charpoly_eval_lt_zero`: Perron–Frobenius equitable quotient
  spectral radius identity and characteristic-polynomial root bounds.
- `Papers.arxiv_2504_07501.four_mul_wienerIndex_div_le_distSignlessLapSpectralRadius`,
  `distSignlessLapSpectralRadius_eq_four_mul_wienerIndex_div_iff`,
  `four_mul_sub_four_mul_card_edgeFinset_div_le_distSignlessLapSpectralRadius`: Wiener index and
  edge-count lower bounds with transmission-regularity characterization.
- `Papers.arxiv_2504_07501.two_mul_card_sub_two_le_distSignlessLapSpectralRadius`,
  `distSignlessLapSpectralRadius_eq_two_mul_card_sub_two_iff`,
  `distSignlessLapSpectralRadius_eq_two_mul_card_sub_two_iff_iso`: complete-graph minimum and
  rigidity of `SimpleGraph.distSignlessLapSpectralRadius`.

## Source correspondence
- `arXiv:2504.07501v2` (`lu.tex`):
  - Lemma 2.1 (lines 174–176) and spanning-subgraph monotonicity (lines 477–481, 883–887).
  - Lemma 2.2 (lines 195–198).
  - Lemma 2.3 (lines 206–210) and Section 4 Wiener/edge inequality (lines 1008–1014).
  - Lemma 3.1 (lines 860–864).

## Formalization Notes
- None.
-/

public section

namespace Papers.arxiv_2504_07501

open SimpleGraph Matrix

/-! ### 1. Spanning-Subgraph Monotonicity and Separated-Partition Spectral Bridge -/

section SpanningSubgraph

/-- Adding edges to a connected finite simple graph does not increase its distance signless
Laplacian spectral radius: if `H ≤ G` and `H` is connected, then `η₁(G) ≤ η₁(H)`. -/
theorem distSignlessLapSpectralRadius_anti_of_le {V : Type*} [Fintype V]
    {H G : SimpleGraph V} (hle : H ≤ G) (hH : H.Connected) :
    G.distSignlessLapSpectralRadius ≤ H.distSignlessLapSpectralRadius := by
  classical
  let hG : G.Connected := hH.mono hle
  let x : V → ℝ := hG.distSignlessLapPerronVec
  have hge := sub_distSignlessLapSpectralRadius_ge_dotProduct (G := G) (G' := H)
    hG.distSignlessLapPerronVec_dotProduct_self hG.distSignlessLapMatrix_mulVec_perronVec
  rw [dotProduct_sub_distSignlessLapMatrix_mulVec] at hge
  have hnn : 0 ≤ (∑ u : V, ∑ v : V,
      ((H.dist u v : ℝ) - (G.dist u v : ℝ)) * (x u + x v) ^ 2) / 2 := by
    apply div_nonneg _ (by norm_num)
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
    have hdist : (G.dist u v : ℝ) ≤ (H.dist u v : ℝ) := by
      exact_mod_cast dist_anti_of_le_reachable hle (hH u v)
    exact mul_nonneg (sub_nonneg.mpr hdist) (sq_nonneg _)
  linarith

/-- Strictly adding at least one edge to a connected finite simple graph strictly decreases its
distance signless Laplacian spectral radius: if `H < G` and `H` is connected, then
`η₁(G) < η₁(H)`. -/
theorem distSignlessLapSpectralRadius_lt_of_lt {V : Type*} [Fintype V]
    {H G : SimpleGraph V} (hlt : H < G) (hH : H.Connected) :
    G.distSignlessLapSpectralRadius < H.distSignlessLapSpectralRadius := by
  classical
  let hG : G.Connected := hH.mono hlt.le
  let x : V → ℝ := hG.distSignlessLapPerronVec
  have hnot_le : ¬ G ≤ H := not_le_of_gt hlt
  have hex : ∃ u v : V, G.Adj u v ∧ ¬ H.Adj u v := by
    by_contra! hall
    exact hnot_le fun u v huv ↦ hall u v huv
  obtain ⟨u₀, v₀, hadjG, hnotH⟩ := hex
  have huv : u₀ ≠ v₀ := hadjG.ne
  have hdG : G.dist u₀ v₀ = 1 := dist_eq_one_iff_adj.mpr hadjG
  have hdH : 1 < H.dist u₀ v₀ := hH.one_lt_dist_of_ne_of_not_adj huv hnotH
  have hterm_nonneg : ∀ u v : V,
      0 ≤ ((H.dist u v : ℝ) - (G.dist u v : ℝ)) * (x u + x v) ^ 2 := fun u v ↦ by
    have hdist : (G.dist u v : ℝ) ≤ (H.dist u v : ℝ) := by
      exact_mod_cast dist_anti_of_le_reachable hlt.le (hH u v)
    exact mul_nonneg (sub_nonneg.mpr hdist) (sq_nonneg _)
  have hterm_pos :
      0 < ((H.dist u₀ v₀ : ℝ) - (G.dist u₀ v₀ : ℝ)) * (x u₀ + x v₀) ^ 2 := by
    have hdiff_pos : 0 < (H.dist u₀ v₀ : ℝ) - (G.dist u₀ v₀ : ℝ) := by
      rw [hdG, Nat.cast_one]
      have hgt : (1 : ℝ) < (H.dist u₀ v₀ : ℝ) := by exact_mod_cast hdH
      linarith
    have hx_pos : 0 < x u₀ + x v₀ :=
      add_pos (hG.distSignlessLapPerronVec_pos u₀) (hG.distSignlessLapPerronVec_pos v₀)
    exact mul_pos hdiff_pos (sq_pos_of_pos hx_pos)
  have hsum_pos : 0 < x ⬝ᵥ ((H.distSignlessLapMatrix ℝ - G.distSignlessLapMatrix ℝ) *ᵥ x) := by
    rw [dotProduct_sub_distSignlessLapMatrix_mulVec]
    apply div_pos _ zero_lt_two
    have hinner : ((H.dist u₀ v₀ : ℝ) - (G.dist u₀ v₀ : ℝ)) * (x u₀ + x v₀) ^ 2 ≤
        ∑ v : V, ((H.dist u₀ v : ℝ) - (G.dist u₀ v : ℝ)) * (x u₀ + x v) ^ 2 :=
      Finset.single_le_sum (fun v _ ↦ hterm_nonneg u₀ v) (Finset.mem_univ v₀)
    have houter : (∑ v : V, ((H.dist u₀ v : ℝ) - (G.dist u₀ v : ℝ)) * (x u₀ + x v) ^ 2) ≤
        ∑ u : V, ∑ v : V, ((H.dist u v : ℝ) - (G.dist u v : ℝ)) * (x u + x v) ^ 2 :=
      Finset.single_le_sum
        (fun u _ ↦ Finset.sum_nonneg fun v _ ↦ hterm_nonneg u v)
        (Finset.mem_univ u₀)
    exact lt_of_lt_of_le hterm_pos (hinner.trans houter)
  exact distSignlessLapSpectralRadius_lt_of_dotProduct_sub_pos
    hG.distSignlessLapPerronVec_dotProduct_self
    hG.distSignlessLapMatrix_mulVec_perronVec hsum_pos

/-- For a connected spanning subgraph `H ≤ G`, `G` and `H` have the same distance signless
Laplacian spectral radius if and only if `H = G`. -/
theorem distSignlessLapSpectralRadius_eq_iff_eq_of_le {V : Type*} [Fintype V]
    {H G : SimpleGraph V} (hle : H ≤ G) (hH : H.Connected) :
    G.distSignlessLapSpectralRadius = H.distSignlessLapSpectralRadius ↔ H = G :=
  ⟨fun heq ↦ eq_of_le_of_not_lt hle fun hlt ↦
      (distSignlessLapSpectralRadius_lt_of_lt hlt hH).ne heq,
   fun h ↦ by subst h; rfl⟩

/-- Deleting a single edge `e` whose removal leaves `G` connected strictly increases the distance
signless Laplacian spectral radius: `η₁(G) < η₁(G - e)`. -/
theorem distSignlessLapSpectralRadius_lt_deleteEdges_singleton {V : Type*} [Fintype V]
    {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet)
    (hconn : (G.deleteEdges {e}).Connected) :
    G.distSignlessLapSpectralRadius < (G.deleteEdges {e}).distSignlessLapSpectralRadius := by
  have hlt : G.deleteEdges {e} < G := by
    refine lt_of_le_of_ne (G.deleteEdges_le {e}) fun heq ↦ ?_
    have hmem : e ∈ (G.deleteEdges {e}).edgeSet := heq.symm ▸ he
    rw [edgeSet_deleteEdges] at hmem
    exact hmem.2 rfl
  exact distSignlessLapSpectralRadius_lt_of_lt hlt hconn

private def comapIso {V W : Type*} (F : SimpleGraph W) (e : V ≃ W) : F.comap e ≃g F :=
  { e with map_rel_iff' := Iff.rfl }

/-- If `(S, P)` is a separated complement partition of a connected finite graph `G`, then the
dominating clique-union join `joinCliqueUnion S.card (fun i ↦ (P i).card)` has distance signless
Laplacian spectral radius at most `G.distSignlessLapSpectralRadius`. -/
theorem distSignlessLapSpectralRadius_joinCliqueUnion_le_of_isSeparatedComplementPartition
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {P : ι → Finset V} (h : G.IsSeparatedComplementPartition S P)
    (hG : G.Connected) :
    (joinCliqueUnion S.card (fun i ↦ (P i).card)).distSignlessLapSpectralRadius ≤
      G.distSignlessLapSpectralRadius := by
  let F := joinCliqueUnion S.card (fun i ↦ (P i).card)
  rw [← (comapIso F h.vertexEquiv).distSignlessLapSpectralRadius_eq]
  exact distSignlessLapSpectralRadius_anti_of_le h.le_comap_joinCliqueUnion hG

/-- Equality holds in
`distSignlessLapSpectralRadius_joinCliqueUnion_le_of_isSeparatedComplementPartition` if and only
if `G` is isomorphic to `joinCliqueUnion S.card (fun i ↦ (P i).card)`. -/
theorem distSignlessLapSpectralRadius_eq_joinCliqueUnion_iff_of_isSeparatedComplementPartition
    {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] {G : SimpleGraph V}
    {S : Finset V} {P : ι → Finset V} (h : G.IsSeparatedComplementPartition S P)
    (hG : G.Connected) :
    (joinCliqueUnion S.card (fun i ↦ (P i).card)).distSignlessLapSpectralRadius =
      G.distSignlessLapSpectralRadius ↔
      Nonempty (G ≃g joinCliqueUnion S.card (fun i ↦ (P i).card)) := by
  classical
  let F := joinCliqueUnion S.card (fun i ↦ (P i).card)
  change F.distSignlessLapSpectralRadius = G.distSignlessLapSpectralRadius ↔ Nonempty (G ≃g F)
  rw [← (comapIso F h.vertexEquiv).distSignlessLapSpectralRadius_eq,
    distSignlessLapSpectralRadius_eq_iff_eq_of_le h.le_comap_joinCliqueUnion hG]
  constructor
  · intro hGF
    exact ⟨hGF ▸ comapIso F h.vertexEquiv⟩
  · rintro ⟨iso⟩
    have hcard_comap : (F.comap h.vertexEquiv).edgeFinset.card = F.edgeFinset.card :=
      (comapIso F h.vertexEquiv).card_edgeFinset_eq
    have hcard_G : G.edgeFinset.card = F.edgeFinset.card := iso.card_edgeFinset_eq
    have hsub : G.edgeFinset ⊆ (F.comap h.vertexEquiv).edgeFinset :=
      edgeFinset_mono h.le_comap_joinCliqueUnion
    have hedge_eq : G.edgeFinset = (F.comap h.vertexEquiv).edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_comap, hcard_G])
    exact edgeFinset_inj.mp hedge_eq

end SpanningSubgraph

/-! ### 2. Equitable Quotient Spectral Radius and Symmetric Charpoly Root Bounds -/

section EquitableQuotient

/-- If `B` is the quotient matrix of an entrywise nonnegative real matrix `M` with respect to a
surjective equitable partition `π : n → k`, then `B` and `M` have equal spectral radii:
`B.realSpectralRadius = M.realSpectralRadius`. -/
theorem realSpectralRadius_eq_of_isEquitablePartition {n k : Type*} [Fintype n] [Fintype k]
    [DecidableEq k] {π : n → k} (hπ : Function.Surjective π) {B : Matrix k k ℝ}
    {M : Matrix n n ℝ} (h : Matrix.IsEquitablePartition π B M) (hM : ∀ i j, 0 ≤ M i j) :
    B.realSpectralRadius = M.realSpectralRadius := by
  rcases isEmpty_or_nonempty n with hn | hn
  · have hk : IsEmpty k := ⟨fun b ↦ let ⟨i, _⟩ := hπ b; hn.false i⟩
    rw [Matrix.realSpectralRadius_isEmpty, Matrix.realSpectralRadius_isEmpty]
  · have hk : Nonempty k := Nonempty.map π hn
    have hB : ∀ a b, 0 ≤ B a b := fun a b ↦ by
      obtain ⟨i, rfl⟩ := hπ a
      rw [← (Matrix.isEquitablePartition_iff π B M).mp h i b]
      exact Finset.sum_nonneg fun j _ ↦ hM i j
    obtain ⟨r, hr0, hρB, v, hv0, hv_ne, hBv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hB
    obtain ⟨ρ, hρ0, hρM, u, hu0, hu_ne, hMu⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hM
    have hBr : B.realSpectralRadius = r := by
      rw [Matrix.realSpectralRadius_def]
      change (spectralRadius ℂ (B.map (↑) : Matrix k k ℂ)).toReal = r
      rw [hρB, ENNReal.toReal_ofReal hr0]
    have hMρ : M.realSpectralRadius = ρ := by
      rw [Matrix.realSpectralRadius_def]
      change (spectralRadius ℂ (M.map (↑) : Matrix n n ℂ)).toReal = ρ
      rw [hρM, ENNReal.toReal_ofReal hρ0]
    have hr_le_ρ : r ≤ ρ := by
      let w : n → ℝ := v ∘ π
      have hw0 : 0 ≤ w := fun i ↦ hv0 (π i)
      have hw_ne : w ≠ 0 := by
        obtain ⟨a, ha⟩ := Function.ne_iff.mp hv_ne
        obtain ⟨i, rfl⟩ := hπ a
        exact Function.ne_iff.mpr ⟨i, ha⟩
      have hMw : r • w ≤ M *ᵥ w := by
        have heq : M *ᵥ w = r • w := by
          rw [show w = v ∘ π from rfl, h.mulVec_comp v, hBv]
          rfl
        exact heq.symm.le
      have hle := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hM hw0 hw_ne hMw
      rw [hρM] at hle
      exact (ENNReal.ofReal_le_ofReal_iff hρ0).mp hle
    have hρ_le_r : ρ ≤ r := by
      have hFa : ∀ a : k, (Finset.univ.filter (fun j : n ↦ π j = a)).Nonempty := fun a ↦ by
        obtain ⟨i, hi⟩ := hπ a
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      let y : k → ℝ := fun a ↦ (Finset.univ.filter (fun j : n ↦ π j = a)).sup' (hFa a) u
      have hy0 : 0 ≤ y := fun a ↦ by
        obtain ⟨i, hi⟩ := hFa a
        exact (hu0 i).trans (Finset.le_sup' u hi)
      have hy_ne : y ≠ 0 := by
        obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hu_ne
        have hpos : 0 < u i₀ := lt_of_le_of_ne (hu0 i₀) (Ne.symm hi₀)
        have hmem : i₀ ∈ Finset.univ.filter (fun j : n ↦ π j = π i₀) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩
        exact Function.ne_iff.mpr ⟨π i₀, (lt_of_lt_of_le hpos (Finset.le_sup' u hmem)).ne'⟩
      have hBy : ρ • y ≤ B *ᵥ y := fun a ↦ by
        obtain ⟨i, hi_mem, hi_eq⟩ :=
          Finset.exists_mem_eq_sup' (hFa a) u
        have hπi : π i = a := (Finset.mem_filter.mp hi_mem).2
        have hrow : ρ * y a = (M *ᵥ u) i := by
          have h1 := congrFun hMu i
          simp only [Pi.smul_apply, smul_eq_mul] at h1
          rw [show y a = u i from hi_eq, h1]
        rw [Pi.smul_apply, smul_eq_mul, hrow]
        simp only [mulVec, dotProduct]
        rw [← Finset.sum_fiberwise_of_maps_to (g := π) (t := Finset.univ)
          (fun j _ ↦ Finset.mem_univ (π j))]
        refine Finset.sum_le_sum fun b _ ↦ ?_
        calc
          ∑ j ∈ Finset.univ.filter (fun j : n ↦ π j = b), M i j * u j
              ≤ ∑ j ∈ Finset.univ.filter (fun j : n ↦ π j = b), M i j * y b :=
                Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (Finset.le_sup' u hj)
                  (hM i j)
          _ = (∑ j ∈ Finset.univ.filter (fun j : n ↦ π j = b), M i j) * y b :=
                (Finset.sum_mul _ _ _).symm
          _ = B a b * y b := by rw [(Matrix.isEquitablePartition_iff π B M).mp h i b, hπi]
      have hle := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hB hy0 hy_ne hBy
      rw [hρB] at hle
      exact (ENNReal.ofReal_le_ofReal_iff hr0).mp hle
    rw [hBr, hMρ, le_antisymm hr_le_ρ hρ_le_r]

/-- For a symmetric entrywise nonnegative real matrix `M` on a nonempty finite index type with
surjective equitable partition `π : n → k` and quotient matrix `B`, `M.realSpectralRadius` is the
greatest real root of `B.charpoly`. -/
theorem isGreatest_isRoot_charpoly_realSpectralRadius {n k : Type*} [Fintype n] [Nonempty n]
    [Fintype k] [DecidableEq k] {π : n → k} (hπ : Function.Surjective π) {B : Matrix k k ℝ}
    {M : Matrix n n ℝ} (h : Matrix.IsEquitablePartition π B M) (hSymm : M.IsSymm)
    (hM : ∀ i j, 0 ≤ M i j) :
    IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} M.realSpectralRadius := by
  have hHerm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  rw [hSymm.realSpectralRadius_eq_maxEigenvalue_of_nonneg hM]
  exact h.isGreatest_isRoot_charpoly_maxEigenvalue hπ hHerm hM

/-- Under the hypotheses of `isGreatest_isRoot_charpoly_realSpectralRadius`,
`M.realSpectralRadius` is a root of `B.charpoly`. -/
theorem charpoly_eval_realSpectralRadius_eq_zero {n k : Type*} [Fintype n] [Nonempty n]
    [Fintype k] [DecidableEq k] {π : n → k} (hπ : Function.Surjective π) {B : Matrix k k ℝ}
    {M : Matrix n n ℝ} (h : Matrix.IsEquitablePartition π B M) (hSymm : M.IsSymm)
    (hM : ∀ i j, 0 ≤ M i j) :
    B.charpoly.eval M.realSpectralRadius = 0 :=
  (isGreatest_isRoot_charpoly_realSpectralRadius hπ h hSymm hM).1

/-- If `B` is a surjective equitable quotient of a symmetric entrywise nonnegative real matrix `M`
on a nonempty finite index type and `B.charpoly.eval x < 0`, then `x < M.realSpectralRadius`. -/
theorem lt_realSpectralRadius_of_charpoly_eval_lt_zero {n k : Type*} [Fintype n] [Nonempty n]
    [Fintype k] [DecidableEq k] {π : n → k} (hπ : Function.Surjective π) {B : Matrix k k ℝ}
    {M : Matrix n n ℝ} (h : Matrix.IsEquitablePartition π B M) (hSymm : M.IsSymm)
    (hM : ∀ i j, 0 ≤ M i j) {x : ℝ} (hx : B.charpoly.eval x < 0) :
    x < M.realSpectralRadius := by
  by_contra! hge
  have hHerm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hSymm
  have hgreat := isGreatest_isRoot_charpoly_realSpectralRadius hπ h hSymm hM
  have hsplits : B.charpoly.Splits := h.splits_charpoly hπ hHerm
  have heval_nonneg : 0 ≤ B.charpoly.eval x := by
    rw [hsplits.eval_eq_prod_roots_of_monic B.charpoly_monic x]
    refine Multiset.prod_nonneg fun y hy ↦ ?_
    obtain ⟨r, hr_mem, rfl⟩ := Multiset.mem_map.mp hy
    have hr_le : r ≤ M.realSpectralRadius :=
      hgreat.2 (Polynomial.isRoot_of_mem_roots hr_mem)
    linarith
  linarith

/-- Spectral radius comparison via equitable quotient characteristic polynomial: if `B₂` is a
surjective equitable quotient of a symmetric nonnegative matrix `M₂` on a nonempty finite index
type and `B₂.charpoly.eval M₁.realSpectralRadius < 0`, then
`M₁.realSpectralRadius < M₂.realSpectralRadius`. -/
theorem realSpectralRadius_lt_of_charpoly_eval_lt_zero {n₁ n₂ k : Type*} [Fintype n₁]
    [Fintype n₂] [Nonempty n₂] [Fintype k] [DecidableEq k] {M₁ : Matrix n₁ n₁ ℝ} {π₂ : n₂ → k}
    (hπ₂ : Function.Surjective π₂) {B₂ : Matrix k k ℝ} {M₂ : Matrix n₂ n₂ ℝ}
    (h₂ : Matrix.IsEquitablePartition π₂ B₂ M₂) (hSymm₂ : M₂.IsSymm)
    (hM₂ : ∀ i j, 0 ≤ M₂ i j) (heval : B₂.charpoly.eval M₁.realSpectralRadius < 0) :
    M₁.realSpectralRadius < M₂.realSpectralRadius :=
  lt_realSpectralRadius_of_charpoly_eval_lt_zero hπ₂ h₂ hSymm₂ hM₂ heval

/-- For a finite nonempty graph `G` with surjective equitable partition `π : V → k` of
`G.distSignlessLapMatrix ℝ` and quotient matrix `B`, `G.distSignlessLapSpectralRadius` is the
greatest real root of `B.charpoly`. -/
theorem isGreatest_isRoot_charpoly_distSignlessLapSpectralRadius {V k : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] [Fintype k] [DecidableEq k] {G : SimpleGraph V} {π : V → k}
    (hπ : Function.Surjective π) {B : Matrix k k ℝ}
    (h : Matrix.IsEquitablePartition π B (G.distSignlessLapMatrix ℝ)) :
    IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} G.distSignlessLapSpectralRadius := by
  rw [G.distSignlessLapSpectralRadius_def]
  exact isGreatest_isRoot_charpoly_realSpectralRadius hπ h
    (G.isSymm_distSignlessLapMatrix ℝ) G.distSignlessLapMatrix_nonneg

/-- Under the hypotheses of `isGreatest_isRoot_charpoly_distSignlessLapSpectralRadius`,
`B.charpoly.eval G.distSignlessLapSpectralRadius = 0`. -/
theorem charpoly_eval_distSignlessLapSpectralRadius_eq_zero {V k : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] [Fintype k] [DecidableEq k] {G : SimpleGraph V} {π : V → k}
    (hπ : Function.Surjective π) {B : Matrix k k ℝ}
    (h : Matrix.IsEquitablePartition π B (G.distSignlessLapMatrix ℝ)) :
    B.charpoly.eval G.distSignlessLapSpectralRadius = 0 :=
  (isGreatest_isRoot_charpoly_distSignlessLapSpectralRadius hπ h).1

/-- If `B` is a surjective equitable quotient of `G.distSignlessLapMatrix ℝ` on a nonempty finite
vertex type and `B.charpoly.eval x < 0`, then `x < G.distSignlessLapSpectralRadius`. -/
theorem lt_distSignlessLapSpectralRadius_of_charpoly_eval_lt_zero {V k : Type*} [Fintype V]
    [Nonempty V] [DecidableEq V] [Fintype k] [DecidableEq k] {G : SimpleGraph V} {π : V → k}
    (hπ : Function.Surjective π) {B : Matrix k k ℝ}
    (h : Matrix.IsEquitablePartition π B (G.distSignlessLapMatrix ℝ)) {x : ℝ}
    (hx : B.charpoly.eval x < 0) :
    x < G.distSignlessLapSpectralRadius := by
  rw [G.distSignlessLapSpectralRadius_def]
  exact lt_realSpectralRadius_of_charpoly_eval_lt_zero hπ h
    (G.isSymm_distSignlessLapMatrix ℝ) G.distSignlessLapMatrix_nonneg hx

/-- Comparison of distance signless Laplacian spectral radii of two graphs when the second graph's
equitable quotient characteristic polynomial is strictly negative at the first graph's spectral
radius. -/
theorem distSignlessLapSpectralRadius_lt_of_charpoly_eval_lt_zero {V₁ V₂ k : Type*} [Fintype V₁]
    [Fintype V₂] [Nonempty V₂] [DecidableEq V₂] [Fintype k] [DecidableEq k]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {π₂ : V₂ → k} (hπ₂ : Function.Surjective π₂)
    {B₂ : Matrix k k ℝ} (h₂ : Matrix.IsEquitablePartition π₂ B₂ (G₂.distSignlessLapMatrix ℝ))
    (heval : B₂.charpoly.eval G₁.distSignlessLapSpectralRadius < 0) :
    G₁.distSignlessLapSpectralRadius < G₂.distSignlessLapSpectralRadius :=
  lt_distSignlessLapSpectralRadius_of_charpoly_eval_lt_zero hπ₂ h₂ heval

end EquitableQuotient

/-! ### 3. Wiener Index and Edge-Count Lower Bounds -/

section WienerLowerBound

private lemma distSignlessLapMatrix_mulVec_ones {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (v : V) :
    (G.distSignlessLapMatrix ℝ *ᵥ fun _ ↦ (1 : ℝ)) v = 2 * (G.transmission v : ℝ) := by
  rw [G.distSignlessLapMatrix_mulVec_apply]
  have hcomm : (∑ u : V, (G.dist u v : ℝ) * ((1 : ℝ) + 1)) =
      2 * ∑ u : V, (G.dist v u : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [G.dist_comm]
    ring
  rw [hcomm, G.transmission_def, Nat.cast_sum]

private lemma dotProduct_ones_distSignlessLapMatrix_mulVec_ones {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) :
    (fun _ : V ↦ (1 : ℝ)) ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ fun _ ↦ (1 : ℝ)) =
      4 * (G.wienerIndex : ℝ) := by
  simp only [dotProduct, distSignlessLapMatrix_mulVec_ones, one_mul, ← Finset.mul_sum]
  have h2 : (∑ v : V, (G.transmission v : ℝ)) = 2 * (G.wienerIndex : ℝ) := by
    exact_mod_cast G.two_mul_wienerIndex.symm
  linarith

/-- For any connected finite simple graph `G`, `4 * W(G) / |V| ≤ η₁(G)`. -/
theorem four_mul_wienerIndex_div_le_distSignlessLapSpectralRadius {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    4 * (G.wienerIndex : ℝ) / (Fintype.card V : ℝ) ≤ G.distSignlessLapSpectralRadius := by
  classical
  have hne : Nonempty V := hG.nonempty
  let c : V → ℝ := fun _ ↦ 1
  have hc_ne : c ≠ 0 := Function.ne_iff.mpr ⟨hne.some, one_ne_zero⟩
  have hcc : c ⬝ᵥ c = (Fintype.card V : ℝ) := by
    simp [c, dotProduct]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine le_distSignlessLapSpectralRadius_of_dotProduct_mulVec hc_ne ?_
  rw [hcc, dotProduct_ones_distSignlessLapMatrix_mulVec_ones, div_mul_cancel₀ _ hn_pos.ne']

/-- For a connected finite simple graph `G`, `η₁(G) = 4 * W(G) / |V|` if and only if `G` is
transmission-regular. -/
theorem distSignlessLapSpectralRadius_eq_four_mul_wienerIndex_div_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) :
    G.distSignlessLapSpectralRadius = 4 * (G.wienerIndex : ℝ) / (Fintype.card V : ℝ) ↔
      IsTransmissionRegular G := by
  classical
  have hne : Nonempty V := hG.nonempty
  let c : V → ℝ := fun _ ↦ 1
  have hcc : c ⬝ᵥ c = (Fintype.card V : ℝ) := by
    simp [c, dotProduct]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [isTransmissionRegular_iff]
  constructor
  · intro heq u v
    have hdot : c ⬝ᵥ (G.distSignlessLapMatrix ℝ *ᵥ c) =
        G.distSignlessLapSpectralRadius * (c ⬝ᵥ c) := by
      rw [dotProduct_ones_distSignlessLapMatrix_mulVec_ones, heq, hcc,
        div_mul_cancel₀ _ hn_pos.ne']
    have heig := mulVec_eq_distSignlessLapSpectralRadius_smul_of_dotProduct hdot
    have hu := congrFun heig u
    have hv := congrFun heig v
    simp only [c, distSignlessLapMatrix_mulVec_ones, Pi.smul_apply, smul_eq_mul, mul_one] at hu hv
    have hcast : (G.transmission u : ℝ) = (G.transmission v : ℝ) := by linarith
    exact_mod_cast hcast
  · intro hreg
    let k : ℕ := G.transmission hne.some
    have hk : ∀ v : V, G.transmission v = k := fun v ↦ hreg v hne.some
    have heig : G.distSignlessLapMatrix ℝ *ᵥ c = (2 * (k : ℝ)) • c := by
      ext v
      simp only [c, distSignlessLapMatrix_mulVec_ones, hk v, Pi.smul_apply, smul_eq_mul, mul_one]
    have hspec : G.distSignlessLapSpectralRadius = 2 * (k : ℝ) := by
      rw [G.distSignlessLapSpectralRadius_def]
      exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul G.distSignlessLapMatrix_nonneg
        (fun _ ↦ zero_lt_one) heig
    have hW : 2 * (G.wienerIndex : ℝ) = (Fintype.card V : ℝ) * (k : ℝ) := by
      have hnat : 2 * G.wienerIndex = Fintype.card V * k := by
        rw [G.two_mul_wienerIndex, Finset.sum_congr rfl fun v _ ↦ hk v, Finset.sum_const,
          Finset.card_univ, smul_eq_mul]
      exact_mod_cast hnat
    rw [hspec]
    apply (eq_div_iff hn_pos.ne').mpr
    linarith

/-- Lower bound on `η₁(G)` in terms of vertex and edge counts: for any connected finite simple
graph `G`, `4 * (|V| - 1) - 4 * #E(G) / |V| ≤ η₁(G)`. -/
theorem four_mul_sub_four_mul_card_edgeFinset_div_le_distSignlessLapSpectralRadius
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    4 * ((Fintype.card V : ℝ) - 1) - 4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤
      G.distSignlessLapSpectralRadius := by
  have hne : Nonempty V := hG.nonempty
  have hn1 : 1 ≤ Fintype.card V := Fintype.card_pos
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hW_nat := hG.card_mul_pred_le_wienerIndex_add_card_edgeFinset
  have hW_real : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ≤
      (G.wienerIndex : ℝ) + (G.edgeFinset.card : ℝ) := by
    have hcast : ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) ≤
        ((G.wienerIndex + G.edgeFinset.card : ℕ) : ℝ) := by exact_mod_cast hW_nat
    simpa [Nat.cast_sub hn1] using hcast
  have hstep : 4 * ((Fintype.card V : ℝ) - 1) -
      4 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) ≤
      4 * (G.wienerIndex : ℝ) / (Fintype.card V : ℝ) := by
    rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hn_pos]
    linarith
  exact hstep.trans (four_mul_wienerIndex_div_le_distSignlessLapSpectralRadius hG)

end WienerLowerBound

/-! ### 4. Complete-Graph Minimum and Rigidity -/

section CompleteGraphMinimum

/-- For any connected finite simple graph `G` on at least `2` vertices,
`η₁(⊤) = 2 * |V| - 2` and `2 * |V| - 2 ≤ η₁(G)`. -/
theorem two_mul_card_sub_two_le_distSignlessLapSpectralRadius {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    (⊤ : SimpleGraph V).distSignlessLapSpectralRadius = 2 * (Fintype.card V : ℝ) - 2 ∧
      2 * (Fintype.card V : ℝ) - 2 ≤ G.distSignlessLapSpectralRadius := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hn
  have htop : (⊤ : SimpleGraph V).distSignlessLapSpectralRadius =
      2 * (Fintype.card V : ℝ) - 2 := by rw [distSignlessLapSpectralRadius_top]; ring
  exact ⟨htop, htop ▸ distSignlessLapSpectralRadius_anti_of_le (le_top : G ≤ ⊤) hG⟩

/-- For a connected finite simple graph `G` on at least `2` vertices,
`η₁(G) = 2 * |V| - 2` if and only if `G = ⊤`. -/
theorem distSignlessLapSpectralRadius_eq_two_mul_card_sub_two_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    G.distSignlessLapSpectralRadius = 2 * (Fintype.card V : ℝ) - 2 ↔ G = ⊤ := by
  rw [← (two_mul_card_sub_two_le_distSignlessLapSpectralRadius hG hn).1, eq_comm]
  exact distSignlessLapSpectralRadius_eq_iff_eq_of_le (le_top : G ≤ ⊤) hG

/-- Isomorphism-form rigidity of the complete-graph minimum: for a connected finite simple graph
`G` on at least `2` vertices, `η₁(G) = 2 * |V| - 2` if and only if `Nonempty (G ≃g ⊤)`. -/
theorem distSignlessLapSpectralRadius_eq_two_mul_card_sub_two_iff_iso {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    G.distSignlessLapSpectralRadius = 2 * (Fintype.card V : ℝ) - 2 ↔
      Nonempty (G ≃g (⊤ : SimpleGraph V)) := by
  rw [distSignlessLapSpectralRadius_eq_two_mul_card_sub_two_iff hG hn]
  refine ⟨fun h ↦ h ▸ ⟨Iso.refl⟩, fun ⟨e⟩ ↦ ?_⟩
  ext u v
  exact e.map_rel_iff.symm.trans e.injective.ne_iff

end CompleteGraphMinimum

end Papers.arxiv_2504_07501
