module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Disha Shetty, Supriyo Dutta, Palak Chawla,
   Akshaya Jayashankar, Jordi Riu, Jan Nogué, K. Sugisaki, V. S. Prasannaa, "Do quantum linear
   solvers offer advantage for networks-based system of linear equations?", arXiv:2509.00913
   (v4), https://arxiv.org/abs/2509.00913. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import TauCeti.Analysis.Matrix.FunctionalCalculus

/-!
# All-Qubit Fixing for Graph Laplacian Systems and Effective Resistance

This module formalizes Section VII.2 and Supplemental Material Section S.7 (Theorems 1–4), along
with the effective-resistance formulation of Section S.3 Example 1, from Shetty et al.,
*"Do quantum linear solvers offer advantage for networks-based system of linear equations?"*
(`arXiv:2509.00913v4`).

All unit-demand vector and Moore–Penrose effective resistance definitions reuse
`ElectricalNetwork.unitDemand`, `ElectricalNetwork.ResistorNetwork.mpEffectiveResistance`, and
`SimpleGraph.effectiveResistance` from `PaperLib.Combinatorics.ElectricalNetwork`.

## Main declarations

* `Papers.arxiv_2509_00913.dotProduct_unitDemand_left`,
  `Papers.arxiv_2509_00913.dotProduct_unitDemand_right`,
  `Papers.arxiv_2509_00913.dotProduct_unitDemand_one`,
  `Papers.arxiv_2509_00913.dotProduct_unitDemand_self`:
  inner-product pairing, kernel orthogonality, and norm-squared $2$ for
  `ElectricalNetwork.unitDemand`.
* `Papers.arxiv_2509_00913.simpleGraph_lapMatrix_eq_resistorNetwork`,
  `Papers.arxiv_2509_00913.laplacianEffectiveResistance`,
  `Papers.arxiv_2509_00913.laplacianEffectiveResistance_resistorNetwork`,
  `Papers.arxiv_2509_00913.laplacianEffectiveResistance_simpleGraph`:
  bridges between `SimpleGraph.lapMatrix`, `ResistorNetwork.laplacianMatrix`,
  `ResistorNetwork.mpEffectiveResistance`, and `SimpleGraph.effectiveResistance`.
* `Papers.arxiv_2509_00913.hermitianPseudoInverse_mulVec_of_eigenvector`,
  `Papers.arxiv_2509_00913.allQubitFixing_solution_norm_sq`,
  `Papers.arxiv_2509_00913.allQubitFixing_overlap_sq_eq_one`,
  `Papers.arxiv_2509_00913.laplacianEffectiveResistance_of_eigenvector`,
  `Papers.arxiv_2509_00913.allQubitFixingAncillaProb`,
  `Papers.arxiv_2509_00913.laplacianEffectiveResistance_eq_of_allQubitFixingAncillaProb`:
  Theorem 1 one-qubit HHL reduction when `unitDemand i j` is an eigenvector of `L`.
* `Papers.arxiv_2509_00913.mulVec_unitDemand_eq_smul_iff`,
  `Papers.arxiv_2509_00913.lapMatrix_mulVec_unitDemand_of_cond`,
  `Papers.arxiv_2509_00913.lapMatrix_isEigenvector_unitDemand_iff`:
  Theorem 2 matrix and twin-vertex neighbor characterizations.
* `Papers.arxiv_2509_00913.twinExtensionGraph`,
  `Papers.arxiv_2509_00913.lapMatrix_twinExtensionGraph_mulVec_unitDemand`,
  `Papers.arxiv_2509_00913.lapMatrix_twinExtensionGraph_mulVec_unitDemand_of_injective`,
  `Papers.arxiv_2509_00913.laplacianEffectiveResistance_twinExtensionGraph`,
  `Papers.arxiv_2509_00913.twinExtensionGraph_allQubitFixing_overlap_sq_eq_one`,
  `Papers.arxiv_2509_00913.degree_twinExtensionGraph_image_lt_of_not_injective`:
  Theorem 3 twin-vertex extension graph $H$ (for simple graphs, requiring
  distinct neighbors $S \subseteq V$, and documenting the strict drop `< k` when duplicates occur).
* `Papers.arxiv_2509_00913.completeGraph_lapMatrix_mulVec_unitDemand`,
  `Papers.arxiv_2509_00913.completeGraph_allQubitFixing_overlap_sq_eq_one`,
  `Papers.arxiv_2509_00913.completeGraph_laplacianEffectiveResistance`,
  `Papers.arxiv_2509_00913.hexagonCompleteGraph_laplacianEffectiveResistance`,
  `Papers.arxiv_2509_00913.octagonCompleteGraph_laplacianEffectiveResistance`:
  Theorem 4 for $K_N$ and the $K_6$/$K_8$ hardware demonstrations.

## Source correspondence

* `main.tex`, Sections VII.2 and S.7: Theorems 1–4, Example 1, and Section S.1.
-/

public section

noncomputable section

open ElectricalNetwork Finset Matrix SimpleGraph

namespace Papers.arxiv_2509_00913

/-! ### 1. Unit Demand Vector Identities and Canonical Network Bridges -/

section UnitDemandIdentities

variable {V : Type*}

/-- For distinct vertices `i ≠ j`, `ElectricalNetwork.unitDemand i j` is nonzero. -/
theorem unitDemand_ne_zero {i j : V} (hij : i ≠ j) :
    unitDemand i j ≠ 0 := by
  intro h
  have hi : unitDemand i j i = 0 := congrFun h i
  rw [unitDemand_apply_left hij] at hi
  exact one_ne_zero hi

variable [Fintype V]

/-- Left dot product pairing against `ElectricalNetwork.unitDemand i j`: `δ_{i,j} ⬝ᵥ v = v i - v j`.
-/
@[scoped simp]
theorem dotProduct_unitDemand_left (i j : V) (v : V → ℝ) :
    unitDemand i j ⬝ᵥ v = v i - v j := by
  simpa [dotProduct, mul_comm] using sum_mul_unitDemand v i j

/-- Right dot product pairing against `ElectricalNetwork.unitDemand i j`:
`v ⬝ᵥ δ_{i,j} = v i - v j`. -/
@[scoped simp]
theorem dotProduct_unitDemand_right (v : V → ℝ) (i j : V) :
    v ⬝ᵥ unitDemand i j = v i - v j :=
  sum_mul_unitDemand v i j

/-- Every unit demand vector $\vec{\delta}_i - \vec{\delta}_j$ is orthogonal to $\vec{1}$. -/
theorem dotProduct_unitDemand_one (i j : V) :
    unitDemand i j ⬝ᵥ (1 : V → ℝ) = 0 := by
  simp [dotProduct_unitDemand_left]

/-- For distinct vertices `i ≠ j`, `‖unitDemand i j‖₂^2 = 2`. -/
theorem dotProduct_unitDemand_self {i j : V} (hij : i ≠ j) :
    unitDemand i j ⬝ᵥ unitDemand i j = 2 := by
  rw [dotProduct_unitDemand_left, unitDemand_apply_left hij, unitDemand_apply_right hij]
  norm_num

variable [DecidableEq V]

/-- The simple-graph combinatorial Laplacian `G.lapMatrix ℝ` equals the weighted network Laplacian
`(G.resistorNetwork 1).laplacianMatrix` with unit conductances on all edges. -/
theorem simpleGraph_lapMatrix_eq_resistorNetwork (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.lapMatrix ℝ = (G.resistorNetwork 1).laplacianMatrix := by
  ext i j
  by_cases hij : i = j
  · subst hij
    rw [ResistorNetwork.laplacianMatrix_apply_diag]
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply_eq, SimpleGraph.adjMatrix_apply, SimpleGraph.irrefl, ↓reduceIte,
      sub_zero, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, Finset.card_filter,
      Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : G.Adj i k <;> simp [hk]
  · rw [ResistorNetwork.laplacianMatrix_apply_ne _ hij]
    simp only [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ hij, zero_sub]
    by_cases hk : G.Adj i j <;> simp [hk]

/-- The effective resistance $r_{\mathrm{eff}}^{ij} = (\vec{\delta}_i - \vec{\delta}_j)^{\mathsf{T}}
L^{+} (\vec{\delta}_i - \vec{\delta}_j)$ between vertices `i` and `j` with respect to a Laplacian
matrix `L`, using the Hermitian spectral pseudoinverse `Matrix.hermitianPseudoInverse`. -/
@[expose, nolint defsWithUnderscore] def laplacianEffectiveResistance (L : Matrix V V ℝ)
    (i j : V) : ℝ :=
  unitDemand i j ⬝ᵥ L.hermitianPseudoInverse.mulVec (unitDemand i j)

/-- Definitional expansion of `laplacianEffectiveResistance`. -/
theorem laplacianEffectiveResistance_def (L : Matrix V V ℝ) (i j : V) :
    laplacianEffectiveResistance L i j =
      unitDemand i j ⬝ᵥ L.hermitianPseudoInverse.mulVec (unitDemand i j) := rfl

/-- On any `ElectricalNetwork.ResistorNetwork`, `laplacianEffectiveResistance` coincides with
`ResistorNetwork.mpEffectiveResistance`. -/
theorem laplacianEffectiveResistance_resistorNetwork (N : ResistorNetwork V) (i j : V) :
    laplacianEffectiveResistance N.laplacianMatrix i j = N.mpEffectiveResistance i j := rfl

/-- When `i` and `j` are reachable in a simple graph `G`, `laplacianEffectiveResistance` agrees
with `SimpleGraph.effectiveResistance G 1 i j`. -/
theorem laplacianEffectiveResistance_simpleGraph {G : SimpleGraph V} [DecidableRel G.Adj]
    {i j : V} (hreach : G.Reachable i j) :
    laplacianEffectiveResistance (G.lapMatrix ℝ) i j = G.effectiveResistance 1 i j := by
  rw [simpleGraph_lapMatrix_eq_resistorNetwork, laplacianEffectiveResistance_resistorNetwork,
    ResistorNetwork.mpEffectiveResistance_eq_effectiveResistance]
  · exact SimpleGraph.effectiveResistance_def G 1 i j
  · rwa [SimpleGraph.resistorNetwork_supportGraph_of_pos G one_pos]

/-- The effective resistance $r_{\mathrm{eff}}^{ij}$ equals the potential difference $u_i - u_j$ of
the pseudoinverse potential vector $\vec{u} = L^{+} (\vec{\delta}_i - \vec{\delta}_j)$. -/
theorem laplacianEffectiveResistance_eq_sub (L : Matrix V V ℝ) (i j : V) :
    laplacianEffectiveResistance L i j =
      L.hermitianPseudoInverse.mulVec (unitDemand i j) i -
        L.hermitianPseudoInverse.mulVec (unitDemand i j) j :=
  dotProduct_unitDemand_left i j _

/-- The effective resistance between any vertex and itself is zero. -/
@[simp]
theorem laplacianEffectiveResistance_self (L : Matrix V V ℝ) (i : V) :
    laplacianEffectiveResistance L i i = 0 := by
  have h0 : unitDemand i i = 0 := funext fun x ↦ unitDemand_self i x
  simp [laplacianEffectiveResistance_def, h0]

/-- Effective resistance is symmetric in its two endpoint vertices. -/
theorem laplacianEffectiveResistance_symm (L : Matrix V V ℝ) (i j : V) :
    laplacianEffectiveResistance L i j = laplacianEffectiveResistance L j i := by
  rw [laplacianEffectiveResistance_def, unitDemand_symm i j, Matrix.mulVec_neg,
    dotProduct_neg, neg_dotProduct, neg_neg, ← laplacianEffectiveResistance_def]

end UnitDemandIdentities

/-! ### 2. One-Qubit HHL Reduction via All-Qubit Fixing (Theorem 1) -/

section AllQubitFixingEigenstate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `b` is an eigenvector of a real Hermitian matrix `L` with eigenvalue `μ`
(`L.mulVec b = μ • b`), then `b` is an eigenvector of `L.hermitianPseudoInverse` with eigenvalue
`μ⁻¹`. -/
theorem hermitianPseudoInverse_mulVec_of_eigenvector {L : Matrix V V ℝ} (hL : L.IsHermitian)
    {b : V → ℝ} {μ : ℝ} (hb : L.mulVec b = μ • b) :
    L.hermitianPseudoInverse.mulVec b = μ⁻¹ • b := by
  have hx : L.toEuclideanLin (WithLp.toLp 2 b) = μ • WithLp.toLp 2 b := by
    rw [toLpLin_apply, hb]
    rfl
  have hcfc := hL.toEuclideanLin_cfc_apply_of_apply_eq_smul (fun x : ℝ ↦ x⁻¹) hx
  rw [← hermitianPseudoInverse_def] at hcfc
  exact congrArg WithLp.ofLp hcfc

/-- When `unitDemand i j` is an eigenvector of a Hermitian matrix `L` with eigenvalue `μ`,
the pseudoinverse solution $\vec{x} = L^{+} \vec{b}$ is $\mu^{-1} \vec{b}$. -/
theorem hermitianPseudoInverse_mulVec_unitDemand {L : Matrix V V ℝ} (hL : L.IsHermitian)
    {i j : V} {μ : ℝ} (hb : L.mulVec (unitDemand i j) = μ • unitDemand i j) :
    L.hermitianPseudoInverse.mulVec (unitDemand i j) = μ⁻¹ • unitDemand i j :=
  hermitianPseudoInverse_mulVec_of_eigenvector hL hb

/-- When `unitDemand i j` (`i ≠ j`) is an eigenvector of a Hermitian matrix `L` with eigenvalue
`μ`, the unnormalized solution norm satisfies $\|\vec{x}\|_2^2 = 2 / \mu^2$. -/
theorem allQubitFixing_solution_norm_sq {L : Matrix V V ℝ} (hL : L.IsHermitian)
    {i j : V} (hij : i ≠ j) {μ : ℝ}
    (hb : L.mulVec (unitDemand i j) = μ • unitDemand i j) :
    L.hermitianPseudoInverse.mulVec (unitDemand i j) ⬝ᵥ
      L.hermitianPseudoInverse.mulVec (unitDemand i j) = 2 / μ ^ 2 := by
  rw [hermitianPseudoInverse_mulVec_unitDemand hL hb, smul_dotProduct, dotProduct_smul,
    dotProduct_unitDemand_self hij, smul_eq_mul, smul_eq_mul]
  ring

/-- **All-qubit fixing unit state overlap** (Theorem 1): when `unitDemand i j`
(`i ≠ j`) is an eigenvector of Hermitian `L` with nonzero eigenvalue `μ`, the normalized squared
overlap $|\langle x | b \rangle|^2$ equals `1`. -/
theorem allQubitFixing_overlap_sq_eq_one {L : Matrix V V ℝ} (hL : L.IsHermitian)
    {i j : V} (hij : i ≠ j) {μ : ℝ}
    (hb : L.mulVec (unitDemand i j) = μ • unitDemand i j) (hμ : μ ≠ 0) :
    (L.hermitianPseudoInverse.mulVec (unitDemand i j) ⬝ᵥ unitDemand i j) ^ 2 /
      ((L.hermitianPseudoInverse.mulVec (unitDemand i j) ⬝ᵥ
        L.hermitianPseudoInverse.mulVec (unitDemand i j)) *
        (unitDemand i j ⬝ᵥ unitDemand i j)) = 1 := by
  simp only [hermitianPseudoInverse_mulVec_unitDemand hL hb, smul_dotProduct, dotProduct_smul,
    dotProduct_unitDemand_self hij, smul_eq_mul]
  have hμ' : μ⁻¹ ≠ 0 := inv_ne_zero hμ
  field_simp

/-- When `unitDemand i j` (`i ≠ j`) is an eigenvector of Hermitian `L` with eigenvalue `μ`,
the effective resistance between `i` and `j` is `2 / μ`. -/
theorem laplacianEffectiveResistance_of_eigenvector {L : Matrix V V ℝ} (hL : L.IsHermitian)
    {i j : V} (hij : i ≠ j) {μ : ℝ}
    (hb : L.mulVec (unitDemand i j) = μ • unitDemand i j) :
    laplacianEffectiveResistance L i j = 2 / μ := by
  rw [laplacianEffectiveResistance_def, hermitianPseudoInverse_mulVec_unitDemand hL hb,
    dotProduct_smul, dotProduct_unitDemand_self hij, smul_eq_mul, inv_mul_eq_div]

/-- The post-selection probability $P(1) = (C / \mu)^2$ of measuring `1` on the single HHL
ancillary qubit after an all-qubit-fixed controlled rotation at eigenvalue `μ`. -/
@[expose, nolint defsWithUnderscore] def allQubitFixingAncillaProb (C μ : ℝ) : ℝ :=
  (C / μ) ^ 2

/-- Definitional expansion of `allQubitFixingAncillaProb`. -/
theorem allQubitFixingAncillaProb_def (C μ : ℝ) :
    allQubitFixingAncillaProb C μ = (C / μ) ^ 2 := rfl

/-- In the one-qubit all-qubit-fixed HHL circuit with rotation constant $C > 0$ at positive
eigenvalue $\mu > 0$, $r_{\mathrm{eff}}^{ij} = 2 \sqrt{P(1)} / C$. -/
theorem laplacianEffectiveResistance_eq_of_allQubitFixingAncillaProb {L : Matrix V V ℝ}
    (hL : L.IsHermitian) {i j : V} (hij : i ≠ j) {C μ : ℝ} (hC : 0 < C) (hμ : 0 < μ)
    (hb : L.mulVec (unitDemand i j) = μ • unitDemand i j) :
    laplacianEffectiveResistance L i j =
      2 * Real.sqrt (allQubitFixingAncillaProb C μ) / C := by
  rw [laplacianEffectiveResistance_of_eigenvector hL hij hb, allQubitFixingAncillaProb_def,
    Real.sqrt_sq (div_nonneg hC.le hμ.le)]
  have hC' : C ≠ 0 := hC.ne'
  field_simp

end AllQubitFixingEigenstate

/-! ### 3. Necessary and Sufficient Matrix & Twin-Vertex Conditions (Theorem 2) -/

section EigenvectorConditions

variable {V : Type*} [Fintype V]

/-- Multiplying any matrix `L` by `unitDemand i j` yields `(L.mulVec (unitDemand i j)) p =
L p i - L p j`. -/
theorem mulVec_unitDemand_apply (L : Matrix V V ℝ) (i j p : V) :
    L.mulVec (unitDemand i j) p = L p i - L p j := by
  rw [mulVec, dotProduct_unitDemand_right]

/-- If a symmetric matrix `L` satisfies $L_{pi} = L_{pj}$ for all $p \notin \{i, j\}$ and
$L_{ii} = L_{jj}$, then `unitDemand i j` is an eigenvector of `L` with eigenvalue `L i i - L i j`.
-/
theorem mulVec_unitDemand_eq_sub_smul_of_cond {L : Matrix V V ℝ} (hL : L.IsSymm) {i j : V}
    (h_off : ∀ p : V, p ≠ i → p ≠ j → L p i = L p j) (h_diag : L i i = L j j) :
    L.mulVec (unitDemand i j) = (L i i - L i j) • unitDemand i j := by
  rcases eq_or_ne i j with rfl | hij
  · have h0 : unitDemand i i = 0 := funext fun x ↦ unitDemand_self i x
    simp [h0]
  · ext p
    rw [mulVec_unitDemand_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hpi : p = i
    · rw [hpi, unitDemand_apply_left hij, mul_one]
    · by_cases hpj : p = j
      · rw [hpj, unitDemand_apply_right hij, mul_neg_one, neg_sub, h_diag, hL.apply i j]
      · rw [h_off p hpi hpj, sub_self, unitDemand_apply_of_ne hpi hpj, mul_zero]

/-- **Theorem 2**: for distinct indices `i ≠ j` and a symmetric matrix `L`,
`unitDemand i j` is an eigenvector of `L` if and only if `L p i = L p j` for all `p ∉ {i, j}`
and `L i i = L j j`. -/
theorem mulVec_unitDemand_eq_smul_iff {L : Matrix V V ℝ} (hL : L.IsSymm) {i j : V}
    (hij : i ≠ j) :
    (∃ β : ℝ, L.mulVec (unitDemand i j) = β • unitDemand i j) ↔
      (∀ p : V, p ≠ i → p ≠ j → L p i = L p j) ∧ L i i = L j j := by
  refine ⟨fun ⟨β, hβ⟩ ↦ ⟨fun p hpi hpj ↦ ?_, ?_⟩,
    fun ⟨h_off, h_diag⟩ ↦ ⟨L i i - L i j, mulVec_unitDemand_eq_sub_smul_of_cond hL h_off h_diag⟩⟩
  · have hp := congrFun hβ p
    rw [mulVec_unitDemand_apply, Pi.smul_apply, unitDemand_apply_of_ne hpi hpj,
      smul_zero, sub_eq_zero] at hp
    exact hp
  · have hi := congrFun hβ i
    have hj := congrFun hβ j
    rw [mulVec_unitDemand_apply, Pi.smul_apply, unitDemand_apply_left hij, smul_eq_mul,
      mul_one] at hi
    rw [mulVec_unitDemand_apply, Pi.smul_apply, unitDemand_apply_right hij, smul_eq_mul,
      mul_neg_one, hL.apply i j] at hj
    linarith

section SimpleGraphLapMatrix

variable [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

@[simp]
private lemma lapMatrix_diag_apply (i : V) :
    (G.lapMatrix ℝ) i i = (G.degree i : ℝ) := by
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix]

private lemma lapMatrix_offDiag_apply {i j : V} (hij : i ≠ j) :
    (G.lapMatrix ℝ) i j = -(if G.Adj i j then (1 : ℝ) else 0) := by
  simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hij]

/-- If two vertices `i, j` of `G` have identical external neighborhoods and equal degrees, then
`unitDemand i j` is an eigenvector of `G.lapMatrix ℝ` with eigenvalue `deg(i) + 1_{i ~ j}`. -/
theorem lapMatrix_mulVec_unitDemand_of_cond {i j : V}
    (h_adj : ∀ p : V, p ≠ i → p ≠ j → (G.Adj p i ↔ G.Adj p j))
    (h_deg : G.degree i = G.degree j) :
    (G.lapMatrix ℝ).mulVec (unitDemand i j) =
      ((G.degree i : ℝ) + if G.Adj i j then 1 else 0) • unitDemand i j := by
  rcases eq_or_ne i j with rfl | hij
  · have h0 : unitDemand i i = 0 := funext fun x ↦ unitDemand_self i x
    simp [h0]
  · have h_off : ∀ p : V, p ≠ i → p ≠ j → (G.lapMatrix ℝ) p i = (G.lapMatrix ℝ) p j := by
      intro p hpi hpj
      rw [lapMatrix_offDiag_apply G hpi, lapMatrix_offDiag_apply G hpj]
      simp only [h_adj p hpi hpj]
    have h_diag : (G.lapMatrix ℝ) i i = (G.lapMatrix ℝ) j j := by
      rw [lapMatrix_diag_apply, lapMatrix_diag_apply, h_deg]
    rw [mulVec_unitDemand_eq_sub_smul_of_cond (G.isSymm_lapMatrix ℝ) h_off h_diag,
      lapMatrix_diag_apply, lapMatrix_offDiag_apply G hij, sub_neg_eq_add]

/-- Graph-theoretic twin-vertex equivalence for `G.lapMatrix ℝ` to admit `unitDemand i j` as
an eigenvector when `i ≠ j`. -/
theorem lapMatrix_isEigenvector_unitDemand_iff {i j : V} (hij : i ≠ j) :
    (∃ β : ℝ, (G.lapMatrix ℝ).mulVec (unitDemand i j) = β • unitDemand i j) ↔
      (∀ p : V, p ≠ i → p ≠ j → (G.Adj p i ↔ G.Adj p j)) ∧ G.degree i = G.degree j := by
  rw [mulVec_unitDemand_eq_smul_iff (G.isSymm_lapMatrix ℝ) hij]
  refine and_congr ⟨fun h p hpi hpj ↦ ?_, fun h p hpi hpj ↦ ?_⟩ ?_
  · have hp := h p hpi hpj
    rw [lapMatrix_offDiag_apply G hpi, lapMatrix_offDiag_apply G hpj, neg_inj] at hp
    by_cases h1 : G.Adj p i <;> by_cases h2 : G.Adj p j <;> simp_all
  · rw [lapMatrix_offDiag_apply G hpi, lapMatrix_offDiag_apply G hpj]
    simp only [h p hpi hpj]
  · rw [lapMatrix_diag_apply, lapMatrix_diag_apply, Nat.cast_inj]

end SimpleGraphLapMatrix

end EigenvectorConditions

/-! ### 4. Twin-Vertex Graph Extension (Theorem 3) -/

section TwinExtensionGraph

variable {V : Type*}

/-- The adjacency relation of the twin-vertex extension graph $H$ obtained from `G` and a subset
$S \subseteq V(G)$ by adjoining two non-adjacent twin vertices `Sum.inr 0` and `Sum.inr 1` each
adjacent to every vertex in `S`. -/
@[expose, nolint defsWithUnderscore]
def twinExtensionAdj (G : SimpleGraph V) (S : Finset V) : V ⊕ Fin 2 → V ⊕ Fin 2 → Prop
  | Sum.inl u, Sum.inl v => G.Adj u v
  | Sum.inl u, Sum.inr _ => u ∈ S
  | Sum.inr _, Sum.inl u => u ∈ S
  | Sum.inr _, Sum.inr _ => False

/-- The twin-vertex extension graph $H$ on $V \oplus \mathrm{Fin}\,2$ from Theorem 3. -/
@[expose, nolint defsWithUnderscore]
def twinExtensionGraph (G : SimpleGraph V) (S : Finset V) : SimpleGraph (V ⊕ Fin 2) where
  Adj := twinExtensionAdj G S
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact G.symm.symm _ _ h
    · exact h
    · exact h
    · exact False.elim h⟩
  loopless := ⟨fun x ↦ by
    cases x with
    | inl u => exact G.loopless.irrefl u
    | inr a => exact not_false⟩

@[nolint defsWithUnderscore]
instance instDecidableRelTwinExtensionAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (S : Finset V) : DecidableRel (twinExtensionAdj G S)
  | Sum.inl u, Sum.inl v => inferInstanceAs (Decidable (G.Adj u v))
  | Sum.inl u, Sum.inr _ => inferInstanceAs (Decidable (u ∈ S))
  | Sum.inr _, Sum.inl u => inferInstanceAs (Decidable (u ∈ S))
  | Sum.inr _, Sum.inr _ => inferInstanceAs (Decidable False)

@[nolint defsWithUnderscore]
instance instDecidableRelTwinExtensionGraphAdj (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (S : Finset V) : DecidableRel (twinExtensionGraph G S).Adj :=
  instDecidableRelTwinExtensionAdj G S

@[simp]
theorem twinExtensionGraph_adj_inl_inl (G : SimpleGraph V) (S : Finset V) (u v : V) :
    (twinExtensionGraph G S).Adj (Sum.inl u) (Sum.inl v) ↔ G.Adj u v := Iff.rfl

@[simp]
theorem twinExtensionGraph_adj_inl_inr (G : SimpleGraph V) (S : Finset V) (u : V) (a : Fin 2) :
    (twinExtensionGraph G S).Adj (Sum.inl u) (Sum.inr a) ↔ u ∈ S := Iff.rfl

@[simp]
theorem twinExtensionGraph_adj_inr_inl (G : SimpleGraph V) (S : Finset V) (a : Fin 2) (u : V) :
    (twinExtensionGraph G S).Adj (Sum.inr a) (Sum.inl u) ↔ u ∈ S := Iff.rfl

@[simp]
theorem twinExtensionGraph_adj_inr_inr (G : SimpleGraph V) (S : Finset V) (a b : Fin 2) :
    ¬(twinExtensionGraph G S).Adj (Sum.inr a) (Sum.inr b) := not_false

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)

/-- The neighbor finset of either added twin vertex `Sum.inr a` in `twinExtensionGraph G S`. -/
theorem neighborFinset_twinExtensionGraph_inr (a : Fin 2) :
    (twinExtensionGraph G S).neighborFinset (Sum.inr a) = S.map Function.Embedding.inl := by
  ext x
  cases x with
  | inl u => simp [mem_neighborFinset]
  | inr b => simp [mem_neighborFinset]

/-- Each added twin vertex `Sum.inr a` has degree `S.card`. -/
@[simp]
theorem degree_twinExtensionGraph_inr (a : Fin 2) :
    (twinExtensionGraph G S).degree (Sum.inr a) = S.card := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_twinExtensionGraph_inr, card_map]

/-- **Theorem 3** (`main.tex:966–969, 1554–1557`): for any simple graph `G` and finite subset
$S \subseteq V(G)$ of cardinality $k = |S|$, the Laplacian matrix of `twinExtensionGraph G S` has
eigenvalue $k$ with eigenvector `unitDemand (Sum.inr 0) (Sum.inr 1)`. -/
theorem lapMatrix_twinExtensionGraph_mulVec_unitDemand :
    ((twinExtensionGraph G S).lapMatrix ℝ).mulVec
      (unitDemand (Sum.inr 0 : V ⊕ Fin 2) (Sum.inr 1)) =
      (S.card : ℝ) • unitDemand (Sum.inr 0 : V ⊕ Fin 2) (Sum.inr 1) := by
  have h := lapMatrix_mulVec_unitDemand_of_cond (twinExtensionGraph G S)
    (i := Sum.inr 0) (j := Sum.inr 1)
    (fun p _ _ ↦ by
      cases p with
      | inl u => simp
      | inr a => simp)
    (by simp)
  simpa using h

/-- **Theorem 3** (distinct-tuple form, `main.tex:966–969, 1554–1557`): for any simple graph `G`
and injective neighbor tuple `u : Fin k → V`, the Laplacian matrix of
`twinExtensionGraph G (Finset.univ.image u)` has eigenvalue `k` with eigenvector
`unitDemand (Sum.inr 0) (Sum.inr 1)`. -/
theorem lapMatrix_twinExtensionGraph_mulVec_unitDemand_of_injective {k : ℕ}
    {u : Fin k → V} (hu : Function.Injective u) :
    ((twinExtensionGraph G (Finset.univ.image u)).lapMatrix ℝ).mulVec
      (unitDemand (Sum.inr 0 : V ⊕ Fin 2) (Sum.inr 1)) =
      (k : ℝ) • unitDemand (Sum.inr 0 : V ⊕ Fin 2) (Sum.inr 1) := by
  rw [lapMatrix_twinExtensionGraph_mulVec_unitDemand,
    Finset.card_image_of_injective _ hu, Finset.card_univ, Fintype.card_fin]

/-- Pseudoinverse scaling for `twinExtensionGraph G S` on `unitDemand (Sum.inr 0) (Sum.inr 1)`. -/
theorem hermitianPseudoInverse_lapMatrix_twinExtensionGraph_mulVec_unitDemand :
    ((twinExtensionGraph G S).lapMatrix ℝ).hermitianPseudoInverse.mulVec
      (unitDemand (Sum.inr 0 : V ⊕ Fin 2) (Sum.inr 1)) =
      (S.card : ℝ)⁻¹ • unitDemand (Sum.inr 0 : V ⊕ Fin 2) (Sum.inr 1) :=
  hermitianPseudoInverse_mulVec_unitDemand
    ((twinExtensionGraph G S).isHermitian_lapMatrix ℝ)
    (lapMatrix_twinExtensionGraph_mulVec_unitDemand G S)

/-- Effective resistance between the two added twin vertices equals `2 / S.card`. -/
theorem laplacianEffectiveResistance_twinExtensionGraph :
    laplacianEffectiveResistance ((twinExtensionGraph G S).lapMatrix ℝ)
      (Sum.inr 0) (Sum.inr 1) = 2 / (S.card : ℝ) :=
  laplacianEffectiveResistance_of_eigenvector
    ((twinExtensionGraph G S).isHermitian_lapMatrix ℝ)
    (Sum.inr_injective.ne (by decide : (0 : Fin 2) ≠ 1))
    (lapMatrix_twinExtensionGraph_mulVec_unitDemand G S)

/-- When $S$ is nonempty, `twinExtensionGraph G S` achieves unit overlap under all-qubit fixing. -/
theorem twinExtensionGraph_allQubitFixing_overlap_sq_eq_one (hS : S.Nonempty) :
    (((twinExtensionGraph G S).lapMatrix ℝ).hermitianPseudoInverse.mulVec
      (unitDemand (Sum.inr 0 : V ⊕ Fin 2) (Sum.inr 1)) ⬝ᵥ
      unitDemand (Sum.inr 0 : V ⊕ Fin 2) (Sum.inr 1)) ^ 2 /
    (((((twinExtensionGraph G S).lapMatrix ℝ).hermitianPseudoInverse.mulVec
        (unitDemand (Sum.inr 0 : V ⊕ Fin 2) (Sum.inr 1))) ⬝ᵥ
      (((twinExtensionGraph G S).lapMatrix ℝ).hermitianPseudoInverse.mulVec
        (unitDemand (Sum.inr 0 : V ⊕ Fin 2) (Sum.inr 1)))) *
      (unitDemand (Sum.inr 0 : V ⊕ Fin 2) (Sum.inr 1) ⬝ᵥ
        unitDemand (Sum.inr 0 : V ⊕ Fin 2) (Sum.inr 1))) = 1 :=
  allQubitFixing_overlap_sq_eq_one
    ((twinExtensionGraph G S).isHermitian_lapMatrix ℝ)
    (Sum.inr_injective.ne (by decide : (0 : Fin 2) ≠ 1))
    (lapMatrix_twinExtensionGraph_mulVec_unitDemand G S)
    (Nat.cast_ne_zero.mpr hS.card_ne_zero)

/-- Sharpness for Theorem 3 under simple-graph semantics: if a vertex family
`u : Fin k → V` is not injective, then collapsing duplicate incident pairs yields degree strictly
smaller than `k` on the twin vertices. -/
theorem degree_twinExtensionGraph_image_lt_of_not_injective {k : ℕ} {u : Fin k → V}
    (hnot : ¬ Function.Injective u) :
    (twinExtensionGraph G (Finset.univ.image u)).degree (Sum.inr 0) < k := by
  rw [degree_twinExtensionGraph_inr]
  obtain ⟨a, b, hab, hne⟩ : ∃ a b : Fin k, u a = u b ∧ a ≠ b := by
    by_contra h
    push Not at h
    exact hnot fun x y hxy ↦ h x y hxy
  have him : Finset.univ.image u = (Finset.univ.erase b).image u := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, Finset.mem_erase, ne_eq, and_true, true_and]
    refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨x, _, hx⟩ ↦ ⟨x, hx⟩⟩
    by_cases hxb : x = b
    · exact ⟨a, hne, hab.symm ▸ hxb ▸ hx⟩
    · exact ⟨x, hxb, hx⟩
  rw [him]
  have hlt : (Finset.univ.erase b).card < k := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]
    have hbpos : 0 < k := Fin.pos b
    omega
  exact (Finset.card_image_le).trans_lt hlt

end TwinExtensionGraph

/-! ### 5. Complete Graphs and $K_6$/$K_8$ Hardware Instances (Theorem 4) -/

section CompleteGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma completeGraph_lapMatrix_diag (i : V) :
    ((⊤ : SimpleGraph V).lapMatrix ℝ) i i = (Fintype.card V : ℝ) - 1 := by
  simp [Nat.cast_pred (Fintype.card_pos_iff.mpr ⟨i⟩)]

private lemma completeGraph_lapMatrix_offDiag {i j : V} (hij : i ≠ j) :
    ((⊤ : SimpleGraph V).lapMatrix ℝ) i j = -1 := by
  rw [lapMatrix_offDiag_apply (⊤ : SimpleGraph V) hij]
  simp [hij]

/-- The Laplacian matrix of `(⊤ : SimpleGraph V)` satisfies the twin-vertex eigenvector
conditions for every pair `i, j : V`. -/
theorem completeGraph_lapMatrix_cond (i j : V) :
    (∀ p : V, p ≠ i → p ≠ j →
      ((⊤ : SimpleGraph V).lapMatrix ℝ) p i = ((⊤ : SimpleGraph V).lapMatrix ℝ) p j) ∧
      ((⊤ : SimpleGraph V).lapMatrix ℝ) i i = ((⊤ : SimpleGraph V).lapMatrix ℝ) j j := by
  refine ⟨fun p hpi hpj ↦ ?_, ?_⟩
  · rw [completeGraph_lapMatrix_offDiag hpi, completeGraph_lapMatrix_offDiag hpj]
  · rw [completeGraph_lapMatrix_diag, completeGraph_lapMatrix_diag]

/-- For every pair `i, j : V` in `(⊤ : SimpleGraph V)`, `unitDemand i j` is an eigenvector of
`L(K_V)` with eigenvalue `Fintype.card V`. -/
theorem completeGraph_lapMatrix_mulVec_unitDemand (i j : V) :
    ((⊤ : SimpleGraph V).lapMatrix ℝ).mulVec (unitDemand i j) =
      (Fintype.card V : ℝ) • unitDemand i j := by
  rcases eq_or_ne i j with rfl | hij
  · have h0 : unitDemand i i = 0 := funext fun x ↦ unitDemand_self i x
    simp [h0]
  · obtain ⟨h_off, h_diag⟩ := completeGraph_lapMatrix_cond i j
    rw [mulVec_unitDemand_eq_sub_smul_of_cond ((⊤ : SimpleGraph V).isSymm_lapMatrix ℝ)
      h_off h_diag, completeGraph_lapMatrix_diag, completeGraph_lapMatrix_offDiag hij,
      sub_neg_eq_add, sub_add_cancel]

/-- Pseudoinverse scaling of `unitDemand i j` on `(⊤ : SimpleGraph V)`. -/
theorem completeGraph_hermitianPseudoInverse_mulVec_unitDemand (i j : V) :
    ((⊤ : SimpleGraph V).lapMatrix ℝ).hermitianPseudoInverse.mulVec (unitDemand i j) =
      (Fintype.card V : ℝ)⁻¹ • unitDemand i j :=
  hermitianPseudoInverse_mulVec_unitDemand
    ((⊤ : SimpleGraph V).isHermitian_lapMatrix ℝ)
    (completeGraph_lapMatrix_mulVec_unitDemand i j)

/-- **Theorem 4**: for any distinct vertices `i ≠ j` of `(⊤ : SimpleGraph V)`,
all-qubit fixing achieves unit normalized overlap $|\langle x | b \rangle|^2 = 1$. -/
theorem completeGraph_allQubitFixing_overlap_sq_eq_one {i j : V} (hij : i ≠ j) :
    (((⊤ : SimpleGraph V).lapMatrix ℝ).hermitianPseudoInverse.mulVec (unitDemand i j) ⬝ᵥ
      unitDemand i j) ^ 2 /
    (((((⊤ : SimpleGraph V).lapMatrix ℝ).hermitianPseudoInverse.mulVec (unitDemand i j)) ⬝ᵥ
      (((⊤ : SimpleGraph V).lapMatrix ℝ).hermitianPseudoInverse.mulVec (unitDemand i j))) *
      (unitDemand i j ⬝ᵥ unitDemand i j)) = 1 := by
  have hne : Nonempty V := ⟨i⟩
  exact allQubitFixing_overlap_sq_eq_one
    ((⊤ : SimpleGraph V).isHermitian_lapMatrix ℝ) hij
    (completeGraph_lapMatrix_mulVec_unitDemand i j)
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The effective resistance between distinct vertices `i ≠ j` of `K_V` equals `2 / |V|`. -/
theorem completeGraph_laplacianEffectiveResistance {i j : V} (hij : i ≠ j) :
    laplacianEffectiveResistance ((⊤ : SimpleGraph V).lapMatrix ℝ) i j =
      2 / (Fintype.card V : ℝ) :=
  laplacianEffectiveResistance_of_eigenvector
    ((⊤ : SimpleGraph V).isHermitian_lapMatrix ℝ) hij
    (completeGraph_lapMatrix_mulVec_unitDemand i j)

/-- For the all-to-all connected hexagon graph $K_6$, `unitDemand i j` has eigenvalue `6`. -/
theorem hexagonCompleteGraph_lapMatrix_mulVec_unitDemand (i j : Fin 6) :
    ((⊤ : SimpleGraph (Fin 6)).lapMatrix ℝ).mulVec (unitDemand i j) =
      (6 : ℝ) • unitDemand i j := by
  simpa using completeGraph_lapMatrix_mulVec_unitDemand i j

/-- Effective resistance on $K_6$ (`(⊤ : SimpleGraph (Fin 6))`) is `1 / 3` (Theorem 4 and
Table VI). -/
theorem hexagonCompleteGraph_laplacianEffectiveResistance {i j : Fin 6} (hij : i ≠ j) :
    laplacianEffectiveResistance ((⊤ : SimpleGraph (Fin 6)).lapMatrix ℝ) i j = 1 / 3 := by
  rw [completeGraph_laplacianEffectiveResistance hij]
  norm_num

/-- For the all-to-all connected octagon graph $K_8$, `unitDemand i j` has eigenvalue `8`. -/
theorem octagonCompleteGraph_lapMatrix_mulVec_unitDemand (i j : Fin 8) :
    ((⊤ : SimpleGraph (Fin 8)).lapMatrix ℝ).mulVec (unitDemand i j) =
      (8 : ℝ) • unitDemand i j := by
  simpa using completeGraph_lapMatrix_mulVec_unitDemand i j

/-- Effective resistance on $K_8$ (`(⊤ : SimpleGraph (Fin 8))`) is `1 / 4` (Theorem 4 and
Table VI). -/
theorem octagonCompleteGraph_laplacianEffectiveResistance {i j : Fin 8} (hij : i ≠ j) :
    laplacianEffectiveResistance ((⊤ : SimpleGraph (Fin 8)).lapMatrix ℝ) i j = 1 / 4 := by
  rw [completeGraph_laplacianEffectiveResistance hij]
  norm_num

end CompleteGraph

end Papers.arxiv_2509_00913

end
