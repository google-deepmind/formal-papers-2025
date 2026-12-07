module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Isserlis
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2501_08151.ForestPairing
public import Papers.arxiv_2501_08151.HermiteWick
public import Papers.arxiv_2501_08151.SubgraphDegree

import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spatial Gaussian Fields and the Multi-Index Valuation

Formalizes the spatial centered Gaussian field pairing expansion and recursive multi-index
valuation map `\Pi_{\mathbf{M}}` from Sections 3 and 4.1 of Yvain Bruned and Yingtong Hou,
*Renormalising Feynman diagrams with multi-indices* (`arXiv:2501.08151v3`), building on
`HermiteWick` under standard Lean axioms.

## Main declarations

- `IsCenteredGaussianField`, `isCenteredGaussianField_iff`, `eq_expectation`, `forestFiberOfTotal`,
  `eq_pairing_problem`: spatial centered Gaussian field axiomatization, `eq:expectation`
  (`L1909–1912`), and `eq:pairing_problem` (`L1920–1922`).
- `forestTotalMultiIndexM`, `multiIndexForestDecomps`, `rawSymmFactorM_div_forestSymmFactorM`,
  `eq_prove_repaired`, `piM`, `piMAlg`, `coro_commute`, `coro_commute_alg`: repaired multi-index
  valuation and `\Pi_{\mathbf{M}} = \Pi_{\mathbf{F}} \circ \mathcal{P}` (`L2467–2539`).
- `isCenteredGaussianField_trig`, `isCenteredGaussianField_const`, `piMUnadjusted`,
  `erratum1_unadjusted_piM_ne`: non-vacuous spatially varying and constant Gaussian fields, plus
  the Note 1 counterexample (`36 \ne 48` on `z_2^4`).

## Source correspondence

- Spatial expectation and pairing problem (`eq:expectation`, `eq:pairing_problem`, `L1898–1925`)
- Multi-index valuation and commutativity (`eq:valuation_M`, `coro:commute`, `eq:prove`,
  `L2452–2542`)

## Formalization Notes

See `Papers/arxiv_2501_08151/README.md` (`## Formalization Notes`, Note 1): missing
repeated-factor denominator `\prod_j r_j!` in `eq:valuation_M` and `eq:prove`, demonstrated by
`erratum1_unadjusted_piM_ne`.
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators Nat Matrix RealInnerProductSpace
open MeasureTheory ProbabilityTheory

public section

/-- A centered stationary spatial Gaussian random field `X : \mathbb{R}^d \to \Omega \to \mathbb{R}`
on a measurable finite-volume domain `\Lambda \subset \mathbb{R}^d` with symmetric measurable
covariance kernel `K`. -/
class IsCenteredGaussianField {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) : Prop where
  /-- `P` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure P
  /-- The spatial domain `\Lambda` is measurable. -/
  measurableSet_domain : MeasurableSet Λ
  /-- The spatial domain `\Lambda` has finite Lebesgue measure. -/
  volume_ne_top : volume Λ ≠ ⊤
  /-- The covariance kernel `K` is even: `K(-z) = K(z)`. -/
  kernel_symm : ∀ z, K (-z) = K z
  /-- The covariance kernel `K` is measurable. -/
  measurable_kernel : Measurable K
  /-- Covariance Gram matrices `(K(x_i - x_j))_{i,j}` on `\Lambda` are positive semidefinite. -/
  cov_posSemidef : ∀ {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)),
    (∀ i, x i ∈ Λ) → (Matrix.of fun i j ↦ K (x i - x j)).PosSemidef
  /-- Finite-dimensional marginals of `X` on `\Lambda` are centered multivariate Gaussian. -/
  hasLaw_fin : ∀ {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)), (∀ i, x i ∈ Λ) →
    HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ X (x i) ω)
      (multivariateGaussian 0 (Matrix.of fun i j ↦ K (x i - x j))) P
  /-- Joint integrability of Hermite products on `\Lambda^m \times \Omega`. -/
  integrable_prod_scaledHermite : ∀ {m : ℕ} (k : Fin m → ℕ),
    Integrable (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) × Ω ↦
        ∏ i : Fin m, (scaledHermite (k i) (K 0)).eval (X (p.1 i) p.2))
      ((volume.restrict (Set.pi Set.univ fun _ : Fin m ↦ Λ)).prod P)
  /-- Integrability of each concrete Feynman diagram integrand on `\Lambda^{|\mathcal{V}|}`. -/
  integrable_concreteIntegrand : ∀ G : ConcreteDiagram,
    Integrable (concreteIntegrand K G) (volume.restrict (Set.pi Set.univ fun _ : Fin G.nv ↦ Λ))

/-- Characterization of `IsCenteredGaussianField`. -/
theorem isCenteredGaussianField_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) :
    IsCenteredGaussianField Λ K X P ↔
      IsProbabilityMeasure P ∧ MeasurableSet Λ ∧ volume Λ ≠ ⊤ ∧ (∀ z, K (-z) = K z) ∧
      Measurable K ∧
      (∀ {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)),
        (∀ i, x i ∈ Λ) → (Matrix.of fun i j ↦ K (x i - x j)).PosSemidef) ∧
      (∀ {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin d)), (∀ i, x i ∈ Λ) →
        HasLaw (fun ω ↦ WithLp.toLp 2 fun i ↦ X (x i) ω)
          (multivariateGaussian 0 (Matrix.of fun i j ↦ K (x i - x j))) P) ∧
      (∀ {m : ℕ} (k : Fin m → ℕ),
        Integrable (fun p : (Fin m → EuclideanSpace ℝ (Fin d)) × Ω ↦
            ∏ i : Fin m, (scaledHermite (k i) (K 0)).eval (X (p.1 i) p.2))
          ((volume.restrict (Set.pi Set.univ fun _ : Fin m ↦ Λ)).prod P)) ∧
      (∀ G : ConcreteDiagram,
        Integrable (concreteIntegrand K G)
          (volume.restrict (Set.pi Set.univ fun _ : Fin G.nv ↦ Λ))) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7, h.8, h.9⟩,
   fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩

private theorem volume_restrict_pi_eq {d : ℕ} {ι : Type*} [Fintype ι]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    (volume : Measure (ι → EuclideanSpace ℝ (Fin d))).restrict (Set.pi Set.univ fun _ ↦ Λ) =
      Measure.pi (fun _ : ι ↦ (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Λ) := by
  rw [MeasureTheory.volume_pi, Measure.restrict_pi_pi]

private theorem measurePreserving_piCurry_symm {ι : Type*} [Fintype ι] {κ : ι → Type*}
    [∀ i, Fintype (κ i)] {E : Type*} [MeasurableSpace E] (μ : Measure E) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) ↦ E)).symm
      (Measure.pi fun i : ι ↦ Measure.pi fun _ : κ i ↦ μ)
      (Measure.pi fun _ : (i : ι) × κ i ↦ μ) := by
  let e := MeasurableEquiv.piCurry (fun (i : ι) (_ : κ i) ↦ E)
  refine ⟨e.symm.measurable, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply e.symm.measurable (MeasurableSet.univ_pi hs)]
  have hpre : e.symm ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun i ↦ Set.pi Set.univ fun j ↦ s ⟨i, j⟩ := by
    ext z; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, e]
    exact ⟨fun h i j ↦ h ⟨i, j⟩, fun h ⟨i, j⟩ ↦ h i j⟩
  rw [hpre, Measure.pi_pi]; simp_rw [Measure.pi_pi]
  exact (Fintype.prod_sigma (fun p : (i : ι) × κ i ↦ μ (s p))).symm

/-- Two-vertex spatial Gaussian expectation (`multi_indices_QFT.tex`, `eq:expectation`,
`L1909–1912`). -/
theorem eq_expectation {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] (n m : ℕ) :
    ∫ ω, (∫ x in Λ, (scaledHermite n (K 0)).eval (X x ω)) *
        (∫ y in Λ, (scaledHermite m (K 0)).eval (X y ω)) ∂P =
      if n = m then
        (n.factorial : ℝ) *
          ∫ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) in Λ ×ˢ Λ,
            K (p.1 - p.2) ^ n
      else 0 := by
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hprod : ∀ ω : Ω, (∫ x in Λ, (scaledHermite n (K 0)).eval (X x ω)) *
        (∫ y in Λ, (scaledHermite m (K 0)).eval (X y ω)) =
      ∫ x : Fin 2 → EuclideanSpace ℝ (Fin d) in Set.pi Set.univ (fun _ ↦ Λ),
        ∏ i : Fin 2, (scaledHermite (![n, m] i) (K 0)).eval (X (x i) ω) := fun ω ↦ by
    rw [volume_restrict_pi_eq,
      integral_fintype_prod_eq_prod (f := fun i x ↦ (scaledHermite (![n, m] i) (K 0)).eval (X x ω))]
    simp [Fin.prod_univ_two]
  simp_rw [hprod]
  rw [← MeasureTheory.integral_integral_swap (hG.integrable_prod_scaledHermite ![n, m])]
  have hinner : ∀ x : Fin 2 → EuclideanSpace ℝ (Fin d), x ∈ Set.pi Set.univ (fun _ ↦ Λ) →
      (∫ ω, (∏ i : Fin 2, (scaledHermite (![n, m] i) (K 0)).eval (X (x i) ω)) ∂P) =
        if n = m then (n.factorial : ℝ) * K (x 0 - x 1) ^ n else 0 := fun x hx ↦ by
    have hx' := fun i ↦ hx i (Set.mem_univ i)
    have hXY : HasLaw (fun ω ↦ WithLp.toLp 2 ![X (x 0) ω, X (x 1) ω])
        (multivariateGaussian 0 (Matrix.of fun i j ↦ K (x i - x j))) P := by
      convert hG.hasLaw_fin x hx' using 2; exact PiLp.ext fun i ↦ by fin_cases i <;> rfl
    have hlem := lemma_expectation hXY (hG.cov_posSemidef x hx') n m
    simp only [Matrix.of_apply, sub_self] at hlem; simpa [Fin.prod_univ_two] using hlem
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ hG.measurableSet_domain) hinner]
  split_ifs with hnm
  · subst hnm; rw [integral_const_mul]; congr 1
    let e := MeasurableEquiv.finTwoArrow (α := EuclideanSpace ℝ (Fin d))
    have hpre : e ⁻¹' (Λ ×ˢ Λ) = Set.pi Set.univ (fun _ : Fin 2 ↦ Λ) := by
      ext x; simp [e, Set.mem_pi, Fin.forall_fin_two]
    rw [← hpre]
    exact (MeasureTheory.volume_preserving_finTwoArrow
      (EuclideanSpace ℝ (Fin d))).setIntegral_preimage_emb e.measurableEmbedding
        (fun p ↦ K (p.1 - p.2) ^ n) (Λ ×ˢ Λ)
  · simp

/-- Total raw multi-index of a multi-index forest `M`: `\sum_{\gamma} M(\gamma) \cdot \gamma`. -/
noncomputable def forestTotalMultiIndexM (M : MultiIndexForest) : RawMultiIndex :=
  M.sum fun γ r ↦ r • γ.1

/-- Unfolding lemma for `forestTotalMultiIndexM`. -/
theorem forestTotalMultiIndexM_def (M : MultiIndexForest) :
    forestTotalMultiIndexM M = M.sum fun γ r ↦ r • γ.1 := by rfl

@[simp] theorem forestTotalMultiIndexM_zero : forestTotalMultiIndexM 0 = 0 := by
  simp [forestTotalMultiIndexM]

@[simp] theorem forestTotalMultiIndexM_single (γ : MultiIndex) (r : ℕ) :
    forestTotalMultiIndexM (Finsupp.single γ r) = r • γ.1 := by
  rw [forestTotalMultiIndexM_def, Finsupp.sum_single_index (by simp)]

@[simp] theorem forestTotalMultiIndexM_add (M₁ M₂ : MultiIndexForest) :
    forestTotalMultiIndexM (M₁ + M₂) = forestTotalMultiIndexM M₁ + forestTotalMultiIndexM M₂ :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)

/-- Compatibility `forestTotalMultiIndexM (\Phi(F)) = forestTotalMultiIndex F`. -/
@[simp] theorem forestTotalMultiIndexM_forestCountingMap (F : DiagramForest) :
    forestTotalMultiIndexM (forestCountingMap F) = forestTotalMultiIndex F := by
  induction F using Finsupp.induction_linear with
  | zero => simp
  | add _ _ hf hg => simp [map_add, hf, hg]
  | single _ _ => simp

/-- Norm of `forestTotalMultiIndexM M` equals `forestMultiNorm M`. -/
theorem multiNorm_forestTotalMultiIndexM (M : MultiIndexForest) :
    multiNorm (forestTotalMultiIndexM M) = forestMultiNorm M := by
  induction M using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h1 h2 =>
    rw [forestTotalMultiIndexM_add, multiNorm_add, h1, h2, forestMultiNorm_def,
      forestMultiNorm_def, forestMultiNorm_def,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  | single γ r =>
    rw [forestTotalMultiIndexM_single, forestMultiNorm_single]
    induction r with | zero => simp | succ r ih => rw [succ_nsmul, multiNorm_add, ih]; ring

/-- Edge-sum of `forestTotalMultiIndexM M`. -/
theorem multiEdgeSum_forestTotalMultiIndexM (M : MultiIndexForest) :
    multiEdgeSum (forestTotalMultiIndexM M) = M.sum fun γ r ↦ r * multiEdgeSum γ.1 := by
  induction M using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h1 h2 =>
    rw [forestTotalMultiIndexM_add, multiEdgeSum_add, h1, h2,
      Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)]
  | single γ r =>
    rw [forestTotalMultiIndexM_single, Finsupp.sum_single_index (zero_mul _)]
    induction r with | zero => simp | succ r ih => rw [succ_nsmul, multiEdgeSum_add, ih]; ring

/-- Finiteness of the set of multi-index forests with a prescribed total raw multi-index `\beta`. -/
theorem finite_multiIndexForestFiberOfTotal (β : RawMultiIndex) :
    Set.Finite { M : MultiIndexForest | forestTotalMultiIndexM M = β } := by
  let S := (finite_multiIndex_le (multiNorm β) (multiEdgeSum β)).toFinset
  let enc : { M : MultiIndexForest // forestTotalMultiIndexM M = β } →
      (S → Fin (multiNorm β + 1)) := fun ⟨M, hM⟩ γ ↦ ⟨M γ.1, Nat.lt_succ_of_le (by
    by_cases hγ : γ.1 ∈ M.support
    · have hle : M γ.1 * multiNorm γ.1.1 ≤ multiNorm β := by
        rw [← hM, multiNorm_forestTotalMultiIndexM, forestMultiNorm_def]
        exact Finset.single_le_sum (f := fun δ ↦ M δ * multiNorm δ.1) (fun _ _ ↦ Nat.zero_le _) hγ
      exact le_trans (Nat.le_mul_of_pos_right _ (le_trans (by omega)
        (MultiIndex.two_le_multiNorm γ.1))) hle
    · rw [Finsupp.notMem_support_iff.mp hγ]; exact Nat.zero_le _)⟩
  have henc_inj : Function.Injective enc := fun M₁ M₂ hEq ↦ Subtype.ext <| Finsupp.ext fun γ ↦ by
    by_cases hγ : γ ∈ S
    · exact congrArg Fin.val (congrFun hEq ⟨γ, hγ⟩)
    · have hzero : ∀ (M : MultiIndexForest), forestTotalMultiIndexM M = β → M γ = 0 :=
        fun M hM ↦ by
          by_contra hne; have hmem := Finsupp.mem_support_iff.mpr hne
          have h1 : multiNorm γ.1 ≤ multiNorm β := le_trans
            (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)) <| by
              rw [← hM, multiNorm_forestTotalMultiIndexM, forestMultiNorm_def]
              exact Finset.single_le_sum (f := fun δ ↦ M δ * multiNorm δ.1)
                (fun _ _ ↦ Nat.zero_le _) hmem
          have h2 : multiEdgeSum γ.1 ≤ multiEdgeSum β := le_trans
            (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)) <| by
              rw [← hM, multiEdgeSum_forestTotalMultiIndexM]
              exact Finset.single_le_sum (f := fun δ ↦ M δ * multiEdgeSum δ.1)
                (fun _ _ ↦ Nat.zero_le _) hmem
          exact hγ ((Set.Finite.mem_toFinset _).mpr ⟨h1, h2⟩)
      rw [hzero M₁.1 M₁.2, hzero M₂.1 M₂.2]
  exact Set.finite_coe_iff.mp (Finite.of_injective enc henc_inj)

/-- Finite set of all multi-index forests whose total multi-index equals `\beta`. -/
noncomputable def multiIndexForestFiberOfTotal (β : RawMultiIndex) : Finset MultiIndexForest :=
  (finite_multiIndexForestFiberOfTotal β).toFinset

@[simp] theorem mem_multiIndexForestFiberOfTotal {β : RawMultiIndex} {M : MultiIndexForest} :
    M ∈ multiIndexForestFiberOfTotal β ↔ forestTotalMultiIndexM M = β := by
  simp [multiIndexForestFiberOfTotal]

/-- Finite set of all Feynman diagram forests whose total multi-index equals `\beta`. -/
noncomputable def forestFiberOfTotal (β : RawMultiIndex) : Finset DiagramForest := by
  classical exact (multiIndexForestFiberOfTotal β).biUnion forestFiberFinset

@[simp] theorem mem_forestFiberOfTotal {β : RawMultiIndex} {F : DiagramForest} :
    F ∈ forestFiberOfTotal β ↔ forestTotalMultiIndex F = β := by
  classical
  simp only [forestFiberOfTotal, Finset.mem_biUnion, mem_multiIndexForestFiberOfTotal,
    mem_forestFiberFinset]
  exact ⟨fun ⟨_, hM, hF⟩ ↦ by rw [← forestTotalMultiIndexM_forestCountingMap, hF, hM],
    fun hF ↦ ⟨forestCountingMap F, by rw [forestTotalMultiIndexM_forestCountingMap, hF], rfl⟩⟩

/-- Proper multi-index forest decompositions of a populated multi-index `\beta`: all
`M \in \mathcal{M}` with total multi-index `\beta` and `M \ne z^\beta`. -/
noncomputable def multiIndexForestDecomps (β : MultiIndex) : Finset MultiIndexForest :=
  (multiIndexForestFiberOfTotal β.1).erase (Finsupp.single β 1)

@[simp] theorem mem_multiIndexForestDecomps {β : MultiIndex} {M : MultiIndexForest} :
    M ∈ multiIndexForestDecomps β ↔ forestTotalMultiIndexM M = β.1 ∧ M ≠ Finsupp.single β 1 := by
  simp [multiIndexForestDecomps, and_comm]

private theorem two_le_sum_of_mem_multiIndexForestDecomps {β : MultiIndex} {M : MultiIndexForest}
    (hM : M ∈ multiIndexForestDecomps β) : 2 ≤ M.sum fun _ c ↦ c := by
  obtain ⟨htot, hne⟩ := mem_multiIndexForestDecomps.mp hM
  by_contra hlt
  by_cases h0 : M = 0
  · rw [h0, forestTotalMultiIndexM_zero] at htot; exact MultiIndex.ne_zero β htot.symm
  · obtain ⟨γ, hγ⟩ := Finsupp.support_nonempty_iff.mpr h0
    have hMγ : M γ = 1 := by
      have hpos := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hγ)
      have hle : M γ ≤ M.sum fun _ c ↦ c :=
        Finset.single_le_sum (f := fun δ ↦ M δ) (fun _ _ ↦ Nat.zero_le _) hγ
      omega
    have hMsingle : M = Finsupp.single γ 1 := Finsupp.ext fun δ ↦ by
      by_cases hδ : δ = γ
      · subst hδ; simp [hMγ]
      · simp only [Finsupp.single_apply, Ne.symm hδ, ↓reduceIte]; by_contra hne0
        have hsub : ({γ, δ} : Finset MultiIndex) ⊆ M.support := fun x hx ↦
          (Finset.mem_insert.mp hx).elim (· ▸ hγ)
            fun h ↦ Finset.mem_singleton.mp h ▸ Finsupp.mem_support_iff.mpr hne0
        have hsum : M γ + M δ ≤ M.sum fun _ c ↦ c := by
          rw [← Finset.sum_pair (Ne.symm hδ)]
          exact Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ M x) hsub
            (fun _ _ _ ↦ Nat.zero_le _)
        omega
    rw [hMsingle, forestTotalMultiIndexM_single, one_smul] at htot
    exact hne (hMsingle.trans (by rw [Subtype.ext htot]))

/-- Every factor `\gamma` of `M \in multiIndexForestDecomps \beta` has `|\gamma| < |\beta|`. -/
theorem multiNorm_lt_of_mem_multiIndexForestDecomps {β : MultiIndex} {M : MultiIndexForest}
    (hM : M ∈ multiIndexForestDecomps β) {γ : MultiIndex} (hγ : γ ∈ M.support) :
    multiNorm γ.1 < multiNorm β.1 := by
  have htot := (mem_multiIndexForestDecomps.mp hM).1
  have h2 := two_le_sum_of_mem_multiIndexForestDecomps hM
  have hnorm : forestMultiNorm M = multiNorm β.1 := by rw [← multiNorm_forestTotalMultiIndexM, htot]
  rw [← hnorm, forestMultiNorm_def, Finsupp.sum]
  by_cases hMγ : 2 ≤ M γ
  · have hpos : 0 < multiNorm γ.1 := lt_of_lt_of_le (by omega) (MultiIndex.two_le_multiNorm γ)
    exact lt_of_lt_of_le (by nlinarith)
      (Finset.single_le_sum (f := fun δ ↦ M δ * multiNorm δ.1) (fun _ _ ↦ Nat.zero_le _) hγ)
  · have hMγ1 : M γ = 1 := by
      have := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hγ); omega
    obtain ⟨δ, hδ, hδne⟩ : ∃ δ ∈ M.support, δ ≠ γ := by
      by_contra hall; push Not at hall
      have hsub : M.support = {γ} := Finset.ext fun δ ↦
        ⟨fun h ↦ Finset.mem_singleton.mpr (hall δ h), fun h ↦ Finset.mem_singleton.mp h ▸ hγ⟩
      rw [Finsupp.sum, hsub, Finset.sum_singleton, hMγ1] at h2; omega
    have hMδ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hδ)
    have h2δ := MultiIndex.two_le_multiNorm δ
    have hsub : ({γ, δ} : Finset MultiIndex) ⊆ M.support := fun x hx ↦
      (Finset.mem_insert.mp hx).elim (· ▸ hγ) fun h ↦ Finset.mem_singleton.mp h ▸ hδ
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun x ↦ M x * multiNorm x.1) hsub
      (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_pair hδne.symm, hMγ1, one_mul] at hsum
    have : 2 ≤ M δ * multiNorm δ.1 := by nlinarith
    omega

/-- **Pairing-Problem Expansion** (`multi_indices_QFT.tex`, `eq:pairing_problem`, `L1920–1922`):
`\mathbb{E}[\prod_k (\int_\Lambda H_k(X(x)) dx)^{\beta(k)}] =
\sum_{\mathrm{total}(F) = \beta} N(F) \Pi_{\mathbf{F}}(F)`. -/
theorem eq_pairing_problem {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] (β : MultiIndex) :
    ∫ ω, (∏ k ∈ β.1.support,
        (∫ x in Λ, (scaledHermite k (K 0)).eval (X x ω)) ^ (β.1 k)) ∂P =
      ∑ F ∈ forestFiberOfTotal β.1,
        (forestPairingCount F : ℝ) * piFAlg Λ K hG.kernel_symm (forestMonomialF F) := by
  classical
  have _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have _ : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict Λ) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hG.volume_ne_top.lt_top⟩
  let m : ℕ := multiNorm β.1
  let eV : PreVertex β.1 ≃ Fin m := Fintype.equivFinOfCardEq (card_preVertex β.1)
  let k : Fin m → ℕ := fun j ↦ (eV.symm j).1.1
  have hprod_eq : ∀ ω : Ω, (∏ r ∈ β.1.support,
        (∫ x in Λ, (scaledHermite r (K 0)).eval (X x ω)) ^ (β.1 r)) =
      ∫ x : Fin m → EuclideanSpace ℝ (Fin d) in Set.pi Set.univ (fun _ ↦ Λ),
        ∏ j : Fin m, (scaledHermite (k j) (K 0)).eval (X (x j) ω) := fun ω ↦ by
    rw [volume_restrict_pi_eq,
      integral_fintype_prod_eq_prod (f := fun j x ↦ (scaledHermite (k j) (K 0)).eval (X x ω)),
      ← Equiv.prod_comp eV (fun j : Fin m ↦ ∫ x in Λ, (scaledHermite (k j) (K 0)).eval (X x ω))]
    simp_rw [show ∀ v : PreVertex β.1, k (eV v) = v.1.1 from fun v ↦ by simp [k]]
    rw [Fintype.prod_sigma]; simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (Finset.prod_coe_sort β.1.support fun r ↦
      (∫ x in Λ, (scaledHermite r (K 0)).eval (X x ω)) ^ (β.1 r)).symm
  simp_rw [hprod_eq]
  rw [← MeasureTheory.integral_integral_swap (hG.integrable_prod_scaledHermite k)]
  have hinner : ∀ x : Fin m → EuclideanSpace ℝ (Fin d), x ∈ Set.pi Set.univ (fun _ ↦ Λ) →
      (∫ ω, (∏ j : Fin m, (scaledHermite (k j) (K 0)).eval (X (x j) ω)) ∂P) =
        ∑ Q ∈ looplessVertexPairings k,
          ∏ B ∈ Q.parts, pairBlockWeight (fun u v : Σ j : Fin m, Fin (k j) ↦ K (x u.1 - x v.1)) B :=
    fun x hx ↦ by
      have hx' := fun j ↦ hx j (Set.mem_univ j)
      simpa [Matrix.of_apply, sub_self] using
        wick_prod_scaledHermite (hG.hasLaw_fin x hx') (hG.cov_posSemidef x hx') k
  rw [setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ hG.measurableSet_domain) hinner]
  let ΨV := MeasurableEquiv.piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin d)) eV
  have hΨV : ∀ y j, ΨV y j = y (eV.symm j) := fun y j ↦ by
    conv_lhs => rw [← eV.apply_symm_apply j]
    exact Equiv.piCongrLeft_apply_apply (fun _ ↦ EuclideanSpace ℝ (Fin d)) eV y (eV.symm j)
  have hpreV : ΨV ⁻¹' (Set.pi Set.univ fun _ : Fin m ↦ Λ) =
      Set.pi Set.univ fun _ : PreVertex β.1 ↦ Λ := by
    ext y; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, hΨV]
    exact ⟨fun hy v ↦ by simpa using hy (eV v), fun hy j ↦ hy (eV.symm j)⟩
  rw [← (volume_measurePreserving_piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin d))
    eV).setIntegral_preimage_emb ΨV.measurableEmbedding, hpreV]
  let eH : (Σ j : Fin m, Fin (k j)) ≃ PreHalfEdge β.1 :=
    (Equiv.sigmaCongrLeft' (β := fun v : PreVertex β.1 ↦ Fin v.1.1) eV).symm
  have heH_fst : ∀ u : Σ j : Fin m, Fin (k j), (eH u).1 = eV.symm u.1 := fun _ ↦ rfl
  have heH_symm_fst : ∀ u : PreHalfEdge β.1, (eH.symm u).1 = eV u.1 := fun _ ↦ rfl
  let eqvQ : { Q // Q ∈ looplessVertexPairings k } ≃ LooplessPairing β.1 :=
    { toFun := fun ⟨Q, hQ⟩ ↦ ⟨mapUnivFinpartition eH Q, by
        obtain ⟨hPair, hLoop⟩ := mem_looplessVertexPairings.mp hQ
        rw [isLooplessPairing_iff]
        refine ⟨Finpartition.isPairing_iff.mpr fun B hB ↦ ?_, fun B hB u hu v hv huv ↦ ?_⟩
        · rw [mapUnivFinpartition_parts] at hB; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
          rw [Finset.card_image_of_injective _ eH.injective]
          exact Finpartition.isPairing_iff.mp hPair C hC
        · rw [mapUnivFinpartition_parts] at hB; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
          obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
          rw [heH_fst, heH_fst]
          exact fun h ↦ hLoop C hC u₀ hu₀ v₀ hv₀ (fun h' ↦ huv (congrArg eH h'))
            (eV.symm.injective h)⟩
      invFun := fun ⟨Q, hQ⟩ ↦ ⟨mapUnivFinpartition eH.symm Q, by
        obtain ⟨hPair, hLoop⟩ := (isLooplessPairing_iff Q).mp hQ
        rw [mem_looplessVertexPairings]
        refine ⟨Finpartition.isPairing_iff.mpr fun B hB ↦ ?_, fun B hB u hu v hv huv ↦ ?_⟩
        · rw [mapUnivFinpartition_parts] at hB; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
          rw [Finset.card_image_of_injective _ eH.symm.injective]
          exact Finpartition.isPairing_iff.mp hPair C hC
        · rw [mapUnivFinpartition_parts] at hB; obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hB
          obtain ⟨u₀, hu₀, rfl⟩ := Finset.mem_image.mp hu
          obtain ⟨v₀, hv₀, rfl⟩ := Finset.mem_image.mp hv
          rw [heH_symm_fst, heH_symm_fst]
          exact fun h ↦ hLoop C hC u₀ hu₀ v₀ hv₀ (fun h' ↦ huv (congrArg eH.symm h'))
            (eV.injective h)⟩
      left_inv := fun ⟨Q, _⟩ ↦ Subtype.ext <| Finpartition.ext <| by
        rw [mapUnivFinpartition_parts, mapUnivFinpartition_parts, Finset.image_image]
        have hid : (Finset.image eH.symm ∘ Finset.image eH) = id := funext fun s ↦ by
          simp [Function.comp_def, Finset.image_image]
        rw [hid, Finset.image_id]
      right_inv := fun ⟨Q, _⟩ ↦ Subtype.ext <| Finpartition.ext <| by
        rw [mapUnivFinpartition_parts, mapUnivFinpartition_parts, Finset.image_image]
        have hid : (Finset.image eH ∘ Finset.image eH.symm) = id := funext fun s ↦ by
          simp [Function.comp_def, Finset.image_image]
        rw [hid, Finset.image_id] }
  have hsym : ∀ u v : EuclideanSpace ℝ (Fin d), K (u - v) = K (v - u) := fun u v ↦ by
    rw [← neg_sub, hG.kernel_symm]
  have hsumQ : ∀ y : PreVertex β.1 → EuclideanSpace ℝ (Fin d),
      (∑ Q ∈ looplessVertexPairings k,
        ∏ B ∈ Q.parts, pairBlockWeight (fun u v ↦ K (ΨV y u.1 - ΨV y v.1)) B) =
      ∑ Q : LooplessPairing β.1,
        ∏ B ∈ Q.1.parts, pairBlockWeight (fun u v : PreHalfEdge β.1 ↦ K (y u.1 - y v.1)) B :=
    fun y ↦ by
      rw [← Finset.sum_coe_sort (looplessVertexPairings k)]
      refine Fintype.sum_equiv eqvQ _ _ fun ⟨Q, hQ⟩ ↦ ?_
      change (∏ B ∈ Q.parts, _) = ∏ B ∈ (mapUnivFinpartition eH Q).parts, _
      rw [mapUnivFinpartition_parts, Finset.prod_image fun _ _ _ _ h ↦
        Finset.image_injective eH.injective h]
      refine Finset.prod_congr rfl fun B hB ↦ ?_
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp
        (Finpartition.isPairing_iff.mp (mem_looplessVertexPairings.mp hQ).1 B hB)
      rw [show ({a, b} : Finset _).image eH = {eH a, eH b} by simp,
        pairBlockWeight_pair hab (hsym _ _),
        pairBlockWeight_pair (fun h ↦ hab (eH.injective h)) (hsym _ _), hΨV, hΨV, heH_fst, heH_fst]
  dsimp only [ΨV] at hsumQ
  simp_rw [hsumQ]
  have hβ0 : β.1 0 = 0 := MultiIndex.apply_zero β
  let μΛ : Measure (EuclideanSpace ℝ (Fin d)) := volume.restrict Λ
  have hpair_fact : ∀ Q : LooplessPairing β.1,
      Integrable (fun y : PreVertex β.1 → EuclideanSpace ℝ (Fin d) ↦
        ∏ B ∈ Q.1.parts, pairBlockWeight (fun u v : PreHalfEdge β.1 ↦ K (y u.1 - y v.1)) B)
        (volume.restrict (Set.pi Set.univ fun _ : PreVertex β.1 ↦ Λ)) ∧
      (∫ y in Set.pi Set.univ (fun _ : PreVertex β.1 ↦ Λ),
        ∏ B ∈ Q.1.parts, pairBlockWeight (fun u v : PreHalfEdge β.1 ↦ K (y u.1 - y v.1)) B) =
        piFAlg Λ K hG.kernel_symm (forestMonomialF (pairingToForest Q)) := fun Q ↦ by
    let _ : Fintype (pairingGraph Q).ConnectedComponent := Fintype.ofFinite _
    let eVert := pairingSigmaVertexEquiv hβ0 Q
    let eEdge := pairingSigmaEdgeEquiv Q
    let Φ : ((C : (pairingGraph Q).ConnectedComponent) →
        Fin (pairingCompDiagram Q C).nv → EuclideanSpace ℝ (Fin d)) ≃ᵐ
        (PreVertex β.1 → EuclideanSpace ℝ (Fin d)) :=
      (MeasurableEquiv.piCurry (fun _ _ ↦ EuclideanSpace ℝ (Fin d))).symm.trans
        (MeasurableEquiv.piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin d)) eVert)
    have hmpΦ : MeasurePreserving Φ
        (Measure.pi fun C ↦ Measure.pi fun _ : Fin (pairingCompDiagram Q C).nv ↦ μΛ)
        (Measure.pi fun _ : PreVertex β.1 ↦ μΛ) :=
      (MeasureTheory.measurePreserving_piCongrLeft (fun _ ↦ μΛ) eVert).comp
        (measurePreserving_piCurry_symm μΛ)
    have hpt : ∀ z : (C : (pairingGraph Q).ConnectedComponent) →
        Fin (pairingCompDiagram Q C).nv → EuclideanSpace ℝ (Fin d),
        (∏ B ∈ Q.1.parts, pairBlockWeight (fun u v : PreHalfEdge β.1 ↦ K (Φ z u.1 - Φ z v.1)) B) =
        ∏ C : (pairingGraph Q).ConnectedComponent,
          concreteIntegrand K (pairingCompDiagram Q C) (z C) := fun z ↦ by
      rw [← Finset.prod_coe_sort Q.1.parts,
        ← Fintype.prod_equiv eEdge
          (fun p : (C : (pairingGraph Q).ConnectedComponent) × Fin (pairingCompDiagram Q C).ne ↦
            edgeWeight K (pairingCompDiagram Q p.1) (z p.1) p.2)
          (fun B : Q.1.parts ↦
            pairBlockWeight (fun u v : PreHalfEdge β.1 ↦ K (Φ z u.1 - Φ z v.1)) B.1)
          (fun ⟨C, e⟩ ↦ ?_), Fintype.prod_sigma]
      · simp_rw [concreteIntegrand_def]
      · obtain ⟨hne, ⟨x, hx, hxfst⟩, ⟨w, hw, hwfst⟩⟩ :=
          (pairingCompDiagram_isLink_iff hβ0 Q C e (edgeEnd₁ _ e) (edgeEnd₂ _ e)).mp
            (isLink_edgeEnd (pairingCompDiagram Q C) e)
        have hxw : x ≠ w := fun h ↦ hne <| eq_of_heq (Sigma.mk.inj_iff.mp
          (eVert.injective (by rw [← hxfst, ← hwfst, h]))).2
        have hcard : (eEdge ⟨C, e⟩).1.card = 2 :=
          Finpartition.isPairing_iff.mp ((isLooplessPairing_iff Q.1).mp Q.2).1 _ (eEdge ⟨C, e⟩).2
        have hBeq : (eEdge ⟨C, e⟩).1 = {x, w} := (Finset.eq_of_subset_of_card_le
          (fun a ha ↦
            (Finset.mem_insert.mp ha).elim (· ▸ hx) fun h ↦ Finset.mem_singleton.mp h ▸ hw)
          (by rw [hcard, Finset.card_pair hxw])).symm
        have hΦ : ∀ p : (C : (pairingGraph Q).ConnectedComponent) ×
            Fin (pairingCompDiagram Q C).nv,
            Φ z (pairingSigmaVertexEquiv hβ0 Q p) = z p.1 p.2 := fun p ↦ by
          change (Equiv.piCongrLeft (fun _ ↦ EuclideanSpace ℝ (Fin d)) eVert)
            ((MeasurableEquiv.piCurry (fun _ _ ↦ EuclideanSpace ℝ (Fin d))).symm z) (eVert p) =
            z p.1 p.2
          rw [Equiv.piCongrLeft_apply_apply]
          rfl
        rw [hBeq, pairBlockWeight_pair hxw (hsym _ _), edgeWeight_def, hxfst, hwfst, hΦ, hΦ]
    have hint_z : Integrable (fun z : (C : (pairingGraph Q).ConnectedComponent) →
        Fin (pairingCompDiagram Q C).nv → EuclideanSpace ℝ (Fin d) ↦
        ∏ C, concreteIntegrand K (pairingCompDiagram Q C) (z C))
        (Measure.pi fun C ↦ Measure.pi fun _ : Fin (pairingCompDiagram Q C).nv ↦ μΛ) :=
      MeasureTheory.Integrable.fintype_prod_dep
        (f := fun C z ↦ concreteIntegrand K (pairingCompDiagram Q C) z)
        (μ := fun C ↦ Measure.pi fun _ : Fin (pairingCompDiagram Q C).nv ↦ μΛ)
        fun C ↦ by
          rw [← volume_restrict_pi_eq]
          exact hG.integrable_concreteIntegrand (pairingCompDiagram Q C)
    refine ⟨by
      rw [volume_restrict_pi_eq, ← hmpΦ.integrable_comp_emb Φ.measurableEmbedding]
      simpa only [Function.comp_def, hpt] using hint_z, ?_⟩
    rw [volume_restrict_pi_eq, ← hmpΦ.integral_comp' (g := fun y ↦
      ∏ B ∈ Q.1.parts, pairBlockWeight (fun u v : PreHalfEdge β.1 ↦ K (y u.1 - y v.1)) B)]
    simp_rw [hpt]
    rw [integral_fintype_prod_eq_prod
      (f := fun C z ↦ concreteIntegrand K (pairingCompDiagram Q C) z)]
    simp_rw [show ∀ C, (∫ z, concreteIntegrand K (pairingCompDiagram Q C) z ∂(Measure.pi fun _ ↦
        μΛ)) = concretePiF Λ K (pairingCompDiagram Q C) from fun C ↦ by
      rw [concretePiF_def, volume_restrict_pi_eq], pairingToForest_eq_sum_comp]
    have hmon : ∀ s : Finset (pairingGraph Q).ConnectedComponent,
        (∏ C ∈ s, concretePiF Λ K (pairingCompDiagram Q C)) =
          piFAlg Λ K hG.kernel_symm (forestMonomialF
            (∑ C ∈ s, Finsupp.single (pairingCompDiagram Q C).toFeynmanDiagram 1)) := by
      intro s; induction s using Finset.cons_induction with
      | empty => simp [forestMonomialF_def]
      | cons C s hCs ih =>
        rw [Finset.prod_cons, Finset.sum_cons, ih, ← piF_mk Λ K hG.kernel_symm]
        have hX : piF Λ K hG.kernel_symm (pairingCompDiagram Q C).toFeynmanDiagram =
            piFAlg Λ K hG.kernel_symm
              (forestMonomialF (Finsupp.single (pairingCompDiagram Q C).toFeynmanDiagram 1)) := by
          rw [piFAlg_forestMonomialF, Finsupp.support_single _ one_ne_zero,
            Finset.prod_singleton, Finsupp.single_eq_same, pow_one]
        rw [hX, ← map_mul]; congr 1; simp [forestMonomialF_def]
    exact hmon Finset.univ
  rw [MeasureTheory.integral_finsetSum _ fun Q _ ↦ (hpair_fact Q).1]
  simp_rw [fun Q ↦ (hpair_fact Q).2]
  rw [← Finset.sum_fiberwise_of_maps_to (g := pairingToForest) (t := forestFiberOfTotal β.1)
    fun Q _ ↦ mem_forestFiberOfTotal.mpr (forestTotalMultiIndex_pairingToForest hβ0 Q)]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  rw [Finset.sum_congr rfl (fun Q hQ ↦ by rw [(Finset.mem_filter.mp hQ).2]), Finset.sum_const,
    nsmul_eq_mul]
  congr 1; norm_cast
  have hcard : ∀ γ : RawMultiIndex, forestTotalMultiIndex F = γ →
      forestPairingCount F =
        (Finset.univ.filter fun P : LooplessPairing γ ↦ pairingToForest P = F).card := by
    intro γ hγ; subst hγ; exact forestPairingCount_eq_card_filter F
  exact (hcard β.1 (mem_forestFiberOfTotal.mp hF)).symm

/-! ### 4. Multi-Index Valuation `eq:valuation_M`, `eq:prove`, `coro:commute`, and Note 1 -/

private theorem prod_factorial_pow_forestTotalMultiIndexM (M : MultiIndexForest) :
    (∏ k ∈ (forestTotalMultiIndexM M).support, (k.factorial) ^ (forestTotalMultiIndexM M k)) =
      ∏ γ ∈ M.support, (∏ k ∈ γ.1.support, (k.factorial) ^ (γ.1 k)) ^ (M γ) := by
  induction M using Finsupp.induction_linear with
  | zero => simp
  | add M₁ M₂ h1 h2 =>
    classical
    rw [forestTotalMultiIndexM_add, prod_factorial_pow_add, h1, h2,
      Finset.prod_subset (s₂ := M₁.support ∪ M₂.support) Finset.subset_union_left
        (fun γ _ hγ ↦ by rw [Finsupp.notMem_support_iff.mp hγ, pow_zero]),
      Finset.prod_subset (s₂ := M₁.support ∪ M₂.support) Finset.subset_union_right
        (fun γ _ hγ ↦ by rw [Finsupp.notMem_support_iff.mp hγ, pow_zero]),
      Finset.prod_subset (s₂ := M₁.support ∪ M₂.support) Finsupp.support_add
        (fun γ _ hγ ↦ by rw [Finsupp.notMem_support_iff.mp hγ, pow_zero]),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun γ _ ↦ (pow_add _ _ _).symm
  | single γ r =>
    rw [forestTotalMultiIndexM_single]
    by_cases hr : r = 0
    · subst hr; simp
    · rw [Finsupp.support_single γ hr, Finset.prod_singleton, Finsupp.single_eq_same]
      induction r with
      | zero => exact absurd rfl hr
      | succ r ih =>
        by_cases hr0 : r = 0
        · subst hr0; simp
        · rw [succ_nsmul, prod_factorial_pow_add, ih hr0, pow_succ]

/-- Exact symmetry-factor ratio identity for a multi-index forest `M` with total multi-index `β`:
`S_{\mathbf{M}}(\beta) / S_{\mathbf{M}}(M) = (\prod_\gamma M(\gamma)!)^{-1} \prod_k \beta(k)! /
\prod_\gamma (\gamma(k)!)^{M(\gamma)}`. -/
theorem rawSymmFactorM_div_forestSymmFactorM {β : RawMultiIndex} {M : MultiIndexForest}
    (hM : forestTotalMultiIndexM M = β) :
    (rawSymmFactorM β : ℝ) / (forestSymmFactorM M : ℝ) =
      (∏ γ ∈ M.support, ((M γ).factorial : ℝ))⁻¹ *
        ∏ k ∈ β.support, ((β k).factorial : ℝ) /
          ∏ γ ∈ M.support, (((γ.1 k).factorial : ℝ) ^ (M γ)) := by
  have hhalf : (∏ k ∈ β.support, ((k.factorial) ^ (β k) : ℝ)) =
      ∏ γ ∈ M.support, (∏ k ∈ γ.1.support, ((k.factorial) ^ (γ.1 k) : ℝ)) ^ (M γ) := by
    have hnat := prod_factorial_pow_forestTotalMultiIndexM M; rw [hM] at hnat; exact_mod_cast hnat
  have hnum : (rawSymmFactorM β : ℝ) = (∏ k ∈ β.support, ((β k).factorial : ℝ)) *
      (∏ k ∈ β.support, ((k.factorial) ^ (β k) : ℝ)) := by
    rw [rawSymmFactorM_eq_hat_mul, rawHatSymmFactorM_def]; push_cast; rfl
  have hden : (forestSymmFactorM M : ℝ) = (∏ γ ∈ M.support, ((M γ).factorial : ℝ)) *
      (∏ γ ∈ M.support, (∏ k ∈ γ.1.support, ((γ.1 k).factorial : ℝ)) ^ (M γ)) *
      (∏ γ ∈ M.support, (∏ k ∈ γ.1.support, ((k.factorial) ^ (γ.1 k) : ℝ)) ^ (M γ)) := by
    rw [forestSymmFactorM_def]; push_cast; rw [Finset.prod_mul_distrib]
    have hsym : ∀ γ ∈ M.support, ((symmFactorM γ : ℝ) ^ (M γ)) =
        (∏ k ∈ γ.1.support, ((γ.1 k).factorial : ℝ)) ^ (M γ) *
          (∏ k ∈ γ.1.support, ((k.factorial) ^ (γ.1 k) : ℝ)) ^ (M γ) := fun γ _ ↦ by
      rw [symmFactorM_def, rawSymmFactorM_eq_hat_mul, rawHatSymmFactorM_def]
      push_cast; rw [mul_pow]
    rw [Finset.prod_congr rfl hsym, Finset.prod_mul_distrib, mul_assoc]
  have hswap : (∏ γ ∈ M.support, (∏ k ∈ γ.1.support, ((γ.1 k).factorial : ℝ)) ^ (M γ)) =
      ∏ k ∈ β.support, ∏ γ ∈ M.support, (((γ.1 k).factorial : ℝ) ^ (M γ)) := by
    have hsub : ∀ γ ∈ M.support, γ.1.support ⊆ β.support := fun γ hγ k hk ↦ by
      rw [Finsupp.mem_support_iff] at hk ⊢; rw [← hM, forestTotalMultiIndexM_def, Finsupp.sum]
      change (Finsupp.applyAddHom k) (∑ δ ∈ M.support, M δ • δ.1) ≠ 0; rw [map_sum]
      exact (Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨γ, hγ,
        Nat.mul_pos (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hγ))
          (Nat.pos_of_ne_zero hk)⟩).ne'
    have hext : ∀ γ ∈ M.support, (∏ k ∈ γ.1.support, ((γ.1 k).factorial : ℝ)) ^ (M γ) =
        ∏ k ∈ β.support, (((γ.1 k).factorial : ℝ) ^ (M γ)) := fun γ hγ ↦ by
      rw [Finset.prod_pow]; congr 1
      exact Finset.prod_subset (hsub γ hγ) fun k _ hk ↦ by
        rw [Finsupp.notMem_support_iff.mp hk, Nat.factorial_zero, Nat.cast_one]
    rw [Finset.prod_congr rfl hext, Finset.prod_comm]
  have hhalf_ne : (∏ k ∈ β.support, ((k.factorial) ^ (β k) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hMfac_ne : (∏ γ ∈ M.support, ((M γ).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hγfac_ne : (∏ k ∈ β.support, ∏ γ ∈ M.support, (((γ.1 k).factorial : ℝ) ^ (M γ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [hnum, hden, hhalf, hswap, Finset.prod_div_distrib]
  field_simp [hhalf_ne, hMfac_ne, hγfac_ne]

/-- Repaired algebraic identity `eq:prove` (`multi_indices_QFT.tex`, `L2491–2539`):
`\mathcal{P}(z^\beta + \sum_{M} (S_{\mathbf{M}}(\beta) / S_{\mathbf{M}}(M)) M) =
\sum_{\mathrm{total}(F) = \beta} N(F) F`. -/
theorem eq_prove_repaired (β : MultiIndex) :
    mapPAlg
        (MvPolynomial.X β +
          ∑ M ∈ multiIndexForestDecomps β,
            ((rawSymmFactorM β.1 : ℝ) / (forestSymmFactorM M : ℝ)) • forestMonomialM M) =
      ∑ F ∈ forestFiberOfTotal β.1, (forestPairingCount F : ℝ) • forestMonomialF F := by
  classical
  have hsum_combine : MvPolynomial.X β + ∑ M ∈ multiIndexForestDecomps β,
        ((rawSymmFactorM β.1 : ℝ) / (forestSymmFactorM M : ℝ)) • forestMonomialM M =
      ∑ M ∈ multiIndexForestFiberOfTotal β.1,
        ((rawSymmFactorM β.1 : ℝ) / (forestSymmFactorM M : ℝ)) • forestMonomialM M := by
    rw [multiIndexForestDecomps, ← Finset.add_sum_erase _ _ (show Finsupp.single β 1 ∈
      multiIndexForestFiberOfTotal β.1 by simp)]
    congr 1; rw [forestMonomialM_single_one, forestSymmFactorM_single_one, symmFactorM_def,
      div_self (Nat.cast_ne_zero.mpr (rawSymmFactorM_pos β.1).ne'), one_smul]
  rw [hsum_combine, map_sum]
  simp_rw [map_smul, mapPAlg_forestMonomialM, Finset.smul_sum, smul_smul]
  rw [forestFiberOfTotal, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun M hM ↦ Finset.sum_congr rfl fun F hF ↦ ?_
    have hMpos : (forestSymmFactorM M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestSymmFactorM_pos M).ne'
    have hFpos : (forestSymmFactorF F : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (forestSymmFactorF_pos F).ne'
    have hFtot : forestTotalMultiIndex F = β.1 := by
      rw [← forestTotalMultiIndexM_forestCountingMap, mem_forestFiberFinset.mp hF,
        mem_multiIndexForestFiberOfTotal.mp hM]
    have hOS : (rawSymmFactorM β.1 : ℝ) =
        (forestPairingCount F : ℝ) * (forestSymmFactorF F : ℝ) := by
      rw [← hFtot, rawSymmFactorM_forestTotalMultiIndex F, Nat.cast_mul]
    congr 1; field_simp [hMpos, hFpos]; rw [hOS]; ring
  · intro M₁ _ M₂ _ hne; exact Finset.disjoint_left.mpr fun F h1 h2 ↦
      hne ((mem_forestFiberFinset.mp h1).symm.trans (mem_forestFiberFinset.mp h2))

/-- Repaired recursive multi-index valuation `\Pi_{\mathbf{M}}(z^\beta)` (`eq:valuation_M` with
the exact repeated-factor symmetry factor `1 / \prod_j r_j!`). -/
noncomputable def piM {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (β : MultiIndex) : ℝ :=
  (∫ ω, (∏ k ∈ β.1.support,
      (∫ x in Λ, (scaledHermite k (K 0)).eval (X x ω)) ^ (β.1 k)) ∂P) -
    ∑ M ∈ (multiIndexForestDecomps β).attach,
      ((rawSymmFactorM β.1 : ℝ) / (forestSymmFactorM M.1 : ℝ)) *
        ∏ γ ∈ M.1.support.attach, (piM Λ K X P γ.1) ^ (M.1 γ.1)
termination_by multiNorm β.1
decreasing_by exact multiNorm_lt_of_mem_multiIndexForestDecomps M.2 γ.2

/-- Recursive equation characterizing `piM`. -/
theorem piM_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (β : MultiIndex) :
    piM Λ K X P β =
      (∫ ω, (∏ k ∈ β.1.support,
          (∫ x in Λ, (scaledHermite k (K 0)).eval (X x ω)) ^ (β.1 k)) ∂P) -
        ∑ M ∈ multiIndexForestDecomps β,
          ((rawSymmFactorM β.1 : ℝ) / (forestSymmFactorM M : ℝ)) *
            ∏ γ ∈ M.support, (piM Λ K X P γ) ^ (M γ) := by
  rw [piM]; congr 1; rw [← Finset.sum_attach (multiIndexForestDecomps β)]
  exact Finset.sum_congr rfl fun M _ ↦ by
    congr 1; exact Finset.prod_attach M.1.support fun γ ↦ (piM Λ K X P γ) ^ (M.1 γ)

/-- Multiplicative extension `\Pi_{\mathbf{M}} : \langle \mathcal{M} \rangle \to \mathbb{R}`. -/
noncomputable def piMAlg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) : MultiIndexForestAlg →ₐ[ℝ] ℝ :=
  MvPolynomial.aeval (piM Λ K X P)

/-- Unfolding lemma for `piMAlg`. -/
theorem piMAlg_def {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) :
    piMAlg Λ K X P = MvPolynomial.aeval (piM Λ K X P) := by rfl

@[simp] theorem piMAlg_X {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (β : MultiIndex) :
    piMAlg Λ K X P (MvPolynomial.X β) = piM Λ K X P β := by simp [piMAlg]

/-- Evaluation of `piMAlg` on a multi-index forest monomial. -/
theorem piMAlg_forestMonomialM {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (M : MultiIndexForest) :
    piMAlg Λ K X P (forestMonomialM M) = ∏ γ ∈ M.support, (piM Λ K X P γ) ^ (M γ) := by
  rw [piMAlg_def, forestMonomialM_def, MvPolynomial.aeval_monomial, map_one, one_mul, Finsupp.prod]

/-- Corollary `coro:commute` (`multi_indices_QFT.tex`, `L2467–2539`):
`\Pi_{\mathbf{M}}(z^\beta) = \Pi_{\mathbf{F}}(\mathcal{P}(z^\beta))`. -/
theorem coro_commute {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] (β : MultiIndex) :
    piM Λ K X P β = piFAlg Λ K hG.kernel_symm (mapPAlg (MvPolynomial.X β)) := by
  suffices ∀ n : ℕ, ∀ β : MultiIndex, multiNorm β.1 = n →
      piM Λ K X P β = piFAlg Λ K hG.kernel_symm (mapPAlg (MvPolynomial.X β)) from
    this (multiNorm β.1) β rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro β hβ
    have hsum_ih : (∑ M ∈ multiIndexForestDecomps β,
          ((rawSymmFactorM β.1 : ℝ) / (forestSymmFactorM M : ℝ)) *
            ∏ γ ∈ M.support, (piM Λ K X P γ) ^ (M γ)) =
        piFAlg Λ K hG.kernel_symm (mapPAlg (∑ M ∈ multiIndexForestDecomps β,
          ((rawSymmFactorM β.1 : ℝ) / (forestSymmFactorM M : ℝ)) • forestMonomialM M)) := by
      rw [map_sum, map_sum]; refine Finset.sum_congr rfl fun M hM ↦ ?_
      rw [map_smul, map_smul, smul_eq_mul]; congr 1
      have hprod : (∏ γ ∈ M.support, (piM Λ K X P γ) ^ (M γ)) =
          ∏ γ ∈ M.support, (piFAlg Λ K hG.kernel_symm (mapPAlg (MvPolynomial.X γ))) ^ (M γ) :=
        Finset.prod_congr rfl fun γ hγ ↦ by
          rw [ih _ (hβ ▸ multiNorm_lt_of_mem_multiIndexForestDecomps hM hγ) γ rfl]
      rw [hprod, forestMonomialM_def, MvPolynomial.monomial_eq]
      simp only [map_one, one_mul, Finsupp.prod, map_prod, map_pow]
    have hprove := congrArg (piFAlg Λ K hG.kernel_symm) (eq_prove_repaired β)
    conv_lhs at hprove => rw [map_add, map_add]
    conv_rhs at hprove => rw [map_sum]; simp only [map_smul, smul_eq_mul]
    rw [piM_eq, eq_pairing_problem Λ K X P β, hsum_ih, ← hprove]; ring

/-- Algebra-homomorphism form of Corollary `coro:commute`:
`\Pi_{\mathbf{M}} = \Pi_{\mathbf{F}} \circ \mathcal{P}` on `\langle \mathcal{M} \rangle`. -/
theorem coro_commute_alg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω)
    [hG : IsCenteredGaussianField Λ K X P] :
    piMAlg Λ K X P = (piFAlg Λ K hG.kernel_symm).comp mapPAlg :=
  MvPolynomial.algHom_ext fun β ↦ by
    simp only [piMAlg_X, AlgHom.comp_apply]; exact coro_commute Λ K X P β

/-- Verbatim unadjusted multinomial coefficient from `eq:valuation_M` (`L2463`), omitting
`1 / \prod_\gamma M(\gamma)!`. -/
noncomputable def unadjustedForestCoeff (β : RawMultiIndex) (M : MultiIndexForest) : ℝ :=
  ∏ k ∈ β.support, ((β k).factorial : ℝ) /
    ∏ γ ∈ M.support, (((γ.1 k).factorial : ℝ) ^ (M γ))

/-- Unfolding lemma for `unadjustedForestCoeff`. -/
theorem unadjustedForestCoeff_def (β : RawMultiIndex) (M : MultiIndexForest) :
    unadjustedForestCoeff β M =
      ∏ k ∈ β.support, ((β k).factorial : ℝ) /
        ∏ γ ∈ M.support, (((γ.1 k).factorial : ℝ) ^ (M γ)) := by rfl

/-- Exact ratio between `unadjustedForestCoeff` and `S_{\mathbf{M}}(\beta) / S_{\mathbf{M}}(M)`.
-/
theorem unadjustedForestCoeff_eq_mul_ratio {β : RawMultiIndex} {M : MultiIndexForest}
    (hM : forestTotalMultiIndexM M = β) :
    unadjustedForestCoeff β M =
      (∏ γ ∈ M.support, ((M γ).factorial : ℝ)) *
        ((rawSymmFactorM β : ℝ) / (forestSymmFactorM M : ℝ)) := by
  rw [rawSymmFactorM_div_forestSymmFactorM hM, ← mul_assoc, mul_inv_cancel₀, one_mul,
    unadjustedForestCoeff_def]
  exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- Verbatim unadjusted multi-index valuation from `multi_indices_QFT.tex` `eq:valuation_M`
(`L2458–2465`), without `1 / \prod_\gamma M(\gamma)!`. -/
noncomputable def piMUnadjusted {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (β : MultiIndex) : ℝ :=
  (∫ ω, (∏ k ∈ β.1.support,
      (∫ x in Λ, (scaledHermite k (K 0)).eval (X x ω)) ^ (β.1 k)) ∂P) -
    ∑ M ∈ (multiIndexForestDecomps β).attach,
      unadjustedForestCoeff β.1 M.1 *
        ∏ γ ∈ M.1.support.attach, (piMUnadjusted Λ K X P γ.1) ^ (M.1 γ.1)
termination_by multiNorm β.1
decreasing_by exact multiNorm_lt_of_mem_multiIndexForestDecomps M.2 γ.2

/-- Recursive equation characterizing `piMUnadjusted`. -/
theorem piMUnadjusted_eq {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (K : EuclideanSpace ℝ (Fin d) → ℝ)
    (X : EuclideanSpace ℝ (Fin d) → Ω → ℝ) (P : Measure Ω) (β : MultiIndex) :
    piMUnadjusted Λ K X P β =
      (∫ ω, (∏ k ∈ β.1.support,
          (∫ x in Λ, (scaledHermite k (K 0)).eval (X x ω)) ^ (β.1 k)) ∂P) -
        ∑ M ∈ multiIndexForestDecomps β,
          unadjustedForestCoeff β.1 M *
            ∏ γ ∈ M.support, (piMUnadjusted Λ K X P γ) ^ (M γ) := by
  rw [piMUnadjusted]; congr 1; rw [← Finset.sum_attach (multiIndexForestDecomps β)]
  exact Finset.sum_congr rfl fun M _ ↦ by
    congr 1; exact Finset.prod_attach M.1.support fun γ ↦ (piMUnadjusted Λ K X P γ) ^ (M.1 γ)

/-! ### 5. Non-Vacuous Gaussian Field Instantiations and Note 1 Counterexample -/

/-- Unit interval domain `\Lambda = \{x \in \mathbb{R}^1 : x_0 \in [0, 1]\}`. -/
def unitIntervalDomain : Set (EuclideanSpace ℝ (Fin 1)) := { x | x 0 ∈ Set.Icc (0 : ℝ) 1 }

/-- Measurability of `unitIntervalDomain`. -/
theorem measurableSet_unitIntervalDomain : MeasurableSet unitIntervalDomain :=
  measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable

/-- `unitIntervalDomain` has Lebesgue measure `1`. -/
theorem volume_unitIntervalDomain : volume unitIntervalDomain = 1 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
  have hmp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
      (PiLp.volume_preserving_ofLp (Fin 1))
  have hpre : e ⁻¹' Set.Icc (0 : ℝ) 1 = unitIntervalDomain := by ext x; simp [e, unitIntervalDomain]
  rw [← hpre, hmp.measure_preimage measurableSet_Icc.nullMeasurableSet, Real.volume_Icc]; norm_num

private theorem isFiniteMeasure_unitIntervalDomain_pi (m : ℕ) :
    IsFiniteMeasure ((volume : Measure (Fin m → EuclideanSpace ℝ (Fin 1))).restrict
      (Set.pi Set.univ fun _ : Fin m ↦ unitIntervalDomain)) :=
  ⟨by rw [Measure.restrict_apply_univ, MeasureTheory.volume_pi_pi]
      simp [volume_unitIntervalDomain]⟩

private theorem integrable_exp_abs_gaussianReal :
    Integrable (fun ω : ℝ ↦ Real.exp (|ω| / 2)) (gaussianReal 0 1) := by
  have h1 : Integrable (fun ω : ℝ ↦ Real.exp (ω / 2)) (gaussianReal 0 1) := by
    simpa [div_eq_inv_mul] using
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) (2⁻¹ : ℝ)
  have h2 : Integrable (fun ω : ℝ ↦ Real.exp (-(ω / 2))) (gaussianReal 0 1) := by
    simpa [neg_div, div_eq_inv_mul] using
      ProbabilityTheory.integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) (-(2⁻¹ : ℝ))
  refine (h1.add h2).mono' (by fun_prop) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Pi.add_apply]
  rcases le_total 0 ω with h | h
  · rw [abs_of_nonneg h]; linarith [Real.exp_nonneg (-(ω / 2))]
  · rw [abs_of_nonpos h, neg_div]; linarith [Real.exp_nonneg (ω / 2)]

private theorem integrable_prod_poly_of_exp_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ} {X : EuclideanSpace ℝ (Fin 1) → Ω → ℝ} {v : ℝ} (k : Fin m → ℕ)
    {g : Ω → ℝ} (hg0 : ∀ ω, 0 ≤ g ω) (hg_int : Integrable (fun ω ↦ Real.exp (g ω / 2)) P)
    (hX_le : ∀ x ω, |X x ω| ≤ g ω)
    (hmeas : Measurable fun p : (Fin m → EuclideanSpace ℝ (Fin 1)) × Ω ↦
      ∏ i : Fin m, (scaledHermite (k i) v).eval (X (p.1 i) p.2)) :
    Integrable (fun p : (Fin m → EuclideanSpace ℝ (Fin 1)) × Ω ↦
        ∏ i : Fin m, (scaledHermite (k i) v).eval (X (p.1 i) p.2))
      ((volume.restrict (Set.pi Set.univ fun _ : Fin m ↦ unitIntervalDomain)).prod P) := by
  have _ := isFiniteMeasure_unitIntervalDomain_pi m
  let C0 : ℝ := ∏ i : Fin m, ∑ j ∈ Finset.range ((scaledHermite (k i) v).natDegree + 1),
    |(scaledHermite (k i) v).coeff j|
  let N : ℕ := ∑ i : Fin m, (scaledHermite (k i) v).natDegree
  let C : ℝ := C0 * (2 ^ N * (N.factorial : ℝ) * Real.exp (1 / 2))
  refine (((integrable_const (1 : ℝ)).mul_prod hg_int).const_mul C).mono'
    hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨x, ω⟩ ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod, one_mul]
  have hC0 : 0 ≤ C0 := Finset.prod_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hpt : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      |(scaledHermite (k i) v).eval (X (x i) ω)| ≤
        (∑ j ∈ Finset.range ((scaledHermite (k i) v).natDegree + 1),
          |(scaledHermite (k i) v).coeff j|) * (1 + g ω) ^ (scaledHermite (k i) v).natDegree :=
    fun i _ ↦ by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ (abs_nonneg _) (by linarith [hX_le (x i) ω]) j).trans
          (pow_le_pow_right₀ (by linarith [hg0 ω]) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))))
        (abs_nonneg _)
  have hstep1 : (∏ i : Fin m, |(scaledHermite (k i) v).eval (X (x i) ω)|) ≤ C0 * (1 + g ω) ^ N :=
    (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) hpt).trans_eq <| by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hexp : (1 + g ω) ^ N ≤ (2 ^ N * (N.factorial : ℝ) * Real.exp (1 / 2)) *
      Real.exp (g ω / 2) := by
    have h := Real.pow_div_factorial_le_exp ((1 + g ω) / 2) (by linarith [hg0 ω]) N
    rw [div_pow, div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos N))] at h
    have h2 : (0 : ℝ) < 2 ^ N := by positivity
    have hmul := mul_le_mul_of_nonneg_left h h2.le
    rw [show (2 : ℝ) ^ N * ((1 + g ω) ^ N / 2 ^ N) = (1 + g ω) ^ N by field_simp [h2.ne'],
      add_div, Real.exp_add] at hmul
    linarith
  simpa [C, mul_assoc] using hstep1.trans (mul_le_mul_of_nonneg_left hexp hC0)

/-- Non-vacuous spatially varying centered Gaussian field on `[0, 1] \subset \mathbb{R}`:
`X(x, \omega) = \cos(x_0)\,\omega_0 + \sin(x_0)\,\omega_1` under `stdRealGaussianPi 2`, with
stationary covariance kernel `K(z) = \cos(z_0)`. -/
theorem isCenteredGaussianField_trig :
    IsCenteredGaussianField unitIntervalDomain (fun z ↦ Real.cos (z 0))
      (fun x (ω : Fin 2 → ℝ) ↦ Real.cos (x 0) * ω 0 + Real.sin (x 0) * ω 1)
      (stdRealGaussianPi 2) := by
  have hgram : ∀ {m : ℕ} (x : Fin m → EuclideanSpace ℝ (Fin 1)),
      (Matrix.of fun i j ↦ Real.cos ((x i - x j) 0)).PosSemidef := fun {m} x ↦ by
    let A : Matrix (Fin 2) (Fin m) ℝ := Matrix.of fun b i ↦
      if b = 0 then Real.cos (x i 0) else Real.sin (x i 0)
    have hEq : (Matrix.of fun i j : Fin m ↦ Real.cos ((x i - x j) 0)) = Aᴴ * A := by
      ext i j
      simp only [Matrix.of_apply, PiLp.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        star_trivial, Fin.sum_univ_two, A, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self]
      exact Real.cos_sub (x i 0) (x j 0)
    rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self A
  refine
    { isProbabilityMeasure := instIsProbabilityMeasureStdRealGaussianPi 2
      measurableSet_domain := measurableSet_unitIntervalDomain
      volume_ne_top := by rw [volume_unitIntervalDomain]; exact ENNReal.one_ne_top
      kernel_symm := fun z ↦ by simp [Real.cos_neg]
      measurable_kernel := Real.continuous_cos.measurable.comp
        (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
      cov_posSemidef := fun x _ ↦ hgram x
      hasLaw_fin := fun {m} x _ ↦ by
        let S : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦ Real.cos ((x i - x j) 0)
        let f : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin m) :=
          fun ω ↦ WithLp.toLp 2 fun i ↦ Real.cos (x i 0) * ω 0 + Real.sin (x i 0) * ω 1
        have hf_meas : Measurable f :=
          (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp (Measurable.of_eval fun i ↦
            (measurable_const.mul (measurable_pi_apply 0)).add
              (measurable_const.mul (measurable_pi_apply 1)))
        refine ⟨hf_meas.aemeasurable, ?_⟩
        apply Measure.ext_of_charFun; ext t
        rw [charFun_apply, integral_map hf_meas.aemeasurable (by fun_prop),
          charFun_multivariateGaussian (hgram x)]
        set c0 : ℝ := ∑ i : Fin m, t i * Real.cos (x i 0)
        set c1 : ℝ := ∑ i : Fin m, t i * Real.sin (x i 0)
        have hinner : ∀ ω : Fin 2 → ℝ, ⟪f ω, t⟫ = c0 * ω 0 + c1 * ω 1 := fun ω ↦ by
          rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, star_trivial, f, c0, c1, Finset.sum_mul]
          rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hexp : ∀ ω : Fin 2 → ℝ, Complex.exp (↑⟪f ω, t⟫ * Complex.I) =
            ∏ b : Fin 2, Complex.exp (↑(![c0, c1] b * ω b) * Complex.I) := fun ω ↦ by
          rw [hinner ω, Fin.prod_univ_two, ← Complex.exp_add]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1; push_cast; ring
        simp_rw [hexp]
        rw [stdRealGaussianPi_def, integral_fintype_prod_eq_prod
          (f := fun b u ↦ Complex.exp (↑(![c0, c1] b * u) * Complex.I)), Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        have hcf : ∀ c : ℝ, (∫ u : ℝ, Complex.exp (↑(c * u) * Complex.I) ∂(gaussianReal 0 1)) =
            Complex.exp (-((c : ℂ) ^ 2 / 2)) := fun c ↦ by
          have h := charFun_gaussianReal (μ := (0 : ℝ)) (v := 1) c
          rw [charFun_apply_real] at h; simpa [mul_comm, mul_assoc] using h
        rw [hcf c0, hcf c1, ← Complex.exp_add]
        have hquad : c0 ^ 2 + c1 ^ 2 = dotProduct (WithLp.ofLp t) (S *ᵥ WithLp.ofLp t) := by
          simp only [c0, c1, sq, dotProduct, Matrix.mulVec, S, Matrix.of_apply, PiLp.sub_apply,
            Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [Real.cos_sub]; ring
        have hquadC : ((c0 : ℂ) ^ 2 + (c1 : ℂ) ^ 2) =
            ↑(dotProduct (WithLp.ofLp t) (S *ᵥ WithLp.ofLp t)) := by exact_mod_cast hquad
        simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
        congr 1; change -((c0 : ℂ) ^ 2 / 2) + -((c1 : ℂ) ^ 2 / 2) =
          -(↑(dotProduct (WithLp.ofLp t) (S *ᵥ WithLp.ofLp t)) / 2)
        rw [← hquadC]; ring
      integrable_prod_scaledHermite := fun {m} k ↦
        integrable_prod_poly_of_exp_bound k (g := fun ω : Fin 2 → ℝ ↦ |ω 0| + |ω 1|)
          (fun _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _))
          (by
            have hprod : (fun ω : Fin 2 → ℝ ↦ Real.exp ((|ω 0| + |ω 1|) / 2)) =
                fun ω ↦ ∏ b : Fin 2, Real.exp (|ω b| / 2) := by
              ext ω; rw [Fin.prod_univ_two, ← Real.exp_add, add_div]
            rw [hprod]
            change Integrable (fun ω : Fin 2 → ℝ ↦ ∏ b : Fin 2, Real.exp (|ω b| / 2))
              (stdRealGaussianPi 2)
            rw [stdRealGaussianPi_def]
            exact MeasureTheory.Integrable.fintype_prod fun _ ↦ integrable_exp_abs_gaussianReal)
          (fun x ω ↦ (abs_add_le (Real.cos (x 0) * ω 0) (Real.sin (x 0) * ω 1)).trans <| by
            rw [abs_mul, abs_mul]
            calc |Real.cos (x 0)| * |ω 0| + |Real.sin (x 0)| * |ω 1|
                ≤ 1 * |ω 0| + 1 * |ω 1| := add_le_add
                  (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (x 0)) (abs_nonneg _))
                  (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (x 0)) (abs_nonneg _))
              _ = |ω 0| + |ω 1| := by ring)
          (Finset.measurable_prod Finset.univ fun i _ ↦
            (scaledHermite (k i) _).continuous.measurable.comp <| by
              have hx : Measurable fun p : (Fin m → EuclideanSpace ℝ (Fin 1)) × (Fin 2 → ℝ) ↦
                  p.1 i 0 := (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp
                ((measurable_pi_apply i).comp measurable_fst)
              exact ((Real.continuous_cos.measurable.comp hx).mul
                  ((measurable_pi_apply 0).comp measurable_snd)).add
                ((Real.continuous_sin.measurable.comp hx).mul
                  ((measurable_pi_apply 1).comp measurable_snd)))
      integrable_concreteIntegrand := fun G ↦ by
        have _ := isFiniteMeasure_unitIntervalDomain_pi G.nv
        refine Integrable.of_bound
          (measurable_concreteIntegrand (Real.continuous_cos.measurable.comp
            (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable) G).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun _ ↦ ?_)
        rw [concreteIntegrand_def, Real.norm_eq_abs, Finset.abs_prod]
        simp_rw [edgeWeight_def]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun _ _ ↦ Real.abs_cos_le_one _ }

/-- Non-vacuous constant centered Gaussian field on `[0, 1] \subset \mathbb{R}`:
`X(x, \omega) = \omega` under `gaussianReal 0 1`, with constant covariance kernel `K(z) = 1`. -/
theorem isCenteredGaussianField_const :
    IsCenteredGaussianField unitIntervalDomain (fun _ ↦ (1 : ℝ))
      (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1) := by
  have hgram : ∀ {m : ℕ}, (Matrix.of fun _ _ : Fin m ↦ (1 : ℝ)).PosSemidef := fun {m} ↦ by
    let A : Matrix (Fin 1) (Fin m) ℝ := Matrix.of fun _ _ ↦ 1
    have hEq : (Matrix.of fun _ _ : Fin m ↦ (1 : ℝ)) = Aᴴ * A := by
      ext i j; simp [A, Matrix.mul_apply]
    rw [hEq]; exact Matrix.posSemidef_conjTranspose_mul_self A
  refine
    { isProbabilityMeasure := inferInstance
      measurableSet_domain := measurableSet_unitIntervalDomain
      volume_ne_top := by rw [volume_unitIntervalDomain]; exact ENNReal.one_ne_top
      kernel_symm := fun _ ↦ rfl
      measurable_kernel := measurable_const
      cov_posSemidef := fun _ _ ↦ hgram
      hasLaw_fin := fun {m} _ _ ↦ by
        let S : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun _ _ ↦ 1
        let f : ℝ → EuclideanSpace ℝ (Fin m) := fun ω ↦ WithLp.toLp 2 fun _ ↦ ω
        have hf_meas : Measurable f := (MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp
          (Measurable.of_eval fun _ ↦ measurable_id)
        refine ⟨hf_meas.aemeasurable, ?_⟩
        apply Measure.ext_of_charFun; ext t
        rw [charFun_apply, integral_map hf_meas.aemeasurable (by fun_prop),
          charFun_multivariateGaussian hgram]
        have hinner : ∀ ω : ℝ, ⟪f ω, t⟫ = (∑ i : Fin m, t i) * ω := fun ω ↦ by
          rw [real_inner_comm, EuclideanSpace.inner_eq_star_dotProduct]
          simp only [dotProduct, star_trivial, f, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [hinner]
        have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := 1) (∑ i : Fin m, t i)
        rw [charFun_apply_real] at hcf
        have hquad : (∑ i : Fin m, t i) ^ 2 = dotProduct (WithLp.ofLp t) (S *ᵥ WithLp.ofLp t) := by
          simp only [sq, dotProduct, Matrix.mulVec, S, Matrix.of_apply, one_mul, Finset.sum_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        have hquadC : ((∑ i : Fin m, t i : ℝ) : ℂ) ^ 2 =
            ↑(dotProduct (WithLp.ofLp t) (S *ᵥ WithLp.ofLp t)) := by exact_mod_cast hquad
        simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
        change (∫ x : ℝ, Complex.exp (↑((∑ i : Fin m, t i) * x) * Complex.I) ∂gaussianReal 0 1) =
          Complex.exp (-(↑(dotProduct (WithLp.ofLp t) (S *ᵥ WithLp.ofLp t)) / 2))
        rw [← hquadC]; simpa [mul_comm, mul_assoc] using hcf
      integrable_prod_scaledHermite := fun {m} k ↦
        integrable_prod_poly_of_exp_bound k (g := fun ω : ℝ ↦ |ω|) abs_nonneg
          integrable_exp_abs_gaussianReal (fun _ _ ↦ le_rfl)
          (Finset.measurable_prod Finset.univ fun i _ ↦
            (scaledHermite (k i) 1).continuous.measurable.comp measurable_snd)
      integrable_concreteIntegrand := fun G ↦ by
        have _ := isFiniteMeasure_unitIntervalDomain_pi G.nv
        exact Integrable.of_bound
          (measurable_concreteIntegrand measurable_const G).aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun _ ↦ by simp [concreteIntegrand_def, edgeWeight_def]) }

private def cycle4Graph : Graph (Fin 4) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink := fun e u v ↦ (u = e ∧ v = e + 1) ∨ (v = e ∧ u = e + 1)
  isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h1 h2 ↦ by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink := fun e ↦ ⟨fun _ ↦ ⟨e, e + 1, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩

private def concreteCycle4 : ConcreteDiagram where
  nv := 4
  ne := 4
  graph := cycle4Graph
  vertexSet_eq := rfl
  edgeSet_eq := rfl
  loopless := ⟨fun e _ h ↦ by
    rw [← Graph.isLink_self_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    · have : e = e + 1 := h1.symm.trans h2; fin_cases e <;> simp at this⟩
  connected := by
    rw [Graph.connected_iff_forall_reachable]; refine ⟨⟨0, trivial⟩, fun u v _ _ ↦ ?_⟩
    have hstep : ∀ a : Fin 4, cycle4Graph.Reachable a (a + 1) :=
      fun a ↦ Graph.IsLink.reachable (e := a) (Or.inl ⟨rfl, rfl⟩)
    have h0 : ∀ a : Fin 4, cycle4Graph.Reachable 0 a := fun a ↦ by
      fin_cases a
      · exact Graph.Reachable.refl (show (0 : Fin 4) ∈ cycle4Graph.vertexSet from trivial)
      · exact hstep 0
      · exact (hstep 0).trans (hstep 1)
      · exact ((hstep 0).trans (hstep 1)).trans (hstep 2)
    exact (h0 u).symm.trans (h0 v)
  ne_pos := by omega

private theorem concreteCycle4_countingMapRaw :
    concreteCycle4.countingMapRaw = Finsupp.single 2 4 := by
  have harity : ∀ v : Fin concreteCycle4.nv, concreteCycle4.arity v = 2 := fun v ↦ by
    rw [ConcreteDiagram.arity_eq_card_incEdges concreteCycle4 v]
    let castV : Fin concreteCycle4.nv ≃ Fin 4 := finCongr rfl
    let castE : Fin concreteCycle4.ne ≃ Fin 4 := finCongr rfl
    let v4 : Fin 4 := castV v
    have hbij : (concreteCycle4.incEdges v).card = ({v4, v4 - 1} : Finset (Fin 4)).card := by
      refine Finset.card_bij (fun e _ ↦ castE e) ?_ (fun _ _ _ _ h ↦ castE.injective h) ?_
      · intro e he
        rw [ConcreteDiagram.mem_incEdges concreteCycle4] at he
        change cycle4Graph.Inc (castE e) v4 at he
        obtain ⟨_, h⟩ := he
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases h with ⟨hv, _⟩ | ⟨_, hv⟩
        · exact Or.inl hv.symm
        · exact Or.inr (eq_sub_of_add_eq hv.symm)
      · intro e he
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        refine ⟨castE.symm e, (ConcreteDiagram.mem_incEdges concreteCycle4).mpr ?_,
          castE.apply_symm_apply e⟩
        change cycle4Graph.Inc e v4
        rcases he with rfl | rfl
        · exact ⟨v4 + 1, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨v4 - 1, Or.inr ⟨rfl, (sub_add_cancel v4 1).symm⟩⟩
    have hne : v4 ≠ v4 - 1 := by
      have hneAll : ∀ x : Fin 4, x ≠ x - 1 := by decide
      exact hneAll v4
    rw [hbij, Finset.card_pair hne]
  rw [ConcreteDiagram.countingMapRaw_def]
  change (∑ v : Fin concreteCycle4.nv, Finsupp.single (concreteCycle4.arity v) 1) = _
  simp_rw [harity]; rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [show concreteCycle4.nv = 4 from rfl]
  ext k; simp [Finsupp.single_apply]

/-- Populated multi-index `z_2^2` (two `2`-valent vertices). -/
noncomputable def z2_2 : MultiIndex :=
  ⟨Finsupp.single 2 2, (isPopulatedMultiIndex_iff _).mpr
    ⟨(concreteBanana 2 (by omega)).toFeynmanDiagram, by
      rw [countingMapRaw_mk, concreteBanana_countingMapRaw]⟩⟩

/-- Populated multi-index `z_2^4` (four `2`-valent vertices). -/
noncomputable def z2_4 : MultiIndex :=
  ⟨Finsupp.single 2 4, (isPopulatedMultiIndex_iff _).mpr
    ⟨concreteCycle4.toFeynmanDiagram, by
      rw [countingMapRaw_mk, concreteCycle4_countingMapRaw]⟩⟩

private theorem multiIndexForestDecomps_z2_2 : multiIndexForestDecomps z2_2 = ∅ := by
  ext M; simp only [Finset.notMem_empty, iff_false]
  intro hM
  have h2 := two_le_sum_of_mem_multiIndexForestDecomps hM
  have hnorm : forestMultiNorm M = 2 := by
    rw [← multiNorm_forestTotalMultiIndexM, (mem_multiIndexForestDecomps.mp hM).1, z2_2,
      multiNorm_single]
  have hge : 2 * (M.sum fun _ c ↦ c) ≤ forestMultiNorm M := by
    rw [forestMultiNorm_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun γ _ ↦ by have := MultiIndex.two_le_multiNorm γ; nlinarith
  omega

private theorem multiIndexForestDecomps_z2_4 :
    multiIndexForestDecomps z2_4 = {Finsupp.single z2_2 2} := by
  ext M; simp only [Finset.mem_singleton]
  constructor
  · intro hM
    have htot := (mem_multiIndexForestDecomps.mp hM).1
    have h2 := two_le_sum_of_mem_multiIndexForestDecomps hM
    have hnorm : forestMultiNorm M = 4 := by
      rw [← multiNorm_forestTotalMultiIndexM, htot, z2_4, multiNorm_single]
    have hsum2 : (M.sum fun _ c ↦ c) = 2 := by
      have hge : 2 * (M.sum fun _ c ↦ c) ≤ forestMultiNorm M := by
        rw [forestMultiNorm_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
        exact Finset.sum_le_sum fun γ _ ↦ by have := MultiIndex.two_le_multiNorm γ; nlinarith
      omega
    have hall : ∀ γ ∈ M.support, γ = z2_2 := fun γ hγ ↦ by
      have hγnorm : multiNorm γ.1 = 2 := by
        by_contra hne
        have h3 : 3 ≤ multiNorm γ.1 := by have := MultiIndex.two_le_multiNorm γ; omega
        have hge : 2 * (M.sum fun _ c ↦ c) + 1 ≤ forestMultiNorm M := by
          rw [forestMultiNorm_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum,
            ← Finset.add_sum_erase _ _ hγ, ← Finset.add_sum_erase _ _ hγ]
          have hrest : ∑ δ ∈ M.support.erase γ, 2 * M δ ≤
              ∑ δ ∈ M.support.erase γ, M δ * multiNorm δ.1 :=
            Finset.sum_le_sum fun δ _ ↦ by have := MultiIndex.two_le_multiNorm δ; nlinarith
          have hMγ := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hγ); nlinarith
        omega
      have hzero : ∀ k : ℕ, k ≠ 2 → γ.1 k = 0 := fun k hk ↦ by
        have htotk : (forestTotalMultiIndexM M) k = 0 := by
          rw [htot]; change (Finsupp.single 2 4) k = 0; simp [Ne.symm hk]
        rw [forestTotalMultiIndexM_def, Finsupp.sum] at htotk
        have htotk' : ∑ δ ∈ M.support, M δ * δ.1 k = 0 := by
          change (Finsupp.applyAddHom k) (∑ δ ∈ M.support, M δ • δ.1) = 0 at htotk
          rw [map_sum] at htotk; simpa [Finsupp.applyAddHom_apply] using htotk
        have hle := Finset.single_le_sum (f := fun δ ↦ M δ * δ.1 k) (fun _ _ ↦ Nat.zero_le _) hγ
        exact (Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero (htotk' ▸ hle))).resolve_left
          (Finsupp.mem_support_iff.mp hγ)
      apply Subtype.ext; ext k
      by_cases hk : k = 2
      · subst hk
        have hsupp : γ.1.support ⊆ {2} := fun r hr ↦ Finset.mem_singleton.mpr <|
          by_contra fun hr2 ↦ Finsupp.mem_support_iff.mp hr (hzero r hr2)
        have h2eq : multiNorm γ.1 = γ.1 2 := by
          rw [multiNorm_def, Finsupp.sum,
            Finset.sum_subset hsupp (fun r _ hr ↦ Finsupp.notMem_support_iff.mp hr),
            Finset.sum_singleton]
        rw [← h2eq, hγnorm]; change 2 = (Finsupp.single 2 2) 2; simp
      · rw [hzero k hk]; change 0 = (Finsupp.single 2 2) k; simp [Ne.symm hk]
    ext γ
    by_cases hγ : γ = z2_2
    · subst hγ
      have hsupp : M.support ⊆ {z2_2} := fun δ hδ ↦ Finset.mem_singleton.mpr (hall δ hδ)
      rw [Finsupp.sum, Finset.sum_subset hsupp (fun δ _ hδ ↦ Finsupp.notMem_support_iff.mp hδ),
        Finset.sum_singleton] at hsum2
      simp [hsum2]
    · simp only [Finsupp.single_apply, Ne.symm hγ, ↓reduceIte]; by_contra hne
      exact hγ (hall γ (Finsupp.mem_support_iff.mpr hne))
  · rintro rfl; rw [mem_multiIndexForestDecomps]
    refine ⟨by rw [forestTotalMultiIndexM_single, z2_2, z2_4, Finsupp.smul_single, smul_eq_mul],
      fun hEq ↦ ?_⟩
    have hval := congrFun (congrArg DFunLike.coe hEq) z2_2
    have hne : z2_2 ≠ z2_4 := fun h ↦ by
      have := congrFun (congrArg (fun x : MultiIndex ↦ (x.1 : ℕ → ℕ)) h) 2
      simp [z2_2, z2_4] at this
    simp [hne] at hval

private theorem integral_scaledHermite_two_pow_two_gaussianReal :
    ∫ ω : ℝ, ((scaledHermite 2 1).eval ω) ^ 2 ∂(gaussianReal 0 1) = 2 := by
  have hlaw : HasLaw (fun ω : ℝ ↦ WithLp.toLp 2 ![ω, ω])
      (multivariateGaussian 0 (Matrix.of fun _ _ : Fin 2 ↦ (1 : ℝ))) (gaussianReal 0 1) := by
    convert isCenteredGaussianField_const.hasLaw_fin
      (fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : ℝ))
      (fun _ ↦ by simp [unitIntervalDomain]) using 2
    exact PiLp.ext fun i ↦ by fin_cases i <;> rfl
  have hpsd := isCenteredGaussianField_const.cov_posSemidef
    (fun _ : Fin 2 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ by simp [unitIntervalDomain])
  simpa [sq, Nat.factorial] using lemma_expectation hlaw hpsd 2 2

private theorem integral_scaledHermite_two_pow_four_gaussianReal :
    ∫ ω : ℝ, ((scaledHermite 2 1).eval ω) ^ 4 ∂(gaussianReal 0 1) = 60 := by
  have hlaw1 := isCenteredGaussianField_const.hasLaw_fin
    (fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ by simp [unitIntervalDomain])
  have hpsd1 := isCenteredGaussianField_const.cov_posSemidef
    (fun _ : Fin 1 ↦ WithLp.toLp 2 fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ by simp [unitIntervalDomain])
  have hmom : ∀ n : ℕ, (∫ ω : ℝ, ω ^ (2 * n) ∂(gaussianReal 0 1)) = ((2 * n - 1)‼ : ℝ) := fun n ↦ by
    have h := integral_prod_of_hasLaw_multivariateGaussian_zero hlaw1 hpsd1
      (Finset.univ : Finset (Fin (2 * n))) (fun _ ↦ 0)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h; rw [h]
    have hcov : ∫ ω : ℝ, ω * ω ∂(gaussianReal 0 1) = 1 := by
      simpa using integral_mul_of_hasLaw_multivariateGaussian_zero hlaw1 hpsd1 0 0
    have hpair : ∀ Q ∈ Finset.univ.filter (fun Q : Finpartition (Finset.univ : Finset (Fin (2 * n)))
        ↦ Q.IsPairing),
        (∏ B ∈ Q.parts, pairBlockWeight (fun _ _ ↦ ∫ ω : ℝ, ω * ω ∂(gaussianReal 0 1)) B) = 1 :=
      fun Q hQ ↦ Finset.prod_eq_one fun B hB ↦ by
        obtain ⟨_, _, hab, rfl⟩ := Finset.card_eq_two.mp
          (Finpartition.isPairing_iff.mp (Finset.mem_filter.mp hQ).2 B hB)
        rw [pairBlockWeight_pair hab rfl, hcov]
    rw [Finset.sum_congr rfl hpair, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finpartition.card_filter_isPairing_fin (2 * n)]; simp [even_two_mul n]
  have hint : ∀ r : ℕ, Integrable (fun ω : ℝ ↦ ω ^ r) (gaussianReal 0 1) := fun r ↦ by
    simpa using integrable_prod_of_hasLaw_multivariateGaussian_zero hlaw1
      (Finset.univ : Finset (Fin r)) (fun _ ↦ 0)
  have h86 : Integrable (fun ω : ℝ ↦ ω ^ 8 - 4 * ω ^ 6) (gaussianReal 0 1) :=
    (hint 8).sub ((hint 6).const_mul 4)
  have h864 : Integrable (fun ω : ℝ ↦ ω ^ 8 - 4 * ω ^ 6 + 6 * ω ^ 4) (gaussianReal 0 1) :=
    h86.add ((hint 4).const_mul 6)
  have h8642 : Integrable (fun ω : ℝ ↦ ω ^ 8 - 4 * ω ^ 6 + 6 * ω ^ 4 - 4 * ω ^ 2)
      (gaussianReal 0 1) := h864.sub ((hint 2).const_mul 4)
  have hexp : (fun ω : ℝ ↦ ((scaledHermite 2 1).eval ω) ^ 4) =
      (fun ω : ℝ ↦ ((((ω ^ 8 - 4 * ω ^ 6) + 6 * ω ^ 4) - 4 * ω ^ 2) + 1)) := by
    ext ω; rw [scaledHermite_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]; ring
  rw [hexp, integral_add h8642 (integrable_const 1), integral_sub h864 ((hint 2).const_mul 4),
    integral_add h86 ((hint 4).const_mul 6), integral_sub (hint 8) ((hint 6).const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const,
    hmom 4, hmom 3, hmom 2, hmom 1]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul]
  norm_num [Nat.doubleFactorial]

private theorem const_field_exp_z2 (c : ℕ) (hc : c ≠ 0) (β : MultiIndex)
    (hβ : β.1 = Finsupp.single 2 c) :
    (∫ ω : ℝ, (∏ k ∈ β.1.support,
        (∫ _x in unitIntervalDomain, (scaledHermite k 1).eval ω) ^ (β.1 k))
      ∂(gaussianReal 0 1)) =
      ∫ ω : ℝ, ((scaledHermite 2 1).eval ω) ^ c ∂(gaussianReal 0 1) :=
  integral_congr_ae <| Filter.Eventually.of_forall fun _ ↦ by
    dsimp only
    rw [hβ, Finsupp.support_single 2 hc, Finset.prod_singleton, Finsupp.single_eq_same]
    simp [Measure.real, volume_unitIntervalDomain]

/-- On the constant unit-variance Gaussian field over `[0, 1]`, the repaired multi-index valuation
evaluates to `\Pi_{\mathbf{M}}(z_2^4) = 48`. -/
theorem erratum1_piM_z2_4 :
    piM unitIntervalDomain (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1) z2_4 = 48 := by
  have hz2_2 : piM unitIntervalDomain (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1)
      z2_2 = 2 := by
    rw [piM_eq, multiIndexForestDecomps_z2_2, Finset.sum_empty, sub_zero,
      const_field_exp_z2 2 (by omega) z2_2 rfl]
    exact integral_scaledHermite_two_pow_two_gaussianReal
  rw [piM_eq, multiIndexForestDecomps_z2_4, Finset.sum_singleton,
    const_field_exp_z2 4 (by omega) z2_4 rfl, integral_scaledHermite_two_pow_four_gaussianReal]
  have hcoeff : (rawSymmFactorM z2_4.1 : ℝ) /
      (forestSymmFactorM (Finsupp.single z2_2 2) : ℝ) = 3 := by
    rw [forestSymmFactorM_def, Finsupp.support_single z2_2 (by omega), Finset.prod_singleton,
      Finsupp.single_eq_same, symmFactorM_def, z2_4, z2_2, rawSymmFactorM_single,
      rawSymmFactorM_single]
    norm_num [Nat.factorial]
  rw [hcoeff, Finsupp.support_single z2_2 (by omega), Finset.prod_singleton, Finsupp.single_eq_same,
    hz2_2]
  norm_num

/-- On the constant unit-variance Gaussian field over `[0, 1]`,
`\Pi_{\mathbf{F}}(\mathcal{P}(z_2^4)) = 48`. -/
theorem erratum1_piFAlg_mapPAlg_z2_4 :
    piFAlg unitIntervalDomain (fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl) (mapPAlg (MvPolynomial.X z2_4)) =
      48 := by
  have _ := isCenteredGaussianField_const
  rw [← coro_commute unitIntervalDomain (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1)
    z2_4]
  exact erratum1_piM_z2_4

/-- On the constant unit-variance Gaussian field over `[0, 1]`, the verbatim unadjusted formula
`eq:valuation_M` (omitting `1 / \prod_j r_j!`) evaluates to `36` on `z_2^4`. -/
theorem erratum1_piMUnadjusted_z2_4 :
    piMUnadjusted unitIntervalDomain (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1)
      z2_4 = 36 := by
  have hz2_2 : piMUnadjusted unitIntervalDomain (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω)
      (gaussianReal 0 1) z2_2 = 2 := by
    rw [piMUnadjusted_eq, multiIndexForestDecomps_z2_2, Finset.sum_empty, sub_zero,
      const_field_exp_z2 2 (by omega) z2_2 rfl]
    exact integral_scaledHermite_two_pow_two_gaussianReal
  rw [piMUnadjusted_eq, multiIndexForestDecomps_z2_4, Finset.sum_singleton,
    const_field_exp_z2 4 (by omega) z2_4 rfl, integral_scaledHermite_two_pow_four_gaussianReal]
  have hcoeff : unadjustedForestCoeff z2_4.1 (Finsupp.single z2_2 2) = 6 := by
    rw [unadjustedForestCoeff_def, Finsupp.support_single z2_2 (by omega), z2_4,
      Finsupp.support_single 2 (by omega), Finset.prod_singleton, Finset.prod_singleton,
      Finsupp.single_eq_same, Finsupp.single_eq_same, z2_2, Finsupp.single_eq_same]
    norm_num [Nat.factorial]
  rw [hcoeff, Finsupp.support_single z2_2 (by omega), Finset.prod_singleton, Finsupp.single_eq_same,
    hz2_2]
  norm_num

/-- **Note 1 counterexample**: verbatim `eq:valuation_M` (`multi_indices_QFT.tex`, `L2461–2465`,
omitting `1 / \prod_j r_j!`) fails to satisfy `coro:commute` on `z_2^4`, yielding `36 \ne 48`
while the repaired valuation `piM` matches `\Pi_{\mathbf{F}} \circ \mathcal{P}` (`= 48`). -/
theorem erratum1_unadjusted_piM_ne :
    piMUnadjusted unitIntervalDomain (fun _ ↦ (1 : ℝ)) (fun _ (ω : ℝ) ↦ ω) (gaussianReal 0 1)
        z2_4 ≠
      piFAlg unitIntervalDomain (fun _ ↦ (1 : ℝ)) (fun _ ↦ rfl)
        (mapPAlg (MvPolynomial.X z2_4)) := by
  rw [erratum1_piMUnadjusted_z2_4, erratum1_piFAlg_mapPAlg_z2_4]
  norm_num

end

end Papers.arxiv_2501_08151
