module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seokhun Park, Insung Kong, Yongchan Choi,
   Chanmoo Park, Yongdai Kim, "Tensor Product Neural Networks for Functional ANOVA Model",
   arXiv:2502.15215 (v5), https://arxiv.org/abs/2502.15215. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Papers.arxiv_2502_15215.Defs
public import Papers.arxiv_2502_15215.DensityPartition
public import Papers.arxiv_2502_15215.MultiDimBumpApprox
public import Papers.arxiv_2502_15215.OneDimApproximation

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Multi-Dimensional TPNN Universal Approximation

Formalization of Lemma A.3 (`\label{lemma:multi_decompose}`), Theorem 3.3 (`\label{thm_approx}`),
and Corollary 3.4 (`\label{cor_approx}`) of Park–Kong–Choi–Park–Kim, "Tensor Product Neural
Networks for Functional ANOVA Model" (`arXiv:2502.15215v5`). All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2502.15215».multiDecompWeights`,
  `Papers.«arxiv-2502.15215».multiBumpApprox_eq_sum_tpnn_explicit`,
  `Papers.«arxiv-2502.15215».lemma_multi_decompose`: Lemma A.3 decomposing the multi-dimensional
  bump ensemble $f_{\mathcal{E}, S}$ into $(K - 1)^{|S|}$ TPNN basis neurons.
* `Papers.«arxiv-2502.15215».theorem_approx`: Theorem 3.3 proving uniform approximation of any
  Lipschitz `SumToZero` component $g_{0, S}$ (`1 ≤ S.card`) by a `tpnnComponent` with $K_S \ge 1$
  neurons at rate $O(|S| / (K_S^{1/|S|} + 1))$.
* `Papers.«arxiv-2502.15215».corollary_approx`: Corollary 3.4 proving uniform approximation of a
  componentwise Lipschitz `SumToZero` `gaModel` (`1 ≤ p`, `1 ≤ d`) by an `anovaTPNN`.
* `Papers.«arxiv-2502.15215».nonvacuous_corollary_approx`: intended-domain non-vacuity check on a
  nontrivial 2D interaction model over $[0, 1]^2$.

## Source correspondence

* Appendix A.2, Lemma A.3 (`\label{lemma:multi_decompose}`, `main.tex:1455-1496`):
  `multiDecompWeights`, `multiBumpApprox_eq_sum_tpnn_explicit`, `lemma_multi_decompose`.
* Section 3.3, Theorem 3.3 (`\label{thm_approx}`, `main.tex:537-550`): `theorem_approx`.
* Section 3.3, Corollary 3.4 (`\label{cor_approx}`, `main.tex:561-574`): `corollary_approx`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal NNReal

namespace Papers.arxiv_2502_15215

section MultiDecompose

/-- Multi-dimensional linear decomposition weights converting zero-mean bump coefficients `δ`
over `(S → Fin K)` into TPNN weights over `(S → Fin (K - 1))`. -/
def multiDecompWeights {p : ℕ} (μ : Fin p → Measure ℝ) {S : Finset (Fin p)}
    (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ) (δ : (S → Fin K) → ℝ)
    (m : S → Fin (K - 1)) : ℝ :=
  ∑ k : S → Fin K, δ k * ∏ j : S, bumpDecompMatrix (μ j.1) (χ j) γ K (m j) (k j)

/-- Unfolding lemma for `multiDecompWeights`. -/
lemma multiDecompWeights_def {p : ℕ} (μ : Fin p → Measure ℝ) {S : Finset (Fin p)}
    (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ) (δ : (S → Fin K) → ℝ) :
    multiDecompWeights μ χ γ K δ = fun m ↦
      ∑ k : S → Fin K, δ k * ∏ j : S, bumpDecompMatrix (μ j.1) (χ j) γ K (m j) (k j) := rfl

/-- Pointwise evaluation of `multiDecompWeights`. -/
@[simp, grind =]
lemma multiDecompWeights_apply {p : ℕ} (μ : Fin p → Measure ℝ) {S : Finset (Fin p)}
    (χ : S → ℕ → ℝ) (γ : ℝ) (K : ℕ) (δ : (S → Fin K) → ℝ) (m : S → Fin (K - 1)) :
    multiDecompWeights μ χ γ K δ m =
      ∑ k : S → Fin K, δ k * ∏ j : S, bumpDecompMatrix (μ j.1) (χ j) γ K (m j) (k j) := rfl

private lemma centered_bumpApprox_eq_multiBumpApprox {p : ℕ} {S : Finset (Fin p)}
    {X : Fin p → Set ℝ} {μ : Fin p → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (a b pL pU : S → ℝ) (ρ : S → ℝ → ℝ)
    (hX : ∀ j : S, X j.1 = Set.Icc (a j) (b j))
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    (hab : ∀ j : S, a j < b j) (hpL : ∀ j : S, 0 < pL j)
    (hρm : ∀ j : S, AEMeasurable (ρ j) (volume.restrict (Set.Icc (a j) (b j))))
    (hρb : ∀ j : S, ∀ x ∈ Set.Icc (a j) (b j), pL j ≤ ρ j x ∧ ρ j x ≤ pU j)
    {L : ℝ≥0} {g₀S : (S → ℝ) → ℝ}
    (hLip : LipschitzOnWith L g₀S {z : S → ℝ | ∀ j : S, z j ∈ X j.1})
    (hsz : SumToZero X μ S g₀S) {K : ℕ} (hK : 1 ≤ K) (z : S → ℝ) :
    let χ : S → ℕ → ℝ := fun j ↦ quantilePartition (μ j.1) (a j) (b j) K
    let γ : ℝ := (K : ℝ)⁻¹ ^ 3
    let δ : (S → Fin K) → ℝ := multiBumpCoeff μ χ γ K g₀S
    multiBumpApprox χ γ K δ z =
      ∑ k : S → Fin K, δ k *
        ∏ j : S, (bumpBasis (χ j) γ K (k j) (z j) - ∫ t, bumpBasis (χ j) γ K (k j) t ∂(μ j.1)) := by
  intro χ γ δ
  let evalU : Finset S → ℝ := fun U ↦
    ∑ k : S → Fin K, δ k *
      ((∏ j ∈ U, (bumpBasis (χ j) γ K (k j) (z j) - ∫ t, bumpBasis (χ j) γ K (k j) t ∂(μ j.1))) *
        (∏ j ∈ Uᶜ, bumpBasis (χ j) γ K (k j) (z j)))
  have hbase : evalU ∅ = multiBumpApprox χ γ K δ z := by
    simp [evalU, multiBumpApprox_apply]
  have htop : evalU Finset.univ =
      ∑ k : S → Fin K, δ k *
        ∏ j : S, (bumpBasis (χ j) γ K (k j) (z j) -
          ∫ t, bumpBasis (χ j) γ K (k j) t ∂(μ j.1)) := by
    simp only [evalU, Finset.compl_univ, Finset.prod_empty, mul_one]
  have hstep : ∀ U : Finset S, evalU U = evalU ∅ := by
    intro U
    induction U using Finset.induction_on with
    | empty => rfl
    | @insert j₀ U hj₀ ih =>
        suffices hdiff : evalU U - evalU (insert j₀ U) = 0 by linarith
        have hj₀c : j₀ ∈ Uᶜ := Finset.mem_compl.mpr hj₀
        have hc_eq : Uᶜ.erase j₀ = (insert j₀ U)ᶜ := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_compl, Finset.mem_insert]
          tauto
        have hterm_diff : ∀ k : S → Fin K,
            δ k * ((∏ j ∈ U, (bumpBasis (χ j) γ K (k j) (z j) -
                ∫ t, bumpBasis (χ j) γ K (k j) t ∂(μ j.1))) *
              (∏ j ∈ Uᶜ, bumpBasis (χ j) γ K (k j) (z j))) -
            δ k * ((∏ j ∈ insert j₀ U, (bumpBasis (χ j) γ K (k j) (z j) -
                ∫ t, bumpBasis (χ j) γ K (k j) t ∂(μ j.1))) *
              (∏ j ∈ (insert j₀ U)ᶜ, bumpBasis (χ j) γ K (k j) (z j))) =
            (δ k * ∫ t, bumpBasis (χ j₀) γ K (k j₀) t ∂(μ j₀.1)) *
              ((∏ j ∈ U, (bumpBasis (χ j) γ K (k j) (z j) -
                  ∫ t, bumpBasis (χ j) γ K (k j) t ∂(μ j.1))) *
                (∏ j ∈ (insert j₀ U)ᶜ, bumpBasis (χ j) γ K (k j) (z j))) := fun k ↦ by
          rw [Finset.prod_insert hj₀, ← Finset.mul_prod_erase Uᶜ _ hj₀c, hc_eq]
          ring
        change (∑ k : S → Fin K, _) - (∑ k : S → Fin K, _) = 0
        rw [← Finset.sum_sub_distrib]
        simp_rw [hterm_diff]
        let e : ((S → Fin K) ≃ ({i : S // i ≠ j₀} → Fin K) × Fin K) :=
          { toFun := fun k ↦ (fun i ↦ k i.1, k j₀)
            invFun := fun q i ↦ if hi : i = j₀ then q.2 else q.1 ⟨i, hi⟩
            left_inv := fun k ↦ funext fun i ↦ by
              by_cases hi : i = j₀ <;> simp [hi]
            right_inv := fun ⟨k', r⟩ ↦ Prod.ext (funext fun i ↦ by simp [i.2]) (by simp) }
        rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun k' _ ↦ ?_
        let kBase : S → Fin K := fun i ↦ if hi : i = j₀ then ⟨0, hK⟩ else k' ⟨i, hi⟩
        have hconst : ∀ r : Fin K,
            (δ (e.symm (k', r)) * ∫ t, bumpBasis (χ j₀) γ K (e.symm (k', r) j₀) t ∂(μ j₀.1)) *
              ((∏ j ∈ U, (bumpBasis (χ j) γ K (e.symm (k', r) j) (z j) -
                  ∫ t, bumpBasis (χ j) γ K (e.symm (k', r) j) t ∂(μ j.1))) *
                (∏ j ∈ (insert j₀ U)ᶜ, bumpBasis (χ j) γ K (e.symm (k', r) j) (z j))) =
            (δ (Function.update kBase j₀ r) * ∫ t, bumpBasis (χ j₀) γ K r t ∂(μ j₀.1)) *
              ((∏ j ∈ U, (bumpBasis (χ j) γ K (kBase j) (z j) -
                  ∫ t, bumpBasis (χ j) γ K (kBase j) t ∂(μ j.1))) *
                (∏ j ∈ (insert j₀ U)ᶜ, bumpBasis (χ j) γ K (kBase j) (z j))) := fun r ↦ by
          have he_upd : e.symm (k', r) = Function.update kBase j₀ r := by
            funext i
            by_cases hi : i = j₀
            · subst hi; simp [e]
            · simp [e, kBase, hi]
          rw [he_upd, Function.update_self]
          have hp1 : ∏ j ∈ U, (bumpBasis (χ j) γ K (Function.update kBase j₀ r j) (z j) -
                ∫ t, bumpBasis (χ j) γ K (Function.update kBase j₀ r j) t ∂(μ j.1)) =
              ∏ j ∈ U, (bumpBasis (χ j) γ K (kBase j) (z j) -
                ∫ t, bumpBasis (χ j) γ K (kBase j) t ∂(μ j.1)) :=
            Finset.prod_congr rfl fun j hj ↦ by
              have hne : j ≠ j₀ := fun h ↦ hj₀ (h ▸ hj)
              rw [Function.update_of_ne hne]
          have hp2 : ∏ j ∈ (insert j₀ U)ᶜ,
                bumpBasis (χ j) γ K (Function.update kBase j₀ r j) (z j) =
              ∏ j ∈ (insert j₀ U)ᶜ, bumpBasis (χ j) γ K (kBase j) (z j) :=
            Finset.prod_congr rfl fun j hj ↦ by
              have hne : j ≠ j₀ :=
                fun h ↦ (Finset.mem_compl.mp hj) (h ▸ Finset.mem_insert_self j₀ U)
              rw [Function.update_of_ne hne]
          rw [hp1, hp2]
        simp_rw [hconst, ← Finset.sum_mul]
        rw [sum_multiBumpCoeff_mul_integral_eq_zero a b pL pU ρ hX hμ hab hpL hρm hρb hLip hsz hK
          kBase j₀, zero_mul]
  rw [← hbase, ← htop, hstep Finset.univ]

/-- Explicit tensor-product TPNN identity for `multiBumpApprox` (Appendix A.2,
`\label{lemma:multi_decompose}`), indexed directly over `S → Fin (K - 1)`. -/
theorem multiBumpApprox_eq_sum_tpnn_explicit {p : ℕ} {S : Finset (Fin p)}
    {X : Fin p → Set ℝ} {μ : Fin p → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (a b pL pU : S → ℝ) (ρ : S → ℝ → ℝ)
    (hX : ∀ j : S, X j.1 = Set.Icc (a j) (b j))
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    (hab : ∀ j : S, a j < b j) (hpL : ∀ j : S, 0 < pL j)
    (hρm : ∀ j : S, AEMeasurable (ρ j) (volume.restrict (Set.Icc (a j) (b j))))
    (hρb : ∀ j : S, ∀ x ∈ Set.Icc (a j) (b j), pL j ≤ ρ j x ∧ ρ j x ≤ pU j)
    {L : ℝ≥0} {g₀S : (S → ℝ) → ℝ}
    (hLip : LipschitzOnWith L g₀S {z : S → ℝ | ∀ j : S, z j ∈ X j.1})
    (hsz : SumToZero X μ S g₀S) {K : ℕ} (hK : 2 ≤ K) (z : S → ℝ) :
    let χ : S → ℕ → ℝ := fun j ↦ quantilePartition (μ j.1) (a j) (b j) K
    let γ : ℝ := (K : ℝ)⁻¹ ^ 3
    let δ : (S → Fin K) → ℝ := multiBumpCoeff μ χ γ K g₀S
    multiBumpApprox χ γ K δ z =
      ∑ m : S → Fin (K - 1),
        multiDecompWeights μ χ γ K δ m *
          tpnnBasis μ S (fun j ↦ χ j ((m j : ℕ) + 1)) (fun _ ↦ γ) z := by
  intro χ γ δ
  have hK1 : 1 ≤ K := by omega
  rw [centered_bumpApprox_eq_multiBumpApprox a b pL pU ρ hX hμ hab hpL hρm hρb hLip hsz hK1 z]
  have hsub : ∀ (k : S → Fin K) (j : S),
      bumpBasis (χ j) γ K (k j) (z j) - ∫ t, bumpBasis (χ j) γ K (k j) t ∂(μ j.1) =
        ∑ m : Fin (K - 1),
          bumpDecompMatrix (μ j.1) (χ j) γ K m (k j) *
            tpnnBasis1D (μ j.1) (χ j ((m : ℕ) + 1)) γ (z j) := fun k j ↦
    bumpBasis_sub_integral_eq_sum_decompMatrix (μ j.1) (χ j) γ hK (k j) (z j)
  have hprod : ∀ k : S → Fin K,
      (∏ j : S, (bumpBasis (χ j) γ K (k j) (z j) -
        ∫ t, bumpBasis (χ j) γ K (k j) t ∂(μ j.1))) =
      ∑ m : S → Fin (K - 1),
        (∏ j : S, bumpDecompMatrix (μ j.1) (χ j) γ K (m j) (k j)) *
          tpnnBasis μ S (fun j ↦ χ j ((m j : ℕ) + 1)) (fun _ ↦ γ) z := fun k ↦ by
    simp_rw [hsub k]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.prod_mul_distrib, tpnnBasis_apply]
  have hsum_k :
      (∑ k : S → Fin K, δ k *
          ∏ j : S, (bumpBasis (χ j) γ K (k j) (z j) -
            ∫ t, bumpBasis (χ j) γ K (k j) t ∂(μ j.1))) =
        ∑ k : S → Fin K, ∑ m : S → Fin (K - 1),
          δ k * ((∏ j : S, bumpDecompMatrix (μ j.1) (χ j) γ K (m j) (k j)) *
            tpnnBasis μ S (fun j ↦ χ j ((m j : ℕ) + 1)) (fun _ ↦ γ) z) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hprod k, Finset.mul_sum]
  dsimp only [χ, γ, δ]
  rw [hsum_k, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [multiDecompWeights_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Lemma A.3 (`\label{lemma:multi_decompose}`): for any `2 ≤ K` and any `L`-Lipschitz
`SumToZero` component `g₀S` on $\prod_{j \in S} [a_j, b_j]$, the multi-dimensional bump
approximation $f_{\mathcal{E}, S}$ is exactly represented by a `tpnnComponent` with
$(K - 1)^{|S|}$ basis neurons. -/
theorem lemma_multi_decompose {p : ℕ} {S : Finset (Fin p)}
    {X : Fin p → Set ℝ} {μ : Fin p → Measure ℝ} [∀ j, IsProbabilityMeasure (μ j)]
    (a b pL pU : S → ℝ) (ρ : S → ℝ → ℝ)
    (hX : ∀ j : S, X j.1 = Set.Icc (a j) (b j))
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    (hab : ∀ j : S, a j < b j) (hpL : ∀ j : S, 0 < pL j)
    (hρm : ∀ j : S, AEMeasurable (ρ j) (volume.restrict (Set.Icc (a j) (b j))))
    (hρb : ∀ j : S, ∀ x ∈ Set.Icc (a j) (b j), pL j ≤ ρ j x ∧ ρ j x ≤ pU j)
    {L : ℝ≥0} {g₀S : (S → ℝ) → ℝ}
    (hLip : LipschitzOnWith L g₀S {z : S → ℝ | ∀ j : S, z j ∈ X j.1})
    (hsz : SumToZero X μ S g₀S) {K : ℕ} (hK : 2 ≤ K) :
    let χ : S → ℕ → ℝ := fun j ↦ quantilePartition (μ j.1) (a j) (b j) K
    let γ : ℝ := (K : ℝ)⁻¹ ^ 3
    let δ : (S → Fin K) → ℝ := multiBumpCoeff μ χ γ K g₀S
    ∃ (β : Fin ((K - 1) ^ S.card) → ℝ) (b' γ' : Fin ((K - 1) ^ S.card) → S → ℝ),
      (∀ k j, 0 < γ' k j) ∧
      ∀ z : S → ℝ,
        multiBumpApprox χ γ K δ z =
          tpnnComponent μ S ((K - 1) ^ S.card) β b' γ' z := by
  intro χ γ δ
  have hcard : Fintype.card (S → Fin (K - 1)) = (K - 1) ^ S.card := by
    simp [Fintype.card_fin]
  let e : (S → Fin (K - 1)) ≃ Fin ((K - 1) ^ S.card) := Fintype.equivFinOfCardEq hcard
  let β : Fin ((K - 1) ^ S.card) → ℝ := fun k ↦ multiDecompWeights μ χ γ K δ (e.symm k)
  let b' : Fin ((K - 1) ^ S.card) → S → ℝ := fun k j ↦ χ j ((e.symm k j : ℕ) + 1)
  let γ' : Fin ((K - 1) ^ S.card) → S → ℝ := fun _ _ ↦ γ
  have hγ : 0 < γ := pow_pos (inv_pos.mpr (Nat.cast_pos.mpr (by omega))) 3
  refine ⟨β, b', γ', fun _ _ ↦ hγ, fun z ↦ ?_⟩
  rw [multiBumpApprox_eq_sum_tpnn_explicit a b pL pU ρ hX hμ hab hpL hρm hρb hLip hsz hK z,
    tpnnComponent_apply, ← Equiv.sum_comp e.symm]

end MultiDecompose

section UniversalApproximation

private lemma exists_nat_pow_sandwich {d K_S : ℕ} (hd : 1 ≤ d) (hKS : 1 ≤ K_S) :
    ∃ K : ℕ, 2 ≤ K ∧ (K - 1) ^ d ≤ K_S ∧ K_S < K ^ d := by
  let s : Finset ℕ := (Finset.Icc 1 K_S).filter (fun m ↦ m ^ d ≤ K_S)
  have h1 : 1 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hKS⟩, by simpa using hKS⟩
  let m : ℕ := s.max' ⟨1, h1⟩
  have hm_mem := Finset.mem_filter.mp (Finset.max'_mem s ⟨1, h1⟩)
  have hm_ge : 1 ≤ m := (Finset.mem_Icc.mp hm_mem.1).1
  have hm_pow : m ^ d ≤ K_S := hm_mem.2
  have hm1_gt : K_S < (m + 1) ^ d := by
    by_contra hle
    rw [not_lt] at hle
    have hm1_le : m + 1 ≤ K_S :=
      (Nat.le_self_pow (by omega : d ≠ 0) (m + 1)).trans hle
    have hm1_mem : m + 1 ∈ s :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hm1_le⟩, hle⟩
    have hmax := Finset.le_max' s (m + 1) hm1_mem
    omega
  exact ⟨m + 1, by omega, by simpa using hm_pow, hm1_gt⟩

private lemma tpnnComponent_pad_zeros {p : ℕ} (μ : Fin p → Measure ℝ) (S : Finset (Fin p))
    {N K_S : ℕ} (hN : N ≤ K_S) (β₀ : Fin N → ℝ) (b₀ γ₀ : Fin N → S → ℝ) (z : S → ℝ) :
    let β : Fin K_S → ℝ := fun k ↦ if hk : (k : ℕ) < N then β₀ ⟨k, hk⟩ else 0
    let b : Fin K_S → S → ℝ := fun k ↦ if hk : (k : ℕ) < N then b₀ ⟨k, hk⟩ else fun _ ↦ 0
    let γ : Fin K_S → S → ℝ := fun k ↦ if hk : (k : ℕ) < N then γ₀ ⟨k, hk⟩ else fun _ ↦ 1
    tpnnComponent μ S K_S β b γ z = tpnnComponent μ S N β₀ b₀ γ₀ z := by
  intro β b γ
  rw [tpnnComponent_apply, tpnnComponent_apply,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin K_S ↦ (k : ℕ) < N)]
  have hzero : ∑ k ∈ Finset.univ.filter (fun k : Fin K_S ↦ ¬ (k : ℕ) < N),
      β k * tpnnBasis μ S (b k) (γ k) z = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hnot := (Finset.mem_filter.mp hk).2
    simp [β, hnot]
  rw [hzero, add_zero]
  refine Finset.sum_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro k₁ _ k₂ _ h; exact Fin.ext (Fin.mk.inj h)
  · intro r _
    refine ⟨⟨r, lt_of_lt_of_le r.isLt hN⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, rfl⟩
  · intro k hk
    have hlt : (k : ℕ) < N := (Finset.mem_filter.mp hk).2
    simp [β, b, γ, hlt]

private lemma inv_lt_two_div_rpow_add_one {d K K_S : ℕ} (hd : 1 ≤ d) (hK : 2 ≤ K)
    (hKS_lt : K_S < K ^ d) :
    (K : ℝ)⁻¹ < 2 / ((K_S : ℝ) ^ (1 / (d : ℝ)) + 1) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hpow_lt : (K_S : ℝ) < (K : ℝ) ^ (d : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hKS_lt
  have hrpow_lt : (K_S : ℝ) ^ (1 / (d : ℝ)) < K := by
    have h1 := Real.rpow_lt_rpow (Nat.cast_nonneg K_S) hpow_lt (one_div_pos.mpr hd_pos)
    rwa [← Real.rpow_mul hK_pos.le, mul_one_div_cancel hd_pos.ne', Real.rpow_one] at h1
  have h1_lt : (1 : ℝ) < K := by exact_mod_cast (by omega : 1 < K)
  have hden_pos : 0 < (K_S : ℝ) ^ (1 / (d : ℝ)) + 1 := by
    linarith [Real.rpow_nonneg (Nat.cast_nonneg K_S) (1 / (d : ℝ))]
  have hden_lt : (K_S : ℝ) ^ (1 / (d : ℝ)) + 1 < 2 * (K : ℝ) := by linarith
  calc
    (K : ℝ)⁻¹ = 2 / (2 * (K : ℝ)) := by field_simp
    _ < 2 / ((K_S : ℝ) ^ (1 / (d : ℝ)) + 1) := div_lt_div_of_pos_left zero_lt_two hden_pos hden_lt

/-- Theorem 3.3 (`\label{thm_approx}`): any `L`-Lipschitz `SumToZero` component function
`g₀S` on $\prod_{j \in S} [a_j, b_j]$ (`1 ≤ S.card`) under bounded-density marginal probability
measures `μ` is approximated uniformly by a `tpnnComponent` with $K_S \ge 1$ basis neurons within
$C_S \cdot |S| / (K_S^{1/|S|} + 1)$. -/
theorem theorem_approx {p : ℕ} (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] (S : Finset (Fin p)) (hS : 1 ≤ S.card)
    (a b pL pU : S → ℝ) (ρ : S → ℝ → ℝ)
    (hX : ∀ j : S, X j.1 = Set.Icc (a j) (b j))
    (hμ : ∀ j : S, μ j.1 = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    (hab : ∀ j : S, a j < b j) (hpL : ∀ j : S, 0 < pL j)
    (hρm : ∀ j : S, AEMeasurable (ρ j) (volume.restrict (Set.Icc (a j) (b j))))
    (hρb : ∀ j : S, ∀ x ∈ Set.Icc (a j) (b j), pL j ≤ ρ j x ∧ ρ j x ≤ pU j)
    {L : ℝ≥0} {g₀S : (S → ℝ) → ℝ}
    (hLip : LipschitzOnWith L g₀S {z : S → ℝ | ∀ j : S, z j ∈ X j.1})
    (hsz : SumToZero X μ S g₀S) :
    ∃ C_S > 0, ∀ K_S : ℕ, 1 ≤ K_S →
      ∃ (β : Fin K_S → ℝ) (b' γ' : Fin K_S → S → ℝ), (∀ k j, 0 < γ' k j) ∧
        ∀ z : S → ℝ, (∀ j : S, z j ∈ X j.1) →
          |g₀S z - tpnnComponent μ S K_S β b' γ' z| <
            C_S * ((S.card : ℝ) / ((K_S : ℝ) ^ (1 / (S.card : ℝ)) + 1)) := by
  have hpLU : ∀ j : S, pL j ≤ pU j := fun j ↦
    (hρb j (a j) ⟨le_rfl, (hab j).le⟩).1.trans (hρb j (a j) ⟨le_rfl, (hab j).le⟩).2
  have herr_pos : 0 < multiDimErrorConst hS a b pL pU :=
    multiDimErrorConst_pos hS hab hpL hpLU
  let C₀ : ℝ := ((L : ℝ) + 1) * multiDimErrorConst hS a b pL pU
  have hC₀ : 0 < C₀ := mul_pos (by positivity) herr_pos
  refine ⟨2 * C₀, by positivity, fun K_S hKS ↦ ?_⟩
  obtain ⟨K, hK2, hKm_le, hKS_lt⟩ := exists_nat_pow_sandwich hS hKS
  let χ : S → ℕ → ℝ := fun j ↦ quantilePartition (μ j.1) (a j) (b j) K
  let γ : ℝ := (K : ℝ)⁻¹ ^ 3
  obtain ⟨β₀, b₀, γ₀, hγ₀, h_decomp⟩ :=
    lemma_multi_decompose a b pL pU ρ hX hμ hab hpL hρm hρb hLip hsz hK2
  let N : ℕ := (K - 1) ^ S.card
  let β : Fin K_S → ℝ := fun k ↦ if hk : (k : ℕ) < N then β₀ ⟨k, hk⟩ else 0
  let b' : Fin K_S → S → ℝ := fun k ↦ if hk : (k : ℕ) < N then b₀ ⟨k, hk⟩ else fun _ ↦ 0
  let γ' : Fin K_S → S → ℝ := fun k ↦ if hk : (k : ℕ) < N then γ₀ ⟨k, hk⟩ else fun _ ↦ 1
  have hγ' : ∀ k j, 0 < γ' k j := fun k j ↦ by
    dsimp [γ']
    split_ifs with hk
    · exact hγ₀ ⟨k, hk⟩ j
    · exact zero_lt_one
  refine ⟨β, b', γ', hγ', fun z hz ↦ ?_⟩
  have h_eq : tpnnComponent μ S K_S β b' γ' z =
      multiBumpApprox χ γ K (multiBumpCoeff μ χ γ K g₀S) z := by
    rw [tpnnComponent_pad_zeros μ S hKm_le β₀ b₀ γ₀ z, ← h_decomp z]
  have hbd := multiDim_bump_error_bound hS a b pL pU ρ hX hμ hab hpL hρm hρb hLip hK2 hz
  have hrate : (L : ℝ) * multiDimErrorConst hS a b pL pU * (S.card : ℝ) / (K : ℝ) <
      2 * C₀ * ((S.card : ℝ) / ((K_S : ℝ) ^ (1 / (S.card : ℝ)) + 1)) := by
    have hL_le : (L : ℝ) * multiDimErrorConst hS a b pL pU ≤ C₀ := by
      dsimp [C₀]
      nlinarith [herr_pos]
    have hinv := inv_lt_two_div_rpow_add_one hS hK2 hKS_lt
    have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS
    calc
      (L : ℝ) * multiDimErrorConst hS a b pL pU * (S.card : ℝ) / (K : ℝ)
        ≤ C₀ * (S.card : ℝ) * (K : ℝ)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL_le hS_pos.le)
            (by positivity)
      _ < C₀ * (S.card : ℝ) * (2 / ((K_S : ℝ) ^ (1 / (S.card : ℝ)) + 1)) :=
          mul_lt_mul_of_pos_left hinv (mul_pos hC₀ hS_pos)
      _ = 2 * C₀ * ((S.card : ℝ) / ((K_S : ℝ) ^ (1 / (S.card : ℝ)) + 1)) := by ring
  rw [h_eq]
  exact hbd.trans_lt hrate

/-- Corollary 3.4 (`\label{cor_approx}`): any $\mathrm{GA}^d\mathrm{M}$ (`1 ≤ p`, `1 ≤ d`) whose
nonempty components are $L$-Lipschitz and satisfy `SumToZero` under bounded-density marginal
probability measures $\mu_j$ is approximated uniformly by an `anovaTPNN` within
$C \sum_{|S| \le d} |S| / (K_S^{1/|S|} + 1)$. -/
theorem corollary_approx {p d : ℕ} (hp : 1 ≤ p) (hd : 1 ≤ d)
    (X : Fin p → Set ℝ) (μ : Fin p → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    (a b pL pU : Fin p → ℝ) (ρ : Fin p → ℝ → ℝ)
    (hX : ∀ j : Fin p, X j = Set.Icc (a j) (b j))
    (hμ : ∀ j : Fin p, μ j = (volume.restrict (Set.Icc (a j) (b j))).withDensity
      (fun x ↦ ENNReal.ofReal (ρ j x)))
    (hab : ∀ j : Fin p, a j < b j) (hpL : ∀ j : Fin p, 0 < pL j)
    (hρm : ∀ j : Fin p, AEMeasurable (ρ j) (volume.restrict (Set.Icc (a j) (b j))))
    (hρb : ∀ j : Fin p, ∀ x ∈ Set.Icc (a j) (b j), pL j ≤ ρ j x ∧ ρ j x ≤ pU j)
    (β₀ : ℝ) (g₀S : ∀ S : Finset (Fin p), (S → ℝ) → ℝ) (L : ℝ≥0)
    (hLip : ∀ S : Finset (Fin p), 1 ≤ S.card → S.card ≤ d →
      LipschitzOnWith L (g₀S S) {z : S → ℝ | ∀ j : S, z j ∈ X j.1})
    (hsz : ∀ S : Finset (Fin p), 1 ≤ S.card → S.card ≤ d → SumToZero X μ S (g₀S S)) :
    ∃ C > 0, ∀ (K : Finset (Fin p) → ℕ),
      (∀ S : Finset (Fin p), 1 ≤ S.card → S.card ≤ d → 1 ≤ K S) →
      ∃ (β₀' : ℝ) (β : ∀ S : Finset (Fin p), Fin (K S) → ℝ)
        (b' γ' : ∀ S : Finset (Fin p), Fin (K S) → S → ℝ),
        (∀ S k j, 0 < γ' S k j) ∧
        ∀ x : Fin p → ℝ, (∀ j : Fin p, x j ∈ X j) →
          |gaModel d β₀ g₀S x - anovaTPNN μ d β₀' K β b' γ' x| <
            C * ∑ S ∈ (Finset.univ : Finset (Finset (Fin p))).filter (fun S ↦ S.card ≤ d),
              (S.card : ℝ) / ((K S : ℝ) ^ (1 / (S.card : ℝ)) + 1) := by
  let F₁ : Finset (Finset (Fin p)) :=
    Finset.univ.filter (fun S : Finset (Fin p) ↦ 1 ≤ S.card ∧ S.card ≤ d)
  have hF₁_ne : F₁.Nonempty := by
    refine ⟨{⟨0, hp⟩}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simp
    · simpa using hd
  have hcomp : ∀ S : Finset (Fin p), 1 ≤ S.card → S.card ≤ d →
      ∃ C_S > 0, ∀ K_S : ℕ, 1 ≤ K_S →
        ∃ (β : Fin K_S → ℝ) (b' γ' : Fin K_S → S → ℝ), (∀ k j, 0 < γ' k j) ∧
          ∀ z : S → ℝ, (∀ j : S, z j ∈ X j.1) →
            |g₀S S z - tpnnComponent μ S K_S β b' γ' z| <
              C_S * ((S.card : ℝ) / ((K_S : ℝ) ^ (1 / (S.card : ℝ)) + 1)) := by
    intro S hS1 hSd
    exact theorem_approx X μ S hS1 (fun j ↦ a j.1) (fun j ↦ b j.1) (fun j ↦ pL j.1)
      (fun j ↦ pU j.1) (fun j ↦ ρ j.1) (fun j ↦ hX j.1) (fun j ↦ hμ j.1)
      (fun j ↦ hab j.1) (fun j ↦ hpL j.1) (fun j ↦ hρm j.1) (fun j ↦ hρb j.1)
      (hLip S hS1 hSd) (hsz S hS1 hSd)
  classical
  let CS : Finset (Fin p) → ℝ := fun S ↦
    if h : 1 ≤ S.card ∧ S.card ≤ d then (hcomp S h.1 h.2).choose else 1
  have hCS_pos : ∀ S ∈ F₁, 0 < CS S := fun S hS ↦ by
    have hmem := (Finset.mem_filter.mp hS).2
    simp only [CS, hmem]
    exact (hcomp S hmem.1 hmem.2).choose_spec.1
  let C : ℝ := F₁.sup' hF₁_ne CS
  have ⟨S₀, hS₀⟩ := hF₁_ne
  have hC_pos : 0 < C := (hCS_pos S₀ hS₀).trans_le (Finset.le_sup' CS hS₀)
  refine ⟨C, hC_pos, fun K hK ↦ ?_⟩
  let happrox : ∀ S : Finset (Fin p),
      ∃ (β : Fin (K S) → ℝ) (b' γ' : Fin (K S) → S → ℝ), (∀ k j, 0 < γ' k j) ∧
        (∀ h1 : 1 ≤ S.card, ∀ hd : S.card ≤ d,
          ∀ z : S → ℝ, (∀ j : S, z j ∈ X j.1) →
            |g₀S S z - tpnnComponent μ S (K S) β b' γ' z| <
              CS S * ((S.card : ℝ) / ((K S : ℝ) ^ (1 / (S.card : ℝ)) + 1))) := fun S ↦ by
    by_cases h : 1 ≤ S.card ∧ S.card ≤ d
    · obtain ⟨β, b', γ', hγ', hbd⟩ :=
        (hcomp S h.1 h.2).choose_spec.2 (K S) (hK S h.1 h.2)
      refine ⟨β, b', γ', hγ', fun _ _ z hz ↦ ?_⟩
      simp only [CS, h]
      exact hbd z hz
    · refine ⟨fun _ ↦ 0, fun _ _ ↦ 0, fun _ _ ↦ 1, fun _ _ ↦ zero_lt_one,
        fun h1 hd ↦ absurd ⟨h1, hd⟩ h⟩
  let β₀' : ℝ := β₀ + g₀S ∅ (fun _ ↦ 0)
  let β : ∀ S : Finset (Fin p), Fin (K S) → ℝ := fun S ↦ (happrox S).choose
  let b' : ∀ S : Finset (Fin p), Fin (K S) → S → ℝ :=
    fun S ↦ (happrox S).choose_spec.choose
  let γ' : ∀ S : Finset (Fin p), Fin (K S) → S → ℝ :=
    fun S ↦ (happrox S).choose_spec.choose_spec.choose
  have hγ' : ∀ S k j, 0 < γ' S k j := fun S ↦
    (happrox S).choose_spec.choose_spec.choose_spec.1
  refine ⟨β₀', β, b', γ', hγ', fun x hx ↦ ?_⟩
  let Fd : Finset (Finset (Fin p)) :=
    Finset.univ.filter (fun S : Finset (Fin p) ↦ S.card ≤ d)
  have hmem0 : (∅ : Finset (Fin p)) ∈ Fd := by simp [Fd]
  have hF₁_eq : Fd.erase ∅ = F₁ := by
    ext S
    simp only [Finset.mem_erase, Fd, F₁, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hne, hSd⟩
      exact ⟨Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne), hSd⟩
    · rintro ⟨h1, hSd⟩
      exact ⟨Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp h1), hSd⟩
  have hdiff_eq : gaModel d β₀ g₀S x - anovaTPNN μ d β₀' K β b' γ' x =
      ∑ S ∈ F₁, (g₀S S (S.restrict x) -
        tpnnComponent μ S (K S) (β S) (b' S) (γ' S) (S.restrict x)) := by
    have hF₁_def : Finset.univ.filter (fun S : Finset (Fin p) ↦ 1 ≤ S.card ∧ S.card ≤ d) = F₁ :=
      rfl
    rw [gaModel_apply, anovaTPNN_apply, ← Finset.add_sum_erase Fd _ hmem0, hF₁_eq, hF₁_def]
    have h0_eq : (∅ : Finset (Fin p)).restrict x = fun _ ↦ 0 := by
      ext ⟨i, hi⟩
      exact (Finset.notMem_empty i hi).elim
    dsimp only [β₀']
    rw [h0_eq, Finset.sum_sub_distrib]
    ring
  have hrhs_eq :
      ∑ S ∈ Fd, (S.card : ℝ) / ((K S : ℝ) ^ (1 / (S.card : ℝ)) + 1) =
        ∑ S ∈ F₁, (S.card : ℝ) / ((K S : ℝ) ^ (1 / (S.card : ℝ)) + 1) := by
    rw [← Finset.add_sum_erase Fd _ hmem0, hF₁_eq]
    simp
  rw [hdiff_eq, hrhs_eq]
  have hres : ∀ S : Finset (Fin p), ∀ j : S, S.restrict x j ∈ X j.1 := fun S j ↦ hx j.1
  calc
    |∑ S ∈ F₁, (g₀S S (S.restrict x) -
        tpnnComponent μ S (K S) (β S) (b' S) (γ' S) (S.restrict x))|
      ≤ ∑ S ∈ F₁, |g₀S S (S.restrict x) -
          tpnnComponent μ S (K S) (β S) (b' S) (γ' S) (S.restrict x)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ < ∑ S ∈ F₁, CS S * ((S.card : ℝ) / ((K S : ℝ) ^ (1 / (S.card : ℝ)) + 1)) := by
        refine Finset.sum_lt_sum_of_nonempty hF₁_ne fun S hS ↦ ?_
        have hmem := (Finset.mem_filter.mp hS).2
        exact (happrox S).choose_spec.choose_spec.choose_spec.2 hmem.1 hmem.2
          (S.restrict x) (hres S)
    _ ≤ ∑ S ∈ F₁, C * ((S.card : ℝ) / ((K S : ℝ) ^ (1 / (S.card : ℝ)) + 1)) := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        refine mul_le_mul_of_nonneg_right (Finset.le_sup' CS hS) ?_
        positivity
    _ = C * ∑ S ∈ F₁, (S.card : ℝ) / ((K S : ℝ) ^ (1 / (S.card : ℝ)) + 1) :=
        (Finset.mul_sum _ _ _).symm

end UniversalApproximation

section NonVacuity

private lemma integral_Icc_sub_half :
    ∫ t in Set.Icc (0 : ℝ) 1, (t - 1 / 2) ∂(volume.restrict (Set.Icc (0 : ℝ) 1)) = 0 := by
  have hcompl : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, compl_inter_self, measure_empty]
  have hsub :
      (∫ t in (0 : ℝ)..1, (t - 1 / 2)) =
        (∫ t in (0 : ℝ)..1, t) - ∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ) :=
    intervalIntegral.integral_sub (continuous_id.intervalIntegrable 0 1)
      (continuous_const.intervalIntegrable 0 1)
  have hsym : (∫ t in (0 : ℝ)..1, (1 - t)) = ∫ t in (0 : ℝ)..1, t := by
    simpa using intervalIntegral.integral_comp_sub_left (fun t : ℝ ↦ t) 1 (a := 0) (b := 1)
  have hsub1 :
      (∫ t in (0 : ℝ)..1, (1 - t)) =
        (∫ _ in (0 : ℝ)..1, (1 : ℝ)) - ∫ t in (0 : ℝ)..1, t :=
    intervalIntegral.integral_sub (continuous_const.intervalIntegrable 0 1)
      (continuous_id.intervalIntegrable 0 1)
  have hconst1 : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
  have h1 : (∫ t in (0 : ℝ)..1, t) = 1 / 2 := by linarith
  have h2 : (∫ _ in (0 : ℝ)..1, (1 / 2 : ℝ)) = 1 / 2 := by simp
  rw [setIntegral_eq_integral_of_measure_compl_eq_zero hcompl,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, hsub]
  linarith

private lemma lipschitz_nonvacuous_prod (S : Finset (Fin 2)) :
    LipschitzOnWith (2 : ℝ≥0) (fun z : S → ℝ ↦ ∏ j : S, (z j - 1 / 2))
      {z : S → ℝ | ∀ j : S, z j ∈ Set.Icc (0 : ℝ) 1} := by
  refine LipschitzOnWith.of_dist_le_mul fun z₁ hz₁ z₂ hz₂ ↦ ?_
  have hbd1 : ∀ j : S, |z₁ j - 1 / 2| ≤ 1 := fun j ↦ by
    have h := hz₁ j; rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have hbd2 : ∀ j : S, |z₂ j - 1 / 2| ≤ 1 := fun j ↦ by
    have h := hz₂ j; rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have hdist : ∀ j : S, |z₁ j - z₂ j| ≤ dist z₁ z₂ := fun j ↦ by
    simpa [Real.dist_eq] using dist_le_pi_dist z₁ z₂ j
  have hcard : S.card ≤ 2 := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
  rcases Nat.lt_trichotomy S.card 1 with h0 | h1 | hgt
  · have hE : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hE
    simp
  · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.mp h1
    let i₀ : ↥({j₀} : Finset (Fin 2)) := ⟨j₀, Finset.mem_singleton_self j₀⟩
    have huniq : ∀ j : ↥({j₀} : Finset (Fin 2)), j = i₀ := fun j ↦
      Subtype.ext (Finset.mem_singleton.mp j.2)
    have huniv : (Finset.univ : Finset ↥({j₀} : Finset (Fin 2))) = {i₀} := by
      ext j
      exact ⟨fun _ ↦ Finset.mem_singleton.mpr (huniq j), fun _ ↦ Finset.mem_univ j⟩
    simp only [Real.dist_eq, huniv, Finset.prod_singleton]
    calc |(z₁ i₀ - 1 / 2) - (z₂ i₀ - 1 / 2)|
        = |z₁ i₀ - z₂ i₀| := by ring_nf
      _ ≤ dist z₁ z₂ := hdist i₀
      _ ≤ ((2 : ℝ≥0) : ℝ) * dist z₁ z₂ := by
          norm_num
          linarith [dist_nonneg (x := z₁) (y := z₂)]
  · have h2 : S.card = 2 := by omega
    have huniv2 : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using h2)
    subst huniv2
    let j0 : ↥(Finset.univ : Finset (Fin 2)) := ⟨0, Finset.mem_univ 0⟩
    let j1 : ↥(Finset.univ : Finset (Fin 2)) := ⟨1, Finset.mem_univ 1⟩
    have hprod_eq : ∀ z : ↥(Finset.univ : Finset (Fin 2)) → ℝ,
        ∏ j : ↥(Finset.univ : Finset (Fin 2)), (z j - 1 / 2) =
          (z j0 - 1 / 2) * (z j1 - 1 / 2) := fun z ↦ by
      have hset : (Finset.univ : Finset ↥(Finset.univ : Finset (Fin 2))) = {j0, j1} := by
        ext ⟨i, hi⟩
        fin_cases i <;> simp [j0, j1]
      rw [hset, Finset.prod_pair (by decide : j0 ≠ j1)]
    rw [hprod_eq z₁, hprod_eq z₂, Real.dist_eq]
    have hsplit : (z₁ j0 - 1 / 2) * (z₁ j1 - 1 / 2) - (z₂ j0 - 1 / 2) * (z₂ j1 - 1 / 2) =
        (z₁ j0 - z₂ j0) * (z₁ j1 - 1 / 2) + (z₂ j0 - 1 / 2) * (z₁ j1 - z₂ j1) := by ring
    rw [hsplit]
    calc
      |(z₁ j0 - z₂ j0) * (z₁ j1 - 1 / 2) + (z₂ j0 - 1 / 2) * (z₁ j1 - z₂ j1)|
        ≤ |(z₁ j0 - z₂ j0) * (z₁ j1 - 1 / 2)| + |(z₂ j0 - 1 / 2) * (z₁ j1 - z₂ j1)| :=
          abs_add_le _ _
      _ = |z₁ j0 - z₂ j0| * |z₁ j1 - 1 / 2| + |z₂ j0 - 1 / 2| * |z₁ j1 - z₂ j1| := by
          rw [abs_mul, abs_mul]
      _ ≤ dist z₁ z₂ * 1 + 1 * dist z₁ z₂ :=
          add_le_add (mul_le_mul (hdist j0) (hbd1 j1) (abs_nonneg _) dist_nonneg)
            (mul_le_mul (hbd2 j0) (hdist j1) (abs_nonneg _) zero_le_one)
      _ = ((2 : ℝ≥0) : ℝ) * dist z₁ z₂ := by norm_num; ring

/-- Intended-domain non-vacuity check: `corollary_approx` applies jointly to a nontrivial
2-dimensional interaction `gaModel` over $[0, 1]^2$ with uniform marginal probability densities,
main effects $x_0 - \frac{1}{2}$ and $x_1 - \frac{1}{2}$, and second-order interaction
$(x_0 - \frac{1}{2})(x_1 - \frac{1}{2})$. -/
theorem nonvacuous_corollary_approx :
    let X : Fin 2 → Set ℝ := fun _ ↦ Set.Icc (0 : ℝ) 1
    let μ : Fin 2 → Measure ℝ := fun _ ↦
      (volume.restrict (Set.Icc (0 : ℝ) 1)).withDensity (fun _ ↦ ENNReal.ofReal 1)
    let g₀S : ∀ S : Finset (Fin 2), (S → ℝ) → ℝ := fun S z ↦ ∏ j : S, (z j - 1 / 2)
    ∃ C > 0, ∀ (K : Finset (Fin 2) → ℕ),
      (∀ S : Finset (Fin 2), 1 ≤ S.card → S.card ≤ 2 → 1 ≤ K S) →
      ∃ (β₀' : ℝ) (β : ∀ S : Finset (Fin 2), Fin (K S) → ℝ)
        (b' γ' : ∀ S : Finset (Fin 2), Fin (K S) → S → ℝ),
        (∀ S k j, 0 < γ' S k j) ∧
        ∀ x : Fin 2 → ℝ, (∀ j : Fin 2, x j ∈ X j) →
          |gaModel 2 0 g₀S x - anovaTPNN μ 2 β₀' K β b' γ' x| <
            C * ∑ S ∈ (Finset.univ : Finset (Finset (Fin 2))).filter (fun S ↦ S.card ≤ 2),
              (S.card : ℝ) / ((K S : ℝ) ^ (1 / (S.card : ℝ)) + 1) := by
  intro X μ g₀S
  have hμ_eq : ∀ j : Fin 2, μ j = volume.restrict (Set.Icc (0 : ℝ) 1) := fun _ ↦ by
    simp [μ]
  have hprob : ∀ j : Fin 2, IsProbabilityMeasure (μ j) := fun j ↦ by
    rw [hμ_eq j]
    exact ⟨by simp [Real.volume_Icc]⟩
  have hsz : ∀ S : Finset (Fin 2), 1 ≤ S.card → S.card ≤ 2 → SumToZero X μ S (g₀S S) := by
    intro S _ _ j₀ z _
    have hprod : ∀ t : ℝ, g₀S S (Function.update z j₀ t) =
        (∏ i ∈ Finset.univ.erase j₀, (z i - 1 / 2)) * (t - 1 / 2) := fun t ↦ by
      change (∏ j ∈ (Finset.univ : Finset S), (Function.update z j₀ t j - 1 / 2)) =
        (∏ i ∈ Finset.univ.erase j₀, (z i - 1 / 2)) * (t - 1 / 2)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), Function.update_self]
      have hrest : ∏ i ∈ Finset.univ.erase j₀, (Function.update z j₀ t i - 1 / 2) =
          ∏ i ∈ Finset.univ.erase j₀, (z i - 1 / 2) :=
        Finset.prod_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rw [hrest, mul_comm]
    simp_rw [hprod, integral_const_mul, hμ_eq j₀.1]
    rw [integral_Icc_sub_half, mul_zero]
  exact @corollary_approx 2 2 (by decide) (by decide) X μ hprob
    (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1 / 2) (fun _ ↦ 2) (fun _ _ ↦ 1)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ zero_lt_one) (fun _ ↦ by norm_num)
    (fun _ ↦ aemeasurable_const) (fun _ _ _ ↦ ⟨by norm_num, by norm_num⟩)
    0 g₀S 2 (fun S _ _ ↦ lipschitz_nonvacuous_prod S) hsz

end NonVacuity

end Papers.arxiv_2502_15215
