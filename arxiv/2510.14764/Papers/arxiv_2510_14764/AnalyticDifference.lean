module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parameshwar R. Pasnoori, "Quantum
   Knizhnik-Zamolodchikov Equations and Integrability of Quantum Field Theories with
   Time-dependent Interaction Strength", arXiv:2510.14764 (v1),
   https://arxiv.org/abs/2510.14764. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2510_14764.ModelDefs
public import Papers.arxiv_2510_14764.NParticleAnsatz
public import Papers.arxiv_2510_14764.OneTwoThreeParticle

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Analytic Difference Equation, XXX Rescaling, Large-Coupling Limit, and Phase Separation

Formalization of the scalar analytic difference equation and $R$-matrix separation machinery from
Section 3 (`arXiv:2510.14764v1`, L415-L478) under standard Lean axioms: XXX $R$-matrix rescaling
(`eq:relsmatrmat`, L425-L428), analytic difference equation (`eq:analyticdiff`, L431) & `C^1`-gluing
existence solver, large-`α, β` limit (`eq:largeg` L471, L475), and order-aware phase separation
(`eq:separation`, L422), with counterexamples to L422, L426, L428, and L475.
-/

public section

namespace Papers.arxiv_2510_14764

open QuantumInformation XXXSpinChain
open scoped BigOperators Topology

section XXXRMatrixRescaling

/-- Homogeneity of `xxxRMatrix` under nonzero real rescaling of the spectral parameter and
coupling constant. -/
theorem xxxRMatrix_scale {N : ℕ} {L : ℝ} (hL : L ≠ 0) (w c : ℂ) (i j : Fin N) :
    xxxRMatrix ((L : ℂ) * w) ((L : ℂ) * c) i j = xxxRMatrix w c i j := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  rw [xxxRMatrix_def, xxxRMatrix_def, xxxRPoly_def, xxxRPoly_def,
    show (L : ℂ) * w - (L : ℂ) * c = (L : ℂ) * (w - c) by ring, mul_inv, mul_comm (L : ℂ)⁻¹,
    smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
    show (w - c)⁻¹ * (L : ℂ)⁻¹ * ((L : ℂ) * w) = (w - c)⁻¹ * w by field_simp [hLc],
    show (w - c)⁻¹ * (L : ℂ)⁻¹ * ((L : ℂ) * c) = (w - c)⁻¹ * c by field_simp [hLc]]

private lemma xxxRMatrix_div_scale {N : ℕ} {L : ℝ} (hL : L ≠ 0) (w c : ℂ) (i j : Fin N) :
    xxxRMatrix w c i j = xxxRMatrix (w / (L : ℂ)) (c / (L : ℂ)) i j := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  rw [← xxxRMatrix_scale hL (w / (L : ℂ)) (c / (L : ℂ)) i j,
    mul_div_cancel₀ _ hLc, mul_div_cancel₀ _ hLc]

/-- Rescaled XXX $R$-matrix identification of `gnSMatrix` (`eq:relsmatrmat`, L426-L427). -/
theorem gnSMatrix_eq_xxxRMatrix_rescaled {N : ℕ} {g : ℝ → ℂ} {zR zL L : ℝ} (i j : Fin N)
    {α β : ℂ} (hα : α ≠ 0) (hL : L ≠ 0)
    (hf : gnCouplingParam g (zL - zR) = α * (zL - zR : ℂ) + β) :
    gnSMatrix g zR zL i j =
      gnPhaseFactor g (zL - zR) •
        xxxRMatrix (((zL : ℂ) + β / α) / (L : ℂ) - (zR : ℂ) / (L : ℂ))
          (Complex.I / (α * (L : ℂ))) i j := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  rw [gnSMatrix_eq_xxxRMatrix i j hα hf, xxxRMatrix_div_scale hL]
  congr 2 <;> field_simp [hα, hLc]; ring

private lemma linear_swap_xxx {N : ℕ} {α : ℂ} (hα : α ≠ 0) (u : ℂ) (i j : Fin N) :
    (Complex.I * α * u + 1)⁻¹ •
        ((Complex.I * α * u) • (1 : Module.End ℂ (QubitSpace N)) + siteSwapOp i j) =
      xxxRMatrix u (Complex.I / α) i j := by
  rw [xxxRMatrix_def, xxxRPoly_def, show u - Complex.I / α =
    (Complex.I * α * u + 1) / (Complex.I * α)
    by field_simp [hα]; ring_nf; rw [Complex.I_sq]; ring, inv_div, div_eq_mul_inv, smul_add,
    smul_smul, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
  congr 1 <;> [skip; skip]
  · congr 1; field_simp [hα]
  · congr 1; field_simp [hα]; rw [Complex.I_sq]; ring

/-- Rescaled XXX $R$-matrix identification of `gnSMatrixInv`. -/
theorem gnSMatrixInv_eq_xxxRMatrix_rescaled {N : ℕ} {g : ℝ → ℂ} {zL zR L : ℝ} (i j : Fin N)
    {α β : ℂ} (hα : α ≠ 0) (hL : L ≠ 0)
    (hf : gnCouplingParam g (zL - zR) = α * (zL - zR : ℂ) + β) :
    gnSMatrixInv g zL zR i j =
      (gnPhaseFactor g (zL - zR))⁻¹ •
        xxxRMatrix ((zR : ℂ) / (L : ℂ) - ((zL : ℂ) + β / α) / (L : ℂ))
          (Complex.I / (α * (L : ℂ))) i j := by
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  let u : ℂ := (zR : ℂ) - ((zL : ℂ) + β / α)
  have hu : -Complex.I * gnCouplingParam g (zL - zR) = Complex.I * α * u := by
    rw [hf]; dsimp [u]; field_simp [hα]; ring
  rw [gnSMatrixInv_def, show 1 - Complex.I * gnCouplingParam g (zL - zR) =
    Complex.I * α * u + 1 by linear_combination hu, hu, linear_swap_xxx hα u i j,
    xxxRMatrix_div_scale hL]
  congr 2
  · dsimp [u]; field_simp [hα, hLc]
  · field_simp [hα, hLc]

/-- Rescaled XXX $R$-matrix identification of `sameChiralitySMatrix` (`eq:relsmatrmat`, L428). -/
theorem sameChiralitySMatrix_eq_xxxRMatrix_rescaled {N : ℕ} {α : ℂ} (hα : α ≠ 0) {L : ℝ}
    (hL : L ≠ 0) (z₁ z₂ : ℝ) (i j : Fin N) :
    sameChiralitySMatrix α z₁ z₂ i j =
      xxxRMatrix ((z₂ : ℂ) / (L : ℂ) - (z₁ : ℂ) / (L : ℂ))
        (Complex.I / (α * (L : ℂ))) i j := by
  rw [sameChiralitySMatrix_eq_xxxRMatrix hα z₁ z₂ i j, xxxRMatrix_div_scale hL,
    show ((z₂ - z₁ : ℝ) : ℂ) / (L : ℂ) = (z₂ : ℂ) / (L : ℂ) - (z₁ : ℂ) / (L : ℂ) by
      push_cast; ring, div_div]

/-- Literal L426 counterexample (`eq:relsmatrmat`): replacing `+ 1/α` with `+ 1` in the
denominator of `R^{ij}(λ)` disagrees with both `xxxRMatrix lam (I/α)` and `sameChiralitySMatrix`.
-/
theorem xxxRMatrix_L426_literal_counterexample :
    let α : ℂ := 2; let lam : ℂ := 1
    (Complex.I * lam + 1)⁻¹ •
        ((Complex.I * lam) • (1 : Module.End ℂ (QubitSpace 2)) + (1 / α) • siteSwapOp 0 1) ≠
      xxxRMatrix lam (Complex.I / α) (0 : Fin 2) 1 ∧
    (Complex.I * lam + 1)⁻¹ •
        ((Complex.I * lam) • (1 : Module.End ℂ (QubitSpace 2)) + (1 / α) • siteSwapOp 0 1) ≠
      sameChiralitySMatrix α 0 1 (0 : Fin 2) 1 := by
  intro α lam
  have hsame : sameChiralitySMatrix α 0 1 (0 : Fin 2) 1 = xxxRMatrix lam (Complex.I / α) 0 1 := by
    simpa [lam] using sameChiralitySMatrix_eq_xxxRMatrix (by norm_num : α ≠ 0) 0 1 (0 : Fin 2) 1
  rw [hsame]; refine (fun hne ↦ ⟨hne, hne⟩) fun heq ↦ ?_
  let ψ : QubitSpace 2 := ket (fun _ ↦ false)
  have hpt := congrArg (fun T : Module.End ℂ (QubitSpace 2) ↦ (T ψ).ofLp (fun _ ↦ false)) heq
  have hR : xxxRMatrix lam (Complex.I / α) (0 : Fin 2) 1 ψ = ψ :=
    xxxRMatrix_apply_ket_same (fun h ↦ by have := congrArg Complex.re h; simp [lam, α] at this) rfl
  have hswap : siteSwapOp (0 : Fin 2) 1 ψ = ψ := by
    rw [siteSwapOp_ket]; congr 1; ext _; simp [bitSwap_apply]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_eq_id, LinearMap.id_apply,
    hswap, hR, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, ψ, ket_apply, ↓reduceIte, mul_one]
    at hpt
  have h1 : Complex.I * lam + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [lam] at this
  have hre := congrArg Complex.re (show Complex.I * lam + 1 / α = Complex.I * lam + 1 by
    simpa [mul_add] using (inv_mul_eq_one₀ h1).mp hpt)
  simp [α, lam] at hre

/-- Literal L428 counterexample (`eq:relsmatrmat`): `S'^{kl}(z_k, z_l)` requires `z_l - z_k`
rather than the printed argument `z_k - z_l`. -/
theorem sameChiralitySMatrix_L428_literal_counterexample :
    sameChiralitySMatrix (N := 2) (1 : ℂ) 0 1 0 1 ≠
      xxxRMatrix ((0 : ℝ) - (1 : ℝ) : ℝ) (Complex.I / 1) (0 : Fin 2) 1 := by
  intro heq; let x₀ : Fin 2 → Bool := ![false, true]
  have hpt := congrArg (fun T : Module.End ℂ (QubitSpace 2) ↦ (T (ket x₀)).ofLp x₀) heq
  have hne_swap : bitSwap (0 : Fin 2) 1 x₀ ≠ x₀ := fun h ↦ by
    have := congrFun h 0; simp [x₀, bitSwap_apply] at this
  simp only [sameChiralitySMatrix_def, xxxRMatrix_def, xxxRPoly_def, LinearMap.smul_apply,
    LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_eq_id, LinearMap.id_apply,
    siteSwapOp_ket, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply, smul_eq_mul, ket_apply,
    ↓reduceIte, hne_swap.symm, mul_one] at hpt
  norm_num at hpt
  have h1 : Complex.I + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this
  have h2 : (-1 - Complex.I : ℂ) ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this
  field_simp [h1, h2] at hpt
  have hre := congrArg Complex.re hpt; simp at hre; norm_num at hre

end XXXRMatrixRescaling

section AnalyticDifferenceEquation

/-- Scalar analytic difference equation (`eq:analyticdiff`, L431):
$h(x + L) = e^{i\phi(x)} h(x)$. -/
def AnalyticDiffEq (g : ℝ → ℂ) (L : ℝ) (h : ℝ → ℂ) : Prop :=
  ∀ x : ℝ, h (x + L) = gnPhaseFactor g x * h x

lemma analyticDiffEq_def (g : ℝ → ℂ) (L : ℝ) (h : ℝ → ℂ) :
    AnalyticDiffEq g L h ↔ ∀ x : ℝ, h (x + L) = gnPhaseFactor g x * h x := Iff.rfl

private lemma eq_neg_I_mul_of_I_mul {γ c : ℂ} (h : Complex.I * γ = c) : γ = -Complex.I * c := by
  calc γ = (-Complex.I) * (Complex.I * γ) := by rw [← mul_assoc]; simp
    _ = -Complex.I * c := by rw [h]

/-- Exact nonvanishing criterion for `gnPhaseFactor`. -/
theorem gnPhaseFactor_ne_zero_iff {g : ℝ → ℂ} {x : ℝ} :
    gnPhaseFactor g x ≠ 0 ↔
      2 + Complex.I * g (x / 2) ≠ 0 ∧ 2 - 3 * Complex.I * g (x / 2) ≠ 0 ∧
        2 - Complex.I * g (x / 2) ≠ 0 := by
  refine ⟨fun hne ↦ ⟨fun h1 ↦ hne ?_, fun h2 ↦ hne ?_, fun h3 ↦ hne ?_⟩,
    fun ⟨h1, h2, h3⟩ ↦ gnPhaseFactor_ne_zero h1 h2 h3⟩
  · have hγ := eq_neg_I_mul_of_I_mul (show Complex.I * g (x / 2) = -2 by linear_combination h1)
    rw [gnPhaseFactor_def, hγ]; ring_nf; rw [Complex.I_sq]; norm_num
  · have hγ := eq_neg_I_mul_of_I_mul (show Complex.I * g (x / 2) = 2 / 3 by
      linear_combination -(1 / 3 : ℂ) * h2)
    rw [gnPhaseFactor_def, hγ]; ring_nf; rw [Complex.I_sq]; norm_num
  · have hγ := eq_neg_I_mul_of_I_mul (show Complex.I * g (x / 2) = 2 by linear_combination -h3)
    rw [gnPhaseFactor_def, hγ]; ring_nf; rw [Complex.I_sq]; norm_num

/-- Differentiability of `gnPhaseFactor g` when `g` is differentiable and avoids denominator
zeros. -/
theorem differentiable_gnPhaseFactor {g : ℝ → ℂ} (hg : Differentiable ℝ g)
    (h1 : ∀ x : ℝ, 2 + Complex.I * g (x / 2) ≠ 0)
    (h2 : ∀ x : ℝ, 2 - 3 * Complex.I * g (x / 2) ≠ 0) :
    Differentiable ℝ (gnPhaseFactor g) := by
  rw [show gnPhaseFactor g = fun x ↦ (2 - Complex.I * g (x / 2)) / (2 + Complex.I * g (x / 2)) from
    funext fun x ↦ gnPhaseFactor_eq_cayley (h1 x) (h2 x)]
  have hg2 : Differentiable ℝ (fun x : ℝ ↦ g (x / 2)) := hg.comp (differentiable_id.div_const 2)
  exact ((differentiable_const 2).sub (hg2.const_mul Complex.I)).div
    ((differentiable_const 2).add (hg2.const_mul Complex.I)) h1

private noncomputable def hermiteBump (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 1 else 3 * u ^ 2 - 2 * u ^ 3

private lemma hermiteBump_nonpos {u : ℝ} (hu : u ≤ 0) : hermiteBump u = 0 := by
  simp [hermiteBump, hu]
private lemma hermiteBump_ge_one {u : ℝ} (hu : 1 ≤ u) : hermiteBump u = 1 := by
  simp [hermiteBump, hu, show ¬ u ≤ 0 by linarith]

private lemma hermiteBump_Icc {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    hermiteBump u = 3 * u ^ 2 - 2 * u ^ 3 := by
  dsimp [hermiteBump]; split_ifs with ha hb
  · have : u = 0 := le_antisymm ha h0; subst this; norm_num
  · have : u = 1 := le_antisymm h1 hb; subst this; norm_num
  · rfl

private lemma hermiteBump_bounds (u : ℝ) : 0 ≤ hermiteBump u ∧ hermiteBump u ≤ 1 := by
  dsimp [hermiteBump]; split_ifs with h0 h1
  · norm_num
  · norm_num
  · have := lt_of_not_ge h0; have := lt_of_not_ge h1
    exact ⟨by nlinarith [sq_nonneg u], by nlinarith [sq_nonneg (1 - u)]⟩

private lemma differentiable_hermiteBump : Differentiable ℝ hermiteBump := fun u ↦ by
  let q : ℝ → ℝ := fun t ↦ 3 * t ^ 2 - 2 * t ^ 3
  have hq : ∀ t : ℝ, HasDerivAt q (6 * t - 6 * t ^ 2) t := fun t ↦ by
    convert ((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2) using 1; ring
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · exact ((hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (by
      filter_upwards [Iio_mem_nhds hu0] with t ht; exact hermiteBump_nonpos ht.le)).differentiableAt
  · have hL := (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (0 : ℝ)).congr
      (fun _ hy ↦ hermiteBump_nonpos hy) (hermiteBump_nonpos le_rfl)
    have hq0 : HasDerivWithinAt q 0 (Set.Ici 0) 0 := by simpa using (hq 0).hasDerivWithinAt
    have hR := hq0.congr_of_eventuallyEq_of_mem
      (by filter_upwards [Ico_mem_nhdsGE (by norm_num : (0 : ℝ) < 1)] with t ht
          exact hermiteBump_Icc ht.1 ht.2.le) (by simp)
    have hu := hL.union hR; rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
    exact hu.differentiableAt
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · exact ((hq u).congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hu0 hu1] with t ht
        exact hermiteBump_Icc ht.1.le ht.2.le)).differentiableAt
    · have hq1 : HasDerivWithinAt q 0 (Set.Iic 1) 1 := by simpa using (hq 1).hasDerivWithinAt
      have hL := hq1.congr_of_eventuallyEq_of_mem
        (by filter_upwards [Ioc_mem_nhdsLE (by norm_num : (0 : ℝ) < 1)] with t ht
            exact hermiteBump_Icc ht.1.le ht.2) (by simp)
      have hR := (hasDerivWithinAt_const (1 : ℝ) (Set.Ici 1) (1 : ℝ)).congr
        (fun _ hy ↦ hermiteBump_ge_one hy) (hermiteBump_ge_one le_rfl)
      have hu := hL.union hR; rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
      exact hu.differentiableAt
    · exact ((hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq (by
        filter_upwards [Ioi_mem_nhds hu1] with t ht
        exact hermiteBump_ge_one ht.le)).differentiableAt

private noncomputable def cocycleProd (p : ℝ → ℂ) (L : ℝ) : ℤ → ℝ → ℂ
  | Int.ofNat n, x => ∏ j ∈ Finset.range n, p (x - ((j + 1 : ℕ) : ℝ) * L)
  | Int.negSucc m, x => (∏ j ∈ Finset.range (m + 1), p (x + (j : ℝ) * L))⁻¹

private lemma cocycleProd_ne_zero {p : ℝ → ℂ} (hp : ∀ x : ℝ, p x ≠ 0) (L : ℝ) :
    ∀ (k : ℤ) (x : ℝ), cocycleProd p L k x ≠ 0
  | Int.ofNat _, _ => Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hp _
  | Int.negSucc _, _ => inv_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hp _)

private lemma differentiable_cocycleProd {p : ℝ → ℂ} (hp : Differentiable ℝ p)
    (hp0 : ∀ x : ℝ, p x ≠ 0) (L : ℝ) : ∀ k : ℤ, Differentiable ℝ (cocycleProd p L k)
  | Int.ofNat n => by
      have ht : ∀ j ∈ Finset.range n, Differentiable ℝ (fun x : ℝ ↦ p (x - ((j +
        1 : ℕ) : ℝ) * L)) :=
        fun j _ ↦ hp.comp (differentiable_id.sub_const _)
      convert Differentiable.finsetProd ht using 1; ext x; simp [cocycleProd]
  | Int.negSucc m => by
      have ht : ∀ j ∈ Finset.range (m + 1), Differentiable ℝ (fun x : ℝ ↦ p (x + (j : ℝ) * L)) :=
        fun j _ ↦ hp.comp (differentiable_id.add_const _)
      have hprod : Differentiable ℝ (fun x : ℝ ↦ ∏ j ∈ Finset.range (m + 1), p (x + (j : ℝ) * L)) :=
        by convert Differentiable.finsetProd ht using 1; ext x; simp
      exact hprod.inv fun x ↦ Finset.prod_ne_zero_iff.mpr fun _ _ ↦ hp0 _

private lemma cocycleProd_shift {p : ℝ → ℂ} (hp : ∀ x : ℝ, p x ≠ 0) (L : ℝ) :
    ∀ (k : ℤ) (x : ℝ), cocycleProd p L (k + 1) (x + L) = p x * cocycleProd p L k x
  | Int.ofNat n, x => by
      change ∏ j ∈ Finset.range (n + 1), p (x + L - ((j + 1 : ℕ) : ℝ) * L) =
        p x * ∏ j ∈ Finset.range n, p (x - ((j + 1 : ℕ) : ℝ) * L)
      rw [Finset.prod_range_succ', show p (x + L - ((0 + 1 : ℕ) : ℝ) * L) = p x by
        congr 1; push_cast; ring, mul_comm]
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by congr 1; push_cast; ring
  | Int.negSucc 0, x => by
      change (∏ j ∈ Finset.range 0, p (x + L - ((j + 1 : ℕ) : ℝ) * L)) =
        p x * (∏ j ∈ Finset.range 1, p (x + (j : ℝ) * L))⁻¹
      simp [mul_inv_cancel₀ (hp x)]
  | Int.negSucc (m + 1), x => by
      change (∏ j ∈ Finset.range (m + 1), p (x + L + (j : ℝ) * L))⁻¹ =
        p x * (∏ j ∈ Finset.range (m + 2), p (x + (j : ℝ) * L))⁻¹
      nth_rw 2 [Finset.prod_range_succ']
      rw [show p (x + ((0 : ℕ) : ℝ) * L) = p x by simp, mul_inv, mul_comm _ (p x)⁻¹,
        ← mul_assoc, mul_inv_cancel₀ (hp x), one_mul]
      congr 2; ext j; congr 1; push_cast; ring

private lemma cocycleProd_pred_mul {p : ℝ → ℂ} (hp : ∀ x : ℝ, p x ≠ 0) (L : ℝ) :
    ∀ (k : ℤ) (x : ℝ), cocycleProd p L (k - 1) x * p (x - (k : ℝ) * L) = cocycleProd p L k x
  | Int.ofNat 0, x => by
      change (∏ j ∈ Finset.range 1, p (x + (j : ℝ) * L))⁻¹ * p (x - ((0 : ℤ) : ℝ) * L) =
        ∏ j ∈ Finset.range 0, p (x - ((j + 1 : ℕ) : ℝ) * L)
      simp [inv_mul_cancel₀ (hp x)]
  | Int.ofNat (n + 1), x => by
      rw [show (Int.ofNat (n + 1) - 1 : ℤ) = Int.ofNat n by simp only [Int.ofNat_eq_natCast]; omega]
      change (∏ j ∈ Finset.range n, p (x - ((j + 1 : ℕ) : ℝ) * L)) *
        p (x - (((n + 1 : ℕ) : ℤ) : ℝ) * L) =
        ∏ j ∈ Finset.range (n + 1), p (x - ((j + 1 : ℕ) : ℝ) * L)
      rw [Finset.prod_range_succ, Int.cast_natCast]
  | Int.negSucc m, x => by
      rw [show (Int.negSucc m - 1 : ℤ) = Int.negSucc (m + 1) by omega]
      change (∏ j ∈ Finset.range (m + 2), p (x + (j : ℝ) * L))⁻¹ *
        p (x - (Int.negSucc m : ℝ) * L) = (∏ j ∈ Finset.range (m + 1), p (x + (j : ℝ) * L))⁻¹
      rw [Finset.prod_range_succ, mul_inv, mul_assoc, show x - (Int.negSucc m : ℝ) * L =
        x + ((m + 1 : ℕ) : ℝ) * L by simp [Int.negSucc_eq]; ring, inv_mul_cancel₀ (hp _), mul_one]

private noncomputable def gluedPhaseZero (p : ℝ → ℂ) (L δ y : ℝ) : ℂ :=
  Complex.exp ((hermiteBump (2 * y / L) : ℂ) * Complex.log (p 0)) *
    (1 + (hermiteBump ((y - (L - δ)) / δ) : ℂ) * (p (y - L) / p 0 - 1))

private lemma differentiable_gluedPhaseZero {p : ℝ → ℂ} (hp : Differentiable ℝ p) (L δ : ℝ) :
    Differentiable ℝ (gluedPhaseZero p L δ) :=
  (((Complex.ofRealCLM.differentiable.comp
    (differentiable_hermiteBump.comp ((differentiable_id.const_mul 2).div_const L))).mul_const
    _).cexp).mul ((differentiable_const (1 : ℂ)).add
      ((Complex.ofRealCLM.differentiable.comp
        (differentiable_hermiteBump.comp ((differentiable_id.sub_const _).div_const δ))).mul
        (((hp.comp (differentiable_id.sub_const L)).div_const (p 0)).sub_const 1)))

private lemma gluedPhaseZero_nonpos {p : ℝ → ℂ} {L δ y : ℝ}
    (hL : 0 < L) (hδ : 0 < δ) (_ : δ ≤ L / 4) (hy : y ≤ 0) : gluedPhaseZero p L δ y = 1 := by
  have h1 : 2 * y / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hL.le
  have h2 : (y - (L - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp [gluedPhaseZero, hermiteBump_nonpos h1, hermiteBump_nonpos h2]

private lemma gluedPhaseZero_ge_L {p : ℝ → ℂ} {L δ y : ℝ}
    (hp0 : p 0 ≠ 0) (hL : 0 < L) (hδ : 0 < δ) (hy : L ≤ y) :
    gluedPhaseZero p L δ y = p (y - L) := by
  have h1 : 1 ≤ 2 * y / L := (le_div_iff₀ hL).mpr (by linarith)
  have h2 : 1 ≤ (y - (L - δ)) / δ := (le_div_iff₀ hδ).mpr (by linarith)
  simp [gluedPhaseZero, hermiteBump_ge_one h1, hermiteBump_ge_one h2,
    Complex.exp_log hp0, mul_div_cancel₀ _ hp0]

private lemma gluedPhaseZero_ne_zero {p : ℝ → ℂ} {L δ : ℝ}
    (hp_ne : ∀ x : ℝ, p x ≠ 0) (hδ : 0 < δ)
    (hclose : ∀ y : ℝ, L - δ < y → y < L → ‖p (y - L) - p 0‖ < ‖p 0‖ / 2) (y : ℝ) :
    gluedPhaseZero p L δ y ≠ 0 := by
  refine mul_ne_zero (Complex.exp_ne_zero _) ?_
  by_cases hyL : L ≤ y
  · have h1 : 1 ≤ (y - (L - δ)) / δ := (le_div_iff₀ hδ).mpr (by linarith)
    simp only [hermiteBump_ge_one h1, Complex.ofReal_one, one_mul, add_sub_cancel]
    exact div_ne_zero (hp_ne _) (hp_ne 0)
  · by_cases hy0 : y ≤ L - δ
    · have h2 : (y - (L - δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      rw [hermiteBump_nonpos h2]; norm_num
    · have hp_bd := hclose y (lt_of_not_ge hy0) (lt_of_not_ge hyL)
      have hB_lt : ‖(1 : ℂ) + (hermiteBump ((y - (L - δ)) / δ) : ℂ) * (p (y - L) / p 0 - 1) - 1‖ <
          1 := by
        rw [add_sub_cancel_left,
          show p (y - L) / p 0 - 1 = (p (y - L) - p 0) / p 0 by field_simp [hp_ne 0], norm_mul,
          Complex.norm_real, Real.norm_of_nonneg (hermiteBump_bounds _).1, norm_div]
        have hp0n : ‖p 0‖ ≠ 0 := norm_ne_zero_iff.mpr (hp_ne 0)
        calc hermiteBump ((y - (L - δ)) / δ) * (‖p (y - L) - p 0‖ / ‖p 0‖)
            ≤ 1 * (‖p (y - L) - p 0‖ / ‖p 0‖) := mul_le_mul_of_nonneg_right
              (hermiteBump_bounds _).2 (div_nonneg (norm_nonneg _) (norm_nonneg _))
          _ < 1 * ((‖p 0‖ / 2) / ‖p 0‖) := by gcongr
          _ < 1 := by rw [one_mul, div_div, mul_comm 2, ← div_div, div_self hp0n]; norm_num
      intro hBz; rw [hBz, zero_sub, norm_neg, norm_one] at hB_lt; linarith

private noncomputable def gluedBranch (p : ℝ → ℂ) (L δ : ℝ) (k : ℤ) (x : ℝ) : ℂ :=
  cocycleProd p L k x * gluedPhaseZero p L δ (x - (k : ℝ) * L)

private noncomputable def gluedPhase (p : ℝ → ℂ) (L δ x : ℝ) : ℂ := gluedBranch p L δ ⌊x / L⌋ x

private lemma gluedPhase_eq_on_Icc {p : ℝ → ℂ} {L δ : ℝ}
    (hp_ne : ∀ x : ℝ, p x ≠ 0) (hL : 0 < L) (hδ : 0 < δ) (hδL : δ ≤ L / 4)
    (k : ℤ) {x : ℝ} (hx : x ∈ Set.Icc ((k : ℝ) * L) (((k : ℝ) + 1) * L)) :
    gluedPhase p L δ x = gluedBranch p L δ k x := by
  rcases eq_or_lt_of_le hx.2 with hxeq | hxlt
  · have hk1 : ⌊x / L⌋ = k + 1 := by
      rw [hxeq, show (((k : ℝ) + 1) * L) / L = ((k + 1 : ℤ) : ℝ) by
        push_cast; field_simp [hL.ne'], Int.floor_intCast]
    have heq1 : x - ((k + 1 : ℤ) : ℝ) * L = 0 := by rw [hxeq]; push_cast; ring
    have heq2 : x - (k : ℝ) * L = L := by rw [hxeq]; ring
    have hstep := cocycleProd_pred_mul hp_ne L (k + 1) x; rw [add_sub_cancel_right, heq1] at hstep
    dsimp [gluedPhase, gluedBranch]
    rw [hk1, heq1, gluedPhaseZero_nonpos hL hδ hδL le_rfl, mul_one, heq2,
      gluedPhaseZero_ge_L (hp_ne 0) hL hδ le_rfl, sub_self, ← hstep]
  · dsimp [gluedPhase]
    rw [Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hL).mpr hx.1, (div_lt_iff₀ hL).mpr hxlt⟩]

private lemma hasDerivAt_sub_const {f : ℝ → ℂ} {f' : ℂ} {x c : ℝ}
    (hf : HasDerivAt f f' (x - c)) : HasDerivAt (fun y : ℝ ↦ f (y - c)) f' x :=
  (hf.scomp x ((hasDerivAt_id' x).sub_const c)).congr_deriv (one_smul ℝ f')

private lemma differentiableAt_gluedPhase {p : ℝ → ℂ} {L δ : ℝ}
    (hp_diff : Differentiable ℝ p) (hp_ne : ∀ x : ℝ, p x ≠ 0)
    (hL : 0 < L) (hδ : 0 < δ) (hδL : δ ≤ L / 4) (x : ℝ) :
    DifferentiableAt ℝ (gluedPhase p L δ) x := by
  have hh₀_diff := differentiable_gluedPhaseZero hp_diff L δ
  have hh₀_deriv0 : HasDerivAt (gluedPhaseZero p L δ) 0 0 := by
    have hw : HasDerivWithinAt (gluedPhaseZero p L δ) 0 (Set.Iic 0) 0 :=
      (hasDerivWithinAt_const (0 : ℝ) (Set.Iic 0) (1 : ℂ)).congr
        (fun _ hy ↦ gluedPhaseZero_nonpos hL hδ hδL hy) (gluedPhaseZero_nonpos hL hδ hδL le_rfl)
    rw [← (uniqueDiffWithinAt_Iic 0).eq_deriv _ ((hh₀_diff 0).hasDerivAt.hasDerivWithinAt) hw]
    exact (hh₀_diff 0).hasDerivAt
  have hh₀_derivL : HasDerivAt (gluedPhaseZero p L δ) (deriv p 0) L := by
    have hshift : HasDerivAt (fun y : ℝ ↦ p (y - L)) (deriv p 0) L :=
      hasDerivAt_sub_const (by rw [sub_self]; exact (hp_diff 0).hasDerivAt)
    have hw : HasDerivWithinAt (gluedPhaseZero p L δ) (deriv p 0) (Set.Ici L) L :=
      hshift.hasDerivWithinAt.congr (fun _ hy ↦ gluedPhaseZero_ge_L (hp_ne 0) hL hδ hy)
        (gluedPhaseZero_ge_L (hp_ne 0) hL hδ le_rfl)
    rw [← (uniqueDiffWithinAt_Ici L).eq_deriv _ ((hh₀_diff L).hasDerivAt.hasDerivWithinAt) hw]
    exact (hh₀_diff L).hasDerivAt
  let k : ℤ := ⌊x / L⌋
  have hx1 : (k : ℝ) * L ≤ x := (le_div_iff₀ hL).mp (Int.floor_le (x / L))
  have hx2 : x < ((k : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x / L))
  rcases eq_or_lt_of_le hx1 with hxk | hxgt
  · rw [← hxk]; let x₀ : ℝ := (k : ℝ) * L
    have hx_cur : x₀ - (k : ℝ) * L = 0 := by dsimp [x₀]; ring
    have hx_prev : x₀ - ((k - 1 : ℤ) : ℝ) * L = L := by dsimp [x₀]; push_cast; ring
    have hkL_left : HasDerivAt (gluedBranch p L δ (k - 1)) (deriv (cocycleProd p L k) x₀) x₀ := by
      have hP := (differentiable_cocycleProd hp_diff hp_ne L (k - 1) x₀).hasDerivAt
      have hhL := hasDerivAt_sub_const (by rw [hx_prev]; exact hh₀_derivL)
      have hp_shift := hasDerivAt_sub_const (hx_cur ▸ (hp_diff 0).hasDerivAt)
      have hPprod : HasDerivAt (cocycleProd p L k)
          (deriv (cocycleProd p L (k - 1)) x₀ * p 0 +
            cocycleProd p L (k - 1) x₀ * deriv p 0) x₀ := by
        simpa [x₀, sub_self] using (hP.mul hp_shift).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ (cocycleProd_pred_mul hp_ne L k y).symm)
      rw [hPprod.deriv]
      have hmul := (hP.mul hhL).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hx_prev, gluedPhaseZero_ge_L (hp_ne 0) hL hδ le_rfl, sub_self] at hmul; exact hmul
    have hkL_right : HasDerivAt (gluedBranch p L δ k) (deriv (cocycleProd p L k) x₀) x₀ := by
      have hmul := ((differentiable_cocycleProd hp_diff hp_ne L k x₀).hasDerivAt.mul
        (hasDerivAt_sub_const (hx_cur ▸ hh₀_deriv0))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      rw [hx_cur, gluedPhaseZero_nonpos hL hδ hδL le_rfl, mul_one, mul_zero, add_zero] at hmul
      exact hmul
    have hwL : HasDerivWithinAt (gluedPhase p L δ) (deriv (cocycleProd p L k) x₀) (Set.Iic x₀) x₀ :=
      hkL_left.hasDerivWithinAt.congr_of_eventuallyEq_of_mem (by
        filter_upwards [Ioc_mem_nhdsLE (show ((k - 1 : ℤ) : ℝ) * L < x₀ by
          dsimp [x₀]; push_cast; linarith)] with y hy
        exact gluedPhase_eq_on_Icc hp_ne hL hδ hδL (k - 1) ⟨hy.1.le, by
          dsimp [x₀] at hy; push_cast; linarith [hy.2]⟩) (by simp)
    have hwR : HasDerivWithinAt (gluedPhase p L δ) (deriv (cocycleProd p L k) x₀) (Set.Ici x₀) x₀ :=
      hkL_right.hasDerivWithinAt.congr_of_eventuallyEq_of_mem (by
        filter_upwards [Ico_mem_nhdsGE (show x₀ < ((k : ℝ) + 1) * L by dsimp [x₀]; linarith)]
          with y hy
        exact gluedPhase_eq_on_Icc hp_ne hL hδ hδL k ⟨hy.1, hy.2.le⟩) (by simp)
    have hunion := hwL.union hwR; rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion
    exact hunion.differentiableAt
  · refine (((differentiable_cocycleProd hp_diff hp_ne L k).mul
      (hh₀_diff.comp (differentiable_id.sub_const _)) x).hasDerivAt.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hxgt hx2] with y hy
      exact gluedPhase_eq_on_Icc hp_ne hL hδ hδL k ⟨hy.1.le, hy.2.le⟩)).differentiableAt

/-- Elementary `C^1`-gluing existence solver for the complex multiplicative difference equation
`h (x + L) = p x * h x` on `ℝ`, given any differentiable nonvanishing multiplier `p : ℝ → ℂ`
and step `L > 0`. -/
theorem exists_differentiable_diffEq_of_phase {p : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hp_diff : Differentiable ℝ p) (hp_ne : ∀ x : ℝ, p x ≠ 0) :
    ∃ h : ℝ → ℂ, Differentiable ℝ h ∧ (∀ x : ℝ, h x ≠ 0) ∧
      (∀ x : ℝ, h (x + L) = p x * h x) := by
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.continuousAt_iff.mp (hp_diff 0).continuousAt
    (‖p 0‖ / 2) (div_pos (norm_pos_iff.mpr (hp_ne 0)) (by norm_num))
  let δ : ℝ := min (δ' / 2) (L / 4)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ'_pos) (by linarith)
  have hδ_lt : δ < δ' := (min_le_left _ _).trans_lt (half_lt_self hδ'_pos)
  have hδ_le : δ ≤ L / 4 := min_le_right _ _
  have hclose : ∀ y : ℝ, L - δ < y → y < L → ‖p (y - L) - p 0‖ < ‖p 0‖ / 2 := fun y hy0 hyL ↦ by
    have hdist : dist (y - L) 0 < δ' := by
      rw [Real.dist_eq, sub_zero, abs_of_neg (by linarith)]; linarith
    simpa [dist_eq_norm] using hδ' hdist
  refine ⟨gluedPhase p L δ, fun x ↦ differentiableAt_gluedPhase hp_diff hp_ne hL hδ_pos hδ_le x,
    fun x ↦ mul_ne_zero (cocycleProd_ne_zero hp_ne L _ x)
      (gluedPhaseZero_ne_zero hp_ne hδ_pos hclose _), fun x ↦ ?_⟩
  have hk : ⌊(x + L) / L⌋ = ⌊x / L⌋ + 1 := by
    rw [show (x + L) / L = x / L + 1 by field_simp [hL.ne'], Int.floor_add_one]
  dsimp [gluedPhase, gluedBranch]
  rw [hk, cocycleProd_shift hp_ne L ⌊x / L⌋ x,
    show x + L - ((⌊x / L⌋ + 1 : ℤ) : ℝ) * L = x - (⌊x / L⌋ : ℝ) * L by push_cast; ring]
  ring

/-- Existence of a differentiable, everywhere-nonvanishing solution `h` to `AnalyticDiffEq g L h`
for any `L > 0` and differentiable coupling `g` avoiding the poles/zeros of `gnPhaseFactor`. -/
theorem exists_differentiable_analyticDiffEq {g : ℝ → ℂ} {L : ℝ} (hL : 0 < L)
    (hg : Differentiable ℝ g)
    (h1 : ∀ x : ℝ, 2 + Complex.I * g (x / 2) ≠ 0)
    (h2 : ∀ x : ℝ, 2 - 3 * Complex.I * g (x / 2) ≠ 0)
    (h3 : ∀ x : ℝ, 2 - Complex.I * g (x / 2) ≠ 0) :
    ∃ h : ℝ → ℂ, Differentiable ℝ h ∧ (∀ x : ℝ, h x ≠ 0) ∧ AnalyticDiffEq g L h :=
  exists_differentiable_diffEq_of_phase hL (differentiable_gnPhaseFactor hg h1 h2)
    fun x ↦ gnPhaseFactor_ne_zero (h1 x) (h2 x) (h3 x)

/-- Pointwise differentiability of `integrableCouplingPlus α β` whenever the discriminant avoids
the nonpositive real branch cut `Complex.slitPlaneᶜ`. -/
theorem differentiableAt_integrableCouplingPlus (α β : ℂ) {t : ℝ}
    (hs : 4 * (2 * α * (t : ℂ) + β) ^ 2 + 3 ∈ Complex.slitPlane) :
    DifferentiableAt ℝ (integrableCouplingPlus α β) t := by
  rw [show integrableCouplingPlus α β = fun s : ℝ ↦ (2 / 3 : ℂ) * (-2 * (2 * α * (s : ℂ) + β) +
    Complex.sqrt (4 * (2 * α * (s : ℂ) + β) ^ 2 + 3)) from
    funext (integrableCouplingPlus_def α β)]
  have hw : DifferentiableAt ℝ (fun s : ℝ ↦ 2 * α * (s : ℂ) + β) t :=
    (Complex.ofRealCLM.differentiableAt.const_mul (2 * α)).add_const β
  exact ((hw.const_mul (-2)).add (((Complex.differentiableAt_sqrt hs).restrictScalars ℝ).comp t
    (((hw.pow 2).const_mul 4).add_const 3))).const_mul (2 / 3 : ℂ)

/-- Global differentiability of `integrableCouplingPlus α β` when the discriminant remains in
`Complex.slitPlane` along the real axis. -/
theorem differentiable_integrableCouplingPlus (α β : ℂ)
    (hs : ∀ t : ℝ, 4 * (2 * α * (t : ℂ) + β) ^ 2 + 3 ∈ Complex.slitPlane) :
    Differentiable ℝ (integrableCouplingPlus α β) :=
  fun t ↦ differentiableAt_integrableCouplingPlus α β (hs t)

/-- Whenever `α.re = 0` and `β.re ≠ 0` (such as `α = -Complex.I`, `β = 1 / 10`), the
discriminant of `integrableCouplingPlus α β` lies in `Complex.slitPlane` for all `t : ℝ`. -/
theorem integrableCouplingPlus_slitPlane_of_re_zero {α β : ℂ}
    (hα : α.re = 0) (hβ : β.re ≠ 0) (t : ℝ) :
    4 * (2 * α * (t : ℂ) + β) ^ 2 + 3 ∈ Complex.slitPlane := by
  let w : ℂ := 2 * α * (t : ℂ) + β
  have hwre : w.re = β.re := by simp [w, hα]
  rw [Complex.mem_slitPlane_iff]
  by_cases hwim : w.im = 0
  · have hre : (4 * w ^ 2 + 3).re = 4 * w.re ^ 2 + 3 := by
      simp only [sq, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        hwim, zero_mul, mul_zero, sub_zero]
    exact Or.inl (by rw [hre]; positivity)
  · have him : (4 * w ^ 2 + 3).im = 8 * w.re * w.im := by
      simp only [sq, Complex.add_im, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, add_zero]; ring
    exact Or.inr (by rw [him, hwre]; exact mul_ne_zero (mul_ne_zero (by norm_num) hβ) hwim)

/-- Whenever `α.re = 0` and `β.re ≠ 0`, `integrableCouplingPlus α β` automatically avoids all
zeros and poles of `gnPhaseFactor`, `gnSMatrix`, and `gnSMatrixInv`. -/
theorem integrableCouplingPlus_nonpoles_of_re_zero {α β : ℂ}
    (hα : α.re = 0) (hβ : β.re ≠ 0) (x : ℝ) :
    let g := integrableCouplingPlus α β
    2 + Complex.I * g (x / 2) ≠ 0 ∧ 2 - 3 * Complex.I * g (x / 2) ≠ 0 ∧
      2 - Complex.I * g (x / 2) ≠ 0 ∧ gnPhaseFactor g x ≠ 0 ∧
      Complex.I * gnCouplingParam g x + 1 ≠ 0 ∧ 1 - Complex.I * gnCouplingParam g x ≠ 0 := by
  intro g
  have hf : gnCouplingParam g x = α * (x : ℂ) + β := by
    have h := (gnCouplingParam_integrableCoupling α β (x / 2)).2.2.1
    rw [show (2 : ℝ) * (x / 2) = x by ring,
      show 2 * α * ((x / 2 : ℝ) : ℂ) + β = α * (x : ℂ) + β by push_cast; ring] at h; exact h
  have hneI : gnCouplingParam g x ≠ Complex.I ∧ gnCouplingParam g x ≠ -Complex.I :=
    ⟨fun h ↦ hβ (by simpa [hα] using congrArg Complex.re (hf.symm.trans h)),
     fun h ↦ hβ (by simpa [hα] using congrArg Complex.re (hf.symm.trans h))⟩
  have h1 : 2 + Complex.I * g (x / 2) ≠ 0 := fun h ↦ hneI.2 (by
    rw [gnCouplingParam_def, eq_neg_I_mul_of_I_mul (show Complex.I * g (x / 2) = -2 by
      linear_combination h)]; field_simp; ring_nf; rw [Complex.I_sq]; ring)
  have h2 : 2 - 3 * Complex.I * g (x / 2) ≠ 0 := fun h ↦ hneI.1 (by
    rw [gnCouplingParam_def, eq_neg_I_mul_of_I_mul (show Complex.I * g (x / 2) = 2 / 3 by
      linear_combination -(1 / 3 : ℂ) * h)]; field_simp; ring_nf; rw [Complex.I_sq]; ring)
  have h3 : 2 - Complex.I * g (x / 2) ≠ 0 := fun h ↦ hneI.1 (by
    rw [gnCouplingParam_def, eq_neg_I_mul_of_I_mul (show Complex.I * g (x / 2) = 2 by
      linear_combination -h)]; field_simp; ring_nf; rw [Complex.I_sq]; ring)
  have hd1 : Complex.I * gnCouplingParam g x + 1 ≠ 0 := fun h ↦ hneI.1 (by
    rw [eq_neg_I_mul_of_I_mul (show Complex.I * gnCouplingParam g x = -1 by
      linear_combination h)]; ring)
  have hd2 : 1 - Complex.I * gnCouplingParam g x ≠ 0 := fun h ↦ hneI.2 (by
    rw [eq_neg_I_mul_of_I_mul (show Complex.I * gnCouplingParam g x = 1 by
      linear_combination -h)]; ring)
  exact ⟨h1, h2, h3, gnPhaseFactor_ne_zero h1 h2 h3, hd1, hd2⟩

end AnalyticDifferenceEquation

section LargeCouplingLimit

/-- Large-`α, β` asymptotic coupling strength $g_{\mathrm{approx}}(t) = \frac{1}{4(\alpha t +
\beta/2)}$ (`eq:largeg`, L471). -/
noncomputable def approxCoupling (α β : ℂ) (t : ℝ) : ℂ := 1 / (4 * (α * (t : ℂ) + β / 2))

lemma approxCoupling_def (α β : ℂ) (t : ℝ) :
    approxCoupling α β t = 1 / (4 * (α * (t : ℂ) + β / 2)) := by rfl

/-- Sharp Gamma-ratio solution `h(x)` to `AnalyticDiffEq (approxCoupling α β) L` (repair of
L475 with Gamma shifts `-i/(4α)` and `+i/(4α)`). -/
noncomputable def approxPhaseSolution (α β L : ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * n * (x : ℂ) / L) *
    Complex.Gamma (((x : ℂ) + β / α - Complex.I / (4 * α)) / L) /
      Complex.Gamma (((x : ℂ) + β / α + Complex.I / (4 * α)) / L)

lemma approxPhaseSolution_def (α β L : ℂ) (n : ℤ) (x : ℝ) :
    approxPhaseSolution α β L n x =
      Complex.exp (2 * Real.pi * Complex.I * n * (x : ℂ) / L) *
        Complex.Gamma (((x : ℂ) + β / α - Complex.I / (4 * α)) / L) /
          Complex.Gamma (((x : ℂ) + β / α + Complex.I / (4 * α)) / L) := by rfl

/-- Literal printed Gamma-ratio formula from `arXiv:2510.14764v1` L475 (with shifts `-i/α` and
`-i/(2α)`). -/
noncomputable def literalApproxPhaseSolution (α β L : ℂ) (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * n * (x : ℂ) / L) *
    Complex.Gamma (((x : ℂ) + β / α - Complex.I / α) / L) /
      Complex.Gamma (((x : ℂ) + β / α - Complex.I / (2 * α)) / L)

lemma literalApproxPhaseSolution_def (α β L : ℂ) (n : ℤ) (x : ℝ) :
    literalApproxPhaseSolution α β L n x =
      Complex.exp (2 * Real.pi * Complex.I * n * (x : ℂ) / L) *
        Complex.Gamma (((x : ℂ) + β / α - Complex.I / α) / L) /
          Complex.Gamma (((x : ℂ) + β / α - Complex.I / (2 * α)) / L) := by rfl

private lemma gnPhaseFactor_approxCoupling {α β : ℂ} {x : ℝ}
    (hw : α * (x : ℂ) + β ≠ 0) (hp1 : 4 * (α * (x : ℂ) + β) + Complex.I ≠ 0)
    (hp3 : 4 * (α * (x : ℂ) + β) - 3 * Complex.I ≠ 0) :
    gnPhaseFactor (approxCoupling α β) x =
      (4 * (α * (x : ℂ) + β) - Complex.I) / (4 * (α * (x : ℂ) + β) + Complex.I) := by
  have hg : approxCoupling α β (x / 2) = 1 / (2 * (α * (x : ℂ) + β)) := by
    rw [approxCoupling_def, show ((x / 2 : ℝ) : ℂ) = (x : ℂ) / 2 by push_cast; ring]; congr 1; ring
  have hw2 : 2 * (α * (x : ℂ) + β) ≠ 0 := mul_ne_zero (by norm_num) hw
  have h1 : 2 + Complex.I * approxCoupling α β (x / 2) ≠ 0 := by
    rw [hg, show 2 + Complex.I * (1 / (2 * (α * (x : ℂ) + β))) =
      (4 * (α * (x : ℂ) + β) + Complex.I) / (2 * (α * (x : ℂ) + β)) by field_simp [hw2]; ring]
    exact div_ne_zero hp1 hw2
  have h2 : 2 - 3 * Complex.I * approxCoupling α β (x / 2) ≠ 0 := by
    rw [hg, show 2 - 3 * Complex.I * (1 / (2 * (α * (x : ℂ) + β))) =
      (4 * (α * (x : ℂ) + β) - 3 * Complex.I) / (2 * (α * (x : ℂ) + β)) by field_simp [hw2]; ring]
    exact div_ne_zero hp3 hw2
  rw [gnPhaseFactor_eq_cayley h1 h2, hg]; field_simp [hw2]; ring

/-- Pointwise shift relation verifying `approxPhaseSolution` solves the difference equation for
`approxCoupling` away from poles. -/
theorem approxPhaseSolution_shift (α β L : ℂ) (n : ℤ) {x : ℝ}
    (hLim : L.im = 0) (hL : L ≠ 0) (hα : α ≠ 0)
    (hw : α * (x : ℂ) + β ≠ 0) (hp3 : 4 * (α * (x : ℂ) + β) - 3 * Complex.I ≠ 0)
    (hsn : ∀ m : ℕ, ((x : ℂ) + β / α - Complex.I / (4 * α)) / L ≠ -(m : ℂ))
    (hsdm : ∀ m : ℕ, ((x : ℂ) + β / α + Complex.I / (4 * α)) / L ≠ -(m : ℂ)) :
    approxPhaseSolution α β L n (x + L.re) =
      gnPhaseFactor (approxCoupling α β) x * approxPhaseSolution α β L n x := by
  have hsn0 : ((x : ℂ) + β / α - Complex.I / (4 * α)) / L ≠ 0 := by simpa using hsn 0
  have hsd0 : ((x : ℂ) + β / α + Complex.I / (4 * α)) / L ≠ 0 := by simpa using hsdm 0
  have hLre : (L.re : ℂ) = L := Complex.ext rfl (by simp [hLim])
  have hp1 : 4 * (α * (x : ℂ) + β) + Complex.I ≠ 0 := fun h ↦
    hsd0 (by field_simp [hα, hL]; linear_combination h)
  rw [gnPhaseFactor_approxCoupling hw hp1 hp3]
  dsimp [approxPhaseSolution]; rw [Complex.ofReal_add, hLre]
  rw [show Complex.exp (2 * Real.pi * Complex.I * n * ((x : ℂ) + L) / L) =
      Complex.exp (2 * Real.pi * Complex.I * n * (x : ℂ) / L) by
    rw [show 2 * Real.pi * Complex.I * n * ((x : ℂ) + L) / L =
      2 * Real.pi * Complex.I * n * (x : ℂ) / L + (n : ℂ) * (2 * Real.pi * Complex.I) by
      field_simp [hL], Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one],
    show (((x : ℂ) + L) + β / α - Complex.I / (4 * α)) / L =
      ((x : ℂ) + β / α - Complex.I / (4 * α)) / L + 1 by field_simp [hL]; ring,
    show (((x : ℂ) + L) + β / α + Complex.I / (4 * α)) / L =
      ((x : ℂ) + β / α + Complex.I / (4 * α)) / L + 1 by field_simp [hL]; ring,
    Complex.Gamma_add_one _ hsn0, Complex.Gamma_add_one _ hsd0]
  have hgne := Complex.Gamma_ne_zero hsdm
  rw [← show (((x : ℂ) + β / α - Complex.I / (4 * α)) / L) /
      (((x : ℂ) + β / α + Complex.I / (4 * α)) / L) =
      (4 * (α * (x : ℂ) + β) - Complex.I) / (4 * (α * (x : ℂ) + β) + Complex.I) by
    rw [div_eq_div_iff hsd0 hp1]; field_simp [hα, hL]]
  field_simp [hsd0, hgne]

/-- `approxPhaseSolution` satisfies `AnalyticDiffEq (approxCoupling α β) L.re` globally when
avoiding poles for all `x : ℝ`. -/
theorem approxPhaseSolution_analyticDiffEq (α β L : ℂ) (n : ℤ)
    (hLim : L.im = 0) (hL : L ≠ 0) (hα : α ≠ 0)
    (hw : ∀ x : ℝ, α * (x : ℂ) + β ≠ 0)
    (hp3 : ∀ x : ℝ, 4 * (α * (x : ℂ) + β) - 3 * Complex.I ≠ 0)
    (hsn : ∀ (x : ℝ) (m : ℕ), ((x : ℂ) + β / α - Complex.I / (4 * α)) / L ≠ -(m : ℂ))
    (hsdm : ∀ (x : ℝ) (m : ℕ), ((x : ℂ) + β / α + Complex.I / (4 * α)) / L ≠ -(m : ℂ)) :
    AnalyticDiffEq (approxCoupling α β) L.re (approxPhaseSolution α β L n) :=
  fun x ↦ approxPhaseSolution_shift α β L n hLim hL hα (hw x) (hp3 x) (hsn x) (hsdm x)

/-- Whenever `α.re = 0`, `α ≠ 0`, `β.re ≠ 0`, `L.im = 0`, and `L ≠ 0`, `approxPhaseSolution`
avoids all poles automatically and solves `AnalyticDiffEq (approxCoupling α β) L.re`. -/
theorem approxPhaseSolution_analyticDiffEq_of_re_zero {α β L : ℂ} (n : ℤ)
    (hαre : α.re = 0) (hα : α ≠ 0) (hβ : β.re ≠ 0) (hLim : L.im = 0) (hL : L ≠ 0) :
    AnalyticDiffEq (approxCoupling α β) L.re (approxPhaseSolution α β L n) := by
  have hαim : α.im ≠ 0 := fun h ↦ hα (Complex.ext hαre h)
  have hLre : L.re ≠ 0 := fun h ↦ hL (Complex.ext h hLim)
  have hL_eq : L = (L.re : ℂ) := Complex.ext rfl (by simp [hLim])
  have hα_eq : α = Complex.I * (α.im : ℂ) := Complex.ext (by simp [hαre]) (by simp)
  have him_div : ∀ (x c : ℝ),
      ((((x : ℂ) + β / α + (c : ℂ) * Complex.I / α) / L).im) ≠ 0 := fun x c h ↦ by
    have him : (((x : ℂ) + β / α + (c : ℂ) * Complex.I / α) / L).im =
        -β.re / (α.im * L.re) := by
      rw [hL_eq, hα_eq]
      simp only [div_eq_mul_inv, mul_inv, Complex.inv_I, ← Complex.ofReal_inv, Complex.add_im,
        Complex.add_re, Complex.mul_im, Complex.mul_re, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
        sub_zero, add_zero, zero_add]
      field_simp [hαim, hLre]; ring
    rw [him] at h
    exact hβ ((div_eq_zero_iff.mp h).elim neg_eq_zero.mp fun h0 ↦ absurd h0 (mul_ne_zero hαim hLre))
  refine approxPhaseSolution_analyticDiffEq α β L n hLim hL hα
    (fun x h ↦ hβ (by simpa [hαre] using congrArg Complex.re h))
    (fun x h ↦ hβ (by linarith [show 4 * β.re = 0 by simpa [hαre] using congrArg Complex.re h]))
    (fun x m h ↦ him_div x (-1 / 4) (by
      rw [show ((x : ℂ) + β / α + ((-1 / 4 : ℝ) : ℂ) * Complex.I / α) / L =
        ((x : ℂ) + β / α - Complex.I / (4 * α)) / L by push_cast; ring, h]; simp))
    (fun x m h ↦ him_div x (1 / 4) (by
      rw [show ((x : ℂ) + β / α + ((1 / 4 : ℝ) : ℂ) * Complex.I / α) / L =
        ((x : ℂ) + β / α + Complex.I / (4 * α)) / L by push_cast; ring, h]; simp))

/-- Differentiability of `approxPhaseSolution α β L n` at `x : ℝ` away from nonpositive integer
poles of the numerator Gamma factor. -/
theorem approxPhaseSolution_differentiableAt (α β L : ℂ) (n : ℤ) (hα : α ≠ 0) {x : ℝ}
    (hsn : ∀ m : ℕ, ((x : ℂ) + β / α - Complex.I / (4 * α)) / L ≠ -(m : ℂ)) :
    DifferentiableAt ℝ (approxPhaseSolution α β L n) x := by
  have harg : ∀ t : ℝ, (t : ℂ) + β / α - Complex.I / (4 * α) =
      (4 * (α * (t : ℂ) + β) - Complex.I) / (4 * α) := fun t ↦ by field_simp [hα]
  have hsn' : ∀ m : ℕ, ((4 * (α * (x : ℂ) + β) - Complex.I) / (4 * α)) / L ≠ -(m : ℂ) :=
    fun m e ↦ hsn m (by rw [harg x]; exact e)
  rw [show approxPhaseSolution α β L n = fun t : ℝ ↦
      Complex.exp (2 * Real.pi * Complex.I * n * (t : ℂ) / L) *
        Complex.Gamma (((4 * (α * (t : ℂ) + β) - Complex.I) / (4 * α)) / L) *
        (Complex.Gamma (((t : ℂ) + β / α + Complex.I / (4 * α)) / L))⁻¹ from
    funext fun t ↦ by rw [approxPhaseSolution_def, harg t]; simp only [div_eq_mul_inv]]
  have hc := Complex.ofRealCLM.differentiable
  exact ((((hc.const_mul (2 * Real.pi * Complex.I * n)).div_const L).cexp x).mul
    (((Complex.differentiableAt_Gamma _ hsn').restrictScalars ℝ).comp x
      ((((((hc.const_mul α).add_const β).const_mul 4).sub_const Complex.I).div_const
        (4 * α)).div_const L x))).mul
    (((Complex.differentiable_one_div_Gamma.restrictScalars ℝ).comp
      (((hc.add_const (β / α)).add_const (Complex.I / (4 * α))).div_const L)) x)

private lemma complex_re_ne_zero {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 :=
  fun e ↦ h (by rw [e, Complex.zero_re])

/-- Counterexample to the literal L475 Gamma-ratio formula `literalApproxPhaseSolution`: at
`n = 0, L = 1, α = 1, β = 1, x = 0`, it fails `AnalyticDiffEq (approxCoupling 1 1) 1`. -/
theorem approxPhaseSolution_literal_counterexample :
    ¬ AnalyticDiffEq (approxCoupling 1 1) 1 (literalApproxPhaseSolution 1 1 1 0) := by
  intro heq; have h0 := heq 0
  have h1 : (1 - Complex.I : ℂ) ≠ 0 := complex_re_ne_zero (by simp)
  have h2 : (1 - Complex.I / 2 : ℂ) ≠ 0 := complex_re_ne_zero (by simp)
  have h4p : (4 + Complex.I : ℂ) ≠ 0 := complex_re_ne_zero (by simp)
  have hgn : gnPhaseFactor (approxCoupling 1 1) 0 = (4 - Complex.I) / (4 + Complex.I) := by
    simpa using gnPhaseFactor_approxCoupling (α := 1) (β := 1) (x := 0) (by norm_num)
      (complex_re_ne_zero (by simp)) (complex_re_ne_zero (by simp))
  have hg1 := Complex.Gamma_ne_zero_of_re_pos (by simp : (1 - Complex.I : ℂ).re > 0)
  have hg2 := Complex.Gamma_ne_zero_of_re_pos (by simp : (1 - Complex.I / 2 : ℂ).re > 0)
  have hLHS : literalApproxPhaseSolution 1 1 1 0 (0 + 1) =
      ((1 - Complex.I) / (1 - Complex.I / 2)) * literalApproxPhaseSolution 1 1 1 0 0 := by
    dsimp [literalApproxPhaseSolution]
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, one_mul, Complex.ofReal_one,
      zero_add, div_one, mul_one]
    rw [show (1 : ℂ) + 1 - Complex.I = (1 - Complex.I) + 1 by ring,
      show (1 : ℂ) + 1 - Complex.I / 2 = (1 - Complex.I / 2) + 1 by ring,
      Complex.Gamma_add_one _ h1, Complex.Gamma_add_one _ h2]; field_simp [h2, hg2]
  have hlit0 : literalApproxPhaseSolution 1 1 1 0 0 ≠ 0 := by
    dsimp [literalApproxPhaseSolution]
    simp only [Int.cast_zero, mul_zero, Complex.exp_zero, one_mul, zero_add, div_one, mul_one]
    exact div_ne_zero hg1 hg2
  rw [hLHS, hgn] at h0
  have hre := congrArg Complex.re ((div_eq_div_iff h2 h4p).mp (mul_right_cancel₀ hlit0 h0))
  simp at hre; norm_num at hre

private lemma integrableCouplingPlus_diff_core {W s : ℂ} (hW : W ≠ 0) (hden : s + 2 * W ≠ 0)
    (hs2 : s ^ 2 = 4 * W ^ 2 + 3) :
    (2 / 3 : ℂ) * (-2 * W + s) - 1 / (2 * W) = -3 / (2 * W * (s + 2 * W) ^ 2) := by
  field_simp [hW, hden]; linear_combination (4 * W * (s + 2 * W) - 3) * hs2

/-- Exact algebraic difference between `integrableCouplingPlus` and `approxCoupling` (`eq:largeg`
L471). -/
theorem approxCoupling_integrableCouplingPlus_diff_eq (α β : ℂ) (t : ℝ)
    (hw : 2 * α * (t : ℂ) + β ≠ 0)
    (hden : Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3) + 2 * (2 * α * (t : ℂ) + β) ≠ 0) :
    integrableCouplingPlus α β t - approxCoupling α β t =
      -3 / (2 * (2 * α * (t : ℂ) + β) *
        (Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3) + 2 * (2 * α * (t : ℂ) + β)) ^ 2) := by
  rw [integrableCouplingPlus_def, approxCoupling_def,
    show 4 * (α * (t : ℂ) + β / 2) = 2 * (2 * α * (t : ℂ) + β) by ring]
  exact integrableCouplingPlus_diff_core hw hden (Complex.sq_sqrt _)

/-- Cubic `O(1/Y^3)` decay bound between `integrableCouplingPlus` and `approxCoupling` in the
right half-plane `0 < (2 * α * t + β).re`. -/
theorem approxCoupling_integrableCouplingPlus_diff_le {α β : ℂ} {t : ℝ}
    (hre : 0 < (2 * α * (t : ℂ) + β).re) :
    ‖integrableCouplingPlus α β t - approxCoupling α β t‖ ≤
      3 / (8 * ‖2 * α * (t : ℂ) + β‖ * (2 * α * (t : ℂ) + β).re ^ 2) := by
  have hw : 2 * α * (t : ℂ) + β ≠ 0 := complex_re_ne_zero hre.ne'
  have hsre : 0 ≤ (Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3)).re :=
    Complex.sqrt_re_nonneg _
  have hden_re : 2 * (2 * α * (t : ℂ) + β).re ≤
      (Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3) + 2 * (2 * α * (t : ℂ) + β)).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
      sub_zero]; linarith
  have hden_norm : 2 * (2 * α * (t : ℂ) + β).re ≤
      ‖Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3) + 2 * (2 * α * (t : ℂ) + β)‖ :=
    hden_re.trans (Complex.re_le_norm _)
  have hden : Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3) + 2 * (2 * α * (t : ℂ) + β) ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith)
  rw [approxCoupling_integrableCouplingPlus_diff_eq α β t hw hden, norm_div, norm_neg,
    show ‖(3 : ℂ)‖ = 3 by norm_num, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_pow]
  have : 0 < ‖2 * α * (t : ℂ) + β‖ := norm_pos_iff.mpr hw
  refine div_le_div_of_nonneg_left (by norm_num) (by positivity) ?_
  calc 8 * ‖2 * α * (t : ℂ) + β‖ * (2 * α * (t : ℂ) + β).re ^ 2
      = 2 * ‖2 * α * (t : ℂ) + β‖ * (2 * (2 * α * (t : ℂ) + β).re) ^ 2 := by ring
    _ ≤ 2 * ‖2 * α * (t : ℂ) + β‖ *
        ‖Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3) + 2 * (2 * α * (t : ℂ) + β)‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hden_norm 2) (by positivity)

/-- Exact `O(1/Y^2)` agreement and sharp two-sided `Θ(1/Y^2)` discrepancy between the exact
shift ratio of `approxPhaseSolution` (`gnPhaseFactor (approxCoupling α β) x`) and the literal
L475 Gamma-shift ratio `((x + β/α - i/α) / L) / ((x + β/α - i/(2α)) / L)` for
`Y = α * x + β`. Both ratios agree with `1 - i / (2Y)` to order `O(1 / ‖Y‖^2)`, while their
difference equals `3 / ((2Y - i)(4Y + i))` of exact size `Θ(1 / ‖Y‖^2)`. -/
theorem approxPhaseSolution_literal_O_one_div_Y_sq {α β L : ℂ} {x : ℝ}
    (hα : α ≠ 0) (hL : L ≠ 0) (hY : 1 ≤ ‖α * (x : ℂ) + β‖) :
    let Y : ℂ := α * (x : ℂ) + β
    let rExact := gnPhaseFactor (approxCoupling α β) x
    let rLit := (((x : ℂ) + β / α - Complex.I / α) / L) /
      (((x : ℂ) + β / α - Complex.I / (2 * α)) / L)
    rExact = (4 * Y - Complex.I) / (4 * Y + Complex.I) ∧
      rLit = (2 * Y - 2 * Complex.I) / (2 * Y - Complex.I) ∧
      rLit - rExact = 3 / ((2 * Y - Complex.I) * (4 * Y + Complex.I)) ∧
      ‖rExact - (1 - Complex.I / (2 * Y))‖ ≤ 1 / (6 * ‖Y‖ ^ 2) ∧
      ‖rLit - (1 - Complex.I / (2 * Y))‖ ≤ 1 / (2 * ‖Y‖ ^ 2) ∧
      1 / (5 * ‖Y‖ ^ 2) ≤ ‖rLit - rExact‖ ∧ ‖rLit - rExact‖ ≤ 1 / ‖Y‖ ^ 2 := by
  intro Y rExact rLit
  have hY0 : Y ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
  have h4n : ‖(4 : ℂ)‖ = 4 := by norm_num
  have h2Y_lb : ‖Y‖ ≤ ‖2 * Y - Complex.I‖ := by
    have h := norm_sub_norm_le (2 * Y) Complex.I; rw [norm_mul, h2n, Complex.norm_I] at h; linarith
  have h2Y_ub : ‖2 * Y - Complex.I‖ ≤ 3 * ‖Y‖ := by
    have h := norm_sub_le (2 * Y) Complex.I; rw [norm_mul, h2n, Complex.norm_I] at h; linarith
  have h4Y_lb : 3 * ‖Y‖ ≤ ‖4 * Y + Complex.I‖ := by
    have h := norm_sub_norm_le (4 * Y) (-Complex.I)
    rw [sub_neg_eq_add, norm_mul, h4n, norm_neg, Complex.norm_I] at h; linarith
  have h4Y_ub : ‖4 * Y + Complex.I‖ ≤ 5 * ‖Y‖ := by
    have h := norm_add_le (4 * Y) Complex.I; rw [norm_mul, h4n, Complex.norm_I] at h; linarith
  have h4Y3_lb : 1 ≤ ‖4 * Y - 3 * Complex.I‖ := by
    have h := norm_sub_norm_le (4 * Y) (3 * Complex.I)
    rw [norm_mul, h4n, norm_mul, show ‖(3 : ℂ)‖ = 3 by norm_num, Complex.norm_I] at h; linarith
  have hp1 : 4 * Y + Complex.I ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hp2 : 2 * Y - Complex.I ≠ 0 := norm_ne_zero_iff.mp (by linarith)
  have hrE : rExact = (4 * Y - Complex.I) / (4 * Y + Complex.I) :=
    gnPhaseFactor_approxCoupling hY0 hp1 (norm_ne_zero_iff.mp (by linarith))
  have hrL : rLit = (2 * Y - 2 * Complex.I) / (2 * Y - Complex.I) := by
    dsimp [rLit, Y]; field_simp [hα, hL]
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, Complex.I_sq]; ring
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num
  have hdiff : rLit - rExact = 3 / ((2 * Y - Complex.I) * (4 * Y + Complex.I)) := by
    rw [hrL, hrE, div_sub_div _ _ hp2 hp1,
      div_eq_div_iff (mul_ne_zero hp2 hp1) (mul_ne_zero hp2 hp1)]
    ring_nf; rw [Complex.I_sq, hI3, hI4]; ring
  have h2Y0 : 2 * Y ≠ 0 := mul_ne_zero (by norm_num) hY0
  have he1 : rExact - (1 - Complex.I / (2 * Y)) = -1 / (2 * Y * (4 * Y + Complex.I)) := by
    rw [hrE, one_sub_div h2Y0, div_sub_div _ _ hp1 h2Y0,
      div_eq_div_iff (mul_ne_zero hp1 h2Y0) (mul_ne_zero h2Y0 hp1)]
    ring_nf; rw [Complex.I_sq, hI3]; ring
  have hl1 : rLit - (1 - Complex.I / (2 * Y)) = 1 / (2 * Y * (2 * Y - Complex.I)) := by
    rw [hrL, one_sub_div h2Y0, div_sub_div _ _ hp2 h2Y0,
      div_eq_div_iff (mul_ne_zero hp2 h2Y0) (mul_ne_zero h2Y0 hp2)]
    ring_nf; rw [Complex.I_sq, hI3]; ring
  refine ⟨hrE, hrL, hdiff, ?_, ?_, ?_, ?_⟩
  · rw [he1, norm_div, norm_neg, norm_one, norm_mul, norm_mul, h2n]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [norm_nonneg Y])
  · rw [hl1, norm_div, norm_one, norm_mul, norm_mul, h2n]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith [norm_nonneg Y])
  · rw [hdiff, norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num, norm_mul]
    calc 1 / (5 * ‖Y‖ ^ 2) = 3 / (15 * ‖Y‖ ^ 2) := by ring
      _ ≤ 3 / (‖2 * Y - Complex.I‖ * ‖4 * Y + Complex.I‖) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
  · rw [hdiff, norm_div, show ‖(3 : ℂ)‖ = 3 by norm_num, norm_mul]
    calc 3 / (‖2 * Y - Complex.I‖ * ‖4 * Y + Complex.I‖) ≤ 3 / (‖Y‖ * (3 * ‖Y‖)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity)
            (mul_le_mul h2Y_lb h4Y_lb (by positivity) (norm_nonneg _))
      _ = 1 / ‖Y‖ ^ 2 := by field_simp [norm_ne_zero_iff.mpr hY0]

/-- Small-coupling (`α, β ≪ 1`, L477) exact identity expanding `integrableCouplingPlus` around its
linear part $\frac{2}{\sqrt{3}} - \frac{4}{3}(2\alpha t + \beta)$. -/
theorem smallCoupling_integrableCouplingPlus_linear_eq (α β : ℂ) (t : ℝ)
    (hden : Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3) + (Real.sqrt 3 : ℂ) ≠ 0) :
    integrableCouplingPlus α β t -
        (2 / (Real.sqrt 3 : ℂ) - (4 / 3 : ℂ) * (2 * α * (t : ℂ) + β)) =
      (8 / 3 : ℂ) * (2 * α * (t : ℂ) + β) ^ 2 /
        (Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3) + (Real.sqrt 3 : ℂ)) := by
  set W : ℂ := 2 * α * (t : ℂ) + β
  set s : ℂ := Complex.sqrt (4 * W ^ 2 + 3)
  set r3 : ℂ := (Real.sqrt 3 : ℂ)
  have hs2 : s ^ 2 = 4 * W ^ 2 + 3 := Complex.sq_sqrt _
  have hr3_sq : r3 ^ 2 = 3 := by dsimp [r3]; norm_cast; exact Real.sq_sqrt (by norm_num)
  have hr3_ne : r3 ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  rw [integrableCouplingPlus_def]
  change (2 / 3 : ℂ) * (-2 * W + s) - (2 / r3 - (4 / 3 : ℂ) * W) = (8 / 3 : ℂ) * W ^ 2 / (s + r3)
  field_simp [hr3_ne, hden]
  linear_combination (2 * r3) * hs2 + (2 * s) * hr3_sq

/-- Small-coupling (`α, β ≪ 1`, L477) quadratic remainder bound: when `α, β` are small,
`integrableCouplingPlus α β t` is linear in `t` up to $O(\|2\alpha t + \beta\|^2)$. -/
theorem smallCoupling_integrableCouplingPlus_linear_le (α β : ℂ) (t : ℝ) :
    ‖integrableCouplingPlus α β t -
        (2 / (Real.sqrt 3 : ℂ) - (4 / 3 : ℂ) * (2 * α * (t : ℂ) + β))‖ ≤
      (8 / (3 * Real.sqrt 3)) * ‖2 * α * (t : ℂ) + β‖ ^ 2 := by
  have hr3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsre : 0 ≤ (Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3)).re :=
    Complex.sqrt_re_nonneg _
  have hden_re : Real.sqrt 3 ≤
      (Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3) + (Real.sqrt 3 : ℂ)).re := by
    simp only [Complex.add_re, Complex.ofReal_re]; linarith
  have hden_norm : Real.sqrt 3 ≤
      ‖Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3) + (Real.sqrt 3 : ℂ)‖ :=
    hden_re.trans (Complex.re_le_norm _)
  have hden : Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3) + (Real.sqrt 3 : ℂ) ≠ 0 :=
    norm_ne_zero_iff.mp (by linarith)
  rw [smallCoupling_integrableCouplingPlus_linear_eq α β t hden, norm_div, norm_mul,
    show ‖(8 / 3 : ℂ)‖ = 8 / 3 by norm_num, norm_pow]
  calc ((8 / 3 : ℝ) * ‖2 * α * (t : ℂ) + β‖ ^ 2) /
        ‖Complex.sqrt (4 * (2 * α * (t : ℂ) + β) ^ 2 + 3) + (Real.sqrt 3 : ℂ)‖
      ≤ ((8 / 3 : ℝ) * ‖2 * α * (t : ℂ) + β‖ ^ 2) / Real.sqrt 3 :=
          div_le_div_of_nonneg_left (by positivity) hr3_pos hden_norm
    _ = (8 / (3 * Real.sqrt 3)) * ‖2 * α * (t : ℂ) + β‖ ^ 2 := by ring

end LargeCouplingLimit

section OrderAwareSeparation

/-- Order-aware scalar phase separation factor connecting `f^{Q}` and `A^{Q}` (`eq:separation`,
L422). When right mover `r` precedes left mover `l` in ordering `Q` (`Q.symm r < Q.symm l`),
the factor is `h(z_l - z_r)`; when `l` precedes `r`, it is `h(z_l - z_r + L)`. -/
noncomputable def exactPhaseProd {N : ℕ} (L : ℝ) (N_L : ℕ) (h : ℝ → ℂ)
    (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ) : ℂ :=
  ∏ r ∈ Finset.univ.filter (fun r : Fin N ↦ N_L ≤ r.1),
    ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 < N_L),
      if Q.symm r < Q.symm l then h (z l - z r) else h (z l - z r + L)

lemma exactPhaseProd_def {N : ℕ} (L : ℝ) (N_L : ℕ) (h : ℝ → ℂ)
    (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ) :
    exactPhaseProd L N_L h Q z =
      ∏ r ∈ Finset.univ.filter (fun r : Fin N ↦ N_L ≤ r.1),
        ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 < N_L),
          if Q.symm r < Q.symm l then h (z l - z r) else h (z l - z r + L) := by rfl

/-- At `Q = Fin.revPerm` (`N \dots 1`), `exactPhaseProd` reduces to the unshifted double product
$\prod_{r \ge N_L} \prod_{l < N_L} h(z_l - z_r)$ (`eq:separation`, L422). -/
theorem exactPhaseProd_revPerm {N : ℕ} (L : ℝ) (N_L : ℕ) (h : ℝ → ℂ) (z : Fin N → ℝ) :
    exactPhaseProd L N_L h Fin.revPerm z =
      ∏ r ∈ Finset.univ.filter (fun r : Fin N ↦ N_L ≤ r.1),
        ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 < N_L), h (z l - z r) := by
  rw [exactPhaseProd_def]
  refine Finset.prod_congr rfl fun r hr ↦ Finset.prod_congr rfl fun l hl ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hl
  have hlt : (Fin.revPerm : Equiv.Perm (Fin N)).symm r <
      (Fin.revPerm : Equiv.Perm (Fin N)).symm l := by
    rw [Fin.revPerm_symm]; change r.rev < l.rev; rw [Fin.lt_def, Fin.val_rev, Fin.val_rev]; omega
  simp only [hlt, ↓reduceIte]

private lemma perm_mul_symm_apply {α : Type*} (P Q : Equiv.Perm α) (x : α) :
    (P * Q).symm x = Q.symm (P.symm x) := (Equiv.symm_apply_eq _).mpr (by simp)

private lemma swap_adj_symm_lt_iff {N : ℕ} (Q : Equiv.Perm (Fin N)) (s : Fin N) (hs : s.1 + 1 < N)
    {a b : Fin N} (hab : ¬ (a = Q s ∧ b = Q ⟨s.1 + 1, hs⟩))
    (hba : ¬ (a = Q ⟨s.1 + 1, hs⟩ ∧ b = Q s)) :
    (Q * Equiv.swap s ⟨s.1 + 1, hs⟩).symm a < (Q * Equiv.swap s ⟨s.1 + 1, hs⟩).symm b ↔
      Q.symm a < Q.symm b := by
  let s' : Fin N := ⟨s.1 + 1, hs⟩; let u : ℕ := (Q.symm a).1; let v : ℕ := (Q.symm b).1
  have hval : ∀ x : Fin N, ((Equiv.swap s s').symm (Q.symm x)).1 =
      if (Q.symm x).1 = s.1 then s.1 + 1
      else if (Q.symm x).1 = s.1 + 1 then s.1 else (Q.symm x).1 := fun x ↦ by
    rw [Equiv.symm_swap]; by_cases h1 : (Q.symm x).1 = s.1
    · rw [Fin.ext h1, Equiv.swap_apply_left]; simp [s']
    · by_cases h2 : (Q.symm x).1 = s.1 + 1
      · have hx : Q.symm x = s' := Fin.ext h2
        rw [hx, Equiv.swap_apply_right]; dsimp [s']; split_ifs <;> omega
      · rw [Equiv.swap_apply_of_ne_of_ne (fun e ↦ h1 (congrArg Fin.val e))
          (fun e ↦ h2 (congrArg Fin.val e))]; simp [h1, h2]
  have hne_s : s.1 + 1 ≠ s.1 := by omega
  rw [Fin.lt_def, Fin.lt_def, perm_mul_symm_apply, perm_mul_symm_apply, hval a, hval b]
  change (if u = s.1 then s.1 + 1 else if u = s.1 + 1 then s.1 else u) <
    (if v = s.1 then s.1 + 1 else if v = s.1 + 1 then s.1 else v) ↔ u < v
  by_cases hu1 : u = s.1 <;> by_cases hu2 : u = s.1 + 1 <;>
    by_cases hv1 : v = s.1 <;> by_cases hv2 : v = s.1 + 1 <;>
    simp only [hu1, hu2, hv1, hv2, hne_s, ↓reduceIte] <;> try omega
  · exact absurd ⟨(Equiv.symm_apply_eq Q).mp (Fin.ext hu1),
      (Equiv.symm_apply_eq Q).mp (Fin.ext hv2)⟩ hab
  · exact absurd ⟨(Equiv.symm_apply_eq Q).mp (Fin.ext hu2),
      (Equiv.symm_apply_eq Q).mp (Fin.ext hv1)⟩ hba

private lemma prod_filter_split_pair {N : ℕ} (N_L : ℕ) (f : Fin N → Fin N → ℂ)
    {r₀ l₀ : Fin N} (hr₀ : N_L ≤ r₀.1) (hl₀ : l₀.1 < N_L) :
    (∏ r ∈ Finset.univ.filter (fun r : Fin N ↦ N_L ≤ r.1),
      ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 < N_L), f r l) =
    f r₀ l₀ * ((∏ r ∈ Finset.univ.filter (fun r : Fin N ↦ N_L ≤ r.1),
      ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 < N_L),
        if r = r₀ ∧ l = l₀ then (1 : ℂ) else f r l)) := by
  let R := Finset.univ.filter (fun r : Fin N ↦ N_L ≤ r.1)
  let Lset := Finset.univ.filter (fun l : Fin N ↦ l.1 < N_L)
  have hr_mem : r₀ ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩
  have h1 : ∀ r ∈ R, (∏ l ∈ Lset, f r l) = (if r = r₀ then f r₀ l₀ else 1) *
      ∏ l ∈ Lset, (if r = r₀ ∧ l = l₀ then (1 : ℂ) else f r l) := fun r _ ↦ by
    by_cases hrr : r = r₀
    · subst hrr; have hl_mem : l₀ ∈ Lset := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl₀⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), ← Finset.mul_prod_erase Lset _ hl_mem,
        ← Finset.mul_prod_erase Lset (fun l ↦ if r = r ∧ l = l₀ then (1 : ℂ) else f r l) hl_mem]
      simp only [true_and, ↓reduceIte, one_mul]
      congr 1; exact Finset.prod_congr rfl fun l hl ↦
        (ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_erase.mp hl).1)).symm
    · simp [hrr]
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, Finset.prod_eq_single r₀
    (fun r _ hr ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hr) (fun h ↦ absurd hr_mem h),
    ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

private lemma ite_iff_ite {p q : Prop} [Decidable p] [Decidable q] {a b : ℂ} (h : p ↔ q) :
    (if p then a else b) = if q then a else b := ite_congr (propext h) (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- Adjacent permutation of a right-mover `Q s` past a left-mover `Q (s + 1)` multiplies
`exactPhaseProd` by `gnPhaseFactor g (z (Q (s + 1)) - z (Q s))`. -/
theorem exactPhaseProd_swap_adj_RL {N : ℕ} {g : ℝ → ℂ} {L : ℝ} {N_L : ℕ} {h : ℝ → ℂ}
    (heq : AnalyticDiffEq g L h) (Q : Equiv.Perm (Fin N)) (s : Fin N) (hs : s.1 + 1 < N)
    (z : Fin N → ℝ) (hj : N_L ≤ (Q s).1) (hk : (Q ⟨s.1 + 1, hs⟩).1 < N_L) :
    exactPhaseProd L N_L h (Q * Equiv.swap s ⟨s.1 + 1, hs⟩) z =
      gnPhaseFactor g (z (Q ⟨s.1 + 1, hs⟩) - z (Q s)) * exactPhaseProd L N_L h Q z := by
  let s' : Fin N := ⟨s.1 + 1, hs⟩; let Q' := Q * Equiv.swap s s'
  let f : Equiv.Perm (Fin N) → Fin N → Fin N → ℂ := fun P r l ↦
    if P.symm r < P.symm l then h (z l - z r) else h (z l - z r + L)
  rw [exactPhaseProd_def, exactPhaseProd_def]
  change (∏ r ∈ _, ∏ l ∈ _, f Q' r l) =
    gnPhaseFactor g (z (Q s') - z (Q s)) * (∏ r ∈ _, ∏ l ∈ _, f Q r l)
  rw [prod_filter_split_pair N_L (f Q') hj hk, prod_filter_split_pair N_L (f Q) hj hk]
  have hfQ' : f Q' (Q s) (Q s') = h (z (Q s') - z (Q s) + L) := by
    have hnot : ¬ Q'.symm (Q s) < Q'.symm (Q s') := by
      simp only [Q', perm_mul_symm_apply, Equiv.symm_swap, Equiv.symm_apply_apply,
        Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact not_lt_of_gt (show s < s' by simp [s', Fin.lt_def])
    simp [f, hnot]
  have hfQ : f Q (Q s) (Q s') = h (z (Q s') - z (Q s)) := by
    simp only [f, show Q.symm (Q s) < Q.symm (Q s') by simp [s', Fin.lt_def], ↓reduceIte]
  have hrest : (∏ r ∈ Finset.univ.filter (fun r : Fin N ↦ N_L ≤ r.1),
      ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 < N_L),
        if r = Q s ∧ l = Q s' then (1 : ℂ) else f Q' r l) =
      (∏ r ∈ Finset.univ.filter (fun r : Fin N ↦ N_L ≤ r.1),
      ∏ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 < N_L),
        if r = Q s ∧ l = Q s' then (1 : ℂ) else f Q r l) := by
    refine Finset.prod_congr rfl fun r hr ↦ Finset.prod_congr rfl fun l hl ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hl
    by_cases hrl : r = Q s ∧ l = Q s'
    · simp [hrl]
    · simp only [hrl, ↓reduceIte, f]
      exact ite_iff_ite (swap_adj_symm_lt_iff Q s hs hrl fun ⟨hr2, _⟩ ↦ by cases hr2; omega)
  rw [hfQ', hfQ, heq (z (Q s') - z (Q s)), hrest, mul_assoc]

/-- Adjacent permutation of a left-mover `Q s` past a right-mover `Q (s + 1)` multiplies
`exactPhaseProd` by `(gnPhaseFactor g (z (Q s) - z (Q (s + 1))))⁻¹`. -/
theorem exactPhaseProd_swap_adj_LR {N : ℕ} {g : ℝ → ℂ} {L : ℝ} {N_L : ℕ} {h : ℝ → ℂ}
    (heq : AnalyticDiffEq g L h) (Q : Equiv.Perm (Fin N)) (s : Fin N) (hs : s.1 + 1 < N)
    (z : Fin N → ℝ) (hj : (Q s).1 < N_L) (hk : N_L ≤ (Q ⟨s.1 + 1, hs⟩).1)
    (hnz : gnPhaseFactor g (z (Q s) - z (Q ⟨s.1 + 1, hs⟩)) ≠ 0) :
    exactPhaseProd L N_L h (Q * Equiv.swap s ⟨s.1 + 1, hs⟩) z =
      (gnPhaseFactor g (z (Q s) - z (Q ⟨s.1 + 1, hs⟩)))⁻¹ * exactPhaseProd L N_L h Q z := by
  let s' : Fin N := ⟨s.1 + 1, hs⟩; let Q' := Q * Equiv.swap s s'
  have hRL := exactPhaseProd_swap_adj_RL heq Q' s hs z (by simpa [Q', s'] using hk)
    (by simpa [Q', s'] using hj)
  rw [show Q' * Equiv.swap s s' = Q by simp [Q', mul_assoc],
    show Q' s = Q s' by simp [Q', s'], show Q' s' = Q s by simp [Q', s']] at hRL
  change exactPhaseProd L N_L h Q' z =
    (gnPhaseFactor g (z (Q s) - z (Q s')))⁻¹ * exactPhaseProd L N_L h Q z
  rw [hRL, ← mul_assoc, inv_mul_cancel₀ hnz, one_mul]

/-- Adjacent permutation of two particles of the same chirality leaves `exactPhaseProd` unchanged.
-/
theorem exactPhaseProd_swap_adj_same {N : ℕ} (L : ℝ) (N_L : ℕ) (h : ℝ → ℂ)
    (Q : Equiv.Perm (Fin N)) (s : Fin N) (hs : s.1 + 1 < N) (z : Fin N → ℝ)
    (hsame : (Q s).1 < N_L ↔ (Q ⟨s.1 + 1, hs⟩).1 < N_L) :
    exactPhaseProd L N_L h (Q * Equiv.swap s ⟨s.1 + 1, hs⟩) z = exactPhaseProd L N_L h Q z := by
  rw [exactPhaseProd_def, exactPhaseProd_def]
  refine Finset.prod_congr rfl fun r hr ↦ Finset.prod_congr rfl fun l hl ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hl
  exact ite_iff_ite (swap_adj_symm_lt_iff Q s hs
    (fun ⟨_, h2⟩ ↦ by have : (Q s).1 < N_L := hsame.mpr (h2 ▸ hl); omega)
    (fun ⟨_, h2⟩ ↦ by have : (Q ⟨s.1 + 1, hs⟩).1 < N_L := hsame.mp (h2 ▸ hl); omega))

/-- Unified adjacent-swap law for `exactPhaseProd` under `AnalyticDiffEq`. -/
theorem exactPhaseProd_swap_adj {N : ℕ} {g : ℝ → ℂ} {L : ℝ} {N_L : ℕ} {h : ℝ → ℂ}
    (heq : AnalyticDiffEq g L h) (hnz : ∀ x : ℝ, gnPhaseFactor g x ≠ 0)
    (Q : Equiv.Perm (Fin N)) (s : Fin N) (hs : s.1 + 1 < N) (z : Fin N → ℝ) :
    exactPhaseProd L N_L h (Q * Equiv.swap s ⟨s.1 + 1, hs⟩) z =
      (if N_L ≤ (Q s).1 ∧ (Q ⟨s.1 + 1, hs⟩).1 < N_L then
          gnPhaseFactor g (z (Q ⟨s.1 + 1, hs⟩) - z (Q s))
        else if (Q s).1 < N_L ∧ N_L ≤ (Q ⟨s.1 + 1, hs⟩).1 then
          (gnPhaseFactor g (z (Q s) - z (Q ⟨s.1 + 1, hs⟩)))⁻¹
        else 1) * exactPhaseProd L N_L h Q z := by
  split_ifs with h1 h2
  · exact exactPhaseProd_swap_adj_RL heq Q s hs z h1.1 h1.2
  · exact exactPhaseProd_swap_adj_LR heq Q s hs z h2.1 h2.2 (hnz _)
  · rw [one_mul]; refine exactPhaseProd_swap_adj_same L N_L h Q s hs z
      ⟨fun h' ↦ by_contra fun hk ↦ h2 ⟨h', by omega⟩,
       fun h' ↦ by_contra fun hj ↦ h1 ⟨by omega, h'⟩⟩

private lemma finRotate_symm_val {N : ℕ} (hN : 0 < N) (i : Fin N) :
    ((finRotate N).symm i).1 = if i.1 = 0 then N - 1 else i.1 - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  have hi : (finRotate (m + 1)) ⟨if i.1 = 0 then m else i.1 - 1, by split_ifs <;> omega⟩ = i := by
    ext; rw [finRotate_apply]; split_ifs with h0
    · rw [Fin.val_add, show (1 : Fin (m + 1)).1 = 1 % (m + 1) by rfl, Nat.add_mod_mod]; simp [h0]
    · rw [Fin.val_add, show (1 : Fin (m + 1)).1 = 1 % (m + 1) by rfl, Nat.add_mod_mod,
        show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.isLt]
  rw [(Equiv.symm_apply_eq _).mpr hi.symm]; rfl

/-- Cyclic PBC invariance of `exactPhaseProd`: shifting the leading particle `Q 0` by `+L` while
cyclically rotating `Q` by `finRotate N` leaves `exactPhaseProd` identically unchanged. -/
theorem exactPhaseProd_finRotate {N : ℕ} (hN : 0 < N) (L : ℝ) (N_L : ℕ) (h : ℝ → ℂ)
    (Q : Equiv.Perm (Fin N)) (z : Fin N → ℝ) :
    exactPhaseProd L N_L h (Q * finRotate N)
        (Function.update z (Q ⟨0, hN⟩) (z (Q ⟨0, hN⟩) + L)) =
      exactPhaseProd L N_L h Q z := by
  rw [exactPhaseProd_def, exactPhaseProd_def]
  refine Finset.prod_congr rfl fun r hr ↦ Finset.prod_congr rfl fun l hl ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hl
  have hrl : r ≠ l := fun e ↦ by omega
  let p₀ : Fin N := Q ⟨0, hN⟩
  have hp0 : ∀ a : Fin N, (Q.symm a).1 = 0 ↔ a = p₀ := fun a ↦
    ⟨fun e ↦ (Equiv.symm_apply_eq Q).mp (Fin.ext (by simpa [p₀] using e)),
     fun e ↦ by subst e; simp [p₀]⟩
  have hsymm : ∀ a : Fin N, ((Q * finRotate N).symm a).1 =
      if a = p₀ then N - 1 else (Q.symm a).1 - 1 := fun a ↦ by
    rw [perm_mul_symm_apply, finRotate_symm_val hN]
    by_cases ha : a = p₀
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd ((hp0 a).mpr ha) hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd ha hn]
    · rw [ite_eq_right_iff.mpr fun hp ↦ absurd ((hp0 a).mp hp) ha,
        ite_eq_right_iff.mpr fun hp ↦ absurd hp ha]
  have : (Q.symm r).1 ≠ (Q.symm l).1 := fun e ↦ hrl (Q.symm.injective (Fin.ext e))
  have hrlt := (Q.symm r).isLt; have hllt := (Q.symm l).isLt
  by_cases hr0 : r = p₀
  · have hl0 : l ≠ p₀ := fun e ↦ hrl (hr0.trans e.symm)
    have h1 : ¬ (Q * finRotate N).symm r < (Q * finRotate N).symm l := by
      rw [Fin.lt_def, hsymm r, hsymm l]; simp only [hr0, hl0, ↓reduceIte]; omega
    have h2 : Q.symm r < Q.symm l := by
      rw [Fin.lt_def, (hp0 r).mpr hr0]; have := mt (hp0 l).mp hl0; omega
    rw [ite_eq_right_iff.mpr fun hn ↦ absurd hn h1, ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn]
    simp only [p₀] at hr0 hl0; rw [Function.update_of_ne hl0, hr0,
      Function.update_self]; congr 1; ring
  · by_cases hl0 : l = p₀
    · have h1 : (Q * finRotate N).symm r < (Q * finRotate N).symm l := by
        rw [Fin.lt_def, hsymm r, hsymm l]; simp only [hr0, hl0, ↓reduceIte]; omega
      have h2 : ¬ Q.symm r < Q.symm l := by rw [Fin.lt_def, (hp0 l).mpr hl0]; omega
      rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn, ite_eq_right_iff.mpr fun hn ↦ absurd hn h2]
      simp only [p₀] at hr0 hl0; rw [hl0, Function.update_self,
        Function.update_of_ne hr0]; congr 1; ring
    · have hqr := mt (hp0 r).mp hr0; have hql := mt (hp0 l).mp hl0
      have hiff : (Q * finRotate N).symm r < (Q * finRotate N).symm l ↔ Q.symm r < Q.symm l := by
        rw [Fin.lt_def, Fin.lt_def, hsymm r, hsymm l]; simp only [hr0, hl0, ↓reduceIte]; omega
      simp only [p₀] at hr0 hl0
      rw [Function.update_of_ne hl0, Function.update_of_ne hr0]; exact ite_iff_ite hiff

/-- Differentiability of `z ↦ exactPhaseProd L N_L h Q z` on `Fin N → ℝ` from pointwise
differentiability of `h` at each evaluated coordinate difference. -/
theorem differentiableAt_exactPhaseProd {N : ℕ} (L : ℝ) (N_L : ℕ) {h : ℝ → ℂ}
    (Q : Equiv.Perm (Fin N)) {z : Fin N → ℝ}
    (hd : ∀ r l : Fin N, N_L ≤ r.1 → l.1 < N_L →
      DifferentiableAt ℝ h (if Q.symm r < Q.symm l then z l - z r else z l - z r + L)) :
    DifferentiableAt ℝ (exactPhaseProd L N_L h Q) z := by
  have hp : ∀ k : Fin N, DifferentiableAt ℝ (fun w : Fin N → ℝ ↦ w k) z :=
    fun k ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) k).differentiableAt
  have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin N ↦ N_L ≤ r.1),
      ∀ l ∈ Finset.univ.filter (fun l : Fin N ↦ l.1 < N_L),
        DifferentiableAt ℝ (fun w : Fin N → ℝ ↦
          if Q.symm r < Q.symm l then h (w l - w r) else h (w l - w r + L)) z := by
    intro r hr l hl; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hl
    have hdrl := hd r l hr hl
    by_cases hc : Q.symm r < Q.symm l <;> simp only [hc, ↓reduceIte] at hdrl ⊢
    · exact hdrl.comp z ((hp l).sub (hp r))
    · exact hdrl.comp z (((hp l).sub (hp r)).add_const L)
  exact (HasFDerivAt.finsetProd fun r hr ↦
    (HasFDerivAt.finsetProd fun l hl ↦ (hterm r hr l hl).hasFDerivAt)).differentiableAt

/-- Literal L422 counterexample (`eq:separation`): for `N = 2, N_L = 1, L = 1, α = 0, g = -2`
(`gnPhaseFactor g 0 = I ≠ 1`), an order-independent scalar factor `h (z 0 - z 1)` multiplying any
amplitude `A` that satisfies the phase-stripped `NParticleRel` and `A 1 ![0, 0] ≠ 0` cannot
satisfy `NParticleRel g 0 1` when `h 0 ≠ 0`. -/
theorem separation_literal_L422_counterexample
    (h : ℝ → ℂ) (hh0 : h 0 ≠ 0) (A : Equiv.Perm (Fin 2) → (Fin 2 → ℝ) → QubitSpace 2)
    (hA0 : A 1 ![0, 0] ≠ 0)
    (hA_rel : let g : ℝ → ℂ := fun _ ↦ -2
      let spinInv : ℝ → ℝ → Fin 2 → Fin 2 → Module.End ℂ (QubitSpace 2) := fun zL zR i j ↦
        (1 - Complex.I * gnCouplingParam g (zL - zR))⁻¹ •
          ((-Complex.I * gnCouplingParam g (zL - zR)) •
            (1 : Module.End ℂ (QubitSpace 2)) + siteSwapOp i j)
      A (Equiv.swap 0 1) ![0, 0] = spinInv 0 0 0 1 (A 1 ![0, 0])) :
    let g : ℝ → ℂ := fun _ ↦ -2
    let fLit : Equiv.Perm (Fin 2) → (Fin 2 → ℝ) → QubitSpace 2 := fun Q z ↦ h (z 0 - z 1) • A Q z
    ¬ NParticleRel g 0 1 fLit := by
  intro g fLit hrel; rw [nParticleRel_def] at hrel
  have h1 : 2 + Complex.I * (-2 : ℂ) ≠ 0 := complex_re_ne_zero (by simp)
  have h2 : 2 - 3 * Complex.I * (-2 : ℂ) ≠ 0 := complex_re_ne_zero (by simp)
  have hg_phase : gnPhaseFactor g 0 = Complex.I := by
    rw [gnPhaseFactor_eq_cayley h1 h2, show 2 - Complex.I * (-2 : ℂ) =
      Complex.I * (2 + Complex.I * (-2 : ℂ)) by ring_nf; rw [Complex.I_sq]; ring]
    exact mul_div_cancel_right₀ _ h1
  let spinInv0 : Module.End ℂ (QubitSpace 2) :=
    (1 - Complex.I * gnCouplingParam g 0)⁻¹ •
      ((-Complex.I * gnCouplingParam g 0) • (1 : Module.End ℂ (QubitSpace 2)) + siteSwapOp 0 1)
  have ha : A (Equiv.swap 0 1) ![0, 0] = spinInv0 (A 1 ![0, 0]) := by
    simpa [spinInv0, sub_self] using hA_rel
  have hspin_ne : spinInv0 (A 1 ![0, 0]) ≠ 0 := fun hAz ↦ by
    have hden := complex_re_ne_zero (by simp [gnCouplingParam_def]; norm_num :
      (1 - Complex.I * gnCouplingParam g 0).re ≠ 0)
    have hden' := complex_re_ne_zero (by simp [gnCouplingParam_def]; norm_num :
      (Complex.I * gnCouplingParam g 0 + 1).re ≠ 0)
    have hinv := DFunLike.congr_fun (gnSMatrix_mul_gnSMatrixInv (N := 2) (g := g) (zR := 0)
      (zL := 0) 0 1 (by simp [hg_phase]) (by simpa using hden') (by simpa using hden)).1
      (A 1 ![0, 0])
    rw [Module.End.mul_eq_comp, LinearMap.comp_apply, one_apply_eq_self, gnSMatrixInv_def,
      sub_self, siteSwapOp_comm_indices 1 0, LinearMap.smul_apply,
      show ((1 - Complex.I * gnCouplingParam g 0)⁻¹ •
        ((-Complex.I * gnCouplingParam g 0) • (1 : Module.End ℂ (QubitSpace 2)) +
          siteSwapOp 0 1)) = spinInv0 from rfl, hAz, smul_zero, map_zero] at hinv
    exact hA0 hinv.symm
  have hs0 : (0 : Fin 2).1 + 1 < 2 := by norm_num
  have hstep := hrel (1 : Equiv.Perm (Fin 2)) 0 hs0 ![0, 0]
  have hswap : (1 : Equiv.Perm (Fin 2)) * Equiv.swap 0 ⟨(0 : Fin 2).1 + 1, hs0⟩ =
      Equiv.swap 0 1 := by rw [one_mul]; rfl
  have hLHS : fLit ((1 : Equiv.Perm (Fin 2)) * Equiv.swap 0 ⟨(0 : Fin 2).1 + 1, hs0⟩) ![0, 0] =
      h 0 • spinInv0 (A 1 ![0, 0]) := by
    simp only [fLit, hswap, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, ha]
  have hnS : nSMatrix g 0 1 (![0, 0] : Fin 2 → ℝ) 0 1 = (gnPhaseFactor g 0)⁻¹ • spinInv0 := by
    rw [nSMatrix_of_left_right g 0 1 _ (by norm_num) (by norm_num),
      gnSMatrixInv_def]; simp [spinInv0]
  have hRHS : nSMatrix g 0 1 (![0, 0] : Fin 2 → ℝ)
      ((1 : Equiv.Perm (Fin 2)) 0) ((1 : Equiv.Perm (Fin 2)) ⟨(0 : Fin 2).1 + 1, hs0⟩)
      (fLit (1 : Equiv.Perm (Fin 2)) ![0, 0]) = (-Complex.I * h 0) • spinInv0 (A 1 ![0, 0]) := by
    simp only [Equiv.Perm.coe_one, id_eq]
    rw [show (⟨(0 : Fin 2).1 + 1, hs0⟩ : Fin 2) = 1 by rfl, hnS, LinearMap.smul_apply]
    simp only [fLit, Matrix.cons_val_zero, Matrix.cons_val_one, sub_self, map_smul,
      hg_phase, Complex.inv_I, smul_smul]
  rw [hLHS, hRHS] at hstep
  have h1I : (1 : ℂ) ≠ -Complex.I := fun e ↦ by have := congrArg Complex.re e; simp at this
  exact h1I (mul_right_cancel₀ hh0 (by simpa using smul_left_injective ℂ hspin_ne hstep))

end OrderAwareSeparation

attribute [nolint defsWithUnderscore]
  AnalyticDiffEq approxCoupling approxPhaseSolution literalApproxPhaseSolution exactPhaseProd

end Papers.arxiv_2510_14764
