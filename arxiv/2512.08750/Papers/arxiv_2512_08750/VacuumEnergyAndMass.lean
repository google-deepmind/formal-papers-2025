module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. J. D. Farias Junior, A. Smirnov, Herondy
   F. Santana Mota, E. R. Bezerra de Mello, "Vacuum Energy and Topological Mass in Interacting
   Elko and Scalar Field Theories", arXiv:2512.08750 (v3), https://arxiv.org/abs/2512.08750.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2512_08750.DirichletZeta
public import Papers.arxiv_2512_08750.Renormalization

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Casimir Vacuum Energy, Two-Loop Corrections, Topological Masses, and Canonical Quantization

Formalization of Section 4 and Appendix B of `arXiv:2512.08750v3` under standard Lean axioms:
1. One-loop Casimir vacuum energy densities `(ce01)`, dimensionless energy `(de0.1)`, signs,
   `8 : 1` ratio, monotonicity, asymptotic limits, and `erratum_de01_dimlessElkoCoeff_ne`.
2. Two-loop effective potentials `(v2h)`, `(v2i)` via `renormDirichletZeta` at `s = 1`.
3. Massless scalar (`m_R → 0⁺`) limits via `ζ(4) = π⁴ / 90` and `ζ(2) = π² / 6`.
4. Elko (`me0.1`, `dtm0.1`) and scalar (`dtm0.2`) topological squared masses from
   `renormFinitePlatePotential`, positivity threshold `λ_φ ≥ 16 g` (`m_R ≤ m_E`), small-mass
   limit `(λ_φ - 16 g) / 96`, and errata counterexamples.
5. Appendix B two-mode Jordan–Wigner CAR algebra, four-component Elko spinors, and vacuum energy.
-/

public section

noncomputable section

namespace Papers.arxiv_2512_08750

open Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Common arithmetic and Bessel series helpers -/

private lemma rpow_neg_two_mul_succ (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * ((n + 1 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) := by
  nth_rw 2 [← Real.rpow_one ((n + 1 : ℕ) : ℝ)]; rw [← Real.rpow_add (by positivity)]; norm_num

private lemma rpow_neg_four_mul_succ_sq (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) ^ (-4 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ) =
      ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
  rw [← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2, ← Real.rpow_add (by positivity)]; norm_num

private lemma summable_besselK_scaled (α ν : ℝ) {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ α *
      Real.besselK ν (2 * ((n + 1 : ℕ) : ℝ) * m * L)) :=
  (Real.summable_rpow_mul_besselK α ν (by positivity : 0 < 2 * m * L)).congr fun _ ↦ by ring_nf

private lemma tsum_besselK_scaled_pos (α ν : ℝ) {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    0 < ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ α * Real.besselK ν (2 * ((n + 1 : ℕ) : ℝ) * m * L) :=
  (mul_pos (by positivity) (Real.besselK_pos ν (by positivity))).trans_le
    ((summable_besselK_scaled α ν hm hL).le_tsum 0 fun _ _ ↦
      mul_nonneg (by positivity) (Real.besselK_pos ν (by positivity)).le)

private lemma tendsto_besselK_tsum_inv_L (α ν c : ℝ) {m : ℝ} (hm : 0 < m) :
    Tendsto (fun L : ℝ ↦ c / (Real.pi ^ 2 * L) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ α *
      Real.besselK ν (2 * ((n + 1 : ℕ) : ℝ) * m * L)) atTop (𝓝 0) := by
  have hp : Tendsto (fun L : ℝ ↦ c / (Real.pi ^ 2 * L)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by positivity))
  have hs : Tendsto (fun L : ℝ ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ α *
      Real.besselK ν (2 * ((n + 1 : ℕ) : ℝ) * m * L)) atTop (𝓝 0) :=
    ((Real.tendsto_tsum_rpow_mul_besselK_atTop α ν).comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * m))).congr fun L ↦
        tsum_congr fun n ↦ by dsimp; ring_nf
  simpa using hp.mul hs

private lemma tendsto_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ ↦ c * x) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr
    ⟨?_, eventually_mem_nhdsWithin.mono fun _ hx ↦ mul_pos hc hx⟩
  simpa using ((continuous_const_mul c).continuousAt (x := 0)).tendsto.mono_left
    nhdsWithin_le_nhds

/-! ### 1. Casimir vacuum energy per unit area and dimensionless energy -/

/-- One-loop Elko contribution to the Casimir vacuum energy per unit area `E_E / A`. -/
def elkoVacuumEnergyPerArea (m_E L : ℝ) : ℝ := m_E ^ 2 / (Real.pi ^ 2 * L) *
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L)
/-- Unapplied unfolding of `elkoVacuumEnergyPerArea`. -/
theorem elkoVacuumEnergyPerArea_def (m_E : ℝ) : elkoVacuumEnergyPerArea m_E = fun L ↦
    m_E ^ 2 / (Real.pi ^ 2 * L) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
      Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L) := by ext; rfl
/-- Pointwise evaluation of `elkoVacuumEnergyPerArea`. -/
@[simp] theorem elkoVacuumEnergyPerArea_apply (m_E L : ℝ) : elkoVacuumEnergyPerArea m_E L =
    m_E ^ 2 / (Real.pi ^ 2 * L) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
      Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L) := by rfl

/-- One-loop real scalar contribution to the Casimir vacuum energy per unit area `E_R / A`. -/
def scalarVacuumEnergyPerArea (m_R L : ℝ) : ℝ := -(m_R ^ 2 / (8 * Real.pi ^ 2 * L) *
  ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L))
/-- Unapplied unfolding of `scalarVacuumEnergyPerArea`. -/
theorem scalarVacuumEnergyPerArea_def (m_R : ℝ) : scalarVacuumEnergyPerArea m_R = fun L ↦
    -(m_R ^ 2 / (8 * Real.pi ^ 2 * L) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
      Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) := by ext; rfl
/-- Pointwise evaluation of `scalarVacuumEnergyPerArea`. -/
@[simp] theorem scalarVacuumEnergyPerArea_apply (m_R L : ℝ) : scalarVacuumEnergyPerArea m_R L =
    -(m_R ^ 2 / (8 * Real.pi ^ 2 * L) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
      Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) := by rfl

/-- Total one-loop Casimir vacuum energy per unit area `E / A` of Eq. `(ce01)`. -/
def casimirEnergyPerArea (m_E m_R L : ℝ) : ℝ :=
  elkoVacuumEnergyPerArea m_E L + scalarVacuumEnergyPerArea m_R L
/-- Unapplied unfolding of `casimirEnergyPerArea`. -/
theorem casimirEnergyPerArea_def (m_E m_R : ℝ) : casimirEnergyPerArea m_E m_R = fun L ↦
    elkoVacuumEnergyPerArea m_E L + scalarVacuumEnergyPerArea m_R L := by ext; rfl
/-- Pointwise evaluation of `casimirEnergyPerArea`. -/
theorem casimirEnergyPerArea_apply (m_E m_R L : ℝ) : casimirEnergyPerArea m_E m_R L =
    elkoVacuumEnergyPerArea m_E L + scalarVacuumEnergyPerArea m_R L := by rfl

private lemma exteriorAugmentation_affine_local (a b : ℝ) :
    Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
      (algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) a + b • grassmannBilin) = a := by
  have hb : Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ) grassmannBilin = 0 := by
    rw [grassmannBilin_eq_mul, grassmannBarPsi_def, Superalgebra.grassmannTheta0_def,
      map_mul, Superalgebra.exteriorAugmentation_ι, zero_mul]
  rw [map_add, AlgHom.commutes, map_smul, hb, smul_zero, add_zero]; rfl

private lemma grassmannBesselK2_tsum_body_bilin {MPhi : ℝ} (g : ℝ) {L : ℝ}
    (hM : 0 < MPhi) (hL : 0 < L) :
    (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) • grassmannBesselK2 MPhi g L (j + 1)) =
      algebraMap ℝ (ExteriorAlgebra ℝ (ℝ × ℝ)) (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
          Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * MPhi * L)) +
        (-(g * L / MPhi) * ((∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
            Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * MPhi * L)) +
          ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
            Real.besselK 3 (2 * ((j + 1 : ℕ) : ℝ) * MPhi * L))) • grassmannBilin := by
  have hs2 := summable_besselK_scaled (-2) 2 hM hL
  have hs1 := summable_besselK_scaled (-1) 1 hM hL
  have hs3 := summable_besselK_scaled (-1) 3 hM hL
  let f₁₃ : ℕ → ℝ := fun j ↦ -(g * L / MPhi) *
    (((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * MPhi * L) +
      ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 3 (2 * ((j + 1 : ℕ) : ℝ) * MPhi * L))
  have hterm (j : ℕ) : ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) • grassmannBesselK2 MPhi g L (j + 1) =
      (((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * MPhi * L)) •
        (1 : ExteriorAlgebra ℝ (ℝ × ℝ)) + f₁₃ j • grassmannBilin := by
    rw [grassmannBesselK2_eq g (Nat.succ_pos j) hM hL, smul_add, Algebra.algebraMap_eq_smul_one,
      smul_smul, smul_smul, Real.deriv_besselK_eq_neg_add_div 2 (by positivity),
      show (2 - 1 : ℝ) = 1 by norm_num, show (2 + 1 : ℝ) = 3 by norm_num, Nat.succ_eq_add_one]
    congr 2; dsimp only [f₁₃]; have hr := rpow_neg_two_mul_succ j; push_cast at hr ⊢
    linear_combination -(g * L / MPhi) * (Real.besselK 1 (2 * ((j : ℝ) + 1) * MPhi * L) +
      Real.besselK 3 (2 * ((j : ℝ) + 1) * MPhi * L)) * hr
  have hf13 : Summable f₁₃ := (hs1.add hs3).mul_left _
  simp_rw [hterm]; rw [Summable.tsum_add (hs2.smul_const 1) (hf13.smul_const grassmannBilin),
    hs2.tsum_smul_const 1, hf13.tsum_smul_const grassmannBilin, ← Algebra.algebraMap_eq_smul_one]
  congr 2; simp only [f₁₃]; rw [tsum_mul_left, Summable.tsum_add hs1 hs3]

private lemma exteriorAugmentation_renormFinitePlatePotential {m_E m_R lam g L Φ : ℝ}
    (hL : 0 < L) (hMR : 0 < m_R ^ 2 + (lam / 2) * Φ ^ 2) :
    Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ) (renormFinitePlatePotential m_E m_R lam g L Φ) =
      Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ) (renormMinkowskiPotential m_E m_R lam g Φ) +
        effMassElkoSq m_E g Φ / (Real.pi ^ 2 * L ^ 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
          Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * Real.sqrt (effMassElkoSq m_E g Φ) * L) -
        (m_R ^ 2 + (lam / 2) * Φ ^ 2) / (8 * Real.pi ^ 2 * L ^ 2) * ∑' j : ℕ,
          ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * Real.besselK 2
            (2 * ((j + 1 : ℕ) : ℝ) * Real.sqrt (m_R ^ 2 + (lam / 2) * Φ ^ 2) * L) := by
  rw [renormFinitePlatePotential_apply, map_sub, map_add, AlgHom.commutes,
    show ∀ x : ℝ, algebraMap ℝ ℝ x = x from fun _ ↦ rfl, effMassScalarSqGrassmann_apply,
    grassmannBesselK2_tsum_body_bilin g (Real.sqrt_pos.mpr hMR) hL, grassmannAffine_mul, smul_add,
    Algebra.smul_def, ← map_mul, smul_smul, exteriorAugmentation_affine_local]; ring

/-- Identification `E / A = L * V_eff^ren(0, 0, 0)` of Eq. `(ce01)`. -/
theorem casimirEnergyPerArea_eq_L_mul_renormPotential
    {m_E m_R L : ℝ} (hmE : 0 < m_E) (hmR : 0 < m_R) (hL : 0 < L) (lam g : ℝ) :
    L * Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
        (renormFinitePlatePotential m_E m_R lam g L 0) = casimirEnergyPerArea m_E m_R L := by
  rw [exteriorAugmentation_renormFinitePlatePotential hL (by simpa using sq_pos_of_pos hmR),
    (renormMinkowskiPotential_satisfies_all_conditions hmE hmR lam g).1, zero_add,
    show effMassElkoSq m_E g 0 = m_E ^ 2 by simp [effMassElkoSq_apply],
    show m_R ^ 2 + (lam / 2) * (0 : ℝ) ^ 2 = m_R ^ 2 by ring,
    Real.sqrt_sq hmE.le, Real.sqrt_sq hmR.le, casimirEnergyPerArea_apply,
    elkoVacuumEnergyPerArea_apply, scalarVacuumEnergyPerArea_apply]
  field_simp [hL.ne']; ring

/-- Positivity of the Elko Casimir energy per unit area for `0 < m_E, 0 < L`. -/
theorem elkoVacuumEnergyPerArea_pos {m_E L : ℝ} (hmE : 0 < m_E) (hL : 0 < L) :
    0 < elkoVacuumEnergyPerArea m_E L := by
  rw [elkoVacuumEnergyPerArea_apply]
  exact mul_pos (by positivity) (tsum_besselK_scaled_pos (-2) 2 hmE hL)

/-- Negativity of the real scalar Casimir energy per unit area for `0 < m_R, 0 < L`. -/
theorem scalarVacuumEnergyPerArea_neg {m_R L : ℝ} (hmR : 0 < m_R) (hL : 0 < L) :
    scalarVacuumEnergyPerArea m_R L < 0 := by
  rw [scalarVacuumEnergyPerArea_apply, neg_lt_zero]
  exact mul_pos (by positivity) (tsum_besselK_scaled_pos (-2) 2 hmR hL)

/-- Exact `-8 : 1` ratio between equal-mass Elko and real scalar Casimir energy densities. -/
theorem elkoVacuumEnergyPerArea_eq_neg_eight_mul_scalar (m L : ℝ) :
    elkoVacuumEnergyPerArea m L = -8 * scalarVacuumEnergyPerArea m L := by
  rw [elkoVacuumEnergyPerArea_apply, scalarVacuumEnergyPerArea_apply]; ring

/-- Dimensionless Elko Casimir coefficient `ε_E = L² m_E² ∑_{n=1}^∞ n^{-2} K_2(2 n m_E L)`
corresponding to Eq. `(de0.1)` and Fig. 2. -/
def dimlessElkoCoeff (m_E L : ℝ) : ℝ := L ^ 2 * m_E ^ 2 *
  ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L)
/-- Unapplied unfolding of `dimlessElkoCoeff`. -/
theorem dimlessElkoCoeff_def (m_E : ℝ) : dimlessElkoCoeff m_E = fun L ↦ L ^ 2 * m_E ^ 2 *
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
      Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L) := by ext; rfl
/-- Pointwise evaluation of `dimlessElkoCoeff`. -/
@[simp] theorem dimlessElkoCoeff_apply (m_E L : ℝ) : dimlessElkoCoeff m_E L = L ^ 2 * m_E ^ 2 *
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
      Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L) := by rfl

/-- Positivity of `dimlessElkoCoeff` for `0 < m_E, 0 < L`. -/
theorem dimlessElkoCoeff_pos {m_E L : ℝ} (hmE : 0 < m_E) (hL : 0 < L) :
    0 < dimlessElkoCoeff m_E L := by
  rw [dimlessElkoCoeff_apply]; exact mul_pos (by positivity) (tsum_besselK_scaled_pos (-2) 2 hmE hL)

/-- Dimensionless Casimir vacuum energy `ℰ = (E / A) L³ π² / ε_E` of Eq. `(de0.1)`. -/
def dimlessVacuumEnergy (m_E m_R L : ℝ) : ℝ :=
  casimirEnergyPerArea m_E m_R L * L ^ 3 * Real.pi ^ 2 / dimlessElkoCoeff m_E L
/-- Unapplied unfolding of `dimlessVacuumEnergy`. -/
theorem dimlessVacuumEnergy_def (m_E m_R : ℝ) : dimlessVacuumEnergy m_E m_R = fun L ↦
    casimirEnergyPerArea m_E m_R L * L ^ 3 * Real.pi ^ 2 / dimlessElkoCoeff m_E L := by ext; rfl
/-- Pointwise evaluation of `dimlessVacuumEnergy`. -/
theorem dimlessVacuumEnergy_apply (m_E m_R L : ℝ) : dimlessVacuumEnergy m_E m_R L =
    casimirEnergyPerArea m_E m_R L * L ^ 3 * Real.pi ^ 2 / dimlessElkoCoeff m_E L := by rfl

/-- Closed form of Eq. `(de0.1)` for `0 < m_E, 0 < L`. -/
theorem dimlessVacuumEnergy_eq {m_E L : ℝ} (hmE : 0 < m_E) (hL : 0 < L) (m_R : ℝ) :
    dimlessVacuumEnergy m_E m_R L = 1 - L ^ 2 * m_R ^ 2 / (8 * dimlessElkoCoeff m_E L) *
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
        Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) := by
  set SE := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
    Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L)
  set SR := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
    Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)
  have hSE : 0 < SE := tsum_besselK_scaled_pos (-2) 2 hmE hL
  rw [dimlessVacuumEnergy_apply, casimirEnergyPerArea_apply, elkoVacuumEnergyPerArea_apply,
    scalarVacuumEnergyPerArea_apply, dimlessElkoCoeff_apply]
  change (m_E ^ 2 / (Real.pi ^ 2 * L) * SE + -(m_R ^ 2 / (8 * Real.pi ^ 2 * L) * SR)) *
      L ^ 3 * Real.pi ^ 2 / (L ^ 2 * m_E ^ 2 * SE) =
    1 - L ^ 2 * m_R ^ 2 / (8 * (L ^ 2 * m_E ^ 2 * SE)) * SR
  field_simp [hSE.ne', hmE.ne', hL.ne', Real.pi_ne_zero]; ring

/-- Counterexample for the printed prefactor `1 / (L² m_E²)` in `ε_E` after Eq. `(de0.1)`:
whenever `0 < m_E, 0 < L` and `m_E * L ≠ 1`, replacing `L² m_E²` by `1 / (L² m_E²)` fails
`(E L³ π²) / (A ε_E^printed) = 1 - (L² m_R² / (8 ε_E^printed)) ∑ j^{-2} K_2(...)`. -/
theorem erratum_de01_dimlessElkoCoeff_ne {m_E m_R L : ℝ}
    (hmE : 0 < m_E) (hL : 0 < L) (hne : m_E * L ≠ 1) :
    let SE := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
      Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L)
    let SR := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
      Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)
    let epsPrinted := 1 / (L ^ 2 * m_E ^ 2) * SE
    casimirEnergyPerArea m_E m_R L * L ^ 3 * Real.pi ^ 2 / epsPrinted ≠
      1 - L ^ 2 * m_R ^ 2 / (8 * epsPrinted) * SR := by
  intro SE SR epsPrinted h
  have hSE_pos : 0 < SE := tsum_besselK_scaled_pos (-2) 2 hmE hL
  have hlhs : casimirEnergyPerArea m_E m_R L * L ^ 3 * Real.pi ^ 2 / epsPrinted =
      L ^ 4 * m_E ^ 4 - L ^ 2 * m_R ^ 2 / (8 * epsPrinted) * SR := by
    rw [casimirEnergyPerArea_apply, elkoVacuumEnergyPerArea_apply, scalarVacuumEnergyPerArea_apply]
    change (m_E ^ 2 / (Real.pi ^ 2 * L) * SE + -(m_R ^ 2 / (8 * Real.pi ^ 2 * L) * SR)) *
      L ^ 3 * Real.pi ^ 2 / epsPrinted = _
    dsimp only [epsPrinted]; field_simp [hSE_pos.ne', hmE.ne', hL.ne', Real.pi_ne_zero]; ring
  rw [hlhs] at h; have hpow4 : (m_E * L) ^ 4 = 1 := by linear_combination h
  have hpos : 0 < m_E * L := mul_pos hmE hL
  have hsq : (m_E * L) ^ 2 = 1 := by nlinarith [sq_nonneg ((m_E * L) ^ 2)]
  exact hne (by nlinarith)

private lemma hasSum_succ_inv_pow {k : ℕ} {L : ℝ} (hk : k ≠ 0)
    (h : HasSum (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ k) L) :
    HasSum (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (-(k : ℝ))) L := by
  have h0 := (hasSum_nat_add_iff' 1 (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ k)).mpr h
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow hk, div_zero, sub_zero] at h0
  exact h0.congr_fun fun j ↦ by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_eq_one_div]

private lemma hasSum_succ_inv_pow_four :
    HasSum (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (-4 : ℝ)) (Real.pi ^ 4 / 90) := by
  simpa using hasSum_succ_inv_pow (by decide) hasSum_zeta_four

private lemma hasSum_succ_inv_pow_two :
    HasSum (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) (Real.pi ^ 2 / 6) := by
  simpa using hasSum_succ_inv_pow (by decide) hasSum_zeta_two

/-- Large-scalar-mass limit `ℰ(m_R L) → 1` as `m_R → +∞` for fixed `0 < m_E, 0 < L`. -/
theorem tendsto_dimlessVacuumEnergy_large_scalar
    {m_E L : ℝ} (hmE : 0 < m_E) (hL : 0 < L) :
    Tendsto (fun m_R ↦ dimlessVacuumEnergy m_E m_R L) atTop (𝓝 1) := by
  have heq : (fun m_R ↦ dimlessVacuumEnergy m_E m_R L) = fun m_R ↦
      1 - L ^ 2 / (8 * dimlessElkoCoeff m_E L) * (m_R ^ 2 * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ)
        * Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) := by
    ext m_R; rw [dimlessVacuumEnergy_eq hmE hL m_R]; ring
  rw [heq]; have hzeta2 := hasSum_succ_inv_pow_two.summable
  set C : ℝ := (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) * Real.sqrt Real.pi * Real.exp 1
  have hdom : Tendsto (fun m_R : ℝ ↦ C * (m_R ^ 2 * Real.exp (-2 * L * m_R))) atTop (𝓝 0) := by
    have hc := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * L))).const_mul (C / (2 * L) ^ 2)
    rw [mul_zero] at hc
    exact hc.congr' (Eventually.of_forall fun m_R ↦ by dsimp; field_simp [hL.ne'])
  have hlim : Tendsto (fun m_R : ℝ ↦ m_R ^ 2 * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
      Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m_R hmR
      exact mul_nonneg (sq_nonneg _) (tsum_nonneg fun j ↦
        mul_nonneg (by positivity) (Real.besselK_pos 2 (by positivity)).le)
    · filter_upwards [eventually_ge_atTop (1 / L)] with m_R hmR
      have hmR_pos : 0 < m_R := lt_of_lt_of_le (by positivity) hmR
      have hmRL : 1 ≤ m_R * L := by simpa [hL.ne'] using mul_le_mul_of_nonneg_right hmR hL.le
      have hterm (j : ℕ) : ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
            Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) ≤
          (Real.sqrt Real.pi * Real.exp 1 * Real.exp (-2 * L * m_R)) *
            ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
        have hx : 1 ≤ ((j + 1 : ℕ) : ℝ) * (m_R * L) :=
          one_le_mul_of_one_le_of_one_le (by exact_mod_cast Nat.succ_pos j) hmRL
        have hsqrt : Real.sqrt (2 * Real.pi / (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) ≤
            Real.sqrt Real.pi := Real.sqrt_le_sqrt <| by
          rw [show 2 * Real.pi / (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) =
            Real.pi / (((j + 1 : ℕ) : ℝ) * (m_R * L)) by ring]
          exact div_le_self Real.pi_pos.le hx
        have hexp : Real.exp (-(2 * ((j + 1 : ℕ) : ℝ) * m_R * L) +
            (2 : ℝ) ^ 2 / (2 * (2 * ((j + 1 : ℕ) : ℝ) * m_R * L))) ≤
            Real.exp 1 * Real.exp (-2 * L * m_R) := by
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
          have h1 : (2 : ℝ) ^ 2 / (2 * (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) ≤ 1 := by
            rw [show (2 : ℝ) ^ 2 / (2 * (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) =
              1 / (((j + 1 : ℕ) : ℝ) * (m_R * L)) by ring]; exact div_le_self zero_le_one hx
          have h2 : (1 : ℝ) ≤ (j + 1 : ℕ) := by exact_mod_cast Nat.succ_pos j
          nlinarith [mul_pos hmR_pos hL]
        have hK := (Real.besselK_le_sqrt_two_mul_pi_div_mul_exp 2
          (x := 2 * ((j + 1 : ℕ) : ℝ) * m_R * L) (by positivity)).trans
          (mul_le_mul hsqrt hexp (Real.exp_pos _).le (Real.sqrt_nonneg _))
        calc ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)
            ≤ ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
                (Real.sqrt Real.pi * (Real.exp 1 * Real.exp (-2 * L * m_R))) :=
              mul_le_mul_of_nonneg_left hK (by positivity)
          _ = _ := by ring
      have hts := (summable_besselK_scaled (-2) 2 hmR_pos hL).tsum_le_tsum hterm (hzeta2.mul_left _)
      rw [tsum_mul_left] at hts
      calc m_R ^ 2 * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
            Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)
          ≤ m_R ^ 2 * ((Real.sqrt Real.pi * Real.exp 1 * Real.exp (-2 * L * m_R)) *
              ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) := mul_le_mul_of_nonneg_left hts (sq_nonneg _)
        _ = C * (m_R ^ 2 * Real.exp (-2 * L * m_R)) := by dsimp only [C]; ring
  simpa using tendsto_const_nhds.sub (hlim.const_mul (L ^ 2 / (8 * dimlessElkoCoeff m_E L)))

private lemma strictAntiOn_sq_mul_besselK_two :
    StrictAntiOn (fun t : ℝ ↦ t ^ 2 * Real.besselK 2 t) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (D := Ioi (0 : ℝ)) (convex_Ioi 0)
    ((continuousOn_pow 2).mul (Real.contDiffOn_besselK_Ioi 2).continuousOn) fun t ht ↦ ?_
  rw [interior_Ioi] at ht; rw [(Real.hasDerivAt_sq_mul_besselK_two ht).deriv]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos ht)) (Real.besselK_pos 1 ht)

private lemma strictAnti_dimlessElkoCoeff_mass {L : ℝ} (hL : 0 < L)
    {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (h12 : m₁ < m₂) :
    dimlessElkoCoeff m₂ L < dimlessElkoCoeff m₁ L := by
  have hm₂ : 0 < m₂ := hm₁.trans h12
  let f : ℝ → ℕ → ℝ := fun m n ↦ (1 / 4 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ (-4 : ℝ) *
    ((2 * ((n + 1 : ℕ) : ℝ) * m * L) ^ 2 * Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * m * L))
  have hf_eq (m : ℝ) : dimlessElkoCoeff m L = ∑' n : ℕ, f m n := by
    rw [dimlessElkoCoeff_apply, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by dsimp only [f]; rw [← rpow_neg_four_mul_succ_sq n]; ring
  have hf_sum {m : ℝ} (hm : 0 < m) : Summable (f m) := by
    have heq : f m = fun n ↦ L ^ 2 * m ^ 2 *
        (((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * m * L)) := by
      ext n; dsimp only [f]; rw [← rpow_neg_four_mul_succ_sq n]; ring
    rw [heq]; exact (summable_besselK_scaled (-2) 2 hm hL).mul_left _
  have hlt (n : ℕ) : f m₂ n < f m₁ n := mul_lt_mul_of_pos_left
    (strictAntiOn_sq_mul_besselK_two (mem_Ioi.mpr (by positivity))
      (mem_Ioi.mpr (by positivity)) (by gcongr)) (by positivity)
  rw [hf_eq m₂, hf_eq m₁]
  exact Summable.tsum_lt_tsum_of_nonneg (fun n ↦ mul_nonneg (by positivity)
    (mul_nonneg (sq_nonneg _) (Real.besselK_pos 2 (by positivity)).le))
    (fun n ↦ (hlt n).le) (hlt 0) (hf_sum hm₁)

/-- Strict decrease of `elkoVacuumEnergyPerArea m_E L` in `m_E > 0` for fixed `0 < L`. -/
theorem strictAnti_elkoVacuumEnergyPerArea_mass {L : ℝ} (hL : 0 < L)
    {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (h12 : m₁ < m₂) :
    elkoVacuumEnergyPerArea m₂ L < elkoVacuumEnergyPerArea m₁ L := by
  have heq (m : ℝ) :
      elkoVacuumEnergyPerArea m L = dimlessElkoCoeff m L / (Real.pi ^ 2 * L ^ 3) := by
    rw [elkoVacuumEnergyPerArea_apply, dimlessElkoCoeff_apply]; field_simp [Real.pi_ne_zero, hL.ne']
  rw [heq m₂, heq m₁]
  exact div_lt_div_of_pos_right (strictAnti_dimlessElkoCoeff_mass hL hm₁ h12) (by positivity)

/-- Strict decrease of `dimlessVacuumEnergy m_E m_R L` in `m_E > 0` for fixed `0 < m_R, 0 < L`. -/
theorem strictAnti_dimlessVacuumEnergy_elkoMass {m_R L : ℝ} (hmR : 0 < m_R) (hL : 0 < L)
    {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (h12 : m₁ < m₂) :
    dimlessVacuumEnergy m₂ m_R L < dimlessVacuumEnergy m₁ m_R L := by
  have hm₂ : 0 < m₂ := hm₁.trans h12
  rw [dimlessVacuumEnergy_eq hm₂ hL m_R, dimlessVacuumEnergy_eq hm₁ hL m_R]
  set SR := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
    Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)
  have hS : 0 < L ^ 2 * m_R ^ 2 / 8 * SR :=
    mul_pos (by positivity) (tsum_besselK_scaled_pos (-2) 2 hmR hL)
  have hmul := mul_lt_mul_of_pos_left
    (inv_strictAnti₀ (dimlessElkoCoeff_pos hm₂ hL) (strictAnti_dimlessElkoCoeff_mass hL hm₁ h12)) hS
  have heq (ε : ℝ) : 1 - L ^ 2 * m_R ^ 2 / (8 * ε) * SR =
      1 - (L ^ 2 * m_R ^ 2 / 8 * SR) * ε⁻¹ := by ring
  rw [heq (dimlessElkoCoeff m₂ L), heq (dimlessElkoCoeff m₁ L)]; linarith

/-- Large-plate (`L → ∞`) vanishing of `casimirEnergyPerArea`. -/
theorem tendsto_casimirEnergyPerArea_atTop_L {m_E m_R : ℝ} (hmE : 0 < m_E) (hmR : 0 < m_R) :
    Tendsto (casimirEnergyPerArea m_E m_R) atTop (𝓝 0) := by
  have htot := (tendsto_besselK_tsum_inv_L (-2) 2 (m_E ^ 2) hmE).add
    ((tendsto_besselK_tsum_inv_L (-2) 2 (m_R ^ 2) hmR).const_mul (-(1 / 8 : ℝ)))
  rw [mul_zero, add_zero] at htot; rw [casimirEnergyPerArea_def]
  exact htot.congr fun L ↦ by
    rw [elkoVacuumEnergyPerArea_apply, scalarVacuumEnergyPerArea_apply]; ring

/-! ### 2. Two-loop coupling corrections via `renormDirichletZeta` -/

/-- Renormalized Dirichlet spectral zeta function `ζ^ren(s)` of Eq. `(renZeta)`. -/
def renormDirichletZeta (Ω₄ L M : ℝ) (s : ℂ) : ℂ := dirichletZetaCont Ω₄ L M s +
  ((Ω₄ : ℂ) * (M : ℂ) ^ (3 - 2 * s) / (16 * (Real.pi : ℂ) ^ (3 / 2 : ℂ) * (L : ℂ))) *
    (Complex.Gamma (s - 3 / 2) * (Complex.Gamma s)⁻¹) -
  ((Ω₄ : ℂ) * (M : ℂ) ^ (4 - 2 * s) / (16 * (Real.pi : ℂ) ^ 2)) * ((s - 2) * (s - 1))⁻¹
/-- Unapplied unfolding of `renormDirichletZeta`. -/
theorem renormDirichletZeta_def (Ω₄ L M : ℝ) : renormDirichletZeta Ω₄ L M = fun s ↦
    dirichletZetaCont Ω₄ L M s +
      ((Ω₄ : ℂ) * (M : ℂ) ^ (3 - 2 * s) / (16 * (Real.pi : ℂ) ^ (3 / 2 : ℂ) * (L : ℂ))) *
        (Complex.Gamma (s - 3 / 2) * (Complex.Gamma s)⁻¹) -
      ((Ω₄ : ℂ) * (M : ℂ) ^ (4 - 2 * s) / (16 * (Real.pi : ℂ) ^ 2)) *
        ((s - 2) * (s - 1))⁻¹ := by ext; rfl
/-- Pointwise evaluation of `renormDirichletZeta`. -/
@[simp] theorem renormDirichletZeta_apply (Ω₄ L M : ℝ) (s : ℂ) : renormDirichletZeta Ω₄ L M s =
    dirichletZetaCont Ω₄ L M s +
      ((Ω₄ : ℂ) * (M : ℂ) ^ (3 - 2 * s) / (16 * (Real.pi : ℂ) ^ (3 / 2 : ℂ) * (L : ℂ))) *
        (Complex.Gamma (s - 3 / 2) * (Complex.Gamma s)⁻¹) -
      ((Ω₄ : ℂ) * (M : ℂ) ^ (4 - 2 * s) / (16 * (Real.pi : ℂ) ^ 2)) *
        ((s - 2) * (s - 1))⁻¹ := by rfl

/-- Closed Macdonald series representation of `renormDirichletZeta`. -/
theorem renormDirichletZeta_eq (Ω₄ L M : ℝ) (s : ℂ) :
    renormDirichletZeta Ω₄ L M s =
      ((Ω₄ : ℂ) * (M : ℂ) ^ (2 - s) / (4 * (Real.pi : ℂ) ^ 2 * (L : ℂ) ^ (2 - s))) *
        (Complex.Gamma s)⁻¹ * ∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ (s - 2) *
          Complex.besselKOrder (s - 2) (2 * (n + 1 : ℕ) * M * L) := by
  rw [renormDirichletZeta_apply, dirichletZetaCont_apply]; ring

/-- Printed Gamma-ratio form of Eq. `(renZeta)` away from `s ∈ {2, 1, 0, -1, ...}`. -/
theorem renormDirichletZeta_eq_Gamma (Ω₄ L M : ℝ) {s : ℂ}
    (hs2 : s ≠ 2) (hs1 : s ≠ 1) (hs : ∀ k : ℕ, s ≠ -(k : ℂ)) :
    renormDirichletZeta Ω₄ L M s = dirichletZetaCont Ω₄ L M s -
      ((Ω₄ : ℂ) * (M : ℂ) ^ (4 - 2 * s) / (16 * (Real.pi : ℂ) ^ 2)) *
        (Complex.Gamma (s - 2) * (Complex.Gamma s)⁻¹) +
      ((Ω₄ : ℂ) * (M : ℂ) ^ (3 - 2 * s) / (16 * (Real.pi : ℂ) ^ (3 / 2 : ℂ) * (L : ℂ))) *
        (Complex.Gamma (s - 3 / 2) * (Complex.Gamma s)⁻¹) := by
  rw [renormDirichletZeta_apply, Complex.Gamma_sub_two_div_Gamma hs2 hs1 hs]; ring

/-- Exact evaluation of `renormDirichletZeta Ω₄ L M 1 / Ω₄` for `0 < Ω₄, 0 < L, 0 < M`. -/
theorem renormDirichletZeta_one {Ω₄ L M : ℝ} (hΩ₄ : 0 < Ω₄) (hL : 0 < L) (hM : 0 < M) :
    renormDirichletZeta Ω₄ L M 1 / (Ω₄ : ℂ) =
      ((M / (4 * Real.pi ^ 2 * L) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * M * L) : ℝ) : ℂ) := by
  have hΩc : (Ω₄ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΩ₄.ne'
  rw [renormDirichletZeta_eq, show (2 : ℂ) - 1 = ((1 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow hM.le, ← Complex.ofReal_cpow hL.le, Real.rpow_one, Real.rpow_one,
    Complex.Gamma_one, inv_one, mul_one]
  have hsum : (∑' n : ℕ, ((n + 1 : ℕ) : ℂ) ^ ((1 : ℂ) - 2) *
        Complex.besselKOrder ((1 : ℂ) - 2) (2 * (n + 1 : ℕ) * M * L)) =
      ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * M * L) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]; refine tsum_congr fun n ↦ ?_
    rw [show (1 : ℂ) - 2 = -((1 : ℝ) : ℂ) by norm_num, Complex.besselKOrder_neg_left,
      Complex.besselKOrder_ofReal, show -((1 : ℝ) : ℂ) = ((-1 : ℝ) : ℂ) by norm_num,
      show ((n + 1 : ℕ) : ℂ) = (((n + 1 : ℕ) : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul]
  rw [hsum]
  set S : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
    Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * M * L)
  push_cast; field_simp [hΩc]

/-- Two-loop scalar self-interaction effective potential `V_{λ_φ}^{(2)}(0)` of Eq. `(v2h)`. -/
def twoLoopScalarPotential (lam m_R L : ℝ) : ℝ :=
  (3 * lam / 24) * (renormDirichletZeta 1 L m_R 1).re ^ 2
/-- Unapplied unfolding of `twoLoopScalarPotential`. -/
theorem twoLoopScalarPotential_def (lam m_R : ℝ) : twoLoopScalarPotential lam m_R = fun L ↦
    (3 * lam / 24) * (renormDirichletZeta 1 L m_R 1).re ^ 2 := by ext; rfl
/-- Pointwise evaluation of `twoLoopScalarPotential`. -/
theorem twoLoopScalarPotential_apply (lam m_R L : ℝ) : twoLoopScalarPotential lam m_R L =
    (3 * lam / 24) * (renormDirichletZeta 1 L m_R 1).re ^ 2 := by rfl

/-- Two-loop mixed Elko–scalar effective potential `V_g^{(2)}(0)` of Eq. `(v2i)`. -/
def twoLoopMixedPotential (g m_E m_R L : ℝ) : ℝ :=
  g * (renormDirichletZeta 1 L m_E 1).re * (renormDirichletZeta 1 L m_R 1).re
/-- Unapplied unfolding of `twoLoopMixedPotential`. -/
theorem twoLoopMixedPotential_def (g m_E m_R : ℝ) : twoLoopMixedPotential g m_E m_R = fun L ↦
    g * (renormDirichletZeta 1 L m_E 1).re * (renormDirichletZeta 1 L m_R 1).re := by ext; rfl
/-- Pointwise evaluation of `twoLoopMixedPotential`. -/
theorem twoLoopMixedPotential_apply (g m_E m_R L : ℝ) : twoLoopMixedPotential g m_E m_R L =
    g * (renormDirichletZeta 1 L m_E 1).re * (renormDirichletZeta 1 L m_R 1).re := by rfl

/-- Two-loop correction to the Casimir vacuum energy per unit area `E^{(2)} / A`. -/
def twoLoopCasimirEnergyPerArea (m_E m_R lam g L : ℝ) : ℝ :=
  L * (twoLoopScalarPotential lam m_R L + twoLoopMixedPotential g m_E m_R L)
/-- Unapplied unfolding of `twoLoopCasimirEnergyPerArea`. -/
theorem twoLoopCasimirEnergyPerArea_def (m_E m_R lam g : ℝ) :
    twoLoopCasimirEnergyPerArea m_E m_R lam g = fun L ↦
      L * (twoLoopScalarPotential lam m_R L + twoLoopMixedPotential g m_E m_R L) := by ext; rfl
/-- Pointwise evaluation of `twoLoopCasimirEnergyPerArea`. -/
theorem twoLoopCasimirEnergyPerArea_apply (m_E m_R lam g L : ℝ) :
    twoLoopCasimirEnergyPerArea m_E m_R lam g L =
      L * (twoLoopScalarPotential lam m_R L + twoLoopMixedPotential g m_E m_R L) := by rfl

private lemma renormDirichletZeta_one_re {L M : ℝ} (hL : 0 < L) (hM : 0 < M) :
    (renormDirichletZeta 1 L M 1).re = M / (4 * Real.pi ^ 2 * L) *
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * M * L) := by
  have h := renormDirichletZeta_one one_pos hL hM
  simp only [Complex.ofReal_one, div_one] at h; rw [h, Complex.ofReal_re]

/-- Closed series identity matching Eq. `(v2h)`. -/
theorem twoLoopScalarPotential_eq_series {m_R L : ℝ} (hmR : 0 < m_R) (hL : 0 < L) (lam : ℝ) :
    twoLoopScalarPotential lam m_R L = lam * m_R ^ 2 / (128 * Real.pi ^ 4 * L ^ 2) *
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m_R * L)) ^ 2 := by
  rw [twoLoopScalarPotential_apply, renormDirichletZeta_one_re hL hmR]; ring

/-- Closed series identity matching Eq. `(v2i)`. -/
theorem twoLoopMixedPotential_eq_series
    {m_E m_R L : ℝ} (hmE : 0 < m_E) (hmR : 0 < m_R) (hL : 0 < L) (g : ℝ) :
    twoLoopMixedPotential g m_E m_R L = g * m_E * m_R / (16 * Real.pi ^ 4 * L ^ 2) *
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L)) *
      (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) := by
  rw [twoLoopMixedPotential_apply, renormDirichletZeta_one_re hL hmE,
    renormDirichletZeta_one_re hL hmR]; ring

/-- Closed series identity for `E^{(2)} / A` in Sec. IV A. -/
theorem twoLoopCasimirEnergyPerArea_eq
    {m_E m_R L : ℝ} (hmE : 0 < m_E) (hmR : 0 < m_R) (hL : 0 < L) (lam g : ℝ) :
    twoLoopCasimirEnergyPerArea m_E m_R lam g L =
      lam * m_R ^ 2 / (128 * Real.pi ^ 4 * L) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
          Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m_R * L)) ^ 2 +
        g * m_E * m_R / (16 * Real.pi ^ 4 * L) * (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
            Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L)) *
          (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
            Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) := by
  rw [twoLoopCasimirEnergyPerArea_apply, twoLoopScalarPotential_eq_series hmR hL lam,
    twoLoopMixedPotential_eq_series hmE hmR hL g]; field_simp [hL.ne']

/-! ### 3. Massless scalar limits (`m_R → 0⁺`) via `ζ(4) = π⁴ / 90` and `ζ(2) = π² / 6` -/

/-- Uniform bound `t² K_2(t) ≤ 2` for `0 < t`. -/
theorem rpow_two_mul_besselK_two_le {t : ℝ} (ht : 0 < t) : t ^ 2 * Real.besselK 2 t ≤ 2 := by
  have hlim : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.besselK 2 x) (𝓝[>] 0) (𝓝 2) := by
    have h0 := Real.tendsto_rpow_mul_besselK_nhdsGT_zero (ν := 2) (by norm_num)
    rw [show (2 : ℝ) ^ (2 - 1 : ℝ) * Real.Gamma 2 = 2 by rw [Real.Gamma_two]; norm_num] at h0
    exact h0.congr fun x ↦ by rw [Real.rpow_two]
  refine ge_of_tendsto hlim ?_; filter_upwards [Ioo_mem_nhdsGT ht] with x hx
  exact strictAntiOn_sq_mul_besselK_two.antitoneOn hx.1 ht hx.2.le

private lemma antitoneOn_id_mul_besselK_one :
    AntitoneOn (fun t : ℝ ↦ t * Real.besselK 1 t) (Ioi 0) := by
  have hd {t : ℝ} (ht : 0 < t) :
      HasDerivAt (fun x : ℝ ↦ x * Real.besselK 1 x) (-t * Real.besselK 0 t) t := by
    simpa [Real.rpow_one] using (Real.hasDerivAt_rpow_mul_besselK 1 ht).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ Real.rpow_one _)
  refine antitoneOn_of_deriv_nonpos (D := Ioi (0 : ℝ)) (convex_Ioi 0)
    (continuousOn_id.mul (Real.contDiffOn_besselK_Ioi 1).continuousOn)
    (fun t ht ↦ by
      rw [interior_Ioi] at ht; exact (hd ht).differentiableAt.differentiableWithinAt)
    fun t ht ↦ by
      rw [interior_Ioi] at ht; rw [(hd ht).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le) (Real.besselK_pos 0 ht).le

/-- Uniform bound `t K_1(t) ≤ 1` for `0 < t`. -/
theorem id_mul_besselK_one_le {t : ℝ} (ht : 0 < t) : t * Real.besselK 1 t ≤ 1 := by
  have hlim : Tendsto (fun x : ℝ ↦ x * Real.besselK 1 x) (𝓝[>] 0) (𝓝 1) := by
    have h0 := Real.tendsto_rpow_mul_besselK_nhdsGT_zero (ν := 1) one_pos
    rw [show (2 : ℝ) ^ (1 - 1 : ℝ) * Real.Gamma 1 = 1 by rw [Real.Gamma_one]; norm_num] at h0
    exact h0.congr fun x ↦ by rw [Real.rpow_one]
  refine ge_of_tendsto hlim ?_; filter_upwards [Ioo_mem_nhdsGT ht] with x hx
  exact antitoneOn_id_mul_besselK_one hx.1 ht hx.2.le

private lemma tendsto_rpow_tsum_besselK_nhdsGT_zero {ν M L : ℝ}
    (hK_lim : Tendsto (fun t : ℝ ↦ t ^ ν * Real.besselK ν t) (𝓝[>] 0) (𝓝 M))
    (hK_le : ∀ {t : ℝ}, 0 < t → t ^ ν * Real.besselK ν t ≤ M)
    (hsum : HasSum (fun j : ℕ ↦ (1 / (2 : ℝ) ^ ν * M) * ((j + 1 : ℕ) : ℝ) ^ (-2 * ν)) L) :
    Tendsto (fun x : ℝ ↦ x ^ ν * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-ν) *
      Real.besselK ν (2 * ((j + 1 : ℕ) : ℝ) * x)) (𝓝[>] 0) (𝓝 L) := by
  let f : ℝ → ℕ → ℝ := fun x j ↦ (1 / (2 : ℝ) ^ ν) * ((j + 1 : ℕ) : ℝ) ^ (-2 * ν) *
    ((2 * ((j + 1 : ℕ) : ℝ) * x) ^ ν * Real.besselK ν (2 * ((j + 1 : ℕ) : ℝ) * x))
  let g : ℕ → ℝ := fun j ↦ (1 / (2 : ℝ) ^ ν * M) * ((j + 1 : ℕ) : ℝ) ^ (-2 * ν)
  have hlim : Tendsto (fun x ↦ ∑' j : ℕ, f x j) (𝓝[>] 0) (𝓝 (∑' j : ℕ, g j)) := by
    refine tendsto_tsum_of_dominated_convergence hsum.summable (fun j ↦ ?_) ?_
    · have ht := (hK_lim.comp (tendsto_mul_nhdsGT_zero (c := 2 * ((j + 1 : ℕ) : ℝ))
        (by positivity))).const_mul ((1 / (2 : ℝ) ^ ν) * ((j + 1 : ℕ) : ℝ) ^ (-2 * ν))
      rwa [show (1 / (2 : ℝ) ^ ν) * ((j + 1 : ℕ) : ℝ) ^ (-2 * ν) * M = g j by
        dsimp only [g]; ring] at ht
    · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) j
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (by positivity) (Real.besselK_pos ν (by positivity)).le))]
      calc f x j ≤ (1 / (2 : ℝ) ^ ν) * ((j + 1 : ℕ) : ℝ) ^ (-2 * ν) * M :=
            mul_le_mul_of_nonneg_left (hK_le (by positivity)) (by positivity)
        _ = g j := by dsimp only [g]; ring
  rw [hsum.tsum_eq] at hlim; refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [← tsum_mul_left]; refine tsum_congr fun j ↦ ?_; dsimp only [f]
  have hj : (0 : ℝ) < (j + 1 : ℕ) := by positivity
  rw [Real.mul_rpow (by positivity) hx.le, Real.mul_rpow (by positivity) hj.le]
  calc _ = x ^ ν * ((1 / (2 : ℝ) ^ ν * (2 : ℝ) ^ ν) * (((j + 1 : ℕ) : ℝ) ^ (-2 * ν) *
          ((j + 1 : ℕ) : ℝ) ^ ν) * Real.besselK ν (2 * ((j + 1 : ℕ) : ℝ) * x)) := by ring
    _ = _ := by
        rw [one_div_mul_cancel (Real.rpow_pos_of_pos two_pos ν).ne', one_mul,
          ← Real.rpow_add hj, show -2 * ν + ν = -ν by ring]

/-- Small-argument limit `x² ∑_{j=1}^∞ j^{-2} K_2(2 j x) → π⁴ / 180` as `x → 0⁺`. -/
theorem tendsto_sq_mul_tsum_besselK_two_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x ^ 2 * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
        Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * x)) (𝓝[>] 0) (𝓝 (Real.pi ^ 4 / 180)) := by
  have hK : Tendsto (fun t : ℝ ↦ t ^ (2 : ℝ) * Real.besselK 2 t) (𝓝[>] 0) (𝓝 2) := by
    have h0 := Real.tendsto_rpow_mul_besselK_nhdsGT_zero (ν := 2) (by norm_num)
    rwa [show (2 : ℝ) ^ (2 - 1 : ℝ) * Real.Gamma 2 = 2 by rw [Real.Gamma_two]; norm_num] at h0
  have hs : HasSum (fun j : ℕ ↦ (1 / (2 : ℝ) ^ (2 : ℝ) * 2) * ((j + 1 : ℕ) : ℝ) ^ (-2 * (2 : ℝ)))
      (Real.pi ^ 4 / 180) := by
    have h := hasSum_succ_inv_pow_four.mul_left (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (Real.pi ^ 4 / 90) = Real.pi ^ 4 / 180 by ring] at h
    exact h.congr_fun fun j ↦ by rw [Real.rpow_two]; norm_num
  have h := tendsto_rpow_tsum_besselK_nhdsGT_zero hK
    (fun {t} ht ↦ by rw [Real.rpow_two]; exact rpow_two_mul_besselK_two_le ht) hs
  exact h.congr fun x ↦ by rw [Real.rpow_two]

/-- Small-argument limit `x ∑_{j=1}^∞ j^{-1} K_1(2 j x) → π² / 12` as `x → 0⁺`. -/
theorem tendsto_mul_tsum_besselK_one_nhdsGT_zero :
    Tendsto (fun x : ℝ ↦ x * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * x)) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 12)) := by
  have hK : Tendsto (fun t : ℝ ↦ t ^ (1 : ℝ) * Real.besselK 1 t) (𝓝[>] 0) (𝓝 1) := by
    have h0 := Real.tendsto_rpow_mul_besselK_nhdsGT_zero (ν := 1) one_pos
    rwa [show (2 : ℝ) ^ (1 - 1 : ℝ) * Real.Gamma 1 = 1 by rw [Real.Gamma_one]; norm_num] at h0
  have hs : HasSum (fun j : ℕ ↦ (1 / (2 : ℝ) ^ (1 : ℝ) * 1) * ((j + 1 : ℕ) : ℝ) ^ (-2 * (1 : ℝ)))
      (Real.pi ^ 2 / 12) := by
    have h := hasSum_succ_inv_pow_two.mul_left (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 12 by ring] at h
    exact h.congr_fun fun j ↦ by rw [Real.rpow_one]; norm_num
  have h := tendsto_rpow_tsum_besselK_nhdsGT_zero hK
    (fun {t} ht ↦ by rw [Real.rpow_one]; exact id_mul_besselK_one_le ht) hs
  exact h.congr fun x ↦ by rw [Real.rpow_one]

private lemma tendsto_mul_L_sq_tsum_besselK_two {L : ℝ} (hL : 0 < L) :
    Tendsto (fun m : ℝ ↦ (m * L) ^ 2 * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
      Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m * L)) (𝓝[>] 0) (𝓝 (Real.pi ^ 4 / 180)) := by
  have harg : Tendsto (fun m : ℝ ↦ m * L) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa [mul_comm] using tendsto_mul_nhdsGT_zero hL
  refine (tendsto_sq_mul_tsum_besselK_two_nhdsGT_zero.comp harg).congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  simp_rw [show ∀ j : ℕ, 2 * ((j + 1 : ℕ) : ℝ) * (m * L) = 2 * ((j + 1 : ℕ) : ℝ) * m * L
    from fun _ ↦ by ring]

private lemma tendsto_mul_L_tsum_besselK_one {L : ℝ} (hL : 0 < L) :
    Tendsto (fun m : ℝ ↦ (m * L) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
      Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m * L)) (𝓝[>] 0) (𝓝 (Real.pi ^ 2 / 12)) := by
  have harg : Tendsto (fun m : ℝ ↦ m * L) (𝓝[>] 0) (𝓝[>] 0) := by
    simpa [mul_comm] using tendsto_mul_nhdsGT_zero hL
  refine (tendsto_mul_tsum_besselK_one_nhdsGT_zero.comp harg).congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  simp_rw [show ∀ j : ℕ, 2 * ((j + 1 : ℕ) : ℝ) * (m * L) = 2 * ((j + 1 : ℕ) : ℝ) * m * L
    from fun _ ↦ by ring]

/-- Massless scalar limit `m_R → 0⁺` of `casimirEnergyPerArea`. -/
theorem tendsto_casimirEnergyPerArea_masslessScalar {L : ℝ} (hL : 0 < L) (m_E : ℝ) :
    Tendsto (fun m_R ↦ casimirEnergyPerArea m_E m_R L)
      (𝓝[>] 0) (𝓝 (elkoVacuumEnergyPerArea m_E L - Real.pi ^ 2 / (1440 * L ^ 3))) := by
  have htot := (tendsto_const_nhds (x := elkoVacuumEnergyPerArea m_E L)).add
    ((tendsto_mul_L_sq_tsum_besselK_two hL).const_mul (-(1 / (8 * Real.pi ^ 2 * L ^ 3))))
  rw [show elkoVacuumEnergyPerArea m_E L +
      -(1 / (8 * Real.pi ^ 2 * L ^ 3)) * (Real.pi ^ 4 / 180) =
      elkoVacuumEnergyPerArea m_E L - Real.pi ^ 2 / (1440 * L ^ 3)
    by field_simp [Real.pi_ne_zero, hL.ne']; ring] at htot
  refine htot.congr fun m_R ↦ ?_; rw [casimirEnergyPerArea_apply, scalarVacuumEnergyPerArea_apply]
  set SR := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
    Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)
  field_simp [hL.ne', Real.pi_ne_zero]

/-- Massless scalar limit `m_R → 0⁺` of `twoLoopCasimirEnergyPerArea` (for `0 < m_E, 0 < L`). -/
theorem tendsto_twoLoopCasimirEnergyPerArea_masslessScalar
    {m_E L : ℝ} (hmE : 0 < m_E) (hL : 0 < L) (lam g : ℝ) :
    Tendsto (fun m_R ↦ twoLoopCasimirEnergyPerArea m_E m_R lam g L)
      (𝓝[>] 0) (𝓝 (lam / (18432 * L ^ 3) + g * m_E / (192 * Real.pi ^ 2 * L ^ 2) *
        ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
          Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L))) := by
  have hS := tendsto_mul_L_tsum_besselK_one hL
  set SE : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
    Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L)
  have htot := ((hS.pow 2).const_mul (lam / (128 * Real.pi ^ 4 * L ^ 3))).add
    (hS.const_mul (g * m_E / (16 * Real.pi ^ 4 * L ^ 2) * SE))
  rw [show lam / (128 * Real.pi ^ 4 * L ^ 3) * (Real.pi ^ 2 / 12) ^ 2 +
      g * m_E / (16 * Real.pi ^ 4 * L ^ 2) * SE * (Real.pi ^ 2 / 12) =
      lam / (18432 * L ^ 3) + g * m_E / (192 * Real.pi ^ 2 * L ^ 2) * SE
    by field_simp [Real.pi_ne_zero, hL.ne']; ring] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m_R (hmR : 0 < m_R)
  rw [twoLoopCasimirEnergyPerArea_eq hmE hmR hL lam g]
  have hse : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
      Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L)) = SE := rfl
  rw [hse]
  set SR := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
    Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)
  field_simp [hL.ne', Real.pi_ne_zero]

/-! ### 4. Elko and scalar topological masses -/

/-- Topological squared mass of the Elko field `m_T^2` in Eq. `(me0.1)`. -/
def elkoTopMassSq (m_E m_R L g : ℝ) : ℝ := m_E ^ 2 + g * m_R / (4 * Real.pi ^ 2 * L) *
  ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)
/-- Unapplied unfolding of `elkoTopMassSq`. -/
theorem elkoTopMassSq_def (m_E m_R L : ℝ) : elkoTopMassSq m_E m_R L = fun g ↦
    m_E ^ 2 + g * m_R / (4 * Real.pi ^ 2 * L) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
      Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) := by ext; rfl
/-- Pointwise evaluation of `elkoTopMassSq`. -/
@[simp] theorem elkoTopMassSq_apply (m_E m_R L g : ℝ) : elkoTopMassSq m_E m_R L g =
    m_E ^ 2 + g * m_R / (4 * Real.pi ^ 2 * L) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
      Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) := by rfl

/-- Dimensionless Elko topological squared mass `M_T^2(m_R L) = m_T^2 / m_E^2` of Eq. `(dtm0.1)`. -/
def dimlessElkoTopMassSq (m_E m_R L g : ℝ) : ℝ := elkoTopMassSq m_E m_R L g / m_E ^ 2
/-- Unapplied unfolding of `dimlessElkoTopMassSq`. -/
theorem dimlessElkoTopMassSq_def (m_E m_R L : ℝ) :
    dimlessElkoTopMassSq m_E m_R L = fun g ↦ elkoTopMassSq m_E m_R L g / m_E ^ 2 := by ext; rfl
/-- Pointwise evaluation of `dimlessElkoTopMassSq`. -/
theorem dimlessElkoTopMassSq_apply (m_E m_R L g : ℝ) :
    dimlessElkoTopMassSq m_E m_R L g = elkoTopMassSq m_E m_R L g / m_E ^ 2 := by rfl

/-- Explicit dimensionless expansion matching Eq. `(dtm0.1)`. -/
theorem dimlessElkoTopMassSq_eq {m_E L : ℝ} (hmE : m_E ≠ 0) (hL : L ≠ 0) (m_R g : ℝ) :
    dimlessElkoTopMassSq m_E m_R L g = 1 + g * m_R * L / (4 * Real.pi ^ 2 * m_E ^ 2 * L ^ 2) *
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) := by
  rw [dimlessElkoTopMassSq_apply, elkoTopMassSq_apply]; field_simp [hmE, hL]

/-- Derivation of the Elko topological squared mass `∂²V_eff^ren / (∂Ψ ∂Ψ̄)|_v = elkoTopMassSq`
via Berezin differentiation and `K_3(x) - K_1(x) = (4 / x) K_2(x)`. -/
theorem derivPsiBarPsi_renormFinitePlatePotential_zero
    {m_E m_R L : ℝ} (hmE : 0 < m_E) (hmR : 0 < m_R) (hL : 0 < L) (lam g : ℝ) :
    derivPsiBarPsi (renormFinitePlatePotential m_E m_R lam g L 0) = elkoTopMassSq m_E m_R L g := by
  have hmink := (renormMinkowskiPotential_satisfies_all_conditions hmE hmR lam g).2.2.2.1
  have hM : 0 < Real.sqrt (m_R ^ 2 + (lam / 2) * (0 : ℝ) ^ 2) := by
    simpa [Real.sqrt_sq hmR.le] using hmR
  rw [renormFinitePlatePotential_apply, sub_eq_add_neg, ← neg_smul, derivPsiBarPsi_add,
    derivPsiBarPsi_add, hmink, derivPsiBarPsi_algebraMap, add_zero, derivPsiBarPsi_smul,
    effMassScalarSqGrassmann_apply, grassmannBesselK2_tsum_body_bilin g hM hL,
    show Real.sqrt (m_R ^ 2 + (lam / 2) * (0 : ℝ) ^ 2) = m_R by simp [Real.sqrt_sq hmR.le],
    grassmannAffine_mul, derivPsiBarPsi_affine]
  have hrel (j : ℕ) :
      ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) +
        ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 3 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) =
      2 * (((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) +
        (2 / (m_R * L)) * (((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
          Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) := by
    have hid := Real.besselK_add_one_sub_besselK_sub_one 2
      (x := 2 * ((j + 1 : ℕ) : ℝ) * m_R * L) (by positivity)
    rw [show (2 : ℝ) + 1 = 3 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] at hid
    have hdiff : Real.besselK 3 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) -
        Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) =
        2 / (((j + 1 : ℕ) : ℝ) * m_R * L) * Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) := by
      rw [hid]; field_simp [(show ((j + 1 : ℕ) : ℝ) ≠ 0 by positivity), hmR.ne', hL.ne']
    have hr := congrArg (· / ((j + 1 : ℕ) : ℝ)) (rpow_neg_two_mul_succ j)
    rw [mul_div_cancel_right₀ _ (by positivity)] at hr
    calc ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) +
          ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 3 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)
        = 2 * (((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) +
          ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * (Real.besselK 3 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) -
            Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) := by ring
      _ = _ := by rw [hdiff, hr]; ring
  have hs1 := summable_besselK_scaled (-1) 1 hmR hL
  have hs2 := summable_besselK_scaled (-2) 2 hmR hL
  have hs3 := summable_besselK_scaled (-1) 3 hmR hL
  have hsum : (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) +
      (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 3 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) =
      2 * (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) + (2 / (m_R * L)) *
        (∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
          Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) := by
    rw [← hs1.tsum_add hs3, tsum_congr hrel,
      Summable.tsum_add (hs1.mul_left 2) (hs2.mul_left _), tsum_mul_left, tsum_mul_left]
  rw [hsum, show m_R ^ 2 + (lam / 2) * (0 : ℝ) ^ 2 = m_R ^ 2 by ring, elkoTopMassSq_apply]
  field_simp [hmR.ne', hL.ne']; ring

/-- Massless scalar limit `m_R → 0⁺` of `elkoTopMassSq`: `m_E² + g / (48 L²)`. -/
theorem tendsto_elkoTopMassSq_masslessScalar {L : ℝ} (hL : 0 < L) (m_E g : ℝ) :
    Tendsto (fun m_R ↦ elkoTopMassSq m_E m_R L g) (𝓝[>] 0) (𝓝 (m_E ^ 2 + g / (48 * L ^ 2))) := by
  have htot := (tendsto_const_nhds (x := m_E ^ 2)).add
    ((tendsto_mul_L_tsum_besselK_one hL).const_mul (g / (4 * Real.pi ^ 2 * L ^ 2)))
  rw [show m_E ^ 2 + g / (4 * Real.pi ^ 2 * L ^ 2) * (Real.pi ^ 2 / 12) =
      m_E ^ 2 + g / (48 * L ^ 2) by field_simp [Real.pi_ne_zero, hL.ne']; ring] at htot
  exact htot.congr fun m_R ↦ by rw [elkoTopMassSq_apply]; field_simp [hL.ne', Real.pi_ne_zero]

/-- Massless scalar limit `m_R → 0⁺` of `dimlessElkoTopMassSq`: `1 + g / (48 m_E² L²)`. -/
theorem tendsto_dimlessElkoTopMassSq_masslessScalar
    {m_E L : ℝ} (hmE : m_E ≠ 0) (hL : 0 < L) (g : ℝ) :
    Tendsto (fun m_R ↦ dimlessElkoTopMassSq m_E m_R L g)
      (𝓝[>] 0) (𝓝 (1 + g / (48 * m_E ^ 2 * L ^ 2))) := by
  have htot := (tendsto_elkoTopMassSq_masslessScalar hL m_E g).div_const (m_E ^ 2)
  rwa [show (m_E ^ 2 + g / (48 * L ^ 2)) / m_E ^ 2 = 1 + g / (48 * m_E ^ 2 * L ^ 2)
    by field_simp [hmE]] at htot

/-- Large-plate (`L → ∞`) limit of `elkoTopMassSq`: `m_T^2 → m_E^2`. -/
theorem tendsto_elkoTopMassSq_atTop_L {m_R : ℝ} (hmR : 0 < m_R) (m_E g : ℝ) :
    Tendsto (fun L ↦ elkoTopMassSq m_E m_R L g) atTop (𝓝 (m_E ^ 2)) := by
  have htot := (tendsto_const_nhds (x := m_E ^ 2)).add
    (tendsto_besselK_tsum_inv_L (-1) 1 (g * m_R / 4) hmR)
  rw [add_zero] at htot; exact htot.congr fun L ↦ by rw [elkoTopMassSq_apply]; ring

/-- Strict decrease of `dimlessElkoTopMassSq m_E m_R L g` in `m_E > 0` for
`0 < g, 0 < m_R, 0 < L` (matching Fig. 3). -/
theorem strictAnti_dimlessElkoTopMassSq_elkoMass
    {g m_R L : ℝ} (hg : 0 < g) (hmR : 0 < m_R) (hL : 0 < L)
    {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (h12 : m₁ < m₂) :
    dimlessElkoTopMassSq m₂ m_R L g < dimlessElkoTopMassSq m₁ m_R L g := by
  have hm₂ : 0 < m₂ := hm₁.trans h12
  rw [dimlessElkoTopMassSq_eq hm₂.ne' hL.ne', dimlessElkoTopMassSq_eq hm₁.ne' hL.ne']
  set S := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
    Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)
  have hS : 0 < g * m_R * L / (4 * Real.pi ^ 2 * L ^ 2) * S :=
    mul_pos (by positivity) (tsum_besselK_scaled_pos (-1) 1 hmR hL)
  have hmul := mul_lt_mul_of_pos_left
    (inv_strictAnti₀ (sq_pos_of_pos hm₁) (sq_lt_sq' (by linarith) h12)) hS
  have heq (m : ℝ) : 1 + g * m_R * L / (4 * Real.pi ^ 2 * m ^ 2 * L ^ 2) * S =
      1 + (g * m_R * L / (4 * Real.pi ^ 2 * L ^ 2) * S) * (m ^ 2)⁻¹ := by ring
  rw [heq m₂, heq m₁]; linarith

private lemma strictAntiOn_besselK (ν : ℝ) : StrictAntiOn (Real.besselK ν) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (D := Ioi (0 : ℝ)) (convex_Ioi 0)
    (Real.contDiffOn_besselK_Ioi ν).continuousOn fun x hx ↦ ?_
  rw [interior_Ioi] at hx; rw [(Real.hasDerivAt_besselK ν hx).deriv]
  linarith [Real.besselK_pos (ν - 1) hx, Real.besselK_pos (ν + 1) hx]

/-- Counterexample for the missing factor `2` in `K_2(j M_g L)` in Sec. IV B (`j = 1`). -/
theorem erratum_secIVB_missing_two_k2_ne {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    Real.besselK 2 (M * L) ≠ Real.besselK 2 (2 * M * L) :=
  ne_of_gt (strictAntiOn_besselK 2 (mul_pos hM hL) (show 0 < 2 * M * L by positivity)
    (by nlinarith [mul_pos hM hL]))

/-- Topological squared mass of the real scalar field `m_T^2` in Sec. IV C. -/
def scalarTopMassSq (m_E m_R L g lam : ℝ) : ℝ := m_R ^ 2 - 2 * g * m_E / (Real.pi ^ 2 * L) *
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L) +
  lam * m_R / (8 * Real.pi ^ 2 * L) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
    Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)
/-- Unapplied unfolding of `scalarTopMassSq`. -/
theorem scalarTopMassSq_def (m_E m_R L g : ℝ) : scalarTopMassSq m_E m_R L g = fun lam ↦
    m_R ^ 2 - 2 * g * m_E / (Real.pi ^ 2 * L) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L) +
      lam * m_R / (8 * Real.pi ^ 2 * L) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) := by ext; rfl
/-- Pointwise evaluation of `scalarTopMassSq`. -/
@[simp] theorem scalarTopMassSq_apply (m_E m_R L g lam : ℝ) : scalarTopMassSq m_E m_R L g lam =
    m_R ^ 2 - 2 * g * m_E / (Real.pi ^ 2 * L) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L) +
      lam * m_R / (8 * Real.pi ^ 2 * L) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) := by rfl

/-- Dimensionless scalar topological squared mass `M^2(m_R L) = m_T^2 / m_E^2` of Eq. `(dtm0.2)`. -/
def dimlessScalarTopMassSq (m_E m_R L g lam : ℝ) : ℝ := scalarTopMassSq m_E m_R L g lam / m_E ^ 2
/-- Unapplied unfolding of `dimlessScalarTopMassSq`. -/
theorem dimlessScalarTopMassSq_def (m_E m_R L g : ℝ) :
    dimlessScalarTopMassSq m_E m_R L g = fun lam ↦
      scalarTopMassSq m_E m_R L g lam / m_E ^ 2 := by ext; rfl
/-- Pointwise evaluation of `dimlessScalarTopMassSq`. -/
theorem dimlessScalarTopMassSq_apply (m_E m_R L g lam : ℝ) :
    dimlessScalarTopMassSq m_E m_R L g lam =
      scalarTopMassSq m_E m_R L g lam / m_E ^ 2 := by rfl

/-- Explicit dimensionless expansion matching Eq. `(dtm0.2)`. -/
theorem dimlessScalarTopMassSq_eq {m_E L : ℝ} (hmE : m_E ≠ 0) (hL : L ≠ 0) (m_R g lam : ℝ) :
    dimlessScalarTopMassSq m_E m_R L g lam = m_R ^ 2 * L ^ 2 / (m_E ^ 2 * L ^ 2) -
      2 * g / (Real.pi ^ 2 * m_E * L) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L) +
      lam * m_R * L / (8 * Real.pi ^ 2 * m_E ^ 2 * L ^ 2) *
        ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
          Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) := by
  rw [dimlessScalarTopMassSq_apply, scalarTopMassSq_apply]; field_simp [hmE, hL]

private lemma hasDerivAt_tsum_mul_besselK_two_sqrt {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    ∀ u ∈ Ioo (a / 2) (2 * a),
      HasDerivAt (fun v : ℝ ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
          (v * Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * L * Real.sqrt v)))
        (-L * Real.sqrt u * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
          Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * L * Real.sqrt u)) u := by
  let g : ℕ → ℝ → ℝ := fun n v ↦
    ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) * (v * Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * L * Real.sqrt v))
  let g' : ℕ → ℝ → ℝ := fun n v ↦ -L * Real.sqrt v *
    (((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * L * Real.sqrt v))
  let bound : ℕ → ℝ := fun n ↦ L * Real.sqrt (2 * a) *
    (((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) * Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * L * Real.sqrt (a / 2)))
  have hbound_sum : Summable bound :=
    ((summable_besselK_scaled (-1) 1 (Real.sqrt_pos.mpr (by positivity : 0 < a / 2)) hL).congr
      fun _ ↦ by ring_nf).mul_left _
  have hderiv (n : ℕ) (v : ℝ) (hv : v ∈ Ioo (a / 2) (2 * a)) : HasDerivAt (g n) (g' n v) v := by
    refine ((Real.hasDerivAt_mul_besselK_two_sqrt (a := 2 * ((n + 1 : ℕ) : ℝ) * L) (by positivity)
      (lt_trans (by positivity) hv.1)).const_mul (((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ))).congr_deriv ?_
    dsimp only [g']; linear_combination -L * Real.sqrt v *
      Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * L * Real.sqrt v) * rpow_neg_two_mul_succ n
  have hle (n : ℕ) (v : ℝ) (hv : v ∈ Ioo (a / 2) (2 * a)) : ‖g' n v‖ ≤ bound n := by
    have hv0 : 0 < v := lt_trans (by positivity) hv.1
    have hKpos : 0 < Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * L * Real.sqrt v) :=
      Real.besselK_pos 1 (by positivity)
    rw [Real.norm_eq_abs, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hL.le) (Real.sqrt_nonneg _))
      (mul_nonneg (by positivity) hKpos.le))]
    dsimp only [g', bound]; rw [neg_mul, neg_mul, neg_neg]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv.2.le) hL.le)
      (mul_le_mul_of_nonneg_left (Real.besselK_anti_right 1 (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv.1.le) (by positivity))) (by positivity))
      (mul_nonneg (by positivity) hKpos.le) (by positivity)
  have hsum_a : Summable fun n ↦ g n a := by
    have heq : (fun n ↦ g n a) = fun n ↦ a * (((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
        Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * Real.sqrt a * L)) := by
      ext n; dsimp only [g]; ring_nf
    rw [heq]; exact (summable_besselK_scaled (-2) 2 (Real.sqrt_pos.mpr ha) hL).mul_left a
  intro u hu
  have hres := hasDerivAt_tsum_of_isPreconnected hbound_sum isOpen_Ioo isPreconnected_Ioo
    hderiv hle ⟨by linarith, by linarith⟩ hsum_a hu
  have hts : ∑' n : ℕ, g' n u = -L * Real.sqrt u * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
      Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * L * Real.sqrt u) := by
    dsimp only [g']; rw [← tsum_mul_left]
  exact hts ▸ hres

private lemma continuousAt_deriv_tsum_mul_besselK_two_sqrt {L a : ℝ} (hL : 0 < L) (ha : 0 < a) :
    ContinuousAt (fun u : ℝ ↦ -L * Real.sqrt u * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
      Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * L * Real.sqrt u)) a := by
  let bound : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
    Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * L * Real.sqrt (a / 2))
  have hbound_sum : Summable bound :=
    (summable_besselK_scaled (-1) 1 (Real.sqrt_pos.mpr (by positivity : 0 < a / 2)) hL).congr
      fun _ ↦ by dsimp only [bound]; ring_nf
  refine (continuousAt_const.mul Real.continuous_sqrt.continuousAt).mul
    (tendsto_tsum_of_dominated_convergence hbound_sum (fun n ↦ ?_) ?_)
  · exact continuousAt_const.mul (((Real.contDiffOn_besselK_Ioi 1).continuousOn.continuousAt
      (Ioi_mem_nhds (by positivity))).comp (by fun_prop))
  · filter_upwards [Ioo_mem_nhds (by linarith : a / 2 < a) (by linarith : a < 2 * a)] with u hu n
    have hu0 : 0 < u := lt_trans (by positivity) hu.1
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity)
      (Real.besselK_pos 1 (by positivity)).le)]
    exact mul_le_mul_of_nonneg_left (Real.besselK_anti_right 1 (by positivity)
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hu.1.le) (by positivity))) (by positivity)

private lemma iteratedDeriv_two_tsum_besselK_add_mul_sq {L a b : ℝ} (hL : 0 < L) (ha : 0 < a) :
    let F : ℝ → ℝ := fun Φ ↦ (a + b * Φ ^ 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
      Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * Real.sqrt (a + b * Φ ^ 2) * L)
    (∀ᶠ Φ in 𝓝 (0 : ℝ), DifferentiableAt ℝ F Φ) ∧ DifferentiableAt ℝ (deriv F) 0 ∧
      iteratedDeriv 2 F 0 = -2 * b * L * Real.sqrt a * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * Real.sqrt a * L) := by
  intro F
  let S : ℝ → ℝ := fun u ↦ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
    (u * Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * L * Real.sqrt u))
  let S' : ℝ → ℝ := fun u ↦ -L * Real.sqrt u * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
    Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * L * Real.sqrt u)
  let u : ℝ → ℝ := fun Φ ↦ a + b * Φ ^ 2
  have hu_cont : Continuous u := continuous_const.add (continuous_const.mul (continuous_pow 2))
  have hu0 : Tendsto u (𝓝 (0 : ℝ)) (𝓝 a) := by simpa [u] using hu_cont.tendsto 0
  have hF_eq : ∀ Φ, F Φ = S (u Φ) := fun Φ ↦ by
    dsimp only [F, S, u]; rw [← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring_nf
  have hF_deriv : ∀ᶠ Φ in 𝓝 (0 : ℝ), HasDerivAt F (2 * b * Φ * S' (u Φ)) Φ := by
    filter_upwards [hu0.eventually (Ioo_mem_nhds (by linarith : a / 2 < a)
      (by linarith : a < 2 * a))] with Φ hΦ
    have hu_d : HasDerivAt u (2 * b * Φ) Φ := by
      simpa [u] using (((hasDerivAt_pow 2 Φ).const_mul b).const_add a).congr_deriv (by ring)
    exact (((hasDerivAt_tsum_mul_besselK_two_sqrt hL ha (u Φ) hΦ).comp Φ
      hu_d).congr_of_eventuallyEq (Eventually.of_forall hF_eq)).congr_deriv (by ring)
  have hH_cont : ContinuousAt (fun Φ : ℝ ↦ 2 * b * S' (u Φ)) 0 :=
    continuousAt_const.mul ((continuousAt_deriv_tsum_mul_besselK_two_sqrt hL ha).comp_of_eq
      (hu_cont.continuousAt (x := 0)) (by dsimp only [u]; ring))
  have hderiv_zero : HasDerivAt (fun Φ : ℝ ↦ Φ * (2 * b * S' (u Φ))) (2 * b * S' (u 0)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    refine (hH_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Φ (hΦ : Φ ≠ 0); simp [hΦ]
  have hderiv_F0 : HasDerivAt (deriv F) (2 * b * S' a) 0 := by
    rw [show u 0 = a by dsimp only [u]; ring] at hderiv_zero
    exact hderiv_zero.congr_of_eventuallyEq
      (hF_deriv.mono fun Φ hΦ ↦ by rw [hΦ.deriv]; ring)
  refine ⟨hF_deriv.mono fun _ h ↦ h.differentiableAt, hderiv_F0.differentiableAt, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_F0.deriv]; dsimp only [S']
  simp_rw [show ∀ n : ℕ, 2 * ((n + 1 : ℕ) : ℝ) * L * Real.sqrt a =
    2 * ((n + 1 : ℕ) : ℝ) * Real.sqrt a * L from fun _ ↦ by ring]; ring

private lemma contDiffAt_body_renormMinkowskiPotential
    {m_E m_R : ℝ} (hmE : 0 < m_E) (hmR : 0 < m_R) (lam g : ℝ) :
    ContDiffAt ℝ 2 (fun Φ : ℝ ↦ Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
      (renormMinkowskiPotential m_E m_R lam g Φ)) 0 := by
  have heq : (fun Φ : ℝ ↦ Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
        (renormMinkowskiPotential m_E m_R lam g Φ)) =
      fun Φ ↦ ((1 / 2 : ℝ) * m_R ^ 2 * Φ ^ 2 + (lam / 24) * Φ ^ 4 +
        g ^ 2 * Φ ^ 4 / (8 * Real.pi ^ 2) * (3 / 2 - Real.log (effMassElkoSq m_E g Φ / m_E ^ 2)) +
        lam ^ 2 * Φ ^ 4 / (256 * Real.pi ^ 2) *
          (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) - 3 / 2) +
        g * m_E ^ 2 * Φ ^ 2 / (4 * Real.pi ^ 2) *
          (1 / 2 - Real.log (effMassElkoSq m_E g Φ / m_E ^ 2)) +
        lam * m_R ^ 2 * Φ ^ 2 / (64 * Real.pi ^ 2) *
          (Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2) - 1 / 2) -
        m_E ^ 4 / (8 * Real.pi ^ 2) * Real.log (effMassElkoSq m_E g Φ / m_E ^ 2) +
        m_R ^ 4 / (64 * Real.pi ^ 2) *
          Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2)) := by
    ext Φ; rw [renormMinkowskiPotential_apply, exteriorAugmentation_affine_local]
  rw [heq]
  have hp2 : ContDiffAt ℝ 2 (fun Φ : ℝ ↦ Φ ^ 2) 0 := (contDiff_id.pow 2).contDiffAt
  have hp4 : ContDiffAt ℝ 2 (fun Φ : ℝ ↦ Φ ^ 4) 0 := (contDiff_id.pow 4).contDiffAt
  have hlogE : ContDiffAt ℝ 2 (fun Φ : ℝ ↦ Real.log (effMassElkoSq m_E g Φ / m_E ^ 2)) 0 := by
    have hfun : (fun Φ : ℝ ↦ effMassElkoSq m_E g Φ / m_E ^ 2) =
        fun Φ ↦ (m_E ^ 2 + g * Φ ^ 2) / m_E ^ 2 := by ext Φ; rw [effMassElkoSq_apply]
    refine (Real.contDiffAt_log.mpr (by rw [effMassElkoSq_apply]; simp [hmE.ne'])).comp 0 ?_
    rw [hfun]; exact (contDiffAt_const.add (contDiffAt_const.mul hp2)).div_const _
  have hlogR : ContDiffAt ℝ 2
      (fun Φ : ℝ ↦ Real.log ((m_R ^ 2 + (lam / 2) * Φ ^ 2) / m_R ^ 2)) 0 :=
    (Real.contDiffAt_log.mpr (by simp [hmR.ne'])).comp 0
      ((contDiffAt_const.add (contDiffAt_const.mul hp2)).div_const _)
  exact (((((((contDiffAt_const.mul hp2).add (contDiffAt_const.mul hp4)).add
    (((contDiffAt_const.mul hp4).div_const _).mul (contDiffAt_const.sub hlogE))).add
    (((contDiffAt_const.mul hp4).div_const _).mul (hlogR.sub contDiffAt_const))).add
    (((contDiffAt_const.mul hp2).div_const _).mul (contDiffAt_const.sub hlogE))).add
    (((contDiffAt_const.mul hp2).div_const _).mul (hlogR.sub contDiffAt_const))).sub
    (contDiffAt_const.mul hlogE)).add (contDiffAt_const.mul hlogR)

/-- Derivation of the scalar topological squared mass `d²(body(V_eff^ren)) / dΦ²|_v =
scalarTopMassSq` from `renormFinitePlatePotential`. -/
theorem iteratedDeriv_two_body_renormFinitePlatePotential_zero
    {m_E m_R L : ℝ} (hmE : 0 < m_E) (hmR : 0 < m_R) (hL : 0 < L) (lam g : ℝ) :
    iteratedDeriv 2 (fun Φ ↦ Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
      (renormFinitePlatePotential m_E m_R lam g L Φ)) 0 = scalarTopMassSq m_E m_R L g lam := by
  let B₀ : ℝ → ℝ := fun Φ ↦ Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
    (renormMinkowskiPotential m_E m_R lam g Φ)
  let FE : ℝ → ℝ := fun Φ ↦ (m_E ^ 2 + g * Φ ^ 2) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
    Real.besselK 2 (2 * ((n + 1 : ℕ) : ℝ) * Real.sqrt (m_E ^ 2 + g * Φ ^ 2) * L)
  let FR : ℝ → ℝ := fun Φ ↦ (m_R ^ 2 + (lam / 2) * Φ ^ 2) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
    Real.besselK 2 (2 * ((j + 1 : ℕ) : ℝ) * Real.sqrt (m_R ^ 2 + (lam / 2) * Φ ^ 2) * L)
  set cE : ℝ := 1 / (Real.pi ^ 2 * L ^ 2); set cR : ℝ := 1 / (8 * Real.pi ^ 2 * L ^ 2)
  have hev : (fun Φ ↦ Superalgebra.exteriorAugmentation ℝ (ℝ × ℝ)
        (renormFinitePlatePotential m_E m_R lam g L Φ)) =ᶠ[𝓝 0]
      fun Φ ↦ B₀ Φ + cE * FE Φ - cR * FR Φ := by
    have hc : Continuous (fun Φ : ℝ ↦ m_R ^ 2 + (lam / 2) * Φ ^ 2) :=
      continuous_const.add (continuous_const.mul (continuous_pow 2))
    filter_upwards [hc.continuousAt.eventually
      (Ioi_mem_nhds (by simpa using sq_pos_of_pos hmR))] with Φ hΦ
    rw [exteriorAugmentation_renormFinitePlatePotential hL hΦ, effMassElkoSq_apply]
    dsimp only [B₀, FE, FR, cE, cR]; ring
  have hB_cd : ContDiffAt ℝ 2 B₀ 0 := contDiffAt_body_renormMinkowskiPotential hmE hmR lam g
  have hB_diff : ∀ᶠ Φ in 𝓝 (0 : ℝ), DifferentiableAt ℝ B₀ Φ :=
    (hB_cd.eventually (by decide)).mono fun _ h ↦ h.differentiableAt (by decide)
  have hB_d1 : DifferentiableAt ℝ (deriv B₀) 0 := by
    have hd : ContDiffAt ℝ 1 (deriv B₀) 0 := by
      rw [show deriv B₀ = fun x ↦ fderiv ℝ B₀ x 1 from rfl]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp 0
        (hB_cd.fderiv_right le_rfl)
    exact hd.differentiableAt (by decide)
  have hB_d2 : iteratedDeriv 2 B₀ 0 = m_R ^ 2 :=
    (renormMinkowskiPotential_satisfies_all_conditions hmE hmR lam g).2.1
  obtain ⟨hE_diff, hE_d1, hE_d2⟩ := iteratedDeriv_two_tsum_besselK_add_mul_sq
    (L := L) (a := m_E ^ 2) (b := g) hL (sq_pos_of_pos hmE)
  obtain ⟨hR_diff, hR_d1, hR_d2⟩ := iteratedDeriv_two_tsum_besselK_add_mul_sq
    (L := L) (a := m_R ^ 2) (b := lam / 2) hL (sq_pos_of_pos hmR)
  have hderiv_sum : deriv (fun Φ ↦ B₀ Φ + cE * FE Φ - cR * FR Φ) =ᶠ[𝓝 (0 : ℝ)]
      fun Φ ↦ deriv B₀ Φ + cE * deriv FE Φ - cR * deriv FR Φ := by
    filter_upwards [hB_diff, hE_diff, hR_diff] with Φ hB hE hR
    exact ((hB.hasDerivAt.add (hE.hasDerivAt.const_mul cE)).sub
      (hR.hasDerivAt.const_mul cR)).deriv
  have hd2 := ((hB_d1.hasDerivAt.add (hE_d1.hasDerivAt.const_mul cE)).sub
    (hR_d1.hasDerivAt.const_mul cR)).deriv
  change deriv (fun Φ ↦ deriv B₀ Φ + cE * deriv FE Φ - cR * deriv FR Φ) 0 = _ at hd2
  rw [hev.iteratedDeriv_eq 2, iteratedDeriv_succ, iteratedDeriv_one, hderiv_sum.deriv_eq, hd2,
    ← iteratedDeriv_one (f := B₀), ← iteratedDeriv_succ, ← iteratedDeriv_one (f := FE),
    ← iteratedDeriv_succ, ← iteratedDeriv_one (f := FR), ← iteratedDeriv_succ,
    hB_d2, hE_d2, hR_d2, Real.sqrt_sq hmE.le, Real.sqrt_sq hmR.le, scalarTopMassSq_apply]
  dsimp only [cE, cR]
  set SE := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
    Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L)
  set SR := ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
    Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)
  field_simp [Real.pi_ne_zero, hL.ne']; ring

/-- Large-plate (`L → ∞`) limit of `scalarTopMassSq`: `m_T^2 → m_R^2`. -/
theorem tendsto_scalarTopMassSq_atTop_L
    {m_E m_R : ℝ} (hmE : 0 < m_E) (hmR : 0 < m_R) (g lam : ℝ) :
    Tendsto (fun L ↦ scalarTopMassSq m_E m_R L g lam) atTop (𝓝 (m_R ^ 2)) := by
  have htot := ((tendsto_const_nhds (x := m_R ^ 2)).sub
    (tendsto_besselK_tsum_inv_L (-1) 1 (2 * g * m_E) hmE)).add
    (tendsto_besselK_tsum_inv_L (-1) 1 (lam / 8 * m_R) hmR)
  rw [sub_zero, add_zero] at htot; exact htot.congr fun L ↦ by rw [scalarTopMassSq_apply]; ring

/-- Lower bound `exp (-x) ≤ x K_1(x)` for `0 < x`, proved from `cosh t ≤ 1 + sinh t`. -/
theorem exp_neg_le_mul_besselK_one {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) ≤ x * Real.besselK 1 x := by
  let g : ℝ → ℝ := fun t ↦ -Real.exp (-x * Real.sinh t)
  let g' : ℝ → ℝ := fun t ↦ x * Real.cosh t * Real.exp (-x * Real.sinh t)
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt g (g' t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s ↦ Real.exp (-x * Real.sinh s))
        (-x * Real.cosh t * Real.exp (-x * Real.sinh t)) t :=
      ((Real.hasDerivAt_exp _).comp t ((Real.hasDerivAt_sinh t).const_mul (-x))).congr_deriv
        (by ring)
    exact h1.neg.congr_deriv (by dsimp only [g']; ring)
  have hg'_nonneg : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ g' t := fun t _ ↦
    mul_nonneg (mul_nonneg hx.le (Real.cosh_pos t).le) (Real.exp_pos _).le
  have hsinh_top : Tendsto Real.sinh atTop atTop := tendsto_atTop_atTop.mpr fun M ↦
    let ⟨N, hN⟩ := tendsto_atTop_atTop.mp Real.tendsto_exp_atTop (2 * M + 1)
    ⟨max N 0, fun t ht ↦ by
      have h1 : Real.exp (-t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_max_le_right ht))
      have h2 := hN t (le_of_max_le_left ht); rw [Real.sinh_eq]; linarith⟩
  have hg_top : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ -x * Real.sinh t) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (hsinh_top.const_mul_atTop hx)).congr fun t ↦ by dsimp; ring
    simpa [g] using (Real.tendsto_exp_atBot.comp h1).neg
  have hg'_int := integrableOn_Ioi_deriv_of_nonneg' hderiv hg'_nonneg hg_top
  have hg'_val : ∫ t in Ioi (0 : ℝ), g' t = 1 := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nonneg hg_top]; simp [g, Real.sinh_zero]
  have hmono : ∫ t in Ioi (0 : ℝ), Real.exp (-x) * g' t ≤
      ∫ t in Ioi (0 : ℝ), x * (Real.exp (-x * Real.cosh t) * Real.cosh (1 * t)) := by
    refine setIntegral_mono_on (hg'_int.const_mul _)
      ((Real.integrableOn_exp_neg_mul_cosh_mul_cosh 1 hx).const_mul x) measurableSet_Ioi
      fun t (ht : 0 < t) ↦ ?_
    have hcosh : Real.cosh t ≤ 1 + Real.sinh t := by
      have hsub := Real.cosh_sub_sinh t
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht.le); linarith
    have hexp : Real.exp (-x) * Real.exp (-x * Real.sinh t) ≤ Real.exp (-x * Real.cosh t) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have h := mul_le_mul_of_nonneg_left hexp (mul_nonneg hx.le (Real.cosh_pos t).le)
    dsimp only [g']; rw [one_mul]; linarith
  rw [integral_const_mul, hg'_val, mul_one, integral_const_mul, ← Real.besselK_def] at hmono
  exact hmono

/-- Linearized lower bound `1 - x ≤ x K_1(x)` for `0 < x`. -/
theorem one_sub_le_mul_besselK_one {x : ℝ} (hx : 0 < x) : 1 - x ≤ x * Real.besselK 1 x :=
  (by linarith : 1 - x ≤ -x + 1).trans
    ((Real.add_one_le_exp (-x)).trans (exp_neg_le_mul_besselK_one hx))

/-- Concrete counterexample showing that `λ_φ > g` does NOT guarantee positivity of
`scalarTopMassSq`: at `g = 10⁻³, λ_φ = 2·10⁻³, m_E = 10⁻¹, m_R = 10⁻³, L = 1`, both
`scalarTopMassSq` and `dimlessScalarTopMassSq` are strictly negative. -/
theorem erratum_scalarTopMassSq_neg_concrete :
    scalarTopMassSq (1 / 10) (1 / 1000) 1 (1 / 1000) (2 / 1000) < 0 ∧
      dimlessScalarTopMassSq (1 / 10) (1 / 1000) 1 (1 / 1000) (2 / 1000) < 0 := by
  have h15 : (4 : ℝ) ≤ Real.besselK 1 (2 * ((0 + 1 : ℕ) : ℝ) * (1 / 10) * 1) := by
    have h := one_sub_le_mul_besselK_one (x := 1 / 5) (by norm_num)
    rw [show (2 * ((0 + 1 : ℕ) : ℝ) * (1 / 10 : ℝ) * 1 : ℝ) = 1 / 5 by norm_num]; linarith
  have hE_ge : (4 : ℝ) ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
      Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * (1 / 10) * 1) := by
    have h0 := (summable_besselK_scaled (-1) 1 (m := 1 / 10) (L := 1) (by norm_num)
      one_pos).le_tsum 0 fun _ _ ↦
        mul_nonneg (by positivity) (Real.besselK_pos 1 (by positivity)).le
    rw [show ((0 + 1 : ℕ) : ℝ) ^ (-1 : ℝ) = 1 by norm_num, one_mul] at h0; exact h15.trans h0
  have hpi4 : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hE_term : (1 / 20000 : ℝ) < 2 * (1 / 1000) * (1 / 10) / (Real.pi ^ 2 * 1) *
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * (1 / 10) * 1) := by
    have hnum : (1 / 20000 : ℝ) < (8 / 10000 : ℝ) / Real.pi ^ 2 := by
      rw [lt_div_iff₀ (pow_pos Real.pi_pos 2)]; linarith
    refine hnum.trans_le ?_
    calc (8 / 10000 : ℝ) / Real.pi ^ 2 = (2 * (1 / 1000) * (1 / 10) / (Real.pi ^ 2 * 1)) * 4 :=
          by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE_ge (by positivity)
  have hsumR := summable_besselK_scaled (-1) 1 (m := 1 / 1000) (L := 1) (by norm_num) one_pos
  have hR_le : (1 / 1000 : ℝ) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
      Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * (1 / 1000) * 1) ≤ Real.pi ^ 2 / 12 := by
    rw [← tsum_mul_left]
    have hbound (j : ℕ) : (1 / 1000 : ℝ) * (((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * (1 / 1000) * 1)) ≤
        (1 / 2 : ℝ) * ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) := by
      have hK := id_mul_besselK_one_le (t := 2 * ((j + 1 : ℕ) : ℝ) * (1 / 1000) * 1) (by positivity)
      rw [← rpow_neg_two_mul_succ j]
      nlinarith [show (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ (-2 : ℝ) by positivity]
    have hzeta := hasSum_succ_inv_pow_two.mul_left (1 / 2 : ℝ)
    exact ((hsumR.mul_left _).tsum_le_tsum hbound hzeta.summable).trans_eq
      (by rw [hzeta.tsum_eq]; ring)
  have hR_term : (2 / 1000 : ℝ) * (1 / 1000) / (8 * Real.pi ^ 2 * 1) *
      ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * (1 / 1000) * 1) ≤ 1 / 48000 := by
    calc _ = (2 / 1000 : ℝ) / (8 * Real.pi ^ 2) * ((1 / 1000 : ℝ) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^
            (-1 : ℝ) * Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * (1 / 1000) * 1)) := by ring
      _ ≤ (2 / 1000 : ℝ) / (8 * Real.pi ^ 2) * (Real.pi ^ 2 / 12) :=
          mul_le_mul_of_nonneg_left hR_le (by positivity)
      _ = 1 / 48000 := by field_simp [Real.pi_ne_zero]; ring
  have hneg : scalarTopMassSq (1 / 10) (1 / 1000) 1 (1 / 1000) (2 / 1000) < 0 := by
    rw [scalarTopMassSq_apply]; linarith
  exact ⟨hneg, by rw [dimlessScalarTopMassSq_apply]; exact div_neg_of_neg_of_pos hneg (by norm_num)⟩

/-- Small-mass limit `t → 0⁺` for equal masses `m_E = m_R = t`:
`L² scalarTopMassSq t t L g λ_φ → (λ_φ - 16 g) / 96`. -/
theorem tendsto_small_mass_scalarTopMassSq {L : ℝ} (hL : 0 < L) (g lam : ℝ) :
    Tendsto (fun t : ℝ ↦ L ^ 2 * scalarTopMassSq t t L g lam)
      (𝓝[>] 0) (𝓝 ((lam - 16 * g) / 96)) := by
  have hS := tendsto_mul_L_tsum_besselK_one hL
  have h0 : Tendsto (fun t : ℝ ↦ (t * L) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ (t * L) ^ 2) := (continuous_id.mul continuous_const).pow 2
    simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have htot := (h0.sub (hS.const_mul (2 * g / Real.pi ^ 2))).add
    (hS.const_mul (lam / (8 * Real.pi ^ 2)))
  rw [show 0 - 2 * g / Real.pi ^ 2 * (Real.pi ^ 2 / 12) +
      lam / (8 * Real.pi ^ 2) * (Real.pi ^ 2 / 12) = (lam - 16 * g) / 96
    by field_simp [Real.pi_ne_zero]; ring] at htot
  refine htot.congr fun t ↦ ?_; rw [scalarTopMassSq_apply]
  set S := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
    Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * t * L)
  field_simp [Real.pi_ne_zero, hL.ne']

/-- Sharp positivity threshold for `scalarTopMassSq`: whenever `0 < m_R ≤ m_E`, `0 < L`, `0 ≤ g`,
and `16 * g ≤ lam`, the scalar topological squared mass is strictly positive. -/
theorem scalarTopMassSq_pos_of_le_mass_of_sixteen_mul_le
    {m_E m_R L g lam : ℝ} (hmR : 0 < m_R) (hm : m_R ≤ m_E) (hL : 0 < L)
    (hg : 0 ≤ g) (hgl : 16 * g ≤ lam) :
    0 < scalarTopMassSq m_E m_R L g lam := by
  have hmE : 0 < m_E := hmR.trans_le hm; have hlam : 0 ≤ lam := by linarith
  let f : ℝ → ℕ → ℝ := fun m n ↦ ((n + 1 : ℕ) : ℝ) ^ (-2 : ℝ) *
    ((2 * ((n + 1 : ℕ) : ℝ) * m * L) * Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m * L))
  have hf_eq {m : ℝ} : m * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
      Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m * L) = (1 / (2 * L)) * ∑' n : ℕ, f m n := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by dsimp only [f]; rw [← rpow_neg_two_mul_succ n]; field_simp [hL.ne']
  have hf_sum {m : ℝ} (hm0 : 0 < m) : Summable (f m) := by
    have heq : f m = fun n ↦ (2 * m * L) * (((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m * L)) := by
      ext n; dsimp only [f]; rw [← rpow_neg_two_mul_succ n]; ring
    rw [heq]; exact (summable_besselK_scaled (-1) 1 hm0 hL).mul_left _
  have hts_le : ∑' n : ℕ, f m_E n ≤ ∑' n : ℕ, f m_R n :=
    (hf_sum hmE).tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_left
      (antitoneOn_id_mul_besselK_one (mem_Ioi.mpr (by positivity))
        (mem_Ioi.mpr (by positivity)) (by gcongr)) (by positivity)) (hf_sum hmR)
  have hts_nn : 0 ≤ ∑' n : ℕ, f m_E n := tsum_nonneg fun _ ↦
    mul_nonneg (by positivity) (mul_nonneg (by positivity) (Real.besselK_pos 1 (by positivity)).le)
  rw [scalarTopMassSq_apply,
    show 2 * g * m_E / (Real.pi ^ 2 * L) * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L) =
      2 * g / (Real.pi ^ 2 * L) * (m_E * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((n + 1 : ℕ) : ℝ) * m_E * L)) by ring,
    show lam * m_R / (8 * Real.pi ^ 2 * L) * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L) =
      lam / (8 * Real.pi ^ 2 * L) * (m_R * ∑' j : ℕ, ((j + 1 : ℕ) : ℝ) ^ (-1 : ℝ) *
        Real.besselK 1 (2 * ((j + 1 : ℕ) : ℝ) * m_R * L)) by ring, hf_eq, hf_eq]
  have hcoeff : 2 * g / (Real.pi ^ 2 * L) ≤ lam / (8 * Real.pi ^ 2 * L) := by
    rw [show 2 * g / (Real.pi ^ 2 * L) = 16 * g / (8 * Real.pi ^ 2 * L) by ring]
    exact div_le_div_of_nonneg_right hgl (by positivity)
  have hcmp : 2 * g / (Real.pi ^ 2 * L) * ((1 / (2 * L)) * ∑' n : ℕ, f m_E n) ≤
      lam / (8 * Real.pi ^ 2 * L) * ((1 / (2 * L)) * ∑' n : ℕ, f m_R n) := by
    rw [← mul_assoc (2 * g / (Real.pi ^ 2 * L)), ← mul_assoc (lam / (8 * Real.pi ^ 2 * L))]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hcoeff (by positivity)) hts_le hts_nn
      (by positivity)
  linarith [sq_pos_of_pos hmR]

/-! ### 5. Appendix B: Canonical quantization and spinor orthonormality -/

/-- Explicit `4 × 4` Jordan–Wigner fermionic annihilation operators `a_α` (`α : Fin 2`) on the
two-mode Fock space `Fin 4 → ℂ` (`|00⟩, |10⟩, |01⟩, |11⟩`). -/
def elkoModeAnnihilator (α : Fin 2) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
  match α, i, j with | 0, 0, 1 | 0, 2, 3 | 1, 0, 2 => 1 | 1, 1, 3 => -1 | _, _, _ => 0
/-- Unapplied unfolding of `elkoModeAnnihilator`. -/
theorem elkoModeAnnihilator_def : elkoModeAnnihilator = fun α : Fin 2 ↦ Matrix.of fun i j ↦
    match α, i, j with | 0, 0, 1 | 0, 2, 3 | 1, 0, 2 => 1 | 1, 1, 3 => -1 | _, _, _ => 0 := by rfl
/-- Entrywise evaluation of `elkoModeAnnihilator`. -/
@[simp] theorem elkoModeAnnihilator_apply (α : Fin 2) (i j : Fin 4) :
    elkoModeAnnihilator α i j = match α, i, j with
      | 0, 0, 1 | 0, 2, 3 | 1, 0, 2 => 1 | 1, 1, 3 => -1 | _, _, _ => 0 := by rfl

/-- Two-mode Fock vacuum vector `|0⟩ = |00⟩` in `Fin 4 → ℂ`. -/
def elkoFockVacuum : Fin 4 → ℂ := Pi.single 0 1
/-- Definitional unfolding of `elkoFockVacuum`. -/
theorem elkoFockVacuum_def : elkoFockVacuum = Pi.single 0 1 := by rfl
/-- Entrywise evaluation of `elkoFockVacuum`. -/
@[simp] theorem elkoFockVacuum_apply (i : Fin 4) :
    elkoFockVacuum i = Pi.single (M := fun _ : Fin 4 ↦ ℂ) 0 1 i := by rfl

/-- Annihilation of the Fock vacuum: `a_α |0⟩ = 0` for `α : Fin 2`. -/
theorem elkoModeAnnihilator_vac (α : Fin 2) : elkoModeAnnihilator α *ᵥ elkoFockVacuum = 0 := by
  ext i; fin_cases α <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Canonical anticommutation relations `[a_α, a_β†]_+ = δ_{α β} 1` and `[a_α, a_β]_+ = 0`. -/
theorem elkoModeAnnihilator_car (α β : Fin 2) :
    (elkoModeAnnihilator α * (elkoModeAnnihilator β)ᴴ +
        (elkoModeAnnihilator β)ᴴ * elkoModeAnnihilator α = if α = β then 1 else 0) ∧
      elkoModeAnnihilator α * elkoModeAnnihilator β +
        elkoModeAnnihilator β * elkoModeAnnihilator α = 0 := by
  refine ⟨?_, ?_⟩
  · fin_cases α <;> fin_cases β <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
  · fin_cases α <;> fin_cases β <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- Vacuum expectation of the two-mode Hamiltonian matching Eqs. `(vee1)` and `(vee1F)`:
`⟨0| ∑_{α=0}^1 2ω (a_α† a_α - a_α a_α†) |0⟩ = -4ω`. -/
theorem elkoFockHamiltonian_vac_expectation (ω : ℂ) :
    star elkoFockVacuum ⬝ᵥ
      (∑ α : Fin 2, (2 * ω) • ((elkoModeAnnihilator α)ᴴ * elkoModeAnnihilator α -
        elkoModeAnnihilator α * (elkoModeAnnihilator α)ᴴ)) *ᵥ elkoFockVacuum = -4 * ω := by
  have hmode (α : Fin 2) : ((elkoModeAnnihilator α)ᴴ * elkoModeAnnihilator α -
        elkoModeAnnihilator α * (elkoModeAnnihilator α)ᴴ) *ᵥ elkoFockVacuum = -elkoFockVacuum := by
    have hcar := (elkoModeAnnihilator_car α α).1; simp only [↓reduceIte] at hcar
    rw [show (elkoModeAnnihilator α)ᴴ * elkoModeAnnihilator α -
          elkoModeAnnihilator α * (elkoModeAnnihilator α)ᴴ =
        (2 : ℂ) • ((elkoModeAnnihilator α)ᴴ * elkoModeAnnihilator α) - 1 by
          rw [eq_sub_of_add_eq hcar, two_smul]; abel,
      Matrix.sub_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
      elkoModeAnnihilator_vac, Matrix.mulVec_zero, smul_zero, Matrix.one_mulVec, zero_sub]
  rw [Matrix.sum_mulVec]; simp only [Matrix.smul_mulVec, hmode, Fin.sum_univ_two, smul_neg]
  have hvac : star elkoFockVacuum ⬝ᵥ elkoFockVacuum = 1 := by simp [dotProduct, Fin.sum_univ_four]
  rw [dotProduct_add, dotProduct_neg, dotProduct_smul, hvac]; ring

/-- Weyl-representation `γ^0` matrix on `Fin 4 → ℂ`. -/
def elkoWeylGamma0 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦
  match i, j with | 0, 2 | 1, 3 | 2, 0 | 3, 1 => 1 | _, _ => 0
/-- Unapplied unfolding of `elkoWeylGamma0`. -/
theorem elkoWeylGamma0_def : elkoWeylGamma0 = Matrix.of fun i j ↦
    match i, j with | 0, 2 | 1, 3 | 2, 0 | 3, 1 => 1 | _, _ => 0 := by rfl
/-- Entrywise evaluation of `elkoWeylGamma0`. -/
@[simp] theorem elkoWeylGamma0_apply (i j : Fin 4) : elkoWeylGamma0 i j =
    match i, j with | 0, 2 | 1, 3 | 2, 0 | 3, 1 => 1 | _, _ => 0 := by rfl

/-- Charge conjugation operator `C ψ = i γ^2 ψ^*` in the Weyl representation. -/
def elkoChargeConj (ψ : Fin 4 → ℂ) : Fin 4 → ℂ := fun i ↦
  match i with | 0 => star (ψ 3) | 1 => -star (ψ 2) | 2 => -star (ψ 1) | 3 => star (ψ 0)
/-- Unapplied unfolding of `elkoChargeConj`. -/
theorem elkoChargeConj_def : elkoChargeConj = fun ψ i ↦
    match i with | 0 => star (ψ 3) | 1 => -star (ψ 2) | 2 => -star (ψ 1) | 3 => star (ψ 0) := by
  rfl
/-- Pointwise evaluation of `elkoChargeConj`. -/
@[simp] theorem elkoChargeConj_apply (ψ : Fin 4 → ℂ) (i : Fin 4) : elkoChargeConj ψ i =
    match i with | 0 => star (ψ 3) | 1 => -star (ψ 2) | 2 => -star (ψ 1) | 3 => star (ψ 0) := by
  rfl

/-- Rest-frame four-component Elko eigenspinors `λ_α^{S/A}` (`true` for self-conjugate `S`,
`false` for anti-self-conjugate `A`, `α : Fin 2`). -/
def elkoSpinor (isSelf : Bool) (m_E : ℝ) (α : Fin 2) : Fin 4 → ℂ :=
  (Real.sqrt m_E : ℂ) • fun i ↦ match isSelf, α, i with
    | true, 0, 1 => -1 | true, 0, 2 => 1 | true, 1, 0 => -Complex.I | true, 1, 3 => Complex.I
    | false, 0, 1 => 1 | false, 0, 2 => 1 | false, 1, 0 => Complex.I | false, 1, 3 => Complex.I
    | _, _, _ => 0
/-- Unapplied unfolding of `elkoSpinor`. -/
theorem elkoSpinor_def (isSelf : Bool) (m_E : ℝ) : elkoSpinor isSelf m_E = fun α ↦
    (Real.sqrt m_E : ℂ) • fun i ↦ match isSelf, α, i with
      | true, 0, 1 => -1 | true, 0, 2 => 1 | true, 1, 0 => -Complex.I | true, 1, 3 => Complex.I
      | false, 0, 1 => 1 | false, 0, 2 => 1 | false, 1, 0 => Complex.I | false, 1, 3 => Complex.I
      | _, _, _ => 0 := by rfl
/-- Componentwise evaluation of `elkoSpinor`. -/
@[simp] theorem elkoSpinor_apply (isSelf : Bool) (m_E : ℝ) (α : Fin 2) (i : Fin 4) :
    elkoSpinor isSelf m_E α i = (Real.sqrt m_E : ℂ) * match isSelf, α, i with
      | true, 0, 1 => -1 | true, 0, 2 => 1 | true, 1, 0 => -Complex.I | true, 1, 3 => Complex.I
      | false, 0, 1 => 1 | false, 0, 2 => 1 | false, 1, 0 => Complex.I | false, 1, 3 => Complex.I
      | _, _, _ => 0 := by rfl

/-- Elko dual spinor `λ̄_α^{S/A}` (`∓ i (λ_{1-α}^{S/A})† γ^0`). -/
def elkoDual (isSelf : Bool) (m_E : ℝ) (α : Fin 2) : Fin 4 → ℂ :=
  (match α with | 0 => -Complex.I | 1 => Complex.I) •
    ((star (elkoSpinor isSelf m_E (1 - α))) ᵥ* elkoWeylGamma0)
/-- Unapplied unfolding of `elkoDual`. -/
theorem elkoDual_def (isSelf : Bool) (m_E : ℝ) : elkoDual isSelf m_E = fun α ↦
    (match α with | 0 => -Complex.I | 1 => Complex.I) •
      ((star (elkoSpinor isSelf m_E (1 - α))) ᵥ* elkoWeylGamma0) := by rfl
/-- Pointwise evaluation of `elkoDual`. -/
theorem elkoDual_apply (isSelf : Bool) (m_E : ℝ) (α : Fin 2) : elkoDual isSelf m_E α =
    (match α with | 0 => -Complex.I | 1 => Complex.I) •
      ((star (elkoSpinor isSelf m_E (1 - α))) ᵥ* elkoWeylGamma0) := by rfl

/-- Lorentz-invariant Elko spinor bilinear `λ̄_{α'}^{s₁} λ_α^{s₂}`. -/
def elkoSpinorBilin (s₁ s₂ : Bool) (m_E : ℝ) (α' α : Fin 2) : ℂ :=
  elkoDual s₁ m_E α' ⬝ᵥ elkoSpinor s₂ m_E α
/-- Unapplied unfolding of `elkoSpinorBilin`. -/
theorem elkoSpinorBilin_def (s₁ s₂ : Bool) (m_E : ℝ) : elkoSpinorBilin s₁ s₂ m_E = fun α' α ↦
    elkoDual s₁ m_E α' ⬝ᵥ elkoSpinor s₂ m_E α := by rfl
/-- Pointwise evaluation of `elkoSpinorBilin`. -/
theorem elkoSpinorBilin_apply (s₁ s₂ : Bool) (m_E : ℝ) (α' α : Fin 2) :
    elkoSpinorBilin s₁ s₂ m_E α' α = elkoDual s₁ m_E α' ⬝ᵥ elkoSpinor s₂ m_E α := by rfl

/-- Charge-conjugation eigenspinor relations `C λ_α^S = +λ_α^S` and `C λ_α^A = -λ_α^A`. -/
theorem elkoChargeConj_elkoSpinor (m_E : ℝ) (α : Fin 2) :
    elkoChargeConj (elkoSpinor true m_E α) = elkoSpinor true m_E α ∧
      elkoChargeConj (elkoSpinor false m_E α) = -elkoSpinor false m_E α := by
  refine ⟨?_, ?_⟩ <;> (fin_cases α <;> ext i <;> fin_cases i <;> simp)

/-- Four-mode Elko spinor orthonormality identities of Eqs. `(1350)–(1356)` in Appendix B. -/
theorem elkoSpinorBilin_eq {m_E : ℝ} (hmE : 0 ≤ m_E) (α' α : Fin 2) :
    elkoSpinorBilin true true m_E α' α = (if α' = α then 2 * (m_E : ℂ) else 0) ∧
      elkoSpinorBilin false false m_E α' α = (if α' = α then -2 * (m_E : ℂ) else 0) ∧
      elkoSpinorBilin true false m_E α' α = 0 ∧ elkoSpinorBilin false true m_E α' α = 0 := by
  have hsq : (Real.sqrt m_E : ℂ) * (Real.sqrt m_E : ℂ) = (m_E : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hmE]
  have h1 : Complex.I * ((Real.sqrt m_E : ℂ) * Complex.I) * (Real.sqrt m_E : ℂ) = -(m_E : ℂ) := by
    calc Complex.I * ((Real.sqrt m_E : ℂ) * Complex.I) * (Real.sqrt m_E : ℂ)
        = (Complex.I * Complex.I) * ((Real.sqrt m_E : ℂ) * (Real.sqrt m_E : ℂ)) := by ring
      _ = -(m_E : ℂ) := by rw [Complex.I_mul_I, hsq]; ring
  have h2 : Complex.I * (Real.sqrt m_E : ℂ) * ((Real.sqrt m_E : ℂ) * Complex.I) = -(m_E : ℂ) := by
    calc Complex.I * (Real.sqrt m_E : ℂ) * ((Real.sqrt m_E : ℂ) * Complex.I)
        = (Complex.I * Complex.I) * ((Real.sqrt m_E : ℂ) * (Real.sqrt m_E : ℂ)) := by ring
      _ = -(m_E : ℂ) := by rw [Complex.I_mul_I, hsq]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;> fin_cases α' <;> fin_cases α <;>
    simp [elkoSpinorBilin_apply, elkoDual_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_four,
      h1, h2]
  all_goals ring

/-- Counterexample for the Appendix B prose statement that `α` in Eq. `(fe1)` runs over four
possibilities: summing `-2ω` over `α : Fin 4` yields `-8ω ≠ -4ω` whenever `ω ≠ 0`, whereas the
`S` and `A` blocks are already separated in `(fe1)` so `α` runs over two helicity modes. -/
theorem erratum_appendixB_four_alpha_ne {ω : ℂ} (hω : ω ≠ 0) :
    (∑ _α : Fin 4, (-2 * ω)) = -8 * ω ∧ (∑ _α : Fin 4, (-2 * ω)) ≠ -4 * ω := by
  have hsum : (∑ _α : Fin 4, (-2 * ω)) = -8 * ω := by simp; ring
  refine ⟨hsum, ?_⟩; rw [hsum]; intro heq; apply hω; linear_combination -heq / 4

end Papers.arxiv_2512_08750

end
