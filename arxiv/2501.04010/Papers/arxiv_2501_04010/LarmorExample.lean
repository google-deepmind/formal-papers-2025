module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naudts, Jun Zhang, "Pairs of Subspaces,
   Split Quaternions and the Modular Operator", arXiv:2501.04010 (v2),
   https://arxiv.org/abs/2501.04010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04010.ComplexifiedModular
public import Papers.arxiv_2501_04010.LarmorOperators
public import Papers.arxiv_2501_04010.SplitQuaternionGroup
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.FinCases

/-!
# Larmor Precession Example: Spin Operators and Heisenberg Evolution

Formalization of the spin-operator action and Heisenberg Larmor precession on the complexified
Hilbert space $\mathscr{H}$ from Section 3.9 (`kms24v5.tex`, lines 2310--2375) of Jan Naudts and
Jun Zhang, *Pairs of Subspaces, Split Quaternions and the Modular Operator*
(`arXiv:2501.04010v2`), under standard Lean axioms, building on
`Papers.arxiv_2501_04010.LarmorOperators` and `Papers.arxiv_2501_04010.SplitQuaternionGroup`.

## Main declarations

* `Papers.arxiv_2501_04010.larmorSigmaPlusVec`, `larmorSigmaMinusVec`, `larmorSigma3Vec`:
  Pauli spin vectors $\sigma_+, \sigma_-, \sigma_3 \in \mathscr{V}$.
* `Papers.arxiv_2501_04010.opJ_larmorSigma3Vec`, `opJ_larmorSigmaPlusVec`,
  `opJ_larmorSigmaMinusVec`: action of $J$ on $\sigma_3, \sigma_+, \sigma_-$.
* `Papers.arxiv_2501_04010.larmorH_sigma_eigenvectors`, `larmorH_opJ_sigma`,
  `opJ_mul_larmorH_mul_opJ`, `opJ_mul_larmorH_mul_opJ_sigma`, `larmorH_sigma_ne_opJ_conj`:
  eigenvalue equations, $J H J = -H$, and counterexample to $H \sigma_\pm = J H J \sigma_\pm =
  \omega \sigma_\pm$.
* `Papers.arxiv_2501_04010.larmorHPlus`, `larmorHPlus_eq_complexOp`,
  `toProd_larmorHPlus_apply`, `normSpace_exp_larmorHPlus`,
  `Papers.arxiv_2501_04010.normSpace_exp_I_mul_larmorHPlus_eq_cfc_cpow`: complexified Hamiltonian
  $H_\oplus = \log \Delta_\oplus = [H : 0] = \mathrm{diag}(H, -H)$ and imaginary-power CFC bridge.
* `Papers.arxiv_2501_04010.larmor_evol_eq_cos_add_I_sin`,
  `larmor_evol_apply_mkComplexified_zero`, `larmor_evol_sigma3`,
  `larmor_evol_sigmaPlus_exp`, `larmor_evol_sigmaPlus_cos_sin_I`,
  `larmor_evol_sigmaPlus_cos_sin_J`, `larmor_evol_sigmaMinus_exp`,
  `larmor_evol_sigmaMinus_cos_sin_I`, `larmor_evol_sigmaMinus_cos_sin_J`: Heisenberg Larmor
  precession formulas.

## Formalization Notes

* `kms24v5.tex` line 2372 writes $H \sigma_\pm = J H J \sigma_\pm = \omega \sigma_\pm$; in fact
  $J H J = -H$, so $H \sigma_\pm = \pm\omega \sigma_\pm$ and $J H J \sigma_\pm = \mp\omega
  \sigma_\pm$ (`opJ_mul_larmorH_mul_opJ`, `larmorH_sigma_ne_opJ_conj`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04010

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

/-! ### Spin Matrices $\sigma_\pm, \sigma_3$ and Heisenberg Larmor Precession -/

section LarmorPrecession
variable (r : Set.Ioo (-1 : ℝ) 1)

private abbrev lJ (r : Set.Ioo (-1 : ℝ) 1) :=
  opJ (larmorK r).starProjection (larmorL r).starProjection
private abbrev lmk (r : Set.Ioo (-1 : ℝ) 1) (x y : LarmorHilbert r) :=
  mkComplexified (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r) x y

/-- Pauli spin operator $\sigma_+ \in \mathscr V$. -/
def larmorSigmaPlusVec : LarmorHilbert r := LarmorHilbert.ofMatrix larmorSigmaPlus
/-- Pauli spin operator $\sigma_- \in \mathscr V$. -/
def larmorSigmaMinusVec : LarmorHilbert r := LarmorHilbert.ofMatrix larmorSigmaMinus
/-- Pauli spin operator $\sigma_3 \in \mathscr V$. -/
def larmorSigma3Vec : LarmorHilbert r := LarmorHilbert.ofMatrix larmorSigma3
theorem larmorSigmaPlusVec_def :
    larmorSigmaPlusVec r = LarmorHilbert.ofMatrix larmorSigmaPlus := by rfl
theorem larmorSigmaMinusVec_def :
    larmorSigmaMinusVec r = LarmorHilbert.ofMatrix larmorSigmaMinus := by rfl
theorem larmorSigma3Vec_def :
    larmorSigma3Vec r = LarmorHilbert.ofMatrix larmorSigma3 := by rfl
@[simp] theorem toMatrix_larmorSigmaPlusVec :
    (larmorSigmaPlusVec r).toMatrix = larmorSigmaPlus := by rfl
@[simp] theorem toMatrix_larmorSigmaMinusVec :
    (larmorSigmaMinusVec r).toMatrix = larmorSigmaMinus := by rfl
@[simp] theorem toMatrix_larmorSigma3Vec :
    (larmorSigma3Vec r).toMatrix = larmorSigma3 := by rfl

theorem larmorSigma3Vec_eq_sub : larmorSigma3Vec r = larmorE1 r - larmorE2 r := by
  refine larmor_ext ?_ ?_ ?_ ?_ <;> simp
theorem larmorSigmaPlusVec_eq_smul_m3 :
    larmorSigmaPlusVec r = (1 / (2 * (1 - (r : ℝ)))) • larmorM3 r := by
  have hm := (one_sub_pos r).ne'
  refine larmor_ext (by simp) ?_ (by simp) (by simp); simp; field_simp
theorem larmorSigmaMinusVec_eq_smul_m4 :
    larmorSigmaMinusVec r = (1 / (2 * (1 + (r : ℝ)))) • larmorM4 r := by
  have hp := (one_add_pos r).ne'
  refine larmor_ext (by simp) (by simp) ?_ (by simp); simp; field_simp

private lemma opJ_larmorM3 : lJ r (larmorM3 r) =
    ((1 - (r : ℝ)) / √(1 - (r : ℝ) ^ 2)) • larmorM4 r := by
  obtain ⟨_, _, hj3, hj4⟩ := opJ_larmor_apply_e r
  rw [larmorM3_def, map_add, hj3, hj4, larmor_rpow_neg_half, larmorM4_def]; module
private lemma opJ_larmorM4 : lJ r (larmorM4 r) =
    ((1 + (r : ℝ)) / √(1 - (r : ℝ) ^ 2)) • larmorM3 r := by
  obtain ⟨_, _, hj3, hj4⟩ := opJ_larmor_apply_e r
  rw [larmorM4_def, map_sub, hj3, hj4, larmor_rpow_neg_half, larmorM3_def]; module

/-- Action of $J$ on $\sigma_3$: $J \sigma_3 = \sigma_3$. -/
theorem opJ_larmorSigma3Vec :
    opJ (larmorK r).starProjection (larmorL r).starProjection (larmorSigma3Vec r) =
      larmorSigma3Vec r := by
  obtain ⟨hj1, hj2, _, _⟩ := opJ_larmor_apply_e r; rw [larmorSigma3Vec_eq_sub, map_sub, hj1, hj2]

/-- Action of $J$ on $\sigma_+$: $J \sigma_+ = \frac{1 + r}{\sqrt{1 - r^2}} \sigma_-$. -/
theorem opJ_larmorSigmaPlusVec :
    opJ (larmorK r).starProjection (larmorL r).starProjection (larmorSigmaPlusVec r) =
      ((1 + (r : ℝ)) / √(1 - (r : ℝ) ^ 2)) • larmorSigmaMinusVec r := by
  have hm := (one_sub_pos r).ne'; have hp := (one_add_pos r).ne'
  have hsq := (Real.sqrt_pos.2 (one_sub_sq_pos r)).ne'
  rw [larmorSigmaPlusVec_eq_smul_m3, map_smul, opJ_larmorM3, larmorSigmaMinusVec_eq_smul_m4,
    smul_smul, smul_smul]; congr 1; field_simp

/-- Action of $J$ on $\sigma_-$: $J \sigma_- = \frac{1 - r}{\sqrt{1 - r^2}} \sigma_+$. -/
theorem opJ_larmorSigmaMinusVec :
    opJ (larmorK r).starProjection (larmorL r).starProjection (larmorSigmaMinusVec r) =
      ((1 - (r : ℝ)) / √(1 - (r : ℝ) ^ 2)) • larmorSigmaPlusVec r := by
  have hm := (one_sub_pos r).ne'; have hp := (one_add_pos r).ne'
  have hsq := (Real.sqrt_pos.2 (one_sub_sq_pos r)).ne'
  rw [larmorSigmaMinusVec_eq_smul_m4, map_smul, opJ_larmorM4, larmorSigmaPlusVec_eq_smul_m3,
    smul_smul, smul_smul]; congr 1; field_simp

/-- Eigenvalue equations $H \sigma_3 = 0$, $H \sigma_+ = \omega \sigma_+$, and
$H \sigma_- = -\omega \sigma_-$. -/
theorem larmorH_sigma_eigenvectors : larmorH r (larmorSigma3Vec r) = 0 ∧
    larmorH r (larmorSigmaPlusVec r) = larmorOmega r • larmorSigmaPlusVec r ∧
    larmorH r (larmorSigmaMinusVec r) = (-larmorOmega r) • larmorSigmaMinusVec r := by
  obtain ⟨hm1, hm2, hm3, hm4⟩ := larmorH_apply_m r
  refine ⟨?_, ?_, ?_⟩
  · rw [larmorSigma3Vec_eq_sub, map_sub, ← larmorM1_def, ← larmorM2_def, hm1, hm2, sub_self]
  · rw [larmorSigmaPlusVec_eq_smul_m3, map_smul, hm3, smul_comm]
  · rw [larmorSigmaMinusVec_eq_smul_m4, map_smul, hm4, smul_comm]

/-- Eigenvalue equations $H(J \sigma_+) = -\omega J \sigma_+$ and
$H(J \sigma_-) = \omega J \sigma_-$. -/
theorem larmorH_opJ_sigma :
    let J := opJ (larmorK r).starProjection (larmorL r).starProjection
    larmorH r (J (larmorSigmaPlusVec r)) = (-larmorOmega r) • J (larmorSigmaPlusVec r) ∧
      larmorH r (J (larmorSigmaMinusVec r)) = larmorOmega r • J (larmorSigmaMinusVec r) := by
  obtain ⟨_, hHp, hHm⟩ := larmorH_sigma_eigenvectors r
  exact ⟨by rw [opJ_larmorSigmaPlusVec, map_smul, hHm, smul_comm],
    by rw [opJ_larmorSigmaMinusVec, map_smul, hHp, smul_comm]⟩

private lemma larmorCLM_ext_m {A B : LarmorHilbert r →L[ℝ] LarmorHilbert r}
    (h1 : A (larmorM1 r) = B (larmorM1 r)) (h2 : A (larmorM2 r) = B (larmorM2 r))
    (h3 : A (larmorM3 r) = B (larmorM3 r)) (h4 : A (larmorM4 r) = B (larmorM4 r)) : A = B := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hsum : (∑ i : Fin 4, (larmorMBasis r).repr x i • larmorM r i) = x := by
    simp_rw [← larmorMBasis_apply]; exact (larmorMBasis r).sum_repr x
  rw [← hsum, map_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul]; fin_cases i <;> simp [h1, h2, h3, h4]

/-- Conjugation identity $J H J = -H$ for the modular Hamiltonian. -/
theorem opJ_mul_larmorH_mul_opJ :
    let J := opJ (larmorK r).starProjection (larmorL r).starProjection
    J * larmorH r * J = -larmorH r := by
  dsimp only; let J := lJ r
  have hJsq := opJ_apply_opJ_apply (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
  obtain ⟨hm1, hm2, hm3, hm4⟩ := larmorH_apply_m r
  obtain ⟨hj1, hj2, _, _⟩ := opJ_larmor_apply_e r
  refine larmorCLM_ext_m r ?_ ?_ ?_ ?_
  · change J (larmorH r (J (larmorM1 r))) = -larmorH r (larmorM1 r)
    rw [larmorM1_def, hj1, ← larmorM1_def, hm1, map_zero, neg_zero]
  · change J (larmorH r (J (larmorM2 r))) = -larmorH r (larmorM2 r)
    rw [larmorM2_def, hj2, ← larmorM2_def, hm2, map_zero, neg_zero]
  · change J (larmorH r (J (larmorM3 r))) = -larmorH r (larmorM3 r)
    rw [opJ_larmorM3, map_smul, hm4, smul_comm _ (-larmorOmega r), map_smul, ← opJ_larmorM3,
      hJsq, hm3, neg_smul]
  · change J (larmorH r (J (larmorM4 r))) = -larmorH r (larmorM4 r)
    rw [opJ_larmorM4, map_smul, hm3, smul_comm _ (larmorOmega r), map_smul, ← opJ_larmorM4,
      hJsq, hm4, neg_smul, neg_neg]

/-- Conjugated spin actions $J H J \sigma_\pm = \mp \omega \sigma_\pm$. -/
theorem opJ_mul_larmorH_mul_opJ_sigma :
    let J := opJ (larmorK r).starProjection (larmorL r).starProjection
    (J * larmorH r * J) (larmorSigmaPlusVec r) = (-larmorOmega r) • larmorSigmaPlusVec r ∧
      (J * larmorH r * J) (larmorSigmaMinusVec r) = larmorOmega r • larmorSigmaMinusVec r := by
  dsimp only; obtain ⟨_, hHp, hHm⟩ := larmorH_sigma_eigenvectors r
  rw [opJ_mul_larmorH_mul_opJ]
  exact ⟨by rw [neg_apply, hHp, neg_smul], by rw [neg_apply, hHm, neg_smul, neg_neg]⟩

/-- Counterexample showing $H \sigma_+ \ne J H J \sigma_+$, $H \sigma_- \ne J H J \sigma_-$, and
$H \sigma_- \ne \omega \sigma_-$ for every $r \ne 0$. -/
theorem larmorH_sigma_ne_opJ_conj (hr : (r : ℝ) ≠ 0) :
    let J := opJ (larmorK r).starProjection (larmorL r).starProjection
    larmorH r (larmorSigmaPlusVec r) ≠ (J * larmorH r * J) (larmorSigmaPlusVec r) ∧
      larmorH r (larmorSigmaMinusVec r) ≠ (J * larmorH r * J) (larmorSigmaMinusVec r) ∧
      larmorH r (larmorSigmaMinusVec r) ≠ larmorOmega r • larmorSigmaMinusVec r := by
  dsimp only; obtain ⟨_, hHp, hHm⟩ := larmorH_sigma_eigenvectors r
  obtain ⟨hJp, hJm⟩ := opJ_mul_larmorH_mul_opJ_sigma r
  have hne {m : Matrix (Fin 2) (Fin 2) ℝ} (i j : Fin 2) (hij : m i j ≠ 0) :
      larmorOmega r • LarmorHilbert.ofMatrix (r := r) m ≠
        (-larmorOmega r) • LarmorHilbert.ofMatrix (r := r) m := fun h ↦ by
    have h2 : (2 * larmorOmega r) • LarmorHilbert.ofMatrix (r := r) m = 0 := by
      rw [show 2 * larmorOmega r = larmorOmega r - -larmorOmega r by ring, sub_smul, h, sub_self]
    rcases smul_eq_zero.1 h2 with hs | hz
    · exact larmorOmega_ne_zero r hr (by linarith)
    · exact hij (by simpa using congrArg (fun v : LarmorHilbert r ↦ v.toMatrix i j) hz)
  rw [hHp, hHm, hJp, hJm, larmorSigmaPlusVec_def, larmorSigmaMinusVec_def]
  exact ⟨hne 0 1 (by simp), (hne 1 0 (by simp)).symm, (hne 1 0 (by simp)).symm⟩

/-- The complexified modular Hamiltonian $H_\oplus = \log \Delta_\oplus$. -/
def larmorHPlus :
    ComplexifiedHilbert (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r) →L[ℂ]
      ComplexifiedHilbert (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r) :=
  CFC.log (complexOp (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
    (modularDelta (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)) 0)
theorem larmorHPlus_def : larmorHPlus r =
    CFC.log (complexOp (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
      (modularDelta (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)) 0) := by rfl

theorem larmorHPlus_eq_cfc_log_modularDeltaPlus :
    larmorHPlus r =
      CFC.log (modularDeltaPlus (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)) := by
  rw [larmorHPlus_def, modularDeltaPlus_def]
@[simp] theorem isSelfAdjoint_larmorHPlus : _root_.IsSelfAdjoint (larmorHPlus r) := by
  rw [larmorHPlus_def]; exact IsSelfAdjoint.log

/-- Block identification $H_\oplus = [H : 0]$. -/
theorem larmorHPlus_eq_complexOp : larmorHPlus r =
    complexOp (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r) (larmorH r) 0 := by
  let Δ := modularDelta (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
  let φ := complexOpZeroStarAlgHom (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
  have hΔsa : _root_.IsSelfAdjoint Δ := isSelfAdjoint_modularDelta _ _ _
  have h0 : (0 : ℝ) ∉ spectrum ℝ Δ := spectrum.zero_notMem ℝ (isUnit_modularDelta _ _ _)
  have hlog : ContinuousOn Real.log (spectrum ℝ Δ) :=
    fun x hx ↦ (Real.continuousAt_log (fun hx0 ↦ h0 (hx0 ▸ hx))).continuousWithinAt
  have hmap := StarAlgHom.map_cfc φ Real.log Δ hlog
    (continuous_complexOpZeroStarAlgHom (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r))
    hΔsa (hΔsa.map φ)
  rw [larmorHPlus_def, ← complexOpZeroStarAlgHom_apply]
  change cfc Real.log (φ Δ) = _
  rw [← hmap]
  change φ (CFC.log Δ) = _
  rw [← larmorH_def, complexOpZeroStarAlgHom_apply]

/-- Explicit $2 \times 2$ block matrix $H_\oplus = \mathrm{diag}(H, -H)$ on `WithLp 2 (V × V)`. -/
theorem toProd_larmorHPlus_apply
    (z : ComplexifiedHilbert (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)) :
    (larmorHPlus r z).toProd = blockOp (larmorH r) 0 0 (-larmorH r) z.toProd := by
  rw [larmorHPlus_eq_complexOp, toProd_complexOp_apply]; simp [opJ_mul_larmorH_mul_opJ r]

/-- Exponential relation $\exp(H_\oplus) = [\Delta : 0]$ on `ComplexifiedHilbert`. -/
theorem normSpace_exp_larmorHPlus : NormedSpace.exp (larmorHPlus r) =
    complexOp (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
      (modularDelta (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)) 0 :=
  CFC.exp_log _ (isStrictlyPositive_complexOp_of_isStrictlyPositive _ _ _
    (isStrictlyPositive_modularDelta _ _ _))

private lemma exp_I_smul_eq_cfc_cos_add_I_sin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E} (hA : _root_.IsSelfAdjoint A) :
    NormedSpace.exp ((Complex.I : ℂ) • A) = cfc Real.cos A + (Complex.I : ℂ) • cfc Real.sin A := by
  have hInorm : IsStarNormal ((Complex.I : ℂ) • A) := ⟨by
    change star ((Complex.I : ℂ) • A) * ((Complex.I : ℂ) • A) =
      ((Complex.I : ℂ) • A) * star ((Complex.I : ℂ) • A)
    simp only [star_smul, Complex.star_def, Complex.conj_I, hA.star_eq, smul_mul_assoc,
      mul_smul_comm, smul_smul, neg_mul, mul_neg]⟩
  have hcos : cfc Real.cos A = cfc Complex.cos A := by
    rw [cfc_real_eq_complex Real.cos hA]; refine cfc_congr fun z hz ↦ ?_
    have hre := hA.mem_spectrum_eq_re hz; conv_rhs => rw [hre, ← Complex.ofReal_cos]
  have hsin : cfc Real.sin A = cfc Complex.sin A := by
    rw [cfc_real_eq_complex Real.sin hA]; refine cfc_congr fun z hz ↦ ?_
    have hre := hA.mem_spectrum_eq_re hz; conv_rhs => rw [hre, ← Complex.ofReal_sin]
  rw [← CFC.complex_exp_eq_normedSpace_exp hInorm]
  have hcomp : cfc Complex.exp ((Complex.I : ℂ) • A) =
      cfc (fun z : ℂ ↦ Complex.exp (Complex.I * z)) A := by
    rw [← cfc_comp_smul (Complex.I : ℂ) Complex.exp A
      Complex.continuous_exp.continuousOn hA.isStarNormal]; rfl
  rw [hcomp, hcos, hsin,
    cfc_congr (fun z _ ↦ by rw [mul_comm Complex.I z, Complex.exp_mul_I]; ring :
      ∀ z ∈ spectrum ℂ A, Complex.exp (Complex.I * z) = Complex.cos z + Complex.I * Complex.sin z),
    cfc_add (f := Complex.cos) (g := fun z : ℂ ↦ Complex.I * Complex.sin z) (a := A)
      Complex.continuous_cos.continuousOn
      (continuous_const.mul Complex.continuous_sin).continuousOn,
    cfc_const_mul Complex.I Complex.sin A Complex.continuous_sin.continuousOn]

/-- Euler expansion $\Delta_\oplus^{\hat{i} t} = \cos(t H_\oplus) + \hat{i} \sin(t H_\oplus)$. -/
theorem larmor_evol_eq_cos_add_I_sin (t : ℝ) :
    NormedSpace.exp (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r) =
      cfc Real.cos (t • larmorHPlus r) + (Complex.I : ℂ) • cfc Real.sin (t • larmorHPlus r) := by
  rw [mul_smul]
  exact exp_I_smul_eq_cfc_cos_add_I_sin ((IsSelfAdjoint.all t).smul (isSelfAdjoint_larmorHPlus r))

/-- Continuous-functional-calculus imaginary-power bridge
$\Delta_\oplus^{\hat{i} t} = \exp(\hat{i} t \log \Delta_\oplus)$. -/
theorem normSpace_exp_I_mul_larmorHPlus_eq_cfc_cpow (t : ℝ) :
    NormedSpace.exp (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r) =
      cfc (fun z : ℂ ↦ z ^ ((Complex.I : ℂ) * (t : ℂ)))
        (modularDeltaPlus (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)) := by
  let Δ := modularDeltaPlus (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
  have hΔpos : IsStrictlyPositive Δ := isStrictlyPositive_modularDeltaPlus _ _ _
  have hΔsa : _root_.IsSelfAdjoint Δ := hΔpos.isSelfAdjoint
  have hHsa : _root_.IsSelfAdjoint (larmorHPlus r) := isSelfAdjoint_larmorHPlus r
  have hnorm : IsStarNormal (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r) := ⟨by
    change star (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r) *
        (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r) =
      (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r) *
        star (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r)
    simp only [star_smul, hHsa.star_eq, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm]⟩
  have hlog_cont : ContinuousOn (fun z : ℂ ↦ (Real.log z.re : ℂ)) (spectrum ℂ Δ) := by
    intro z hz
    have hz_pos := hΔpos.spectrum_pos (hΔsa.spectrumRestricts.apply_mem hz)
    exact ((Complex.continuous_ofReal.continuousAt.comp
      (Real.continuousAt_log hz_pos.ne')).comp
      Complex.continuous_re.continuousAt).continuousWithinAt
  have hH_cfc : larmorHPlus r = cfc (fun z : ℂ ↦ (Real.log z.re : ℂ)) Δ := by
    rw [larmorHPlus_eq_cfc_log_modularDeltaPlus, CFC.log, cfc_real_eq_complex Real.log hΔsa]
  rw [← CFC.complex_exp_eq_normedSpace_exp hnorm,
    ← cfc_comp_smul ((Complex.I : ℂ) * (t : ℂ)) Complex.exp (larmorHPlus r)
      Complex.continuous_exp.continuousOn hHsa.isStarNormal]
  change cfc (fun w : ℂ ↦ Complex.exp (((Complex.I : ℂ) * (t : ℂ)) * w)) (larmorHPlus r) = _
  rw [hH_cfc,
    ← cfc_comp' (fun w : ℂ ↦ Complex.exp (((Complex.I : ℂ) * (t : ℂ)) * w))
      (fun z : ℂ ↦ (Real.log z.re : ℂ)) Δ
      (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
      hlog_cont hΔsa.isStarNormal]
  refine cfc_congr fun z hz ↦ ?_
  have hz_pos : 0 < z.re := hΔpos.spectrum_pos (hΔsa.spectrumRestricts.apply_mem hz)
  have hzeq := hΔsa.mem_spectrum_eq_re hz
  have hz_ne : z ≠ 0 := by rw [hzeq]; exact Complex.ofReal_ne_zero.2 hz_pos.ne'
  rw [Complex.cpow_def_of_ne_zero hz_ne]
  conv_rhs => rw [hzeq, ← Complex.ofReal_log hz_pos.le, mul_comm]

private lemma opJ_conj_cfc_sin (t : ℝ) :
    -(lJ r * cfc Real.sin (t • larmorH r)) = cfc Real.sin (t • larmorH r) * lJ r := by
  have hJsa : _root_.IsSelfAdjoint (lJ r) := isSelfAdjoint_opJ
    isStarProjection_starProjection.isSelfAdjoint isStarProjection_starProjection.isSelfAdjoint
  have hJsq : lJ r * lJ r = 1 :=
    opJ_mul_opJ_eq_one (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
  have hHsa := (IsSelfAdjoint.all t).smul (isSelfAdjoint_larmorH r)
  let ψ : (LarmorHilbert r →L[ℝ] LarmorHilbert r) →⋆ₐ[ℝ]
      (LarmorHilbert r →L[ℝ] LarmorHilbert r) :=
    { toFun A := lJ r * A * lJ r
      map_one' := by rw [mul_one, hJsq]
      map_mul' A B := by
        calc lJ r * (A * B) * lJ r = lJ r * A * (lJ r * lJ r) * B * lJ r := by
              rw [hJsq]; noncomm_ring
          _ = (lJ r * A * lJ r) * (lJ r * B * lJ r) := by noncomm_ring
      map_zero' := by simp
      map_add' A B := by noncomm_ring
      commutes' c := by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, hJsq]
      map_star' A := by rw [star_mul, star_mul, hJsa.star_eq, mul_assoc] }
  have hJHJ : ψ (t • larmorH r) = -(t • larmorH r) := by
    change lJ r * (t • larmorH r) * lJ r = -(t • larmorH r)
    rw [mul_smul_comm, smul_mul_assoc, opJ_mul_larmorH_mul_opJ, smul_neg]
  have hcont : Continuous ψ := by
    change Continuous fun A : LarmorHilbert r →L[ℝ] LarmorHilbert r ↦ lJ r * A * lJ r; fun_prop
  have hmap := StarAlgHom.map_cfc ψ Real.sin (t • larmorH r)
    Real.continuous_sin.continuousOn hcont hHsa
  have hsin_neg : cfc Real.sin (-(t • larmorH r)) = -cfc Real.sin (t • larmorH r) := by
    rw [← cfc_comp_neg Real.sin (t • larmorH r) Real.continuous_sin.continuousOn hHsa,
      cfc_congr (fun x _ ↦ Real.sin_neg x), cfc_neg Real.sin]
  have hconj : lJ r * cfc Real.sin (t • larmorH r) * lJ r = -cfc Real.sin (t • larmorH r) := by
    simpa [ψ, hJHJ, hsin_neg] using hmap
  calc -(lJ r * cfc Real.sin (t • larmorH r))
      = -(lJ r * cfc Real.sin (t • larmorH r)) * (lJ r * lJ r) := by rw [hJsq, mul_one]
    _ = (-(lJ r * cfc Real.sin (t • larmorH r) * lJ r)) * lJ r := by noncomm_ring
    _ = cfc Real.sin (t • larmorH r) * lJ r := by rw [hconj, neg_neg]

/-- General complexified evolution formula
$\Delta_\oplus^{\hat{i} t} [x, 0] = [\cos(t H) x, 0] + [0, \sin(t H) J x]$ for
$x \in \mathscr V$. -/
theorem larmor_evol_apply_mkComplexified_zero (t : ℝ) (x : LarmorHilbert r) :
    NormedSpace.exp (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r)
        (mkComplexified (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r) x 0) =
      mkComplexified (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
        (cfc Real.cos (t • larmorH r) x) 0 +
      mkComplexified (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r) 0
        (cfc Real.sin (t • larmorH r)
          (opJ (larmorK r).starProjection (larmorL r).starProjection x)) := by
  let φ := complexOpZeroStarAlgHom (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
  have hφcont := continuous_complexOpZeroStarAlgHom (larmorK r) (larmorL r)
    (isCompl_larmorK_larmorL r)
  have hHsa := (IsSelfAdjoint.all t).smul (isSelfAdjoint_larmorH r)
  have hφH : φ (t • larmorH r) = t • larmorHPlus r := by
    rw [map_smul, larmorHPlus_eq_complexOp, complexOpZeroStarAlgHom_apply]
  have hcos : cfc Real.cos (t • larmorHPlus r) = φ (cfc Real.cos (t • larmorH r)) := by
    have h := StarAlgHom.map_cfc φ Real.cos (t • larmorH r) Real.continuous_cos.continuousOn
      hφcont hHsa (hHsa.map φ)
    rw [hφH] at h; exact h.symm
  have hsin : cfc Real.sin (t • larmorHPlus r) = φ (cfc Real.sin (t • larmorH r)) := by
    have h := StarAlgHom.map_cfc φ Real.sin (t • larmorH r) Real.continuous_sin.continuousOn
      hφcont hHsa (hHsa.map φ)
    rw [hφH] at h; exact h.symm
  rw [larmor_evol_eq_cos_add_I_sin, add_apply, smul_apply, hcos, hsin]
  have hconj : -(lJ r (cfc Real.sin (t • larmorH r) x)) =
      cfc Real.sin (t • larmorH r) (lJ r x) :=
    congrArg (fun T : LarmorHilbert r →L[ℝ] LarmorHilbert r ↦ T x) (opJ_conj_cfc_sin r t)
  congr 1 <;> refine ComplexifiedHilbert.ext ?_ ?_ <;>
    simp [φ, complexOpZeroStarAlgHom_apply, hconj]

private lemma normedSpace_exp_complex_eig {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (A : E →L[ℂ] E) (μ : ℂ) (z : E) (hz : A z = μ • z) :
    NormedSpace.exp A z = Complex.exp μ • z := by
  have hpow (n : ℕ) : (A ^ n) z = μ ^ n • z := by
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, map_smul, hz, smul_smul, pow_succ, mul_comm]
  let ev : (E →L[ℂ] E) →L[ℂ] E := ContinuousLinearMap.apply ℂ E z
  let sc : ℂ →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight z
  have hexp : NormedSpace.exp μ = ∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ • μ ^ n :=
    congrFun (NormedSpace.exp_eq_tsum ℂ) μ
  calc NormedSpace.exp A z
      = ev (∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ • A ^ n) := by
          rw [NormedSpace.exp_eq_tsum ℂ]; rfl
    _ = ∑' n : ℕ, ev ((Nat.factorial n : ℂ)⁻¹ • A ^ n) :=
          ev.map_tsum (NormedSpace.expSeries_summable' A)
    _ = ∑' n : ℕ, sc ((Nat.factorial n : ℂ)⁻¹ • μ ^ n) := tsum_congr fun n ↦ by
        change (Nat.factorial n : ℂ)⁻¹ • (A ^ n) z = ((Nat.factorial n : ℂ)⁻¹ * μ ^ n) • z
        rw [hpow n, smul_smul]
    _ = sc (∑' n : ℕ, (Nat.factorial n : ℂ)⁻¹ • μ ^ n) :=
        (sc.map_tsum (NormedSpace.expSeries_summable' μ)).symm
    _ = Complex.exp μ • z := by rw [← hexp, ← Complex.exp_eq_exp_ℂ]; rfl

private lemma real_smul_mkComplexified_zero (c : ℝ) (x : LarmorHilbert r) :
    c • lmk r x 0 = lmk r (c • x) 0 := by
  refine ComplexifiedHilbert.ext ?_ ?_ <;> simp

private lemma larmor_evol_eig_mkZero (x : LarmorHilbert r) (lam : ℝ) (hx : larmorH r x = lam • x)
    (t : ℝ) :
    NormedSpace.exp (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r) (lmk r x 0) =
      Complex.exp (Complex.I * ((lam * t : ℝ) : ℂ)) • lmk r x 0 := by
  have hHp : larmorHPlus r (lmk r x 0) = lmk r (larmorH r x) 0 := by
    rw [larmorHPlus_eq_complexOp]; refine ComplexifiedHilbert.ext ?_ ?_ <;> simp
  have heig : (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r) (lmk r x 0) =
      (Complex.I * ((lam * t : ℝ) : ℂ)) • lmk r x 0 := by
    rw [smul_apply, hHp, hx, ← real_smul_mkComplexified_zero, ← Complex.coe_smul, smul_smul,
      Complex.ofReal_mul]; congr 1; ring
  exact normedSpace_exp_complex_eig _ _ _ heig

private lemma larmor_evol_eig_cos_sin_I (x : LarmorHilbert r) (lam : ℝ)
    (hx : larmorH r x = lam • x) (t : ℝ) :
    NormedSpace.exp (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r) (lmk r x 0) =
      (Real.cos (lam * t) : ℂ) • lmk r x 0 +
        (Complex.I : ℂ) • ((Real.sin (lam * t) : ℂ) • lmk r x 0) := by
  rw [larmor_evol_eig_mkZero r x lam hx t, mul_comm Complex.I _, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, add_smul,
    mul_comm (Real.sin _ : ℂ) Complex.I, mul_smul]

private lemma larmor_evol_eig_cos_sin_J (x : LarmorHilbert r) (lam : ℝ)
    (hx : larmorH r x = lam • x) (t : ℝ) :
    NormedSpace.exp (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r) (lmk r x 0) =
      Real.cos (lam * t) • lmk r x 0 - Real.sin (lam * t) • lmk r 0 (lJ r x) := by
  have hneg (v : LarmorHilbert r) : lmk r 0 (-v) = -lmk r 0 v := by
    refine ComplexifiedHilbert.ext ?_ ?_ <;> simp
  rw [larmor_evol_eig_cos_sin_I r x lam hx t, smul_comm (Complex.I : ℂ), I_smul_mkComplexified,
    map_zero, Complex.coe_smul, Complex.coe_smul]
  dsimp only [lmk, lJ] at hneg ⊢; rw [hneg, smul_neg, sub_eq_add_neg]

/-- Time invariance of $\sigma_3$: $\Delta_\oplus^{\hat{i} t} [\sigma_3, 0] = [\sigma_3, 0]$. -/
theorem larmor_evol_sigma3 (t : ℝ) :
    NormedSpace.exp (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r)
        (mkComplexified (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
          (larmorSigma3Vec r) 0) =
      mkComplexified (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r) (larmorSigma3Vec r) 0 := by
  simpa using larmor_evol_eig_mkZero r (larmorSigma3Vec r) 0
    (by rw [(larmorH_sigma_eigenvectors r).1, zero_smul]) t

/-- Heisenberg Larmor precession for $\sigma_+$ (exponential form). -/
theorem larmor_evol_sigmaPlus_exp (t : ℝ) :
    NormedSpace.exp (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r)
        (mkComplexified (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
          (larmorSigmaPlusVec r) 0) =
      Complex.exp (Complex.I * ((larmorOmega r * t : ℝ) : ℂ)) •
        mkComplexified (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
          (larmorSigmaPlusVec r) 0 :=
  larmor_evol_eig_mkZero r _ _ (larmorH_sigma_eigenvectors r).2.1 t

/-- Heisenberg Larmor precession for $\sigma_+$ ($\cos / \hat{i}\sin$ form). -/
theorem larmor_evol_sigmaPlus_cos_sin_I (t : ℝ) :
    NormedSpace.exp (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r)
        (mkComplexified (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
          (larmorSigmaPlusVec r) 0) =
      (Real.cos (larmorOmega r * t) : ℂ) • mkComplexified (larmorK r) (larmorL r)
          (isCompl_larmorK_larmorL r) (larmorSigmaPlusVec r) 0 +
        (Complex.I : ℂ) • ((Real.sin (larmorOmega r * t) : ℂ) • mkComplexified (larmorK r)
          (larmorL r) (isCompl_larmorK_larmorL r) (larmorSigmaPlusVec r) 0) :=
  larmor_evol_eig_cos_sin_I r _ _ (larmorH_sigma_eigenvectors r).2.1 t

/-- Heisenberg Larmor precession for $\sigma_+$ (split-pair `[0, J σ₊]` form). -/
theorem larmor_evol_sigmaPlus_cos_sin_J (t : ℝ) :
    NormedSpace.exp (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r)
        (mkComplexified (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
          (larmorSigmaPlusVec r) 0) =
      Real.cos (larmorOmega r * t) • mkComplexified (larmorK r) (larmorL r)
          (isCompl_larmorK_larmorL r) (larmorSigmaPlusVec r) 0 -
        Real.sin (larmorOmega r * t) • mkComplexified (larmorK r) (larmorL r)
          (isCompl_larmorK_larmorL r) 0 (opJ (larmorK r).starProjection (larmorL r).starProjection
            (larmorSigmaPlusVec r)) :=
  larmor_evol_eig_cos_sin_J r _ _ (larmorH_sigma_eigenvectors r).2.1 t

/-- Heisenberg Larmor precession for $\sigma_-$ (exponential form). -/
theorem larmor_evol_sigmaMinus_exp (t : ℝ) :
    NormedSpace.exp (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r)
        (mkComplexified (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
          (larmorSigmaMinusVec r) 0) =
      Complex.exp (-(Complex.I * ((larmorOmega r * t : ℝ) : ℂ))) •
        mkComplexified (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
          (larmorSigmaMinusVec r) 0 := by
  simpa [neg_mul] using larmor_evol_eig_mkZero r _ _ (larmorH_sigma_eigenvectors r).2.2 t

/-- Heisenberg Larmor precession for $\sigma_-$ ($\cos / \hat{i}\sin$ form). -/
theorem larmor_evol_sigmaMinus_cos_sin_I (t : ℝ) :
    NormedSpace.exp (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r)
        (mkComplexified (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
          (larmorSigmaMinusVec r) 0) =
      (Real.cos (larmorOmega r * t) : ℂ) • mkComplexified (larmorK r) (larmorL r)
          (isCompl_larmorK_larmorL r) (larmorSigmaMinusVec r) 0 -
        (Complex.I : ℂ) • ((Real.sin (larmorOmega r * t) : ℂ) • mkComplexified (larmorK r)
          (larmorL r) (isCompl_larmorK_larmorL r) (larmorSigmaMinusVec r) 0) := by
  have h := larmor_evol_eig_cos_sin_I r _ _ (larmorH_sigma_eigenvectors r).2.2 t
  rwa [neg_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_smul, smul_neg,
    ← sub_eq_add_neg] at h

/-- Heisenberg Larmor precession for $\sigma_-$ (split-pair `[0, J σ₋]` form). -/
theorem larmor_evol_sigmaMinus_cos_sin_J (t : ℝ) :
    NormedSpace.exp (((Complex.I : ℂ) * (t : ℂ)) • larmorHPlus r)
        (mkComplexified (larmorK r) (larmorL r) (isCompl_larmorK_larmorL r)
          (larmorSigmaMinusVec r) 0) =
      Real.cos (larmorOmega r * t) • mkComplexified (larmorK r) (larmorL r)
          (isCompl_larmorK_larmorL r) (larmorSigmaMinusVec r) 0 +
        Real.sin (larmorOmega r * t) • mkComplexified (larmorK r) (larmorL r)
          (isCompl_larmorK_larmorL r) 0 (opJ (larmorK r).starProjection (larmorL r).starProjection
            (larmorSigmaMinusVec r)) := by
  have h := larmor_evol_eig_cos_sin_J r _ _ (larmorH_sigma_eigenvectors r).2.2 t
  rwa [neg_mul, Real.cos_neg, Real.sin_neg, neg_smul, sub_neg_eq_add] at h

end LarmorPrecession

end Papers.arxiv_2501_04010
