module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Grazioli, Yukuan Hu, Eric Cancès,
   "Critical point search and linear response theory for computing electronic excitation
   energies of molecular systems. Part I: General framework, application to Hartree-Fock and
   DFT", arXiv:2506.16420 (v2), https://arxiv.org/abs/2506.16420, DOI:
   https://doi.org/10.1063/5.0302841. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.Sort
public import Papers.arxiv_2506_16420.AnalyticEigenpair
public import Papers.arxiv_2506_16420.CasidaResponseGHF
public import Papers.arxiv_2506_16420.GrassmannBranchHelpers
public import Papers.arxiv_2506_16420.OrbitalFrames
public import Papers.arxiv_2506_16420.RHFFrame
public import Papers.arxiv_2506_16420.SpinlessFock
public import Papers.arxiv_2506_16420.SymplecticSimplePerturbation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Spinless FCI, CP-GHF, and LR-GHF Coincidence at First Order (Section 4.2)

Formalizes the spinless coincidence theorem stated in Section 4.2 (`LR_Kahler_v2.tex` line 809)
of Laura Grazioli, Yukuan Hu, and Eric Cancès (`arXiv:2506.16420v2`) under standard Lean axioms:
in the spinless fermionic setting (`\bigwedge(\mathbb{C}^{N_b})`) under Assumption `(H)`,
**spinless FCI**, **CP-GHF**, and **LR-GHF** all coincide at `\eta = 0` up to first order for
every single excitation `(i, a)` (`i < N \le a`), together with concrete non-vacuity witnesses.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4.2
  (line 809).

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix Filter Topology
open scoped Matrix.Norms.Frobenius MatrixOrder

/-! ### 1. Parametrized Spinless GHF Operators and Single-Excitation Shift -/

section ParametrizedSpinlessGHF

/-- Real scalar scaling `(pq|rs)_{c V} := c (pq|rs)_V` of a two-electron integral tensor. -/
def TwoElectronIntegrals.smul {Nb : ℕ} (c : ℝ) (V : TwoElectronIntegrals Nb) :
    TwoElectronIntegrals Nb where
  val p q r s := c * V p q r s
  symm_left p q r s := by rw [V.symm_left]
  symm_right p q r s := by rw [V.symm_right]
  symm_pair p q r s := by rw [V.symm_pair]

theorem TwoElectronIntegrals.smul_def {Nb : ℕ} (c : ℝ) (V : TwoElectronIntegrals Nb) :
    (TwoElectronIntegrals.smul c V).val = fun p q r s ↦ c * V p q r s := by rfl

@[simp, grind =]
theorem TwoElectronIntegrals.smul_apply {Nb : ℕ} (c : ℝ) (V : TwoElectronIntegrals Nb)
    (p q r s : Fin Nb) : (TwoElectronIntegrals.smul c V) p q r s = c * V p q r s := by rfl

theorem TwoElectronIntegrals.antisym_smul {Nb : ℕ} (c : ℝ) (V : TwoElectronIntegrals Nb)
    (p q r s : Fin Nb) :
    (TwoElectronIntegrals.smul c V).antisym p q r s = c * V.antisym p q r s := by
  simp only [TwoElectronIntegrals.antisym_apply, TwoElectronIntegrals.smul_apply]; ring

theorem TwoElectronIntegrals.transform_smul {Nb : ℕ} (c : ℝ) (V : TwoElectronIntegrals Nb)
    (Φ : Matrix (Fin Nb) (Fin Nb) ℝ) :
    (TwoElectronIntegrals.smul c V).transform Φ = TwoElectronIntegrals.smul c (V.transform Φ) := by
  ext p q r s
  simp only [TwoElectronIntegrals.transform_apply, TwoElectronIntegrals.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp]
theorem ghfTwoBodyMatrix_smul_tensor {Nb : ℕ} (c : ℝ) (V : TwoElectronIntegrals Nb)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfTwoBodyMatrix (TwoElectronIntegrals.smul c V) γ = c • ghfTwoBodyMatrix V γ := by
  ext p q
  simp only [ghfTwoBodyMatrix_apply, TwoElectronIntegrals.antisym_smul, Complex.ofReal_mul,
    Matrix.smul_apply, Complex.real_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `\eta`-parametrized spinless GHF energy functional
`E^{\mathrm{GHF}}_\eta(\gamma) = \mathrm{Re}\,\mathrm{Tr}(h\gamma) +
\frac{\eta}{2}\mathrm{Re}\,\mathrm{Tr}(G(\gamma)\gamma)`. -/
def ghfEnergyParam {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) : ℝ :=
  (h * γ).trace.re + (η / 2) * (ghfTwoBodyMatrix V γ * γ).trace.re

theorem ghfEnergyParam_def {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfEnergyParam h V η γ =
      (h * γ).trace.re + (η / 2) * (ghfTwoBodyMatrix V γ * γ).trace.re := by rfl

@[simp]
theorem ghfEnergyParam_one {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfEnergyParam h V 1 γ = ghfEnergy h V γ := by
  rw [ghfEnergyParam_def, ghfEnergy_def]

theorem ghfEnergyParam_eq_ghfEnergy_smul {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfEnergyParam h V η γ = ghfEnergy h (TwoElectronIntegrals.smul η V) γ := by
  rw [ghfEnergyParam_def, ghfEnergy_def, ghfTwoBodyMatrix_smul_tensor,
    RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul]
  ring

private theorem ghfTwoBodyMatrix_conj_orthogonal {Nb : ℕ}
    (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) (V : TwoElectronIntegrals Nb)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    let U := orthogonalToUnitary Φ
    U.1ᴴ * ghfTwoBodyMatrix V M * U.1 =
      ghfTwoBodyMatrix (V.transform Φ.1) (U.1ᴴ * M * U.1) := by
  intro U
  rw [ghfTwoBodyMatrix_def, ghfTwoBodyMatrix_def, Matrix.mul_sub, Matrix.sub_mul,
    coulombMatrix_conj_orthogonal Φ V M, exchangeMatrix_conj_orthogonal Φ V M]

theorem ghfEnergyParam_conj_orthogonal {Nb : ℕ} (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb) (η : ℝ)
    (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    let U := orthogonalToUnitary Φ
    ghfEnergyParam h V η γ =
      ghfEnergyParam (U.1ᴴ * h * U.1) (V.transform Φ.1) η (U.1ᴴ * γ * U.1) := by
  intro U
  have htr : ∀ A B : Matrix (Fin Nb) (Fin Nb) ℂ,
      (A * B).trace.re = ((U.1ᴴ * A * U.1) * (U.1ᴴ * B * U.1)).trace.re := fun A B ↦ by
    have hU1 : U.1 * U.1ᴴ = 1 :=
      (Matrix.star_eq_conjTranspose U.1) ▸ Matrix.mem_unitaryGroup_iff.1 U.2
    have hmul : (U.1ᴴ * A * U.1) * (U.1ᴴ * B * U.1) = U.1ᴴ * (A * B) * U.1 := by
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U.1 U.1ᴴ, hU1, Matrix.one_mul]
    symm; rw [hmul, Matrix.trace_mul_comm (U.1ᴴ * (A * B)) U.1, ← Matrix.mul_assoc, hU1,
      Matrix.one_mul]
  rw [ghfEnergyParam_def, ghfEnergyParam_def, htr h γ, htr (ghfTwoBodyMatrix V γ) γ,
    ghfTwoBodyMatrix_conj_orthogonal Φ V γ]

/-- `\eta`-parametrized spinless GHF Fock matrix `H_{\eta,\gamma} = h + \eta G(\gamma)`. -/
def ghfFockParam {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (η : ℝ) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) : Matrix (Fin Nb) (Fin Nb) ℂ :=
  h + η • ghfTwoBodyMatrix V γ

theorem ghfFockParam_def {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfFockParam h V η γ = h + η • ghfTwoBodyMatrix V γ := by rfl

@[simp]
theorem ghfFockParam_one {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfFockParam h V 1 γ = ghfFockMatrix h V γ := by
  rw [ghfFockParam_def, ghfFockMatrix_def, one_smul]

theorem ghfFockParam_eq_ghfFockMatrix_smul {Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (η : ℝ) (γ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    ghfFockParam h V η γ = ghfFockMatrix h (TwoElectronIntegrals.smul η V) γ := by
  rw [ghfFockParam_def, ghfFockMatrix_def, ghfTwoBodyMatrix_smul_tensor]

theorem ghfParam_critical_iff_fderiv_zero {N Nb : ℕ} {h : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hh : h.IsHermitian) (V : TwoElectronIntegrals Nb) (η : ℝ) (γ : GrassmannProjector N Nb) :
    commutator (ghfFockParam h V η γ.1) γ.1 = 0 ↔
      ∀ Q : grassmannTangentSpace γ, fderiv ℝ (ghfEnergyParam h V η) γ.1 Q.1 = 0 := by
  rw [show ghfEnergyParam h V η = ghfEnergy h (TwoElectronIntegrals.smul η V) from
      funext (ghfEnergyParam_eq_ghfEnergy_smul h V η),
    ghfFockParam_eq_ghfFockMatrix_smul]
  exact ghf_critical_iff_fderiv_zero hh (TwoElectronIntegrals.smul η V) γ

private theorem card_spinlessSingleConfig {N m Nb : ℕ} (hdim : N + m = Nb) (p : Fin N × Fin m) :
    (insert (blockSumEquiv hdim (Sum.inr p.2))
      ((occBelow N Nb).erase (blockSumEquiv hdim (Sum.inl p.1)))).card = N := by
  have hi_mem : blockSumEquiv hdim (Sum.inl p.1) ∈ occBelow N Nb := by
    rw [mem_occBelow]; change p.1.1 < N; exact p.1.2
  have ha_nmem : blockSumEquiv hdim (Sum.inr p.2) ∉
      (occBelow N Nb).erase (blockSumEquiv hdim (Sum.inl p.1)) := fun hm ↦ by
    have hlt := mem_occBelow.mp (Finset.mem_of_mem_erase hm)
    change N + p.2.1 < N at hlt; omega
  have h1N : 1 ≤ N := by have := p.1.2; omega
  rw [Finset.card_insert_of_notMem ha_nmem, Finset.card_erase_of_mem hi_mem,
    card_occBelow (by omega : N ≤ Nb), Nat.sub_add_cancel h1N]

/-- Single-excitation `N`-electron spinless configuration `p = (i, a)` (`i < N \le a`). -/
def spinlessSingleConfig {N m Nb : ℕ} (hdim : N + m = Nb) (p : Fin N × Fin m) :
    SpinlessConfig N Nb :=
  ⟨insert (blockSumEquiv hdim (Sum.inr p.2))
    ((occBelow N Nb).erase (blockSumEquiv hdim (Sum.inl p.1))),
    card_spinlessSingleConfig hdim p⟩

theorem spinlessSingleConfig_def {N m Nb : ℕ} (hdim : N + m = Nb) (p : Fin N × Fin m) :
    (spinlessSingleConfig hdim p).1 = insert (blockSumEquiv hdim (Sum.inr p.2))
      ((occBelow N Nb).erase (blockSumEquiv hdim (Sum.inl p.1))) := by rfl

/-- First-order spinless single-excitation energy shift for `p = (i, a)`:
`\sum_{j=1}^N (aa||jj) - \sum_{j=1}^N (ii||jj) + (ai||ia)`. -/
def spinlessFirstOrderShift {N m Nb : ℕ} (hdim : N + m = Nb) (V : TwoElectronIntegrals Nb)
    (p : Fin N × Fin m) : ℝ :=
  let i' := blockSumEquiv hdim (Sum.inl p.1)
  let a' := blockSumEquiv hdim (Sum.inr p.2)
  ∑ j ∈ occBelow N Nb, V.antisym a' a' j j -
    ∑ j ∈ occBelow N Nb, V.antisym i' i' j j + V.antisym a' i' i' a'

theorem spinlessFirstOrderShift_def {N m Nb : ℕ} (hdim : N + m = Nb) (V : TwoElectronIntegrals Nb)
    (p : Fin N × Fin m) :
    spinlessFirstOrderShift hdim V p =
      let i' := blockSumEquiv hdim (Sum.inl p.1)
      let a' := blockSumEquiv hdim (Sum.inr p.2)
      ∑ j ∈ occBelow N Nb, V.antisym a' a' j j -
        ∑ j ∈ occBelow N Nb, V.antisym i' i' j j + V.antisym a' i' i' a' := by rfl

private theorem sum_spinlessSingleConfig_sub_occBelow {N m Nb : ℕ} (hdim : N + m = Nb)
    (f : Fin Nb → ℝ) (p : Fin N × Fin m) :
    (∑ q ∈ (spinlessSingleConfig hdim p).1, f q) - (∑ q ∈ occBelow N Nb, f q) =
      f (blockSumEquiv hdim (Sum.inr p.2)) - f (blockSumEquiv hdim (Sum.inl p.1)) := by
  let i' := blockSumEquiv hdim (Sum.inl p.1); let a' := blockSumEquiv hdim (Sum.inr p.2)
  let O' := (occBelow N Nb).erase i'
  have hi_mem : i' ∈ occBelow N Nb := by rw [mem_occBelow]; change p.1.1 < N; exact p.1.2
  have ha_nmem : a' ∉ O' := fun hm ↦ by
    have hlt := mem_occBelow.mp (Finset.mem_of_mem_erase hm)
    change N + p.2.1 < N at hlt; omega
  rw [spinlessSingleConfig_def, Finset.sum_insert ha_nmem]
  conv_lhs => rhs; rw [← Finset.insert_erase hi_mem, Finset.sum_insert (Finset.notMem_erase i' _)]
  ring

private theorem spinlessFirstOrderShift_eq_half_sum_diff {N m Nb : ℕ} (hdim : N + m = Nb)
    (V : TwoElectronIntegrals Nb) (p : Fin N × Fin m) :
    (1 / 2 : ℝ) * (∑ κ ∈ (spinlessSingleConfig hdim p).1,
        ∑ l ∈ (spinlessSingleConfig hdim p).1, V.antisym κ κ l l) -
      (1 / 2 : ℝ) * (∑ κ ∈ occBelow N Nb, ∑ l ∈ occBelow N Nb, V.antisym κ κ l l) =
      spinlessFirstOrderShift hdim V p := by
  let i' := blockSumEquiv hdim (Sum.inl p.1); let a' := blockSumEquiv hdim (Sum.inr p.2)
  let O' := (occBelow N Nb).erase i'
  have hi_mem : i' ∈ occBelow N Nb := by rw [mem_occBelow]; change p.1.1 < N; exact p.1.2
  have ha_nmem : a' ∉ O' := fun hm ↦ by
    have hlt := mem_occBelow.mp (Finset.mem_of_mem_erase hm)
    change N + p.2.1 < N at hlt; omega
  have hdiag : ∀ (S : Finset (Fin Nb)) (x : Fin Nb), x ∉ S →
      (∑ κ ∈ insert x S, ∑ l ∈ insert x S, V.antisym κ κ l l) =
        (∑ κ ∈ S, ∑ l ∈ S, V.antisym κ κ l l) + 2 * ∑ j ∈ S, V.antisym x x j j :=
    fun S x hx ↦ by
      rw [Finset.sum_insert hx, Finset.sum_insert hx, TwoElectronIntegrals.antisym_self_same,
        zero_add]
      have hr : (∑ κ ∈ S, ∑ l ∈ insert x S, V.antisym κ κ l l) =
          (∑ κ ∈ S, V.antisym κ κ x x) + ∑ κ ∈ S, ∑ l ∈ S, V.antisym κ κ l l := by
        simp_rw [Finset.sum_insert hx, Finset.sum_add_distrib]
      rw [hr, Finset.sum_congr rfl fun j _ ↦ (V.antisym_swap_pair j j x x).symm]; ring
  have hO_eq : occBelow N Nb = insert i' O' := (Finset.insert_erase hi_mem).symm
  rw [spinlessSingleConfig_def]
  change (1 / 2 : ℝ) * (∑ κ ∈ insert a' O', ∑ l ∈ insert a' O', V.antisym κ κ l l) -
    (1 / 2 : ℝ) * (∑ κ ∈ occBelow N Nb, ∑ l ∈ occBelow N Nb, V.antisym κ κ l l) = _
  rw [hdiag O' a' ha_nmem, hO_eq, hdiag O' i' (Finset.notMem_erase i' _)]
  have haO : (∑ j ∈ insert i' O', V.antisym a' a' j j) =
      V.antisym a' a' i' i' + ∑ j ∈ O', V.antisym a' a' j j :=
    Finset.sum_insert (Finset.notMem_erase i' _)
  have hiO : (∑ j ∈ insert i' O', V.antisym i' i' j j) = ∑ j ∈ O', V.antisym i' i' j j := by
    rw [Finset.sum_insert (Finset.notMem_erase i' _), TwoElectronIntegrals.antisym_self_same,
      zero_add]
  rw [spinlessFirstOrderShift_def]; dsimp only
  rw [hO_eq, haO, hiO, V.antisym_diag_eq_neg_exchange a' i']; ring

end ParametrizedSpinlessGHF

/-! ### 2. Spinless FCI Excitation Branches -/

section SpinlessFCIBranches

/-- Analytic spinless FCI eigenstates and excitation energies under Assumption `(H)` for a general
real-Hermitian one-body matrix `h` diagonalized by `\Phi_0 \in O(N_b)`. -/
theorem spinless_fci_excitation_branches_general {N m Nb : ℕ} (hdim : N + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (Φ₀ : Matrix.orthogonalGroup (Fin Nb) ℝ) {ε₀ : Fin Nb → ℝ}
    (hH : HasNonDegenerateOrbitalSums N Nb ε₀)
    (hdiag : (orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) :
    let V' := V.transform Φ₀.1; let S₀ := spinlessGroundConfig (by omega : N ≤ Nb)
    ∃ δ > 0, ∃ (E : SpinlessConfig N Nb → ℝ → ℝ)
      (c_fci : SpinlessConfig N Nb → ℝ →
        EuclideanSpace ℂ (Fin (Fintype.card (SpinlessConfig N Nb))))
      (Ψ : SpinlessConfig N Nb → ℝ → SpinlessFockSpace Nb),
      (∀ S, AnalyticOnNhd ℝ (E S) (Metric.ball 0 δ)) ∧
      (∀ S, AnalyticOnNhd ℝ (c_fci S) (Metric.ball 0 δ)) ∧
      (∀ S, E S 0 = ∑ q ∈ S.1, ε₀ q) ∧
      (∀ S, Ψ S 0 = spinlessOrbitalTransform Φ₀.1 (spinlessDet S.1)) ∧
      (∀ S η, Ψ S η = spinlessOrbitalTransform Φ₀.1 (spinlessFciLift N Nb (c_fci S η))) ∧
      (∀ S, ∀ η ∈ Metric.ball 0 δ, spinlessInner (Ψ S η) (Ψ S η) = 1 ∧
        spinlessGeneralHamiltonian h V η (Ψ S η) = (E S η : ℂ) • Ψ S η) ∧
      (∀ p : Fin N × Fin m,
        let i' := blockSumEquiv hdim (Sum.inl p.1)
        let a' := blockSumEquiv hdim (Sum.inr p.2)
        let S₁ := spinlessSingleConfig hdim p
        E S₁ 0 - E S₀ 0 = ε₀ a' - ε₀ i' ∧
        HasDerivAt (fun η ↦ E S₁ η - E S₀ η) (spinlessFirstOrderShift hdim V' p) 0) := by
  classical
  intro V' S₀
  have hOrth : Φ₀.1 * Φ₀.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin Nb) ℝ).mp Φ₀.2
  have hDiag' : (Φ₀.1ᵀ.map Complex.ofReal) * h * (Φ₀.1.map Complex.ofReal) =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ) := by
    have hU : (orthogonalToUnitary Φ₀).1ᴴ = Φ₀.1ᵀ.map Complex.ofReal := by
      ext p q; simp [coe_orthogonalToUnitary, Matrix.conjTranspose_apply, Complex.conj_ofReal]
    rwa [hU, coe_orthogonalToUnitary] at hdiag
  let lam₀ : Fin (Fintype.card (SpinlessConfig N Nb)) → ℝ := fun k ↦
    ∑ q ∈ ((spinlessConfigEquiv N Nb).symm k).1, ε₀ q
  have hlam₀_inj : Function.Injective lam₀ := fun k₁ k₂ heq ↦
    (spinlessConfigEquiv N Nb).symm.injective (Subtype.ext
      (((hasNonDegenerateOrbitalSums_iff N Nb ε₀).mp hH).2
        ((spinlessConfigEquiv N Nb).symm k₁).2 ((spinlessConfigEquiv N Nb).symm k₂).2 heq))
  have hbr : ∀ k, ∃ δk > 0, ∃ Ek : ℝ → ℝ,
      ∃ ck : ℝ → EuclideanSpace ℂ (Fin (Fintype.card (SpinlessConfig N Nb))),
      AnalyticOnNhd ℝ Ek (Metric.ball 0 δk) ∧ AnalyticOnNhd ℝ ck (Metric.ball 0 δk) ∧
      Ek 0 = lam₀ k ∧ ck 0 = EuclideanSpace.single k 1 ∧
      (∀ η ∈ Metric.ball 0 δk, ‖ck η‖ = 1 ∧
        Matrix.toEuclideanLin (spinlessFciMatrix N ε₀ V' η) (ck η) = (Ek η : ℂ) • ck η) ∧
      ∀ H', HasDerivAt (spinlessFciMatrix N ε₀ V') H' 0 → HasDerivAt Ek (H' k k).re 0 := fun k ↦
    exists_analytic_simple_eigenpair (spinlessFciMatrix N ε₀ V')
      (analyticAt_spinlessFciMatrix N ε₀ V') (spinlessFciMatrix_isHermitian N ε₀ V') lam₀
      (spinlessFciMatrix_zero N ε₀ V') k (fun j hj ↦ hlam₀_inj.ne hj)
  choose δk hδk_pos Ek ck hEk_ana hck_ana hEk0 hck0 hEigk hDerivk using hbr
  have hne : (Finset.univ : Finset (Fin (Fintype.card (SpinlessConfig N Nb)))).Nonempty :=
    ⟨spinlessConfigEquiv N Nb S₀, Finset.mem_univ _⟩
  let δ := Finset.univ.inf' hne δk
  have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun k _ ↦ hδk_pos k
  have hδ_le : ∀ k, δ ≤ δk k := fun k ↦ Finset.inf'_le δk (Finset.mem_univ k)
  let E : SpinlessConfig N Nb → ℝ → ℝ := fun S ↦ Ek (spinlessConfigEquiv N Nb S)
  let Ψ : SpinlessConfig N Nb → ℝ → SpinlessFockSpace Nb := fun S η ↦
    spinlessOrbitalTransform Φ₀.1 (spinlessFciLift N Nb (ck (spinlessConfigEquiv N Nb S) η))
  have hd_val : ∀ S,
      HasDerivAt (E S) ((1 / 2 : ℝ) * ∑ κ ∈ S.1, ∑ l ∈ S.1, V'.antisym κ κ l l) 0 := fun S ↦ by
    have hd := hDerivk (spinlessConfigEquiv N Nb S) _ (hasDerivAt_spinlessFciMatrix N ε₀ V')
    simp only [Matrix.of_apply, spinlessFciBasis_apply,
      spinlessInner_spinlessDet_twoBody_self] at hd
    simp only [← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re] at hd
    exact hd
  refine ⟨δ, hδ, E, fun S ↦ ck (spinlessConfigEquiv N Nb S), Ψ,
    fun S ↦ (hEk_ana _).mono (Metric.ball_subset_ball (hδ_le _)),
    fun S ↦ (hck_ana _).mono (Metric.ball_subset_ball (hδ_le _)),
    fun S ↦ by simp [E, hEk0, lam₀], fun S ↦ by simp [Ψ, hck0, spinlessFciBasis_def],
    fun _ _ ↦ rfl, fun S η hη ↦ ?_, fun p ↦ ?_⟩
  · obtain ⟨hn, he⟩ := hEigk (spinlessConfigEquiv N Nb S) η (Metric.ball_subset_ball (hδ_le _) hη)
    refine ⟨(by rw [spinlessInner_spinlessOrbitalTransform Φ₀.1 hOrth,
      spinlessInner_spinlessFciLift, hn]; norm_num), ?_⟩
    have hcomm := LinearMap.congr_fun
      (spinlessGeneralHamiltonian_comp_orbitalTransform h V Φ₀.1 ε₀ η hOrth hDiag')
      (spinlessFciLift N Nb (ck (spinlessConfigEquiv N Nb S) η))
    dsimp only [Ψ]
    rw [← LinearMap.comp_apply, hcomm, LinearMap.comp_apply,
      spinlessHamiltonian_spinlessFciLift_of_eigenvector ε₀ V' η (E S η : ℂ) _ he, map_smul]
  · refine ⟨?_, ?_⟩
    · rw [show E (spinlessSingleConfig hdim p) 0 = ∑ q ∈ (spinlessSingleConfig hdim p).1, ε₀ q
          by simp [E, hEk0, lam₀],
        show E S₀ 0 = ∑ q ∈ occBelow N Nb, ε₀ q by simp [E, S₀, spinlessGroundConfig_def, hEk0,
          lam₀]]
      exact sum_spinlessSingleConfig_sub_occBelow hdim ε₀ p
    · have hsub := (hd_val (spinlessSingleConfig hdim p)).fun_sub (hd_val S₀)
      have hS₀ : S₀.1 = occBelow N Nb := congrArg Subtype.val (spinlessGroundConfig_def _)
      rw [hS₀] at hsub
      rwa [spinlessFirstOrderShift_eq_half_sum_diff] at hsub

end SpinlessFCIBranches

/-! ### 3. Spinless CP-GHF Excitation Branches -/

section SpinlessCPGHFBranches

private def ghfTwoBodyBilin {Nb : ℕ} (V : TwoElectronIntegrals Nb) :
    Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ LinearMap.toContinuousLinearMap
        { toFun := fun N ↦ (ghfTwoBodyMatrix V M * N).trace.re
          map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
          map_smul' := fun r A ↦ by
            rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul,
              Matrix.trace_smul, smul_eq_mul, RCLike.ofReal_eq_complex_ofReal,
              Complex.re_ofReal_mul, smul_eq_mul] }
      map_add' := fun M₁ M₂ ↦ by
        ext N; simp [ghfTwoBodyMatrix_add, Matrix.add_mul, Matrix.trace_add]
      map_smul' := fun r M ↦ by
        ext N
        simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        rw [ghfTwoBodyMatrix_real_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.smul_mul,
          Matrix.trace_smul, smul_eq_mul, RCLike.ofReal_eq_complex_ofReal, Complex.re_ofReal_mul] }

private theorem matConj_ghfTwoBody {Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    matConj (ghfTwoBodyMatrix V M) = ghfTwoBodyMatrix V (matConj M) := by
  ext p q; simp [matConj_def, ghfTwoBodyMatrix_apply, map_sum, Complex.conj_ofReal]

private theorem matConj_orthogonalToUnitary_conj {Nb : ℕ}
    (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) (M : Matrix (Fin Nb) (Fin Nb) ℂ) :
    matConj ((orthogonalToUnitary Φ).1 * M * star (orthogonalToUnitary Φ).1) =
      (orthogonalToUnitary Φ).1 * matConj M * star (orthogonalToUnitary Φ).1 := by
  rw [matConj_mul, matConj_mul]; congr 1
  · congr 1; ext i j; simp [matConj_def, coe_orthogonalToUnitary]
  · ext i j; simp [matConj_def, Matrix.star_apply, coe_orthogonalToUnitary]

private theorem spinless_cpGHF_single_branch {N m Nb : ℕ} (hdim : N + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (Φ₀ : Matrix.orthogonalGroup (Fin Nb) ℝ) {ε₀ : Fin Nb → ℝ}
    (hε : Function.Injective ε₀)
    (hdiag : (orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) (S : SpinlessConfig N Nb) :
    let U₀ := orthogonalToUnitary Φ₀; let V' := V.transform Φ₀.1
    ∃ γ : ℝ → GrassmannProjector N Nb, AnalyticAt ℝ (fun η ↦ (γ η).1) 0 ∧
      γ 0 = unitaryConjProj U₀ (subsetProjector S) ∧
      (∀ᶠ η in 𝓝 (0 : ℝ), matConj (γ η).1 = (γ η).1) ∧
      (∀ᶠ η in 𝓝 (0 : ℝ), commutator (ghfFockParam h V η (γ η).1) (γ η).1 = 0) ∧
      ghfEnergyParam h V 0 (γ 0).1 = ∑ q ∈ S.1, ε₀ q ∧
      HasDerivAt (fun η ↦ ghfEnergyParam h V η (γ η).1)
        ((1 / 2 : ℝ) * ∑ κ ∈ S.1, ∑ l ∈ S.1, V'.antisym κ κ l l) 0 := by
  intro U₀ V'
  obtain ⟨γ₀, hγ₀_ana, hγ₀_0, hγ₀_comm, hγ₀_real⟩ :=
    analyticAt_grassmann_branch hdim ε₀ hε (ghfTwoBodyCLM V')
      (fun _ hM ↦ by rw [ghfTwoBodyCLM_apply]; exact ghfTwoBodyMatrix_isHermitian V' hM)
      (fun M ↦ by rw [ghfTwoBodyCLM_apply, ghfTwoBodyCLM_apply, matConj_ghfTwoBody]) S
  let conjCLM : Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ U₀.1 * M * star U₀.1
        map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A ↦ by
          rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul,
            Matrix.smul_mul, ← RCLike.real_smul_eq_coe_smul (K := ℂ)] }
  let γ : ℝ → GrassmannProjector N Nb := fun η ↦ unitaryConjProj U₀ (γ₀ η)
  have hγ_ana : AnalyticAt ℝ (fun η ↦ (γ η).1) 0 := by
    have heq : (fun η ↦ (γ η).1) = fun η ↦ conjCLM (γ₀ η).1 :=
      funext fun η ↦ coe_unitaryConjProj U₀ (γ₀ η)
    rw [heq]; exact (conjCLM.analyticAt _).comp hγ₀_ana
  have hback : ∀ η, U₀.1ᴴ * (γ η).1 * U₀.1 = (γ₀ η).1 := fun η ↦ by
    rw [coe_unitaryConjProj, unitary_conjTranspose_mul_conj]
  have hreal : ∀ᶠ η in 𝓝 (0 : ℝ), matConj (γ η).1 = (γ η).1 := by
    filter_upwards [hγ₀_real] with η hη
    dsimp only [γ, U₀]; rw [coe_unitaryConjProj, matConj_orthogonalToUnitary_conj, hη]
  have hcomm : ∀ᶠ η in 𝓝 (0 : ℝ), commutator (ghfFockParam h V η (γ η).1) (γ η).1 = 0 := by
    filter_upwards [hγ₀_comm] with η hη
    have hconj : U₀.1ᴴ * commutator (ghfFockParam h V η (γ η).1) (γ η).1 * U₀.1 = 0 := by
      have hU1 : U₀.1 * U₀.1ᴴ = 1 :=
        (Matrix.star_eq_conjTranspose U₀.1) ▸ Matrix.mem_unitaryGroup_iff.1 U₀.2
      have hcmul : ∀ A B : Matrix (Fin Nb) (Fin Nb) ℂ,
          (U₀.1ᴴ * A * U₀.1) * (U₀.1ᴴ * B * U₀.1) = U₀.1ᴴ * (A * B) * U₀.1 := fun A B ↦ by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc U₀.1 U₀.1ᴴ, hU1, Matrix.one_mul]
      rw [commutator_def, Matrix.mul_sub, Matrix.sub_mul, ← hcmul, ← hcmul, ← commutator_def,
        ghfFockParam_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        hdiag, ghfTwoBodyMatrix_conj_orthogonal Φ₀ V (γ η).1, hback η,
        RCLike.real_smul_eq_coe_smul (K := ℂ)]
      simpa [ghfTwoBodyCLM_apply] using hη
    have hU1 : U₀.1 * star U₀.1 = 1 := Matrix.mem_unitaryGroup_iff.1 U₀.2
    have hkill : U₀.1 * (U₀.1ᴴ * commutator (ghfFockParam h V η (γ η).1) (γ η).1 * U₀.1) *
        star U₀.1 = commutator (ghfFockParam h V η (γ η).1) (γ η).1 := by
      simp only [Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose U₀.1]
      rw [hU1, Matrix.mul_one, ← Matrix.mul_assoc U₀.1 (star U₀.1), hU1, Matrix.one_mul]
    simpa [hkill] using congrArg (fun M ↦ U₀.1 * M * star U₀.1) hconj
  let D : Matrix (Fin Nb) (Fin Nb) ℂ := Matrix.diagonal fun p ↦ (ε₀ p : ℂ)
  have hE_eq : ∀ η, ghfEnergyParam h V η (γ η).1 = ghfEnergyParam D V' η (γ₀ η).1 := fun η ↦ by
    rw [ghfEnergyParam_conj_orthogonal Φ₀, hdiag, hback η]
  have hE0 : ghfEnergyParam h V 0 (γ 0).1 = ∑ q ∈ S.1, ε₀ q := by
    rw [hE_eq 0, hγ₀_0, ghfEnergyParam_def, zero_div, zero_mul, add_zero]
    simp [D, coe_subsetProjector, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Finset.sum_ite_mem]
  have hd1 := hasDerivAt_re_trace_diag_mul_grassmann_zero ε₀ S γ₀ hγ₀_ana.differentiableAt hγ₀_0
  let B := ghfTwoBodyBilin V'
  have hg_diff : DifferentiableAt ℝ (fun η ↦ (1 / 2 : ℝ) * B (γ₀ η).1 (γ₀ η).1) 0 :=
    ((B.hasFDerivAt_of_bilinear hγ₀_ana.differentiableAt.hasFDerivAt
      hγ₀_ana.differentiableAt.hasFDerivAt).differentiableAt).const_mul (1 / 2 : ℝ)
  have htr2 : (ghfTwoBodyMatrix V' (subsetProjector S).1 * (subsetProjector S).1).trace.re =
      ∑ κ ∈ S.1, ∑ l ∈ S.1, V'.antisym κ κ l l := by
    have hc : (ghfTwoBodyMatrix V' (subsetProjector S).1 * (subsetProjector S).1).trace =
        ∑ κ ∈ S.1, ∑ l ∈ S.1, (V'.antisym κ κ l l : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, ghfTwoBodyMatrix_apply,
        coe_subsetProjector, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
    rw [hc]; simp
  have hB : ∀ M N, B M N = (ghfTwoBodyMatrix V' M * N).trace.re := fun _ _ ↦ rfl
  have hd_eq : (fun η ↦ ghfEnergyParam h V η (γ η).1) =
      fun η ↦ (D * (γ₀ η).1).trace.re + η * ((1 / 2 : ℝ) * B (γ₀ η).1 (γ₀ η).1) :=
    funext fun η ↦ by rw [hE_eq η, ghfEnergyParam_def, hB]; ring
  refine ⟨γ, hγ_ana, congrArg (unitaryConjProj U₀) hγ₀_0, hreal, hcomm, hE0, ?_⟩
  rw [hd_eq]
  refine (hd1.fun_add ((hasDerivAt_id (0 : ℝ)).fun_mul hg_diff.hasDerivAt)).congr_deriv ?_
  rw [hB, hγ₀_0, htr2, id_eq]; ring

/-- Real-analytic spinless CP-GHF critical-point branches under Assumption `(H)` around every
configuration `S : SpinlessConfig N Nb`, coinciding with spinless FCI at `0`-th and `1`-st
order. -/
theorem spinless_cpGHF_excitation_branches_general {N m Nb : ℕ} (hdim : N + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (Φ₀ : Matrix.orthogonalGroup (Fin Nb) ℝ) {ε₀ : Fin Nb → ℝ}
    (hH : HasNonDegenerateOrbitalSums N Nb ε₀)
    (hdiag : (orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) :
    let U₀ := orthogonalToUnitary Φ₀; let V' := V.transform Φ₀.1
    let S₀ := spinlessGroundConfig (by omega : N ≤ Nb)
    ∃ δ > 0, ∃ γ : SpinlessConfig N Nb → ℝ → GrassmannProjector N Nb,
      (∀ S, AnalyticOnNhd ℝ (fun η ↦ (γ S η).1) (Metric.ball 0 δ)) ∧
      (∀ S, γ S 0 = unitaryConjProj U₀ (subsetProjector S)) ∧
      (∀ S, ∀ η ∈ Metric.ball 0 δ, matConj (γ S η).1 = (γ S η).1 ∧
        commutator (ghfFockParam h V η (γ S η).1) (γ S η).1 = 0) ∧
      (∀ S, ghfEnergyParam h V 0 (γ S 0).1 = ∑ q ∈ S.1, ε₀ q) ∧
      (∀ p : Fin N × Fin m,
        let i' := blockSumEquiv hdim (Sum.inl p.1)
        let a' := blockSumEquiv hdim (Sum.inr p.2)
        let S₁ := spinlessSingleConfig hdim p
        ghfEnergyParam h V 0 (γ S₁ 0).1 - ghfEnergyParam h V 0 (γ S₀ 0).1 = ε₀ a' - ε₀ i' ∧
        HasDerivAt (fun η ↦ ghfEnergyParam h V η (γ S₁ η).1 -
          ghfEnergyParam h V η (γ S₀ η).1) (spinlessFirstOrderShift hdim V' p) 0) := by
  intro U₀ V' S₀
  choose γ hana h0 hreal hcomm hE0 hdrv using fun S : SpinlessConfig N Nb ↦
    spinless_cpGHF_single_branch hdim h V Φ₀
      ((hasNonDegenerateOrbitalSums_iff N Nb ε₀).mp hH).1.injective hdiag S
  have hball : ∀ S, ∃ δS > 0, AnalyticOnNhd ℝ (fun η ↦ (γ S η).1) (Metric.ball 0 δS) ∧
      ∀ η ∈ Metric.ball 0 δS, matConj (γ S η).1 = (γ S η).1 ∧
        commutator (ghfFockParam h V η (γ S η).1) (γ S η).1 = 0 := fun S ↦ by
    obtain ⟨δ₁, hδ₁, ha⟩ := (hana S).exists_ball_analyticOnNhd
    obtain ⟨δ₂, hδ₂, hc⟩ := Metric.mem_nhds_iff.mp ((hreal S).and (hcomm S))
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ha.mono (Metric.ball_subset_ball (min_le_left _ _)),
      fun η hη ↦ hc (Metric.ball_subset_ball (min_le_right _ _) hη)⟩
  choose δS hδS_pos hδS_ana hδS_prop using hball
  have hne : (Finset.univ : Finset (SpinlessConfig N Nb)).Nonempty := ⟨S₀, Finset.mem_univ _⟩
  let δ := Finset.univ.inf' hne δS
  have hδ_le : ∀ S, δ ≤ δS S := fun S ↦ Finset.inf'_le δS (Finset.mem_univ S)
  refine ⟨δ, (Finset.lt_inf'_iff hne).mpr fun S _ ↦ hδS_pos S, γ,
    fun S ↦ (hδS_ana S).mono (Metric.ball_subset_ball (hδ_le S)), h0,
    fun S η hη ↦ hδS_prop S η (Metric.ball_subset_ball (hδ_le S) hη), hE0, fun p ↦ ⟨?_, ?_⟩⟩
  · rw [hE0 (spinlessSingleConfig hdim p), hE0 S₀]
    dsimp only [S₀]; rw [spinlessGroundConfig_def]
    exact sum_spinlessSingleConfig_sub_occBelow hdim ε₀ p
  · have hsub := (hdrv (spinlessSingleConfig hdim p)).fun_sub (hdrv S₀)
    have hS₀ : S₀.1 = occBelow N Nb := congrArg Subtype.val (spinlessGroundConfig_def _)
    rw [hS₀] at hsub; dsimp only [V']
    rwa [spinlessFirstOrderShift_eq_half_sum_diff] at hsub

end SpinlessCPGHFBranches

/-! ### 4. Spinless LR-GHF Excitation Branches -/

section SpinlessLRGHFBranches

private def symReCLM (Nb : ℕ) : Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ ((1 / 2 : ℂ) • (M + Mᵀ)).map Complex.re
      map_add' := fun A B ↦ by
        ext p q; simp only [Matrix.add_apply, Matrix.transpose_add, Matrix.transpose_apply,
          Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
        rw [show (1 / 2 : ℂ) * (A p q + B p q + (A q p + B q p)) =
            (1 / 2 : ℂ) * (A p q + A q p) + (1 / 2 : ℂ) * (B p q + B q p) by ring,
          Complex.add_re]
      map_smul' := fun r A ↦ by
        ext p q
        simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_smul, Matrix.add_apply,
          Complex.real_smul, smul_eq_mul, RingHom.id_apply, Matrix.transpose_apply]
        rw [show (1 / 2 : ℂ) * ((r : ℂ) * A p q + (r : ℂ) * A q p) =
            (r : ℂ) * ((1 / 2 : ℂ) * (A p q + A q p)) by ring, Complex.re_ofReal_mul] }

private theorem ofReal_re_eq_of_isHermitian_matConj {Nb : ℕ} {M : Matrix (Fin Nb) (Fin Nb) ℂ}
    (hH : M.IsHermitian) (hc : matConj M = M) : (symReCLM Nb M).map Complex.ofReal = M := by
  have hT : Mᵀ = M := by
    ext p q; have h1 := congrFun (congrFun hH.eq p) q; have h2 := congrFun (congrFun hc q) p
    simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h1
    simp only [matConj_def, Matrix.map_apply] at h2; rw [← h1, h2, Matrix.transpose_apply]
  change (((1 / 2 : ℂ) • (M + Mᵀ)).map Complex.re).map Complex.ofReal = M
  rw [hT, ← two_smul ℂ M, smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul]
  ext p q; have h2 := congrFun (congrFun hc p) q; simp only [matConj_def, Matrix.map_apply] at h2
  exact Complex.conj_eq_iff_re.mp h2

private theorem grassmannMetric_ghfHessian_tangentConjEquiv {N m Nb : ℕ} (hdim : N + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (hh : h.IsHermitian) (V₀ : TwoElectronIntegrals Nb)
    (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) (ε : Fin Nb → ℝ) (γ : GrassmannProjector N Nb)
    (hγ : γ.1 = (orthogonalToUnitary Φ).1 * (ghfAufbauProjector hdim).1 *
      star (orthogonalToUnitary Φ).1)
    (hFock : ghfFockMatrix h V₀ γ.1 = (orthogonalToUnitary Φ).1 *
      Matrix.diagonal (fun p ↦ (ε p : ℂ)) * star (orthogonalToUnitary Φ).1) :
    let U := orthogonalToUnitary Φ
    let B : Fin (N * m) ⊕ Fin (N * m) → grassmannTangentSpace γ :=
      fun idx ↦ tangentConjEquiv U hγ (ghfDarbouxVectors hdim idx)
    let Ar := Matrix.reindex finProdFinEquiv finProdFinEquiv
      (ghfCasidaA hdim ε (V₀.transform Φ.1))
    let Br := Matrix.reindex finProdFinEquiv finProdFinEquiv (ghfCasidaB hdim (V₀.transform Φ.1))
    Matrix.of (fun p q ↦ grassmannMetric γ (B p) (ghfHessian h hh V₀ γ (B q))) =
      Matrix.fromBlocks (Ar + Br) 0 0 (Ar - Br) := by
  intro U B Ar Br
  let h_loc := U.1ᴴ * h * U.1
  have hh_loc : h_loc.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hh.eq, ← Matrix.mul_assoc]
  have hU1 : U.1 * star U.1 = 1 := Matrix.mem_unitaryGroup_iff.1 U.2
  have hU2 : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.1 U.2
  have hmul_self : ∀ M : Matrix (Fin Nb) (Fin Nb) ℂ, U.1 * (U.1ᴴ * M * U.1) * star U.1 = M :=
    fun M ↦ by
      rw [← Matrix.star_eq_conjTranspose U.1]; simp only [Matrix.mul_assoc]
      rw [hU1, Matrix.mul_one, ← Matrix.mul_assoc U.1 (star U.1) M, hU1, Matrix.one_mul]
  have hcomm_conj : ∀ A B : Matrix (Fin Nb) (Fin Nb) ℂ,
      commutator (U.1 * A * star U.1) (U.1 * B * star U.1) = U.1 * commutator A B * star U.1 :=
    fun A B ↦ by
      simp only [commutator_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U.1) U.1, hU2, Matrix.one_mul,
        ← Matrix.mul_assoc (star U.1) U.1, hU2, Matrix.one_mul]
  have hV_conj : ∀ M : Matrix (Fin Nb) (Fin Nb) ℂ, ghfTwoBodyMatrix V₀ (U.1 * M * star U.1) =
      U.1 * ghfTwoBodyMatrix (V₀.transform Φ.1) M * star U.1 := fun M ↦ by
    have hc := congrArg (fun N ↦ U.1 * N * star U.1)
      (ghfTwoBodyMatrix_conj_orthogonal Φ V₀ (U.1 * M * star U.1))
    rwa [hmul_self, unitary_conjTranspose_mul_conj] at hc
  have hFock_eq : ghfFockMatrix h V₀ γ.1 =
      U.1 * ghfFockMatrix h_loc (V₀.transform Φ.1) (ghfAufbauProjector hdim).1 * star U.1 := by
    rw [ghfFockMatrix_def, ghfFockMatrix_def, hγ, hV_conj, Matrix.mul_add, Matrix.add_mul,
      hmul_self h]
  have hAufbau : ghfFockMatrix h_loc (V₀.transform Φ.1) (ghfAufbauProjector hdim).1 =
      Matrix.diagonal (fun p ↦ (ε p : ℂ)) := by
    have h1 := congrArg (fun M ↦ U.1ᴴ * M * U.1) (hFock_eq.symm.trans hFock)
    rwa [unitary_conjTranspose_mul_conj, unitary_conjTranspose_mul_conj] at h1
  have hhess : ∀ Q : grassmannTangentSpace (ghfAufbauProjector hdim),
      ghfHessian h hh V₀ γ (tangentConjEquiv U hγ Q) =
        tangentConjEquiv U hγ
          (ghfHessian h_loc hh_loc (V₀.transform Φ.1) (ghfAufbauProjector hdim) Q) := fun Q ↦ by
    ext1
    rw [coe_ghfHessian, coe_tangentConjEquiv, coe_tangentConjEquiv, coe_ghfHessian,
      Matrix.mul_add, Matrix.add_mul, hFock_eq, hγ, hcomm_conj, hcomm_conj, hV_conj,
      grassmannProj_eq_commutator, grassmannProj_eq_commutator, hγ, hcomm_conj, hcomm_conj]
  rw [← ghfHessianBlockMatrix_eq_fromBlocks hdim h_loc hh_loc (V₀.transform Φ.1) ε hAufbau]
  ext p q; simp only [Matrix.of_apply, B, hhess, grassmannMetric_tangentConjEquiv,
    ghfHessianBlockMatrix_apply]

private theorem analyticAt_ghfCasidaBlocks {N m Nb : ℕ} (hdim : N + m = Nb)
    (V : TwoElectronIntegrals Nb) {ε : ℝ → Fin Nb → ℝ} {Φ : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ}
    (hε : AnalyticAt ℝ ε 0) (hΦ : AnalyticAt ℝ Φ 0) :
    let Ar := fun η ↦ Matrix.reindex finProdFinEquiv finProdFinEquiv
      (ghfCasidaA hdim (ε η) (TwoElectronIntegrals.smul η (V.transform (Φ η))))
    let Br := fun η ↦ Matrix.reindex finProdFinEquiv finProdFinEquiv
      (ghfCasidaB hdim (TwoElectronIntegrals.smul η (V.transform (Φ η))))
    AnalyticAt ℝ (fun η ↦ Ar η + Br η) 0 ∧ AnalyticAt ℝ (fun η ↦ Ar η - Br η) 0 := by
  intro Ar Br
  have hV := analyticAt_V_transform V hΦ
  have hVa : ∀ x y z w, AnalyticAt ℝ (fun η ↦ (V.transform (Φ η)).antisym x y z w) 0 :=
    fun x y z w ↦ by
      simp only [TwoElectronIntegrals.antisym_apply]; exact (hV x y z w).sub (hV x w z y)
  have hA : AnalyticAt ℝ Ar 0 := analyticAt_matrix_iff.mpr fun k l ↦ by
    let p := finProdFinEquiv.symm k; let q := finProdFinEquiv.symm l
    let i' := blockSumEquiv hdim (Sum.inl p.1); let a' := blockSumEquiv hdim (Sum.inr p.2)
    let j' := blockSumEquiv hdim (Sum.inl q.1); let b' := blockSumEquiv hdim (Sum.inr q.2)
    simp only [Ar, Matrix.reindex_apply, Matrix.submatrix_apply, ghfCasidaA_apply,
      TwoElectronIntegrals.antisym_smul]
    have h1 := ((analyticAt_pi_iff.mp hε a').sub (analyticAt_pi_iff.mp hε i')).fun_mul
      (analyticAt_const (v := (1 : ℝ)))
    have h0 := ((analyticAt_pi_iff.mp hε a').sub (analyticAt_pi_iff.mp hε i')).fun_mul
      (analyticAt_const (v := (0 : ℝ)))
    have h2 := analyticAt_id.fun_mul (hVa a' i' j' b')
    split_ifs <;> [exact h1.fun_add h2; exact h0.fun_add h2]
  have hB : AnalyticAt ℝ Br 0 := analyticAt_matrix_iff.mpr fun k l ↦ by
    let p := finProdFinEquiv.symm k; let q := finProdFinEquiv.symm l
    let i' := blockSumEquiv hdim (Sum.inl p.1); let a' := blockSumEquiv hdim (Sum.inr p.2)
    let j' := blockSumEquiv hdim (Sum.inl q.1); let b' := blockSumEquiv hdim (Sum.inr q.2)
    simp only [Br, Matrix.reindex_apply, Matrix.submatrix_apply, ghfCasidaB_apply,
      TwoElectronIntegrals.antisym_smul]
    exact analyticAt_id.fun_mul (hVa a' i' b' j')
  exact ⟨hA.fun_add hB, hA.fun_sub hB⟩

private theorem spinless_lrGHF_of_ground_branch {N m Nb : ℕ} (hdim : N + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (Φ₀ : Matrix.orthogonalGroup (Fin Nb) ℝ) {ε₀ : Fin Nb → ℝ}
    (hH : HasNonDegenerateOrbitalSums N Nb ε₀)
    (hdiag : (orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ))
    (γ : ℝ → GrassmannProjector N Nb) (hγ_ana : AnalyticAt ℝ (fun η ↦ (γ η).1) 0)
    (hγ_0 : γ 0 = unitaryConjProj (orthogonalToUnitary Φ₀)
      (subsetProjector (spinlessGroundConfig (by omega : N ≤ Nb))))
    (hγ_real : ∀ᶠ η in 𝓝 (0 : ℝ), matConj (γ η).1 = (γ η).1)
    (hγ_comm : ∀ᶠ η in 𝓝 (0 : ℝ), commutator (ghfFockParam h V η (γ η).1) (γ η).1 = 0) :
    let hh := isHermitian_of_orthogonalToUnitary_diag hdiag; let V' := V.transform Φ₀.1
    let σ := Tuple.sort fun idx : Fin (N * m) ↦
      let p := finProdFinEquiv.symm idx
      ε₀ (blockSumEquiv hdim (Sum.inr p.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p.1))
    ∃ δ > 0, ∃ (ε : ℝ → Fin Nb → ℝ) (Φ : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ)
      (freq : ℝ → Fin (N * m) → ℝ),
      AnalyticOnNhd ℝ ε (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ Φ (Metric.ball 0 δ) ∧
      ε 0 = ε₀ ∧ Φ 0 = Φ₀.1 ∧
      (∀ η ∈ Metric.ball 0 δ, ∃ hΦ : Φ η ∈ Matrix.orthogonalGroup (Fin Nb) ℝ,
        ∃ hγ : (γ η).1 = (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 *
            (ghfAufbauProjector hdim).1 * star (orthogonalToUnitary ⟨Φ η, hΦ⟩).1,
        let U := orthogonalToUnitary ⟨Φ η, hΦ⟩
        let Vη := TwoElectronIntegrals.smul η (V.transform (Φ η))
        let B : Fin (N * m) ⊕ Fin (N * m) → grassmannTangentSpace (γ η) :=
          fun idx ↦ tangentConjEquiv U hγ (ghfDarbouxVectors hdim idx)
        let Ar := Matrix.reindex finProdFinEquiv finProdFinEquiv (ghfCasidaA hdim (ε η) Vη)
        let Br := Matrix.reindex finProdFinEquiv finProdFinEquiv (ghfCasidaB hdim Vη)
        StrictMono (ε η) ∧ matConj (γ η).1 = (γ η).1 ∧
        ghfFockParam h V η (γ η).1 =
          U.1 * Matrix.diagonal (fun q ↦ (ε η q : ℂ)) * star U.1 ∧
        commutator (ghfFockParam h V η (γ η).1) (γ η).1 = 0 ∧
        Orthonormal ℝ B ∧ Submodule.span ℝ (Set.range B) = ⊤ ∧
        Matrix.of (fun p q ↦ grassmannMetric (γ η) (B p)
            (ghfHessian h hh (TwoElectronIntegrals.smul η V) (γ η) (B q))) =
          Matrix.fromBlocks (Ar + Br) 0 0 (Ar - Br)) ∧
      (∀ᶠ η in 𝓝 (0 : ℝ),
        let Vη := TwoElectronIntegrals.smul η (V.transform (Φ η))
        let Ar := Matrix.reindex finProdFinEquiv finProdFinEquiv (ghfCasidaA hdim (ε η) Vη)
        let Br := Matrix.reindex finProdFinEquiv finProdFinEquiv (ghfCasidaB hdim Vη)
        ∃ hM : (Matrix.fromBlocks (Ar + Br) 0 0 (Ar - Br)).PosDef,
          freq η = hM.symplecticEigenvalues) ∧
      (∀ q : Fin Nb,
        HasDerivAt (fun η ↦ ε η q) (∑ j ∈ occBelow N Nb, V'.antisym q q j j) 0) ∧
      (∀ p : Fin N × Fin m,
        freq 0 (σ.symm (finProdFinEquiv p)) =
          ε₀ (blockSumEquiv hdim (Sum.inr p.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p.1)) ∧
        HasDerivAt (fun η ↦ freq η (σ.symm (finProdFinEquiv p)))
          (spinlessFirstOrderShift hdim V' p) 0) := by
  intro hh V' σ
  have hhc : matConj h = h := matConj_eq_self_of_orthogonalToUnitary_diag hdiag
  let Hc : ℝ → Matrix (Fin Nb) (Fin Nb) ℂ := fun η ↦ ghfFockParam h V η (γ η).1
  let H_real : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ := fun η ↦ symReCLM Nb (Hc η)
  have hH_symm : ∀ η, (H_real η)ᵀ = H_real η := fun η ↦ by
    ext p q; dsimp [H_real, symReCLM]; simp [add_comm]
  have hG_ana : AnalyticAt ℝ (fun η ↦ ghfTwoBodyMatrix V (γ η).1) 0 := by
    rw [show (fun η ↦ ghfTwoBodyMatrix V (γ η).1) = fun η ↦ ghfTwoBodyCLM V (γ η).1 from
      funext fun η ↦ (ghfTwoBodyCLM_apply V _).symm]
    exact ((ghfTwoBodyCLM V).analyticAt _).comp hγ_ana
  have hH_ana : AnalyticAt ℝ H_real 0 :=
    ((symReCLM Nb).analyticAt _).comp (analyticAt_const.add (analyticAt_id.smul hG_ana))
  have hHc_real : ∀ᶠ η in 𝓝 (0 : ℝ), (H_real η).map Complex.ofReal = Hc η := by
    filter_upwards [hγ_real] with η hη
    have hconj : matConj (Hc η) = Hc η := by
      have hh0 : ∀ p q, (starRingEnd ℂ) (h p q) = h p q := fun p q ↦ by
        have := congrFun (congrFun hhc p) q; rwa [matConj_def, Matrix.map_apply] at this
      have hg0 : ∀ p q, (starRingEnd ℂ) (ghfTwoBodyMatrix V (γ η).1 p q) =
          ghfTwoBodyMatrix V (γ η).1 p q := fun p q ↦ by
        have := congrFun (congrFun ((matConj_ghfTwoBody V (γ η).1).trans (by rw [hη])) p) q
        rwa [matConj_def, Matrix.map_apply] at this
      ext p q; simp only [Hc, ghfFockParam_def, matConj_def, Matrix.map_apply, Matrix.add_apply,
        Matrix.smul_apply, Complex.real_smul, map_add, map_mul, Complex.conj_ofReal, hh0, hg0]
    exact ofReal_re_eq_of_isHermitian_matConj
      (hh.add (isHermitian_real_smul η (ghfTwoBodyMatrix_isHermitian V (γ η).isHermitian))) hconj
  have hH0 : Φ₀.1ᵀ * H_real 0 * Φ₀.1 = Matrix.diagonal ε₀ := by
    have hre : (H_real 0).map Complex.ofReal = h := by
      simpa [Hc, ghfFockParam_def] using hHc_real.self_of_nhds
    have hl : ((orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1).map Complex.re =
        Φ₀.1ᵀ * H_real 0 * Φ₀.1 := by
      conv_lhs => rw [← hre]
      ext p q; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, coe_orthogonalToUnitary,
        ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    have hd := congrArg (fun M : Matrix (Fin Nb) (Fin Nb) ℂ ↦ M.map Complex.re) hdiag
    rw [hl] at hd
    refine hd.trans (by ext p q; by_cases hpq : p = q <;> simp [hpq])
  obtain ⟨δb, hδb, ε, Φ, hε_ana, hΦ_ana, hε0, hΦ0, hΦ_props, hDeriv⟩ :=
    exists_analytic_realSymm_eigenbasis H_real hH_ana hH_symm Φ₀.1
      ((Matrix.mem_orthogonalGroup_iff (Fin Nb) ℝ).mp Φ₀.2) ε₀ hH0
      ((hasNonDegenerateOrbitalSums_iff N Nb ε₀).mp hH).1
  have hγ_near := commute_projector_eq_diag_of_near hdim H_real Φ₀.1 ε Φ
    ((hΦ_ana 0 (Metric.mem_ball_self hδb)).continuousAt) hΦ0
    (Metric.eventually_nhds_iff.mpr ⟨δb, hδb, fun η hη ↦ (hΦ_props η hη).1⟩)
    (Metric.eventually_nhds_iff.mpr ⟨δb, hδb, fun η hη ↦ (hΦ_props η hη).2.1⟩)
    (Metric.eventually_nhds_iff.mpr ⟨δb, hδb, fun η hη ↦ (hΦ_props η hη).2.2⟩)
    (fun η ↦ (γ η).1) hγ_ana.continuousAt (.of_forall fun η ↦ (γ η).mul_self)
    (by filter_upwards [hHc_real, hγ_comm] with η hr hc
        rw [commutator_def, sub_eq_zero] at hc; rwa [hr])
    (by rw [hγ_0, coe_unitaryConjProj, coe_orthogonalToUnitary, spinlessGroundConfig_def,
          subsetProjector_occBelow hdim, coe_ghfAufbauProjector]
        congr 1; ext p q; simp [Matrix.star_apply, RCLike.star_def])
  let D : Matrix (Fin Nb) (Fin Nb) ℂ := ghfTwoBodyMatrix V (γ 0).1
  have hHc_deriv : HasDerivAt Hc D 0 := hasDerivAt_matrix_iff.mpr fun p q ↦ by
    have dc1 : HasDerivAt (fun η : ℝ ↦ (η : ℂ)) 1 0 := by
      have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id (0 : ℝ))
      rw [Complex.ofRealCLM_apply, Complex.ofReal_one] at h1; exact h1
    have dg := (analyticAt_matrix_iff.mp hG_ana p q).differentiableAt.hasDerivAt
    simpa [Hc, D, ghfFockParam_def, Complex.real_smul] using
      (hasDerivAt_const (0 : ℝ) (h p q)).fun_add (dc1.fun_mul dg)
  let H' : Matrix (Fin Nb) (Fin Nb) ℝ := symReCLM Nb D
  have hHd_real : HasDerivAt H_real H' 0 := hasDerivAt_matrix_iff.mpr fun p q ↦ by
    have hh2 := ((hasDerivAt_matrix_iff.mp hHc_deriv p q).fun_add
      (hasDerivAt_matrix_iff.mp hHc_deriv q p)).const_mul (1 / 2 : ℂ)
    have h12 : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by push_cast; rfl
    simpa [H_real, H', symReCLM, Function.comp_def, Complex.reCLM_apply, h12,
      Complex.re_ofReal_mul, Complex.add_re, mul_add] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hh2
  have hε_deriv : ∀ q : Fin Nb,
      HasDerivAt (fun η ↦ ε η q) (∑ j ∈ occBelow N Nb, V'.antisym q q j j) 0 := fun q ↦ by
    have hH'_c : H'.map Complex.ofReal = D := ofReal_re_eq_of_isHermitian_matConj
      (ghfTwoBodyMatrix_isHermitian V (γ 0).isHermitian)
      ((matConj_ghfTwoBody V (γ 0).1).trans (by rw [hγ_real.self_of_nhds]))
    have hconj : ((Φ₀.1ᵀ * H' * Φ₀.1) q q : ℂ) =
        ((orthogonalToUnitary Φ₀).1ᴴ * D * (orthogonalToUnitary Φ₀).1) q q := by
      rw [← hH'_c]; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, coe_orthogonalToUnitary]
    have hGeq : (orthogonalToUnitary Φ₀).1ᴴ * D * (orthogonalToUnitary Φ₀).1 =
        ghfTwoBodyMatrix V' (subsetProjector (spinlessGroundConfig (by omega : N ≤ Nb))).1 := by
      dsimp only [D, V']; rw [ghfTwoBodyMatrix_conj_orthogonal Φ₀ V (γ 0).1, hγ_0,
        coe_unitaryConjProj, unitary_conjTranspose_mul_conj]
    have hent : ghfTwoBodyMatrix V'
          (subsetProjector (spinlessGroundConfig (by omega : N ≤ Nb))).1 q q =
        ((∑ j ∈ occBelow N Nb, V'.antisym q q j j : ℝ) : ℂ) := by
      rw [spinlessGroundConfig_def]
      simp only [ghfTwoBodyMatrix_apply, coe_subsetProjector, Matrix.diagonal_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.sum_ite_mem, Finset.univ_inter, Complex.ofReal_sum]
    rw [hGeq, hent, Complex.ofReal_inj] at hconj
    exact hconj ▸ hDeriv q H' hHd_real
  let ω₀ : Fin (N * m) → ℝ := fun idx ↦
    let p := finProdFinEquiv.symm idx
    ε₀ (blockSumEquiv hdim (Sum.inr p.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p.1))
  have hω₀_pos : ∀ idx, 0 < ω₀ idx := fun idx ↦
    hH.single_gap_pos
      (by change (finProdFinEquiv.symm idx).1.1 < N; exact (finProdFinEquiv.symm idx).1.2)
      (by change N ≤ N + (finProdFinEquiv.symm idx).2.1; omega)
  have hω₀_inj : Function.Injective ω₀ := fun idx₁ idx₂ heq ↦ by
    have hgap := hH.single_gap_injective (by omega : N ≤ Nb)
      (by change (finProdFinEquiv.symm idx₁).1.1 < N; exact (finProdFinEquiv.symm idx₁).1.2)
      (by change N ≤ N + (finProdFinEquiv.symm idx₁).2.1; omega)
      (by change (finProdFinEquiv.symm idx₂).1.1 < N; exact (finProdFinEquiv.symm idx₂).1.2)
      (by change N ≤ N + (finProdFinEquiv.symm idx₂).2.1; omega) heq
    exact finProdFinEquiv.symm.injective (Prod.ext
      (Sum.inl.inj ((blockSumEquiv hdim).injective hgap.1))
      (Sum.inr.inj ((blockSumEquiv hdim).injective hgap.2)))
  let Ar : ℝ → Matrix (Fin (N * m)) (Fin (N * m)) ℝ := fun η ↦
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (ghfCasidaA hdim (ε η) (TwoElectronIntegrals.smul η (V.transform (Φ η))))
  let Br : ℝ → Matrix (Fin (N * m)) (Fin (N * m)) ℝ := fun η ↦
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (ghfCasidaB hdim (TwoElectronIntegrals.smul η (V.transform (Φ η))))
  let Ap : ℝ → Matrix (Fin (N * m)) (Fin (N * m)) ℝ := fun η ↦ Ar η + Br η
  let Am : ℝ → Matrix (Fin (N * m)) (Fin (N * m)) ℝ := fun η ↦ Ar η - Br η
  have hε0_ana := hε_ana 0 (Metric.mem_ball_self hδb)
  have hΦ0_ana := hΦ_ana 0 (Metric.mem_ball_self hδb)
  obtain ⟨hAp_ana, hAm_ana⟩ := analyticAt_ghfCasidaBlocks hdim V hε0_ana hΦ0_ana
  have hSym : ∀ η, (Ar η)ᵀ = Ar η ∧ (Br η)ᵀ = Br η := fun η ↦
    ⟨by ext k l
        simp only [Ar, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [← Matrix.transpose_apply (ghfCasidaA _ _ _), ghfCasidaA_transpose],
     by ext k l
        simp only [Br, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
        rw [← Matrix.transpose_apply (ghfCasidaB _ _), ghfCasidaB_transpose]⟩
  obtain ⟨freq, hfreq_eq, hpos_ev, hfreq_deriv⟩ :=
    symplecticEigenvalues_nondegenerate_hasDerivAt ω₀ hω₀_pos hω₀_inj Ap Am hAp_ana hAm_ana
      (.of_forall fun η ↦ by dsimp [Ap]; rw [Matrix.transpose_add, (hSym η).1, (hSym η).2])
      (.of_forall fun η ↦ by dsimp [Am]; rw [Matrix.transpose_sub, (hSym η).1, (hSym η).2])
      (by ext k l
          simp only [Ap, Ar, Br, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            ghfCasidaA_apply, ghfCasidaB_apply, TwoElectronIntegrals.antisym_smul, zero_mul,
            add_zero, hε0, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (finProdFinEquiv.symm.injective (Prod.ext h1.1 h1.2)) h2
          · subst h2; exact absurd ⟨rfl, rfl⟩ h1
          · rfl)
      (by ext k l
          simp only [Am, Ar, Br, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
            ghfCasidaA_apply, ghfCasidaB_apply, TwoElectronIntegrals.antisym_smul, zero_mul,
            add_zero, sub_zero, hε0, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero]
          split_ifs with h1 h2 h2
          · rfl
          · exact absurd (finProdFinEquiv.symm.injective (Prod.ext h1.1 h1.2)) h2
          · subst h2; exact absurd ⟨rfl, rfl⟩ h1
          · rfl)
  obtain ⟨δ_ev, hδ_ev, h_ball_ev⟩ :=
    Metric.mem_nhds_iff.mp (hγ_real.and (hγ_comm.and (hγ_near.and hHc_real)))
  let δ := min δb δ_ev
  refine ⟨δ, lt_min hδb hδ_ev, ε, Φ, freq,
    hε_ana.mono (Metric.ball_subset_ball (min_le_left _ _)),
    hΦ_ana.mono (Metric.ball_subset_ball (min_le_left _ _)), hε0, hΦ0,
    fun η hη ↦ ?_, hpos_ev.and hfreq_eq |>.mono fun η ⟨hp, he⟩ ↦ ⟨hp, he hp⟩, hε_deriv,
    fun p ↦ ?_⟩
  · obtain ⟨hPo, hPd, hStrict⟩ := hΦ_props η (Metric.ball_subset_ball (min_le_left _ _) hη)
    obtain ⟨hrealη, hcommη, hnearη, hHcη⟩ :=
      h_ball_ev (Metric.ball_subset_ball (min_le_right _ _) hη)
    have hΦ_mem : Φ η ∈ Matrix.orthogonalGroup (Fin Nb) ℝ :=
      (Matrix.mem_orthogonalGroup_iff (Fin Nb) ℝ).mpr hPo
    let Φg : Matrix.orthogonalGroup (Fin Nb) ℝ := ⟨Φ η, hΦ_mem⟩
    have hstar : (orthogonalToUnitary Φg).1 = (Φ η).map Complex.ofReal ∧
        star (orthogonalToUnitary Φg).1 = (Φ η)ᵀ.map Complex.ofReal :=
      ⟨coe_orthogonalToUnitary Φg, by
        ext r s; simp [Φg, coe_orthogonalToUnitary, Matrix.star_apply, Complex.conj_ofReal]⟩
    have hγ' : (γ η).1 = (orthogonalToUnitary Φg).1 * (ghfAufbauProjector hdim).1 *
        star (orthogonalToUnitary Φg).1 := by
      rw [hstar.2, hstar.1, coe_ghfAufbauProjector]; exact hnearη
    have hFock' : ghfFockMatrix h (TwoElectronIntegrals.smul η V) (γ η).1 =
        (orthogonalToUnitary Φg).1 * Matrix.diagonal (fun q ↦ (ε η q : ℂ)) *
          star (orthogonalToUnitary Φg).1 := by
      have hmm : ∀ A B : Matrix (Fin Nb) (Fin Nb) ℝ,
          (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := fun A B ↦ by
        ext r s; simp [Matrix.mul_apply]
      have hPhiT : (Φ η).map Complex.ofReal * (Φ η)ᵀ.map Complex.ofReal = 1 := by
        rw [← hmm, hPo]; ext r s; by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs]
      have hPd_c : ((Φ η)ᵀ * H_real η * Φ η).map Complex.ofReal =
          Matrix.diagonal fun q ↦ (ε η q : ℂ) := by
        rw [hPd]; ext r s; by_cases hrs : r = s <;> simp [hrs]
      rw [← ghfFockParam_eq_ghfFockMatrix_smul]; change Hc η = _
      rw [← hHcη, hstar.2, hstar.1, ← hPd_c]
      calc (H_real η).map Complex.ofReal
          = ((Φ η).map Complex.ofReal * (Φ η)ᵀ.map Complex.ofReal) *
              (H_real η).map Complex.ofReal *
              ((Φ η).map Complex.ofReal * (Φ η)ᵀ.map Complex.ofReal) := by
              rw [hPhiT, Matrix.one_mul, Matrix.mul_one]
        _ = (Φ η).map Complex.ofReal * ((Φ η)ᵀ * H_real η * Φ η).map Complex.ofReal *
              (Φ η)ᵀ.map Complex.ofReal := by simp only [hmm, Matrix.mul_assoc]
    let e := tangentConjEquiv (orthogonalToUnitary Φg) hγ'
    refine ⟨hΦ_mem, hγ', hStrict, hrealη,
      (ghfFockParam_eq_ghfFockMatrix_smul h V η (γ η).1).trans hFock', hcommη, ?_, ?_, ?_⟩
    · rw [orthonormal_iff_ite]; intro x y
      simpa only [inner_grassmannTangentSpace_eq, grassmannMetric_tangentConjEquiv] using
        orthonormal_iff_ite.mp (orthonormal_ghfDarbouxVectors hdim) x y
    · have hrng : Set.range (fun idx ↦ e (ghfDarbouxVectors hdim idx)) =
          (e : _ →ₗ[ℝ] _) '' Set.range (ghfDarbouxVectors hdim) := by
        ext y; simp only [Set.mem_image, Set.mem_range]
        exact ⟨fun ⟨idx, h⟩ ↦ ⟨_, ⟨idx, rfl⟩, h⟩, fun ⟨_, ⟨idx, rfl⟩, h⟩ ↦ ⟨idx, h⟩⟩
      rw [hrng, ← Submodule.map_span, span_ghfDarbouxVectors, Submodule.map_top, LinearEquiv.range]
    · simpa only [TwoElectronIntegrals.transform_smul] using
        grassmannMetric_ghfHessian_tangentConjEquiv hdim h hh (TwoElectronIntegrals.smul η V) Φg
          (ε η) (γ η) hγ' hFock'
  · obtain ⟨h0, hdrv⟩ := hfreq_deriv (finProdFinEquiv p)
    have hp' : finProdFinEquiv.symm (finProdFinEquiv p) = p := finProdFinEquiv.symm_apply_apply p
    let i' := blockSumEquiv hdim (Sum.inl p.1); let a' := blockSumEquiv hdim (Sum.inr p.2)
    have hV := analyticAt_V_transform V hΦ0_ana
    have hdV : ∀ x y z w, HasDerivAt (fun η ↦ η * (V.transform (Φ η)).antisym x y z w)
        (V'.antisym x y z w) 0 := fun x y z w ↦ by
      have hana : AnalyticAt ℝ (fun η ↦ (V.transform (Φ η)).antisym x y z w) 0 := by
        simp only [TwoElectronIntegrals.antisym_apply]; exact (hV x y z w).sub (hV x w z y)
      simpa [hΦ0, V'] using (hasDerivAt_id (0 : ℝ)).fun_mul hana.differentiableAt.hasDerivAt
    have hdAp : HasDerivAt (fun η ↦ Ap η (finProdFinEquiv p) (finProdFinEquiv p))
        (spinlessFirstOrderShift hdim V' p + V'.antisym a' i' a' i') 0 := by
      have heq : (fun η ↦ Ap η (finProdFinEquiv p) (finProdFinEquiv p)) = fun η ↦
          (ε η a' - ε η i') + (η * (V.transform (Φ η)).antisym a' i' i' a' +
            η * (V.transform (Φ η)).antisym a' i' a' i') := by
        ext η
        simp only [Ap, Ar, Br, Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          hp', ghfCasidaA_apply, ghfCasidaB_apply, TwoElectronIntegrals.antisym_smul, and_self,
          ↓reduceIte, mul_one]
        ring
      rw [heq]
      exact (((hε_deriv a').fun_sub (hε_deriv i')).fun_add
        ((hdV a' i' i' a').fun_add (hdV a' i' a' i'))).congr_deriv
        (by rw [spinlessFirstOrderShift_def]; dsimp only [V']; ring)
    have hdAm : HasDerivAt (fun η ↦ Am η (finProdFinEquiv p) (finProdFinEquiv p))
        (spinlessFirstOrderShift hdim V' p - V'.antisym a' i' a' i') 0 := by
      have heq : (fun η ↦ Am η (finProdFinEquiv p) (finProdFinEquiv p)) = fun η ↦
          (ε η a' - ε η i') + (η * (V.transform (Φ η)).antisym a' i' i' a' -
            η * (V.transform (Φ η)).antisym a' i' a' i') := by
        ext η
        simp only [Am, Ar, Br, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
          hp', ghfCasidaA_apply, ghfCasidaB_apply, TwoElectronIntegrals.antisym_smul, and_self,
          ↓reduceIte, mul_one]
        ring
      rw [heq]
      exact (((hε_deriv a').fun_sub (hε_deriv i')).fun_add
        ((hdV a' i' i' a').fun_sub (hdV a' i' a' i'))).congr_deriv
        (by rw [spinlessFirstOrderShift_def]; dsimp only [V']; ring)
    have ha1 : deriv Ap 0 (finProdFinEquiv p) (finProdFinEquiv p) =
        deriv (fun η ↦ Ap η (finProdFinEquiv p) (finProdFinEquiv p)) 0 :=
      (hasDerivAt_matrix_iff.mp hAp_ana.differentiableAt.hasDerivAt _ _).deriv.symm
    have ha2 : deriv Am 0 (finProdFinEquiv p) (finProdFinEquiv p) =
        deriv (fun η ↦ Am η (finProdFinEquiv p) (finProdFinEquiv p)) 0 :=
      (hasDerivAt_matrix_iff.mp hAm_ana.differentiableAt.hasDerivAt _ _).deriv.symm
    rw [ha1, ha2, hdAp.deriv, hdAm.deriv] at hdrv
    refine ⟨by rw [h0]; dsimp only [ω₀]; rw [hp'], ?_⟩
    simpa only [show ((spinlessFirstOrderShift hdim V' p + V'.antisym a' i' a' i') +
      (spinlessFirstOrderShift hdim V' p - V'.antisym a' i' a' i')) / 2 =
      spinlessFirstOrderShift hdim V' p by ring] using hdrv

/-- Linear-response spinless GHF (`LR-GHF`): along the analytic spinless ground-state MO frame
`(Φ(η), ε(η))`, the GHF Hessian block-diagonalizes into `fromBlocks (A + B) 0 0 (A - B)` whose
symplectic eigenvalues match the spinless FCI and CP-GHF excitation energies at `0`-th and `1`-st
order (`LR_Kahler_v2.tex` Section 4.2, line 809). -/
theorem spinless_lrGHF_excitation_branches_general {N m Nb : ℕ} (hdim : N + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (Φ₀ : Matrix.orthogonalGroup (Fin Nb) ℝ) {ε₀ : Fin Nb → ℝ}
    (hH : HasNonDegenerateOrbitalSums N Nb ε₀)
    (hdiag : (orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) :
    let hh := isHermitian_of_orthogonalToUnitary_diag hdiag; let V' := V.transform Φ₀.1
    let σ := Tuple.sort fun idx : Fin (N * m) ↦
      let p := finProdFinEquiv.symm idx
      ε₀ (blockSumEquiv hdim (Sum.inr p.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p.1))
    ∃ δ > 0, ∃ (γ : ℝ → GrassmannProjector N Nb) (ε : ℝ → Fin Nb → ℝ)
      (Φ : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ) (freq : ℝ → Fin (N * m) → ℝ),
      AnalyticOnNhd ℝ (fun η ↦ (γ η).1) (Metric.ball 0 δ) ∧
      AnalyticOnNhd ℝ ε (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ Φ (Metric.ball 0 δ) ∧
      γ 0 = unitaryConjProj (orthogonalToUnitary Φ₀)
        (subsetProjector (spinlessGroundConfig (by omega : N ≤ Nb))) ∧
      ε 0 = ε₀ ∧ Φ 0 = Φ₀.1 ∧
      (∀ η ∈ Metric.ball 0 δ, ∃ hΦ : Φ η ∈ Matrix.orthogonalGroup (Fin Nb) ℝ,
        ∃ hγ : (γ η).1 = (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 *
            (ghfAufbauProjector hdim).1 * star (orthogonalToUnitary ⟨Φ η, hΦ⟩).1,
        let B : Fin (N * m) ⊕ Fin (N * m) → grassmannTangentSpace (γ η) :=
          fun idx ↦ tangentConjEquiv (orthogonalToUnitary ⟨Φ η, hΦ⟩) hγ
            (ghfDarbouxVectors hdim idx)
        let Ar := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaA hdim (ε η) (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        let Br := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaB hdim (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        StrictMono (ε η) ∧ matConj (γ η).1 = (γ η).1 ∧
        ghfFockParam h V η (γ η).1 = (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 *
          Matrix.diagonal (fun q ↦ (ε η q : ℂ)) * star (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 ∧
        commutator (ghfFockParam h V η (γ η).1) (γ η).1 = 0 ∧
        Orthonormal ℝ B ∧ Submodule.span ℝ (Set.range B) = ⊤ ∧
        Matrix.of (fun p q ↦ grassmannMetric (γ η) (B p)
            (ghfHessian h hh (TwoElectronIntegrals.smul η V) (γ η) (B q))) =
          Matrix.fromBlocks (Ar + Br) 0 0 (Ar - Br)) ∧
      (∀ᶠ η in 𝓝 (0 : ℝ),
        let Ar := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaA hdim (ε η) (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        let Br := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaB hdim (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        ∃ hM : (Matrix.fromBlocks (Ar + Br) 0 0 (Ar - Br)).PosDef,
          freq η = hM.symplecticEigenvalues) ∧
      (∀ q : Fin Nb, HasDerivAt (fun η ↦ ε η q)
        (∑ j ∈ occBelow N Nb, V'.antisym q q j j) 0) ∧
      (∀ p : Fin N × Fin m,
        let i' := blockSumEquiv hdim (Sum.inl p.1)
        let a' := blockSumEquiv hdim (Sum.inr p.2)
        freq 0 (σ.symm (finProdFinEquiv p)) = ε₀ a' - ε₀ i' ∧
        HasDerivAt (fun η ↦ freq η (σ.symm (finProdFinEquiv p)))
          (spinlessFirstOrderShift hdim V' p) 0) := by
  obtain ⟨γ, hana, h0, hreal, hcomm, _, _⟩ :=
    spinless_cpGHF_single_branch hdim h V Φ₀
      ((hasNonDegenerateOrbitalSums_iff N Nb ε₀).mp hH).1.injective hdiag
      (spinlessGroundConfig (by omega : N ≤ Nb))
  obtain ⟨δ₁, hδ₁, hγ_ball⟩ := hana.exists_ball_analyticOnNhd
  obtain ⟨δ₂, hδ₂, ε, Φ, freq, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    spinless_lrGHF_of_ground_branch hdim h V Φ₀ hH hdiag γ hana h0 hreal hcomm
  exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, γ, ε, Φ, freq,
    hγ_ball.mono (Metric.ball_subset_ball (min_le_left _ _)),
    h1.mono (Metric.ball_subset_ball (min_le_right _ _)),
    h2.mono (Metric.ball_subset_ball (min_le_right _ _)), h0, h3, h4,
    fun η hη ↦ h5 η (Metric.ball_subset_ball (min_le_right _ _) hη), h6, h7, h8⟩

end SpinlessLRGHFBranches

/-! ### 5. Spinless FCI = CP-GHF = LR-GHF Coincidence and Concrete Witnesses -/

section CoincidenceAndWitnesses

/-- **Spinless FCI = CP-GHF = LR-GHF at first order** (`LR_Kahler_v2.tex`, Section 4.2 line 809):
under Assumption `(H)` for a general real-Hermitian one-body matrix `h` diagonalized by
`\Phi_0 \in O(N_b)`, the excitation energies produced by spinless FCI, CP-GHF, and LR-GHF (computed
around the same ground-state branch `\gamma_{\mathrm{cp}}(S_0)`) coincide at `\eta = 0` up to
first order for every single excitation `(i, a)` (`i < N \le a`). -/
theorem spinless_fci_cpGHF_lrGHF_coincide_general {N m Nb : ℕ} (hdim : N + m = Nb)
    (h : Matrix (Fin Nb) (Fin Nb) ℂ) (V : TwoElectronIntegrals Nb)
    (Φ₀ : Matrix.orthogonalGroup (Fin Nb) ℝ) {ε₀ : Fin Nb → ℝ}
    (hH : HasNonDegenerateOrbitalSums N Nb ε₀)
    (hdiag : (orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) :
    let hh := isHermitian_of_orthogonalToUnitary_diag hdiag
    let V' := V.transform Φ₀.1; let S₀ := spinlessGroundConfig (by omega : N ≤ Nb)
    let σ := Tuple.sort fun idx : Fin (N * m) ↦
      let p := finProdFinEquiv.symm idx
      ε₀ (blockSumEquiv hdim (Sum.inr p.2)) - ε₀ (blockSumEquiv hdim (Sum.inl p.1))
    ∃ δ > 0, ∃ (E_fci : SpinlessConfig N Nb → ℝ → ℝ)
      (c_fci : SpinlessConfig N Nb → ℝ →
        EuclideanSpace ℂ (Fin (Fintype.card (SpinlessConfig N Nb))))
      (Ψ_fci : SpinlessConfig N Nb → ℝ → SpinlessFockSpace Nb)
      (γ_cp : SpinlessConfig N Nb → ℝ → GrassmannProjector N Nb)
      (ε : ℝ → Fin Nb → ℝ) (Φ : ℝ → Matrix (Fin Nb) (Fin Nb) ℝ)
      (ω_lr : ℝ → Fin (N * m) → ℝ),
      (∀ S, AnalyticOnNhd ℝ (E_fci S) (Metric.ball 0 δ) ∧
        AnalyticOnNhd ℝ (c_fci S) (Metric.ball 0 δ) ∧
        AnalyticOnNhd ℝ (fun η ↦ (γ_cp S η).1) (Metric.ball 0 δ)) ∧
      AnalyticOnNhd ℝ ε (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ Φ (Metric.ball 0 δ) ∧
      (∀ S, Ψ_fci S 0 = spinlessOrbitalTransform Φ₀.1 (spinlessDet S.1) ∧
        γ_cp S 0 = unitaryConjProj (orthogonalToUnitary Φ₀) (subsetProjector S)) ∧
      (∀ S η, Ψ_fci S η = spinlessOrbitalTransform Φ₀.1 (spinlessFciLift N Nb (c_fci S η))) ∧
      ε 0 = ε₀ ∧ Φ 0 = Φ₀.1 ∧
      (∀ S, ∀ η ∈ Metric.ball 0 δ, spinlessInner (Ψ_fci S η) (Ψ_fci S η) = 1 ∧
        spinlessGeneralHamiltonian h V η (Ψ_fci S η) = (E_fci S η : ℂ) • Ψ_fci S η ∧
        matConj (γ_cp S η).1 = (γ_cp S η).1 ∧
        commutator (ghfFockParam h V η (γ_cp S η).1) (γ_cp S η).1 = 0) ∧
      (∀ η ∈ Metric.ball 0 δ, ∃ hΦ : Φ η ∈ Matrix.orthogonalGroup (Fin Nb) ℝ,
        ∃ hγ : (γ_cp S₀ η).1 = (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 *
            (ghfAufbauProjector hdim).1 * star (orthogonalToUnitary ⟨Φ η, hΦ⟩).1,
        let B : Fin (N * m) ⊕ Fin (N * m) → grassmannTangentSpace (γ_cp S₀ η) :=
          fun idx ↦ tangentConjEquiv (orthogonalToUnitary ⟨Φ η, hΦ⟩) hγ
            (ghfDarbouxVectors hdim idx)
        let Ar := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaA hdim (ε η) (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        let Br := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaB hdim (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        StrictMono (ε η) ∧
        ghfFockParam h V η (γ_cp S₀ η).1 = (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 *
          Matrix.diagonal (fun q ↦ (ε η q : ℂ)) * star (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 ∧
        Orthonormal ℝ B ∧ Submodule.span ℝ (Set.range B) = ⊤ ∧
        Matrix.of (fun p q ↦ grassmannMetric (γ_cp S₀ η) (B p)
            (ghfHessian h hh (TwoElectronIntegrals.smul η V) (γ_cp S₀ η) (B q))) =
          Matrix.fromBlocks (Ar + Br) 0 0 (Ar - Br)) ∧
      (∀ᶠ η in 𝓝 (0 : ℝ),
        let Ar := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaA hdim (ε η) (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        let Br := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaB hdim (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        ∃ hM : (Matrix.fromBlocks (Ar + Br) 0 0 (Ar - Br)).PosDef,
          ω_lr η = hM.symplecticEigenvalues) ∧
      (∀ q : Fin Nb, HasDerivAt (fun η ↦ ε η q)
        (∑ j ∈ occBelow N Nb, V'.antisym q q j j) 0) ∧
      (∀ p : Fin N × Fin m,
        let i' := blockSumEquiv hdim (Sum.inl p.1)
        let a' := blockSumEquiv hdim (Sum.inr p.2)
        let S₁ := spinlessSingleConfig hdim p; let idx := σ.symm (finProdFinEquiv p)
        let ω_fci : ℝ → ℝ := fun η ↦ E_fci S₁ η - E_fci S₀ η
        let ω_cp : ℝ → ℝ := fun η ↦
          ghfEnergyParam h V η (γ_cp S₁ η).1 - ghfEnergyParam h V η (γ_cp S₀ η).1
        ω_fci 0 = ε₀ a' - ε₀ i' ∧ ω_cp 0 = ε₀ a' - ε₀ i' ∧ ω_lr 0 idx = ε₀ a' - ε₀ i' ∧
        HasDerivAt ω_fci (spinlessFirstOrderShift hdim V' p) 0 ∧
        HasDerivAt ω_cp (spinlessFirstOrderShift hdim V' p) 0 ∧
        HasDerivAt (fun η ↦ ω_lr η idx) (spinlessFirstOrderShift hdim V' p) 0) := by
  intro hh V' S₀ σ
  obtain ⟨δf, hδf, E_fci, c_fci, Ψ_fci, hana_fci, hana_cfci, _, hΨ0_fci, hΨlift_fci, heig_fci,
      hfci_exc⟩ :=
    spinless_fci_excitation_branches_general hdim h V Φ₀ hH hdiag
  obtain ⟨δc, hδc, γ_cp, hana_cp, h0_cp, hprop_cp, _, hcp_exc⟩ :=
    spinless_cpGHF_excitation_branches_general hdim h V Φ₀ hH hdiag
  obtain ⟨δl, hδl, ε, Φ, ω_lr, hana_ε, hana_Φ, hε0, hΦ0, hlr_ball, hlr_symp, hε_drv, hlr_exc⟩ :=
    spinless_lrGHF_of_ground_branch hdim h V Φ₀ hH hdiag (γ_cp S₀)
      (hana_cp S₀ 0 (Metric.mem_ball_self hδc)) (h0_cp S₀)
      (Metric.eventually_nhds_iff.mpr ⟨δc, hδc, fun η hη ↦ (hprop_cp S₀ η hη).1⟩)
      (Metric.eventually_nhds_iff.mpr ⟨δc, hδc, fun η hη ↦ (hprop_cp S₀ η hη).2⟩)
  refine ⟨min δf (min δc δl), lt_min hδf (lt_min hδc hδl), E_fci, c_fci, Ψ_fci, γ_cp, ε, Φ, ω_lr,
    fun S ↦ ⟨(hana_fci S).mono (Metric.ball_subset_ball (min_le_left _ _)),
      (hana_cfci S).mono (Metric.ball_subset_ball (min_le_left _ _)),
      (hana_cp S).mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)))⟩,
    hana_ε.mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))),
    hana_Φ.mono (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _))),
    fun S ↦ ⟨hΨ0_fci S, h0_cp S⟩, hΨlift_fci, hε0, hΦ0, fun S η hη ↦ ?_, fun η hη ↦ ?_, hlr_symp,
    hε_drv, fun p ↦ ?_⟩
  · obtain ⟨hin, heig⟩ := heig_fci S η (Metric.ball_subset_ball (min_le_left _ _) hη)
    obtain ⟨hre, hcm⟩ :=
      hprop_cp S η (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hη)
    exact ⟨hin, heig, hre, hcm⟩
  · obtain ⟨hΦ, hγ, hStrict, _, hFock, _, hOrthB, hSpanB, hHessB⟩ :=
      hlr_ball η (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hη)
    exact ⟨hΦ, hγ, hStrict, hFock, hOrthB, hSpanB, hHessB⟩
  · obtain ⟨hf0, hf1⟩ := hfci_exc p; obtain ⟨hc0, hc1⟩ := hcp_exc p
    obtain ⟨hl0, hl1⟩ := hlr_exc p; exact ⟨hf0, hc0, hl0, hf1, hc1, hl1⟩

private theorem unitaryConjProj_orthogonalToUnitary_one {N Nb : ℕ} (P : GrassmannProjector N Nb) :
    unitaryConjProj (orthogonalToUnitary (1 : Matrix.orthogonalGroup (Fin Nb) ℝ)) P = P := by
  have h1 : (orthogonalToUnitary (1 : Matrix.orthogonalGroup (Fin Nb) ℝ)).1 = 1 := by
    ext r s; by_cases hrs : r = s <;> simp [coe_orthogonalToUnitary, Matrix.one_apply, hrs]
  exact Subtype.ext (by simp only [coe_unitaryConjProj, h1, star_one, Matrix.one_mul,
    Matrix.mul_one])

/-- Concrete `N = 1, m = 1, N_b = 2` non-vacuity witness using `h = diag(1, 2)` and
`ghfWitnessV`: all three methods coincide with `0`-th order excitation energy `1 ≠ 0` and
`1`-st order shift `0` (while `ε₁'(0) = (11||00) = -(10||01)`). -/
theorem spinless_coincidence_witness :
    let h : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(1 : ℂ), (2 : ℂ)]
    let hh : h.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun i ↦
      match i with
      | ⟨0, _⟩ => by simp [IsSelfAdjoint]
      | ⟨1, _⟩ => by simp [IsSelfAdjoint]
    let V := ghfWitnessV
    let S₀ := spinlessGroundConfig (by omega : 1 ≤ 2)
    let S₁ := spinlessSingleConfig (rfl : 1 + 1 = 2) (0, 0)
    ∃ δ > 0, ∃ (E_fci : SpinlessConfig 1 2 → ℝ → ℝ)
      (c_fci : SpinlessConfig 1 2 → ℝ →
        EuclideanSpace ℂ (Fin (Fintype.card (SpinlessConfig 1 2))))
      (Ψ_fci : SpinlessConfig 1 2 → ℝ → SpinlessFockSpace 2)
      (γ_cp : SpinlessConfig 1 2 → ℝ → GrassmannProjector 1 2)
      (ε : ℝ → Fin 2 → ℝ) (Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ)
      (ω_lr : ℝ → Fin (1 * 1) → ℝ),
      (∀ S, AnalyticOnNhd ℝ (E_fci S) (Metric.ball 0 δ) ∧
        AnalyticOnNhd ℝ (c_fci S) (Metric.ball 0 δ) ∧
        AnalyticOnNhd ℝ (fun η ↦ (γ_cp S η).1) (Metric.ball 0 δ)) ∧
      AnalyticOnNhd ℝ ε (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ Φ (Metric.ball 0 δ) ∧
      (∀ S, Ψ_fci S 0 = spinlessDet S.1 ∧ γ_cp S 0 = subsetProjector S) ∧
      (∀ S η, Ψ_fci S η = spinlessFciLift 1 2 (c_fci S η)) ∧
      ε 0 = ![1, 2] ∧ Φ 0 = 1 ∧
      (∀ S, ∀ η ∈ Metric.ball 0 δ, spinlessInner (Ψ_fci S η) (Ψ_fci S η) = 1 ∧
        spinlessGeneralHamiltonian h V η (Ψ_fci S η) = (E_fci S η : ℂ) • Ψ_fci S η ∧
        matConj (γ_cp S η).1 = (γ_cp S η).1 ∧
        commutator (ghfFockParam h V η (γ_cp S η).1) (γ_cp S η).1 = 0) ∧
      (∀ η ∈ Metric.ball 0 δ, ∃ hΦ : Φ η ∈ Matrix.orthogonalGroup (Fin 2) ℝ,
        ∃ hγ : (γ_cp S₀ η).1 = (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 *
            (ghfAufbauProjector (rfl : 1 + 1 = 2)).1 * star (orthogonalToUnitary ⟨Φ η, hΦ⟩).1,
        let U := orthogonalToUnitary ⟨Φ η, hΦ⟩
        let B : Fin (1 * 1) ⊕ Fin (1 * 1) → grassmannTangentSpace (γ_cp S₀ η) :=
          fun idx ↦ tangentConjEquiv U hγ (ghfDarbouxVectors (rfl : 1 + 1 = 2) idx)
        let Ar := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaA (rfl : 1 + 1 = 2) (ε η) (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        let Br := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaB (rfl : 1 + 1 = 2) (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        StrictMono (ε η) ∧
        ghfFockParam h V η (γ_cp S₀ η).1 =
          U.1 * Matrix.diagonal (fun q ↦ (ε η q : ℂ)) * star U.1 ∧
        Orthonormal ℝ B ∧ Submodule.span ℝ (Set.range B) = ⊤ ∧
        Matrix.of (fun p q ↦ grassmannMetric (γ_cp S₀ η) (B p)
            (ghfHessian h hh (TwoElectronIntegrals.smul η V) (γ_cp S₀ η) (B q))) =
          Matrix.fromBlocks (Ar + Br) 0 0 (Ar - Br)) ∧
      (∀ᶠ η in 𝓝 (0 : ℝ),
        let Ar := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaA (rfl : 1 + 1 = 2) (ε η) (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        let Br := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaB (rfl : 1 + 1 = 2) (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        ∃ hM : (Matrix.fromBlocks (Ar + Br) 0 0 (Ar - Br)).PosDef,
          ω_lr η = hM.symplecticEigenvalues) ∧
      E_fci S₁ 0 - E_fci S₀ 0 = 1 ∧
      ghfEnergyParam h V 0 (γ_cp S₁ 0).1 - ghfEnergyParam h V 0 (γ_cp S₀ 0).1 = 1 ∧
      ω_lr 0 0 = 1 ∧
      HasDerivAt (fun η ↦ E_fci S₁ η - E_fci S₀ η) 0 0 ∧
      HasDerivAt (fun η ↦ ghfEnergyParam h V η (γ_cp S₁ η).1 -
        ghfEnergyParam h V η (γ_cp S₀ η).1) 0 0 ∧
      HasDerivAt (fun η ↦ ω_lr η 0) 0 0 ∧
      HasDerivAt (fun η ↦ ε η 1) (-V.antisym 1 0 0 1) 0 := by
  intro h hh V S₀ S₁
  let ε₀ : Fin 2 → ℝ := ![1, 2]; let Φ₀ : Matrix.orthogonalGroup (Fin 2) ℝ := 1
  have hH : HasNonDegenerateOrbitalSums 1 2 ε₀ := by
    rw [hasNonDegenerateOrbitalSums_iff]
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [ε₀],
      fun s₁ s₂ hs₁ hs₂ hsum ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs₁; obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hs₂
    simp only [Finset.sum_singleton] at hsum; fin_cases a <;> fin_cases b <;> simp_all [ε₀]
  have hdiag : (orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ) := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [Φ₀, coe_orthogonalToUnitary, h, ε₀]
  obtain ⟨δ, hδ, E_fci, c_fci, Ψ_fci, γ_cp, ε, Φ, ω_lr, hana_S, hana_ε, hana_Φ, h0_S, hlift_S,
      hε0, hΦ0, hball_S, hlr_ball, hlr_symp, hε_drv, hexc⟩ :=
    spinless_fci_cpGHF_lrGHF_coincide_general (rfl : 1 + 1 = 2) h V Φ₀ hH hdiag
  obtain ⟨hf0, hc0, hl0, hf1, hc1, hl1⟩ := hexc (0, 0)
  have hocc : occBelow 1 2 = {0} := by ext k; fin_cases k <;> simp [occBelow_def]
  have hshift : spinlessFirstOrderShift (rfl : 1 + 1 = 2) (V.transform Φ₀.1) (0, 0) = 0 := by
    rw [spinlessFirstOrderShift_def, show Φ₀.1 = 1 from rfl, TwoElectronIntegrals.transform_one,
      hocc, show (blockSumEquiv (rfl : 1 + 1 = 2)) (Sum.inl (0 : Fin 1)) = 0 from rfl,
      show (blockSumEquiv (rfl : 1 + 1 = 2)) (Sum.inr (0 : Fin 1)) = 1 from rfl]
    dsimp only; rw [Finset.sum_singleton, Finset.sum_singleton,
      TwoElectronIntegrals.antisym_self_same, V.antisym_diag_eq_neg_exchange]
    change -V.antisym 1 0 0 1 - 0 + V.antisym 1 0 0 1 = 0; ring
  have hε1 : (∑ j ∈ occBelow 1 2, (V.transform Φ₀.1).antisym 1 1 j j) = -V.antisym 1 0 0 1 := by
    rw [show Φ₀.1 = 1 from rfl, TwoElectronIntegrals.transform_one, hocc, Finset.sum_singleton]
    exact V.antisym_diag_eq_neg_exchange 1 0
  rw [hshift] at hf1 hc1 hl1
  rw [show (blockSumEquiv (rfl : 1 + 1 = 2)) (Sum.inl (0 : Fin 1)) = 0 from rfl,
    show (blockSumEquiv (rfl : 1 + 1 = 2)) (Sum.inr (0 : Fin 1)) = 1 from rfl] at hf0 hc0 hl0
  have hl0' : ω_lr 0 0 = ε₀ 1 - ε₀ 0 := by convert hl0; exact Fin.ext (by omega)
  have hl1' : HasDerivAt (fun η ↦ ω_lr η 0) 0 0 := by convert hl1; exact Fin.ext (by omega)
  exact ⟨δ, hδ, E_fci, c_fci, Ψ_fci, γ_cp, ε, Φ, ω_lr, hana_S, hana_ε, hana_Φ,
    fun S ↦ ⟨by
        have h1 := (h0_S S).1
        rwa [show Φ₀.1 = 1 from rfl, spinlessOrbitalTransform_one, LinearMap.id_apply] at h1,
      by
        have h2 := (h0_S S).2
        rwa [show Φ₀ = 1 from rfl, unitaryConjProj_orthogonalToUnitary_one] at h2⟩,
    fun S η ↦ by
      have h1 := hlift_S S η
      rwa [show Φ₀.1 = 1 from rfl, spinlessOrbitalTransform_one, LinearMap.id_apply] at h1,
    hε0, hΦ0, hball_S, hlr_ball, hlr_symp, by norm_num [ε₀] at hf0; exact hf0,
    by norm_num [ε₀] at hc0; exact hc0, by norm_num [ε₀] at hl0'; exact hl0', hf1, hc1, hl1',
    by have h1 := hε_drv 1; rwa [hε1] at h1⟩

/-- Concrete interacting two-electron tensor on `N_b = 3` orbitals (`(00|22) = (22|00) = 1`). -/
def spinlessTwoElecWitnessV : TwoElectronIntegrals 3 where
  val p q r s :=
    if (p == 0 && q == 0 && r == 2 && s == 2) || (p == 2 && q == 2 && r == 0 && s == 0) then 1
    else 0
  symm_left p q r s := by congr 1; revert p q r s; decide
  symm_right p q r s := by congr 1; revert p q r s; decide
  symm_pair p q r s := by congr 1; revert p q r s; decide

@[simp]
theorem spinlessTwoElecWitnessV_apply (p q r s : Fin 3) :
    spinlessTwoElecWitnessV p q r s =
      if (p == 0 && q == 0 && r == 2 && s == 2) || (p == 2 && q == 2 && r == 0 && s == 0) then 1
      else 0 := by rfl

/-- Concrete `N = 2, m = 1, N_b = 3` witness exhibiting non-vanishing `0`-th (`2 ≠ 0`) and
`1`-st (`1 ≠ 0`) order excitation shifts jointly across spinless FCI, CP-GHF, and LR-GHF. -/
theorem spinless_coincidence_witness_two_electron :
    let h : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![(1 : ℂ), 2, 4]
    let hh : h.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun i ↦
      match i with
      | ⟨0, _⟩ => by simp [IsSelfAdjoint]
      | ⟨1, _⟩ => by simp [IsSelfAdjoint]
      | ⟨2, _⟩ => by simp [IsSelfAdjoint]
    let V := spinlessTwoElecWitnessV
    let S₀ := spinlessGroundConfig (by omega : 2 ≤ 3)
    let S₁ := spinlessSingleConfig (rfl : 2 + 1 = 3) ((1 : Fin 2), (0 : Fin 1))
    ∃ δ > 0, ∃ (E_fci : SpinlessConfig 2 3 → ℝ → ℝ)
      (c_fci : SpinlessConfig 2 3 → ℝ →
        EuclideanSpace ℂ (Fin (Fintype.card (SpinlessConfig 2 3))))
      (Ψ_fci : SpinlessConfig 2 3 → ℝ → SpinlessFockSpace 3)
      (γ_cp : SpinlessConfig 2 3 → ℝ → GrassmannProjector 2 3)
      (ε : ℝ → Fin 3 → ℝ) (Φ : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
      (ω_lr : ℝ → Fin (2 * 1) → ℝ) (idx : Fin (2 * 1)),
      (∀ S, AnalyticOnNhd ℝ (E_fci S) (Metric.ball 0 δ) ∧
        AnalyticOnNhd ℝ (c_fci S) (Metric.ball 0 δ) ∧
        AnalyticOnNhd ℝ (fun η ↦ (γ_cp S η).1) (Metric.ball 0 δ)) ∧
      AnalyticOnNhd ℝ ε (Metric.ball 0 δ) ∧ AnalyticOnNhd ℝ Φ (Metric.ball 0 δ) ∧
      (∀ S, Ψ_fci S 0 = spinlessDet S.1 ∧ γ_cp S 0 = subsetProjector S) ∧
      (∀ S η, Ψ_fci S η = spinlessFciLift 2 3 (c_fci S η)) ∧
      ε 0 = ![1, 2, 4] ∧ Φ 0 = 1 ∧
      (∀ S, ∀ η ∈ Metric.ball 0 δ, spinlessInner (Ψ_fci S η) (Ψ_fci S η) = 1 ∧
        spinlessGeneralHamiltonian h V η (Ψ_fci S η) = (E_fci S η : ℂ) • Ψ_fci S η ∧
        matConj (γ_cp S η).1 = (γ_cp S η).1 ∧
        commutator (ghfFockParam h V η (γ_cp S η).1) (γ_cp S η).1 = 0) ∧
      (∀ η ∈ Metric.ball 0 δ, ∃ hΦ : Φ η ∈ Matrix.orthogonalGroup (Fin 3) ℝ,
        ∃ hγ : (γ_cp S₀ η).1 = (orthogonalToUnitary ⟨Φ η, hΦ⟩).1 *
            (ghfAufbauProjector (rfl : 2 + 1 = 3)).1 * star (orthogonalToUnitary ⟨Φ η, hΦ⟩).1,
        let U := orthogonalToUnitary ⟨Φ η, hΦ⟩
        let Vη := TwoElectronIntegrals.smul η V
        let B : Fin (2 * 1) ⊕ Fin (2 * 1) → grassmannTangentSpace (γ_cp S₀ η) :=
          fun idx ↦ tangentConjEquiv U hγ (ghfDarbouxVectors (rfl : 2 + 1 = 3) idx)
        let Ar := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaA (rfl : 2 + 1 = 3) (ε η) (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        let Br := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaB (rfl : 2 + 1 = 3) (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        StrictMono (ε η) ∧
        ghfFockParam h V η (γ_cp S₀ η).1 =
          U.1 * Matrix.diagonal (fun q ↦ (ε η q : ℂ)) * star U.1 ∧
        Orthonormal ℝ B ∧ Submodule.span ℝ (Set.range B) = ⊤ ∧
        Matrix.of (fun p q ↦ grassmannMetric (γ_cp S₀ η) (B p)
            (ghfHessian h hh Vη (γ_cp S₀ η) (B q))) =
          Matrix.fromBlocks (Ar + Br) 0 0 (Ar - Br)) ∧
      (∀ᶠ η in 𝓝 (0 : ℝ),
        let Ar := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaA (rfl : 2 + 1 = 3) (ε η) (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        let Br := Matrix.reindex finProdFinEquiv finProdFinEquiv
          (ghfCasidaB (rfl : 2 + 1 = 3) (TwoElectronIntegrals.smul η (V.transform (Φ η))))
        ∃ hM : (Matrix.fromBlocks (Ar + Br) 0 0 (Ar - Br)).PosDef,
          ω_lr η = hM.symplecticEigenvalues) ∧
      E_fci S₁ 0 - E_fci S₀ 0 = 2 ∧
      ghfEnergyParam h V 0 (γ_cp S₁ 0).1 - ghfEnergyParam h V 0 (γ_cp S₀ 0).1 = 2 ∧
      ω_lr 0 idx = 2 ∧
      HasDerivAt (fun η ↦ E_fci S₁ η - E_fci S₀ η) 1 0 ∧
      HasDerivAt (fun η ↦ ghfEnergyParam h V η (γ_cp S₁ η).1 -
        ghfEnergyParam h V η (γ_cp S₀ η).1) 1 0 ∧
      HasDerivAt (fun η ↦ ω_lr η idx) 1 0 := by
  intro h hh V S₀ S₁
  let ε₀ : Fin 3 → ℝ := ![1, 2, 4]; let Φ₀ : Matrix.orthogonalGroup (Fin 3) ℝ := 1
  have hH : HasNonDegenerateOrbitalSums 2 3 ε₀ := by
    rw [hasNonDegenerateOrbitalSums_iff]
    refine ⟨fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all [ε₀]; norm_num,
      fun s₁ s₂ hs₁ hs₂ hsum ↦ ?_⟩
    have hcard : ∀ s : Finset (Fin 3), s.card = 2 → s = {0, 1} ∨ s = {0, 2} ∨ s = {1, 2} := by
      decide
    rcases hcard s₁ hs₁ with rfl | rfl | rfl <;> rcases hcard s₂ hs₂ with rfl | rfl | rfl <;>
      simp_all [ε₀] <;> norm_num at hsum
  have hdiag : (orthogonalToUnitary Φ₀).1ᴴ * h * (orthogonalToUnitary Φ₀).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ) := by
    ext p q; fin_cases p <;> fin_cases q <;> simp [Φ₀, coe_orthogonalToUnitary, h, ε₀]
  obtain ⟨δ, hδ, E_fci, c_fci, Ψ_fci, γ_cp, ε, Φ, ω_lr, hana_S, hana_ε, hana_Φ, h0_S, hlift_S,
      hε0, hΦ0, hball_S, hlr_ball, hlr_symp, _, hexc⟩ :=
    spinless_fci_cpGHF_lrGHF_coincide_general (rfl : 2 + 1 = 3) h V Φ₀ hH hdiag
  obtain ⟨hf0, hc0, hl0, hf1, hc1, hl1⟩ := hexc ((1 : Fin 2), (0 : Fin 1))
  have hocc : occBelow 2 3 = {0, 1} := by ext k; fin_cases k <;> simp [occBelow_def]
  have hshift : spinlessFirstOrderShift (rfl : 2 + 1 = 3) (V.transform Φ₀.1) (1, 0) = 1 := by
    rw [spinlessFirstOrderShift_def, show Φ₀.1 = 1 from rfl, TwoElectronIntegrals.transform_one,
      hocc, show (blockSumEquiv (rfl : 2 + 1 = 3)) (Sum.inl (1 : Fin 2)) = 1 from rfl,
      show (blockSumEquiv (rfl : 2 + 1 = 3)) (Sum.inr (0 : Fin 1)) = 2 from rfl]
    simp [V, TwoElectronIntegrals.antisym_apply]
  rw [hshift] at hf1 hc1 hl1
  rw [show (blockSumEquiv (rfl : 2 + 1 = 3)) (Sum.inl (1 : Fin 2)) = 1 from rfl,
    show (blockSumEquiv (rfl : 2 + 1 = 3)) (Sum.inr (0 : Fin 1)) = 2 from rfl] at hf0 hc0 hl0
  exact ⟨δ, hδ, E_fci, c_fci, Ψ_fci, γ_cp, ε, Φ, ω_lr, _, hana_S, hana_ε, hana_Φ,
    fun S ↦ ⟨by
        have h1 := (h0_S S).1
        rwa [show Φ₀.1 = 1 from rfl, spinlessOrbitalTransform_one, LinearMap.id_apply] at h1,
      by
        have h2 := (h0_S S).2
        rwa [show Φ₀ = 1 from rfl, unitaryConjProj_orthogonalToUnitary_one] at h2⟩,
    fun S η ↦ by
      have h1 := hlift_S S η
      rwa [show Φ₀.1 = 1 from rfl, spinlessOrbitalTransform_one, LinearMap.id_apply] at h1,
    hε0, hΦ0, hball_S, hlr_ball, hlr_symp, by norm_num [ε₀] at hf0 ⊢; exact hf0,
    by norm_num [ε₀] at hc0 ⊢; exact hc0, by norm_num [ε₀] at hl0 ⊢; exact hl0, hf1, hc1, hl1⟩

end CoincidenceAndWitnesses

end Papers.arxiv_2506_16420
