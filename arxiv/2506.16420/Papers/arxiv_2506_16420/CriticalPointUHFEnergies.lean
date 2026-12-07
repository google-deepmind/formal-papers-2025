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
public import Papers.arxiv_2506_16420.CriticalPointUHFBranches
public import Papers.arxiv_2506_16420.FockExcitation
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# CP-UHF Excitation Energies, Perturbative Expansions, and Errata Counterexamples

Formalizes the remainder of Section 4.2 (`CP-UHF` excitation energies and first-order
HOMO–LUMO shift, lines 772–795) and Appendix A.2 (lines 1055–1079) of Laura Grazioli, Yukuan Hu,
and Eric Cancès (`arXiv:2506.16420v2`) under standard Lean axioms, together with concrete
`Np = 1, Nb = 2` counterexamples to four typographical errata in lines 783, 1059, 1067, and
1070–1072.

## Source correspondence

* `LR_Kahler_v2.tex` (`arXiv:2506.16420v2`), Section 4.2
  (Eqs. `eq:CP_HF` and `eqn:UHF CP excitation energy first order`, lines 772–795) and
  Appendix A.2 (lines 1055–1079).

## Formalization Notes

See `README.md` (`## Formalization Notes`) and Section 3 below
(`erratum_line783_union_double_excitation`, `erratum_line1059_ground_trace_N`,
`erratum_line1067_virtual_index_range`, and `erratum_lines1070_1072_trace_limit_Np`).
-/

public section
noncomputable section
namespace Papers.arxiv_2506_16420

open Complex Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

/-! ### 1. CP-UHF Excitation Energy Functional and Envelope Derivative -/

section CPExcitationEnergies

/-- CP-UHF excitation energy
`\omega^{\mathrm{CP-UHF}}_c(\eta) = E^{\mathrm{UHF}}_\eta(\gamma_c(\eta)) -`
`E^{\mathrm{UHF}}_\eta(\gamma_{\mathrm{gs}}(\eta))` (`LR_Kahler_v2.tex`, Eq. `eq:CP_HF`, line 774).
-/
def cpUHFExcitationEnergy {Np Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (hNb : Np ≤ Nb)
    (γα γβ : SzZeroConfig Np Nb → ℝ → GrassmannProjector Np Nb)
    (c : SzZeroConfig Np Nb) (η : ℝ) : ℝ :=
  uhfEnergy h V η (γα c η).1 (γβ c η).1 -
    uhfEnergy h V η (γα (gsConfig hNb) η).1 (γβ (gsConfig hNb) η).1

theorem cpUHFExcitationEnergy_def {Np Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (hNb : Np ≤ Nb)
    (γα γβ : SzZeroConfig Np Nb → ℝ → GrassmannProjector Np Nb)
    (c : SzZeroConfig Np Nb) (η : ℝ) :
    cpUHFExcitationEnergy h V hNb γα γβ c η =
      uhfEnergy h V η (γα c η).1 (γβ c η).1 -
        uhfEnergy h V η (γα (gsConfig hNb) η).1 (γβ (gsConfig hNb) η).1 := by rfl

/-- First-order derivative `(d/d\eta)|_{\eta=0} E^{\mathrm{UHF}}_\eta(\gamma_c(\eta))` along a
branch starting at `uhfConfigProjector c` (`LR_Kahler_v2.tex` Appendix A.2, lines 1073–1076). -/
def cpUHFFirstOrderEnergy {Np Nb : ℕ} (V : TwoElectronIntegrals Nb) (c : SzZeroConfig Np Nb) : ℝ :=
  (1 / 2 : ℝ) * (∑ κ ∈ c.1.1, ∑ l ∈ c.1.1, V.antisym κ κ l l) +
    (1 / 2 : ℝ) * (∑ κ ∈ c.2.1, ∑ l ∈ c.2.1, V.antisym κ κ l l) +
    ∑ κ ∈ c.1.1, ∑ l ∈ c.2.1, V κ κ l l

theorem cpUHFFirstOrderEnergy_def {Np Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (c : SzZeroConfig Np Nb) :
    cpUHFFirstOrderEnergy V c =
      (1 / 2 : ℝ) * (∑ κ ∈ c.1.1, ∑ l ∈ c.1.1, V.antisym κ κ l l) +
        (1 / 2 : ℝ) * (∑ κ ∈ c.2.1, ∑ l ∈ c.2.1, V.antisym κ κ l l) +
        ∑ κ ∈ c.1.1, ∑ l ∈ c.2.1, V κ κ l l := by rfl

/-- First-order CP-UHF HOMO–LUMO excitation energy
`\omega^{\mathrm{CP-UHF},(1)}_{\mathrm{HOMO-LUMO}}`
(`LR_Kahler_v2.tex` Eq. `eqn:UHF CP excitation energy first order`, lines 790–792). -/
def cpUHFHLFirstOrder {Np Nb : ℕ} (_hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (V : TwoElectronIntegrals Nb) : ℝ :=
  let i : Fin Nb := ⟨Np - 1, by omega⟩; let a : Fin Nb := ⟨Np, hNb⟩
  ∑ j ∈ occBelow (Np - 1) Nb, V.antisym a a j j -
    ∑ j ∈ occBelow (Np - 1) Nb, V.antisym i i j j +
    ∑ j ∈ occBelow Np Nb, V a a j j - ∑ j ∈ occBelow Np Nb, V i i j j

theorem cpUHFHLFirstOrder_def {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (V : TwoElectronIntegrals Nb) :
    cpUHFHLFirstOrder hNp hNb V =
      let i : Fin Nb := ⟨Np - 1, by omega⟩; let a : Fin Nb := ⟨Np, hNb⟩
      ∑ j ∈ occBelow (Np - 1) Nb, V.antisym a a j j -
        ∑ j ∈ occBelow (Np - 1) Nb, V.antisym i i j j +
        ∑ j ∈ occBelow Np Nb, V a a j j - ∑ j ∈ occBelow Np Nb, V i i j j := by rfl

theorem cpUHFHLFirstOrder_sub_fciTripletFirstOrder {Np Nb : ℕ} (hNp : 1 ≤ Np)
    (hNb : Np + 1 ≤ Nb) (V : TwoElectronIntegrals Nb) :
    cpUHFHLFirstOrder hNp hNb V - fciTripletFirstOrder hNp hNb V =
      V ⟨Np - 1, by omega⟩ ⟨Np, hNb⟩ ⟨Np, hNb⟩ ⟨Np - 1, by omega⟩ := by
  rw [cpUHFHLFirstOrder_def, fciTripletFirstOrder_def]; ring

private theorem hasDerivAt_mul_continuousAt_zero {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun η : ℝ ↦ η * g η) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [sub_self, norm_zero] using (hg.tendsto.sub (tendsto_const_nhds (x := g 0))).norm)
    (.of_forall fun _ ↦ by positivity) (.of_forall fun η ↦ ?_)
  by_cases hη : η = 0
  · subst hη; simp
  · simp only [zero_mul, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    rw [show η * g η - η * g 0 = η * (g η - g 0) by ring, abs_mul, ← mul_assoc,
      inv_mul_cancel₀ (abs_ne_zero.mpr hη), one_mul]

private theorem trace_diag_mul_subsetProjector {Nb r : ℕ} (d : Fin Nb → ℂ)
    (S : { s : Finset (Fin Nb) // s.card = r }) :
    (Matrix.diagonal d * (subsetProjector S).1).trace = ∑ p ∈ S.1, d p := by
  simp only [coe_subsetProjector, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

private theorem trace_coulomb_subsetProjector_pair {Nb a b : ℕ} (V : TwoElectronIntegrals Nb)
    (A : { s : Finset (Fin Nb) // s.card = a })
    (B : { s : Finset (Fin Nb) // s.card = b }) :
    (coulombMatrix V (subsetProjector A).1 * (subsetProjector B).1).trace =
      ∑ κ ∈ B.1, ∑ l ∈ A.1, (V κ κ l l : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, coulombMatrix_apply,
    coe_subsetProjector, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]

private theorem trace_coulomb_subsetProjectors {Nb r₁ r₂ : ℕ} (V : TwoElectronIntegrals Nb)
    (S₁ : { s : Finset (Fin Nb) // s.card = r₁ })
    (S₂ : { s : Finset (Fin Nb) // s.card = r₂ }) :
    (coulombMatrix V ((subsetProjector S₁).1 + (subsetProjector S₂).1) *
        ((subsetProjector S₁).1 + (subsetProjector S₂).1)).trace.re =
      (∑ κ ∈ S₁.1, ∑ l ∈ S₁.1, V κ κ l l) + (∑ κ ∈ S₂.1, ∑ l ∈ S₂.1, V κ κ l l) +
        2 * (∑ κ ∈ S₁.1, ∑ l ∈ S₂.1, V κ κ l l) := by
  let P₁ := (subsetProjector S₁).1; let P₂ := (subsetProjector S₂).1
  have h12 : (∑ κ ∈ S₂.1, ∑ l ∈ S₁.1, V κ κ l l) = ∑ κ ∈ S₁.1, ∑ l ∈ S₂.1, V κ κ l l := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
    exact V.symm_pair _ _ _ _
  change (coulombMatrix V (P₁ + P₂) * (P₁ + P₂)).trace.re = _
  rw [coulombMatrix_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_add,
    trace_coulomb_subsetProjector_pair V S₁ S₁, trace_coulomb_subsetProjector_pair V S₁ S₂,
    trace_coulomb_subsetProjector_pair V S₂ S₁, trace_coulomb_subsetProjector_pair V S₂ S₂]
  simp_rw [← Complex.ofReal_sum]
  simp only [Complex.add_re, Complex.ofReal_re]
  rw [h12]; ring

private theorem trace_exchange_subsetProjector {Nb r : ℕ} (V : TwoElectronIntegrals Nb)
    (S : { s : Finset (Fin Nb) // s.card = r }) :
    (exchangeMatrix V (subsetProjector S).1 * (subsetProjector S).1).trace.re =
      ∑ κ ∈ S.1, ∑ l ∈ S.1, V κ l l κ := by
  have hc : (exchangeMatrix V (subsetProjector S).1 * (subsetProjector S).1).trace =
      ∑ κ ∈ S.1, ∑ l ∈ S.1, (V κ l l κ : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, exchangeMatrix_apply,
      coe_subsetProjector, Matrix.diagonal_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_ite_mem, Finset.univ_inter]
  rw [hc]; simp

theorem uhfEnergy_zero_diag {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (V : TwoElectronIntegrals Nb)
    (γα γβ : Matrix (Fin Nb) (Fin Nb) ℂ) :
    uhfEnergy (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V 0 γα γβ =
      ((Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) * γα).trace.re +
        ((Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) * γβ).trace.re := by
  simp [uhfEnergy_def]

theorem uhfEnergy_zero_subsetProjector {Np Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (c : SzZeroConfig Np Nb) :
    uhfEnergy (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V 0
        (subsetProjector c.1).1 (subsetProjector c.2).1 =
      (∑ p ∈ c.1.1, ε₀ p) + (∑ p ∈ c.2.1, ε₀ p) := by
  rw [uhfEnergy_zero_diag, trace_diag_mul_subsetProjector, trace_diag_mul_subsetProjector]
  simp

private theorem continuousAt_finset_sum_real {α : Type*} (s : Finset α) (g : α → ℝ → ℝ)
    (hg : ∀ a ∈ s, ContinuousAt (g a) 0) :
    ContinuousAt (fun η ↦ ∑ a ∈ s, g a η) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact continuousAt_const
  | insert a s ha ih =>
      have hfn : (fun η ↦ ∑ b ∈ insert a s, g b η) = fun η ↦ g a η + ∑ b ∈ s, g b η := by
        ext η; exact Finset.sum_insert ha
      rw [hfn]
      exact (hg a (Finset.mem_insert_self a s)).fun_add
        (ih fun b hb ↦ hg b (Finset.mem_insert_of_mem hb))

private theorem continuousAt_matrix_trace_mul {Nb : ℕ}
    {A B : ℝ → Matrix (Fin Nb) (Fin Nb) ℂ}
    (hA : ContinuousAt A 0) (hB : ContinuousAt B 0) :
    ContinuousAt (fun η ↦ (A η * B η).trace.re) 0 := by
  have hAe : ∀ p q : Fin Nb, ContinuousAt (fun η ↦ A η p q) 0 := fun p q ↦
    continuousAt_pi.mp (continuousAt_pi.mp hA p) q
  have hBe : ∀ p q : Fin Nb, ContinuousAt (fun η ↦ B η p q) 0 := fun p q ↦
    continuousAt_pi.mp (continuousAt_pi.mp hB p) q
  have heq : (fun η ↦ (A η * B η).trace.re) =
      fun η ↦ ∑ p : Fin Nb, ∑ q : Fin Nb, (A η p q * B η q p).re := by
    ext η; simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [heq]
  exact continuousAt_finset_sum_real Finset.univ _ fun p _ ↦
    continuousAt_finset_sum_real Finset.univ _ fun q _ ↦
      Complex.continuous_re.continuousAt.comp ((hAe p q).fun_mul (hBe q p))

theorem hasDerivAt_uhfEnergy_diag_branch {Np Nb : ℕ} (ε₀ : Fin Nb → ℝ)
    (V : TwoElectronIntegrals Nb) (c : SzZeroConfig Np Nb)
    (γα γβ : ℝ → GrassmannProjector Np Nb)
    (hdiffα : DifferentiableAt ℝ (fun η ↦ (γα η).1) 0)
    (hdiffβ : DifferentiableAt ℝ (fun η ↦ (γβ η).1) 0)
    (h0 : (γα 0, γβ 0) = uhfConfigProjector c) :
    HasDerivAt (fun η ↦ uhfEnergy (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V η (γα η).1 (γβ η).1)
      (cpUHFFirstOrderEnergy V c) 0 := by
  let d1 := hasDerivAt_re_trace_diag_mul_grassmann_zero ε₀ c.1 γα hdiffα
    ((congrArg Prod.fst h0).trans (uhfConfigProjector_fst c))
  let d2 := hasDerivAt_re_trace_diag_mul_grassmann_zero ε₀ c.2 γβ hdiffβ
    ((congrArg Prod.snd h0).trans (uhfConfigProjector_snd c))
  let g : ℝ → ℝ := fun η ↦
    (1 / 2 : ℝ) * (coulombMatrix V ((γα η).1 + (γβ η).1) * ((γα η).1 + (γβ η).1)).trace.re -
    (1 / 2 : ℝ) * (exchangeMatrix V (γα η).1 * (γα η).1).trace.re -
    (1 / 2 : ℝ) * (exchangeMatrix V (γβ η).1 * (γβ η).1).trace.re
  have hg_cont : ContinuousAt g 0 := by
    have hca : ContinuousAt (fun η ↦ (γα η).1) 0 := hdiffα.continuousAt
    have hcb : ContinuousAt (fun η ↦ (γβ η).1) 0 := hdiffβ.continuousAt
    have hcab : ContinuousAt (fun η ↦ (γα η).1 + (γβ η).1) 0 := hca.fun_add hcb
    have hJ : ContinuousAt (fun η ↦
        (coulombMatrix V ((γα η).1 + (γβ η).1) * ((γα η).1 + (γβ η).1)).trace.re) 0 :=
      continuousAt_matrix_trace_mul
        (by simpa [Function.comp_def, coulombCLM_apply] using
          ((coulombCLM V).continuous.continuousAt.comp hcab))
        hcab
    have hKa : ContinuousAt (fun η ↦
        (exchangeMatrix V (γα η).1 * (γα η).1).trace.re) 0 :=
      continuousAt_matrix_trace_mul
        (by simpa [Function.comp_def, exchangeCLM_apply] using
          ((exchangeCLM V).continuous.continuousAt.comp hca))
        hca
    have hKb : ContinuousAt (fun η ↦
        (exchangeMatrix V (γβ η).1 * (γβ η).1).trace.re) 0 :=
      continuousAt_matrix_trace_mul
        (by simpa [Function.comp_def, exchangeCLM_apply] using
          ((exchangeCLM V).continuous.continuousAt.comp hcb))
        hcb
    exact ((continuousAt_const (y := (1 / 2 : ℝ)).fun_mul hJ).fun_sub
      (continuousAt_const (y := (1 / 2 : ℝ)).fun_mul hKa)).fun_sub
      (continuousAt_const (y := (1 / 2 : ℝ)).fun_mul hKb)
  have hg0 : g 0 = cpUHFFirstOrderEnergy V c := by
    have h0α : (γα 0).1 = (subsetProjector c.1).1 :=
      congrArg Subtype.val ((congrArg Prod.fst h0).trans (uhfConfigProjector_fst c))
    have h0β : (γβ 0).1 = (subsetProjector c.2).1 :=
      congrArg Subtype.val ((congrArg Prod.snd h0).trans (uhfConfigProjector_snd c))
    dsimp only [g]
    rw [h0α, h0β, trace_coulomb_subsetProjectors, trace_exchange_subsetProjector,
      trace_exchange_subsetProjector, cpUHFFirstOrderEnergy_def]
    simp only [TwoElectronIntegrals.antisym_apply, Finset.sum_sub_distrib]; ring
  have d3 := hasDerivAt_mul_continuousAt_zero hg_cont
  rw [hg0] at d3
  have hsum : (fun η ↦ uhfEnergy (Matrix.diagonal fun k ↦ (ε₀ k : ℂ)) V η (γα η).1 (γβ η).1) =
      fun η ↦ (Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) * (γα η).1).trace.re +
        (Matrix.diagonal (fun p ↦ (ε₀ p : ℂ)) * (γβ η).1).trace.re + η * g η := by
    ext η; dsimp only [g]; simp only [uhfEnergy_def]; ring
  rw [hsum]
  simpa using (d1.fun_add d2).fun_add d3

private theorem diag_sum_insert_erase {Nb : ℕ} (V : TwoElectronIntegrals Nb) (S : Finset (Fin Nb))
    (x : Fin Nb) (hx : x ∉ S) :
    (∑ κ ∈ insert x S, ∑ l ∈ insert x S, V.antisym κ κ l l) =
      (∑ κ ∈ S, ∑ l ∈ S, V.antisym κ κ l l) + 2 * ∑ j ∈ S, V.antisym x x j j := by
  have hsym : ∀ κ l : Fin Nb, V.antisym κ κ l l = V.antisym l l κ κ := fun κ l ↦ by
    simp only [TwoElectronIntegrals.antisym_apply]
    rw [V.symm_pair κ κ l l, V.symm_pair κ l l κ]
  rw [Finset.sum_insert hx, Finset.sum_insert hx, TwoElectronIntegrals.antisym_self_same, zero_add]
  have hr : (∑ κ ∈ S, ∑ l ∈ insert x S, V.antisym κ κ l l) =
      (∑ κ ∈ S, V.antisym κ κ x x) + ∑ κ ∈ S, ∑ l ∈ S, V.antisym κ κ l l := by
    simp_rw [Finset.sum_insert hx, Finset.sum_add_distrib]
  have hs : (∑ κ ∈ S, V.antisym κ κ x x) = ∑ j ∈ S, V.antisym x x j j :=
    Finset.sum_congr rfl fun j _ ↦ hsym j x
  rw [hr, hs]; ring

theorem cpUHFFirstOrderEnergy_betaHL_sub_gs {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (V : TwoElectronIntegrals Nb) :
    cpUHFFirstOrderEnergy V (betaHLConfig hNp hNb) -
        cpUHFFirstOrderEnergy V (gsConfig (Nat.le_of_succ_le hNb)) =
      cpUHFHLFirstOrder hNp hNb V := by
  let O := occBelow Np Nb
  let O' := occBelow (Np - 1) Nb
  let i : Fin Nb := ⟨Np - 1, by omega⟩
  let a : Fin Nb := ⟨Np, hNb⟩
  have hiO' : i ∉ O' := by simp [O', i]
  have haO' : a ∉ O' := by simp [O', a]
  have hO_eq : O = insert i O' := by
    ext k; simp only [O, O', mem_occBelow, Finset.mem_insert, Fin.ext_iff, i]; omega
  have hSβ_eq : (betaHLConfig hNp hNb).2.1 = insert a O' := by
    have ha : (betaHLConfig hNp hNb).2.1 = insert a (O.erase i) := by
      simp [betaHLConfig_def, swapConfig_def, alphaHLConfig_def, O, a, i]
    rw [ha, hO_eq, Finset.erase_insert hiO']
  have hSα_eq : (betaHLConfig hNp hNb).1.1 = O := by
    simp [betaHLConfig_def, swapConfig_def, alphaHLConfig_def, O]
  have hgs1 : (gsConfig (Nat.le_of_succ_le hNb)).1.1 = O := by simp [gsConfig_def, O]
  have hgs2 : (gsConfig (Nat.le_of_succ_le hNb)).2.1 = O := by simp [gsConfig_def, O]
  rw [cpUHFFirstOrderEnergy_def, cpUHFFirstOrderEnergy_def, hSα_eq, hSβ_eq, hgs1, hgs2,
    diag_sum_insert_erase V O' a haO', hO_eq, diag_sum_insert_erase V O' i hiO']
  have hαβ : (∑ κ ∈ insert i O', ∑ l ∈ insert a O', V κ κ l l) -
      (∑ κ ∈ insert i O', ∑ l ∈ insert i O', V κ κ l l) =
      (∑ j ∈ O, V a a j j) - ∑ j ∈ O, V i i j j := by
    simp_rw [Finset.sum_insert haO', Finset.sum_insert hiO', Finset.sum_add_distrib]
    have hOa : (∑ j ∈ O, V a a j j) = V a a i i + ∑ j ∈ O', V a a j j := by
      rw [hO_eq, Finset.sum_insert hiO']
    have hOi : (∑ j ∈ O, V i i j j) = V i i i i + ∑ j ∈ O', V i i j j := by
      rw [hO_eq, Finset.sum_insert hiO']
    have hs1 : (∑ j ∈ O', V j j a a) = ∑ j ∈ O', V a a j j :=
      Finset.sum_congr rfl fun j _ ↦ V.symm_pair j j a a
    have hs2 : (∑ j ∈ O', V j j i i) = ∑ j ∈ O', V i i j j :=
      Finset.sum_congr rfl fun j _ ↦ V.symm_pair j j i i
    have hai : V i i a a = V a a i i := V.symm_pair i i a a
    rw [hOa, hOi, hs1, hs2, hai]; ring
  rw [cpUHFHLFirstOrder_def]; dsimp only [O', i, a] at hαβ ⊢; linarith

theorem cpUHFFirstOrderEnergy_swap {Np Nb : ℕ} (V : TwoElectronIntegrals Nb)
    (c : SzZeroConfig Np Nb) :
    cpUHFFirstOrderEnergy V (swapConfig c) = cpUHFFirstOrderEnergy V c := by
  simp only [cpUHFFirstOrderEnergy_def, swapConfig_def]
  have hcr : (∑ κ ∈ c.2.1, ∑ l ∈ c.1.1, V κ κ l l) = ∑ κ ∈ c.1.1, ∑ l ∈ c.2.1, V κ κ l l := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      V.symm_pair _ _ _ _
  rw [hcr]; ring

theorem cpUHFFirstOrderEnergy_alphaHL_sub_gs {Np Nb : ℕ} (hNp : 1 ≤ Np) (hNb : Np + 1 ≤ Nb)
    (V : TwoElectronIntegrals Nb) :
    cpUHFFirstOrderEnergy V (alphaHLConfig hNp hNb) -
        cpUHFFirstOrderEnergy V (gsConfig (Nat.le_of_succ_le hNb)) =
      cpUHFHLFirstOrder hNp hNb V := by
  rw [← cpUHFFirstOrderEnergy_swap V (alphaHLConfig hNp hNb), ← betaHLConfig_def]
  exact cpUHFFirstOrderEnergy_betaHL_sub_gs hNp hNb V

end CPExcitationEnergies

/-! ### 2. General Real-Hermitian CP-UHF Excitation Energies and Perturbative Expansions -/

section GeneralCPExcitationEnergies

private theorem diff_subset_energy_eq_sdiff {Nb : ℕ} (ε₀ : Fin Nb → ℝ) (S O : Finset (Fin Nb)) :
    (∑ p ∈ S, ε₀ p) - (∑ p ∈ O, ε₀ p) = (∑ a ∈ S \ O, ε₀ a) - ∑ i ∈ O \ S, ε₀ i := by
  have hS := (Finset.sum_inter_add_sum_sdiff S O ε₀).symm
  have hO := (Finset.sum_inter_add_sum_sdiff O S ε₀).symm
  rw [hS, hO, Finset.inter_comm O S]; ring

/-- Complete perturbative analysis of the CP-UHF critical-point branches and excitation energies
`\omega^{\mathrm{CP-UHF}}_c(\eta)` for any real Hermitian `h` diagonalized by `\Phi \in O(N_b)`
under Assumption `(H)` (`LR_Kahler_v2.tex`, Section 4.2 lines 772–795 & Appendix A.2
lines 1055–1079): real-analytic, real-symmetric, complete UHF critical-point branches on
`(-\eta_c, \eta_c)` (with `\gamma_\alpha = \gamma_\beta` for closed-shell `c.1 = c.2`),
real-analyticity of `\omega^{\mathrm{CP-UHF}}_c` at `\eta = 0`, strict positivity for excited
branches near `0`, exact zeroth-order excitation sums over `(A_\sigma, I_\sigma)`, first-order
Appendix A.2 derivative, and exact HOMO–LUMO first-order
Eq. `eqn:UHF CP excitation energy first order`. -/
theorem cpUHF_excitation_energies_general {Np Nb : ℕ} (h : Matrix (Fin Nb) (Fin Nb) ℂ)
    (V : TwoElectronIntegrals Nb) (Φ : Matrix.orthogonalGroup (Fin Nb) ℝ) {ε₀ : Fin Nb → ℝ}
    (hNb : Np ≤ Nb) (hH : HasNonDegenerateOrbitalSums Np Nb ε₀)
    (hdiag : (orthogonalToUnitary Φ).1ᴴ * h * (orthogonalToUnitary Φ).1 =
      Matrix.diagonal fun p ↦ (ε₀ p : ℂ)) :
    let U := orthogonalToUnitary Φ
    ∃ (ηc : ℝ) (γα γβ : SzZeroConfig Np Nb → ℝ → GrassmannProjector Np Nb),
      0 < ηc ∧
      (∀ c, AnalyticAt ℝ (fun η ↦ (γα c η).1) 0 ∧ AnalyticAt ℝ (fun η ↦ (γβ c η).1) 0) ∧
      (∀ c, (γα c 0, γβ c 0) =
        (unitaryConjProj U (subsetProjector c.1), unitaryConjProj U (subsetProjector c.2))) ∧
      (∀ c, ∀ η ∈ Set.Ioo (-ηc) ηc,
        matConj (γα c η).1 = (γα c η).1 ∧ matConj (γβ c η).1 = (γβ c η).1 ∧
        commutator (uhfFockAlpha h V η (γα c η).1 (γβ c η).1) (γα c η).1 = 0 ∧
        commutator (uhfFockBeta h V η (γα c η).1 (γβ c η).1) (γβ c η).1 = 0) ∧
      (∀ c, c.1 = c.2 → ∀ η ∈ Set.Ioo (-ηc) ηc, γα c η = γβ c η) ∧
      (∀ η ∈ Set.Ioo (-ηc) ηc,
        ∀ p : GrassmannProjector Np Nb × GrassmannProjector Np Nb,
          commutator (uhfFockAlpha h V η p.1.1 p.2.1) p.1.1 = 0 →
          commutator (uhfFockBeta h V η p.1.1 p.2.1) p.2.1 = 0 →
          ∃! c, p = (γα c η, γβ c η)) ∧
      (∀ c, AnalyticAt ℝ (cpUHFExcitationEnergy h V hNb γα γβ c) 0) ∧
      (∀ c, cpUHFExcitationEnergy h V hNb γα γβ c 0 =
        ((∑ a ∈ c.1.1 \ occBelow Np Nb, ε₀ a) - ∑ i ∈ occBelow Np Nb \ c.1.1, ε₀ i) +
          ((∑ a ∈ c.2.1 \ occBelow Np Nb, ε₀ a) - ∑ i ∈ occBelow Np Nb \ c.2.1, ε₀ i)) ∧
      (∀ c, c ≠ gsConfig hNb →
        0 < cpUHFExcitationEnergy h V hNb γα γβ c 0 ∧
        ∀ᶠ η in 𝓝 (0 : ℝ), 0 < cpUHFExcitationEnergy h V hNb γα γβ c η) ∧
      (∀ c, HasDerivAt (cpUHFExcitationEnergy h V hNb γα γβ c)
        (cpUHFFirstOrderEnergy (V.transform Φ.1) c -
          cpUHFFirstOrderEnergy (V.transform Φ.1) (gsConfig hNb)) 0) ∧
      (∀ (hNp : 1 ≤ Np) (hNb' : Np + 1 ≤ Nb),
        HasDerivAt (cpUHFExcitationEnergy h V hNb γα γβ (betaHLConfig hNp hNb'))
          (cpUHFHLFirstOrder hNp hNb' (V.transform Φ.1)) 0 ∧
        HasDerivAt (cpUHFExcitationEnergy h V hNb γα γβ (alphaHLConfig hNp hNb'))
          (cpUHFHLFirstOrder hNp hNb' (V.transform Φ.1)) 0) := by
  intro U
  obtain ⟨ηc, γα, γβ, hηc, hana, h0, hreal, hrhf, hrest⟩ :=
    uhf_critical_branches_complete_general h V Φ
      ((hasNonDegenerateOrbitalSums_iff Np Nb ε₀).mp hH).1.injective hdiag
  let conjBack : Matrix (Fin Nb) (Fin Nb) ℂ →L[ℝ] Matrix (Fin Nb) (Fin Nb) ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ U.1ᴴ * M * U.1
        map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c A ↦ by
          rw [RingHom.id_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.mul_smul,
            Matrix.smul_mul, ← RCLike.real_smul_eq_coe_smul (K := ℂ)] }
  let γα₀ : SzZeroConfig Np Nb → ℝ → GrassmannProjector Np Nb := fun c η ↦
    unitaryConjProj U⁻¹ (γα c η)
  let γβ₀ : SzZeroConfig Np Nb → ℝ → GrassmannProjector Np Nb := fun c η ↦
    unitaryConjProj U⁻¹ (γβ c η)
  have hval_α : ∀ c η, (γα₀ c η).1 = conjBack (γα c η).1 := fun c η ↦ by
    dsimp only [γα₀, conjBack]; rw [coe_unitaryConjProj]
    change star U.1 * (γα c η).1 * star (star U.1) = U.1ᴴ * (γα c η).1 * U.1
    rw [star_star, ← Matrix.star_eq_conjTranspose]
  have hval_β : ∀ c η, (γβ₀ c η).1 = conjBack (γβ c η).1 := fun c η ↦ by
    dsimp only [γβ₀, conjBack]; rw [coe_unitaryConjProj]
    change star U.1 * (γβ c η).1 * star (star U.1) = U.1ᴴ * (γβ c η).1 * U.1
    rw [star_star, ← Matrix.star_eq_conjTranspose]
  have hana₀ : ∀ c, AnalyticAt ℝ (fun η ↦ (γα₀ c η).1) 0 ∧
      AnalyticAt ℝ (fun η ↦ (γβ₀ c η).1) 0 := fun c ↦
    ⟨by simp_rw [hval_α]; exact (conjBack.analyticAt _).comp (hana c).1,
     by simp_rw [hval_β]; exact (conjBack.analyticAt _).comp (hana c).2⟩
  have h0₀ : ∀ c, (γα₀ c 0, γβ₀ c 0) = uhfConfigProjector c := fun c ↦ by
    dsimp only [γα₀, γβ₀]
    rw [show γα c 0 = unitaryConjProj U (subsetProjector c.1) from congrArg Prod.fst (h0 c),
      show γβ c 0 = unitaryConjProj U (subsetProjector c.2) from congrArg Prod.snd (h0 c),
      unitaryConjProj_cancel_inv, unitaryConjProj_cancel_inv, uhfConfigProjector_def]
  let D : Matrix (Fin Nb) (Fin Nb) ℂ := Matrix.diagonal fun p ↦ (ε₀ p : ℂ)
  have hE_eq : ∀ c η, uhfEnergy h V η (γα c η).1 (γβ c η).1 =
      uhfEnergy D (V.transform Φ.1) η (γα₀ c η).1 (γβ₀ c η).1 := fun c η ↦ by
    have hconjα : U.1ᴴ * (γα c η).1 * U.1 = (γα₀ c η).1 := by
      dsimp only [conjBack] at hval_α; exact (hval_α c η).symm
    have hconjβ : U.1ᴴ * (γβ c η).1 * U.1 = (γβ₀ c η).1 := by
      dsimp only [conjBack] at hval_β; exact (hval_β c η).symm
    rw [uhfEnergy_conj_orthogonal Φ h V η (γα c η).1 (γβ c η).1, hdiag, hconjα, hconjβ]
  have hE_ana : ∀ c, AnalyticAt ℝ (fun η ↦ uhfEnergy h V η (γα c η).1 (γβ c η).1) 0 :=
    fun c ↦ by
      let F : ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ → ℝ :=
        fun p ↦ uhfEnergy h V p.1 p.2.1 p.2.2
      let gp : ℝ → ℝ × Matrix (Fin Nb) (Fin Nb) ℂ × Matrix (Fin Nb) (Fin Nb) ℂ :=
        fun η ↦ (η, (γα c η).1, (γβ c η).1)
      have hF : AnalyticAt ℝ F (gp 0) := analyticAt_uhfEnergy_prod h V (gp 0)
      have hg : AnalyticAt ℝ gp 0 := analyticAt_id.prod ((hana c).1.prod (hana c).2)
      exact hF.comp hg
  have hE_0 : ∀ c, uhfEnergy h V 0 (γα c 0).1 (γβ c 0).1 =
      (∑ p ∈ c.1.1, ε₀ p) + (∑ p ∈ c.2.1, ε₀ p) := fun c ↦ by
    rw [hE_eq, show γα₀ c 0 = (uhfConfigProjector c).1 from congrArg Prod.fst (h0₀ c),
      show γβ₀ c 0 = (uhfConfigProjector c).2 from congrArg Prod.snd (h0₀ c),
      uhfConfigProjector_fst, uhfConfigProjector_snd, uhfEnergy_zero_subsetProjector]
  have hE_deriv : ∀ c, HasDerivAt (fun η ↦ uhfEnergy h V η (γα c η).1 (γβ c η).1)
      (cpUHFFirstOrderEnergy (V.transform Φ.1) c) 0 := fun c ↦ by
    simp_rw [hE_eq]
    exact hasDerivAt_uhfEnergy_diag_branch ε₀ (V.transform Φ.1) c (γα₀ c) (γβ₀ c)
      (hana₀ c).1.differentiableAt (hana₀ c).2.differentiableAt (h0₀ c)
  have hω0 : ∀ c, cpUHFExcitationEnergy h V hNb γα γβ c 0 =
      ((∑ a ∈ c.1.1 \ occBelow Np Nb, ε₀ a) - ∑ i ∈ occBelow Np Nb \ c.1.1, ε₀ i) +
        ((∑ a ∈ c.2.1 \ occBelow Np Nb, ε₀ a) - ∑ i ∈ occBelow Np Nb \ c.2.1, ε₀ i) :=
    fun c ↦ by
      rw [cpUHFExcitationEnergy_def, hE_0 c, hE_0 (gsConfig hNb), gsConfig_def,
        ← diff_subset_energy_eq_sdiff ε₀ c.1.1 (occBelow Np Nb),
        ← diff_subset_energy_eq_sdiff ε₀ c.2.1 (occBelow Np Nb)]
      ring
  refine ⟨ηc, γα, γβ, hηc, hana, h0,
    fun c η hη ↦ ⟨(hreal c η hη).1, (hreal c η hη).2,
      ((hrest η hη).1 c).1, ((hrest η hη).1 c).2⟩,
    hrhf, fun η hη ↦ (hrest η hη).2.2.1, fun c ↦ (hE_ana c).sub (hE_ana (gsConfig hNb)), hω0,
    fun c hc ↦ ?_, fun c ↦ (hE_deriv c).sub (hE_deriv (gsConfig hNb)), fun hNp hNb' ↦ ?_⟩
  · have hpos0 : 0 < cpUHFExcitationEnergy h V hNb γα γβ c 0 := by
      have h1 : Np + 1 ≤ Nb := by
        by_contra hlt; have hge : Nb ≤ Np := by omega
        have heq : Nb = Np := le_antisymm hge hNb; subst heq
        have hsub : ∀ S : { s : Finset (Fin Nb) // s.card = Nb }, S = (gsConfig hNb).1 :=
          fun S ↦ Subtype.ext ((Finset.eq_univ_of_card S.1 (by simp [S.2])).trans
            (Finset.eq_univ_of_card (gsConfig hNb).1.1 (by simp [(gsConfig hNb).1.2])).symm)
        exact hc (Prod.ext ((hsub c.1).trans (by rw [gsConfig_def]))
          ((hsub c.2).trans (by rw [gsConfig_def])))
      have hNp : 1 ≤ Np := by
        by_contra hlt; have h0 : Np = 0 := by omega
        subst h0
        have hsub : ∀ S : { s : Finset (Fin Nb) // s.card = 0 }, S = (gsConfig hNb).1 :=
          fun S ↦ Subtype.ext ((Finset.card_eq_zero.mp S.2).trans
            (Finset.card_eq_zero.mp (gsConfig hNb).1.2).symm)
        exact hc (Prod.ext ((hsub c.1).trans (by rw [gsConfig_def]))
          ((hsub c.2).trans (by rw [gsConfig_def])))
      rw [cpUHFExcitationEnergy_def, hE_0 c, hE_0 (gsConfig hNb), gsConfig_def]
      dsimp only
      have hgt := fciGroundState0_strict_min_energy hNp h1 hH hc
      rw [fciGroundEnergy0_def] at hgt; linarith
    exact ⟨hpos0, ((hE_ana c).sub (hE_ana (gsConfig hNb))).continuousAt.eventually
      (eventually_gt_nhds hpos0)⟩
  · refine ⟨?_, ?_⟩
    · rw [← cpUHFFirstOrderEnergy_betaHL_sub_gs hNp hNb' (V.transform Φ.1)]
      exact (hE_deriv (betaHLConfig hNp hNb')).sub (hE_deriv (gsConfig hNb))
    · rw [← cpUHFFirstOrderEnergy_alphaHL_sub_gs hNp hNb' (V.transform Φ.1)]
      exact (hE_deriv (alphaHLConfig hNp hNb')).sub (hE_deriv (gsConfig hNb))

end GeneralCPExcitationEnergies

/-! ### 3. Concrete `Np = 1, Nb = 2` Source Discrepancy Counterexamples -/

section CPUErrata

/-- Erratum (`LR_Kahler_v2.tex` line 783): replacing separate `\alpha`- and `\beta`-excitation
sums by Finset unions `A_\alpha \cup A_\beta` and `I_\alpha \cup I_\beta` drops duplicate terms
on doubly-excited configurations (`1 \ne 2` for `N_p = 1, N_b = 2`). -/
theorem erratum_line783_union_double_excitation :
    let ε₀ : Fin 2 → ℝ := ![1, 2]
    let occ : Finset (Fin 2) := occBelow 1 2
    let dbl : SzZeroConfig 1 2 :=
      (⟨{(1 : Fin 2)}, by simp⟩, ⟨{(1 : Fin 2)}, by simp⟩)
    let Aα := dbl.1.1 \ occ; let Aβ := dbl.2.1 \ occ
    let Iα := occ \ dbl.1.1; let Iβ := occ \ dbl.2.1
    ((∑ a ∈ Aα, ε₀ a) - ∑ i ∈ Iα, ε₀ i) + ((∑ a ∈ Aβ, ε₀ a) - ∑ i ∈ Iβ, ε₀ i) = 2 ∧
      ((∑ a ∈ Aα ∪ Aβ, ε₀ a) - ∑ i ∈ Iα ∪ Iβ, ε₀ i) = 1 ∧
      ((∑ a ∈ Aα ∪ Aβ, ε₀ a) - ∑ i ∈ Iα ∪ Iβ, ε₀ i) ≠
        ((∑ a ∈ Aα, ε₀ a) - ∑ i ∈ Iα, ε₀ i) + ((∑ a ∈ Aβ, ε₀ a) - ∑ i ∈ Iβ, ε₀ i) := by
  intro ε₀ occ dbl Aα Aβ Iα Iβ
  have hocc : occ = {0} := by ext k; fin_cases k <;> simp [occ, occBelow_def]
  have hAα : Aα = {1} := by simp [Aα, dbl, hocc]
  have hAβ : Aβ = {1} := by simp [Aβ, dbl, hocc]
  have hIα : Iα = {0} := by simp [Iα, dbl, hocc]
  have hIβ : Iβ = {0} := by simp [Iβ, dbl, hocc]
  norm_num [hAα, hAβ, hIα, hIβ, ε₀]

/-- Erratum (`LR_Kahler_v2.tex` line 1059): summing up to the total electron number `N = 2 N_p`
instead of `N_p` produces a rank-`2` projector (`2 \ne 1` for `N_p = 1, N_b = 2`). -/
theorem erratum_line1059_ground_trace_N :
    let Np := 1; let N := 2 * Np
    let P_gs := (subsetProjector (gsConfig (by omega : Np ≤ 2)).1).1
    let P_N : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.diagonal fun k : Fin 2 ↦ if k.1 < N then (1 : ℂ) else 0
    P_gs.trace = (1 : ℂ) ∧ P_N.trace = (2 : ℂ) ∧ P_N.trace ≠ P_gs.trace := by
  intro Np N P_gs P_N
  have h1 : P_gs.trace = (1 : ℂ) := by
    dsimp only [P_gs]
    rw [coe_subsetProjector, Matrix.trace_diagonal, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_one, (gsConfig (by omega : Np ≤ 2)).1.2]
    norm_num
  have h2 : P_N.trace = (2 : ℂ) := by
    dsimp only [P_N]
    rw [Matrix.trace_diagonal, Fin.sum_univ_two]
    simp [N, Np]; norm_num
  exact ⟨h1, h2, fun heq ↦ by rw [h1, h2] at heq; norm_num at heq⟩

/-- Erratum (`LR_Kahler_v2.tex` line 1067): indexing virtual orbitals by `{N + 1, \dots, N_b}`
with `N = 2 N_p` yields an empty virtual set `{3, \dots, 2}` for `N_p = 1, N_b = 2`. -/
theorem erratum_line1067_virtual_index_range :
    let Np := 1; let N := 2 * Np
    let trueVirt := Finset.univ.filter fun k : Fin 2 ↦ Np ≤ k.1
    let wrongVirt := Finset.univ.filter fun k : Fin 2 ↦ N ≤ k.1
    trueVirt.card = 1 ∧ wrongVirt = ∅ ∧ wrongVirt.card ≠ trueVirt.card := by
  decide

/-- Erratum (`LR_Kahler_v2.tex` lines 1070–1072): truncating the four-index trace limits to
`N_p = 1` instead of `N_b = 2` misses all virtual-orbital matrix elements (`0 \ne 1` on
`erratumIntegrals2`). -/
theorem erratum_lines1070_1072_trace_limit_Np :
    let Pα : Matrix (Fin 2) (Fin 2) ℂ :=
      (subsetProjector (alphaHLConfig (Np := 1) (Nb := 2) le_rfl le_rfl).1).1
    let Pβ : Matrix (Fin 2) (Fin 2) ℂ :=
      (subsetProjector (alphaHLConfig (Np := 1) (Nb := 2) le_rfl le_rfl).2).1
    let Gα : Matrix (Fin 2) (Fin 2) ℂ := (subsetProjector (gsConfig (by omega : 1 ≤ 2)).1).1
    let Gβ : Matrix (Fin 2) (Fin 2) ℂ := (subsetProjector (gsConfig (by omega : 1 ≤ 2)).2).1
    let truncDiff : ℝ :=
      (1 / 2 : ℝ) * ∑ κ : Fin 2, ∑ l : Fin 2, ∑ μ : Fin 2, ∑ ν : Fin 2,
        (if κ.1 < 1 ∧ l.1 < 1 ∧ μ.1 < 1 ∧ ν.1 < 1 then
          erratumIntegrals2.antisym κ l μ ν *
            ((Pα κ l * Pα ν μ - Gα κ l * Gα ν μ).re) else 0) +
      (1 / 2 : ℝ) * ∑ κ : Fin 2, ∑ l : Fin 2, ∑ μ : Fin 2, ∑ ν : Fin 2,
        (if κ.1 < 1 ∧ l.1 < 1 ∧ μ.1 < 1 ∧ ν.1 < 1 then
          erratumIntegrals2.antisym κ l μ ν *
            ((Pβ κ l * Pβ ν μ - Gβ κ l * Gβ ν μ).re) else 0) +
      ∑ κ : Fin 2, ∑ l : Fin 2, ∑ μ : Fin 2, ∑ ν : Fin 2,
        (if κ.1 < 1 ∧ l.1 < 1 ∧ μ.1 < 1 ∧ ν.1 < 1 then
          erratumIntegrals2 κ l μ ν *
            ((Pα κ l * Pβ ν μ - Gα κ l * Gβ ν μ).re) else 0)
    cpUHFHLFirstOrder (Np := 1) (Nb := 2) le_rfl le_rfl erratumIntegrals2 = 1 ∧
      truncDiff = 0 ∧ truncDiff ≠ cpUHFHLFirstOrder le_rfl le_rfl erratumIntegrals2 := by
  intro Pα Pβ Gα Gβ truncDiff
  have htrue : cpUHFHLFirstOrder (Np := 1) (Nb := 2) le_rfl le_rfl erratumIntegrals2 = 1 := by
    rw [cpUHFHLFirstOrder_def]; dsimp only
    have h1 : (occBelow 0 2) = ∅ := by ext k; simp [occBelow_def]
    have h2 : (occBelow 1 2) = {0} := by ext k; fin_cases k <;> simp [occBelow_def]
    rw [h1, h2]; norm_num [erratumIntegrals2_apply]
  have hsum0 : ∀ f : Fin 2 → Fin 2 → Fin 2 → Fin 2 → ℝ,
      f 0 0 0 0 = 0 →
      (∑ κ : Fin 2, ∑ l : Fin 2, ∑ μ : Fin 2, ∑ ν : Fin 2,
        if κ.1 < 1 ∧ l.1 < 1 ∧ μ.1 < 1 ∧ ν.1 < 1 then f κ l μ ν else 0) = 0 := by
    intro f hf0
    have hs : ∀ g : Fin 2 → ℝ, (∀ x : Fin 2, x ≠ 0 → g x = 0) → (∑ x : Fin 2, g x) = g 0 :=
      fun g hg ↦ Finset.sum_eq_single 0 (fun b _ hb ↦ hg b hb) (by simp)
    rw [hs _ (fun κ hκ ↦ by simp [show ¬(κ.1 < 1) by omega])]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_lt_one, true_and]
    rw [hs _ (fun l hl ↦ by simp [show ¬(l.1 < 1) by omega])]
    rw [hs _ (fun μ hμ ↦ by simp [show ¬(μ.1 < 1) by omega])]
    rw [hs _ (fun ν hν ↦ by simp [show ¬(ν.1 < 1) by omega])]
    simp [hf0]
  have htrunc : truncDiff = 0 := by
    dsimp only [truncDiff]
    rw [hsum0 _ (by rw [TwoElectronIntegrals.antisym_self_same, zero_mul]),
      hsum0 _ (by rw [TwoElectronIntegrals.antisym_self_same, zero_mul]),
      hsum0 _ (by
        simp [Pα, Pβ, Gα, Gβ, alphaHLConfig_def, gsConfig_def, coe_subsetProjector,
          occBelow_def])]
    ring
  exact ⟨htrue, htrunc, by linarith⟩

end CPUErrata

end Papers.arxiv_2506_16420
