module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaia Marangon, Antonio Ponno, Lorenzo
   Zanelli, "From Klein-Gordon-Wave to Schrödinger-Wave: a Normal Form Approach",
   arXiv:2504.20576 (v2), https://arxiv.org/abs/2504.20576, DOI:
   https://doi.org/10.1088/1751-8121/ae31c4. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20576.SecondOrderCorrection
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Second-Order Generating Hamiltonian `G_2` and Second-Order Homological Equation

This module formalizes the explicit five-step operator Neumann chain on the second-order forcing
deviation `{F_2} = F_2 - ⟨F_2⟩`, proves its exact termination after three applications of `L_k`,
and constructs the second-order generating Hamiltonian
`G_2 = (1 - L_h^{-1} L_k + (L_h^{-1} L_k)^2) L_h^{-1} {F_2}` solving the second-order homological
equation `-L_{H_0} G_2 + F_2 = Z_2` on `BirkhoffPhaseSpace E` under standard Lean axioms
(`arXiv:2504.20576v2`, Marangon, Ponno, and Zanelli):

1. **Five-step `L_h^{-1}` / `L_k` Neumann chain on `{F_2}`**: explicit Schwartz integral formulas
   and variational differentiability for `L_h^{-1} {F_2}`, `L_k L_h^{-1} {F_2}`,
   `L_h^{-1} L_k L_h^{-1} {F_2}`, `L_k (L_h^{-1} L_k) L_h^{-1} {F_2}`, and
   `(L_h^{-1} L_k)^2 L_h^{-1} {F_2}`, together with zero `flowH`-averages of the intermediate `L_k`
   steps and exact vanishing `L_k (L_h^{-1} L_k)^2 L_h^{-1} {F_2} = 0`.
2. **Second-order generating Hamiltonian `G_2`**: definition via `homologicalGen 2 kgwF2`,
   convergence of the full infinite Neumann series `hasSum_neumann_kgwG2`, explicit 10-term
   Schwartz integral representation `kgwG2_eq_explicit`, global variational differentiability
   `hasVarGrad_kgwG2`, zero harmonic-oscillator average `flowAvg_kgwG2`, and the second-order
   homological equations `lieDeriv_kgwH0_kgwG2`, `secondOrder_homological_eq`, and
   `lieDeriv_kgwG2_kgwH0`.

## Main declarations

- `Papers.«arxiv-2504.20576».lieDerivHInv_flowDev_kgwF2_eq`,
  `Papers.«arxiv-2504.20576».hasVarGrad_lieDerivHInv_flowDev_kgwF2`
- `Papers.«arxiv-2504.20576».lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2_eq`,
  `Papers.«arxiv-2504.20576».hasVarGrad_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2`,
  `Papers.«arxiv-2504.20576».flowAvg_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2`
- `Papers.«arxiv-2504.20576».lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2_eq`,
  `Papers.«arxiv-2504.20576».hasVarGrad_lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2`
- `Papers.«arxiv-2504.20576».lieDeriv_kgwK_iterate_two_kgwF2_eq`,
  `Papers.«arxiv-2504.20576».hasVarGrad_lieDeriv_kgwK_iterate_two_kgwF2`,
  `Papers.«arxiv-2504.20576».flowAvg_lieDeriv_kgwK_iterate_two_kgwF2`
- `Papers.«arxiv-2504.20576».lieDerivHInv_iterate_two_kgwF2_eq`,
  `Papers.«arxiv-2504.20576».hasVarGrad_lieDerivHInv_iterate_two_kgwF2`,
  `Papers.«arxiv-2504.20576».lieDeriv_kgwK_iterate_three_kgwF2_eq_zero`
- `Papers.«arxiv-2504.20576».kgwG2`, `Papers.«arxiv-2504.20576».hasSum_neumann_kgwG2`,
  `Papers.«arxiv-2504.20576».kgwG2_eq_explicit`, `Papers.«arxiv-2504.20576».hasVarGrad_kgwG2`,
  `Papers.«arxiv-2504.20576».flowAvg_kgwG2`, `Papers.«arxiv-2504.20576».lieDeriv_kgwH0_kgwG2`,
  `Papers.«arxiv-2504.20576».secondOrder_homological_eq`,
  `Papers.«arxiv-2504.20576».lieDeriv_kgwG2_kgwH0`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.20576v2`):
- Section 3, Theorem 1 (`\label{thm:normalForm}`, `\eqref{eq:G2def_mainRes}`, lines 464--468) and
  Section 4 (`\eqref{eq:KGW_secondOrdHomol}`, lines 672--682): definition of `G_2` and the
  second-order homological equation `-L_{H_0} G_2 + F_2 = Z_2`.
- Subsection 4.4 & 4.4.1 (lines 877--931): Neumann operator series for `G_2`, five-step explicit
  `L_h^{-1}` / `L_k` computation on `\delta F_2`, cubic `L_k` termination, and the 10-term integral
  representation of `G_2`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_20576

open MeasureTheory Filter
open scoped SchwartzMap LineDeriv Laplacian Topology

section SecondOrderGenerator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Phase-Homogeneous Pairs and Flow-Derivative Helpers -/

private lemma inv_I_mul_neg_two : (Complex.I * ((-2 : ℤ) : ℂ))⁻¹ = Complex.I / 2 := by
  apply inv_eq_of_mul_eq_one_right; push_cast
  calc Complex.I * (-2 : ℂ) * (Complex.I / 2) = -Complex.I ^ 2 := by ring
    _ = 1 := by rw [Complex.I_sq]; ring

private lemma inv_I_mul_pos_two : (Complex.I * ((2 : ℤ) : ℂ))⁻¹ = -(Complex.I / 2) := by
  apply inv_eq_of_mul_eq_one_right; push_cast
  calc Complex.I * (2 : ℂ) * -(Complex.I / 2) = -Complex.I ^ 2 := by ring
    _ = 1 := by rw [Complex.I_sq]; ring

private lemma inv_I_mul_neg_four : (Complex.I * ((-4 : ℤ) : ℂ))⁻¹ = Complex.I / 4 := by
  apply inv_eq_of_mul_eq_one_right; push_cast
  calc Complex.I * (-4 : ℂ) * (Complex.I / 4) = -Complex.I ^ 2 := by ring
    _ = 1 := by rw [Complex.I_sq]; ring

private lemma inv_I_mul_pos_four : (Complex.I * ((4 : ℤ) : ℂ))⁻¹ = -(Complex.I / 4) := by
  apply inv_eq_of_mul_eq_one_right; push_cast
  calc Complex.I * (4 : ℂ) * -(Complex.I / 4) = -Complex.I ^ 2 := by ring
    _ = 1 := by rw [Complex.I_sq]; ring

private lemma integral_add_schwartz (f g : 𝓢(E, ℂ)) :
    (∫ x, f x) + (∫ x, g x) = ∫ x, (f + g) x :=
  (integral_add (μ := volume) f.integrable g.integrable).symm

private lemma integral_sub_schwartz (f g : 𝓢(E, ℂ)) :
    (∫ x, f x) - (∫ x, g x) = ∫ x, (f - g) x :=
  (integral_sub (μ := volume) f.integrable g.integrable).symm

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_complex_smul (c : ℂ) (f : 𝓢(E, ℂ)) : Δ (c • f) = c • Δ f := by
  ext x
  simp [SchwartzMap.laplacian_eq_sum (stdOrthonormalBasis ℝ E), LineDeriv.lineDerivOp_smul,
    Finset.mul_sum]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma laplacian_real_add_smul (φ p : 𝓢(E, ℝ)) (t : ℝ) :
    Δ (φ + t • p) = Δ φ + t • Δ p := by
  apply ofRealSchwartz_injective
  rw [ofRealSchwartz_laplacian, ofRealSchwartz_add, ofRealSchwartz_smul, ofRealSchwartz_add,
    ofRealSchwartz_smul, ofRealSchwartz_laplacian, ofRealSchwartz_laplacian,
    ← schwartzLaplacianLM_apply, map_add, map_smul, schwartzLaplacianLM_apply,
    schwartzLaplacianLM_apply]

private lemma integral_flowK_linear (φ p : 𝓢(E, ℝ)) (g : 𝓢(E, ℂ)) (t : ℝ) :
    (∫ x, ((φ + t • p) x : ℂ) * g x) =
      (∫ x, (φ x : ℂ) * g x) + (t : ℂ) * ∫ x, (p x : ℂ) * g x := by
  let f₀ : 𝓢(E, ℂ) := schwartzMul (ofRealSchwartz φ) g
  let f₁ : 𝓢(E, ℂ) := schwartzMul (ofRealSchwartz p) g
  have hpt : (fun x ↦ ((φ + t • p) x : ℂ) * g x) = fun x ↦ f₀ x + (t : ℂ) * f₁ x := by
    ext x; simp [f₀, f₁, add_mul, mul_assoc]
  have hint := integral_add (μ := volume) f₀.integrable ((t : ℂ) • f₁).integrable
  simp only [smul_apply, smul_eq_mul] at hint
  rw [hpt, hint, integral_const_mul]
  simp only [f₀, f₁, schwartzMul_apply, ofRealSchwartz_apply]

private lemma integral_flowK_laplacian (φ p : 𝓢(E, ℝ)) (g : 𝓢(E, ℂ)) (t : ℝ) :
    (∫ x, (Δ (φ + t • p) x : ℂ) * g x) =
      (∫ x, (Δ φ x : ℂ) * g x) + (t : ℂ) * ∫ x, (Δ p x : ℂ) * g x := by
  rw [laplacian_real_add_smul, integral_flowK_linear]

private lemma integral_flowK_mul_pPhi (φ p : 𝓢(E, ℝ)) (g : 𝓢(E, ℂ)) (t : ℝ) :
    (∫ x, ((φ + t • p) x : ℂ) * (p x : ℂ) * g x) =
      (∫ x, (φ x : ℂ) * (p x : ℂ) * g x) + (t : ℂ) * ∫ x, (p x : ℂ) ^ 2 * g x := by
  have hlin := integral_flowK_linear φ p (schwartzMul (ofRealSchwartz p) g) t
  simpa [schwartzMul_apply, ofRealSchwartz_apply, sq, mul_assoc] using hlin

private lemma integral_flowK_sq (φ p : 𝓢(E, ℝ)) (g : 𝓢(E, ℂ)) (t : ℝ) :
    (∫ x, ((φ + t • p) x : ℂ) ^ 2 * g x) =
      (∫ x, (φ x : ℂ) ^ 2 * g x) +
        (2 : ℂ) * (t : ℂ) * (∫ x, (φ x : ℂ) * (p x : ℂ) * g x) +
        (t : ℂ) ^ 2 * ∫ x, (p x : ℂ) ^ 2 * g x := by
  let f₀ : 𝓢(E, ℂ) := schwartzMul (schwartzMul (ofRealSchwartz φ) (ofRealSchwartz φ)) g
  let f₁ : 𝓢(E, ℂ) := schwartzMul (schwartzMul (ofRealSchwartz φ) (ofRealSchwartz p)) g
  let f₂ : 𝓢(E, ℂ) := schwartzMul (schwartzMul (ofRealSchwartz p) (ofRealSchwartz p)) g
  have hpt : (fun x ↦ ((φ + t • p) x : ℂ) ^ 2 * g x) =
      fun x ↦ (f₀ x + ((2 : ℂ) * (t : ℂ)) * f₁ x) + (t : ℂ) ^ 2 * f₂ x := by
    ext x; simp only [f₀, f₁, f₂, add_apply, smul_apply, schwartzMul_apply, ofRealSchwartz_apply,
      smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]; ring
  have hi1 := integral_add (μ := volume) (f₀ + ((2 : ℂ) * (t : ℂ)) • f₁).integrable
    (((t : ℂ) ^ 2) • f₂).integrable
  have hi2 := integral_add (μ := volume) f₀.integrable (((2 : ℂ) * (t : ℂ)) • f₁).integrable
  simp only [add_apply, smul_apply, smul_eq_mul] at hi1 hi2
  rw [hpt, hi1, hi2, integral_const_mul, integral_const_mul]
  simp only [f₀, f₁, f₂, schwartzMul_apply, ofRealSchwartz_apply, sq]

private lemma hasDerivAt_mul_complex {u v : ℝ → ℂ} {u' v' : ℂ} {s : ℝ}
    (hu : HasDerivAt u u' s) (hv : HasDerivAt v v' s) :
    HasDerivAt (fun τ ↦ u τ * v τ) (u s * v' + u' * v s) s :=
  ((((ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp_hasDerivAt s hu).clm_apply
    hv).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by simp [add_comm])

private lemma hasDerivAt_ofReal_complex (s : ℝ) : HasDerivAt (fun τ : ℝ ↦ (τ : ℂ)) 1 s :=
  ((Complex.ofRealCLM.hasDerivAt (x := s)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv Complex.ofReal_one

private lemma hasDerivAt_quad_at_zero (c₀ c₁ c₂ : ℂ) :
    HasDerivAt (fun t : ℝ ↦ c₀ + (t : ℂ) * c₁ + (t : ℂ) ^ 2 * c₂) c₁ 0 := by
  have ht := hasDerivAt_ofReal_complex 0
  have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * c₁) c₁ 0 :=
    (hasDerivAt_mul_complex ht (hasDerivAt_const 0 c₁)).congr_deriv (by simp)
  have ht2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) 0 0 :=
    ((hasDerivAt_mul_complex ht ht).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ sq (t : ℂ))).congr_deriv (by simp)
  have h2 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2 * c₂) 0 0 :=
    (hasDerivAt_mul_complex ht2 (hasDerivAt_const 0 c₂)).congr_deriv (by simp)
  exact (((hasDerivAt_const 0 c₀).add h1).add h2).congr_deriv (by simp)

private lemma lieDeriv_kgwK_eq_of_flowK_quad {F : BirkhoffPhaseSpace E → ℂ} (hF : HasVarGrad F)
    {w : BirkhoffPhaseSpace E} {c₁ c₂ : ℂ}
    (hquad : ∀ t : ℝ, F (flowK t w) = F w + (t : ℂ) * c₁ + (t : ℂ) ^ 2 * c₂) :
    lieDeriv kgwK F w = c₁ := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ F (flowK t w)) (lieDeriv kgwK F w) 0 := by
    simpa using isHamiltonianFlow_flowK.hasDerivAt hF 0 w
  have hd2 : HasDerivAt (fun t : ℝ ↦ F (flowK t w)) c₁ 0 :=
    (hasDerivAt_quad_at_zero (F w) c₁ c₂).congr_of_eventuallyEq
      (Filter.Eventually.of_forall hquad)
  exact hd1.unique hd2

private structure PhaseExtractor (m : ℤ) where
  map : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)
  adj : 𝓢(E, ℂ) → VarGrad E
  hasAdj : HasBirkhoffAdjoint map adj
  phase : ∀ (s : ℝ) (w : BirkhoffPhaseSpace E),
    map (flowH s w) = Complex.exp (Complex.I * (m : ℂ) * (s : ℂ)) • map w

private def pePsi : PhaseExtractor (E := E) (-1) where
  map := birkhoffPsiLM
  adj f := ⟨f, 0, 0, 0⟩
  hasAdj := hasBirkhoffAdjoint_birkhoffPsiLM
  phase s w := by simp [flowH_fst]

private def pePsiConj : PhaseExtractor (E := E) 1 where
  map := birkhoffPsiConjLM
  adj f := ⟨0, f, 0, 0⟩
  hasAdj := hasBirkhoffAdjoint_birkhoffPsiConjLM
  phase s w := by
    rw [birkhoffPsiConjLM_apply, birkhoffPsiConjLM_apply, conjSchwartz_flowH_fst]; simp

private def pePhi : PhaseExtractor (E := E) 0 where
  map := birkhoffPhiLM
  adj f := ⟨0, 0, f, 0⟩
  hasAdj := hasBirkhoffAdjoint_birkhoffPhiLM
  phase s w := by simp

private def pePPhi : PhaseExtractor (E := E) 0 where
  map := birkhoffPPhiLM
  adj f := ⟨0, 0, 0, f⟩
  hasAdj := hasBirkhoffAdjoint_birkhoffPPhiLM
  phase s w := by simp

private def PhaseExtractor.laplacian {m : ℤ} (P : PhaseExtractor (E := E) m) :
    PhaseExtractor (E := E) m where
  map := schwartzLaplacianLM.comp P.map
  adj f := P.adj (Δ f)
  hasAdj := P.hasAdj.laplacian
  phase s w := by simp [P.phase s w, laplacian_complex_smul]

private def peLapPsi : PhaseExtractor (E := E) (-1) := pePsi.laplacian
private def peLapPsiConj : PhaseExtractor (E := E) 1 := pePsiConj.laplacian
private def peLapPPhi : PhaseExtractor (E := E) 0 := pePPhi.laplacian

private lemma exp_phase_add (m₁ m₂ : ℤ) (s : ℝ) :
    Complex.exp (Complex.I * (m₁ : ℂ) * (s : ℂ)) *
        Complex.exp (Complex.I * (m₂ : ℂ) * (s : ℂ)) =
      Complex.exp (Complex.I * ((m₁ + m₂ : ℤ) : ℂ) * (s : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma hasVarGrad_pe_mul₃ {m₁ m₂ m₃ : ℤ}
    (P₁ : PhaseExtractor (E := E) m₁) (P₂ : PhaseExtractor (E := E) m₂)
    (P₃ : PhaseExtractor (E := E) m₃) :
    HasVarGrad (fun w ↦ ∫ x, P₁.map w x * P₂.map w x * P₃.map w x) :=
  HasVarGrad.of_forall (hasVarGradAt_integral_mul₃ P₁.hasAdj P₂.hasAdj P₃.hasAdj)

private lemma hasVarGrad_pe_mul₄ {m₁ m₂ m₃ m₄ : ℤ}
    (P₁ : PhaseExtractor (E := E) m₁) (P₂ : PhaseExtractor (E := E) m₂)
    (P₃ : PhaseExtractor (E := E) m₃) (P₄ : PhaseExtractor (E := E) m₄) :
    HasVarGrad (fun w ↦ ∫ x, P₁.map w x * P₂.map w x * P₃.map w x * P₄.map w x) :=
  HasVarGrad.of_forall (hasVarGradAt_integral_mul₄ P₁.hasAdj P₂.hasAdj P₃.hasAdj P₄.hasAdj)

private lemma isPhaseHomogeneous_pe_mul₃' {m₁ m₂ m₃ : ℤ} (m : ℤ) (hm : m₁ + m₂ + m₃ = m)
    (P₁ : PhaseExtractor (E := E) m₁) (P₂ : PhaseExtractor (E := E) m₂)
    (P₃ : PhaseExtractor (E := E) m₃) :
    IsPhaseHomogeneous m (fun w ↦ ∫ x, P₁.map w x * P₂.map w x * P₃.map w x) := by
  subst hm; rw [isPhaseHomogeneous_def]; intro s w
  rw [← integral_const_mul]; congr 1; ext x
  simp only [P₁.phase s w, P₂.phase s w, P₃.phase s w, smul_apply, smul_eq_mul,
    ← exp_phase_add]; ring

private lemma isPhaseHomogeneous_pe_mul₄' {m₁ m₂ m₃ m₄ : ℤ} (m : ℤ) (hm : m₁ + m₂ + m₃ + m₄ = m)
    (P₁ : PhaseExtractor (E := E) m₁) (P₂ : PhaseExtractor (E := E) m₂)
    (P₃ : PhaseExtractor (E := E) m₃) (P₄ : PhaseExtractor (E := E) m₄) :
    IsPhaseHomogeneous m
      (fun w ↦ ∫ x, P₁.map w x * P₂.map w x * P₃.map w x * P₄.map w x) := by
  subst hm; rw [isPhaseHomogeneous_def]; intro s w
  rw [← integral_const_mul]; congr 1; ext x
  simp only [P₁.phase s w, P₂.phase s w, P₃.phase s w, P₄.phase s w, smul_apply, smul_eq_mul,
    ← exp_phase_add]; ring

private structure OscPair2 where
  neg : BirkhoffPhaseSpace E → ℂ
  pos : BirkhoffPhaseSpace E → ℂ
  hom_neg : IsPhaseHomogeneous (-2) neg
  hom_pos : IsPhaseHomogeneous 2 pos
  grad_neg : HasVarGrad neg
  grad_pos : HasVarGrad pos

private def OscPair2.sum (P : OscPair2 (E := E)) : BirkhoffPhaseSpace E → ℂ := P.neg + P.pos
private def OscPair2.diff (P : OscPair2 (E := E)) : BirkhoffPhaseSpace E → ℂ := P.neg - P.pos

private lemma OscPair2.grad_sum (P : OscPair2 (E := E)) : HasVarGrad P.sum :=
  P.grad_neg.add P.grad_pos

private lemma OscPair2.grad_diff (P : OscPair2 (E := E)) : HasVarGrad P.diff :=
  P.grad_neg.sub P.grad_pos

private lemma OscPair2.flowAvg_sum (P : OscPair2 (E := E)) : flowAvg P.sum = 0 := by
  ext w; rw [OscPair2.sum, flowAvg_add P.grad_neg P.grad_pos w,
    congrFun (P.hom_neg.flowAvg_eq_zero (by decide)) w,
    congrFun (P.hom_pos.flowAvg_eq_zero (by decide)) w]; simp

private lemma OscPair2.flowAvg_diff (P : OscPair2 (E := E)) : flowAvg P.diff = 0 := by
  ext w; rw [OscPair2.diff, flowAvg_sub P.grad_neg P.grad_pos w,
    congrFun (P.hom_neg.flowAvg_eq_zero (by decide)) w,
    congrFun (P.hom_pos.flowAvg_eq_zero (by decide)) w]; simp

private lemma OscPair2.lieDerivHInv_sum (P : OscPair2 (E := E)) (w : BirkhoffPhaseSpace E) :
    lieDerivHInv P.sum w = (Complex.I / 2) * P.diff w := by
  rw [OscPair2.sum, lieDerivHInv_add P.grad_neg P.grad_pos w,
    congrFun (P.hom_neg.lieDerivHInv_eq (by decide)) w,
    congrFun (P.hom_pos.lieDerivHInv_eq (by decide)) w,
    inv_I_mul_neg_two, inv_I_mul_pos_two]
  simp only [OscPair2.diff, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

private lemma OscPair2.lieDerivHInv_diff (P : OscPair2 (E := E)) (w : BirkhoffPhaseSpace E) :
    lieDerivHInv P.diff w = (Complex.I / 2) * P.sum w := by
  rw [OscPair2.diff, lieDerivHInv_sub P.grad_neg P.grad_pos w,
    congrFun (P.hom_neg.lieDerivHInv_eq (by decide)) w,
    congrFun (P.hom_pos.lieDerivHInv_eq (by decide)) w,
    inv_I_mul_neg_two, inv_I_mul_pos_two]
  simp only [OscPair2.sum, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

private def opPPhiLap : OscPair2 (E := E) where
  neg w := ∫ x, pePPhi.map w x * pePsi.map w x * peLapPsi.map w x
  pos w := ∫ x, pePPhi.map w x * pePsiConj.map w x * peLapPsiConj.map w x
  hom_neg := isPhaseHomogeneous_pe_mul₃' (-2) (by decide) pePPhi pePsi peLapPsi
  hom_pos := isPhaseHomogeneous_pe_mul₃' 2 (by decide) pePPhi pePsiConj peLapPsiConj
  grad_neg := hasVarGrad_pe_mul₃ pePPhi pePsi peLapPsi
  grad_pos := hasVarGrad_pe_mul₃ pePPhi pePsiConj peLapPsiConj

private def opPhiPPhi : OscPair2 (E := E) where
  neg w := ∫ x, pePhi.map w x * pePPhi.map w x * pePsi.map w x * pePsi.map w x
  pos w := ∫ x, pePhi.map w x * pePPhi.map w x * pePsiConj.map w x * pePsiConj.map w x
  hom_neg := isPhaseHomogeneous_pe_mul₄' (-2) (by decide) pePhi pePPhi pePsi pePsi
  hom_pos := isPhaseHomogeneous_pe_mul₄' 2 (by decide) pePhi pePPhi pePsiConj pePsiConj
  grad_neg := hasVarGrad_pe_mul₄ pePhi pePPhi pePsi pePsi
  grad_pos := hasVarGrad_pe_mul₄ pePhi pePPhi pePsiConj pePsiConj

private def opPPhiSq : OscPair2 (E := E) where
  neg w := ∫ x, pePPhi.map w x * pePPhi.map w x * pePsi.map w x * pePsi.map w x
  pos w := ∫ x, pePPhi.map w x * pePPhi.map w x * pePsiConj.map w x * pePsiConj.map w x
  hom_neg := isPhaseHomogeneous_pe_mul₄' (-2) (by decide) pePPhi pePPhi pePsi pePsi
  hom_pos := isPhaseHomogeneous_pe_mul₄' 2 (by decide) pePPhi pePPhi pePsiConj pePsiConj
  grad_neg := hasVarGrad_pe_mul₄ pePPhi pePPhi pePsi pePsi
  grad_pos := hasVarGrad_pe_mul₄ pePPhi pePPhi pePsiConj pePsiConj

private def opLapPPhi : OscPair2 (E := E) where
  neg w := ∫ x, peLapPPhi.map w x * pePsi.map w x * pePsi.map w x
  pos w := ∫ x, peLapPPhi.map w x * pePsiConj.map w x * pePsiConj.map w x
  hom_neg := isPhaseHomogeneous_pe_mul₃' (-2) (by decide) peLapPPhi pePsi pePsi
  hom_pos := isPhaseHomogeneous_pe_mul₃' 2 (by decide) peLapPPhi pePsiConj pePsiConj
  grad_neg := hasVarGrad_pe_mul₃ peLapPPhi pePsi pePsi
  grad_pos := hasVarGrad_pe_mul₃ peLapPPhi pePsiConj pePsiConj

private lemma opPPhiLap_sum_eq (w : BirkhoffPhaseSpace E) :
    opPPhiLap.sum w =
      ∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x + star (w.1 x) * Δ (conjSchwartz w.1) x) := by
  simpa [OscPair2.sum, opPPhiLap, pePPhi, pePsi, pePsiConj, peLapPsi, peLapPsiConj,
    PhaseExtractor.laplacian, mul_add, mul_assoc] using
    integral_add_schwartz (schwartzMul (ofRealSchwartz w.2.2) (schwartzMul w.1 (Δ w.1)))
      (schwartzMul (ofRealSchwartz w.2.2) (schwartzMul (conjSchwartz w.1) (Δ (conjSchwartz w.1))))

private lemma opPPhiLap_diff_eq (w : BirkhoffPhaseSpace E) :
    opPPhiLap.diff w =
      ∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x - star (w.1 x) * Δ (conjSchwartz w.1) x) := by
  simpa [OscPair2.diff, opPPhiLap, pePPhi, pePsi, pePsiConj, peLapPsi, peLapPsiConj,
    PhaseExtractor.laplacian, mul_sub, mul_assoc] using
    integral_sub_schwartz (schwartzMul (ofRealSchwartz w.2.2) (schwartzMul w.1 (Δ w.1)))
      (schwartzMul (ofRealSchwartz w.2.2) (schwartzMul (conjSchwartz w.1) (Δ (conjSchwartz w.1))))

private lemma opPhiPPhi_sum_eq (w : BirkhoffPhaseSpace E) :
    opPhiPPhi.sum w =
      ∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2) := by
  simpa [OscPair2.sum, opPhiPPhi, pePhi, pePPhi, pePsi, pePsiConj, sq, mul_add, mul_assoc] using
    integral_add_schwartz
      (schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.2))
        (schwartzMul w.1 w.1))
      (schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.2))
        (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)))

private lemma opPhiPPhi_diff_eq (w : BirkhoffPhaseSpace E) :
    opPhiPPhi.diff w =
      ∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2) := by
  simpa [OscPair2.diff, opPhiPPhi, pePhi, pePPhi, pePsi, pePsiConj, sq, mul_sub, mul_assoc] using
    integral_sub_schwartz
      (schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.2))
        (schwartzMul w.1 w.1))
      (schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.2))
        (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)))

private lemma opPPhiSq_sum_eq (w : BirkhoffPhaseSpace E) :
    opPPhiSq.sum w = ∫ x, (w.2.2 x : ℂ) ^ 2 * (w.1 x ^ 2 + star (w.1 x) ^ 2) := by
  simpa [OscPair2.sum, opPPhiSq, pePPhi, pePsi, pePsiConj, sq, mul_add, mul_assoc] using
    integral_add_schwartz
      (schwartzMul (schwartzMul (ofRealSchwartz w.2.2) (ofRealSchwartz w.2.2))
        (schwartzMul w.1 w.1))
      (schwartzMul (schwartzMul (ofRealSchwartz w.2.2) (ofRealSchwartz w.2.2))
        (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)))

private lemma opPPhiSq_diff_eq (w : BirkhoffPhaseSpace E) :
    opPPhiSq.diff w = ∫ x, (w.2.2 x : ℂ) ^ 2 * (w.1 x ^ 2 - star (w.1 x) ^ 2) := by
  simpa [OscPair2.diff, opPPhiSq, pePPhi, pePsi, pePsiConj, sq, mul_sub, mul_assoc] using
    integral_sub_schwartz
      (schwartzMul (schwartzMul (ofRealSchwartz w.2.2) (ofRealSchwartz w.2.2))
        (schwartzMul w.1 w.1))
      (schwartzMul (schwartzMul (ofRealSchwartz w.2.2) (ofRealSchwartz w.2.2))
        (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)))

private lemma opLapPPhi_sum_eq (w : BirkhoffPhaseSpace E) :
    opLapPPhi.sum w = ∫ x, (Δ w.2.2 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2) := by
  have hlap : ∀ x, Δ (ofRealSchwartz w.2.2) x = (Δ w.2.2 x : ℂ) := fun x ↦ by
    rw [← ofRealSchwartz_laplacian, ofRealSchwartz_apply]
  simpa [OscPair2.sum, opLapPPhi, peLapPPhi, pePPhi, pePsi, pePsiConj, PhaseExtractor.laplacian,
    hlap, sq, mul_add, mul_assoc] using
    integral_add_schwartz
      (schwartzMul (ofRealSchwartz (Δ w.2.2)) (schwartzMul w.1 w.1))
      (schwartzMul (ofRealSchwartz (Δ w.2.2))
        (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)))

private lemma opLapPPhi_diff_eq (w : BirkhoffPhaseSpace E) :
    opLapPPhi.diff w = ∫ x, (Δ w.2.2 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2) := by
  have hlap : ∀ x, Δ (ofRealSchwartz w.2.2) x = (Δ w.2.2 x : ℂ) := fun x ↦ by
    rw [← ofRealSchwartz_laplacian, ofRealSchwartz_apply]
  simpa [OscPair2.diff, opLapPPhi, peLapPPhi, pePPhi, pePsi, pePsiConj, PhaseExtractor.laplacian,
    hlap, sq, mul_sub, mul_assoc] using
    integral_sub_schwartz
      (schwartzMul (ofRealSchwartz (Δ w.2.2)) (schwartzMul w.1 w.1))
      (schwartzMul (ofRealSchwartz (Δ w.2.2))
        (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)))

/-! ### 2. Five-Step Neumann Chain on `flowDev kgwF2` -/

private lemma flowDev_kgwF2_eq_osc_sum :
    flowDev (kgwF2 (E := E)) =
      (kgwF2OscNeg2 + kgwF2OscPos2) + (kgwF2OscNeg4 + kgwF2OscPos4) := by
  ext w
  have hp := congrFun (kgwF2_eq_phase_decomp (E := E)) w
  rw [flowDev_apply, ← kgwZ2_apply, hp, kgwZ2_eq_explicit w, ← kgwZ2Explicit_def]
  simp only [Pi.add_apply]; ring

private lemma lieDerivHInv_flowDev_kgwF2_eq_osc_comb :
    lieDerivHInv (flowDev (kgwF2 (E := E))) =
      (Complex.I / 2) • kgwF2OscNeg2 - (Complex.I / 2) • kgwF2OscPos2 +
        (Complex.I / 4) • kgwF2OscNeg4 - (Complex.I / 4) • kgwF2OscPos4 := by
  have h2 := hasVarGrad_kgwF2OscNeg2.add (E := E) hasVarGrad_kgwF2OscPos2
  have h4 := hasVarGrad_kgwF2OscNeg4.add (E := E) hasVarGrad_kgwF2OscPos4
  ext w
  rw [flowDev_kgwF2_eq_osc_sum, lieDerivHInv_add h2 h4 w,
    lieDerivHInv_add hasVarGrad_kgwF2OscNeg2 hasVarGrad_kgwF2OscPos2 w,
    lieDerivHInv_add hasVarGrad_kgwF2OscNeg4 hasVarGrad_kgwF2OscPos4 w,
    congrFun (isPhaseHomogeneous_kgwF2OscNeg2.lieDerivHInv_eq (by decide)) w,
    congrFun (isPhaseHomogeneous_kgwF2OscPos2.lieDerivHInv_eq (by decide)) w,
    congrFun (isPhaseHomogeneous_kgwF2OscNeg4.lieDerivHInv_eq (by decide)) w,
    congrFun (isPhaseHomogeneous_kgwF2OscPos4.lieDerivHInv_eq (by decide)) w,
    inv_I_mul_neg_two, inv_I_mul_pos_two, inv_I_mul_neg_four, inv_I_mul_pos_four]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- First Neumann-chain identity: explicit 8-term Schwartz integral formula for
`L_h^{-1} {F_2}`. -/
theorem lieDerivHInv_flowDev_kgwF2_eq (w : BirkhoffPhaseSpace E) :
    lieDerivHInv (flowDev kgwF2) w =
      -(Complex.I / 16) * (∫ x, Δ w.1 x ^ 2 - Δ (conjSchwartz w.1) x ^ 2) +
        (Complex.I / 16) * (∫ x, (w.1 x * star (w.1 x)) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
        (Complex.I / 128) * (∫ x, w.1 x ^ 4 - star (w.1 x) ^ 4) -
        (Complex.I / 16) * (∫ x, (Δ w.2.1 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
        (Complex.I / 4) *
          (∫ x, (w.2.1 x : ℂ) * (w.1 x * Δ w.1 x - star (w.1 x) * Δ (conjSchwartz w.1) x)) -
        (Complex.I / 4) * (∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
        (1 / 16 : ℂ) *
          (∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x + star (w.1 x) * Δ (conjSchwartz w.1) x)) -
        (1 / 8 : ℂ) * ∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2) := by
  have h1 : (∫ x, Δ w.1 x ^ 2 - Δ (conjSchwartz w.1) x ^ 2) =
      (∫ x, Δ w.1 x ^ 2) - ∫ x, Δ (conjSchwartz w.1) x ^ 2 := by
    simpa [sq] using (integral_sub_schwartz (schwartzMul (Δ w.1) (Δ w.1))
      (schwartzMul (Δ (conjSchwartz w.1)) (Δ (conjSchwartz w.1)))).symm
  have h2 : (∫ x, (w.1 x * star (w.1 x)) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) =
      (∫ x, (w.1 x * star (w.1 x)) * w.1 x ^ 2) -
        ∫ x, (w.1 x * star (w.1 x)) * star (w.1 x) ^ 2 := by
    simpa [sq, mul_sub] using (integral_sub_schwartz
      (schwartzMul (schwartzMul w.1 (conjSchwartz w.1)) (schwartzMul w.1 w.1))
      (schwartzMul (schwartzMul w.1 (conjSchwartz w.1))
        (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)))).symm
  have h3 : (∫ x, w.1 x ^ 4 - star (w.1 x) ^ 4) =
      (∫ x, w.1 x ^ 4) - ∫ x, star (w.1 x) ^ 4 := by
    let q1 : 𝓢(E, ℂ) := schwartzMul (schwartzMul w.1 w.1) (schwartzMul w.1 w.1)
    let q2 : 𝓢(E, ℂ) := schwartzMul (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))
      (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1))
    have hp1 : (∫ x, w.1 x ^ 4) = ∫ x, q1 x := by congr 1; ext x; simp [q1]; ring
    have hp2 : (∫ x, star (w.1 x) ^ 4) = ∫ x, q2 x := by congr 1; ext x; simp [q2]; ring
    have hp3 : (∫ x, w.1 x ^ 4 - star (w.1 x) ^ 4) = ∫ x, (q1 - q2) x := by
      congr 1; ext x; simp [q1, q2]; ring
    rw [hp1, hp2, hp3, integral_sub_schwartz]
  have h4 : (∫ x, (Δ w.2.1 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) =
      (∫ x, (Δ w.2.1 x : ℂ) * w.1 x ^ 2) - ∫ x, (Δ w.2.1 x : ℂ) * star (w.1 x) ^ 2 := by
    simpa [← ofRealSchwartz_laplacian, sq, mul_sub] using (integral_sub_schwartz
      (schwartzMul (ofRealSchwartz (Δ w.2.1)) (schwartzMul w.1 w.1))
      (schwartzMul (ofRealSchwartz (Δ w.2.1))
        (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)))).symm
  have h5 : (∫ x, (w.2.1 x : ℂ) * (w.1 x * Δ w.1 x - star (w.1 x) * Δ (conjSchwartz w.1) x)) =
      (∫ x, (w.2.1 x : ℂ) * (w.1 x * Δ w.1 x)) -
        ∫ x, (w.2.1 x : ℂ) * (star (w.1 x) * Δ (conjSchwartz w.1) x) := by
    simpa [mul_sub] using (integral_sub_schwartz
      (schwartzMul (ofRealSchwartz w.2.1) (schwartzMul w.1 (Δ w.1)))
      (schwartzMul (ofRealSchwartz w.2.1)
        (schwartzMul (conjSchwartz w.1) (Δ (conjSchwartz w.1))))).symm
  have h6 : (∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x ^ 2 - star (w.1 x) ^ 2)) =
      (∫ x, (w.2.1 x : ℂ) ^ 2 * w.1 x ^ 2) - ∫ x, (w.2.1 x : ℂ) ^ 2 * star (w.1 x) ^ 2 := by
    simpa [sq, mul_sub] using (integral_sub_schwartz
      (schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1))
        (schwartzMul w.1 w.1))
      (schwartzMul (schwartzMul (ofRealSchwartz w.2.1) (ofRealSchwartz w.2.1))
        (schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)))).symm
  have h7 := (opPPhiLap_sum_eq w).symm
  have h8 := (opPhiPPhi_sum_eq w).symm
  rw [congrFun lieDerivHInv_flowDev_kgwF2_eq_osc_comb w, h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, kgwF2OscNeg2_def,
    kgwF2OscPos2_def, kgwF2OscNeg4_def, kgwF2OscPos4_def, OscPair2.sum, opPPhiLap, opPhiPPhi,
    pePhi, pePPhi, pePsi, pePsiConj, peLapPsi, peLapPsiConj, PhaseExtractor.laplacian,
    LinearMap.comp_apply, schwartzLaplacianLM_apply, birkhoffPhiLM_apply, birkhoffPPhiLM_apply,
    birkhoffPsiLM_apply, birkhoffPsiConjLM_apply, ofRealSchwartz_apply, conjSchwartz_apply, sq,
    mul_assoc]
  ring_nf; rw [Complex.I_sq]; ring

/-- Global Schwartz variational differentiability of `L_h^{-1} {F_2}`. -/
theorem hasVarGrad_lieDerivHInv_flowDev_kgwF2 :
    HasVarGrad (lieDerivHInv (flowDev (kgwF2 (E := E)))) := by
  rw [lieDerivHInv_flowDev_kgwF2_eq_osc_comb]
  exact (((hasVarGrad_kgwF2OscNeg2.smul _).sub (hasVarGrad_kgwF2OscPos2.smul _)).add
    (hasVarGrad_kgwF2OscNeg4.smul _)).sub (hasVarGrad_kgwF2OscPos4.smul _)

/-- Second Neumann-chain identity: explicit 4-term Schwartz integral formula for
`L_k L_h^{-1} {F_2}`. -/
theorem lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2_eq (w : BirkhoffPhaseSpace E) :
    lieDeriv kgwK (lieDerivHInv (flowDev kgwF2)) w =
      (Complex.I / 4) *
          (∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x - star (w.1 x) * Δ (conjSchwartz w.1) x)) -
        (Complex.I / 2) *
          (∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) -
        (1 / 8 : ℂ) * (∫ x, (w.2.2 x : ℂ) ^ 2 * (w.1 x ^ 2 + star (w.1 x) ^ 2)) -
        (Complex.I / 16) * ∫ x, (Δ w.2.2 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2) := by
  let gDiff : 𝓢(E, ℂ) := schwartzMul w.1 w.1 - schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)
  let gSum : 𝓢(E, ℂ) := schwartzMul w.1 w.1 + schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)
  let gLap : 𝓢(E, ℂ) :=
    schwartzMul w.1 (Δ w.1) - schwartzMul (conjSchwartz w.1) (Δ (conjSchwartz w.1))
  refine lieDeriv_kgwK_eq_of_flowK_quad hasVarGrad_lieDerivHInv_flowDev_kgwF2
    (c₂ := -(Complex.I / 4) * ∫ x, (w.2.2 x : ℂ) ^ 2 * (w.1 x ^ 2 - star (w.1 x) ^ 2)) fun t ↦ ?_
  have ht4 : (∫ x, (Δ (w.2.1 + t • w.2.2) x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) =
      (∫ x, (Δ w.2.1 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
        (t : ℂ) * ∫ x, (Δ w.2.2 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2) := by
    simpa [gDiff, sq] using integral_flowK_laplacian w.2.1 w.2.2 gDiff t
  have ht5 : (∫ x, ((w.2.1 + t • w.2.2) x : ℂ) *
        (w.1 x * Δ w.1 x - star (w.1 x) * Δ (conjSchwartz w.1) x)) =
      (∫ x, (w.2.1 x : ℂ) * (w.1 x * Δ w.1 x - star (w.1 x) * Δ (conjSchwartz w.1) x)) +
        (t : ℂ) *
          ∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x - star (w.1 x) * Δ (conjSchwartz w.1) x) := by
    simpa [gLap] using integral_flowK_linear w.2.1 w.2.2 gLap t
  have ht6 : (∫ x, ((w.2.1 + t • w.2.2) x : ℂ) ^ 2 * (w.1 x ^ 2 - star (w.1 x) ^ 2)) =
      (∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
        (2 : ℂ) * (t : ℂ) *
          (∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
        (t : ℂ) ^ 2 * ∫ x, (w.2.2 x : ℂ) ^ 2 * (w.1 x ^ 2 - star (w.1 x) ^ 2) := by
    simpa [gDiff, sq] using integral_flowK_sq w.2.1 w.2.2 gDiff t
  have ht8 : (∫ x, ((w.2.1 + t • w.2.2) x : ℂ) * (w.2.2 x : ℂ) *
        (w.1 x ^ 2 + star (w.1 x) ^ 2)) =
      (∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) +
        (t : ℂ) * ∫ x, (w.2.2 x : ℂ) ^ 2 * (w.1 x ^ 2 + star (w.1 x) ^ 2) := by
    simpa [gSum, sq] using integral_flowK_mul_pPhi w.2.1 w.2.2 gSum t
  rw [lieDerivHInv_flowDev_kgwF2_eq (flowK t w), lieDerivHInv_flowDev_kgwF2_eq w]
  simp only [flowK_fst, flowK_snd_fst, flowK_snd_snd, ht4, ht5, ht6, ht8]
  ring

private lemma lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2_eq_pairs :
    lieDeriv kgwK (lieDerivHInv (flowDev (kgwF2 (E := E)))) =
      (Complex.I / 4) • opPPhiLap.diff - (Complex.I / 2) • opPhiPPhi.diff -
        (1 / 8 : ℂ) • opPPhiSq.sum - (Complex.I / 16) • opLapPPhi.diff := by
  ext w
  rw [lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2_eq w, ← opPPhiLap_diff_eq, ← opPhiPPhi_diff_eq,
    ← opPPhiSq_sum_eq, ← opLapPPhi_diff_eq]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Global Schwartz variational differentiability of `L_k L_h^{-1} {F_2}`. -/
theorem hasVarGrad_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2 :
    HasVarGrad (lieDeriv kgwK (lieDerivHInv (flowDev (kgwF2 (E := E))))) := by
  rw [lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2_eq_pairs]
  exact (((opPPhiLap.grad_diff.smul _).sub (opPhiPPhi.grad_diff.smul _)).sub
    (opPPhiSq.grad_sum.smul _)).sub (opLapPPhi.grad_diff.smul _)

/-- Zero `flowH`-average property `⟨L_k L_h^{-1} {F_2}⟩ = 0`. -/
theorem flowAvg_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2 :
    flowAvg (lieDeriv kgwK (lieDerivHInv (flowDev (kgwF2 (E := E))))) = 0 := by
  rw [lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2_eq_pairs]
  have h1 := opPPhiLap.grad_diff.smul (E := E) (Complex.I / 4)
  have h2 := opPhiPPhi.grad_diff.smul (E := E) (Complex.I / 2)
  have h3 := opPPhiSq.grad_sum.smul (E := E) (1 / 8 : ℂ)
  have h4 := opLapPPhi.grad_diff.smul (E := E) (Complex.I / 16)
  ext w
  rw [flowAvg_sub ((h1.sub h2).sub h3) h4 w, flowAvg_sub (h1.sub h2) h3 w, flowAvg_sub h1 h2 w,
    flowAvg_smul, flowAvg_smul, flowAvg_smul, flowAvg_smul,
    congrFun opPPhiLap.flowAvg_diff w, congrFun opPhiPPhi.flowAvg_diff w,
    congrFun opPPhiSq.flowAvg_sum w, congrFun opLapPPhi.flowAvg_diff w]
  simp

/-- Third Neumann-chain identity: explicit 4-term Schwartz integral formula for
`L_h^{-1} L_k L_h^{-1} {F_2}`. -/
theorem lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2_eq (w : BirkhoffPhaseSpace E) :
    ((lieDerivHInv ∘ lieDeriv kgwK) (lieDerivHInv (flowDev kgwF2))) w =
      -(1 / 8 : ℂ) *
          (∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x + star (w.1 x) * Δ (conjSchwartz w.1) x)) +
        (1 / 4 : ℂ) *
          (∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) -
        (Complex.I / 16) * (∫ x, (w.2.2 x : ℂ) ^ 2 * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
        (1 / 32 : ℂ) * ∫ x, (Δ w.2.2 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2) := by
  dsimp only [Function.comp_apply]
  rw [lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2_eq_pairs]
  have h1 := opPPhiLap.grad_diff.smul (E := E) (Complex.I / 4)
  have h2 := opPhiPPhi.grad_diff.smul (E := E) (Complex.I / 2)
  have h3 := opPPhiSq.grad_sum.smul (E := E) (1 / 8 : ℂ)
  have h4 := opLapPPhi.grad_diff.smul (E := E) (Complex.I / 16)
  rw [lieDerivHInv_sub ((h1.sub h2).sub h3) h4 w, lieDerivHInv_sub (h1.sub h2) h3 w,
    lieDerivHInv_sub h1 h2 w, lieDerivHInv_smul, lieDerivHInv_smul, lieDerivHInv_smul,
    lieDerivHInv_smul, opPPhiLap.lieDerivHInv_diff w, opPhiPPhi.lieDerivHInv_diff w,
    opPPhiSq.lieDerivHInv_sum w, opLapPPhi.lieDerivHInv_diff w, opPPhiLap_sum_eq, opPhiPPhi_sum_eq,
    opPPhiSq_diff_eq, opLapPPhi_sum_eq]
  ring_nf; rw [Complex.I_sq]; ring

private lemma lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2_eq_pairs :
    ((lieDerivHInv ∘ lieDeriv kgwK) (lieDerivHInv (flowDev (kgwF2 (E := E))))) =
      (-(1 / 8 : ℂ)) • opPPhiLap.sum + (1 / 4 : ℂ) • opPhiPPhi.sum -
        (Complex.I / 16) • opPPhiSq.diff + (1 / 32 : ℂ) • opLapPPhi.sum := by
  ext w
  rw [lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2_eq w, ← opPPhiLap_sum_eq,
    ← opPhiPPhi_sum_eq, ← opPPhiSq_diff_eq, ← opLapPPhi_sum_eq]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Global Schwartz variational differentiability of `L_h^{-1} L_k L_h^{-1} {F_2}`. -/
theorem hasVarGrad_lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2 :
    HasVarGrad ((lieDerivHInv ∘ lieDeriv kgwK) (lieDerivHInv (flowDev (kgwF2 (E := E))))) := by
  rw [lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2_eq_pairs]
  exact (((opPPhiLap.grad_sum.smul _).add (opPhiPPhi.grad_sum.smul _)).sub
    (opPPhiSq.grad_diff.smul _)).add (opLapPPhi.grad_sum.smul _)

/-- Fourth Neumann-chain identity:
`L_k (L_h^{-1} L_k L_h^{-1} {F_2}) = (1 / 4) ∫ p_ϕ² (ψ² + ψ*²)`. -/
theorem lieDeriv_kgwK_iterate_two_kgwF2_eq (w : BirkhoffPhaseSpace E) :
    lieDeriv kgwK (((lieDerivHInv ∘ lieDeriv kgwK)^[1] (lieDerivHInv (flowDev kgwF2)))) w =
      (1 / 4 : ℂ) * ∫ x, (w.2.2 x : ℂ) ^ 2 * (w.1 x ^ 2 + star (w.1 x) ^ 2) := by
  rw [Function.iterate_one]
  let gSum : 𝓢(E, ℂ) := schwartzMul w.1 w.1 + schwartzMul (conjSchwartz w.1) (conjSchwartz w.1)
  refine lieDeriv_kgwK_eq_of_flowK_quad
    hasVarGrad_lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2 (c₂ := 0) fun t ↦ ?_
  have ht2 : (∫ x, ((w.2.1 + t • w.2.2) x : ℂ) * (w.2.2 x : ℂ) *
        (w.1 x ^ 2 + star (w.1 x) ^ 2)) =
      (∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) +
        (t : ℂ) * ∫ x, (w.2.2 x : ℂ) ^ 2 * (w.1 x ^ 2 + star (w.1 x) ^ 2) := by
    simpa [gSum, sq] using integral_flowK_mul_pPhi w.2.1 w.2.2 gSum t
  rw [lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2_eq (flowK t w),
    lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2_eq w]
  simp only [flowK_fst, flowK_snd_fst, flowK_snd_snd, ht2]
  ring

private lemma lieDeriv_kgwK_iterate_two_kgwF2_eq_pair :
    lieDeriv kgwK
        (((lieDerivHInv ∘ lieDeriv kgwK)^[1] (lieDerivHInv (flowDev (kgwF2 (E := E)))))) =
      (1 / 4 : ℂ) • opPPhiSq.sum := by
  ext w; rw [lieDeriv_kgwK_iterate_two_kgwF2_eq w, ← opPPhiSq_sum_eq]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- Global Schwartz variational differentiability of `L_k (L_h^{-1} L_k) L_h^{-1} {F_2}`. -/
theorem hasVarGrad_lieDeriv_kgwK_iterate_two_kgwF2 :
    HasVarGrad (lieDeriv kgwK
      (((lieDerivHInv ∘ lieDeriv kgwK)^[1] (lieDerivHInv (flowDev (kgwF2 (E := E))))))) := by
  rw [lieDeriv_kgwK_iterate_two_kgwF2_eq_pair]
  exact opPPhiSq.grad_sum.smul _

/-- Zero `flowH`-average property `⟨L_k (L_h^{-1} L_k) L_h^{-1} {F_2}⟩ = 0`. -/
theorem flowAvg_lieDeriv_kgwK_iterate_two_kgwF2 :
    flowAvg (lieDeriv kgwK
      (((lieDerivHInv ∘ lieDeriv kgwK)^[1] (lieDerivHInv (flowDev (kgwF2 (E := E))))))) = 0 := by
  rw [lieDeriv_kgwK_iterate_two_kgwF2_eq_pair]
  ext w; rw [flowAvg_smul, congrFun opPPhiSq.flowAvg_sum w]; simp

/-- Fifth Neumann-chain identity:
`(L_h^{-1} L_k)^2 L_h^{-1} {F_2} = (i / 8) ∫ p_ϕ² (ψ² - ψ*²)`. -/
theorem lieDerivHInv_iterate_two_kgwF2_eq (w : BirkhoffPhaseSpace E) :
    ((lieDerivHInv ∘ lieDeriv kgwK)^[2] (lieDerivHInv (flowDev kgwF2))) w =
      (Complex.I / 8) * ∫ x, (w.2.2 x : ℂ) ^ 2 * (w.1 x ^ 2 - star (w.1 x) ^ 2) := by
  change lieDerivHInv (lieDeriv kgwK
    (((lieDerivHInv ∘ lieDeriv kgwK)^[1] (lieDerivHInv (flowDev kgwF2))))) w = _
  rw [lieDeriv_kgwK_iterate_two_kgwF2_eq_pair, lieDerivHInv_smul, opPPhiSq.lieDerivHInv_sum w,
    opPPhiSq_diff_eq]
  ring

private lemma lieDerivHInv_iterate_two_kgwF2_eq_pair :
    ((lieDerivHInv ∘ lieDeriv kgwK)^[2] (lieDerivHInv (flowDev (kgwF2 (E := E))))) =
      (Complex.I / 8) • opPPhiSq.diff := by
  ext w; rw [lieDerivHInv_iterate_two_kgwF2_eq w, ← opPPhiSq_diff_eq]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- Global Schwartz variational differentiability of `(L_h^{-1} L_k)^2 L_h^{-1} {F_2}`. -/
theorem hasVarGrad_lieDerivHInv_iterate_two_kgwF2 :
    HasVarGrad
      ((lieDerivHInv ∘ lieDeriv kgwK)^[2] (lieDerivHInv (flowDev (kgwF2 (E := E))))) := by
  rw [lieDerivHInv_iterate_two_kgwF2_eq_pair]
  exact opPPhiSq.grad_diff.smul _

/-- Exact cubic `L_k` termination `L_k (L_h^{-1} L_k)^2 L_h^{-1} {F_2} = 0` of the Neumann chain
for `{F_2}`. -/
theorem lieDeriv_kgwK_iterate_three_kgwF2_eq_zero :
    lieDeriv kgwK
      ((lieDerivHInv ∘ lieDeriv kgwK)^[2] (lieDerivHInv (flowDev (kgwF2 (E := E))))) = 0 := by
  ext w
  refine lieDeriv_kgwK_eq_of_flowK_quad hasVarGrad_lieDerivHInv_iterate_two_kgwF2 (c₂ := 0)
    fun t ↦ ?_
  rw [lieDerivHInv_iterate_two_kgwF2_eq (flowK t w), lieDerivHInv_iterate_two_kgwF2_eq w]
  simp [flowK_fst, flowK_snd_snd]

/-! ### 3. Second-Order Generating Hamiltonian `G_2` and Homological Equation -/

/-- Second-order generating Hamiltonian
`G_2 := (1 - L_h^{-1} L_k + (L_h^{-1} L_k)^2) L_h^{-1} {F_2}` defined via
`homologicalGen 2 kgwF2`. -/
def kgwG2 : BirkhoffPhaseSpace E → ℂ := homologicalGen 2 kgwF2

/-- Definitional expansion of `kgwG2`. -/
theorem kgwG2_def : kgwG2 (E := E) = homologicalGen 2 kgwF2 := by rfl

@[simp] theorem kgwG2_apply (w : BirkhoffPhaseSpace E) : kgwG2 w = homologicalGen 2 kgwF2 w := by
  rfl

private lemma neumann_term_kgwG2_eq_zero {m : ℕ} (hm : 3 ≤ m) :
    (lieDerivHInv ∘ lieDeriv kgwK)^[m] (lieDerivHInv (flowDev (kgwF2 (E := E)))) = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  induction k with
  | zero =>
    change lieDerivHInv (lieDeriv kgwK
      ((lieDerivHInv ∘ lieDeriv kgwK)^[2] (lieDerivHInv (flowDev kgwF2)))) = 0
    rw [lieDeriv_kgwK_iterate_three_kgwF2_eq_zero]; ext w; exact lieDerivHInv_zero w
  | succ j ih =>
    rw [show j + 1 + 3 = (j + 3) + 1 by omega, Function.iterate_succ_apply', ih (by omega)]
    ext w
    have h0 : lieDeriv kgwK (0 : BirkhoffPhaseSpace E → ℂ) = 0 :=
      funext (lieDeriv_const_right kgwK 0)
    simp [h0]

/-- Exact convergence of the full infinite operator Neumann series
`∑_{m=0}^∞ (-1)^m ((L_h^{-1} L_k)^m L_h^{-1} {F_2})(w)` to `kgwG2 w`. -/
theorem hasSum_neumann_kgwG2 (w : BirkhoffPhaseSpace E) :
    HasSum
      (fun m : ℕ ↦
        ((-1 : ℂ) ^ m) * ((lieDerivHInv ∘ lieDeriv kgwK)^[m] (lieDerivHInv (flowDev kgwF2))) w)
      (kgwG2 w) := by
  have heq : kgwG2 w = ∑ m ∈ Finset.range 3,
      ((-1 : ℂ) ^ m) * ((lieDerivHInv ∘ lieDeriv kgwK)^[m] (lieDerivHInv (flowDev kgwF2))) w := by
    rw [kgwG2_apply, homologicalGen_def, Finset.sum_apply]; rfl
  rw [heq]; exact hasSum_sum_of_ne_finset_zero fun m hm ↦ by
    rw [neumann_term_kgwG2_eq_zero (Nat.le_of_not_lt (Finset.mem_range.not.mp hm)),
      Pi.zero_apply, mul_zero]

/-- Explicit 10-term Schwartz integral formula for the second-order generating Hamiltonian
`kgwG2`. -/
theorem kgwG2_eq_explicit (w : BirkhoffPhaseSpace E) :
    kgwG2 w =
      (-(Complex.I / 16) * ∫ x, (Δ w.1 x ^ 2 - Δ (conjSchwartz w.1) x ^ 2)) +
      ((Complex.I / 16) * ∫ x, (w.1 x * star (w.1 x)) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
      ((Complex.I / 128) * ∫ x, (w.1 x ^ 4 - star (w.1 x) ^ 4)) -
      ((Complex.I / 16) * ∫ x, (Δ w.2.1 x : ℂ) * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
      ((Complex.I / 4) *
        ∫ x, (w.2.1 x : ℂ) * (w.1 x * Δ w.1 x - star (w.1 x) * Δ (conjSchwartz w.1) x)) -
      ((Complex.I / 4) * ∫ x, (w.2.1 x : ℂ) ^ 2 * (w.1 x ^ 2 - star (w.1 x) ^ 2)) +
      ((3 / 16 : ℂ) *
        ∫ x, (w.2.2 x : ℂ) * (w.1 x * Δ w.1 x + star (w.1 x) * Δ (conjSchwartz w.1) x)) -
      ((3 / 8 : ℂ) * ∫ x, (w.2.1 x : ℂ) * (w.2.2 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) +
      ((3 * Complex.I / 16) * ∫ x, (w.2.2 x : ℂ) ^ 2 * (w.1 x ^ 2 - star (w.1 x) ^ 2)) -
      ((1 / 32 : ℂ) * ∫ x, (Δ w.2.2 x : ℂ) * (w.1 x ^ 2 + star (w.1 x) ^ 2)) := by
  rw [kgwG2_apply, homologicalGen_def, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Pi.add_apply, pow_zero, one_smul, pow_one, Function.iterate_zero_apply,
    Function.iterate_one, neg_one_smul, Pi.neg_apply, neg_one_sq]
  rw [lieDerivHInv_flowDev_kgwF2_eq w,
    lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2_eq w,
    lieDerivHInv_iterate_two_kgwF2_eq w]
  ring

private lemma homologicalGen_two_kgwF2_props :
    HasVarGrad (kgwG2 (E := E)) ∧ flowAvg (kgwG2 (E := E)) = 0 ∧
      lieDeriv kgwH0 (kgwG2 (E := E)) = flowDev kgwF2 ∧
      -lieDeriv kgwH0 (kgwG2 (E := E)) + kgwF2 = kgwZ2 := by
  rw [kgwG2_def, kgwZ2_def]
  refine homologicalGen_solves 2 hasVarGrad_kgwF2 (fun m hm ↦ ?_) (fun m hm ↦ ?_)
    lieDeriv_kgwK_iterate_three_kgwF2_eq_zero
  · interval_cases m
    · exact hasVarGrad_lieDerivHInv_flowDev_kgwF2
    · exact hasVarGrad_lieDerivHInv_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2
    · exact hasVarGrad_lieDerivHInv_iterate_two_kgwF2
  · interval_cases m
    · exact ⟨hasVarGrad_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2,
        flowAvg_lieDeriv_kgwK_lieDerivHInv_flowDev_kgwF2⟩
    · exact ⟨hasVarGrad_lieDeriv_kgwK_iterate_two_kgwF2,
        flowAvg_lieDeriv_kgwK_iterate_two_kgwF2⟩

/-- Global Schwartz variational differentiability of `kgwG2`. -/
theorem hasVarGrad_kgwG2 : HasVarGrad (kgwG2 (E := E)) := homologicalGen_two_kgwF2_props.1

/-- Zero `flowH`-average property `⟨G_2⟩ = 0` of the second-order generator `kgwG2`. -/
theorem flowAvg_kgwG2 : flowAvg (kgwG2 (E := E)) = 0 := homologicalGen_two_kgwF2_props.2.1

/-- Second-order homological equation in deviation form: `L_{H_0} G_2 = {F_2}`. -/
theorem lieDeriv_kgwH0_kgwG2 : lieDeriv kgwH0 (kgwG2 (E := E)) = flowDev kgwF2 :=
  homologicalGen_two_kgwF2_props.2.2.1

/-- Second-order homological equation `-L_{H_0} G_2 + F_2 = Z_2` on `BirkhoffPhaseSpace E`. -/
theorem secondOrder_homological_eq : -lieDeriv kgwH0 (kgwG2 (E := E)) + kgwF2 = kgwZ2 :=
  homologicalGen_two_kgwF2_props.2.2.2

/-- Antisymmetric Lie-derivative form `L_{G_2} H_0 = Z_2 - F_2` of the second-order homological
equation. -/
theorem lieDeriv_kgwG2_kgwH0 : lieDeriv kgwG2 (kgwH0 (E := E)) = kgwZ2 - kgwF2 := by
  ext w; have h := congrFun (secondOrder_homological_eq (E := E)) w
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply] at h ⊢
  rw [lieDeriv_antisymm kgwG2 kgwH0 w]; linear_combination h

end SecondOrderGenerator

end Papers.arxiv_2504_20576
