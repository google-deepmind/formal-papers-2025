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

public import Papers.arxiv_2504_20576.SecondOrderGenerator
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# Polynomial Local Schwartz Field Integrals and All-Order Lie-Derivative Closure

This module constructs the differential algebra `IsDiffFieldPoly` of polynomial local Schwartz
fields and the Poisson algebra `IsLocalPolyFunctional` of polynomial local Schwartz functionals on
`BirkhoffPhaseSpace E` under standard Lean axioms (`arXiv:2504.20576v2`, Marangon, Ponno, and
Zanelli), proving closure under `fieldPoissonBracket`, `lieDeriv`, `(lieDeriv K)^[n] F`, and
`lieSeries` together with `HasVarGrad` for the Klein--Gordon--Wave normal-form hierarchy.

## Main declarations
- `Papers.«arxiv-2504.20576».IsBaseDiffExtractor`, `Papers.«arxiv-2504.20576».diffExtractorProd`,
  `Papers.«arxiv-2504.20576».IsDiffMonomial`, `Papers.«arxiv-2504.20576».IsDiffFieldPoly`,
  `Papers.«arxiv-2504.20576».IsBaseDiffExtractor.exists_adjoint`
- `Papers.«arxiv-2504.20576».IsLocalPolyFunctional`, `.hasVarGrad`, `.exists_varGradAt_eq`,
  `.fieldPoissonBracket`, `.lieDeriv`, `.iterate_lieDeriv`, `.lieSeries`
- `Papers.«arxiv-2504.20576».isLocalPolyFunctional_integral_Ph2` and KGW hierarchy memberships
  `isLocalPolyFunctional_kgw{H,K,H0,H1,Ham,Z1,G1,F2,Z2,G2}`

## Source correspondence
`main.tex` (`arXiv:2504.20576v2`): Subsection 2.1
(`\label{def:lieDeriv}`, `\label{lem:flowComposition}`), Section 3 (`\label{thm:normalForm}`),
and Section 4 (`\label{sec:normalFormComputation}`, `\eqref{eq:KGW_transformedHam}`).

-/

public section
noncomputable section
namespace Papers.arxiv_2504_20576

open MeasureTheory Filter
open scoped SchwartzMap LineDeriv Laplacian

/-! ### 1. Base Differential Extractors and Differential Schwartz Field Polynomials -/

section DiffFieldPoly
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Real-linear Schwartz field extractors on `BirkhoffPhaseSpace E` generated from `ψ`, `ψ*`,
`ϕ`, and `p_ϕ` by iterated directional differentiation `∂_{v}`. -/
inductive IsBaseDiffExtractor : (BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)) → Prop
  /-- Massive Birkhoff field extractor `w ↦ ψ`. -/
  | psi : IsBaseDiffExtractor birkhoffPsiLM
  /-- Conjugate massive Birkhoff field extractor `w ↦ ψ*`. -/
  | psiConj : IsBaseDiffExtractor birkhoffPsiConjLM
  /-- Real wave field extractor `w ↦ (ϕ : 𝓢(E, ℂ))`. -/
  | phi : IsBaseDiffExtractor birkhoffPhiLM
  /-- Real wave momentum extractor `w ↦ (p_ϕ : 𝓢(E, ℂ))`. -/
  | pPhi : IsBaseDiffExtractor birkhoffPPhiLM
  /-- Directional derivative `w ↦ ∂_{v} (L w)` of a base differential extractor `L`. -/
  | lineDeriv (v : E) {L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)} :
      IsBaseDiffExtractor L → IsBaseDiffExtractor ((schwartzLineDerivLM v).comp L)

/-- Pointwise Schwartz product of a non-empty list `(L :: rest)` of linear field extractors. -/
def diffExtractorProd (L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)) :
    List (BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)) → BirkhoffPhaseSpace E → 𝓢(E, ℂ)
  | [] => fun w ↦ L w
  | L' :: rest => fun w ↦ schwartzMul (L w) (diffExtractorProd L' rest w)

@[simp] theorem diffExtractorProd_nil (L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))
    (w : BirkhoffPhaseSpace E) : diffExtractorProd L [] w = L w := by rfl
@[simp] theorem diffExtractorProd_cons (L L' : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))
    (rest : List (BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))) (w : BirkhoffPhaseSpace E) :
    diffExtractorProd L (L' :: rest) w = schwartzMul (L w) (diffExtractorProd L' rest w) := by rfl

/-- Concatenation rule for non-empty products of linear Schwartz field extractors. -/
theorem schwartzMul_diffExtractorProd (L₁ : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))
    (rest₁ : List (BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)))
    (L₂ : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))
    (rest₂ : List (BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))) (w : BirkhoffPhaseSpace E) :
    schwartzMul (diffExtractorProd L₁ rest₁ w) (diffExtractorProd L₂ rest₂ w) =
      diffExtractorProd L₁ (rest₁ ++ L₂ :: rest₂) w := by
  induction rest₁ generalizing L₁ with
  | nil => rfl
  | cons M _ ih => simp only [diffExtractorProd_cons, List.cons_append, schwartzMul_assoc, ih M]

/-- Non-empty product monomial `w ↦ ∏_k L_k w` of base differential Schwartz field extractors. -/
def IsDiffMonomial (P : BirkhoffPhaseSpace E → 𝓢(E, ℂ)) : Prop :=
  ∃ (L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)) (rest : List (BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))),
    IsBaseDiffExtractor L ∧ (∀ M ∈ rest, IsBaseDiffExtractor M) ∧ P = diffExtractorProd L rest

theorem isDiffMonomial_def (P : BirkhoffPhaseSpace E → 𝓢(E, ℂ)) :
    IsDiffMonomial P ↔ ∃ (L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))
      (rest : List (BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))),
      IsBaseDiffExtractor L ∧ (∀ M ∈ rest, IsBaseDiffExtractor M) ∧
        P = diffExtractorProd L rest := by rfl

/-- Every base differential field extractor defines a degree-`1` differential Schwartz monomial. -/
theorem IsBaseDiffExtractor.isDiffMonomial {L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)}
    (hL : IsBaseDiffExtractor L) : IsDiffMonomial (fun w ↦ L w) := ⟨L, [], hL, by simp, rfl⟩

/-- Pointwise Schwartz product of two differential monomials is a differential monomial. -/
theorem IsDiffMonomial.schwartzMul {P Q : BirkhoffPhaseSpace E → 𝓢(E, ℂ)}
    (hP : IsDiffMonomial P) (hQ : IsDiffMonomial Q) :
    IsDiffMonomial (fun w ↦ schwartzMul (P w) (Q w)) := by
  rcases hP with ⟨L₁, rest₁, hL₁, hrest₁, rfl⟩; rcases hQ with ⟨L₂, rest₂, hL₂, hrest₂, rfl⟩
  refine ⟨L₁, rest₁ ++ L₂ :: rest₂, hL₁, ?_,
    funext (schwartzMul_diffExtractorProd L₁ rest₁ L₂ rest₂)⟩
  simp only [List.mem_append, List.mem_cons]
  rintro M (h1 | rfl | h2); exacts [hrest₁ M h1, hL₂, hrest₂ M h2]

/-- Complex differential algebra of polynomial Schwartz fields on `BirkhoffPhaseSpace E`, spanned
over `ℂ` by non-empty monomials `IsDiffMonomial`. -/
inductive IsDiffFieldPoly : (BirkhoffPhaseSpace E → 𝓢(E, ℂ)) → Prop
  /-- Zero Schwartz field map. -/
  | zero : IsDiffFieldPoly 0
  /-- Monomial generator `∏_k L_k w`. -/
  | monomial {P : BirkhoffPhaseSpace E → 𝓢(E, ℂ)} : IsDiffMonomial P → IsDiffFieldPoly P
  /-- Pointwise sum of differential polynomial Schwartz fields. -/
  | add {P Q : BirkhoffPhaseSpace E → 𝓢(E, ℂ)} :
      IsDiffFieldPoly P → IsDiffFieldPoly Q → IsDiffFieldPoly (P + Q)
  /-- Complex scalar multiple of a differential polynomial Schwartz field. -/
  | smul (c : ℂ) {P : BirkhoffPhaseSpace E → 𝓢(E, ℂ)} :
      IsDiffFieldPoly P → IsDiffFieldPoly (c • P)

/-- Extensionality transport for `IsDiffFieldPoly`. -/
theorem IsDiffFieldPoly.congr {P₁ P₂ : BirkhoffPhaseSpace E → 𝓢(E, ℂ)}
    (hP : IsDiffFieldPoly P₁) (heq : ∀ w, P₁ w = P₂ w) : IsDiffFieldPoly P₂ := funext heq ▸ hP
/-- Every differential monomial belongs to `IsDiffFieldPoly`. -/
theorem IsDiffMonomial.isDiffFieldPoly {P : BirkhoffPhaseSpace E → 𝓢(E, ℂ)}
    (hP : IsDiffMonomial P) : IsDiffFieldPoly P := IsDiffFieldPoly.monomial hP
/-- Every base differential extractor belongs to `IsDiffFieldPoly`. -/
theorem IsBaseDiffExtractor.isDiffFieldPoly {L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)}
    (hL : IsBaseDiffExtractor L) : IsDiffFieldPoly (fun w ↦ L w) :=
  hL.isDiffMonomial.isDiffFieldPoly
/-- Negation closure of `IsDiffFieldPoly`. -/
theorem IsDiffFieldPoly.neg {P : BirkhoffPhaseSpace E → 𝓢(E, ℂ)} (hP : IsDiffFieldPoly P) :
    IsDiffFieldPoly (-P) := (hP.smul (-1 : ℂ)).congr fun _ ↦ by ext x; simp
/-- Subtraction closure of `IsDiffFieldPoly`. -/
theorem IsDiffFieldPoly.sub {P Q : BirkhoffPhaseSpace E → 𝓢(E, ℂ)}
    (hP : IsDiffFieldPoly P) (hQ : IsDiffFieldPoly Q) : IsDiffFieldPoly (P - Q) :=
  (hP.add hQ.neg).congr fun w ↦ (sub_eq_add_neg (P w) (Q w)).symm
/-- Real scalar multiplication closure of `IsDiffFieldPoly`. -/
theorem IsDiffFieldPoly.real_smul (r : ℝ) {P : BirkhoffPhaseSpace E → 𝓢(E, ℂ)}
    (hP : IsDiffFieldPoly P) : IsDiffFieldPoly (r • P) :=
  (hP.smul (r : ℂ)).congr fun _ ↦ by ext x; simp [Complex.real_smul]
/-- Finite-sum closure of `IsDiffFieldPoly`. -/
theorem IsDiffFieldPoly.sum {ι : Type*} (s : Finset ι)
    {P : ι → BirkhoffPhaseSpace E → 𝓢(E, ℂ)} (hP : ∀ i ∈ s, IsDiffFieldPoly (P i)) :
    IsDiffFieldPoly (fun w ↦ ∑ i ∈ s, P i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsDiffFieldPoly.zero.congr fun _ ↦ by simp
  | insert a s ha ih =>
    exact ((hP a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hP i (Finset.mem_insert_of_mem hi))).congr fun _ ↦ by
        simp [Finset.sum_insert ha]

/-- Pointwise Schwartz multiplication closure of `IsDiffFieldPoly`. -/
theorem IsDiffFieldPoly.schwartzMul {P Q : BirkhoffPhaseSpace E → 𝓢(E, ℂ)}
    (hP : IsDiffFieldPoly P) (hQ : IsDiffFieldPoly Q) :
    IsDiffFieldPoly (fun w ↦ schwartzMul (P w) (Q w)) := by
  induction hP with
  | zero => exact IsDiffFieldPoly.zero.congr fun w ↦ (zero_schwartzMul (Q w)).symm
  | add _ _ ih₁ ih₂ => exact (ih₁.add ih₂).congr fun w ↦ (add_schwartzMul _ _ (Q w)).symm
  | smul c _ ih => exact (ih.smul c).congr fun w ↦ (smul_schwartzMul c _ (Q w)).symm
  | monomial hmP =>
    induction hQ with
    | zero => exact IsDiffFieldPoly.zero.congr fun _ ↦ (schwartzMul_zero _).symm
    | monomial hmQ => exact (hmP.schwartzMul hmQ).isDiffFieldPoly
    | add _ _ ih₁ ih₂ => exact (ih₁.add ih₂).congr fun _ ↦ (schwartzMul_add _ _ _).symm
    | smul c _ ih => exact (ih.smul c).congr fun _ ↦ (schwartzMul_smul c _ _).symm

private lemma isDiffFieldPoly_lineDeriv_prod (v : E) (L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))
    (rest : List (BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)))
    (hL : IsBaseDiffExtractor L) (hrest : ∀ M ∈ rest, IsBaseDiffExtractor M) :
    IsDiffFieldPoly (fun w ↦ ∂_{v} (diffExtractorProd L rest w)) := by
  induction rest generalizing L with
  | nil => exact (hL.lineDeriv v).isDiffFieldPoly.congr fun _ ↦ by simp
  | cons L' rest' ih =>
    have hL' := hrest L' List.mem_cons_self
    have hrest' := fun M hM ↦ hrest M (List.mem_cons_of_mem L' hM)
    exact (((hL.lineDeriv v).isDiffFieldPoly.schwartzMul
      (IsDiffFieldPoly.monomial ⟨L', rest', hL', hrest', rfl⟩)).add
      (hL.isDiffFieldPoly.schwartzMul (ih L' hL' hrest'))).congr fun _ ↦ by
        simp [lineDerivOp_schwartzMul]

/-- Directional differentiation closure `P ↦ (w ↦ ∂_{v} (P w))` of `IsDiffFieldPoly`. -/
theorem IsDiffFieldPoly.lineDeriv (v : E) {P : BirkhoffPhaseSpace E → 𝓢(E, ℂ)}
    (hP : IsDiffFieldPoly P) : IsDiffFieldPoly (fun w ↦ ∂_{v} (P w)) := by
  induction hP with
  | zero => exact IsDiffFieldPoly.zero.congr fun _ ↦ (LineDeriv.lineDerivOp_zero v).symm
  | monomial hm =>
    rcases hm with ⟨L, rest, hL, hrest, rfl⟩; exact isDiffFieldPoly_lineDeriv_prod v L rest hL hrest
  | add _ _ ih₁ ih₂ => exact (ih₁.add ih₂).congr fun _ ↦ (LineDeriv.lineDerivOp_add v _ _).symm
  | smul c _ ih => exact (ih.smul c).congr fun _ ↦ (LineDeriv.lineDerivOp_smul v c _).symm

/-- Laplacian closure `P ↦ (w ↦ Δ (P w))` of `IsDiffFieldPoly` on finite-dimensional `E`. -/
theorem IsDiffFieldPoly.laplacian [FiniteDimensional ℝ E] {P : BirkhoffPhaseSpace E → 𝓢(E, ℂ)}
    (hP : IsDiffFieldPoly P) : IsDiffFieldPoly (fun w ↦ Δ (P w)) := by
  set b := stdOrthonormalBasis ℝ E
  exact (IsDiffFieldPoly.sum Finset.univ (P := fun i w ↦ ∂_{b i} (∂_{b i} (P w)))
    (fun i _ ↦ (hP.lineDeriv (b i)).lineDeriv (b i))).congr fun _ ↦ by
      rw [SchwartzMap.laplacian_eq_sum b]

/-- Gradient dot-product closure `(P, Q) ↦ (w ↦ gradDot (P w) (Q w))` of `IsDiffFieldPoly`. -/
theorem IsDiffFieldPoly.gradDot [FiniteDimensional ℝ E]
    {P Q : BirkhoffPhaseSpace E → 𝓢(E, ℂ)} (hP : IsDiffFieldPoly P) (hQ : IsDiffFieldPoly Q) :
    IsDiffFieldPoly (fun w ↦ arxiv_2504_20576.gradDot (P w) (Q w)) := by
  set b := stdOrthonormalBasis ℝ E
  exact (IsDiffFieldPoly.sum Finset.univ
    (P := fun i w ↦ arxiv_2504_20576.schwartzMul (∂_{b i} (P w)) (∂_{b i} (Q w)))
    (fun i _ ↦ (hP.lineDeriv (b i)).schwartzMul (hQ.lineDeriv (b i)))).congr fun w ↦
      (gradDot_def (P w) (Q w)).symm

private lemma isDiffFieldPoly_psi : IsDiffFieldPoly (fun w : BirkhoffPhaseSpace E ↦ w.1) :=
  IsBaseDiffExtractor.psi.isDiffFieldPoly.congr birkhoffPsiLM_apply
private lemma isDiffFieldPoly_psiConj :
    IsDiffFieldPoly (fun w : BirkhoffPhaseSpace E ↦ conjSchwartz w.1) :=
  IsBaseDiffExtractor.psiConj.isDiffFieldPoly.congr birkhoffPsiConjLM_apply
private lemma isDiffFieldPoly_phi :
    IsDiffFieldPoly (fun w : BirkhoffPhaseSpace E ↦ ofRealSchwartz w.2.1) :=
  IsBaseDiffExtractor.phi.isDiffFieldPoly.congr birkhoffPhiLM_apply
private lemma isDiffFieldPoly_pPhi :
    IsDiffFieldPoly (fun w : BirkhoffPhaseSpace E ↦ ofRealSchwartz w.2.2) :=
  IsBaseDiffExtractor.pPhi.isDiffFieldPoly.congr birkhoffPPhiLM_apply

private def IsDiffPolyVarGrad (G : BirkhoffPhaseSpace E → VarGrad E) : Prop :=
  IsDiffFieldPoly (fun w ↦ (G w).dPsi) ∧ IsDiffFieldPoly (fun w ↦ (G w).dPsiConj) ∧
    IsDiffFieldPoly (fun w ↦ (G w).dPhi) ∧ IsDiffFieldPoly (fun w ↦ (G w).dPPhi)
private lemma IsDiffPolyVarGrad.zero :
    IsDiffPolyVarGrad (0 : BirkhoffPhaseSpace E → VarGrad E) := ⟨.zero, .zero, .zero, .zero⟩
private lemma IsDiffPolyVarGrad.add {G₁ G₂ : BirkhoffPhaseSpace E → VarGrad E}
    (h₁ : IsDiffPolyVarGrad G₁) (h₂ : IsDiffPolyVarGrad G₂) : IsDiffPolyVarGrad (G₁ + G₂) :=
  ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, h₁.2.2.1.add h₂.2.2.1, h₁.2.2.2.add h₂.2.2.2⟩
private lemma IsDiffPolyVarGrad.neg {G : BirkhoffPhaseSpace E → VarGrad E}
    (h : IsDiffPolyVarGrad G) : IsDiffPolyVarGrad (-G) :=
  ⟨h.1.neg, h.2.1.neg, h.2.2.1.neg, h.2.2.2.neg⟩
private lemma IsDiffPolyVarGrad.smul (c : ℂ) {G : BirkhoffPhaseSpace E → VarGrad E}
    (h : IsDiffPolyVarGrad G) : IsDiffPolyVarGrad (c • G) :=
  ⟨h.1.smul c, h.2.1.smul c, h.2.2.1.smul c, h.2.2.2.smul c⟩
private lemma IsDiffPolyVarGrad.congr {G₁ G₂ : BirkhoffPhaseSpace E → VarGrad E}
    (h : IsDiffPolyVarGrad G₁) (heq : ∀ w, G₁ w = G₂ w) : IsDiffPolyVarGrad G₂ := funext heq ▸ h

/-- Every base differential field extractor `L` admits a formal variational adjoint
`adj : 𝓢(E, ℂ) → VarGrad E` whose four components preserve `IsDiffFieldPoly`. -/
theorem IsBaseDiffExtractor.exists_adjoint [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)} (hL : IsBaseDiffExtractor L) :
    ∃ adj : 𝓢(E, ℂ) → VarGrad E, HasBirkhoffAdjoint L adj ∧
      ∀ {P : BirkhoffPhaseSpace E → 𝓢(E, ℂ)}, IsDiffFieldPoly P →
        IsDiffFieldPoly (fun w ↦ (adj (P w)).dPsi) ∧
          IsDiffFieldPoly (fun w ↦ (adj (P w)).dPsiConj) ∧
          IsDiffFieldPoly (fun w ↦ (adj (P w)).dPhi) ∧
          IsDiffFieldPoly (fun w ↦ (adj (P w)).dPPhi) := by
  induction hL with
  | psi =>
    exact ⟨(⟨·, 0, 0, 0⟩), hasBirkhoffAdjoint_birkhoffPsiLM, fun h ↦ ⟨h, .zero, .zero, .zero⟩⟩
  | psiConj =>
    exact ⟨(⟨0, ·, 0, 0⟩), hasBirkhoffAdjoint_birkhoffPsiConjLM, fun h ↦ ⟨.zero, h, .zero, .zero⟩⟩
  | phi =>
    exact ⟨(⟨0, 0, ·, 0⟩), hasBirkhoffAdjoint_birkhoffPhiLM, fun h ↦ ⟨.zero, .zero, h, .zero⟩⟩
  | pPhi =>
    exact ⟨(⟨0, 0, 0, ·⟩), hasBirkhoffAdjoint_birkhoffPPhiLM, fun h ↦ ⟨.zero, .zero, .zero, h⟩⟩
  | lineDeriv v _ ih =>
    rcases ih with ⟨adj, hadj, hpoly⟩
    exact ⟨fun f ↦ -adj (∂_{v} f), hadj.lineDeriv v,
      fun hP ↦ IsDiffPolyVarGrad.neg (hpoly (hP.lineDeriv v))⟩

end DiffFieldPoly

/-! ### 2. Local Polynomial Functionals, Variational Gradients, and Poisson / Lie Closure -/

section LocalPolyFunctionals
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def HasSchwartzFDerivAt0 {n : ℕ} (Φ : (Fin n → ℝ) → 𝓢(E, ℂ))
    (f₀ : 𝓢(E, ℂ)) (df : Fin n → 𝓢(E, ℂ)) : Prop :=
  Φ 0 = f₀ ∧ ∃ (m : ℕ) (c : Fin m → (Fin n → ℝ) → ℂ)
    (dc : Fin m → (Fin n → ℝ) →L[ℝ] ℂ) (g : Fin m → 𝓢(E, ℂ)),
    (∀ a, HasFDerivAt (c a) (dc a) 0) ∧ (∀ p, Φ p = ∑ a, c a p • g a) ∧
    (∀ j x, ∑ a, dc a (Pi.single j 1) * g a x = df j x)

private abbrev coordProj {n : ℕ} (i : Fin n) : (Fin n → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i

private lemma hasSchwartzFDerivAt0_linear {n : ℕ} (L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))
    (w : BirkhoffPhaseSpace E) (δw : Fin n → BirkhoffPhaseSpace E) :
    HasSchwartzFDerivAt0 (fun p : Fin n → ℝ ↦ L (w + ∑ i, p i • δw i)) (L w) (L ∘ δw) := by
  refine ⟨by simp, n + 1, Fin.cases (fun _ ↦ 1) (fun i p ↦ (p i : ℂ)),
    Fin.cases 0 (fun i ↦ Complex.ofRealCLM.comp (coordProj i)), Fin.cases (L w) (L ∘ δw),
    Fin.cases (hasFDerivAt_const 1 (0 : Fin n → ℝ)) fun i ↦
      Complex.ofRealCLM.hasFDerivAt.comp (0 : Fin n → ℝ) (coordProj i).hasFDerivAt,
    fun p ↦ ?_, fun j x ↦ ?_⟩
  · dsimp only; rw [Fin.sum_univ_succ, map_add, map_sum]
    simp only [Fin.cases_zero, one_smul, Fin.cases_succ, map_smul, Function.comp_apply]; rfl
  · rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, zero_apply, zero_mul, zero_add,
      Fin.cases_succ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      Complex.ofRealCLM_apply, Pi.single_apply, apply_ite Complex.ofReal, Complex.ofReal_one,
      Complex.ofReal_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Function.comp_apply]

private lemma HasSchwartzFDerivAt0.mul {n : ℕ} {Φ Ψ : (Fin n → ℝ) → 𝓢(E, ℂ)}
    {a₀ b₀ : 𝓢(E, ℂ)} {da db : Fin n → 𝓢(E, ℂ)}
    (hΦ : HasSchwartzFDerivAt0 Φ a₀ da) (hΨ : HasSchwartzFDerivAt0 Ψ b₀ db) :
    HasSchwartzFDerivAt0 (fun p ↦ schwartzMul (Φ p) (Ψ p))
      (schwartzMul a₀ b₀) (fun j ↦ schwartzMul a₀ (db j) + schwartzMul (da j) b₀) := by
  rcases hΦ with ⟨hΦ0, m₁, c₁, dc₁, g₁, hc₁, hΦeq, hda⟩
  rcases hΨ with ⟨hΨ0, m₂, c₂, dc₂, g₂, hc₂, hΨeq, hdb⟩
  let eqv := finProdFinEquiv (m := m₁) (n := m₂)
  refine ⟨by simp [hΦ0, hΨ0], m₁ * m₂, fun k p ↦ c₁ (eqv.symm k).1 p * c₂ (eqv.symm k).2 p,
    fun k ↦ c₁ (eqv.symm k).1 0 • dc₂ (eqv.symm k).2 + c₂ (eqv.symm k).2 0 • dc₁ (eqv.symm k).1,
    fun k ↦ schwartzMul (g₁ (eqv.symm k).1) (g₂ (eqv.symm k).2),
    fun k ↦ (hc₁ _).fun_mul (hc₂ _), fun p ↦ ?_, fun j x ↦ ?_⟩
  · ext x; rw [← eqv.sum_comp]
    simp only [schwartzMul_apply, hΦeq p, hΨeq p, sum_apply, smul_apply, smul_eq_mul,
      eqv.symm_apply_apply, Fintype.sum_prod_type, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  · have ha0 : ∑ a, c₁ a 0 * g₁ a x = a₀ x := by
      simpa [hΦ0, sum_apply, smul_apply] using (congrArg (· x) (hΦeq 0)).symm
    have hb0 : ∑ b, c₂ b 0 * g₂ b x = b₀ x := by
      simpa [hΨ0, sum_apply, smul_apply] using (congrArg (· x) (hΨeq 0)).symm
    rw [← eqv.sum_comp]
    simp only [eqv.symm_apply_apply, Fintype.sum_prod_type, add_apply, smul_apply, smul_eq_mul,
      schwartzMul_apply]
    have hsplit : (∑ a, ∑ b, (c₁ a 0 * dc₂ b (Pi.single j 1) + c₂ b 0 * dc₁ a (Pi.single j 1)) *
        (g₁ a x * g₂ b x)) = (∑ a, c₁ a 0 * g₁ a x) * (∑ b, dc₂ b (Pi.single j 1) * g₂ b x) +
        (∑ a, dc₁ a (Pi.single j 1) * g₁ a x) * (∑ b, c₂ b 0 * g₂ b x) := by
      simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsplit, ha0, hb0, hda j x, hdb j x]

private def diffExtractorDeriv (L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)) :
    List (BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)) →
      BirkhoffPhaseSpace E → BirkhoffPhaseSpace E → 𝓢(E, ℂ)
  | [], _, h => L h
  | L' :: rest, w, h => schwartzMul (L w) (diffExtractorDeriv L' rest w h) +
      schwartzMul (L h) (diffExtractorProd L' rest w)

private lemma hasSchwartzFDerivAt0_diffExtractorProd {n : ℕ}
    (L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)) (rest : List (BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)))
    (w : BirkhoffPhaseSpace E) (δw : Fin n → BirkhoffPhaseSpace E) :
    HasSchwartzFDerivAt0 (fun p : Fin n → ℝ ↦ diffExtractorProd L rest (w + ∑ i, p i • δw i))
      (diffExtractorProd L rest w) (fun j ↦ diffExtractorDeriv L rest w (δw j)) := by
  induction rest generalizing L with
  | nil => exact hasSchwartzFDerivAt0_linear L w δw
  | cons L' _ ih => exact (hasSchwartzFDerivAt0_linear L w δw).mul (ih L')

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma HasSchwartzFDerivAt0.hasFDerivAt_integral {n : ℕ}
    {Φ : (Fin n → ℝ) → 𝓢(E, ℂ)} {f₀ : 𝓢(E, ℂ)} {df : Fin n → 𝓢(E, ℂ)}
    (hΦ : HasSchwartzFDerivAt0 Φ f₀ df) :
    HasFDerivAt (fun p : Fin n → ℝ ↦ ∫ x, Φ p x)
      (∑ j, (coordProj j).smulRight (∫ x, df j x)) 0 := by
  rcases hΦ with ⟨_, m, c, dc, g, hc, hΦeq, hdf⟩
  have hint : ∀ p : Fin n → ℝ, ∫ x, Φ p x = ∑ a, c a p * ∫ x, g a x := fun p ↦ by
    rw [hΦeq p]; simp_rw [sum_apply, smul_apply, smul_eq_mul]
    have hsum_int := integral_finsetSum (μ := volume) (Finset.univ : Finset (Fin m))
      fun a _ ↦ (c a p • g a).integrable
    simp only [smul_apply, smul_eq_mul] at hsum_int
    rw [hsum_int]; exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul (c a p) _
  have hsum : HasFDerivAt (fun p : Fin n → ℝ ↦ ∑ a : Fin m, c a p * ∫ x, g a x)
      (∑ a : Fin m, (∫ x, g a x) • dc a) 0 := by
    convert HasFDerivAt.sum (u := Finset.univ) fun a _ ↦ (hc a).mul_const (∫ x, g a x)
    simp [Finset.sum_apply]
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall hint)).congr_fderiv ?_
  ext p; have hp : p = ∑ j : Fin n, p j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hp, map_sum]
  simp only [ContinuousLinearMap.map_smul, sum_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp_rw [Complex.real_smul, ← mul_assoc, mul_comm _ (p j : ℂ), mul_assoc, ← Finset.mul_sum]
  congr 1; simp_rw [← hdf j]
  rw [integral_finsetSum (μ := volume) _ fun a _ ↦ (g a).integrable.const_mul _]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_comm, ← integral_const_mul]

private lemma exists_adjoint_diffExtractorDeriv (L : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))
    (rest : List (BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)))
    (hL : IsBaseDiffExtractor L) (hrest : ∀ M ∈ rest, IsBaseDiffExtractor M)
    {Q : BirkhoffPhaseSpace E → 𝓢(E, ℂ)} (hQ : IsDiffFieldPoly Q) :
    ∃ G : BirkhoffPhaseSpace E → VarGrad E, IsDiffPolyVarGrad G ∧
      ∀ w h, (∫ x, Q w x * diffExtractorDeriv L rest w h x) = varGradPair (G w) h := by
  induction rest generalizing L Q with
  | nil =>
    obtain ⟨adj, hadj, hpoly⟩ := hL.exists_adjoint
    exact ⟨fun w ↦ adj (Q w), hpoly hQ, fun w h ↦ (hasBirkhoffAdjoint_def L adj).mp hadj (Q w) h⟩
  | cons L' rest' ih =>
    have hL' := hrest L' List.mem_cons_self
    have hrest' := fun M hM ↦ hrest M (List.mem_cons_of_mem L' hM)
    obtain ⟨G₁, hG₁, hpair₁⟩ := ih L' hL' hrest' (hQ.schwartzMul hL.isDiffFieldPoly)
    obtain ⟨adj, hadj, hpoly⟩ := hL.exists_adjoint
    refine ⟨G₁ + fun w ↦ adj (schwartzMul (Q w) (diffExtractorProd L' rest' w)),
      hG₁.add (hpoly (hQ.schwartzMul (IsDiffFieldPoly.monomial ⟨L', rest', hL', hrest', rfl⟩))),
      fun w h ↦ ?_⟩
    have hpt : (fun x ↦ Q w x * diffExtractorDeriv L (L' :: rest') w h x) =
        fun x ↦ schwartzMul (schwartzMul (Q w) (L w)) (diffExtractorDeriv L' rest' w h) x +
          schwartzMul (schwartzMul (Q w) (diffExtractorProd L' rest' w)) (L h) x := by
      ext x; simp only [diffExtractorDeriv, add_apply, schwartzMul_apply]; ring
    rw [hpt, integral_add (μ := volume) (schwartzMul (schwartzMul (Q w) (L w))
        (diffExtractorDeriv L' rest' w h)).integrable
      (schwartzMul (schwartzMul (Q w) (diffExtractorProd L' rest' w)) (L h)).integrable]
    have hadj2 := (hasBirkhoffAdjoint_def L adj).mp hadj
      (schwartzMul (Q w) (diffExtractorProd L' rest' w)) h
    simp only [schwartzMul_apply] at hpair₁ hadj2 ⊢
    rw [hpair₁ w h, hadj2, Pi.add_apply, varGradPair_add_left]

private lemma hasVarGrad_monomialIntegral (L₁ L₂ : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))
    (rest : List (BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ)))
    (hL₁ : IsBaseDiffExtractor L₁) (hL₂ : IsBaseDiffExtractor L₂)
    (hrest : ∀ M ∈ rest, IsBaseDiffExtractor M) :
    HasVarGrad (fun w ↦ ∫ x, diffExtractorProd L₁ (L₂ :: rest) w x) ∧
      IsDiffPolyVarGrad (varGradAt (fun w ↦ ∫ x, diffExtractorProd L₁ (L₂ :: rest) w x)) := by
  obtain ⟨G₁, hG₁, hpair₁⟩ :=
    exists_adjoint_diffExtractorDeriv L₂ rest hL₂ hrest hL₁.isDiffFieldPoly
  obtain ⟨adj₁, hadj₁, hpoly₁⟩ := hL₁.exists_adjoint
  let G₂ : BirkhoffPhaseSpace E → VarGrad E := fun w ↦ adj₁ (diffExtractorProd L₂ rest w)
  have hAt : ∀ w, HasVarGradAt
      (fun u ↦ ∫ x, diffExtractorProd L₁ (L₂ :: rest) u x) (G₁ w + G₂ w) w := fun w ↦ by
    rw [hasVarGradAt_def]; intro n δw
    refine ((hasSchwartzFDerivAt0_diffExtractorProd L₁ (L₂ :: rest) w δw).hasFDerivAt_integral
      |>.congr_fderiv ?_)
    ext p; simp only [sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 1
    simp only [diffExtractorDeriv, add_apply]; rw [integral_add (μ := volume)
      (schwartzMul (L₁ w) (diffExtractorDeriv L₂ rest w (δw j))).integrable
      (schwartzMul (L₁ (δw j)) (diffExtractorProd L₂ rest w)).integrable]
    simp only [schwartzMul_apply]; simp_rw [mul_comm (L₁ (δw j) _) (diffExtractorProd L₂ rest w _)]
    rw [hpair₁ w (δw j),
      (hasBirkhoffAdjoint_def L₁ adj₁).mp hadj₁ (diffExtractorProd L₂ rest w) (δw j),
      varGradPair_add_left]
  exact ⟨HasVarGrad.of_forall hAt, (hG₁.add (hpoly₁ (IsDiffFieldPoly.monomial
    ⟨L₂, rest, hL₂, hrest, rfl⟩))).congr fun w ↦ ((hAt w).varGradAt_eq).symm⟩

/-- Complex vector space of polynomial local Schwartz field functionals on `BirkhoffPhaseSpace E`,
generated by constants and degree-`≥ 2` monomial Schwartz integrals. -/
inductive IsLocalPolyFunctional : (BirkhoffPhaseSpace E → ℂ) → Prop
  /-- Constant functional `w ↦ c`. -/
  | const (c : ℂ) : IsLocalPolyFunctional (fun _ ↦ c)
  /-- Integrated monomial `w ↦ ∫ x, ∏_{k=1}^m L_k w x` of degree `m ≥ 2` (`L₁ :: L₂ :: rest`). -/
  | monomialIntegral (L₁ L₂ : BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))
      (rest : List (BirkhoffPhaseSpace E →ₗ[ℝ] 𝓢(E, ℂ))) :
      IsBaseDiffExtractor L₁ → IsBaseDiffExtractor L₂ → (∀ M ∈ rest, IsBaseDiffExtractor M) →
      IsLocalPolyFunctional (fun w ↦ ∫ x, diffExtractorProd L₁ (L₂ :: rest) w x)
  /-- Sum of two local polynomial functionals. -/
  | add {F G : BirkhoffPhaseSpace E → ℂ} :
      IsLocalPolyFunctional F → IsLocalPolyFunctional G → IsLocalPolyFunctional (F + G)
  /-- Complex scalar multiple of a local polynomial functional. -/
  | smul (c : ℂ) {F : BirkhoffPhaseSpace E → ℂ} :
      IsLocalPolyFunctional F → IsLocalPolyFunctional (c • F)

/-- Extensionality transport for `IsLocalPolyFunctional`. -/
theorem IsLocalPolyFunctional.congr {F₁ F₂ : BirkhoffPhaseSpace E → ℂ}
    (hF : IsLocalPolyFunctional F₁) (heq : ∀ w, F₁ w = F₂ w) : IsLocalPolyFunctional F₂ :=
  funext heq ▸ hF
/-- Zero functional belongs to `IsLocalPolyFunctional`. -/
theorem IsLocalPolyFunctional.zero : IsLocalPolyFunctional (0 : BirkhoffPhaseSpace E → ℂ) :=
  IsLocalPolyFunctional.const 0
/-- Constant-multiplication closure of `IsLocalPolyFunctional`. -/
theorem IsLocalPolyFunctional.const_mul (c : ℂ) {F : BirkhoffPhaseSpace E → ℂ}
    (hF : IsLocalPolyFunctional F) : IsLocalPolyFunctional (fun w ↦ c * F w) := hF.smul c
/-- Negation closure of `IsLocalPolyFunctional`. -/
theorem IsLocalPolyFunctional.neg {F : BirkhoffPhaseSpace E → ℂ}
    (hF : IsLocalPolyFunctional F) : IsLocalPolyFunctional (-F) :=
  (hF.smul (-1 : ℂ)).congr fun _ ↦ by simp
/-- Subtraction closure of `IsLocalPolyFunctional`. -/
theorem IsLocalPolyFunctional.sub {F G : BirkhoffPhaseSpace E → ℂ}
    (hF : IsLocalPolyFunctional F) (hG : IsLocalPolyFunctional G) :
    IsLocalPolyFunctional (F - G) :=
  (hF.add hG.neg).congr fun w ↦ (sub_eq_add_neg (F w) (G w)).symm

/-- Finite-sum closure of `IsLocalPolyFunctional`. -/
theorem IsLocalPolyFunctional.sum {ι : Type*} (s : Finset ι)
    {F : ι → BirkhoffPhaseSpace E → ℂ} (hF : ∀ i ∈ s, IsLocalPolyFunctional (F i)) :
    IsLocalPolyFunctional (fun w ↦ ∑ i ∈ s, F i w) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsLocalPolyFunctional.zero.congr fun _ ↦ by simp
  | insert a s ha ih =>
    exact ((hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))).congr fun _ ↦ by
        simp [Finset.sum_insert ha]

private lemma isLocalPolyFunctional_integral_monomial_mul
    {P₁ P₂ : BirkhoffPhaseSpace E → 𝓢(E, ℂ)} (hm₁ : IsDiffMonomial P₁) (hm₂ : IsDiffMonomial P₂) :
    IsLocalPolyFunctional (fun w ↦ ∫ x, P₁ w x * P₂ w x) := by
  rcases hm₁ with ⟨L₁, rest₁, hL₁, hrest₁, rfl⟩; rcases hm₂ with ⟨L₂, rest₂, hL₂, hrest₂, rfl⟩
  have hmem : ∀ M ∈ rest₁ ++ L₂ :: rest₂, IsBaseDiffExtractor M := by
    simp only [List.mem_append, List.mem_cons]
    rintro M (h1 | rfl | h2); exacts [hrest₁ M h1, hL₂, hrest₂ M h2]
  cases rest₁ with
  | nil =>
    exact (IsLocalPolyFunctional.monomialIntegral L₁ L₂ rest₂ hL₁ hL₂ hrest₂).congr fun w ↦ by
      congr 1; ext x
      rw [← List.nil_append (L₂ :: rest₂), ← schwartzMul_diffExtractorProd, schwartzMul_apply]
  | cons M ms =>
    exact (IsLocalPolyFunctional.monomialIntegral L₁ M (ms ++ L₂ :: rest₂) hL₁
      (hrest₁ M List.mem_cons_self) fun K hK ↦ hmem K (List.mem_cons_of_mem M hK)).congr fun w ↦ by
        congr 1; ext x
        rw [← List.cons_append, ← schwartzMul_diffExtractorProd, schwartzMul_apply]

/-- Bilinear Schwartz integral membership: for any `P₁, P₂` satisfying `IsDiffFieldPoly`,
`w ↦ ∫ x, P₁ w x * P₂ w x` belongs to `IsLocalPolyFunctional`. -/
theorem isLocalPolyFunctional_integral_Ph2 {P₁ P₂ : BirkhoffPhaseSpace E → 𝓢(E, ℂ)}
    (hP₁ : IsDiffFieldPoly P₁) (hP₂ : IsDiffFieldPoly P₂) :
    IsLocalPolyFunctional (fun w ↦ ∫ x, P₁ w x * P₂ w x) := by
  induction hP₁ with
  | zero => exact IsLocalPolyFunctional.zero.congr fun _ ↦ by simp
  | @add A B _ _ ih₁ ih₂ =>
    refine (ih₁.add ih₂).congr fun w ↦ ?_
    simpa [schwartzMul_apply, add_mul] using (integral_add (μ := volume)
      (schwartzMul (A w) (P₂ w)).integrable (schwartzMul (B w) (P₂ w)).integrable).symm
  | @smul c A _ ih =>
    refine (ih.smul c).congr fun w ↦ ?_
    have hpull : (fun x ↦ ((c • A) w) x * P₂ w x) = fun x ↦ c * (A w x * P₂ w x) := by
      ext x; simp [mul_assoc]
    rw [hpull, integral_const_mul]; rfl
  | @monomial M₁ hm₁ =>
    induction hP₂ with
    | zero => exact IsLocalPolyFunctional.zero.congr fun _ ↦ by simp
    | monomial hm₂ => exact isLocalPolyFunctional_integral_monomial_mul hm₁ hm₂
    | @add C D _ _ ih₁ ih₂ =>
      refine (ih₁.add ih₂).congr fun w ↦ ?_
      simpa [schwartzMul_apply, mul_add] using (integral_add (μ := volume)
        (schwartzMul (M₁ w) (C w)).integrable (schwartzMul (M₁ w) (D w)).integrable).symm
    | @smul c C _ ih =>
      refine (ih.smul c).congr fun w ↦ ?_
      have hpull : (fun x ↦ M₁ w x * ((c • C) w) x) = fun x ↦ c * (M₁ w x * C w x) := by
        ext x; simp [mul_left_comm]
      rw [hpull, integral_const_mul]; rfl

/-- Gradient dot-product integral membership in `IsLocalPolyFunctional`. -/
theorem isLocalPolyFunctional_integral_gradDot {P₁ P₂ : BirkhoffPhaseSpace E → 𝓢(E, ℂ)}
    (hP₁ : IsDiffFieldPoly P₁) (hP₂ : IsDiffFieldPoly P₂) :
    IsLocalPolyFunctional (fun w ↦ ∫ x, gradDot (P₁ w) (P₂ w) x) :=
  (isLocalPolyFunctional_integral_Ph2 hP₁ hP₂.laplacian).neg.congr fun w ↦
    (integral_gradDot_eq_neg_integral_mul_laplacian (P₁ w) (P₂ w)).symm

private lemma hasVarGrad_and_isDiffPolyVarGrad {F : BirkhoffPhaseSpace E → ℂ}
    (hF : IsLocalPolyFunctional F) : HasVarGrad F ∧ IsDiffPolyVarGrad (varGradAt F) := by
  induction hF with
  | const c =>
    exact ⟨HasVarGrad.const c, IsDiffPolyVarGrad.zero.congr fun w ↦ (varGradAt_const c w).symm⟩
  | monomialIntegral L₁ L₂ rest hL₁ hL₂ hrest =>
    exact hasVarGrad_monomialIntegral L₁ L₂ rest hL₁ hL₂ hrest
  | add _ _ ih₁ ih₂ =>
    exact ⟨ih₁.1.add ih₂.1, (ih₁.2.add ih₂.2).congr fun w ↦ (varGradAt_add ih₁.1 ih₂.1 w).symm⟩
  | smul c _ ih =>
    exact ⟨ih.1.smul c, (ih.2.smul c).congr fun w ↦ (varGradAt_smul c ih.1 w).symm⟩

/-- Every local polynomial functional on `BirkhoffPhaseSpace E` admits `HasVarGrad`. -/
theorem IsLocalPolyFunctional.hasVarGrad {F : BirkhoffPhaseSpace E → ℂ}
    (hF : IsLocalPolyFunctional F) : HasVarGrad F := (hasVarGrad_and_isDiffPolyVarGrad hF).1

/-- Every local polynomial functional `F` has `IsDiffFieldPoly` variational gradient components
`(gPsi, gPsiConj, gPhi, gPPhi)` representing `varGradAt F w` at every phase-space point `w`. -/
theorem IsLocalPolyFunctional.exists_varGradAt_eq {F : BirkhoffPhaseSpace E → ℂ}
    (hF : IsLocalPolyFunctional F) :
    ∃ gPsi gPsiConj gPhi gPPhi : BirkhoffPhaseSpace E → 𝓢(E, ℂ),
      IsDiffFieldPoly gPsi ∧ IsDiffFieldPoly gPsiConj ∧
        IsDiffFieldPoly gPhi ∧ IsDiffFieldPoly gPPhi ∧
        ∀ w, varGradAt F w = ⟨gPsi w, gPsiConj w, gPhi w, gPPhi w⟩ := by
  rcases (hasVarGrad_and_isDiffPolyVarGrad hF).2 with ⟨h1, h2, h3, h4⟩
  exact ⟨fun w ↦ (varGradAt F w).dPsi, fun w ↦ (varGradAt F w).dPsiConj,
    fun w ↦ (varGradAt F w).dPhi, fun w ↦ (varGradAt F w).dPPhi, h1, h2, h3, h4, fun _ ↦ rfl⟩

/-- Poisson-bracket closure of `IsLocalPolyFunctional` under `fieldPoissonBracket`. -/
theorem IsLocalPolyFunctional.fieldPoissonBracket {F G : BirkhoffPhaseSpace E → ℂ}
    (hF : IsLocalPolyFunctional F) (hG : IsLocalPolyFunctional G) :
    IsLocalPolyFunctional (arxiv_2504_20576.fieldPoissonBracket F G) := by
  rcases (hasVarGrad_and_isDiffPolyVarGrad hF).2 with ⟨hf1, hf2, hf3, hf4⟩
  rcases (hasVarGrad_and_isDiffPolyVarGrad hG).2 with ⟨hg1, hg2, hg3, hg4⟩
  have hpsi := ((isLocalPolyFunctional_integral_Ph2 hf1 hg2).sub
    (isLocalPolyFunctional_integral_Ph2 hf2 hg1)).smul (-Complex.I)
  have hphi := (isLocalPolyFunctional_integral_Ph2 hf3 hg4).sub
    (isLocalPolyFunctional_integral_Ph2 hf4 hg3)
  refine (hpsi.add hphi).congr fun w ↦ ?_
  set d₁ : 𝓢(E, ℂ) := schwartzMul (varGradAt F w).dPsi (varGradAt G w).dPsiConj
  set d₂ : 𝓢(E, ℂ) := schwartzMul (varGradAt F w).dPsiConj (varGradAt G w).dPsi
  set d₃ : 𝓢(E, ℂ) := schwartzMul (varGradAt F w).dPhi (varGradAt G w).dPPhi
  set d₄ : 𝓢(E, ℂ) := schwartzMul (varGradAt F w).dPPhi (varGradAt G w).dPhi
  have hpt : arxiv_2504_20576.fieldPoissonBracket F G w =
      ∫ x, ((-Complex.I) • (d₁ - d₂)) x + (d₃ - d₄) x := by
    rw [fieldPoissonBracket_def]; congr 1; ext x; simp [d₁, d₂, d₃, d₄]
  rw [hpt, integral_add (μ := volume) ((-Complex.I) • (d₁ - d₂)).integrable (d₃ - d₄).integrable]
  simp only [smul_apply, smul_eq_mul, sub_apply]
  rw [integral_const_mul, integral_sub (μ := volume) d₁.integrable d₂.integrable,
    integral_sub (μ := volume) d₃.integrable d₄.integrable]
  simp [d₁, d₂, d₃, d₄]
/-- Lie-derivative closure of `IsLocalPolyFunctional` under `lieDeriv`. -/
theorem IsLocalPolyFunctional.lieDeriv {K F : BirkhoffPhaseSpace E → ℂ}
    (hK : IsLocalPolyFunctional K) (hF : IsLocalPolyFunctional F) :
    IsLocalPolyFunctional (arxiv_2504_20576.lieDeriv K F) :=
  (hF.fieldPoissonBracket hK).congr fun w ↦ (lieDeriv_apply K F w).symm
/-- Iterated Lie-derivative closure: `(lieDeriv K)^[n] F` belongs to `IsLocalPolyFunctional`. -/
theorem IsLocalPolyFunctional.iterate_lieDeriv {K F : BirkhoffPhaseSpace E → ℂ}
    (hK : IsLocalPolyFunctional K) (hF : IsLocalPolyFunctional F) (n : ℕ) :
    IsLocalPolyFunctional ((arxiv_2504_20576.lieDeriv K)^[n] F) := by
  induction n with
  | zero => exact hF
  | succ _ ih => rw [Function.iterate_succ_apply']; exact hK.lieDeriv ih
/-- Every iterated Lie derivative `(lieDeriv K)^[n] F` of local polynomial functionals admits
`HasVarGrad`. -/
theorem IsLocalPolyFunctional.hasVarGrad_iterate_lieDeriv {K F : BirkhoffPhaseSpace E → ℂ}
    (hK : IsLocalPolyFunctional K) (hF : IsLocalPolyFunctional F) (n : ℕ) :
    HasVarGrad ((arxiv_2504_20576.lieDeriv K)^[n] F) := (hK.iterate_lieDeriv hF n).hasVarGrad
/-- Truncated Lie-series closure: `lieSeries n s K F` belongs to `IsLocalPolyFunctional`. -/
theorem IsLocalPolyFunctional.lieSeries (n : ℕ) (s : ℝ) {K F : BirkhoffPhaseSpace E → ℂ}
    (hK : IsLocalPolyFunctional K) (hF : IsLocalPolyFunctional F) :
    IsLocalPolyFunctional (arxiv_2504_20576.lieSeries n s K F) :=
  (IsLocalPolyFunctional.sum (Finset.range (n + 1)) fun m _ ↦
    (hK.iterate_lieDeriv hF m).const_mul (((s ^ m : ℝ) / (m.factorial : ℝ) : ℝ) : ℂ)).congr
    fun w ↦ (lieSeries_def n s K F w).symm
/-- Global Schwartz variational differentiability of `lieSeries n s K F`. -/
theorem IsLocalPolyFunctional.hasVarGrad_lieSeries (n : ℕ) (s : ℝ)
    {K F : BirkhoffPhaseSpace E → ℂ}
    (hK : IsLocalPolyFunctional K) (hF : IsLocalPolyFunctional F) :
    HasVarGrad (arxiv_2504_20576.lieSeries n s K F) := (hK.lieSeries n s hF).hasVarGrad

/-! ### 3. Membership of the Klein--Gordon--Wave Hamiltonian and Normal-Form Hierarchy -/

private lemma poly_int_mul (c : ℂ) {P₁ P₂ : BirkhoffPhaseSpace E → 𝓢(E, ℂ)}
    (h₁ : IsDiffFieldPoly P₁) (h₂ : IsDiffFieldPoly P₂) :
    IsLocalPolyFunctional (fun w ↦ c * ∫ x, P₁ w x * P₂ w x) :=
  (isLocalPolyFunctional_integral_Ph2 h₁ h₂).const_mul c
/-- The harmonic-oscillator Hamiltonian `kgwH` belongs to `IsLocalPolyFunctional`. -/
theorem isLocalPolyFunctional_kgwH : IsLocalPolyFunctional (kgwH (E := E)) :=
  (isLocalPolyFunctional_integral_Ph2 isDiffFieldPoly_psi isDiffFieldPoly_psiConj).congr
    fun w ↦ by simp [kgwH_def]
/-- The free-particle wave-momentum Hamiltonian `kgwK` belongs to `IsLocalPolyFunctional`. -/
theorem isLocalPolyFunctional_kgwK : IsLocalPolyFunctional (kgwK (E := E)) :=
  (poly_int_mul (1 / 2 : ℂ) isDiffFieldPoly_pPhi isDiffFieldPoly_pPhi).congr fun _ ↦ by
    simp [kgwK_def]
/-- The unperturbed KGW Hamiltonian `kgwH0 = kgwH + kgwK` belongs to `IsLocalPolyFunctional`. -/
theorem isLocalPolyFunctional_kgwH0 : IsLocalPolyFunctional (kgwH0 (E := E)) :=
  (isLocalPolyFunctional_kgwH.add isLocalPolyFunctional_kgwK).congr fun w ↦ (kgwH0_def w).symm

/-- The Yukawa-coupled gradient perturbation `kgwH1` belongs to `IsLocalPolyFunctional`. -/
theorem isLocalPolyFunctional_kgwH1 : IsLocalPolyFunctional (kgwH1 (E := E)) := by
  have hsum := isDiffFieldPoly_psi (E := E).add isDiffFieldPoly_psiConj
  have h1 := (isLocalPolyFunctional_integral_gradDot (E := E) hsum hsum).const_mul (1 / 4 : ℂ)
  have h2 := (isLocalPolyFunctional_integral_gradDot (E := E) isDiffFieldPoly_phi
    isDiffFieldPoly_phi).const_mul (1 / 2 : ℂ)
  refine ((h1.add h2).add (poly_int_mul (E := E) (1 / 2 : ℂ) isDiffFieldPoly_phi
    (hsum.schwartzMul hsum))).congr fun w ↦ ?_
  rw [kgwH1_def]; simp only [Pi.add_apply, add_apply, schwartzMul_apply, ofRealSchwartz_apply,
    conjSchwartz_apply, mul_assoc]
/-- The full rescaled KGW Hamiltonian `kgwHam ε` belongs to `IsLocalPolyFunctional`. -/
theorem isLocalPolyFunctional_kgwHam (ε : ℝ) : IsLocalPolyFunctional (kgwHam (E := E) ε) :=
  (isLocalPolyFunctional_kgwH0.add (isLocalPolyFunctional_kgwH1.const_mul (ε : ℂ))).congr
    fun w ↦ (kgwHam_def ε w).symm
/-- The first-order normal-form correction `kgwZ1` belongs to `IsLocalPolyFunctional`. -/
theorem isLocalPolyFunctional_kgwZ1 : IsLocalPolyFunctional (kgwZ1 (E := E)) := by
  have h1 := (isLocalPolyFunctional_integral_gradDot (E := E)
    isDiffFieldPoly_phi isDiffFieldPoly_phi).const_mul (1 / 2 : ℂ)
  have h2 := (isLocalPolyFunctional_integral_gradDot (E := E)
    isDiffFieldPoly_psi isDiffFieldPoly_psiConj).const_mul (1 / 2 : ℂ)
  refine ((h1.add h2).add (isLocalPolyFunctional_integral_Ph2 (E := E) isDiffFieldPoly_phi
    (isDiffFieldPoly_psi.schwartzMul isDiffFieldPoly_psiConj))).congr fun w ↦ ?_
  rw [kgwZ1_eq_explicit w]
  simp only [Pi.add_apply, schwartzMul_apply, ofRealSchwartz_apply, conjSchwartz_apply]
/-- The first-order generating Hamiltonian `kgwG1` belongs to `IsLocalPolyFunctional`. -/
theorem isLocalPolyFunctional_kgwG1 : IsLocalPolyFunctional (kgwG1 (E := E)) := by
  have hpsi := isDiffFieldPoly_psi (E := E); have hpsiC := isDiffFieldPoly_psiConj (E := E)
  have hsqD := (hpsi.schwartzMul hpsi).sub (hpsiC.schwartzMul hpsiC)
  have hsqS := (hpsi.schwartzMul hpsi).add (hpsiC.schwartzMul hpsiC)
  have h1 := ((isLocalPolyFunctional_integral_gradDot (E := E) hpsi hpsi).sub
    (isLocalPolyFunctional_integral_gradDot (E := E) hpsiC hpsiC)).const_mul (Complex.I / 8)
  refine ((h1.add (poly_int_mul (Complex.I / 4) isDiffFieldPoly_phi hsqD)).add
    (poly_int_mul (1 / 8 : ℂ) isDiffFieldPoly_pPhi hsqS)).congr fun w ↦ ?_
  rw [kgwG1_eq_explicit w, integral_sub (μ := volume) (gradDot w.1 w.1).integrable
    (gradDot (conjSchwartz w.1) (conjSchwartz w.1)).integrable]
  simp only [Pi.add_apply, Pi.sub_apply, add_apply, sub_apply, schwartzMul_apply,
    ofRealSchwartz_apply, conjSchwartz_apply, sq]
/-- The second-order forcing functional `kgwF2` belongs to `IsLocalPolyFunctional`. -/
theorem isLocalPolyFunctional_kgwF2 : IsLocalPolyFunctional (kgwF2 (E := E)) := by
  rw [kgwF2_def]; exact (isLocalPolyFunctional_kgwG1.lieDeriv isLocalPolyFunctional_kgwH1).add
    ((isLocalPolyFunctional_kgwG1.iterate_lieDeriv isLocalPolyFunctional_kgwH0 2).smul (1 / 2 : ℂ))

/-- The second-order normal-form correction `kgwZ2` belongs to `IsLocalPolyFunctional`. -/
theorem isLocalPolyFunctional_kgwZ2 : IsLocalPolyFunctional (kgwZ2 (E := E)) := by
  have hpsi := isDiffFieldPoly_psi (E := E); have hpsiC := isDiffFieldPoly_psiConj (E := E)
  have hphi := isDiffFieldPoly_phi (E := E); have hpPhi := isDiffFieldPoly_pPhi (E := E)
  have hdPsi := hpsi.laplacian; have hdPsiC := hpsiC.laplacian; have hAbs := hpsi.schwartzMul hpsiC
  refine (((((poly_int_mul (-(1 / 8 : ℂ)) hdPsi hdPsiC).add
    (poly_int_mul (1 / 4 : ℂ) hphi ((hpsiC.schwartzMul hdPsi).add (hpsi.schwartzMul hdPsiC)))).add
    (poly_int_mul (Complex.I / 16) hpPhi
      ((hpsiC.schwartzMul hdPsi).sub (hpsi.schwartzMul hdPsiC)))).sub
    (poly_int_mul (1 / 2 : ℂ) (hphi.schwartzMul hphi) hAbs)).add
    (poly_int_mul (1 / 16 : ℂ) hAbs hAbs)).congr fun w ↦ ?_
  have hstar_lap : ∀ x, star (Δ w.1 x) = Δ (conjSchwartz w.1) x := fun x ↦ by
    rw [← conjSchwartz_apply, conjSchwartz_laplacian]
  rw [kgwZ2_eq_explicit w]; simp only [Pi.add_apply, Pi.sub_apply, add_apply, sub_apply,
    schwartzMul_apply, ofRealSchwartz_apply, conjSchwartz_apply, hstar_lap, sq]

/-- The second-order generating Hamiltonian `kgwG2` belongs to `IsLocalPolyFunctional`. -/
theorem isLocalPolyFunctional_kgwG2 : IsLocalPolyFunctional (kgwG2 (E := E)) := by
  have hpsi := isDiffFieldPoly_psi (E := E); have hpsiC := isDiffFieldPoly_psiConj (E := E)
  have hphi := isDiffFieldPoly_phi (E := E); have hpPhi := isDiffFieldPoly_pPhi (E := E)
  have hdPsi := hpsi.laplacian; have hdPsiC := hpsiC.laplacian; have hAbs := hpsi.schwartzMul hpsiC
  have hSqS := (hpsi.schwartzMul hpsi).add (hpsiC.schwartzMul hpsiC)
  have hSqD := (hpsi.schwartzMul hpsi).sub (hpsiC.schwartzMul hpsiC)
  have hPLapS := (hpsi.schwartzMul hdPsi).add (hpsiC.schwartzMul hdPsiC)
  have hPLapD := (hpsi.schwartzMul hdPsi).sub (hpsiC.schwartzMul hdPsiC)
  refine ((((((((((poly_int_mul (-(Complex.I / 16)) (hdPsi.add hdPsiC) (hdPsi.sub hdPsiC)).add
    (poly_int_mul (Complex.I / 16) hAbs hSqD)).add
    (poly_int_mul (Complex.I / 128) hSqS hSqD)).sub
    (poly_int_mul (Complex.I / 16) hphi.laplacian hSqD)).add
    (poly_int_mul (Complex.I / 4) hphi hPLapD)).sub
    (poly_int_mul (Complex.I / 4) (hphi.schwartzMul hphi) hSqD)).add
    (poly_int_mul (3 / 16 : ℂ) hpPhi hPLapS)).sub
    (poly_int_mul (3 / 8 : ℂ) (hphi.schwartzMul hpPhi) hSqS)).add
    (poly_int_mul (3 * Complex.I / 16) (hpPhi.schwartzMul hpPhi) hSqD)).sub
    (poly_int_mul (1 / 32 : ℂ) hpPhi.laplacian hSqS)).congr fun w ↦ ?_
  have hlap_phi : ∀ x, Δ (ofRealSchwartz w.2.1) x = (Δ w.2.1 x : ℂ) := fun x ↦ by
    rw [← ofRealSchwartz_laplacian, ofRealSchwartz_apply]
  have hlap_pphi : ∀ x, Δ (ofRealSchwartz w.2.2) x = (Δ w.2.2 x : ℂ) := fun x ↦ by
    rw [← ofRealSchwartz_laplacian, ofRealSchwartz_apply]
  have ht1 : (∫ x, (Δ w.1 x + Δ (conjSchwartz w.1) x) * (Δ w.1 x - Δ (conjSchwartz w.1) x)) =
      ∫ x, (Δ w.1 x ^ 2 - Δ (conjSchwartz w.1) x ^ 2) := by congr 1; ext x; ring
  have ht3 : (∫ x, (w.1 x * w.1 x + star (w.1 x) * star (w.1 x)) *
      (w.1 x * w.1 x - star (w.1 x) * star (w.1 x))) = ∫ x, (w.1 x ^ 4 - star (w.1 x) ^ 4) := by
    congr 1; ext x; ring
  rw [kgwG2_eq_explicit w]; simp only [Pi.add_apply, Pi.sub_apply, add_apply, sub_apply,
    schwartzMul_apply, ofRealSchwartz_apply, conjSchwartz_apply, hlap_phi, hlap_pphi, ht1, ht3, sq]

/-- Any truncated normal form `truncNormalForm h k n Z ε` built from local polynomial functionals
`h`, `k`, and `Z j` (`1 ≤ j ≤ n`) belongs to `IsLocalPolyFunctional`. -/
theorem isLocalPolyFunctional_truncNormalForm {h k : BirkhoffPhaseSpace E → ℂ} (n : ℕ)
    {Z : ℕ → BirkhoffPhaseSpace E → ℂ} (ε : ℝ)
    (hh : IsLocalPolyFunctional h) (hk : IsLocalPolyFunctional k)
    (hZ : ∀ j ∈ Finset.Icc 1 n, IsLocalPolyFunctional (Z j)) :
    IsLocalPolyFunctional (truncNormalForm h k n Z ε) :=
  ((hh.add hk).add (IsLocalPolyFunctional.sum (Finset.Icc 1 n) fun j hj ↦
    (hZ j hj).const_mul ((ε ^ j : ℝ) : ℂ))).congr fun w ↦ (truncNormalForm_apply h k n Z ε w).symm

end LocalPolyFunctionals

end Papers.arxiv_2504_20576
