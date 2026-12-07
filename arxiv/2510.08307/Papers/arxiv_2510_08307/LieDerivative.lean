module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Sardón, X. Zhao, "(Quasi) Hamiltonian
   Systems and Non-Decomposable Poisson Geometry", arXiv:2510.08307 (v1),
   https://arxiv.org/abs/2510.08307. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_08307.Defs

import TauCeti.Geometry.Manifold.Algebra.VanishingIdeal.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Localized
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Interior Contraction, Multiderivation Reconstruction, and Multivector Lie Derivative

Foundational operations on smooth multivector fields for Section 2 of C. Sardón and X. Zhao,
*(Quasi) Hamiltonian Systems and Non-Decomposable Poisson Geometry* (`arXiv:2510.08307v1`):

1. **Smooth interior contraction (`SmoothMultivector.interiorFunction`)**:
   Contraction `i(df) 𝒩` of an `(r + 1)`-multivector field by an exact 1-form `df`, together with
   its expansion on pure wedges (`SmoothMultivector.interiorFunction_wedgeVectorFields`).
2. **Reconstruction from alternating multiderivations (`ofAlternatingMultiderivation`)**:
   Every alternating `ℝ`-multilinear bracket on `C^∞⟮I, M; ℝ⟯` satisfying the Leibniz rule in
   each slot arises uniquely from a smooth multivector field (`ext_of_bracket_eq`).
3. **Multivector Lie derivative (`SmoothMultivector.lieDeriv`)**:
   `L_X 𝒩` satisfying `(L_X 𝒩)(df₁, …, dfₘ) = X(𝒩(df₁, …, dfₘ)) - ∑ᵢ 𝒩(df₁, …, d(X(fᵢ)), …, dfₘ)`,
   and reducing to the Lie bracket `L_X Y = [X, Y]` on single vector fields
   (`SmoothMultivector.lieDeriv_ofVectorField`).

## Main declarations

- `Papers.«arxiv-2510.08307».multivectorEval_interiorCovector`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.interiorFunction`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.interiorFunction_wedgeVectorFields`.
- `Papers.«arxiv-2510.08307».SmoothMultivector.ofAlternatingMultiderivation`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.ext_of_bracket_eq`.
- `Papers.«arxiv-2510.08307».SmoothMultivector.derivationLift`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.lieDeriv`,
  `Papers.«arxiv-2510.08307».SmoothMultivector.lieDeriv_ofVectorField`.

## Source correspondence

- `main.tex` (`arXiv:2510.08307v1`, Section 2, `main.tex:125-143`,
  `193`, `230-235`, `282-315`).
-/

public section

open Bundle Filter Manifold Matrix Module Set VectorField TauCeti
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2510_08307

noncomputable section

/-! ### Pointwise interior contraction identity -/

section PointwiseContraction

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- Evaluating `interiorCovector α θ` on `β : Fin r → Dual R V` equals evaluating `θ` on
`Fin.cons α β`. -/
@[simp, grind =]
theorem multivectorEval_interiorCovector {r : ℕ} (α : Dual R V) (θ : ⋀[R]^(r + 1) V)
    (β : Fin r → Dual R V) :
    multivectorEval r (interiorCovector α θ) β =
      multivectorEval (r + 1) θ (Fin.cons α β) := by
  have hθ : θ ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R (r + 1))) := by
    rw [exteriorPower.ιMulti_span]; trivial
  induction hθ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    rw [interiorCovector_ιMulti, multivectorEval_ιMulti, Matrix.det_succ_row_zero,
      multivectorEval_def]
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub :
        (exteriorPower.pairingDual R V r) ((exteriorPower.ιMulti R r) β)
          (exteriorPower.ιMulti R r (j.removeNth v)) =
        multivectorEval r (exteriorPower.ιMulti R r (j.removeNth v)) β := rfl
    rw [hsub, multivectorEval_ιMulti]
    congr 2
  | zero =>
    have h0 : interiorCovector α (0 : ⋀[R]^(r + 1) V) = 0 := by
      apply Subtype.ext; simp
    rw [h0, multivectorEval_zero, multivectorEval_zero]
  | add x y _ _ hx hy =>
    have hadd : interiorCovector α (x + y) = interiorCovector α x + interiorCovector α y := by
      apply Subtype.ext; simp
    rw [hadd, multivectorEval_add, multivectorEval_add, hx, hy]
  | smul c x _ hx =>
    have hsmul : interiorCovector α (c • x) = c • interiorCovector α x := by
      apply Subtype.ext; simp
    rw [hsmul, multivectorEval_smul, multivectorEval_smul, hx]

end PointwiseContraction

namespace SmoothMultivector

section BasicOps

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Smooth interior contraction `i(df) 𝒩 ∈ 𝔛^r(M)` of an `(r + 1)`-multivector field `𝒩` by the
differential of a smooth function `f : C^∞⟮I, M; ℝ⟯`. -/
def interiorFunction {r : ℕ} (𝒩 : SmoothMultivector I M (r + 1)) (f : C^∞⟮I, M; ℝ⟯) :
    SmoothMultivector I M r where
  toFun x := interiorCovector (covectorOfFunction f x) (𝒩 x)
  smooth' g := by
    have heq :
        (fun x ↦ multivectorEval r (interiorCovector (covectorOfFunction f x) (𝒩 x))
          (fun i ↦ covectorOfFunction (g i) x)) =
        fun x ↦ multivectorEval (r + 1) (𝒩 x)
          (fun i ↦ covectorOfFunction ((Fin.cons f g : Fin (r + 1) → C^∞⟮I, M; ℝ⟯) i) x) := by
      ext x
      rw [multivectorEval_interiorCovector]
      congr 1; ext i; cases i using Fin.cases <;> rfl
    rw [heq]
    exact 𝒩.smooth' (Fin.cons f g)

@[simp, grind =]
theorem interiorFunction_apply {r : ℕ} (𝒩 : SmoothMultivector I M (r + 1))
    (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    𝒩.interiorFunction f x = interiorCovector (covectorOfFunction f x) (𝒩 x) := by
  simp [interiorFunction]

@[simp, grind =]
theorem bracket_interiorFunction {r : ℕ} (𝒩 : SmoothMultivector I M (r + 1))
    (f : C^∞⟮I, M; ℝ⟯) (g : Fin r → C^∞⟮I, M; ℝ⟯) :
    (𝒩.interiorFunction f).bracket g = 𝒩.bracket (Fin.cons f g) := by
  ext x
  rw [bracket_apply, interiorFunction_apply, multivectorEval_interiorCovector, bracket_apply]
  congr 1; ext i; cases i using Fin.cases <;> rfl

variable [IsManifold I ∞ M] in
/-- Interior contraction of a pure wedge `X₀ ∧ ⋯ ∧ Xᵣ` by `df`:
`i(df) (X₀ ∧ ⋯ ∧ Xᵣ) = ∑ⱼ (-1)^j Xⱼ(f) X₀ ∧ ⋯ ∧ X̂ⱼ ∧ ⋯ ∧ Xᵣ`. -/
theorem interiorFunction_wedgeVectorFields {r : ℕ}
    (X : Fin (r + 1) → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (f : C^∞⟮I, M; ℝ⟯) :
    (wedgeVectorFields X).interiorFunction f =
      ∑ j : Fin (r + 1),
        (((-1 : ℝ) ^ (j : ℕ)) • vectorFieldDerivation (X j) f) •
          wedgeVectorFields (j.removeNth X) := by
  ext x
  rw [interiorFunction_apply, wedgeVectorFields_apply, interiorCovector_ιMulti]
  have hsum :
      ((∑ j : Fin (r + 1),
          (((-1 : ℝ) ^ (j : ℕ)) • vectorFieldDerivation (X j) f) •
            wedgeVectorFields (j.removeNth X)) : SmoothMultivector I M r) x =
      ∑ j : Fin (r + 1),
        (((-1 : ℝ) ^ (j : ℕ) * vectorFieldDerivation (X j) f x)) •
          wedgeVectorFields (j.removeNth X) x := by
    induction (Finset.univ : Finset (Fin (r + 1))) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, coe_add, ih, coe_smul_smooth,
        ContMDiffMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [hsum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [wedgeVectorFields_apply, covectorOfFunction_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply]
  rfl

end BasicOps

/-! ### Reconstruction from alternating multiderivations -/

section Reconstruction

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- Pointwise `m`-multivector section reconstructed at `x : M` from an alternating
multiderivation `Φ` by evaluating on smooth functions representing a cotangent basis at `x`. -/
def multivectorSectionOfMultiderivation {m : ℕ}
    (Φ : (Fin m → C^∞⟮I, M; ℝ⟯) → C^∞⟮I, M; ℝ⟯) (x : M) : ⋀[ℝ]^m (TangentSpace I x) :=
  let b := Module.finBasis ℝ E
  let bx : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) := b
  let repFn (a : Fin (Module.finrank ℝ E)) : smoothVanishingIdeal I x :=
    (exists_toCotangent_eq_smoothCotangentBasis
      (BoundarylessManifold.isInteriorPoint (I := I) (x := x)) b a).choose
  ∑ s : powersetCard (Fin (Module.finrank ℝ E)) m,
    Φ (fun r ↦ (repFn (powersetCard.ofFinEmbEquiv.symm s r) : C^∞⟮I, M; ℝ⟯)) x •
      bx.exteriorPower m s

private theorem multivectorEval_multivectorSectionOfMultiderivation {m : ℕ}
    (Φ : (Fin m → C^∞⟮I, M; ℝ⟯) → C^∞⟮I, M; ℝ⟯)
    (h_alt : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i j : Fin m), i ≠ j → f i = f j → Φ f = 0)
    (h_add : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i : Fin m) (g₁ g₂ : C^∞⟮I, M; ℝ⟯),
      Φ (Function.update f i (g₁ + g₂)) =
        Φ (Function.update f i g₁) + Φ (Function.update f i g₂))
    (h_smul : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i : Fin m) (c : ℝ) (g : C^∞⟮I, M; ℝ⟯),
      Φ (Function.update f i (c • g)) = c • Φ (Function.update f i g))
    (h_mul : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i : Fin m) (g₁ g₂ : C^∞⟮I, M; ℝ⟯),
      Φ (Function.update f i (g₁ * g₂)) =
        g₁ * Φ (Function.update f i g₂) + g₂ * Φ (Function.update f i g₁))
    (f : Fin m → C^∞⟮I, M; ℝ⟯) (x : M) :
    multivectorEval m (multivectorSectionOfMultiderivation Φ x)
      (fun i ↦ covectorOfFunction (f i) x) = Φ f x := by
  let b := Module.finBasis ℝ E
  let hx := BoundarylessManifold.isInteriorPoint (I := I) (x := x)
  let bx : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) := b
  let repFn (a : Fin (Module.finrank ℝ E)) : smoothVanishingIdeal I x :=
    (exists_toCotangent_eq_smoothCotangentBasis hx b a).choose
  have h_one : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i : Fin m), Φ (Function.update f i 1) = 0 := by
    intro f i
    have h1 := h_mul f i 1 1
    rw [one_mul] at h1
    ext y
    have hy := DFunLike.congr_fun h1 y
    change Φ (Function.update f i 1) y =
      1 * Φ (Function.update f i 1) y + 1 * Φ (Function.update f i 1) y at hy
    simp only [ContMDiffMap.coe_zero, Pi.zero_apply]
    linarith
  have h_const : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i : Fin m) (c : ℝ),
      Φ (Function.update f i (c • 1)) = 0 := by
    intro f i c
    rw [h_smul, h_one, smul_zero]
  have h_vanish_sq : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i : Fin m)
      (u : C^∞⟮I, M; ℝ⟯), u ∈ smoothVanishingIdeal I x ^ 2 →
      Φ (Function.update f i u) x = 0 := by
    intro f i u hu
    rw [sq] at hu
    refine Submodule.mul_induction_on hu (fun a ha b hb ↦ ?_) (fun u₁ u₂ hu₁ hu₂ ↦ ?_)
    · rw [h_mul, ContMDiffMap.coe_add, ContMDiffMap.coe_mul, ContMDiffMap.coe_mul,
        Pi.add_apply, Pi.mul_apply, Pi.mul_apply,
        mem_smoothVanishingIdeal_iff.mp ha, mem_smoothVanishingIdeal_iff.mp hb,
        zero_mul, zero_mul, add_zero]
    · rw [h_add, ContMDiffMap.coe_add, Pi.add_apply, hu₁, hu₂, add_zero]
  have h_congr_diff : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i : Fin m)
      (g₁ g₂ : C^∞⟮I, M; ℝ⟯), mvfderiv I g₁ x = mvfderiv I g₂ x →
      Φ (Function.update f i g₁) x = Φ (Function.update f i g₂) x := by
    intro f i g₁ g₂ hdg
    let diff : C^∞⟮I, M; ℝ⟯ := (g₁ - g₂) - (g₁ x - g₂ x) • (1 : C^∞⟮I, M; ℝ⟯)
    have hdiff_mem : diff ∈ smoothVanishingIdeal I x ^ 2 := by
      rw [mem_smoothVanishingIdeal_sq_iff]
      refine ⟨by simp [diff], ?_⟩
      have hsub : (diff : M → ℝ) =
          (fun y ↦ g₁ y - g₂ y) - (fun _ ↦ g₁ x - g₂ x) := by
        ext y; simp [diff]
      ext v
      have h1 : mvfderiv I (fun y ↦ g₁ y - g₂ y) x = mvfderiv I g₁ x - mvfderiv I g₂ x :=
        mvfderiv_sub (g₁.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
          (g₂.contMDiff.mdifferentiable (by simp)).mdifferentiableAt
      have h2 : mvfderiv I (fun _ : M ↦ g₁ x - g₂ x) x = 0 := mvfderiv_const _
      change mvfderiv I (diff : M → ℝ) x v = 0
      rw [hsub, mvfderiv_sub
          ((g₁.contMDiff.sub g₂.contMDiff).mdifferentiable (by simp)).mdifferentiableAt
        ((contMDiff_const (n := ∞)).mdifferentiable (by simp)).mdifferentiableAt,
        h1, h2, hdg, sub_self, sub_zero, zero_apply]
    have hg1 : g₁ = g₂ + diff + (g₁ x - g₂ x) • (1 : C^∞⟮I, M; ℝ⟯) := by
      ext y; simp [diff]; ring
    rw [hg1, h_add, h_add, ContMDiffMap.coe_add, ContMDiffMap.coe_add, Pi.add_apply, Pi.add_apply,
      h_vanish_sq f i diff hdiff_mem, DFunLike.congr_fun (h_const f i (g₁ x - g₂ x)) x,
      ContMDiffMap.coe_zero, Pi.zero_apply, add_zero, add_zero]
  have hrep_spec (a : Fin (Module.finrank ℝ E)) :
      (repFn a : M → ℝ) =ᶠ[𝓝 x]
        (fun y ↦ b.coord a (extChartAt I x y) - b.coord a (extChartAt I x x)) ∧
      (smoothVanishingIdeal I x).toCotangent (repFn a) = smoothCotangentBasis hx b a :=
    (exists_toCotangent_eq_smoothCotangentBasis hx b a).choose_spec
  have hdg_rep (a : Fin (Module.finrank ℝ E)) :
      mvfderiv I ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯) x =
        (b.coord a).toContinuousLinearMap := by
    rw [← smoothCotangentEquiv_toCotangent hx (repFn a), (hrep_spec a).2,
      smoothCotangentEquiv_smoothCotangentBasis]
  have hdg_approx (i : Fin m) :
      mvfderiv I (f i) x =
        mvfderiv I (∑ a : Fin (Module.finrank ℝ E),
          mvfderiv I (f i) x (bx a) •
            ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) x := by
    ext v
    have hsum_d :
        mvfderiv I (∑ a : Fin (Module.finrank ℝ E),
          mvfderiv I (f i) x (bx a) •
            ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) x =
        ∑ a : Fin (Module.finrank ℝ E),
          mvfderiv I (f i) x (bx a) •
            mvfderiv I ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯) x := by
      induction (Finset.univ : Finset (Fin (Module.finrank ℝ E))) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have h1 : MDiffAt (mvfderiv I (f i) x (bx a) •
            ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) x :=
          (contMDiff_const.mul
            ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯).contMDiff).mdifferentiable
            (by simp) x
        have h2 : MDiffAt (∑ a' ∈ s, mvfderiv I (f i) x (bx a') •
            ((repFn a' : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) x :=
          (Finset.sum_induction
            (fun a' ↦ mvfderiv I (f i) x (bx a') •
              ((repFn a' : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯))
            (fun g : C^∞⟮I, M; ℝ⟯ ↦ ContMDiff I 𝓘(ℝ, ℝ) ∞ (g : M → ℝ))
            (fun _ _ hg₁ hg₂ ↦ hg₁.add hg₂) contMDiff_const
            (fun a' _ ↦ contMDiff_const.mul
              ((repFn a' : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯).contMDiff)).mdifferentiable
            (by simp) x
        rw [ContMDiffMap.coe_sum] at h2
        rw [mvfderiv_add h1 h2, ih]
        congr 1
        exact mvfderiv_const_smul_field
          (((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯) : M → ℝ) x _
    rw [hsum_d, sum_apply]
    conv_lhs => rw [← bx.sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [smul_apply, hdg_rep a, smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
    rfl
  have h_replace : ∀ (k : ℕ) (hk : k ≤ m) (g : Fin m → C^∞⟮I, M; ℝ⟯),
      (∀ i : Fin m, (i : ℕ) < k →
        g i = ∑ a : Fin (Module.finrank ℝ E),
          mvfderiv I (f i) x (bx a) •
            ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) →
      (∀ i : Fin m, k ≤ (i : ℕ) → g i = f i) →
      Φ g x = Φ f x := by
    intro k
    induction k with
    | zero =>
      intro _ g _ hge
      have hgf : g = f := funext fun i ↦ hge i (Nat.zero_le _)
      rw [hgf]
    | succ k ih =>
      intro hk g hlt hge
      let idx : Fin m := ⟨k, hk⟩
      let g' := Function.update g idx (f idx)
      have h1 : Φ g x = Φ g' x := by
        have hg_eq : g = Function.update g' idx (g idx) := by
          ext j; by_cases hj : j = idx <;> simp [g', hj]
        rw [hg_eq, h_congr_diff g' idx (g idx) (f idx)]
        · have hidem : Function.update g' idx (f idx) = g' := by
            ext j; by_cases hj : j = idx <;> simp [g', hj]
          rw [hidem]
        · rw [hlt idx (Nat.lt_succ_self k), ContMDiffMap.coe_sum]
          exact (hdg_approx idx).symm
      rw [h1]
      refine ih (Nat.le_of_succ_le hk) g' (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · have hne : i ≠ idx := fun h ↦ Nat.ne_of_lt hi (congrArg Fin.val h)
        simp [g', hne, hlt i (Nat.lt_succ_of_lt hi)]
      · by_cases hEq : i = idx
        · subst hEq; simp [g']
        · have hgt : k + 1 ≤ (i : ℕ) :=
            Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hi (fun h ↦ hEq (Fin.ext h.symm)))
          simp [g', hEq, hge i hgt]
  let fapprox (i : Fin m) : C^∞⟮I, M; ℝ⟯ :=
    ∑ a : Fin (Module.finrank ℝ E),
      mvfderiv I (f i) x (bx a) •
        ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)
  have hΦ_approx : Φ f x = Φ fapprox x :=
    (h_replace m (le_refl m) fapprox (fun _ _ ↦ rfl)
      (fun i hi ↦ absurd hi (not_le_of_gt i.2))).symm
  let Ψ : AlternatingMap ℝ (Fin (Module.finrank ℝ E) → ℝ) ℝ (Fin m) :=
    AlternatingMap.mk
      { toFun := fun v ↦
          Φ (fun i ↦ ∑ a : Fin (Module.finrank ℝ E),
            v i a • ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) x
        map_update_add' := fun v i w₁ w₂ ↦ by
          cases Subsingleton.elim ‹DecidableEq (Fin m)› (instDecidableEqFin m)
          have hsum :
              (fun j ↦ ∑ a, Function.update v i (w₁ + w₂) j a •
                ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) =
              Function.update
                (fun j ↦ ∑ a, v j a • ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) i
                ((∑ a, w₁ a • ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) +
                 (∑ a, w₂ a • ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯))) := by
            ext j; by_cases hj : j = i
            · subst hj; simp [add_smul, Finset.sum_add_distrib]
            · simp [hj]
          have h1 :
              Function.update
                (fun j ↦ ∑ a, v j a • ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) i
                (∑ a, w₁ a • ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) =
              fun j ↦ ∑ a, Function.update v i w₁ j a •
                ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯) := by
            ext j; by_cases hj : j = i <;> simp [hj]
          have h2 :
              Function.update
                (fun j ↦ ∑ a, v j a • ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) i
                (∑ a, w₂ a • ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) =
              fun j ↦ ∑ a, Function.update v i w₂ j a •
                ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯) := by
            ext j; by_cases hj : j = i <;> simp [hj]
          rw [hsum, h_add, ContMDiffMap.coe_add, Pi.add_apply, h1, h2]
        map_update_smul' := fun v i c w ↦ by
          cases Subsingleton.elim ‹DecidableEq (Fin m)› (instDecidableEqFin m)
          have hsum :
              (fun j ↦ ∑ a, Function.update v i (c • w) j a •
                ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) =
              Function.update
                (fun j ↦ ∑ a, v j a • ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) i
                (c • ∑ a, w a • ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) := by
            ext j; by_cases hj : j = i
            · subst hj; simp [Finset.smul_sum, mul_smul]
            · simp [hj]
          have h1 :
              Function.update
                (fun j ↦ ∑ a, v j a • ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) i
                (∑ a, w a • ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) =
              fun j ↦ ∑ a, Function.update v i w j a •
                ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯) := by
            ext j; by_cases hj : j = i <;> simp [hj]
          rw [hsum, h_smul, ContMDiffMap.coe_smul, Pi.smul_apply, h1]
          simp only [RingHom.id_apply] }
      fun v i j hEq hij ↦ by
        have hfg :
            (fun k ↦ ∑ a, v k a • ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) i =
            (fun k ↦ ∑ a, v k a • ((repFn a : smoothVanishingIdeal I x) : C^∞⟮I, M; ℝ⟯)) j := by
          simp [hEq]
        dsimp only
        rw [h_alt _ i j hij hfg, ContMDiffMap.coe_zero, Pi.zero_apply]
  let eV : (Fin (Module.finrank ℝ E) → ℝ) ≃ₗ[ℝ] Dual ℝ (TangentSpace I x) :=
    (Pi.basisFun ℝ (Fin (Module.finrank ℝ E))).equiv bx.dualBasis (Equiv.refl _)
  have heV_apply : ∀ (c : Fin (Module.finrank ℝ E) → ℝ) (w : TangentSpace I x),
      eV c w = ∑ a, c a * bx.repr w a := by
    intro c w
    conv_lhs => rw [← (Pi.basisFun ℝ (Fin (Module.finrank ℝ E))).sum_repr c, map_sum]
    rw [LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp only [eV]
    rw [map_smul, Module.Basis.equiv_apply, Equiv.refl_apply, LinearMap.smul_apply,
      Module.Basis.dualBasis_apply, Pi.basisFun_repr, smul_eq_mul]
  let Ψ' : AlternatingMap ℝ (Dual ℝ (TangentSpace I x)) ℝ (Fin m) :=
    Ψ.compLinearMap eV.symm.toLinearMap
  let L : ⋀[ℝ]^m (Dual ℝ (TangentSpace I x)) →ₗ[ℝ] ℝ :=
    exteriorPower.alternatingMapLinearEquiv Ψ'
  have hL_eval : L (exteriorPower.ιMulti ℝ m (fun i ↦ covectorOfFunction (f i) x)) = Φ f x := by
    rw [hΦ_approx]
    have harg : (fun i ↦ covectorOfFunction (f i) x) =
        fun i ↦ eV (fun a ↦ mvfderiv I (f i) x (bx a)) := by
      ext i v
      rw [heV_apply, covectorOfFunction_apply]
      conv_lhs => rw [← bx.sum_repr v, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [harg]
    have hcomp : exteriorPower.ιMulti ℝ m (fun i ↦ eV (fun a ↦ mvfderiv I (f i) x (bx a))) =
        exteriorPower.ιMulti ℝ m (eV ∘ fun i a ↦ mvfderiv I (f i) x (bx a)) := rfl
    rw [hcomp, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    simp only [Ψ', Ψ, AlternatingMap.compLinearMap_apply, Function.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, fapprox]
    rfl
  have hθ_eq :
      multivectorEval m (multivectorSectionOfMultiderivation Φ x)
        (fun i ↦ covectorOfFunction (f i) x) =
      L (exteriorPower.ιMulti ℝ m (fun i ↦ covectorOfFunction (f i) x)) := by
    dsimp only [multivectorSectionOfMultiderivation]
    rw [multivectorEval_def, map_sum]
    have hL_basis : L = ∑ s : powersetCard (Fin (Module.finrank ℝ E)) m,
        Φ (fun r ↦ (repFn (powersetCard.ofFinEmbEquiv.symm s r) : C^∞⟮I, M; ℝ⟯)) x •
          (exteriorPower.pairingDual ℝ (TangentSpace I x) m).flip (bx.exteriorPower m s) := by
      refine (bx.dualBasis.exteriorPower m).ext fun s ↦ ?_
      rw [LinearMap.sum_apply, Finset.sum_eq_single s]
      · rw [LinearMap.smul_apply, LinearMap.flip_apply,
          exteriorPower.pairingDual_apply_dualBasis_exteriorPower,
          Module.Basis.dualBasis_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
          smul_eq_mul, mul_one, exteriorPower.basis_apply, exteriorPower.ιMulti_family]
        have heV : (eV ∘ fun r ↦ Pi.basisFun ℝ (Fin (Module.finrank ℝ E))
            (powersetCard.ofFinEmbEquiv.symm s r)) =
            ⇑bx.dualBasis ∘ ⇑(powersetCard.ofFinEmbEquiv.symm s) := by
          ext r v
          dsimp only [eV, Function.comp_apply]
          rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.dualBasis_apply]
        rw [← heV]
        dsimp only [L]
        rw [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
        simp only [Ψ', Ψ, AlternatingMap.compLinearMap_apply, Function.comp_apply,
          LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, AlternatingMap.coe_mk,
          MultilinearMap.coe_mk, Pi.basisFun_apply]
        congr 2
        refine funext fun i ↦ ?_
        rw [Finset.sum_eq_single ((powersetCard.ofFinEmbEquiv.symm s) i)]
        · rw [Pi.single_eq_same, one_smul]
        · intro a _ ha
          rw [Pi.single_eq_of_ne ha, zero_smul]
        · intro hi; exact absurd (Finset.mem_univ _) hi
      · intro t _ hts
        rw [LinearMap.smul_apply, LinearMap.flip_apply,
          exteriorPower.pairingDual_apply_dualBasis_exteriorPower,
          Module.Basis.dualBasis_apply, Module.Basis.repr_self,
          Finsupp.single_eq_of_ne hts.symm, smul_eq_mul, mul_zero]
      · intro hs; exact absurd (Finset.mem_univ s) hs
    rw [hL_basis, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    congr 1
  exact hθ_eq.trans hL_eval

/-- An alternating `ℝ`-multilinear bracket `Φ : (Fin m → C^∞⟮I, M; ℝ⟯) → C^∞⟮I, M; ℝ⟯` satisfying
the Leibniz rule in each argument is uniquely induced by a smooth `m`-multivector field. -/
def ofAlternatingMultiderivation {m : ℕ}
    (Φ : (Fin m → C^∞⟮I, M; ℝ⟯) → C^∞⟮I, M; ℝ⟯)
    (h_alt : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i j : Fin m), i ≠ j → f i = f j → Φ f = 0)
    (h_add : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i : Fin m) (g₁ g₂ : C^∞⟮I, M; ℝ⟯),
      Φ (Function.update f i (g₁ + g₂)) =
        Φ (Function.update f i g₁) + Φ (Function.update f i g₂))
    (h_smul : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i : Fin m) (c : ℝ) (g : C^∞⟮I, M; ℝ⟯),
      Φ (Function.update f i (c • g)) = c • Φ (Function.update f i g))
    (h_mul : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i : Fin m) (g₁ g₂ : C^∞⟮I, M; ℝ⟯),
      Φ (Function.update f i (g₁ * g₂)) =
        g₁ * Φ (Function.update f i g₂) + g₂ * Φ (Function.update f i g₁)) :
    SmoothMultivector I M m where
  toFun := multivectorSectionOfMultiderivation Φ
  smooth' f := by
    convert (Φ f).contMDiff using 1
    ext x
    exact multivectorEval_multivectorSectionOfMultiderivation Φ h_alt h_add h_smul h_mul f x

@[simp, grind =]
theorem bracket_ofAlternatingMultiderivation {m : ℕ}
    (Φ : (Fin m → C^∞⟮I, M; ℝ⟯) → C^∞⟮I, M; ℝ⟯)
    (h_alt : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i j : Fin m), i ≠ j → f i = f j → Φ f = 0)
    (h_add : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i : Fin m) (g₁ g₂ : C^∞⟮I, M; ℝ⟯),
      Φ (Function.update f i (g₁ + g₂)) =
        Φ (Function.update f i g₁) + Φ (Function.update f i g₂))
    (h_smul : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i : Fin m) (c : ℝ) (g : C^∞⟮I, M; ℝ⟯),
      Φ (Function.update f i (c • g)) = c • Φ (Function.update f i g))
    (h_mul : ∀ (f : Fin m → C^∞⟮I, M; ℝ⟯) (i : Fin m) (g₁ g₂ : C^∞⟮I, M; ℝ⟯),
      Φ (Function.update f i (g₁ * g₂)) =
        g₁ * Φ (Function.update f i g₂) + g₂ * Φ (Function.update f i g₁))
    (f : Fin m → C^∞⟮I, M; ℝ⟯) :
    (ofAlternatingMultiderivation Φ h_alt h_add h_smul h_mul).bracket f = Φ f := by
  ext x
  exact multivectorEval_multivectorSectionOfMultiderivation Φ h_alt h_add h_smul h_mul f x

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] in
private lemma bracket_eq_zero_of_eq {m : ℕ} (𝒩 : SmoothMultivector I M m)
    (f : Fin m → C^∞⟮I, M; ℝ⟯) {i j : Fin m} (hij : i ≠ j) (hf : f i = f j) :
    𝒩.bracket f = 0 := by
  have hswap : f ∘ Equiv.swap i j = f := by
    ext k
    by_cases hki : k = i
    · subst hki; simp [hf]
    · by_cases hkj : k = j
      · subst hkj; simp [hf]
      · simp [Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hp := 𝒩.bracket_comp_perm f (Equiv.swap i j)
  rw [hswap, Equiv.Perm.sign_swap hij] at hp
  simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul] at hp
  ext x
  have hx := DFunLike.congr_fun hp x
  simp only [ContMDiffMap.coe_neg, ContMDiffMap.coe_zero, Pi.neg_apply, Pi.zero_apply] at hx ⊢
  linarith

/-- Lift of an `ℝ`-derivation `D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯` to a degree-preserving
operator on smooth `m`-multivector fields via
`(derivationLift D 𝒩)(f₁, …, fₘ) = D(𝒩(f₁, …, fₘ)) - ∑ᵢ 𝒩(f₁, …, D(fᵢ), …, fₘ)`. -/
def derivationLift (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) {m : ℕ}
    (𝒩 : SmoothMultivector I M m) : SmoothMultivector I M m :=
  ofAlternatingMultiderivation
    (fun f ↦ D (𝒩.bracket f) - ∑ i : Fin m, 𝒩.bracket (Function.update f i (D (f i))))
    (fun f i j hij hf ↦ by
      have h0 : 𝒩.bracket f = 0 := bracket_eq_zero_of_eq 𝒩 f hij hf
      rw [h0, map_zero, zero_sub, neg_eq_zero]
      have hpair : ∑ k ∈ ({i, j} : Finset (Fin m)),
          𝒩.bracket (Function.update f k (D (f k))) = 0 := by
        rw [Finset.sum_pair hij]
        have hswap : Function.update f j (D (f j)) =
            (Function.update f i (D (f i))) ∘ Equiv.swap i j := by
          ext k
          by_cases hki : k = i
          · subst hki; simp [hij, hij.symm, hf]
          · by_cases hkj : k = j
            · subst hkj; simp [hf]
            · simp [hki, hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]
        rw [hswap, 𝒩.bracket_comp_perm, Equiv.Perm.sign_swap hij]
        simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_smul, one_smul,
          add_neg_cancel]
      rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin m))), hpair]
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      refine bracket_eq_zero_of_eq 𝒩 _ hij ?_
      simp [Ne.symm hk.1, Ne.symm hk.2, hf])
    (fun f i g₁ g₂ ↦ by
      rw [𝒩.bracket_update_add, map_add,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, Function.update_idem, map_add, 𝒩.bracket_update_add]
      have hrest :
          ∑ k ∈ Finset.univ.erase i,
            𝒩.bracket (Function.update (Function.update f i (g₁ + g₂)) k
              (D (Function.update f i (g₁ + g₂) k))) =
          ∑ k ∈ Finset.univ.erase i,
            (𝒩.bracket (Function.update (Function.update f i g₁) k
              (D (Function.update f i g₁ k))) +
             𝒩.bracket (Function.update (Function.update f i g₂) k
              (D (Function.update f i g₂ k)))) := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hki' : i ≠ k := hki.symm
        simp only [Function.update_of_ne hki]
        have hu1 : Function.update (Function.update f i (g₁ + g₂)) k (D (f k)) =
            Function.update (Function.update f k (D (f k))) i (g₁ + g₂) :=
          Function.update_comm hki' _ _ f
        have hu2 : Function.update (Function.update f i g₁) k (D (f k)) =
            Function.update (Function.update f k (D (f k))) i g₁ :=
          Function.update_comm hki' _ _ f
        have hu3 : Function.update (Function.update f i g₂) k (D (f k)) =
            Function.update (Function.update f k (D (f k))) i g₂ :=
          Function.update_comm hki' _ _ f
        rw [hu1, hu2, hu3, 𝒩.bracket_update_add]
      rw [hrest, Finset.sum_add_distrib]
      abel)
    (fun f i c g ↦ by
      rw [𝒩.bracket_update_smul, D.map_smul,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, Function.update_idem, D.map_smul, 𝒩.bracket_update_smul]
      have hrest :
          ∑ k ∈ Finset.univ.erase i,
            𝒩.bracket (Function.update (Function.update f i (c • g)) k
              (D (Function.update f i (c • g) k))) =
          c • ∑ k ∈ Finset.univ.erase i,
            𝒩.bracket (Function.update (Function.update f i g) k
              (D (Function.update f i g k))) := by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hki' : i ≠ k := hki.symm
        simp only [Function.update_of_ne hki]
        have hu1 : Function.update (Function.update f i (c • g)) k (D (f k)) =
            Function.update (Function.update f k (D (f k))) i (c • g) :=
          Function.update_comm hki' _ _ f
        have hu2 : Function.update (Function.update f i g) k (D (f k)) =
            Function.update (Function.update f k (D (f k))) i g :=
          Function.update_comm hki' _ _ f
        rw [hu1, hu2, 𝒩.bracket_update_smul]
      rw [hrest, ← smul_add, smul_sub])
    (fun f i g₁ g₂ ↦ by
      rw [𝒩.bracket_update_mul, map_add, Derivation.leibniz, Derivation.leibniz,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp only [Function.update_self, Function.update_idem, Derivation.leibniz, smul_eq_mul,
        𝒩.bracket_update_add, 𝒩.bracket_update_mul]
      have hrest :
          ∑ k ∈ Finset.univ.erase i,
            𝒩.bracket (Function.update (Function.update f i (g₁ * g₂)) k
              (D (Function.update f i (g₁ * g₂) k))) =
          g₁ * ∑ k ∈ Finset.univ.erase i,
            𝒩.bracket (Function.update (Function.update f i g₂) k
              (D (Function.update f i g₂ k))) +
          g₂ * ∑ k ∈ Finset.univ.erase i,
            𝒩.bracket (Function.update (Function.update f i g₁) k
              (D (Function.update f i g₁ k))) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hki : k ≠ i := (Finset.mem_erase.mp hk).1
        have hki' : i ≠ k := hki.symm
        simp only [Function.update_of_ne hki]
        have hu1 : Function.update (Function.update f i (g₁ * g₂)) k (D (f k)) =
            Function.update (Function.update f k (D (f k))) i (g₁ * g₂) :=
          Function.update_comm hki' _ _ f
        have hu2 : Function.update (Function.update f i g₂) k (D (f k)) =
            Function.update (Function.update f k (D (f k))) i g₂ :=
          Function.update_comm hki' _ _ f
        have hu3 : Function.update (Function.update f i g₁) k (D (f k)) =
            Function.update (Function.update f k (D (f k))) i g₁ :=
          Function.update_comm hki' _ _ f
        rw [hu1, hu2, hu3, 𝒩.bracket_update_mul]
      rw [hrest]
      ring)

@[simp, grind =]
theorem bracket_derivationLift (D : Derivation ℝ C^∞⟮I, M; ℝ⟯ C^∞⟮I, M; ℝ⟯) {m : ℕ}
    (𝒩 : SmoothMultivector I M m) (f : Fin m → C^∞⟮I, M; ℝ⟯) :
    (derivationLift D 𝒩).bracket f =
      D (𝒩.bracket f) - ∑ i : Fin m, 𝒩.bracket (Function.update f i (D (f i))) :=
  bracket_ofAlternatingMultiderivation _ _ _ _ _ f

/-- Lie derivative `L_X 𝒩 ∈ 𝔛^m(M)` of a smooth `m`-multivector field `𝒩` along a smooth
vector field `X`, characterized by
`(L_X 𝒩)(df₁, …, dfₘ) = X(𝒩(df₁, …, dfₘ)) - ∑ᵢ 𝒩(df₁, …, d(X(fᵢ)), …, dfₘ)`. -/
def lieDeriv (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {m : ℕ}
    (𝒩 : SmoothMultivector I M m) : SmoothMultivector I M m :=
  derivationLift (vectorFieldDerivation X) 𝒩

/-- Evaluation of `L_X 𝒩` on exact differentials `df₁, …, dfₘ`. -/
@[simp, grind =]
theorem bracket_lieDeriv (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) {m : ℕ}
    (𝒩 : SmoothMultivector I M m) (f : Fin m → C^∞⟮I, M; ℝ⟯) :
    (𝒩.lieDeriv X).bracket f =
      vectorFieldDerivation X (𝒩.bracket f) -
        ∑ i : Fin m, 𝒩.bracket (Function.update f i (vectorFieldDerivation X (f i))) :=
  bracket_derivationLift _ 𝒩 f

/-- Lie derivative of a single vector field coincides with the Lie bracket:
`L_X Y = [X, Y]`. -/
@[simp, grind =]
theorem lieDeriv_ofVectorField (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (ofVectorField Y).lieDeriv X =
      ofVectorField ⟨VectorField.mlieBracket I X Y,
        contMDiff_mlieBracket X.contMDiff Y.contMDiff⟩ := by
  ext x
  suffices hpt : ((ofVectorField Y).lieDeriv X) x =
      (ofVectorField ⟨VectorField.mlieBracket I X Y,
        contMDiff_mlieBracket X.contMDiff Y.contMDiff⟩) x from
    congrArg Subtype.val hpt
  apply (exteriorPower.oneEquiv ℝ (TangentSpace I x)).injective
  rw [ofVectorField_apply, LinearEquiv.apply_symm_apply]
  apply tangentToPointDerivation_injective x
  ext (g : C^∞⟮I, M; ℝ⟯)
  rw [tangentToPointDerivation_apply, tangentToPointDerivation_apply]
  have h1 : mvfderiv I g x ((exteriorPower.oneEquiv ℝ (TangentSpace I x))
      (((ofVectorField Y).lieDeriv X) x)) =
      ((ofVectorField Y).lieDeriv X).bracket (fun _ ↦ g) x := by
    rw [bracket_apply, multivectorEval_def]
    have h1eq : (((ofVectorField Y).lieDeriv X) x) =
        (exteriorPower.oneEquiv ℝ (TangentSpace I x)).symm
          ((exteriorPower.oneEquiv ℝ (TangentSpace I x)) (((ofVectorField Y).lieDeriv X) x)) :=
      ((exteriorPower.oneEquiv ℝ (TangentSpace I x)).symm_apply_apply _).symm
    rw [h1eq, exteriorPower.oneEquiv_symm_apply,
      exteriorPower.pairingDual_ιMulti_ιMulti, Matrix.det_fin_one, Matrix.of_apply,
      covectorOfFunction_apply, exteriorPower.oneEquiv_ιMulti]
  rw [h1, bracket_lieDeriv, bracket_ofVectorField]
  have hupd : Function.update (fun _ : Fin 1 ↦ g) 0 (vectorFieldDerivation X g) =
      fun _ : Fin 1 ↦ vectorFieldDerivation X g := by
    ext i; fin_cases i; rfl
  rw [Fin.sum_univ_one, hupd, bracket_ofVectorField, ContMDiffMap.coe_sub, Pi.sub_apply]
  dsimp only [ContMDiffSection.coeFn_mk]
  have hlie := Derivation.vectorField_lie (I := I) (vectorFieldDerivation X)
    (vectorFieldDerivation Y) x
  have hX : (vectorFieldDerivation X).vectorField = ⇑X :=
    funext X.vectorField_vectorFieldDerivation
  have hY : (vectorFieldDerivation Y).vectorField = ⇑Y :=
    funext Y.vectorField_vectorFieldDerivation
  rw [hX, hY] at hlie
  rw [← hlie, Derivation.mvfderiv_vectorField, Derivation.commutator_apply,
    ContMDiffMap.coe_sub, Pi.sub_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply,
    ContMDiffSection.vectorFieldDerivation_apply_apply]

/-! ### Extensionality by bracket evaluation -/

private lemma multivectorEval_dualBasis_eq_repr {d m : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] (b : Module.Basis (Fin d) ℝ V) (u : ⋀[ℝ]^m V)
    (s : Set.powersetCard (Fin d) m) :
    multivectorEval m u (fun r ↦ b.dualBasis (Set.powersetCard.ofFinEmbEquiv.symm s r)) =
      (b.exteriorPower m).repr u s := by
  rw [multivectorEval_def, ← (b.exteriorPower m).sum_repr u, map_sum]
  simp only [map_smul, smul_eq_mul]
  have hdiag : ∀ t : Set.powersetCard (Fin d) m,
      exteriorPower.pairingDual ℝ V m
        (exteriorPower.ιMulti ℝ m (fun r ↦ b.dualBasis (Set.powersetCard.ofFinEmbEquiv.symm s r)))
        ((b.exteriorPower m) t) =
      if s = t then 1 else 0 := by
    intro t
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family, ← multivectorEval_def,
      multivectorEval_ιMulti]
    by_cases hst : s = t
    · subst hst
      simp only [↓reduceIte]
      have hmat :
          (Matrix.of fun r c : Fin m ↦
            b.dualBasis (Set.powersetCard.ofFinEmbEquiv.symm s r)
              ((b ∘ Set.powersetCard.ofFinEmbEquiv.symm s) c)) = 1 := by
        ext r c
        simp only [Function.comp_apply, Module.Basis.dualBasis_apply_self, Matrix.of_apply,
          Matrix.one_apply]
        by_cases hrc : r = c
        · subst hrc; simp
        · have hne : Set.powersetCard.ofFinEmbEquiv.symm s c ≠
              Set.powersetCard.ofFinEmbEquiv.symm s r :=
            fun h ↦ hrc ((Set.powersetCard.ofFinEmbEquiv.symm s).injective h.symm)
          simp [hrc, hne]
      rw [hmat, Matrix.det_one]
    · simp only [hst, ↓reduceIte]
      have hnot_sub : ¬ (s.val ⊆ t.val) := by
        intro hsub
        apply hst
        apply Subtype.ext
        exact Finset.eq_of_subset_of_card_le hsub (by rw [s.prop, t.prop])
      obtain ⟨a, has, hat⟩ := Finset.not_subset.mp hnot_sub
      obtain ⟨r₀, hr₀⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s a).mpr has
      refine Matrix.det_eq_zero_of_row_eq_zero r₀ fun c ↦ ?_
      simp only [Matrix.of_apply, Function.comp_apply, hr₀, Module.Basis.dualBasis_apply_self]
      have hne : Set.powersetCard.ofFinEmbEquiv.symm t c ≠ a := by
        intro h
        exact hat (h ▸ (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem t _).mp ⟨c, rfl⟩)
      simp [hne]
  simp only [hdiag, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [(b.exteriorPower m).sum_repr u]

omit [BoundarylessManifold I M] in
/-- Two smooth `m`-multivector fields whose induced `m`-ary brackets agree on all tuples of
smooth functions are equal. -/
theorem ext_of_bracket_eq {m : ℕ} {𝒩₁ 𝒩₂ : SmoothMultivector I M m}
    (h : ∀ f : Fin m → C^∞⟮I, M; ℝ⟯, 𝒩₁.bracket f = 𝒩₂.bracket f) : 𝒩₁ = 𝒩₂ := by
  ext x
  suffices hpt : 𝒩₁ x = 𝒩₂ x from congrArg Subtype.val hpt
  let bx : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) := Module.finBasis ℝ E
  apply (bx.exteriorPower m).repr.injective
  ext s
  rw [← multivectorEval_dualBasis_eq_repr bx (𝒩₁ x) s,
    ← multivectorEval_dualBasis_eq_repr bx (𝒩₂ x) s]
  have hex : ∀ r : Fin m, ∃ g : C^∞⟮I, M; ℝ⟯,
      covectorOfFunction g x = bx.dualBasis (Set.powersetCard.ofFinEmbEquiv.symm s r) := by
    intro r
    let L : E →L[ℝ] ℝ :=
      (bx.dualBasis (Set.powersetCard.ofFinEmbEquiv.symm s r)).toContinuousLinearMap
    obtain ⟨g, -, hg⟩ := TauCeti.exists_contMDiffMap_mvfderiv_eq (I := I) x (0 : ℝ) L
    refine ⟨g, ?_⟩
    ext v
    have hv := DFunLike.congr_fun hg v
    simpa [covectorOfFunction_apply, L] using hv
  choose g hg using hex
  have hgx := DFunLike.congr_fun (h g) x
  simpa only [bracket_apply, hg] using hgx

end Reconstruction

end SmoothMultivector

end

end Papers.arxiv_2510_08307
