module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Ridge Kernel Averaging and
   Uniform Approximation", arXiv:2508.17410, https://arxiv.org/abs/2508.17410. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2508_17410.RidgeKernels

import PaperLib.Analysis.Approximation.ShallowNetwork.PolynomialSynthesis
import PaperLib.Analysis.PositiveDefinite.Aronszajn
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.TietzeExtension

/-!
# Slice-Wise Universality Dichotomy for Parametric Ridge Kernels

This module formalizes the slice-wise polynomial versus non-polynomial universality dichotomy
for parametric ridge-kernel function classes $H_\rho$ on compact subsets $X \subseteq \mathbb{R}^d$,
under standard Lean axioms.

1. **Polynomial-slice obstruction**: If every one-dimensional slice $s \mapsto K(s, t)$ is a
   polynomial of degree at most $m$, then every ridge atom $\psi_z$ and every integral function
   $f \in H_\rho$ restricts on $X$ to the finite-dimensional subspace of multivariate polynomials
   of total degree at most $m$. When $d \ge 1$ and $X$ has nonempty interior, the family
   $\{H_\rho : \rho \text{ finite}\}$ is therefore non-universal (bounded away in uniform norm
   from degree-$(m + 1)$ polynomials).
2. **Non-polynomial slice universality and slice-support repair**: If there exists
   $t_0 \in \mathbb{R}$ such that $s \mapsto K(s, t_0)$ is not a polynomial, then the linear span
   of the single-slice dictionary $\{x \mapsto K(\langle a, x \rangle + b, t_0) :
   a \in \mathbb{R}^d,\, b \in \mathbb{R}\}$ is uniformly dense in $C(X, \mathbb{R})$ for any
   compact $X \subseteq \mathbb{R}^d$. Moreover, for any finite Borel measure $\rho$ whose support
   contains $\mathbb{R}^d \times \mathbb{R} \times \{t_0\}$ (and in particular for an explicit
   probability measure supported on $\{t = t_0\}$), $H_\rho$ and its RKHS are dense in
   $C(X, \mathbb{R})$.

## Main declarations

* `Papers.arxiv_2508_17410.ridgePoly`, `Papers.arxiv_2508_17410.eval_ridgePoly`,
  `Papers.arxiv_2508_17410.totalDegree_ridgePoly_le`: multivariate polynomial expansion of
  polynomial-slice ridge atoms.
* `Papers.arxiv_2508_17410.polyFunSubmoduleOn`,
  `Papers.arxiv_2508_17410.ridgeAtom_mem_polyFunSubmoduleOn`,
  `Papers.arxiv_2508_17410.integralFun_mem_polyFunSubmoduleOn`,
  `Papers.arxiv_2508_17410.not_dense_integralClass_of_poly_slices`,
  `Papers.arxiv_2508_17410.prop6_poly_d_zero_counterexample`: finite-dimensional polynomial
  containment, non-universality when $d \ge 1$ and all slices have degree $\le m$, and
  counterexample showing non-universality fails when $d = 0$.
* `Papers.arxiv_2508_17410.sliceAtomSet`,
  `Papers.arxiv_2508_17410.dense_span_sliceAtomSet_of_not_poly`,
  `Papers.arxiv_2508_17410.prop6_literal_counterexample`,
  `Papers.arxiv_2508_17410.dense_integralFun_of_slice_subset_support`,
  `Papers.arxiv_2508_17410.dense_rkhs_of_slice_subset_support`,
  `Papers.arxiv_2508_17410.exists_probMeasure_slice_universal`: single-slice dictionary density,
  counterexample to the unguarded positive-slice-mass statement, and slice-supported universality.

## Source correspondence

* `random-nn.tex` (Section 2, `arXiv:2508.17410v1`):
  - Proposition 6(1): `polyFunSubmoduleOn`, `ridgeAtom_mem_polyFunSubmoduleOn`,
    `integralFun_mem_polyFunSubmoduleOn`, `not_dense_integralClass_of_poly_slices`,
    `prop6_poly_d_zero_counterexample`.
  - Proposition 6(2) (repaired; see `README.md`): `sliceAtomSet`,
    `dense_span_sliceAtomSet_of_not_poly`, `prop6_literal_counterexample`,
    `dense_integralFun_of_slice_subset_support`, `dense_rkhs_of_slice_subset_support`,
    `exists_probMeasure_slice_universal`.
-/

namespace Papers.arxiv_2508_17410

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Polynomial-Slice Obstruction -/

section PolynomialSlices

/-- Multivariate polynomial representing `x ↦ p.eval (⟪a, x⟫_ℝ + b)` on `EuclideanSpace ℝ (Fin d)`.
-/
@[nolint defsWithUnderscore]
def ridgePoly (d : ℕ) (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) (p : Polynomial ℝ) :
    MvPolynomial (Fin d) ℝ :=
  p.sum fun k c ↦
    MvPolynomial.C c *
      (∑ i : Fin d, MvPolynomial.C (a.ofLp i) * MvPolynomial.X i + MvPolynomial.C b) ^ k

/-- Evaluation of `ridgePoly` agrees pointwise with `p.eval (⟪a, x⟫_ℝ + b)`. -/
@[simp]
theorem eval_ridgePoly (d : ℕ) (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) (p : Polynomial ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    MvPolynomial.eval x.ofLp (ridgePoly d a b p) = p.eval (⟪a, x⟫_ℝ + b) := by
  rw [ridgePoly, Polynomial.sum_def]
  simp only [map_sum, map_mul, map_pow, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hin : (∑ i : Fin d, a.ofLp i * x.ofLp i) = ⟪a, x⟫_ℝ := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hin, Polynomial.eval_eq_sum]
  rfl

private lemma totalDegree_linearForm_le (d : ℕ) (a : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    (∑ i : Fin d, MvPolynomial.C (a.ofLp i) * MvPolynomial.X i + MvPolynomial.C b :
      MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (by simp))
  refine Finset.sum_induction _ (fun q : MvPolynomial (Fin d) ℝ ↦ q.totalDegree ≤ 1)
    (fun _ _ h₁ h₂ ↦ (MvPolynomial.totalDegree_add _ _).trans (max_le h₁ h₂))
    (by simp) fun i _ ↦ ?_
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  simp [MvPolynomial.totalDegree_X]

/-- Total degree bound: `(ridgePoly d a b p).totalDegree ≤ p.natDegree`. -/
theorem totalDegree_ridgePoly_le (d : ℕ) (a : EuclideanSpace ℝ (Fin d)) (b : ℝ)
    (p : Polynomial ℝ) :
    (ridgePoly d a b p).totalDegree ≤ p.natDegree := by
  rw [ridgePoly, Polynomial.sum_def]
  refine Finset.sum_induction _ (fun q : MvPolynomial (Fin d) ℝ ↦ q.totalDegree ≤ p.natDegree)
    (fun _ _ h₁ h₂ ↦ (MvPolynomial.totalDegree_add _ _).trans (max_le h₁ h₂))
    (by simp) fun k hk ↦ ?_
  have hk_le : k ≤ p.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_pow _ k).trans ?_
  calc k * (∑ i : Fin d, MvPolynomial.C (a.ofLp i) * MvPolynomial.X i +
        MvPolynomial.C b : MvPolynomial (Fin d) ℝ).totalDegree
      ≤ k * 1 := Nat.mul_le_mul_left k (totalDegree_linearForm_le d a b)
    _ = k := mul_one k
    _ ≤ p.natDegree := hk_le

/-- Evaluation of a multivariate polynomial `q : MvPolynomial (Fin d) ℝ` on
`EuclideanSpace ℝ (Fin d)` is continuous. -/
theorem continuous_mvPoly_eval (d : ℕ) (q : MvPolynomial (Fin d) ℝ) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp q) := by
  induction q using MvPolynomial.induction_on with
  | C r =>
    simpa only [MvPolynomial.eval_C] using continuous_const
  | add p q hp hq =>
    rw [show (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp (p + q)) =
        fun x ↦ MvPolynomial.eval x.ofLp p + MvPolynomial.eval x.ofLp q from
      funext fun x ↦ map_add _ _ _]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp continuous_id)

/-- Linear map evaluating bounded-degree multivariate polynomials as continuous functions on `X`. -/
@[expose, nolint defsWithUnderscore]
def polyEvalLinearMap (d m : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) :
    MvPolynomial.restrictTotalDegree (Fin d) ℝ m →ₗ[ℝ] C(X, ℝ) where
  toFun q :=
    ⟨fun x : X ↦ MvPolynomial.eval x.1.ofLp q.1,
      (continuous_mvPoly_eval d q.1).comp continuous_subtype_val⟩
  map_add' q₁ q₂ := by
    ext x
    simp
  map_smul' r q := by
    ext x
    simp

/-- Subspace of `C(X, ℝ)` consisting of restrictions of multivariate polynomials of total degree
at most `m`. -/
@[expose, nolint defsWithUnderscore]
def polyFunSubmoduleOn (d m : ℕ) (X : Set (EuclideanSpace ℝ (Fin d))) :
    Submodule ℝ C(X, ℝ) :=
  LinearMap.range (polyEvalLinearMap d m X)

/-- Membership in `polyFunSubmoduleOn d m X` in terms of `MvPolynomial.totalDegree ≤ m`. -/
theorem mem_polyFunSubmoduleOn_iff (d m : ℕ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (f : C(X, ℝ)) :
    f ∈ polyFunSubmoduleOn d m X ↔
      ∃ q : MvPolynomial (Fin d) ℝ, q.totalDegree ≤ m ∧
        ∀ x : X, f x = MvPolynomial.eval x.1.ofLp q := by
  constructor
  · rintro ⟨⟨q, hq⟩, rfl⟩
    exact ⟨q, (MvPolynomial.mem_restrictTotalDegree (σ := Fin d) (R := ℝ) (m := m) q).mp hq,
      fun _ ↦ rfl⟩
  · rintro ⟨q, hq, hfx⟩
    refine ⟨⟨q, (MvPolynomial.mem_restrictTotalDegree (σ := Fin d) (R := ℝ) (m := m) q).mpr hq⟩,
      ?_⟩
    ext x
    exact (hfx x).symm

/-- The restricted multivariate polynomial subspace `polyFunSubmoduleOn d m X` is
finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalPolyFunSubmoduleOn (d m : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    FiniteDimensional ℝ (polyFunSubmoduleOn d m X) := by
  let monoCM : (Fin d → Fin (m + 1)) → C(X, ℝ) := fun e ↦
    ⟨fun x : X ↦ ∏ i : Fin d, (x.1.ofLp i) ^ (e i : ℕ), by
      have hc : Continuous (∏ i : Fin d, fun x : X ↦ (x.1.ofLp i) ^ (e i : ℕ)) := by
        refine Finset.prod_induction _ Continuous (fun _ _ hf hg ↦ hf.mul hg)
          continuous_const fun i _ ↦ ?_
        exact ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp
          continuous_subtype_val).pow (e i)
      exact hc.congr fun x ↦ Finset.prod_apply x Finset.univ _⟩
  let W : Submodule ℝ C(X, ℝ) := Submodule.span ℝ (Set.range monoCM)
  have hW_fin : Module.Finite ℝ W :=
    Module.Finite.span_of_finite ℝ (Set.finite_range monoCM)
  have hle : polyFunSubmoduleOn d m X ≤ W := by
    intro f hf
    rw [mem_polyFunSubmoduleOn_iff] at hf
    obtain ⟨q, hq_deg, hq_eq⟩ := hf
    have hq_sum : q = ∑ s ∈ q.support, q.coeff s • MvPolynomial.monomial s (1 : ℝ) := by
      conv_lhs => rw [q.as_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    have h_mono : ∀ s ∈ q.support,
        (⟨fun x : X ↦ MvPolynomial.eval x.1.ofLp (MvPolynomial.monomial s (1 : ℝ)),
          (continuous_mvPoly_eval d _).comp continuous_subtype_val⟩ : C(X, ℝ)) ∈ W := by
      intro s hs
      have hs_deg : (s.sum fun _ e ↦ e) ≤ m :=
        (Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e) hs).trans hq_deg
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs_deg
      have hi_le : ∀ i : Fin d, s i ≤ m := fun i ↦
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hs_deg
      let e : Fin d → Fin (m + 1) := fun i ↦ ⟨s i, Nat.lt_succ_of_le (hi_le i)⟩
      refine Submodule.subset_span ⟨e, ?_⟩
      ext x
      simp only [monoCM, ContinuousMap.coe_mk, MvPolynomial.eval_monomial, one_mul]
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    have hf_eq : f = ∑ s ∈ q.support, q.coeff s •
        (⟨fun x : X ↦ MvPolynomial.eval x.1.ofLp (MvPolynomial.monomial s (1 : ℝ)),
          (continuous_mvPoly_eval d _).comp continuous_subtype_val⟩ : C(X, ℝ)) := by
      ext x
      rw [hq_eq x]
      conv_lhs => rw [hq_sum]
      simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, ContinuousMap.coe_mk, map_sum, smul_eq_mul]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Algebra.smul_def, map_mul]
      simp
    rw [hf_eq]
    exact W.sum_mem fun s hs ↦ W.smul_mem (q.coeff s) (h_mono s hs)
  exact Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)

/-- If every slice `s ↦ K s t` is a polynomial of degree at most `m`, then every ridge atom
restricted to `X` lies in `polyFunSubmoduleOn d m X`. -/
theorem ridgeAtom_mem_polyFunSubmoduleOn {d m : ℕ} {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K))
    (hpoly : ∀ t : ℝ, ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ s : ℝ, K s t = p.eval s)
    (z : ParamSpace d) (X : Set (EuclideanSpace ℝ (Fin d))) :
    (⟨fun x : X ↦ ridgeAtom K z x.1,
      (ridgeAtom_continuous hK z).comp continuous_subtype_val⟩ : C(X, ℝ)) ∈
      polyFunSubmoduleOn d m X := by
  obtain ⟨p, hp_deg, hp_eq⟩ := hpoly z.2.2
  rw [mem_polyFunSubmoduleOn_iff]
  refine ⟨ridgePoly d z.1 z.2.1 p, (totalDegree_ridgePoly_le d z.1 z.2.1 p).trans hp_deg, ?_⟩
  intro x
  rw [eval_ridgePoly, ← hp_eq]
  rfl

private lemma exists_finset_eval_injective_aux {X : Type*}
    (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V]
    (n : ℕ) (hn : Module.finrank ℝ V ≤ n) :
    ∃ F : Finset X, ∀ v ∈ V, (∀ y ∈ F, v y = 0) → v = 0 := by
  classical
  induction n generalizing V with
  | zero =>
    have h0 : Module.finrank ℝ V = 0 := Nat.le_zero.mp hn
    have hbot : V = ⊥ := Submodule.finrank_eq_zero.mp h0
    refine ⟨∅, fun v hv _ ↦ ?_⟩
    rw [hbot, Submodule.mem_bot] at hv
    exact hv
  | succ n ih =>
    by_cases hall : ∀ v ∈ V, v = (0 : X → ℝ)
    · exact ⟨∅, fun v hv _ ↦ hall v hv⟩
    · push Not at hall
      obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := hall
      have hy₀ : ∃ y₀ : X, v₀ y₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hv₀_ne (funext h)
      obtain ⟨y₀, hy₀_ne⟩ := hy₀
      let ev : V →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ v.1 y₀
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      let V' : Submodule ℝ (X → ℝ) := (LinearMap.ker ev).map V.subtype
      have hV'_le : V' ≤ V := by
        rintro v ⟨w, _, rfl⟩
        exact w.2
      have hV'_fin : FiniteDimensional ℝ V' :=
        Module.Finite.of_injective (Submodule.inclusion hV'_le)
          (Submodule.inclusion_injective hV'_le)
      have hV'_lt : V' < V := by
        refine lt_of_le_of_ne hV'_le fun heq ↦ ?_
        have hv₀_in : v₀ ∈ V' := heq ▸ hv₀_mem
        rcases hv₀_in with ⟨w, hw_ker, hw_eq⟩
        have hw_val : w.1 y₀ = 0 := hw_ker
        have hwv : w.1 = v₀ := hw_eq
        exact hy₀_ne (hwv ▸ hw_val)
      have hrank_lt : Module.finrank ℝ V' < Module.finrank ℝ V :=
        Submodule.finrank_lt_finrank_of_lt hV'_lt
      obtain ⟨F', hF'⟩ := ih V' (Nat.lt_succ_iff.mp (lt_of_lt_of_le hrank_lt hn))
      refine ⟨insert y₀ F', fun v hv hzero ↦ ?_⟩
      have hy₀_v : v y₀ = 0 := hzero y₀ (Finset.mem_insert_self y₀ F')
      have hv_in : v ∈ V' := ⟨⟨v, hv⟩, hy₀_v, rfl⟩
      exact hF' v hv_in fun y hy ↦ hzero y (Finset.mem_insert_of_mem hy)

private lemma exists_finset_reconstruct_polySubmodule (d m : ℕ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    ∃ (F : Finset X) (e : F → C(X, ℝ)),
      (∀ y : F, e y ∈ polyFunSubmoduleOn d m X) ∧
      (∀ f : C(X, ℝ), f ∈ polyFunSubmoduleOn d m X ↔ f = ∑ y : F, f y.1 • e y) := by
  classical
  let V := polyFunSubmoduleOn d m X
  let coeLM : V →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun v x ↦ (v : C(X, ℝ)) x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let VFun : Submodule ℝ (X → ℝ) := LinearMap.range coeLM
  have hVFun_fin : Module.Finite ℝ VFun := Module.Finite.range coeLM
  obtain ⟨F, hF⟩ := exists_finset_eval_injective_aux VFun (Module.finrank ℝ VFun) le_rfl
  let Φ : V →ₗ[ℝ] (F → ℝ) :=
    { toFun := fun v y ↦ (v : C(X, ℝ)) y.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hΦ_inj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hv_zero : (fun x : X ↦ (v : C(X, ℝ)) x) = 0 :=
      hF (fun x ↦ (v : C(X, ℝ)) x) ⟨v, rfl⟩ fun y hy ↦ congrFun hv ⟨y, hy⟩
    exact Subtype.ext (DFunLike.ext' hv_zero)
  obtain ⟨Ψ, hΨ⟩ := LinearMap.exists_leftInverse_of_injective Φ (LinearMap.ker_eq_bot.mpr hΦ_inj)
  let e : F → C(X, ℝ) := fun y ↦ (Ψ (Pi.single y (1 : ℝ)) : C(X, ℝ))
  refine ⟨F, e, fun y ↦ (Ψ (Pi.single y (1 : ℝ))).2, fun f ↦ ?_⟩
  constructor
  · intro hf
    let v : V := ⟨f, hf⟩
    have hΦ_eq : Φ v = ∑ y : F, f y.1 • Pi.single y (1 : ℝ) := by
      ext y
      simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_eq_single y (fun z _ hzy ↦ by simp [hzy.symm])
        (fun hy ↦ absurd (Finset.mem_univ y) hy)]
      simp [v]
    have hΨ_eq : Ψ (Φ v) = v := LinearMap.congr_fun hΨ v
    have hv_eq : v = ∑ y : F, f y.1 • Ψ (Pi.single y (1 : ℝ)) := by
      rw [← hΨ_eq, hΦ_eq, map_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [map_smul]
    have hcoe := congrArg (fun u : V ↦ (u : C(X, ℝ))) hv_eq
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, e] using hcoe
  · intro hf
    rw [hf]
    exact V.sum_mem fun y _ ↦ V.smul_mem (f y.1) (Ψ (Pi.single y (1 : ℝ))).2

private lemma integral_finset_sum_fun {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    simp only [Finset.sum_insert his]
    have hi : Integrable (f i) μ := hf i (Finset.mem_insert_self i s)
    have hs : Integrable (fun a ↦ ∑ j ∈ s, f j a) μ := by
      have heq : (fun a ↦ ∑ j ∈ s, f j a) = ∑ j ∈ s, f j := by
        ext a
        simp
      rw [heq]
      refine Finset.sum_induction _ (fun g ↦ Integrable g μ) (fun _ _ h₁ h₂ ↦ h₁.add h₂)
        (integrable_zero _ _ _) fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [integral_add hi hs, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- If every slice `s ↦ K s t` is a polynomial of degree at most `m`, then for any finite Borel
measure `ρ` and `c ∈ L²(ρ)`, the restriction of `integralFun K ρ c` to `X` lies in
`polyFunSubmoduleOn d m X`. -/
theorem integralFun_mem_polyFunSubmoduleOn {d m : ℕ} {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) (hK_bdd : ∀ s t, |K s t| ≤ 1)
    (hpoly : ∀ t : ℝ, ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ s : ℝ, K s t = p.eval s)
    (ρ : Measure (ParamSpace d)) [IsFiniteMeasure ρ]
    {c : ParamSpace d → ℝ} (hc : MemLp c 2 ρ)
    (X : Set (EuclideanSpace ℝ (Fin d))) :
    ∃ f : C(X, ℝ), f ∈ polyFunSubmoduleOn d m X ∧ ∀ x : X, f x = integralFun K ρ c x.1 := by
  obtain ⟨F, e, he_mem, hrec⟩ := exists_finset_reconstruct_polySubmodule d m X
  let coeff : F → ℝ := fun y ↦ integralFun K ρ c y.1.1
  refine ⟨∑ y : F, coeff y • e y,
    (polyFunSubmoduleOn d m X).sum_mem fun y _ ↦ (polyFunSubmoduleOn d m X).smul_mem (coeff y)
      (he_mem y),
    fun x ↦ ?_⟩
  simp only [ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, coeff, integralFun_apply]
  have hc_int : Integrable c ρ := hc.integrable one_le_two
  have hint : ∀ y : F, Integrable (fun z ↦ c z * ridgeAtom K z y.1.1 * e y x) ρ := by
    intro y
    have hy_int : Integrable (fun z ↦ c z * ridgeAtom K z y.1.1) ρ :=
      hc_int.mul_bdd (continuous_ridgeAtom_param hK y.1.1).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact abs_ridgeAtom_le_one hK_bdd z y.1.1)
    exact hy_int.mul_const (e y x)
  have hfun_eq : (fun z ↦ ∑ y : F, c z * ridgeAtom K z y.1.1 * e y x) =
      fun z ↦ c z * ridgeAtom K z x.1 := by
    ext z
    let atomCM : C(X, ℝ) :=
      ⟨fun w : X ↦ ridgeAtom K z w.1,
        (ridgeAtom_continuous hK z).comp continuous_subtype_val⟩
    have hatom_eq : atomCM = ∑ y : F, atomCM y.1 • e y :=
      (hrec atomCM).mp (ridgeAtom_mem_polyFunSubmoduleOn hK hpoly z X)
    have hx_eq : ridgeAtom K z x.1 = ∑ y : F, ridgeAtom K z y.1.1 * e y x := by
      have h1 := congrArg (fun g : C(X, ℝ) ↦ g x) hatom_eq
      simpa only [atomCM, ContinuousMap.coe_mk, ContinuousMap.coe_sum,
        ContinuousMap.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h1
    rw [hx_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    ring
  calc ∑ y : F, (∫ z, c z * ridgeAtom K z y.1.1 ∂ρ) * e y x
      = ∑ y : F, ∫ z, c z * ridgeAtom K z y.1.1 * e y x ∂ρ := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        exact (integral_mul_const (e y x) (fun z ↦ c z * ridgeAtom K z y.1.1)).symm
    _ = ∫ z, ∑ y : F, c z * ridgeAtom K z y.1.1 * e y x ∂ρ :=
        (integral_finset_sum_fun Finset.univ _ fun y _ ↦ hint y).symm
    _ = ∫ z, c z * ridgeAtom K z x.1 ∂ρ := by rw [hfun_eq]

private lemma line_mvPoly_eq_univariate_poly (d m : ℕ)
    (x₀ e₀ : EuclideanSpace ℝ (Fin d)) (q : MvPolynomial (Fin d) ℝ)
    (hq : q.totalDegree ≤ m) :
    ∃ P : Polynomial ℝ, P.natDegree ≤ m ∧
      ∀ t : ℝ, MvPolynomial.eval (x₀ + t • e₀).ofLp q = P.eval t := by
  classical
  let termPoly : (Fin d →₀ ℕ) → Polynomial ℝ := fun s ↦
    Polynomial.C (q.coeff s) *
      ∏ i : Fin d, (Polynomial.C (x₀.ofLp i) + Polynomial.C (e₀.ofLp i) * Polynomial.X) ^ s i
  let P : Polynomial ℝ := ∑ s ∈ q.support, termPoly s
  refine ⟨P, ?_, fun t ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le q.support termPoly fun s hs ↦ ?_
    have hs_deg : (s.sum fun _ e ↦ e) ≤ m :=
      (Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e) hs).trans hq
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs_deg
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le Finset.univ _).trans ?_
    have hterm : ∀ i : Fin d,
        ((Polynomial.C (x₀.ofLp i) + Polynomial.C (e₀.ofLp i) * Polynomial.X) ^ s i).natDegree ≤
          s i := by
      intro i
      refine (Polynomial.natDegree_pow_le).trans ?_
      have hlin : (Polynomial.C (x₀.ofLp i) +
          Polynomial.C (e₀.ofLp i) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
        exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
      exact (Nat.mul_le_mul_left (s i) hlin).trans_eq (mul_one (s i))
    exact (Finset.sum_le_sum fun i _ ↦ hterm i).trans hs_deg
  · conv_lhs => rw [q.as_sum, map_sum]
    dsimp only [P, termPoly]
    rw [← Polynomial.coe_evalRingHom t, map_sum (Polynomial.evalRingHom t)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [← Polynomial.coe_evalRingHom t, map_prod]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    simp_rw [mul_comm t]

/-- **Polynomial-slice non-universality**: when `1 ≤ d` and `X` has nonempty interior, if every
slice `s ↦ K s t` is a polynomial of degree at most `m`, then the family of all functions
representable in `integralClass K ρ` across all finite Borel measures `ρ` is contained in a
proper closed subspace of `C(X, ℝ)` and therefore fails to be dense in `C(X, ℝ)`. -/
theorem not_dense_integralClass_of_poly_slices {d m : ℕ} (hd : 1 ≤ d) {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) (hK_bdd : ∀ s t, |K s t| ≤ 1)
    (hpoly : ∀ t : ℝ, ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ s : ℝ, K s t = p.eval s)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hint : (interior X).Nonempty) :
    closure {f : C(X, ℝ) | ∃ (ρ : Measure (ParamSpace d)) (_ : IsFiniteMeasure ρ)
      (c : ParamSpace d → ℝ), MemLp c 2 ρ ∧ ∀ x : X, f x = integralFun K ρ c x.1} ≠
      Set.univ := by
  obtain ⟨x₀, hx₀⟩ := hint
  have hX_nhds : X ∈ 𝓝 x₀ := mem_interior_iff_mem_nhds.mp hx₀
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hX_nhds
  let i₀ : Fin d := ⟨0, hd⟩
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by
    simp [e₀, PiLp.norm_single]
  have he₀_inner : ⟪e₀, e₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he₀_norm, one_pow]
  let g : C(X, ℝ) :=
    ⟨fun x : X ↦ (⟪e₀, x.1 - x₀⟫_ℝ) ^ (m + 1),
      ((continuous_const.inner (continuous_subtype_val.sub continuous_const)).pow (m + 1))⟩
  have hg_not_mem : g ∉ polyFunSubmoduleOn d m X := by
    intro hg_mem
    rw [mem_polyFunSubmoduleOn_iff] at hg_mem
    obtain ⟨q, hq_deg, hq_eq⟩ := hg_mem
    obtain ⟨P, hP_deg, hP_eq⟩ := line_mvPoly_eq_univariate_poly d m x₀ e₀ q hq_deg
    have hev : (fun t : ℝ ↦ P.eval t) =ᶠ[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ (m + 1)) := by
      rw [Filter.eventuallyEq_iff_exists_mem]
      refine ⟨Metric.ball (0 : ℝ) r, Metric.ball_mem_nhds 0 hr_pos, fun t ht ↦ ?_⟩
      have hball : x₀ + t • e₀ ∈ Metric.ball x₀ r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, he₀_norm, mul_one]
        simpa [Real.dist_eq] using ht
      have hx_mem : x₀ + t • e₀ ∈ X := hr_sub hball
      dsimp only
      rw [← hP_eq t, ← hq_eq ⟨x₀ + t • e₀, hx_mem⟩]
      have hin : ⟪e₀, t • e₀⟫_ℝ = t := by
        rw [real_inner_smul_right, he₀_inner, mul_one]
      simp [g, hin]
    have hderiv_eq : iteratedDeriv (m + 1) (fun t : ℝ ↦ P.eval t) 0 =
        iteratedDeriv (m + 1) (fun t : ℝ ↦ t ^ (m + 1)) 0 :=
      hev.iteratedDeriv_eq (m + 1)
    have hP_zero : iteratedDeriv (m + 1) (fun t : ℝ ↦ P.eval t) 0 = 0 := by
      have hsum_eq : (fun t : ℝ ↦ P.eval t) =
          fun t : ℝ ↦ ∑ k ∈ P.support, P.coeff k * t ^ k :=
        funext fun t ↦ Polynomial.eval_eq_sum
      rw [hsum_eq]
      have hcd : ∀ k ∈ P.support,
          ContDiffAt ℝ (m + 1) (fun t : ℝ ↦ P.coeff k * t ^ k) (0 : ℝ) := fun k _ ↦
        contDiffAt_const.mul (contDiffAt_id.pow k)
      rw [iteratedDeriv_fun_sum hcd]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [iteratedDeriv_const_mul_field]
      have hk_ne : m + 1 ≠ k := by
        have hk_le : k ≤ P.natDegree := Polynomial.le_natDegree_of_mem_supp k hk
        omega
      have hpow0 : iteratedDeriv (m + 1) (fun t : ℝ ↦ t ^ k) (0 : ℝ) = 0 := by
        simpa [hk_ne] using (iteratedDeriv_fun_pow_zero (𝕜 := ℝ) (n := m + 1) (m := k))
      rw [hpow0, mul_zero]
    have hpow_ne : iteratedDeriv (m + 1) (fun t : ℝ ↦ t ^ (m + 1)) (0 : ℝ) ≠ 0 := by
      have hval : iteratedDeriv (m + 1) (fun t : ℝ ↦ t ^ (m + 1)) (0 : ℝ) =
          ((m + 1).factorial : ℝ) := by
        simpa using (iteratedDeriv_fun_pow_zero (𝕜 := ℝ) (n := m + 1) (m := m + 1))
      rw [hval]
      exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    exact hpow_ne (hderiv_eq.symm.trans hP_zero)
  obtain ⟨F, e, _, hrec⟩ := exists_finset_reconstruct_polySubmodule d m X
  have hclosed : IsClosed (polyFunSubmoduleOn d m X : Set C(X, ℝ)) := by
    have heq : (polyFunSubmoduleOn d m X : Set C(X, ℝ)) =
        {f : C(X, ℝ) | f = ∑ y : F, f y.1 • e y} := by
      ext f
      exact hrec f
    rw [heq]
    have hsum_cont : Continuous (∑ y : F, fun f : C(X, ℝ) ↦ f y.1 • e y) :=
      Finset.sum_induction _ Continuous (fun _ _ hf hg ↦ hf.add hg)
        continuous_const fun y _ ↦
          (continuous_eval_const y.1).smul (continuous_const : Continuous fun _ : C(X, ℝ) ↦ e y)
    exact isClosed_eq continuous_id (hsum_cont.congr fun f ↦ Finset.sum_apply f Finset.univ _)
  have hsub : {f : C(X, ℝ) | ∃ (ρ : Measure (ParamSpace d)) (_ : IsFiniteMeasure ρ)
      (c : ParamSpace d → ℝ), MemLp c 2 ρ ∧ ∀ x : X, f x = integralFun K ρ c x.1} ⊆
      (polyFunSubmoduleOn d m X : Set C(X, ℝ)) := by
    rintro f ⟨ρ, hρ, c, hc, hfc⟩
    obtain ⟨f', hf'_mem, hf'_eq⟩ :=
      integralFun_mem_polyFunSubmoduleOn hK hK_bdd hpoly ρ hc X
    have hff' : f = f' := by
      ext x
      exact (hfc x).trans (hf'_eq x).symm
    exact hff' ▸ hf'_mem
  intro huniv
  have hg_clos : g ∈ closure (polyFunSubmoduleOn d m X : Set C(X, ℝ)) :=
    closure_mono hsub (huniv ▸ Set.mem_univ g)
  rw [hclosed.closure_eq] at hg_clos
  exact hg_not_mem hg_clos

/-- **Counterexample to Proposition 6(1) when `d = 0`**: in dimension `d = 0`,
`EuclideanSpace ℝ (Fin 0)` is a singleton, so `X = Set.univ` is compact with nonempty interior,
and the constant kernel `K s t = 1` has degree-`0` polynomial slices yet generates all of
`C(X, ℝ)` via `ρ = Measure.dirac 0`. Thus the non-universality conclusion in
`not_dense_integralClass_of_poly_slices` strictly requires `1 ≤ d`. -/
theorem prop6_poly_d_zero_counterexample (m : ℕ) :
    let X : Set (EuclideanSpace ℝ (Fin 0)) := Set.univ
    let K : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    IsCompact X ∧ (interior X).Nonempty ∧
      Continuous (Function.uncurry K) ∧ Matrix.PosSemidef K ∧ (∀ s t, |K s t| ≤ 1) ∧
      (∀ t : ℝ, ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ s : ℝ, K s t = p.eval s) ∧
      closure {f : C(X, ℝ) | ∃ (ρ : Measure (ParamSpace 0)) (_ : IsFiniteMeasure ρ)
        (c : ParamSpace 0 → ℝ), MemLp c 2 ρ ∧ ∀ x : X, f x = integralFun K ρ c x.1} =
        Set.univ := by
  intro X K
  have hX_comp : IsCompact X := isCompact_univ
  have hX_int : (interior X).Nonempty := by
    rw [interior_univ]
    exact ⟨0, Set.mem_univ 0⟩
  have hK_cont : Continuous (Function.uncurry K) := continuous_const
  have hK_psd : Matrix.PosSemidef K :=
    TauCeti.posSemidef_of_inner_eq (Φ₀ := fun _ : ℝ ↦ (1 : ℝ)) fun _ _ ↦ by simp [K]
  have hK_bdd : ∀ s t, |K s t| ≤ 1 := fun _ _ ↦ by norm_num [K]
  have hpoly : ∀ t : ℝ, ∃ p : Polynomial ℝ, p.natDegree ≤ m ∧ ∀ s : ℝ, K s t = p.eval s :=
    fun _ ↦ ⟨Polynomial.C 1, by simp, fun _ ↦ by simp [K]⟩
  refine ⟨hX_comp, hX_int, hK_cont, hK_psd, hK_bdd, hpoly, ?_⟩
  have huniv : {f : C(X, ℝ) | ∃ (ρ : Measure (ParamSpace 0)) (_ : IsFiniteMeasure ρ)
      (c : ParamSpace 0 → ℝ), MemLp c 2 ρ ∧ ∀ x : X, f x = integralFun K ρ c x.1} =
      Set.univ := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    let x₀ : X := ⟨0, Set.mem_univ 0⟩
    let ρ : Measure (ParamSpace 0) := Measure.dirac 0
    refine ⟨ρ, inferInstance, fun _ ↦ f x₀, memLp_const _, fun x ↦ ?_⟩
    have hx : x = x₀ := Subtype.ext (Subsingleton.elim x.1 0)
    subst hx
    simp only [integralFun_apply, ridgeAtom_def, K, mul_one, ρ]
    rw [integral_dirac (fun _ : ParamSpace 0 ↦ f x₀) 0]
  rw [huniv, closure_univ]

end PolynomialSlices

/-! ### 2. Non-Polynomial Slice Dictionary Density, Counterexample, and Slice-Support Repair -/

section NonPolynomialSlice

/-- The single-slice ridge dictionary
`{x ↦ K (⟪a, x⟫_ℝ + b) t₀ : a ∈ EuclideanSpace ℝ (Fin d), b ∈ ℝ}` restricted to `X`. -/
@[expose, nolint defsWithUnderscore]
def sliceAtomSet {d : ℕ} (K : ℝ → ℝ → ℝ) (X : Set (EuclideanSpace ℝ (Fin d))) (t₀ : ℝ) :
    Set C(X, ℝ) :=
  {f | ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), ∀ x : X, f x = ridgeAtom K (a, b, t₀) x.1}

/-- Membership characterization of `sliceAtomSet`. -/
theorem mem_sliceAtomSet_iff {d : ℕ} (K : ℝ → ℝ → ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (t₀ : ℝ) (f : C(X, ℝ)) :
    f ∈ sliceAtomSet K X t₀ ↔
      ∃ (a : EuclideanSpace ℝ (Fin d)) (b : ℝ), ∀ x : X, f x = ridgeAtom K (a, b, t₀) x.1 :=
  Iff.rfl

private lemma exists_ne_of_not_poly {f : ℝ → ℝ}
    (hf : ¬ ∃ p : Polynomial ℝ, ∀ s : ℝ, f s = p.eval s) :
    ∃ s₁ s₂ : ℝ, f s₁ ≠ f s₂ := by
  by_contra h
  push Not at h
  exact hf ⟨Polynomial.C (f 0), fun s ↦ by simpa using h s 0⟩

/-- **Single-slice universal approximation**: if `K` is jointly continuous, bounded by `1`, and
there exists `t₀ : ℝ` such that `s ↦ K s t₀` is not a polynomial, then the linear span of
`sliceAtomSet K X t₀` is dense in `C(X, ℝ)` for every compact `X ⊆ EuclideanSpace ℝ (Fin d)`. -/
theorem dense_span_sliceAtomSet_of_not_poly {d : ℕ} {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) (hK_bdd : ∀ s t, |K s t| ≤ 1)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X)
    {t₀ : ℝ} (hnp : ¬ ∃ p : Polynomial ℝ, ∀ s : ℝ, K s t₀ = p.eval s) :
    (Submodule.span ℝ (sliceAtomSet K X t₀)).topologicalClosure = ⊤ := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  have hdense : Dense (Submodule.span ℝ (sliceAtomSet K X t₀) : Set C(X, ℝ)) := by
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro f
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨F, hF⟩ := ContinuousMap.exists_restrict_eq hX.isClosed f
    let σ : ℝ → ℝ := fun s ↦ K s t₀
    have hσ_cont : Continuous σ := hK.comp (continuous_id.prodMk continuous_const)
    have hσ_bdd : ∃ M : ℝ, ∀ s : ℝ, |σ s| ≤ M := ⟨1, fun s ↦ hK_bdd s t₀⟩
    have hσ_nc : ∃ s₁ s₂ : ℝ, σ s₁ ≠ σ s₂ := exists_ne_of_not_poly hnp
    obtain ⟨N, P, hP⟩ := ShallowNetwork.exists_eval_iteratedFDeriv_sub_lt (k := 0)
      (contDiff_zero.mpr hσ_cont) hσ_bdd hσ_nc hX (contDiff_zero.mpr F.continuous) hε
    let g : C(X, ℝ) :=
      ∑ i : Fin N, P.weights i •
        ⟨fun x : X ↦ ridgeAtom K (P.dirs i, P.biases i, t₀) x.1,
          (ridgeAtom_continuous hK (P.dirs i, P.biases i, t₀)).comp continuous_subtype_val⟩
    have hg_mem : g ∈ Submodule.span ℝ (sliceAtomSet K X t₀) := by
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact ⟨P.dirs i, P.biases i, fun _ ↦ rfl⟩
    refine ⟨g, hg_mem, ?_⟩
    rw [dist_comm, ContinuousMap.dist_lt_iff hε]
    intro x
    have hx_eval : g x = ShallowNetwork.eval σ P x.1 := by
      rw [ShallowNetwork.eval_def]
      simp only [g, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, ContinuousMap.coe_mk, ridgeAtom_apply,
        ShallowNetwork.ridgeAtom_def, σ]
    have hx_F : F x.1 = f x := ContinuousMap.restrict_apply F X x ▸ ContinuousMap.congr_fun hF x
    rw [Real.dist_eq, hx_eval, ← hx_F]
    have h0 := hP 0 (le_refl 0) x.1 x.2
    simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h0
  exact SetLike.ext' (by rw [Submodule.topologicalClosure_coe, hdense.closure_eq]; rfl)

/-- **Counterexample to unguarded positive-slice-mass universality**: for `d = 1`,
`X = closedBall 0 1` (compact with nonempty interior), `K s t = Real.cos (s - t)` (continuous,
positive semidefinite, `|K| ≤ 1`, and `s ↦ K s 0` non-polynomial), and
`ρ = Measure.dirac (0 : ParamSpace 1)` (which assigns mass `1 > 0` to the slice `{t = 0}`), the
uniform closure of `integralClass K ρ` on `X` is a proper subset of `C(X, ℝ)`. -/
theorem prop6_literal_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let K : ℝ → ℝ → ℝ := fun s t ↦ Real.cos (s - t)
    let t₀ : ℝ := 0
    let ρ : Measure (ParamSpace 1) := Measure.dirac 0
    IsCompact X ∧ (interior X).Nonempty ∧
      Continuous (Function.uncurry K) ∧ Matrix.PosSemidef K ∧ (∀ s t, |K s t| ≤ 1) ∧
      (¬ ∃ p : Polynomial ℝ, ∀ s, K s t₀ = p.eval s) ∧
      IsFiniteMeasure ρ ∧ 0 < ρ {z : ParamSpace 1 | z.2.2 = t₀} ∧
      closure {f : C(X, ℝ) | ∃ c : ParamSpace 1 → ℝ, MemLp c 2 ρ ∧
        ∀ x : X, f x = integralFun K ρ c x.1} ≠ Set.univ := by
  intro X K t₀ ρ
  have hX_comp : IsCompact X := isCompact_closedBall 0 1
  have hX_int : (interior X).Nonempty :=
    ⟨0, mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds 0 zero_lt_one)⟩
  have hK_cont : Continuous (Function.uncurry K) :=
    Real.continuous_cos.comp (continuous_fst.sub continuous_snd)
  have hK_psd : Matrix.PosSemidef K := by
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ !₂[Real.cos s, Real.sin s]
    exact TauCeti.posSemidef_of_inner_eq (Φ₀ := φ) fun s t ↦ by
      simp only [K, φ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, star_trivial, Real.cos_sub]
      ring
  have hK_bdd : ∀ s t, |K s t| ≤ 1 := fun s t ↦ Real.abs_cos_le_one (s - t)
  have hnp : ¬ ∃ p : Polynomial ℝ, ∀ s, K s t₀ = p.eval s := by
    rintro ⟨p, hp⟩
    let s : ℕ → ℝ := fun k ↦ Real.pi / 2 + (k : ℝ) * Real.pi
    have hs_root : ∀ k : ℕ, p.IsRoot (s k) := by
      intro k
      rw [Polynomial.IsRoot.def, ← hp (s k)]
      simp only [K, t₀, sub_zero, s, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
    have hs_inj : Function.Injective s := by
      intro j k hjk
      have h1 : (j : ℝ) * Real.pi = (k : ℝ) * Real.pi := add_left_cancel hjk
      exact Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero h1)
    by_cases hp0 : p = 0
    · have h0 := hp 0
      simp [K, t₀, hp0] at h0
    · let rootsFin : Finset ℝ := (Finset.range (p.natDegree + 1)).image s
      have hcard : rootsFin.card = p.natDegree + 1 := by
        rw [Finset.card_image_of_injective _ hs_inj, Finset.card_range]
      have hsub : rootsFin ⊆ p.roots.toFinset := by
        intro r hr
        rw [Finset.mem_image] at hr
        obtain ⟨k, _, rfl⟩ := hr
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0]
        exact hs_root k
      have hle : p.natDegree + 1 ≤ p.natDegree := by
        calc p.natDegree + 1 = rootsFin.card := hcard.symm
          _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
          _ ≤ p.natDegree := Polynomial.card_roots' p
      omega
  have hρ_fin : IsFiniteMeasure ρ := inferInstance
  have hρ_pos : 0 < ρ {z : ParamSpace 1 | z.2.2 = t₀} := by
    have hmem : (0 : ParamSpace 1) ∈ {z : ParamSpace 1 | z.2.2 = t₀} := rfl
    have hmeas : MeasurableSet {z : ParamSpace 1 | z.2.2 = t₀} :=
      (measurableSet_singleton t₀).preimage measurable_snd.snd
    rw [Measure.dirac_apply' _ hmeas, Set.indicator_of_mem hmem]
    exact zero_lt_one
  refine ⟨hX_comp, hX_int, hK_cont, hK_psd, hK_bdd, hnp, hρ_fin, hρ_pos, ?_⟩
  let xPos : X := ⟨EuclideanSpace.single (0 : Fin 1) 1, by
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single, norm_one]⟩
  let xNeg : X := ⟨EuclideanSpace.single (0 : Fin 1) (-1), by
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs,
      abs_neg, abs_one]⟩
  let target : C(X, ℝ) :=
    ⟨fun x : X ↦ x.1.ofLp 0, (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).comp
      continuous_subtype_val⟩
  have h_const : {f : C(X, ℝ) | ∃ c : ParamSpace 1 → ℝ, MemLp c 2 ρ ∧
      ∀ x : X, f x = integralFun K ρ c x.1} ⊆ {f : C(X, ℝ) | f xPos = f xNeg} := by
    rintro f ⟨c, _, hfc⟩
    rw [Set.mem_ofPred_eq, hfc xPos, hfc xNeg]
    simp only [integralFun_apply, ρ]
    rw [integral_dirac (fun z : ParamSpace 1 ↦ c z * ridgeAtom K z xPos.1) 0,
      integral_dirac (fun z : ParamSpace 1 ↦ c z * ridgeAtom K z xNeg.1) 0]
    simp [ridgeAtom_def, K]
  have hclosed : IsClosed {f : C(X, ℝ) | f xPos = f xNeg} :=
    isClosed_eq (continuous_eval_const xPos) (continuous_eval_const xNeg)
  intro huniv
  have htarg_clos : target ∈ closure {f : C(X, ℝ) | f xPos = f xNeg} :=
    closure_mono h_const (huniv ▸ Set.mem_univ target)
  rw [hclosed.closure_eq] at htarg_clos
  have htarg_eq : target xPos = target xNeg := htarg_clos
  have h1 : target xPos = 1 := by simp [target, xPos]
  have h2 : target xNeg = -1 := by simp [target, xNeg]
  linarith

private lemma continuous_integralFun_of_memLp {d : ℕ} {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) (hK_bdd : ∀ s t, |K s t| ≤ 1)
    (ρ : Measure (ParamSpace d)) [IsFiniteMeasure ρ]
    {c : ParamSpace d → ℝ} (hc : MemLp c 2 ρ) :
    Continuous (integralFun K ρ c) := by
  have hc_int : Integrable c ρ := hc.integrable one_le_two
  refine continuous_of_dominated (bound := fun z ↦ |c z|) ?_ ?_ hc_int.abs ?_
  · intro x
    exact hc_int.aestronglyMeasurable.mul (continuous_ridgeAtom_param hK x).aestronglyMeasurable
  · intro x
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg (c z)) (abs_ridgeAtom_le_one hK_bdd z x)
  · filter_upwards with z
    exact continuous_const.mul
      ((continuous_ridgeAtom_prod hK).comp (continuous_const.prodMk continuous_id))

/-- **Repaired slice-supported universality**: if `K` is jointly continuous, bounded by `1`,
`X ⊆ EuclideanSpace ℝ (Fin d)` is compact, `s ↦ K s t₀` is not a polynomial, and `ρ` is a finite
Borel measure on `ParamSpace d` whose support contains `ℝ^d × ℝ × {t₀}` (every open set meeting
`ℝ^d × ℝ × {t₀}` has positive `ρ`-measure), then `integralClass K ρ` (and equivalently the RKHS
of `K_ρ` on `X`) is uniformly dense in `C(X, ℝ)`. -/
theorem dense_integralFun_of_slice_subset_support {d : ℕ} {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) (hK_bdd : ∀ s t, |K s t| ≤ 1)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X)
    {t₀ : ℝ} (hnp : ¬ ∃ p : Polynomial ℝ, ∀ s : ℝ, K s t₀ = p.eval s)
    (ρ : Measure (ParamSpace d)) [IsFiniteMeasure ρ]
    (hsupp : ∀ U : Set (ParamSpace d), IsOpen U →
      (∃ a b, (a, b, t₀) ∈ U) → 0 < ρ U) :
    closure {f : C(X, ℝ) | ∃ c : ParamSpace d → ℝ, MemLp c 2 ρ ∧
      ∀ x : X, f x = integralFun K ρ c x.1} = Set.univ := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let HSet : Set C(X, ℝ) := {f : C(X, ℝ) | ∃ c : ParamSpace d → ℝ, MemLp c 2 ρ ∧
    ∀ x : X, f x = integralFun K ρ c x.1}
  have hH_add : ∀ f₁ ∈ HSet, ∀ f₂ ∈ HSet, f₁ + f₂ ∈ HSet := by
    rintro f₁ ⟨c₁, hc₁, hf₁⟩ f₂ ⟨c₂, hc₂, hf₂⟩
    refine ⟨c₁ + c₂, hc₁.add hc₂, fun x ↦ ?_⟩
    simp only [ContinuousMap.coe_add, Pi.add_apply, hf₁ x, hf₂ x, integralFun_apply]
    have hi₁ : Integrable (fun z ↦ c₁ z * ridgeAtom K z x.1) ρ :=
      (hc₁.integrable one_le_two).mul_bdd
        ((continuous_ridgeAtom_param hK x.1).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact abs_ridgeAtom_le_one hK_bdd z x.1)
    have hi₂ : Integrable (fun z ↦ c₂ z * ridgeAtom K z x.1) ρ :=
      (hc₂.integrable one_le_two).mul_bdd
        ((continuous_ridgeAtom_param hK x.1).aestronglyMeasurable)
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact abs_ridgeAtom_le_one hK_bdd z x.1)
    rw [← integral_add hi₁ hi₂]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [add_mul]
  have hH_smul : ∀ (r : ℝ) (f : C(X, ℝ)), f ∈ HSet → r • f ∈ HSet := by
    rintro r f ⟨c, hc, hf⟩
    refine ⟨r • c, hc.const_smul r, fun x ↦ ?_⟩
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, hf x, integralFun_apply]
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    simp [mul_assoc]
  have hH_zero : (0 : C(X, ℝ)) ∈ HSet :=
    ⟨0, MemLp.zero, fun x ↦ by simp [integralFun_apply]⟩
  have hspan_eq : (Submodule.span ℝ HSet : Set C(X, ℝ)) = HSet := by
    apply le_antisymm _ Submodule.subset_span
    intro f hf
    induction hf using Submodule.span_induction with
    | mem u hu => exact hu
    | zero => exact hH_zero
    | add u₁ u₂ _ _ hu₁ hu₂ => exact hH_add u₁ hu₁ u₂ hu₂
    | smul r u _ hu => exact hH_smul r u hu
  have hslice_clos : sliceAtomSet K X t₀ ⊆ closure HSet := by
    rintro f ⟨a, b, hf⟩
    rw [Metric.mem_closure_iff]
    intro η hη
    let z₀ : ParamSpace d := (a, b, t₀)
    let Φ : ParamSpace d × X → ℝ := fun p ↦ ridgeAtom K p.1 p.2.1
    have hΦ_cont : Continuous Φ :=
      (continuous_ridgeAtom_prod hK).comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    let B : Set (ParamSpace d) := Metric.closedBall z₀ 1
    have hK2 : IsCompact (B ×ˢ (Set.univ : Set X)) :=
      (isCompact_closedBall z₀ 1).prod isCompact_univ
    have hΦ_uc : UniformContinuousOn Φ (B ×ˢ (Set.univ : Set X)) :=
      hK2.uniformContinuousOn_of_continuous hΦ_cont.continuousOn
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hΦ_uc (η / 2) (half_pos hη)
    let r : ℝ := min 1 δ
    have hr_pos : 0 < r := lt_min zero_lt_one hδ_pos
    let U : Set (ParamSpace d) := Metric.ball z₀ r
    have hU_open : IsOpen U := Metric.isOpen_ball
    have hU_pos : 0 < ρ U := hsupp U hU_open ⟨a, b, Metric.mem_ball_self hr_pos⟩
    have hU_ne_top : ρ U ≠ ⊤ := measure_ne_top ρ U
    have hU_real_pos : 0 < (ρ U).toReal := ENNReal.toReal_pos hU_pos.ne' hU_ne_top
    let w : ℝ := (ρ U).toReal⁻¹
    let c : ParamSpace d → ℝ := U.indicator (fun _ ↦ w)
    have hc_meas : Measurable c := Measurable.indicator measurable_const hU_open.measurableSet
    have hc_bdd : ∀ z, ‖c z‖ ≤ |w| := by
      intro z
      rw [Real.norm_eq_abs]
      by_cases hz : z ∈ U
      · simp [c, hz]
      · simp [c, hz, abs_nonneg]
    have hc_memLp : MemLp c 2 ρ :=
      MemLp.of_bound hc_meas.aestronglyMeasurable |w| (ae_of_all _ hc_bdd)
    let fc : C(X, ℝ) :=
      ⟨fun x : X ↦ integralFun K ρ c x.1,
        (continuous_integralFun_of_memLp hK hK_bdd ρ hc_memLp).comp continuous_subtype_val⟩
    have hfc_mem : fc ∈ HSet := ⟨c, hc_memLp, fun _ ↦ rfl⟩
    refine ⟨fc, hfc_mem, ?_⟩
    rw [dist_comm, ContinuousMap.dist_lt_iff hη]
    intro x
    have hfc_x : fc x = integralFun K ρ c x.1 := rfl
    rw [Real.dist_eq, hfc_x, hf x, integralFun_apply]
    have h_int_const : ∫ z, c z * ridgeAtom K z₀ x.1 ∂ρ = ridgeAtom K z₀ x.1 := by
      have h1 : (fun z ↦ c z * ridgeAtom K z₀ x.1) =
          U.indicator (fun _ ↦ w * ridgeAtom K z₀ x.1) := by
        ext z
        by_cases hz : z ∈ U <;> simp [c, hz]
      rw [h1, integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul,
        Measure.real_def]
      dsimp only [w]
      calc (ρ U).toReal * ((ρ U).toReal⁻¹ * ridgeAtom K z₀ x.1)
          = ((ρ U).toReal * (ρ U).toReal⁻¹) * ridgeAtom K z₀ x.1 := by ring
        _ = ridgeAtom K z₀ x.1 := by rw [mul_inv_cancel₀ hU_real_pos.ne', one_mul]
    rw [← h_int_const]
    have hint₁ : Integrable (fun z ↦ c z * ridgeAtom K z x.1) ρ :=
      (hc_memLp.integrable one_le_two).mul_bdd
        (continuous_ridgeAtom_param hK x.1).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by rw [Real.norm_eq_abs]; exact abs_ridgeAtom_le_one hK_bdd z x.1)
    have hint₂ : Integrable (fun z ↦ c z * ridgeAtom K z₀ x.1) ρ :=
      (hc_memLp.integrable one_le_two).mul_const (ridgeAtom K z₀ x.1)
    rw [← integral_sub hint₁ hint₂]
    have habs_le : |∫ z, (c z * ridgeAtom K z x.1 - c z * ridgeAtom K z₀ x.1) ∂ρ| ≤
        ∫ z, |c z * ridgeAtom K z x.1 - c z * ridgeAtom K z₀ x.1| ∂ρ :=
      abs_integral_le_integral_abs
    have h_pt_le : ∫ z, |c z * ridgeAtom K z x.1 - c z * ridgeAtom K z₀ x.1| ∂ρ ≤
        ∫ z, U.indicator (fun _ ↦ w * (η / 2)) z ∂ρ := by
      refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
        ((integrable_const (w * (η / 2))).indicator hU_open.measurableSet) (ae_of_all _ fun z ↦ ?_)
      by_cases hz : z ∈ U
      · simp only [c, w, Set.indicator_of_mem hz, ← mul_sub, abs_mul,
          abs_of_pos (inv_pos.mpr hU_real_pos)]
        refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hU_real_pos).le
        have hz_ball : dist z z₀ < r := Metric.mem_ball.mp hz
        have hzB : z ∈ B := Metric.mem_closedBall.mpr (hz_ball.le.trans (min_le_left 1 δ))
        have hz₀B : z₀ ∈ B := Metric.mem_closedBall_self zero_le_one
        have hdist : dist (z, x) (z₀, x) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
          exact hz_ball.trans_le (min_le_right 1 δ)
        exact (hδ (z, x) ⟨hzB, Set.mem_univ x⟩ (z₀, x) ⟨hz₀B, Set.mem_univ x⟩ hdist).le
      · simp [c, hz]
    have h_ind_val : ∫ z, U.indicator (fun _ ↦ w * (η / 2)) z ∂ρ = η / 2 := by
      rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul,
        Measure.real_def]
      dsimp only [w]
      calc (ρ U).toReal * ((ρ U).toReal⁻¹ * (η / 2))
          = ((ρ U).toReal * (ρ U).toReal⁻¹) * (η / 2) := by ring
        _ = η / 2 := by rw [mul_inv_cancel₀ hU_real_pos.ne', one_mul]
    exact (habs_le.trans (h_pt_le.trans_eq h_ind_val)).trans_lt (half_lt_self hη)
  have hdense_slice : Dense (Submodule.span ℝ (sliceAtomSet K X t₀) : Set C(X, ℝ)) := by
    have htop := dense_span_sliceAtomSet_of_not_poly hK hK_bdd hX hnp
    have hclos : closure (Submodule.span ℝ (sliceAtomSet K X t₀) : Set C(X, ℝ)) = Set.univ := by
      rw [← (Submodule.span ℝ (sliceAtomSet K X t₀)).topologicalClosure_coe, htop]
      rfl
    exact dense_iff_closure_eq.mpr hclos
  have hsub_clos : (Submodule.span ℝ (sliceAtomSet K X t₀) : Set C(X, ℝ)) ⊆ closure HSet := by
    have h1 : (Submodule.span ℝ (sliceAtomSet K X t₀) : Set C(X, ℝ)) ⊆
        (Submodule.span ℝ (closure HSet) : Set C(X, ℝ)) := Submodule.span_mono hslice_clos
    let T : Submodule ℝ C(X, ℝ) := (Submodule.span ℝ HSet).topologicalClosure
    have hT_eq : (T : Set C(X, ℝ)) = closure HSet := by
      rw [Submodule.topologicalClosure_coe, hspan_eq]
    have h2 : (Submodule.span ℝ (closure HSet) : Set C(X, ℝ)) ⊆ closure HSet := by
      rw [← hT_eq, Submodule.span_eq]
    exact Set.Subset.trans h1 h2
  exact Set.eq_univ_of_univ_subset
    (hdense_slice.closure_eq ▸ closure_minimal hsub_clos isClosed_closure)

/-- **RKHS slice-supported universality**: under the hypotheses of
`dense_integralFun_of_slice_subset_support`, the Kolmogorov reproducing kernel Hilbert space of
`inducedKernel K ρ` on `X` is uniformly dense in `C(X, ℝ)`. -/
theorem dense_rkhs_of_slice_subset_support {d : ℕ} {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) (hK_bdd : ∀ s t, |K s t| ≤ 1)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X)
    {t₀ : ℝ} (hnp : ¬ ∃ p : Polynomial ℝ, ∀ s : ℝ, K s t₀ = p.eval s)
    (ρ : Measure (ParamSpace d)) [IsFiniteMeasure ρ]
    (hsupp : ∀ U : Set (ParamSpace d), IsOpen U →
      (∃ a b, (a, b, t₀) ∈ U) → 0 < ρ U) :
    closure {f : C(X, ℝ) | ∃ g : Matrix.PosSemidef.KolmogorovSpace
      (inducedKernel_posSemidef hK hK_bdd ρ X), ∀ x : X, f x = g x} = Set.univ := by
  have heq : {f : C(X, ℝ) | ∃ g : Matrix.PosSemidef.KolmogorovSpace
      (inducedKernel_posSemidef hK hK_bdd ρ X), ∀ x : X, f x = g x} =
      {f : C(X, ℝ) | ∃ c : ParamSpace d → ℝ, MemLp c 2 ρ ∧
        ∀ x : X, f x = integralFun K ρ c x.1} := by
    ext f
    simp only [Set.mem_ofPred_eq]
    refine Iff.trans ?_ (mem_integralClass_on_iff_exists_rkhs hK hK_bdd ρ X f)
    exact ⟨fun ⟨g, hg⟩ ↦ ⟨g, funext fun x ↦ (hg x).symm⟩,
      fun ⟨g, hg⟩ ↦ ⟨g, fun x ↦ (congrFun hg x).symm⟩⟩
  rw [heq]
  exact dense_integralFun_of_slice_subset_support hK hK_bdd hX hnp ρ hsupp

/-- **Existence of a slice-supported universal probability measure**: for any continuous bounded
kernel `K` with a non-polynomial slice `s ↦ K s t₀` and any compact `X ⊆ EuclideanSpace ℝ (Fin d)`,
there exists a Borel probability measure `ρ` supported on `{z : ParamSpace d | z.2.2 = t₀}`
whose induced integral class (and RKHS) is uniformly dense in `C(X, ℝ)`. -/
theorem exists_probMeasure_slice_universal {d : ℕ} {K : ℝ → ℝ → ℝ}
    (hK : Continuous (Function.uncurry K)) (hK_bdd : ∀ s t, |K s t| ≤ 1)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X)
    {t₀ : ℝ} (hnp : ¬ ∃ p : Polynomial ℝ, ∀ s : ℝ, K s t₀ = p.eval s) :
    ∃ (ρ : Measure (ParamSpace d)) (_ : IsProbabilityMeasure ρ),
      ρ {z : ParamSpace d | z.2.2 = t₀}ᶜ = 0 ∧
      closure {f : C(X, ℝ) | ∃ c : ParamSpace d → ℝ, MemLp c 2 ρ ∧
        ∀ x : X, f x = integralFun K ρ c x.1} = Set.univ := by
  obtain ⟨q, hq_dense⟩ := TopologicalSpace.exists_dense_seq (EuclideanSpace ℝ (Fin d) × ℝ)
  let w : ℕ → ℝ≥0∞ := fun n ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1)
  let ρ : Measure (ParamSpace d) :=
    Measure.sum fun n : ℕ ↦ w n • Measure.dirac ((q n).1, (q n).2, t₀)
  have hw_sum : (∑' n : ℕ, w n) = 1 := by
    have hgeom : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n) = 2 := by
      rw [ENNReal.tsum_geometric]
      norm_num
    have hshift : (∑' n : ℕ, w n) = (1 / 2 : ℝ≥0∞) * ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ n := by
      simp_rw [w, pow_succ', ENNReal.tsum_mul_left]
    rw [hshift, hgeom, one_div]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  have hρ_prob : IsProbabilityMeasure ρ := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
      Pi.one_apply, smul_eq_mul, mul_one]
    exact hw_sum
  have hρ_slice : ρ {z : ParamSpace d | z.2.2 = t₀}ᶜ = 0 := by
    have hmeas : MeasurableSet ({z : ParamSpace d | z.2.2 = t₀}ᶜ) :=
      ((measurableSet_singleton t₀).preimage measurable_snd.snd).compl
    rw [Measure.sum_apply _ hmeas, tsum_eq_zero_iff]
    intro n
    have hnot : ((q n).1, (q n).2, t₀) ∉ ({z : ParamSpace d | z.2.2 = t₀}ᶜ) := by simp
    simp [smul_apply, Measure.dirac_apply' _ hmeas, hnot]
  refine ⟨ρ, hρ_prob, hρ_slice, dense_integralFun_of_slice_subset_support hK hK_bdd hX hnp ρ ?_⟩
  rintro U hU_open ⟨a, b, hab⟩
  let V : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {p | (p.1, p.2, t₀) ∈ U}
  have hV_open : IsOpen V :=
    hU_open.preimage (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hV_ne : V.Nonempty := ⟨(a, b), hab⟩
  obtain ⟨n, hn⟩ := hq_dense.exists_mem_open hV_open hV_ne
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have h_le : w n ≤ ρ U := by
    have hterm : (w n • Measure.dirac ((q n).1, (q n).2, t₀)) U ≤ ρ U :=
      Measure.le_sum (fun m ↦ w m • Measure.dirac ((q m).1, (q m).2, t₀)) n U
    have hmem : ((q n).1, (q n).2, t₀) ∈ U := hn
    have hdir : (w n • Measure.dirac ((q n).1, (q n).2, t₀)) U = w n := by
      rw [smul_apply, Measure.dirac_apply' _ hU_meas, Set.indicator_of_mem hmem, Pi.one_apply,
        smul_eq_mul, mul_one]
    exact hdir ▸ hterm
  have hw_pos : 0 < w n := ENNReal.pow_pos (by norm_num) (n + 1)
  exact lt_of_lt_of_le hw_pos h_le

end NonPolynomialSlice

end

end

end Papers.arxiv_2508_17410
