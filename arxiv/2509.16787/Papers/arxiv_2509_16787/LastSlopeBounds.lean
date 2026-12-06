module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Han, Moises Gomez Solis, "On the
   Ballistic Transport for limit-periodic Jacobi Matrices", arXiv:2509.16787 (v1),
   https://arxiv.org/abs/2509.16787. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16787.DiscriminantBounds
public import Papers.arxiv_2509_16787.FloquetIntertwining
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Analyticity, Monotonicity, Periodic Spectrum, and Last's Slope Lower Bound

Section 2.2, Section 2.3, and Appendix B of Rui Han and Moises Gomez Solis, *On the Ballistic
Transport for limit-periodic Jacobi Matrices* (`arXiv:2509.16787v1`), proved under standard Lean
axioms:
- Continuity of the ascending Floquet eigenvalues $\lambda_{q,k}(\theta)$ for all $\theta$.
- Real analyticity and exact implicit derivative formula
  $\dot{\lambda}_{q,k}(\theta) = -4\pi \sin(2\pi\theta) / \Delta_q'(\lambda_{q,k}(\theta))$
  away from $\sin(2\pi\theta) = 0$.
- Parity-dependent strict monotonicity of $\lambda_{q,k}$ on $[0, 1/2]$ and $[1/2, 1]$, minimum
  location at $0$ or $1/2$, and non-overlapping spectral bands $\lambda_{q,j}(\theta_1) \le
  \lambda_{q,k}(\theta_2)$ for $j < k$.
- Whole-line periodic spectrum identity
  $\sigma(\mathfrak{J}_{a,b}) = \bigcup_{\theta \in [0,1)} \bigcup_{k=0}^{q-1}
  \{\lambda_{q,k}(\theta)\}$.
- Explicit constant $c_1(R) = \log(6\max(R, 1)^2) + 6$ and Last's eigenvalue slope lower bound
  $|\dot{\lambda}_{q,k}(\theta)| \ge e^{-c_1(R) q} |\sin(2\pi\theta)|$.

## Main declarations

- `continuous_floquetEigenvalue`: continuity of $\theta \mapsto \lambda_{q,k}(\theta)$.
- `analyticAt_floquetEigenvalue`, `hasDerivAt_floquetEigenvalue`, `deriv_floquetEigenvalue`:
  real analyticity and derivative formula for Floquet eigenvalues away from
  $\sin(2\pi\theta) = 0$.
- `floquetEigenvalue_strictMono_or_strictAnti_Ioo_zero_half`,
  `floquetEigenvalue_strictMono_or_strictAnti_Icc_zero_half`,
  `floquetEigenvalue_strictMono_or_strictAnti_Ioo_half_one`,
  `floquetEigenvalue_strictMono_or_strictAnti_Icc_half_one`,
  `floquetEigenvalue_min_zero_or_half`, `floquetEigenvalue_le_of_lt`:
  strict monotonicity and non-overlapping band ordering.
- `spectrum_jacobiOperator_eq_iUnion_floquetEigenvalue`: characterization of
  $\sigma(\mathfrak{J}_{a,b})$ for $q$-periodic Jacobi matrices.
- `c1Last`, `c1Last_def`, `c1Last_pos`, `continuous_c1Last`, `monotone_c1Last`,
  `abs_deriv_floquetEigenvalue_ge_sharp`, `abs_deriv_floquetEigenvalue_ge_last`:
  explicit constant $c_1(R)$ and Last's slope lower bound.

## Source correspondence

Corresponds to `Ballistic_paper.tex` (`arXiv:2509.16787v1`):
- Section 2.2 (Theorem 2.2, lines 405–416, and Floquet spectrum):
  `continuous_floquetEigenvalue`, `analyticAt_floquetEigenvalue`, `hasDerivAt_floquetEigenvalue`,
  `deriv_floquetEigenvalue`, `floquetEigenvalue_strictMono_or_strictAnti_Ioo_zero_half`,
  `floquetEigenvalue_strictMono_or_strictAnti_Icc_zero_half`,
  `floquetEigenvalue_strictMono_or_strictAnti_Ioo_half_one`,
  `floquetEigenvalue_strictMono_or_strictAnti_Icc_half_one`,
  `floquetEigenvalue_min_zero_or_half`, `floquetEigenvalue_le_of_lt`,
  `spectrum_jacobiOperator_eq_iUnion_floquetEigenvalue`.
- Section 2.3:
  `c1Last`, `abs_deriv_floquetEigenvalue_ge_sharp`, `abs_deriv_floquetEigenvalue_ge_last`.
- Appendix B (band-edge spectrum observation):
  `spectrum_jacobiOperator_eq_iUnion_floquetEigenvalue`.

## Formalization notes

None in this module; see `Papers/arxiv_2509_16787/README.md` (`## Formalization Notes`) for
paper-wide notes.
-/

public section

noncomputable section

open Filter Topology Complex Polynomial MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator Real

namespace Papers.arxiv_2509_16787

/-! ### Continuity of Floquet Eigenvalues -/

private lemma continuous_floquetMatrix_apply (q : ℕ) (a b : LInftyReal) (i j : Fin q) :
    Continuous (fun θ : ℝ ↦ floquetMatrix q a b θ i j) := by
  have heq : (fun θ : ℝ ↦ floquetMatrix q a b θ i j) = fun θ : ℝ ↦
      (if i = j then (b (i.1 : ℤ) : ℂ) else 0) +
      (if (i.1 + 1) % q = j.1 then
        if i.1 + 1 = q then (a (i.1 : ℤ) : ℂ) * floquetPhase θ else (a (i.1 : ℤ) : ℂ) else 0) +
      (if (j.1 + 1) % q = i.1 then
        if j.1 + 1 = q then (a (j.1 : ℤ) : ℂ) * floquetPhase (-θ) else (a (j.1 : ℤ) : ℂ)
      else 0) := by
    ext θ; simp only [floquetMatrix_apply]; split_ifs <;> simp
  rw [heq]
  have hph : Continuous floquetPhase := by
    have h : floquetPhase = fun θ : ℝ ↦ Complex.exp (2 * Real.pi * (θ : ℂ) * Complex.I) :=
      funext floquetPhase_def
    rw [h]
    exact Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const)
  refine (continuous_const.add ?_).add ?_
  · split_ifs
    · exact continuous_const.mul hph
    · exact continuous_const
    · exact continuous_const
  · split_ifs
    · exact continuous_const.mul (hph.comp continuous_neg)
    · exact continuous_const
    · exact continuous_const

/-- Each ascending Floquet eigenvalue $\theta \mapsto \lambda_{q,k}(\theta)$ is continuous on
$\mathbb{R}$. -/
theorem continuous_floquetEigenvalue (q : ℕ) (a b : LInftyReal) (k : Fin q) :
    Continuous (fun θ : ℝ ↦ floquetEigenvalue q a b θ k) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ : ℝ := ε / ((q : ℝ) + 1)
  have hδ : 0 < δ := by positivity
  have hentry : ∀ p : Fin q × Fin q,
      ∀ᶠ θ in 𝓝 θ₀, ‖floquetMatrix q a b θ p.1 p.2 - floquetMatrix q a b θ₀ p.1 p.2‖ < δ := by
    intro p
    have hcont : ContinuousAt (fun θ : ℝ ↦ floquetMatrix q a b θ p.1 p.2) θ₀ :=
      (continuous_floquetMatrix_apply q a b p.1 p.2).continuousAt
    simpa only [dist_eq_norm] using hcont.eventually (Metric.ball_mem_nhds _ hδ)
  have hev : ∀ᶠ θ in 𝓝 θ₀,
      dist (floquetEigenvalue q a b θ k) (floquetEigenvalue q a b θ₀ k) < ε := by
    filter_upwards [eventually_all.mpr hentry] with θ hθ
    have hbound :
        |floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ₀ k| ≤ (q : ℝ) * δ := by
      simpa only [floquetEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def,
        Fintype.card_fin] using
        (isHermitian_floquetMatrix q a b θ).abs_eigenvalues₀_sub_le_of_entry_le
          (isHermitian_floquetMatrix q a b θ₀) (fun i j ↦ (hθ (i, j)).le)
          ((Fin.cast (Fintype.card_fin q).symm k).rev)
    rw [Real.dist_eq]
    have hlt : (q : ℝ) * δ < ε := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact hbound.trans_lt hlt
  exact Metric.eventually_nhds_iff.mp hev

/-! ### Discriminant Derivative Sign and Real Analyticity -/

private lemma floquetDiscriminantPoly_derivative_mul_prod_abs {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ}
    (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) (k : Fin q) :
    (∏ j ∈ Finset.range q, a j) *
        (floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k) =
      (-1 : ℝ) ^ (q - 1 - k.1) *
        ∏ m ∈ Finset.univ.erase k,
          |floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m| := by
  rw [deriv_floquetDiscriminantPoly_mul_prod hq ha θ k]
  have hmono : StrictMono (floquetEigenvalue q a b θ) :=
    floquetEigenvalue_strictMono hq ha hθ
  have hterm (m : Fin q) (hm : m ∈ Finset.univ.erase k) :
      floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m =
        (if k < m then (-1 : ℝ) else 1) *
          |floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m| := by
    have hne : m ≠ k := (Finset.mem_erase.mp hm).1
    rcases lt_or_gt_of_ne hne with hmk | hkm
    · have hnot : ¬ k < m := not_lt.mpr hmk.le
      have hpos : 0 ≤ floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m :=
        sub_nonneg.mpr (hmono hmk).le
      simp [hnot, abs_of_nonneg hpos]
    · have hneg : floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m < 0 :=
        sub_neg.mpr (hmono hkm)
      simp [hkm, abs_of_neg hneg]
  calc ∏ m ∈ Finset.univ.erase k,
          (floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m)
      = ∏ m ∈ Finset.univ.erase k,
          ((if k < m then (-1 : ℝ) else 1) *
            |floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m|) :=
        Finset.prod_congr rfl hterm
    _ = (∏ m ∈ Finset.univ.erase k, (if k < m then (-1 : ℝ) else 1)) *
          ∏ m ∈ Finset.univ.erase k,
            |floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m| :=
        Finset.prod_mul_distrib
    _ = (-1 : ℝ) ^ (q - 1 - k.1) *
          ∏ m ∈ Finset.univ.erase k,
            |floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m| := by
        congr 1
        rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
        congr 1
        have hfilt : (Finset.univ.erase k).filter (fun m : Fin q ↦ k < m) =
            Finset.univ.filter (fun m : Fin q ↦ k.1 < m.1) := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and, and_true,
            Fin.lt_def]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨Fin.ne_of_gt h, h⟩⟩
        rw [hfilt]
        let f : Fin q ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
        have himg : (Finset.univ.filter (fun m : Fin q ↦ k.1 < m.1)).map f =
            Finset.Ico (k.1 + 1) q := by
          ext n
          simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
            Function.Embedding.coeFn_mk, f, Finset.mem_Ico]
          constructor
          · rintro ⟨m, hm, rfl⟩
            exact ⟨Nat.succ_le_of_lt hm, m.2⟩
          · rintro ⟨h1, h2⟩
            exact ⟨⟨n, h2⟩, Nat.lt_of_succ_le h1, rfl⟩
        rw [← Finset.card_map f, himg, Nat.card_Ico]
        omega

private lemma floquetDiscriminantPoly_derivative_eval_pos_of_even {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ}
    (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) {k : Fin q} (hk : Even (q - 1 - k.1)) :
    0 < (floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k) := by
  have hmul := floquetDiscriminantPoly_derivative_mul_prod_abs (b := b) hq ha hθ k
  rw [hk.neg_one_pow, one_mul] at hmul
  have hmono : StrictMono (floquetEigenvalue q a b θ) :=
    floquetEigenvalue_strictMono hq ha hθ
  have hprod_a : 0 < ∏ j ∈ Finset.range q, a j := Finset.prod_pos fun j _ ↦ ha j
  have hprod_abs : 0 < ∏ m ∈ Finset.univ.erase k,
      |floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m| := by
    refine Finset.prod_pos fun m hm ↦ abs_pos.mpr (sub_ne_zero.mpr ?_)
    have hne : m ≠ k := (Finset.mem_erase.mp hm).1
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hmono h).ne'
    · exact (hmono h).ne
  rw [← hmul] at hprod_abs
  exact pos_of_mul_pos_right hprod_abs hprod_a.le

private lemma floquetDiscriminantPoly_derivative_eval_neg_of_odd {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ}
    (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) {k : Fin q} (hk : Odd (q - 1 - k.1)) :
    (floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k) < 0 := by
  have hmul := floquetDiscriminantPoly_derivative_mul_prod_abs (b := b) hq ha hθ k
  rw [hk.neg_one_pow] at hmul
  have hmono : StrictMono (floquetEigenvalue q a b θ) :=
    floquetEigenvalue_strictMono hq ha hθ
  have hprod_a : 0 < ∏ j ∈ Finset.range q, a j := Finset.prod_pos fun j _ ↦ ha j
  have hprod_abs : 0 < ∏ m ∈ Finset.univ.erase k,
      |floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m| := by
    refine Finset.prod_pos fun m hm ↦ abs_pos.mpr (sub_ne_zero.mpr ?_)
    have hne : m ≠ k := (Finset.mem_erase.mp hm).1
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hmono h).ne'
    · exact (hmono h).ne
  have hneg : (∏ j ∈ Finset.range q, a j) *
      (floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k) < 0 := by
    rw [hmul]; linarith
  exact neg_of_mul_neg_right hneg hprod_a.le

private lemma floquetDiscriminantPoly_derivative_eval_ne_zero {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ}
    (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) (k : Fin q) :
    (floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k) ≠ 0 := by
  rcases Nat.even_or_odd (q - 1 - k.1) with he | ho
  · exact (floquetDiscriminantPoly_derivative_eval_pos_of_even hq ha hθ he).ne'
  · exact (floquetDiscriminantPoly_derivative_eval_neg_of_odd hq ha hθ ho).ne

/-- Each Floquet eigenvalue $\lambda_{q,k}(\theta)$ is real-analytic at every $\theta \in
\mathbb{R}$ with $\sin(2\pi\theta) \neq 0$. -/
theorem analyticAt_floquetEigenvalue {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) (k : Fin q) :
    AnalyticAt ℝ (fun x : ℝ ↦ floquetEigenvalue q a b x k) θ := by
  let P : Polynomial ℝ := floquetDiscriminantPoly q a b
  let μ₀ : ℝ := floquetEigenvalue q a b θ k
  have hPa : AnalyticAt ℝ (fun y : ℝ ↦ P.eval y) μ₀ :=
    (AnalyticOnNhd.eval_polynomial P) μ₀ (Set.mem_univ _)
  have hPderiv : deriv (fun y : ℝ ↦ P.eval y) μ₀ ≠ 0 := by
    rw [(P.hasDerivAt μ₀).deriv]
    exact floquetDiscriminantPoly_derivative_eval_ne_zero hq ha hθ k
  let r : ℝ → ℝ := hPa.hasStrictDerivAt.localInverse (fun y : ℝ ↦ P.eval y)
    (deriv (fun y : ℝ ↦ P.eval y) μ₀) μ₀ hPderiv
  have hr_an : AnalyticAt ℝ r (P.eval μ₀) := hPa.analyticAt_localInverse hPderiv
  have hev_left : ∀ᶠ y in 𝓝 μ₀, r (P.eval y) = y :=
    hPa.hasStrictDerivAt.eventually_left_inverse hPderiv
  have htend : Tendsto (fun x : ℝ ↦ floquetEigenvalue q a b x k) (𝓝 θ) (𝓝 μ₀) :=
    (continuous_floquetEigenvalue q a b k).continuousAt.tendsto
  have hev_eq : (fun x : ℝ ↦ r (2 * Real.cos (2 * Real.pi * x))) =ᶠ[𝓝 θ]
      (fun x : ℝ ↦ floquetEigenvalue q a b x k) := by
    filter_upwards [htend.eventually hev_left] with x hx
    rwa [← floquetDiscriminantPoly_eval_floquetEigenvalue hq ha x k]
  have hcos_an : AnalyticAt ℝ (fun x : ℝ ↦ 2 * Real.cos (2 * Real.pi * x)) θ :=
    analyticAt_const.mul (Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id))
  have hPμ₀ : P.eval μ₀ = 2 * Real.cos (2 * Real.pi * θ) :=
    floquetDiscriminantPoly_eval_floquetEigenvalue hq ha θ k
  rw [hPμ₀] at hr_an
  have hcomp : AnalyticAt ℝ (fun x : ℝ ↦ r (2 * Real.cos (2 * Real.pi * x))) θ :=
    AnalyticAt.comp hr_an hcos_an
  exact hcomp.congr hev_eq

/-- Exact derivative `HasDerivAt` for $\lambda_{q,k}(\theta)$ away from $\sin(2\pi\theta) = 0$. -/
theorem hasDerivAt_floquetEigenvalue {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) (k : Fin q) :
    HasDerivAt (fun x : ℝ ↦ floquetEigenvalue q a b x k)
      (-4 * Real.pi * Real.sin (2 * Real.pi * θ) /
        (floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k)) θ := by
  let P : Polynomial ℝ := floquetDiscriminantPoly q a b
  let μ₀ : ℝ := floquetEigenvalue q a b θ k
  have hdiff : DifferentiableAt ℝ (fun x : ℝ ↦ floquetEigenvalue q a b x k) θ :=
    (analyticAt_floquetEigenvalue hq ha hθ k).differentiableAt
  have hcomp : HasDerivAt ((fun y : ℝ ↦ P.eval y) ∘ (fun x : ℝ ↦ floquetEigenvalue q a b x k))
      (P.derivative.eval μ₀ * deriv (fun x : ℝ ↦ floquetEigenvalue q a b x k) θ) θ :=
    HasDerivAt.comp θ (P.hasDerivAt μ₀) hdiff.hasDerivAt
  have hcos : HasDerivAt (fun x : ℝ ↦ 2 * Real.cos (2 * Real.pi * x))
      (-4 * Real.pi * Real.sin (2 * Real.pi * θ)) θ := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * x) (2 * Real.pi) θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi)
    have h1 := ((Real.hasDerivAt_cos (2 * Real.pi * θ)).comp θ hlin).const_mul 2
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
    ring
  have heq : (fun x : ℝ ↦ P.eval (floquetEigenvalue q a b x k)) =
      (fun x : ℝ ↦ 2 * Real.cos (2 * Real.pi * x)) := by
    ext x
    exact floquetDiscriminantPoly_eval_floquetEigenvalue hq ha x k
  rw [Function.comp_def, heq] at hcomp
  have huniq : P.derivative.eval μ₀ * deriv (fun x : ℝ ↦ floquetEigenvalue q a b x k) θ =
      -4 * Real.pi * Real.sin (2 * Real.pi * θ) := hcomp.unique hcos
  have hne : P.derivative.eval μ₀ ≠ 0 :=
    floquetDiscriminantPoly_derivative_eval_ne_zero hq ha hθ k
  have hd_eq : deriv (fun x : ℝ ↦ floquetEigenvalue q a b x k) θ =
      -4 * Real.pi * Real.sin (2 * Real.pi * θ) / P.derivative.eval μ₀ :=
    eq_div_of_mul_eq hne (by rw [mul_comm]; exact huniq)
  exact hdiff.hasDerivAt.congr_deriv hd_eq

/-- Derivative formula $\dot{\lambda}_{q,k}(\theta) = -4\pi \sin(2\pi\theta) /
\Delta_q'(\lambda_{q,k}(\theta))$ whenever $\sin(2\pi\theta) \neq 0$. -/
theorem deriv_floquetEigenvalue {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {θ : ℝ} (hθ : Real.sin (2 * Real.pi * θ) ≠ 0) (k : Fin q) :
    deriv (fun x : ℝ ↦ floquetEigenvalue q a b x k) θ =
      -4 * Real.pi * Real.sin (2 * Real.pi * θ) /
        (floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k) :=
  (hasDerivAt_floquetEigenvalue hq ha hθ k).deriv

/-! ### Strict Monotonicity and Non-Overlapping Spectral Bands -/

private lemma sin_two_pi_mul_pos_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < Real.sin (2 * Real.pi * θ) :=
  Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos, hθ.1])
    (by nlinarith [Real.pi_pos, hθ.2])

private lemma sin_two_pi_mul_neg_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (1 / 2 : ℝ) 1) :
    Real.sin (2 * Real.pi * θ) < 0 := by
  have h1 : 0 < 2 * Real.pi * θ - Real.pi := by nlinarith [Real.pi_pos, hθ.1]
  have h2 : 2 * Real.pi * θ - Real.pi < Real.pi := by nlinarith [Real.pi_pos, hθ.2]
  have hsin : 0 < Real.sin (2 * Real.pi * θ - Real.pi) := Real.sin_pos_of_pos_of_lt_pi h1 h2
  have heq : Real.sin (2 * Real.pi * θ) = -Real.sin (2 * Real.pi * θ - Real.pi) := by
    have := Real.sin_add_pi (2 * Real.pi * θ - Real.pi)
    rw [show 2 * Real.pi * θ - Real.pi + Real.pi = 2 * Real.pi * θ by ring] at this
    linarith
  linarith

/-- When $q - 1 - k$ is even, $\lambda_{q,k}$ is strictly decreasing on $[0, 1/2]$. -/
theorem floquetEigenvalue_strictAntiOn_Icc_zero_half_of_even {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) {k : Fin q} (hk : Even (q - 1 - k.1)) :
    StrictAntiOn (fun θ ↦ floquetEigenvalue q a b θ k) (Set.Icc 0 (1 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2))
    (continuous_floquetEigenvalue q a b k).continuousOn fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have hsin : 0 < Real.sin (2 * Real.pi * θ) := sin_two_pi_mul_pos_of_mem_Ioo hθ
  rw [deriv_floquetEigenvalue hq ha hsin.ne' k]
  exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos, hsin])
    (floquetDiscriminantPoly_derivative_eval_pos_of_even hq ha hsin.ne' hk)

/-- When $q - 1 - k$ is odd, $\lambda_{q,k}$ is strictly increasing on $[0, 1/2]$. -/
theorem floquetEigenvalue_strictMonoOn_Icc_zero_half_of_odd {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) {k : Fin q} (hk : Odd (q - 1 - k.1)) :
    StrictMonoOn (fun θ ↦ floquetEigenvalue q a b θ k) (Set.Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    (continuous_floquetEigenvalue q a b k).continuousOn fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have hsin : 0 < Real.sin (2 * Real.pi * θ) := sin_two_pi_mul_pos_of_mem_Ioo hθ
  rw [deriv_floquetEigenvalue hq ha hsin.ne' k]
  exact div_pos_of_neg_of_neg (by nlinarith [Real.pi_pos, hsin])
    (floquetDiscriminantPoly_derivative_eval_neg_of_odd hq ha hsin.ne' hk)

/-- When $q - 1 - k$ is even, $\lambda_{q,k}$ is strictly increasing on $[1/2, 1]$. -/
theorem floquetEigenvalue_strictMonoOn_Icc_half_one_of_even {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) {k : Fin q} (hk : Even (q - 1 - k.1)) :
    StrictMonoOn (fun θ ↦ floquetEigenvalue q a b θ k) (Set.Icc (1 / 2) 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (1 / 2) 1)
    (continuous_floquetEigenvalue q a b k).continuousOn fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have hsin : Real.sin (2 * Real.pi * θ) < 0 := sin_two_pi_mul_neg_of_mem_Ioo hθ
  rw [deriv_floquetEigenvalue hq ha hsin.ne k]
  exact div_pos (by nlinarith [Real.pi_pos, hsin])
    (floquetDiscriminantPoly_derivative_eval_pos_of_even hq ha hsin.ne hk)

/-- When $q - 1 - k$ is odd, $\lambda_{q,k}$ is strictly decreasing on $[1/2, 1]$. -/
theorem floquetEigenvalue_strictAntiOn_Icc_half_one_of_odd {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) {k : Fin q} (hk : Odd (q - 1 - k.1)) :
    StrictAntiOn (fun θ ↦ floquetEigenvalue q a b θ k) (Set.Icc (1 / 2) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) 1)
    (continuous_floquetEigenvalue q a b k).continuousOn fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have hsin : Real.sin (2 * Real.pi * θ) < 0 := sin_two_pi_mul_neg_of_mem_Ioo hθ
  rw [deriv_floquetEigenvalue hq ha hsin.ne k]
  exact div_neg_of_pos_of_neg (by nlinarith [Real.pi_pos, hsin])
    (floquetDiscriminantPoly_derivative_eval_neg_of_odd hq ha hsin.ne hk)

/-- Strict monotonicity on $[0, 1/2]$. -/
theorem floquetEigenvalue_strictMono_or_strictAnti_Icc_zero_half {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) (k : Fin q) :
    StrictMonoOn (fun θ ↦ floquetEigenvalue q a b θ k) (Set.Icc 0 (1 / 2)) ∨
      StrictAntiOn (fun θ ↦ floquetEigenvalue q a b θ k) (Set.Icc 0 (1 / 2)) := by
  rcases Nat.even_or_odd (q - 1 - k.1) with he | ho
  · exact Or.inr (floquetEigenvalue_strictAntiOn_Icc_zero_half_of_even hq ha he)
  · exact Or.inl (floquetEigenvalue_strictMonoOn_Icc_zero_half_of_odd hq ha ho)

/-- Strict monotonicity on $(0, 1/2)$. -/
theorem floquetEigenvalue_strictMono_or_strictAnti_Ioo_zero_half {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) (k : Fin q) :
    StrictMonoOn (fun θ ↦ floquetEigenvalue q a b θ k) (Set.Ioo 0 (1 / 2)) ∨
      StrictAntiOn (fun θ ↦ floquetEigenvalue q a b θ k) (Set.Ioo 0 (1 / 2)) := by
  rcases floquetEigenvalue_strictMono_or_strictAnti_Icc_zero_half hq ha k with hm | ha'
  · exact Or.inl (hm.mono Set.Ioo_subset_Icc_self)
  · exact Or.inr (ha'.mono Set.Ioo_subset_Icc_self)

/-- Strict monotonicity on $[1/2, 1]$. -/
theorem floquetEigenvalue_strictMono_or_strictAnti_Icc_half_one {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) (k : Fin q) :
    StrictMonoOn (fun θ ↦ floquetEigenvalue q a b θ k) (Set.Icc (1 / 2) 1) ∨
      StrictAntiOn (fun θ ↦ floquetEigenvalue q a b θ k) (Set.Icc (1 / 2) 1) := by
  rcases Nat.even_or_odd (q - 1 - k.1) with he | ho
  · exact Or.inl (floquetEigenvalue_strictMonoOn_Icc_half_one_of_even hq ha he)
  · exact Or.inr (floquetEigenvalue_strictAntiOn_Icc_half_one_of_odd hq ha ho)

/-- Strict monotonicity on $(1/2, 1)$. -/
theorem floquetEigenvalue_strictMono_or_strictAnti_Ioo_half_one {q : ℕ} (hq : 0 < q)
    {a b : LInftyReal} (ha : ∀ n : ℤ, 0 < a n) (k : Fin q) :
    StrictMonoOn (fun θ ↦ floquetEigenvalue q a b θ k) (Set.Ioo (1 / 2) 1) ∨
      StrictAntiOn (fun θ ↦ floquetEigenvalue q a b θ k) (Set.Ioo (1 / 2) 1) := by
  rcases floquetEigenvalue_strictMono_or_strictAnti_Icc_half_one hq ha k with hm | ha'
  · exact Or.inl (hm.mono Set.Ioo_subset_Icc_self)
  · exact Or.inr (ha'.mono Set.Ioo_subset_Icc_self)

/-- Integer-translation invariance $\lambda_{q,k}(\theta + m) = \lambda_{q,k}(\theta)$. -/
lemma floquetEigenvalue_add_int (q : ℕ) (a b : LInftyReal) (θ : ℝ) (m : ℤ) (k : Fin q) :
    floquetEigenvalue q a b (θ + m) k = floquetEigenvalue q a b θ k := by
  induction m using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, floquetEigenvalue_periodic, ih]
  | pred n ih =>
    have h1 : θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = θ + ((-(n : ℤ) : ℤ) : ℝ) := by
      push_cast; ring
    have h2 := floquetEigenvalue_periodic q a b (θ + ((-(n : ℤ) - 1 : ℤ) : ℝ)) k
    rw [h1, ih] at h2
    exact h2.symm

private lemma exists_mem_Icc_zero_half_floquetEigenvalue_eq (q : ℕ) (a b : LInftyReal)
    (θ : ℝ) (k : Fin q) :
    ∃ s ∈ Set.Icc (0 : ℝ) (1 / 2), floquetEigenvalue q a b θ k = floquetEigenvalue q a b s k := by
  let t : ℝ := Int.fract θ
  have ht0 : 0 ≤ t := Int.fract_nonneg θ
  have ht1 : t < 1 := Int.fract_lt_one θ
  have hper : floquetEigenvalue q a b θ k = floquetEigenvalue q a b t k := by
    have hθ : θ = t + (⌊θ⌋ : ℤ) := (Int.fract_add_floor θ).symm
    conv_lhs => rw [hθ, floquetEigenvalue_add_int]
  by_cases hhalf : t ≤ 1 / 2
  · exact ⟨t, ⟨ht0, hhalf⟩, hper⟩
  · refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [hper, floquetEigenvalue_one_sub]

/-- Every Floquet eigenvalue band attains its global minimum at either $\theta = 0$ or
$\theta = 1/2$. -/
theorem floquetEigenvalue_min_zero_or_half {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) (k : Fin q) :
    (∀ θ : ℝ, floquetEigenvalue q a b 0 k ≤ floquetEigenvalue q a b θ k) ∨
      (∀ θ : ℝ, floquetEigenvalue q a b (1 / 2) k ≤ floquetEigenvalue q a b θ k) := by
  rcases Nat.even_or_odd (q - 1 - k.1) with he | ho
  · refine Or.inr fun θ ↦ ?_
    obtain ⟨s, hs, heq⟩ := exists_mem_Icc_zero_half_floquetEigenvalue_eq q a b θ k
    rw [heq]
    exact (floquetEigenvalue_strictAntiOn_Icc_zero_half_of_even hq ha he).antitoneOn
      hs ⟨by norm_num, le_rfl⟩ hs.2
  · refine Or.inl fun θ ↦ ?_
    obtain ⟨s, hs, heq⟩ := exists_mem_Icc_zero_half_floquetEigenvalue_eq q a b θ k
    rw [heq]
    exact (floquetEigenvalue_strictMonoOn_Icc_zero_half_of_odd hq ha ho).monotoneOn
      ⟨le_rfl, by norm_num⟩ hs hs.1

private lemma floquetEigenvalue_le_of_succ_val {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {j k : Fin q} (hjk : j.1 + 1 = k.1) (θ₁ θ₂ : ℝ) :
    floquetEigenvalue q a b θ₁ j ≤ floquetEigenvalue q a b θ₂ k := by
  obtain ⟨s₁, hs₁, heq₁⟩ := exists_mem_Icc_zero_half_floquetEigenvalue_eq q a b θ₁ j
  obtain ⟨s₂, hs₂, heq₂⟩ := exists_mem_Icc_zero_half_floquetEigenvalue_eq q a b θ₂ k
  rw [heq₁, heq₂]
  have hle : j ≤ k := Fin.le_def.mpr (by omega)
  have hsub : q - 1 - j.1 = (q - 1 - k.1) + 1 := by omega
  rcases Nat.even_or_odd (q - 1 - k.1) with he | ho
  · have hjo : Odd (q - 1 - j.1) := by rw [hsub]; exact he.add_one
    have h1 : floquetEigenvalue q a b s₁ j ≤ floquetEigenvalue q a b (1 / 2) j :=
      (floquetEigenvalue_strictMonoOn_Icc_zero_half_of_odd hq ha hjo).monotoneOn
        hs₁ ⟨by norm_num, le_rfl⟩ hs₁.2
    have h2 : floquetEigenvalue q a b (1 / 2) j ≤ floquetEigenvalue q a b (1 / 2) k :=
      floquetEigenvalue_mono q a b (1 / 2) hle
    have h3 : floquetEigenvalue q a b (1 / 2) k ≤ floquetEigenvalue q a b s₂ k :=
      (floquetEigenvalue_strictAntiOn_Icc_zero_half_of_even hq ha he).antitoneOn
        hs₂ ⟨by norm_num, le_rfl⟩ hs₂.2
    exact h1.trans (h2.trans h3)
  · have hje : Even (q - 1 - j.1) := by rw [hsub]; exact ho.add_one
    have h1 : floquetEigenvalue q a b s₁ j ≤ floquetEigenvalue q a b 0 j :=
      (floquetEigenvalue_strictAntiOn_Icc_zero_half_of_even hq ha hje).antitoneOn
        ⟨le_rfl, by norm_num⟩ hs₁ hs₁.1
    have h2 : floquetEigenvalue q a b 0 j ≤ floquetEigenvalue q a b 0 k :=
      floquetEigenvalue_mono q a b 0 hle
    have h3 : floquetEigenvalue q a b 0 k ≤ floquetEigenvalue q a b s₂ k :=
      (floquetEigenvalue_strictMonoOn_Icc_zero_half_of_odd hq ha ho).monotoneOn
        ⟨le_rfl, by norm_num⟩ hs₂ hs₂.1
    exact h1.trans (h2.trans h3)

/-- Non-overlapping spectral bands: for $j < k$ and any $\theta_1, \theta_2 \in \mathbb{R}$,
$\lambda_{q,j}(\theta_1) \le \lambda_{q,k}(\theta_2)$. -/
theorem floquetEigenvalue_le_of_lt {q : ℕ} (hq : 0 < q) {a b : LInftyReal}
    (ha : ∀ n : ℤ, 0 < a n) {j k : Fin q} (hjk : j < k) (θ₁ θ₂ : ℝ) :
    floquetEigenvalue q a b θ₁ j ≤ floquetEigenvalue q a b θ₂ k := by
  have haux : ∀ (d : ℕ) (j k : Fin q), 0 < d → j.1 + d = k.1 → ∀ θ₁ θ₂ : ℝ,
      floquetEigenvalue q a b θ₁ j ≤ floquetEigenvalue q a b θ₂ k := by
    intro d
    induction d with
    | zero => intro _ _ hd; exact absurd hd (lt_irrefl 0)
    | succ d ih =>
      intro j k _ hd θ₁ θ₂
      rcases d with _ | d
      · exact floquetEigenvalue_le_of_succ_val (b := b) hq ha hd θ₁ θ₂
      · let m : Fin q := ⟨j.1 + (d + 1), by omega⟩
        have h1 := ih j m (Nat.succ_pos d) rfl θ₁ 0
        have h2 := floquetEigenvalue_le_of_succ_val (b := b) hq ha
          (show m.1 + 1 = k.1 by omega) 0 θ₂
        exact h1.trans h2
  exact haux (k.1 - j.1) j k (Nat.sub_pos_of_lt hjk) (by omega) θ₁ θ₂

/-! ### Whole-Line Periodic Spectrum Identity -/

private def floquetMatrixLift (q : ℕ) (a b : LInftyReal) (t : AddCircle (1 : ℝ)) :
    Matrix (Fin q) (Fin q) ℂ :=
  Matrix.of fun i j ↦
    (if i = j then (b (i.1 : ℤ) : ℂ) else 0) +
    (if (i.1 + 1) % q = j.1 then
      (a (i.1 : ℤ) : ℂ) * (if i.1 + 1 = q then (@fourier 1 1) t else 1) else 0) +
    (if (j.1 + 1) % q = i.1 then
      (a (j.1 : ℤ) : ℂ) * (if j.1 + 1 = q then (@fourier 1 (-1)) t else 1) else 0)

private lemma fourier_one_coe_eq (θ : ℝ) :
    (@fourier 1 1) (θ : AddCircle (1 : ℝ)) = floquetPhase θ := by
  rw [fourier_coe_apply]
  simp only [Int.cast_one, mul_one, Complex.ofReal_one, div_one, floquetPhase_def]
  congr 1; ring

private lemma fourier_neg_one_coe_eq (θ : ℝ) :
    (@fourier 1 (-1)) (θ : AddCircle (1 : ℝ)) = floquetPhase (-θ) := by
  rw [fourier_coe_apply]
  simp only [Int.cast_neg, Int.cast_one, Complex.ofReal_neg, Complex.ofReal_one, div_one,
    floquetPhase_def]
  congr 1; ring

private lemma floquetMatrixLift_coe (q : ℕ) (a b : LInftyReal) (θ : ℝ) :
    floquetMatrixLift q a b (θ : AddCircle (1 : ℝ)) = floquetMatrix q a b θ := by
  ext i j
  simp only [floquetMatrixLift, Matrix.of_apply, floquetMatrix_apply,
    fourier_one_coe_eq, fourier_neg_one_coe_eq]

private lemma continuous_floquetMatrixLift_apply (q : ℕ) (a b : LInftyReal) (i j : Fin q) :
    Continuous (fun t : AddCircle (1 : ℝ) ↦ floquetMatrixLift q a b t i j) := by
  have heq : (fun t : AddCircle (1 : ℝ) ↦ floquetMatrixLift q a b t i j) =
      fun t : AddCircle (1 : ℝ) ↦
        (if i = j then (b (i.1 : ℤ) : ℂ) else 0) +
        (if (i.1 + 1) % q = j.1 then
          if i.1 + 1 = q then (a (i.1 : ℤ) : ℂ) * (@fourier 1 1) t else (a (i.1 : ℤ) : ℂ)
        else 0) +
        (if (j.1 + 1) % q = i.1 then
          if j.1 + 1 = q then (a (j.1 : ℤ) : ℂ) * (@fourier 1 (-1)) t else (a (j.1 : ℤ) : ℂ)
        else 0) := by
    ext t; simp only [floquetMatrixLift, Matrix.of_apply]; split_ifs <;> simp
  rw [heq]
  refine (continuous_const.add ?_).add ?_
  · split_ifs
    · exact continuous_const.mul (@fourier 1 1).continuous
    · exact continuous_const
    · exact continuous_const
  · split_ifs
    · exact continuous_const.mul (@fourier 1 (-1)).continuous
    · exact continuous_const
    · exact continuous_const

private lemma floquetConjugate_congr {q : ℕ} (hq : 0 < q)
    (M₁ M₂ : ℝ → Matrix (Fin q) (Fin q) ℂ)
    (hm1 : ∀ i j, Measurable fun θ ↦ M₁ θ i j) (hm2 : ∀ i j, Measurable fun θ ↦ M₂ θ i j)
    (hp1 : ∀ θ, M₁ (θ + 1) = M₁ θ) (hp2 : ∀ θ, M₂ (θ + 1) = M₂ θ)
    {C₁ C₂ : ℝ} (hC1 : 0 ≤ C₁) (hC2 : 0 ≤ C₂)
    (hb1 : ∀ θ, ‖M₁ θ‖ ≤ C₁) (hb2 : ∀ θ, ‖M₂ θ‖ ≤ C₂)
    (heq : ∀ θ, M₁ θ = M₂ θ) :
    floquetConjugate hq M₁ hm1 hp1 hC1 hb1 = floquetConjugate hq M₂ hm2 hp2 hC2 hb2 := by
  ext ϕ : 1
  simp only [floquetConjugate_apply]
  congr 1
  refine PiLp.ext fun i ↦ ?_
  ext1
  filter_upwards [fiberwiseOp_apply_ae M₁ hm1 hp1 hC1 hb1 (floquetTransform hq ϕ) i,
    fiberwiseOp_apply_ae M₂ hm2 hp2 hC2 hb2 (floquetTransform hq ϕ) i] with t h1 h2
  rw [h1, h2]
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Function.Periodic.lift_coe, heq θ]

private lemma floquetConjugate_one {q : ℕ} (hq : 0 < q) :
    floquetConjugate hq (fun _ : ℝ ↦ (1 : Matrix (Fin q) (Fin q) ℂ))
      (fun _ _ ↦ measurable_const) (fun _ ↦ rfl) zero_le_one
      (fun _ ↦ Matrix.l2_opNorm_one_le) = (1 : L2Z →L[ℂ] L2Z) := by
  ext ϕ : 1
  simp only [floquetConjugate_apply, one_apply_eq_self]
  change (floquetTransform hq).symm
    (fiberwiseOp (fun _ : ℝ ↦ (1 : Matrix (Fin q) (Fin q) ℂ)) _ _ _ _ (floquetTransform hq ϕ)) =
    ϕ
  rw [LinearIsometryEquiv.symm_apply_eq]
  refine PiLp.ext fun i ↦ ?_
  ext1
  filter_upwards [fiberwiseOp_apply_ae (fun _ : ℝ ↦ (1 : Matrix (Fin q) (Fin q) ℂ))
    (fun _ _ ↦ measurable_const) (fun _ ↦ rfl) zero_le_one
    (fun _ ↦ Matrix.l2_opNorm_one_le) (floquetTransform hq ϕ) i] with t ht
  rw [ht]
  obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
  simp only [Function.Periodic.lift_coe, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma det_sub_floquetMatrix_eq_prod_eigenvalues {q : ℕ} (a b : LInftyReal) (θ : ℝ)
    (z : ℂ) :
    (z • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrix q a b θ).det =
      ∏ k : Fin q, (z - (floquetEigenvalue q a b θ k : ℂ)) := by
  have hH := isHermitian_floquetMatrix q a b θ
  let e : Fin q ≃ Fin q :=
    (Fin.castOrderIso (Fintype.card_fin q).symm).toEquiv.trans
      (Fin.revPerm.trans (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin q)))))
  have heig_e (k : Fin q) : hH.eigenvalues (e k) = floquetEigenvalue q a b θ k := by
    simp only [e, Equiv.trans_apply, OrderIso.coe_toEquiv, Fin.castOrderIso_apply,
      floquetEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]
    exact hH.eigenvalues_apply_equivOfCardEq ((Fin.cast (Fintype.card_fin q).symm k).rev)
  have h1 := Matrix.eval_charpoly (floquetMatrix q a b θ) z
  have hsc : Matrix.scalar (Fin q) z = z • (1 : Matrix (Fin q) (Fin q) ℂ) := by
    ext i j; simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [← hsc, ← h1, hH.charpoly_eq, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [← e.prod_comp]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  simp [heig_e k]

private lemma exists_unit_eigenvector_floquetMatrix {q : ℕ} (a b : LInftyReal) (θ : ℝ)
    (k : Fin q) :
    ∃ v : EuclideanSpace ℂ (Fin q),
      ‖v‖ = 1 ∧
        (floquetMatrix q a b θ).toEuclideanLin v = (floquetEigenvalue q a b θ k : ℂ) • v := by
  have hH := isHermitian_floquetMatrix q a b θ
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  let b_eig := hT.eigenvectorBasis finrank_euclideanSpace
  let r : Fin (Fintype.card (Fin q)) := (Fin.cast (Fintype.card_fin q).symm k).rev
  refine ⟨b_eig r, b_eig.orthonormal.norm_eq_one r, ?_⟩
  have h := hT.apply_eigenvectorBasis finrank_euclideanSpace r
  have hμ : (hT.eigenvalues finrank_euclideanSpace r : ℝ) = floquetEigenvalue q a b θ k := by
    simp [r, floquetEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def,
      Matrix.IsHermitian.eigenvalues₀]
  rwa [hμ] at h

private lemma integrable_finset_sum_torus_local {ι : Type*} (s : Finset ι)
    (f : ι → AddCircle (1 : ℝ) → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) torusHaar) :
    Integrable (fun t ↦ ∑ i ∈ s, f i t) torusHaar := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_torus_local {ι : Type*} (s : Finset ι)
    (f : ι → AddCircle (1 : ℝ) → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) torusHaar) :
    ∫ t, ∑ i ∈ s, f i t ∂torusHaar = ∑ i ∈ s, ∫ t, f i t ∂torusHaar := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_torus_local s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma floquetConjugate_smul_one_sub_floquetMatrix {q : ℕ} (hq : 0 < q)
    (a b : LInftyReal) (hp : isPeriodic q a b) (z : ℂ)
    (hm : ∀ i j, Measurable fun θ ↦
      (z • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrix q a b θ) i j)
    (hper : ∀ θ, z • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrix q a b (θ + 1) =
      z • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrix q a b θ)
    {C : ℝ} (hC : 0 ≤ C)
    (hbdd : ∀ θ, ‖z • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrix q a b θ‖ ≤ C) :
    z • (1 : L2Z →L[ℂ] L2Z) - JacobiOperator.jacobiOperator a b =
      floquetConjugate hq (fun θ ↦ z • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrix q a b θ)
        hm hper hC hbdd := by
  rw [jacobiOperator_eq_floquetConjugate hq hp]
  have h1 : z • (1 : L2Z →L[ℂ] L2Z) =
      floquetConjugate hq (fun _ : ℝ ↦ z • (1 : Matrix (Fin q) (Fin q) ℂ))
        (fun _ _ ↦ measurable_const) (fun _ ↦ rfl)
        (mul_nonneg (norm_nonneg z) zero_le_one)
        (fun _ ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (norm_nonneg _)) := by
    rw [floquetConjugate_smul hq z (fun _ : ℝ ↦ (1 : Matrix (Fin q) (Fin q) ℂ))
      (fun _ _ ↦ measurable_const) (fun _ ↦ rfl) zero_le_one
      (fun _ ↦ Matrix.l2_opNorm_one_le), floquetConjugate_one hq]
  have hC2 : 0 ≤ 2 * ‖a‖ + ‖b‖ := by positivity
  have h2 : (-1 : ℂ) • floquetConjugate hq (floquetMatrix q a b)
        (measurable_floquetMatrix q a b) (periodic_floquetMatrix q a b)
        hC2 (norm_floquetMatrix_le q a b) =
      floquetConjugate hq (fun θ ↦ (-1 : ℂ) • floquetMatrix q a b θ)
        (fun i j ↦ (measurable_floquetMatrix q a b i j).const_mul (-1 : ℂ))
        (fun θ ↦ by simp [periodic_floquetMatrix])
        (mul_nonneg (norm_nonneg (-1 : ℂ)) hC2)
        (fun θ ↦ by
          rw [norm_smul]
          exact mul_le_mul_of_nonneg_left (norm_floquetMatrix_le q a b θ) (norm_nonneg _)) :=
    (floquetConjugate_smul hq (-1 : ℂ) (floquetMatrix q a b)
      (measurable_floquetMatrix q a b) (periodic_floquetMatrix q a b)
      hC2 (norm_floquetMatrix_le q a b)).symm
  rw [sub_eq_add_neg, ← neg_one_smul ℂ (floquetConjugate _ _ _ _ _ _), h1, h2,
    ← floquetConjugate_add]
  exact floquetConjugate_congr hq _ _ _ _ _ _ _ _ _ _ fun θ ↦ by simp [sub_eq_add_neg]

private lemma floquetEigenvalue_mem_spectrum {q : ℕ} {a b : LInftyReal}
    (hp : isPeriodic q a b) (θ₀ : ℝ) (k : Fin q) :
    (floquetEigenvalue q a b θ₀ k : ℂ) ∈ spectrum ℂ (JacobiOperator.jacobiOperator a b) := by
  set μ : ℝ := floquetEigenvalue q a b θ₀ k
  have hq : 0 < q := hp.1
  intro hunit
  have hJ_unit : IsUnit ((μ : ℂ) • (1 : L2Z →L[ℂ] L2Z) - JacobiOperator.jacobiOperator a b) :=
    hunit
  let R : L2Z →L[ℂ] L2Z := ↑hJ_unit.unit⁻¹
  have hinv_comp : R ∘L ((μ : ℂ) • (1 : L2Z →L[ℂ] L2Z) - JacobiOperator.jacobiOperator a b) =
      (1 : L2Z →L[ℂ] L2Z) := by
    change R * ((μ : ℂ) • 1 - JacobiOperator.jacobiOperator a b) = 1
    exact hJ_unit.unit.inv_mul
  have hlow (ϕ : L2Z) :
      ‖ϕ‖ ≤
        (‖R‖ + 1) * ‖((μ : ℂ) • (1 : L2Z →L[ℂ] L2Z) - JacobiOperator.jacobiOperator a b) ϕ‖ := by
    have h1 : ϕ = R (((μ : ℂ) • (1 : L2Z →L[ℂ] L2Z) - JacobiOperator.jacobiOperator a b) ϕ) := by
      have := congrArg (· ϕ) hinv_comp
      simpa [ContinuousLinearMap.comp_apply] using this.symm
    calc ‖ϕ‖ = ‖R (((μ : ℂ) • (1 : L2Z →L[ℂ] L2Z) - JacobiOperator.jacobiOperator a b) ϕ)‖ :=
          congrArg norm h1
      _ ≤ ‖R‖ * ‖((μ : ℂ) • (1 : L2Z →L[ℂ] L2Z) - JacobiOperator.jacobiOperator a b) ϕ‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖R‖ + 1) *
            ‖((μ : ℂ) • (1 : L2Z →L[ℂ] L2Z) - JacobiOperator.jacobiOperator a b) ϕ‖ := by
          gcongr; linarith
  let C_op : ℝ := ‖μ‖ + (2 * ‖a‖ + ‖b‖)
  have hC_op : 0 ≤ C_op := by positivity
  let M_sub : ℝ → Matrix (Fin q) (Fin q) ℂ := fun θ ↦
    (μ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrix q a b θ
  have hm_sub : ∀ i j, Measurable fun θ ↦ M_sub θ i j := fun i j ↦
    measurable_const.sub (measurable_floquetMatrix q a b i j)
  have hp_sub : ∀ θ, M_sub (θ + 1) = M_sub θ := fun θ ↦ by
    simp [M_sub, periodic_floquetMatrix]
  have hbdd_sub : ∀ θ, ‖M_sub θ‖ ≤ C_op := fun θ ↦ by
    calc ‖M_sub θ‖
        ≤ ‖(μ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ)‖ + ‖floquetMatrix q a b θ‖ :=
          norm_sub_le _ _
      _ ≤ ‖(μ : ℂ)‖ * ‖(1 : Matrix (Fin q) (Fin q) ℂ)‖ + (2 * ‖a‖ + ‖b‖) :=
          add_le_add (norm_smul_le _ _) (norm_floquetMatrix_le q a b θ)
      _ ≤ ‖μ‖ * 1 + (2 * ‖a‖ + ‖b‖) := by
          gcongr
          · simp
          · exact Matrix.l2_opNorm_one_le
      _ = C_op := by simp [C_op]
  have hconj_sub : (μ : ℂ) • (1 : L2Z →L[ℂ] L2Z) - JacobiOperator.jacobiOperator a b =
      floquetConjugate hq M_sub hm_sub hp_sub hC_op hbdd_sub :=
    floquetConjugate_smul_one_sub_floquetMatrix hq a b hp (μ : ℂ) hm_sub hp_sub hC_op hbdd_sub
  obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_eigenvector_floquetMatrix a b θ₀ k
  let c : ℝ := 1 / (‖R‖ + 1)
  have hc : 0 < c := by positivity
  have hcont_res : Continuous (fun t : AddCircle (1 : ℝ) ↦
      ‖((μ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) -
        floquetMatrixLift q a b t).toEuclideanLin v‖) := by
    have hvec : Continuous (fun t : AddCircle (1 : ℝ) ↦
        fun i : Fin q ↦ (((μ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) -
          floquetMatrixLift q a b t).toEuclideanLin v).ofLp i) := by
      refine continuous_pi_iff.mpr fun i ↦ ?_
      change Continuous fun t ↦
        ∑ j : Fin q,
          (((μ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrixLift q a b t) i j) *
            v.ofLp j
      have hterm : ∀ j ∈ (Finset.univ : Finset (Fin q)), Continuous fun t : AddCircle (1 : ℝ) ↦
          (((μ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrixLift q a b t) i j) *
            v.ofLp j := fun j _ ↦
        Continuous.mul (continuous_const.sub (continuous_floquetMatrixLift_apply q a b i j))
          continuous_const
      clear hv_norm hv_eig
      generalize (Finset.univ : Finset (Fin q)) = s at hterm ⊢
      classical
      induction s using Finset.induction_on with
      | empty => simp [continuous_const]
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a (Finset.mem_insert_self a s)).add
          (ih fun j hj ↦ hterm j (Finset.mem_insert_of_mem hj))
    have hnorm_fn : (fun t : AddCircle (1 : ℝ) ↦
        ‖((μ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) -
          floquetMatrixLift q a b t).toEuclideanLin v‖) =
        fun t ↦ ‖WithLp.toLp 2 (fun i : Fin q ↦ (((μ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) -
          floquetMatrixLift q a b t).toEuclideanLin v).ofLp i)‖ := by
      ext t; rfl
    rw [hnorm_fn]
    exact continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp hvec)
  let t₀ : AddCircle (1 : ℝ) := (θ₀ : AddCircle (1 : ℝ))
  have ht₀ : ‖((μ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) -
      floquetMatrixLift q a b t₀).toEuclideanLin v‖ = 0 := by
    have h1 : ((μ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ)).toEuclideanLin v = (μ : ℂ) • v := by
      ext i
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Matrix.one_apply]
    rw [floquetMatrixLift_coe, map_sub, LinearMap.sub_apply, h1, hv_eig, sub_self, norm_zero]
  have hnhds : ∀ᶠ t in 𝓝 t₀,
      ‖((μ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrixLift q a b t).toEuclideanLin v‖ <
        c / 2 := by
    have h1 : ∀ᶠ y in 𝓝 ‖((μ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) -
        floquetMatrixLift q a b t₀).toEuclideanLin v‖, dist y 0 < c / 2 := by
      rw [ht₀]
      exact Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < c / 2)
    have h2 := hcont_res.continuousAt.eventually h1
    filter_upwards [h2] with t ht
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at ht
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
  let B : Set (AddCircle (1 : ℝ)) := Metric.ball t₀ δ
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_meas : MeasurableSet B := hB_open.measurableSet
  have hB_pos : 0 < (torusHaar B).toReal := by
    have h1 : torusHaar B ≠ 0 := (hB_open.measure_pos torusHaar ⟨t₀, Metric.mem_ball_self hδ⟩).ne'
    have h2 : torusHaar B ≠ ⊤ := measure_ne_top torusHaar B
    exact ENNReal.toReal_pos h1 h2
  let χ : Lp ℂ 2 torusHaar := MemLp.toLp (Set.indicator B (fun _ ↦ (1 : ℂ)))
    (MemLp.indicator hB_meas.nullMeasurableSet (memLp_const (1 : ℂ)))
  have hχ_norm_sq : ‖χ‖ ^ 2 = (torusHaar B).toReal := by
    rw [Lp.norm_def]
    have heLp : eLpNorm χ 2 torusHaar = eLpNorm (Set.indicator B (fun _ ↦ (1 : ℂ))) 2 torusHaar :=
      eLpNorm_congr_ae (MemLp.coeFn_toLp _)
    have hB_ne : torusHaar B ≠ 0 :=
      (hB_open.measure_pos torusHaar ⟨t₀, Metric.mem_ball_self hδ⟩).ne'
    rw [heLp, eLpNorm_indicator_eq_eLpNorm_restrict hB_meas.nullMeasurableSet,
      eLpNorm_const (1 : ℂ) (by norm_num) (by simp [hB_ne])]
    simp only [eNorm_one, one_mul, one_div, Measure.restrict_apply_univ, ENNReal.toReal_ofNat]
    have hnn : (torusHaar B ^ (2⁻¹ : ℝ)).toReal = (torusHaar B).toReal ^ (2⁻¹ : ℝ) :=
      (ENNReal.toReal_rpow (torusHaar B) (2⁻¹ : ℝ)).symm
    rw [hnn, ← Real.rpow_two, ← Real.rpow_mul ENNReal.toReal_nonneg,
      inv_mul_cancel₀ (by norm_num), Real.rpow_one]
  let g : FloquetSpace q := WithLp.toLp 2 fun j : Fin q ↦ v.ofLp j • χ
  have hg_norm_sq : ‖g‖ ^ 2 = (torusHaar B).toReal := by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simp only [g, norm_smul, mul_pow, ← Finset.sum_mul, hχ_norm_sq]
    have hv1 : ∑ j : Fin q, ‖v.ofLp j‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq v, hv_norm, one_pow]
    rw [hv1, one_mul]
  have hfib_le : ‖fiberwiseOp M_sub hm_sub hp_sub hC_op hbdd_sub g‖ ^ 2 ≤
      (c / 2) ^ 2 * (torusHaar B).toReal := by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    have hlp (f : Lp ℂ 2 torusHaar) : ‖f‖ ^ 2 = ∫ t, ‖f t‖ ^ 2 ∂torusHaar := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) f, L2.inner_def, ← integral_re (L2.integrable_inner f f)]
      refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
      simp only [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
    simp_rw [hlp]
    have hint_i (i : Fin q) : Integrable
        (fun t ↦ ‖(fiberwiseOp M_sub hm_sub hp_sub hC_op hbdd_sub g).ofLp i t‖ ^ 2) torusHaar :=
      (Lp.memLp _).norm.integrable_sq
    rw [← integral_finset_sum_torus_local Finset.univ _ (fun i _ ↦ hint_i i)]
    have hae_fib := ae_all_iff.2 fun i ↦
      fiberwiseOp_apply_ae M_sub hm_sub hp_sub hC_op hbdd_sub g i
    have hae_χ : ∀ᵐ t ∂torusHaar, χ t = Set.indicator B (fun _ ↦ (1 : ℂ)) t :=
      MemLp.coeFn_toLp _
    have hae_smul : ∀ᵐ t ∂torusHaar, ∀ j : Fin q, (v.ofLp j • χ) t = v.ofLp j * χ t := by
      rw [ae_all_iff]
      intro j
      filter_upwards [Lp.coeFn_smul (v.ofLp j) χ] with t ht
      simp [ht]
    have hbound_int : (fun t ↦ ∑ i : Fin q,
        ‖(fiberwiseOp M_sub hm_sub hp_sub hC_op hbdd_sub g).ofLp i t‖ ^ 2) ≤ᵐ[torusHaar]
        fun t ↦ Set.indicator B (fun _ ↦ (c / 2) ^ 2) t := by
      filter_upwards [hae_fib, hae_χ, hae_smul] with t hfib hχt hsm
      have hvec (i : Fin q) :
          (fiberwiseOp M_sub hm_sub hp_sub hC_op hbdd_sub g).ofLp i t =
            χ t * (((μ : ℂ) • (1 : Matrix (Fin q) (Fin q) ℂ) -
              floquetMatrixLift q a b t).toEuclideanLin v).ofLp i := by
        rw [hfib i]
        obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk_surjective t
        simp only [Function.Periodic.lift_coe, g, hsm, M_sub, floquetMatrixLift_coe,
          Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      simp_rw [hvec, norm_mul, mul_pow, ← Finset.mul_sum]
      rw [hχt]
      by_cases htB : t ∈ B
      · simp only [Set.indicator_of_mem htB, norm_one, one_pow, one_mul]
        rw [← EuclideanSpace.norm_sq_eq]
        have hlt := hball (Metric.mem_ball.mp htB)
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
          exact hlt.le)
      · simp [Set.indicator_of_notMem htB]
    have hint_rhs : Integrable (fun t ↦ Set.indicator B (fun _ ↦ (c / 2) ^ 2) t) torusHaar :=
      (integrable_const ((c / 2) ^ 2)).indicator hB_meas
    have hint_lhs : Integrable (fun t ↦ ∑ i : Fin q,
        ‖(fiberwiseOp M_sub hm_sub hp_sub hC_op hbdd_sub g).ofLp i t‖ ^ 2) torusHaar :=
      integrable_finset_sum_torus_local Finset.univ _ (fun i _ ↦ hint_i i)
    calc ∫ t, ∑ i : Fin q,
            ‖(fiberwiseOp M_sub hm_sub hp_sub hC_op hbdd_sub g).ofLp i t‖ ^ 2 ∂torusHaar
        ≤ ∫ t, Set.indicator B (fun _ ↦ (c / 2) ^ 2) t ∂torusHaar :=
          integral_mono_ae hint_lhs hint_rhs hbound_int
      _ = (c / 2) ^ 2 * (torusHaar B).toReal := by
          rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_comm,
            Measure.real_def]
  let ϕ : L2Z := (floquetTransform hq).symm g
  have hϕ_norm : ‖ϕ‖ ^ 2 = (torusHaar B).toReal := by
    simp only [ϕ, LinearIsometryEquiv.norm_map, hg_norm_sq]
  have hJϕ_norm : ‖((μ : ℂ) • (1 : L2Z →L[ℂ] L2Z) - JacobiOperator.jacobiOperator a b) ϕ‖ ^ 2 =
      ‖fiberwiseOp M_sub hm_sub hp_sub hC_op hbdd_sub g‖ ^ 2 := by
    rw [hconj_sub, floquetConjugate_apply, LinearIsometryEquiv.norm_map,
      LinearIsometryEquiv.apply_symm_apply]
  have hlow_sq : c ^ 2 * ‖ϕ‖ ^ 2 ≤
      ‖((μ : ℂ) • (1 : L2Z →L[ℂ] L2Z) - JacobiOperator.jacobiOperator a b) ϕ‖ ^ 2 := by
    have h := hlow ϕ
    have h' : c * ‖ϕ‖ ≤
        ‖((μ : ℂ) • (1 : L2Z →L[ℂ] L2Z) - JacobiOperator.jacobiOperator a b) ϕ‖ := by
      dsimp only [c]
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      exact h
    rw [← mul_pow]
    exact sq_le_sq.mpr (by
      rw [abs_of_nonneg (mul_nonneg hc.le (norm_nonneg _)), abs_of_nonneg (norm_nonneg _)]
      exact h')
  rw [hϕ_norm, hJϕ_norm] at hlow_sq
  have hcontra : c ^ 2 * (torusHaar B).toReal ≤ (c / 2) ^ 2 * (torusHaar B).toReal :=
    hlow_sq.trans hfib_le
  nlinarith [sq_pos_of_pos hc, hB_pos]

private lemma mem_spectrum_jacobiOperator_imp {q : ℕ} {a b : LInftyReal}
    (hp : isPeriodic q a b) {z : ℂ}
    (hz : z ∉ ⋃ θ ∈ Set.Ico (0 : ℝ) 1, ⋃ k : Fin q, {(floquetEigenvalue q a b θ k : ℂ)}) :
    z ∉ spectrum ℂ (JacobiOperator.jacobiOperator a b) := by
  have hq : 0 < q := hp.1
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  let A : ℝ → Matrix (Fin q) (Fin q) ℂ := fun θ ↦
    z • (1 : Matrix (Fin q) (Fin q) ℂ) - floquetMatrix q a b θ
  have hdet_ne : ∀ θ : ℝ, (A θ).det ≠ 0 := by
    intro θ
    let θ' : ℝ := Int.fract θ
    have hθ' : θ' ∈ Set.Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg θ, Int.fract_lt_one θ⟩
    have hper_θ : floquetMatrix q a b θ = floquetMatrix q a b θ' := by
      have hθ : θ = θ' + (⌊θ⌋ : ℤ) := (Int.fract_add_floor θ).symm
      have hshift : ∀ m : ℤ, floquetMatrix q a b (θ' + m) = floquetMatrix q a b θ' := by
        intro m
        induction m using Int.induction_on with
        | zero => simp
        | succ n ih =>
          rw [Int.cast_add, Int.cast_one, ← add_assoc, periodic_floquetMatrix, ih]
        | pred n ih =>
          have h1 : θ' + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 = θ' + ((-(n : ℤ) : ℤ) : ℝ) := by
            push_cast; ring
          have h2 := periodic_floquetMatrix q a b (θ' + ((-(n : ℤ) - 1 : ℤ) : ℝ))
          rw [h1, ih] at h2
          exact h2.symm
      conv_lhs => rw [hθ, hshift]
    dsimp only [A]
    rw [hper_θ, det_sub_floquetMatrix_eq_prod_eigenvalues]
    rw [Finset.prod_ne_zero_iff]
    intro k _
    refine sub_ne_zero.mpr fun hzk ↦ hz ?_
    exact Set.mem_iUnion₂.mpr ⟨θ', hθ', Set.mem_iUnion.mpr ⟨k, hzk⟩⟩
  let M : ℝ → Matrix (Fin q) (Fin q) ℂ := fun θ ↦ (A θ)⁻¹
  have hA_per : ∀ θ : ℝ, A (θ + 1) = A θ := fun θ ↦ by simp [A, periodic_floquetMatrix]
  have hM_per : ∀ θ : ℝ, M (θ + 1) = M θ := fun θ ↦ by simp [M, hA_per θ]
  have hA_cont_entry : ∀ i j, Continuous fun θ ↦ A θ i j := fun i j ↦
    continuous_const.sub (continuous_floquetMatrix_apply q a b i j)
  have hA_cont : Continuous A := continuous_matrix hA_cont_entry
  have hdet_cont : Continuous fun θ ↦ (A θ).det := hA_cont.matrix_det
  have hadj_cont : Continuous fun θ ↦ (A θ).adjugate := hA_cont.matrix_adjugate
  have hM_cont : ∀ i j, Continuous fun θ ↦ M θ i j := by
    intro i j
    have heq : (fun θ ↦ M θ i j) = fun θ ↦ (A θ).det⁻¹ * (A θ).adjugate i j := by
      ext θ
      simp [M, Matrix.inv_def, Ring.inverse_eq_inv]
    rw [heq]
    refine (hdet_cont.inv₀ hdet_ne).mul ?_
    exact (continuous_apply j).comp ((continuous_apply i).comp hadj_cont)
  have hM_meas : ∀ i j, Measurable fun θ ↦ M θ i j := fun i j ↦ (hM_cont i j).measurable
  have hentry_bdd : ∃ B : ℝ, 0 ≤ B ∧ ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin q, ‖M θ i j‖ ≤ B := by
    have hbdd_ij (p : Fin q × Fin q) :
        ∃ B : ℝ, ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖M θ p.1 p.2‖ ≤ B := by
      obtain ⟨B, hB⟩ := (isCompact_Icc.image (continuous_norm.comp (hM_cont p.1 p.2))).bddAbove
      exact ⟨B, fun θ hθ ↦ hB ⟨θ, hθ, rfl⟩⟩
    choose f hf using hbdd_ij
    let B : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty f)
    refine ⟨B, le_max_left _ _, fun θ hθ i j ↦ ?_⟩
    exact (hf (i, j) θ hθ).trans
      ((Finset.le_sup' f (Finset.mem_univ (i, j))).trans (le_max_right _ _))
  obtain ⟨B, _, hB⟩ := hentry_bdd
  let C : ℝ := (q : ℝ) * B
  have hC : 0 ≤ C := by positivity
  have hM_bdd : ∀ θ : ℝ, ‖M θ‖ ≤ C := by
    intro θ
    have hper_θ : M θ = M (Int.fract θ) := by
      have hθ : θ = Int.fract θ + (⌊θ⌋ : ℤ) := (Int.fract_add_floor θ).symm
      have hshift : ∀ m : ℤ, M (Int.fract θ + m) = M (Int.fract θ) := by
        intro m
        induction m using Int.induction_on with
        | zero => simp
        | succ n ih => rw [Int.cast_add, Int.cast_one, ← add_assoc, hM_per, ih]
        | pred n ih =>
          have h1 : Int.fract θ + ((-(n : ℤ) - 1 : ℤ) : ℝ) + 1 =
              Int.fract θ + ((-(n : ℤ) : ℤ) : ℝ) := by
            push_cast; ring
          have h2 := hM_per (Int.fract θ + ((-(n : ℤ) - 1 : ℤ) : ℝ))
          rw [h1, ih] at h2
          exact h2.symm
      conv_lhs => rw [hθ, hshift]
    rw [hper_θ, ← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun x ↦ ?_
    have h := Matrix.norm_toEuclideanLin_le_of_entry_le_square
      (A := M (Int.fract θ)) (ε := B)
      (hB (Int.fract θ) ⟨Int.fract_nonneg θ, (Int.fract_lt_one θ).le⟩) x
    simpa [Fintype.card_fin, C] using h
  let C_A : ℝ := ‖z‖ + (2 * ‖a‖ + ‖b‖)
  have hC_A : 0 ≤ C_A := by positivity
  have hA_meas : ∀ i j, Measurable fun θ ↦ A θ i j := fun i j ↦ (hA_cont_entry i j).measurable
  have hA_bdd : ∀ θ : ℝ, ‖A θ‖ ≤ C_A := fun θ ↦ by
    calc ‖A θ‖
        ≤ ‖z • (1 : Matrix (Fin q) (Fin q) ℂ)‖ + ‖floquetMatrix q a b θ‖ := norm_sub_le _ _
      _ ≤ ‖z‖ * ‖(1 : Matrix (Fin q) (Fin q) ℂ)‖ + (2 * ‖a‖ + ‖b‖) :=
          add_le_add (norm_smul_le _ _) (norm_floquetMatrix_le q a b θ)
      _ ≤ ‖z‖ * 1 + (2 * ‖a‖ + ‖b‖) := by
          gcongr
          exact Matrix.l2_opNorm_one_le
      _ = C_A := by simp [C_A]
  have hconj_A : (algebraMap ℂ (L2Z →L[ℂ] L2Z) z - JacobiOperator.jacobiOperator a b) =
      floquetConjugate hq A hA_meas hA_per hC_A hA_bdd := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact floquetConjugate_smul_one_sub_floquetMatrix hq a b hp z hA_meas hA_per hC_A hA_bdd
  let R : L2Z →L[ℂ] L2Z := floquetConjugate hq M hM_meas hM_per hC hM_bdd
  have hAR : (algebraMap ℂ (L2Z →L[ℂ] L2Z) z - JacobiOperator.jacobiOperator a b) * R = 1 := by
    rw [hconj_A]
    change floquetConjugate hq A hA_meas hA_per hC_A hA_bdd ∘L
      floquetConjugate hq M hM_meas hM_per hC hM_bdd = 1
    rw [← floquetConjugate_mul, ← floquetConjugate_one hq]
    refine floquetConjugate_congr hq _ _ _ _ _ _ _ _ _ _ fun θ ↦ ?_
    exact Matrix.mul_nonsing_inv (A θ) (isUnit_iff_ne_zero.mpr (hdet_ne θ))
  have hRA : R * (algebraMap ℂ (L2Z →L[ℂ] L2Z) z - JacobiOperator.jacobiOperator a b) = 1 := by
    rw [hconj_A]
    change floquetConjugate hq M hM_meas hM_per hC hM_bdd ∘L
      floquetConjugate hq A hA_meas hA_per hC_A hA_bdd = 1
    rw [← floquetConjugate_mul, ← floquetConjugate_one hq]
    refine floquetConjugate_congr hq _ _ _ _ _ _ _ _ _ _ fun θ ↦ ?_
    exact Matrix.nonsing_inv_mul (A θ) (isUnit_iff_ne_zero.mpr (hdet_ne θ))
  exact spectrum.notMem_iff.mpr (Units.isUnit ⟨_, R, hAR, hRA⟩)

/-- Whole-line periodic spectrum identity (`Appendix B`): $\sigma(\mathfrak{J}_{a,b}) =
\bigcup_{\theta \in [0, 1)} \bigcup_{k=0}^{q-1}
\{\lambda_{q,k}(\theta)\}$ for any $q$-periodic Jacobi operator $\mathfrak{J}_{a,b}$. -/
theorem spectrum_jacobiOperator_eq_iUnion_floquetEigenvalue {q : ℕ} {a b : LInftyReal}
    (hp : isPeriodic q a b) :
    spectrum ℂ (JacobiOperator.jacobiOperator a b) =
      ⋃ θ ∈ Set.Ico (0 : ℝ) 1, ⋃ k : Fin q, {(floquetEigenvalue q a b θ k : ℂ)} := by
  ext z
  constructor
  · intro hz
    by_contra hnot
    exact mem_spectrum_jacobiOperator_imp hp hnot hz
  · intro hz
    rw [Set.mem_iUnion₂] at hz
    rcases hz with ⟨θ, _, hz⟩
    rw [Set.mem_iUnion] at hz
    rcases hz with ⟨k, rfl⟩
    exact floquetEigenvalue_mem_spectrum hp θ k

/-! ### Explicit Constant `c1Last` and Last's Eigenvalue Slope Bound -/

/-- Explicit constant $c_1(R) = \log(6 \max(R, 1)^2) + 6 > 0$ in Last's eigenvalue slope
estimate. -/
@[nolint defsWithUnderscore]
def c1Last (R : ℝ) : ℝ :=
  Real.log (6 * max R 1 ^ 2) + 6

/-- Definitional formula for `c1Last`. -/
lemma c1Last_def (R : ℝ) : c1Last R = Real.log (6 * max R 1 ^ 2) + 6 := by rfl

/-- Positivity of `c1Last R` (in fact $6 < c_1(R)$) for all $R \in \mathbb{R}$. -/
lemma c1Last_pos (R : ℝ) : 0 < c1Last R := by
  rw [c1Last_def]
  have h1 : (1 : ℝ) ≤ max R 1 := le_max_right R 1
  have h6 : (1 : ℝ) < 6 * max R 1 ^ 2 := by nlinarith
  have hlog : 0 < Real.log (6 * max R 1 ^ 2) := Real.log_pos h6
  linarith

/-- Continuity of $R \mapsto c_1(R)$. -/
lemma continuous_c1Last : Continuous c1Last := by
  unfold c1Last
  refine Continuous.add (Continuous.log ?_ fun R ↦ ?_) continuous_const
  · exact continuous_const.mul ((continuous_id.max continuous_const).pow 2)
  · have h1 : (1 : ℝ) ≤ max R 1 := le_max_right R 1
    nlinarith

/-- Monotonicity of $R \mapsto c_1(R)$. -/
lemma monotone_c1Last : Monotone c1Last := by
  intro R₁ R₂ hR
  simp only [c1Last_def]
  have hmax : max R₁ 1 ≤ max R₂ 1 := max_le_max hR le_rfl
  have h1 : (1 : ℝ) ≤ max R₁ 1 := le_max_right R₁ 1
  have hpos : 0 < 6 * max R₁ 1 ^ 2 := by nlinarith
  have hsq : 6 * max R₁ 1 ^ 2 ≤ 6 * max R₂ 1 ^ 2 := by nlinarith
  linarith [Real.log_le_log hpos hsq]

/-- Sharp version of Last's eigenvalue slope lower bound:
$4\pi e^{6q} e^{-c_1(R)q} |\sin(2\pi\theta)| \le |\dot{\lambda}_{q,k}(\theta)|$. -/
theorem abs_deriv_floquetEigenvalue_ge_sharp {q : ℕ} {R : ℝ} {a b : LInftyReal}
    (hR : isPeriodicRBounded q R a b) (θ : ℝ) (k : Fin q) :
    4 * Real.pi * Real.exp (6 * (q : ℝ)) * Real.exp (-c1Last R * (q : ℝ)) *
        |Real.sin (2 * Real.pi * θ)| ≤
      |deriv (fun x : ℝ ↦ floquetEigenvalue q a b x k) θ| := by
  by_cases hθ : Real.sin (2 * Real.pi * θ) = 0
  · simp [hθ, abs_nonneg]
  · have hq : 0 < q := hR.2.1
    have hR_pos : 0 < R := hR.1.1
    have ha : ∀ n : ℤ, 0 < a n := fun n ↦
      lt_of_lt_of_le (by positivity) (hR.1.2 n).1
    have hR1 : 1 ≤ R := by
      have h0 := hR.1.2 0
      have h1 : 1 ≤ R * R := (div_le_iff₀ hR_pos).mp (h0.1.trans h0.2.1)
      nlinarith
    have hmaxR : max R 1 = R := max_eq_left hR1
    have hderiv := deriv_floquetEigenvalue (b := b) hq ha hθ k
    have hmul := congrArg abs (deriv_floquetDiscriminantPoly_mul_prod (b := b) hq ha θ k)
    have hprod_pos : 0 < ∏ j ∈ Finset.range q, a j := Finset.prod_pos fun j _ ↦ ha j
    rw [abs_mul, abs_of_pos hprod_pos, Finset.abs_prod] at hmul
    have ha_lo : (1 / R) ^ q ≤ ∏ j ∈ Finset.range q, a j := by
      calc (1 / R) ^ q
          = ∏ _ ∈ Finset.range q, (1 / R) := by simp
        _ ≤ ∏ j ∈ Finset.range q, a j :=
            Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ (hR.1.2 (j : ℤ)).1
    have hdiff_le : ∀ m : Fin q,
        |floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m| ≤ 6 * R := fun m ↦ by
      calc |floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m|
          ≤ |floquetEigenvalue q a b θ k| + |floquetEigenvalue q a b θ m| := abs_sub _ _
        _ ≤ 3 * R + 3 * R :=
            add_le_add (abs_floquetEigenvalue_le_three_mul hR.1 θ k)
              (abs_floquetEigenvalue_le_three_mul hR.1 θ m)
        _ = 6 * R := by ring
    have hprod_eig_le :
        ∏ m ∈ Finset.univ.erase k,
          |floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m| ≤
          (6 * R) ^ (q - 1) := by
      calc ∏ m ∈ Finset.univ.erase k,
            |floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m|
          ≤ ∏ _ ∈ Finset.univ.erase k, (6 * R) :=
            Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun m _ ↦ hdiff_le m
        _ = (6 * R) ^ (Finset.univ.erase k).card := Finset.prod_const _
        _ = (6 * R) ^ (q - 1) := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin]
    have hpow_le : (6 * R) ^ (q - 1) ≤ (6 * R) ^ q :=
      pow_le_pow_right₀ (by nlinarith) (Nat.sub_le q 1)
    have hP'_abs_pos :
        0 < |(floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k)| :=
      abs_pos.mpr (floquetDiscriminantPoly_derivative_eval_ne_zero hq ha hθ k)
    have hP'_bound :
        |(floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k)| ≤
          (6 * R ^ 2) ^ q := by
      have hstep : (1 / R) ^ q *
          |(floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k)| ≤
          (6 * R) ^ q := by
        calc (1 / R) ^ q *
              |(floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k)|
            ≤ (∏ j ∈ Finset.range q, a j) *
                |(floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k)| :=
              mul_le_mul_of_nonneg_right ha_lo hP'_abs_pos.le
          _ = ∏ m ∈ Finset.univ.erase k,
                |floquetEigenvalue q a b θ k - floquetEigenvalue q a b θ m| := hmul
          _ ≤ (6 * R) ^ (q - 1) := hprod_eig_le
          _ ≤ (6 * R) ^ q := hpow_le
      have hmul_R : (1 / R) ^ q * R ^ q = 1 := by
        rw [← mul_pow, one_div_mul_cancel hR_pos.ne', one_pow]
      calc |(floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k)|
          = ((1 / R) ^ q *
              |(floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k)|) *
              R ^ q := by
            rw [mul_right_comm, hmul_R, one_mul]
        _ ≤ (6 * R) ^ q * R ^ q := mul_le_mul_of_nonneg_right hstep (by positivity)
        _ = (6 * R ^ 2) ^ q := by rw [← mul_pow]; congr 1; ring
    have hexp_eq :
        Real.exp (6 * (q : ℝ)) * Real.exp (-c1Last R * (q : ℝ)) = ((6 * R ^ 2) ^ q)⁻¹ := by
      rw [c1Last_def, hmaxR, ← Real.exp_add]
      have harg : 6 * (q : ℝ) + (-(Real.log (6 * R ^ 2) + 6) * (q : ℝ)) =
          -((q : ℝ) * Real.log (6 * R ^ 2)) := by ring
      rw [harg, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity)]
    have hinv_le : ((6 * R ^ 2) ^ q)⁻¹ ≤
        |(floquetDiscriminantPoly q a b).derivative.eval (floquetEigenvalue q a b θ k)|⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hP'_abs_pos]
      exact hP'_bound
    rw [hderiv, abs_div, abs_mul, abs_mul, abs_of_neg (by norm_num : (-4 : ℝ) < 0),
      abs_of_pos Real.pi_pos, show -(-4 : ℝ) = 4 by ring, div_eq_mul_inv]
    calc 4 * Real.pi * Real.exp (6 * (q : ℝ)) * Real.exp (-c1Last R * (q : ℝ)) *
            |Real.sin (2 * Real.pi * θ)|
        = (4 * Real.pi * |Real.sin (2 * Real.pi * θ)|) *
            (Real.exp (6 * (q : ℝ)) * Real.exp (-c1Last R * (q : ℝ))) := by ring
      _ = (4 * Real.pi * |Real.sin (2 * Real.pi * θ)|) * ((6 * R ^ 2) ^ q)⁻¹ := by
          rw [hexp_eq]
      _ ≤ (4 * Real.pi * |Real.sin (2 * Real.pi * θ)|) *
            |(floquetDiscriminantPoly q a b).derivative.eval
              (floquetEigenvalue q a b θ k)|⁻¹ :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 4 * Real.pi * |Real.sin (2 * Real.pi * θ)| *
            |(floquetDiscriminantPoly q a b).derivative.eval
              (floquetEigenvalue q a b θ k)|⁻¹ := by ring

/-- Last's eigenvalue slope lower bound:
$|\dot{\lambda}_{q,k}(\theta)| \ge e^{-c_1(R) q} |\sin(2\pi\theta)|$ for all $\theta \in
\mathbb{R}$ and $k \in \mathrm{Fin}\, q$. -/
theorem abs_deriv_floquetEigenvalue_ge_last {q : ℕ} {R : ℝ} {a b : LInftyReal}
    (hR : isPeriodicRBounded q R a b) (θ : ℝ) (k : Fin q) :
    Real.exp (-c1Last R * (q : ℝ)) * |Real.sin (2 * Real.pi * θ)| ≤
      |deriv (fun x : ℝ ↦ floquetEigenvalue q a b x k) θ| := by
  have hsharp := abs_deriv_floquetEigenvalue_ge_sharp hR θ k
  have h1 : 1 ≤ 4 * Real.pi * Real.exp (6 * (q : ℝ)) := by
    have hpi : (1 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_gt_three]
    have hexp : (1 : ℝ) ≤ Real.exp (6 * (q : ℝ)) := Real.one_le_exp (by positivity)
    nlinarith
  have hnn : 0 ≤ Real.exp (-c1Last R * (q : ℝ)) * |Real.sin (2 * Real.pi * θ)| := by positivity
  calc Real.exp (-c1Last R * (q : ℝ)) * |Real.sin (2 * Real.pi * θ)|
      = 1 * (Real.exp (-c1Last R * (q : ℝ)) * |Real.sin (2 * Real.pi * θ)|) := (one_mul _).symm
    _ ≤ (4 * Real.pi * Real.exp (6 * (q : ℝ))) *
          (Real.exp (-c1Last R * (q : ℝ)) * |Real.sin (2 * Real.pi * θ)|) :=
        mul_le_mul_of_nonneg_right h1 hnn
    _ = 4 * Real.pi * Real.exp (6 * (q : ℝ)) * Real.exp (-c1Last R * (q : ℝ)) *
          |Real.sin (2 * Real.pi * θ)| := by ring
    _ ≤ |deriv (fun x : ℝ ↦ floquetEigenvalue q a b x k) θ| := hsharp

end Papers.arxiv_2509_16787
