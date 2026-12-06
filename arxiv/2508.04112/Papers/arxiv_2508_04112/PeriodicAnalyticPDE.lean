module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Papers.arxiv_2508_04112.NishidaPicardSolver
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Nishida–Wiener Uniform Smooth Periodic Existence for the Hyperbolic Kawahara System

This module proves a relaxation-parameter-uniform (`τ`-uniform) local smooth (`C^∞`) periodic
existence theorem for the five-component hyperbolic approximation to the Kawahara equation with
quadratic Burgers flux $f(q_0) = q_0^2 / 2$ on $2\pi$-periodic spatial profiles.

Combining the Fourier-mode analytic Wiener space and unitary propagator from
`AnalyticWienerMode` with the Nishida shrinking-cone Picard solver from `NishidaPicardSolver`,
we reconstruct smooth real $2\pi$-periodic physical-space fields on $(-T_*, T_*) \times \mathbb{R}$,
prove $C^\infty(\mathbb{R}^2)$ regularity via iterated partial derivatives and smooth temporal
cutoff extension, verify the five-component hyperbolic Kawahara PDE system on $[0, T_0]$, and
instantiate the theorem on analytic Fourier jets and cosine series.

## Main declarations

* `Papers.«arxiv-2508.04112».AnalyticPDE.exists_uniform_smooth_kawahara_hyperbolic_solution`:
  $\tau$-uniform local smooth $2\pi$-periodic existence for the hyperbolic Kawahara system from
  any initial tuple represented by exponentially decaying conjugate-symmetric Fourier series.
* `Papers.«arxiv-2508.04112».AnalyticPDE.exists_uniform_smooth_kawahara_hyperbolic_jet`:
  initial derivative jets $(\phi, \phi', \phi'', \phi''', \phi^{(4)})$ of real analytic
  $2\pi$-periodic scalar profiles given by exponentially decaying Fourier series.
* `Papers.«arxiv-2508.04112».AnalyticPDE.exists_uniform_smooth_kawahara_hyperbolic_jet_of_cos`:
  specialization to cosine series $\phi(x) = \sum_{n=0}^\infty c_n \cos(n x)$ with geometric
  coefficient decay $|c_n| \le M (1 / 2)^n$.

## Source correspondence

* Equation (3.35): five-component energy-conservative hyperbolic
  approximation to the Kawahara equation with $f(q_0) = q_0^2 / 2$.
* Theorem 3.3 (smooth entropy solution witness infrastructure): provides
  $\tau$-uniform smooth $2\pi$-periodic solutions initialized at
  $(u_0, \partial_x u_0, \dots, \partial_x^4 u_0)$ on a common time interval $[0, T_0]$.

## Formalization notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2508_04112.AnalyticPDE

open scoped ContDiff Topology

/-! ### Smoothness in `(t, x)` from iterated partial derivatives -/

private lemma hasStrictFDerivAt_of_partials {g gx gy : ℝ × ℝ → ℝ}
    (hgx_d : ∀ p : ℝ × ℝ, HasDerivAt (fun s ↦ g (s, p.2)) (gx p) p.1)
    (hgy_d : ∀ p : ℝ × ℝ, HasDerivAt (fun y ↦ g (p.1, y)) (gy p) p.2)
    (hgx_c : Continuous gx) (hgy_c : Continuous gy) (p : ℝ × ℝ) :
    HasStrictFDerivAt g
      ((ContinuousLinearMap.toSpanSingleton ℝ (gx p)).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (gy p))) p := by
  let f₁ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t x ↦ ContinuousLinearMap.toSpanSingleton ℝ (gx (t, x))
  let f₂ : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun t x ↦ ContinuousLinearMap.toSpanSingleton ℝ (gy (t, x))
  have cf₁ : Continuous ↿f₁ :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp hgx_c
  have cf₂ : Continuous ↿f₂ :=
    (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp hgy_c
  exact hasStrictFDerivAt_uncurry_coprod (f := fun t x ↦ g (t, x))
    (Filter.Eventually.of_forall fun v ↦ (hgx_d v).hasFDerivAt)
    (Filter.Eventually.of_forall fun v ↦ (hgy_d v).hasFDerivAt)
    cf₁.continuousAt cf₂.continuousAt

private lemma contDiff_of_partials_aux :
    ∀ m : ℕ, ∀ g : ℝ × ℝ → ℝ,
      (∃ gx gy : ℝ × ℝ → ℝ,
        (∀ p : ℝ × ℝ, HasDerivAt (fun s ↦ g (s, p.2)) (gx p) p.1) ∧
        (∀ p : ℝ × ℝ, HasDerivAt (fun y ↦ g (p.1, y)) (gy p) p.2) ∧
        ContDiff ℝ m gx ∧ ContDiff ℝ m gy) →
      ContDiff ℝ (m + 1 : ℕ) g
  | 0, g, ⟨gx, gy, hgx_d, hgy_d, hgx_c, hgy_c⟩ => by
    rw [Nat.zero_add, Nat.cast_one, contDiff_one_iff_fderiv]
    have hstrict := hasStrictFDerivAt_of_partials hgx_d hgy_d hgx_c.continuous hgy_c.continuous
    refine ⟨fun p ↦ (hstrict p).differentiableAt, ?_⟩
    have hfderiv_eq : fderiv ℝ g = fun p ↦
        ContinuousLinearMap.coprodEquivL (S := ℝ)
          (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ) (gx p),
            ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ) (gy p)) :=
      funext fun p ↦ (hstrict p).hasFDerivAt.fderiv
    rw [hfderiv_eq]
    exact (ContinuousLinearMap.coprodEquivL (S := ℝ)).continuous.comp
      (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp
          hgx_c.continuous).prodMk
        ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp
          hgy_c.continuous))
  | n + 1, g, ⟨gx, gy, hgx_d, hgy_d, hgx_c, hgy_c⟩ => by
    have hstrict := hasStrictFDerivAt_of_partials hgx_d hgy_d hgx_c.continuous hgy_c.continuous
    rw [show ((n + 1 + 1 : ℕ) : WithTop ℕ∞) = ((n + 1 : ℕ) : ℕ∞) + 1 from rfl,
      contDiff_succ_iff_fderiv]
    refine ⟨fun p ↦ (hstrict p).differentiableAt, by simp, ?_⟩
    let L : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) :=
      (ContinuousLinearMap.coprodEquivL (S := ℝ)).toContinuousLinearMap.comp
        (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).toContinuousLinearMap.comp
            (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
          ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).toContinuousLinearMap.comp
            (ContinuousLinearMap.snd ℝ ℝ ℝ)))
    have hfderiv_eq : fderiv ℝ g = fun p ↦ L (gx p, gy p) :=
      funext fun p ↦ (hstrict p).hasFDerivAt.fderiv
    rw [hfderiv_eq]
    exact L.contDiff.comp (hgx_c.prodMk hgy_c)

private def evalWord {V : Type*} (step : V → V × V) (v₀ : V) : List Bool → V
  | [] => v₀
  | true :: w => (step (evalWord step v₀ w)).1
  | false :: w => (step (evalWord step v₀ w)).2

private lemma contDiffOn_extension_of_partials {T : ℝ} (hT : 0 < T) {V : Type*}
    (step : V → V × V) {evalV : V → ℝ → ℝ → ℝ}
    (hcont : ∀ v : V, ContinuousOn (fun p : ℝ × ℝ ↦ evalV v p.1 p.2)
      (Set.Ioo (-T) T ×ˢ Set.univ))
    (hdt : ∀ (v : V), ∀ t ∈ Set.Ioo (-T) T, ∀ x : ℝ,
      HasDerivAt (fun s ↦ evalV v s x) (evalV (step v).1 t x) t)
    (hdx : ∀ (v : V), ∀ t ∈ Set.Ioo (-T) T, ∀ x : ℝ,
      HasDerivAt (fun y ↦ evalV v t y) (evalV (step v).2 t x) x)
    (v₀ : V) (hper : ∀ t ∈ Set.Ioo (-T) T, ∀ x : ℝ, evalV v₀ t (x + 2 * Real.pi) = evalV v₀ t x) :
    ∃ G : ℝ → ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ G p.1 p.2) ∧
      (∀ t x : ℝ, G t (x + 2 * Real.pi) = G t x) ∧
      (∀ t ∈ Set.Ioo (-T / 2) (T / 2), ∀ x : ℝ, G t x = evalV v₀ t x) := by
  let φ : ℝ → ℝ := fun r ↦ T * (r / Real.sqrt (1 + r ^ 2))
  have hsqrt_pos : ∀ r : ℝ, 0 < Real.sqrt (1 + r ^ 2) := fun r ↦ Real.sqrt_pos.mpr (by positivity)
  have hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ :=
    contDiff_const.mul <| contDiff_id.div
      ((contDiff_const.add (contDiff_id.pow 2)).sqrt fun r ↦ by positivity)
      fun r ↦ (hsqrt_pos r).ne'
  have hφ_mem : ∀ r : ℝ, φ r ∈ Set.Ioo (-T) T := fun r ↦ by
    have hlt : |r| < Real.sqrt (1 + r ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg r) (by linarith)
    have hdiv : |r / Real.sqrt (1 + r ^ 2)| < 1 := by
      rw [abs_div, abs_of_pos (hsqrt_pos r), div_lt_one (hsqrt_pos r)]; exact hlt
    rw [Set.mem_Ioo, ← abs_lt]
    dsimp [φ]; rw [abs_mul, abs_of_pos hT]
    exact (mul_lt_mul_of_pos_left hdiv hT).trans_eq (mul_one T)
  have hφ_deriv : ∀ r : ℝ, HasDerivAt φ (T * (Real.sqrt (1 + r ^ 2))⁻¹ ^ 3) r := fun r ↦ by
    have h1p : 0 < 1 + r ^ 2 := by positivity
    have hd_sq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * r) r :=
      ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow 2 r)).congr_deriv (by ring)
    have hd_sqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + s ^ 2))
        ((2 * r) / (2 * Real.sqrt (1 + r ^ 2))) r := hd_sq.sqrt h1p.ne'
    have hd_quot := (hasDerivAt_id' r).div hd_sqrt (hsqrt_pos r).ne'
    refine (hd_quot.const_mul T).congr_deriv ?_
    have hsq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt h1p.le
    have hne : Real.sqrt (1 + r ^ 2) ≠ 0 := (hsqrt_pos r).ne'
    field_simp [hne]; nlinarith [hsq]
  let ψ : ℝ → ℝ := fun r ↦ (Real.sqrt (1 + r ^ 2))⁻¹
  have hψ_deriv : ∀ r : ℝ, HasDerivAt ψ (-r * ψ r ^ 3) r := fun r ↦ by
    have h1p : 0 < 1 + r ^ 2 := by positivity
    have hd_sq : HasDerivAt (fun s : ℝ ↦ 1 + s ^ 2) (2 * r) r :=
      ((hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow 2 r)).congr_deriv (by ring)
    have hd_inv := (hd_sq.sqrt h1p.ne').inv (hsqrt_pos r).ne'
    refine hd_inv.congr_deriv ?_
    dsimp [ψ]
    have hne : Real.sqrt (1 + r ^ 2) ≠ 0 := (hsqrt_pos r).ne'
    field_simp [hne]
  let TermCode := List Bool × ℕ × ℕ
  let evalTerm : TermCode → ℝ × ℝ → ℝ := fun ⟨w, a, b⟩ p ↦
    p.1 ^ a * ψ p.1 ^ b * evalV (evalWord step v₀ w) (φ p.1) p.2
  have hTerm_cont : ∀ c : TermCode, Continuous (evalTerm c) := fun ⟨w, a, b⟩ ↦ by
    refine ((continuous_fst.pow a).mul ?_).mul ?_
    · have hψ_c : Continuous fun p : ℝ × ℝ ↦ ψ p.1 :=
        (Continuous.sqrt (continuous_const.add (continuous_fst.pow 2))).inv₀
          fun p ↦ (hsqrt_pos p.1).ne'
      exact hψ_c.pow b
    · have hmap : Continuous fun p : ℝ × ℝ ↦ (φ p.1, p.2) :=
        (hφ_smooth.continuous.comp continuous_fst).prodMk continuous_snd
      exact (hcont (evalWord step v₀ w)).comp_continuous hmap fun p ↦ ⟨hφ_mem p.1, trivial⟩
  have hTerm_dx : ∀ (c : TermCode) (p : ℝ × ℝ),
      HasDerivAt (fun y ↦ evalTerm c (p.1, y))
        (evalTerm (false :: c.1, c.2.1, c.2.2) p) p.2 := fun ⟨w, a, b⟩ p ↦ by
    have hd := hdx (evalWord step v₀ w) (φ p.1) (hφ_mem p.1) p.2
    simpa [evalTerm, evalWord, mul_assoc] using hd.const_mul (p.1 ^ a * ψ p.1 ^ b)
  have hTerm_dt : ∀ (c : TermCode) (p : ℝ × ℝ),
      HasDerivAt (fun r ↦ evalTerm c (r, p.2))
        ((c.2.1 : ℝ) * evalTerm (c.1, c.2.1 - 1, c.2.2) p -
          (c.2.2 : ℝ) * evalTerm (c.1, c.2.1 + 1, c.2.2 + 2) p +
          T * evalTerm (true :: c.1, c.2.1, c.2.2 + 3) p) p.1 := fun ⟨w, a, b⟩ p ↦ by
    let r := p.1
    let x := p.2
    have hd_pow : HasDerivAt (fun s : ℝ ↦ s ^ a) ((a : ℝ) * r ^ (a - 1)) r := hasDerivAt_pow a r
    have hd_ψb : HasDerivAt (fun s : ℝ ↦ ψ s ^ b) (-(b : ℝ) * r * ψ r ^ (b + 2)) r := by
      cases b with
      | zero => exact (hasDerivAt_const r (1 : ℝ)).congr_deriv (by simp)
      | succ b' =>
        exact ((hψ_deriv r).pow (b' + 1)).congr_deriv (by push_cast; ring)
    have hd_ev : HasDerivAt (fun s : ℝ ↦ evalV (evalWord step v₀ w) (φ s) x)
        (T * ψ r ^ 3 * evalV (evalWord step v₀ (true :: w)) (φ r) x) r := by
      have h1 := hdt (evalWord step v₀ w) (φ r) (hφ_mem r) x
      exact (h1.comp r (hφ_deriv r)).congr_deriv (by dsimp [ψ, evalWord]; ring)
    refine ((hd_pow.mul hd_ψb).mul hd_ev).congr_deriv ?_
    dsimp [evalTerm, r, x]
    cases a with
    | zero => simp [pow_add]; ring
    | succ a' =>
      simp only [Nat.add_sub_cancel]
      have hp1 : p.1 ^ (a' + 1 + 1) = p.1 ^ (a' + 1) * p.1 := pow_succ p.1 (a' + 1)
      have hp2 : ψ p.1 ^ (b + 3) = ψ p.1 ^ b * ψ p.1 ^ 3 := pow_add (ψ p.1) b 3
      rw [hp1, hp2]; ring
  have hTerm_smooth : ∀ c : TermCode, ContDiff ℝ (⊤ : ℕ∞) (evalTerm c) := by
    have hall : ∀ (m : ℕ) (c : TermCode), ContDiff ℝ m (evalTerm c) := by
      intro m; induction m with
      | zero => intro c; rw [Nat.cast_zero, contDiff_zero]; exact hTerm_cont c
      | succ m ihm =>
        intro ⟨w, a, b⟩
        refine contDiff_of_partials_aux m (evalTerm (w, a, b))
          ⟨_, _, hTerm_dt (w, a, b), hTerm_dx (w, a, b), ?_, ihm (false :: w, a, b)⟩
        exact ((contDiff_const.mul (ihm (w, a - 1, b))).sub
          (contDiff_const.mul (ihm (w, a + 1, b + 2)))).add
          (contDiff_const.mul (ihm (true :: w, a, b + 3)))
    exact fun c ↦ contDiff_infty.mpr fun m ↦ hall m c
  have hH_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ evalV v₀ (φ p.1) p.2) := by
    simpa [evalTerm, evalWord] using hTerm_smooth ([], 0, 0)
  let χ : ContDiffBump (0 : ℝ) :=
    { rIn := T / 2
      rOut := 3 * T / 4
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let invφ : ℝ → ℝ := fun t ↦ if |t| < 7 * T / 8 then t / Real.sqrt (T ^ 2 - t ^ 2) else 0
  let G : ℝ → ℝ → ℝ := fun t x ↦ χ t * evalV v₀ (φ (invφ t)) x
  have hdiff_pos : ∀ {t : ℝ}, |t| < 7 * T / 8 → 0 < T ^ 2 - t ^ 2 := fun {t} ht ↦ by
    have h78 : 0 < 7 * T / 8 := by positivity
    have hsq : t ^ 2 < (7 * T / 8) ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos h78])
    nlinarith
  have hG_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ G p.1 p.2) := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨t₀, x₀⟩
    by_cases ht₀ : |t₀| < 7 * T / 8
    · let U : Set (ℝ × ℝ) := Set.Ioo (-(7 * T / 8)) (7 * T / 8) ×ˢ Set.univ
      have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_univ
      have hp_mem : (t₀, x₀) ∈ U := ⟨abs_lt.mp ht₀, trivial⟩
      have hinv_on : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ ↦ p.1 / Real.sqrt (T ^ 2 - p.1 ^ 2)) U :=
        contDiffOn_fst.div
          ((contDiffOn_const.sub (contDiffOn_fst.pow 2)).sqrt
            fun p hp ↦ (hdiff_pos (abs_lt.mpr hp.1)).ne')
          fun p hp ↦ (Real.sqrt_pos.mpr (hdiff_pos (abs_lt.mpr hp.1))).ne'
      have hcomp_on : ContDiffOn ℝ (⊤ : ℕ∞)
          (fun p : ℝ × ℝ ↦ χ p.1 * evalV v₀ (φ (p.1 / Real.sqrt (T ^ 2 - p.1 ^ 2))) p.2) U :=
        (χ.contDiff.comp contDiff_fst).contDiffOn.mul
          (hH_smooth.comp_contDiffOn (hinv_on.prodMk contDiffOn_snd))
      refine (hcomp_on.contDiffAt (hU_open.mem_nhds hp_mem)).congr_of_eventuallyEq ?_
      filter_upwards [hU_open.mem_nhds hp_mem] with ⟨t, x⟩ ⟨ht, _⟩
      simp [G, invφ, abs_lt.mpr ht]
    · let Vset : Set (ℝ × ℝ) := {t : ℝ | 3 * T / 4 < |t|} ×ˢ Set.univ
      have hV_open : IsOpen Vset :=
        (isOpen_lt continuous_const continuous_abs).prod isOpen_univ
      have hp_mem : (t₀, x₀) ∈ Vset := by
        refine ⟨?_, trivial⟩
        change 3 * T / 4 < |t₀|
        linarith [not_lt.mp ht₀]
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hV_open.mem_nhds hp_mem] with ⟨t, x⟩ ⟨ht, _⟩
      have hχ0 : χ t = 0 := by
        apply Function.notMem_support.mp
        rw [χ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]
        exact le_of_lt ht
      simp [G, hχ0]
  refine ⟨G, hG_smooth, fun t x ↦ by simp [G, hper _ (hφ_mem _)], fun t ht x ↦ ?_⟩
  have ht_abs : |t| ≤ T / 2 := abs_le.mpr ⟨by linarith [ht.1], ht.2.le⟩
  have hχ1 : χ t = 1 := χ.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ht_abs)
  have ht_lt78 : |t| < 7 * T / 8 := lt_of_le_of_lt ht_abs (by linarith)
  have hpos_diff : 0 < T ^ 2 - t ^ 2 := hdiff_pos ht_lt78
  have hφ_inv : φ (invφ t) = t := by
    simp only [invφ, ht_lt78, ↓reduceIte, φ]
    have hsq1 : 1 + (t / Real.sqrt (T ^ 2 - t ^ 2)) ^ 2 = T ^ 2 / (T ^ 2 - t ^ 2) := by
      rw [div_pow, Real.sq_sqrt hpos_diff.le]
      have hne : T ^ 2 - t ^ 2 ≠ 0 := hpos_diff.ne'
      field_simp [hne]; ring
    have hsqrt1 : Real.sqrt (1 + (t / Real.sqrt (T ^ 2 - t ^ 2)) ^ 2) =
        T / Real.sqrt (T ^ 2 - t ^ 2) := by
      rw [hsq1, Real.sqrt_div (sq_nonneg T), Real.sqrt_sq hT.le]
    rw [hsqrt1]
    have hne1 : Real.sqrt (T ^ 2 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos_diff).ne'
    have hne2 : T ≠ 0 := hT.ne'
    field_simp [hne1, hne2]
  simp [G, hχ1, hφ_inv]

/-! ### Fourier reconstruction on analytic Wiener strips and Kawahara PDE verification -/

private def fourierBasis (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

private lemma norm_fourierBasis (k : ℤ) (x : ℝ) : ‖fourierBasis k x‖ = 1 := by
  dsimp [fourierBasis]
  rw [show Complex.I * (k : ℂ) * (x : ℂ) = (((k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma fourierBasis_periodic (k : ℤ) (x : ℝ) :
    fourierBasis k (x + 2 * Real.pi) = fourierBasis k x := by
  dsimp [fourierBasis]
  have h : Complex.I * (k : ℂ) * ((x + 2 * Real.pi : ℝ) : ℂ) =
      Complex.I * (k : ℂ) * (x : ℂ) + (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_periodic.int_mul k _

private lemma fourierBasis_add_freq (k m : ℤ) (x : ℝ) :
    fourierBasis m x * fourierBasis (k - m) x = fourierBasis k x := by
  dsimp [fourierBasis]
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma fourierBasis_neg_conj (k : ℤ) (x : ℝ) :
    star (fourierBasis (-k) x) = fourierBasis k x := by
  dsimp [fourierBasis]
  change (starRingEnd ℂ) (Complex.exp (Complex.I * ((-k : ℤ) : ℂ) * (x : ℂ))) = _
  rw [← Complex.exp_conj]
  congr 1; simp

private lemma hasDerivAt_fourierBasis (k : ℤ) (x : ℝ) :
    HasDerivAt (fourierBasis k) (Complex.I * (k : ℂ) * fourierBasis k x) x := by
  have heq : fourierBasis k = fun y : ℝ ↦
      (Real.cos ((k : ℝ) * y) : ℂ) + (Real.sin ((k : ℝ) * y) : ℂ) * Complex.I := by
    ext y; dsimp [fourierBasis]
    rw [show Complex.I * (k : ℂ) * (y : ℂ) = (((k : ℝ) * y : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have harg : HasDerivAt (fun y : ℝ ↦ (k : ℝ) * y) (k : ℝ) x := by
    simpa using (hasDerivAt_id' x).const_mul (k : ℝ)
  have hcos : HasDerivAt (fun y : ℝ ↦ (Real.cos ((k : ℝ) * y) : ℂ))
      ((-Real.sin ((k : ℝ) * x) * (k : ℝ) : ℝ) : ℂ) x :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (harg.cos)
  have hsin : HasDerivAt (fun y : ℝ ↦ (Real.sin ((k : ℝ) * y) : ℂ) * Complex.I)
      (((Real.cos ((k : ℝ) * x) * (k : ℝ) : ℝ) : ℂ) * Complex.I) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (harg.sin)).mul_const Complex.I
  have hexp : fourierBasis k x =
      (Real.cos ((k : ℝ) * x) : ℂ) + (Real.sin ((k : ℝ) * x) : ℂ) * Complex.I :=
    congrFun heq x
  rw [hexp]
  have hd : HasDerivAt (fourierBasis k)
      (((-Real.sin ((k : ℝ) * x) * (k : ℝ) : ℝ) : ℂ) +
        (((Real.cos ((k : ℝ) * x) * (k : ℝ) : ℝ) : ℂ) * Complex.I)) x := by
    rw [heq]; exact hcos.add hsin
  exact hd.congr_deriv (by
    push_cast; linear_combination -((k : ℂ) * Complex.sin ((k : ℂ) * (x : ℂ))) * Complex.I_sq)

private def evalModeSeqC (u : ModeSeq) (j : Fin 5) (x : ℝ) : ℂ :=
  ∑' k : ℤ, (u k).ofLp j * fourierBasis k x

private def evalModeSeqR (u : ModeSeq) (j : Fin 5) (x : ℝ) : ℝ :=
  (evalModeSeqC u j x).re

private lemma summable_mode_fourier {ρ R : ℝ} (hρ : 0 ≤ ρ) {u : ModeSeq}
    (hu : IsWienerBounded ρ R u) (j : Fin 5) (x : ℝ) :
    Summable fun k : ℤ ↦ ‖(u k).ofLp j * fourierBasis k x‖ := by
  have hu0 := hu.mono_rho hρ
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) hu0.1
  rw [norm_mul, norm_fourierBasis, mul_one]
  simpa [wienerTerm_def] using norm_ofLp_le (u k) j

private lemma evalModeSeqR_periodic (u : ModeSeq) (j : Fin 5) (x : ℝ) :
    evalModeSeqR u j (x + 2 * Real.pi) = evalModeSeqR u j x := by
  simp only [evalModeSeqR, evalModeSeqC, fourierBasis_periodic]

private lemma evalModeSeqC_eq_real {u : ModeSeq} (hu_conj : IsConjSymm u) (j : Fin 5) (x : ℝ) :
    (evalModeSeqR u j x : ℂ) = evalModeSeqC u j x := by
  have hconj : star (evalModeSeqC u j x) = evalModeSeqC u j x := by
    dsimp [evalModeSeqC]
    change Complex.conjCLE (∑' k : ℤ, (u k).ofLp j * fourierBasis k x) = _
    rw [Complex.conjCLE.map_tsum, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.neg_apply, Complex.conjCLE_apply, map_mul, ← Complex.star_def,
      fourierBasis_neg_conj]
    have huk : star ((u (-k)).ofLp j) = (u k).ofLp j := by
      simpa using congrArg (fun w ↦ w.ofLp j) (hu_conj k)
    rw [huk]
  exact Complex.conj_eq_iff_re.mp hconj

private def modeDx (u : ModeSeq) : ModeSeq :=
  fun k ↦ (Complex.I * (k : ℂ)) • u k

private lemma isConjSymm_modeDx {u : ModeSeq} (hu : IsConjSymm u) :
    IsConjSymm (modeDx u) := fun k ↦ by
  ext j
  have huj : star ((u (-k)).ofLp j) = (u k).ofLp j := by
    simpa using congrArg (fun w ↦ w.ofLp j) (hu k)
  simp [modeDx, huj]

private lemma wienerBounded_modeDx {ρ ρ' R : ℝ} (_hρ0 : 0 ≤ ρ) (hρ : ρ < ρ')
    {u : ModeSeq} (hu : IsWienerBounded ρ' R u) :
    IsWienerBounded ρ (R / (ρ' - ρ)) (modeDx u) := by
  have hδ : 0 < ρ' - ρ := sub_pos.mpr hρ
  have hle : ∀ k : ℤ, wienerTerm ρ (modeDx u) k ≤ wienerTerm ρ' u k / (ρ' - ρ) := fun k ↦ by
    simp only [wienerTerm_def, modeDx, norm_smul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_intCast]
    have h1 := abs_pow_mul_exp_neg_le hδ 1 (k : ℝ)
    rw [pow_one, Nat.factorial_one, Nat.cast_one, pow_one] at h1
    calc
      Real.exp (ρ * |(k : ℝ)|) * (|(k : ℝ)| * ‖u k‖)
        = (|(k : ℝ)| * Real.exp (-(ρ' - ρ) * |(k : ℝ)|)) *
            (Real.exp (ρ' * |(k : ℝ)|) * ‖u k‖) := by
          have hexp : Real.exp (ρ * |(k : ℝ)|) =
              Real.exp (-(ρ' - ρ) * |(k : ℝ)|) * Real.exp (ρ' * |(k : ℝ)|) := by
            rw [← Real.exp_add]; congr 1; ring
          rw [hexp]; ring
      _ ≤ (1 / (ρ' - ρ)) * (Real.exp (ρ' * |(k : ℝ)|) * ‖u k‖) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = (Real.exp (ρ' * |(k : ℝ)|) * ‖u k‖) / (ρ' - ρ) := by ring
  have hs := Summable.of_nonneg_of_le (fun _ ↦ wienerTerm_nonneg _ _ _)
    hle (hu.1.div_const _)
  exact ⟨hs, (hs.tsum_le_tsum hle (hu.1.div_const _)).trans
    (tsum_div_const.trans_le (div_le_div_of_nonneg_right hu.2 hδ.le))⟩

private lemma wienerBounded_linOp {τ ρ ρ' R : ℝ} (hτ : 0 < τ) (_hρ0 : 0 ≤ ρ) (hρ : ρ < ρ')
    {u : ModeSeq} (hu : IsWienerBounded ρ' R u) :
    IsWienerBounded ρ
      (25 * max (Real.sqrt τ)⁻¹ ((Real.sqrt τ)⁻¹ ^ 2) * (1 / (ρ' - ρ) + 1) * R)
      (fun k ↦ linOp τ k (u k)) := by
  let σ : ℝ := (Real.sqrt τ)⁻¹
  have hσ : 0 < σ := inv_pos.mpr (Real.sqrt_pos.mpr hτ)
  let M_σ : ℝ := max σ (σ ^ 2)
  have hM_σ : 0 < M_σ := lt_of_lt_of_le hσ (le_max_left _ _)
  have hnorm_lin : ∀ k : ℤ, ‖linOp τ k (u k)‖ ≤ 25 * M_σ * (|(k : ℝ)| + 1) * ‖u k‖ := fun k ↦ by
    have hcomp : ∀ i : Fin 5,
        ‖(linOp τ k (u k)).ofLp i‖ ≤ 5 * M_σ * (|(k : ℝ)| + 1) * ‖u k‖ := fun i ↦ by
      rw [linOp_ofLp]
      calc
        ‖∑ j : Fin 5, kawaharaRescaledMat τ k i j * (u k).ofLp j‖
          ≤ ∑ j : Fin 5, ‖kawaharaRescaledMat τ k i j * (u k).ofLp j‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin 5, (M_σ * (|(k : ℝ)| + 1) * ‖u k‖) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            rw [norm_mul]
            exact mul_le_mul (kawaharaRescaledMat_entry_norm_le hτ k i j)
              (norm_ofLp_le (u k) j) (norm_nonneg _) (by positivity)
        _ = 5 * M_σ * (|(k : ℝ)| + 1) * ‖u k‖ := by rw [Fin.sum_univ_five]; ring
    have hB : 0 ≤ 5 * M_σ * (|(k : ℝ)| + 1) * ‖u k‖ := by positivity
    have hsq : ‖linOp τ k (u k)‖ ^ 2 ≤ (25 * M_σ * (|(k : ℝ)| + 1) * ‖u k‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hle : ∑ i : Fin 5, ‖(linOp τ k (u k)).ofLp i‖ ^ 2 ≤
          ∑ _ : Fin 5, (5 * M_σ * (|(k : ℝ)| + 1) * ‖u k‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp i) 2
      refine hle.trans ?_
      rw [Fin.sum_univ_five]
      nlinarith
    nlinarith [norm_nonneg (linOp τ k (u k)), hB]
  let δ := ρ' - ρ
  have hδ : 0 < δ := sub_pos.mpr hρ
  let C_fac : ℝ := 25 * M_σ * (1 / δ + 1)
  have hle : ∀ k : ℤ, wienerTerm ρ (fun m ↦ linOp τ m (u m)) k ≤
      C_fac * wienerTerm ρ' u k := fun k ↦ by
    have hk_exp : (|(k : ℝ)| + 1) * Real.exp (-δ * |(k : ℝ)|) ≤ 1 / δ + 1 := by
      have h1 := abs_pow_mul_exp_neg_le hδ 1 (k : ℝ)
      rw [pow_one, Nat.factorial_one, Nat.cast_one, pow_one] at h1
      have h2 : Real.exp (-δ * |(k : ℝ)|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (k : ℝ)])
      linarith
    calc
      Real.exp (ρ * |(k : ℝ)|) * ‖linOp τ k (u k)‖
        ≤ Real.exp (ρ * |(k : ℝ)|) * (25 * M_σ * (|(k : ℝ)| + 1) * ‖u k‖) :=
          mul_le_mul_of_nonneg_left (hnorm_lin k) (Real.exp_nonneg _)
      _ = 25 * M_σ * ((|(k : ℝ)| + 1) * Real.exp (-δ * |(k : ℝ)|)) * wienerTerm ρ' u k := by
          simp only [wienerTerm_def, δ]
          rw [show Real.exp (ρ * |(k : ℝ)|) =
              Real.exp (-(ρ' - ρ) * |(k : ℝ)|) * Real.exp (ρ' * |(k : ℝ)|) by
            rw [← Real.exp_add]; congr 1; ring]
          ring
      _ ≤ C_fac * wienerTerm ρ' u k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hk_exp (by positivity))
            (wienerTerm_nonneg _ _ _)
  have hs := Summable.of_nonneg_of_le (fun _ ↦ wienerTerm_nonneg _ _ _)
    hle (hu.1.mul_left C_fac)
  exact ⟨hs, (hs.tsum_le_tsum hle (hu.1.mul_left C_fac)).trans
    (tsum_mul_left.trans_le (mul_le_mul_of_nonneg_left hu.2 (by positivity)))⟩

private lemma summable_conv_of_wiener0 {ρ : ℝ} (hρ : 0 ≤ ρ) {R₁ R₂ : ℝ} {u v : ModeSeq}
    (hu : IsWienerBounded ρ R₁ u) (hv : IsWienerBounded ρ R₂ v) (k : ℤ) :
    Summable fun m : ℤ ↦ ‖(u m).ofLp 0 * (v (k - m)).ofLp 0‖ := by
  have h0u := hu.mono_rho hρ
  have h0v := hv.mono_rho hρ
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
    (h0u.1.mul_right (max R₂ 0))
  rw [norm_mul]
  have hm1 : ‖(u m).ofLp 0‖ ≤ wienerTerm 0 u m := by
    simpa [wienerTerm_def] using norm_ofLp_le (u m) 0
  have hm2 : ‖(v (k - m)).ofLp 0‖ ≤ max R₂ 0 := by
    refine (norm_ofLp_le _ 0).trans ?_
    have hle : ‖v (k - m)‖ ≤ R₂ := by simpa using h0v.norm_le (k - m)
    exact hle.trans (le_max_left _ _)
  exact mul_le_mul hm1 hm2 (norm_nonneg _) (wienerTerm_nonneg _ _ _)

private lemma evalModeSeqC_quadMode_zero {ρ R : ℝ} (hρ : 0 < ρ) {u : ModeSeq}
    (hu : IsWienerBounded ρ R u) (x : ℝ) :
    evalModeSeqC (quadMode u u) 0 x =
      -(evalModeSeqC u 0 x * evalModeSeqC (modeDx u) 0 x) := by
  have hρ0 : 0 ≤ ρ := hρ.le
  have hs_u := summable_mode_fourier hρ0 hu 0 x
  have hd_bnd : IsWienerBounded (ρ / 2) (R / (ρ - ρ / 2)) (modeDx u) :=
    wienerBounded_modeDx (half_pos hρ).le (half_lt_self hρ) hu
  have hs_du := summable_mode_fourier (half_pos hρ).le hd_bnd 0 x
  let f : ℤ → ℂ := fun m ↦ (u m).ofLp 0 * fourierBasis m x
  let g : ℤ → ℂ := fun n ↦ (u n).ofLp 0 * fourierBasis n x
  let gd : ℤ → ℂ := fun n ↦ (modeDx u n).ofLp 0 * fourierBasis n x
  let e : ℤ × ℤ ≃ ℤ × ℤ :=
    { toFun := fun q ↦ (q.1 + q.2, q.1)
      invFun := fun p ↦ (p.2, p.1 - p.2)
      left_inv := fun ⟨m, n⟩ ↦ by simp
      right_inv := fun ⟨k, m⟩ ↦ by simp }
  have hconv_prod : Summable fun p : ℤ × ℤ ↦
      -(Complex.I * ((p.1 + p.2 : ℤ) : ℂ) / 2) * (f p.1 * g p.2) := by
    have hsplit : ∀ p : ℤ × ℤ,
        -(Complex.I * ((p.1 + p.2 : ℤ) : ℂ) / 2) * (f p.1 * g p.2) =
          -(1 / 2 : ℂ) * (gd p.1 * g p.2) + -(1 / 2 : ℂ) * (f p.1 * gd p.2) := fun ⟨m, n⟩ ↦ by
      dsimp [f, g, gd, modeDx]; push_cast; ring
    have hs1 := (summable_mul_of_summable_norm hs_du hs_u).mul_left (-(1 / 2 : ℂ))
    have hs2 := (summable_mul_of_summable_norm hs_u hs_du).mul_left (-(1 / 2 : ℂ))
    exact (hs1.add hs2).congr fun p ↦ (hsplit p).symm
  have hshear_sum : Summable fun p : ℤ × ℤ ↦
      -(Complex.I * (p.1 : ℂ) / 2) *
        ((u p.2).ofLp 0 * (u (p.1 - p.2)).ofLp 0) * fourierBasis p.1 x := by
    have heq : (fun p : ℤ × ℤ ↦
        -(Complex.I * (p.1 : ℂ) / 2) *
          ((u p.2).ofLp 0 * (u (p.1 - p.2)).ofLp 0) * fourierBasis p.1 x) =
        (fun q : ℤ × ℤ ↦
          -(Complex.I * ((q.1 + q.2 : ℤ) : ℂ) / 2) * (f q.1 * g q.2)) ∘ e.symm := by
      ext ⟨k, m⟩
      simp only [Function.comp_apply, e, Equiv.coe_fn_symm_mk, f, g]
      rw [show (m + (k - m) : ℤ) = k by omega,
        show ((u m).ofLp 0 * fourierBasis m x) * ((u (k - m)).ofLp 0 * fourierBasis (k - m) x) =
          ((u m).ofLp 0 * (u (k - m)).ofLp 0) * (fourierBasis m x * fourierBasis (k - m) x) by ring,
        fourierBasis_add_freq]
      ring
    rw [heq]
    exact e.symm.summable_iff.mpr hconv_prod
  calc
    evalModeSeqC (quadMode u u) 0 x
      = ∑' k : ℤ, (-(Complex.I * (k : ℂ) / 2) *
          ∑' m : ℤ, (u m).ofLp 0 * (u (k - m)).ofLp 0) * fourierBasis k x := by
          simp [evalModeSeqC]
    _ = ∑' k : ℤ, ∑' m : ℤ,
          -(Complex.I * (k : ℂ) / 2) *
            ((u m).ofLp 0 * (u (k - m)).ofLp 0) * fourierBasis k x := by
          refine tsum_congr fun k ↦ ?_
          rw [← tsum_mul_left, ← tsum_mul_right]
    _ = ∑' p : ℤ × ℤ,
          -(Complex.I * (p.1 : ℂ) / 2) *
            ((u p.2).ofLp 0 * (u (p.1 - p.2)).ofLp 0) * fourierBasis p.1 x :=
          hshear_sum.tsum_prod.symm
    _ = ∑' q : ℤ × ℤ,
          -(Complex.I * ((q.1 + q.2 : ℤ) : ℂ) / 2) * (f q.1 * g q.2) := by
          rw [← e.tsum_eq]
          refine tsum_congr fun ⟨m, n⟩ ↦ ?_
          simp only [e, Equiv.coe_fn_mk, f, g]
          rw [show (m + n - m : ℤ) = n by omega,
            show ((u m).ofLp 0 * fourierBasis m x) * ((u n).ofLp 0 * fourierBasis n x) =
              ((u m).ofLp 0 * (u n).ofLp 0) * (fourierBasis m x * fourierBasis n x) by ring,
            show fourierBasis m x * fourierBasis n x = fourierBasis (m + n) x by
              simpa using fourierBasis_add_freq (m + n) m x]
          ring
    _ = -(1 / 2 : ℂ) * (∑' q : ℤ × ℤ, gd q.1 * g q.2) +
          -(1 / 2 : ℂ) * (∑' q : ℤ × ℤ, f q.1 * gd q.2) := by
          have hs1 := summable_mul_of_summable_norm hs_du hs_u
          have hs2 := summable_mul_of_summable_norm hs_u hs_du
          have hsplit : (fun q : ℤ × ℤ ↦
              -(Complex.I * ((q.1 + q.2 : ℤ) : ℂ) / 2) * (f q.1 * g q.2)) =
              fun q : ℤ × ℤ ↦ -(1 / 2 : ℂ) * (gd q.1 * g q.2) +
                -(1 / 2 : ℂ) * (f q.1 * gd q.2) := by
            ext ⟨m, n⟩; dsimp [f, g, gd, modeDx]; push_cast; ring
          rw [hsplit, (hs1.mul_left _).tsum_add (hs2.mul_left _), tsum_mul_left, tsum_mul_left]
    _ = -(evalModeSeqC u 0 x * evalModeSeqC (modeDx u) 0 x) := by
          rw [← tsum_mul_tsum_of_summable_norm hs_du hs_u,
            ← tsum_mul_tsum_of_summable_norm hs_u hs_du]
          dsimp [evalModeSeqC, f, g, gd]; ring

private lemma hasDerivAt_quadMode_of_wiener {T ρ₁ R₁ R₂ : ℝ} (hρ₁ : 0 < ρ₁)
    (hR₁ : 0 ≤ R₁) (_hR₂ : 0 ≤ R₂) {u v u' v' : ℝ → ModeSeq}
    (hu_bnd : ∀ t ∈ Set.Ioo (-T) T, IsWienerBounded ρ₁ R₁ (u t))
    (hv_bnd : ∀ t ∈ Set.Ioo (-T) T, IsWienerBounded ρ₁ R₂ (v t))
    (hu'_bnd : ∀ t ∈ Set.Ioo (-T) T, IsWienerBounded (ρ₁ / 2) R₁ (u' t))
    (hv'_bnd : ∀ t ∈ Set.Ioo (-T) T, IsWienerBounded (ρ₁ / 2) R₂ (v' t))
    (hu_d : ∀ t ∈ Set.Ioo (-T) T, ∀ k : ℤ, HasDerivAt (fun s ↦ u s k) (u' t k) t)
    (hv_d : ∀ t ∈ Set.Ioo (-T) T, ∀ k : ℤ, HasDerivAt (fun s ↦ v s k) (v' t k) t)
    {t : ℝ} (ht : t ∈ Set.Ioo (-T) T) (k : ℤ) :
    HasDerivAt (fun s ↦ quadMode (u s) (v s) k)
      (quadMode (u' t) (v t) k + quadMode (u t) (v' t) k) t := by
  let δ := ρ₁ / 2
  have hδ : 0 < δ := half_pos hρ₁
  have hδ_le : δ ≤ ρ₁ := (half_lt_self hρ₁).le
  let maj : ℤ → ℝ := fun m ↦ (R₁ * R₂ + R₁ * R₂) * Real.exp (-δ * |(m : ℝ)|)
  have hmaj_sum : Summable maj := (summable_exp_neg_abs hδ).mul_left _
  let proj0 : ModeVec →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun w ↦ w.ofLp 0
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun r w ↦ by simp [Complex.real_smul] }
      cont := PiLp.continuous_apply 2 _ 0 }
  have hterm_d : ∀ (m : ℤ), ∀ s ∈ Set.Ioo (-T) T,
      HasDerivAt (fun r ↦ (u r m).ofLp 0 * (v r (k - m)).ofLp 0)
        ((u' s m).ofLp 0 * (v s (k - m)).ofLp 0 + (u s m).ofLp 0 * (v' s (k - m)).ofLp 0) s :=
    fun m s hs ↦
      (proj0.hasFDerivAt.comp_hasDerivAt s (hu_d s hs m)).mul
        (proj0.hasFDerivAt.comp_hasDerivAt s (hv_d s hs (k - m)))
  have hterm_le : ∀ (m : ℤ), ∀ s ∈ Set.Ioo (-T) T,
      ‖(u' s m).ofLp 0 * (v s (k - m)).ofLp 0 + (u s m).ofLp 0 * (v' s (k - m)).ofLp 0‖ ≤
        maj m := by
    intro m s hs
    have h1 : ‖(u' s m).ofLp 0 * (v s (k - m)).ofLp 0‖ ≤
        R₁ * R₂ * Real.exp (-δ * |(m : ℝ)|) := by
      rw [norm_mul]
      have ha := (norm_ofLp_le _ 0).trans ((hu'_bnd s hs).norm_le m)
      have hb : ‖(v s (k - m)).ofLp 0‖ ≤ R₂ := by
        simpa using (norm_ofLp_le _ 0).trans (((hv_bnd s hs).mono_rho hρ₁.le).norm_le (k - m))
      exact (mul_le_mul ha hb (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have h2 : ‖(u s m).ofLp 0 * (v' s (k - m)).ofLp 0‖ ≤
        R₁ * R₂ * Real.exp (-δ * |(m : ℝ)|) := by
      rw [norm_mul]
      have ha := (norm_ofLp_le _ 0).trans (((hu_bnd s hs).mono_rho hδ_le).norm_le m)
      have hb : ‖(v' s (k - m)).ofLp 0‖ ≤ R₂ := by
        simpa using (norm_ofLp_le _ 0).trans (((hv'_bnd s hs).mono_rho hδ.le).norm_le (k - m))
      exact (mul_le_mul ha hb (norm_nonneg _) (by positivity)).trans_eq (by ring)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [maj]; ring))
  have hs0 : Summable fun m : ℤ ↦ (u t m).ofLp 0 * (v t (k - m)).ofLp 0 :=
    (summable_conv_of_wiener0 hρ₁.le (hu_bnd t ht) (hv_bnd t ht) k).of_norm
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hmaj_sum isOpen_Ioo isPreconnected_Ioo
    hterm_d hterm_le ht hs0 ht
  have hs_d1 : Summable fun m : ℤ ↦ (u' t m).ofLp 0 * (v t (k - m)).ofLp 0 :=
    (summable_conv_of_wiener0 hδ.le (hu'_bnd t ht) ((hv_bnd t ht).mono_rho hδ_le) k).of_norm
  have hs_d2 : Summable fun m : ℤ ↦ (u t m).ofLp 0 * (v' t (k - m)).ofLp 0 :=
    (summable_conv_of_wiener0 hδ.le ((hu_bnd t ht).mono_rho hδ_le) (hv'_bnd t ht) k).of_norm
  rw [hs_d1.tsum_add hs_d2] at hd_tsum
  have hd_mul := hd_tsum.const_mul (-(Complex.I * (k : ℂ) / 2))
  let e0CLM : ℂ →L[ℝ] ModeVec :=
    { toLinearMap :=
        { toFun := e0Vec
          map_add' := fun a b ↦ by ext j; by_cases hj : j = 0 <;> simp [hj]
          map_smul' := fun r a ↦ by ext j; by_cases hj : j = 0 <;> simp [hj, Complex.real_smul] }
      cont := continuous_e0Vec }
  refine (e0CLM.hasFDerivAt.comp_hasDerivAt t hd_mul).congr_deriv ?_
  ext j; by_cases hj : j = 0
  · subst hj; simp [e0CLM, quadMode_ofLp_zero, mul_add]
  · simp [e0CLM, hj]

private inductive ModeExpr : Type
  | base : ModeExpr
  | add : ModeExpr → ModeExpr → ModeExpr
  | dx : ModeExpr → ModeExpr
  | lin : ModeExpr → ModeExpr
  | quad : ModeExpr → ModeExpr → ModeExpr

private def evalExpr (τ : ℝ) (w : ℝ → ModeSeq) : ModeExpr → ℝ → ModeSeq
  | .base => w
  | .add A B => fun t ↦ evalExpr τ w A t + evalExpr τ w B t
  | .dx A => fun t ↦ modeDx (evalExpr τ w A t)
  | .lin A => fun t k ↦ linOp τ k (evalExpr τ w A t k)
  | .quad A B => fun t ↦ quadMode (evalExpr τ w A t) (evalExpr τ w B t)

private def derivDtExpr : ModeExpr → ModeExpr
  | .base => .add (.lin .base) (.quad .base .base)
  | .add A B => .add (derivDtExpr A) (derivDtExpr B)
  | .dx A => .dx (derivDtExpr A)
  | .lin A => .lin (derivDtExpr A)
  | .quad A B => .add (.quad (derivDtExpr A) B) (.quad A (derivDtExpr B))

private lemma modeExpr_wiener_bnd {T ρ R τ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hR : 0 ≤ R)
    {w : ℝ → ModeSeq} (hw_bnd : ∀ t ∈ Set.Ioo (-T) T, IsWienerBounded ρ R (w t)) :
    ∀ (e : ModeExpr) (δ : ℝ), 0 < δ → δ < ρ →
      ∃ C ≥ 0, ∀ t ∈ Set.Ioo (-T) T, IsWienerBounded (ρ - δ) C (evalExpr τ w e t)
  | .base, δ, hδ, hδρ =>
    ⟨R, hR, fun t ht ↦ (hw_bnd t ht).mono_rho (by linarith)⟩
  | .add A B, δ, hδ, hδρ => by
    obtain ⟨C₁, hC₁, hA⟩ := modeExpr_wiener_bnd hτ hρ hR hw_bnd A δ hδ hδρ
    obtain ⟨C₂, hC₂, hB⟩ := modeExpr_wiener_bnd hτ hρ hR hw_bnd B δ hδ hδρ
    exact ⟨C₁ + C₂, by positivity, fun t ht ↦ (hA t ht).add (hB t ht)⟩
  | .dx A, δ, hδ, hδρ => by
    obtain ⟨C, hC, hA⟩ := modeExpr_wiener_bnd hτ hρ hR hw_bnd A (δ / 2) (half_pos hδ) (by linarith)
    refine ⟨C / ((ρ - δ / 2) - (ρ - δ)), div_nonneg hC (by linarith), fun t ht ↦ ?_⟩
    exact wienerBounded_modeDx (by linarith) (by linarith) (hA t ht)
  | .lin A, δ, hδ, hδρ => by
    obtain ⟨C, hC, hA⟩ := modeExpr_wiener_bnd hτ hρ hR hw_bnd A (δ / 2) (half_pos hδ) (by linarith)
    have hσ : 0 < (Real.sqrt τ)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hτ)
    refine ⟨25 * max (Real.sqrt τ)⁻¹ ((Real.sqrt τ)⁻¹ ^ 2) *
      (1 / ((ρ - δ / 2) - (ρ - δ)) + 1) * C, ?_, fun t ht ↦ ?_⟩
    · exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (le_trans hσ.le (le_max_left _ _)))
        (add_nonneg (div_nonneg zero_le_one (by linarith)) zero_le_one)) hC
    · exact wienerBounded_linOp hτ (by linarith) (by linarith) (hA t ht)
  | .quad A B, δ, hδ, hδρ => by
    obtain ⟨C₁, hC₁, hA⟩ :=
      modeExpr_wiener_bnd hτ hρ hR hw_bnd A (δ / 2) (half_pos hδ) (by linarith)
    obtain ⟨C₂, hC₂, hB⟩ :=
      modeExpr_wiener_bnd hτ hρ hR hw_bnd B (δ / 2) (half_pos hδ) (by linarith)
    refine ⟨C₁ * C₂ / ((ρ - δ / 2) - (ρ - δ)),
      div_nonneg (mul_nonneg hC₁ hC₂) (by linarith), fun t ht ↦ ?_⟩
    exact isWienerBounded_quadMode (by linarith) (by linarith) hC₂ (hA t ht) (hB t ht)

private lemma modeExpr_hasDerivAt {T ρ R τ : ℝ} (hτ : 0 < τ) (hρ : 0 < ρ) (hR : 0 ≤ R)
    {w : ℝ → ModeSeq} (hw_bnd : ∀ t ∈ Set.Ioo (-T) T, IsWienerBounded ρ R (w t))
    (hw_ode : ∀ t ∈ Set.Ioo (-T) T, ∀ k : ℤ,
      HasDerivAt (fun s ↦ w s k) (linOp τ k (w t k) + quadMode (w t) (w t) k) t) :
    ∀ (e : ModeExpr), ∀ t ∈ Set.Ioo (-T) T, ∀ k : ℤ,
      HasDerivAt (fun s ↦ evalExpr τ w e s k) (evalExpr τ w (derivDtExpr e) t k) t
  | .base, t, ht, k => hw_ode t ht k
  | .add A B, t, ht, k =>
    (modeExpr_hasDerivAt hτ hρ hR hw_bnd hw_ode A t ht k).add
      (modeExpr_hasDerivAt hτ hρ hR hw_bnd hw_ode B t ht k)
  | .dx A, t, ht, k => by
    let smulCLM : ModeVec →L[ℝ] ModeVec :=
      ((Complex.I * (k : ℂ)) • ContinuousLinearMap.id ℂ ModeVec).restrictScalars ℝ
    exact smulCLM.hasFDerivAt.comp_hasDerivAt t
      (modeExpr_hasDerivAt hτ hρ hR hw_bnd hw_ode A t ht k)
  | .lin A, t, ht, k =>
    ((linOp τ k).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t
      (modeExpr_hasDerivAt hτ hρ hR hw_bnd hw_ode A t ht k)
  | .quad A B, t, ht, k => by
    obtain ⟨C₁, hC₁, hA⟩ :=
      modeExpr_wiener_bnd hτ hρ hR hw_bnd A (ρ / 3) (by positivity) (by linarith)
    obtain ⟨C₂, hC₂, hB⟩ :=
      modeExpr_wiener_bnd hτ hρ hR hw_bnd B (ρ / 3) (by positivity) (by linarith)
    obtain ⟨D₁, hD₁, hdA⟩ := modeExpr_wiener_bnd hτ hρ hR hw_bnd (derivDtExpr A)
      (2 * ρ / 3) (by positivity) (by linarith)
    obtain ⟨D₂, hD₂, hdB⟩ := modeExpr_wiener_bnd hτ hρ hR hw_bnd (derivDtExpr B)
      (2 * ρ / 3) (by positivity) (by linarith)
    have hρ1 : 0 < 2 * ρ / 3 := by positivity
    have hhalf : (2 * ρ / 3) / 2 = ρ - 2 * ρ / 3 := by ring
    exact hasDerivAt_quadMode_of_wiener hρ1 (le_trans hC₁ (le_max_left C₁ D₁))
      (le_trans hC₂ (le_max_left C₂ D₂))
      (fun s hs ↦ by
        simpa [show ρ - ρ / 3 = 2 * ρ / 3 by ring] using
          (hA s hs).mono_bound (le_max_left C₁ D₁))
      (fun s hs ↦ by
        simpa [show ρ - ρ / 3 = 2 * ρ / 3 by ring] using
          (hB s hs).mono_bound (le_max_left C₂ D₂))
      (fun s hs ↦ by rw [hhalf]; exact (hdA s hs).mono_bound (le_max_right C₁ D₁))
      (fun s hs ↦ by rw [hhalf]; exact (hdB s hs).mono_bound (le_max_right C₂ D₂))
      (modeExpr_hasDerivAt hτ hρ hR hw_bnd hw_ode A)
      (modeExpr_hasDerivAt hτ hρ hR hw_bnd hw_ode B) ht k

private lemma continuousOn_evalModeSeqR {T ρ C : ℝ} (hρ : 0 < ρ)
    {u : ℝ → ModeSeq}
    (hu_bnd : ∀ t ∈ Set.Ioo (-T) T, IsWienerBounded ρ C (u t))
    (hu_cont : ∀ t ∈ Set.Ioo (-T) T, ∀ k : ℤ, ContinuousAt (fun s ↦ u s k) t)
    (j : Fin 5) :
    ContinuousOn (fun p : ℝ × ℝ ↦ evalModeSeqR (u p.1) j p.2)
      (Set.Ioo (-T) T ×ˢ Set.univ) := by
  have hc_sum : ContinuousOn (fun p : ℝ × ℝ ↦ evalModeSeqC (u p.1) j p.2)
      (Set.Ioo (-T) T ×ˢ Set.univ) := by
    refine continuousOn_tsum (fun k ↦ ?_) ((summable_exp_neg_abs hρ).mul_left C)
      (fun k p hp ↦ ?_)
    · have h1 : ContinuousOn (fun p : ℝ × ℝ ↦ (u p.1 k).ofLp j)
          (Set.Ioo (-T) T ×ˢ Set.univ) := by
        have ht_on : ContinuousOn (fun s : ℝ ↦ (u s k).ofLp j) (Set.Ioo (-T) T) :=
          isOpen_Ioo.continuousOn_iff.mpr fun s hs ↦
            ((PiLp.continuous_apply 2 _ j).continuousAt.comp (hu_cont s hs k))
        exact ht_on.comp continuousOn_fst fun p hp ↦ hp.1
      have h2 : Continuous fun p : ℝ × ℝ ↦ fourierBasis k p.2 :=
        (Differentiable.continuous fun x ↦ (hasDerivAt_fourierBasis k x).differentiableAt).comp
          continuous_snd
      exact h1.mul h2.continuousOn
    · rw [norm_mul, norm_fourierBasis, mul_one]
      exact (norm_ofLp_le _ j).trans ((hu_bnd p.1 hp.1).norm_le k)
  exact Complex.continuous_re.comp_continuousOn hc_sum

private lemma hasDerivAt_evalModeSeqC_dt {T ρ C : ℝ} (hρ : 0 < ρ)
    {u u' : ℝ → ModeSeq}
    (hu_bnd : ∀ t ∈ Set.Ioo (-T) T, IsWienerBounded ρ C (u t))
    (hu'_bnd : ∀ t ∈ Set.Ioo (-T) T, IsWienerBounded ρ C (u' t))
    (hu_d : ∀ t ∈ Set.Ioo (-T) T, ∀ k : ℤ, HasDerivAt (fun s ↦ u s k) (u' t k) t)
    (j : Fin 5) {t : ℝ} (ht : t ∈ Set.Ioo (-T) T) (x : ℝ) :
    HasDerivAt (fun s ↦ evalModeSeqC (u s) j x) (evalModeSeqC (u' t) j x) t := by
  let maj : ℤ → ℝ := fun k ↦ C * Real.exp (-ρ * |(k : ℝ)|)
  have hmaj : Summable maj := (summable_exp_neg_abs hρ).mul_left C
  let proj : ModeVec →L[ℝ] ℂ :=
    { toLinearMap :=
        { toFun := fun w ↦ w.ofLp j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun r w ↦ by simp [Complex.real_smul] }
      cont := PiLp.continuous_apply 2 _ j }
  have hterm_d : ∀ (k : ℤ), ∀ s ∈ Set.Ioo (-T) T,
      HasDerivAt (fun r ↦ (u r k).ofLp j * fourierBasis k x)
        ((u' s k).ofLp j * fourierBasis k x) s := fun k s hs ↦
    (proj.hasFDerivAt.comp_hasDerivAt s (hu_d s hs k)).mul_const (fourierBasis k x)
  have hterm_le : ∀ (k : ℤ), ∀ s ∈ Set.Ioo (-T) T,
      ‖(u' s k).ofLp j * fourierBasis k x‖ ≤ maj k := fun k s hs ↦ by
    rw [norm_mul, norm_fourierBasis, mul_one]
    exact (norm_ofLp_le _ j).trans ((hu'_bnd s hs).norm_le k)
  have hs0 := (summable_mode_fourier hρ.le (hu_bnd t ht) j x).of_norm
  exact hasDerivAt_tsum_of_isPreconnected hmaj isOpen_Ioo isPreconnected_Ioo
    hterm_d hterm_le ht hs0 ht

private lemma hasDerivAt_evalModeSeqC_dx {ρ C : ℝ} (hρ : 0 < ρ) {u : ModeSeq}
    (hu : IsWienerBounded ρ C u) (j : Fin 5) (x : ℝ) :
    HasDerivAt (fun y ↦ evalModeSeqC u j y) (evalModeSeqC (modeDx u) j x) x := by
  have hd_bnd := wienerBounded_modeDx (half_pos hρ).le (half_lt_self hρ) hu
  let C' := C / (ρ - ρ / 2)
  let maj : ℤ → ℝ := fun k ↦ C' * Real.exp (-(ρ / 2) * |(k : ℝ)|)
  have hmaj : Summable maj := (summable_exp_neg_abs (half_pos hρ)).mul_left C'
  have hterm_d : ∀ (k : ℤ) (y : ℝ),
      HasDerivAt (fun z ↦ (u k).ofLp j * fourierBasis k z)
        ((modeDx u k).ofLp j * fourierBasis k y) y := fun k y ↦ by
    have hd := (hasDerivAt_fourierBasis k y).const_mul ((u k).ofLp j)
    refine hd.congr_deriv ?_
    simp [modeDx]; ring
  have hterm_le : ∀ (k : ℤ) (y : ℝ),
      ‖(modeDx u k).ofLp j * fourierBasis k y‖ ≤ maj k := fun k y ↦ by
    rw [norm_mul, norm_fourierBasis, mul_one]
    exact (norm_ofLp_le _ j).trans (hd_bnd.norm_le k)
  have hs0 := (summable_mode_fourier hρ.le hu j x).of_norm
  exact hasDerivAt_tsum hmaj hterm_d hterm_le hs0 x

private lemma evalModeSeqR_linOp_zero (τ : ℝ) (u : ModeSeq) (x : ℝ) :
    evalModeSeqR (fun k ↦ linOp τ k (u k)) 0 x =
      (Real.sqrt τ)⁻¹ * evalModeSeqR (modeDx u) 4 x := by
  have hc : evalModeSeqC (fun k ↦ linOp τ k (u k)) 0 x =
      (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) * evalModeSeqC (modeDx u) 4 x := by
    simp only [evalModeSeqC, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [linOp_ofLp_zero]
    simp only [modeDx, PiLp.smul_apply, smul_eq_mul]
    ring
  simpa [evalModeSeqR] using congrArg Complex.re hc

private lemma re_ofReal_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by simp

private lemma evalModeSeqC_congr_tsum (f : ℤ → ℂ) (g : ℤ → ℂ) (h : ∀ k : ℤ, f k = g k) :
    ∑' k : ℤ, f k = ∑' k : ℤ, g k := tsum_congr h

private lemma evalModeSeqR_linOp_one {τ ρ C : ℝ} (_hτ : 0 < τ) (hρ : 0 < ρ)
    {u : ModeSeq} (hu : IsWienerBounded ρ C u) (x : ℝ) :
    evalModeSeqR (fun k ↦ linOp τ k (u k)) 1 x =
      (Real.sqrt τ)⁻¹ ^ 2 *
        (evalModeSeqR (modeDx u) 1 x - evalModeSeqR (modeDx u) 3 x + evalModeSeqR u 4 x) := by
  have hd_bnd := wienerBounded_modeDx (half_pos hρ).le (half_lt_self hρ) hu
  have hs1 := (summable_mode_fourier (half_pos hρ).le hd_bnd 1 x).of_norm
  have hs3 := (summable_mode_fourier (half_pos hρ).le hd_bnd 3 x).of_norm
  have hs4 := (summable_mode_fourier hρ.le hu 4 x).of_norm
  have hc : evalModeSeqC (fun k ↦ linOp τ k (u k)) 1 x =
      ((((Real.sqrt τ)⁻¹ ^ 2 : ℝ) : ℂ)) *
        (evalModeSeqC (modeDx u) 1 x - evalModeSeqC (modeDx u) 3 x + evalModeSeqC u 4 x) := by
    simp only [evalModeSeqC]
    rw [← hs1.tsum_sub hs3, ← (hs1.sub hs3).tsum_add hs4, ← tsum_mul_left]
    refine evalModeSeqC_congr_tsum _ _ fun k ↦ ?_
    rw [linOp_ofLp_one]
    simp only [modeDx, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_pow]
    ring
  have hre := congrArg Complex.re hc
  rw [re_ofReal_mul] at hre
  simpa only [evalModeSeqR, Complex.add_re, Complex.sub_re] using hre

private lemma evalModeSeqR_linOp_two {τ ρ C : ℝ} (_hτ : 0 < τ) (hρ : 0 < ρ)
    {u : ModeSeq} (hu : IsWienerBounded ρ C u) (x : ℝ) :
    evalModeSeqR (fun k ↦ linOp τ k (u k)) 2 x =
      (Real.sqrt τ)⁻¹ ^ 2 * (evalModeSeqR (modeDx u) 2 x - evalModeSeqR u 3 x) := by
  have hd_bnd := wienerBounded_modeDx (half_pos hρ).le (half_lt_self hρ) hu
  have hs2 := (summable_mode_fourier (half_pos hρ).le hd_bnd 2 x).of_norm
  have hs3 := (summable_mode_fourier hρ.le hu 3 x).of_norm
  have hc : evalModeSeqC (fun k ↦ linOp τ k (u k)) 2 x =
      ((((Real.sqrt τ)⁻¹ ^ 2 : ℝ) : ℂ)) *
        (evalModeSeqC (modeDx u) 2 x - evalModeSeqC u 3 x) := by
    simp only [evalModeSeqC]
    rw [← hs2.tsum_sub hs3, ← tsum_mul_left]
    refine evalModeSeqC_congr_tsum _ _ fun k ↦ ?_
    rw [linOp_ofLp_two]
    simp only [modeDx, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_pow]
    ring
  have hre := congrArg Complex.re hc
  rw [re_ofReal_mul] at hre
  simpa only [evalModeSeqR, Complex.sub_re] using hre

private lemma evalModeSeqR_linOp_three {τ ρ C : ℝ} (_hτ : 0 < τ) (hρ : 0 < ρ)
    {u : ModeSeq} (hu : IsWienerBounded ρ C u) (x : ℝ) :
    evalModeSeqR (fun k ↦ linOp τ k (u k)) 3 x =
      (Real.sqrt τ)⁻¹ ^ 2 * (-evalModeSeqR (modeDx u) 1 x + evalModeSeqR u 2 x) := by
  have hd_bnd := wienerBounded_modeDx (half_pos hρ).le (half_lt_self hρ) hu
  have hs1 := (summable_mode_fourier (half_pos hρ).le hd_bnd 1 x).of_norm
  have hs2 := (summable_mode_fourier hρ.le hu 2 x).of_norm
  have hc : evalModeSeqC (fun k ↦ linOp τ k (u k)) 3 x =
      ((((Real.sqrt τ)⁻¹ ^ 2 : ℝ) : ℂ)) *
        (-evalModeSeqC (modeDx u) 1 x + evalModeSeqC u 2 x) := by
    simp only [evalModeSeqC]
    rw [← tsum_neg, ← hs1.neg.tsum_add hs2, ← tsum_mul_left]
    refine evalModeSeqC_congr_tsum _ _ fun k ↦ ?_
    rw [linOp_ofLp_three]
    simp only [modeDx, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_pow]
    ring
  have hre := congrArg Complex.re hc
  rw [re_ofReal_mul] at hre
  simpa only [evalModeSeqR, Complex.add_re, Complex.neg_re] using hre

private lemma evalModeSeqR_linOp_four {τ ρ C : ℝ} (_hτ : 0 < τ) (hρ : 0 < ρ)
    {u : ModeSeq} (hu : IsWienerBounded ρ C u) (x : ℝ) :
    evalModeSeqR (fun k ↦ linOp τ k (u k)) 4 x =
      (Real.sqrt τ)⁻¹ * evalModeSeqR (modeDx u) 0 x -
        (Real.sqrt τ)⁻¹ ^ 2 * evalModeSeqR u 1 x := by
  have hd_bnd := wienerBounded_modeDx (half_pos hρ).le (half_lt_self hρ) hu
  have hs0 := (summable_mode_fourier (half_pos hρ).le hd_bnd 0 x).of_norm
  have hs1 := (summable_mode_fourier hρ.le hu 1 x).of_norm
  have hc : evalModeSeqC (fun k ↦ linOp τ k (u k)) 4 x =
      (((Real.sqrt τ)⁻¹ : ℝ) : ℂ) * evalModeSeqC (modeDx u) 0 x -
        ((((Real.sqrt τ)⁻¹ ^ 2 : ℝ) : ℂ)) * evalModeSeqC u 1 x := by
    simp only [evalModeSeqC]
    rw [← tsum_mul_left, ← tsum_mul_left, ← (hs0.mul_left _).tsum_sub (hs1.mul_left _)]
    refine evalModeSeqC_congr_tsum _ _ fun k ↦ ?_
    rw [linOp_ofLp_four]
    simp only [modeDx, PiLp.smul_apply, smul_eq_mul, Complex.ofReal_pow]
    ring
  have hre := congrArg Complex.re hc
  simp only [Complex.sub_re, re_ofReal_mul] at hre
  exact hre

/-! ### Main $\tau$-uniform smooth periodic existence theorems -/

/-- Relaxation-parameter-uniform local smooth (`C^∞`) $2\pi$-periodic existence for the
five-component hyperbolic approximation to the Kawahara equation with quadratic Burgers flux
$f(q_0) = q_0^2 / 2$, for any initial data represented by an exponentially decaying
conjugate-symmetric Fourier series. -/
theorem exists_uniform_smooth_kawahara_hyperbolic_solution
    (q₀ : Fin 5 → ℝ → ℝ)
    (hAnalytic : ∃ (qHat₀ : Fin 5 → ℤ → ℂ) (M ρ₀ : ℝ),
      0 < M ∧ 0 < ρ₀ ∧
      (∀ j : Fin 5, ∀ k : ℤ, star (qHat₀ j (-k)) = qHat₀ j k) ∧
      (∀ j : Fin 5, ∀ k : ℤ, ‖qHat₀ j k‖ ≤ M * Real.exp (-ρ₀ * |(k : ℝ)|)) ∧
      (∀ j : Fin 5, ∀ x : ℝ,
        q₀ j x = ∑' k : ℤ, (qHat₀ j k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).re)) :
    ∃ T₀ > 0, ∀ τ : ℝ, 0 < τ →
      ∃ q : Fin 5 → ℝ → ℝ → ℝ,
        (∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ q j p.1 p.2)) ∧
        (∀ j : Fin 5, ∀ t x : ℝ, q j t (x + 2 * Real.pi) = q j t x) ∧
        (∀ j : Fin 5, ∀ x : ℝ, q j 0 x = q₀ j x) ∧
        (∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
          deriv (fun s ↦ q 0 s x) t +
            q 0 t x * deriv (fun y ↦ q 0 t y) x -
            deriv (fun y ↦ q 4 t y) x = 0) ∧
        (∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
          τ * deriv (fun s ↦ q 1 s x) t -
            deriv (fun y ↦ q 1 t y) x +
            deriv (fun y ↦ q 3 t y) x = q 4 t x) ∧
        (∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
          τ * deriv (fun s ↦ q 2 s x) t -
            deriv (fun y ↦ q 2 t y) x = -q 3 t x) ∧
        (∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
          τ * deriv (fun s ↦ q 3 s x) t +
            deriv (fun y ↦ q 1 t y) x = q 2 t x) ∧
        (∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
          τ * deriv (fun s ↦ q 4 s x) t -
            deriv (fun y ↦ q 0 t y) x = -q 1 t x) := by
  obtain ⟨qHat₀, M, ρ₀, hM, hρ₀, hConj, hDecay, hq₀_eq⟩ := hAnalytic
  obtain ⟨T_star, hT_star, ρ₁, hρ₁, hSol⟩ := exists_uniform_mode_solution hM hρ₀ hConj hDecay
  let T₀ : ℝ := T_star / 4
  refine ⟨T₀, by dsimp [T₀]; positivity, fun τ hτ ↦ ?_⟩
  obtain ⟨R_τ, hR_τ, w, hw0, hw_conj, hw_bnd, hw_ode⟩ := hSol τ hτ
  have hsqrt_pos : 0 < Real.sqrt τ := Real.sqrt_pos.mpr hτ
  have hsqrt_ne : Real.sqrt τ ≠ 0 := hsqrt_pos.ne'
  let evalCode : ModeExpr × Fin 5 → ℝ → ℝ → ℝ :=
    fun ⟨e, j⟩ t x ↦ evalModeSeqR (evalExpr τ w e t) j x
  let stepCode : ModeExpr × Fin 5 → (ModeExpr × Fin 5) × (ModeExpr × Fin 5) :=
    fun ⟨e, j⟩ ↦ ((derivDtExpr e, j), (.dx e, j))
  have hcont_code : ∀ c : ModeExpr × Fin 5,
      ContinuousOn (fun p : ℝ × ℝ ↦ evalCode c p.1 p.2)
        (Set.Ioo (-T_star) T_star ×ˢ Set.univ) := fun ⟨e, j⟩ ↦ by
    obtain ⟨C, _, hb⟩ := modeExpr_wiener_bnd hτ hρ₁ hR_τ.le hw_bnd e
      (ρ₁ / 2) (half_pos hρ₁) (half_lt_self hρ₁)
    exact continuousOn_evalModeSeqR (by linarith : 0 < ρ₁ - ρ₁ / 2) hb
      (fun t ht k ↦ (modeExpr_hasDerivAt hτ hρ₁ hR_τ.le hw_bnd hw_ode e t ht k).continuousAt) j
  have hdt_code : ∀ (c : ModeExpr × Fin 5), ∀ t ∈ Set.Ioo (-T_star) T_star, ∀ x : ℝ,
      HasDerivAt (fun s ↦ evalCode c s x) (evalCode (stepCode c).1 t x) t := fun ⟨e, j⟩ t ht x ↦ by
    obtain ⟨C₁, _, hb₁⟩ := modeExpr_wiener_bnd hτ hρ₁ hR_τ.le hw_bnd e
      (ρ₁ / 2) (half_pos hρ₁) (half_lt_self hρ₁)
    obtain ⟨C₂, _, hb₂⟩ := modeExpr_wiener_bnd hτ hρ₁ hR_τ.le hw_bnd (derivDtExpr e)
      (ρ₁ / 2) (half_pos hρ₁) (half_lt_self hρ₁)
    have hdC := hasDerivAt_evalModeSeqC_dt (C := max C₁ C₂) (by linarith : 0 < ρ₁ - ρ₁ / 2)
      (fun s hs ↦ (hb₁ s hs).mono_bound (le_max_left _ _))
      (fun s hs ↦ (hb₂ s hs).mono_bound (le_max_right _ _))
      (modeExpr_hasDerivAt hτ hρ₁ hR_τ.le hw_bnd hw_ode e) j ht x
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hdC
  have hdx_code : ∀ (c : ModeExpr × Fin 5), ∀ t ∈ Set.Ioo (-T_star) T_star, ∀ x : ℝ,
      HasDerivAt (fun y ↦ evalCode c t y) (evalCode (stepCode c).2 t x) x := fun ⟨e, j⟩ t ht x ↦ by
    obtain ⟨C, _, hb⟩ := modeExpr_wiener_bnd hτ hρ₁ hR_τ.le hw_bnd e
      (ρ₁ / 2) (half_pos hρ₁) (half_lt_self hρ₁)
    have hdC := hasDerivAt_evalModeSeqC_dx (by linarith : 0 < ρ₁ - ρ₁ / 2) (hb t ht) j x
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdC
  have hexists_j : ∀ j : Fin 5, ∃ G : ℝ → ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ G p.1 p.2) ∧
      (∀ t x : ℝ, G t (x + 2 * Real.pi) = G t x) ∧
      (∀ t ∈ Set.Ioo (-T_star / 2) (T_star / 2), ∀ x : ℝ,
        G t x = evalModeSeqR (w t) j x) := fun j ↦
    contDiffOn_extension_of_partials hT_star stepCode hcont_code hdt_code hdx_code
      (.base, j) (fun t _ x ↦ evalModeSeqR_periodic (w t) j x)
  choose W hW_smooth hW_per hW_eq using hexists_j
  let scale : Fin 5 → ℝ := fun j ↦ if j = 0 then 1 else (Real.sqrt τ)⁻¹
  let q : Fin 5 → ℝ → ℝ → ℝ := fun j t x ↦ scale j * W j t x
  have hq_smooth : ∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ q j p.1 p.2) :=
    fun j ↦ contDiff_const.mul (hW_smooth j)
  have hq_per : ∀ j : Fin 5, ∀ t x : ℝ, q j t (x + 2 * Real.pi) = q j t x :=
    fun j t x ↦ by simp [q, hW_per j t x]
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-T_star / 2) (T_star / 2) := ⟨by linarith, by linarith⟩
  have hq_init : ∀ j : Fin 5, ∀ x : ℝ, q j 0 x = q₀ j x := fun j x ↦ by
    rw [hq₀_eq j x]
    have hW0 := hW_eq j 0 h0_mem x
    simp only [q, hW0, evalModeSeqR, evalModeSeqC]
    have hs_q : Summable fun k : ℤ ↦ qHat₀ j k * fourierBasis k x := by
      refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        ((summable_exp_neg_abs hρ₀).mul_left M)
      rw [norm_mul, norm_fourierBasis, mul_one]; exact hDecay j k
    have hre_tsum : ∀ f : ℤ → ℂ, Summable f →
        (∑' k : ℤ, f k).re = ∑' k : ℤ, (f k).re := fun f hf ↦ Complex.re_tsum hf
    by_cases hj : j = 0
    · subst hj
      simp only [scale, ↓reduceIte, one_mul]
      have hcongr : (fun k : ℤ ↦ (w 0 k).ofLp 0 * fourierBasis k x) =
          fun k : ℤ ↦ qHat₀ 0 k * fourierBasis k x := by ext k; simp [hw0 k]
      rw [hcongr, hre_tsum _ hs_q]; rfl
    · simp only [scale, hj, ↓reduceIte]
      have hcongr : (fun k : ℤ ↦ (w 0 k).ofLp j * fourierBasis k x) =
          fun k : ℤ ↦ (Real.sqrt τ : ℂ) * (qHat₀ j k * fourierBasis k x) := by
        ext k; simp [hw0 k, hj, mul_assoc]
      rw [hcongr, tsum_mul_left, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, ← mul_assoc, inv_mul_cancel₀ hsqrt_ne, one_mul, hre_tsum _ hs_q]
      rfl
  have hIoo_half : ∀ t ∈ Set.Icc 0 T₀, t ∈ Set.Ioo (-T_star / 2) (T_star / 2) :=
    fun t ht ↦ ⟨by dsimp [T₀] at ht; linarith [ht.1], by dsimp [T₀] at ht; linarith [ht.2]⟩
  have hIoo_full : ∀ t ∈ Set.Icc 0 T₀, t ∈ Set.Ioo (-T_star) T_star :=
    fun t ht ↦ ⟨by dsimp [T₀] at ht; linarith [ht.1], by dsimp [T₀] at ht; linarith [ht.2]⟩
  have hq_val : ∀ (j : Fin 5), ∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
      q j t x = scale j * evalModeSeqR (w t) j x := fun j t ht x ↦ by
    simp [q, hW_eq j t (hIoo_half t ht) x]
  have hq_dt : ∀ (j : Fin 5), ∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
      deriv (fun s ↦ q j s x) t =
        scale j * evalModeSeqR (fun k ↦ linOp τ k (w t k) + quadMode (w t) (w t) k) j x := by
    intro j t ht x
    have hd_ev : HasDerivAt (fun s ↦ evalModeSeqR (w s) j x)
        (evalModeSeqR (fun k ↦ linOp τ k (w t k) + quadMode (w t) (w t) k) j x) t :=
      hdt_code (.base, j) t (hIoo_full t ht) x
    have hd_mul := hd_ev.const_mul (scale j)
    refine (hd_mul.congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_Ioo.mem_nhds (hIoo_half t ht)] with s hs
    simp [q, hW_eq j s hs x]
  have hq_dx : ∀ (j : Fin 5), ∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
      deriv (fun y ↦ q j t y) x = scale j * evalModeSeqR (modeDx (w t)) j x := by
    intro j t ht x
    have hd_ev := hdx_code (.base, j) t (hIoo_full t ht) x
    have hd_mul := hd_ev.const_mul (scale j)
    have heq : (fun y ↦ q j t y) = fun y ↦ scale j * evalModeSeqR (w t) j y := by
      ext y; simp [q, hW_eq j t (hIoo_half t ht) y]
    rw [heq]; exact hd_mul.deriv
  have hadd_evalR : ∀ (j : Fin 5), ∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
      evalModeSeqR (fun k ↦ linOp τ k (w t k) + quadMode (w t) (w t) k) j x =
        evalModeSeqR (fun k ↦ linOp τ k (w t k)) j x +
          evalModeSeqR (quadMode (w t) (w t)) j x := by
    intro j t ht x
    have hwb := hw_bnd t (hIoo_full t ht)
    have hl_bnd := wienerBounded_linOp hτ (half_pos hρ₁).le (half_lt_self hρ₁) hwb
    have hq_bnd := isWienerBounded_quadMode (half_pos hρ₁).le (half_lt_self hρ₁) hR_τ.le hwb hwb
    have hs1 := (summable_mode_fourier (half_pos hρ₁).le hl_bnd j x).of_norm
    have hs2 := (summable_mode_fourier (half_pos hρ₁).le hq_bnd j x).of_norm
    simp only [evalModeSeqR, evalModeSeqC]
    have hc : (fun k : ℤ ↦ (linOp τ k (w t k) + quadMode (w t) (w t) k).ofLp j * fourierBasis k x) =
        fun k : ℤ ↦ (linOp τ k (w t k)).ofLp j * fourierBasis k x +
          (quadMode (w t) (w t) k).ofLp j * fourierBasis k x := by
      ext k; simp [add_mul]
    rw [hc, hs1.tsum_add hs2, Complex.add_re]
  have hquad_ne_zero : ∀ {j : Fin 5}, j ≠ 0 → ∀ t x, evalModeSeqR (quadMode (w t) (w t)) j x = 0 :=
    fun {j} hj t x ↦ by simp [evalModeSeqR, evalModeSeqC, hj]
  have hsqrt_sq : Real.sqrt τ ^ 2 = τ := Real.sq_sqrt hτ.le
  have hτ_inv2 : τ * (Real.sqrt τ)⁻¹ * (Real.sqrt τ)⁻¹ = 1 := by
    calc
      τ * (Real.sqrt τ)⁻¹ * (Real.sqrt τ)⁻¹
        = Real.sqrt τ ^ 2 * (Real.sqrt τ)⁻¹ * (Real.sqrt τ)⁻¹ := by rw [hsqrt_sq]
      _ = 1 := by field_simp [hsqrt_ne]
  have hτ_mul_inv : τ * (Real.sqrt τ)⁻¹ * (Real.sqrt τ)⁻¹ ^ 2 = (Real.sqrt τ)⁻¹ := by
    calc
      τ * (Real.sqrt τ)⁻¹ * (Real.sqrt τ)⁻¹ ^ 2 =
          (τ * (Real.sqrt τ)⁻¹ * (Real.sqrt τ)⁻¹) * (Real.sqrt τ)⁻¹ := by ring
      _ = (Real.sqrt τ)⁻¹ := by rw [hτ_inv2, one_mul]
  refine ⟨q, hq_smooth, hq_per, hq_init, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht x
    have hwb := hw_bnd t (hIoo_full t ht)
    rw [hq_dt 0 t ht x, hq_val 0 t ht x, hq_dx 0 t ht x, hq_dx 4 t ht x,
      hadd_evalR 0 t ht x, evalModeSeqR_linOp_zero τ (w t) x]
    have hq_zero : evalModeSeqR (quadMode (w t) (w t)) 0 x =
        -(evalModeSeqR (w t) 0 x * evalModeSeqR (modeDx (w t)) 0 x) := by
      have hc := evalModeSeqC_quadMode_zero hρ₁ hwb x
      rw [← evalModeSeqC_eq_real (hw_conj t) 0 x,
        ← evalModeSeqC_eq_real (isConjSymm_modeDx (hw_conj t)) 0 x] at hc
      simpa [evalModeSeqR] using congrArg Complex.re hc
    rw [hq_zero]
    simp only [scale, ↓reduceIte, show (4 : Fin 5) ≠ 0 by decide, one_mul]
    ring
  · intro t ht x
    have hwb := hw_bnd t (hIoo_full t ht)
    rw [hq_dt 1 t ht x, hq_dx 1 t ht x, hq_dx 3 t ht x, hq_val 4 t ht x,
      hadd_evalR 1 t ht x, hquad_ne_zero (by decide) t x, add_zero,
      evalModeSeqR_linOp_one hτ hρ₁ hwb x]
    simp only [scale, show (1 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 0 by decide,
      show (4 : Fin 5) ≠ 0 by decide, ↓reduceIte]
    linear_combination
      (evalModeSeqR (modeDx (w t)) 1 x - evalModeSeqR (modeDx (w t)) 3 x +
        evalModeSeqR (w t) 4 x) * hτ_mul_inv
  · intro t ht x
    have hwb := hw_bnd t (hIoo_full t ht)
    rw [hq_dt 2 t ht x, hq_dx 2 t ht x, hq_val 3 t ht x,
      hadd_evalR 2 t ht x, hquad_ne_zero (by decide) t x, add_zero,
      evalModeSeqR_linOp_two hτ hρ₁ hwb x]
    simp only [scale, show (2 : Fin 5) ≠ 0 by decide, show (3 : Fin 5) ≠ 0 by decide, ↓reduceIte]
    linear_combination (evalModeSeqR (modeDx (w t)) 2 x - evalModeSeqR (w t) 3 x) * hτ_mul_inv
  · intro t ht x
    have hwb := hw_bnd t (hIoo_full t ht)
    rw [hq_dt 3 t ht x, hq_dx 1 t ht x, hq_val 2 t ht x,
      hadd_evalR 3 t ht x, hquad_ne_zero (by decide) t x, add_zero,
      evalModeSeqR_linOp_three hτ hρ₁ hwb x]
    simp only [scale, show (1 : Fin 5) ≠ 0 by decide, show (2 : Fin 5) ≠ 0 by decide,
      show (3 : Fin 5) ≠ 0 by decide, ↓reduceIte]
    linear_combination (-evalModeSeqR (modeDx (w t)) 1 x + evalModeSeqR (w t) 2 x) * hτ_mul_inv
  · intro t ht x
    have hwb := hw_bnd t (hIoo_full t ht)
    rw [hq_dt 4 t ht x, hq_dx 0 t ht x, hq_val 1 t ht x,
      hadd_evalR 4 t ht x, hquad_ne_zero (by decide) t x, add_zero,
      evalModeSeqR_linOp_four hτ hρ₁ hwb x]
    simp only [scale, ↓reduceIte, show (1 : Fin 5) ≠ 0 by decide, show (4 : Fin 5) ≠ 0 by decide,
      one_mul]
    linear_combination evalModeSeqR (modeDx (w t)) 0 x * hτ_inv2 -
      evalModeSeqR (w t) 1 x * hτ_mul_inv

/-- Specialization of `exists_uniform_smooth_kawahara_hyperbolic_solution` to initial derivative
jets $(\phi, \phi', \phi'', \phi''', \phi^{(4)})$ of real analytic $2\pi$-periodic profiles
given by exponentially decaying Fourier series. -/
theorem exists_uniform_smooth_kawahara_hyperbolic_jet
    (ϕ : ℝ → ℝ)
    (hϕ : ∃ (c : ℤ → ℂ) (M ρ₀ : ℝ),
      0 < M ∧ 0 < ρ₀ ∧
      (∀ k : ℤ, star (c (-k)) = c k) ∧
      (∀ k : ℤ, ‖c k‖ ≤ M * Real.exp (-ρ₀ * |(k : ℝ)|)) ∧
      (∀ x : ℝ, ϕ x = ∑' k : ℤ, (c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).re)) :
    ∃ T₀ > 0, ∀ τ : ℝ, 0 < τ →
      ∃ q : Fin 5 → ℝ → ℝ → ℝ,
        (∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ q j p.1 p.2)) ∧
        (∀ j : Fin 5, ∀ t x : ℝ, q j t (x + 2 * Real.pi) = q j t x) ∧
        (∀ j : Fin 5, ∀ x : ℝ, q j 0 x = iteratedDeriv j.val ϕ x) ∧
        (∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
          deriv (fun s ↦ q 0 s x) t +
            q 0 t x * deriv (fun y ↦ q 0 t y) x -
            deriv (fun y ↦ q 4 t y) x = 0) ∧
        (∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
          τ * deriv (fun s ↦ q 1 s x) t -
            deriv (fun y ↦ q 1 t y) x +
            deriv (fun y ↦ q 3 t y) x = q 4 t x) ∧
        (∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
          τ * deriv (fun s ↦ q 2 s x) t -
            deriv (fun y ↦ q 2 t y) x = -q 3 t x) ∧
        (∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
          τ * deriv (fun s ↦ q 3 s x) t +
            deriv (fun y ↦ q 1 t y) x = q 2 t x) ∧
        (∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
          τ * deriv (fun s ↦ q 4 s x) t -
            deriv (fun y ↦ q 0 t y) x = -q 1 t x) := by
  obtain ⟨c, M, ρ₀, hM, hρ₀, hc_conj, hc_dec, hϕ_eq⟩ := hϕ
  let dCoeff : ℕ → ℤ → ℂ := fun m k ↦ (Complex.I * (k : ℂ)) ^ m * c k
  have hd_conj : ∀ (m : ℕ) (k : ℤ), star (dCoeff m (-k)) = dCoeff m k := fun m k ↦ by
    simp [dCoeff, hc_conj k]
  let δ := ρ₀ / 2
  have hδ : 0 < δ := half_pos hρ₀
  have hd_dec : ∀ (m : ℕ) (k : ℤ),
      ‖dCoeff m k‖ ≤ (M * ((m.factorial : ℝ) / δ ^ m)) * Real.exp (-δ * |(k : ℝ)|) := fun m k ↦ by
    simp only [dCoeff, norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_intCast]
    have h1 := abs_pow_mul_exp_neg_le hδ m (k : ℝ)
    calc
      |(k : ℝ)| ^ m * ‖c k‖
        ≤ |(k : ℝ)| ^ m * (M * Real.exp (-ρ₀ * |(k : ℝ)|)) :=
          mul_le_mul_of_nonneg_left (hc_dec k) (by positivity)
      _ = M * (|(k : ℝ)| ^ m * Real.exp (-δ * |(k : ℝ)|)) * Real.exp (-δ * |(k : ℝ)|) := by
          have hexp : Real.exp (-ρ₀ * |(k : ℝ)|) =
              Real.exp (-δ * |(k : ℝ)|) * Real.exp (-δ * |(k : ℝ)|) := by
            rw [← Real.exp_add]; congr 1; dsimp [δ]; ring
          rw [hexp]; ring
      _ ≤ (M * ((m.factorial : ℝ) / δ ^ m)) * Real.exp (-δ * |(k : ℝ)|) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hM.le) (Real.exp_nonneg _)
  have hiter_eq : ∀ (m : ℕ) (x : ℝ),
      iteratedDeriv m ϕ x =
        ∑' k : ℤ, (dCoeff m k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).re := by
    intro m; induction m with
    | zero => intro x; simpa [dCoeff] using hϕ_eq x
    | succ m ihm =>
      intro x
      rw [iteratedDeriv_succ]
      let C_m := M * (((m + 1).factorial : ℝ) / δ ^ (m + 1))
      let maj : ℤ → ℝ := fun k ↦ C_m * Real.exp (-δ * |(k : ℝ)|)
      have hmaj : Summable maj := (summable_exp_neg_abs hδ).mul_left C_m
      have hterm_d : ∀ (k : ℤ) (y : ℝ),
          HasDerivAt (fun z ↦ (dCoeff m k * fourierBasis k z).re)
            ((dCoeff (m + 1) k * fourierBasis k y).re) y := fun k y ↦ by
        have hd1 := (hasDerivAt_fourierBasis k y).const_mul (dCoeff m k)
        have hd2 : HasDerivAt (fun z ↦ dCoeff m k * fourierBasis k z)
            (dCoeff (m + 1) k * fourierBasis k y) y :=
          hd1.congr_deriv (by dsimp [dCoeff]; rw [pow_succ]; ring)
        exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt y hd2
      have hterm_le : ∀ (k : ℤ) (y : ℝ),
          ‖(dCoeff (m + 1) k * fourierBasis k y).re‖ ≤ maj k := fun k y ↦ by
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (by
          rw [norm_mul, norm_fourierBasis, mul_one]; exact hd_dec (m + 1) k)
      have hs0 : Summable fun k : ℤ ↦ (dCoeff m k * fourierBasis k x).re := by
        refine Summable.of_norm_bounded
          ((summable_exp_neg_abs hδ).mul_left (M * ((m.factorial : ℝ) / δ ^ m))) fun k ↦ ?_
        rw [Real.norm_eq_abs]
        exact (Complex.abs_re_le_norm _).trans (by
          rw [norm_mul, norm_fourierBasis, mul_one]; exact hd_dec m k)
      have hd_tsum := hasDerivAt_tsum hmaj hterm_d hterm_le hs0 x
      have hcongr_fn : ϕ = fun y ↦ ∑' k : ℤ, (dCoeff 0 k * fourierBasis k y).re := by
        ext y; simpa [dCoeff, fourierBasis] using hϕ_eq y
      have ihm_fn : iteratedDeriv m ϕ = fun y ↦ ∑' k : ℤ, (dCoeff m k * fourierBasis k y).re :=
        funext ihm
      rw [ihm_fn]
      exact hd_tsum.deriv
  let M_jet : ℝ := Finset.univ.sup' Finset.univ_nonempty
    fun j : Fin 5 ↦ M * ((j.val.factorial : ℝ) / δ ^ j.val)
  have hM_jet_pos : 0 < M_jet := by
    have h0 : M * (((0 : Fin 5).val.factorial : ℝ) / δ ^ (0 : Fin 5).val) ≤ M_jet :=
      Finset.le_sup' (fun j : Fin 5 ↦ M * ((j.val.factorial : ℝ) / δ ^ j.val))
        (Finset.mem_univ 0)
    simp only [Fin.val_zero, Nat.factorial_zero, Nat.cast_one, pow_zero, div_one, mul_one] at h0
    linarith
  exact exists_uniform_smooth_kawahara_hyperbolic_solution
    (fun j ↦ iteratedDeriv j.val ϕ)
    ⟨fun j k ↦ dCoeff j.val k, M_jet, δ, hM_jet_pos, hδ, fun j k ↦ hd_conj j.val k,
      fun j k ↦ (hd_dec j.val k).trans (mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun i : Fin 5 ↦ M * ((i.val.factorial : ℝ) / δ ^ i.val))
          (Finset.mem_univ j)) (Real.exp_nonneg _)),
      fun j x ↦ hiter_eq j.val x⟩

/-- Specialization of `exists_uniform_smooth_kawahara_hyperbolic_jet` to real analytic cosine
series $\phi(x) = \sum_{n=0}^\infty c_n \cos(n x)$ with geometric decay $|c_n| \le M (1 / 2)^n$. -/
theorem exists_uniform_smooth_kawahara_hyperbolic_jet_of_cos
    (c : ℕ → ℝ) (M : ℝ) (hM : 0 < M)
    (hc : ∀ n : ℕ, |c n| ≤ M * (1 / 2 : ℝ) ^ n) :
    let ϕ : ℝ → ℝ := fun x ↦ ∑' n : ℕ, c n * Real.cos ((n : ℝ) * x)
    ∃ T₀ > 0, ∀ τ : ℝ, 0 < τ →
      ∃ q : Fin 5 → ℝ → ℝ → ℝ,
        (∀ j : Fin 5, ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ q j p.1 p.2)) ∧
        (∀ j : Fin 5, ∀ t x : ℝ, q j t (x + 2 * Real.pi) = q j t x) ∧
        (∀ j : Fin 5, ∀ x : ℝ, q j 0 x = iteratedDeriv j.val ϕ x) ∧
        (∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
          deriv (fun s ↦ q 0 s x) t +
            q 0 t x * deriv (fun y ↦ q 0 t y) x -
            deriv (fun y ↦ q 4 t y) x = 0) ∧
        (∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
          τ * deriv (fun s ↦ q 1 s x) t -
            deriv (fun y ↦ q 1 t y) x +
            deriv (fun y ↦ q 3 t y) x = q 4 t x) ∧
        (∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
          τ * deriv (fun s ↦ q 2 s x) t -
            deriv (fun y ↦ q 2 t y) x = -q 3 t x) ∧
        (∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
          τ * deriv (fun s ↦ q 3 s x) t +
            deriv (fun y ↦ q 1 t y) x = q 2 t x) ∧
        (∀ t ∈ Set.Icc 0 T₀, ∀ x : ℝ,
          τ * deriv (fun s ↦ q 4 s x) t -
            deriv (fun y ↦ q 0 t y) x = -q 1 t x) := by
  intro ϕ
  let cHat : ℤ → ℂ := fun k ↦ if k = 0 then (c 0 : ℂ) else ((c k.natAbs / 2 : ℝ) : ℂ)
  let ρ₀ : ℝ := Real.log 2
  have hρ₀ : 0 < ρ₀ := Real.log_pos one_lt_two
  have hcHat_conj : ∀ k : ℤ, star (cHat (-k)) = cHat k := fun k ↦ by
    by_cases hk : k = 0
    · subst hk; simp [cHat]
    · have hnk : -k ≠ 0 := neg_ne_zero.mpr hk
      simp [cHat, hk, hnk]
  have hcHat_dec : ∀ k : ℤ, ‖cHat k‖ ≤ M * Real.exp (-ρ₀ * |(k : ℝ)|) := fun k ↦ by
    have hexp_eq : Real.exp (-ρ₀ * |(k : ℝ)|) = (1 / 2 : ℝ) ^ k.natAbs := by
      have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [habs, show -ρ₀ * (k.natAbs : ℝ) = (k.natAbs : ℝ) * (-Real.log 2) by dsimp [ρ₀]; ring,
        Real.exp_nat_mul, Real.exp_neg, Real.exp_log two_pos, one_div]
    rw [hexp_eq]
    by_cases hk : k = 0
    · subst hk
      simpa [cHat, Complex.norm_real, Real.norm_eq_abs] using hc 0
    · simp only [cHat, hk, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_div,
        Nat.abs_ofNat]
      linarith [hc k.natAbs, abs_nonneg (c k.natAbs)]
  have hϕ_eq : ∀ x : ℝ,
      ϕ x = ∑' k : ℤ, (cHat k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).re := fun x ↦ by
    let termZ : ℤ → ℝ := fun k ↦ (cHat k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))).re
    have hre_exp : ∀ r : ℝ, (Complex.exp (Complex.I * (r : ℂ) * (x : ℂ))).re = Real.cos (r * x) :=
      fun r ↦ by
        rw [show Complex.I * (r : ℂ) * (x : ℂ) = (((r * x : ℝ) : ℂ) * Complex.I) by
          push_cast; ring]
        exact Complex.exp_ofReal_mul_I_re (r * x)
    have hterm_pos : ∀ n : ℕ, termZ ((n + 1 : ℕ) : ℤ) =
        (c (n + 1) / 2) * Real.cos (((n + 1 : ℕ) : ℝ) * x) := fun n ↦ by
      have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      simp only [termZ, cHat, hne, ↓reduceIte, Int.natAbs_natCast]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      simpa using congrArg ((c (n + 1) / 2) * ·) (hre_exp (n + 1 : ℕ))
    have hterm_neg : ∀ n : ℕ, termZ (-((n + 1 : ℕ) : ℤ)) =
        (c (n + 1) / 2) * Real.cos (((n + 1 : ℕ) : ℝ) * x) := fun n ↦ by
      have hne : (-((n + 1 : ℕ) : ℤ)) ≠ 0 := by omega
      simp only [termZ, cHat, hne, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast, Int.cast_neg,
        Int.cast_natCast]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have hcos := hre_exp (-((n + 1 : ℕ) : ℝ))
      rw [Complex.ofReal_neg, Complex.ofReal_natCast] at hcos
      rw [hcos, neg_mul, Real.cos_neg]
    have hterm0 : termZ ((0 : ℕ) : ℤ) = c 0 * Real.cos ((0 : ℝ) * x) := by
      simp [termZ, cHat]
    have hs_nat_full : Summable fun n : ℕ ↦ c n * Real.cos ((n : ℝ) * x) := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left M)
        fun n ↦ ?_
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hc n)
    have hs_pos : Summable fun n : ℕ ↦ termZ (n : ℤ) := by
      rw [← summable_nat_add_iff 1]
      exact ((summable_nat_add_iff 1).mpr hs_nat_full |>.mul_left (1 / 2 : ℝ)).congr fun n ↦ by
        rw [hterm_pos n]; ring
    have hs_neg : Summable fun n : ℕ ↦ termZ (-((n : ℤ) + 1)) := by
      refine (((summable_nat_add_iff 1).mpr hs_nat_full).mul_left (1 / 2 : ℝ)).congr fun n ↦ ?_
      change (1 / 2 : ℝ) * (c (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x)) =
        termZ (-((n : ℤ) + 1))
      rw [show (-((n : ℤ) + 1) : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; rfl, hterm_neg n]; ring
    change ∑' n : ℕ, c n * Real.cos ((n : ℝ) * x) = ∑' k : ℤ, termZ k
    rw [tsum_of_nat_of_neg_add_one hs_pos hs_neg, hs_pos.tsum_eq_zero_add,
      hs_nat_full.tsum_eq_zero_add, hterm0, Nat.cast_zero, add_assoc]
    congr 1
    have hs_pos1 : Summable fun n : ℕ ↦ termZ (((n + 1 : ℕ) : ℤ)) :=
      (summable_nat_add_iff 1).mpr hs_pos
    rw [← hs_pos1.tsum_add hs_neg]
    refine tsum_congr fun n ↦ ?_
    change c (n + 1) * Real.cos (((n + 1 : ℕ) : ℝ) * x) =
      termZ (((n + 1 : ℕ) : ℤ)) + termZ (-((n : ℤ) + 1))
    rw [show (-((n : ℤ) + 1) : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; rfl,
      hterm_pos n, hterm_neg n]; ring
  exact exists_uniform_smooth_kawahara_hyperbolic_jet ϕ
    ⟨cHat, M, ρ₀, hM, hρ₀, hcHat_conj, hcHat_dec, hϕ_eq⟩

end Papers.arxiv_2508_04112.AnalyticPDE
