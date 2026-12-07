module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Mera, Tomoki Ozawa, "Relaxation
   toward an Ideal Chern Band through Coupling to a Markovian Bath", arXiv:2511.11394 (v2),
   https://arxiv.org/abs/2511.11394, DOI: https://doi.org/10.1103/d766-sns5. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2511_11394.Defs
public import Papers.arxiv_2511_11394.MetriplecticFlow
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact Lattice Hartree-Fock Functional Derivative and Metriplectic Lyapunov Dissipation

This module formalizes the exact lattice Hartree-Fock functional derivative and Brillouin-zone
metriplectic Lyapunov dissipation of Bruno Mera and Tomoki Ozawa, *Relaxation toward an Ideal
Chern Band through Coupling to a Markovian Bath* (`arXiv:2511.11394v2`, `arxiv_v2.tex:153-171`,
`eq: metriplectic-flow-Chern` and `eq:HS`), using standard Lean axioms:

1. **Exact mean-field potential and functional derivative**: convolution potential
   $V_{\mathrm{ex}}[v, P](\mathbf{k}) = \int_{\mathrm{BZ}^2} \frac{d^2\mathbf{q}}{(2\pi)^2}
   (v(\mathbf{q}) + v(-\mathbf{q})) P(\mathbf{k} - \mathbf{q})$, reduction for even potentials,
   exact functional derivative $\frac{\delta H_S}{\delta P(\mathbf{k})}$, and Hermiticity.
2. **Exact Gateaux and smooth time-dependent derivatives**: periodic Brillouin-zone Fubini and
   shift/reflection identities establishing the Gateaux derivative of `bzExactHartreeFockEnergy`
   and the exact time derivative along $C^1$ $2\pi$-periodic families $P(t, \mathbf{k})$.
3. **Exact metriplectic Lyapunov dissipation and monotonicity**: instantaneous dissipation
   $\frac{d}{dt} H_S[P(t)] = -\gamma \int_{\mathrm{BZ}^2} \mathrm{Re}\,\mathrm{tr}\big(
   \Pi_{P(\mathbf{k})}(\frac{\delta H_S}{\delta P(\mathbf{k})})^2\big)\,d^2\mathbf{k}$ and
   global `AntitoneOn` monotonicity for $\gamma \ge 0$.
4. **Extended Hubbard non-vacuity witness**: an explicit global smooth $2\pi$-periodic rank-$1$
   Slater-projector trajectory solving the exact metriplectic flow with
   $v(\mathbf{q}) = U + 2V(\cos q_x + \cos q_y)$, verifying parity, periodicity, Hermiticity,
   global monotonicity, and the exact dissipation rate $-2\gamma \lambda_T^2 / (2\pi)^2$.
-/

public section

namespace Papers.arxiv_2511_11394

open Matrix Complex MeasureTheory Filter

/-! ### Private Brillouin-Zone Integral and Calculus Helpers -/

section PrivateHelpers

private lemma continuous_mk2 : Continuous fun p : ℝ × ℝ ↦ ![p.1, p.2] :=
  continuous_pi fun i ↦ by fin_cases i <;> [exact continuous_fst; exact continuous_snd]

private lemma continuous_re_trace_mul {X n : Type*} [TopologicalSpace X] [Fintype n]
    {A B : X → Matrix n n ℂ}
    (hA : ∀ a b, Continuous fun x ↦ A x a b) (hB : ∀ a b, Continuous fun x ↦ B x a b) :
    Continuous fun x ↦ ((A x * B x).trace).re := by
  rw [show (fun x ↦ ((A x * B x).trace).re) =
      fun x ↦ ∑ a : n, ∑ b : n, (A x a b * B x b a).re from
    funext fun x ↦ by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]]
  fun_prop

private lemma bzInt_const (c : ℝ) : bzIntegral (fun _ ↦ c) = (2 * Real.pi) ^ 2 * c := by
  rw [bzIntegral_def]; simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

private lemma bzInt_const_mul (c : ℝ) (f : (Fin 2 → ℝ) → ℝ) :
    bzIntegral (fun k ↦ c * f k) = c * bzIntegral f := by
  rw [bzIntegral_def, bzIntegral_def]; simp_rw [intervalIntegral.integral_const_mul]

private lemma bzInt_nonneg {f : (Fin 2 → ℝ) → ℝ} (hf : ∀ k ∈ bzSet, 0 ≤ f k) :
    0 ≤ bzIntegral f := by
  rw [bzIntegral_def]
  exact intervalIntegral.integral_nonneg Real.two_pi_pos.le fun k₀ hk₀ ↦
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun k₁ hk₁ ↦
      hf ![k₀, k₁] ((mem_bzSet_iff _).mpr ⟨hk₀, hk₁⟩)

private lemma bzInt_add {f g : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    bzIntegral (fun k ↦ f k + g k) = bzIntegral f + bzIntegral g := by
  have hIn : ∀ (h : (Fin 2 → ℝ) → ℝ), Continuous h → ∀ k₀ : ℝ,
      IntervalIntegrable (fun k₁ ↦ h ![k₀, k₁]) volume 0 (2 * Real.pi) := fun h hh k₀ ↦
    (hh.comp (continuous_mk2.comp (Continuous.prodMk continuous_const continuous_id))
      ).intervalIntegrable 0 (2 * Real.pi)
  have hOut : ∀ (h : (Fin 2 → ℝ) → ℝ), Continuous h →
      Continuous fun k₀ ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), h ![k₀, k₁] := fun h hh ↦
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun k₀ k₁ ↦ h ![k₀, k₁]) (hh.comp continuous_mk2) 0 (2 * Real.pi)
  rw [bzIntegral_def, bzIntegral_def, bzIntegral_def]
  have hAddIn : ∀ k₀ : ℝ,
      (∫ k₁ in (0 : ℝ)..(2 * Real.pi), f ![k₀, k₁] + g ![k₀, k₁]) =
        (∫ k₁ in (0 : ℝ)..(2 * Real.pi), f ![k₀, k₁]) +
          ∫ k₁ in (0 : ℝ)..(2 * Real.pi), g ![k₀, k₁] := fun k₀ ↦
    intervalIntegral.integral_add (hIn f hf k₀) (hIn g hg k₀)
  simp_rw [hAddIn]
  exact intervalIntegral.integral_add ((hOut f hf).intervalIntegrable _ _)
    ((hOut g hg).intervalIntegrable _ _)

private lemma bzInt_sub {f g : (Fin 2 → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) :
    bzIntegral (fun k ↦ f k - g k) = bzIntegral f - bzIntegral g := by
  have hNeg : bzIntegral (fun k ↦ -g k) = -bzIntegral g := by
    simpa [neg_one_mul] using bzInt_const_mul (-1 : ℝ) g
  have hAdd : bzIntegral (fun k ↦ f k + -g k) = bzIntegral f + bzIntegral (fun k ↦ -g k) :=
    bzInt_add hf hg.neg
  simpa only [sub_eq_add_neg, hNeg] using hAdd

private lemma intervalIntegral_swap_bz {G : ℝ → ℝ → ℝ} (hG : Continuous (Function.uncurry G)) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi), G x y) =
      ∫ y in (0 : ℝ)..(2 * Real.pi), ∫ x in (0 : ℝ)..(2 * Real.pi), G x y := by
  have hComp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.prod isCompact_Icc
  refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
  refine (hG.continuousOn.integrableOn_compact hComp).mono_set ?_
  rw [Set.uIoc_of_le Real.two_pi_pos.le]
  exact Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self

private lemma continuous_bzInner {X : Type*} [TopologicalSpace X]
    {F : X → (Fin 2 → ℝ) → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun p : X × ℝ ↦ ∫ y in (0 : ℝ)..(2 * Real.pi), F p.1 ![p.2, y] :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun p : X × ℝ ↦ fun y : ℝ ↦ F p.1 ![p.2, y])
    (hF.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
      (continuous_mk2.comp
        (Continuous.prodMk (continuous_snd.comp continuous_fst) continuous_snd))))
    0 (2 * Real.pi)

private lemma continuous_bzIntegral_param {X : Type*} [TopologicalSpace X]
    {F : X → (Fin 2 → ℝ) → ℝ} (hF : Continuous (Function.uncurry F)) :
    Continuous fun x : X ↦ bzIntegral (F x) := by
  simpa only [bzIntegral_def] using
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x : X ↦ fun k₀ : ℝ ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), F x ![k₀, k₁])
      (continuous_bzInner hF) 0 (2 * Real.pi)

private lemma intervalIntegral_bzIntegral_swap {G : ℝ → (Fin 2 → ℝ) → ℝ}
    (hG : Continuous (Function.uncurry G)) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), bzIntegral (G x)) =
      bzIntegral (fun q ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), G x q) := by
  simp only [bzIntegral_def]
  rw [intervalIntegral_swap_bz (G := fun x q₀ ↦ ∫ q₁ in (0 : ℝ)..(2 * Real.pi), G x ![q₀, q₁])
    (continuous_bzInner hG)]
  refine intervalIntegral.integral_congr fun q₀ _ ↦ ?_
  exact intervalIntegral_swap_bz (G := fun x q₁ ↦ G x ![q₀, q₁])
    (hG.comp (Continuous.prodMk continuous_fst
      (continuous_mk2.comp (Continuous.prodMk continuous_const continuous_snd))))

private lemma bzIntegral_swap {F : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    bzIntegral (fun k ↦ bzIntegral (fun q ↦ F k q)) =
      bzIntegral (fun q ↦ bzIntegral (fun k ↦ F k q)) := by
  have h1 : ∀ k₀ : ℝ,
      (∫ k₁ in (0 : ℝ)..(2 * Real.pi), bzIntegral (fun q ↦ F ![k₀, k₁] q)) =
        bzIntegral (fun q ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), F ![k₀, k₁] q) := fun k₀ ↦
    intervalIntegral_bzIntegral_swap (G := fun k₁ q ↦ F ![k₀, k₁] q)
      (hF.comp (Continuous.prodMk
        (continuous_mk2.comp (Continuous.prodMk continuous_const continuous_fst)) continuous_snd))
  have h2 : Continuous fun p : ℝ × (Fin 2 → ℝ) ↦
      ∫ k₁ in (0 : ℝ)..(2 * Real.pi), F ![p.1, k₁] p.2 :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun p : ℝ × (Fin 2 → ℝ) ↦ fun k₁ : ℝ ↦ F ![p.1, k₁] p.2)
      (hF.comp (Continuous.prodMk
        (continuous_mk2.comp
          (Continuous.prodMk (continuous_fst.comp continuous_fst) continuous_snd))
        (continuous_snd.comp continuous_fst))) 0 (2 * Real.pi)
  calc
    bzIntegral (fun k ↦ bzIntegral (fun q ↦ F k q))
        = ∫ k₀ in (0 : ℝ)..(2 * Real.pi),
            bzIntegral (fun q ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), F ![k₀, k₁] q) := by
          rw [bzIntegral_def]; simp_rw [h1]
    _ = bzIntegral (fun q ↦ bzIntegral (fun k ↦ F k q)) := by
          simpa only [bzIntegral_def] using
            intervalIntegral_bzIntegral_swap
              (G := fun k₀ q ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), F ![k₀, k₁] q) h2

private lemma intervalIntegral_periodic_add_right {g : ℝ → ℝ}
    (hgPer : Function.Periodic g (2 * Real.pi)) (c : ℝ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), g (x + c)) = ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm (2 * Real.pi) c]
  simpa using hgPer.intervalIntegral_add_eq c 0

private lemma intervalIntegral_periodic_neg {g : ℝ → ℝ}
    (hgPer : Function.Periodic g (2 * Real.pi)) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), g (-x)) = ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by
  rw [intervalIntegral.integral_comp_neg, neg_zero,
    show (0 : ℝ) = -(2 * Real.pi) + 2 * Real.pi by ring]
  simpa using hgPer.intervalIntegral_add_eq (-(2 * Real.pi)) 0

private lemma bzIntegral_comp_add_right {f : (Fin 2 → ℝ) → ℝ}
    (hfPer : IsBZPeriodic f) (c : Fin 2 → ℝ) :
    bzIntegral (fun k ↦ f (k + c)) = bzIntegral f := by
  rw [isBZPeriodic_iff] at hfPer
  simp only [bzIntegral_def]
  have hAdd : ∀ k₀ k₁ : ℝ, ![k₀, k₁] + c = ![k₀ + c 0, k₁ + c 1] := fun k₀ k₁ ↦ by
    ext i; fin_cases i <;> simp
  simp_rw [hAdd]
  have hIn : ∀ k₀ : ℝ,
      (∫ k₁ in (0 : ℝ)..(2 * Real.pi), f ![k₀ + c 0, k₁ + c 1]) =
        ∫ k₁ in (0 : ℝ)..(2 * Real.pi), f ![k₀ + c 0, k₁] := fun k₀ ↦
    intervalIntegral_periodic_add_right (g := fun y ↦ f ![k₀ + c 0, y])
      (fun y ↦ by simpa using hfPer.2 ![k₀ + c 0, y]) (c 1)
  simp_rw [hIn]
  exact intervalIntegral_periodic_add_right
    (g := fun x ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), f ![x, k₁])
    (fun x ↦ intervalIntegral.integral_congr fun y _ ↦ by simpa using hfPer.1 ![x, y]) (c 0)

private lemma bzIntegral_comp_neg {f : (Fin 2 → ℝ) → ℝ} (hfPer : IsBZPeriodic f) :
    bzIntegral (fun q ↦ f (-q)) = bzIntegral f := by
  rw [isBZPeriodic_iff] at hfPer
  simp only [bzIntegral_def]
  have hNeg : ∀ q₀ q₁ : ℝ, -(![q₀, q₁] : Fin 2 → ℝ) = ![-q₀, -q₁] := fun q₀ q₁ ↦ by
    ext i; fin_cases i <;> simp
  simp_rw [hNeg]
  have hIn : ∀ q₀ : ℝ,
      (∫ q₁ in (0 : ℝ)..(2 * Real.pi), f ![-q₀, -q₁]) =
        ∫ q₁ in (0 : ℝ)..(2 * Real.pi), f ![-q₀, q₁] := fun q₀ ↦
    intervalIntegral_periodic_neg (g := fun y ↦ f ![-q₀, y])
      (fun y ↦ by simpa using hfPer.2 ![-q₀, y])
  simp_rw [hIn]
  exact intervalIntegral_periodic_neg
    (g := fun x ↦ ∫ q₁ in (0 : ℝ)..(2 * Real.pi), f ![x, q₁])
    (fun x ↦ intervalIntegral.integral_congr fun y _ ↦ by simpa using hfPer.1 ![x, y])

private lemma hasDerivAt_prodMk_fst {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (t : ℝ) (x : X) :
    HasDerivAt (fun s : ℝ ↦ (s, x)) ((1 : ℝ), (0 : X)) t := by
  simpa using
    ((hasDerivAt_id' t).hasFDerivAt.prodMk (hasDerivAt_const t x).hasFDerivAt).hasDerivAt

private lemma hasDerivAt_param_intervalIntegral {G G' : ℝ → ℝ → ℝ} (t₀ a b : ℝ)
    (hCont : Continuous (Function.uncurry G)) (hCont' : Continuous (Function.uncurry G'))
    (hDeriv : ∀ t y, HasDerivAt (fun s ↦ G s y) (G' t y) t) :
    HasDerivAt (fun t ↦ ∫ y in a..b, G t y) (∫ y in a..b, G' t₀ y) t₀ := by
  have hF : ∀ s y, fderiv ℝ (fun u ↦ G u y) s =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G' s y) := fun s y ↦
    ContinuousLinearMap.ext fun v ↦ by rw [(hDeriv s y).hasFDerivAt.fderiv]; simp
  have h1 : HasFDerivAt (fun s ↦ ∫ y in a..b, G s y)
      (∫ y in a..b, fderiv ℝ (fun s ↦ G s y) t₀) t₀ :=
    intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv
      (u := Set.univ) Filter.univ_mem hCont.continuousOn
      (fun y _ s _ ↦ (hDeriv s y).differentiableAt.differentiableWithinAt)
      (by
        rw [show (fun x : ℝ × ℝ ↦ fderiv ℝ (fun s ↦ G s x.2) x.1) =
            fun x ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G' x.1 x.2) from
          funext fun ⟨s, y⟩ ↦ hF s y]
        exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn
          hCont'.continuousOn)
  have hInt : IntervalIntegrable (fun y ↦ fderiv ℝ (fun s ↦ G s y) t₀) volume a b := by
    simp_rw [hF]
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp
      (hCont'.comp (Continuous.prodMk continuous_const continuous_id))).intervalIntegrable a b
  refine h1.hasDerivAt.congr_deriv ?_
  rw [show (∫ y in a..b, fderiv ℝ (fun s ↦ G s y) t₀) 1 =
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)) (∫ y in a..b, fderiv ℝ (fun s ↦ G s y) t₀) from rfl,
    ← (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hInt]
  exact intervalIntegral.integral_congr fun y _ ↦ by
    simpa [ContinuousLinearMap.apply_apply] using (hDeriv t₀ y).deriv

private lemma hasDerivAt_bzIntegral {F F' : ℝ → (Fin 2 → ℝ) → ℝ} (t₀ : ℝ)
    (hCont : Continuous (Function.uncurry F)) (hCont' : Continuous (Function.uncurry F'))
    (hDeriv : ∀ t k, HasDerivAt (fun s ↦ F s k) (F' t k) t) :
    HasDerivAt (fun t ↦ bzIntegral (F t)) (bzIntegral (F' t₀)) t₀ := by
  have hIn : ∀ t k₀, HasDerivAt (fun s ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), F s ![k₀, k₁])
      (∫ k₁ in (0 : ℝ)..(2 * Real.pi), F' t ![k₀, k₁]) t := fun t k₀ ↦
    hasDerivAt_param_intervalIntegral
      (G := fun s k₁ ↦ F s ![k₀, k₁]) (G' := fun s k₁ ↦ F' s ![k₀, k₁]) t 0 (2 * Real.pi)
      (hCont.comp (Continuous.prodMk continuous_fst
        (continuous_mk2.comp (Continuous.prodMk continuous_const continuous_snd))))
      (hCont'.comp (Continuous.prodMk continuous_fst
        (continuous_mk2.comp (Continuous.prodMk continuous_const continuous_snd))))
      (fun s k₁ ↦ hDeriv s ![k₀, k₁])
  simpa only [bzIntegral_def] using
    hasDerivAt_param_intervalIntegral
      (G := fun t k₀ ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), F t ![k₀, k₁])
      (G' := fun t k₀ ↦ ∫ k₁ in (0 : ℝ)..(2 * Real.pi), F' t ![k₀, k₁])
      t₀ 0 (2 * Real.pi) (continuous_bzInner hCont) (continuous_bzInner hCont') hIn

private lemma hasDerivAt_bzIntegral_bzIntegral
    {F F' : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ} (t₀ : ℝ)
    (hCont : Continuous fun p : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) ↦ F p.1.1 p.1.2 p.2)
    (hCont' : Continuous fun p : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) ↦ F' p.1.1 p.1.2 p.2)
    (hDeriv : ∀ t k q, HasDerivAt (fun s ↦ F s k q) (F' t k q) t) :
    HasDerivAt (fun t ↦ bzIntegral (fun k ↦ bzIntegral (F t k)))
      (bzIntegral (fun k ↦ bzIntegral (F' t₀ k))) t₀ :=
  hasDerivAt_bzIntegral
    (F := fun t k ↦ bzIntegral (F t k)) (F' := fun t k ↦ bzIntegral (F' t k)) t₀
    (continuous_bzIntegral_param (F := fun p : ℝ × (Fin 2 → ℝ) ↦ F p.1 p.2) hCont)
    (continuous_bzIntegral_param (F := fun p : ℝ × (Fin 2 → ℝ) ↦ F' p.1 p.2) hCont')
    (fun t k ↦ hasDerivAt_bzIntegral (F := fun s q ↦ F s k q) (F' := fun s q ↦ F' s k q) t
      (hCont.comp (Continuous.prodMk (Continuous.prodMk continuous_fst continuous_const)
        continuous_snd))
      (hCont'.comp (Continuous.prodMk (Continuous.prodMk continuous_fst continuous_const)
        continuous_snd))
      (fun s q ↦ hDeriv s k q))

private lemma continuous_timeDeriv_of_jointC1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ × (Fin 2 → ℝ) → E} (hf : ContDiff ℝ 1 f) :
    Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ deriv (fun s ↦ f (s, p.2)) p.1) := by
  rw [show (fun p : ℝ × (Fin 2 → ℝ) ↦ deriv (fun s ↦ f (s, p.2)) p.1) =
      fun p ↦ fderiv ℝ f p ((1 : ℝ), (0 : Fin 2 → ℝ)) from
    funext fun ⟨t, k⟩ ↦ ((hf.differentiable one_ne_zero (t, k)).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_prodMk_fst t k)).deriv]
  exact (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

end PrivateHelpers

/-! ### 1. Exact Mean-Field Potential, Functional Derivative, and Hermiticity -/

section ExactFunctionalDeriv

variable {n : Type*}

/-- The exact momentum-space Hartree-Fock mean-field convolution potential
$V_{\mathrm{ex}}[v, P](\mathbf{k}) = \int_{\mathrm{BZ}^2} \frac{d^2\mathbf{q}}{(2\pi)^2}
\big(v(\mathbf{q}) + v(-\mathbf{q})\big)\,P(\mathbf{k} - \mathbf{q})$
arising from the exact lattice interaction functional `eq:HS` (`arxiv_v2.tex:163-171`). -/
noncomputable def bzExactMeanFieldPotential
    (v : (Fin 2 → ℝ) → ℝ) (P : (Fin 2 → ℝ) → Matrix n n ℂ) (k : Fin 2 → ℝ) :
    Matrix n n ℂ :=
  Matrix.of fun a b ↦
    (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
      ∫ q₀ in (0 : ℝ)..(2 * Real.pi), ∫ q₁ in (0 : ℝ)..(2 * Real.pi),
        ((v ![q₀, q₁] + v (-![q₀, q₁]) : ℝ) : ℂ) * P (k - ![q₀, q₁]) a b

@[simp]
theorem bzExactMeanFieldPotential_apply
    (v : (Fin 2 → ℝ) → ℝ) (P : (Fin 2 → ℝ) → Matrix n n ℂ) (k : Fin 2 → ℝ) (a b : n) :
    bzExactMeanFieldPotential v P k a b =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        ∫ q₀ in (0 : ℝ)..(2 * Real.pi), ∫ q₁ in (0 : ℝ)..(2 * Real.pi),
          ((v ![q₀, q₁] + v (-![q₀, q₁]) : ℝ) : ℂ) * P (k - ![q₀, q₁]) a b := by
  rfl

theorem bzExactMeanFieldPotential_def
    (v : (Fin 2 → ℝ) → ℝ) (P : (Fin 2 → ℝ) → Matrix n n ℂ) (k : Fin 2 → ℝ) :
    bzExactMeanFieldPotential v P k =
      Matrix.of fun a b ↦
        (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
          ∫ q₀ in (0 : ℝ)..(2 * Real.pi), ∫ q₁ in (0 : ℝ)..(2 * Real.pi),
            ((v ![q₀, q₁] + v (-![q₀, q₁]) : ℝ) : ℂ) * P (k - ![q₀, q₁]) a b := by
  rfl

/-- For an even interaction potential $v(-\mathbf{q}) = v(\mathbf{q})$, the exact mean-field
potential simplifies to
$V_{\mathrm{ex}}[v, P](\mathbf{k}) = 2 \int_{\mathrm{BZ}^2} \frac{d^2\mathbf{q}}{(2\pi)^2}
v(\mathbf{q})\,P(\mathbf{k} - \mathbf{q})$. -/
theorem bzExactMeanFieldPotential_eq_two_mul_of_even
    {v : (Fin 2 → ℝ) → ℝ} (hvEven : ∀ q, v (-q) = v q)
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) (k : Fin 2 → ℝ) :
    bzExactMeanFieldPotential v P k =
      (2 : ℂ) • Matrix.of fun a b ↦
        (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
          ∫ q₀ in (0 : ℝ)..(2 * Real.pi), ∫ q₁ in (0 : ℝ)..(2 * Real.pi),
            (v ![q₀, q₁] : ℂ) * P (k - ![q₀, q₁]) a b := by
  ext a b
  simp only [bzExactMeanFieldPotential_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hPt : ∀ q₀ q₁ : ℝ,
      ((v ![q₀, q₁] + v (-![q₀, q₁]) : ℝ) : ℂ) * P (k - ![q₀, q₁]) a b =
        (2 : ℂ) * ((v ![q₀, q₁] : ℂ) * P (k - ![q₀, q₁]) a b) := fun q₀ q₁ ↦ by
    rw [hvEven ![q₀, q₁], ← two_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, mul_assoc]
  simp_rw [hPt, intervalIntegral.integral_const_mul]
  ring

/-- The exact functional derivative $\frac{\delta H_S}{\delta P(\mathbf{k})} =
(2\pi)^{-2}\big(\lambda_T T(\mathbf{k}) - V_{\mathrm{ex}}[v, P](\mathbf{k})\big)$
of the exact lattice Hartree-Fock energy functional `eq:HS` (`arxiv_v2.tex:153-171`). -/
noncomputable def bzExactFunctionalDeriv (lamT : ℝ)
    (T : (Fin 2 → ℝ) → Matrix n n ℂ) (v : (Fin 2 → ℝ) → ℝ)
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) (k : Fin 2 → ℝ) : Matrix n n ℂ :=
  (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) •
    ((lamT : ℂ) • T k - bzExactMeanFieldPotential v P k)

theorem bzExactFunctionalDeriv_def (lamT : ℝ)
    (T : (Fin 2 → ℝ) → Matrix n n ℂ) (v : (Fin 2 → ℝ) → ℝ)
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) (k : Fin 2 → ℝ) :
    bzExactFunctionalDeriv lamT T v P k =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) •
        ((lamT : ℂ) • T k - bzExactMeanFieldPotential v P k) := by
  rfl

@[simp]
theorem bzExactFunctionalDeriv_apply (lamT : ℝ)
    (T : (Fin 2 → ℝ) → Matrix n n ℂ) (v : (Fin 2 → ℝ) → ℝ)
    (P : (Fin 2 → ℝ) → Matrix n n ℂ) (k : Fin 2 → ℝ) (a b : n) :
    bzExactFunctionalDeriv lamT T v P k a b =
      (((2 * Real.pi) ^ 2 : ℝ)⁻¹ : ℂ) *
        ((lamT : ℂ) * T k a b - bzExactMeanFieldPotential v P k a b) := by
  rfl

/-- If $v$ is continuous and real-valued and $P(\mathbf{x})$ is continuous and Hermitian for all
$\mathbf{x} \in \mathbb{R}^2$, then $V_{\mathrm{ex}}[v, P](\mathbf{k})$ is Hermitian. -/
theorem isHermitian_bzExactMeanFieldPotential
    {v : (Fin 2 → ℝ) → ℝ} (hvCont : Continuous v)
    {P : (Fin 2 → ℝ) → Matrix n n ℂ} (hPHerm : ∀ x, (P x).IsHermitian)
    (hPCont : ∀ a b, Continuous (fun x ↦ P x a b)) (k : Fin 2 → ℝ) :
    (bzExactMeanFieldPotential v P k).IsHermitian := by
  ext a b
  simp only [Matrix.conjTranspose_apply, bzExactMeanFieldPotential_apply]
  have hContF : Continuous fun p : ℝ × ℝ ↦
      ((v ![p.1, p.2] + v (-![p.1, p.2]) : ℝ) : ℂ) * P (k - ![p.1, p.2]) b a :=
    (Complex.continuous_ofReal.comp
      ((hvCont.comp continuous_mk2).add (hvCont.comp continuous_mk2.neg))).mul
      ((hPCont b a).comp (continuous_const.sub continuous_mk2))
  have hOutCont : Continuous fun q₀ : ℝ ↦
      ∫ q₁ in (0 : ℝ)..(2 * Real.pi),
        ((v ![q₀, q₁] + v (-![q₀, q₁]) : ℝ) : ℂ) * P (k - ![q₀, q₁]) b a :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun q₀ q₁ ↦ ((v ![q₀, q₁] + v (-![q₀, q₁]) : ℝ) : ℂ) * P (k - ![q₀, q₁]) b a)
      hContF 0 (2 * Real.pi)
  have hConj : ∀ z : ℂ, (Complex.conjCLE : ℂ →L[ℝ] ℂ) z = (starRingEnd ℂ) z :=
    Complex.conjCLE_apply
  rw [star_mul', Complex.star_def, map_inv₀, Complex.conj_ofReal, ← hConj,
    ← (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
      (hOutCont.intervalIntegrable 0 (2 * Real.pi))]
  congr 1
  refine intervalIntegral.integral_congr fun q₀ _ ↦ ?_
  have hInCont : Continuous fun q₁ : ℝ ↦
      ((v ![q₀, q₁] + v (-![q₀, q₁]) : ℝ) : ℂ) * P (k - ![q₀, q₁]) b a :=
    hContF.comp (Continuous.prodMk continuous_const continuous_id)
  rw [← (Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm
    (hInCont.intervalIntegrable 0 (2 * Real.pi))]
  refine intervalIntegral.integral_congr fun q₁ _ ↦ ?_
  have hHab : star (P (k - ![q₀, q₁]) b a) = P (k - ![q₀, q₁]) a b := by
    simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (hPHerm (k - ![q₀, q₁])).eq a) b
  rw [hConj, ← Complex.star_def, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.star_def, hHab]

/-- If $T(\mathbf{k})$ is Hermitian, $v$ is continuous and real-valued, and $P$ is continuous and
pointwise Hermitian, then the exact functional derivative $\frac{\delta H_S}{\delta P(\mathbf{k})}$
is Hermitian. -/
theorem isHermitian_bzExactFunctionalDeriv (lamT : ℝ)
    {T : (Fin 2 → ℝ) → Matrix n n ℂ} {v : (Fin 2 → ℝ) → ℝ}
    {P : (Fin 2 → ℝ) → Matrix n n ℂ} (k : Fin 2 → ℝ)
    (hTHerm : (T k).IsHermitian) (hvCont : Continuous v)
    (hPHerm : ∀ x, (P x).IsHermitian)
    (hPCont : ∀ a b, Continuous (fun x ↦ P x a b)) :
    (bzExactFunctionalDeriv lamT T v P k).IsHermitian := by
  have hV := isHermitian_bzExactMeanFieldPotential hvCont hPHerm hPCont k
  rw [Matrix.IsHermitian, bzExactFunctionalDeriv_def, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hTHerm.eq, hV.eq]
  simp

end ExactFunctionalDeriv

/-! ### 2. Exact Gateaux and Smooth Time-Dependent Functional Derivatives -/

section ExactDerivatives

variable {n : Type*} [Fintype n]

/-- Periodic Brillouin-zone change-of-variables identity swapping the two factors in the exact
interaction bilinear form:
$\int_{\mathrm{BZ}^2}\int_{\mathrm{BZ}^2} v(\mathbf{q})\,\mathrm{Re}\,\mathrm{tr}[P(\mathbf{k})
Q(\mathbf{k} - \mathbf{q})]\,d^2\mathbf{q}\,d^2\mathbf{k} =
\int_{\mathrm{BZ}^2}\int_{\mathrm{BZ}^2} v(-\mathbf{q})\,\mathrm{Re}\,\mathrm{tr}[P(\mathbf{k}
- \mathbf{q}) Q(\mathbf{k})]\,d^2\mathbf{q}\,d^2\mathbf{k}$. -/
theorem bzIntegral_formFactor_swap
    {v : (Fin 2 → ℝ) → ℝ} (hvCont : Continuous v) (hvPer : IsBZPeriodic v)
    {P Q : (Fin 2 → ℝ) → Matrix n n ℂ}
    (hPPer : IsBZPeriodic P) (hQPer : IsBZPeriodic Q)
    (hPCont : ∀ a b, Continuous (fun k ↦ P k a b))
    (hQCont : ∀ a b, Continuous (fun k ↦ Q k a b)) :
    bzIntegral (fun k ↦ bzIntegral (fun q ↦ v q * ((P k * Q (k - q)).trace).re)) =
      bzIntegral (fun k ↦ bzIntegral (fun q ↦ v (-q) * ((P (k - q) * Q k).trace).re)) := by
  have hCont1 : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      v p.2 * ((P p.1 * Q (p.1 - p.2)).trace).re :=
    (hvCont.comp continuous_snd).mul (continuous_re_trace_mul
      (fun a b ↦ (hPCont a b).comp continuous_fst)
      (fun a b ↦ (hQCont a b).comp (continuous_fst.sub continuous_snd)))
  have hCont2 : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      v p.1 * ((P (p.2 + p.1) * Q p.2).trace).re :=
    (hvCont.comp continuous_fst).mul (continuous_re_trace_mul
      (fun a b ↦ (hPCont a b).comp (continuous_snd.add continuous_fst))
      (fun a b ↦ (hQCont a b).comp continuous_snd))
  have hPerK : ∀ q : Fin 2 → ℝ,
      IsBZPeriodic (fun k ↦ v q * ((P k * Q (k - q)).trace).re) := fun q ↦ by
    rw [isBZPeriodic_iff] at hPPer hQPer ⊢
    refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
    · have hS : ![k 0 + 2 * Real.pi, k 1] - q = ![(k - q) 0 + 2 * Real.pi, (k - q) 1] := by
        ext i; fin_cases i <;> simp [sub_add_eq_add_sub]
      rw [hPPer.1 k, hS, hQPer.1 (k - q)]
    · have hS : ![k 0, k 1 + 2 * Real.pi] - q = ![(k - q) 0, (k - q) 1 + 2 * Real.pi] := by
        ext i; fin_cases i <;> simp [sub_add_eq_add_sub]
      rw [hPPer.2 k, hS, hQPer.2 (k - q)]
  have hPerQ : ∀ k : Fin 2 → ℝ,
      IsBZPeriodic (fun q ↦ v q * ((P (k + q) * Q k).trace).re) := fun k ↦ by
    rw [isBZPeriodic_iff] at hvPer hPPer ⊢
    refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩
    · have hA : k + ![q 0 + 2 * Real.pi, q 1] = ![(k + q) 0 + 2 * Real.pi, (k + q) 1] := by
        ext i; fin_cases i <;> simp [add_assoc]
      rw [hvPer.1 q, hA, hPPer.1 (k + q)]
    · have hA : k + ![q 0, q 1 + 2 * Real.pi] = ![(k + q) 0, (k + q) 1 + 2 * Real.pi] := by
        ext i; fin_cases i <;> simp [add_assoc]
      rw [hvPer.2 q, hA, hPPer.2 (k + q)]
  calc
    bzIntegral (fun k ↦ bzIntegral (fun q ↦ v q * ((P k * Q (k - q)).trace).re))
        = bzIntegral (fun q ↦ bzIntegral (fun k ↦ v q * ((P k * Q (k - q)).trace).re)) :=
          bzIntegral_swap (F := fun k q ↦ v q * ((P k * Q (k - q)).trace).re) hCont1
    _ = bzIntegral (fun q ↦ bzIntegral (fun k ↦ v q * ((P (k + q) * Q k).trace).re)) := by
          congr 1; funext q
          simpa only [add_sub_cancel_right] using (bzIntegral_comp_add_right (hPerK q) q).symm
    _ = bzIntegral (fun k ↦ bzIntegral (fun q ↦ v q * ((P (k + q) * Q k).trace).re)) :=
          bzIntegral_swap (F := fun q k ↦ v q * ((P (k + q) * Q k).trace).re) hCont2
    _ = bzIntegral (fun k ↦ bzIntegral (fun q ↦ v (-q) * ((P (k - q) * Q k).trace).re)) := by
          congr 1; funext k
          simpa only [sub_eq_add_neg] using (bzIntegral_comp_neg (hPerQ k)).symm

/-- Trace pairing identity expressing
$\mathrm{Re}\,\mathrm{tr}[V_{\mathrm{ex}}[v, P](\mathbf{k}) Q]$ as the momentum-space
Brillouin-zone integral of
$(v(\mathbf{q}) + v(-\mathbf{q}))\,\mathrm{Re}\,\mathrm{tr}[P(\mathbf{k} - \mathbf{q}) Q]$. -/
theorem re_trace_bzExactMeanFieldPotential_mul
    {v : (Fin 2 → ℝ) → ℝ} (hvCont : Continuous v)
    {P : (Fin 2 → ℝ) → Matrix n n ℂ} (hPCont : ∀ a b, Continuous (fun x ↦ P x a b))
    (k : Fin 2 → ℝ) (Q : Matrix n n ℂ) :
    ((bzExactMeanFieldPotential v P k * Q).trace).re =
      ((2 * Real.pi) ^ 2)⁻¹ *
        bzIntegral (fun q ↦ (v q + v (-q)) * ((P (k - q) * Q).trace).re) := by
  have hTerm : ∀ a b : n,
      (bzExactMeanFieldPotential v P k a b * Q b a).re =
        ((2 * Real.pi) ^ 2)⁻¹ *
          bzIntegral (fun q ↦ (v q + v (-q)) * (P (k - q) a b * Q b a).re) := fun a b ↦ by
    rw [bzExactMeanFieldPotential_apply, mul_assoc]
    have hContF : Continuous fun p : ℝ × ℝ ↦
        ((v ![p.1, p.2] + v (-![p.1, p.2]) : ℝ) : ℂ) * P (k - ![p.1, p.2]) a b :=
      (Complex.continuous_ofReal.comp
        ((hvCont.comp continuous_mk2).add (hvCont.comp continuous_mk2.neg))).mul
        ((hPCont a b).comp (continuous_const.sub continuous_mk2))
    have hOutCont : Continuous fun q₀ : ℝ ↦
        ∫ q₁ in (0 : ℝ)..(2 * Real.pi),
          ((v ![q₀, q₁] + v (-![q₀, q₁]) : ℝ) : ℂ) * P (k - ![q₀, q₁]) a b :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun q₀ q₁ ↦ ((v ![q₀, q₁] + v (-![q₀, q₁]) : ℝ) : ℂ) * P (k - ![q₀, q₁]) a b)
        hContF 0 (2 * Real.pi)
    let L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp ((ContinuousLinearMap.mul ℝ ℂ).flip (Q b a))
    have hL : ∀ z : ℂ, L z = (z * Q b a).re := fun z ↦ by simp [L]; ring
    rw [← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← hL,
      ← L.intervalIntegral_comp_comm (hOutCont.intervalIntegrable 0 (2 * Real.pi)), bzIntegral_def]
    congr 1
    refine intervalIntegral.integral_congr fun q₀ _ ↦ ?_
    have hInCont : Continuous fun q₁ : ℝ ↦
        ((v ![q₀, q₁] + v (-![q₀, q₁]) : ℝ) : ℂ) * P (k - ![q₀, q₁]) a b :=
      hContF.comp (Continuous.prodMk continuous_const continuous_id)
    rw [← L.intervalIntegral_comp_comm (hInCont.intervalIntegrable 0 (2 * Real.pi))]
    refine intervalIntegral.integral_congr fun q₁ _ ↦ ?_
    rw [hL, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hContEntry : ∀ a b : n,
      Continuous fun q : Fin 2 → ℝ ↦ (v q + v (-q)) * (P (k - q) a b * Q b a).re := fun a b ↦
    (hvCont.add (hvCont.comp continuous_neg)).mul (Complex.continuous_re.comp
      (((hPCont a b).comp (continuous_const.sub continuous_id)).mul continuous_const))
  have hSumInt : ∀ (s : Finset n) (F : n → (Fin 2 → ℝ) → ℝ),
      (∀ i ∈ s, Continuous (F i)) →
      (∑ i ∈ s, bzIntegral (F i)) = bzIntegral (fun q ↦ ∑ i ∈ s, F i q) := by
    intro s F hF; classical
    induction s using Finset.induction with
    | empty => simpa using (bzInt_const 0).symm
    | insert x s hx ih =>
      have hContS : Continuous fun q ↦ ∑ i ∈ s, F i q := by
        have hF' : ∀ i ∈ s, Continuous (F i) := fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
        fun_prop
      rw [Finset.sum_insert hx, ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
        ← bzInt_add (hF x (Finset.mem_insert_self x s)) hContS]
      congr 1; funext q; rw [Finset.sum_insert hx]
  calc
    ((bzExactMeanFieldPotential v P k * Q).trace).re
        = ∑ a : n, ∑ b : n, ((2 * Real.pi) ^ 2)⁻¹ *
            bzIntegral (fun q ↦ (v q + v (-q)) * (P (k - q) a b * Q b a).re) := by
          simp_rw [← hTerm]
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
    _ = ((2 * Real.pi) ^ 2)⁻¹ *
          bzIntegral (fun q ↦ (v q + v (-q)) * ((P (k - q) * Q).trace).re) := by
          simp_rw [← Finset.mul_sum]
          congr 1
          have hSumInner : ∀ a : n,
              (∑ b : n, bzIntegral (fun q ↦ (v q + v (-q)) * (P (k - q) a b * Q b a).re)) =
                bzIntegral (fun q ↦ ∑ b : n, (v q + v (-q)) * (P (k - q) a b * Q b a).re) :=
            fun a ↦ hSumInt Finset.univ _ (fun b _ ↦ hContEntry a b)
          simp_rw [hSumInner]
          rw [hSumInt Finset.univ _ (fun a _ ↦ by
            have hE := hContEntry a; fun_prop)]
          congr 1; funext q
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
            Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]

private lemma exactInteraction_variation_eq
    {v : (Fin 2 → ℝ) → ℝ} (hvCont : Continuous v) (hvPer : IsBZPeriodic v)
    {P Q : (Fin 2 → ℝ) → Matrix n n ℂ}
    (hPPer : IsBZPeriodic P) (hQPer : IsBZPeriodic Q)
    (hPCont : ∀ a b, Continuous (fun k ↦ P k a b))
    (hQCont : ∀ a b, Continuous (fun k ↦ Q k a b)) :
    ((2 * Real.pi) ^ 4)⁻¹ *
      bzIntegral (fun k ↦ bzIntegral (fun q ↦
        v q * (((Q k * P (k - q)).trace).re + ((P k * Q (k - q)).trace).re))) =
      ((2 * Real.pi) ^ 2)⁻¹ *
        bzIntegral (fun k ↦ ((bzExactMeanFieldPotential v P k * Q k).trace).re) := by
  have hContA : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      v p.2 * ((Q p.1 * P (p.1 - p.2)).trace).re :=
    (hvCont.comp continuous_snd).mul (continuous_re_trace_mul
      (fun a b ↦ (hQCont a b).comp continuous_fst)
      (fun a b ↦ (hPCont a b).comp (continuous_fst.sub continuous_snd)))
  have hContB : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      v p.2 * ((P p.1 * Q (p.1 - p.2)).trace).re :=
    (hvCont.comp continuous_snd).mul (continuous_re_trace_mul
      (fun a b ↦ (hPCont a b).comp continuous_fst)
      (fun a b ↦ (hQCont a b).comp (continuous_fst.sub continuous_snd)))
  have hContC : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      v (-p.2) * ((P (p.1 - p.2) * Q p.1).trace).re :=
    (hvCont.comp continuous_snd.neg).mul (continuous_re_trace_mul
      (fun a b ↦ (hPCont a b).comp (continuous_fst.sub continuous_snd))
      (fun a b ↦ (hQCont a b).comp continuous_fst))
  have hContA' : Continuous fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦
      v p.2 * ((P (p.1 - p.2) * Q p.1).trace).re :=
    (hvCont.comp continuous_snd).mul (continuous_re_trace_mul
      (fun a b ↦ (hPCont a b).comp (continuous_fst.sub continuous_snd))
      (fun a b ↦ (hQCont a b).comp continuous_fst))
  have hSplit :
      bzIntegral (fun k ↦ bzIntegral (fun q ↦
          v q * (((Q k * P (k - q)).trace).re + ((P k * Q (k - q)).trace).re))) =
        bzIntegral (fun k ↦ bzIntegral (fun q ↦
          (v q + v (-q)) * ((P (k - q) * Q k).trace).re)) := by
    have hIn : ∀ k : Fin 2 → ℝ,
        bzIntegral (fun q ↦
            v q * (((Q k * P (k - q)).trace).re + ((P k * Q (k - q)).trace).re)) =
          bzIntegral (fun q ↦ v q * ((Q k * P (k - q)).trace).re) +
            bzIntegral (fun q ↦ v q * ((P k * Q (k - q)).trace).re) := fun k ↦ by
      simp_rw [mul_add]
      exact bzInt_add (hContA.comp (Continuous.prodMk continuous_const continuous_id))
        (hContB.comp (Continuous.prodMk continuous_const continuous_id))
    simp_rw [hIn]
    rw [bzInt_add
        (continuous_bzIntegral_param (F := fun k q ↦ v q * ((Q k * P (k - q)).trace).re) hContA)
        (continuous_bzIntegral_param (F := fun k q ↦ v q * ((P k * Q (k - q)).trace).re) hContB),
      bzIntegral_formFactor_swap hvCont hvPer hPPer hQPer hPCont hQCont,
      show (fun k ↦ bzIntegral (fun q ↦ v q * ((Q k * P (k - q)).trace).re)) =
          fun k ↦ bzIntegral (fun q ↦ v q * ((P (k - q) * Q k).trace).re) from
        funext fun k ↦ by congr 1; funext q; rw [Matrix.trace_mul_comm],
      ← bzInt_add
        (continuous_bzIntegral_param (F := fun k q ↦ v q * ((P (k - q) * Q k).trace).re) hContA')
        (continuous_bzIntegral_param (F := fun k q ↦ v (-q) * ((P (k - q) * Q k).trace).re) hContC)]
    congr 1; funext k
    have hA'k : Continuous fun q ↦ v q * ((P (k - q) * Q k).trace).re :=
      hContA'.comp (Continuous.prodMk continuous_const continuous_id)
    have hCk : Continuous fun q ↦ v (-q) * ((P (k - q) * Q k).trace).re :=
      hContC.comp (Continuous.prodMk continuous_const continuous_id)
    rw [← bzInt_add hA'k hCk]
    congr 1; funext q; ring
  have hRew :
      bzIntegral (fun k ↦ ((bzExactMeanFieldPotential v P k * Q k).trace).re) =
        ((2 * Real.pi) ^ 2)⁻¹ *
          bzIntegral (fun k ↦ bzIntegral (fun q ↦
            (v q + v (-q)) * ((P (k - q) * Q k).trace).re)) := by
    simp_rw [re_trace_bzExactMeanFieldPotential_mul hvCont hPCont]
    exact bzInt_const_mul _ _
  rw [hSplit, hRew]
  ring

private lemma exactFunctionalDeriv_pairing_eq (lamT : ℝ)
    {T : (Fin 2 → ℝ) → Matrix n n ℂ} (hTCont : ∀ a b, Continuous (fun k ↦ T k a b))
    {v : (Fin 2 → ℝ) → ℝ} (hvCont : Continuous v)
    {P Q : (Fin 2 → ℝ) → Matrix n n ℂ}
    (hPCont : ∀ a b, Continuous (fun k ↦ P k a b))
    (hQCont : ∀ a b, Continuous (fun k ↦ Q k a b)) :
    bzIntegral (fun k ↦ ((bzExactFunctionalDeriv lamT T v P k * Q k).trace).re) =
      lamT * (((2 * Real.pi) ^ 2)⁻¹ * bzIntegral (fun k ↦ ((T k * Q k).trace).re)) -
        ((2 * Real.pi) ^ 2)⁻¹ *
          bzIntegral (fun k ↦ ((bzExactMeanFieldPotential v P k * Q k).trace).re) := by
  have hContTQ : Continuous fun k ↦ lamT * ((T k * Q k).trace).re :=
    continuous_const.mul (continuous_re_trace_mul hTCont hQCont)
  have hContVQ : Continuous fun k ↦ ((bzExactMeanFieldPotential v P k * Q k).trace).re := by
    simp_rw [re_trace_bzExactMeanFieldPotential_mul hvCont hPCont]
    exact continuous_const.mul (continuous_bzIntegral_param
      (F := fun k q ↦ (v q + v (-q)) * ((P (k - q) * Q k).trace).re)
      (((hvCont.comp continuous_snd).add (hvCont.comp continuous_snd.neg)).mul
        (continuous_re_trace_mul
          (fun a b ↦ (hPCont a b).comp (continuous_fst.sub continuous_snd))
          (fun a b ↦ (hQCont a b).comp continuous_fst))))
  have hPt : (fun k ↦ ((bzExactFunctionalDeriv lamT T v P k * Q k).trace).re) =
      fun k ↦ ((2 * Real.pi) ^ 2)⁻¹ *
        (lamT * ((T k * Q k).trace).re - ((bzExactMeanFieldPotential v P k * Q k).trace).re) := by
    funext k
    rw [bzExactFunctionalDeriv_def, Matrix.smul_mul, Matrix.trace_smul, sub_mul,
      Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul]
    simp only [← Complex.ofReal_inv, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.sub_re]
  rw [hPt, bzInt_const_mul, bzInt_sub hContTQ hContVQ, bzInt_const_mul]
  ring

private lemma hasDerivAt_bzExactHartreeFockEnergy_of_timeDeriv (lamT : ℝ)
    {T : (Fin 2 → ℝ) → Matrix n n ℂ} (hTCont : ∀ a b, Continuous (fun k ↦ T k a b))
    {v : (Fin 2 → ℝ) → ℝ} (hvCont : Continuous v) (hvPer : IsBZPeriodic v)
    {P P' : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ} {t₀ : ℝ}
    (hPPer : IsBZPeriodic (P t₀)) (hP'Per : IsBZPeriodic (P' t₀))
    (hPCont : ∀ a b, Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.1 p.2 a b))
    (hP'Cont : ∀ a b, Continuous (fun p : ℝ × (Fin 2 → ℝ) ↦ P' p.1 p.2 a b))
    (hPDeriv : ∀ t k a b, HasDerivAt (fun s ↦ P s k a b) (P' t k a b) t) :
    HasDerivAt (fun t ↦ bzExactHartreeFockEnergy lamT T v (P t))
      (bzIntegral (fun k ↦ ((bzExactFunctionalDeriv lamT T v (P t₀) k * P' t₀ k).trace).re))
      t₀ := by
  have hKin : HasDerivAt (fun t ↦ bzKineticEnergy T (P t))
      (((2 * Real.pi) ^ 2)⁻¹ * bzIntegral (fun k ↦ ((T k * P' t₀ k).trace).re)) t₀ := by
    have hInt : HasDerivAt (fun t ↦ bzIntegral (fun k ↦ ((T k * P t k).trace).re))
        (bzIntegral (fun k ↦ ((T k * P' t₀ k).trace).re)) t₀ :=
      hasDerivAt_bzIntegral (F := fun t k ↦ ((T k * P t k).trace).re)
        (F' := fun t k ↦ ((T k * P' t k).trace).re) t₀
        (continuous_re_trace_mul (fun a b ↦ (hTCont a b).comp continuous_snd) hPCont)
        (continuous_re_trace_mul (fun a b ↦ (hTCont a b).comp continuous_snd) hP'Cont)
        fun t k ↦ by
          have hC : HasDerivAt (fun s ↦ (T k * P s k).trace) ((T k * P' t k).trace) t := by
            have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun a : n ↦ fun _ ↦
              HasDerivAt.fun_sum (u := Finset.univ) fun b : n ↦ fun _ ↦
                (hPDeriv t k b a).const_mul (T k a b)
            convert hSum using 1
            · funext s; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
            · simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
          have hRe := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hC
          exact hRe.congr_deriv (by simp)
    simpa only [bzKineticEnergy_def] using hInt.const_mul (((2 * Real.pi) ^ 2)⁻¹)
  let F : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun t k q ↦ v q * (formFactor (P t) k q).re
  let F' : ℝ → (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun t k q ↦
    v q * (((P' t k * P t (k - q)).trace).re + ((P t k * P' t (k - q)).trace).re)
  have hSub : Continuous fun p : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) ↦ (p.1.1, p.1.2 - p.2) :=
    Continuous.prodMk (continuous_fst.comp continuous_fst)
      ((continuous_snd.comp continuous_fst).sub continuous_snd)
  have hFCont : Continuous fun p : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) ↦ F p.1.1 p.1.2 p.2 := by
    rw [show (fun p : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) ↦ F p.1.1 p.1.2 p.2) =
        fun p ↦ v p.2 * ((P p.1.1 p.1.2 * P p.1.1 (p.1.2 - p.2)).trace).re from
      funext fun p ↦ by simp [F, formFactor_apply]]
    exact (hvCont.comp continuous_snd).mul (continuous_re_trace_mul
      (fun a b ↦ (hPCont a b).comp continuous_fst) (fun a b ↦ (hPCont a b).comp hSub))
  have hF'Cont : Continuous fun p : (ℝ × (Fin 2 → ℝ)) × (Fin 2 → ℝ) ↦ F' p.1.1 p.1.2 p.2 :=
    (hvCont.comp continuous_snd).mul
      ((continuous_re_trace_mul (fun a b ↦ (hP'Cont a b).comp continuous_fst)
          (fun a b ↦ (hPCont a b).comp hSub)).add
        (continuous_re_trace_mul (fun a b ↦ (hPCont a b).comp continuous_fst)
          (fun a b ↦ (hP'Cont a b).comp hSub)))
  have hFDeriv : ∀ t k q, HasDerivAt (fun s ↦ F s k q) (F' t k q) t := fun t k q ↦ by
    have hC : HasDerivAt (fun s ↦ (P s k * P s (k - q)).trace)
        ((P' t k * P t (k - q)).trace + (P t k * P' t (k - q)).trace) t := by
      have hSum := HasDerivAt.fun_sum (u := Finset.univ) fun a : n ↦ fun _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun b : n ↦ fun _ ↦
          (hPDeriv t k a b).fun_mul (hPDeriv t (k - q) b a)
      convert hSum using 1
      · funext s; simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      · simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_add_distrib]
    have hRe : HasDerivAt (fun s ↦ (formFactor (P s) k q).re)
        (((P' t k * P t (k - q)).trace).re + ((P t k * P' t (k - q)).trace).re) t := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hC
      simp only [formFactor_apply]
      exact h1.congr_deriv (by simp)
    exact hRe.const_mul (v q)
  have hTot := (hKin.const_mul lamT).fun_sub
    ((hasDerivAt_bzIntegral_bzIntegral t₀ hFCont hF'Cont hFDeriv).const_mul (((2 * Real.pi) ^ 4)⁻¹))
  simp only [bzExactHartreeFockEnergy_def]
  refine hTot.congr_deriv ?_
  have hPt0Cont : ∀ a b, Continuous (fun k ↦ P t₀ k a b) := fun a b ↦
    (hPCont a b).comp (Continuous.prodMk continuous_const continuous_id)
  have hP't0Cont : ∀ a b, Continuous (fun k ↦ P' t₀ k a b) := fun a b ↦
    (hP'Cont a b).comp (Continuous.prodMk continuous_const continuous_id)
  simp only [F']
  rw [exactInteraction_variation_eq hvCont hvPer hPPer hP'Per hPt0Cont hP't0Cont,
    exactFunctionalDeriv_pairing_eq lamT hTCont hvCont hPt0Cont hP't0Cont]

/-- Exact Gateaux directional derivative of `bzExactHartreeFockEnergy` (`eq:HS`,
`arxiv_v2.tex:163-171`) along any continuous $2\pi$-periodic variation $P + s\,\delta P$:
$\left.\frac{d}{ds}\right|_{s=0} H_S[P + s\,\delta P] =
\int_{\mathrm{BZ}^2} \mathrm{Re}\,\mathrm{tr}\!\left[\frac{\delta H_S}{\delta P(\mathbf{k})}\,
\delta P(\mathbf{k})\right] d^2\mathbf{k}$. -/
theorem hasDerivAt_bzExactHartreeFockEnergy_line (lamT : ℝ)
    {T : (Fin 2 → ℝ) → Matrix n n ℂ} (hTCont : ∀ a b, Continuous (fun k ↦ T k a b))
    {v : (Fin 2 → ℝ) → ℝ} (hvCont : Continuous v) (hvPer : IsBZPeriodic v)
    {P δP : (Fin 2 → ℝ) → Matrix n n ℂ}
    (hPPer : IsBZPeriodic P) (hδPPer : IsBZPeriodic δP)
    (hPCont : ∀ a b, Continuous (fun k ↦ P k a b))
    (hδPCont : ∀ a b, Continuous (fun k ↦ δP k a b)) :
    HasDerivAt (fun s : ℝ ↦ bzExactHartreeFockEnergy lamT T v (fun k ↦ P k + s • δP k))
      (bzIntegral (fun k ↦ ((bzExactFunctionalDeriv lamT T v P k * δP k).trace).re)) 0 := by
  have hMain := hasDerivAt_bzExactHartreeFockEnergy_of_timeDeriv lamT hTCont hvCont hvPer
    (P := fun s k ↦ P k + s • δP k) (P' := fun _ k ↦ δP k) (t₀ := 0)
    (by simpa using hPPer) hδPPer
    (fun a b ↦ by
      have h1 : (fun p : ℝ × (Fin 2 → ℝ) ↦ (P p.2 + p.1 • δP p.2) a b) =
          fun p ↦ P p.2 a b + (p.1 : ℂ) * δP p.2 a b := funext fun p ↦ by
        simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      rw [h1]
      exact ((hPCont a b).comp continuous_snd).add
        ((Complex.continuous_ofReal.comp continuous_fst).mul ((hδPCont a b).comp continuous_snd)))
    (fun a b ↦ (hδPCont a b).comp continuous_snd)
    (fun t k a b ↦ by
      have h1 : (fun s : ℝ ↦ (P k + s • δP k) a b) =
          fun s : ℝ ↦ P k a b + (s : ℂ) * δP k a b :=
        funext fun s ↦ by simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      rw [h1]
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (δP k a b)).const_add (P k a b))
  simpa using hMain

/-- Exact time derivative of `bzExactHartreeFockEnergy` (`eq:HS`, `arxiv_v2.tex:163-171`) along
any jointly $C^1$ $2\pi$-periodic family $P : \mathbb{R} \times \mathbb{R}^2 \to M_n(\mathbb{C})$:
$\frac{d}{dt} H_S[P(t)] = \int_{\mathrm{BZ}^2} \mathrm{Re}\,\mathrm{tr}\!\left[
\frac{\delta H_S}{\delta P(t, \mathbf{k})}\,\dot{P}(t, \mathbf{k})\right] d^2\mathbf{k}$. -/
theorem hasDerivAt_bzExactHartreeFockEnergy_along_family (lamT : ℝ)
    {T : (Fin 2 → ℝ) → Matrix n n ℂ} (hTCont : ∀ a b, Continuous (fun k ↦ T k a b))
    {v : (Fin 2 → ℝ) → ℝ} (hvCont : Continuous v) (hvPer : IsBZPeriodic v)
    {P : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ} {dP : (Fin 2 → ℝ) → Matrix n n ℂ} {t₀ : ℝ}
    (hPPer : ∀ t, IsBZPeriodic (P t))
    (hPC1 : ∀ a b, ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.1 p.2 a b))
    (hdP : ∀ k a b, HasDerivAt (fun t ↦ P t k a b) (dP k a b) t₀) :
    HasDerivAt (fun t ↦ bzExactHartreeFockEnergy lamT T v (P t))
      (bzIntegral (fun k ↦ ((bzExactFunctionalDeriv lamT T v (P t₀) k * dP k).trace).re)) t₀ := by
  let P' : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ := fun t k ↦
    Matrix.of fun a b ↦ deriv (fun s ↦ P s k a b) t
  have hEqP' : P' t₀ = dP := funext fun k ↦ Matrix.ext fun a b ↦ (hdP k a b).deriv
  have hdPPer : IsBZPeriodic (P' t₀) := by
    rw [hEqP', isBZPeriodic_iff]
    refine ⟨fun k ↦ Matrix.ext fun a b ↦ ?_, fun k ↦ Matrix.ext fun a b ↦ ?_⟩
    · have h1 := hdP ![k 0 + 2 * Real.pi, k 1] a b
      rw [show (fun t ↦ P t ![k 0 + 2 * Real.pi, k 1] a b) = fun t ↦ P t k a b from
        funext fun t ↦ congr_fun (congr_fun (((isBZPeriodic_iff _).mp (hPPer t)).1 k) a) b] at h1
      exact h1.unique (hdP k a b)
    · have h1 := hdP ![k 0, k 1 + 2 * Real.pi] a b
      rw [show (fun t ↦ P t ![k 0, k 1 + 2 * Real.pi] a b) = fun t ↦ P t k a b from
        funext fun t ↦ congr_fun (congr_fun (((isBZPeriodic_iff _).mp (hPPer t)).2 k) a) b] at h1
      exact h1.unique (hdP k a b)
  have hMain := hasDerivAt_bzExactHartreeFockEnergy_of_timeDeriv lamT hTCont hvCont hvPer
    (P := P) (P' := P') (t₀ := t₀) (hPPer t₀) hdPPer
    (fun a b ↦ (hPC1 a b).continuous) (fun a b ↦ continuous_timeDeriv_of_jointC1 (hPC1 a b))
    (fun t k a b ↦ by
      have hd := ((hPC1 a b).differentiable one_ne_zero (t, k)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_prodMk_fst t k)
      simpa only [P', Matrix.of_apply, Function.comp_def] using hd.differentiableAt.hasDerivAt)
  rwa [hEqP'] at hMain

end ExactDerivatives

/-! ### 3. Exact Metriplectic Lyapunov Dissipation and Monotonicity -/

section ExactLyapunov

variable {n : Type*} [Fintype n]

/-- Instantaneous Brillouin-zone Lyapunov dissipation for the exact lattice Hartree-Fock energy
functional (`eq: metriplectic-flow-Chern` + `eq:HS`, `arxiv_v2.tex:153-171`): along any smooth
$2\pi$-periodic Slater-projector trajectory solving the exact metriplectic flow,
$\frac{d}{dt} H_S[P(t)] = -\gamma \int_{\mathrm{BZ}^2} \mathrm{Re}\,\mathrm{tr}\!\left(
\Pi_{P(\mathbf{k})}\!\left(\frac{\delta H_S}{\delta P(\mathbf{k})}\right)^2\right)
d^2\mathbf{k}$. -/
theorem hasDerivAt_bzExactHartreeFockEnergy_along_metriplecticFlow [DecidableEq n] (γ lamT : ℝ)
    {T : (Fin 2 → ℝ) → Matrix n n ℂ} (hTCont : ∀ a b, Continuous (fun k ↦ T k a b))
    {v : (Fin 2 → ℝ) → ℝ} (hvCont : Continuous v) (hvPer : IsBZPeriodic v)
    {P : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ} {t₀ : ℝ}
    (hPPer : ∀ t, IsBZPeriodic (P t))
    (hPC1 : ∀ a b, ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.1 p.2 a b))
    (hSlater : ∀ k, IsSlaterProjector (P t₀ k))
    (hFlow : ∀ k a b, HasDerivAt (fun t ↦ P t k a b)
      (metriplecticFlowRHS γ (bzExactFunctionalDeriv lamT T v (P t₀) k) (P t₀ k) a b) t₀) :
    HasDerivAt (fun t ↦ bzExactHartreeFockEnergy lamT T v (P t))
      (-γ * bzIntegral (fun k ↦
        ((grassmannianProj (P t₀ k)
          (bzExactFunctionalDeriv lamT T v (P t₀) k) ^ 2).trace).re)) t₀ := by
  have hMain := hasDerivAt_bzExactHartreeFockEnergy_along_family lamT hTCont hvCont hvPer
    hPPer hPC1 hFlow
  refine hMain.congr_deriv ?_
  rw [← bzInt_const_mul]
  congr 1; funext k
  rw [sq, re_trace_mul_metriplecticFlowRHS_eq γ (hSlater k).isIdempotentElem]

/-- Global Lyapunov monotonicity (`AntitoneOn`) of the exact lattice Hartree-Fock energy
functional `bzExactHartreeFockEnergy` (`eq:HS`) on $[a, b]$ along any smooth $2\pi$-periodic
Slater-projector trajectory solving the exact metriplectic flow (`eq: metriplectic-flow-Chern`,
`arxiv_v2.tex:153-171`) for $\gamma \ge 0$. -/
theorem antitoneOn_bzExactHartreeFockEnergy_along_metriplecticFlow {γ : ℝ} (hγ : 0 ≤ γ)
    (lamT : ℝ)
    {T : (Fin 2 → ℝ) → Matrix n n ℂ} (hTHerm : ∀ k, (T k).IsHermitian)
    (hTCont : ∀ a b, Continuous (fun k ↦ T k a b))
    {v : (Fin 2 → ℝ) → ℝ} (hvCont : Continuous v) (hvPer : IsBZPeriodic v)
    {P : ℝ → (Fin 2 → ℝ) → Matrix n n ℂ} {a b : ℝ}
    (hPPer : ∀ t, IsBZPeriodic (P t))
    (hPC1 : ∀ r c, ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.1 p.2 r c))
    (hSlater : ∀ t ∈ Set.Icc a b, ∀ k, IsSlaterProjector (P t k))
    (hFlow : ∀ t ∈ Set.Icc a b, ∀ k r c, HasDerivAt (fun s ↦ P s k r c)
      (metriplecticFlowRHS γ (bzExactFunctionalDeriv lamT T v (P t) k) (P t k) r c) t) :
    AntitoneOn (fun t ↦ bzExactHartreeFockEnergy lamT T v (P t)) (Set.Icc a b) := by
  have : DecidableEq n := Classical.decEq n
  have hD : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun s ↦ bzExactHartreeFockEnergy lamT T v (P s))
        (-γ * bzIntegral (fun k ↦
          ((grassmannianProj (P t k)
            (bzExactFunctionalDeriv lamT T v (P t) k) ^ 2).trace).re)) t :=
    fun t ht ↦ hasDerivAt_bzExactHartreeFockEnergy_along_metriplecticFlow γ lamT hTCont hvCont
      hvPer hPPer hPC1 (hSlater t ht) (hFlow t ht)
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b)
    (fun t ht ↦ (hD t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hD t (interior_subset ht)).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
  have htIcc := interior_subset ht
  rw [(hD t htIcc).deriv]
  have hPtCont : ∀ r c, Continuous (fun k ↦ P t k r c) := fun r c ↦
    (hPC1 r c).continuous.comp (Continuous.prodMk continuous_const continuous_id)
  have hIntNN : 0 ≤ bzIntegral (fun k ↦
      ((grassmannianProj (P t k)
        (bzExactFunctionalDeriv lamT T v (P t) k) ^ 2).trace).re) := by
    refine bzInt_nonneg fun k _ ↦ ?_
    have hFH := isHermitian_bzExactFunctionalDeriv lamT k (hTHerm k) hvCont
      (fun x ↦ (hSlater t htIcc x).isHermitian) hPtCont
    rw [sq]
    exact re_trace_mul_self_nonneg_of_isHermitian
      (isHermitian_grassmannianProj (hSlater t htIcc k).isHermitian hFH)
  nlinarith

end ExactLyapunov

/-! ### 4. Extended Hubbard Potential and Concrete Non-Vacuity Witness -/

section ExtendedHubbardWitness

/-- The extended Hubbard interaction potential $v(\mathbf{q}) = U + 2V(\cos q_x + \cos q_y)$
(`arxiv_v2.tex:246`) is $2\pi$-periodic on the Brillouin zone. -/
theorem isBZPeriodic_extendedHubbardPotential (U V : ℝ) :
    IsBZPeriodic (extendedHubbardPotential U V) := by
  rw [isBZPeriodic_iff]
  refine ⟨fun q ↦ ?_, fun q ↦ ?_⟩ <;> simp [extendedHubbardPotential_def, Real.cos_add_two_pi]

/-- The extended Hubbard interaction potential $v(\mathbf{q}) = U + 2V(\cos q_x + \cos q_y)$
is continuous on $\mathbb{R}^2$. -/
theorem continuous_extendedHubbardPotential (U V : ℝ) :
    Continuous (extendedHubbardPotential U V) := by
  rw [show extendedHubbardPotential U V =
      fun q : Fin 2 → ℝ ↦ U + 2 * V * (Real.cos (q 0) + Real.cos (q 1)) from
    funext fun q ↦ extendedHubbardPotential_def U V q]
  fun_prop

private lemma integral_const_add_cos (a b : ℝ) :
    (∫ q in (0 : ℝ)..(2 * Real.pi), ((a : ℂ) + (b : ℂ) * (Real.cos q : ℂ))) =
      ((2 * Real.pi * a : ℝ) : ℂ) := by
  have hCos : (∫ q in (0 : ℝ)..(2 * Real.pi), Real.cos q) = 0 := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := Real.sin) (f' := Real.cos) (a := 0) (b := 2 * Real.pi)
      (fun x _ ↦ Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi))
    simpa [Real.sin_two_pi, Real.sin_zero] using h
  have hC1 : IntervalIntegrable (fun _ : ℝ ↦ (a : ℂ)) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hC2 : IntervalIntegrable (fun q : ℝ ↦ (b : ℂ) * (Real.cos q : ℂ)) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Complex.continuous_ofReal.comp Real.continuous_cos)).intervalIntegrable
      _ _
  rw [intervalIntegral.integral_add hC1 hC2, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul,
    show (fun q : ℝ ↦ (Real.cos q : ℂ)) = fun q ↦ Complex.ofRealCLM (Real.cos q) from rfl,
    Complex.ofRealCLM.intervalIntegral_comp_comm
      (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi)),
    hCos]
  simp [Complex.real_smul, Complex.ofReal_mul]

private lemma bzExactMeanFieldPotential_extendedHubbard_const {n : Type*} (U V : ℝ)
    (P₀ : Matrix n n ℂ) (k : Fin 2 → ℝ) :
    bzExactMeanFieldPotential (extendedHubbardPotential U V) (fun _ ↦ P₀) k =
      ((2 * U : ℝ) : ℂ) • P₀ := by
  have hEven : ∀ q : Fin 2 → ℝ,
      extendedHubbardPotential U V (-q) = extendedHubbardPotential U V q := fun q ↦ by
    simp [extendedHubbardPotential_def, Real.cos_neg]
  rw [bzExactMeanFieldPotential_eq_two_mul_of_even hEven]
  ext a b
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hIn : ∀ q₀ : ℝ,
      (∫ q₁ in (0 : ℝ)..(2 * Real.pi), (extendedHubbardPotential U V ![q₀, q₁] : ℂ) * P₀ a b) =
        (((2 * Real.pi * U : ℝ) : ℂ) +
          ((2 * Real.pi * (2 * V) : ℝ) : ℂ) * (Real.cos q₀ : ℂ)) * P₀ a b := fun q₀ ↦ by
    rw [intervalIntegral.integral_mul_const]
    congr 1
    rw [show (fun q₁ : ℝ ↦ (extendedHubbardPotential U V ![q₀, q₁] : ℂ)) =
        fun q₁ ↦ (((U + 2 * V * Real.cos q₀ : ℝ) : ℂ) + ((2 * V : ℝ) : ℂ) * (Real.cos q₁ : ℂ)) from
      funext fun q₁ ↦ by rw [extendedHubbardPotential_def]; simp; ring,
      integral_const_add_cos]
    push_cast; ring
  simp_rw [hIn]
  rw [intervalIntegral.integral_mul_const, integral_const_add_cos]
  have hPi : ((2 * Real.pi : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 (by exact_mod_cast Real.two_pi_pos.ne')
  push_cast; field_simp [hPi]

/-- Concrete non-vacuity witness for the exact lattice Hartree-Fock metriplectic flow with the
extended Hubbard interaction $v(\mathbf{q}) = U + 2V(\cos q_x + \cos q_y)$
(`arxiv_v2.tex:153-171, 246`): exhibits an explicit globally smooth, $2\pi$-periodic rank-$1$
Slater-projector trajectory $P(t, \mathbf{k})$ solving the exact metriplectic flow for
$T(\mathbf{k}) = \sigma_z$, verifying even parity and periodicity of $v$, Hermiticity of
$V_{\mathrm{ex}}$ and $\frac{\delta H_S}{\delta P}$, global `AntitoneOn` monotonicity for
$\gamma \ge 0$, and the exact strictly dissipative rate
$\left.\frac{d}{dt}\right|_{t=0} H_S[P(t)] = -\frac{2\gamma \lambda_T^2}{(2\pi)^2}$. -/
theorem bzExactHartreeFock_extendedHubbard_witness (U V lamT γ : ℝ) :
    let v : (Fin 2 → ℝ) → ℝ := extendedHubbardPotential U V
    let T : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ !![(1 : ℂ), 0; 0, -1]
    let c : ℝ := lamT / (2 * Real.pi) ^ 2
    let α : ℝ := 2 * γ * c
    let ω : ℝ := -2 * c
    let P : ℝ → (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ := fun t _ ↦
      !![(((1 + Real.exp (2 * α * t))⁻¹ : ℝ) : ℂ),
         Complex.exp (((α : ℂ) + I * (ω : ℂ)) * (t : ℂ)) *
           (((1 + Real.exp (2 * α * t))⁻¹ : ℝ) : ℂ);
         Complex.exp (((α : ℂ) - I * (ω : ℂ)) * (t : ℂ)) *
           (((1 + Real.exp (2 * α * t))⁻¹ : ℝ) : ℂ),
         (((Real.exp (2 * α * t) * (1 + Real.exp (2 * α * t))⁻¹ : ℝ) : ℂ))]
    (∀ q, v (-q) = v q) ∧
      IsBZPeriodic v ∧
      (∀ t k, (bzExactMeanFieldPotential v (P t) k).IsHermitian ∧
        (bzExactFunctionalDeriv lamT T v (P t) k).IsHermitian) ∧
      (∀ t, IsBZPeriodic (P t)) ∧
      (∀ t k, IsRankSlaterProjector 1 (P t k)) ∧
      (∀ t k a b, HasDerivAt (fun s ↦ P s k a b)
        (metriplecticFlowRHS γ (bzExactFunctionalDeriv lamT T v (P t) k) (P t k) a b) t) ∧
      HasDerivAt (fun t ↦ bzExactHartreeFockEnergy lamT T v (P t))
        (-(2 * γ * lamT ^ 2 / (2 * Real.pi) ^ 2)) 0 ∧
      (0 ≤ γ → ∀ a b,
        AntitoneOn (fun t ↦ bzExactHartreeFockEnergy lamT T v (P t)) (Set.Icc a b)) := by
  intro v T c α ω P
  have hvEven : ∀ q, v (-q) = v q := fun q ↦ by simp [v, extendedHubbardPotential_def, Real.cos_neg]
  have hvPer : IsBZPeriodic v := isBZPeriodic_extendedHubbardPotential U V
  have hvCont : Continuous v := continuous_extendedHubbardPotential U V
  have hTHerm : ∀ k, (T k).IsHermitian := fun _ ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T]
  have hTCont : ∀ a b, Continuous (fun k ↦ T k a b) := fun _ _ ↦ continuous_const
  have hDenNe : ∀ t : ℝ, (1 + Real.exp (2 * α * t) : ℝ) ≠ 0 := fun t ↦ by positivity
  have hDenNeC : ∀ t : ℝ, (1 : ℂ) + Complex.exp (2 * (α : ℂ) * (t : ℂ)) ≠ 0 := fun t ↦ by
    have h : ((1 + Real.exp (2 * α * t) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hDenNe t)
    simpa [Complex.ofReal_exp] using h
  have hExpProd : ∀ t : ℝ,
      Complex.exp (((α : ℂ) + I * (ω : ℂ)) * (t : ℂ)) *
          Complex.exp (((α : ℂ) - I * (ω : ℂ)) * (t : ℂ)) =
        Complex.exp (2 * (α : ℂ) * (t : ℂ)) := fun t ↦ by
    rw [← Complex.exp_add]; congr 1; ring
  have hRankSlater : ∀ t k, IsRankSlaterProjector 1 (P t k) := fun t _ ↦ by
    rw [isRankSlaterProjector_iff, isSlaterProjector_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j
      · simp [P, -Complex.ofReal_exp]
      · simp [P, -Complex.ofReal_exp, ← Complex.exp_conj]
      · simp [P, -Complex.ofReal_exp, -mul_eq_mul_right_iff, ← Complex.exp_conj]; rfl
      · simp [P, -Complex.ofReal_exp]
    · ext i j
      have hD := hDenNeC t
      have hD' : (1 : ℂ) + Complex.exp ((α : ℂ) * (t : ℂ) * 2) ≠ 0 := by
        rw [show (α : ℂ) * (t : ℂ) * 2 = 2 * (α : ℂ) * (t : ℂ) by ring]; exact hD
      have hE' : Complex.exp ((t : ℂ) * ((α : ℂ) + I * (ω : ℂ))) *
          Complex.exp ((t : ℂ) * ((α : ℂ) - I * (ω : ℂ))) =
            Complex.exp (2 * (α : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have hE2' : Complex.exp (((α : ℂ) - I * (ω : ℂ)) * (t : ℂ)) *
          Complex.exp ((t : ℂ) * ((α : ℂ) + I * (ω : ℂ))) =
            Complex.exp ((α : ℂ) * (t : ℂ) * 2) := by
        rw [← Complex.exp_add]; congr 1; ring
      fin_cases i <;> fin_cases j
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hD]
        rw [hE']
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hD]
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hD]
      · simp [P, Matrix.mul_apply, Fin.sum_univ_two]
        field_simp [hD']
        rw [hE2']; ring
    · simp only [P, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one]
      have hD := hDenNeC t; push_cast; field_simp [hD]
  have hSlater : ∀ t k, IsSlaterProjector (P t k) := fun t k ↦
    ((isRankSlaterProjector_iff 1 (P t k)).mp (hRankSlater t k)).1
  have hPPer : ∀ t, IsBZPeriodic (P t) := fun _ ↦
    (isBZPeriodic_iff _).mpr ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hPC1 : ∀ a b, ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ P p.1 p.2 a b) := fun a b ↦ by
    have hDenC1 : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ (1 + Real.exp (2 * α * p.1))⁻¹) :=
      (contDiff_const.add (Real.contDiff_exp.comp
        (contDiff_const.mul contDiff_fst))).inv fun p ↦ hDenNe p.1
    have hDenCC1 : ContDiff ℝ 1
        (fun p : ℝ × (Fin 2 → ℝ) ↦ (((1 + Real.exp (2 * α * p.1))⁻¹ : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp hDenC1
    have hExpC1 : ∀ z : ℂ, ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ Complex.exp (z * (p.1 : ℂ))) :=
      fun z ↦ (Complex.contDiff_exp (𝕜 := ℝ)).comp
        (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_fst))
    fin_cases a <;> fin_cases b
    · simpa [P] using hDenCC1
    · simpa [P] using (hExpC1 ((α : ℂ) + I * (ω : ℂ))).mul hDenCC1
    · simpa [P] using (hExpC1 ((α : ℂ) - I * (ω : ℂ))).mul hDenCC1
    · have hNumC1 : ContDiff ℝ 1 (fun p : ℝ × (Fin 2 → ℝ) ↦ Real.exp (2 * α * p.1)) :=
        Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)
      have hProdC1 : ContDiff ℝ 1
          (fun p : ℝ × (Fin 2 → ℝ) ↦
            (((Real.exp (2 * α * p.1) * (1 + Real.exp (2 * α * p.1))⁻¹ : ℝ) : ℂ))) :=
        Complex.ofRealCLM.contDiff.comp (hNumC1.mul hDenC1)
      simpa [P] using hProdC1
  have hHerm : ∀ t k, (bzExactMeanFieldPotential v (P t) k).IsHermitian ∧
      (bzExactFunctionalDeriv lamT T v (P t) k).IsHermitian := fun t k ↦
    ⟨isHermitian_bzExactMeanFieldPotential hvCont (fun x ↦ (hSlater t x).isHermitian)
        (fun _ _ ↦ continuous_const) k,
      isHermitian_bzExactFunctionalDeriv lamT k (hTHerm k) hvCont
        (fun x ↦ (hSlater t x).isHermitian) (fun _ _ ↦ continuous_const)⟩
  have hFD : ∀ t k, bzExactFunctionalDeriv lamT T v (P t) k =
      (c : ℂ) • T k - ((((2 * Real.pi) ^ 2 : ℝ)⁻¹ * (2 * U) : ℝ) : ℂ) • P t k := fun t k ↦ by
    rw [bzExactFunctionalDeriv_def, bzExactMeanFieldPotential_extendedHubbard_const U V (P t k) k,
      smul_sub, smul_smul, smul_smul]
    congr 1
    · congr 1; simp [c, div_eq_inv_mul]
    · congr 1; push_cast; ring
  have hFlow : ∀ t k a b, HasDerivAt (fun s ↦ P s k a b)
      (metriplecticFlowRHS γ (bzExactFunctionalDeriv lamT T v (P t) k) (P t k) a b) t := by
    intro t k a b
    have hRHS : metriplecticFlowRHS γ (bzExactFunctionalDeriv lamT T v (P t) k) (P t k) =
        (c : ℂ) • metriplecticFlowRHS γ (T k) (P t k) := by
      rw [hFD t k, metriplecticFlowRHS_def, metriplecticFlowRHS_def, matrixComm_sub_right,
        matrixComm_smul_right, matrixComm_smul_right, matrixComm_self, smul_zero, sub_zero,
        grassmannianProj_sub, grassmannianProj_smul_right, grassmannianProj_smul_right,
        grassmannianProj_self, smul_zero, sub_zero, smul_sub, smul_comm I (c : ℂ),
        smul_comm (γ : ℂ) (c : ℂ)]
    rw [hRHS]
    have hExpReal : HasDerivAt (fun s : ℝ ↦ Real.exp (2 * α * s))
        (2 * α * Real.exp (2 * α * t)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * α * s) (2 * α) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * α)
      simpa [mul_comm] using hlin.exp
    have hInvReal : HasDerivAt (fun s : ℝ ↦ (1 + Real.exp (2 * α * s))⁻¹)
        (-(2 * α * Real.exp (2 * α * t)) / (1 + Real.exp (2 * α * t)) ^ 2) t :=
      (hExpReal.const_add 1).fun_inv (hDenNe t)
    have hInvC := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hInvReal
    have hExpC : ∀ z : ℂ, HasDerivAt (fun s : ℝ ↦ Complex.exp (z * (s : ℂ)))
        (z * Complex.exp (z * (t : ℂ))) t := fun z ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ z * (s : ℂ)) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
      simpa [mul_comm] using hlin.cexp
    have hD := hDenNeC t
    have hProd1 : ∀ A : ℂ,
        A * Complex.exp ((t : ℂ) * ((α : ℂ) + I * (ω : ℂ))) *
            Complex.exp ((t : ℂ) * ((α : ℂ) - I * (ω : ℂ))) =
          A * Complex.exp (2 * (α : ℂ) * (t : ℂ)) := fun A ↦ by
      rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    have hProd2 : ∀ A : ℂ,
        A * Complex.exp ((t : ℂ) * ((α : ℂ) - I * (ω : ℂ))) *
            Complex.exp ((t : ℂ) * ((α : ℂ) + I * (ω : ℂ))) =
          A * Complex.exp (2 * (α : ℂ) * (t : ℂ)) := fun A ↦ by
      rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
    fin_cases a <;> fin_cases b
    · refine hInvC.congr_deriv ?_
      simp [P, T, metriplecticFlowRHS_def, grassmannianProj_def, matrixComm_def]
      field_simp [hD]
      have hα : (α : ℂ) = 2 * (γ : ℂ) * (c : ℂ) := by simp [α]
      rw [hProd1, hα]; ring
    · refine ((hExpC ((α : ℂ) + I * (ω : ℂ))).fun_mul hInvC).congr_deriv ?_
      simp [P, T, metriplecticFlowRHS_def, grassmannianProj_def, matrixComm_def]
      field_simp [hD]
      have hα : (α : ℂ) = 2 * (γ : ℂ) * (c : ℂ) := by simp [α]
      have hω : (ω : ℂ) = -2 * (c : ℂ) := by simp [ω]
      rw [hα, hω]; ring
    · refine ((hExpC ((α : ℂ) - I * (ω : ℂ))).fun_mul hInvC).congr_deriv ?_
      simp [P, T, metriplecticFlowRHS_def, grassmannianProj_def, matrixComm_def]
      field_simp [hD]
      have hα : (α : ℂ) = 2 * (γ : ℂ) * (c : ℂ) := by simp [α]
      have hω : (ω : ℂ) = -2 * (c : ℂ) := by simp [ω]
      rw [hα, hω]; ring
    · refine (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          (hExpReal.fun_mul hInvReal)).congr_deriv ?_
      simp [P, T, metriplecticFlowRHS_def, grassmannianProj_def, matrixComm_def]
      field_simp [hD]
      have hα : (α : ℂ) = 2 * (γ : ℂ) * (c : ℂ) := by simp [α]
      rw [hProd2, hα]; ring
  have hDeriv0 : HasDerivAt (fun t ↦ bzExactHartreeFockEnergy lamT T v (P t))
      (-(2 * γ * lamT ^ 2 / (2 * Real.pi) ^ 2)) 0 := by
    refine (hasDerivAt_bzExactHartreeFockEnergy_along_metriplecticFlow γ lamT hTCont hvCont hvPer
      hPPer hPC1 (hSlater 0) (hFlow 0)).congr_deriv ?_
    have hPt : ∀ k : Fin 2 → ℝ,
        ((grassmannianProj (P 0 k) (bzExactFunctionalDeriv lamT T v (P 0) k) ^ 2).trace).re =
          2 * c ^ 2 := fun k ↦ by
      have hProj : grassmannianProj (P 0 k) (bzExactFunctionalDeriv lamT T v (P 0) k) =
          (c : ℂ) • grassmannianProj (P 0 k) (T k) := by
        rw [hFD 0 k, grassmannianProj_sub, grassmannianProj_smul_right, grassmannianProj_smul_right,
          grassmannianProj_self, smul_zero, sub_zero]
      rw [hProj, sq, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
      have hTr : (grassmannianProj (P 0 k) (T k) * grassmannianProj (P 0 k) (T k)).trace = 2 := by
        simp [P, T, grassmannianProj_def, matrixComm_def, Matrix.trace, Matrix.diag_apply,
          Fin.sum_univ_two]; norm_num
      rw [hTr]; simp [sq]; ring
    simp_rw [hPt]; rw [bzInt_const]
    have hPi : (2 * Real.pi) ^ 2 ≠ 0 := pow_ne_zero 2 Real.two_pi_pos.ne'
    simp only [c]; field_simp [hPi]
  exact ⟨hvEven, hvPer, hHerm, hPPer, hRankSlater, hFlow, hDeriv0, fun hγ a b ↦
    antitoneOn_bzExactHartreeFockEnergy_along_metriplecticFlow hγ lamT hTHerm hTCont hvCont hvPer
      hPPer hPC1 (fun t _ ↦ hSlater t) (fun t _ ↦ hFlow t)⟩

end ExtendedHubbardWitness

end Papers.arxiv_2511_11394
