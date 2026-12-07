module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, Alessandro Scagliotti,
   "Approximation of diffeomorphisms for quantum state transfers", arXiv:2503.14450,
   https://arxiv.org/abs/2503.14450. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Subalgebra
public import Papers.arxiv_2503_14450.CircleDiffeomorphisms
public import Papers.arxiv_2503_14450.FlowProductJet
public import Papers.arxiv_2503_14450.VectorFieldFlows

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Interior
import TauCeti.Topology.Instances.AddCircle.Lift

/-!
# Lie-Trotter Flow Products and $C^1$-Density of `ctrlLieSubalgebra` on $\mathbb{T}$

This module constructs the Lie subalgebra `genFlowLieSubalgebra` of smooth periodic vector fields
whose autonomous circle flows belong to `InGenFlowC1Closure`, establishes $C^1$-density of
`ctrlLieSubalgebra` in `SmoothPeriodicVec` together with $C^1$ ODE flow stability, and deduces
`genFlowLieSubalgebra = ⊤` for Eugenio Pozzoli and Alessandro Scagliotti,
*Approximation of diffeomorphisms for quantum state transfers* (`arXiv:2503.14450v3`).

## Main declarations

* `Papers.«arxiv-2503.14450».genFlowLieSubalgebra`,
  `Papers.«arxiv-2503.14450».ctrlLieSubalgebra_le_genFlowLieSubalgebra`: Lie subalgebra of
  vector fields whose autonomous flows lie in `InGenFlowC1Closure`, and inclusion of
  `ctrlLieSubalgebra`.
* `Papers.«arxiv-2503.14450».exists_ctrlLieSubalgebra_c1_approx`,
  `Papers.«arxiv-2503.14450».autFlowLift_c1_stability`,
  `Papers.«arxiv-2503.14450».genFlowLieSubalgebra_eq_top`,
  `Papers.«arxiv-2503.14450».inGenFlowC1Closure_autFlowDiffZero`: $C^1$-density of
  `ctrlLieSubalgebra` in `SmoothPeriodicVec`, $C^1$ ODE flow stability, and
  $\Phi_f^t \in \mathrm{InGenFlowC1Closure}$ for every smooth periodic vector field $f$.

## Source correspondence

* `main.tex`, Section 2 (lines 269–294).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal Manifold NNReal

namespace Papers.arxiv_2503_14450

private lemma contDiff_deriv_infty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.mp hf).2

private lemma periodic_deriv {f : ℝ → ℝ} (hper : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (deriv f) (2 * Real.pi) := fun x ↦ by
  have hfun : deriv (fun y ↦ f (y + 2 * Real.pi)) x = deriv f (x + 2 * Real.pi) := by
    simpa using deriv_comp_add_const (x := x) f (2 * Real.pi)
  rw [funext hper] at hfun; exact hfun.symm

private lemma exists_shift_mem_Icc_two_pi (x : ℝ) :
    ∃ m : ℤ, x - (m : ℝ) * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := by
  refine ⟨⌊x / (2 * Real.pi)⌋, ?_⟩
  have h1 := (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
  have h2 := (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
  exact ⟨by linarith, by linarith⟩

private lemma periodic_apply_shift {α : Type*} {g : ℝ → α}
    (hper : Function.Periodic g (2 * Real.pi)) (x : ℝ) (m : ℤ) :
    g x = g (x - (m : ℝ) * (2 * Real.pi)) := by
  simpa only [zsmul_eq_mul, sub_add_cancel] using hper.zsmul m (x - (m : ℝ) * (2 * Real.pi))

private lemma exists_bound_of_periodic_cont {g : ℝ → ℝ} (hg : Continuous g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |g x| ≤ M := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max B 0, le_max_right _ _, fun x ↦ ?_⟩
  obtain ⟨m, hm⟩ := exists_shift_mem_Icc_two_pi x
  rw [periodic_apply_shift hper x m]
  exact (Real.norm_eq_abs _ ▸ hB _ hm).trans (le_max_left _ _)

private lemma exists_lip_of_smooth_periodic {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : ℝ, |g x - g y| ≤ L * |x - y| := by
  obtain ⟨L, hL0, hL⟩ := exists_bound_of_periodic_cont
    (contDiff_deriv_infty hg).continuous (periodic_deriv hper)
  refine ⟨L, hL0, fun x y ↦ ?_⟩
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _ ↦ hg.differentiable (by simp) z)
    (fun z _ ↦ by simpa only [Real.norm_eq_abs] using hL z) (mem_univ y) (mem_univ x)

private lemma forall_lt_of_periodic_Icc {g : ℝ → ℝ} {ε : ℝ}
    (hper : Function.Periodic g (2 * Real.pi))
    (hIcc : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), |g x| < ε) (x : ℝ) : |g x| < ε := by
  obtain ⟨m, hm⟩ := exists_shift_mem_Icc_two_pi x
  rw [periodic_apply_shift hper x m]; exact hIcc _ hm

private lemma abs_exp_sub_exp_le {a b B : ℝ} (hb : |b| ≤ B) (hab : |a - b| ≤ 1) :
    |Real.exp a - Real.exp b| ≤ Real.exp (B + 1) * |a - b| := by
  have hbB := abs_le.mp hb; have hab1 := abs_le.mp hab
  simpa only [Real.norm_eq_abs] using
    (convex_Icc (-(B + 1)) (B + 1)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ ↦ Real.differentiableAt_exp)
      (fun z hz ↦ by
        rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos z)]
        exact Real.exp_le_exp.mpr hz.2)
      (⟨by linarith, by linarith⟩ : b ∈ Icc (-(B + 1)) (B + 1))
      (⟨by linarith, by linarith⟩ : a ∈ Icc (-(B + 1)) (B + 1))


private lemma pow_coe_apply_iterate {Q : DiffZero} {G : ℝ → ℝ}
    (hQ_coe : ∀ x : ℝ, Q.1 (x : Torus1) = (G x : Torus1)) (m : ℕ) (x : ℝ) :
    (Q ^ m).1 (x : Torus1) = (G^[m] x : Torus1) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    change Q.1 ((Q ^ m).1 (x : Torus1)) = (G (G^[m] x) : Torus1); rw [ih, hQ_coe]

private lemma isSmoothPosLift_iterate {G : ℝ → ℝ} (hG : IsSmoothPosLift G) (m : ℕ) :
    IsSmoothPosLift (G^[m]) := by
  induction m with
  | zero => exact isSmoothPosLift_id
  | succ m ih => rw [Function.iterate_succ']; exact hG.comp ih

/-- Time-rescaling identity for autonomous flows: $\Phi_{c f}(t, x) = \Phi_f(ct, x)$. -/
theorem autFlowLift_smul {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) (c t x : ℝ) :
    autFlowLift (fun y ↦ c * f y) t x = autFlowLift f (c * t) x :=
  (eq_autFlowLift_of_hasDerivAt ⟨contDiff_const.mul hf.1, fun y ↦ by simp [hf.2 y]⟩
    (γ := fun s ↦ autFlowLift f (c * s) x) (by simp)
    (fun s ↦ ((hasDerivAt_autFlowLift_time hf (c * s) x).comp s
      ((hasDerivAt_id s).const_mul c)).congr_deriv (by ring)) t).symm

/-- Time-rescaling identity for circle diffeomorphism flows in $\mathrm{Diff}^0(\mathbb{T})$. -/
theorem autFlowDiffZero_smul (f : SmoothPeriodicVec) (c t : ℝ) :
    autFlowDiffZero ⟨(c • f).smooth', (c • f).periodic'⟩ t =
      autFlowDiffZero ⟨f.smooth', f.periodic'⟩ (c * t) := by
  ext θ; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [autFlowDiffZero_coe ⟨(c • f).smooth', (c • f).periodic'⟩ t x,
    autFlowDiffZero_coe ⟨f.smooth', f.periodic'⟩ (c * t) x]
  congr 1
  have hfun : (⇑(c • f)) = fun y ↦ c * f y := funext (SmoothPeriodicVec.smul_apply c f)
  rw [hfun]
  exact autFlowLift_smul ⟨f.smooth', f.periodic'⟩ c t x

private lemma deriv_spv_smul (c : ℝ) (f : SmoothPeriodicVec) (x : ℝ) :
    deriv (c • f) x = c * deriv f x := by
  have hfun : (⇑(c • f)) = fun y ↦ c * f y := funext (SmoothPeriodicVec.smul_apply c f)
  rw [hfun]
  exact deriv_const_mul c (f.smooth'.differentiable (by simp) x)

private lemma deriv_spv_add (f g : SmoothPeriodicVec) (x : ℝ) :
    deriv (f + g) x = deriv f x + deriv g x := by
  have hfun : (⇑(f + g)) = f.toFun + g.toFun := funext (SmoothPeriodicVec.add_apply f g)
  rw [hfun]
  exact deriv_add (f.smooth'.differentiable (by simp) x) (g.smooth'.differentiable (by simp) x)

private lemma deriv_spv_sub (f g : SmoothPeriodicVec) (x : ℝ) :
    deriv (f - g) x = deriv f x - deriv g x := by
  have hfun : (⇑(f - g)) = f.toFun - g.toFun := funext (SmoothPeriodicVec.sub_apply f g)
  rw [hfun]
  exact deriv_sub (f.smooth'.differentiable (by simp) x) (g.smooth'.differentiable (by simp) x)

/-- Real Lie subalgebra of `SmoothPeriodicVec` consisting of all smooth $2\pi$-periodic vector
fields whose autonomous circle flows at every time $t \in \mathbb{R}$ lie in
`InGenFlowC1Closure`. -/
def genFlowLieSubalgebra : LieSubalgebra ℝ SmoothPeriodicVec where
  carrier := {f | ∀ t : ℝ, InGenFlowC1Closure (autFlowDiffZero ⟨f.smooth', f.periodic'⟩ t)}
  zero_mem' t := by
    have hz : IsSmoothPeriodicVec (0 : SmoothPeriodicVec) :=
      ⟨(0 : SmoothPeriodicVec).smooth', (0 : SmoothPeriodicVec).periodic'⟩
    have heq : autFlowDiffZero hz t = 1 := by
      ext θ; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
      rw [autFlowDiffZero_coe hz t x]
      have h0 : autFlowLift (0 : SmoothPeriodicVec) t x = x :=
        (eq_autFlowLift_of_hasDerivAt hz (γ := fun _ ↦ x) rfl
          (fun s ↦ by simpa using hasDerivAt_const s x) t).symm
      simp [h0]
    rw [heq]; exact inGenFlowC1Closure_one
  add_mem' {f g} hf hg t := by
    obtain ⟨hC0, hC1⟩ := tendstoUniformlyOn_lieTrotter_c1 f g t
    have hf' : IsSmoothPeriodicVec f := ⟨f.smooth', f.periodic'⟩
    have hg' : IsSmoothPeriodicVec g := ⟨g.smooth', g.periodic'⟩
    let Q : ℕ → DiffZero := fun n ↦
      autFlowDiffZero hf' (t / ((n : ℝ) + 1)) * autFlowDiffZero hg' (t / ((n : ℝ) + 1))
    let K : ℕ → ℝ → ℝ := fun n ↦
      autFlowLift f (t / ((n : ℝ) + 1)) ∘ autFlowLift g (t / ((n : ℝ) + 1))
    have hQ_coe (n : ℕ) (x : ℝ) : (Q n).1 (x : Torus1) = (K n x : Torus1) := by
      change (autFlowDiffZero hf' (t / ((n : ℝ) + 1))).1
        ((autFlowDiffZero hg' (t / ((n : ℝ) + 1))).1 (x : Torus1)) = _
      rw [autFlowDiffZero_coe hg', autFlowDiffZero_coe hf']; rfl
    exact InGenFlowC1Closure.of_tendsto_c1
      (P_seq := fun n ↦ (Q n) ^ (n + 1))
      (fun n ↦ ((hf _).mul (hg _)).pow (n + 1))
      (fun n ↦ isSmoothPosLift_iterate
        ((isSmoothPosLift_autFlowLift hf' _).comp (isSmoothPosLift_autFlowLift hg' _)) (n + 1))
      (isSmoothPosLift_autFlowLift ⟨(f + g).smooth', (f + g).periodic'⟩ t)
      (fun n x ↦ pow_coe_apply_iterate (hQ_coe n) (n + 1) x)
      (autFlowDiffZero_coe _ t) hC0 hC1
  smul_mem' c {f} hf t := by rw [autFlowDiffZero_smul]; exact hf (c * t)
  lie_mem' {f g} hf hg t := by
    have hnonneg : ∀ (u v : SmoothPeriodicVec),
        (∀ r, InGenFlowC1Closure (autFlowDiffZero ⟨u.smooth', u.periodic'⟩ r)) →
        (∀ r, InGenFlowC1Closure (autFlowDiffZero ⟨v.smooth', v.periodic'⟩ r)) →
        ∀ {s : ℝ}, 0 ≤ s →
          InGenFlowC1Closure (autFlowDiffZero ⟨⁅u, v⁆.smooth', ⁅u, v⁆.periodic'⟩ s) := by
      intro u v hu hv s hs
      obtain ⟨hC0, hC1⟩ := tendstoUniformlyOn_commutator_c1 u v hs
      have hu' : IsSmoothPeriodicVec u := ⟨u.smooth', u.periodic'⟩
      have hv' : IsSmoothPeriodicVec v := ⟨v.smooth', v.periodic'⟩
      let sn : ℕ → ℝ := fun n ↦ Real.sqrt (s / ((n : ℝ) + 1))
      let Q : ℕ → DiffZero := fun n ↦
        autFlowDiffZero hv' (-sn n) *
          (autFlowDiffZero hu' (-sn n) *
            (autFlowDiffZero hv' (sn n) * autFlowDiffZero hu' (sn n)))
      let K : ℕ → ℝ → ℝ := fun n x ↦
        autFlowLift v (-sn n)
          (autFlowLift u (-sn n) (autFlowLift v (sn n) (autFlowLift u (sn n) x)))
      have hQ_coe (n : ℕ) (x : ℝ) : (Q n).1 (x : Torus1) = (K n x : Torus1) := by
        change (autFlowDiffZero hv' (-sn n)).1 ((autFlowDiffZero hu' (-sn n)).1
          ((autFlowDiffZero hv' (sn n)).1 ((autFlowDiffZero hu' (sn n)).1 (x : Torus1)))) = _
        rw [autFlowDiffZero_coe hu', autFlowDiffZero_coe hv', autFlowDiffZero_coe hu',
          autFlowDiffZero_coe hv']
      have hK_lift (n : ℕ) : IsSmoothPosLift (K n) :=
        (isSmoothPosLift_autFlowLift hv' _).comp
          ((isSmoothPosLift_autFlowLift hu' _).comp
            ((isSmoothPosLift_autFlowLift hv' _).comp (isSmoothPosLift_autFlowLift hu' _)))
      exact InGenFlowC1Closure.of_tendsto_c1
        (P_seq := fun n ↦ (Q n) ^ (n + 1))
        (fun n ↦ ((hv _).mul ((hu _).mul ((hv _).mul (hu _)))).pow (n + 1))
        (fun n ↦ isSmoothPosLift_iterate (hK_lift n) (n + 1))
        (isSmoothPosLift_autFlowLift ⟨⁅u, v⁆.smooth', ⁅u, v⁆.periodic'⟩ s)
        (fun n x ↦ pow_coe_apply_iterate (hQ_coe n) (n + 1) x)
        (autFlowDiffZero_coe _ s) hC0 hC1
    rcases le_total 0 t with ht | ht
    · exact hnonneg f g hf hg ht
    · have hswap := hnonneg g f hg hf (neg_nonneg.mpr ht)
      have hgf : IsSmoothPeriodicVec (⁅g, f⁆ : SmoothPeriodicVec) :=
        ⟨(⁅g, f⁆ : SmoothPeriodicVec).smooth', (⁅g, f⁆ : SmoothPeriodicVec).periodic'⟩
      have hfg : IsSmoothPeriodicVec (⁅f, g⁆ : SmoothPeriodicVec) :=
        ⟨(⁅f, g⁆ : SmoothPeriodicVec).smooth', (⁅f, g⁆ : SmoothPeriodicVec).periodic'⟩
      have heq : autFlowDiffZero hgf (-t) = autFlowDiffZero hfg t := by
        have hskew : (⁅g, f⁆ : SmoothPeriodicVec) = (-1 : ℝ) • ⁅f, g⁆ := by
          rw [neg_one_smul, ← lie_skew g f]
        ext θ; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
        rw [autFlowDiffZero_coe hgf (-t) x, autFlowDiffZero_coe hfg t x]
        congr 1
        have hfun : (⇑(⁅g, f⁆ : SmoothPeriodicVec)) = fun y ↦ (-1 : ℝ) * ⁅f, g⁆ y :=
          funext fun y ↦ by rw [hskew, SmoothPeriodicVec.smul_apply]
        rw [hfun, autFlowLift_smul hfg (-1) (-t) x]
        ring_nf
      rwa [heq] at hswap

/-- Simp characterization of membership in `genFlowLieSubalgebra`. -/
@[simp, grind =] theorem mem_genFlowLieSubalgebra_iff {f : SmoothPeriodicVec} :
    f ∈ genFlowLieSubalgebra ↔
      ∀ t : ℝ, InGenFlowC1Closure (autFlowDiffZero ⟨f.smooth', f.periodic'⟩ t) := Iff.rfl

/-- Every controlled generator $g_i$ ($i \in \{0, 1, 2\}$) belongs to `genFlowLieSubalgebra`. -/
theorem ctrlVec_mem_genFlowLieSubalgebra (i : Fin 3) : ctrlVec i ∈ genFlowLieSubalgebra := by
  rw [mem_genFlowLieSubalgebra_iff]; intro t
  have hi : IsSmoothPeriodicVec (ctrlVec i) := ⟨(ctrlVec i).smooth', (ctrlVec i).periodic'⟩
  have heq : autFlowDiffZero hi t = genFlowWordDiffZero [(i, t)] := by
    ext θ; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    rw [autFlowDiffZero_coe hi t x, genFlowWordDiffZero_coe_apply]
    simp [show (ctrlVec i).toFun = ctrlField i from funext (ctrlVec_apply i)]
  rw [heq]; exact inGenFlowC1Closure_genFlowWordDiffZero [(i, t)]

/-- The Lie subalgebra `ctrlLieSubalgebra` generated by $\{g_0, g_1, g_2\}$ is contained in
`genFlowLieSubalgebra`. -/
theorem ctrlLieSubalgebra_le_genFlowLieSubalgebra :
    ctrlLieSubalgebra ≤ genFlowLieSubalgebra :=
  (ctrlLieSubalgebra_le_iff genFlowLieSubalgebra).mpr ctrlVec_mem_genFlowLieSubalgebra

/-- Every cosine mode vector field $\cos(nx)\partial_x$ belongs to `genFlowLieSubalgebra`. -/
theorem cosMulVec_mem_genFlowLieSubalgebra (n : ℕ) : cosMulVec n ∈ genFlowLieSubalgebra :=
  ctrlLieSubalgebra_le_genFlowLieSubalgebra (cos_and_sin_nat_mul_mem_ctrlLieSubalgebra n).1

/-- Every sine mode vector field $\sin(nx)\partial_x$ belongs to `genFlowLieSubalgebra`. -/
theorem sinMulVec_mem_genFlowLieSubalgebra (n : ℕ) : sinMulVec n ∈ genFlowLieSubalgebra :=
  ctrlLieSubalgebra_le_genFlowLieSubalgebra (cos_and_sin_nat_mul_mem_ctrlLieSubalgebra n).2

/-! ### 4. Trigonometric Polynomial $C^1$-Density & ODE $C^1$-Stability -/

private lemma fourier_span_antideriv_ctrlLieSubalgebra {g : C(Torus1, ℂ)}
    (hg : g ∈ Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi)))) :
    ∃ (c₁ c₂ : ℝ) (p₁ p₂ : SmoothPeriodicVec),
      p₁ ∈ ctrlLieSubalgebra ∧ p₂ ∈ ctrlLieSubalgebra ∧
        (∀ x : ℝ, Complex.re (g (x : Torus1)) = c₁ + deriv p₁ x) ∧
        (∀ x : ℝ, Complex.im (g (x : Torus1)) = c₂ + deriv p₂ x) := by
  have hd0 (x : ℝ) : deriv (0 : SmoothPeriodicVec) x = 0 :=
    ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall SmoothPeriodicVec.zero_apply)).deriv
  induction hg using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨n, rfl⟩ := hf
    have hexp_eq (x : ℝ) : fourier (T := 2 * Real.pi) n (x : Torus1) =
        Complex.exp ((((n : ℝ) * x : ℝ) : ℂ) * Complex.I) := by
      rw [fourier_coe_apply]; congr 1
      have h2pi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
      push_cast; field_simp [h2pi]
    have hre_n (x : ℝ) :
        Complex.re (fourier (T := 2 * Real.pi) n (x : Torus1)) = Real.cos ((n : ℝ) * x) := by
      rw [hexp_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    have him_n (x : ℝ) :
        Complex.im (fourier (T := 2 * Real.pi) n (x : Torus1)) = Real.sin ((n : ℝ) * x) := by
      rw [hexp_eq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    by_cases hn0 : n = 0
    · subst hn0
      exact ⟨1, 0, 0, 0, ctrlLieSubalgebra.zero_mem, ctrlLieSubalgebra.zero_mem,
        fun x ↦ by rw [hre_n, hd0]; simp, fun x ↦ by rw [him_n, hd0]; simp⟩
    · set k := n.natAbs
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn0)
      have hn_ne : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn0
      obtain ⟨hcos_mem, hsin_mem⟩ := cos_and_sin_nat_mul_mem_ctrlLieSubalgebra k
      have hcos_eq (y : ℝ) : cosMulVec k y = Real.cos ((n : ℝ) * y) := by
        rw [cosMulVec_apply]
        rcases Int.natAbs_eq n with hn_p | hn_m
        · rw [hn_p, Int.cast_natCast]
        · rw [hn_m, Int.cast_neg, Int.cast_natCast, neg_mul, Real.cos_neg]
      have hd_cos (x : ℝ) : deriv (cosMulVec k) x = -(n : ℝ) * Real.sin ((n : ℝ) * x) :=
        (((Real.hasDerivAt_cos ((n : ℝ) * x)).comp x
          (by simpa using (hasDerivAt_id x).const_mul (n : ℝ))).congr_of_eventuallyEq
          (Eventually.of_forall hcos_eq)).deriv.trans (by ring)
      have hd_sin (x : ℝ) : deriv (sinMulVec k) x = (k : ℝ) * Real.cos ((n : ℝ) * x) := by
        have hd := (((Real.hasDerivAt_sin ((k : ℝ) * x)).comp x
          (by simpa using (hasDerivAt_id x).const_mul (k : ℝ))).congr_of_eventuallyEq
          (Eventually.of_forall (sinMulVec_apply k))).deriv
        rw [hd, ← cosMulVec_apply, hcos_eq]; ring
      refine ⟨0, 0, ((k : ℝ)⁻¹) • sinMulVec k, (-(n : ℝ)⁻¹) • cosMulVec k,
        ctrlLieSubalgebra.smul_mem _ hsin_mem, ctrlLieSubalgebra.smul_mem _ hcos_mem,
        fun x ↦ ?_, fun x ↦ ?_⟩
      · rw [hre_n, zero_add, deriv_spv_smul, hd_sin, ← mul_assoc, inv_mul_cancel₀ hk_ne, one_mul]
      · rw [him_n, zero_add, deriv_spv_smul, hd_cos]; field_simp [hn_ne]
  | zero =>
    exact ⟨0, 0, 0, 0, ctrlLieSubalgebra.zero_mem, ctrlLieSubalgebra.zero_mem,
      fun x ↦ by simp [hd0], fun x ↦ by simp [hd0]⟩
  | add f₁ f₂ _ _ ih₁ ih₂ =>
    obtain ⟨c₁, c₂, p₁, p₂, hp₁, hp₂, hre₁, him₁⟩ := ih₁
    obtain ⟨d₁, d₂, q₁, q₂, hq₁, hq₂, hre₂, him₂⟩ := ih₂
    exact ⟨c₁ + d₁, c₂ + d₂, p₁ + q₁, p₂ + q₂,
      ctrlLieSubalgebra.add_mem hp₁ hq₁, ctrlLieSubalgebra.add_mem hp₂ hq₂,
      fun x ↦ by simp only [ContinuousMap.add_apply, Complex.add_re, hre₁ x, hre₂ x,
        deriv_spv_add]; ring,
      fun x ↦ by simp only [ContinuousMap.add_apply, Complex.add_im, him₁ x, him₂ x,
        deriv_spv_add]; ring⟩
  | smul z f _ ih =>
    obtain ⟨c₁, c₂, p₁, p₂, hp₁, hp₂, hre, him⟩ := ih
    exact ⟨z.re * c₁ - z.im * c₂, z.re * c₂ + z.im * c₁,
      z.re • p₁ - z.im • p₂, z.re • p₂ + z.im • p₁,
      ctrlLieSubalgebra.sub_mem (ctrlLieSubalgebra.smul_mem _ hp₁)
        (ctrlLieSubalgebra.smul_mem _ hp₂),
      ctrlLieSubalgebra.add_mem (ctrlLieSubalgebra.smul_mem _ hp₂)
        (ctrlLieSubalgebra.smul_mem _ hp₁),
      fun x ↦ by simp only [ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_re, hre x, him x,
        deriv_spv_sub, deriv_spv_smul]; ring,
      fun x ↦ by simp only [ContinuousMap.smul_apply, smul_eq_mul, Complex.mul_im, hre x, him x,
        deriv_spv_add, deriv_spv_smul]; ring⟩

/-- **$C^1$-density of `ctrlLieSubalgebra` in `SmoothPeriodicVec`**: every smooth $2\pi$-periodic
vector field $f$ on $\mathbb{T}$ can be approximated uniformly on $\mathbb{R}$ together with its
first derivative by elements of `ctrlLieSubalgebra`. -/
theorem exists_ctrlLieSubalgebra_c1_approx (f : SmoothPeriodicVec) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p ∈ ctrlLieSubalgebra, ∀ x : ℝ, |p x - f x| < δ ∧ |deriv p x - deriv f x| < δ := by
  set η := δ / (4 * Real.pi + 2)
  have hη : 0 < η := by positivity
  let dfC : C(Torus1, ℂ) :=
    ⟨fun θ ↦ (((periodic_deriv f.periodic').lift θ : ℝ) : ℂ),
      (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr
        (Complex.continuous_ofReal.comp (contDiff_deriv_infty f.smooth').continuous)⟩
  have hdfC_coe (x : ℝ) : dfC (x : Torus1) = ((deriv f.toFun x : ℝ) : ℂ) := by
    change (((periodic_deriv f.periodic').lift (x : Torus1) : ℝ) : ℂ) =
      ((deriv f.toFun x : ℝ) : ℂ)
    rw [Function.Periodic.lift_coe]
  have hmem_cl : dfC ∈
      closure ((Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi))) :
        Submodule ℂ C(Torus1, ℂ)) : Set C(Torus1, ℂ)) := by
    change dfC ∈ (Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi)))).topologicalClosure
    rw [span_fourier_closure_eq_top]; trivial
  obtain ⟨g, hg_span, hg_dist⟩ := Metric.mem_closure_iff.mp hmem_cl η hη
  obtain ⟨c₁, _, p₁, _, hp₁_mem, -, hg_re, -⟩ := fourier_span_antideriv_ctrlLieSubalgebra hg_span
  have hpt_err (x : ℝ) : |(c₁ + deriv p₁ x) - deriv f x| < η := by
    rw [← hg_re x, show Complex.re (g (x : Torus1)) - deriv f x =
      Complex.re (g (x : Torus1) - dfC (x : Torus1)) by simp [hdfC_coe]]
    rw [dist_comm] at hg_dist
    exact (Complex.abs_re_le_norm _).trans_lt
      (by simpa only [dist_eq_norm] using
        (ContinuousMap.dist_apply_le_dist (x : Torus1)).trans_lt hg_dist)
  have hint_zero (u : SmoothPeriodicVec) : ∫ x in (0 : ℝ)..(2 * Real.pi), deriv u x = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (u.smooth'.differentiable (by simp) x).hasDerivAt)
      ((contDiff_deriv_infty u.smooth').continuous.intervalIntegrable 0 (2 * Real.pi))]
    linarith [show u (2 * Real.pi) = u 0 by simpa using u.periodic' 0]
  have hc₁_le : |c₁| ≤ η := by
    have hi1 := (contDiff_deriv_infty p₁.smooth').continuous.intervalIntegrable (μ := volume) 0
      (2 * Real.pi)
    have hi2 := (contDiff_deriv_infty f.smooth').continuous.intervalIntegrable (μ := volume) 0
      (2 * Real.pi)
    have hconst_ii : IntervalIntegrable (fun _ : ℝ ↦ c₁) volume 0 (2 * Real.pi) :=
      continuous_const.intervalIntegrable (μ := volume) 0 (2 * Real.pi)
    have hint_diff : ∫ x in (0 : ℝ)..(2 * Real.pi), ((c₁ + deriv p₁ x) - deriv f x) =
        2 * Real.pi * c₁ := by
      rw [intervalIntegral.integral_sub (μ := volume) (hconst_ii.add hi1) hi2,
        intervalIntegral.integral_add (μ := volume) hconst_ii hi1,
        hint_zero p₁, hint_zero f, intervalIntegral.integral_const,
        smul_eq_mul]; ring
    have hbnd := intervalIntegral.norm_integral_le_of_norm_le_const (C := η)
      (f := fun x ↦ (c₁ + deriv p₁ x) - deriv f x) (a := 0) (b := 2 * Real.pi) fun x _ ↦ by
        simpa only [Real.norm_eq_abs] using (hpt_err x).le
    rw [hint_diff, Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos, sub_zero,
      abs_of_pos Real.two_pi_pos, mul_comm η] at hbnd
    exact le_of_mul_le_mul_left hbnd Real.two_pi_pos
  let p : SmoothPeriodicVec := p₁ + (f 0 - p₁ 0) • ctrlVec 0
  have hp_mem : p ∈ ctrlLieSubalgebra :=
    ctrlLieSubalgebra.add_mem hp₁_mem
      (ctrlLieSubalgebra.smul_mem _ (ctrlVec_mem_ctrlLieSubalgebra 0))
  have hd_err (x : ℝ) : |deriv p x - deriv f x| < 2 * η := by
    have hd0 : deriv (ctrlVec 0) x = 0 :=
      ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp)).deriv
    rw [show deriv p x = deriv p₁ x by rw [deriv_spv_add, deriv_spv_smul, hd0, mul_zero, add_zero]]
    have htri := abs_add_le ((c₁ + deriv p₁ x) - deriv f x) (-c₁)
    rw [abs_neg, show (c₁ + deriv p₁ x - deriv f x) + -c₁ = deriv p₁ x - deriv f x by ring] at htri
    linarith [hpt_err x]
  have h2η_lt : 2 * η < δ := by
    dsimp [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have h4πη_lt : 4 * Real.pi * η < δ := by
    dsimp [η]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have hIcc_err : ∀ x ∈ Icc (0 : ℝ) (2 * Real.pi), |p x - f x| < δ := fun x hx ↦ by
    have hmvt := (convex_Icc (0 : ℝ) (2 * Real.pi)).norm_image_sub_le_of_norm_deriv_le
      (f := fun y ↦ p y - f y) (C := 2 * η)
      (fun y _ ↦ (p.smooth'.differentiable (by simp) y).sub
        (f.smooth'.differentiable (by simp) y))
      (fun y _ ↦ by
        change ‖deriv (p.toFun - f.toFun) y‖ ≤ 2 * η
        rw [deriv_sub (p.smooth'.differentiable (by simp) y)
          (f.smooth'.differentiable (by simp) y), Real.norm_eq_abs]; exact (hd_err y).le)
      ⟨le_rfl, Real.two_pi_pos.le⟩ hx
    rw [show p 0 - f 0 = 0 by simp [p], sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,
      abs_of_nonneg hx.1] at hmvt
    exact (hmvt.trans (by nlinarith [hx.2, hη] : 2 * η * x ≤ 4 * Real.pi * η)).trans_lt h4πη_lt
  exact ⟨p, hp_mem, fun x ↦
    ⟨forall_lt_of_periodic_Icc (p.periodic'.sub f.periodic') hIcc_err x,
     (hd_err x).trans h2η_lt⟩⟩

/-- **$C^1$ ODE stability for autonomous flows on $\mathbb{T}$**: uniform $C^1$ proximity of
vector fields $p$ and $f$ implies uniform $C^1$ proximity of their autonomous flows $\Phi_p^t$
and $\Phi_f^t$ on $\mathbb{R}$. -/
theorem autFlowLift_c1_stability (f : SmoothPeriodicVec) (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p : SmoothPeriodicVec,
      (∀ x : ℝ, |p x - f x| < δ ∧ |deriv p x - deriv f x| < δ) →
      ∀ x : ℝ,
        |autFlowLift p t x - autFlowLift f t x| < ε ∧
        |deriv (autFlowLift p t) x - deriv (autFlowLift f t) x| < ε := by
  have hf : IsSmoothPeriodicVec f := ⟨f.smooth', f.periodic'⟩
  obtain ⟨Lf, hLf_nn, hLf⟩ := exists_lip_of_smooth_periodic f.smooth' f.periodic'
  obtain ⟨Lf', hLf'_nn, hLf'⟩ := exists_lip_of_smooth_periodic
    (contDiff_deriv_infty f.smooth') (periodic_deriv f.periodic')
  obtain ⟨Mf', hMf'_nn, hMf'⟩ := exists_bound_of_periodic_cont
    (contDiff_deriv_infty f.smooth').continuous (periodic_deriv f.periodic')
  set K_gr := |t| * Real.exp (Lf * |t|)
  set C_int := |t| * (1 + Lf' * K_gr)
  set C_exp := Real.exp (Mf' * |t| + 1)
  set δ := min (ε / (K_gr + 1)) (min (1 / (C_int + 1)) (ε / (C_exp * C_int + 1)))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, fun p hp x ↦ ?_⟩
  have hp_vec : IsSmoothPeriodicVec p := ⟨p.smooth', p.periodic'⟩
  have hflow_dist : ∀ s ∈ Icc (-|t|) |t|, |autFlowLift p s x - autFlowLift f s x| ≤ δ * K_gr := by
    intro s hs
    have hgr := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le
      (f := fun r ↦ autFlowLift p r x - autFlowLift f r x)
      (f' := fun r ↦ p (autFlowLift p r x) - f (autFlowLift f r x))
      (a := -|t|) (b := |t|) (t₀ := 0) (δ := 0) (K := Lf) (ε := δ)
      ⟨neg_nonpos.mpr (abs_nonneg t), abs_nonneg t⟩
      (fun r _ ↦ ((hasDerivAt_autFlowLift_time hp_vec r x).sub
        (hasDerivAt_autFlowLift_time hf r x)).hasDerivWithinAt)
      (by simp [autFlowLift_zero])
      (fun r _ ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs,
          show p (autFlowLift p r x) - f (autFlowLift f r x) =
            (p (autFlowLift p r x) - f (autFlowLift p r x)) +
              (f (autFlowLift p r x) - f (autFlowLift f r x)) by ring]
        exact (abs_add_le _ _).trans (by
          linarith [(hp (autFlowLift p r x)).1, hLf (autFlowLift p r x) (autFlowLift f r x)])) s hs
    rw [Real.norm_eq_abs, sub_zero] at hgr
    have h1 := hgr.trans (gronwallBound_mono le_rfl hδ.le hLf_nn (abs_le.mpr hs))
    exact (h1.trans (TauCeti.gronwallBound_zero_le_mul_exp hLf_nn hδ.le)).trans_eq
      (by dsimp [K_gr]; ring)
  refine ⟨?_, ?_⟩
  · have ht0 := hflow_dist t ⟨neg_le.mp (neg_le_abs t) |>.trans' (by linarith [abs_nonneg t]),
      le_abs_self t⟩
    have hδ_le : δ ≤ ε / (K_gr + 1) := min_le_left _ _
    have hstrict : δ * K_gr < δ * (K_gr + 1) := by linarith [hδ]
    exact (ht0.trans_lt hstrict).trans_le
      ((mul_le_mul_of_nonneg_right hδ_le (by positivity)).trans_eq
        (div_mul_cancel₀ ε (by positivity)))
  · rw [deriv_autFlowLift_eq_exp_integral hp_vec t x, deriv_autFlowLift_eq_exp_integral hf t x]
    set Ip := ∫ s in (0 : ℝ)..t, deriv p (autFlowLift p s x)
    set If := ∫ s in (0 : ℝ)..t, deriv f (autFlowLift f s x)
    have hcp : Continuous (fun s ↦ deriv p (autFlowLift p s x)) :=
      (contDiff_deriv_infty p.smooth').continuous.comp
        ((contDiff_autFlowLift_joint hp_vec).continuous.comp
          (continuous_id.prodMk continuous_const))
    have hcf : Continuous (fun s ↦ deriv f (autFlowLift f s x)) :=
      (contDiff_deriv_infty f.smooth').continuous.comp
        ((contDiff_autFlowLift_joint hf).continuous.comp
          (continuous_id.prodMk continuous_const))
    have hIf_le : |If| ≤ Mf' * |t| := by
      simpa only [Real.norm_eq_abs, sub_zero] using
        intervalIntegral.norm_integral_le_of_norm_le_const (C := Mf')
          (f := fun s ↦ deriv f (autFlowLift f s x)) (a := 0) (b := t) fun s _ ↦ by
            simpa only [Real.norm_eq_abs] using hMf' _
    have hI_diff : |Ip - If| ≤ δ * C_int := by
      rw [show Ip - If = ∫ s in (0 : ℝ)..t,
        (deriv p (autFlowLift p s x) - deriv f (autFlowLift f s x)) from
        (intervalIntegral.integral_sub (hcp.intervalIntegrable 0 t)
          (hcf.intervalIntegrable 0 t)).symm]
      have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := δ * (1 + Lf' * K_gr))
        (f := fun s ↦ deriv p (autFlowLift p s x) - deriv f (autFlowLift f s x))
        (a := 0) (b := t) fun s hs ↦ by
          have hs_mem : s ∈ Icc (-|t|) |t| := by
            have h := uIoc_subset_uIcc hs; rw [mem_uIcc] at h
            rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              exact ⟨by linarith [neg_le_abs t, le_abs_self t],
                by linarith [neg_le_abs t, le_abs_self t]⟩
          rw [Real.norm_eq_abs, show deriv p (autFlowLift p s x) - deriv f (autFlowLift f s x) =
            (deriv p (autFlowLift p s x) - deriv f (autFlowLift p s x)) +
              (deriv f (autFlowLift p s x) - deriv f (autFlowLift f s x)) by ring]
          have hd_pt := (hp (autFlowLift p s x)).2
          have hd_lip := (hLf' (autFlowLift p s x) (autFlowLift f s x)).trans
            (mul_le_mul_of_nonneg_left (hflow_dist s hs_mem) hLf'_nn)
          exact (abs_add_le _ _).trans (by linarith)
      rw [Real.norm_eq_abs, sub_zero] at hb
      exact hb.trans_eq (by dsimp [C_int]; ring)
    have hI_le1 : |Ip - If| ≤ 1 := by
      have hδ1 : δ ≤ 1 / (C_int + 1) := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : δ * C_int ≤ δ * (C_int + 1) := by linarith [hδ]
      exact (hI_diff.trans h1).trans
        ((mul_le_mul_of_nonneg_right hδ1 (by positivity)).trans_eq
          (div_mul_cancel₀ 1 (by positivity)))
    have hexp_lip := abs_exp_sub_exp_le hIf_le hI_le1
    have hδ2 : δ ≤ ε / (C_exp * C_int + 1) :=
      (min_le_right _ _).trans (min_le_right _ _)
    calc |Real.exp Ip - Real.exp If|
      _ ≤ C_exp * |Ip - If| := hexp_lip
      _ ≤ C_exp * (δ * C_int) := mul_le_mul_of_nonneg_left hI_diff (Real.exp_pos _).le
      _ = δ * (C_exp * C_int) := by ring
      _ < δ * (C_exp * C_int + 1) := by linarith [hδ]
      _ ≤ (ε / (C_exp * C_int + 1)) * (C_exp * C_int + 1) :=
          mul_le_mul_of_nonneg_right hδ2 (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)

/-- Every smooth $2\pi$-periodic vector field belongs to `genFlowLieSubalgebra`. -/
theorem genFlowLieSubalgebra_eq_top : genFlowLieSubalgebra = ⊤ := by
  rw [eq_top_iff]
  intro f _
  rw [mem_genFlowLieSubalgebra_iff]
  intro t
  have hf : IsSmoothPeriodicVec f := ⟨f.smooth', f.periodic'⟩
  refine InGenFlowC1Closure.of_c1_approx (isSmoothPosLift_autFlowLift hf t)
    (autFlowDiffZero_coe hf t) fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hstab⟩ := autFlowLift_c1_stability f t hε
  obtain ⟨p, hp_mem, hp_approx⟩ := exists_ctrlLieSubalgebra_c1_approx f hδ
  have hp_flow : InGenFlowC1Closure (autFlowDiffZero ⟨p.smooth', p.periodic'⟩ t) :=
    (ctrlLieSubalgebra_le_genFlowLieSubalgebra hp_mem) t
  exact ⟨autFlowDiffZero ⟨p.smooth', p.periodic'⟩ t, autFlowLift p t, hp_flow,
    isSmoothPosLift_autFlowLift ⟨p.smooth', p.periodic'⟩ t, autFlowDiffZero_coe _ t,
    fun x _ ↦ hstab p hp_approx x⟩

/-- For every smooth $2\pi$-periodic vector field $f$ and every $t \in \mathbb{R}$, the autonomous
flow diffeomorphism $\Phi_f^t \in \mathrm{Diff}^0(\mathbb{T})$ lies in `InGenFlowC1Closure`. -/
theorem inGenFlowC1Closure_autFlowDiffZero {f : ℝ → ℝ} (hf : IsSmoothPeriodicVec f) (t : ℝ) :
    InGenFlowC1Closure (autFlowDiffZero hf t) := by
  let fv : SmoothPeriodicVec := ⟨f, hf.1, hf.2⟩
  have hmem : fv ∈ genFlowLieSubalgebra := by rw [genFlowLieSubalgebra_eq_top]; trivial
  exact hmem t

end Papers.arxiv_2503_14450

end
