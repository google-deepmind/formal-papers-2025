module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ríos-Monje, C. A. Plata, D.
   Guéry-Odelin, A. Prados, "Time-optimal synchronisation to self-sustained oscillations under
   bounded control", arXiv:2507.19560, https://arxiv.org/abs/2507.19560, DOI:
   https://doi.org/10.1103/ydzs-l1zd. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LienardFlow

/-!
# Minimum-Time Synchronisation Model, Limit Cycle Defining Function, and Pontryagin Extremals

Formalizes the mathematical model of time-optimal synchronisation of a classical Liénard
oscillator $\ddot{x} + \mu h(x)\dot{x} + V'(x) = F(t)$ under bounded control $|F(t)| \le K$ to
its limit cycle $\{\chi_{\ell c}(\bm{x}; \mu) = 0\}$, together with the Pontryagin Hamiltonian,
costate adjoint dynamics, transversality condition, and Pontryagin Maximum Principle (PMP)
extremals.

## Main declarations

* `Papers.arxiv_2507_19560.pontryaginHamiltonian`: the Pontryagin Hamiltonian
  $\mathcal{H}(\bm{x}, \bm{p}, p_0; F) = \bm{p} \cdot \bm{f}(\bm{x}, F) + p_0$.
* `Papers.arxiv_2507_19560.costateField`: the costate vector field
  $-\nabla_{\bm{x}}\mathcal{H} = -(\mathrm{D}_{\bm{x}}\bm{f})^* \bm{p}$.
* `Papers.arxiv_2507_19560.LimitCycleDefiningFunction`: $C^2$ defining function
  $\chi_{\ell c}$ of the Liénard limit cycle with extreme points $(\pm x_{\ell c}^{\max}, 0)$,
  outward normal gradient, and flow invariance, together with its first- and second-order
  directional derivative identities at the limit cycle.
* `Papers.arxiv_2507_19560.IsPMPExtremal`: necessary conditions of Pontryagin's Maximum
  Principle for the minimum-time synchronisation problem.

## Source correspondence

* `main.tex` (`arXiv:2507.19560v2`):
  Eqs. `(1)–(9)` and Eq. `(17)`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2507_19560

/-! ### 1. Pontryagin Hamiltonian and Costate Vector Field -/

/-- The Pontryagin Hamiltonian `ℋ(x, p, p₀; F) = ⟪p, f(x, F)⟫ + p₀` for the driven Liénard
oscillator (`Eq. (6)` of `arXiv:2507.19560v2`). -/
@[nolint defsWithUnderscore]
noncomputable def pontryaginHamiltonian (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (p₀ F : ℝ) : ℝ :=
  p 0 * x 1 + p 1 * (-μ * h (x 0) * x 1 - deriv V (x 0) + F) + p₀

theorem pontryaginHamiltonian_def (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (p₀ F : ℝ) :
    pontryaginHamiltonian μ h V x p p₀ F =
      p 0 * x 1 + p 1 * (-μ * h (x 0) * x 1 - deriv V (x 0) + F) + p₀ := by
  dsimp [pontryaginHamiltonian]

@[simp] theorem pontryaginHamiltonian_apply (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (p₀ F : ℝ) :
    pontryaginHamiltonian μ h V x p p₀ F =
      p 0 * x 1 + p 1 * (-μ * h (x 0) * x 1 - deriv V (x 0) + F) + p₀ := by
  dsimp [pontryaginHamiltonian]

theorem pontryaginHamiltonian_eq_inner (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (p₀ F : ℝ) :
    pontryaginHamiltonian μ h V x p p₀ F =
      ⟪p, ODE.drivenLienardField μ h V (x, F)⟫_ℝ + p₀ := by
  rw [pontryaginHamiltonian_def, ODE.inner_vec2]
  simp only [ODE.drivenLienardField_zero_coord, ODE.drivenLienardField_one_coord]

theorem pontryaginHamiltonian_linear_in_F (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) (p₀ F : ℝ) :
    pontryaginHamiltonian μ h V x p p₀ F =
      pontryaginHamiltonian μ h V x p p₀ 0 + p 1 * F := by
  simp only [pontryaginHamiltonian_apply]; ring

theorem pontryaginHamiltonian_neg_symmetry (μ : ℝ) (h V : ℝ → ℝ) [ODE.IsLienard μ h V]
    (x p : EuclideanSpace ℝ (Fin 2)) (p₀ F : ℝ) :
    pontryaginHamiltonian μ h V (-x) (-p) p₀ (-F) =
      pontryaginHamiltonian μ h V x p p₀ F := by
  simp only [pontryaginHamiltonian_apply, PiLp.neg_apply]
  rw [ODE.IsLienard.even_h (μ := μ) (h := h) (V := V) (x 0), ODE.odd_deriv_V μ h V (x 0)]
  ring

/-- The costate vector field `-∇ₓ ℋ = -(Dₓ f(x, F))* p` governing `dp/dt` (`Eq. (7)` of
`arXiv:2507.19560v2`). -/
@[nolint defsWithUnderscore]
noncomputable def costateField (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ODE.vec2 (p 1 * (μ * deriv h (x 0) * x 1 + deriv (deriv V) (x 0)))
    (-p 0 + μ * h (x 0) * p 1)

theorem costateField_def (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) :
    costateField μ h V x p =
      ODE.vec2 (p 1 * (μ * deriv h (x 0) * x 1 + deriv (deriv V) (x 0)))
        (-p 0 + μ * h (x 0) * p 1) := by
  dsimp [costateField]

@[simp] theorem costateField_zero_coord (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) :
    costateField μ h V x p 0 = p 1 * (μ * deriv h (x 0) * x 1 + deriv (deriv V) (x 0)) := by
  dsimp [costateField]

@[simp] theorem costateField_one_coord (μ : ℝ) (h V : ℝ → ℝ)
    (x p : EuclideanSpace ℝ (Fin 2)) :
    costateField μ h V x p 1 = -p 0 + μ * h (x 0) * p 1 := by
  dsimp [costateField]

theorem costateField_eq_neg_adjoint (μ : ℝ) (h V : ℝ → ℝ) [ODE.IsLienard μ h V]
    (x p : EuclideanSpace ℝ (Fin 2)) (F : ℝ) :
    costateField μ h V x p =
      -(fderiv ℝ (fun y ↦ ODE.drivenLienardField μ h V (y, F)) x).adjoint p := by
  rw [ODE.fderiv_drivenLienardField_state_eq, ODE.adjoint_fderiv_lienardField, ODE.vec2_ext_iff]
  simp only [costateField_zero_coord, costateField_one_coord, PiLp.neg_apply, ODE.vec2_zero,
    ODE.vec2_one]
  constructor <;> ring

theorem costateField_neg_symmetry (μ : ℝ) (h V : ℝ → ℝ) [ODE.IsLienard μ h V]
    (x p : EuclideanSpace ℝ (Fin 2)) :
    costateField μ h V (-x) (-p) = -costateField μ h V x p := by
  have h_odd_dh : Function.Odd (deriv h) := fun u ↦ by
    have hd : HasDerivAt (fun s ↦ h (-s)) (-deriv h (-u)) u := by
      simpa [Function.comp_def, mul_comm] using
        ((ODE.IsLienard.contDiff_h (μ := μ) (h := h) (V := V)).differentiable one_ne_zero
          (-u)).hasDerivAt.scomp u (hasDerivAt_neg u)
    rw [show (fun s ↦ h (-s)) = h from funext (ODE.IsLienard.even_h (μ := μ) (h := h) (V := V))]
      at hd
    linarith [hd.deriv]
  have h_even_ddV : Function.Even (deriv (deriv V)) := fun u ↦ by
    have hd : HasDerivAt (fun s ↦ deriv V (-s)) (-deriv (deriv V) (-u)) u := by
      simpa [Function.comp_def, mul_comm] using
        ((ODE.contDiff_deriv_V μ h V).differentiable one_ne_zero (-u)).hasDerivAt.scomp u
          (hasDerivAt_neg u)
    rw [show (fun s ↦ deriv V (-s)) = fun s ↦ -deriv V s from
      funext (ODE.odd_deriv_V μ h V)] at hd
    have hd2 : HasDerivAt (fun s ↦ -deriv V s) (-deriv (deriv V) u) u :=
      ((ODE.contDiff_deriv_V μ h V).differentiable one_ne_zero u).hasDerivAt.neg
    linarith [hd.unique hd2]
  rw [ODE.vec2_ext_iff]
  simp only [costateField_zero_coord, costateField_one_coord, PiLp.neg_apply]
  rw [h_odd_dh (x 0), h_even_ddV (x 0), ODE.IsLienard.even_h (μ := μ) (h := h) (V := V) (x 0)]
  constructor <;> ring

/-! ### 2. Limit Cycle Defining Function and Directional Derivatives -/

/-- A $C^2$ defining function $\chi_{\ell c} \colon \mathbb{R}^2 \to \mathbb{R}$ for the
limit cycle of a classical Liénard oscillator (`Eqs. (5), (17)` of `arXiv:2507.19560v2`):
- $\chi_{\ell c}(\bm{x}) = 0$ on the limit cycle, $\chi_{\ell c}(\bm{x}) < 0$ in the interior, and
  $\chi_{\ell c}(\bm{x}) > 0$ in the exterior;
- the horizontal extreme points of the limit cycle are $(\pm x_{\ell c}^{\max}, 0)$ with
  $x_{\ell c}^{\max} > 0$, and $x_2 \ne 0$ elsewhere on the limit cycle;
- $\{\chi_{\ell c} = 0\}$ is invariant under the autonomous Liénard flow;
- on $\{\chi_{\ell c} = 0\}$, $\nabla \chi_{\ell c}(\bm{x}) = c\,(\mu h(x_1) x_2 + V'(x_1), x_2)$
  points strictly outward ($c > 0$). -/
structure LimitCycleDefiningFunction (μ : ℝ) (h V : ℝ → ℝ) [ODE.IsLienard μ h V] where
  /-- Scalar defining function $\chi_{\ell c}$ on the phase plane. -/
  χ : EuclideanSpace ℝ (Fin 2) → ℝ
  /-- Maximal horizontal amplitude $x_{\ell c}^{\max} > 0$ of the limit cycle. -/
  xMax : ℝ
  /-- Strict positivity of the limit cycle horizontal amplitude. -/
  xMax_pos : 0 < xMax
  /-- $C^2$ smoothness of $\chi_{\ell c}$ (needed for first- and second-order expansions). -/
  contDiff_χ : ContDiff ℝ 2 χ
  /-- Even reflection symmetry $\chi_{\ell c}(-\bm{x}) = \chi_{\ell c}(\bm{x})$. -/
  even_χ : ∀ x : EuclideanSpace ℝ (Fin 2), χ (-x) = χ x
  /-- Right horizontal extreme point $(+x_{\ell c}^{\max}, 0)$ lies on the limit cycle. -/
  mem_zero_rightExtreme : χ (ODE.vec2 xMax 0) = 0
  /-- Left horizontal extreme point $(-x_{\ell c}^{\max}, 0)$ lies on the limit cycle. -/
  mem_zero_leftExtreme : χ (ODE.vec2 (-xMax) 0) = 0
  /-- The only points on $\{\chi_{\ell c} = 0\}$ with $x_2 = 0$ are $(\pm x_{\ell c}^{\max}, 0)$. -/
  eq_extremes_of_mem_zero_of_snd_eq_zero :
    ∀ x : EuclideanSpace ℝ (Fin 2), χ x = 0 → x 1 = 0 →
      x = ODE.vec2 xMax 0 ∨ x = ODE.vec2 (-xMax) 0
  /-- Forward invariance of $\{\chi_{\ell c} = 0\}$ under the autonomous Liénard flow. -/
  invariant_flow :
    ∀ x : EuclideanSpace ℝ (Fin 2), χ x = 0 → ∀ t : ℝ, 0 ≤ t →
      χ (ODE.lienardFlow μ h V t x) = 0
  /-- Outward non-vanishing gradient along $\{\chi_{\ell c} = 0\}$ (`Eq. (17)`). -/
  outward_fderiv :
    ∀ x : EuclideanSpace ℝ (Fin 2), χ x = 0 →
      ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ χ x v = c * ((μ * h (x 0) * x 1 + deriv V (x 0)) * v 0 + x 1 * v 1)

attribute [nolint defsWithUnderscore]
  LimitCycleDefiningFunction.χ LimitCycleDefiningFunction.xMax

namespace LimitCycleDefiningFunction

variable {μ : ℝ} {h V : ℝ → ℝ} [ODE.IsLienard μ h V] (lc : LimitCycleDefiningFunction μ h V)

/-- Phase-space interior of the limit cycle (`χ_lc < 0`). -/
@[nolint defsWithUnderscore]
def isInterior (x : EuclideanSpace ℝ (Fin 2)) : Prop := lc.χ x < 0

/-- Phase-space exterior of the limit cycle (`χ_lc > 0`). -/
@[nolint defsWithUnderscore]
def isExterior (x : EuclideanSpace ℝ (Fin 2)) : Prop := 0 < lc.χ x

/-- Limit cycle locus (`χ_lc = 0`). -/
@[nolint defsWithUnderscore]
def memCycle (x : EuclideanSpace ℝ (Fin 2)) : Prop := lc.χ x = 0

theorem isInterior_iff (x : EuclideanSpace ℝ (Fin 2)) : lc.isInterior x ↔ lc.χ x < 0 := Iff.rfl
theorem isExterior_iff (x : EuclideanSpace ℝ (Fin 2)) : lc.isExterior x ↔ 0 < lc.χ x := Iff.rfl
theorem memCycle_iff (x : EuclideanSpace ℝ (Fin 2)) : lc.memCycle x ↔ lc.χ x = 0 := Iff.rfl

theorem zero_not_memCycle : ¬ lc.memCycle 0 := by
  intro h0
  rcases lc.eq_extremes_of_mem_zero_of_snd_eq_zero 0 h0 rfl with hr | hl
  · have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = ODE.vec2 lc.xMax 0 0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hr
    simp only [PiLp.zero_apply, ODE.vec2_zero] at h00
    linarith [lc.xMax_pos]
  · have h00 : (0 : EuclideanSpace ℝ (Fin 2)) 0 = ODE.vec2 (-lc.xMax) 0 0 :=
      congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hl
    simp only [PiLp.zero_apply, ODE.vec2_zero] at h00
    linarith [lc.xMax_pos]

theorem snd_ne_zero_of_memCycle_of_ne_extremes {x : EuclideanSpace ℝ (Fin 2)}
    (hx : lc.memCycle x) (hr : x ≠ ODE.vec2 lc.xMax 0) (hl : x ≠ ODE.vec2 (-lc.xMax) 0) :
    x 1 ≠ 0 := fun h1 ↦
  (lc.eq_extremes_of_mem_zero_of_snd_eq_zero x hx h1).elim hr hl

/-- Directional derivative of `χ_lc` along the autonomous Liénard field vanishes identically on
`{χ_lc = 0}`. -/
theorem fderiv_χ_lienardField_eq_zero {x : EuclideanSpace ℝ (Fin 2)} (hx : lc.memCycle x) :
    fderiv ℝ lc.χ x (ODE.classicalLienardField μ h V x) = 0 := by
  obtain ⟨c, -, hc⟩ := lc.outward_fderiv x hx
  rw [hc]
  simp only [ODE.lienardField_zero_coord, ODE.lienardField_one_coord]
  ring

/-- Directional derivative of `χ_lc` along the driven Liénard field on `{χ_lc = 0}` equals
`c * x₂ * F` (`Eq. (19)` of `arXiv:2507.19560v2`). -/
theorem fderiv_χ_drivenLienardField_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : lc.memCycle x)
    (F : ℝ) :
    ∃ c : ℝ, 0 < c ∧
      fderiv ℝ lc.χ x (ODE.drivenLienardField μ h V (x, F)) = c * x 1 * F := by
  obtain ⟨c, hc_pos, hc⟩ := lc.outward_fderiv x hx
  refine ⟨c, hc_pos, ?_⟩
  rw [hc]
  simp only [ODE.drivenLienardField_zero_coord, ODE.drivenLienardField_one_coord]
  ring

/-- Along any curve `γ` reaching `x_f ∈ {χ_lc = 0}` at `t_f` with constant driving `F_f`, the
first time derivative of `t ↦ χ_lc(γ(t))` at `t_f` is `c_f * x₂(t_f) * F_f` (`Eq. (19)`). -/
theorem hasDerivWithinAt_χ_comp_at_terminal {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s : Set ℝ}
    {tf Ff : ℝ} (hγ : HasDerivWithinAt γ (ODE.drivenLienardField μ h V (γ tf, Ff)) s tf)
    (hmem : lc.memCycle (γ tf)) :
    ∃ c : ℝ, 0 < c ∧
      HasDerivWithinAt (fun t ↦ lc.χ (γ t)) (c * γ tf 1 * Ff) s tf := by
  obtain ⟨c, hc_pos, hc⟩ := lc.fderiv_χ_drivenLienardField_eq hmem Ff
  refine ⟨c, hc_pos, ?_⟩
  have hdiff : DifferentiableAt ℝ lc.χ (γ tf) :=
    lc.contDiff_χ.differentiable (by norm_num) (γ tf)
  simpa only [Function.comp_def, hc] using hdiff.hasFDerivAt.comp_hasDerivWithinAt tf hγ

/-- Second-order normal curvature identity at the horizontal extreme points `(±x_lc^max, 0)`:
differentiating `χ_lc(φ_t(x_f)) = 0` twice at `t = 0` gives `∂₂² χ_lc(x_f) = c_f`. -/
theorem second_partial_snd_at_extremes {xf : EuclideanSpace ℝ (Fin 2)}
    (hmem : lc.memCycle xf) (hx2 : xf 1 = 0) :
    ∃ c : ℝ, 0 < c ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ lc.χ xf v = c * deriv V (xf 0) * v 0) ∧
      fderiv ℝ (fun y ↦ fderiv ℝ lc.χ y (ODE.vec2 0 1)) xf (ODE.vec2 0 1) = c := by
  obtain ⟨c, hc_pos, hc⟩ := lc.outward_fderiv xf hmem
  have hxf0_ne : xf 0 ≠ 0 := fun h0 ↦
    lc.zero_not_memCycle (by convert hmem; rw [ODE.vec2_ext_iff]; simp [h0, hx2])
  have hdV_ne : deriv V (xf 0) ≠ 0 := (ODE.deriv_V_eq_zero_iff μ h V).not.mpr hxf0_ne
  refine ⟨c, hc_pos, fun v ↦ ?_, ?_⟩
  · rw [hc v, hx2]; ring
  · let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ODE.lienardFlow μ h V t xf
    have hφ0 : φ 0 = xf := ODE.lienardFlow_zero μ h V xf
    have hφ_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivAt φ (ODE.classicalLienardField μ h V (φ t)) t :=
      fun t ht ↦ ODE.hasDerivAt_lienardFlow_of_nonneg μ h V ht
    let d1χ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ fderiv ℝ lc.χ y (ODE.vec2 1 0)
    let d2χ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ fderiv ℝ lc.χ y (ODE.vec2 0 1)
    have hd1_cd : ContDiff ℝ 1 d1χ :=
      ContDiff.fderiv_apply (lc.contDiff_χ.comp contDiff_snd) contDiff_id contDiff_const
        (by norm_num)
    have hd2_cd : ContDiff ℝ 1 d2χ :=
      ContDiff.fderiv_apply (lc.contDiff_χ.comp contDiff_snd) contDiff_id contDiff_const
        (by norm_num)
    have hdecomp : ∀ y v : EuclideanSpace ℝ (Fin 2),
        fderiv ℝ lc.χ y v = d1χ y * v 0 + d2χ y * v 1 := fun y v ↦ by
      have hv : v = v 0 • ODE.vec2 1 0 + v 1 • ODE.vec2 0 1 := by
        rw [ODE.vec2_ext_iff]; simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [d1χ, d2χ]; ring
    let g₁ : ℝ → ℝ := fun t ↦
      d1χ (φ t) * (φ t 1) + d2χ (φ t) * (-μ * h (φ t 0) * φ t 1 - deriv V (φ t 0))
    have hg₁_eq : ∀ t : ℝ, 0 ≤ t →
        HasDerivAt (fun s ↦ lc.χ (φ s)) (g₁ t) t := fun t ht ↦ by
      have hdiff : DifferentiableAt ℝ lc.χ (φ t) :=
        lc.contDiff_χ.differentiable (by norm_num) (φ t)
      have hd := hdiff.hasFDerivAt.comp_hasDerivAt t (hφ_deriv t ht)
      have hval : fderiv ℝ lc.χ (φ t) (ODE.classicalLienardField μ h V (φ t)) = g₁ t := by
        rw [hdecomp]
        simp only [g₁, ODE.lienardField_zero_coord, ODE.lienardField_one_coord]
      simpa only [Function.comp_def, hval] using hd
    have hconst_deriv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivWithinAt (fun s ↦ lc.χ (φ s)) 0 (Ici 0) t := fun t ht ↦
      ((hasDerivWithinAt_const t (Ici 0) (0 : ℝ)).congr
        (fun s hs ↦ lc.invariant_flow xf hmem s hs) (lc.invariant_flow xf hmem t ht))
    have hg₁_zero : ∀ t ∈ Ici (0 : ℝ), g₁ t = 0 := fun t ht ↦
      ((hg₁_eq t ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht)).symm.trans
        ((hconst_deriv t ht).derivWithin (uniqueDiffOn_Ici (0 : ℝ) t ht))
    have h0_mem : (0 : ℝ) ∈ Ici (0 : ℝ) := self_mem_Ici
    have hg₁_deriv_zero : HasDerivWithinAt g₁ 0 (Ici 0) 0 :=
      (hasDerivWithinAt_const 0 (Ici 0) (0 : ℝ)).congr hg₁_zero (hg₁_zero 0 h0_mem)
    have hφ0_coord : HasDerivAt (fun s ↦ φ s 0) (φ 0 1) 0 :=
      (ODE.hasDerivAt_iff_coord.mp (hφ_deriv 0 le_rfl)).1
    have hφ1_coord : HasDerivAt (fun s ↦ φ s 1)
        (-μ * h (φ 0 0) * φ 0 1 - deriv V (φ 0 0)) 0 :=
      (ODE.hasDerivAt_iff_coord.mp (hφ_deriv 0 le_rfl)).2
    have hd1_val : d1χ (φ 0) = c * deriv V (xf 0) := by
      dsimp only [d1χ]; rw [hφ0, hc]; simp [hx2]
    have hd2_val : d2χ (φ 0) = 0 := by
      dsimp only [d2χ]; rw [hφ0, hc]; simp [hx2]
    have hd_d1 : HasDerivAt (fun s ↦ d1χ (φ s))
        (fderiv ℝ d1χ xf (ODE.classicalLienardField μ h V xf)) 0 := by
      simpa only [Function.comp_def, hφ0] using
        ((hd1_cd.differentiable (by norm_num) (φ 0)).hasFDerivAt.comp_hasDerivAt 0
          (hφ_deriv 0 le_rfl))
    have hd_d2 : HasDerivAt (fun s ↦ d2χ (φ s))
        (fderiv ℝ d2χ xf (ODE.classicalLienardField μ h V xf)) 0 := by
      simpa only [Function.comp_def, hφ0] using
        ((hd2_cd.differentiable (by norm_num) (φ 0)).hasFDerivAt.comp_hasDerivAt 0
          (hφ_deriv 0 le_rfl))
    have hd_term2 : DifferentiableAt ℝ
        (fun s ↦ -μ * h (φ s 0) * φ s 1 - deriv V (φ s 0)) 0 := by
      have hh0 : DifferentiableAt ℝ (fun s ↦ h (φ s 0)) 0 :=
        DifferentiableAt.comp (g := h) 0
          ((ODE.IsLienard.contDiff_h (μ := μ) (h := h) (V := V)).differentiable (by norm_num)
            (φ 0 0)) hφ0_coord.differentiableAt
      have hdV0 : DifferentiableAt ℝ (fun s ↦ deriv V (φ s 0)) 0 :=
        DifferentiableAt.comp (g := deriv V) 0
          ((ODE.contDiff_deriv_V μ h V).differentiable (by norm_num)
            (φ 0 0)) hφ0_coord.differentiableAt
      exact ((hh0.const_mul (-μ)).mul hφ1_coord.differentiableAt).sub hdV0
    have hg₁_deriv : HasDerivAt g₁
        (fderiv ℝ d1χ xf (ODE.classicalLienardField μ h V xf) * (φ 0 1) +
          d1χ (φ 0) * (-μ * h (φ 0 0) * φ 0 1 - deriv V (φ 0 0)) +
          (fderiv ℝ d2χ xf (ODE.classicalLienardField μ h V xf) *
            (-μ * h (φ 0 0) * φ 0 1 - deriv V (φ 0 0)) +
            d2χ (φ 0) * deriv (fun s ↦ -μ * h (φ s 0) * φ s 1 - deriv V (φ s 0)) 0)) 0 :=
      (hd_d1.mul hφ1_coord).add (hd_d2.mul hd_term2.hasDerivAt)
    have hderiv_eq :
        fderiv ℝ d1χ xf (ODE.classicalLienardField μ h V xf) * (φ 0 1) +
          d1χ (φ 0) * (-μ * h (φ 0 0) * φ 0 1 - deriv V (φ 0 0)) +
          (fderiv ℝ d2χ xf (ODE.classicalLienardField μ h V xf) *
            (-μ * h (φ 0 0) * φ 0 1 - deriv V (φ 0 0)) +
            d2χ (φ 0) * deriv (fun s ↦ -μ * h (φ s 0) * φ s 1 - deriv V (φ s 0)) 0) = 0 :=
      (hg₁_deriv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (0 : ℝ) 0 h0_mem)).symm.trans
        (hg₁_deriv_zero.derivWithin (uniqueDiffOn_Ici (0 : ℝ) 0 h0_mem))
    have hfield_xf : ODE.classicalLienardField μ h V xf = (-deriv V (xf 0)) • ODE.vec2 0 1 := by
      rw [ODE.vec2_ext_iff]; simp [hx2]
    rw [hd1_val, hd2_val, hφ0, hx2, hfield_xf] at hderiv_eq
    simp only [map_smul, smul_eq_mul] at hderiv_eq
    have hpoly : (fderiv ℝ d2χ xf (ODE.vec2 0 1) - c) * deriv V (xf 0) ^ 2 = 0 := by
      linear_combination hderiv_eq
    rcases mul_eq_zero.mp hpoly with hsub | hsq
    · exact sub_eq_zero.mp hsub
    · exact absurd (sq_eq_zero_iff.mp hsq) hdV_ne

end LimitCycleDefiningFunction

/-! ### 3. Pontryagin Maximum Principle (PMP) Extremal Conditions -/

/-- Necessary conditions of Pontryagin's Maximum Principle (`Eqs. (6)–(9)` of `arXiv:2507.19560v2`)
for a trajectory-control-costate quadruple `(x, F, p, p₀)` on `[0, t_f]` driving the Liénard
oscillator to the limit cycle `{χ_lc = 0}` under control bound `|F(t)| ≤ K`. -/
structure IsPMPExtremal (μ : ℝ) (h V : ℝ → ℝ) [ODE.IsLienard μ h V]
    (lc : LimitCycleDefiningFunction μ h V) (K tf : ℝ)
    (x p : ℝ → EuclideanSpace ℝ (Fin 2)) (F : ℝ → ℝ) (p₀ : ℝ) : Prop where
  /-- Strictly positive terminal synchronisation time `t_f > 0`. -/
  tf_pos : 0 < tf
  /-- Strictly positive external force bound `K > 0`. -/
  K_pos : 0 < K
  /-- Lebesgue measurability of the control protocol `F` on `[0, t_f]`. -/
  control_meas : AEStronglyMeasurable F (volume.restrict (Icc 0 tf))
  /-- Pointwise non-holonomic control bound `|F(t)| ≤ K` on `[0, t_f]`. -/
  control_bound : ∀ t ∈ Icc 0 tf, |F t| ≤ K
  /-- Continuity of the state trajectory `x` on `[0, t_f]`. -/
  cont_x : ContinuousOn x (Icc 0 tf)
  /-- Continuity of the costate trajectory `p` on `[0, t_f]`. -/
  cont_p : ContinuousOn p (Icc 0 tf)
  /-- Integral state equation `x(t) = x(0) + ∫_0^t f(x(τ), F(τ)) dτ` (`Eq. (2)`). -/
  state_integral :
    ∀ t ∈ Icc 0 tf, x t = x 0 + ∫ τ in (0 : ℝ)..t, ODE.drivenLienardField μ h V (x τ, F τ)
  /-- Canonical costate differential equation `dp/dt = -∇ₓ ℋ` (`Eq. (7)`). -/
  costate_deriv :
    ∀ t ∈ Icc 0 tf, HasDerivWithinAt p (costateField μ h V (x t) (p t)) (Icc 0 tf) t
  /-- Non-positivity of the abnormal multiplier `p₀ ≤ 0`. -/
  p₀_nonpos : p₀ ≤ 0
  /-- Non-triviality condition `(p(t), p₀) ≠ (0, 0)` for all `t ∈ [0, t_f]`. -/
  nontrivial : ∀ t ∈ Icc 0 tf, p t ≠ 0 ∨ p₀ ≠ 0
  /-- Hamiltonian upper bound `ℋ(x(t), p(t), p₀; u) ≤ 0` for all `u ∈ [-K, K]` (`Eq. (8)`). -/
  hamiltonian_max :
    ∀ t ∈ Icc 0 tf, ∀ u ∈ Icc (-K) K, pontryaginHamiltonian μ h V (x t) (p t) p₀ u ≤ 0
  /-- Hamiltonian vanishing along the optimal control `ℋ(x(t), p(t), p₀; F(t)) = 0` (`Eq. (8)`). -/
  hamiltonian_zero :
    ∀ t ∈ Icc 0 tf, pontryaginHamiltonian μ h V (x t) (p t) p₀ (F t) = 0
  /-- Terminal state lies on the limit cycle `χ_lc(x(t_f)) = 0` (`Eq. (5)`). -/
  terminal_on_lc : lc.memCycle (x tf)
  /-- Terminal transversality condition `⟪p(t_f), f₀(x(t_f))⟫ = 0` (`Eq. (9)`). -/
  transversality : ⟪p tf, ODE.classicalLienardField μ h V (x tf)⟫_ℝ = 0

end Papers.arxiv_2507_19560
