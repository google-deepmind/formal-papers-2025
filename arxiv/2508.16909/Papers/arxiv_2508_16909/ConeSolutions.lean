module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shifan Kang, Bingsong Long, Hairong Yuan,
   "Hypersonic similarity law for steady compressible Euler flows past slender bodies within the
   framework of Radon measure solutions", arXiv:2508.16909, https://arxiv.org/abs/2508.16909.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/
public import Papers.arxiv_2508_16909.CircularRadon
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-! # Cylindrical Axisymmetric Radon Measure Solutions for Slender Cones
Cylindrical velocity projections, zero-swirl 3D Cartesian reconstruction, and regular-singular Radon
measure solutions for steady Euler (`\label{th3.2}`, §4.3) and HSD (`\label{th3.3}`, §4.4) cone
flows under standard Lean axioms (`arXiv:2508.16909v2`; equation lemmas `coneM_def`,
`coneWallPressure_def`, `coneBoundaryU_def`, `coneBoundaryV_def`, `coneHSDIntegral_def`,
`coneHSDWallPressure_def`, `coneHSDBoundaryU_def`; errata in `ConeErrata`). -/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2508_16909
open Filter MeasureTheory Set Topology LocallyFiniteSignedMeasure
open scoped ContDiff ENNReal NNReal
local notation "I0" => Ici (0 : ℝ)
local notation:max "CD1(" f ")" => ContDiffOn ℝ 1 f (Ici 0)
local notation:max "CD2(" f ")" => ContDiffOn ℝ 2 f (Ici 0)
local notation:max "C0(" f ")" => ContinuousOn f (Ici 0)
local notation:max "HD0(" f "," d "," x ")" => HasDerivWithinAt f d (Ici 0) x
local notation "SF" => LocallyFiniteSignedMeasure (ℝ × ℝ)
local notation "M2" => Measure (ℝ × ℝ)
local notation "R3" => ℝ × ℝ × ℝ
local notation:max "IFMC(" μ ")" => IsFiniteMeasureOnCompacts μ
local notation:max "qW(" τ "," f "," x ")" => 1 + τ ^ 2 * bSlope f x ^ 2
local notation:max "sW(" τ "," f "," x ")" => Real.sqrt (1 + τ ^ 2 * bSlope f x ^ 2)
local notation:max "cW(" τ "," f "," w "," t ")" => τ * f t * √(1 + (τ * bSlope f t) ^ 2) * w t
local notation:max "hW(" f "," w "," t ")" => f t * Real.sqrt (1 + bSlope f t ^ 2) * w t
local notation:max "ind(" s "," g "," p ")" => Set.indicator s g p
local notation:max "ofR(" c ")" => ENNReal.ofReal c
local notation:max "vR(" s ")" => volume.restrict s
local notation:max "oC(" s ")" => LocallyFiniteSignedMeasure.ofMeasure (circularLebesgue.restrict s)
local notation:max "of21(" h ")" => ContDiffOn.of_le h one_le_two
local notation:max "cC(" v ")" => continuousOn_const (c := v)
local notation:max "sNe(" e ")" => ne_of_gt (Real.sqrt_pos.mpr e)
local notation:max "iIf(" c "," a "," b ")" => (if c then a else b)
local notation:max "mCD(" h "," τ ")" => contDiffOn_const_mul_Ici h τ
local notation:max "liM(" a "," b ")" => locallyIntegrableOn_mul_continuousOn_Ici a b
local notation "bS" => bSlope
local notation "bC" => bCurv
local notation "cDom" => coneDomainCyl
local notation "cBdy" => coneBoundaryCyl
local notation "sDom" => coneScaledDomainCyl
local notation "sBdy" => coneScaledBoundaryCyl
local notation "cRes" => circularLebesgue.restrict
local notation "pInf" => oncomingPressure
local notation "eInf" => oncomingEnthalpy
local notation "eBar" => scaledOncomingEnthalpy
local notation "sOp" => scaledOncomingPressure
local notation "eDom" => epigraphDomain
local notation "eBdy" => epigraphBoundary
local notation "nCGD" => nonnegCircularGraphDirac
/-! ### 1. Cylindrical velocity projections and axisymmetric slip equivalence -/
/-- Axial velocity $u_x$. -/ def cylUx (u _v _w _θ : ℝ) : ℝ := u
/-- Radial velocity $u_r$. -/ def cylUr (_u v w θ : ℝ) : ℝ := v * Real.cos θ + w * Real.sin θ
/-- Swirl velocity $u_\theta$. -/
def cylUtheta (_u v w θ : ℝ) : ℝ := w * Real.cos θ - v * Real.sin θ
/-- Cylindrical radius $r$. -/ def cylRadius (p : R3) : ℝ := √(p.2.1 ^ 2 + p.2.2 ^ 2)
local notation "cR" => cylRadius
/-- Zero-swirl Cartesian velocity reconstruction. -/
def cartVelOfAxisym (u_cyl v_cyl : ℝ × ℝ → ℝ) (p : R3) : R3 := if cR p = 0 then (u_cyl (p.1, 0), 0,
  0)
  else (u_cyl (p.1, cR p), v_cyl (p.1, cR p) * (p.2.1 / cR p), v_cyl (p.1, cR p) * (p.2.2 / cR p))
local notation "cVA" => cartVelOfAxisym
/-- Cylindrical axisymmetric slip $v = \tau u f'(x)$ on $\Gamma_{as}$. -/
def IsConeSlipCyl (τ : ℝ) (f : ℝ → ℝ) (u_cyl v_cyl : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ cBdy τ f, v_cyl p = τ * u_cyl p * bS f p.1
/-- Scaled cylindrical HSD slip $\bar{v} = f'(\bar{x})$ on $\Gamma'_{as}$. -/
def IsConeHSDSlipCyl (f : ℝ → ℝ) (v_cyl : ℝ × ℝ → ℝ) : Prop := ∀ p ∈ sBdy f, v_cyl p = bS f p.1
/-- Consistent 3D Cartesian slip $\tau^2 u f f' = y v + z w$ on $\Gamma$. -/
def IsConeSlip3DRepaired (τ : ℝ) (f : ℝ → ℝ) (u v w : R3 → ℝ) : Prop := ∀ x y z,
  (x, y, z) ∈ coneBoundary3D τ f → τ ^ 2 * u (x, y, z) * f x * bS f x = y * v (x, y, z) + z * w (x,
    y, z)
@[simp, grind =] theorem cylUx_def (u v w θ : ℝ) : cylUx u v w θ = u := rfl
@[simp, grind =] theorem cylUr_def (u v w θ : ℝ) :
    cylUr u v w θ = v * Real.cos θ + w * Real.sin θ := rfl
@[simp, grind =] theorem cylUtheta_def (u v w θ : ℝ) :
    cylUtheta u v w θ = w * Real.cos θ - v * Real.sin θ := rfl
@[simp, grind =] theorem cylRadius_def (p : R3) : cylRadius p = √(p.2.1 ^ 2 + p.2.2 ^ 2) := rfl
theorem cartVelOfAxisym_def (u v : ℝ × ℝ → ℝ) (p : R3) : cartVelOfAxisym u v p = if cR p = 0 then
    (u (p.1, 0), 0, 0) else (u (p.1, cR p), v (p.1, cR p) * (p.2.1 / cR p), v (p.1,
      cR p) * (p.2.2 / cR p)) := rfl
@[simp, grind =] theorem isConeSlipCyl_iff {τ : ℝ} {f : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} :
    IsConeSlipCyl τ f u v ↔ ∀ p ∈ cBdy τ f, v p = τ * u p * bS f p.1 := Iff.rfl
@[simp, grind =] theorem isConeHSDSlipCyl_iff {f : ℝ → ℝ} {v : ℝ × ℝ → ℝ} :
    IsConeHSDSlipCyl f v ↔ ∀ p ∈ sBdy f, v p = bS f p.1 := Iff.rfl
@[simp, grind =] theorem isConeSlip3DRepaired_iff {τ : ℝ} {f : ℝ → ℝ} {u v w : R3 → ℝ} :
    IsConeSlip3DRepaired τ f u v w ↔ ∀ x y z, (x, y, z) ∈ coneBoundary3D τ f →
      τ ^ 2 * u (x, y, z) * f x * bS f x = y * v (x, y, z) + z * w (x, y, z) := Iff.rfl
theorem cylVel_sq_sum_eq (u v w θ : ℝ) :
    cylUx u v w θ ^ 2 + cylUr u v w θ ^ 2 + cylUtheta u v w θ ^ 2 = u ^ 2 + v ^ 2 + w ^ 2 := by
  simp only [cylUx_def, cylUr_def, cylUtheta_def]
  linear_combination (v ^ 2 + w ^ 2) * Real.cos_sq_add_sin_sq θ
theorem eulerPressure3D_cyl_eq (γ ρ u v w E θ : ℝ) : eulerPressure3D γ ρ (cylUx u v w θ)
    (cylUr u v w θ) (cylUtheta u v w θ) E = eulerPressure3D γ ρ u v w E := by
  simp only [eulerPressure3D_def, cylVel_sq_sum_eq]
theorem eulerPressure3D_zero_swirl_eq_2D (γ ρ u_x u_r E : ℝ) :
    eulerPressure3D γ ρ u_x u_r 0 E = eulerPressure2D γ ρ u_x u_r E := by
  simp [eulerPressure3D_def, eulerPressure2D_def]
theorem hsdPressure3D_zero_swirl_eq_2D (γ ρ u_x u_r E : ℝ) :
    hsdPressure3D γ ρ u_x u_r 0 E = hsdPressure2D γ ρ u_x u_r E := by simp [hsdPressure3D_def]
theorem cylRadius_nonneg (p : R3) : 0 ≤ cylRadius p := Real.sqrt_nonneg _
theorem cylRadius_eq_zero_iff {p : R3} : cylRadius p = 0 ↔ p.2.1 = 0 ∧ p.2.2 = 0 := by
  rw [cylRadius_def, Real.sqrt_eq_zero (by positivity)]
  exact ⟨fun h ↦ by constructor <;> nlinarith [sq_nonneg p.2.1, sq_nonneg p.2.2], fun ⟨a, b⟩ ↦ by
    simp [a, b]⟩
@[simp] theorem cartVelOfAxisym_fst (u v : ℝ × ℝ → ℝ) (p : R3) :
    (cartVelOfAxisym u v p).1 = u (p.1, cR p) := by
      rw [cartVelOfAxisym_def]; split_ifs with hr <;> [rw [hr]; rfl]
theorem cartVelOfAxisym_eq_div (u v : ℝ × ℝ → ℝ) (p : R3) : cartVelOfAxisym u v p =
    (u (p.1, cR p), v (p.1, cR p) * (p.2.1 / cR p), v (p.1, cR p) * (p.2.2 / cR p)) := by
  rw [cartVelOfAxisym_def]; split_ifs with hr
  · obtain ⟨hy, hz⟩ := cylRadius_eq_zero_iff.mp hr; rw [hr]; simp [hy, hz]
  · rfl
theorem radial_dot_cartVelOfAxisym (u v : ℝ × ℝ → ℝ) (x y z : ℝ) : y * (cVA u v (x, y, z)).2.1 +
    z * (cVA u v (x, y, z)).2.2 = cR (x, y, z) * v (x, cR (x, y, z)) := by
  rw [cartVelOfAxisym_def]; split_ifs with hr; · rw [hr]; simp
  · have hr2 : y ^ 2 + z ^ 2 = cR (x, y, z) ^ 2 := (Real.sq_sqrt (by positivity)).symm
    dsimp only; field_simp [hr]; linear_combination v (x, cR (x, y, z)) * hr2
private lemma cylRadius_y0 {x y : ℝ} (hy : 0 ≤ y) : cR (x, y, 0) = y := by
  rw [cylRadius_def]; dsimp only; rw [zero_pow two_ne_zero, add_zero, Real.sqrt_sq hy]
theorem isConeSlip3DRepaired_of_isConeSlipCyl {τ : ℝ} (hτ : 0 ≤ τ) {f : ℝ → ℝ}
    (hf : ∀ x ≥ 0, 0 ≤ f x) {u v : ℝ × ℝ → ℝ} (hslip : IsConeSlipCyl τ f u v) :
    IsConeSlip3DRepaired τ f (fun p ↦ (cVA u v p).1) (fun p ↦ (cVA u v p).2.1)
      (fun p ↦ (cVA u v p).2.2) := by
  intro x y z ⟨hx, hyz⟩; dsimp only at hx hyz ⊢
  have hr : cR (x, y, z) = τ * f x := by
    rw [cylRadius_def]; dsimp only; rw [hyz, ← mul_pow, Real.sqrt_sq (mul_nonneg hτ (hf x hx))]
  rw [radial_dot_cartVelOfAxisym, cartVelOfAxisym_fst, hr, hslip (x, τ * f x) ⟨hx, rfl⟩]; ring
theorem isConeSlip3DRepaired_iff_isConeSlipCyl {τ : ℝ} (hτ : 0 < τ) {f : ℝ → ℝ} (hf0 : f 0 = 0)
    (hfp : ∀ x > 0, 0 < f x) {u v : ℝ × ℝ → ℝ} (hapex : v (0, 0) = τ * u (0, 0) * bS f 0) :
    IsConeSlip3DRepaired τ f (fun p ↦ (cVA u v p).1) (fun p ↦ (cVA u v p).2.1)
      (fun p ↦ (cVA u v p).2.2) ↔ IsConeSlipCyl τ f u v := by
  refine ⟨fun h3d ⟨x, r⟩ ⟨hx, hr⟩ ↦ ?_, isConeSlip3DRepaired_of_isConeSlipCyl hτ.le
    fun x hx ↦ (eq_or_lt_of_le hx).elim (fun h ↦ by simp [← h, hf0]) fun h ↦ (hfp x h).le⟩
  dsimp only at hx hr ⊢; rcases eq_or_lt_of_le hx with rfl | hxp; · simp [hr, hf0, hapex]
  have h := h3d x (τ * f x) 0 ⟨hx, by ring⟩; dsimp only at h
  rw [radial_dot_cartVelOfAxisym, cartVelOfAxisym_fst,
    cylRadius_y0 (mul_pos hτ (hfp x hxp)).le] at h
  rw [hr]; exact mul_left_cancel₀ (mul_pos hτ (hfp x hxp)).ne' (by linarith)
theorem isConeHSDSlip3D_of_isConeHSDSlipCyl {f : ℝ → ℝ} (hf : ∀ x ≥ 0, 0 ≤ f x) (u : ℝ × ℝ → ℝ)
    {v : ℝ × ℝ → ℝ} (hslip : IsConeHSDSlipCyl f v) :
    IsConeHSDSlip3D f (fun p ↦ (cVA u v p).2.1) (fun p ↦ (cVA u v p).2.2) := by
  intro x y z hmem; obtain ⟨hx, hyz⟩ := mem_coneScaledBoundary3D.mp hmem; dsimp only at hx hyz ⊢
  have hr : cR (x, y, z) = f x := by
    rw [cylRadius_def]; dsimp only; rw [hyz, Real.sqrt_sq (hf x hx)]
  have hdot := radial_dot_cartVelOfAxisym u v x y z; rw [hr, hslip (x, f x) ⟨hx,
    rfl⟩] at hdot; linarith
theorem isConeHSDSlip3D_iff_isConeHSDSlipCyl {f : ℝ → ℝ} (hf0 : f 0 = 0) (hfp : ∀ x > 0, 0 < f x)
    (u : ℝ × ℝ → ℝ) {v : ℝ × ℝ → ℝ} (hapex : v (0, 0) = bS f 0) :
    IsConeHSDSlip3D f (fun p ↦ (cVA u v p).2.1) (fun p ↦ (cVA u v p).2.2) ↔ IsConeHSDSlipCyl f v :=
        by
  refine ⟨fun h3d ⟨x, r⟩ ⟨hx, hr⟩ ↦ ?_, isConeHSDSlip3D_of_isConeHSDSlipCyl
    (fun x hx ↦ (eq_or_lt_of_le hx).elim (fun h ↦ by simp [← h, hf0]) fun h ↦ (hfp x h).le) u⟩
  dsimp only at hx hr ⊢; rcases eq_or_lt_of_le hx with rfl | hxp; · simp [hr, hf0, hapex]
  have h := h3d x (f x) 0 (mem_coneScaledBoundary3D.mpr ⟨hx, by ring⟩)
  have hdot := radial_dot_cartVelOfAxisym u v x (f x) 0
  rw [cylRadius_y0 (hfp x hxp).le] at hdot; dsimp only at h
  rw [hr]; exact mul_left_cancel₀ (hfp x hxp).ne' (by linarith)
/-! ### 2. Shared cylindrical-cone calculus and weak-equation package -/
theorem cSl {f : ℝ → ℝ} (hf : CD1(f)) : C0(bS f) :=
    hf.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
theorem cSq {f : ℝ → ℝ} (hf : CD1(f)) (c : ℝ) : C0(fun x ↦ qW(c,f,x)) :=
  cC((1 : ℝ)).add (cC(c ^ 2).mul ((cSl hf).fun_pow 2))
theorem cLi {w : ℝ → ℝ} (hw : C0(w)) : LocallyIntegrableOn w I0 volume :=
    hw.locallyIntegrableOn measurableSet_Ici
theorem cSlMul {f w : ℝ → ℝ} (hf : CD1(f)) (hw : C0(w)) (c : ℝ) : C0(fun x ↦ c * bS f x * w x) :=
  (cC(c).mul (cSl hf)).mul hw
/-- Weighted circular-cone graph Dirac measure. -/
def coneGraphDirac {g : ℝ → ℝ} (hg : CD1(g)) (w : ℝ → ℝ) (hw : C0(w)) : SF :=
  weightedCircularGraphDirac g w hg (cLi hw)
local notation:max "cGD(" hg "," w "," hw ")" => coneGraphDirac hg w hw
private lemma ii_Ici {q : ℝ → ℝ} (hq : C0(q)) {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable q volume 0 x := (hq.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hx
private lemma contOn_Ici_of_tendsto {f g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0))
    (hlim : Tendsto f (𝓝[>] 0) (𝓝 (f 0))) (heq : ∀ x > 0, f x = g x) : C0(f) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx with rfl | hxp
  · rw [ContinuousWithinAt, show I0 = insert 0 (Ioi 0) by ext t; simp [le_iff_eq_or_lt, eq_comm],
      nhdsWithin_insert]; exact tendsto_sup.mpr ⟨tendsto_pure_nhds _ _, hlim⟩
  · rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hxp),
      ← nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hxp)]; exact (hg x hxp).congr heq (heq x hxp)
private lemma tendsto_Ioi0 {g : ℝ → ℝ} (hg : C0(g)) : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
  (hg 0 (le_rfl : (0 : ℝ) ∈ I0)).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
private lemma tendsto_int_div_sq {f ψ : ℝ → ℝ} (hf : CD1(f)) (h0 : f 0 = 0)
    (hp : ∀ t ≥ 0, 0 < bS f t) (hψ : C0(ψ)) :
    Tendsto (fun x ↦ (∫ t in (0 : ℝ)..x, 2 * f t * bS f t * ψ t) / f x ^ 2) (𝓝[>] 0) (𝓝 (ψ 0)) := by
  have hc : C0(fun t ↦ 2 * f t * bS f t) := (cC((2 : ℝ)).mul hf.continuousOn).mul (cSl hf)
  have hint {x : ℝ} (hx : 0 ≤ x) : ∫ t in (0 : ℝ)..x, 2 * f t * bS f t = f x ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hx
      ((hf.continuousOn.fun_pow 2).mono Icc_subset_Ici_self) (fun t ht ↦
        (((hf.differentiableOn one_ne_zero t ht.1.le).hasDerivWithinAt.fun_pow 2).congr_deriv
          (by rw [← bSlope_def]; ring)).mono (Ioi_subset_Ici_iff.mpr ht.1.le)) (ii_Ici hc hx),
            h0]; ring
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  obtain ⟨δ, hδ, hbd⟩ := Metric.continuousWithinAt_iff.mp (hψ 0 (le_rfl : (0 : ℝ) ∈ I0)) (ε / 2)
    (half_pos hε)
  refine ⟨δ, hδ, fun x hxg hxd ↦ ?_⟩; let p (t : ℝ) := 2 * f t * bS f t
  have hxl : x < δ := by rwa [Real.dist_eq, sub_zero, abs_of_pos hxg] at hxd
  have hfx := b_pos hf h0 hp hxg; have hi2 := ii_Ici hc hxg.le; set I := ∫ t in (0 : ℝ)..x,
    p t * ψ t
  have hdiff : I - ψ 0 * f x ^ 2 = ∫ t in (0 : ℝ)..x, p t * (ψ t - ψ 0) := by
    rw [← hint hxg.le, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (show IntervalIntegrable (fun t ↦ p t * ψ t) volume 0 x from ii_Ici (hc.mul hψ) hxg.le)
        (hi2.const_mul (ψ 0))]
    exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [p]; ring
  have habs : |∫ t in (0 : ℝ)..x, p t * (ψ t - ψ 0)| ≤ (ε / 2) * f x ^ 2 := by
    refine (intervalIntegral.abs_integral_le_integral_abs hxg.le).trans
      ((intervalIntegral.integral_mono_on hxg.le
      (ii_Ici (hc.mul (hψ.sub cC(ψ 0))).abs hxg.le) (hi2.const_mul (ε / 2)) fun t ht ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const_mul, hint hxg.le]))
    have hnn := mul_nonneg (mul_nonneg zero_le_two (b_nonneg hf h0 (fun _ s ↦ (hp _ s).le) ht.1))
      (hp t ht.1).le
    have htd : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; exact ht.2.trans_lt hxl
    dsimp only [Pi.mul_apply, Pi.sub_apply]; rw [abs_mul, abs_of_nonneg hnn, mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.dist_eq (ψ t) (ψ 0) ▸ (hbd ht.1 htd).le) hnn
  rw [Real.dist_eq, show I / f x ^ 2 - ψ 0 = (I - ψ 0 * f x ^ 2) / f x ^ 2 by field_simp [hfx.ne'],
    abs_div, abs_of_pos (sq_pos_of_pos hfx), hdiff]
  exact ((div_le_div_of_nonneg_right habs (by positivity)).trans_eq
    (mul_div_cancel_right₀ (ε / 2) (sq_pos_of_pos hfx).ne')).trans_lt (half_lt_self hε)
private lemma ind_mul {Ω Γ : Set (ℝ × ℝ)} (hd : Disjoint Ω Γ) (c₁ c₂ : ℝ) (g₁ g₂ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : (ind(Ω,fun _ ↦ c₁,p) + ind(Γ,g₁,p)) * (ind(Ω,fun _ ↦ c₂,p) + ind(Γ,g₂,p)) =
      ind(Ω,fun _ ↦ c₁ * c₂,p) + ind(Γ,fun q ↦ g₁ q * g₂ q,p) := by
  by_cases hΩ : p ∈ Ω; · simp [hΩ, disjoint_left.mp hd hΩ]
  · by_cases hΓ : p ∈ Γ <;> simp [hΩ, hΓ]
private lemma ind_bdy_mul {Ω Γ : Set (ℝ × ℝ)} (hd : Disjoint Ω Γ) (c : ℝ) (g₁ g₂ : ℝ → ℝ)
    (p : ℝ × ℝ) : (ind(Ω,fun _ ↦ c,p) + ind(Γ,fun q ↦ g₁ q.1,p)) * ind(Γ,fun q ↦ g₂ q.1,p) =
      ind(Γ,fun q ↦ g₁ q.1 * g₂ q.1,p) := by
  simpa using ind_mul hd c 0 (fun q ↦ g₁ q.1) (fun q ↦ g₂ q.1) p
private lemma cone_radon_pkg {g wρ w_p kΓ uΓ vΓ wa0 wa1 wa2 wa3 wb0 wb1 wb2 wb3 : ℝ → ℝ}
    {n : ℝ → ℝ × ℝ} {r0 p0 kI uI e0 : ℝ} {u_cyl v_cyl E_cyl : ℝ × ℝ → ℝ} {P : ℝ → ℝ → ℝ → ℝ → ℝ}
    {ρm wp wp' : M2} [IFMC(wp)] [IFMC(wp')] {ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 : SF} (hg : CD1(g))
    (hg0 : g 0 = 0) (hgn : ∀ x ≥ 0, 0 ≤ g x) (hr0 : 0 < r0) (hp0 : 0 ≤ p0) (hρc : C0(wρ))
    (hρ0 : ∀ x ≥ 0, 0 ≤ wρ x) (hwp : C0(w_p)) (hn1 : C0(fun x ↦ (n x).1))
    (hn2 : C0(fun x ↦ (n x).2)) (hn : ∀ x ≥ 0, n x = epigraphNormal g x) (hwa0 : C0(wa0))
    (hwa1 : C0(wa1)) (hwa2 : C0(wa2)) (hwa3 : C0(wa3)) (hwb0 : C0(wb0)) (hwb1 : C0(wb1))
    (hwb2 : C0(wb2)) (hwb3 : C0(wb3)) (hwb0_eq : ∀ x ≥ 0, wb0 x = bS g x * wa0 x)
    (hwb1_eq : ∀ x ≥ 0, wb1 x = bS g x * wa1 x) (hwb2_eq : ∀ x ≥ 0, wb2 x = bS g x * wa2 x)
    (hwb3_eq : ∀ x ≥ 0, wb3 x = bS g x * wa3 x)
    (ho0 : ∀ x > 0, HD0(fun t ↦ hW(g,wa0,t),(r0 * kI) * g x * bS g x,x))
    (ho1 : ∀ x > 0, HD0(fun t ↦ hW(g,wa1,t),g x * bS g x * (r0 * (uI * kI) + p0 - w_p x),x))
    (ho2 : ∀ x > 0, HD0(fun t ↦ hW(g,wa2,t),g x * (w_p x - p0),x)) (hkΓc : C0(kΓ))
    (huΓc : C0(uΓ)) (hvΓc : C0(vΓ)) (hw0 : ∀ x ≥ 0, wa0 x = wρ x * kΓ x)
    (hw1 : ∀ x ≥ 0, wa1 x = wρ x * (uΓ x * kΓ x)) (hw2 : ∀ x ≥ 0, wa2 x = wρ x * (kΓ x * vΓ x))
    (hw3 : ∀ x ≥ 0, wa3 x = wρ x * (e0 * kΓ x)) (hvΓ : ∀ x ≥ 0, vΓ x = bS g x * kΓ x)
    (hu_eq : ∀ p, u_cyl p = ind(eDom g,fun _ ↦ uI,p) + ind(eBdy g,fun q ↦ uΓ q.1,p))
    (hv_eq : ∀ p, v_cyl p = ind(eBdy g,fun q ↦ vΓ q.1,p))
    (hE_eq : ∀ p, E_cyl p = ind(eDom g,fun _ ↦ e0,p) + ind(eBdy g,fun _ ↦ e0,p))
    (hP : P r0 uI 0 e0 = p0) (hρm : ρm = ofR(r0) • cRes (eDom g) + nCGD g wρ)
    (hwp_eq : wp = ofR(p0) • cRes (eDom g)) (hwp'_eq : wp' = ofR(p0) • vR(eDom g))
    (hma0 : ma0 = (r0 * kI) • oC(eDom g) + cGD(hg,wa0,hwa0)) (hmb0 : mb0 = cGD(hg,wb0,hwb0))
    (hma1 : ma1 = (r0 * (uI * kI)) • oC(eDom g) + cGD(hg,wa1,hwa1))
    (hmb1 : mb1 = cGD(hg,wb1,hwb1)) (hma2 : ma2 = cGD(hg,wa2,hwa2)) (hmb2 : mb2 = cGD(hg,wb2,hwb2))
    (hma3 : ma3 = (r0 * (e0 * kI)) • oC(eDom g) + cGD(hg,wa3,hwa3))
      (hmb3 : mb3 = cGD(hg,wb3,hwb3)) :
    let Ω := eDom g; let κ (p : ℝ × ℝ) := ind(Ω,fun _ ↦ kI,p) + ind(eBdy g,fun q ↦ kΓ q.1,p)
    IFMC(ρm) ∧ ρm (closure Ω)ᶜ = 0 ∧ wp (closure Ω)ᶜ = 0 ∧ wp' (closure Ω)ᶜ = 0 ∧
    FluxMeasuresOn (closure Ω) ρm ma0 ma1 ma2 ma3 mb0 mb1 mb2 mb3 ∧
    (∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ → ma0.integral (partialX φ) +
        mb0.integral (partialR φ) + ∫ r in I0, r * (r0 * kI) * φ (0, r) = 0 ∧
      (ma1 + ofMeasure wp).integral (partialX φ) + mb1.integral (partialR φ) +
        (weightedCircularGraphDirac g (fun x ↦ w_p x * (n x).1) hg (liM(cLi hwp, hn1))).integral φ +
        ∫ r in I0, r * (r0 * (uI * kI) + p0) * φ (0, r) = 0 ∧
      ma2.integral (partialX φ) + (mb2 + ofMeasure wp).integral (partialR φ) +
        (ofMeasure wp').integral φ +
        (weightedCircularGraphDirac g (fun x ↦ w_p x * (n x).2) hg (liM(cLi hwp,
          hn2))).integral φ = 0 ∧
      ma3.integral (partialX φ) + mb3.integral (partialR φ) + ∫ r in I0,
        r * (r0 * (e0 * kI)) * φ (0, r) = 0) ∧
    wp ≪ ρm ∧ wp' ≪ ρm ∧ (κ =ᵐ[ρm] ma0.rnDeriv ρm ∧ v_cyl =ᵐ[ρm] mb0.rnDeriv ρm ∧
      (fun p ↦ u_cyl p * κ p) =ᵐ[ρm] ma1.rnDeriv ρm ∧
      (fun p ↦ u_cyl p * v_cyl p) =ᵐ[ρm] mb1.rnDeriv ρm ∧
      (fun p ↦ v_cyl p * κ p) =ᵐ[ρm] ma2.rnDeriv ρm ∧
      (fun p ↦ v_cyl p * v_cyl p) =ᵐ[ρm] mb2.rnDeriv ρm ∧
      (fun p ↦ E_cyl p * κ p) =ᵐ[ρm] ma3.rnDeriv ρm ∧
      (fun p ↦ E_cyl p * v_cyl p) =ᵐ[ρm] mb3.rnDeriv ρm) ∧
    (∀ (A : Set (ℝ × ℝ)),
      MeasurableSet A → A ⊆ Ω → ρm.restrict A ≪ cRes A → wp.restrict A ≪ cRes A →
      wp'.restrict A ≪ vR(A) → ∀ᵐ p ∂cRes A, (wp.rnDeriv circularLebesgue p).toReal =
        P (ρm.rnDeriv circularLebesgue p).toReal (u_cyl p) (v_cyl p) (E_cyl p) ∧
      (wp'.rnDeriv volume p).toReal = (wp.rnDeriv circularLebesgue p).toReal) := by
  subst hρm hwp_eq hwp'_eq hma0 hmb0 hma1 hmb1 hma2 hmb2 hma3 hmb3; intro Ω κ
  have _ : IFMC(ofR(r0) • cRes Ω) := IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  have _ := isFiniteMeasureOnCompacts_nonnegCircularGraphDirac hg (cLi hρc)
  have hIFMC : IFMC(ofR(r0) • cRes Ω + nCGD g wρ) := ⟨fun _ hK ↦ by
    rw [add_apply]; exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩⟩
  have hΩ_m := measurableSet_epigraphDomain hg.continuousOn; have hd :=
      disjoint_epigraphDomain_epigraphBoundary g
  have h_res (μ : M2) : (μ.restrict Ω) (closure Ω)ᶜ = 0 := measure_mono_null
    (compl_subset_compl.mpr subset_closure) <| by rw [Measure.restrict_apply hΩ_m.compl,
      compl_inter_self, measure_empty]
  have hΓ_c : nCGD g wρ (closure Ω)ᶜ = 0 := by
    rw [show Ω = eDom g from rfl, closure_epigraphDomain hg.continuousOn,
      ← epigraphDomain_union_epigraphBoundary]
    exact measure_mono_null (compl_union _ _ ▸ inter_subset_right) <|
      withDensity_absolutelyContinuous _ _ (circularGraphArcMeasure_compl_epigraphBoundary
        hg.continuousOn)
  have hWc {w : ℝ → ℝ} (hw : C0(w)) : C0(fun t ↦ hW(g,w,t)) :=
    (hg.continuousOn.mul (cC((1 : ℝ)).add ((cSl hg).fun_pow 2)).sqrt).mul hw
  have dc {cf : ℝ} {f w : ℝ → ℝ} (hf : C0(f)) (hw : C0(w)) (heq : ∀ x ≥ 0, w x = wρ x * f x)
      (F : ℝ × ℝ → ℝ) (hF : ∀ p, F p = ind(Ω,fun _ ↦ cf,p) + ind(eBdy g,fun q ↦ f q.1,p)) :=
    let ⟨a, b, c⟩ := circular_flux_decomp (g := g) (c_ρ := r0)
      (c_f := cf) hg hr0 (cLi hρc) hρ0 hf (cLi hw) heq
    (⟨a, b, funext hF ▸ c⟩ : ((r0 * cf) • oC(Ω) + cGD(hg,w,hw)).AbsolutelyContinuous _ ∧
      ((r0 * cf) • oC(Ω) + cGD(hg,w,hw)).totalVariation (closure Ω)ᶜ = 0 ∧
      F =ᵐ[ofR(r0) • cRes Ω + nCGD g wρ] ((r0 * cf) • oC(Ω) + cGD(hg,w,hw)).rnDeriv _)
  have dc0 {f w : ℝ → ℝ} (hf : C0(f)) (hw : C0(w)) (heq : ∀ x ≥ 0, w x = wρ x * f x) (F : ℝ × ℝ → ℝ)
      (hF : ∀ p, F p = ind(eBdy g,fun q ↦ f q.1,p)) := by
        simpa using dc (cf := 0) hf hw heq F fun p ↦ by simp [hF p]
  have dma0 := dc (cf := kI) hkΓc hwa0 hw0 κ fun _ ↦ rfl
  have dma1 := dc (cf := uI * kI) (huΓc.mul hkΓc) hwa1 hw1 (fun p ↦ u_cyl p * κ p) fun p ↦ by
    dsimp only [κ]; rw [hu_eq p]; exact ind_mul hd _ _ _ _ p
  have dma2 := dc0 (hkΓc.mul hvΓc) hwa2 hw2 (fun p ↦ v_cyl p * κ p) fun p ↦ by
    dsimp only [κ]; rw [hv_eq p, mul_comm]; exact ind_bdy_mul hd _ _ _ p
  have dma3 := dc (cf := e0 * kI) (cC(e0).mul hkΓc) hwa3 hw3 (fun p ↦ E_cyl p * κ p) fun p ↦ by
    dsimp only [κ]; rw [hE_eq p]; exact ind_mul hd _ _ _ _ p
  have dmb0 := dc0 hvΓc hwb0 (fun x hx ↦ by rw [hwb0_eq x hx, hw0 x hx, hvΓ x hx]; ring) v_cyl hv_eq
  have dmb1 := dc0 (huΓc.mul hvΓc) hwb1 (fun x hx ↦ by
    dsimp only [Pi.mul_apply]; rw [hwb1_eq x hx, hw1 x hx, hvΓ x hx]; ring)
    (fun p ↦ u_cyl p * v_cyl p) fun p ↦ by rw [hu_eq p, hv_eq p]; exact ind_bdy_mul hd _ _ _ p
  have dmb2 := dc0 (hvΓc.mul hvΓc) hwb2 (fun x hx ↦ by
    dsimp only [Pi.mul_apply]; rw [hwb2_eq x hx, hw2 x hx, hvΓ x hx]; ring)
    (fun p ↦ v_cyl p * v_cyl p) fun p ↦ by simp only [hv_eq p]; by_cases h : p ∈ eBdy g <;> simp [h]
  have dmb3 := dc0 (cC(e0).mul hvΓc) hwb3 (fun x hx ↦ by
    dsimp only [Pi.mul_apply]; rw [hwb3_eq x hx, hw3 x hx, hvΓ x hx]; ring)
    (fun p ↦ E_cyl p * v_cyl p) fun p ↦ by
      rw [hE_eq p, hv_eq p]; exact ind_bdy_mul hd e0 (fun _ ↦ e0) vΓ p
  have ho3 : ∀ x > 0, HD0(fun t ↦ hW(g,wa3,t),(r0 * (e0 * kI)) * g x * bS g x,x) := fun x hx ↦
    (((ho0 x hx).const_mul e0).congr (fun t ht ↦ by rw [hw3 t ht, hw0 t ht]; ring)
      (by rw [hw3 x hx.le, hw0 x hx.le]; ring)).congr_deriv (by ring)
  have wk0 {cx : ℝ} {wa wb : ℝ → ℝ} (hwa : C0(wa)) (hwb : C0(wb)) (ht : ∀ x ≥ 0,
    wb x = bS g x * wa x)
      (ho : ∀ x > 0,
        HD0(fun t ↦ hW(g,wa,t),cx * g x * bS g x,x)) {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ 1 φ)
      (hφc : HasCompactSupport φ) : (cx • oC(Ω) + cGD(hg,wa,hwa)).integral (partialX φ) +
        cGD(hg,wb,hwb).integral (partialR φ) + ∫ r in I0, r * cx * φ (0, r) = 0 := by
    have h := circular_weak_relaxation_axial (c_x := cx) (w_src := fun _ ↦ 0) hg hg0 hgn (cLi hwa)
      (cLi hwb)
      cC((0 : ℝ)) (cLi cC((0 : ℝ))) ht (fun _ _ ↦ rfl) (by simp [hg0]) (hWc hwa)
      (fun x hx ↦ (ho x hx).congr_deriv (by simp [bSlope_def])) hφ hφc
    rw [weightedCircularGraphDirac_def g (fun _ ↦ 0) hg (cLi cC((0 : ℝ))),
      show (withDensity (circularGraphArcMeasure g) (fun _ ↦ (0 : ℝ)) _ : SF) = 0 from
        LocallyFiniteSignedMeasure.withDensity_zero _, LocallyFiniteSignedMeasure.integral_zero,
          add_zero] at h; exact h
  have hρnull {s : Set (ℝ × ℝ)} (h0 : (ofR(r0) • cRes Ω + nCGD g wρ) s = 0) : cRes Ω s = 0 := by
    simp only [add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero] at h0
    exact h0.1.resolve_left (ENNReal.ofReal_pos.mpr hr0).ne'
  refine ⟨hIFMC, by rw [add_apply, smul_apply, h_res circularLebesgue, smul_zero, hΓ_c, zero_add],
    by rw [smul_apply, h_res circularLebesgue, smul_zero], by rw [smul_apply, h_res volume,
      smul_zero],
    ⟨dma0.2.1, dma1.2.1, dma2.2.1, dma3.2.1, dmb0.2.1, dmb1.2.1, dmb2.2.1, dmb3.2.1, dma0.1, dma1.1,
      dma2.1,
     dma3.1, dmb0.1, dmb1.1, dmb2.1, dmb3.1⟩,
    fun φ hφ hφc ↦ ⟨wk0 hwa0 hwb0 hwb0_eq ho0 hφ hφc, ?_, ?_, wk0 hwa3 hwb3 hwb3_eq ho3 hφ hφc⟩,
    Measure.AbsolutelyContinuous.mk fun s _ h0 ↦ by rw [smul_apply, hρnull h0, smul_zero],
    Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_,
    ⟨dma0.2.2, dmb0.2.2, dma1.2.2, dmb1.2.2, dma2.2.2, dmb2.2.2, dma3.2.2, dmb3.2.2⟩,
      fun A hAm hA _ _ _ ↦ ?_⟩
  · rw [show ((r0 * (uI * kI)) • oC(Ω) + cGD(hg,wa1,hwa1)) + ofMeasure (ofR(p0) • cRes Ω) =
        (r0 * (uI * kI) + p0) • oC(Ω) + cGD(hg,wa1,hwa1) by
      rw [ofMeasure_smul_eq hp0, add_smul]; abel]
    refine circular_weak_relaxation_axial (c_x := r0 * (uI * kI) + p0) hg hg0 hgn (cLi hwa1)
      (cLi hwb1) (hwp.mul hn1) (liM(cLi hwp, hn1)) hwb1_eq (fun _ _ ↦ rfl) (by simp [hg0])
      (hWc hwa1) (fun x hx ↦ (ho1 x hx).congr_deriv ?_) hφ hφc
    dsimp only [Pi.mul_apply]; rw [hn x hx.le, epigraphNormal_def, bSlope_def]
    field_simp [sNe((by positivity : 0 < 1 + derivWithin g I0 x ^ 2))]; ring
  · refine circular_weak_relaxation_radial hg hgn hp0 (cLi hwa2) (cLi hwb2) (hwp.mul hn2)
      (liM(cLi hwp, hn2)) hwb2_eq (fun _ _ ↦ rfl) (by simp [hg0]) (hWc hwa2)
      (fun x hx ↦ (ho2 x hx).congr_deriv ?_) hφ hφc
    dsimp only [Pi.mul_apply]; rw [hn x hx.le, epigraphNormal_def]; dsimp only
    field_simp [sNe((by positivity : 0 < 1 + derivWithin g I0 x ^ 2))]; ring
  · have hs_c := hρnull h0; have hsub : s ∩ Ω ⊆ halfPlane := fun p hp ↦
      mem_halfPlane.mpr ((hgn p.1 hp.2.1).trans hp.2.2.le)
    rw [Measure.restrict_apply hs, circularLebesgue_def, withDensity_apply _ (hs.inter hΩ_m),
      lintegral_eq_zero_iff continuous_snd.measurable.ennreal_ofReal,
      Measure.restrict_restrict (hs.inter hΩ_m), inter_eq_left.mpr hsub] at hs_c
    have hf : ∀ᵐ p ∂vR(s ∩ Ω), False := by
      filter_upwards [hs_c, ae_restrict_mem (hs.inter hΩ_m)] with p hp hm
      exact (ENNReal.ofReal_pos.mpr ((hgn p.1 hm.2.1).trans_lt hm.2.2)).ne' hp
    simp only [smul_apply, smul_eq_mul, mul_eq_zero, ENNReal.ofReal_eq_zero]
    right; simpa [Measure.restrict_apply hs, Measure.restrict_apply_univ] using ae_iff.mp hf
  · filter_upwards [(Measure.restrict_le_self.absolutelyContinuous).ae_le
      (circular_rnDeriv_ae hg (cLi hρc) hr0.le hp0), ae_restrict_mem hAm] with p hp hm
    have hΩ : p ∈ Ω := hA hm; have hΓ : p ∉ eBdy g := disjoint_left.mp hd hΩ
    have hρv : ((ofR(r0) • cRes Ω + nCGD g wρ).rnDeriv circularLebesgue p).toReal = r0 := by
      simpa [Ω, hΩ] using hp.2.1
    have hwpv : ((ofR(p0) • cRes Ω).rnDeriv circularLebesgue p).toReal = p0 := by
      simpa [Ω, hΩ] using hp.2.2.1
    have hwp'v : ((ofR(p0) • vR(Ω)).rnDeriv volume p).toReal = p0 := by simpa [Ω, hΩ] using hp.2.2.2
    have hu : u_cyl p = uI := by rw [hu_eq p, indicator_of_mem hΩ, indicator_of_notMem hΓ, add_zero]
    have hv : v_cyl p = 0 := by rw [hv_eq p, indicator_of_notMem hΓ]
    have hE : E_cyl p = e0 := by rw [hE_eq p, indicator_of_mem hΩ, indicator_of_notMem hΓ, add_zero]
    exact ⟨by rw [hwpv, hρv, hu, hv, hE, hP], hwp'v.trans hwpv.symm⟩
/-! ### 3. Axisymmetric Euler Radon measure solution past a slender cone -/
/-- Cone arc-momentum $M(x)$. -/
def coneM (τ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f t * bS f t / sW(τ,f,t)
local notation "cM" => coneM
@[simp, grind =] theorem coneM_zero (τ : ℝ) (f : ℝ → ℝ) : cM τ f 0 = 0 := by simp [coneM]
theorem hasDerivWithinAt_coneM {f : ℝ → ℝ} (hf : CD1(f)) (τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HD0(cM τ f,f x * bS f x / sW(τ,f,x),x) := hasDerivWithinAt_intervalIntegral_Ici
  ((hf.continuousOn.mul (cSl hf)).div (cSq hf τ).sqrt fun _ _ ↦ sNe(by positivity)) hx
theorem continuousOn_coneM {f : ℝ → ℝ} (hf : CD1(f)) (τ : ℝ) : C0(cM τ f) :=
  fun _ hx ↦ (hasDerivWithinAt_coneM hf τ hx).continuousWithinAt
theorem coneM_nonneg {f : ℝ → ℝ} (hf : CD1(f)) (h0 : f 0 = 0) (hnn : ∀ t ≥ 0, 0 ≤ bS f t) (τ : ℝ)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cM τ f x := intervalIntegral.integral_nonneg hx fun t ht ↦
  div_nonneg (mul_nonneg (b_nonneg hf h0 hnn ht.1) (hnn t ht.1)) (Real.sqrt_nonneg _)
theorem coneM_pos {f : ℝ → ℝ} (hf : CD1(f)) (h0 : f 0 = 0) (hp : ∀ t ≥ 0, 0 < bS f t)
  (τ : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < cM τ f x := by
  have hm := strictMonoOn_of_deriv_pos (convex_Ici 0) (continuousOn_coneM hf τ) fun t ht ↦ by
    rw [interior_Ici] at ht; rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht),
      (hasDerivWithinAt_coneM hf τ ht.le).derivWithin (uniqueDiffOn_Ici 0 t ht.le)]
    exact div_pos (mul_pos (b_pos hf h0 hp ht) (hp t ht.le)) (Real.sqrt_pos.mpr (by positivity))
  simpa [coneM_zero] using hm (le_rfl : (0 : ℝ) ∈ I0) hx.le hx
theorem tendsto_two_mul_coneM_div_sq {f : ℝ → ℝ} (hf : CD1(f)) (h0 : f 0 = 0) (hp : ∀ t ≥ 0,
  0 < bS f t) (τ : ℝ) :
    Tendsto (fun x ↦ 2 * cM τ f x / f x ^ 2) (𝓝[>] 0) (𝓝 (1 / sW(τ,f,0))) := by
  have h := tendsto_int_div_sq hf h0 hp (cC((1 : ℝ)).div (cSq hf τ).sqrt fun _ _ ↦
      sNe(by positivity))
  dsimp only [Pi.div_apply, one_div] at h; refine h.congr fun x ↦ ?_
  rw [coneM, ← intervalIntegral.integral_const_mul]; exact congrArg (· / f x ^ 2)
    (intervalIntegral.integral_congr fun _ _ ↦ by ring)
private def coneRatioM (τ : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := iIf(x ≤ 0, 1 / sW(τ,f,0),
  2 * cM τ f x / f x ^ 2)
section ConeEulerDefs
variable (γ K τ ρ u : ℝ) (f : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ)
/-- Euler weight $w_a^0$. -/ def coneWa0 : ℝ := τ * ρ * u * f x / (2 * sW(τ,f,x))
/-- Euler weight $w_b^0$. -/ def coneWb0 : ℝ := τ ^ 2 * ρ * u * f x * bS f x / (2 * sW(τ,f,x))
/-- Euler weight $w_a^1$. -/
def coneWa1 : ℝ := iIf(x ≤ 0, 0, τ * ρ * u ^ 2 * cM τ f x / (f x * qW(τ,f,x)))
/-- Euler weight $w_b^1$. -/ def coneWb1 : ℝ := τ * bS f x * coneWa1 τ ρ u f x
/-- Euler weight $w_a^2$. -/ def coneWa2 : ℝ := coneWb1 τ ρ u f x
/-- Euler weight $w_b^2$. -/ def coneWb2 : ℝ := τ * bS f x * coneWa2 τ ρ u f x
/-- Euler weight $w_a^3$. -/ def coneWa3 : ℝ := eInf γ K τ u * coneWa0 τ ρ u f x
/-- Euler weight $w_b^3$. -/ def coneWb3 : ℝ := τ * bS f x * coneWa3 γ K τ ρ u f x
/-- Boundary density $w_\rho$. -/
def coneWrho : ℝ := iIf(x ≤ 0, 0, τ * ρ * f x ^ 3 / (4 * cM τ f x))
/-- Wall-pressure weight $w_p$. -/
def coneWallPressure : ℝ := iIf(x ≤ 0, pInf γ K τ ρ u + ρ * u ^ 2 * τ ^ 2 * bS f 0 ^ 2 / qW(τ,f,0),
  pInf γ K τ ρ u + ρ * u ^ 2 * τ ^ 2 * (bC f x * cM τ f x + sW(τ,f,x) * f x * bS f x ^ 2) /
    (f x * qW(τ,f,x) ^ ((3 : ℝ) / 2)))
/-- Boundary velocity $u|_{\Gamma_{as}}$. -/
def coneBoundaryU : ℝ := iIf(x ≤ 0, u / qW(τ,f,0), 2 * u * cM τ f x / (f x ^ 2 * sW(τ,f,x)))
/-- Boundary velocity $v|_{\Gamma_{as}}$. -/
def coneBoundaryV : ℝ := τ * bS f x * coneBoundaryU τ u f x
local notation "cWp" => coneWallPressure
local notation "cU" => coneBoundaryU
local notation "cV" => coneBoundaryV
/-- Euler axial velocity $u$. -/
def coneEulerU : ℝ := ind(cDom τ f,fun _ ↦ u,p) + ind(cBdy τ f,fun q ↦ cU τ u f q.1,p)
/-- Euler radial velocity $v$. -/ def coneEulerV : ℝ := ind(cBdy τ f,fun q ↦ cV τ u f q.1,p)
/-- Euler total enthalpy $E$. -/
def coneEulerE : ℝ := ind(cDom τ f ∪ cBdy τ f,fun _ ↦ eInf γ K τ u,p)
/-- Euler mass Radon measure $\varrho$. -/
def coneEulerVarrho : M2 := ofR(ρ) • cRes (cDom τ f) + nCGD (fun x ↦ τ * f x) (coneWrho τ ρ f)
/-- Euler pressure measure $\wp$. -/ def coneEulerWp : M2 := ofR(pInf γ K τ ρ u) • cRes (cDom τ f)
/-- Euler hoop-stress measure $\wp'$. -/
def coneEulerWpPrime : M2 := ofR(pInf γ K τ ρ u) • vR(cDom τ f)
instance instIsFiniteMeasureOnCompactsConeEulerWp : IFMC(coneEulerWp γ K τ ρ u f) :=
  IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
instance instIsFiniteMeasureOnCompactsConeEulerWpPrime : IFMC(coneEulerWpPrime γ K τ ρ u f) :=
  IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
end ConeEulerDefs
local notation "cWp" => coneWallPressure
local notation "cU" => coneBoundaryU
local notation "cV" => coneBoundaryV
theorem isConeSlipCyl_coneEuler (τ u : ℝ) (f : ℝ → ℝ) :
    IsConeSlipCyl τ f (coneEulerU τ u f) (coneEulerV τ u f) := fun p hp ↦ by
  simp only [coneEulerU, coneEulerV, indicator_of_mem hp,
    indicator_of_notMem (fun h : p ∈ cDom τ f ↦ h.2.ne' hp.2), zero_add, coneBoundaryV]; ring
theorem continuousOn_coneWa0 {f : ℝ → ℝ} (hf : CD1(f)) (τ ρ u : ℝ) : C0(coneWa0 τ ρ u f) :=
  (cC(τ * ρ * u).mul hf.continuousOn).div (cC((2 : ℝ)).mul (cSq hf τ).sqrt)
    fun _ _ ↦ (mul_pos two_pos (Real.sqrt_pos.mpr (by positivity))).ne'
local notation "cWa0C" => continuousOn_coneWa0
private lemma coneBoundaryU_eq_ratio {τ u x : ℝ} {f : ℝ → ℝ} (hx : 0 ≤ x) :
    cU τ u f x = u * coneRatioM τ f x / sW(τ,f,x) := by
  have hz : 0 < qW(τ,f,x) := by positivity
  dsimp only [coneBoundaryU, coneRatioM]; split_ifs with h
  · obtain rfl : x = 0 := le_antisymm h hx; field_simp [sNe(hz), hz.ne']; rw [Real.sq_sqrt hz.le]
  · field_simp [sNe(hz)]
section ConeEulerReg
variable {f : ℝ → ℝ} (hf : CD1(f)) (h0 : f 0 = 0) (hp : ∀ t ≥ 0, 0 < bS f t)
include hf h0 hp
private lemma coneRatioM_pos (τ : ℝ) : ∀ x ≥ 0, 0 < coneRatioM τ f x := fun x _ ↦ by
  dsimp only [coneRatioM]; split_ifs with h
  · exact div_pos one_pos (Real.sqrt_pos.mpr (by positivity))
  · exact div_pos (mul_pos two_pos (coneM_pos hf h0 hp τ (not_le.mp h)))
      (sq_pos_of_pos (b_pos hf h0 hp (not_le.mp h)))
private lemma continuousOn_coneRatioM (τ : ℝ) : C0(coneRatioM τ f) :=
  contOn_Ici_of_tendsto (((cC((2 : ℝ)).mul (continuousOn_coneM hf τ)).mono Ioi_subset_Ici_self).div
      ((hf.continuousOn.fun_pow 2).mono Ioi_subset_Ici_self) fun _ hx ↦
          (sq_pos_of_pos (b_pos hf h0 hp hx)).ne')
    (by have h := (tendsto_two_mul_coneM_div_sq hf h0 hp τ).congr' (f₂ := coneRatioM τ f)
          (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
            simp [coneRatioM, (mem_Ioi.mp ht).not_ge])
        simpa [coneRatioM] using h) fun t ht ↦ by simp [coneRatioM, ht.not_ge]
private lemma coneWrho_eq_ratio {τ ρ x : ℝ} (hx : 0 ≤ x) :
    coneWrho τ ρ f x = τ * ρ * f x / (2 * coneRatioM τ f x) := by
  dsimp only [coneWrho, coneRatioM]; split_ifs with h
  · obtain rfl : x = 0 := le_antisymm h hx; simp [h0]
  · field_simp [(b_pos hf h0 hp (not_le.mp h)).ne', (coneM_pos hf h0 hp τ (not_le.mp h)).ne']
    ring
private lemma coneWa0_eq_mul (τ ρ u : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    coneWa0 τ ρ u f x = coneWrho τ ρ f x * cU τ u f x := by
  rw [coneWa0, coneWrho_eq_ratio hf h0 hp hx, coneBoundaryU_eq_ratio hx]
  field_simp [(coneRatioM_pos hf h0 hp τ x hx).ne', sNe((by positivity : 0 < qW(τ,f,x)))]
private lemma coneWa1_eq_mul (τ ρ u x : ℝ) :
    coneWa1 τ ρ u f x = coneWrho τ ρ f x * (cU τ u f x * cU τ u f x) := by
  dsimp only [coneWa1, coneWrho, coneBoundaryU]; split_ifs with h; · ring
  have hxp := not_le.mp h; have hz : 0 < qW(τ,f,x) := by positivity
  field_simp [(b_pos hf h0 hp hxp).ne', (coneM_pos hf h0 hp τ hxp).ne', hz.ne',
    sNe(hz)]; rw [Real.sq_sqrt hz.le]; ring
theorem continuousOn_coneBoundaryU (τ u : ℝ) : C0(cU τ u f) :=
    ((cC(u).mul (continuousOn_coneRatioM hf h0 hp τ)).div
  (cSq hf τ).sqrt fun _ _ ↦ sNe(by positivity)).congr fun _ hx ↦ coneBoundaryU_eq_ratio hx
theorem tendsto_coneBoundaryU_zero (τ u : ℝ) : Tendsto (cU τ u f) (𝓝[>] 0) (𝓝 (u / qW(τ,f,0))) := by
  simpa [coneBoundaryU] using tendsto_Ioi0 (continuousOn_coneBoundaryU hf h0 hp τ u)
theorem continuousOn_coneBoundaryV (τ u : ℝ) : C0(cV τ u f) :=
    cSlMul hf (continuousOn_coneBoundaryU hf h0 hp τ u) τ
theorem tendsto_coneBoundaryV_zero (τ u : ℝ) :
    Tendsto (cV τ u f) (𝓝[>] 0) (𝓝 (τ * u * bS f 0 / qW(τ,f,0))) := by
  rw [show τ * u * bS f 0 / qW(τ,f,0) = cV τ u f 0 by simp [coneBoundaryV, coneBoundaryU]; ring]
  exact tendsto_Ioi0 (continuousOn_coneBoundaryV hf h0 hp τ u)
theorem continuousOn_coneWrho (τ ρ : ℝ) : C0(coneWrho τ ρ f) := ((cC(τ * ρ).mul hf.continuousOn).div
  (cC((2 : ℝ)).mul (continuousOn_coneRatioM hf h0 hp τ)) fun x hx ↦
    (mul_pos two_pos (coneRatioM_pos hf h0 hp τ x hx)).ne').congr fun _ hx ↦
        coneWrho_eq_ratio hf h0 hp hx
theorem tendsto_coneWrho_zero (τ ρ : ℝ) : Tendsto (coneWrho τ ρ f) (𝓝[>] 0) (𝓝 0) := by
  simpa [coneWrho] using tendsto_Ioi0 (continuousOn_coneWrho hf h0 hp τ ρ)
theorem continuousOn_coneWa1 (τ ρ u : ℝ) : C0(coneWa1 τ ρ u f) :=
    ((continuousOn_coneWrho hf h0 hp τ ρ).mul
  ((continuousOn_coneBoundaryU hf h0 hp τ u).mul (continuousOn_coneBoundaryU hf h0 hp τ u))).congr
  fun x _ ↦ coneWa1_eq_mul hf h0 hp τ ρ u x
theorem isFiniteMeasureOnCompacts_coneEulerVarrho (τ ρ : ℝ) : IFMC(coneEulerVarrho τ ρ f) := by
  have _ : IFMC(ofR(ρ) • cRes (cDom τ f)) := IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
  have _ := isFiniteMeasureOnCompacts_nonnegCircularGraphDirac mCD(hf, τ)
    (cLi (continuousOn_coneWrho hf h0 hp τ ρ))
  refine ⟨fun _ hK ↦ ?_⟩; rw [coneEulerVarrho, add_apply]
  exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩
end ConeEulerReg
theorem continuousOn_coneWallPressure {f : ℝ → ℝ} (hf : CD2(f)) (h0 : f 0 = 0) (hp : ∀ t ≥ 0,
  0 < bS f t)
    (γ K τ ρ u : ℝ) : C0(cWp γ K τ ρ u f) := by
  have hf1 := of21(hf); have hq := cSq hf1 τ
  have hrp : C0(fun x ↦ qW(τ,f,x) ^ ((3 : ℝ) / 2)) := hq.rpow_const fun _ _ ↦
      Or.inl (by positivity : 0 < qW(τ,f,_)).ne'
  have hc1 :=
      (((continuousOn_bCurv hf).mul (continuousOn_coneRatioM hf1 h0 hp τ)).mul hf1.continuousOn).div
    (cC((2 : ℝ)).mul hrp) fun _ _ ↦ (mul_pos two_pos (Real.rpow_pos_of_pos (by positivity) _)).ne'
  have hc2 := ((cSl hf1).fun_pow 2).div hq fun _ _ ↦ by positivity
  refine (cC(pInf γ K τ ρ u).add (cC(ρ * u ^ 2 * τ ^ 2).mul (hc1.add hc2))).congr fun x hx ↦ ?_
  dsimp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply, coneWallPressure, coneRatioM]
  split_ifs with h; · obtain rfl : x = 0 := le_antisymm h hx; simp [h0]; ring
  have hxp := not_le.mp h; have hz : 0 < qW(τ,f,x) := by positivity
  rw [rpow_three_halves hz]; field_simp [(b_pos hf1 h0 hp hxp).ne', hz.ne', sNe(hz)]
theorem coneWallPressure_nonneg {γ K τ ρ u : ℝ} (hγ : 0 < γ) (hK : 0 < K) (hρ : 0 ≤ ρ) {f : ℝ → ℝ}
    (hf : CD1(f)) (hf0 : f 0 = 0) (hf_pos : ∀ t ≥ 0, 0 < bS f t) (hexist : ∀ x ≥ 0,
      0 ≤ f x * qW(τ,f,x) ^ ((3 : ℝ) / 2) +
      γ * K ^ 2 * (bC f x * cM τ f x + sW(τ,f,x) * f x *
        bS f x ^ 2)) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ cWp γ K τ ρ u f x := by
  dsimp only [coneWallPressure]; split_ifs with h; · rw [oncomingPressure_def]; positivity
  rw [oncomingPressure_def]; have hfx := b_pos hf hf0 hf_pos (not_le.mp h);
  have hγK : 0 < γ * K ^ 2 := by positivity
  set S := qW(τ,f,x) ^ ((3 : ℝ) / 2); set N := bC f x * cM τ f x + sW(τ,f,x) * f x * bS f x ^ 2
  have hS : 0 < S := Real.rpow_pos_of_pos (by positivity) _
  rw [show ρ * u ^ 2 * τ ^ 2 / (γ * K ^ 2) + ρ * u ^ 2 * τ ^ 2 * N / (f x * S) =
      ρ * u ^ 2 * τ ^ 2 * (f x * S + γ * K ^ 2 * N) / (γ * K ^ 2 * (f x *
        S)) by field_simp [hγK.ne', hfx.ne', hS.ne']]
  exact div_nonneg (mul_nonneg (by positivity) (hexist x hx)) (by positivity)
section ConeEulerFluxDefs
variable (γ K τ ρ u : ℝ) {f : ℝ → ℝ} (hf : CD1(f)) (h0 : f 0 = 0) (hp : ∀ t ≥ 0, 0 < bS f t)
local notation:max "cGE(" hf "," τ "," w "," hw ")" => cGD(mCD(hf,τ),w,hw)
/-- Euler measure $m_a^0$. -/
def coneEulerMa0 : SF := (ρ * u) • oC(cDom τ f) + cGE(hf,τ,coneWa0 τ ρ u f,cWa0C hf τ ρ u)
/-- Euler measure $m_b^0$. -/
def coneEulerMb0 : SF := cGE(hf,τ,coneWb0 τ ρ u f,(cSlMul hf (cWa0C hf τ ρ u) τ).congr fun _ _ ↦ by
  dsimp [coneWb0, coneWa0]; ring)
/-- Euler measure $m_a^1$. -/
def coneEulerMa1 : SF :=
    (ρ * u ^ 2) • oC(cDom τ f) + cGE(hf,τ,coneWa1 τ ρ u f,continuousOn_coneWa1 hf h0 hp τ ρ u)
/-- Euler measure $m_b^1$. -/
def coneEulerMb1 : SF := cGE(hf,τ,coneWb1 τ ρ u f,cSlMul hf (continuousOn_coneWa1 hf h0 hp τ ρ u) τ)
/-- Euler measure $m_a^2$. -/ def coneEulerMa2 : SF := coneEulerMb1 τ ρ u hf h0 hp
/-- Euler measure $m_b^2$. -/
def coneEulerMb2 : SF :=
    cGE(hf,τ,coneWb2 τ ρ u f,cSlMul hf (cSlMul hf (continuousOn_coneWa1 hf h0 hp τ ρ u) τ) τ)
/-- Euler measure $m_a^3$. -/
def coneEulerMa3 : SF :=
    (ρ * u * eInf γ K τ u) • oC(cDom τ f) +
      cGE(hf,τ,coneWa3 γ K τ ρ u f,cC(eInf γ K τ u).mul (cWa0C hf τ ρ u))
/-- Euler measure $m_b^3$. -/
def coneEulerMb3 : SF :=
    cGE(hf,τ,coneWb3 γ K τ ρ u f,cSlMul hf (cC(eInf γ K τ u).mul (cWa0C hf τ ρ u)) τ)
end ConeEulerFluxDefs
theorem hasDerivWithinAt_coneWa0 {f : ℝ → ℝ} (hf : CD1(f)) (τ ρ u : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HD0(fun t ↦ cW(τ,f,coneWa0 τ ρ u f,t),(ρ * u) * (τ * f x) * (τ * bS f x),x) := by
  have hfn (t : ℝ) : cW(τ,f,coneWa0 τ ρ u f,t) = (τ ^ 2 * ρ * u / 2) * f t ^ 2 := by
    simp only [coneWa0, mul_pow]; field_simp [sNe((by positivity : 0 < qW(τ,f,t)))]
  exact ((((hf.differentiableOn one_ne_zero x hx).hasDerivWithinAt.fun_pow 2).const_mul
    (τ ^ 2 * ρ * u / 2)).congr (fun t _ ↦ hfn t) (hfn x)).congr_deriv (by rw [← bSlope_def]; ring)
theorem hasDerivWithinAt_coneWa1 {f : ℝ → ℝ} (hf : CD2(f)) (h0 : f 0 = 0) (hp : ∀ t ≥ 0, 0 < bS f t)
    (γ K τ ρ u : ℝ) {x : ℝ} (hx : 0 < x) : HD0(fun t ↦ cW(τ,f,coneWa1 τ ρ u f,t),
      (τ * f x) * (τ * bS f x) * (ρ * u ^ 2 + pInf γ K τ ρ u - cWp γ K τ ρ u f x),x) := by
  have hf1 := of21(hf); have hz : 0 < qW(τ,f,x) := by positivity
  have hd_s :=
      (((hasDerivWithinAt_const x I0 (1 : ℝ)).add (((hasDerivWithinAt_bSlope hf hx.le).fun_pow
        2).const_mul (τ ^ 2))).sqrt
    hz.ne').congr_deriv (show _ = τ ^ 2 * bS f x * bC f x /
      sW(τ,f,x) by simp only [Pi.add_apply]; ring)
  have hd_W := ((hasDerivWithinAt_coneM hf1 τ hx.le).const_mul (τ ^ 2 * ρ * u ^ 2)).div hd_s sNe(hz)
  have hfn : EqOn (fun t ↦ cW(τ,f,coneWa1 τ ρ u f,t))
    (fun t ↦ (τ ^ 2 * ρ * u ^ 2 * cM τ f t) / sW(τ,f,t)) I0 := fun t ht ↦ by
    dsimp only [coneWa1]; rw [mul_pow]; split_ifs with h
    · obtain rfl : t = 0 := le_antisymm h ht; simp [h0]
    · have hzt : 0 < qW(τ,f,t) := by positivity
      field_simp [(b_pos hf1 h0 hp (not_le.mp h)).ne', hzt.ne', sNe(hzt)]; rw [Real.sq_sqrt hzt.le]
  refine (hd_W.congr hfn (hfn hx.le)).congr_deriv ?_
  dsimp only [Pi.add_apply, coneWallPressure]; split_ifs with h; · linarith
  rw [rpow_three_halves hz, Real.sq_sqrt hz.le]; field_simp [(b_pos hf1 h0 hp hx).ne', hz.ne',
    sNe(hz)]; ring
theorem hasDerivWithinAt_coneWa2 {f : ℝ → ℝ} (hf : CD2(f)) (h0 : f 0 = 0) (hp : ∀ t ≥ 0, 0 < bS f t)
    (γ K τ ρ u : ℝ) {x : ℝ} (hx : 0 < x) :
    HD0(fun t ↦ cW(τ,f,coneWa2 τ ρ u f,t),(τ * f x) * (cWp γ K τ ρ u f x - pInf γ K τ ρ u),x) := by
  have hfn (t : ℝ) : cW(τ,f,coneWa2 τ ρ u f,t) = (τ * bS f t) * cW(τ,f,coneWa1 τ ρ u f,t) := by
    simp only [coneWa2, coneWb1]; ring
  refine ((((hasDerivWithinAt_bSlope hf hx.le).const_mul τ).mul (hasDerivWithinAt_coneWa1 hf h0 hp
    γ K τ ρ u hx)).congr
    (fun t _ ↦ hfn t) (hfn x)).congr_deriv ?_
  have hz : 0 < qW(τ,f,x) := by positivity
  dsimp only [coneWa1, coneWallPressure]; split_ifs with h; · linarith
  rw [rpow_three_halves hz, mul_pow]
  field_simp [(b_pos of21(hf) h0 hp hx).ne', hz.ne', sNe(hz)]
  rw [Real.sq_sqrt hz.le]; ring
theorem hasDerivWithinAt_coneWa3 {f : ℝ → ℝ} (hf : CD1(f)) (γ K τ ρ u : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HD0(fun t ↦
        cW(τ,f,coneWa3 γ K τ ρ u f,t),(ρ * u * eInf γ K τ u) * (τ * f x) * (τ * bS f x),x) :=
        by
  have hfn (t : ℝ) : cW(τ,f,coneWa3 γ K τ ρ u f,t) = eInf γ K τ u * cW(τ,f,coneWa0 τ ρ u f,t) := by
    simp only [coneWa3]; ring
  exact (((hasDerivWithinAt_coneWa0 hf τ ρ u hx).const_mul (eInf γ K τ u)).congr (fun t _ ↦ hfn t)
    (hfn x)).congr_deriv (by ring)
theorem thm_cone_euler_solutionWith {γ K τ ρ u : ℝ} (hγ : 1 < γ) (hK : 0 < K) (hτ : 0 < τ)
    (hρ : 0 < ρ) {f : ℝ → ℝ} (hf : CD2(f)) (hf0 : f 0 = 0) (hp : ∀ x ≥ 0, 0 < bS f x)
    (hexist : ∀ x ≥ 0, 0 ≤ f x * qW(τ,f,x) ^ ((3 : ℝ) / 2) + γ * K ^ 2 *
      (bC f x * cM τ f x + sW(τ,f,x) * f x * bS f x ^ 2)) :
    let hf1 := of21(hf); let hw_p := cLi (continuousOn_coneWallPressure hf hf0 hp γ K τ ρ u)
    IsConeEulerAxisymRadonSolutionWith γ K τ ρ u f hf1 (coneEulerVarrho τ ρ f)
      (coneEulerWp γ K τ ρ u f)
      (coneEulerWpPrime γ K τ ρ u f) (coneEulerMa0 τ ρ u hf1) (coneEulerMa1 τ ρ u hf1 hf0 hp)
      (coneEulerMa2 τ ρ u hf1 hf0 hp) (coneEulerMa3 γ K τ ρ u hf1) (coneEulerMb0 τ ρ u hf1)
      (coneEulerMb1 τ ρ u hf1 hf0 hp) (coneEulerMb2 τ ρ u hf1 hf0 hp) (coneEulerMb3 γ K τ ρ u hf1)
      (cWp γ K τ ρ u f) hw_p (coneEulerU τ u f) (coneEulerV τ u f) (coneEulerE γ K τ u f) := by
  intro hf1 hw_p; have hγ0 : 0 < γ := zero_lt_one.trans hγ; let g := fun x ↦ τ * f x; have hg :=
      mCD(hf1, τ)
  have hgd (x : ℝ) (hx : 0 ≤ x) : bS g x = τ * bS f x := derivWithin_const_mul_Ici hf1 τ hx
  have hsc (w : ℝ → ℝ) : EqOn (fun t ↦ hW(g,w,t)) (fun t ↦ cW(τ,f,w,t)) I0 := fun t ht ↦ by
    dsimp only [g]; rw [hgd t ht]
  have hf_nn (x : ℝ) (hx : 0 ≤ x) := b_nonneg hf1 hf0 (fun _ ht ↦ (hp _ ht).le) hx
  have hwa0 := cWa0C hf1 τ ρ u; have hwa1 := continuousOn_coneWa1 hf1 hf0 hp τ ρ u
  have hwb0 : C0(coneWb0 τ ρ u f) := (cSlMul hf1 hwa0 τ).congr fun _ _ ↦ by
    dsimp [coneWb0, coneWa0]; ring
  have hwa2 : C0(coneWa2 τ ρ u f) := cSlMul hf1 hwa1 τ; have hwa3 := cC(eInf γ K τ u).mul hwa0
  have hd := disjoint_epigraphDomain_epigraphBoundary g
  have h1 := fun p ↦ congrFun (indicator_union_of_disjoint hd fun _ ↦ eInf γ K τ u) p
  have hwp0 : ∀ x ≥ 0, 0 ≤ cWp γ K τ ρ u f x := fun _ hx ↦
      coneWallPressure_nonneg hγ0 hK hρ.le hf1 hf0 hp hexist hx
  obtain ⟨pIF, pρc, pwc, pw'c, pFl, pWk, pAc, pAc', pRn, pEo⟩ := cone_radon_pkg (P :=
      eulerPressure2D γ) (kI := u) (uI := u)
    (e0 := eInf γ K τ u) (kΓ := cU τ u f) (uΓ := cU τ u f) (vΓ := cV τ u f) (wa0 := coneWa0 τ ρ u f)
    (wa1 := coneWa1 τ ρ u f) (wa2 := coneWa2 τ ρ u f) (wa3 := coneWa3 γ K τ ρ u f)
      (wb0 := coneWb0 τ ρ u f)
    (wb1 := coneWb1 τ ρ u f) (wb2 := coneWb2 τ ρ u f) (wb3 := coneWb3 γ K τ ρ u f)
      (u_cyl := coneEulerU τ u f)
    (v_cyl := coneEulerV τ u f) (E_cyl := coneEulerE γ K τ u f) (ρm := coneEulerVarrho τ ρ f)
    (wp := coneEulerWp γ K τ ρ u f) (wp' := coneEulerWpPrime γ K τ ρ u f)
      (ma0 := coneEulerMa0 τ ρ u hf1)
    (ma1 := coneEulerMa1 τ ρ u hf1 hf0 hp) (ma2 := coneEulerMa2 τ ρ u hf1 hf0 hp)
      (ma3 := coneEulerMa3 γ K τ ρ u hf1)
    (mb0 := coneEulerMb0 τ ρ u hf1) (mb1 := coneEulerMb1 τ ρ u hf1 hf0 hp)
      (mb2 := coneEulerMb2 τ ρ u hf1 hf0 hp)
    (mb3 := coneEulerMb3 γ K τ ρ u hf1) hg (by simp [hf0])
      (fun x hx ↦ mul_nonneg hτ.le (hf_nn x hx)) hρ
    (by rw [oncomingPressure_def]; positivity) (continuousOn_coneWrho hf1 hf0 hp τ ρ) (fun x hx ↦
      coneWrho_eq_ratio hf1 hf0 hp hx ▸ div_nonneg (mul_nonneg (by positivity) (hf_nn x hx))
        (mul_pos two_pos (coneRatioM_pos hf1 hf0 hp τ x hx)).le)
    (continuousOn_coneWallPressure hf hf0 hp γ K τ ρ u) (continuousOn_wedgeNormal_fst hf1 τ)
      (continuousOn_wedgeNormal_snd hf1 τ)
    (fun _ hx ↦ wedgeNormal_eq_epigraphNormal hf1 hx) hwa0 hwa1 hwa2 hwa3 hwb0 (cSlMul hf1 hwa1 τ)
      (cSlMul hf1 hwa2 τ)
    (cSlMul hf1 hwa3 τ) (fun x hx ↦ by dsimp [coneWb0, coneWa0]; rw [hgd x hx]; ring) (fun x hx ↦ by
      dsimp [coneWb1]; rw [hgd x hx])
    (fun x hx ↦ by dsimp [coneWb2]; rw [hgd x hx]) (fun x hx ↦ by dsimp [coneWb3]; rw [hgd x hx])
    (fun x hx ↦ ((hasDerivWithinAt_coneWa0 hf1 τ ρ u hx.le).congr (hsc _)
      (hsc _ hx.le)).congr_deriv (by rw [hgd x hx.le]))
    (fun x hx ↦ ((hasDerivWithinAt_coneWa1 hf hf0 hp γ K τ ρ u hx).congr (hsc _)
      (hsc _ hx.le)).congr_deriv (by rw [hgd x hx.le]; ring))
    (fun x hx ↦ (hasDerivWithinAt_coneWa2 hf hf0 hp γ K τ ρ u hx).congr (hsc _) (hsc _ hx.le))
    (continuousOn_coneBoundaryU hf1 hf0 hp τ u) (continuousOn_coneBoundaryU hf1 hf0 hp τ u)
      (continuousOn_coneBoundaryV hf1 hf0 hp τ u)
    (fun _ hx ↦ coneWa0_eq_mul hf1 hf0 hp τ ρ u hx) (fun _ _ ↦ coneWa1_eq_mul hf1 hf0 hp τ ρ u _)
    (fun _ _ ↦ by
      dsimp only [coneWa2, coneWb1, coneBoundaryV]; rw [coneWa1_eq_mul hf1 hf0 hp τ ρ u _]; ring)
    (fun _ hx ↦ by dsimp only [coneWa3]; rw [coneWa0_eq_mul hf1 hf0 hp τ ρ u hx]; ring)
    (fun x hx ↦ by dsimp only [coneBoundaryV]; rw [hgd x hx]) (fun p ↦ by
      simp [coneEulerU, coneDomainCyl_def, coneBoundaryCyl_def])
    (fun p ↦ by simp [coneEulerV, coneBoundaryCyl_def]) (fun p ↦ by
      simp only [coneEulerE, coneDomainCyl_def, coneBoundaryCyl_def]; exact h1 p)
    (eulerPressure2D_oncoming hγ0.ne' hγ.ne' hK.ne' τ ρ u) rfl rfl rfl rfl rfl
      (by dsimp [coneEulerMa1, coneDomainCyl_def]; rw [sq])
    rfl rfl rfl (by dsimp [coneEulerMa3, coneDomainCyl_def]; ring_nf) rfl
  have hκ : (fun p ↦ ind(eDom g,fun _ ↦ u,p) + ind(eBdy g,fun q ↦
      cU τ u f q.1,p)) = coneEulerU τ u f :=
    funext fun p ↦ by simp [coneEulerU, coneDomainCyl_def, coneBoundaryCyl_def, g]
  rw [hκ] at pRn
  have pRn2 := (Eq.eventuallyEq (funext fun p ↦ mul_comm _ _)).trans pRn.2.2.2.2.1
  refine ⟨⟨pIF, pρc, pwc, pw'c, pFl, hwp0, fun φ hφ hφc ↦ ?_, pAc, pAc', ⟨pRn.1, pRn.2.1, pRn.2.2.1,
    pRn.2.2.2.1, pRn2, pRn.2.2.2.2.2.1, pRn.2.2.2.2.2.2.1, pRn.2.2.2.2.2.2.2⟩⟩,
    fun A hAm hA hc1 hc2 hc3 ↦ ⟨pEo A hAm hA hc1 hc2 hc3,
      fun U hUo hUA _ φ hφ hφc _ hφU ↦ ?_⟩⟩
  · have hm := pWk φ hφ hφc; refine ⟨by simpa [mul_assoc] using hm.1, by simpa [mul_assoc,
      sq] using hm.2.1, hm.2.2.1, ?_⟩
    convert hm.2.2.2 using 2; congr 1 with r; ring
  · have heq := circular_entropy_integral_zero (w_ρ := coneWrho τ ρ f) (c_ρ := ρ)
      (c_p := pInf γ K τ ρ u) (γ := γ) (c_v := u) (u := coneEulerU τ u f)
      (v := coneEulerV τ u f) hg (by simp [hf0])
      (fun x hx ↦ mul_nonneg hτ.le (hf_nn x hx)) (cLi (continuousOn_coneWrho hf1 hf0 hp τ ρ))
      hρ.le (by rw [oncomingPressure_def]; positivity)
      (fun p hpΩ ↦ by
        have hpΩ' : p ∈ cDom τ f := by rw [coneDomainCyl_def]; exact hpΩ
        have hpΓ : p ∉ cBdy τ f := by
          rw [coneBoundaryCyl_def]; exact disjoint_left.mp hd hpΩ
        simp [coneEulerU, hpΩ', hpΓ])
      (fun p hpΩ ↦ by
        have hpΓ : p ∉ cBdy τ f := by
          rw [coneBoundaryCyl_def]; exact disjoint_left.mp hd hpΩ
        simp [coneEulerV, hpΓ])
      hUo (by rw [← coneDomainCyl_def]; exact hUA.trans hA) hφ hφc hφU
    simpa only [coneEulerVarrho, coneEulerWp, coneDomainCyl_def, g] using heq.le
theorem thm_cone_euler_solution {γ K τ ρ u : ℝ} (hγ : 1 < γ) (hK : 0 < K) (hτ : 0 < τ) (hρ : 0 < ρ)
    {f : ℝ → ℝ} (hf : CD2(f)) (hf0 : f 0 = 0) (hf_pos : ∀ x ≥ 0, 0 < bS f x)
    (hexist : ∀ x ≥ 0, 0 ≤ f x * qW(τ,f,x) ^ ((3 : ℝ) / 2) + γ * K ^ 2 *
      (bC f x * cM τ f x + sW(τ,f,x) * f x *
        bS f x ^ 2)) : IsConeEulerAxisymRadonSolution γ K τ ρ u f of21(hf)
      (coneEulerVarrho τ ρ f) (coneEulerU τ u f) (coneEulerV τ u f) (coneEulerE γ K τ u f) := ⟨_, _,
        inferInstance,
  inferInstance, _, _, _, _, _, _, _, _, _, _,
    thm_cone_euler_solutionWith hγ hK hτ hρ hf hf0 hf_pos hexist⟩
/-! ### 4. Axisymmetric HSD Radon measure solution past a slender cone -/
/-- HSD cone integral $\int_0^x f^2 f' f''$. -/
def coneHSDIntegral (f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, f t ^ 2 * bS f t * bC f t
local notation "cI" => coneHSDIntegral
@[simp, grind =] theorem coneHSDIntegral_zero (f : ℝ → ℝ) : cI f 0 = 0 := by simp [coneHSDIntegral]
theorem hasDerivWithinAt_coneHSDIntegral {f : ℝ → ℝ} (hf : CD2(f)) {x : ℝ} (hx : 0 ≤ x) :
    HD0(cI f,f x ^ 2 * bS f x * bC f x,x) := hasDerivWithinAt_intervalIntegral_Ici
  (((of21(hf).continuousOn.fun_pow 2).mul (cSl of21(hf))).mul (continuousOn_bCurv hf)) hx
theorem continuousOn_coneHSDIntegral {f : ℝ → ℝ} (hf : CD2(f)) : C0(cI f) :=
  fun _ hx ↦ (hasDerivWithinAt_coneHSDIntegral hf hx).continuousWithinAt
section ConeHSDDefs
variable (γ K : ℝ) (f : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ)
/-- HSD weight $\bar{w}_a^0$. -/ def coneHSDWa0 : ℝ := f x / (2 * √(1 + bS f x ^ 2))
/-- HSD weight $\bar{w}_b^0$. -/ def coneHSDWb0 : ℝ := bS f x * coneHSDWa0 f x
/-- HSD weight $\bar{w}_a^1$. -/
def coneHSDWa1 : ℝ := iIf(x ≤ 0, 0,
  (-f x ^ 2 * bS f x ^ 2 + cI f x) / (2 * f x * √(1 + bS f x ^ 2)))
/-- HSD weight $\bar{w}_b^1$. -/ def coneHSDWb1 : ℝ := bS f x * coneHSDWa1 f x
/-- HSD weight $\bar{w}_a^2$. -/ def coneHSDWa2 : ℝ := coneHSDWb0 f x
/-- HSD weight $\bar{w}_b^2$. -/ def coneHSDWb2 : ℝ := bS f x * coneHSDWa2 f x
/-- HSD weight $\bar{w}_a^3$. -/ def coneHSDWa3 : ℝ := eBar γ K * coneHSDWa0 f x
/-- HSD weight $\bar{w}_b^3$. -/ def coneHSDWb3 : ℝ := bS f x * coneHSDWa3 γ K f x
/-- HSD wall pressure $\bar{w}_p$. -/
def coneHSDWallPressure : ℝ := sOp γ K + bS f x ^ 2 + f x * bC f x / 2
/-- HSD boundary velocity $\bar{u}$. -/
def coneHSDBoundaryU : ℝ := iIf(x ≤ 0, -(bS f 0 ^ 2), -(bS f x ^ 2) + cI f x / f x ^ 2)
local notation "hWp" => coneHSDWallPressure
local notation "hU" => coneHSDBoundaryU
/-- HSD axial velocity $\bar{u}$. -/ def coneHSDU : ℝ := ind(sBdy f,fun q ↦ hU f q.1,p)
/-- HSD radial velocity $\bar{v}$. -/ def coneHSDV : ℝ := ind(sBdy f,fun q ↦ bS f q.1,p)
/-- HSD enthalpy $\bar{E}$. -/ def coneHSDE : ℝ := ind(sDom f ∪ sBdy f,fun _ ↦ eBar γ K,p)
/-- HSD mass measure $\bar{\varrho}$. -/
def coneHSDVarrho : M2 := cRes (sDom f) + nCGD f (coneHSDWa0 f)
/-- HSD pressure measure $\bar{\wp}$. -/ def coneHSDWp : M2 := ofR(sOp γ K) • cRes (sDom f)
/-- HSD hoop measure $\bar{\wp}'$. -/ def coneHSDWpPrime : M2 := ofR(sOp γ K) • vR(sDom f)
instance instIsFiniteMeasureOnCompactsConeHSDWp : IFMC(coneHSDWp γ K f) :=
  IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
instance instIsFiniteMeasureOnCompactsConeHSDWpPrime : IFMC(coneHSDWpPrime γ K f) :=
  IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
end ConeHSDDefs
local notation "hWp" => coneHSDWallPressure
local notation "hU" => coneHSDBoundaryU
theorem isConeHSDSlipCyl_coneHSD (f : ℝ → ℝ) : IsConeHSDSlipCyl f (coneHSDV f) := fun p hp ↦ by
  simp [coneHSDV, hp]
private lemma coneHSDWa1_eq_mul {f : ℝ → ℝ} (hf : CD1(f)) (h0 : f 0 = 0) (hp : ∀ t ≥ 0, 0 < bS f t)
    {x : ℝ} (hx : 0 ≤ x) : coneHSDWa1 f x = coneHSDWa0 f x * hU f x := by
  dsimp only [coneHSDWa1, coneHSDWa0, coneHSDBoundaryU]; split_ifs with h
  · obtain rfl : x = 0 := le_antisymm h hx; simp [h0]
  · field_simp [(b_pos hf h0 hp (not_le.mp h)).ne', sNe((by positivity : 0 < 1 + bS f x ^ 2))]
theorem continuousOn_coneHSDWa0 {f : ℝ → ℝ} (hf : CD1(f)) : C0(coneHSDWa0 f) :=
  (cWa0C hf 1 1 1).congr fun _ _ ↦ by simp [coneHSDWa0, coneWa0]
local notation "hWa0C" => continuousOn_coneHSDWa0
theorem continuousOn_coneHSDWallPressure {f : ℝ → ℝ} (hf : CD2(f)) (γ K : ℝ) : C0(hWp γ K f) :=
  (cC(sOp γ K).add ((cSl of21(hf)).fun_pow 2)).add ((hf.continuousOn.mul (continuousOn_bCurv
    hf)).div_const 2)
theorem isFiniteMeasureOnCompacts_coneHSDVarrho {f : ℝ → ℝ} (hf : CD1(f)) : IFMC(coneHSDVarrho f) :=
    by
  have _ := isFiniteMeasureOnCompacts_nonnegCircularGraphDirac hf (cLi (hWa0C hf))
  refine ⟨fun _ hK ↦ ?_⟩; rw [coneHSDVarrho,
    add_apply]; exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩
section ConeHSDReg
variable {f : ℝ → ℝ} (hf : CD2(f)) (h0 : f 0 = 0) (hp : ∀ t ≥ 0, 0 < bS f t)
include hf h0 hp
theorem tendsto_coneHSDBoundaryU_zero : Tendsto (hU f) (𝓝[>] 0) (𝓝 (-(bS f 0 ^ 2))) := by
  have hf1 := of21(hf); have hq : Tendsto (fun x ↦ cI f x / f x ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have h :=
        tendsto_int_div_sq hf1 h0 hp ((hf1.continuousOn.mul (continuousOn_bCurv hf)).div_const 2)
    dsimp only [Pi.mul_apply] at h; rw [h0, zero_mul, zero_div] at h
    exact h.congr fun x ↦ congrArg (· / f x ^ 2) (intervalIntegral.integral_congr fun _ _ ↦ by ring)
  have hcomb := (tendsto_Ioi0 (((cSl hf1).fun_pow 2).neg)).add hq; rw [add_zero] at hcomb
  exact hcomb.congr' (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ by
    simp [coneHSDBoundaryU, (mem_Ioi.mp ht).not_ge])
theorem continuousOn_coneHSDBoundaryU : C0(hU f) := have hf1 := of21(hf)
  contOn_Ici_of_tendsto ((((cSl hf1).fun_pow 2).neg.mono Ioi_subset_Ici_self).add
      (((continuousOn_coneHSDIntegral hf).mono Ioi_subset_Ici_self).div ((hf1.continuousOn.fun_pow
        2).mono Ioi_subset_Ici_self)
        fun _ hx ↦ (sq_pos_of_pos (b_pos hf1 h0 hp hx)).ne'))
    (by simpa [coneHSDBoundaryU] using tendsto_coneHSDBoundaryU_zero hf h0 hp) fun _ hx ↦ by
      simp [coneHSDBoundaryU, hx.not_ge]
theorem continuousOn_coneHSDWa1 : C0(coneHSDWa1 f) :=
  ((hWa0C of21(hf)).mul (continuousOn_coneHSDBoundaryU hf h0 hp)).congr fun _ hx ↦
      coneHSDWa1_eq_mul of21(hf) h0 hp hx
theorem hasDerivWithinAt_coneHSDWa1 (γ K : ℝ) {x : ℝ} (hx : 0 < x) :
    HD0(fun t ↦ hW(f,coneHSDWa1 f,t),f x * bS f x * (0 + sOp γ K - hWp γ K f x),x) := by
  have hf1 := of21(hf)
  have hd := (((((hf1.differentiableOn one_ne_zero x hx.le).hasDerivWithinAt.fun_pow 2).neg).mul
    ((hasDerivWithinAt_bSlope hf hx.le).fun_pow 2)).add (hasDerivWithinAt_coneHSDIntegral hf
      hx.le)).div_const 2
  have hfn : EqOn (fun t ↦ hW(f,coneHSDWa1 f,t)) (fun t ↦ (((fun s ↦ -(f s ^ 2)) * fun s ↦
      bS f s ^ 2) + cI f) t / 2) I0 :=
    fun t ht ↦ by
      dsimp only [Pi.add_apply, Pi.mul_apply, coneHSDWa1]; split_ifs with h
      · obtain rfl : t = 0 := le_antisymm h ht; simp [h0]
      · field_simp [(b_pos hf1 h0 hp (not_le.mp h)).ne', sNe((by positivity : 0 < 1 + bS f t ^ 2))]
  exact (hd.congr hfn (hfn hx.le)).congr_deriv
    (by simp only [Pi.neg_apply, coneHSDWallPressure, ← bSlope_def]; ring)
end ConeHSDReg
section ConeHSDFluxDefs
variable (γ K : ℝ) {f : ℝ → ℝ}
/-- HSD measure $\bar{m}_a^0$. -/
def coneHSDMa0 (hf : CD1(f)) : SF := oC(sDom f) + cGD(hf,coneHSDWa0 f,hWa0C hf)
/-- HSD measure $\bar{m}_b^0$. -/
def coneHSDMb0 (hf : CD1(f)) : SF := cGD(hf,coneHSDWb0 f,(cSl hf).mul (hWa0C hf))
/-- HSD measure $\bar{m}_a^1$. -/
def coneHSDMa1 (hf : CD2(f)) (h0 : f 0 = 0) (hp : ∀ t ≥ 0, 0 < bS f t) : SF :=
  cGD(of21(hf),coneHSDWa1 f,continuousOn_coneHSDWa1 hf h0 hp)
/-- HSD measure $\bar{m}_b^1$. -/
def coneHSDMb1 (hf : CD2(f)) (h0 : f 0 = 0) (hp : ∀ t ≥ 0, 0 < bS f t) : SF :=
  cGD(of21(hf),coneHSDWb1 f,(cSl of21(hf)).mul (continuousOn_coneHSDWa1 hf h0 hp))
/-- HSD measure $\bar{m}_a^2$. -/ def coneHSDMa2 (hf : CD1(f)) : SF := coneHSDMb0 hf
/-- HSD measure $\bar{m}_b^2$. -/
def coneHSDMb2 (hf : CD1(f)) : SF := cGD(hf,coneHSDWb2 f,(cSl hf).mul ((cSl hf).mul (hWa0C hf)))
/-- HSD measure $\bar{m}_a^3$. -/
def coneHSDMa3 (hf : CD1(f)) : SF :=
    eBar γ K • oC(sDom f) + cGD(hf,coneHSDWa3 γ K f,cC(eBar γ K).mul (hWa0C hf))
/-- HSD measure $\bar{m}_b^3$. -/
def coneHSDMb3 (hf : CD1(f)) : SF :=
    cGD(hf,coneHSDWb3 γ K f,(cSl hf).mul (cC(eBar γ K).mul (hWa0C hf)))
end ConeHSDFluxDefs
theorem coneHSDMa0_eq_ofMeasure_varrho {f : ℝ → ℝ} (hf : CD1(f)) (h0 : f 0 = 0) (hnn : ∀ x ≥ 0,
  0 ≤ bS f x) :
    let _ := isFiniteMeasureOnCompacts_coneHSDVarrho hf;
    coneHSDMa0 hf = ofMeasure (coneHSDVarrho f) := by
  intro hfin; dsimp only [coneHSDMa0, coneHSDVarrho, coneGraphDirac] at hfin ⊢
  have hw := cLi (hWa0C hf); have _ := isFiniteMeasureOnCompacts_nonnegCircularGraphDirac hf hw
  rw [ofMeasure_add]; congr 1; refine LocallyFiniteSignedMeasure.ext rfl ?_
  rw [weightedCircularGraphDirac_def, negPart_withDensity, negPart_ofMeasure]
  exact (withDensity_eq_zero_iff (locallyIntegrable_fst_circularGraphArcMeasure hf hw
    |>.aestronglyMeasurable.aemeasurable.neg.ennreal_ofReal)).mpr <|
      (ae_mem_epigraphBoundary_circularGraphArcMeasure
    hf.continuousOn).mono fun p hp ↦
        ENNReal.ofReal_eq_zero.mpr <| neg_nonpos.mpr <| div_nonneg (b_nonneg hf h0 hnn hp.1)
          (by positivity)
theorem hasDerivWithinAt_coneHSDWa0 {f : ℝ → ℝ} (hf : CD1(f)) {x : ℝ} (hx : 0 ≤ x) :
    HD0(fun t ↦ hW(f,coneHSDWa0 f,t),1 * f x * bS f x,x) := by
      simpa [coneHSDWa0, coneWa0] using hasDerivWithinAt_coneWa0 hf 1 1 1 hx
theorem hasDerivWithinAt_coneHSDWa2 {f : ℝ → ℝ} (hf : CD2(f)) (γ K : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HD0(fun t ↦ hW(f,coneHSDWa2 f,t),f x * (hWp γ K f x - sOp γ K),x) := by
  have hfn (t : ℝ) : hW(f,coneHSDWa2 f,t) = (fun s ↦ f s ^ 2) t * bS f t / 2 := by
    simp only [coneHSDWa2, coneHSDWb0,
      coneHSDWa0]; field_simp [sNe((by positivity : 0 < 1 + bS f t ^ 2))]
  exact (((((of21(hf).differentiableOn one_ne_zero x hx).hasDerivWithinAt.fun_pow 2).mul
    (hasDerivWithinAt_bSlope hf hx)).div_const
    2).congr (fun t _ ↦ hfn t) (hfn x)).congr_deriv
      (by simp only [coneHSDWallPressure, ← bSlope_def]; ring)
theorem hasDerivWithinAt_coneHSDWa3 {f : ℝ → ℝ} (hf : CD1(f)) (γ K : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HD0(fun t ↦ hW(f,coneHSDWa3 γ K f,t),eBar γ K * f x * bS f x,x) := by
  have hfn (t : ℝ) : hW(f,coneHSDWa3 γ K f,t) = eBar γ K * hW(f,coneHSDWa0 f,t) := by
    simp only [coneHSDWa3]; ring
  exact (((hasDerivWithinAt_coneHSDWa0 hf hx).const_mul (eBar γ K)).congr (fun t _ ↦ hfn t)
    (hfn x)).congr_deriv (by ring)
theorem coneHSDWallPressure_pos {γ K : ℝ} (hγ : 0 < γ) (hK : 0 < K) {f : ℝ → ℝ} (hf : CD1(f))
  (hf0 : f 0 = 0)
    (hf_pos : ∀ x ≥ 0, 0 < bS f x) (hexist : ∀ x > 0,
      0 < 2 * f x + γ * K ^ 2 * (2 * f x * bS f x ^ 2 + f x ^ 2 * bC f x))
    {x : ℝ} (hx : 0 ≤ x) : 0 < hWp γ K f x := by
  rcases eq_or_lt_of_le hx with rfl | hxp
  · simp only [coneHSDWallPressure, hf0, zero_mul, zero_div, add_zero,
    scaledOncomingPressure_def]; positivity
  · have hfx := b_pos hf hf0 hf_pos hxp
    rw [show hWp γ K f x = (2 * f x + γ * K ^ 2 * (2 * f x * bS f x ^ 2 + f x ^ 2 * bC f x)) / (2 *
      γ * K ^ 2 * f x) by
      { simp only [coneHSDWallPressure, scaledOncomingPressure_def]; field_simp [hγ.ne', hK.ne',
        hfx.ne']; ring }]
    exact div_pos (hexist x hxp) (by positivity)
theorem thm_cone_hsd_solutionWith {γ K : ℝ} (hγ : 1 < γ) (hK : 0 < K) {f : ℝ → ℝ} (hf : CD2(f))
  (hf0 : f 0 = 0)
    (hf_pos : ∀ x ≥ 0, 0 < bS f x) (hexist : ∀ x > 0,
      0 < 2 * f x + γ * K ^ 2 * (2 * f x * bS f x ^ 2 + f x ^ 2 * bC f x)) :
    let hf1 := of21(hf); let _ := isFiniteMeasureOnCompacts_coneHSDVarrho hf1
    let hw_p := cLi (continuousOn_coneHSDWallPressure hf γ K)
    IsConeHSDAxisymRadonSolutionWith γ K f hf1 (coneHSDVarrho f) (coneHSDWp γ K f)
      (coneHSDWpPrime γ K f)
      (coneHSDMa0 hf1) (coneHSDMa1 hf hf0 hf_pos) (coneHSDMa2 hf1) (coneHSDMa3 γ K hf1)
        (coneHSDMb0 hf1)
      (coneHSDMb1 hf hf0 hf_pos) (coneHSDMb2 hf1) (coneHSDMb3 γ K hf1) (hWp γ K f) hw_p (coneHSDU f)
      (coneHSDV f) (coneHSDE γ K f) := by
  intro hf1 _ hw_p; have hγ0 : 0 < γ := zero_lt_one.trans hγ; have hnn (x : ℝ)
    (hx : 0 ≤ x) := (hf_pos x hx).le
  have hf_nn (x : ℝ) (hx : 0 ≤ x) := b_nonneg hf1 hf0 hnn hx; have hρc := hWa0C hf1
  have hd := disjoint_epigraphDomain_epigraphBoundary f; have huΓ :=
      continuousOn_coneHSDBoundaryU hf hf0 hf_pos
  have h1 := fun p ↦ congrFun (indicator_union_of_disjoint hd fun _ ↦ eBar γ K) p
  have hwa1 := continuousOn_coneHSDWa1 hf hf0 hf_pos; have hwa2 : C0(coneHSDWa2 f) :=
      (cSl hf1).mul hρc
  have hwa3 := cC(eBar γ K).mul hρc
  have hwp0 : ∀ x ≥ 0, 0 ≤ hWp γ K f x := fun _ hx ↦
      (coneHSDWallPressure_pos hγ0 hK hf1 hf0 hf_pos hexist hx).le
  obtain ⟨_, pρc, pwc, pw'c, pFl, pWk, pAc, pAc', pRn, pEo⟩ := cone_radon_pkg (P := hsdPressure2D γ)
    (r0 := 1) (kI := 1)
    (uI := 0) (e0 := eBar γ K) (kΓ := fun _ ↦ 1) (uΓ := hU f) (vΓ := bS f) (wa0 := coneHSDWa0 f)
      (wa1 := coneHSDWa1 f)
    (wa2 := coneHSDWa2 f) (wa3 := coneHSDWa3 γ K f) (wb0 := coneHSDWb0 f) (wb1 := coneHSDWb1 f)
      (wb2 := coneHSDWb2 f)
    (wb3 := coneHSDWb3 γ K f) (u_cyl := coneHSDU f) (v_cyl := coneHSDV f) (E_cyl := coneHSDE γ K f)
    (ρm := coneHSDVarrho f) (wp := coneHSDWp γ K f) (wp' := coneHSDWpPrime γ K f)
      (ma0 := coneHSDMa0 hf1)
    (ma1 := coneHSDMa1 hf hf0 hf_pos) (ma2 := coneHSDMa2 hf1) (ma3 := coneHSDMa3 γ K hf1)
      (mb0 := coneHSDMb0 hf1)
    (mb1 := coneHSDMb1 hf hf0 hf_pos) (mb2 := coneHSDMb2 hf1)
      (mb3 := coneHSDMb3 γ K hf1) hf1 hf0 hf_nn one_pos
    (by rw [scaledOncomingPressure_def]; positivity) hρc (fun x hx ↦ div_nonneg (hf_nn x hx)
      (by positivity))
    (continuousOn_coneHSDWallPressure hf γ K) (continuousOn_wedgeScaledNormal_fst hf1)
    (continuousOn_wedgeScaledNormal_snd hf1) (fun _ _ ↦ rfl) hρc hwa1 hwa2 hwa3 ((cSl hf1).mul hρc)
    ((cSl hf1).mul hwa1) ((cSl hf1).mul hwa2) ((cSl hf1).mul hwa3) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ hx ↦ by simpa using hasDerivWithinAt_coneHSDWa0 hf1 hx.le)
    (fun _ hx ↦ by simpa using hasDerivWithinAt_coneHSDWa1 hf hf0 hf_pos γ K hx)
    (fun _ hx ↦ hasDerivWithinAt_coneHSDWa2 hf γ K hx.le) cC(1) huΓ (cSl hf1)
      (fun _ _ ↦ (mul_one _).symm)
    (fun _ hx ↦ by rw [mul_one]; exact coneHSDWa1_eq_mul hf1 hf0 hf_pos hx)
    (fun _ _ ↦ by dsimp [coneHSDWa2, coneHSDWb0]; ring) (fun _ _ ↦ by dsimp [coneHSDWa3]; ring)
    (fun _ _ ↦ (mul_one _).symm) (fun p ↦ by simp [coneHSDU, coneScaledBoundaryCyl_def])
    (fun p ↦ by simp [coneHSDV, coneScaledBoundaryCyl_def])
    (fun p ↦ by
      simp only [coneHSDE, coneScaledDomainCyl_def, coneScaledBoundaryCyl_def]; exact h1 p)
    (hsdPressure2D_oncoming hγ0.ne' hγ.ne' hK.ne')
      (by dsimp [coneHSDVarrho, coneScaledDomainCyl_def]; simp) rfl rfl
    (by dsimp [coneHSDMa0, coneScaledDomainCyl_def]; simp) rfl
      (by dsimp [coneHSDMa1]; simp) rfl rfl rfl
    (by dsimp [coneHSDMa3, coneScaledDomainCyl_def]; simp) rfl
  have hκm {s : Set (ℝ × ℝ)} {φ : ℝ × ℝ → ℝ} (hs : s ⊆ eDom f ∪ eBdy f) (hφ : ∀ p ∉ s, φ p = 0) :
      (fun p ↦ φ p * (ind(eDom f,fun _ ↦ 1,p) + ind(eBdy f,fun _ ↦ 1,p))) = φ := funext fun p ↦ by
    by_cases hp : p ∈ s; · rcases hs hp with hΩ | hΓ <;> [simp [hΩ,
      disjoint_left.mp hd hΩ]; simp [hΓ, disjoint_right.mp hd hΓ]]
    · simp [hφ p hp]
  rw [hκm subset_union_right fun p hp ↦ by simp [coneHSDU, coneScaledBoundaryCyl_def, hp],
    hκm subset_union_right fun p hp ↦ by simp [coneHSDV, coneScaledBoundaryCyl_def, hp],
    hκm Subset.rfl fun p hp ↦ by
      simp [coneHSDE, coneScaledDomainCyl_def, coneScaledBoundaryCyl_def, hp]] at pRn
  refine ⟨⟨pρc, pwc, pw'c, pFl, coneHSDMa0_eq_ofMeasure_varrho hf1 hf0 hnn, hwp0, fun φ hφ hφc ↦ by
    simpa using pWk φ hφ hφc,
    pAc, pAc', ⟨pRn.2.2.1, pRn.2.1, pRn.2.2.2.2.1, pRn.2.2.2.1, pRn.2.2.2.2.2.1, pRn.2.2.2.2.2.2.1,
      pRn.2.2.2.2.2.2.2⟩⟩, fun A hAm hA hc1 hc2 hc3 ↦ ⟨pEo A hAm hA hc1 hc2 hc3,
      fun U hUo hUA _ φ hφ hφc _ hφU ↦ ?_⟩⟩
  have heq := circular_entropy_integral_zero (w_ρ := coneHSDWa0 f) (c_ρ := 1) (c_p := sOp γ K)
    (γ := γ) (c_v := 1) hf1 hf0 hf_nn
    (cLi hρc) zero_le_one (by rw [scaledOncomingPressure_def]; positivity)
    (u := fun _ ↦ (1 : ℝ)) (v := coneHSDV f) (fun _ _ ↦ rfl)
    (fun p hpΩ ↦ by simp [coneHSDV, coneScaledBoundaryCyl_def, disjoint_left.mp hd hpΩ])
    hUo (by rw [← coneScaledDomainCyl_def]; exact hUA.trans hA) hφ hφc hφU
  simpa only [ENNReal.ofReal_one, one_smul, one_mul, coneHSDVarrho, coneHSDWp,
    coneScaledDomainCyl_def] using heq.le
theorem thm_cone_hsd_solution {γ K : ℝ} (hγ : 1 < γ) (hK : 0 < K) {f : ℝ → ℝ} (hf : CD2(f))
  (hf0 : f 0 = 0)
    (hf_pos : ∀ x ≥ 0, 0 < bS f x) (hexist : ∀ x > 0,
      0 < 2 * f x + γ * K ^ 2 * (2 * f x * bS f x ^ 2 + f x ^ 2 * bC f x)) :
    IsConeHSDAxisymRadonSolution γ K f of21(hf) (coneHSDVarrho f) (coneHSDU f) (coneHSDV f)
      (coneHSDE γ K f) :=
  ⟨isFiniteMeasureOnCompacts_coneHSDVarrho of21(hf), _, _, inferInstance, inferInstance, _, _, _, _,
    _, _, _, _, _, _,
    thm_cone_hsd_solutionWith hγ hK hf hf0 hf_pos hexist⟩
/-! ### 5. Explicit equation lemmas for cylindrical cone definitions -/
section ConeDefsAPI
variable (g k t r u x : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ)
theorem coneM_def : coneM t f x = ∫ s in (0 : ℝ)..x, f s * bS f s / sW(t,f,s) := rfl
theorem coneWa0_def : coneWa0 t r u f x = t * r * u * f x / (2 * sW(t,f,x)) := rfl
theorem coneWb0_def : coneWb0 t r u f x = t ^ 2 * r * u * f x * bS f x / (2 * sW(t,f,x)) := rfl
theorem coneWa1_def :
    coneWa1 t r u f x = iIf(x ≤ 0, 0, t * r * u ^ 2 * cM t f x / (f x * qW(t,f,x))) := rfl
theorem coneWrho_def : coneWrho t r f x = iIf(x ≤ 0, 0, t * r * f x ^ 3 / (4 * cM t f x)) := rfl
theorem coneWallPressure_def : coneWallPressure g k t r u f x =
    iIf(x ≤ 0, pInf g k t r u + r * u ^ 2 * t ^ 2 * bS f 0 ^ 2 / qW(t,f,0), pInf g k t r u +
      r * u ^ 2 * t ^ 2 * (bC f x * cM t f x + sW(t,f,x) * f x * bS f x ^ 2) / (f x *
        qW(t,f,x) ^ ((3 : ℝ) / 2))) := rfl
theorem coneBoundaryU_def :
    coneBoundaryU t u f x = iIf(x ≤ 0, u / qW(t,f,0), 2 * u * cM t f x / (f x ^ 2 * sW(t,f,x))) :=
        rfl
theorem coneBoundaryV_def : coneBoundaryV t u f x = t * bS f x * cU t u f x := rfl
theorem coneEulerU_def :
    coneEulerU t u f p = ind(cDom t f,fun _ ↦ u,p) + ind(cBdy t f,fun q ↦ cU t u f q.1,p) := rfl
theorem coneEulerV_def : coneEulerV t u f p = ind(cBdy t f,fun q ↦ cV t u f q.1,p) := rfl
theorem coneEulerE_def : coneEulerE g k t u f p = ind(cDom t f ∪ cBdy t f,fun _ ↦ eInf g k t u,p) :=
    rfl
theorem coneEulerVarrho_def :
    coneEulerVarrho t r f = ofR(r) • cRes (cDom t f) + nCGD (fun y ↦ t * f y)
      (coneWrho t r f) := rfl
theorem coneEulerWp_def : coneEulerWp g k t r u f = ofR(pInf g k t r u) • cRes (cDom t f) := rfl
theorem coneEulerWpPrime_def : coneEulerWpPrime g k t r u f = ofR(pInf g k t r u) • vR(cDom t f) :=
    rfl
theorem coneHSDIntegral_def : cI f x = ∫ s in (0 : ℝ)..x, f s ^ 2 * bS f s * bC f s := rfl
theorem coneHSDWa0_def : coneHSDWa0 f x = f x / (2 * √(1 + bS f x ^ 2)) := rfl
theorem coneHSDWa1_def :
    coneHSDWa1 f x = iIf(x ≤ 0, 0,
      (-f x ^ 2 * bS f x ^ 2 + cI f x) / (2 * f x * √(1 + bS f x ^ 2))) := rfl
theorem coneHSDWallPressure_def : hWp g k f x = sOp g k + bS f x ^ 2 + f x * bC f x / 2 := rfl
theorem coneHSDBoundaryU_def : hU f x = iIf(x ≤ 0, -(bS f 0 ^ 2),
  -(bS f x ^ 2) + cI f x / f x ^ 2) :=
    rfl
theorem coneHSDU_def : coneHSDU f p = ind(sBdy f,fun q ↦ hU f q.1,p) := rfl
theorem coneHSDV_def : coneHSDV f p = ind(sBdy f,fun q ↦ bS f q.1,p) := rfl
theorem coneHSDE_def : coneHSDE g k f p = ind(sDom f ∪ sBdy f,fun _ ↦ eBar g k,p) := rfl
theorem coneHSDVarrho_def : coneHSDVarrho f = cRes (sDom f) + nCGD f (coneHSDWa0 f) := rfl
theorem coneHSDWp_def : coneHSDWp g k f = ofR(sOp g k) • cRes (sDom f) := rfl
theorem coneHSDWpPrime_def : coneHSDWpPrime g k f = ofR(sOp g k) • vR(sDom f) := rfl
end ConeDefsAPI
end Papers.arxiv_2508_16909
end
