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
public import Papers.arxiv_2508_16909.PlanarRadon
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! # Explicit Radon Measure Solutions for Curved Wedges
Constructs explicit regular-singular Radon measure solutions with boundary concentration layers for
2D steady compressible Euler flow (`\label{th 2.1}`, `\label{eq for H}`, `\label{remark:2.3}`, §3.1)
and hypersonic small-disturbance (HSD) flow (`\label{th2.2}`, §3.2) past a curved wedge under
standard Lean axioms (`arXiv:2508.16909v2`; APIs `c_wSqrt`, `c_wSq`, `c_hSqrt`, `epiDirac`,
`epiDirac_def`, `wedgeH`, `wedgeH_def`, `wedgeHSDIntegral`, `wedgeHSDIntegral_def`; errata:
none). -/
@[expose] public section
noncomputable section
namespace Papers.arxiv_2508_16909
open Filter MeasureTheory Set Topology LocallyFiniteSignedMeasure
open scoped ContDiff ENNReal NNReal
local notation "SF" => LocallyFiniteSignedMeasure (ℝ × ℝ)
local notation:max "vR(" S ")" => volume.restrict S
local notation:max "oV(" S ")" => ofMeasure (volume.restrict S)
local notation:max "wDom(" τ "," b ")" => wedgeDomain τ b
local notation:max "wBdy(" τ "," b ")" => wedgeBoundary τ b
local notation:max "sDom(" b ")" => wedgeScaledDomain b
local notation:max "sBdy(" b ")" => wedgeScaledBoundary b
local notation:max "CD1(" b ")" => ContDiffOn ℝ 1 b (Ici 0)
local notation:max "CD2(" b ")" => ContDiffOn ℝ 2 b (Ici 0)
local notation:max "C0(" f ")" => ContinuousOn f (Ici 0)
local notation "bSl" => bSlope
local notation:max "HD0(" f "," d "," x ")" => HasDerivWithinAt f d (Ici 0) x
local notation:max "qW(" τ "," b "," x ")" => 1 + τ ^ 2 * bSlope b x ^ 2
local notation:max "sW(" τ "," b "," x ")" => √(1 + τ ^ 2 * bSlope b x ^ 2)
local notation:max "sH(" b "," x ")" => √(1 + bSlope b x ^ 2)
local notation:max "mCD1(" hb "," τ ")" => contDiffOn_const_mul_Ici hb τ
local notation:max "eH(" γ "," K "," τ "," u ")" => oncomingEnthalpy γ K τ u
local notation:max "eP(" γ "," K "," τ "," ρ "," u ")" => oncomingPressure γ K τ ρ u
local notation:max "sE(" γ "," K ")" => scaledOncomingEnthalpy γ K
local notation:max "sP(" γ "," K ")" => scaledOncomingPressure γ K
local notation:max "cMul(" h ")" => ContinuousOn.mul continuousOn_const h
local notation:max "ngD(" g "," w ")" => nonnegGraphDirac g w
local notation:max "ofR(" c ")" => ENNReal.ofReal c
local notation:max "ind(" S "," f "," p ")" => Set.indicator S f p
local notation:max "of21(" h ")" => ContDiffOn.of_le h (by norm_num : (1 : WithTop ℕ∞) ≤ 2)
/-- Continuity of `bSlope b` on $[0, \infty)$ when $b$ is $C^1$. -/
theorem continuousOn_bSlope {b : ℝ → ℝ} (hb : CD1(b)) : C0(bSl b) :=
  hb.continuousOn_derivWithin (uniqueDiffOn_Ici 0) le_rfl
local notation:max "cBSl(" hb ")" => continuousOn_bSlope hb
private lemma wContSq {b : ℝ → ℝ} (hb : CD1(b)) (c : ℝ) : C0(fun x ↦ qW(c,b,x)) :=
  continuousOn_const.add (cMul((cBSl(hb)).fun_pow 2))
/-- Continuity of $x \mapsto f(x) / \sqrt{1 + c^2 b'(x)^2}$ on $[0, \infty)$. -/
theorem c_wSqrt {b f : ℝ → ℝ} (hb : CD1(b)) (h : C0(f)) (c : ℝ) : C0(fun x ↦ f x / sW(c,b,x)) :=
  h.div (wContSq hb c).sqrt fun _ _ ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
/-- Continuity of $x \mapsto f(x) / (1 + c^2 b'(x)^2)$ on $[0, \infty)$. -/
theorem c_wSq {b f : ℝ → ℝ} (hb : CD1(b)) (h : C0(f)) (c : ℝ) : C0(fun x ↦ f x / qW(c,b,x)) :=
  h.div (wContSq hb c) fun _ _ ↦ by positivity
/-- Continuity of $x \mapsto f(x) / \sqrt{1 + b'(x)^2}$ on $[0, \infty)$. -/
theorem c_hSqrt {b f : ℝ → ℝ} (hb : CD1(b)) (h : C0(f)) : C0(fun x ↦ f x / sH(b,x)) := by
  simpa using c_wSqrt hb h 1
local notation:max "sCD(" g "," w ")" => c_hSqrt g w
local notation:max "wCD(" g "," w "," τ ")" => c_wSqrt g w τ
local notation:max "qCD(" g "," w "," τ ")" => c_wSq g w τ
/-- Weighted graph Dirac signed measure from a continuous weight on $[0, \infty)$. -/
def epiDirac {g : ℝ → ℝ} (hg : CD1(g)) (w : ℝ → ℝ) (hw : C0(w)) : SF :=
  weightedGraphDirac g w hg (hw.locallyIntegrableOn measurableSet_Ici)
local notation:max "eD(" hg "," w "," hw ")" => epiDirac hg w hw
theorem epiDirac_def {g : ℝ → ℝ} (hg : CD1(g)) (w : ℝ → ℝ) (hw : C0(w)) :
    eD(hg,w,hw) = weightedGraphDirac g w hg (hw.locallyIntegrableOn measurableSet_Ici) := rfl
private lemma liIci {w : ℝ → ℝ} (h : C0(w)) : LocallyIntegrableOn w (Ici 0) volume :=
  h.locallyIntegrableOn measurableSet_Ici
/-- Arc-slope integral $H(x) = \int_0^x b'(t) / \sqrt{1 + \tau^2 b'(t)^2}\,\mathrm{d}t$. -/
def wedgeH (τ : ℝ) (b : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, bSl b t / sW(τ,b,t)
local notation:max "wH(" τ "," b "," x ")" => wedgeH τ b x
theorem wedgeH_def (τ : ℝ) (b : ℝ → ℝ) (x : ℝ) :
    wH(τ,b,x) = ∫ t in (0 : ℝ)..x, bSl b t / sW(τ,b,t) := rfl
@[simp, grind =] theorem wedgeH_zero (τ : ℝ) (b : ℝ → ℝ) : wH(τ,b,0) = 0 := by simp [wedgeH_def]
/-- One-sided derivative of `wedgeH τ b` on $[0, \infty)$. -/
theorem hasDerivWithinAt_wedgeH {b : ℝ → ℝ} (hb : CD1(b)) (τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HD0(wedgeH τ b,bSl b x / sW(τ,b,x),x) :=
  hasDerivWithinAt_intervalIntegral_Ici (c_wSqrt hb (cBSl(hb)) τ) hx
/-- Continuity of `wedgeH τ b` on $[0, \infty)$. -/
theorem continuousOn_wedgeH {b : ℝ → ℝ} (hb : CD1(b)) (τ : ℝ) : C0(wedgeH τ b) :=
  fun _ hx ↦ (hasDerivWithinAt_wedgeH hb τ hx).continuousWithinAt
local notation:max "cWH(" hb "," τ ")" => continuousOn_wedgeH hb τ
/-- Nonnegativity of `wedgeH τ b x` on $[0, \infty)$ when `bSlope b ≥ 0`. -/
theorem wedgeH_nonneg {b : ℝ → ℝ} (hnn : ∀ t ≥ 0, 0 ≤ bSl b t) (τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ wH(τ,b,x) :=
  intervalIntegral.integral_nonneg hx fun t ht ↦ div_nonneg (hnn t ht.1) (Real.sqrt_nonneg _)
/-- Strict positivity of `wedgeH τ b x` for $x > 0$ when `bSlope > 0`. -/
theorem wedgeH_pos {b : ℝ → ℝ} (hb : CD1(b)) (hp : ∀ t ≥ 0, 0 < bSl b t) (τ : ℝ) {x : ℝ}
    (hx : 0 < x) : 0 < wH(τ,b,x) := by
  have hm := strictMonoOn_of_deriv_pos (convex_Ici 0) (cWH(hb,τ)) fun t ht ↦ by
    rw [interior_Ici] at ht; rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht),
      (hasDerivWithinAt_wedgeH hb τ ht.le).derivWithin (uniqueDiffOn_Ici 0 t ht.le)]
    exact div_pos (hp t ht.le) (Real.sqrt_pos.mpr (by positivity))
  simpa using hm (le_rfl : (0 : ℝ) ∈ Ici 0) hx.le hx
private lemma tendsto_gt0 {g : ℝ → ℝ} (hg : C0(g)) : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) :=
  (hg 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
private lemma tendsto_b_div0 {b : ℝ → ℝ} (hb : CD1(b)) (hb0 : b 0 = 0) :
    Tendsto (fun x ↦ b x / x) (𝓝[>] 0) (𝓝 (bSl b 0)) := tendsto_div_nhdsGT_zero hb0
  ((hb.differentiableOn one_ne_zero 0 (le_rfl : (0 : ℝ) ∈ Ici 0)).hasDerivWithinAt)
private lemma cont_Ici_of_gt0 {f g : ℝ → ℝ} (h0 : Tendsto f (𝓝[>] 0) (𝓝 (f 0)))
    (hg : ContinuousOn g (Ioi 0)) (heq : ∀ x > 0, f x = g x) : C0(f) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx with rfl | hxp
  · rw [ContinuousWithinAt, show Ici (0 : ℝ) = insert 0 (Ioi 0) by
      ext t; simp [le_iff_eq_or_lt, eq_comm], nhdsWithin_insert]
    exact tendsto_sup.mpr ⟨tendsto_pure_nhds _ _, h0⟩
  · rw [ContinuousWithinAt, nhdsWithin_eq_nhds.mpr (Ici_mem_nhds hxp),
      ← nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hxp)]; exact (hg x hxp).congr heq (heq x hxp)
private lemma div_pos_cont {f g : ℝ → ℝ} (hf : C0(f)) (hg : C0(g)) (hp : ∀ x > 0, 0 < g x) :
    ContinuousOn (fun x ↦ f x / g x) (Ioi 0) :=
  (hf.mono Ioi_subset_Ici_self).div (hg.mono Ioi_subset_Ici_self) fun _ hx ↦ (hp _ hx).ne'
private lemma hda_cb {b : ℝ → ℝ} (hb : CD1(b)) (c τ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HD0(fun t ↦ √(1 + (τ * bSl b t) ^ 2) * (c * b t / sW(τ,b,t)),c * bSl b x,x) := by
  have hfn (t : ℝ) : √(1 + (τ * bSl b t) ^ 2) * (c * b t / sW(τ,b,t)) = c * b t := by
    rw [mul_pow]; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < qW(τ,b,t))).ne']
  exact (((hb.differentiableOn one_ne_zero x hx).hasDerivWithinAt).const_mul c).congr
    (fun t _ ↦ hfn t) (hfn x)
private lemma ind_mul {Ω Γ : Set (ℝ × ℝ)} (hd : Disjoint Ω Γ) (c₁ c₂ : ℝ) (g₁ g₂ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : (ind(Ω,fun _ ↦ c₁,p) + ind(Γ,g₁,p)) * (ind(Ω,fun _ ↦ c₂,p) + ind(Γ,g₂,p)) =
      ind(Ω,fun _ ↦ c₁ * c₂,p) + ind(Γ,fun q ↦ g₁ q * g₂ q,p) := by
  by_cases hΩ : p ∈ Ω; · simp [hΩ, disjoint_left.mp hd hΩ]
  by_cases hΓ : p ∈ Γ <;> simp [hΩ, hΓ]
private lemma mul_ind_one {Ω Γ : Set (ℝ × ℝ)} (hd : Disjoint Ω Γ) (f : ℝ × ℝ → ℝ)
    (hf : ∀ p ∉ Ω ∪ Γ, f p = 0) :
    (fun p ↦ f p * (ind(Ω,fun _ ↦ (1 : ℝ),p) + ind(Γ,fun _ ↦ 1,p))) = f := funext fun p ↦ by
  by_cases h : p ∈ Ω ∪ Γ
  · rcases h with h | h <;> [simp [h, disjoint_left.mp hd h]; simp [h, disjoint_right.mp hd h]]
  · rw [hf p h, zero_mul]
private lemma epi_rn {g w_ρ f_Γ w : ℝ → ℝ} {c_ρ c_f : ℝ} (F : ℝ × ℝ → ℝ) (hg : CD1(g))
    (hc : 0 < c_ρ) (hρc : C0(w_ρ)) (hρ0 : ∀ x ≥ 0, 0 ≤ w_ρ x) (hf : C0(f_Γ)) (hw : C0(w))
    (heq : ∀ x ≥ 0, w x = w_ρ x * f_Γ x) (hF : ∀ p, F p =
      ind(epigraphDomain g,fun _ ↦ c_f,p) + ind(epigraphBoundary g,fun q ↦ f_Γ q.1,p)) :
    let μ := ofR(c_ρ) • vR(epigraphDomain g) + ngD(g,w_ρ)
    let m := (c_ρ * c_f) • oV(epigraphDomain g) + eD(hg,w,hw)
    m.AbsolutelyContinuous μ ∧ m.totalVariation (closure (epigraphDomain g))ᶜ = 0 ∧
      F =ᵐ[μ] m.rnDeriv μ := by
  obtain ⟨h1, h2, h3⟩ := epigraph_flux_decomp (g := g) (c_ρ := c_ρ) (c_f := c_f) hg hc (liIci hρc)
    hρ0 hf (liIci hw) heq; exact ⟨h1, h2, funext hF ▸ h3⟩
private lemma eD_congr {g : ℝ → ℝ} (hg : CD1(g)) (w₁ w₂ : ℝ → ℝ) {c₁ : C0(w₁)} (c₂ : C0(w₂))
    (h : ∀ x ≥ 0, w₁ x = w₂ x) : eD(hg,w₁,c₁) = eD(hg,w₂,c₂) := by
  have hm (s : ℝ) := withDensity_congr_ae (μ := graphArcMeasure g) <|
    (ae_mem_epigraphBoundary_graphArcMeasure hg.continuousOn).mono fun p hp ↦
      show ofR(s * w₁ p.1) = ofR(s * w₂ p.1) by rw [h p.1 hp.1]
  exact LocallyFiniteSignedMeasure.ext (by simpa [epiDirac, weightedGraphDirac_def] using hm 1)
    (by simpa [epiDirac, weightedGraphDirac_def] using hm (-1))
local notation:max "eC(" g "," a "," b "," c "," h ")" => eD_congr g a b c h
private lemma epi_pkg {g w_ρ u_Γ u_0 w_p : ℝ → ℝ} {n : ℝ → ℝ × ℝ} {c_ρ c_p c_u c_0 c_E : ℝ}
    {u v E : ℝ × ℝ → ℝ} {P : ℝ → ℝ → ℝ → ℝ → ℝ} (hg : CD1(g)) (hg0 : g 0 = 0)
    (hgnn : ∀ x ≥ 0, 0 ≤ g x) (hc_ρ : 0 < c_ρ) (hc_p : 0 ≤ c_p) (hρc : C0(w_ρ))
    (hρ0 : ∀ x ≥ 0, 0 ≤ w_ρ x) (hz0 : w_ρ 0 = 0) (huΓ : C0(u_Γ)) (hu0 : C0(u_0)) (hwp : C0(w_p))
    (hn1_c : C0(fun x ↦ (n x).1)) (hn2_c : C0(fun x ↦ (n x).2))
    (hu : ∀ p, u p =
      ind(epigraphDomain g,fun _ ↦ c_u,p) + ind(epigraphBoundary g,fun q ↦ u_Γ q.1,p))
    (hv : ∀ p, v p = ind(epigraphBoundary g,fun q ↦ bSl g q.1 * u_0 q.1,p))
    (hE : ∀ p, E p = ind(epigraphDomain g ∪ epigraphBoundary g,fun _ ↦ c_E,p))
    (hn : ∀ x ≥ 0, n x = epigraphNormal g x)
    (ho0 : ∀ x > 0, HD0(fun t ↦ sH(g,t) * (w_ρ t * u_0 t),c_ρ * c_0 * bSl g x,x))
    (ho1 : ∀ x > 0, HasDerivWithinAt (fun t ↦ sH(g,t) * (w_ρ t * (u_Γ t * u_0 t)))
      ((c_ρ * (c_u * c_0) + c_p) * bSl g x - bSl g x * w_p x) (Ici 0) x)
    (ho2 : ∀ x > 0, HD0(fun t ↦ sH(g,t) * (bSl g t * (w_ρ t * (u_0 t * u_0 t))),-c_p + w_p x,x))
    (hPΩ : P c_ρ c_u 0 c_E = c_p) (hP0 : ∀ a b c, P 0 a b c = 0) :
    let Ω := epigraphDomain g; let wp := ofR(c_p) • vR(Ω); let dg := cBSl(hg)
    let μ := ofR(c_ρ) • vR(Ω) + ngD(g,w_ρ); let c0 := hρc.fun_mul hu0
    have _ := IsFiniteMeasureOnCompacts.smul vR(Ω) (c := ofR(c_p)) ENNReal.ofReal_ne_top
    let c1 := hρc.fun_mul (huΓ.fun_mul hu0); let c2 := dg.fun_mul (hρc.fun_mul (hu0.fun_mul hu0))
    let c3 := continuousOn_const.fun_mul c0
    let m0 := (c_ρ * c_0) • oV(Ω) + eD(hg,fun x ↦ w_ρ x * u_0 x,c0)
    let m1 := (c_ρ * (c_u * c_0)) • oV(Ω) + eD(hg,fun x ↦ w_ρ x * (u_Γ x * u_0 x),c1)
    let m2 := eD(hg,fun x ↦ bSl g x * (w_ρ x * (u_0 x * u_0 x)),c2)
    let m3 := (c_ρ * (c_E * c_0)) • oV(Ω) + eD(hg,fun x ↦ c_E * (w_ρ x * u_0 x),c3)
    let n0 := eD(hg,fun x ↦ bSl g x * (w_ρ x * u_0 x),dg.fun_mul c0)
    let n1 := eD(hg,fun x ↦ bSl g x * (w_ρ x * (u_Γ x * u_0 x)),dg.fun_mul c1)
    let n2 := eD(hg,fun x ↦ bSl g x * (bSl g x * (w_ρ x * (u_0 x * u_0 x))),dg.fun_mul c2)
    let n3 := eD(hg,fun x ↦ bSl g x * (c_E * (w_ρ x * u_0 x)),dg.fun_mul c3)
    let u0F := fun p ↦ ind(Ω,fun _ ↦ c_0,p) + ind(epigraphBoundary g,fun q ↦ u_0 q.1,p)
    IsFiniteMeasureOnCompacts μ ∧ μ (closure Ω)ᶜ = 0 ∧ wp (closure Ω)ᶜ = 0 ∧
    FluxMeasuresOn (closure Ω) μ m0 m1 m2 m3 n0 n1 n2 n3 ∧
    (∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      m0.integral (partialX φ) + n0.integral (partialY φ) +
        ∫ y in Ici (0 : ℝ), (c_ρ * c_0) * φ (0, y) = 0 ∧
      (m1 + ofMeasure wp).integral (partialX φ) + n1.integral (partialY φ) +
        (weightedGraphDirac g (fun x ↦ w_p x * (n x).1) hg (liIci (hwp.fun_mul hn1_c))).integral φ +
        ∫ y in Ici (0 : ℝ), (c_ρ * (c_u * c_0) + c_p) * φ (0, y) = 0 ∧
      m2.integral (partialX φ) + (n2 + ofMeasure wp).integral (partialY φ) +
        (weightedGraphDirac g (fun x ↦ w_p x * (n x).2) hg
          (liIci (hwp.fun_mul hn2_c))).integral φ = 0 ∧
      m3.integral (partialX φ) + n3.integral (partialY φ) +
        ∫ y in Ici (0 : ℝ), (c_ρ * (c_E * c_0)) * φ (0, y) = 0) ∧ wp ≪ μ ∧
    (u0F =ᵐ[μ] m0.rnDeriv μ ∧ v =ᵐ[μ] n0.rnDeriv μ ∧ (fun p ↦ u p * u0F p) =ᵐ[μ] m1.rnDeriv μ ∧
      (fun p ↦ u p * v p) =ᵐ[μ] n1.rnDeriv μ ∧ (fun p ↦ u0F p * v p) =ᵐ[μ] m2.rnDeriv μ ∧
      (fun p ↦ v p * v p) =ᵐ[μ] n2.rnDeriv μ ∧ (fun p ↦ E p * u0F p) =ᵐ[μ] m3.rnDeriv μ ∧
      (fun p ↦ E p * v p) =ᵐ[μ] n3.rnDeriv μ) ∧ (∀ p ∉ closure Ω, u p = 0 ∧ v p = 0 ∧ E p = 0) ∧
    ∀ (A : Set (ℝ × ℝ)), MeasurableSet A → μ.restrict A ≪ vR(A) → wp.restrict A ≪ vR(A) →
      ∀ᵐ p ∂vR(A),
      (wp.rnDeriv volume p).toReal = P (μ.rnDeriv volume p).toReal (u p) (v p) (E p) := by
  intro Ω wp dg μ c0 _ c1 c2 c3 m0 m1 m2 m3 n0 n1 n2 n3 u0F
  have _ := IsFiniteMeasureOnCompacts.smul vR(Ω) (c := ofR(c_ρ)) ENNReal.ofReal_ne_top
  have _ := isFiniteMeasureOnCompacts_nonnegGraphDirac hg (liIci hρc)
  have hfin : IsFiniteMeasureOnCompacts μ := ⟨fun _ hKc ↦ by
    rw [show μ = _ + _ from rfl, add_apply]
    exact ENNReal.add_lt_top.mpr ⟨hKc.measure_lt_top, hKc.measure_lt_top⟩⟩
  have hΩc : vR(Ω) (closure Ω)ᶜ = 0 := by
    rw [Measure.restrict_apply' (measurableSet_epigraphDomain hg.continuousOn)]
    exact measure_mono_null (fun _ ⟨h1, h2⟩ ↦ h1 (subset_closure h2)) measure_empty
  have hΓc : ngD(g,w_ρ) (closure Ω)ᶜ = 0 := by
    rw [closure_epigraphDomain hg.continuousOn, ← epigraphDomain_union_epigraphBoundary,
      compl_union]; exact measure_mono_null inter_subset_right <|
      withDensity_absolutelyContinuous _ _ <| graphArcMeasure_compl_epigraphBoundary hg.continuousOn
  have hd := disjoint_epigraphDomain_epigraphBoundary g; have hvΓ := dg.fun_mul hu0
  have hv' (p) : v p = ind(Ω,fun _ ↦ 0,p) + ind(epigraphBoundary g,fun q ↦ bSl g q.1 * u_0 q.1,p) :=
    by simp [hv]
  have hE' (p) : E p = ind(Ω,fun _ ↦ c_E,p) + ind(epigraphBoundary g,fun _ ↦ c_E,p) :=
    hE p ▸ congrFun (indicator_union_of_disjoint hd _) p
  have hdir := fun (F : ℝ × ℝ → ℝ) {f w : ℝ → ℝ} (hf : C0(f)) (hw : C0(w))
      (heq : ∀ x ≥ 0, w x = w_ρ x * f x)
      (hF : ∀ p, F p = ind(Ω,fun _ ↦ 0,p) + ind(epigraphBoundary g,fun q ↦ f q.1,p)) ↦ by
    simpa using epi_rn (c_f := 0) F hg hc_ρ hρc hρ0 hf hw heq hF
  have dm0 := epi_rn u0F hg hc_ρ hρc hρ0 hu0 c0 (fun _ _ ↦ rfl) fun _ ↦ rfl
  have dm1 := epi_rn (c_f := c_u * c_0) (fun p ↦ u p * u0F p) hg hc_ρ hρc hρ0 (huΓ.fun_mul hu0) c1
    (fun _ _ ↦ rfl) fun p ↦ by rw [hu p, ind_mul hd]
  have dm2 := hdir (fun p ↦ u0F p * v p) (hu0.fun_mul hvΓ) c2 (fun _ _ ↦ by ring)
    fun p ↦ by rw [hv' p, ind_mul hd, mul_zero]
  have dm3 := epi_rn (c_f := c_E * c_0) (fun p ↦ E p * u0F p) hg hc_ρ hρc hρ0
    (continuousOn_const.fun_mul hu0) c3 (fun _ _ ↦ by ring) fun p ↦ by rw [hE' p, ind_mul hd]
  have dn0 := hdir v hvΓ (dg.fun_mul c0) (fun _ _ ↦ by ring) hv'
  have dn1 := hdir (fun p ↦ u p * v p) (huΓ.fun_mul hvΓ) (dg.fun_mul c1) (fun _ _ ↦ by ring)
    fun p ↦ by rw [hu p, hv' p, ind_mul hd, mul_zero]
  have dn2 := hdir (fun p ↦ v p * v p) (hvΓ.fun_mul hvΓ) (dg.fun_mul c2) (fun _ _ ↦ by ring)
    fun p ↦ by rw [hv' p, ind_mul hd, mul_zero]
  have dn3 := hdir (fun p ↦ E p * v p) (continuousOn_const.fun_mul hvΓ) (dg.fun_mul c3)
    (fun _ _ ↦ by ring) fun p ↦ by rw [hE' p, hv' p, ind_mul hd, mul_zero]
  refine ⟨hfin, by simp [μ, hΩc, hΓc], by simp [wp, hΩc], ⟨dm0.2.1, dm1.2.1, dm2.2.1, dm3.2.1,
    dn0.2.1, dn1.2.1, dn2.2.1, dn3.2.1, dm0.1, dm1.1, dm2.1, dm3.1, dn0.1, dn1.1, dn2.1, dn3.1⟩,
    fun φ hφ hφc ↦ ?_, fun s hs ↦ ?_, ⟨dm0.2.2, dn0.2.2, dm1.2.2, dn1.2.2, dm2.2.2, dn2.2.2,
      dm3.2.2, dn3.2.2⟩, fun p hp ↦ ?_, fun A _ _ _ ↦ ?_⟩
  · have hzl := liIci (continuousOn_const (c := (0 : ℝ)))
    have hb0 : (weightedGraphDirac g (fun _ ↦ 0) hg hzl).integral φ = 0 := by
      rw [integral_weightedGraphDirac hg hzl hφ.continuous hφc]; simp
    have hns := fun {wm : ℝ → ℝ} {cx : ℝ} (cm : C0(wm)) (hz : wm 0 = 0)
        (ho : ∀ x > 0, HD0(fun t ↦ sH(g,t) * wm t,cx * bSl g x,x)) ↦ by
      simpa [epiDirac, zero_smul, zero_add, hb0] using epigraph_weak_relaxation (c_x := cx)
        (c_y := 0) hg hg0 hgnn cm (dg.fun_mul cm) continuousOn_const (liIci cm)
        (liIci (dg.fun_mul cm)) hzl hz (fun _ _ ↦ rfl)
        (fun x hx ↦ by simpa [← bSlope_def] using ho x hx) hφ hφc
    have hwp_od := fun {wm nw : ℝ → ℝ} (cx cy : ℝ) (cm : C0(wm)) (hz : wm 0 = 0) (cnw : C0(nw))
        (ho : ∀ x > 0, HD0(fun t ↦ sH(g,t) * wm t,cx * bSl g x - cy + nw x * w_p x * sH(g,x),x)) ↦
      epigraph_weak_relaxation (c_x := cx) (c_y := cy) hg hg0 hgnn cm (dg.fun_mul cm)
        (hwp.fun_mul cnw) (liIci cm) (liIci (dg.fun_mul cm)) (liIci (hwp.fun_mul cnw)) hz
        (fun _ _ ↦ rfl) (fun x hx ↦ ((by simpa [← bSlope_def] using ho x hx :
          HasDerivWithinAt _ _ _ _).congr_deriv (by rw [bSlope_def]; ring))) hφ hφc
    refine ⟨hns c0 (by simp [hz0]) ho0, ?_, ?_, hns c3 (by simp [hz0]) fun x hx ↦
      (((ho0 x hx).const_mul c_E).congr (fun _ _ ↦ by ring) (by ring)).congr_deriv (by ring)⟩
    · rw [show m1 + ofMeasure wp = (c_ρ * (c_u * c_0) + c_p) • oV(Ω) + eD(hg,_,c1) by
        dsimp only [m1, wp]; rw [ofMeasure_smul_eq hc_p, add_smul]; abel]
      dsimp only [n1, Ω]; simpa only [epiDirac, zero_smul, zero_add] using hwp_od
        (c_ρ * (c_u * c_0) + c_p) 0 c1 (by simp [hz0]) hn1_c fun x hx ↦ (ho1 x hx).congr_deriv (by
          rw [hn x hx.le, epigraphNormal_def, ← bSlope_def]
          field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + bSl g x ^ 2)).ne']; ring)
    · rw [show n2 + ofMeasure wp = c_p • oV(Ω) + n2 by
        dsimp only [wp]; rw [ofMeasure_smul_eq hc_p, add_comm]]
      dsimp only [m2, n2, Ω]; simpa only [epiDirac, zero_smul, zero_add, zero_mul,
        MeasureTheory.integral_zero, add_zero] using hwp_od 0 c_p c2 (by simp [hz0]) hn2_c
        fun x hx ↦ (ho2 x hx).congr_deriv (by
          rw [hn x hx.le, epigraphNormal_def, ← bSlope_def]
          field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + bSl g x ^ 2)).ne']; ring)
  · simp only [μ, add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero] at hs
    simp [wp, hs.1.resolve_left (ENNReal.ofReal_pos.mpr hc_ρ).ne']
  · rw [closure_epigraphDomain hg.continuousOn, ← epigraphDomain_union_epigraphBoundary] at hp
    exact ⟨by rw [hu p, indicator_of_notMem (fun h ↦ hp (Or.inl h)),
      indicator_of_notMem (fun h ↦ hp (Or.inr h)), add_zero],
      by rw [hv p, indicator_of_notMem (fun h ↦ hp (Or.inr h))],
      by rw [hE p, indicator_of_notMem hp]⟩
  · filter_upwards [ae_restrict_of_ae (epigraph_rnDeriv_volume_ae hg (liIci hρc) hc_ρ.le hc_p)]
      with p ⟨_, hrn_ρ, hrn_p⟩; rw [hrn_p, hrn_ρ]; by_cases hΩ : p ∈ Ω
    · have hΓ := disjoint_left.mp hd hΩ; rw [indicator_of_mem hΩ, indicator_of_mem hΩ, hu p,
        indicator_of_mem hΩ, indicator_of_notMem hΓ, add_zero, hv p, indicator_of_notMem hΓ, hE p,
        indicator_of_mem (mem_union_left _ hΩ), hPΩ]
    · rw [indicator_of_notMem hΩ, indicator_of_notMem hΩ, hP0]
/-! ### 2. Steady compressible Euler Radon measure solution past a curved wedge -/
section WedgeEulerDefs
variable (γ K τ ρ u : ℝ) (b : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ) {f : ℝ → ℝ} (hf : CD1(f))
local notation:max "eDW(" hf "," τ "," m "," w ")" => eD(mCD1(hf,τ),m,w)
local notation:max "cM(" h ")" => cMul(ContDiffOn.continuousOn h)
/-- Boundary axial mass-flux weight $w_m^0(x)$ for steady Euler wedge flow. -/
def wedgeWm0 : ℝ := ρ * u * τ * b x / sW(τ,b,x)
/-- Boundary transverse mass-flux weight $w_n^0(x)$ for steady Euler wedge flow. -/
def wedgeWn0 : ℝ := ρ * u * τ ^ 2 * b x * bSl b x / sW(τ,b,x)
/-- Boundary $xx$-momentum-flux weight $w_m^1(x)$ for steady Euler wedge flow. -/
def wedgeWm1 : ℝ := ρ * u ^ 2 * τ * wH(τ,b,x) / qW(τ,b,x)
/-- Boundary $xy$-momentum-flux weight $w_n^1(x)$ for steady Euler wedge flow. -/
def wedgeWn1 : ℝ := ρ * u ^ 2 * τ ^ 2 * bSl b x * wH(τ,b,x) / qW(τ,b,x)
/-- Boundary $yx$-momentum-flux weight $w_m^2(x)$ for steady Euler wedge flow. -/
def wedgeWm2 : ℝ := wedgeWn1 τ ρ u b x
/-- Boundary $yy$-momentum-flux weight $w_n^2(x)$ for steady Euler wedge flow. -/
def wedgeWn2 : ℝ := ρ * u ^ 2 * τ ^ 3 * bSl b x ^ 2 * wH(τ,b,x) / qW(τ,b,x)
/-- Boundary axial enthalpy-flux weight $w_m^3(x)$ for steady Euler wedge flow. -/
def wedgeWm3 : ℝ := ρ * u * eH(γ,K,τ,u) * τ * b x / sW(τ,b,x)
/-- Boundary transverse enthalpy-flux weight $w_n^3(x)$ for steady Euler wedge flow. -/
def wedgeWn3 : ℝ := ρ * u * eH(γ,K,τ,u) * τ ^ 2 * b x * bSl b x / sW(τ,b,x)
/-- Singular boundary mass weight $w_\rho(x) = \rho_\infty \tau b(x)^2 / H(x)$ ($0$ at $x = 0$). -/
def wedgeWrho : ℝ := if x ≤ 0 then 0 else ρ * τ * b x ^ 2 / wH(τ,b,x)
/-- Newtonian–Busemann wall-pressure weight $w_p(x)$ along the curved wedge. -/
def wedgeWallPressure : ℝ := eP(γ,K,τ,ρ,u) + (ρ * u ^ 2 * τ ^ 2 * bCurv b x * wH(τ,b,x) +
  ρ * u ^ 2 * τ ^ 2 * bSl b x ^ 2 * sW(τ,b,x)) / qW(τ,b,x) ^ ((3 : ℝ) / 2)
/-- Boundary axial velocity $u|_\Gamma(x)$ along the curved wedge. -/
def wedgeBoundaryU : ℝ := if x ≤ 0 then u / qW(τ,b,0) else u * wH(τ,b,x) / (b x * sW(τ,b,x))
/-- Boundary transverse velocity $v|_\Gamma(x) = \tau b'(x) u|_\Gamma(x)$. -/
def wedgeBoundaryV : ℝ := τ * bSl b x * wedgeBoundaryU τ u b x
/-- Explicit axial velocity field $u$ of the steady Euler curved-wedge solution. -/
def wedgeEulerU : ℝ :=
  ind(wDom(τ,b),fun _ ↦ u,p) + ind(wBdy(τ,b),fun q ↦ wedgeBoundaryU τ u b q.1,p)
/-- Explicit transverse velocity field $v$ of the steady Euler curved-wedge solution. -/
def wedgeEulerV : ℝ := ind(wBdy(τ,b),fun q ↦ wedgeBoundaryV τ u b q.1,p)
/-- Explicit specific total enthalpy field $E$ of the steady Euler curved-wedge solution. -/
def wedgeEulerE : ℝ := ind(wDom(τ,b) ∪ wBdy(τ,b),fun _ ↦ eH(γ,K,τ,u),p)
/-- Explicit nonnegative mass Radon measure $\varrho$ for the steady Euler curved-wedge problem. -/
def wedgeEulerVarrho : Measure (ℝ × ℝ) :=
  ofR(ρ) • vR(wDom(τ,b)) + ngD(fun x ↦ τ * b x,wedgeWrho τ ρ b)
/-- Explicit nonnegative pressure Radon measure $\wp = p_\infty \mathcal{L}^2 \mres \Omega$. -/
def wedgeEulerWp : Measure (ℝ × ℝ) := ofR(eP(γ,K,τ,ρ,u)) • vR(wDom(τ,b))
/-- `wedgeEulerWp` is finite on compact subsets of $\mathbb{R}^2$. -/
instance instIsFiniteMeasureOnCompactsWedgeEulerWp :
    IsFiniteMeasureOnCompacts (wedgeEulerWp γ K τ ρ u b) :=
  IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
/-- Signed axial mass-flux measure $m^0$ for the steady Euler wedge problem. -/
def wedgeEulerM0 : SF := (ρ * u) • oV(wDom(τ,f)) + eDW(hf,τ,wedgeWm0 τ ρ u f,wCD(hf,cM(hf),τ))
/-- Signed transverse mass-flux measure $n^0$ for the steady Euler wedge problem. -/
def wedgeEulerN0 : SF := eDW(hf,τ,wedgeWn0 τ ρ u f,wCD(hf,cM(hf).mul (cBSl(hf)),τ))
/-- Signed $xx$-momentum-flux measure $m^1$ for the steady Euler wedge problem. -/
def wedgeEulerM1 : SF :=
  (ρ * u ^ 2) • oV(wDom(τ,f)) + eDW(hf,τ,wedgeWm1 τ ρ u f,qCD(hf,cMul(cWH(hf,τ)),τ))
/-- Signed $xy$-momentum-flux measure $n^1$ for the steady Euler wedge problem. -/
def wedgeEulerN1 : SF := eDW(hf,τ,wedgeWn1 τ ρ u f,qCD(hf,cMul(cBSl(hf)).mul (cWH(hf,τ)),τ))
/-- Signed $yx$-momentum-flux measure $m^2$ for the steady Euler wedge problem. -/
def wedgeEulerM2 : SF := wedgeEulerN1 τ ρ u hf
/-- Signed $yy$-momentum-flux measure $n^2$ for the steady Euler wedge problem. -/
def wedgeEulerN2 : SF :=
  eDW(hf,τ,wedgeWn2 τ ρ u f,qCD(hf,cMul((cBSl(hf)).fun_pow 2).mul (cWH(hf,τ)),τ))
/-- Signed axial enthalpy-flux measure $m^3$ for the steady Euler wedge problem. -/
def wedgeEulerM3 : SF :=
  (ρ * u * eH(γ,K,τ,u)) • oV(wDom(τ,f)) + eDW(hf,τ,wedgeWm3 γ K τ ρ u f,wCD(hf,cM(hf),τ))
/-- Signed transverse enthalpy-flux measure $n^3$ for the steady Euler wedge problem. -/
def wedgeEulerN3 : SF := eDW(hf,τ,wedgeWn3 γ K τ ρ u f,wCD(hf,cM(hf).mul (cBSl(hf)),τ))
@[simp, grind =] theorem wedgeWrho_zero : wedgeWrho τ ρ b 0 = 0 := by simp [wedgeWrho]
@[simp, grind =] theorem wedgeBoundaryU_zero : wedgeBoundaryU τ u b 0 = u / qW(τ,b,0) := by
  simp [wedgeBoundaryU]
end WedgeEulerDefs
private lemma wrho_pos (τ ρ : ℝ) (b : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    wedgeWrho τ ρ b x = ρ * τ * b x ^ 2 / wH(τ,b,x) :=
  ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)
private lemma bu_pos (τ u : ℝ) (b : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    wedgeBoundaryU τ u b x = u * wH(τ,b,x) / (b x * sW(τ,b,x)) :=
  ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)
section WedgeEulerProps
variable {γ K τ ρ u : ℝ} {b : ℝ → ℝ}
/-- Continuity of `wedgeWallPressure` on $[0, \infty)$ when $b$ is $C^2$. -/
theorem continuousOn_wedgeWallPressure (hb : CD2(b)) (γ K τ ρ u : ℝ) :
    C0(wedgeWallPressure γ K τ ρ u b) := by
  have hb1 := of21(hb); have hq := wContSq hb1 τ
  exact continuousOn_const.add (((cMul(continuousOn_bCurv hb).mul (cWH(hb1,τ))).add
    (cMul((cBSl(hb1)).fun_pow 2).mul hq.sqrt)).div ((hq.mul hq.sqrt).congr fun _ _ ↦
      rpow_three_halves (by positivity)) fun _ _ ↦ (Real.rpow_pos_of_pos (by positivity) _).ne')
/-- Strict positivity $w_p(x) > 0$ of the Newtonian–Busemann wall pressure. -/
theorem wedgeWallPressure_pos (hγ : 1 < γ) (hK : 0 < K) (hτ : 0 < τ) (hρ : 0 < ρ) (hu : 0 < u)
    (hexist : ∀ x ≥ 0, 0 < qW(τ,b,x) ^ ((3 : ℝ) / 2) / (γ * K ^ 2) +
      bCurv b x * wH(τ,b,x) + bSl b x ^ 2 * sW(τ,b,x)) {x : ℝ} (hx : 0 ≤ x) :
    0 < wedgeWallPressure γ K τ ρ u b x := by
  have hS : 0 < qW(τ,b,x) ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  have hfac : wedgeWallPressure γ K τ ρ u b x = (ρ * u ^ 2 * τ ^ 2 / qW(τ,b,x) ^ ((3 : ℝ) / 2)) *
      (qW(τ,b,x) ^ ((3 : ℝ) / 2) / (γ * K ^ 2) + bCurv b x * wH(τ,b,x) +
        bSl b x ^ 2 * sW(τ,b,x)) := by
    rw [wedgeWallPressure, oncomingPressure_def]
    field_simp [hS.ne', (by linarith : (0 : ℝ) < γ).ne', hK.ne']; ring
  exact hfac ▸ mul_pos (div_pos (by positivity) hS) (hexist x hx)
/-- Right-hand limit $\lim_{x \to 0^+} w_\rho(x) = 0$ at the wedge apex. -/
theorem tendsto_wedgeWrho_zero (hb : CD1(b)) (hb0 : b 0 = 0) (hp : 0 < bSl b 0) (τ ρ : ℝ) :
    Tendsto (wedgeWrho τ ρ b) (𝓝[>] 0) (𝓝 0) := by
  have hlim := ((tendsto_const_nhds (x := ρ * τ).mul (hb0 ▸ tendsto_gt0 hb.continuousOn)).mul
    (tendsto_b_div0 hb hb0)).div (tendsto_div_nhdsGT_zero (wedgeH_zero τ b)
      (hasDerivWithinAt_wedgeH hb τ le_rfl))
      (div_pos hp (Real.sqrt_pos.mpr (by positivity : 0 < qW(τ,b,0)))).ne'
  simp only [mul_zero, zero_mul, zero_div] at hlim; exact hlim.congr' <|
    eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) ↦ by
      simp only [Pi.div_apply]; rw [wrho_pos τ ρ b hx]; field_simp [hx.ne']
/-- Continuity of `wedgeWrho` on $[0, \infty)$ under $b(0) = 0$ and $b' > 0$. -/
theorem continuousOn_wedgeWrho (hb : CD1(b)) (hb0 : b 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl b x) (τ ρ : ℝ) :
    C0(wedgeWrho τ ρ b) := cont_Ici_of_gt0
  (by simpa using tendsto_wedgeWrho_zero hb hb0 (hp 0 le_rfl) τ ρ)
  (div_pos_cont cMul(hb.continuousOn.fun_pow 2) (cWH(hb,τ)) fun _ hx ↦ wedgeH_pos hb hp τ hx)
  fun _ hx ↦ wrho_pos τ ρ b hx
/-- Right-hand limit $\lim_{x \to 0^+} u|_\Gamma(x) = u_\infty / (1 + \tau^2 b'(0)^2)$. -/
theorem tendsto_wedgeBoundaryU_zero (hb : CD1(b)) (hb0 : b 0 = 0) (hp : 0 < bSl b 0) (τ u : ℝ) :
    Tendsto (wedgeBoundaryU τ u b) (𝓝[>] 0) (𝓝 (u / qW(τ,b,0))) := by
  set s₀ := sW(τ,b,0); have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr (by positivity)
  have hlim := (tendsto_const_nhds (x := u).mul (tendsto_div_nhdsGT_zero (wedgeH_zero τ b)
    (hasDerivWithinAt_wedgeH hb τ le_rfl))).div ((tendsto_b_div0 hb hb0).mul
      (tendsto_gt0 (wContSq hb τ).sqrt)) (mul_pos hp hs₀).ne'
  rw [show u * (bSl b 0 / s₀) / (bSl b 0 * s₀) = u / qW(τ,b,0) by
    field_simp [hp.ne', hs₀.ne']; rw [Real.sq_sqrt (by positivity)]; ring] at hlim
  exact hlim.congr' <| eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) ↦ by
    simp only [Pi.div_apply]; rw [bu_pos τ u b hx]; field_simp [hx.ne']
/-- Continuity of `wedgeBoundaryU` on $[0, \infty)$ under $b(0) = 0$ and $b' > 0$. -/
theorem continuousOn_wedgeBoundaryU (hb : CD1(b)) (hb0 : b 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl b x)
    (τ u : ℝ) : C0(wedgeBoundaryU τ u b) :=
  cont_Ici_of_gt0 (by simpa using tendsto_wedgeBoundaryU_zero hb hb0 (hp 0 le_rfl) τ u)
    (div_pos_cont cMul(cWH(hb,τ)) (hb.continuousOn.mul (wContSq hb τ).sqrt) fun _ hx ↦
      mul_pos (b_pos hb hb0 hp hx) (Real.sqrt_pos.mpr (by positivity))) fun _ hx ↦ bu_pos τ u b hx
/-- Continuity of `wedgeBoundaryV` on $[0, \infty)$ under $b(0) = 0$ and $b' > 0$. -/
theorem continuousOn_wedgeBoundaryV (hb : CD1(b)) (hb0 : b 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl b x)
    (τ u : ℝ) : C0(wedgeBoundaryV τ u b) :=
  cMul(cBSl(hb)).mul (continuousOn_wedgeBoundaryU hb hb0 hp τ u)
/-- Slip boundary condition $(u, v) \cdot \mathbf{n} = 0$ on $\Gamma$ for the Euler wedge flow. -/
theorem isWedgeSlip_wedgeEuler (τ u : ℝ) (b : ℝ → ℝ) :
    IsWedgeSlip τ b (wedgeEulerU τ u b) (wedgeEulerV τ u b) := isWedgeSlip_iff.mpr fun _ hp ↦ by
  have hn : _ ∉ wDom(τ,b) := disjoint_right.mp (disjoint_epigraphDomain_epigraphBoundary _) hp
  rw [wedgeEulerU, indicator_of_notMem hn, indicator_of_mem hp, zero_add, wedgeEulerV,
    indicator_of_mem hp, wedgeBoundaryV]
/-- Boundary mass-weight ODE (`\label{2.14}`) on $[0, \infty)$ for `wedgeWm0`. -/
theorem hasDerivWithinAt_wedgeWm0 (hb : CD1(b)) (τ ρ u : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HD0(fun t ↦ √(1 + (τ * bSl b t) ^ 2) * wedgeWm0 τ ρ u b t,ρ * u * τ * bSl b x,x) :=
  hda_cb hb (ρ * u * τ) τ hx
/-- Boundary $xx$-momentum-weight ODE (`\label{2.15}`) on $[0, \infty)$ for `wedgeWm1`. -/
theorem hasDerivWithinAt_wedgeWm1 (hb : CD2(b)) (γ K τ ρ u : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HD0(fun t ↦ √(1 + (τ * bSl b t) ^ 2) * wedgeWm1 τ ρ u b t,(ρ * u ^ 2 + eP(γ,K,τ,ρ,u)) *
      (τ * bSl b x) - τ * bSl b x * wedgeWallPressure γ K τ ρ u b x,x) := by
  have hb1 := of21(hb); set q : ℝ → ℝ := fun t ↦ qW(τ,b,t); have hqx : 0 < q x := by positivity
  have hsx : 0 < √(q x) := Real.sqrt_pos.mpr hqx
  have hd_q : HD0(q,2 * τ ^ 2 * bSl b x * bCurv b x,x) := by simpa [q] using
    ((((hasDerivWithinAt_bSlope hb hx).pow 2).const_mul (τ ^ 2)).const_add 1).congr_deriv (by ring)
  have hd_s := ((Real.hasDerivAt_sqrt hqx.ne').comp_hasDerivWithinAt x hd_q).congr_deriv
    (show 1 / (2 * √(q x)) * (2 * τ ^ 2 * bSl b x * bCurv b x) =
      τ ^ 2 * bSl b x * bCurv b x / √(q x) by field_simp [hsx.ne'])
  have hfn (t : ℝ) : √(1 + (τ * bSl b t) ^ 2) * wedgeWm1 τ ρ u b t =
      ρ * u ^ 2 * τ * (wH(τ,b,t) / √(q t)) := by
    have hqt : 0 < q t := by dsimp only [q]; positivity
    rw [wedgeWm1, mul_pow]; change √(q t) * (_ / q t) = _
    field_simp [(Real.sqrt_pos.mpr hqt).ne', hqt.ne']; rw [Real.sq_sqrt hqt.le]; ring
  refine ((((hasDerivWithinAt_wedgeH hb1 τ hx).div hd_s hsx.ne').const_mul (ρ * u ^ 2 * τ)).congr
    (fun t _ ↦ hfn t) (hfn x)).congr_deriv ?_
  rw [wedgeWallPressure, show qW(τ,b,x) ^ ((3 : ℝ) / 2) = q x * √(q x) from rpow_three_halves hqx]
  change ρ * u ^ 2 * τ * ((bSl b x / √(q x) * √(q x) -
    wH(τ,b,x) * (τ ^ 2 * bSl b x * bCurv b x / √(q x))) / √(q x) ^ 2) = _
  rw [Real.sq_sqrt hqx.le]; field_simp [hsx.ne', hqx.ne']; dsimp only [q]; ring
/-- Boundary $yx$-momentum-weight ODE (`\label{2.16}`) on $[0, \infty)$ for `wedgeWm2`. -/
theorem hasDerivWithinAt_wedgeWm2 (hb : CD2(b)) (γ K τ ρ u : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HD0(fun t ↦ √(1 + (τ * bSl b t) ^ 2) * wedgeWm2 τ ρ u b t,-eP(γ,K,τ,ρ,u) +
      wedgeWallPressure γ K τ ρ u b x,x) := by
  have hfn (t : ℝ) : √(1 + (τ * bSl b t) ^ 2) * wedgeWm2 τ ρ u b t =
      (τ * bSl b t) * (√(1 + (τ * bSl b t) ^ 2) * wedgeWm1 τ ρ u b t) := by
    rw [wedgeWm2, wedgeWn1, wedgeWm1]; ring
  refine ((((hasDerivWithinAt_bSlope hb hx).const_mul τ).mul
    (hasDerivWithinAt_wedgeWm1 hb γ K τ ρ u hx)).congr (fun t _ ↦ hfn t) (hfn x)).congr_deriv ?_
  have hqx : 0 < qW(τ,b,x) := by positivity
  rw [wedgeWm1, mul_pow, wedgeWallPressure, rpow_three_halves hqx]
  field_simp [hqx.ne', (Real.sqrt_pos.mpr hqx).ne']; rw [Real.sq_sqrt hqx.le]; ring
/-- Boundary enthalpy-weight ODE (`\label{2.17}`) on $[0, \infty)$ for `wedgeWm3`. -/
theorem hasDerivWithinAt_wedgeWm3 (hb : CD1(b)) (γ K τ ρ u : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HD0(fun t ↦ √(1 + (τ * bSl b t) ^ 2) * wedgeWm3 γ K τ ρ u b t,
      ρ * u * eH(γ,K,τ,u) * τ * bSl b x,x) := hda_cb hb (ρ * u * eH(γ,K,τ,u) * τ) τ hx
/-- Explicit Radon-measure-solution verification (`IsWedgeEulerRadonSolutionWith`, `\label{th 2.1}`)
for steady compressible Euler flow past a curved wedge. -/
theorem thm_wedge_euler_solutionWith (hγ : 1 < γ) (hK : 0 < K) (hτ : 0 < τ) (hρ : 0 < ρ)
    (hu : 0 < u) (hb : CD2(b)) (hb0 : b 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl b x)
    (hexist : ∀ x ≥ 0, 0 < qW(τ,b,x) ^ ((3 : ℝ) / 2) / (γ * K ^ 2) +
      bCurv b x * wH(τ,b,x) + bSl b x ^ 2 * sW(τ,b,x)) :
    let hb1 := of21(hb); IsWedgeEulerRadonSolutionWith γ K τ ρ u b hb1 (wedgeEulerVarrho τ ρ b)
      (wedgeEulerWp γ K τ ρ u b) (wedgeEulerM0 τ ρ u hb1) (wedgeEulerM1 τ ρ u hb1)
      (wedgeEulerM2 τ ρ u hb1) (wedgeEulerM3 γ K τ ρ u hb1) (wedgeEulerN0 τ ρ u hb1)
      (wedgeEulerN1 τ ρ u hb1) (wedgeEulerN2 τ ρ u hb1) (wedgeEulerN3 γ K τ ρ u hb1)
      (wedgeWallPressure γ K τ ρ u b)
      ((continuousOn_wedgeWallPressure hb γ K τ ρ u).locallyIntegrableOn measurableSet_Ici)
      (wedgeEulerU τ u b) (wedgeEulerV τ u b) (wedgeEulerE γ K τ u b) := by
  intro hb1; let g : ℝ → ℝ := fun x ↦ τ * b x; have hg := mCD1(hb1,τ)
  have hgd : ∀ x ≥ 0, bSl g x = τ * bSl b x := fun _ hx ↦ derivWithin_const_mul_Ici hb1 τ hx
  have hsc (w : ℝ → ℝ) (t : ℝ) (ht : t ∈ Ici (0 : ℝ)) :
      √(1 + (τ * bSl b t) ^ 2) * w t = sH(g,t) * w t := by rw [hgd t ht]
  have hm0 : ∀ x ≥ 0, wedgeWrho τ ρ b x * wedgeBoundaryU τ u b x = wedgeWm0 τ ρ u b x :=
    fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hxp; · simp [wedgeWm0, hb0]
      rw [wedgeWm0, wrho_pos _ _ _ hxp, bu_pos _ _ _ hxp]; field_simp [(b_pos hb1 hb0 hp hxp).ne',
        (wedgeH_pos hb1 hp τ hxp).ne', (Real.sqrt_pos.mpr (by positivity : 0 < qW(τ,b,x))).ne']
  have hm1 : ∀ x ≥ 0, wedgeWrho τ ρ b x * (wedgeBoundaryU τ u b x * wedgeBoundaryU τ u b x) =
      wedgeWm1 τ ρ u b x := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hxp; · simp [wedgeWm1]
    have hq : 0 < qW(τ,b,x) := by positivity
    rw [wedgeWm1, wrho_pos _ _ _ hxp, bu_pos _ _ _ hxp]; field_simp [(b_pos hb1 hb0 hp hxp).ne',
      (wedgeH_pos hb1 hp τ hxp).ne', (Real.sqrt_pos.mpr hq).ne', hq.ne']; rw [Real.sq_sqrt hq.le]
  have hpkg := epi_pkg (u := wedgeEulerU τ u b) (v := wedgeEulerV τ u b)
    (E := wedgeEulerE γ K τ u b) (c_u := u) (c_0 := u) (c_E := eH(γ,K,τ,u)) (P := eulerPressure2D γ)
    hg (by simp [hb0]) (fun _ hx ↦ mul_nonneg hτ.le (b_nonneg hb1 hb0 (fun t ht ↦ (hp t ht).le) hx))
    hρ (by rw [oncomingPressure_def]; positivity) (continuousOn_wedgeWrho hb1 hb0 hp τ ρ)
    (fun x hx ↦ by rcases eq_or_lt_of_le hx with rfl | hxp; · simp
                   exact wrho_pos _ _ _ hxp ▸ div_nonneg (by positivity)
                     (wedgeH_pos hb1 hp τ hxp).le)
    (by simp) (continuousOn_wedgeBoundaryU hb1 hb0 hp τ u)
    (continuousOn_wedgeBoundaryU hb1 hb0 hp τ u) (continuousOn_wedgeWallPressure hb γ K τ ρ u)
    (continuousOn_wedgeNormal_fst hb1 τ) (continuousOn_wedgeNormal_snd hb1 τ) (fun _ ↦ rfl)
    (fun p ↦ congrFun (indicator_congr fun q hq ↦ by rw [wedgeBoundaryV, hgd q.1 hq.1]) p)
    (fun _ ↦ rfl) (fun _ hx ↦ wedgeNormal_eq_epigraphNormal hb1 hx)
    (fun x hx ↦ ((hasDerivWithinAt_wedgeWm0 hb1 τ ρ u hx.le).congr (fun t ht ↦ by
      rw [hsc _ t ht, ← hm0 t ht]) (by rw [hsc _ x hx.le, ← hm0 x hx.le])).congr_deriv
      (by rw [hgd x hx.le]; ring))
    (fun x hx ↦ ((hasDerivWithinAt_wedgeWm1 hb γ K τ ρ u hx.le).congr (fun t ht ↦ by
      rw [hsc _ t ht, ← hm1 t ht]) (by rw [hsc _ x hx.le, ← hm1 x hx.le])).congr_deriv
      (by rw [hgd x hx.le, sq]))
    (fun x hx ↦ (hasDerivWithinAt_wedgeWm2 hb γ K τ ρ u hx.le).congr
      (fun t ht ↦ by rw [hsc _ t ht, hgd t ht, hm1 t ht, wedgeWm2, wedgeWn1, wedgeWm1]; ring)
      (by rw [hsc _ x hx.le, hgd x hx.le, hm1 x hx.le, wedgeWm2, wedgeWn1, wedgeWm1]; ring))
    (eulerPressure2D_oncoming (by linarith) hγ.ne' hK.ne' τ ρ u)
    (fun _ _ _ ↦ by simp [eulerPressure2D_def])
  dsimp only at hpkg
  rw [eC(hg,_,wedgeWm0 τ ρ u b,wCD(hb1,cMul(hb1.continuousOn),τ),hm0),
    eC(hg,_,wedgeWm1 τ ρ u b,qCD(hb1,cMul(cWH(hb1,τ)),τ),hm1),
    eC(hg,_,wedgeWn1 τ ρ u b,qCD(hb1,cMul(cBSl(hb1)).mul (cWH(hb1,τ)),τ),
      fun x hx ↦ by rw [hgd x hx, hm1 x hx, wedgeWn1, wedgeWm1]; ring),
    eC(hg,_,wedgeWm3 γ K τ ρ u b,wCD(hb1,cMul(hb1.continuousOn),τ),
      fun x hx ↦ by rw [hm0 x hx, wedgeWm3, wedgeWm0]; ring),
    eC(hg,_,wedgeWn0 τ ρ u b,wCD(hb1,cMul(hb1.continuousOn).mul (cBSl(hb1)),τ),
      fun x hx ↦ by rw [hgd x hx, hm0 x hx, wedgeWn0, wedgeWm0]; ring),
    eC(hg,_,wedgeWn2 τ ρ u b,qCD(hb1,cMul((cBSl(hb1)).fun_pow 2).mul (cWH(hb1,τ)),τ),
      fun x hx ↦ by rw [hgd x hx, hm1 x hx, wedgeWn2, wedgeWm1]; ring),
    eC(hg,_,wedgeWn3 γ K τ ρ u b,wCD(hb1,cMul(hb1.continuousOn).mul (cBSl(hb1)),τ),
      fun x hx ↦ by rw [hgd x hx, hm0 x hx, wedgeWn3, wedgeWm0]; ring),
    show ρ * (u * u) = ρ * u ^ 2 by ring,
    show ρ * (eH(γ,K,τ,u) * u) = ρ * u * eH(γ,K,τ,u) by ring] at hpkg
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hpkg
  refine ⟨h1, h2, h3, h4, fun x hx ↦ (wedgeWallPressure_pos hγ hK hτ hρ hu hexist hx).le,
    h5, h6, h7, h8, fun A hAm hA1 hA2 ↦ ⟨h9 A hAm hA1 hA2, fun U hUo _ hUp φ hφ hφc _ hφU ↦ ?_⟩⟩
  have heq := epigraph_entropy_integral_zero (w_ρ := wedgeWrho τ ρ b) (c_ρ := ρ)
    (c_p := eP(γ,K,τ,ρ,u)) (γ := γ) (c_v := u) (u := wedgeEulerU τ u b) (v := wedgeEulerV τ u b)
    hg (by simp [hb0])
    (fun _ hx ↦ mul_nonneg hτ.le (b_nonneg hb1 hb0 (fun t ht ↦ (hp t ht).le) hx))
    (liIci (continuousOn_wedgeWrho hb1 hb0 hp τ ρ)) hρ (by rw [oncomingPressure_def]; positivity)
    (fun p hpΩ ↦ by
      have hpΩ' : p ∈ wDom(τ,b) := by rw [wedgeDomain_def]; exact hpΩ
      have hpΓ : p ∉ wBdy(τ,b) := by
        rw [wedgeBoundary_def]
        exact disjoint_left.mp (disjoint_epigraphDomain_epigraphBoundary g) hpΩ
      simp [wedgeEulerU, hpΩ', hpΓ])
    (fun p hpΩ ↦ by
      have hpΓ : p ∉ wBdy(τ,b) := by
        rw [wedgeBoundary_def]
        exact disjoint_left.mp (disjoint_epigraphDomain_epigraphBoundary g) hpΩ
      simp [wedgeEulerV, hpΓ])
    hUo (by simpa only [wedgeEulerVarrho, wedgeEulerWp, wedgeDomain_def, g] using hUp) hφ hφc hφU
  simpa only [wedgeEulerVarrho, wedgeEulerWp, wedgeDomain_def, g] using heq.le
/-- Explicit Radon measure solution (`\label{th 2.1}`) to the 2D steady Euler wedge problem. -/
theorem thm_wedge_euler_solution (hγ : 1 < γ) (hK : 0 < K) (hτ : 0 < τ) (hρ : 0 < ρ) (hu : 0 < u)
    (hb : CD2(b)) (hb0 : b 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl b x)
    (hexist : ∀ x ≥ 0, 0 < qW(τ,b,x) ^ ((3 : ℝ) / 2) / (γ * K ^ 2) +
      bCurv b x * wH(τ,b,x) + bSl b x ^ 2 * sW(τ,b,x)) :
    IsWedgeEulerRadonSolution γ K τ ρ u b of21(hb)
      (wedgeEulerVarrho τ ρ b) (wedgeEulerU τ u b) (wedgeEulerV τ u b) (wedgeEulerE γ K τ u b) :=
  ⟨_, inferInstance, _, _, _, _, _, _, _, _, _, _,
    thm_wedge_euler_solutionWith hγ hK hτ hρ hu hb hb0 hp hexist⟩
end WedgeEulerProps
/-! ### 3. Hypersonic small-disturbance (HSD) Radon measure solution past a curved wedge -/
/-- Curved-wedge HSD curvature integral $\int_0^{\bar{x}} b(t) b'(t) b''(t)\,\mathrm{d}t$. -/
def wedgeHSDIntegral (b : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, b t * bSl b t * bCurv b t
local notation:max "hI(" b "," x ")" => wedgeHSDIntegral b x
theorem wedgeHSDIntegral_def (b : ℝ → ℝ) (x : ℝ) :
    hI(b,x) = ∫ t in (0 : ℝ)..x, b t * bSl b t * bCurv b t := rfl
@[simp, grind =] theorem wedgeHSDIntegral_zero (b : ℝ → ℝ) : hI(b,0) = 0 := by
  simp [wedgeHSDIntegral_def]
/-- Continuity of `wedgeHSDIntegral b` on $[0, \infty)$ when $b$ is $C^2$. -/
theorem continuousOn_wedgeHSDIntegral {b : ℝ → ℝ} (hb : CD2(b)) : C0(wedgeHSDIntegral b) :=
  continuousOn_intervalIntegral_Ici
    ((of21(hb).continuousOn.mul (cBSl(of21(hb)))).mul (continuousOn_bCurv hb))
private lemma hda_hsdI {b : ℝ → ℝ} (hb : CD2(b)) {x : ℝ} (hx : 0 ≤ x) :
    HD0(wedgeHSDIntegral b,b x * bSl b x * bCurv b x,x) := hasDerivWithinAt_intervalIntegral_Ici
  ((of21(hb).continuousOn.mul (cBSl(of21(hb)))).mul (continuousOn_bCurv hb)) hx
section WedgeHSDDefs
variable (γ K : ℝ) (b : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ) {f : ℝ → ℝ}
/-- Boundary mass weight $\bar{w}_m^0(\bar{x})$ for curved-wedge HSD flow. -/
def wedgeHSDWm0 : ℝ := b x / sH(b,x)
/-- Boundary transverse mass-flux weight $\bar{w}_n^0(\bar{x})$ for HSD flow. -/
def wedgeHSDWn0 : ℝ := b x * bSl b x / sH(b,x)
/-- Boundary axial momentum-flux weight $\bar{w}_m^1(\bar{x})$ for HSD flow. -/
def wedgeHSDWm1 : ℝ := (-b x * bSl b x ^ 2 + hI(b,x)) / sH(b,x)
/-- Boundary transverse axial-momentum-flux weight $\bar{w}_n^1(\bar{x})$ for HSD flow. -/
def wedgeHSDWn1 : ℝ := (-b x * bSl b x ^ 3 + bSl b x * hI(b,x)) / sH(b,x)
/-- Boundary axial transverse-momentum-flux weight $\bar{w}_m^2(\bar{x})$ for HSD flow. -/
def wedgeHSDWm2 : ℝ := wedgeHSDWn0 b x
/-- Boundary transverse momentum-flux weight $\bar{w}_n^2(\bar{x})$ for HSD flow. -/
def wedgeHSDWn2 : ℝ := b x * bSl b x ^ 2 / sH(b,x)
/-- Boundary axial enthalpy-flux weight $\bar{w}_m^3(\bar{x})$ for HSD flow. -/
def wedgeHSDWm3 : ℝ := sE(γ,K) * b x / sH(b,x)
/-- Boundary transverse enthalpy-flux weight $\bar{w}_n^3(\bar{x})$ for HSD flow. -/
def wedgeHSDWn3 : ℝ := sE(γ,K) * b x * bSl b x / sH(b,x)
/-- Scaled Newtonian–Busemann wall-pressure weight $\bar{w}_p(\bar{x})$. -/
def wedgeHSDWallPressure : ℝ := sP(γ,K) + bSl b x ^ 2 + b x * bCurv b x
/-- Boundary axial perturbation velocity $\bar{u}|_{\Gamma'}(\bar{x})$ for HSD flow. -/
def wedgeHSDBoundaryU : ℝ := if x ≤ 0 then -(bSl b 0 ^ 2) else -(bSl b x ^ 2) + hI(b,x) / b x
/-- Explicit axial velocity field $\bar{u}$ of the curved-wedge HSD solution. -/
def wedgeHSDU : ℝ := ind(sBdy(b),fun q ↦ wedgeHSDBoundaryU b q.1,p)
/-- Explicit transverse velocity field $\bar{v}$ of the curved-wedge HSD solution. -/
def wedgeHSDV : ℝ := ind(sBdy(b),fun q ↦ bSl b q.1,p)
/-- Explicit enthalpy perturbation field $\bar{E}$ of the curved-wedge HSD solution. -/
def wedgeHSDE : ℝ := ind(sDom(b) ∪ sBdy(b),fun _ ↦ sE(γ,K),p)
/-- Explicit nonnegative mass Radon measure $\bar{\varrho}$ for curved-wedge HSD. -/
def wedgeHSDVarrho : Measure (ℝ × ℝ) := vR(sDom(b)) + ngD(b,wedgeHSDWm0 b)
/-- Explicit nonnegative pressure Radon measure $\bar{\wp}$ for curved-wedge HSD. -/
def wedgeHSDWp : Measure (ℝ × ℝ) := ofR(sP(γ,K)) • vR(sDom(b))
/-- `wedgeHSDWp` is finite on compact subsets of $\mathbb{R}^2$. -/
instance instIsFiniteMeasureOnCompactsWedgeHSDWp : IsFiniteMeasureOnCompacts (wedgeHSDWp γ K b) :=
  IsFiniteMeasureOnCompacts.smul _ ENNReal.ofReal_ne_top
/-- Signed mass-flux measure $\bar{m}^0$ for the curved-wedge HSD problem. -/
def wedgeHSDM0 (hf : CD1(f)) : SF := oV(sDom(f)) + eD(hf,wedgeHSDWm0 f,sCD(hf,hf.continuousOn))
/-- Signed transverse mass-flux measure $\bar{n}^0$ for the curved-wedge HSD problem. -/
def wedgeHSDN0 (hf : CD1(f)) : SF := eD(hf,wedgeHSDWn0 f,sCD(hf,hf.continuousOn.mul (cBSl(hf))))
/-- Signed axial momentum-flux measure $\bar{m}^1$ for the curved-wedge HSD problem. -/
def wedgeHSDM1 (hf : CD2(f)) : SF := eD(of21(hf),wedgeHSDWm1 f,sCD(of21(hf),
  (of21(hf).continuousOn.neg.mul ((cBSl(of21(hf))).fun_pow 2)).add
    (continuousOn_wedgeHSDIntegral hf)))
/-- Signed transverse axial-momentum-flux measure $\bar{n}^1$ for curved-wedge HSD. -/
def wedgeHSDN1 (hf : CD2(f)) : SF := eD(of21(hf),wedgeHSDWn1 f,sCD(of21(hf),
  (of21(hf).continuousOn.neg.mul ((cBSl(of21(hf))).fun_pow 3)).add
    ((cBSl(of21(hf))).mul (continuousOn_wedgeHSDIntegral hf))))
/-- Signed axial transverse-momentum-flux measure $\bar{m}^2$ for curved-wedge HSD. -/
def wedgeHSDM2 (hf : CD1(f)) : SF := wedgeHSDN0 hf
/-- Signed transverse momentum-flux measure $\bar{n}^2$ for curved-wedge HSD. -/
def wedgeHSDN2 (hf : CD1(f)) : SF :=
  eD(hf,wedgeHSDWn2 f,sCD(hf,hf.continuousOn.mul ((cBSl(hf)).fun_pow 2)))
/-- Signed axial enthalpy-flux measure $\bar{m}^3$ for curved-wedge HSD. -/
def wedgeHSDM3 (hf : CD1(f)) : SF :=
  sE(γ,K) • oV(sDom(f)) + eD(hf,wedgeHSDWm3 γ K f,sCD(hf,cMul(hf.continuousOn)))
/-- Signed transverse enthalpy-flux measure $\bar{n}^3$ for curved-wedge HSD. -/
def wedgeHSDN3 (hf : CD1(f)) : SF :=
  eD(hf,wedgeHSDWn3 γ K f,sCD(hf,cMul(hf.continuousOn).mul (cBSl(hf))))
@[simp, grind =] theorem wedgeHSDBoundaryU_zero :
    wedgeHSDBoundaryU b 0 = -(bSl b 0 ^ 2) := by simp [wedgeHSDBoundaryU]
end WedgeHSDDefs
private lemma hsd_bu_pos (b : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    wedgeHSDBoundaryU b x = -(bSl b x ^ 2) + hI(b,x) / b x :=
  ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)
section WedgeHSDProps
variable {γ K : ℝ} {b : ℝ → ℝ}
/-- Continuity of `wedgeHSDWallPressure` on $[0, \infty)$ when $b$ is $C^2$. -/
theorem continuousOn_wedgeHSDWallPressure (hb : CD2(b)) (γ K : ℝ) :
    C0(wedgeHSDWallPressure γ K b) := (continuousOn_const.add ((cBSl(of21(hb))).fun_pow 2)).add
  (of21(hb).continuousOn.mul (continuousOn_bCurv hb))
/-- `wedgeHSDVarrho b` is finite on compact subsets of $\mathbb{R}^2$ when $b$ is $C^1$. -/
theorem isFiniteMeasureOnCompacts_wedgeHSDVarrho (hb : CD1(b)) :
    IsFiniteMeasureOnCompacts (wedgeHSDVarrho b) := by
  let _ : IsFiniteMeasureOnCompacts (ngD(b,wedgeHSDWm0 b)) :=
    isFiniteMeasureOnCompacts_nonnegGraphDirac hb (liIci (sCD(hb,hb.continuousOn)))
  refine ⟨fun _ hK ↦ ?_⟩; rw [wedgeHSDVarrho, add_apply]
  exact ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hK.measure_lt_top⟩
/-- Identity $\bar{m}^0 = \bar{\varrho}$ (`wedgeHSDM0 hb = ofMeasure (wedgeHSDVarrho b)`). -/
theorem wedgeHSDM0_eq_ofMeasure_varrho (hb : CD1(b)) (hb0 : b 0 = 0) (hnn : ∀ x ≥ 0, 0 ≤ bSl b x) :
    have _ := isFiniteMeasureOnCompacts_wedgeHSDVarrho hb
    wedgeHSDM0 hb = ofMeasure (wedgeHSDVarrho b) := by
  intro _; have hw := liIci (sCD(hb,hb.continuousOn))
  have _ : IsFiniteMeasureOnCompacts (ngD(b,wedgeHSDWm0 b)) :=
    isFiniteMeasureOnCompacts_nonnegGraphDirac hb hw
  have _ : IsFiniteMeasureOnCompacts (vR(sDom(b)) + ngD(b,wedgeHSDWm0 b)) :=
    isFiniteMeasureOnCompacts_wedgeHSDVarrho hb
  change oV(sDom(b)) + weightedGraphDirac b _ hb hw = ofMeasure (vR(sDom(b)) + ngD(b,wedgeHSDWm0 b))
  rw [ofMeasure_add]; congr 1; refine LocallyFiniteSignedMeasure.ext rfl ?_
  rw [weightedGraphDirac_def, negPart_withDensity, negPart_ofMeasure]
  exact (withDensity_eq_zero_iff (locallyIntegrable_fst_graphArcMeasure hb hw
    |>.aestronglyMeasurable.aemeasurable.neg).ennreal_ofReal).mpr <|
      (ae_mem_epigraphBoundary_graphArcMeasure hb.continuousOn).mono fun p hp ↦
        ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (div_nonneg (b_nonneg hb hb0 hnn hp.1)
          (Real.sqrt_nonneg _)))
/-- Right-hand limit $\lim_{\bar{x} \to 0^+} \bar{u}|_{\Gamma'}(\bar{x}) = -b'(0)^2$. -/
theorem tendsto_wedgeHSDBoundaryU_zero (hb : CD2(b)) (hb0 : b 0 = 0) (hp : 0 < bSl b 0) :
    Tendsto (wedgeHSDBoundaryU b) (𝓝[>] 0) (𝓝 (-(bSl b 0 ^ 2))) := by
  have hlim := (tendsto_gt0 ((cBSl(of21(hb))).fun_pow 2).neg).add
    ((tendsto_div_nhdsGT_zero (wedgeHSDIntegral_zero b)
      (by simpa [hb0] using hda_hsdI hb le_rfl)).div (tendsto_b_div0 of21(hb) hb0) hp.ne')
  rw [zero_div, add_zero] at hlim; exact hlim.congr' <|
    eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) ↦ by
      simp only [Pi.neg_apply, Pi.div_apply]; rw [hsd_bu_pos b hx]; field_simp [hx.ne']
/-- Continuity of `wedgeHSDBoundaryU b` on $[0, \infty)$ under $b(0) = 0$ and $b' > 0$. -/
theorem continuousOn_wedgeHSDBoundaryU (hb : CD2(b)) (hb0 : b 0 = 0) (hp : ∀ x ≥ 0, 0 < bSl b x) :
    C0(wedgeHSDBoundaryU b) :=
  cont_Ici_of_gt0 (by simpa using tendsto_wedgeHSDBoundaryU_zero hb hb0 (hp 0 le_rfl))
    ((((cBSl(of21(hb))).fun_pow 2).neg.mono Ioi_subset_Ici_self).add <|
      div_pos_cont (continuousOn_wedgeHSDIntegral hb) of21(hb).continuousOn fun _ hx ↦
        b_pos of21(hb) hb0 hp hx) (fun _ hx ↦ hsd_bu_pos b hx)
/-- HSD slip boundary condition $\bar{v} = b'(\bar{x})$ on $\Gamma'$ for `wedgeHSDV`. -/
theorem isWedgeHSDSlip_wedgeHSD (b : ℝ → ℝ) : IsWedgeHSDSlip b (wedgeHSDV b) :=
  fun _ hp ↦ indicator_of_mem hp _
/-- Boundary mass-weight ODE (`\label{2.44}`) on $[0, \infty)$ for `wedgeHSDWm0`. -/
theorem hasDerivWithinAt_wedgeHSDWm0 (hb : CD1(b)) {x : ℝ} (hx : 0 ≤ x) :
    HD0(fun t ↦ sH(b,t) * wedgeHSDWm0 b t,bSl b x,x) := by
  simpa [wedgeHSDWm0] using hda_cb hb 1 1 hx
/-- Boundary axial momentum-weight ODE (`\label{2.45}`) on $[0, \infty)$ for `wedgeHSDWm1`. -/
theorem hasDerivWithinAt_wedgeHSDWm1 (hb : CD2(b)) (γ K : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HD0(fun t ↦ sH(b,t) * wedgeHSDWm1 b t,
      sP(γ,K) * bSl b x - bSl b x * wedgeHSDWallPressure γ K b x,x) := by
  have hd := (((of21(hb).differentiableOn one_ne_zero x hx).hasDerivWithinAt).neg.mul
    ((hasDerivWithinAt_bSlope hb hx).pow 2)).add (hda_hsdI hb hx)
  have hfn (t : ℝ) : sH(b,t) * wedgeHSDWm1 b t = (-b) t * (bSl b ^ 2) t + hI(b,t) := by
    rw [wedgeHSDWm1]; dsimp only [Pi.neg_apply, Pi.pow_apply]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + bSl b t ^ 2)).ne']
  refine (hd.congr (fun t _ ↦ hfn t) (hfn x)).congr_deriv ?_
  rw [← bSlope_def, wedgeHSDWallPressure]; dsimp only [Pi.neg_apply, Pi.pow_apply]; ring
/-- Boundary transverse momentum-weight ODE (`\label{2.45}`) on $[0, \infty)$ for `wedgeHSDWm2`. -/
theorem hasDerivWithinAt_wedgeHSDWm2 (hb : CD2(b)) (γ K : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HD0(fun t ↦ sH(b,t) * wedgeHSDWm2 b t,-sP(γ,K) + wedgeHSDWallPressure γ K b x,x) := by
  have hfn (t : ℝ) : sH(b,t) * wedgeHSDWm2 b t = b t * bSl b t := by
    rw [wedgeHSDWm2, wedgeHSDWn0]
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + bSl b t ^ 2)).ne']
  refine ((((of21(hb).differentiableOn one_ne_zero x hx).hasDerivWithinAt).mul
    (hasDerivWithinAt_bSlope hb hx)).congr (fun t _ ↦ hfn t) (hfn x)).congr_deriv ?_
  rw [← bSlope_def, wedgeHSDWallPressure]; ring
/-- Boundary enthalpy-weight ODE (`\label{2.44}`) on $[0, \infty)$ for `wedgeHSDWm3`. -/
theorem hasDerivWithinAt_wedgeHSDWm3 (hb : CD1(b)) (γ K : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HD0(fun t ↦ sH(b,t) * wedgeHSDWm3 γ K b t,sE(γ,K) * bSl b x,x) := by
  simpa [wedgeHSDWm3] using hda_cb hb sE(γ,K) 1 hx
/-- Explicit Radon-measure-solution verification (`IsWedgeHSDRadonSolutionWith`, `\label{th2.2}`)
for hypersonic small-disturbance flow past a curved wedge. -/
theorem thm_wedge_hsd_solutionWith (hγ : 1 < γ) (hK : 0 < K) (hb : CD2(b)) (hb0 : b 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl b x) (hexist : ∀ x ≥ 0, 0 < sP(γ,K) + bSl b x ^ 2 + b x * bCurv b x) :
    let hb1 := of21(hb); have _ := isFiniteMeasureOnCompacts_wedgeHSDVarrho hb1
    IsWedgeHSDRadonSolutionWith γ K b hb1 (wedgeHSDVarrho b) (wedgeHSDWp γ K b) (wedgeHSDM0 hb1)
      (wedgeHSDM1 hb) (wedgeHSDM2 hb1) (wedgeHSDM3 γ K hb1) (wedgeHSDN0 hb1) (wedgeHSDN1 hb)
      (wedgeHSDN2 hb1) (wedgeHSDN3 γ K hb1) (wedgeHSDWallPressure γ K b)
      ((continuousOn_wedgeHSDWallPressure hb γ K).locallyIntegrableOn measurableSet_Ici)
      (wedgeHSDU b) (wedgeHSDV b) (wedgeHSDE γ K b) := by
  intro hb1 _; have hnn : ∀ x ≥ 0, 0 ≤ bSl b x := fun x hx ↦ (hp x hx).le
  have hbnn : ∀ x ≥ 0, 0 ≤ b x := fun x hx ↦ b_nonneg hb1 hb0 hnn hx
  have hd := disjoint_epigraphDomain_epigraphBoundary b
  have hm1 : ∀ x ≥ 0, wedgeHSDWm0 b x * (wedgeHSDBoundaryU b x * 1) = wedgeHSDWm1 b x :=
    fun x hx ↦ by
      rcases eq_or_lt_of_le hx with rfl | hxp; · simp [wedgeHSDWm1, wedgeHSDWm0, hb0]
      rw [mul_one, wedgeHSDWm1, wedgeHSDWm0, hsd_bu_pos b hxp]
      field_simp [(b_pos hb1 hb0 hp hxp).ne',
        (Real.sqrt_pos.mpr (by positivity : 0 < 1 + bSl b x ^ 2)).ne']
  have hpkg := epi_pkg (w_ρ := wedgeHSDWm0 b) (u_0 := fun _ ↦ 1) (c_u := 0) (c_0 := 1)
    (c_p := sP(γ,K)) (c_E := sE(γ,K)) (u := wedgeHSDU b) (v := wedgeHSDV b) (E := wedgeHSDE γ K b)
    (P := hsdPressure2D γ) hb1 hb0 hbnn one_pos (by rw [scaledOncomingPressure_def]; positivity)
    (sCD(hb1,hb1.continuousOn)) (fun x hx ↦ div_nonneg (hbnn x hx) (Real.sqrt_nonneg _))
    (by simp [wedgeHSDWm0, hb0]) (continuousOn_wedgeHSDBoundaryU hb hb0 hp) continuousOn_const
    (continuousOn_wedgeHSDWallPressure hb γ K) (continuousOn_wedgeScaledNormal_fst hb1)
    (continuousOn_wedgeScaledNormal_snd hb1) (fun p ↦ by simp [wedgeHSDU, wedgeScaledBoundary_def])
    (fun p ↦ by simp [wedgeHSDV, wedgeScaledBoundary_def]) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun x hx ↦ ((hasDerivWithinAt_wedgeHSDWm0 hb1 hx.le).congr (fun _ _ ↦ by rw [mul_one])
      (by rw [mul_one])).congr_deriv (by ring))
    (fun x hx ↦ ((hasDerivWithinAt_wedgeHSDWm1 hb γ K hx.le).congr (fun t ht ↦ by rw [← hm1 t ht])
      (by rw [← hm1 x hx.le])).congr_deriv (by ring))
    (fun x hx ↦ (hasDerivWithinAt_wedgeHSDWm2 hb γ K hx.le).congr
      (fun _ _ ↦ by rw [wedgeHSDWm2, wedgeHSDWn0, wedgeHSDWm0]; ring)
      (by rw [wedgeHSDWm2, wedgeHSDWn0, wedgeHSDWm0]; ring))
    (hsdPressure2D_oncoming (by linarith) hγ.ne' hK.ne') (fun _ _ _ ↦ by simp)
  dsimp only at hpkg
  rw [eC(hb1,_,wedgeHSDWm0 b,sCD(hb1,hb1.continuousOn),fun _ _ ↦ mul_one _),
    eC(hb1,_,wedgeHSDWm1 b,sCD(hb1,(hb1.continuousOn.neg.mul
      ((cBSl(hb1)).fun_pow 2)).add (continuousOn_wedgeHSDIntegral hb)),hm1),
    eC(hb1,_,wedgeHSDWn0 b,sCD(hb1,hb1.continuousOn.mul (cBSl(hb1))),
      fun _ _ ↦ by rw [wedgeHSDWn0, wedgeHSDWm0]; ring),
    eC(hb1,_,wedgeHSDWm3 γ K b,sCD(hb1,cMul(hb1.continuousOn)),
      fun _ _ ↦ by rw [wedgeHSDWm3, wedgeHSDWm0]; ring),
    eC(hb1,fun x ↦ bSl b x * (wedgeHSDWm0 b x * 1),wedgeHSDWn0 b,
      sCD(hb1,hb1.continuousOn.mul (cBSl(hb1))),fun _ _ ↦ by rw [wedgeHSDWn0, wedgeHSDWm0]; ring),
    eC(hb1,_,wedgeHSDWn1 b,sCD(hb1,(hb1.continuousOn.neg.mul
      ((cBSl(hb1)).fun_pow 3)).add ((cBSl(hb1)).mul (continuousOn_wedgeHSDIntegral hb))),
      fun x hx ↦ by rw [hm1 x hx, wedgeHSDWn1, wedgeHSDWm1]; ring),
    eC(hb1,_,wedgeHSDWn2 b,sCD(hb1,hb1.continuousOn.mul ((cBSl(hb1)).fun_pow 2)),
      fun _ _ ↦ by rw [wedgeHSDWn2, wedgeHSDWm0]; ring),
    eC(hb1,_,wedgeHSDWn3 γ K b,sCD(hb1,cMul(hb1.continuousOn).mul (cBSl(hb1))),
      fun _ _ ↦ by rw [wedgeHSDWn3, wedgeHSDWm0]; ring)] at hpkg
  simp only [ENNReal.ofReal_one, one_mul, mul_one, zero_add, one_smul, zero_smul] at hpkg
  obtain ⟨_, h2, h3, h4, h5, h6, ⟨_, hn0, hm1', hn1, hm2', hn2, hm3', hn3⟩, h8, h9⟩ := hpkg
  rw [mul_ind_one hd (wedgeHSDU b) fun _ h ↦ indicator_of_notMem (fun q ↦ h (Or.inr q)) _] at hm1'
  rw [show (fun p ↦ (ind(epigraphDomain b,fun _ ↦ (1 : ℝ),p) +
      ind(epigraphBoundary b,fun _ ↦ 1,p)) * wedgeHSDV b p) = wedgeHSDV b by
        simpa only [mul_comm] using mul_ind_one hd (wedgeHSDV b)
          fun _ h ↦ indicator_of_notMem (fun q ↦ h (Or.inr q)) _] at hm2'
  rw [mul_ind_one hd (wedgeHSDE γ K b) fun _ h ↦ indicator_of_notMem h _] at hm3'
  refine ⟨h2, h3, h4, wedgeHSDM0_eq_ofMeasure_varrho hb1 hb0 hnn, rfl, fun x hx ↦ (hexist x hx).le,
    h5, h6, ⟨hm1', hn0, hm2', hn1, hn2, hm3', hn3⟩, h8,
    fun A hAm hA1 hA2 ↦ ⟨h9 A hAm hA1 hA2, fun U hUo _ hUp φ hφ hφc _ hφU ↦ ?_⟩⟩
  have heq := epigraph_entropy_integral_zero (w_ρ := wedgeHSDWm0 b) (c_ρ := 1) (c_p := sP(γ,K))
    (γ := γ) (c_v := 1) hb1 hb0 hbnn
    (liIci (sCD(hb1,hb1.continuousOn))) one_pos (by rw [scaledOncomingPressure_def]; positivity)
    (u := fun _ ↦ (1 : ℝ)) (v := wedgeHSDV b) (fun _ _ ↦ rfl)
    (fun p hpΩ ↦ by simp [wedgeHSDV, wedgeScaledBoundary_def, disjoint_left.mp hd hpΩ])
    hUo (by simpa only [ENNReal.ofReal_one, one_smul, wedgeHSDVarrho, wedgeHSDWp,
      wedgeScaledDomain_def] using hUp) hφ hφc hφU
  simpa only [ENNReal.ofReal_one, one_smul, one_mul, wedgeHSDVarrho, wedgeHSDWp,
    wedgeScaledDomain_def] using heq.le
/-- Explicit Radon measure solution (`\label{th2.2}`) to the 2D curved-wedge HSD problem. -/
theorem thm_wedge_hsd_solution (hγ : 1 < γ) (hK : 0 < K) (hb : CD2(b)) (hb0 : b 0 = 0)
    (hp : ∀ x ≥ 0, 0 < bSl b x) (hexist : ∀ x ≥ 0, 0 < sP(γ,K) + bSl b x ^ 2 + b x * bCurv b x) :
    IsWedgeHSDRadonSolution γ K b of21(hb)
      (wedgeHSDVarrho b) (wedgeHSDU b) (wedgeHSDV b) (wedgeHSDE γ K b) :=
  ⟨isFiniteMeasureOnCompacts_wedgeHSDVarrho of21(hb), _, inferInstance,
    _, _, _, _, _, _, _, _, _, _, thm_wedge_hsd_solutionWith hγ hK hb hb0 hp hexist⟩
end WedgeHSDProps
section WedgeDefsAPI
variable (g k t r u : ℝ) (f : ℝ → ℝ) (x : ℝ) (p : ℝ × ℝ) (q : ℝ → ℝ) (h1 : CD1(q)) (h2 : CD2(q))
local notation:max "mE(" h "," m "," w ")" => eD(mCD1(h,t),m,w)
local notation:max "wF(" g "," k "," t "," r "," u ")" => r * u * eH(g,k,t,u)
local notation:max "oD" => oV(wDom(t,q))
local notation:max "oS" => oV(sDom(q))
theorem wedgeWm0_def : wedgeWm0 t r u f x = r * u * t * f x / sW(t,f,x) := rfl
theorem wedgeWn0_def : wedgeWn0 t r u f x = r * u * t ^ 2 * f x * bSl f x / sW(t,f,x) := rfl
theorem wedgeWm1_def : wedgeWm1 t r u f x = r * u ^ 2 * t * wH(t,f,x) / qW(t,f,x) := rfl
theorem wedgeWn1_def :
    wedgeWn1 t r u f x = r * u ^ 2 * t ^ 2 * bSl f x * wH(t,f,x) / qW(t,f,x) := rfl
theorem wedgeWm2_def : wedgeWm2 t r u f x = wedgeWn1 t r u f x := rfl
theorem wedgeWn2_def :
    wedgeWn2 t r u f x = r * u ^ 2 * t ^ 3 * bSl f x ^ 2 * wH(t,f,x) / qW(t,f,x) := rfl
theorem wedgeWm3_def : wedgeWm3 g k t r u f x = wF(g,k,t,r,u) * t * f x / sW(t,f,x) := rfl
theorem wedgeWn3_def :
    wedgeWn3 g k t r u f x = wF(g,k,t,r,u) * t ^ 2 * f x * bSl f x / sW(t,f,x) := rfl
theorem wedgeWrho_def : wedgeWrho t r f x = if x ≤ 0 then 0 else r * t * f x ^ 2 / wH(t,f,x) := rfl
theorem wedgeWallPressure_def : wedgeWallPressure g k t r u f x = eP(g,k,t,r,u) +
    (r * u ^ 2 * t ^ 2 * bCurv f x * wH(t,f,x) + r * u ^ 2 * t ^ 2 * bSl f x ^ 2 * sW(t,f,x)) /
      qW(t,f,x) ^ (3 / 2 : ℝ) := rfl
theorem wedgeBoundaryU_def : wedgeBoundaryU t u f x =
    if x ≤ 0 then u / qW(t,f,0) else u * wH(t,f,x) / (f x * sW(t,f,x)) := rfl
theorem wedgeBoundaryV_def : wedgeBoundaryV t u f x = t * bSl f x * wedgeBoundaryU t u f x := rfl
theorem wedgeEulerU_def : wedgeEulerU t u f p =
    ind(wDom(t,f),fun _ ↦ u,p) + ind(wBdy(t,f),fun y ↦ wedgeBoundaryU t u f y.1,p) := rfl
theorem wedgeEulerV_def :
    wedgeEulerV t u f p = ind(wBdy(t,f),fun y ↦ wedgeBoundaryV t u f y.1,p) := rfl
theorem wedgeEulerE_def :
    wedgeEulerE g k t u f p = ind(wDom(t,f) ∪ wBdy(t,f),fun _ ↦ eH(g,k,t,u),p) := rfl
theorem wedgeEulerVarrho_def :
    wedgeEulerVarrho t r f = ofR(r) • vR(wDom(t,f)) + ngD(fun x ↦ t * f x,wedgeWrho t r f) := rfl
theorem wedgeEulerWp_def : wedgeEulerWp g k t r u f = ofR(eP(g,k,t,r,u)) • vR(wDom(t,f)) := rfl
theorem wedgeEulerM0_def (w) :
    wedgeEulerM0 t r u h1 = (r * u) • oD + mE(h1,wedgeWm0 t r u q,w) := rfl
theorem wedgeEulerN0_def (w) : wedgeEulerN0 t r u h1 = mE(h1,wedgeWn0 t r u q,w) := rfl
theorem wedgeEulerM1_def (w) :
    wedgeEulerM1 t r u h1 = (r * u ^ 2) • oD + mE(h1,wedgeWm1 t r u q,w) := rfl
theorem wedgeEulerN1_def (w) : wedgeEulerN1 t r u h1 = mE(h1,wedgeWn1 t r u q,w) := rfl
theorem wedgeEulerM2_def : wedgeEulerM2 t r u h1 = wedgeEulerN1 t r u h1 := rfl
theorem wedgeEulerN2_def (w) : wedgeEulerN2 t r u h1 = mE(h1,wedgeWn2 t r u q,w) := rfl
theorem wedgeEulerM3_def (w) :
    wedgeEulerM3 g k t r u h1 = wF(g,k,t,r,u) • oD + mE(h1,wedgeWm3 g k t r u q,w) := rfl
theorem wedgeEulerN3_def (w) : wedgeEulerN3 g k t r u h1 = mE(h1,wedgeWn3 g k t r u q,w) := rfl
theorem wedgeHSDWm0_def : wedgeHSDWm0 f x = f x / sH(f,x) := rfl
theorem wedgeHSDWn0_def : wedgeHSDWn0 f x = f x * bSl f x / sH(f,x) := rfl
theorem wedgeHSDWm1_def : wedgeHSDWm1 f x = (-f x * bSl f x ^ 2 + hI(f,x)) / sH(f,x) := rfl
theorem wedgeHSDWn1_def :
    wedgeHSDWn1 f x = (-f x * bSl f x ^ 3 + bSl f x * hI(f,x)) / sH(f,x) := rfl
theorem wedgeHSDWm2_def : wedgeHSDWm2 f x = wedgeHSDWn0 f x := rfl
theorem wedgeHSDWn2_def : wedgeHSDWn2 f x = f x * bSl f x ^ 2 / sH(f,x) := rfl
theorem wedgeHSDWm3_def : wedgeHSDWm3 g k f x = sE(g,k) * f x / sH(f,x) := rfl
theorem wedgeHSDWn3_def : wedgeHSDWn3 g k f x = sE(g,k) * f x * bSl f x / sH(f,x) := rfl
theorem wedgeHSDWallPressure_def :
    wedgeHSDWallPressure g k f x = sP(g,k) + bSl f x ^ 2 + f x * bCurv f x := rfl
theorem wedgeHSDBoundaryU_def :
    wedgeHSDBoundaryU f x = if x ≤ 0 then -(bSl f 0 ^ 2) else -(bSl f x ^ 2) + hI(f,x) / f x := rfl
theorem wedgeHSDU_def : wedgeHSDU f p = ind(sBdy(f),fun y ↦ wedgeHSDBoundaryU f y.1,p) := rfl
theorem wedgeHSDV_def : wedgeHSDV f p = ind(sBdy(f),fun y ↦ bSl f y.1,p) := rfl
theorem wedgeHSDE_def : wedgeHSDE g k f p = ind(sDom(f) ∪ sBdy(f),fun _ ↦ sE(g,k),p) := rfl
theorem wedgeHSDVarrho_def : wedgeHSDVarrho f = vR(sDom(f)) + ngD(f,wedgeHSDWm0 f) := rfl
theorem wedgeHSDWp_def : wedgeHSDWp g k f = ofR(sP(g,k)) • vR(sDom(f)) := rfl
theorem wedgeHSDM0_def (w) : wedgeHSDM0 h1 = oS + eD(h1,wedgeHSDWm0 q,w) := rfl
theorem wedgeHSDN0_def (w) : wedgeHSDN0 h1 = eD(h1,wedgeHSDWn0 q,w) := rfl
theorem wedgeHSDM1_def (w) : wedgeHSDM1 h2 = eD(of21(h2),wedgeHSDWm1 q,w) := rfl
theorem wedgeHSDN1_def (w) : wedgeHSDN1 h2 = eD(of21(h2),wedgeHSDWn1 q,w) := rfl
theorem wedgeHSDM2_def : wedgeHSDM2 h1 = wedgeHSDN0 h1 := rfl
theorem wedgeHSDN2_def (w) : wedgeHSDN2 h1 = eD(h1,wedgeHSDWn2 q,w) := rfl
theorem wedgeHSDM3_def (w) : wedgeHSDM3 g k h1 = sE(g,k) • oS + eD(h1,wedgeHSDWm3 g k q,w) := rfl
theorem wedgeHSDN3_def (w) : wedgeHSDN3 g k h1 = eD(h1,wedgeHSDWn3 g k q,w) := rfl
end WedgeDefsAPI
end Papers.arxiv_2508_16909
end
