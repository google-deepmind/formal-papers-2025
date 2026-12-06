module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nico Tauchnitz, "Optimal control problems
   with free right end point", arXiv:2503.07134, https://arxiv.org/abs/2503.07134. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2503_07134.StandardArrow

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2503_07134.LinearHalfLineODE

/-!
# Section 1.7: The Capitalism Game (Noncooperative Nash Equilibrium, Collusion, and Erratum)

Formalization of Section 1.7 (`1-7-Kapitalismusspiel.tex:49-206`) of Nico Tauchnitz's monograph
*Optimal control problems with free right end point* (`arXiv:2503.07134v1`) under standard Lean
axioms: the noncooperative differential game (`capGameProblem`, Nash equilibrium via
`differential_game_nash_pmp` and `arrow_sufficient_condition_global`), the cooperative joint
problem (`capCoopProblem`, global optimality, `J_W + J_C < J_coop`), and the refutation of the
`1-7-Kapitalismusspiel.tex:185` terminal-control erratum (`w_*(t) = b` and `0 ∈ [T - 1, T]` vs
true `w_*(t) = 0` on `[T - 1, T]`).
-/

public section
namespace Papers.arxiv_2503_07134
open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Private Helpers -/

private lemma pc_const (a b c : ℝ) : IsPiecewiseContinuousOn (fun _ : ℝ ↦ c) a b :=
  isPiecewiseContinuousOn_of_continuousOn continuousOn_const
private lemma pc1_const (a b c : ℝ) : TauCeti.IsPiecewiseC1On (fun _ : ℝ ↦ c) a b :=
  TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const
private lemma pc_of_pc1 {a b : ℝ} {f : ℝ → ℝ} (hab : a ≤ b)
    (hf : TauCeti.IsPiecewiseC1On f a b) : IsPiecewiseContinuousOn f a b :=
  isPiecewiseContinuousOn_of_continuousOn (uIcc_of_le hab ▸ hf.continuousOn)
private lemma pc_ite_const {a m b c₁ c₂ : ℝ} (hm : m ∈ Ioo a b) :
    IsPiecewiseContinuousOn (fun t ↦ if t < m then c₁ else c₂) a b :=
  (pc_const a b c₁).piecewise_lt (pc_const a b c₂) hm
private lemma pc_mul_pc1_int {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hf : IsPiecewiseContinuousOn f a b) (hg : TauCeti.IsPiecewiseC1On g a b) :
    IntervalIntegrable (fun t ↦ f t * g t) volume a b :=
  (hf.prodMk (pc_of_pc1 hab hg)).comp_continuous continuous_mul |>.intervalIntegrable hab
private lemma integral_split_m {a m b : ℝ} {g : ℝ → ℝ} (hg : IntervalIntegrable g volume a b)
    (hm : m ∈ Icc a b) : (∫ t in a..m, g t) + ∫ t in m..b, g t = ∫ t in a..b, g t :=
  intervalIntegral.integral_add_adjacent_intervals
    (hg.mono_set (uIcc_subset_uIcc left_mem_uIcc (mem_uIcc.mpr (.inl hm))))
    (hg.mono_set (uIcc_subset_uIcc (mem_uIcc.mpr (.inl hm)) right_mem_uIcc))
private lemma fderiv_mul_eq {c : ℝ} {f : ℝ → ℝ} (hf : ∀ y, f y = c * y) (x : ℝ) :
    fderiv ℝ f x = c • ContinuousLinearMap.id ℝ ℝ := ContinuousLinearMap.ext_ring (by
  rw [(((hasDerivAt_id' x).const_mul c).congr_of_eventuallyEq (Eventually.of_forall hf)
    |>.congr_deriv (mul_one c)).hasFDerivAt.fderiv]; simp)
private lemma exp_piecewise_ge {K₀ m T r : ℝ} (hK₀ : 0 ≤ K₀) (hm : 0 ≤ m) (hr : 0 ≤ r)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    K₀ ≤ if t < m then K₀ * Real.exp (r * t) else K₀ * Real.exp (r * m) := by
  split_ifs
  · exact le_mul_of_one_le_right hK₀ (Real.one_le_exp (mul_nonneg hr ht.1))
  · exact le_mul_of_one_le_right hK₀ (Real.one_le_exp (mul_nonneg hr hm))
private lemma grad_lin_pontryagin {X : Type*} {P : StandardControlProblem ℝ X} {t y p₀ a b : ℝ}
    {u : X} (hf : ∀ z, P.f t z u = -(a * z)) (hφ : ∀ z, P.φ t z u = b * z) :
    -gradient (fun z ↦ standardPontryagin P.φ P.f t z u p₀) y = -(p₀ * b + a) := by
  rw [show (fun z ↦ standardPontryagin P.φ P.f t z u p₀) = fun z ↦ (p₀ * b + a) * z from by
    ext z; simp [standardPontryagin_apply, hf, hφ]; ring]
  simpa using congrArg Neg.neg ((hasDerivAt_id' y).const_mul (p₀ * b + a)).hasGradientAt.gradient
private lemma pc1_pwDeriv_ite_lt {a m b : ℝ} {g₁ g₂ g₁' g₂' : ℝ → ℝ} (hm : m ∈ Ioo a b)
    (h₁ : ContDiffOn ℝ 1 g₁ (uIcc a m)) (h₂ : ContDiffOn ℝ 1 g₂ (uIcc m b)) (hjoin : g₁ m = g₂ m)
    (hd₁ : ∀ t, HasDerivAt g₁ (g₁' t) t) (hd₂ : ∀ t, HasDerivAt g₂ (g₂' t) t) :
    TauCeti.IsPiecewiseC1On (fun t ↦ if t < m then g₁ t else g₂ t) a b ∧ ∀ t ∈ Icc a b,
      pwDeriv (fun s ↦ if s < m then g₁ s else g₂ s) b t = if t < m then g₁' t else g₂' t := by
  refine ⟨((TauCeti.IsPiecewiseC1On.of_contDiffOn h₁).if_le (TauCeti.IsPiecewiseC1On.of_contDiffOn
    h₂) hm.1.le hm.2.le hjoin).congr fun t _ ↦ ?_, fun t ht ↦ ?_⟩
  · rcases lt_trichotomy t m with h | rfl | h <;>
      [simp [h, h.le]; simp [hjoin]; simp [h.not_gt, h.not_ge]]
  · by_cases hlt : t < m
    · rw [ite_eq_left hlt, pwDeriv_of_lt (hlt.trans hm.2)]
      exact ((hd₁ t).hasDerivWithinAt.congr_of_eventuallyEq (Eventually.mono (nhdsWithin_le_nhds
        (Iio_mem_nhds hlt)) fun _ h ↦ ite_eq_left h) (ite_eq_left hlt)).derivWithin
        (uniqueDiffWithinAt_Ici t)
    · rw [ite_eq_right hlt]; rcases ht.2.eq_or_lt with rfl | htb
      · rw [pwDeriv_of_ge le_rfl]
        exact ((hd₂ t).hasDerivWithinAt.congr_of_eventuallyEq (Eventually.mono (nhdsWithin_le_nhds
          (Ioi_mem_nhds hm.2)) fun _ h ↦ ite_eq_right (not_lt.mpr (le_of_lt h)))
          (ite_eq_right hlt)).derivWithin (uniqueDiffWithinAt_Iic t)
      · rw [pwDeriv_of_lt htb]
        exact ((hd₂ t).hasDerivWithinAt.congr (fun _ hx ↦ ite_eq_right (not_lt.mpr
          ((not_lt.mp hlt).trans (mem_Ici.mp hx)))) (ite_eq_right hlt)).derivWithin
          (uniqueDiffWithinAt_Ici t)
private lemma pc1_pwDeriv_exp_const {T m K₀ r : ℝ} (hm : m ∈ Ioo 0 T) :
    TauCeti.IsPiecewiseC1On (fun t ↦ if t < m then K₀ * Real.exp (r * t)
      else K₀ * Real.exp (r * m)) 0 T ∧ ∀ t ∈ Icc 0 T, pwDeriv (fun s ↦ if s < m then
      K₀ * Real.exp (r * s) else K₀ * Real.exp (r * m)) T t =
      if t < m then r * (K₀ * Real.exp (r * t)) else 0 :=
  pc1_pwDeriv_ite_lt hm (contDiff_const.mul ((Real.contDiff_exp (n := 1)).comp
    (contDiff_const.mul contDiff_id))).contDiffOn contDiffOn_const rfl (fun s ↦
    ((((hasDerivAt_id' s).const_mul r).exp).const_mul K₀).congr_deriv (by ring))
    (fun s ↦ hasDerivAt_const s _)
private lemma pwDeriv_exp_const_left {m K₀ r t : ℝ} (ht : t ∈ Icc 0 m) :
    pwDeriv (fun s ↦ if s < m then K₀ * Real.exp (r * s) else K₀ * Real.exp (r * m)) m t =
      r * (K₀ * Real.exp (r * t)) := by
  have hd s : HasDerivAt (fun x ↦ K₀ * Real.exp (r * x)) (r * (K₀ * Real.exp (r * s))) s :=
    ((((hasDerivAt_id' s).const_mul r).exp).const_mul K₀).congr_deriv (by ring)
  have heq : EqOn (fun s ↦ if s < m then K₀ * Real.exp (r * s) else K₀ * Real.exp (r * m))
      (fun s ↦ K₀ * Real.exp (r * s)) (Iic m) :=
    fun s hs ↦ by rcases hs.eq_or_lt with rfl | h <;> simp [*]
  rcases ht.2.eq_or_lt with rfl | hlt
  · rw [pwDeriv_of_ge le_rfl]
    exact ((hd t).hasDerivWithinAt.congr heq (heq le_rfl)).derivWithin (uniqueDiffWithinAt_Iic t)
  · rw [pwDeriv_of_lt hlt]
    exact ((hd t).hasDerivWithinAt.congr_of_eventuallyEq (Eventually.mono (nhdsWithin_le_nhds
      (Iio_mem_nhds hlt)) fun _ h ↦ by simp [mem_Iio.mp h]) (by simp [hlt])).derivWithin
      (uniqueDiffWithinAt_Ici t)
private lemma pc1_pwDeriv_exp_aff {T m r A B C : ℝ} (hm : m ∈ Ioo 0 T) (hjoin : A - B = C * (T - m))
    : TauCeti.IsPiecewiseC1On (fun t ↦ if t < m then A * Real.exp (r * (m - t)) - B
      else C * (T - t)) 0 T ∧ ∀ t ∈ Icc 0 T, pwDeriv (fun s ↦ if s < m then
      A * Real.exp (r * (m - s)) - B else C * (T - s)) T t =
      if t < m then -(r * A * Real.exp (r * (m - t))) else -C :=
  pc1_pwDeriv_ite_lt hm ((contDiff_const.mul ((Real.contDiff_exp (n := 1)).comp
    (contDiff_const.mul (contDiff_const.sub contDiff_id)))).sub contDiff_const).contDiffOn
    (contDiff_const.mul (contDiff_const.sub contDiff_id)).contDiffOn
    (by simpa [sub_self, mul_zero, Real.exp_zero, mul_one] using hjoin) (fun s ↦ (((((hasDerivAt_id'
    s).const_sub m).const_mul r).exp.const_mul A).sub_const B).congr_deriv (by ring))
    (fun s ↦ (((hasDerivAt_id' s).const_sub T).const_mul C).congr_deriv (by ring))
private lemma pc_restrict_left {a m b : ℝ} {u : ℝ → ℝ} {U : Set ℝ}
    (hu : IsPiecewiseContinuousOn u a b) (hm : m ∈ Ioo a b) (hU : IsClosed U)
    (hmap : MapsTo u (Icc a b) U) : ∃ uL : ℝ → ℝ, IsPiecewiseContinuousOn uL a m ∧
      MapsTo uL (Icc a m) U ∧ EqOn uL u (Ico a m) := by
  classical
  have ⟨S, hS, hcont, hjump⟩ := hu; by_cases hmS : m ∈ S
  · obtain ⟨_, l, hl⟩ := hjump m hmS
    have hlU : l ∈ U := hU.mem_of_tendsto hl (by
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hm.1), self_mem_nhdsWithin] with _ h1 h2
      exact hmap ⟨h1.le, h2.le.trans hm.2.le⟩)
    refine ⟨fun s ↦ if s < m then u s else l, ⟨S.filter (· < m), fun x hx ↦ ⟨(hS
      (Finset.mem_filter.mp hx).1).1, (Finset.mem_filter.mp hx).2⟩, fun t ht ↦ ?_,
      fun s hs ↦ ?_⟩, fun t ht ↦ by dsimp; split_ifs; exacts [hmap ⟨ht.1, ht.2.trans hm.2.le⟩,
      hlU], fun _ ht ↦ ite_eq_left ht.2⟩
    · rcases ht.1.2.eq_or_lt with htm | htm
      · have htl : Tendsto (fun s ↦ if s < m then u s else l) (𝓝[<] m) (𝓝 l) :=
          hl.congr' (by
            filter_upwards [self_mem_nhdsWithin] with s hs
            exact (ite_eq_left (mem_Iio.mp hs)).symm)
        refine ContinuousWithinAt.mono ?_ Icc_subset_Iic_self
        rw [htm, ContinuousWithinAt, ← insert_Iio, nhdsWithin_insert, tendsto_sup]
        exact ⟨tendsto_pure_nhds _ m, by rw [ite_eq_right (lt_irrefl m)]; exact htl⟩
      · exact ((hcont t ⟨⟨ht.1.1, ht.1.2.trans hm.2.le⟩, fun h ↦ ht.2 (Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨h, htm⟩))⟩).mono (Icc_subset_Icc_right
          hm.2.le)).congr_of_eventuallyEq (Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds htm))
          fun _ h ↦ ite_eq_left h) (ite_eq_left htm)
    · have hs' := Finset.mem_filter.mp hs; have hj := hjump s hs'.1
      exact ⟨hj.1.congr_of_eventuallyEq (Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds hs'.2))
        fun _ h ↦ ite_eq_left h) (ite_eq_left hs'.2), hj.2.choose, hj.2.choose_spec.congr'
        (Eventually.mono self_mem_nhdsWithin fun _ h ↦ (ite_eq_left (h.trans hs'.2)).symm)⟩
  · exact ⟨u, hu.mono_of_continuousWithinAt (Icc_subset_Icc_right hm.2.le) ((hcont m
      ⟨Ioo_subset_Icc_self hm, hmS⟩).mono (Icc_subset_Icc_right hm.2.le)),
      hmap.mono_left (Icc_subset_Icc_right hm.2.le), fun _ _ ↦ rfl⟩
private lemma intervalIntegral_pwDeriv_eq_sub_mem {c d u v : ℝ} {y : ℝ → ℝ}
    (hy : TauCeti.IsPiecewiseC1On y c d) (hcd : c ≤ d) (hu : u ∈ Icc c d) (hv : v ∈ Icc c d) :
    ∫ s in u..v, pwDeriv y d s = y v - y u := by
  have h1 (s : ℝ) : pwDeriv (fun _ : ℝ ↦ (1 : ℝ)) d s = 0 := by
    by_cases h : s < d
    · rw [pwDeriv_of_lt h]
      exact (hasDerivAt_const s (1 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici s)
    · rw [pwDeriv_of_ge (not_lt.mp h)]
      exact (hasDerivAt_const d (1 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic d)
  simpa [h1] using intervalIntegral_inner_pwDeriv_eq_sub_of_mem (pc1_const c d 1) hy hcd hu hv
private lemma scalar_linear_admissible_ge {c d K_c : ℝ} {g K : ℝ → ℝ} (hcd : c < d)
    (hK_pc1 : TauCeti.IsPiecewiseC1On K c d) (hK_c : K c = K_c) (hKc_pos : 0 < K_c)
    (hg_nn : ∀ t ∈ Icc c d, 0 ≤ g t) (hode : ∀ t ∈ Icc c d, pwDeriv K d t = g t * K t) :
    ∀ t ∈ Icc c d, K_c ≤ K t := by
  have hint_eq {t : ℝ} (ht : t ∈ Icc c d) : K t - K_c = ∫ s in c..t, g s * K s := by
    rw [← hK_c, ← intervalIntegral_pwDeriv_eq_sub_mem hK_pc1 hcd.le (left_mem_Icc.mpr hcd.le) ht]
    exact intervalIntegral.integral_congr fun s hs ↦
      hode s (Icc_subset_Icc_right ht.2 (uIcc_of_le ht.1 ▸ hs))
  have hint_nn {r : ℝ} (hr : r ∈ Icc c d) (hbd : ∀ s ∈ Ioo c r, K_c / 2 ≤ K s) :
      0 ≤ ∫ s in c..r, g s * K s := by
    rw [intervalIntegral.integral_of_le hr.1]
    exact MeasureTheory.integral_nonneg_of_ae ((ae_restrict_iff' measurableSet_Ioc).mpr
      (Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton r)) fun s hne hs ↦ mul_nonneg
        (hg_nn s ⟨hs.1.le, hs.2.trans hr.2⟩) (by linarith [hbd s ⟨hs.1, hs.2.lt_of_ne hne⟩])))
  have hhalf : ∀ t ∈ Icc c d, K_c / 2 < K t := by
    by_contra! hcon; obtain ⟨t₀, ht₀⟩ := hcon
    obtain ⟨τ, hτm, hτle⟩ := (isCompact_Icc.of_isClosed_subset
      ((uIcc_of_le hcd.le ▸ hK_pc1.continuousOn).preimage_isClosed_of_isClosed isClosed_Icc
        isClosed_Iic) inter_subset_left).exists_isLeast ⟨t₀, ht₀⟩
    have hval : K τ ≤ K_c / 2 := hτm.2
    have hcτ : c < τ := hτm.1.1.lt_of_ne' fun h0 ↦ by linarith [h0 ▸ hval, hK_c]
    linarith [hint_eq hτm.1, hint_nn hτm.1 fun s hs ↦ by
      by_contra! hlt; exact hs.2.not_ge (hτle ⟨⟨hs.1.le, hs.2.le.trans hτm.1.2⟩, hlt.le⟩), hval]
  exact fun t ht ↦ by
    linarith [hint_eq ht, hint_nn ht fun s hs ↦ (hhalf s ⟨hs.1.le, hs.2.le.trans ht.2⟩).le]
private lemma linear_ode_zero_terminal {T : ℝ} {g y : ℝ → ℝ} (hT : 0 < T)
    (hy : TauCeti.IsPiecewiseC1On y 0 T) (hg : IsPiecewiseContinuousOn g 0 T) (hyT : y T = 0)
    (hode : ∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt y (g t * y t) t) :
    EqOn y 0 (Icc 0 T) := by
  let A : ℝ → ℝ →L[ℝ] ℝ := fun t ↦ g t • ContinuousLinearMap.id ℝ ℝ
  obtain ⟨_, _, _, _, _, hx_u⟩ := existsUnique_isPiecewiseC1On_linearODE hT (hg.comp_continuous
    (continuous_id.smul continuous_const) : IsPiecewiseContinuousOn A 0 T) (pc_const 0 T 0) (0 : ℝ)
    (right_mem_Icc.mpr hT.le)
  obtain ⟨F, hF⟩ := hode
  exact fun t ht ↦ (hx_u y hy hyT ⟨F, fun s hs ↦ (hF s hs).congr_deriv (by simp)⟩ ht).trans
    (hx_u 0 (pc1_const 0 T 0) rfl ⟨∅, fun s _ ↦ (hasDerivAt_const s 0).congr_deriv (by simp)⟩
      ht).symm
private noncomputable def posFloor (K₀ x : ℝ) : ℝ :=
  K₀ / 2 + ∫ s in (0 : ℝ)..x, min (max (s / K₀) 0) 1
private lemma posFloor_eq_self {K₀ x : ℝ} (hK₀ : 0 < K₀) (hx : K₀ ≤ x) : posFloor K₀ x = x := by
  have hc : Continuous (fun s : ℝ ↦ min (max (s / K₀) 0) 1) := by fun_prop
  have h1 : ∫ s in (0 : ℝ)..K₀, min (max (s / K₀) 0) 1 = K₀ / 2 := by
    rw [intervalIntegral.integral_congr (g := fun s ↦ s / K₀) fun s hs ↦ by
          rw [uIcc_of_le hK₀.le] at hs
          rw [max_eq_left (div_nonneg hs.1 hK₀.le), min_eq_left ((div_le_one hK₀).mpr hs.2)],
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ s * s / (2 * K₀)) (fun s _ ↦
        (((hasDerivAt_id' s).mul (hasDerivAt_id' s)).div_const (2 * K₀)).congr_deriv (by
          simp; field_simp [hK₀.ne']; ring))
        ((by fun_prop : Continuous fun s ↦ s / K₀).intervalIntegrable _ _)]
    field_simp [hK₀.ne']; ring
  have h2 : ∫ s in K₀..x, min (max (s / K₀) 0) 1 = x - K₀ := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (1 : ℝ)) fun s hs ↦ by
          rw [uIcc_of_le hx] at hs; have h1' := (one_le_div hK₀).mpr hs.1
          rw [max_eq_left (zero_le_one.trans h1'), min_eq_right h1'],
      intervalIntegral.integral_const, smul_eq_mul]; ring
  dsimp only [posFloor]; rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 K₀) (hc.intervalIntegrable K₀ x), h1, h2]; ring
private lemma posFloor_pos {K₀ x : ℝ} (hK₀ : 0 < K₀) : 0 < posFloor K₀ x := by
  dsimp only [posFloor]; rcases le_or_gt x 0 with hx | hx
  · have h0 : ∫ s in (0 : ℝ)..x, min (max (s / K₀) 0) 1 = 0 := by
      rw [intervalIntegral.integral_symm]; refine neg_eq_zero.mpr ((intervalIntegral.integral_congr
        fun s hs ↦ ?_).trans intervalIntegral.integral_zero); rw [uIcc_of_le hx] at hs
      rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg hs.2 hK₀.le), min_eq_left zero_le_one]
    linarith [h0]
  · linarith [intervalIntegral.integral_nonneg (μ := volume) hx.le
      fun s _ ↦ le_min (le_max_right (s / K₀) 0) zero_le_one]
private lemma scalar_linear_arrow_globalMin {c d x₀ s₀ K₀ : ℝ} {U : Set ℝ} (cf cφ : ℝ → ℝ)
    {x_star u_star p : ℝ → ℝ} (hcd : c < d) (hK₀ : 0 < K₀) (hx₀ : K₀ ≤ x₀)
    (hcf_c : Continuous cf) (hcφ_c : Continuous cφ) (hcφ_nn : ∀ u ∈ U, 0 ≤ cφ u)
    (hadm : (StandardControlProblem.mk c d x₀ U (fun _ K u ↦ -(cf u * K))
      (fun _ K u ↦ cφ u * K) (fun K ↦ -s₀ * K)).IsAdmissible x_star u_star)
    (hx_star_ge : ∀ t ∈ Icc c d, K₀ ≤ x_star t) (hp : TauCeti.IsPiecewiseC1On p c d)
    (hp_end : p d = s₀) (hadj : ∀ t ∈ Icc c d, pwDeriv p d t = -(p t * cφ (u_star t) +
      cf (u_star t))) (hmax : ∀ t ∈ Icc c d, ∀ v ∈ U,
      p t * cφ v + cf v ≤ p t * cφ (u_star t) + cf (u_star t)) :
    (StandardControlProblem.mk c d x₀ U (fun _ K u ↦ -(cf u * K))
      (fun _ K u ↦ cφ u * K) (fun K ↦ -s₀ * K)).IsGlobalMin x_star u_star := by
  let P : StandardControlProblem ℝ ℝ := ⟨c, d, x₀, U, (fun _ K u ↦ -(cf u * K)),
    (fun _ K u ↦ cφ u * K), (fun K ↦ -s₀ * K)⟩
  have hadm' := (P.isAdmissible_iff _ _).mp hadm
  obtain ⟨B, hB⟩ := (((pc_of_pc1 hcd.le hp).prodMk (hadm'.2.2.1.comp_continuous
    hcφ_c)).comp_continuous continuous_mul |>.add (hadm'.2.2.1.comp_continuous
    hcf_c)).bddAbove_norm
  let dP : ℝ → ℝ := fun x ↦ min (max (x / K₀) 0) 1
  let P_aux : StandardControlProblem ℝ ℝ := ⟨c, d, x₀, U, (fun _ K u ↦ -(cf u * posFloor K₀ K) +
    B * (posFloor K₀ K - K)), (fun _ K u ↦ cφ u * posFloor K₀ K), (fun K ↦ -s₀ * K)⟩
  have hderiv_pf (x : ℝ) : HasDerivAt (posFloor K₀) (dP x) x :=
    ((by fun_prop : Continuous dP).integral_hasStrictDerivAt 0 x).hasDerivAt.const_add (K₀ / 2)
  have hpf_c : Continuous (posFloor K₀) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hderiv_pf x).continuousAt
  have hderiv_f (t x u : ℝ) : HasDerivAt (fun y ↦ P_aux.f t y u) (-cf u * dP x + B * (dP x - 1)) x
    := ((((hderiv_pf x).const_mul (-cf u)).add (((hderiv_pf x).sub (hasDerivAt_id x)).const_mul
      B)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by dsimp [P_aux]; ring)).congr_deriv
      (by ring)
  have hderiv_φ (t x u : ℝ) : HasDerivAt (fun y ↦ P_aux.φ t y u) (cφ u * dP x) x :=
    (hderiv_pf x).const_mul (cφ u)
  have hpt_max (t : ℝ) (ht : t ∈ Icc c d) (x : ℝ) : ∀ v ∈ U, standardPontryagin P_aux.φ P_aux.f t
      x v (p t) ≤ standardPontryagin P_aux.φ P_aux.f t x (u_star t) (p t) := fun v hv ↦ by
    simp only [standardPontryagin_apply, P_aux, RCLike.inner_apply, conj_trivial]
    linarith [mul_le_mul_of_nonneg_right (hmax t ht v hv) (posFloor_pos hK₀ (x := x)).le]
  have hconc_aux : ∀ t ∈ Icc c d, ConcaveOn ℝ Set.univ (fun x ↦ standardHamiltonian P_aux t x
      (p t)) := fun t ht ↦ by
    let M := p t * cφ (u_star t) + cf (u_star t)
    have hham : (fun x ↦ standardHamiltonian P_aux t x (p t)) =
        fun x ↦ M * posFloor K₀ x - B * (posFloor K₀ x - x) := by
      funext x; rw [standardHamiltonian_apply, csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨_,
        mem_image_of_mem _ (hadm'.2.2.2.1 ht)⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hpt_max t ht x v hv)
        (fun _ hw ↦ ⟨_, mem_image_of_mem _ (hadm'.2.2.2.1 ht), hw⟩)]
      simp only [standardPontryagin_apply, P_aux, M, RCLike.inner_apply, conj_trivial]; ring
    have hder (x : ℝ) : HasDerivAt (fun y ↦ M * posFloor K₀ y - B * (posFloor K₀ y - y))
        ((M - B) * dP x + B) x := (((hderiv_pf x).const_mul M).sub (((hderiv_pf x).sub
      (hasDerivAt_id x)).const_mul B)).congr_deriv (by ring)
    rw [hham]; refine Antitone.concaveOn_univ_of_deriv (fun x ↦ (hder x).differentiableAt) ?_
    rw [show deriv _ = _ from funext fun x ↦ (hder x).deriv]
    have hMB : M ≤ B :=
      (le_abs_self _).trans (by simpa [M, Real.norm_eq_abs] using hB (mem_image_of_mem _ ht))
    have hdP : Monotone dP := ((monotone_id.div_const hK₀.le).max monotone_const).min monotone_const
    exact fun _ _ hxy ↦
      add_le_add (mul_le_mul_of_nonpos_left (hdP hxy) (sub_nonpos.mpr hMB)) le_rfl
  have hglob_aux := arrow_sufficient_condition_global ((P_aux.isAdmissible_iff _ _).mpr ⟨hcd,
    hadm'.2.1, hadm'.2.2.1, hadm'.2.2.2.1, hadm'.2.2.2.2.1, fun t ht ↦ by
      simp only [P_aux, posFloor_eq_self hK₀ (hx_star_ge t ht)]; exact hadm'.2.2.2.2.2 t ht⟩)
    (by simp only [P_aux]; fun_prop) (by simp only [P_aux]; fun_prop)
    (fun t _ x u ↦ ⟨(hderiv_f t x u).differentiableAt, (hderiv_φ t x u).differentiableAt⟩)
    (by rw [show (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ P_aux.f q.1 y q.2.2) q.2.1) = fun q ↦
          (-cf q.2.2 * dP q.2.1 + B * (dP q.2.1 - 1)) • ContinuousLinearMap.id ℝ ℝ from funext
          fun q ↦ ContinuousLinearMap.ext_ring (by
            simp [(hderiv_f q.1 q.2.1 q.2.2).hasFDerivAt.fderiv])]; fun_prop)
    (by rw [show (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ P_aux.φ q.1 y q.2.2) q.2.1) = fun q ↦
          (cφ q.2.2 * dP q.2.1) • ContinuousLinearMap.id ℝ ℝ from funext fun q ↦
          ContinuousLinearMap.ext_ring (by simp [(hderiv_φ q.1 q.2.1 q.2.2).hasFDerivAt.fderiv])];
        fun_prop)
    ((contDiff_const.mul contDiff_id).contDiffAt : ContDiffAt ℝ 1 P_aux.S _) hp
    (fun t ht x ↦ ⟨_, by rintro _ ⟨v, hv, rfl⟩; exact hpt_max t ht x v hv⟩)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        have hge1 : 1 ≤ x_star t / K₀ := (one_le_div hK₀).mpr (hx_star_ge t ht)
        have hd_st : HasDerivAt (fun z ↦ standardPontryagin P_aux.φ P_aux.f t z (u_star t) (p t))
            (p t * cφ (u_star t) + cf (u_star t)) (x_star t) :=
          ((((hderiv_φ t (x_star t) (u_star t)).mul_const (p t)).sub (hderiv_f t (x_star t)
            (u_star t))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
            simp [standardPontryagin_apply])).congr_deriv (by
            dsimp [dP]; rw [max_eq_left (zero_le_one.trans hge1), min_eq_right hge1]; ring)
        rw [hadj t ht, hd_st.hasGradientAt.gradient]; simp)
    (by rw [hp_end, show P_aux.t₁ = d from rfl, (((hasDerivAt_id' (x_star d)).const_mul
          (-s₀)).congr_deriv (mul_one (-s₀))).hasGradientAt.gradient]; simp)
    (Eventually.mono (ae_restrict_mem measurableSet_Icc) fun t ht v hv ↦
      hpt_max t ht (x_star t) v hv) hconc_aux
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp only [P_aux, smul_eq_mul]; linarith⟩
  refine (P.isGlobalMin_iff _ _).mpr ⟨hadm, fun x u hadm_x ↦ ?_⟩
  have hadm_x' := (P.isAdmissible_iff _ _).mp hadm_x
  have hx_ge : ∀ t ∈ Icc c d, K₀ ≤ x t := fun t ht ↦ hx₀.trans (scalar_linear_admissible_ge hcd
    hadm_x'.2.1 hadm_x'.2.2.2.2.1 (hK₀.trans_le hx₀) (fun s hs ↦ hcφ_nn (u s) (hadm_x'.2.2.2.1 hs))
    hadm_x'.2.2.2.2.2 t ht)
  have hle := ((P_aux.isGlobalMin_iff _ _).mp hglob_aux).2 x u ((P_aux.isAdmissible_iff _ _).mpr
    ⟨hcd, hadm_x'.2.1, hadm_x'.2.2.1, hadm_x'.2.2.2.1, hadm_x'.2.2.2.2.1, fun t ht ↦ by
      simp only [P_aux, posFloor_eq_self hK₀ (hx_ge t ht)]; exact hadm_x'.2.2.2.2.2 t ht⟩)
  have hobj {z v : ℝ → ℝ} (hz : ∀ t ∈ Icc c d, K₀ ≤ z t) :
      P_aux.objective z v = P.objective z v := by
    simp only [StandardControlProblem.objective_apply, P_aux, P]; congr 1
    exact intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hcd.le] at ht; simp [posFloor_eq_self hK₀ (hz t ht)]
  linarith [hobj hx_star_ge (v := u_star), hobj hx_ge (v := u)]
private lemma scalar_linear_split2_globalMin {T m K₀ uL_const uR_const : ℝ} {U : Set ℝ}
    (cfL cφL cfR cφR : ℝ → ℝ) {x_star u_star : ℝ → ℝ} (pL : ℝ → ℝ) (hm : m ∈ Ioo 0 T)
    (hK₀ : 0 < K₀) (hU_cl : IsClosed U) (huL_mem : uL_const ∈ U) (hcfL_c : Continuous cfL)
    (hcφL_c : Continuous cφL) (hcfR_c : Continuous cfR) (hcφR_c : Continuous cφR)
    (hcφL_nn : ∀ u ∈ U, 0 ≤ cφL u) (hcφR_nn : ∀ u ∈ U, 0 ≤ cφR u)
    (hadm : (StandardControlProblem.mk 0 T K₀ U (fun t K u ↦ -((if t < m then cfL u else cfR u)
      * K)) (fun t K u ↦ (if t < m then cφL u else cφR u) * K) (fun _ ↦ 0)).IsAdmissible
      x_star u_star) (hx_star_ge : ∀ t ∈ Icc 0 T, K₀ ≤ x_star t)
    (hx_star_L : ∀ t ∈ Icc 0 m, pwDeriv x_star m t = cφL uL_const * x_star t)
    (hu_star_eq : ∀ t, u_star t = if t < m then uL_const else uR_const)
    (hcφR_zero : cφR uR_const = 0) (hpL_pc1 : TauCeti.IsPiecewiseC1On pL 0 m)
    (hpL_end : pL m = cfR uR_const * (T - m))
    (hpL_ode : ∀ t ∈ Icc 0 m, pwDeriv pL m t = -(pL t * cφL uL_const + cfL uL_const))
    (hpL_max : ∀ t ∈ Icc 0 m, ∀ v ∈ U, pL t * cφL v + cfL v ≤ pL t * cφL uL_const + cfL uL_const)
    (hpR_max : ∀ t ∈ Icc m T, ∀ v ∈ U, (cfR uR_const * (T - t)) * cφR v + cfR v ≤ cfR uR_const) :
    (StandardControlProblem.mk 0 T K₀ U (fun t K u ↦ -((if t < m then cfL u else cfR u) * K))
      (fun t K u ↦ (if t < m then cφL u else cφR u) * K) (fun _ ↦ 0)).IsGlobalMin
      x_star u_star := by
  let P : StandardControlProblem ℝ ℝ := ⟨0, T, K₀, U, (fun t K u ↦ -((if t < m then cfL u
    else cfR u) * K)), (fun t K u ↦ (if t < m then cφL u else cφR u) * K), fun _ ↦ 0⟩
  have hT : 0 < T := hm.1.trans hm.2; have hadm' := (P.isAdmissible_iff _ _).mp hadm
  let s₀ := cfR uR_const * (T - m)
  let PL : StandardControlProblem ℝ ℝ :=
    ⟨0, m, K₀, U, (fun _ K u ↦ -(cfL u * K)), (fun _ K u ↦ cφL u * K), fun K ↦ -s₀ * K⟩
  have hL_glob := scalar_linear_arrow_globalMin cfL cφL hm.1 hK₀ le_rfl hcfL_c hcφL_c hcφL_nn
    ((PL.isAdmissible_iff _ _).mpr ⟨hm.1, hadm'.2.1.mono (by
        rw [uIcc_of_le hm.1.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_right hm.2.le),
      pc_const 0 m uL_const, fun _ _ ↦ huL_mem, hadm'.2.2.2.2.1, hx_star_L⟩)
    (fun t ht ↦ hx_star_ge t ⟨ht.1, ht.2.trans hm.2.le⟩) hpL_pc1 hpL_end hpL_ode hpL_max
  refine (P.isGlobalMin_iff _ _).mpr ⟨hadm, fun K u hadm_K ↦ ?_⟩
  have hadm_K' := (P.isAdmissible_iff _ _).mp hadm_K
  have hK_ge := scalar_linear_admissible_ge hT hadm_K'.2.1 hadm_K'.2.2.2.2.1 hK₀ (fun s hs ↦ by
    split_ifs; exacts [hcφL_nn _ (hadm_K'.2.2.2.1 hs), hcφR_nn _ (hadm_K'.2.2.2.1 hs)])
    hadm_K'.2.2.2.2.2
  obtain ⟨uL, huL_pc, _, huL_eq⟩ := pc_restrict_left hadm_K'.2.2.1 hm hU_cl hadm_K'.2.2.2.1
  have hKc : ContinuousOn K (Icc 0 T) := uIcc_of_le hT.le ▸ hadm_K'.2.1.continuousOn
  have hK_int := (P.pwDeriv_eq_iff_integral_eq hT hadm_K'.2.1 hadm_K'.2.2.2.2.1
    (((hadm_K'.2.2.1.comp_continuous hcφL_c).piecewise_lt (hadm_K'.2.2.1.comp_continuous hcφR_c)
      hm).prodMk (isPiecewiseContinuousOn_of_continuousOn hKc) |>.comp_continuous
      continuous_mul)).mp hadm_K'.2.2.2.2.2
  have hL_le := ((PL.isGlobalMin_iff _ _).mp hL_glob).2 K uL (PL.isAdmissible_of_integral_eq hm.1
    huL_pc ‹_› ((huL_pc.comp_continuous hcφL_c).prodMk (isPiecewiseContinuousOn_of_continuousOn
      (hKc.mono (Icc_subset_Icc_right hm.2.le))) |>.comp_continuous continuous_mul) fun t ht ↦ by
      dsimp only [PL] at ht ⊢; rw [hK_int t ⟨ht.1, ht.2.trans hm.2.le⟩]; congr 1
      refine intervalIntegral.integral_congr_ae (Eventually.mono (compl_mem_ae_iff.mpr
        (measure_singleton m)) fun s hne hs_u ↦ ?_)
      rw [uIoc_of_le ht.1] at hs_u; have hlt := (le_trans hs_u.2 ht.2).lt_of_ne hne
      simp [P, ite_eq_left hlt, huL_eq ⟨hs_u.1.le, hlt⟩])
  let pR t := cfR uR_const * (T - t)
  have hKR : TauCeti.IsPiecewiseC1On K m T := hadm_K'.2.1.mono (by
    rw [uIcc_of_le hm.2.le, uIcc_of_le hT.le]; exact Icc_subset_Icc_left hm.1.le)
  have hibpR := intervalIntegral_inner_pwDeriv_eq_sub (TauCeti.IsPiecewiseC1On.of_contDiffOn
    (contDiffOn_const.mul (contDiffOn_const.sub contDiffOn_id)) :
    TauCeti.IsPiecewiseC1On pR m T) hKR hm.2.le
  simp only [pR, sub_self, mul_zero, RCLike.inner_apply, conj_trivial, zero_sub] at hibpR
  have hdR (t : ℝ) : HasDerivAt pR (-cfR uR_const) t :=
    (((hasDerivAt_id' t).const_sub T).const_mul (cfR uR_const)).congr_deriv (by ring)
  have hiL := pc_mul_pc1_int hm.2.le ((pc_const m T (-cfR uR_const)).add
    (((isPiecewiseContinuousOn_of_continuousOn (by fun_prop : Continuous pR).continuousOn).prodMk
      ((hadm_K'.2.2.1.mono_left hm.1.le).comp_continuous hcφR_c)).comp_continuous continuous_mul))
    hKR
  have hiR := (pc_mul_pc1_int hm.2.le ((hadm_K'.2.2.1.mono_left hm.1.le).comp_continuous
    hcfR_c) hKR).neg
  have hR_le : -(s₀ * K m) ≤ ∫ t in m..T, -(cfR (u t) * K t) := by
    calc -(s₀ * K m) = ∫ t in m..T, (pwDeriv pR T t * K t + pR t * pwDeriv K T t) := by
          simpa [s₀, mul_comm] using hibpR.symm
      _ = ∫ t in m..T, (-cfR uR_const + pR t * cφR (u t)) * K t :=
          intervalIntegral.integral_congr fun t ht ↦ by
            rw [uIcc_of_le hm.2.le] at ht
            rw [pwDeriv_eq_deriv_of_differentiableAt (hdR t).differentiableAt ht.2, (hdR t).deriv,
              hadm_K'.2.2.2.2.2 t ⟨hm.1.le.trans ht.1, ht.2⟩]
            simp only [P, ite_eq_right ht.1.not_gt]; ring
      _ ≤ ∫ t in m..T, -(cfR (u t) * K t) := intervalIntegral.integral_mono_on hm.2.le hiL hiR
          fun t ht ↦ by linarith [mul_le_mul_of_nonneg_right (hpR_max t ht (u t)
            (hadm_K'.2.2.2.1 ⟨hm.1.le.trans ht.1, ht.2⟩)) (hK₀.le.trans (hK_ge t
            ⟨hm.1.le.trans ht.1, ht.2⟩))]
  have hR_star : ∫ t in m..T, P.f t (x_star t) (u_star t) = -(s₀ * x_star m) := by
    have hx_const : ∀ t ∈ Icc m T, x_star t = x_star m := fun t ht ↦ by
      have hsub := intervalIntegral_pwDeriv_eq_sub_mem hadm'.2.1 hT.le ⟨hm.1.le, hm.2.le⟩
        ⟨hm.1.le.trans ht.1, ht.2⟩
      have hz : ∫ s in m..t, pwDeriv x_star T s = 0 := (intervalIntegral.integral_congr fun s hs ↦
        by rw [uIcc_of_le ht.1] at hs; rw [hadm'.2.2.2.2.2 s ⟨hm.1.le.trans hs.1, hs.2.trans ht.2⟩]
           simp [P, ite_eq_right hs.1.not_gt, hu_star_eq s, hcφR_zero]).trans
        intervalIntegral.integral_zero
      linarith
    rw [show (∫ t in m..T, P.f t (x_star t) (u_star t)) = ∫ _ in m..T, -(cfR uR_const * x_star m)
        from intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hm.2.le] at ht
          simp [P, ite_eq_right ht.1.not_gt, hu_star_eq t, hx_const t ht],
      intervalIntegral.integral_const, smul_eq_mul]; dsimp [s₀]; ring
  have hL_eq (v₁ v₂ z : ℝ → ℝ) (heq : EqOn v₁ v₂ (Ico 0 m)) :
      ∫ t in (0 : ℝ)..m, -(cfL (v₁ t) * z t) = ∫ t in (0 : ℝ)..m, P.f t (z t) (v₂ t) :=
    intervalIntegral.integral_congr_ae (Eventually.mono (compl_mem_ae_iff.mpr (measure_singleton m))
      fun t hne ht_u ↦ by
        rw [uIoc_of_le hm.1.le] at ht_u; have hlt := ht_u.2.lt_of_ne hne
        simp [P, ite_eq_left hlt, heq ⟨ht_u.1.le, hlt⟩])
  have hP_f_int {z v} (hz : TauCeti.IsPiecewiseC1On z 0 T) (hv : IsPiecewiseContinuousOn v 0 T) :
      IntervalIntegrable (fun t ↦ P.f t (z t) (v t)) volume 0 T :=
    (pc_mul_pc1_int hT.le ((hv.comp_continuous hcfL_c).piecewise_lt
      (hv.comp_continuous hcfR_c) hm) hz).neg.congr (fun _ _ ↦ by simp [P])
  have hR_eq2 : ∫ t in m..T, -(cfR (u t) * K t) = ∫ t in m..T, P.f t (K t) (u t) :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le hm.2.le] at ht; simp [P, ite_eq_right ht.1.not_gt]
  simp only [StandardControlProblem.objective_apply, PL] at hL_le
  simp only [StandardControlProblem.objective_apply, P, add_zero]
  linarith [hL_le, hR_le, hR_eq2, hL_eq (fun _ ↦ uL_const) u_star x_star fun t ht ↦ by
    rw [hu_star_eq t, ite_eq_left ht.2], hL_eq uL u K huL_eq, hR_star,
    integral_split_m (hP_f_int hadm'.2.1 hadm'.2.2.1) ⟨hm.1.le, hm.2.le⟩,
    integral_split_m (hP_f_int hadm_K'.2.1 hadm_K'.2.2.1) ⟨hm.1.le, hm.2.le⟩]
private lemma integral_piecewise_exp {T m K₀ r c₁ c₂ : ℝ} (hm : m ∈ Ioo 0 T) (hr : r ≠ 0) :
    ∫ t in (0 : ℝ)..T, (if t < m then c₁ * (K₀ * Real.exp (r * t))
      else c₂ * (K₀ * Real.exp (r * m))) =
    c₁ * (K₀ / r) * (Real.exp (r * m) - 1) + c₂ * (T - m) * (K₀ * Real.exp (r * m)) := by
  let g t := if t < m then c₁ * (K₀ * Real.exp (r * t)) else c₂ * (K₀ * Real.exp (r * m))
  have hi : IntervalIntegrable g volume 0 T := ((isPiecewiseContinuousOn_of_continuousOn
    (by fun_prop)).piecewise_lt (pc_const 0 T _) hm).intervalIntegrable (hm.1.trans hm.2).le
  have h1 : ∫ t in (0 : ℝ)..m, g t = c₁ * (K₀ / r) * (Real.exp (r * m) - 1) := by
    rw [show ∫ t in (0 : ℝ)..m, g t = ∫ t in (0 : ℝ)..m, c₁ * (K₀ * Real.exp (r * t)) from
        intervalIntegral.integral_congr_ae (Eventually.mono (compl_mem_ae_iff.mpr
          (measure_singleton m)) fun t hne ht_u ↦ by
            rw [uIoc_of_le hm.1.le] at ht_u; exact ite_eq_left (ht_u.2.lt_of_ne hne)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ ((((hasDerivAt_id' t).const_mul r).exp).const_mul (K₀ / r)).congr_deriv
        (by field_simp [hr]))
      ((by fun_prop : Continuous fun t ↦ K₀ * Real.exp (r * t)).intervalIntegrable _ _)]
    simp only [mul_zero, Real.exp_zero]; ring
  have h2 : ∫ t in m..T, g t = c₂ * (T - m) * (K₀ * Real.exp (r * m)) := by
    rw [show ∫ t in m..T, g t = ∫ _ in m..T, c₂ * (K₀ * Real.exp (r * m)) from
        intervalIntegral.integral_congr_ae (Eventually.mono (compl_mem_ae_iff.mpr
          (measure_singleton m)) fun t _ ht_u ↦ by
            rw [uIoc_of_le hm.2.le] at ht_u; exact ite_eq_right (not_lt.mpr ht_u.1.le)),
      intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [← integral_split_m hi ⟨hm.1.le, hm.2.le⟩, h1, h2]

/-! ### Noncooperative Workers-vs-Capitalists Differential Game (`1-7-Kapitalismusspiel.tex`) -/

section NoncooperativeGame

/-- Lancaster workers-vs-capitalists differential game (`KapSpiel1`–`KapSpiel4`). -/
def capGameProblem (K₀ T a b : ℝ) : DifferentialGameProblem ℝ ℝ ℝ where
  t₀ := 0; t₁ := T; x₀ := K₀; U₁ := Icc a b; U₂ := Icc 0 1
  f₁ := fun _ K u _ ↦ -(u * K); f₂ := fun _ K u v ↦ -((1 - v) * (1 - u) * K)
  φ := fun _ K u v ↦ v * (1 - u) * K
lemma capGameProblem_def (K₀ T a b : ℝ) : capGameProblem K₀ T a b = ⟨0, T, K₀, Icc a b, Icc 0 1,
    (fun _ K u _ ↦ -(u * K)), (fun _ K u v ↦ -((1 - v) * (1 - u) * K)),
    (fun _ K u v ↦ v * (1 - u) * K)⟩ := by rfl
@[simp] lemma capGameProblem_t₀ (K₀ T a b : ℝ) : (capGameProblem K₀ T a b).t₀ = 0 := by rfl
@[simp] lemma capGameProblem_t₁ (K₀ T a b : ℝ) : (capGameProblem K₀ T a b).t₁ = T := by rfl
@[simp] lemma capGameProblem_x₀ (K₀ T a b : ℝ) : (capGameProblem K₀ T a b).x₀ = K₀ := by rfl
@[simp] lemma capGameProblem_U₁ (K₀ T a b : ℝ) : (capGameProblem K₀ T a b).U₁ = Icc a b := by rfl
@[simp] lemma capGameProblem_U₂ (K₀ T a b : ℝ) : (capGameProblem K₀ T a b).U₂ = Icc 0 1 := by rfl
@[simp] lemma capGameProblem_f₁ (K₀ T a b t K u v : ℝ) :
    (capGameProblem K₀ T a b).f₁ t K u v = -(u * K) := by rfl
@[simp] lemma capGameProblem_f₂ (K₀ T a b t K u v : ℝ) :
    (capGameProblem K₀ T a b).f₂ t K u v = -((1 - v) * (1 - u) * K) := by rfl
@[simp] lemma capGameProblem_φ (K₀ T a b t K u v : ℝ) :
    (capGameProblem K₀ T a b).φ t K u v = v * (1 - u) * K := by rfl

/-- Workers' payoff functional `J_W(K, u, v) = ∫₀ᵀ u(t) K(t) dt` (`KapSpiel1`). -/
noncomputable def capPayoffW (T : ℝ) (K u : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..T, u t * K t
lemma capPayoffW_def (T : ℝ) : capPayoffW T = fun K u ↦ ∫ t in (0 : ℝ)..T, u t * K t := by rfl
@[simp, grind =] lemma capPayoffW_apply (T : ℝ) (K u : ℝ → ℝ) :
    capPayoffW T K u = ∫ t in (0 : ℝ)..T, u t * K t := by rfl

/-- Capitalists' payoff functional `J_C(K, u, v) = ∫₀ᵀ (1 - v(t))(1 - u(t)) K(t) dt`. -/
noncomputable def capPayoffC (T : ℝ) (K u v : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, (1 - v t) * (1 - u t) * K t
lemma capPayoffC_def (T : ℝ) :
    capPayoffC T = fun K u v ↦ ∫ t in (0 : ℝ)..T, (1 - v t) * (1 - u t) * K t := by rfl
@[simp, grind =] lemma capPayoffC_apply (T : ℝ) (K u v : ℝ → ℝ) :
    capPayoffC T K u v = ∫ t in (0 : ℝ)..T, (1 - v t) * (1 - u t) * K t := by rfl

/-- Workers' payoff equals the negative objective of `player1Problem`. -/
theorem capPayoffW_eq_neg_objective (K₀ T a b : ℝ) (K u v : ℝ → ℝ) :
    capPayoffW T K u = -((capGameProblem K₀ T a b).player1Problem v).objective K u := by
  simp [DifferentialGameProblem.player1Problem_def, intervalIntegral.integral_neg]

/-- Capitalists' payoff equals the negative objective of `player2Problem`. -/
theorem capPayoffC_eq_neg_objective (K₀ T a b : ℝ) (K u v : ℝ → ℝ) :
    capPayoffC T K u v = -((capGameProblem K₀ T a b).player2Problem u).objective K v := by
  simp [DifferentialGameProblem.player2Problem_def, intervalIntegral.integral_neg]

/-- Nash equilibrium switching time `τ = T - 1 / (1 - b)` (`KapSpiel11`). -/
noncomputable def capNashTau (T b : ℝ) : ℝ := T - 1 / (1 - b)
lemma capNashTau_def : capNashTau = fun T b ↦ T - 1 / (1 - b) := by rfl
@[grind =] lemma capNashTau_apply (T b : ℝ) : capNashTau T b = T - 1 / (1 - b) := by rfl

/-- Workers' Nash strategy `u_*(t) = a` on `[0, τ)` and `b` on `[τ, T]`. -/
noncomputable def capNashU (T a b t : ℝ) : ℝ := if t < capNashTau T b then a else b
lemma capNashU_def (T a b : ℝ) : capNashU T a b = fun t ↦ if t < capNashTau T b then a else b :=
  by rfl
@[simp, grind =] lemma capNashU_apply (T a b t : ℝ) :
    capNashU T a b t = if t < capNashTau T b then a else b := by rfl

/-- Capitalists' Nash strategy `v_*(t) = 1` on `[0, τ)` and `0` on `[τ, T]`. -/
noncomputable def capNashV (T b t : ℝ) : ℝ := if t < capNashTau T b then 1 else 0
lemma capNashV_def (T b : ℝ) : capNashV T b = fun t ↦ if t < capNashTau T b then 1 else 0 :=
  by rfl
@[simp, grind =] lemma capNashV_apply (T b t : ℝ) :
    capNashV T b t = if t < capNashTau T b then 1 else 0 := by rfl

/-- Nash equilibrium capital trajectory `K_*`. -/
noncomputable def capNashK (K₀ T a b t : ℝ) : ℝ :=
  if t < capNashTau T b then K₀ * Real.exp ((1 - a) * t)
  else K₀ * Real.exp ((1 - a) * capNashTau T b)
lemma capNashK_def (K₀ T a b : ℝ) : capNashK K₀ T a b = fun t ↦ if t < capNashTau T b then
    K₀ * Real.exp ((1 - a) * t) else K₀ * Real.exp ((1 - a) * capNashTau T b) := by rfl
@[simp, grind =] lemma capNashK_apply (K₀ T a b t : ℝ) : capNashK K₀ T a b t =
    if t < capNashTau T b then K₀ * Real.exp ((1 - a) * t)
    else K₀ * Real.exp ((1 - a) * capNashTau T b) := by rfl

/-- Workers' Nash adjoint trajectory `p`. -/
noncomputable def capNashP (T a b t : ℝ) : ℝ :=
  if t < capNashTau T b then
    (b / (1 - b) + a / (1 - a)) * Real.exp ((1 - a) * (capNashTau T b - t)) - a / (1 - a)
  else b * (T - t)
lemma capNashP_def (T a b : ℝ) : capNashP T a b = fun t ↦ if t < capNashTau T b then
    (b / (1 - b) + a / (1 - a)) * Real.exp ((1 - a) * (capNashTau T b - t)) - a / (1 - a)
  else b * (T - t) := by rfl
@[simp, grind =] lemma capNashP_apply (T a b t : ℝ) : capNashP T a b t = if t < capNashTau T b then
    (b / (1 - b) + a / (1 - a)) * Real.exp ((1 - a) * (capNashTau T b - t)) - a / (1 - a)
  else b * (T - t) := by rfl

/-- Capitalists' Nash adjoint trajectory `q`. -/
noncomputable def capNashQ (T a b t : ℝ) : ℝ :=
  if t < capNashTau T b then Real.exp ((1 - a) * (capNashTau T b - t)) else (1 - b) * (T - t)
lemma capNashQ_def (T a b : ℝ) : capNashQ T a b = fun t ↦ if t < capNashTau T b then
    Real.exp ((1 - a) * (capNashTau T b - t)) else (1 - b) * (T - t) := by rfl
@[simp, grind =] lemma capNashQ_apply (T a b t : ℝ) : capNashQ T a b t = if t < capNashTau T b
    then Real.exp ((1 - a) * (capNashTau T b - t)) else (1 - b) * (T - t) := by rfl

private lemma capNashTau_mem_Ioo {b T : ℝ} (hb1 : b < 1) (hT : 1 / (1 - b) < T) :
    capNashTau T b ∈ Ioo 0 T := ⟨sub_pos.mpr hT, sub_lt_self T (one_div_pos.mpr (sub_pos.mpr hb1))⟩

/-- Non-vacuity of the standing Capitalism Game parameter assumptions (`KapSpiel4`). -/
theorem capGame_params_nonempty :
    ∃ K₀ T a b : ℝ, 0 < K₀ ∧ 0 < a ∧ a < b ∧ b < 1 ∧ 1 / 2 < b ∧ 1 / (1 - b) < T :=
  ⟨1, 5, 1 / 4, 3 / 4, by norm_num⟩

/-- Admissibility of `(capNashK, capNashU)` and `(capNashK, capNashV)`. -/
theorem capNash_admissible {K₀ T a b : ℝ} (hab : a < b) (hb1 : b < 1) (hT : 1 / (1 - b) < T) :
    ((capGameProblem K₀ T a b).player1Problem (capNashV T b)).IsAdmissible
      (capNashK K₀ T a b) (capNashU T a b) ∧
    ((capGameProblem K₀ T a b).player2Problem (capNashU T a b)).IsAdmissible
      (capNashK K₀ T a b) (capNashV T b) := by
  have hτ := capNashTau_mem_Ioo hb1 hT; obtain ⟨hK_pc1, hK_pw⟩ := pc1_pwDeriv_exp_const hτ
  have hK0 : capNashK K₀ T a b 0 = K₀ := by rw [capNashK_apply, ite_eq_left hτ.1]; simp
  have hode : ∀ t ∈ Icc 0 T, pwDeriv (capNashK K₀ T a b) T t =
      capNashV T b t * (1 - capNashU T a b t) * capNashK K₀ T a b t := fun t ht ↦ by
    rw [show capNashK K₀ T a b = _ from capNashK_def K₀ T a b, hK_pw t ht]
    simp only [capNashV_apply, capNashU_apply]; split_ifs <;> ring
  refine ⟨?_, ?_⟩ <;> simp only [DifferentialGameProblem.player1Problem_def,
    DifferentialGameProblem.player2Problem_def, StandardControlProblem.isAdmissible_iff,
    capGameProblem_t₀, capGameProblem_t₁, capGameProblem_x₀, capGameProblem_U₁,
    capGameProblem_U₂, capGameProblem_φ]
  · exact ⟨hτ.1.trans hτ.2, (capNashK_def K₀ T a b).symm ▸ hK_pc1, (capNashU_def T a b).symm ▸
      pc_ite_const hτ, fun t _ ↦ by rw [capNashU_apply]; split_ifs; exacts [⟨le_rfl, hab.le⟩,
      ⟨hab.le, le_rfl⟩], hK0, hode⟩
  · exact ⟨hτ.1.trans hτ.2, (capNashK_def K₀ T a b).symm ▸ hK_pc1, (capNashV_def T b).symm ▸
      pc_ite_const hτ, fun t _ ↦ by rw [capNashV_apply]; split_ifs <;> norm_num, hK0, hode⟩

/-- Joint Lipschitz strip regularity of `capGameProblem`. -/
theorem capGame_isGameLipRegular {K₀ T a b : ℝ} (_hT : 0 ≤ T) :
    (capGameProblem K₀ T a b).IsGameLipRegular (capNashK K₀ T a b) := by
  let G := capGameProblem K₀ T a b
  refine (G.isGameLipRegular_iff _).mpr ⟨1, zero_lt_one,
    by simp only [G, capGameProblem_f₁]; fun_prop, by simp only [G, capGameProblem_f₂]; fun_prop,
    by simp only [G, capGameProblem_φ]; fun_prop, fun _ _ _ _ _ _ ↦ by
      simp only [G, capGameProblem_f₁, capGameProblem_f₂, capGameProblem_φ]
      exact ⟨by fun_prop, by fun_prop, by fun_prop⟩,
    by rw [show (fun q : ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ (fun z ↦ G.f₁ q.1 z q.2.2.1 q.2.2.2) q.2.1) =
          fun q ↦ (-q.2.2.1) • ContinuousLinearMap.id ℝ ℝ from funext fun q ↦
          fderiv_mul_eq (fun _ ↦ by simp [G]) q.2.1]; fun_prop,
    by rw [show (fun q : ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ (fun z ↦ G.f₂ q.1 z q.2.2.1 q.2.2.2) q.2.1) =
          fun q ↦ (-((1 - q.2.2.2) * (1 - q.2.2.1))) • ContinuousLinearMap.id ℝ ℝ from
          funext fun q ↦ fderiv_mul_eq (fun _ ↦ by simp [G]) q.2.1]; fun_prop,
    by rw [show (fun q : ℝ × ℝ × ℝ × ℝ ↦ fderiv ℝ (fun z ↦ G.φ q.1 z q.2.2.1 q.2.2.2) q.2.1) =
          fun q ↦ (q.2.2.2 * (1 - q.2.2.1)) • ContinuousLinearMap.id ℝ ℝ from funext fun q ↦
          fderiv_mul_eq (fun _ ↦ by simp [G]) q.2.1]; fun_prop⟩

/-- Explicit Nash adjoint verification (`KapSpiel7`–`KapSpiel11`) and uniqueness. -/
theorem capNash_pmp_and_adjoints {K₀ T a b : ℝ} (_hK₀ : 0 < K₀) (ha : 0 < a) (hab : a < b)
    (hb1 : b < 1) (hb2 : 1 / 2 < b) (hT : 1 / (1 - b) < T) :
    let G := capGameProblem K₀ T a b; let P₁ := G.player1Problem (capNashV T b)
    let P₂ := G.player2Problem (capNashU T a b); let KStar := capNashK K₀ T a b
    let uStar := capNashU T a b; let vStar := capNashV T b
    let p := capNashP T a b; let q := capNashQ T a b; let τ := capNashTau T b
    TauCeti.IsPiecewiseC1On p 0 T ∧ TauCeti.IsPiecewiseC1On q 0 T ∧
    p T = 0 ∧ q T = 0 ∧ p τ = b / (1 - b) ∧ 1 < p τ ∧ q τ = 1 ∧
    (∀ t ∈ Ico 0 τ, 1 < p t ∧ 1 < q t) ∧ (∀ t ∈ Icc τ T, q t ≤ 1) ∧
    (∀ t ∈ Icc 0 T, 0 ≤ p t ∧ 0 ≤ q t) ∧ (∀ t ∈ Icc 0 T, pwDeriv p T t = -gradient (fun y ↦
      standardPontryagin P₁.φ P₁.f t y (uStar t) (p t)) (KStar t) ∧ pwDeriv q T t = -gradient
      (fun y ↦ standardPontryagin P₂.φ P₂.f t y (vStar t) (q t)) (KStar t)) ∧
    (∀ t ∈ Icc 0 T, ∀ K > 0, (∀ v₁ ∈ G.U₁, standardPontryagin P₁.φ P₁.f t K v₁ (p t) ≤
      standardPontryagin P₁.φ P₁.f t K (uStar t) (p t)) ∧ (∀ v₂ ∈ G.U₂, standardPontryagin P₂.φ
      P₂.f t K v₂ (q t) ≤ standardPontryagin P₂.φ P₂.f t K (vStar t) (q t))) ∧
    (∀ p' q' : ℝ → ℝ, TauCeti.IsPiecewiseC1On p' 0 T → TauCeti.IsPiecewiseC1On q' 0 T →
      p' T = 0 → q' T = 0 → (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt p'
        (-gradient (fun y ↦ standardPontryagin P₁.φ P₁.f t y (uStar t) (p' t)) (KStar t)) t ∧
        HasDerivAt q' (-gradient (fun y ↦ standardPontryagin P₂.φ P₂.f t y (vStar t) (q' t))
          (KStar t)) t) → EqOn p' p (Icc 0 T) ∧ EqOn q' q (Icc 0 T)) := by
  intro G P₁ P₂ KStar uStar vStar p q τ
  have hτ := capNashTau_mem_Ioo hb1 hT; have hb0 : 0 < 1 - b := sub_pos.mpr hb1
  have ha0 : 0 < 1 - a := sub_pos.mpr (hab.trans hb1)
  have hTτ : T - capNashTau T b = 1 / (1 - b) := by rw [capNashTau_apply]; ring
  have hq_eq : q = fun t ↦ if t < capNashTau T b then
      1 * Real.exp ((1 - a) * (capNashTau T b - t)) - 0 else (1 - b) * (T - t) := by
    ext t; simp [q, capNashQ_apply]
  obtain ⟨hp_pc1, hp_pw⟩ := pc1_pwDeriv_exp_aff (r := 1 - a) (A := b / (1 - b) + a / (1 - a))
    (B := a / (1 - a)) (C := b) hτ (by rw [hTτ]; ring)
  rw [← capNashP_def T a b] at hp_pc1 hp_pw
  obtain ⟨hq_pc1, hq_pw⟩ := pc1_pwDeriv_exp_aff (r := 1 - a) (A := 1) (B := 0) (C := 1 - b)
    hτ (by rw [hTτ]; field_simp [hb0.ne']; ring)
  rw [← hq_eq] at hq_pc1 hq_pw
  have hpT : p T = 0 := by dsimp [p]; rw [capNashP_apply, ite_eq_right (not_lt.mpr hτ.2.le)]; simp
  have hqT : q T = 0 := by dsimp [q]; rw [capNashQ_apply, ite_eq_right (not_lt.mpr hτ.2.le)]; simp
  have hpτ : p τ = b / (1 - b) := by
    dsimp [p, τ]; rw [capNashP_apply, ite_eq_right (lt_irrefl _), hTτ]; ring
  have hqτ : q τ = 1 := by
    dsimp [q, τ]; rw [capNashQ_apply, ite_eq_right (lt_irrefl _), hTτ]; field_simp [hb0.ne']
  have hpτ_gt1 : 1 < p τ := by rw [hpτ, one_lt_div hb0]; linarith
  have hpq_lt : ∀ t ∈ Ico 0 τ, 1 < p t ∧ 1 < q t := fun t ht ↦ by
    have hexp := Real.one_lt_exp_iff.mpr (mul_pos ha0 (sub_pos.mpr ht.2))
    rw [show p t = (b / (1 - b) + a / (1 - a)) * Real.exp ((1 - a) * (τ - t)) - a / (1 - a) from
        (capNashP_apply T a b t).trans (ite_eq_left ht.2),
      show q t = Real.exp ((1 - a) * (τ - t)) from (capNashQ_apply T a b t).trans
        (ite_eq_left ht.2)]
    exact ⟨by nlinarith [mul_lt_mul_of_pos_left hexp (add_pos (div_pos (ha.trans hab) hb0)
      (div_pos ha ha0)), hpτ_gt1, hpτ], hexp⟩
  have hq_le : ∀ t ∈ Icc τ T, q t ≤ 1 := fun t ht ↦ by
    rw [show q t = (1 - b) * (T - t) from (capNashQ_apply T a b t).trans (ite_eq_right ht.1.not_gt)]
    calc (1 - b) * (T - t) ≤ (1 - b) * (T - capNashTau T b) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_left ht.1 T) hb0.le
      _ = 1 := by rw [hTτ]; field_simp [hb0.ne']
  have hpq_nn : ∀ t ∈ Icc 0 T, 0 ≤ p t ∧ 0 ≤ q t := fun t ht ↦ by
    by_cases h : t < τ
    · have := hpq_lt t ⟨ht.1, h⟩; exact ⟨by linarith, by linarith⟩
    · rw [show p t = b * (T - t) from (capNashP_apply T a b t).trans (ite_eq_right h),
        show q t = (1 - b) * (T - t) from (capNashQ_apply T a b t).trans (ite_eq_right h)]
      exact ⟨mul_nonneg (ha.trans hab).le (sub_nonneg.mpr ht.2),
        mul_nonneg hb0.le (sub_nonneg.mpr ht.2)⟩
  have hgrad1 (t y p0 : ℝ) := grad_lin_pontryagin (P := P₁) (t := t) (y := y) (p₀ := p0)
    (a := uStar t) (b := vStar t * (1 - uStar t)) (u := uStar t)
    (fun _ ↦ by simp only [P₁, G, DifferentialGameProblem.player1Problem_def, capGameProblem_f₁])
    (fun _ ↦ by
      simp only [P₁, G, DifferentialGameProblem.player1Problem_def, capGameProblem_φ]; rfl)
  have hgrad2 (t y q0 : ℝ) := grad_lin_pontryagin (P := P₂) (t := t) (y := y) (p₀ := q0)
    (a := (1 - vStar t) * (1 - uStar t)) (b := vStar t * (1 - uStar t)) (u := vStar t)
    (fun _ ↦ by
      simp only [P₂, G, DifferentialGameProblem.player2Problem_def, capGameProblem_f₂]; rfl)
    (fun _ ↦ by
      simp only [P₂, G, DifferentialGameProblem.player2Problem_def, capGameProblem_φ]; rfl)
  have hode_pq : ∀ t ∈ Icc 0 T, pwDeriv p T t = -gradient (fun y ↦ standardPontryagin P₁.φ P₁.f
      t y (uStar t) (p t)) (KStar t) ∧ pwDeriv q T t = -gradient (fun y ↦ standardPontryagin
      P₂.φ P₂.f t y (vStar t) (q t)) (KStar t) := fun t ht ↦ by
    rw [hgrad1, hgrad2, hp_pw t ht, hq_pw t ht]; by_cases h : t < capNashTau T b
    · simp only [p, q, uStar, vStar, capNashU_apply, capNashV_apply, capNashP_apply, capNashQ_apply,
        ite_eq_left h]; exact ⟨by field_simp [ha0.ne']; ring, by ring⟩
    · simp only [p, q, uStar, vStar, capNashU_apply, capNashV_apply, ite_eq_right h]
      exact ⟨by ring, by ring⟩
  have hmax_pq : ∀ t ∈ Icc 0 T, ∀ K > 0, (∀ v₁ ∈ G.U₁, standardPontryagin P₁.φ P₁.f t K v₁ (p t)
      ≤ standardPontryagin P₁.φ P₁.f t K (uStar t) (p t)) ∧ (∀ v₂ ∈ G.U₂, standardPontryagin P₂.φ
      P₂.f t K v₂ (q t) ≤ standardPontryagin P₂.φ P₂.f t K (vStar t) (q t)) := fun t ht K hK ↦ by
    simp only [standardPontryagin_apply, P₁, P₂, G, capGameProblem_U₁, capGameProblem_U₂,
      DifferentialGameProblem.player1Problem_def, DifferentialGameProblem.player2Problem_def,
      capGameProblem_φ, capGameProblem_f₁, capGameProblem_f₂, RCLike.inner_apply, conj_trivial]
    dsimp only [uStar, vStar]; rw [capNashU_apply, capNashV_apply]
    by_cases h : t < τ
    · obtain ⟨hp1, hq1⟩ := hpq_lt t ⟨ht.1, h⟩; dsimp only [τ] at h; simp only [ite_eq_left h]
      exact ⟨fun v₁ hv₁ ↦ by linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hp1.le)
          (sub_nonneg.mpr hv₁.1)) hK.le],
        fun v₂ hv₂ ↦ by linarith [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1.le)
          (sub_nonneg.mpr hv₂.2)) ha0.le) hK.le]⟩
    · have hq1 := hq_le t ⟨not_lt.mp h, ht.2⟩; dsimp only [τ] at h; simp only [ite_eq_right h]
      exact ⟨fun v₁ hv₁ ↦ by linarith [mul_nonneg (sub_nonneg.mpr hv₁.2) hK.le],
        fun v₂ hv₂ ↦ by linarith [mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hq1)
          hv₂.1) hb0.le) hK.le]⟩
  have huniq : ∀ p' q' : ℝ → ℝ, TauCeti.IsPiecewiseC1On p' 0 T → TauCeti.IsPiecewiseC1On q' 0 T →
      p' T = 0 → q' T = 0 → (∃ F : Finset ℝ, ∀ t ∈ Ioo 0 T \ (F : Set ℝ), HasDerivAt p'
        (-gradient (fun y ↦ standardPontryagin P₁.φ P₁.f t y (uStar t) (p' t)) (KStar t)) t ∧
        HasDerivAt q' (-gradient (fun y ↦ standardPontryagin P₂.φ P₂.f t y (vStar t) (q' t))
          (KStar t)) t) → EqOn p' p (Icc 0 T) ∧ EqOn q' q (Icc 0 T) :=
    fun p' q' hp' hq' hp'T hq'T ⟨F, hF⟩ ↦ by
      have hg_pc : IsPiecewiseContinuousOn (fun t ↦ -(vStar t * (1 - uStar t))) 0 T :=
        ((pc_ite_const hτ).prodMk ((pc_const 0 T 1).sub (pc_ite_const hτ))).comp_continuous
          (continuous_fst.mul continuous_snd).neg
      have hdiff_eq (y₀ y : ℝ → ℝ) (hy₀ : TauCeti.IsPiecewiseC1On y₀ 0 T)
          (hy : TauCeti.IsPiecewiseC1On y 0 T) (hy₀T : y₀ T = 0) (hyT : y T = 0)
          (hode_d : ∃ Fy : Finset ℝ, ∀ t ∈ Ioo 0 T \ (Fy : Set ℝ), HasDerivAt (fun s ↦ y₀ s - y s)
            (-(vStar t * (1 - uStar t)) * (y₀ t - y t)) t) : EqOn y₀ y (Icc 0 T) := fun t ht ↦
        sub_eq_zero.mp (linear_ode_zero_terminal (hτ.1.trans hτ.2) (hy₀.sub hy) hg_pc
          (by simp [hy₀T, hyT]) hode_d ht)
      obtain ⟨Fp, _, hFp⟩ := exists_finset_pwDeriv_eq_deriv hp_pc1 (hτ.1.trans hτ.2).le
      obtain ⟨Fq, _, hFq⟩ := exists_finset_pwDeriv_eq_deriv hq_pc1 (hτ.1.trans hτ.2).le
      refine ⟨hdiff_eq p' p hp' hp_pc1 hp'T hpT ⟨F ∪ Fp, fun t ht ↦ ?_⟩,
          hdiff_eq q' q hq' hq_pc1 hq'T hqT ⟨F ∪ Fq, fun t ht ↦ ?_⟩⟩
      · have h1 := (hF t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ h))⟩).1
        have h2 := hFp t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right _ h))⟩
        have h2' := h2.1.hasDerivAt.congr_deriv (h2.2.symm.trans (hode_pq t (Ioo_subset_Icc_self
          ht.1)).1)
        rw [hgrad1] at h1 h2'; exact (h1.sub h2').congr_deriv (by ring)
      · have h1 := (hF t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ h))⟩).2
        have h2 := hFq t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right _ h))⟩
        have h2' := h2.1.hasDerivAt.congr_deriv (h2.2.symm.trans (hode_pq t (Ioo_subset_Icc_self
          ht.1)).2)
        rw [hgrad2] at h1 h2'; exact (h1.sub h2').congr_deriv (by ring)
  exact ⟨hp_pc1, hq_pc1, hpT, hqT, hpτ, hpτ_gt1, hqτ, hpq_lt, hq_le, hpq_nn, hode_pq, hmax_pq,
    huniq⟩

/-- **Global open-loop Nash equilibrium verification** via `arrow_sufficient_condition_global`. -/
theorem capNash_isDifferentialGameNash {K₀ T a b : ℝ} (hK₀ : 0 < K₀) (ha : 0 < a) (hab : a < b)
    (hb1 : b < 1) (hb2 : 1 / 2 < b) (hT : 1 / (1 - b) < T) :
    (capGameProblem K₀ T a b).IsDifferentialGameNash
      (capNashK K₀ T a b) (capNashU T a b) (capNashV T b) := by
  let G := capGameProblem K₀ T a b
  let KStar := capNashK K₀ T a b; let uStar := capNashU T a b; let vStar := capNashV T b
  have hτ := capNashTau_mem_Ioo hb1 hT
  have hb0 : 0 < 1 - b := sub_pos.mpr hb1; have ha0 : 0 < 1 - a := sub_pos.mpr (hab.trans hb1)
  have hTτ : T - capNashTau T b = 1 / (1 - b) := by rw [capNashTau_apply]; ring
  obtain ⟨hadm1, hadm2⟩ := capNash_admissible (K₀ := K₀) hab hb1 hT
  obtain ⟨_, _, _, _, hpτ, hpτ_gt1, _, hpq_lt, hq_le, _, _, _, _⟩ :=
    capNash_pmp_and_adjoints hK₀ ha hab hb1 hb2 hT
  have hKStar_ge : ∀ t ∈ Icc 0 T, K₀ ≤ KStar t :=
    fun t ht ↦ exp_piecewise_ge hK₀.le hτ.1.le ha0.le ht
  have hKStar_L : ∀ t ∈ Icc 0 (capNashTau T b),
      pwDeriv KStar (capNashTau T b) t = (1 - a) * KStar t := fun t ht ↦ by
    dsimp only [KStar]; rw [capNashK_def K₀ T a b, pwDeriv_exp_const_left ht]; dsimp only
    split_ifs with hlt <;> [rfl; rw [le_antisymm ht.2 (not_lt.mp hlt)]]
  let pL t :=
    (b / (1 - b) + a / (1 - a)) * Real.exp ((1 - a) * (capNashTau T b - t)) - a / (1 - a)
  have hpL_ge : ∀ t ∈ Icc 0 (capNashTau T b), 1 < pL t := fun t ht ↦ by
    rcases ht.2.eq_or_lt with htm | hlt
    · rw [htm]; dsimp [pL]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]; linarith [hpτ_gt1, hpτ]
    · have h1 := (hpq_lt t ⟨ht.1, hlt⟩).1; rwa [capNashP_apply, ite_eq_left hlt] at h1
  have hP1 : G.player1Problem vStar = ⟨0, T, K₀, Icc a b,
      (fun t K u ↦ -((if t < capNashTau T b then u else u) * K)),
      (fun t K u ↦ (if t < capNashTau T b then 1 - u else 0) * K), fun _ ↦ 0⟩ := by
    simp only [G, DifferentialGameProblem.player1Problem_def, capGameProblem_t₀,
      capGameProblem_t₁, capGameProblem_x₀, capGameProblem_U₁, capGameProblem_f₁, capGameProblem_φ]
    congr 1; · funext t K u; split_ifs <;> ring
    · funext t K u; simp only [vStar, capNashV_apply]; split_ifs <;> ring
  have hmin1 : (G.player1Problem vStar).IsGlobalMin KStar uStar := by
    rw [hP1]
    refine scalar_linear_split2_globalMin id (fun u ↦ 1 - u) id (fun _ ↦ 0) pL hτ hK₀
      isClosed_Icc ⟨le_rfl, hab.le⟩ continuous_id (continuous_const.sub continuous_id)
      continuous_id continuous_const (fun u hu ↦ sub_nonneg.mpr (hu.2.trans hb1.le))
      (fun _ _ ↦ le_rfl) (hP1 ▸ hadm1) hKStar_ge hKStar_L (fun t ↦ capNashU_apply T a b t) rfl
      (TauCeti.IsPiecewiseC1On.of_contDiffOn (((contDiff_const.mul
        ((Real.contDiff_exp (n := 1)).comp (contDiff_const.mul (contDiff_const.sub
        contDiff_id)))).sub contDiff_const).contDiffOn))
      (by dsimp [pL]; rw [sub_self, mul_zero, Real.exp_zero, mul_one, hTτ]; ring)
      (fun t ht ↦ by
        have hd : HasDerivAt pL (-(pL t * (1 - a) + a)) t :=
          (((((hasDerivAt_id' t).const_sub (capNashTau T b)).const_mul (1 - a)).exp.const_mul
            (b / (1 - b) + a / (1 - a))).sub_const (a / (1 - a))).congr_deriv
              (by dsimp [pL]; field_simp [ha0.ne']; ring)
        rw [pwDeriv_eq_deriv_of_differentiableAt hd.differentiableAt ht.2, hd.deriv]; simp)
      (fun t ht v hv ↦ by
        simp only [id_eq]
        linarith [mul_nonneg (sub_nonneg.mpr (hpL_ge t ht).le) (sub_nonneg.mpr hv.1)])
      (fun _ _ v hv ↦ by simp only [id_eq]; linarith [hv.2])
  let qL t := Real.exp ((1 - a) * (capNashTau T b - t))
  have hP2 : G.player2Problem uStar = ⟨0, T, K₀, Icc 0 1,
      (fun t K v ↦ -((if t < capNashTau T b then (1 - v) * (1 - a) else (1 - v) * (1 - b)) * K)),
      (fun t K v ↦ (if t < capNashTau T b then v * (1 - a) else v * (1 - b)) * K),
      fun _ ↦ 0⟩ := by
    simp only [G, DifferentialGameProblem.player2Problem_def, capGameProblem_t₀,
      capGameProblem_t₁, capGameProblem_x₀, capGameProblem_U₂, capGameProblem_f₂, capGameProblem_φ]
    congr 1 <;> (funext t K v; simp only [uStar, capNashU_apply]; split_ifs <;> ring)
  have hmin2 : (G.player2Problem uStar).IsGlobalMin KStar vStar := by
    rw [hP2]
    refine scalar_linear_split2_globalMin (fun v ↦ (1 - v) * (1 - a)) (fun v ↦ v * (1 - a))
      (fun v ↦ (1 - v) * (1 - b)) (fun v ↦ v * (1 - b)) qL hτ hK₀ isClosed_Icc
      ⟨zero_le_one, le_rfl⟩ (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (fun v hv ↦ mul_nonneg hv.1 ha0.le) (fun v hv ↦ mul_nonneg hv.1 hb0.le) (hP2 ▸ hadm2)
      hKStar_ge (fun t ht ↦ by simpa using hKStar_L t ht) (fun t ↦ capNashV_apply T b t) (by ring)
      (TauCeti.IsPiecewiseC1On.of_contDiffOn (((Real.contDiff_exp (n := 1)).comp
        (contDiff_const.mul (contDiff_const.sub contDiff_id))).contDiffOn))
      (by dsimp [qL]; rw [sub_self, mul_zero, Real.exp_zero, hTτ]; field_simp [hb0.ne']; ring)
      (fun t ht ↦ by
        have hd : HasDerivAt qL (-(qL t * (1 * (1 - a)) + (1 - 1) * (1 - a))) t :=
          ((((hasDerivAt_id' t).const_sub (capNashTau T b)).const_mul (1 - a)).exp).congr_deriv
            (by dsimp [qL]; ring)
        rw [pwDeriv_eq_deriv_of_differentiableAt hd.differentiableAt ht.2, hd.deriv])
      (fun t ht v hv ↦ by
        have h1 := Real.one_le_exp (mul_nonneg ha0.le (sub_nonneg.mpr ht.2)); dsimp only [qL] at *
        linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr hv.2)) ha0.le])
      (fun t ht v hv ↦ by
        have hqR_le : (1 - b) * (T - t) ≤ 1 := by
          have := hq_le t ht; rwa [capNashQ_apply, ite_eq_right ht.1.not_gt] at this
        linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hqR_le) hv.1) hb0.le])
  exact (G.isDifferentialGameNash_iff _ _ _).mpr ⟨hmin1, hmin2⟩

/-- **Strong local open-loop Nash equilibrium verification**. -/
theorem capNash_isLocalDifferentialGameNash {K₀ T a b : ℝ} (hK₀ : 0 < K₀) (ha : 0 < a)
    (hab : a < b) (hb1 : b < 1) (hb2 : 1 / 2 < b) (hT : 1 / (1 - b) < T) :
    (capGameProblem K₀ T a b).IsLocalDifferentialGameNash
      (capNashK K₀ T a b) (capNashU T a b) (capNashV T b) :=
  (capNash_isDifferentialGameNash hK₀ ha hab hb1 hb2 hT).isLocalDifferentialGameNash

/-- Direct `differential_game_nash_pmp` consequence identifying the PMP adjoints with
`(capNashP, capNashQ)` on `[0, T]`. -/
theorem capNash_differential_game_nash_pmp {K₀ T a b : ℝ} (hK₀ : 0 < K₀) (ha : 0 < a)
    (hab : a < b) (hb1 : b < 1) (hb2 : 1 / 2 < b) (hT : 1 / (1 - b) < T) :
    let G := capGameProblem K₀ T a b
    let KStar := capNashK K₀ T a b
    let uStar := capNashU T a b
    let vStar := capNashV T b
    ∃ (p₁ p₂ : ℝ → ℝ) (F : Finset ℝ), (F : Set ℝ) ⊆ Icc 0 T ∧
      TauCeti.IsPiecewiseC1On p₁ 0 T ∧ TauCeti.IsPiecewiseC1On p₂ 0 T ∧
      p₁ T = 0 ∧ p₂ T = 0 ∧
      (∀ t ∈ Icc 0 T,
        pwDeriv p₁ T t = -gradient (fun y ↦ standardPontryagin
          (fun s x u₁ ↦ G.φ s x u₁ (vStar s)) (fun s x u₁ ↦ G.f₁ s x u₁ (vStar s))
          t y (uStar t) (p₁ t)) (KStar t) ∧
        pwDeriv p₂ T t = -gradient (fun y ↦ standardPontryagin
          (fun s x u₂ ↦ G.φ s x (uStar s) u₂) (fun s x u₂ ↦ G.f₂ s x (uStar s) u₂)
          t y (vStar t) (p₂ t)) (KStar t)) ∧
      (∀ t ∈ Icc 0 T \ (F : Set ℝ),
        (∀ v₁ ∈ G.U₁, standardPontryagin (fun s x u₁ ↦ G.φ s x u₁ (vStar s))
          (fun s x u₁ ↦ G.f₁ s x u₁ (vStar s)) t (KStar t) v₁ (p₁ t) ≤
          standardPontryagin (fun s x u₁ ↦ G.φ s x u₁ (vStar s))
            (fun s x u₁ ↦ G.f₁ s x u₁ (vStar s)) t (KStar t) (uStar t) (p₁ t)) ∧
        (∀ v₂ ∈ G.U₂, standardPontryagin (fun s x u₂ ↦ G.φ s x (uStar s) u₂)
          (fun s x u₂ ↦ G.f₂ s x (uStar s) u₂) t (KStar t) v₂ (p₂ t) ≤
          standardPontryagin (fun s x u₂ ↦ G.φ s x (uStar s) u₂)
            (fun s x u₂ ↦ G.f₂ s x (uStar s) u₂) t (KStar t) (vStar t) (p₂ t))) ∧
      EqOn p₁ (capNashP T a b) (Icc 0 T) ∧ EqOn p₂ (capNashQ T a b) (Icc 0 T) := by
  intro G KStar uStar vStar
  have hτ := capNashTau_mem_Ioo hb1 hT
  obtain ⟨p₁, p₂, F, hF_sub, hp₁_pc1, hp₂_pc1, hp₁T, hp₂T, hpw, hmax, _⟩ :=
    differential_game_nash_pmp (capNash_isLocalDifferentialGameNash hK₀ ha hab hb1 hb2 hT)
      (capGame_isGameLipRegular (hτ.1.trans hτ.2).le)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, huniq⟩ :=
    capNash_pmp_and_adjoints hK₀ ha hab hb1 hb2 hT
  obtain ⟨Fp₁, _, hFp₁⟩ := exists_finset_pwDeriv_eq_deriv hp₁_pc1 (hτ.1.trans hτ.2).le
  obtain ⟨Fp₂, _, hFp₂⟩ := exists_finset_pwDeriv_eq_deriv hp₂_pc1 (hτ.1.trans hτ.2).le
  have heq : EqOn p₁ (capNashP T a b) (Icc 0 T) ∧ EqOn p₂ (capNashQ T a b) (Icc 0 T) := by
    refine huniq p₁ p₂ hp₁_pc1 hp₂_pc1 hp₁T hp₂T ⟨Fp₁ ∪ Fp₂, fun t ht ↦ ?_⟩
    have h1 := hFp₁ t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ h))⟩
    have h2 := hFp₂ t ⟨ht.1, fun h ↦ ht.2 (Finset.mem_coe.mpr (Finset.mem_union_right _ h))⟩
    exact ⟨by simpa [DifferentialGameProblem.player1Problem_def] using
        h1.1.hasDerivAt.congr_deriv (h1.2.symm.trans (hpw t (Ioo_subset_Icc_self ht.1)).1),
      by simpa [DifferentialGameProblem.player2Problem_def] using
        h2.1.hasDerivAt.congr_deriv (h2.2.symm.trans (hpw t (Ioo_subset_Icc_self ht.1)).2)⟩
  exact ⟨p₁, p₂, F, hF_sub, hp₁_pc1, hp₂_pc1, hp₁T, hp₂T, hpw, hmax, heq⟩

/-- Explicit Nash payoffs `J_W`, `J_C` (`KapSpiel12`) and total payoff `J_W + J_C`
(`KapSpiel14`). -/
theorem capNash_payoffs {K₀ T a b : ℝ} (hab : a < b) (hb1 : b < 1) (hT : 1 / (1 - b) < T) :
    let KStar := capNashK K₀ T a b; let uStar := capNashU T a b
    let vStar := capNashV T b; let τ := capNashTau T b
    capPayoffW T KStar uStar =
      (a / (1 - a) + b / (1 - b)) * K₀ * Real.exp ((1 - a) * τ) - a / (1 - a) * K₀ ∧
    capPayoffC T KStar uStar vStar = K₀ * Real.exp ((1 - a) * τ) ∧
    capPayoffW T KStar uStar + capPayoffC T KStar uStar vStar =
      (1 / (1 - a) + b / (1 - b)) * K₀ * Real.exp ((1 - a) * τ) - a / (1 - a) * K₀ := by
  intro KStar uStar vStar τ; have hτ := capNashTau_mem_Ioo hb1 hT
  have hb0 : 0 < 1 - b := sub_pos.mpr hb1; have ha0 : 0 < 1 - a := sub_pos.mpr (hab.trans hb1)
  have hTτ : T - τ = 1 / (1 - b) := by dsimp [τ]; rw [capNashTau_apply]; ring
  have hJW : capPayoffW T KStar uStar =
      (a / (1 - a) + b / (1 - b)) * K₀ * Real.exp ((1 - a) * τ) - a / (1 - a) * K₀ := by
    rw [capPayoffW_apply, show (∫ t in (0 : ℝ)..T, uStar t * KStar t) = ∫ t in (0 : ℝ)..T,
        if t < τ then a * (K₀ * Real.exp ((1 - a) * t)) else b * (K₀ * Real.exp ((1 - a) * τ))
        from intervalIntegral.integral_congr fun t _ ↦ by
          dsimp [uStar, KStar]; rw [capNashU_apply, capNashK_apply]; split_ifs <;> ring,
      integral_piecewise_exp hτ ha0.ne', hTτ]; field_simp [ha0.ne', hb0.ne']; ring
  have hJC : capPayoffC T KStar uStar vStar = K₀ * Real.exp ((1 - a) * τ) := by
    rw [capPayoffC_apply, show (∫ t in (0 : ℝ)..T, (1 - vStar t) * (1 - uStar t) * KStar t) =
        ∫ t in (0 : ℝ)..T, if t < τ then 0 * (K₀ * Real.exp ((1 - a) * t))
          else (1 - b) * (K₀ * Real.exp ((1 - a) * τ)) from
        intervalIntegral.integral_congr fun t _ ↦ by
          dsimp [uStar, vStar, KStar]
          rw [capNashU_apply, capNashV_apply, capNashK_apply]; split_ifs <;> ring,
      integral_piecewise_exp hτ ha0.ne', hTτ]; field_simp [hb0.ne']; ring
  have ha1 : a / (1 - a) + 1 = 1 / (1 - a) := by field_simp [ha0.ne']; ring
  exact ⟨hJW, hJC, by rw [hJW, hJC]; linear_combination (K₀ * Real.exp ((1 - a) * τ)) * ha1⟩

end NoncooperativeGame

/-! ### Cooperative Problem, Comparison, and `1-7-Kapitalismusspiel.tex:185` Erratum -/

section CooperativeProblem

/-- Cooperative joint control problem (`1-7-Kapitalismusspiel.tex:174-182`). -/
def capCoopProblem (K₀ T a : ℝ) : StandardControlProblem ℝ ℝ where
  t₀ := 0; t₁ := T; x₀ := K₀; U := Icc 0 (1 - a)
  f := fun _ K w ↦ -((1 - w) * K); φ := fun _ K w ↦ w * K; S := fun _ ↦ 0
lemma capCoopProblem_def (K₀ T a : ℝ) : capCoopProblem K₀ T a = ⟨0, T, K₀, Icc 0 (1 - a),
    (fun _ K w ↦ -((1 - w) * K)), (fun _ K w ↦ w * K), fun _ ↦ 0⟩ := by rfl
@[simp] lemma capCoopProblem_t₀ (K₀ T a : ℝ) : (capCoopProblem K₀ T a).t₀ = 0 := by rfl
@[simp] lemma capCoopProblem_t₁ (K₀ T a : ℝ) : (capCoopProblem K₀ T a).t₁ = T := by rfl
@[simp] lemma capCoopProblem_x₀ (K₀ T a : ℝ) : (capCoopProblem K₀ T a).x₀ = K₀ := by rfl
@[simp] lemma capCoopProblem_U (K₀ T a : ℝ) : (capCoopProblem K₀ T a).U = Icc 0 (1 - a) := by rfl
@[simp] lemma capCoopProblem_f (K₀ T a t K w : ℝ) :
    (capCoopProblem K₀ T a).f t K w = -((1 - w) * K) := by rfl
@[simp] lemma capCoopProblem_φ (K₀ T a t K w : ℝ) :
    (capCoopProblem K₀ T a).φ t K w = w * K := by rfl
@[simp] lemma capCoopProblem_S (K₀ T a K : ℝ) : (capCoopProblem K₀ T a).S K = 0 := by rfl

/-- Cooperative joint payoff `J(K, w) = ∫₀ᵀ (1 - w(t)) K(t) dt`. -/
noncomputable def capCoopPayoff (T : ℝ) (K w : ℝ → ℝ) : ℝ := ∫ t in (0 : ℝ)..T, (1 - w t) * K t
lemma capCoopPayoff_def (T : ℝ) :
    capCoopPayoff T = fun K w ↦ ∫ t in (0 : ℝ)..T, (1 - w t) * K t := by rfl
@[simp, grind =] lemma capCoopPayoff_apply (T : ℝ) (K w : ℝ → ℝ) :
    capCoopPayoff T K w = ∫ t in (0 : ℝ)..T, (1 - w t) * K t := by rfl

/-- Cooperative payoff equals the negative objective of `capCoopProblem`. -/
theorem capCoopPayoff_eq_neg_objective (K₀ T a : ℝ) (K w : ℝ → ℝ) :
    capCoopPayoff T K w = -(capCoopProblem K₀ T a).objective K w := by
  simp [StandardControlProblem.objective_apply, intervalIntegral.integral_neg]

/-- Exact reduction (`1-7-Kapitalismusspiel.tex:168-173`): `J_W + J_C = J(K, v(1 - u))` and
control-set correspondence `[a, b] × [0, 1]` ↔ `[0, 1 - a]`. -/
theorem capGame_sum_payoffs_eq_coop {T a b : ℝ} (hab : a < b) (hb1 : b < 1)
    {K u v : ℝ → ℝ} (hT : 0 ≤ T) (hK : ContinuousOn K (Icc 0 T))
    (hu : IsPiecewiseContinuousOn u 0 T) (hv : IsPiecewiseContinuousOn v 0 T) :
    capPayoffW T K u + capPayoffC T K u v = capCoopPayoff T K (fun t ↦ v t * (1 - u t)) ∧
    (∀ t, u t ∈ Icc a b → v t ∈ Icc 0 1 → v t * (1 - u t) ∈ Icc 0 (1 - a)) ∧
    (∀ w ∈ Icc 0 (1 - a), a ∈ Icc a b ∧ w / (1 - a) ∈ Icc 0 1 ∧
      (w / (1 - a)) * (1 - a) = w) := by
  have h1 : IntervalIntegrable (fun t ↦ u t * K t) volume 0 T :=
    (hu.prodMk (isPiecewiseContinuousOn_of_continuousOn hK)).comp_continuous
      continuous_mul |>.intervalIntegrable hT
  have h2 : IntervalIntegrable (fun t ↦ (1 - v t) * (1 - u t) * K t) volume 0 T :=
    ((((pc_const 0 T 1).sub hv).prodMk ((pc_const 0 T 1).sub hu)).comp_continuous
      (continuous_fst.mul continuous_snd) |>.prodMk
      (isPiecewiseContinuousOn_of_continuousOn hK)).comp_continuous
      continuous_mul |>.intervalIntegrable hT
  have hsum : capPayoffW T K u + capPayoffC T K u v =
      capCoopPayoff T K (fun t ↦ v t * (1 - u t)) := by
    simp only [capPayoffW_apply, capPayoffC_apply, capCoopPayoff_apply]
    rw [← intervalIntegral.integral_add h1 h2]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have ha0 : 0 < 1 - a := sub_pos.mpr (hab.trans hb1)
  refine ⟨hsum, fun t hu' hv' ↦ ⟨mul_nonneg hv'.1 (by linarith [hu'.2, hb1]), ?_⟩,
    fun w hw ↦ ⟨⟨le_rfl, hab.le⟩, ⟨div_nonneg hw.1 ha0.le, (div_le_one ha0).mpr hw.2⟩,
      div_mul_cancel₀ w ha0.ne'⟩⟩
  calc v t * (1 - u t) ≤ 1 * (1 - a) :=
        mul_le_mul hv'.2 (by linarith [hu'.1]) (by linarith [hu'.2, hb1]) zero_le_one
    _ = 1 - a := one_mul _

/-- True cooperative optimal control `w_*(t) = 1 - a` on `[0, T - 1)` and `0` on `[T - 1, T]`. -/
noncomputable def capCoopW (T a t : ℝ) : ℝ := if t < T - 1 then 1 - a else 0
lemma capCoopW_def (T a : ℝ) : capCoopW T a = fun t ↦ if t < T - 1 then 1 - a else 0 := by rfl
@[simp, grind =] lemma capCoopW_apply (T a t : ℝ) :
    capCoopW T a t = if t < T - 1 then 1 - a else 0 := by rfl

/-- Cooperative optimal capital trajectory `K_*` (`1-7-Kapitalismusspiel.tex:186`). -/
noncomputable def capCoopK (K₀ T a t : ℝ) : ℝ :=
  if t < T - 1 then K₀ * Real.exp ((1 - a) * t) else K₀ * Real.exp ((1 - a) * (T - 1))
lemma capCoopK_def (K₀ T a : ℝ) : capCoopK K₀ T a = fun t ↦ if t < T - 1 then
    K₀ * Real.exp ((1 - a) * t) else K₀ * Real.exp ((1 - a) * (T - 1)) := by rfl
@[simp, grind =] lemma capCoopK_apply (K₀ T a t : ℝ) : capCoopK K₀ T a t =
    if t < T - 1 then K₀ * Real.exp ((1 - a) * t) else K₀ * Real.exp ((1 - a) * (T - 1)) := by rfl

/-- Cooperative adjoint trajectory `p`. -/
noncomputable def capCoopP (T a t : ℝ) : ℝ :=
  if t < T - 1 then (1 / (1 - a)) * Real.exp ((1 - a) * (T - 1 - t)) - a / (1 - a) else T - t
lemma capCoopP_def (T a : ℝ) : capCoopP T a = fun t ↦ if t < T - 1 then
    (1 / (1 - a)) * Real.exp ((1 - a) * (T - 1 - t)) - a / (1 - a) else T - t := by rfl
@[simp, grind =] lemma capCoopP_apply (T a t : ℝ) : capCoopP T a t = if t < T - 1 then
    (1 / (1 - a)) * Real.exp ((1 - a) * (T - 1 - t)) - a / (1 - a) else T - t := by rfl

/-- Admissibility of `(capCoopK, capCoopW)` in `capCoopProblem`. -/
theorem capCoop_admissible {K₀ T a : ℝ} (ha1 : a < 1) (hT : 1 < T) :
    (capCoopProblem K₀ T a).IsAdmissible (capCoopK K₀ T a) (capCoopW T a) := by
  have hm : T - 1 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  obtain ⟨hK_pc1, hK_pw⟩ := pc1_pwDeriv_exp_const hm
  have hK0 : capCoopK K₀ T a 0 = K₀ := by rw [capCoopK_apply, ite_eq_left hm.1]; simp
  have hode : ∀ t ∈ Icc 0 T, pwDeriv (capCoopK K₀ T a) T t =
      capCoopW T a t * capCoopK K₀ T a t := fun t ht ↦ by
    rw [show capCoopK K₀ T a = _ from capCoopK_def K₀ T a, hK_pw t ht]
    simp only [capCoopW_apply]; split_ifs <;> ring
  simp only [StandardControlProblem.isAdmissible_iff, capCoopProblem_t₀, capCoopProblem_t₁,
    capCoopProblem_x₀, capCoopProblem_U, capCoopProblem_φ]
  exact ⟨by linarith, (capCoopK_def K₀ T a).symm ▸ hK_pc1,
    (capCoopW_def T a).symm ▸ pc_ite_const hm, fun t _ ↦ by
      rw [capCoopW_apply]; split_ifs; exacts [⟨sub_nonneg.mpr ha1.le, le_rfl⟩,
      ⟨le_rfl, sub_nonneg.mpr ha1.le⟩], hK0, hode⟩

/-- Cooperative adjoint verification and PMP maximum condition. -/
theorem capCoop_pmp_and_adjoint {K₀ T a : ℝ} (_ha : 0 < a) (ha1 : a < 1) (hT : 1 < T) :
    let P := capCoopProblem K₀ T a; let KStar := capCoopK K₀ T a
    let wStar := capCoopW T a; let p := capCoopP T a
    TauCeti.IsPiecewiseC1On p 0 T ∧ p T = 0 ∧ p (T - 1) = 1 ∧
    (∀ t ∈ Ico 0 (T - 1), 1 < p t) ∧ (∀ t ∈ Icc (T - 1) T, p t ≤ 1) ∧
    (∀ t ∈ Icc 0 T, 0 ≤ p t) ∧
    (∀ t ∈ Icc 0 T, pwDeriv p T t = -gradient
      (fun y ↦ standardPontryagin P.φ P.f t y (wStar t) (p t)) (KStar t)) ∧
    (∀ t ∈ Icc 0 T, ∀ K > 0, ∀ v ∈ P.U,
      standardPontryagin P.φ P.f t K v (p t) ≤
        standardPontryagin P.φ P.f t K (wStar t) (p t)) := by
  intro P KStar wStar p; have hm : T - 1 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have ha0 : 0 < 1 - a := sub_pos.mpr ha1
  have hp_eq : p = fun t ↦ if t < T - 1 then
      (1 / (1 - a)) * Real.exp ((1 - a) * (T - 1 - t)) - a / (1 - a) else 1 * (T - t) := by
    ext t; simp [p, capCoopP_apply]
  obtain ⟨hp_pc1, hp_pw⟩ := pc1_pwDeriv_exp_aff (r := 1 - a) (A := 1 / (1 - a)) (B := a / (1 - a))
    (C := 1) hm (by field_simp [ha0.ne']; ring)
  rw [← hp_eq] at hp_pc1 hp_pw
  have hpT : p T = 0 := by dsimp [p]; rw [capCoopP_apply, ite_eq_right (by linarith), sub_self]
  have hp1 : p (T - 1) = 1 := by dsimp [p]; rw [capCoopP_apply, ite_eq_right (lt_irrefl _)]; ring
  have hp_gt : ∀ t ∈ Ico 0 (T - 1), 1 < p t := fun t ht ↦ by
    have hexp := Real.one_lt_exp_iff.mpr (mul_pos ha0 (sub_pos.mpr ht.2))
    rw [show p t = (1 / (1 - a)) * Real.exp ((1 - a) * (T - 1 - t)) - a / (1 - a) from
      (capCoopP_apply T a t).trans (ite_eq_left ht.2)]
    have h1 : 1 / (1 - a) - a / (1 - a) = 1 := by field_simp [ha0.ne']
    nlinarith [mul_lt_mul_of_pos_left hexp (one_div_pos.mpr ha0)]
  have hp_le : ∀ t ∈ Icc (T - 1) T, p t ≤ 1 := fun t ht ↦ by
    rw [show p t = T - t from (capCoopP_apply T a t).trans (ite_eq_right ht.1.not_gt)]
    linarith [ht.1]
  have hp_nn : ∀ t ∈ Icc 0 T, 0 ≤ p t := fun t ht ↦ by
    by_cases h : t < T - 1
    · linarith [hp_gt t ⟨ht.1, h⟩]
    · rw [show p t = T - t from (capCoopP_apply T a t).trans (ite_eq_right h)]; linarith [ht.2]
  have hp_ode : ∀ t ∈ Icc 0 T, pwDeriv p T t = -gradient
      (fun y ↦ standardPontryagin P.φ P.f t y (wStar t) (p t)) (KStar t) := fun t ht ↦ by
    rw [grad_lin_pontryagin (a := 1 - wStar t) (b := wStar t)
        (fun _ ↦ by simp only [P, capCoopProblem_f])
        (fun _ ↦ by simp only [P, capCoopProblem_φ]), hp_pw t ht]
    by_cases h : t < T - 1
    · simp only [p, wStar, capCoopP_apply, capCoopW_apply, ite_eq_left h]
      field_simp [ha0.ne']; ring
    · simp only [wStar, capCoopW_apply, ite_eq_right h]; ring
  have hmax : ∀ t ∈ Icc 0 T, ∀ K > 0, ∀ v ∈ P.U,
      standardPontryagin P.φ P.f t K v (p t) ≤
        standardPontryagin P.φ P.f t K (wStar t) (p t) := fun t ht K hK v hv ↦ by
    simp only [standardPontryagin_apply, P, capCoopProblem_φ, capCoopProblem_f, capCoopProblem_U,
      RCLike.inner_apply, conj_trivial] at hv ⊢
    by_cases h : t < T - 1
    · have hp1' := hp_gt t ⟨ht.1, h⟩; rw [show wStar t = 1 - a from ite_eq_left h]
      linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hp1'.le) (sub_nonneg.mpr hv.2)) hK.le]
    · have hp1' := hp_le t ⟨not_lt.mp h, ht.2⟩; rw [show wStar t = 0 from ite_eq_right h]
      linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hp1') hv.1) hK.le]
  exact ⟨hp_pc1, hpT, hp1, hp_gt, hp_le, hp_nn, hp_ode, hmax⟩

/-- **Global optimality for the cooperative problem** via `arrow_sufficient_condition_global`. -/
theorem capCoop_globalMin {K₀ T a : ℝ} (hK₀ : 0 < K₀) (ha : 0 < a) (ha1 : a < 1) (hT : 1 < T) :
    (capCoopProblem K₀ T a).IsGlobalMin (capCoopK K₀ T a) (capCoopW T a) := by
  let P := capCoopProblem K₀ T a; let wStar := capCoopW T a; let p := capCoopP T a
  obtain ⟨hp_pc1, hpT, _, _, _, _, hp_ode, hmax⟩ := capCoop_pmp_and_adjoint (K₀ := K₀) ha ha1 hT
  have ha0 : 0 < 1 - a := sub_pos.mpr ha1
  have hadj_simp : ∀ t ∈ Icc 0 T, pwDeriv p T t = -(p t * wStar t + (1 - wStar t)) := fun t ht ↦ by
    have h1 := hp_ode t ht
    rwa [grad_lin_pontryagin (a := 1 - wStar t) (b := wStar t)
      (fun _ ↦ by simp only [capCoopProblem_f]; rfl)
      (fun _ ↦ by simp only [capCoopProblem_φ]; rfl)] at h1
  have hmax_simp : ∀ t ∈ Icc 0 T, ∀ v ∈ Icc 0 (1 - a),
      p t * v + (1 - v) ≤ p t * wStar t + (1 - wStar t) := fun t ht v hv ↦ by
    have h1 := hmax t ht 1 one_pos v hv
    simp only [standardPontryagin_apply, capCoopProblem_φ, capCoopProblem_f,
      RCLike.inner_apply, conj_trivial] at h1; linarith
  have hP : P = ⟨0, T, K₀, Icc 0 (1 - a), (fun _ K w ↦ -((1 - w) * K)),
      (fun _ K w ↦ w * K), fun K ↦ -0 * K⟩ := by
    simp only [P, capCoopProblem_def]; congr 1; funext K; ring
  rw [show capCoopProblem K₀ T a = P from rfl, hP]
  exact scalar_linear_arrow_globalMin (fun w ↦ 1 - w) id (by linarith : (0 : ℝ) < T) hK₀ le_rfl
    (continuous_const.sub continuous_id) continuous_id (fun _ hw ↦ hw.1)
    (hP ▸ capCoop_admissible ha1 hT) (fun t ht ↦ exp_piecewise_ge hK₀.le (by linarith) ha0.le ht)
    hp_pc1 hpT hadj_simp hmax_simp

/-- **Strong local optimality for the cooperative problem**. -/
theorem capCoop_strongLocalMin {K₀ T a : ℝ} (hK₀ : 0 < K₀) (ha : 0 < a) (ha1 : a < 1)
    (hT : 1 < T) :
    (capCoopProblem K₀ T a).IsStrongLocalMin (capCoopK K₀ T a) (capCoopW T a) :=
  (capCoop_globalMin hK₀ ha ha1 hT).isStrongLocalMin

/-- Exact cooperative optimal payoff (`KapSpiel13`). -/
theorem capCoop_payoff {K₀ T a : ℝ} (ha1 : a < 1) (hT : 1 < T) :
    capCoopPayoff T (capCoopK K₀ T a) (capCoopW T a) =
      (1 / (1 - a)) * K₀ * Real.exp ((1 - a) * (T - 1)) - (a / (1 - a)) * K₀ := by
  have ha0 : 0 < 1 - a := sub_pos.mpr ha1; have hm : T - 1 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  rw [capCoopPayoff_apply, show (∫ t in (0 : ℝ)..T, (1 - capCoopW T a t) * capCoopK K₀ T a t) =
      ∫ t in (0 : ℝ)..T, if t < T - 1 then a * (K₀ * Real.exp ((1 - a) * t))
        else 1 * (K₀ * Real.exp ((1 - a) * (T - 1))) from
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [capCoopW_apply, capCoopK_apply]; split_ifs <;> ring,
    integral_piecewise_exp hm ha0.ne', show T - (T - 1) = 1 by ring]
  field_simp [ha0.ne']; ring

/-- **Strict superiority of cooperative payoff over noncooperative Nash total payoff**
(`1-7-Kapitalismusspiel.tex:196-205`). -/
theorem capCoop_gt_nash_total_payoff {K₀ T a b : ℝ} (hK₀ : 0 < K₀) (ha : 0 < a) (hab : a < b)
    (hb1 : b < 1) (hb2 : 1 / 2 < b) (hT : 1 / (1 - b) < T) :
    T - 1 = capNashTau T b + b / (1 - b) ∧
    capPayoffW T (capNashK K₀ T a b) (capNashU T a b) +
      capPayoffC T (capNashK K₀ T a b) (capNashU T a b) (capNashV T b) <
      capCoopPayoff T (capCoopK K₀ T a) (capCoopW T a) := by
  have hb0 : 0 < 1 - b := sub_pos.mpr hb1; have ha0 : 0 < 1 - a := sub_pos.mpr (hab.trans hb1)
  have hrel : T - 1 = capNashTau T b + b / (1 - b) := by
    rw [capNashTau_apply]; field_simp [hb0.ne']; ring
  have hT1 : 1 < T := by linarith [(lt_div_iff₀ hb0).mpr (by linarith : 2 * (1 - b) < 1)]
  rw [(capNash_payoffs (K₀ := K₀) hab hb1 hT).2.2, capCoop_payoff (K₀ := K₀) (hab.trans hb1) hT1]
  refine ⟨hrel, ?_⟩
  have h1 : 1 / (1 - a) + b / (1 - b) < (1 / (1 - a)) * Real.exp ((1 - a) * (b / (1 - b))) := by
    have hmul := mul_lt_mul_of_pos_left
      (Real.add_one_lt_exp (mul_pos ha0 (div_pos (ha.trans hab) hb0)).ne') (one_div_pos.mpr ha0)
    have hid : (1 / (1 - a)) * ((1 - a) * (b / (1 - b)) + 1) = 1 / (1 - a) + b / (1 - b) := by
      field_simp [ha0.ne']; ring
    linarith
  have hmul2 := mul_lt_mul_of_pos_right h1 (mul_pos hK₀ (Real.exp_pos ((1 - a) * capNashTau T b)))
  have hexp : Real.exp ((1 - a) * (T - 1)) =
      Real.exp ((1 - a) * (b / (1 - b))) * Real.exp ((1 - a) * capNashTau T b) := by
    rw [hrel, mul_add, add_comm, Real.exp_add]
  rw [hexp]; linarith

private lemma capCoop_isLipRegular (K₀ T a : ℝ) (K : ℝ → ℝ) :
    (capCoopProblem K₀ T a).IsLipRegular K :=
  ((capCoopProblem K₀ T a).isLipRegular_iff _).mpr ⟨1,
    ((capCoopProblem K₀ T a).isLipRegularWith_iff _ _).mpr ⟨zero_lt_one,
      by simp only [capCoopProblem_f]; fun_prop, by simp only [capCoopProblem_φ]; fun_prop,
      fun _ _ _ _ _ ↦ by
        simp only [capCoopProblem_f, capCoopProblem_φ]; exact ⟨by fun_prop, by fun_prop⟩,
      by rw [show (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ (capCoopProblem K₀ T a).f q.1 y q.2.2)
            q.2.1) = fun q ↦ (-(1 - q.2.2)) • ContinuousLinearMap.id ℝ ℝ from
          funext fun q ↦ fderiv_mul_eq (fun _ ↦ by simp; ring) q.2.1]; fun_prop,
      by rw [show (fun q : ℝ × ℝ × ℝ ↦ fderiv ℝ (fun y ↦ (capCoopProblem K₀ T a).φ q.1 y q.2.2)
            q.2.1) = fun q ↦ q.2.2 • ContinuousLinearMap.id ℝ ℝ from
          funext fun q ↦ fderiv_mul_eq (fun _ ↦ by simp) q.2.1]; fun_prop, contDiffAt_const⟩⟩

/-- **Refutation of the `1-7-Kapitalismusspiel.tex:185` cooperative terminal-control erratum**:
under all standing hypotheses, the claimed terminal branch `wClaim(t) = b` on `[T - 1, T]` (and
`0 ∈ [T - 1, T]`) fails: `w_* = 0` on `[T - 1, T]`, `(K_*, wClaim)` fails admissibility, and any
admissible `(K, w)` with `w = b` on `[T - 1, T]` yields strictly lower payoff and fails both
`IsStrongLocalMin` and `IsGlobalMin`. -/
theorem capCoop_l185_terminal_control_erratum {K₀ T a b : ℝ} (hK₀ : 0 < K₀) (ha : 0 < a)
    (hab : a < b) (hb1 : b < 1) (hb2 : 1 / 2 < b) (hT : 1 / (1 - b) < T) :
    let P := capCoopProblem K₀ T a; let wClaim : ℝ → ℝ := fun t ↦ if t < T - 1 then 1 - a else b
    let KStar := capCoopK K₀ T a; let wStar := capCoopW T a
    (∀ t ∈ Icc (T - 1) T, wClaim t = b ∧ wClaim t ≠ 0 ∧ wStar t = 0) ∧
    (0 : ℝ) ∉ Icc (T - 1) T ∧ ¬ P.IsAdmissible KStar wClaim ∧
    (∀ K w : ℝ → ℝ, P.IsAdmissible K w → (∀ t ∈ Icc (T - 1) T, w t = b) →
      capCoopPayoff T K w < capCoopPayoff T KStar wStar ∧
      ¬ P.IsStrongLocalMin K w ∧ ¬ P.IsGlobalMin K w) := by
  intro P wClaim KStar wStar
  have hb0 : 0 < 1 - b := sub_pos.mpr hb1; have ha0 : 0 < 1 - a := sub_pos.mpr (hab.trans hb1)
  have hT2 : 2 < T := by linarith [(lt_div_iff₀ hb0).mpr (by linarith : 2 * (1 - b) < 1)]
  have hTpos : 0 < T := by linarith
  have hm : T - 1 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
  have hbr : ∀ t ∈ Icc (T - 1) T, wClaim t = b ∧ wClaim t ≠ 0 ∧ wStar t = 0 := fun t ht ↦ by
    have hge : ¬t < T - 1 := not_lt.mpr ht.1
    exact ⟨ite_eq_right hge, by dsimp [wClaim]; rw [ite_eq_right hge]; linarith, ite_eq_right hge⟩
  have h0not : (0 : ℝ) ∉ Icc (T - 1) T := fun h ↦ by linarith [h.1]
  have hnot_adm : ¬ P.IsAdmissible KStar wClaim := fun hadm ↦ by
    have hadm' := (P.isAdmissible_iff _ _).mp hadm
    have ht_mem : T - 1 / 2 ∈ Icc 0 T := ⟨by linarith, by linarith⟩
    have hode := hadm'.2.2.2.2.2 (T - 1 / 2) ht_mem; have hge : ¬T - 1 / 2 < T - 1 := by linarith
    have hpw : pwDeriv KStar T (T - 1 / 2) = 0 := by
      dsimp only [KStar]; rw [capCoopK_def K₀ T a, (pc1_pwDeriv_exp_const hm).2 _ ht_mem,
        ite_eq_right hge]
    dsimp only [KStar, wClaim] at hode
    rw [capCoopProblem_t₁, hpw, capCoopProblem_φ, capCoopK_apply, ite_eq_right hge,
      ite_eq_right hge] at hode
    linarith [mul_pos (ha.trans hab) (mul_pos hK₀ (Real.exp_pos ((1 - a) * (T - 1))))]
  refine ⟨hbr, h0not, hnot_adm, fun K w hadm hw_eq ↦ ?_⟩
  have hadm' := (P.isAdmissible_iff _ _).mp hadm
  have hadm_star' := (P.isAdmissible_iff _ _).mp
    (capCoop_admissible (K₀ := K₀) (T := T) (hab.trans hb1) (by linarith))
  simp only [P, capCoopProblem_t₀, capCoopProblem_t₁, capCoopProblem_x₀, capCoopProblem_U,
    capCoopProblem_φ] at hadm' hadm_star'
  obtain ⟨hp_pc1, hpT, _, hp_gt, _, _, hp_ode, _⟩ :=
    capCoop_pmp_and_adjoint (K₀ := K₀) (T := T) ha (hab.trans hb1) (by linarith)
  let p := capCoopP T a
  have hK_ge := scalar_linear_admissible_ge hTpos hadm'.2.1 hadm'.2.2.2.2.1 hK₀
    (fun s hs ↦ (hadm'.2.2.2.1 hs).1) hadm'.2.2.2.2.2
  have hibp := intervalIntegral_inner_pwDeriv_eq_sub hp_pc1 (hadm'.2.1.sub hadm_star'.2.1) hTpos.le
  rw [hpT, hadm'.2.2.2.2.1, hadm_star'.2.2.2.2.1, sub_self, inner_zero_right,
    inner_zero_left, sub_self] at hibp
  have hcongr_ibp : ∫ t in (0 : ℝ)..T, (⟪pwDeriv p T t, K t - KStar t⟫_ℝ +
        ⟪p t, pwDeriv (fun s ↦ K s - KStar s) T t⟫_ℝ) =
      ∫ t in (0 : ℝ)..T, ((1 - wStar t) * KStar t - (1 - w t) * K t +
        (p t - 1) * (w t - wStar t) * K t) := by
    refine intervalIntegral.integral_congr fun t ht_u ↦ ?_; rw [uIcc_of_le hTpos.le] at ht_u
    have hp_ode_t : pwDeriv p T t = -(p t * wStar t + (1 - wStar t)) := by
      have h1 := hp_ode t ht_u
      rwa [grad_lin_pontryagin (a := 1 - wStar t) (b := wStar t)
        (fun _ ↦ by simp only [capCoopProblem_f]; rfl)
        (fun _ ↦ by simp only [capCoopProblem_φ]; rfl)] at h1
    rw [pwDeriv_sub_of_isPiecewiseC1On hTpos hadm'.2.1 hadm_star'.2.1 ht_u, hp_ode_t,
      hadm'.2.2.2.2.2 t ht_u, hadm_star'.2.2.2.2.2 t ht_u]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hi1 := pc_mul_pc1_int hTpos.le ((pc_const 0 T 1).sub hadm_star'.2.2.1) hadm_star'.2.1
  have hi2 := pc_mul_pc1_int hTpos.le ((pc_const 0 T 1).sub hadm'.2.2.1) hadm'.2.1
  have hi_pen : IntervalIntegrable (fun t ↦ (p t - 1) * (w t - wStar t) * K t) volume 0 T :=
    pc_mul_pc1_int hTpos.le ((((pc_of_pc1 hTpos.le hp_pc1).sub (pc_const 0 T 1)).prodMk
      (hadm'.2.2.1.sub hadm_star'.2.2.1)).comp_continuous (continuous_fst.mul continuous_snd))
      hadm'.2.1
  have hpen_le : ∫ t in (0 : ℝ)..T, (p t - 1) * (w t - wStar t) * K t ≤ -(1 / 2 * b * K₀) := by
    have hleft_le : ∫ t in (0 : ℝ)..(T - 1), (p t - 1) * (w t - wStar t) * K t ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg hm.1.le fun t ht ↦ neg_nonneg.mpr ?_
      rcases ht.2.eq_or_lt with rfl | hlt; · simp [p]
      · rw [show wStar t = 1 - a from ite_eq_left hlt]
        exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hp_gt t ⟨ht.1, hlt⟩).le) (sub_nonpos.mpr (hadm'.2.2.2.1
          ⟨ht.1, ht.2.trans hm.2.le⟩).2)) (hK₀.le.trans (hK_ge t ⟨ht.1, ht.2.trans hm.2.le⟩))
    have hright_le : ∫ t in (T - 1)..T, (p t - 1) * (w t - wStar t) * K t ≤
        ∫ t in (T - 1)..T, (-(1 - (T - t)) * b * K₀) := by
      refine intervalIntegral.integral_mono_on hm.2.le (hi_pen.mono_set (uIcc_subset_uIcc
          (mem_uIcc.mpr (.inl ⟨hm.1.le, hm.2.le⟩)) right_mem_uIcc))
        ((by fun_prop : Continuous fun t ↦ -(1 - (T - t)) * b * K₀).intervalIntegrable _ _)
        fun t ht ↦ ?_
      dsimp only [p]; rw [(capCoopP_apply T a t).trans (ite_eq_right ht.1.not_gt), hw_eq t ht,
        show wStar t = 0 from ite_eq_right ht.1.not_gt]
      linarith [mul_nonneg (mul_nonneg (by linarith [ht.1] : 0 ≤ 1 - (T - t)) (ha.trans hab).le)
        (sub_nonneg.mpr (hK_ge t ⟨hm.1.le.trans ht.1, ht.2⟩))]
    have hright_val : ∫ t in (T - 1)..T, (-(1 - (T - t)) * b * K₀) = -(1 / 2 * b * K₀) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ -(1 / 2 : ℝ) * b * K₀ *
          ((t - (T - 1)) * (t - (T - 1)))) (fun t _ ↦ ((((hasDerivAt_id' t).sub_const
          (T - 1)).mul ((hasDerivAt_id' t).sub_const (T - 1))).const_mul (-(1 / 2 : ℝ) * b *
          K₀)).congr_deriv (by simp; ring))
        ((by fun_prop : Continuous fun t ↦ -(1 - (T - t)) * b * K₀).intervalIntegrable _ _)]; ring
    linarith [integral_split_m hi_pen ⟨hm.1.le, hm.2.le⟩, hleft_le, hright_le, hright_val]
  have hpayoff_lt : capCoopPayoff T K w < capCoopPayoff T KStar wStar := by
    have hpos : 0 < 1 / 2 * b * K₀ := by positivity
    simp only [capCoopPayoff_apply]; rw [hcongr_ibp] at hibp
    linarith [hibp, intervalIntegral.integral_add (hi1.sub hi2) hi_pen,
      intervalIntegral.integral_sub hi1 hi2, hpen_le, hpos]
  have hnot_loc : ¬ P.IsStrongLocalMin K w := fun hloc ↦ by
    obtain ⟨p', hp'_pc1, hp'T, _, hae⟩ :=
      pontryagin_maximum_principle_zero_scrap rfl hloc (capCoop_isLipRegular K₀ T a K)
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousWithinAt_iff.mp
      ((uIcc_of_le hTpos.le ▸ hp'_pc1.continuousOn) T (right_mem_Icc.mpr hTpos.le)) 1 zero_lt_one
    let s₀ := max (T - 1) (T - δ / 2)
    have hsub_oo : Ioo s₀ T ⊆ Icc 0 T := fun _ ht ↦
      ⟨by linarith [hm.1, le_max_left (T - 1) (T - δ / 2), ht.1], ht.2.le⟩
    have hmT : s₀ < T := max_lt (by linarith) (by linarith)
    have hpos_m : volume.restrict (Icc 0 T) (Ioo s₀ T) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr hsub_oo]
      exact (isOpen_Ioo.measure_pos volume ⟨(s₀ + T) / 2, by linarith, by linarith⟩).ne'
    obtain ⟨t, ht_oo, ht_pmp⟩ : ∃ t ∈ Ioo s₀ T, ∀ v ∈ P.U,
        standardPontryagin P.φ P.f t (K t) v (p' t) ≤
          standardPontryagin P.φ P.f t (K t) (w t) (p' t) := by
      by_contra! hnone; dsimp only [P, capCoopProblem] at hae
      have h0 := ae_iff.mp (hae.mono fun t ht_h ht_m ↦
        let ⟨v, hv, hlt⟩ := hnone t ht_m; hlt.not_ge (ht_h v hv))
      rw [show {t | ¬t ∉ Ioo s₀ T} = Ioo s₀ T from by ext; simp] at h0; exact hpos_m h0
    have ht_cc : t ∈ Icc (T - 1) T :=
      ⟨le_trans (le_max_left (T - 1) (T - δ / 2)) ht_oo.1.le, ht_oo.2.le⟩
    have hp't_lt : p' t < 1 := by
      have h1 := hδ_lt (hsub_oo ht_oo) (by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_oo.2)]
        linarith [le_max_right (T - 1) (T - δ / 2), ht_oo.1])
      dsimp only [P, capCoopProblem] at hp'T; rw [hp'T, Real.dist_eq, sub_zero] at h1
      exact (abs_lt.mp h1).2
    have hmax0 := ht_pmp 0 ⟨le_rfl, ha0.le⟩
    simp only [standardPontryagin_apply, P, capCoopProblem_φ, capCoopProblem_f,
      RCLike.inner_apply, conj_trivial, hw_eq t ht_cc] at hmax0
    linarith [mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr hp't_lt) (ha.trans hab))
      (hK₀.trans_le (hK_ge t (hsub_oo ht_oo)))]
  exact ⟨hpayoff_lt, hnot_loc, fun hglob ↦ hnot_loc hglob.isStrongLocalMin⟩

end CooperativeProblem
end Papers.arxiv_2503_07134
