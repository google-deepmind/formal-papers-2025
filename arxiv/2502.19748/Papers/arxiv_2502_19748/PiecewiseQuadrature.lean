module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis Suarez, Maria K. Cameron, William F.
   Fagan, Doron Levy, "A predator-prey model with age-structured role reversal",
   arXiv:2502.19748 (v2), https://arxiv.org/abs/2502.19748. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_19748.Discretization
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Piecewise-Lipschitz Quadrature, Interpolation, Grönwall, and `PreyPredatorSpace` Embeddings

Analytical quadrature and discrete-growth tools supporting Appendix A.5 of Luis Suarez, Maria K.
Cameron, William F. Fagan, and Doron Levy, *A predator-prey model with age-structured role
reversal* (`arXiv:2502.19748v2`), formalized under standard Lean axioms:

* **Discrete Grönwall & exponential step error**: `discrete_gronwall_le`,
  `abs_exp_neg_sub_one_sub_le`.
* **Piecewise-Lipschitz quadrature, shifts & interpolation**:
  `IsPiecewiseSmoothOn.exists_jumpSet_lipschitz`, `lipschitz_on_Icc_of_continuousOn_piecewise`,
  `abs_discreteTrap_sub_integral_le_of_piecewise`,
  `integral_abs_piecewiseLinearAge_sub_le_of_piecewise`, `integral_abs_shift_le_of_piecewise`.
* **`PreyPredatorSpace` state embedding**: `exactStateLp`, `norm_exactStateLp_sub_eq`,
  `norm_exactStateLp_le`, and `exactStateLp_piecewiseLinearAge_eq`.
-/

public section

namespace Papers.arxiv_2502_19748

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ## Discrete Grönwall and Exponential Step Error -/

/-- Discrete Grönwall inequality for `E (k + 1) ≤ (1 + C₁ * h) * E k + C₂ * h ^ 2` with
`E 0 = 0`. -/
theorem discrete_gronwall_le {E : ℕ → ℝ} {h C₁ C₂ : ℝ} {n : ℕ}
    (hh : 0 ≤ h) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hE0 : E 0 = 0)
    (hstep : ∀ k < n, E (k + 1) ≤ (1 + C₁ * h) * E k + C₂ * h ^ 2) :
    E n ≤ (Real.exp (C₁ * ((n : ℝ) * h)) - 1) * (C₂ / C₁) * h := by
  have hpow : ∀ m ≤ n, E m ≤ ((1 + C₁ * h) ^ m - 1) * (C₂ / C₁) * h := fun m hm ↦ by
    induction m with
    | zero => simp [hE0]
    | succ k ih =>
      have h1 := hstep k (Nat.lt_of_succ_le hm); have hne : C₁ ≠ 0 := hC₁.ne'
      have h2 := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hm))
        (by positivity : 0 ≤ 1 + C₁ * h)
      have h3 : (1 + C₁ * h) * (((1 + C₁ * h) ^ k - 1) * (C₂ / C₁) * h) + C₂ * h ^ 2 =
          ((1 + C₁ * h) ^ (k + 1) - 1) * (C₂ / C₁) * h := by field_simp; ring
      linarith
  have hexp : (1 + C₁ * h) ^ n ≤ Real.exp (C₁ * ((n : ℝ) * h)) :=
    (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (C₁ * h)]) n).trans_eq
      ((Real.exp_nat_mul (C₁ * h) n).symm.trans (by ring_nf))
  exact (hpow n le_rfl).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hexp 1) (div_nonneg hC₂ hC₁.le)) hh)

/-- Quadratic remainder bound `|exp (-h * μ) - (1 - h * μ)| ≤ h ^ 2 * μ_max ^ 2`. -/
theorem abs_exp_neg_sub_one_sub_le {h μ μ_max : ℝ}
    (hh : 0 ≤ h) (hμ : |μ| ≤ μ_max) (hsmall : h * μ_max ≤ 1) :
    |Real.exp (-h * μ) - (1 - h * μ)| ≤ h ^ 2 * μ_max ^ 2 := by
  have hbd := Real.exp_bound (by simpa [abs_mul, abs_neg, abs_of_nonneg hh] using
    (mul_le_mul_of_nonneg_left hμ hh).trans hsmall : |-h * μ| ≤ 1) (n := 2) (by norm_num)
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hbd; norm_num [abs_of_nonneg hh] at hbd
  have hsq : (h * |μ|) ^ 2 ≤ h ^ 2 * μ_max ^ 2 :=
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hμ hh) 2).trans_eq (by ring)
  exact (by simpa [sub_eq_add_neg, neg_mul] using hbd :
    |Real.exp (-h * μ) - (1 - h * μ)| ≤ (h * |μ|) ^ 2 * (3 / 4)).trans
      (by nlinarith [sq_nonneg (h * |μ|)])

/-! ## Piecewise-Lipschitz Quadrature, Interpolation, and Shift Error -/

/-- Extract amplitude bound `M ≥ 0`, finite jump set `P`, and piecewise Lipschitz constant `L ≥ 0`
from `IsPiecewiseSmoothOn f a b`. -/
theorem IsPiecewiseSmoothOn.exists_jumpSet_lipschitz {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : IsPiecewiseSmoothOn f a b) :
    ∃ (M L : ℝ) (P : Finset ℝ), 0 ≤ M ∧ 0 ≤ L ∧ a ∈ P ∧ b ∈ P ∧ (∀ p ∈ P, p ∈ Icc a b) ∧
      (∀ x ∈ Icc a b, |f x| ≤ M) ∧ ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
        (∀ p ∈ P, p ∉ Icc u v) → |f u - f v| ≤ L * |u - v| := by
  classical
  obtain ⟨⟨Mr, hMr⟩, P, haP, hbP, hPs, hPadj⟩ := (isPiecewiseSmoothOn_iff f a b).mp hf hab
  choose Kf hKnn hKl using show ∀ q : ℝ × ℝ, ∃ K : ℝ, 0 ≤ K ∧ (q.1 ∈ P → q.2 ∈ P →
      q.1 < q.2 → (∀ w ∈ P, ¬ (q.1 < w ∧ w < q.2)) → ∀ u ∈ Ioo q.1 q.2, ∀ v ∈ Ioo q.1 q.2,
        |f u - f v| ≤ K * |u - v|) from fun ⟨p₁, p₂⟩ ↦ by
    by_cases hc : p₁ ∈ P ∧ p₂ ∈ P ∧ p₁ < p₂ ∧ ∀ w ∈ P, ¬ (p₁ < w ∧ w < p₂)
    · obtain ⟨g, hgC1, hfg⟩ := hPadj p₁ hc.1 p₂ hc.2.1 hc.2.2.1 hc.2.2.2
      obtain ⟨K, hK⟩ := hgC1.exists_lipschitzOnWith (by simp) (convex_Icc p₁ p₂) isCompact_Icc
      refine ⟨K, K.coe_nonneg, fun _ _ _ _ u hu v hv ↦ ?_⟩; rw [hfg hu, hfg hv]
      simpa [Real.dist_eq] using
        hK.dist_le_mul u (Ioo_subset_Icc_self hu) v (Ioo_subset_Icc_self hv)
    · exact ⟨0, le_rfl, fun h1 h2 h3 h4 ↦ False.elim (hc ⟨h1, h2, h3, h4⟩)⟩
  let L : ℝ := (P ×ˢ P).sup' ⟨(a, a), Finset.mem_product.mpr ⟨haP, haP⟩⟩ Kf
  refine ⟨max Mr 0, L, P, le_max_right _ _, (hKnn (a, a)).trans (Finset.le_sup' Kf
    (Finset.mem_product.mpr ⟨haP, haP⟩)), haP, hbP, hPs, fun x hx ↦ (hMr x hx).trans
    (le_max_left _ _), fun u hu v hv huv hno ↦ ?_⟩
  let S₁ := P.filter (· < u); let S₂ := P.filter (v < ·)
  have hL : S₁.Nonempty := ⟨a, Finset.mem_filter.mpr
    ⟨haP, lt_of_le_of_ne hu.1 fun h ↦ hno a haP ⟨h ▸ le_rfl, h ▸ huv⟩⟩⟩
  have hR : S₂.Nonempty := ⟨b, Finset.mem_filter.mpr
    ⟨hbP, lt_of_le_of_ne hv.2 fun h ↦ hno b hbP ⟨h ▸ huv, h ▸ le_rfl⟩⟩⟩
  obtain ⟨hp₁P, hp₁u⟩ := Finset.mem_filter.mp (Finset.max'_mem S₁ hL)
  obtain ⟨hp₂P, hvp₂⟩ := Finset.mem_filter.mp (Finset.min'_mem S₂ hR)
  have hadj : ∀ w ∈ P, ¬ (S₁.max' hL < w ∧ w < S₂.min' hR) := fun w hwP ⟨h1, h2⟩ ↦ by
    rcases lt_or_ge w u with hwu | huw
    · exact not_le_of_gt h1 (Finset.le_max' S₁ w (Finset.mem_filter.mpr ⟨hwP, hwu⟩))
    · exact not_lt_of_ge (Finset.min'_le S₂ w (Finset.mem_filter.mpr
        ⟨hwP, lt_of_not_ge fun hwv ↦ hno w hwP ⟨huw, hwv⟩⟩)) h2
  exact (hKl _ hp₁P hp₂P (hp₁u.trans (huv.trans_lt hvp₂)) hadj u ⟨hp₁u, huv.trans_lt hvp₂⟩
    v ⟨hp₁u.trans_le huv, hvp₂⟩).trans (mul_le_mul_of_nonneg_right (Finset.le_sup' Kf
      (Finset.mem_product.mpr ⟨hp₁P, hp₂P⟩ : (S₁.max' hL, S₂.min' hR) ∈ P ×ˢ P)) (abs_nonneg _))

/-- If `f` is continuous and piecewise Lipschitz off a finite set `P` on `[a, b]`, then `f` is
globally `L`-Lipschitz on `[a, b]`. -/
theorem lipschitz_on_Icc_of_continuousOn_piecewise {f : ℝ → ℝ} {a b L : ℝ} {P : Finset ℝ}
    (hf_cont : ContinuousOn f (Icc a b)) (hf_lip : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      (∀ p ∈ P, p ∉ Icc u v) → |f u - f v| ≤ L * |u - v|) :
    ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, |f u - f v| ≤ L * |u - v| := by
  classical
  have hno {u v : ℝ} (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) (huv : u ≤ v)
      (h : ∀ p ∈ P, p ∉ Ioo u v) : |f u - f v| ≤ L * |u - v| := by
    rcases eq_or_lt_of_le huv with rfl | hlt; · simp
    let d : ℕ → ℝ := fun n ↦ (v - u) / (3 + n : ℝ)
    have hdl : Tendsto d atTop (𝓝 0) := tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_left atTop 3 tendsto_natCast_atTop_atTop)
    have hdb (n : ℕ) : 0 < d n ∧ d n ≤ (v - u) / 3 := ⟨div_pos (sub_pos.mpr hlt) (by positivity),
      div_le_div_of_nonneg_left (sub_nonneg.mpr huv) (by norm_num) (by linarith)⟩
    have hut : Tendsto (fun n ↦ u + d n) atTop (𝓝 u) := by simpa using tendsto_const_nhds.add hdl
    have hvt : Tendsto (fun n ↦ v - d n) atTop (𝓝 v) := by simpa using tendsto_const_nhds.sub hdl
    have hu_in n : u + d n ∈ Icc a b :=
      ⟨by linarith [hu.1, (hdb n).1], by linarith [(hdb n).2, hv.2]⟩
    have hv_in n : v - d n ∈ Icc a b :=
      ⟨by linarith [hu.1, (hdb n).2], by linarith [(hdb n).1, hv.2]⟩
    exact le_of_tendsto_of_tendsto (((hf_cont u hu).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hut, Eventually.of_forall hu_in⟩)).sub ((hf_cont v hv).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hvt, Eventually.of_forall hv_in⟩))).abs
      ((hut.sub hvt).abs.const_mul L) (Eventually.of_forall fun n ↦ hf_lip _ (hu_in n) _ (hv_in n)
      (by linarith [(hdb n).2]) fun p hp hI ↦ h p hp ⟨by linarith [(hdb n).1, hI.1],
      by linarith [(hdb n).1, hI.2]⟩)
  have hind (k : ℕ) : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
      (P.filter (· ∈ Ioo u v)).card ≤ k → |f u - f v| ≤ L * |u - v| := by
    induction k with
    | zero => exact fun u hu v hv huv hk ↦ hno hu hv huv fun p hp hI ↦
        Finset.notMem_empty p ((Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)) ▸
          Finset.mem_filter.mpr ⟨hp, hI⟩)
    | succ k ih =>
      intro u hu v hv huv hk; by_cases hem : (P.filter (· ∈ Ioo u v)).Nonempty
      · obtain ⟨p, hp⟩ := hem; obtain ⟨_, hup, hpv⟩ := Finset.mem_filter.mp hp
        have hpI : p ∈ Icc a b := ⟨hu.1.trans hup.le, hpv.le.trans hv.2⟩
        have hlt {c d : ℝ} (hs : Ioo c d ⊆ Ioo u v) (hnp : p ∉ Ioo c d) :
            (P.filter (· ∈ Ioo c d)).card ≤ k := Nat.le_of_lt_succ ((Finset.card_lt_card
          ((Finset.ssubset_iff_of_subset fun w hw ↦
            have m := Finset.mem_filter.mp hw; Finset.mem_filter.mpr ⟨m.1, hs m.2⟩).mpr
            ⟨p, hp, fun hm ↦ hnp (Finset.mem_filter.mp hm).2⟩)).trans_le hk)
        have h1 := ih u hu p hpI hup.le
          (hlt (fun _ h ↦ ⟨h.1, h.2.trans hpv⟩) fun h ↦ lt_irrefl p h.2)
        have h2 := ih p hpI v hv hpv.le
          (hlt (fun _ h ↦ ⟨hup.trans h.1, h.2⟩) fun h ↦ lt_irrefl p h.1)
        rw [abs_of_nonpos (sub_nonpos.mpr hup.le)] at h1
        rw [abs_of_nonpos (sub_nonpos.mpr hpv.le)] at h2; rw [abs_of_nonpos (sub_nonpos.mpr huv)]
        exact (abs_sub_le _ _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
      · exact hno hu hv huv fun p hpP hpI ↦ hem ⟨p, Finset.mem_filter.mpr ⟨hpP, hpI⟩⟩
  intro u hu v hv; wlog huv : u ≤ v generalizing u v
  · rw [abs_sub_comm (f u), abs_sub_comm u]; exact this v hv u hu (le_of_not_ge huv)
  exact hind _ u hu v hv huv le_rfl

private lemma intervalIntegrable_panel {f : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) {N₁ N₂ j : ℕ}
    (h1 : N₁ ≤ j) (h2 : j < N₂) (hf : IntervalIntegrable f volume ((N₁ : ℝ) * h) ((N₂ : ℝ) * h)) :
    IntervalIntegrable f volume ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h) :=
  hf.mono_set (by
    rw [uIcc_of_le (by gcongr; exact j.le_succ), uIcc_of_le (by gcongr; exact h1.trans h2.le)]
    exact Icc_subset_Icc (by gcongr) (by gcongr; exact h2))

private lemma sum_Ico_intervalIntegral_eq {f : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) {a b : ℕ}
    (hab : a ≤ b) (hf : IntervalIntegrable f volume ((a : ℝ) * h) ((b : ℝ) * h)) :
    ∑ j ∈ Finset.Ico a b, ∫ τ in ((j : ℝ) * h)..(((j + 1 : ℕ) : ℝ) * h), f τ =
      ∫ τ in ((a : ℝ) * h)..((b : ℝ) * h), f τ := by
  induction b with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hab; simp
  | succ m ih =>
    rcases eq_or_lt_of_le hab with rfl | ham; · simp
    have hm := Nat.le_of_lt_succ ham
    have h1 : IntervalIntegrable f volume ((a : ℝ) * h) ((m : ℝ) * h) := hf.mono_set (by
      rw [uIcc_of_le (by gcongr), uIcc_of_le (by gcongr)]
      exact Icc_subset_Icc le_rfl (by gcongr; exact m.le_succ))
    rw [Finset.sum_Ico_succ_top hm, ih hm h1, intervalIntegral.integral_add_adjacent_intervals h1
      (intervalIntegrable_panel hh hm (Nat.lt_succ_self m) hf)]

private lemma sum_Ico_piecewise_panel_le {h c_good c_bad : ℝ} (hh : 0 < h)
    (hcg : 0 ≤ c_good) (hcb : 0 ≤ c_bad) {N₁ N₂ : ℕ} (hN : N₁ ≤ N₂) (P : Finset ℝ)
    (term : ℕ → ℝ) (hgood : ∀ j ∈ Finset.Ico N₁ N₂,
      (∀ p ∈ P, p ∉ Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)) → term j ≤ c_good)
    (hbad : ∀ j ∈ Finset.Ico N₁ N₂, term j ≤ c_bad) :
    ∑ j ∈ Finset.Ico N₁ N₂, term j ≤
      ((N₂ : ℝ) - (N₁ : ℝ)) * c_good + 2 * (P.card : ℝ) * c_bad := by
  classical
  let Pg : ℕ → Prop := fun j ↦ ∀ p ∈ P, p ∉ Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)
  have hcard : ((Finset.Ico N₁ N₂).filter fun j ↦ ¬ Pg j).card ≤ 2 * P.card := by
    refine (Finset.card_le_card (t := P.biUnion fun p ↦ ({⌊p / h⌋₊ - 1, ⌊p / h⌋₊} : Finset ℕ))
      fun j hj ↦ ?_).trans ((Finset.card_biUnion_le_card_mul _ _ 2 fun _ _ ↦
        (Finset.card_insert_le _ _).trans (by norm_num)).trans_eq (mul_comm _ _))
    obtain ⟨_, hn⟩ := Finset.mem_filter.mp hj; dsimp only [Pg] at hn; push Not at hn
    obtain ⟨p, hpP, hjp, hpj⟩ := hn; refine Finset.mem_biUnion.mpr ⟨p, hpP, ?_⟩
    have hp0 : 0 ≤ p / h := div_nonneg (le_trans (by positivity) hjp) hh.le
    rcases eq_or_lt_of_le ((div_le_iff₀ hh).mpr (by simpa [Nat.cast_add] using hpj)) with e | l
    · simp [show ⌊p / h⌋₊ = j + 1 by rw [e, ← Nat.cast_one, ← Nat.cast_add, Nat.floor_natCast]]
    · simp [le_antisymm (Nat.lt_succ_iff.mp ((Nat.floor_lt hp0).mpr (by exact_mod_cast l)))
        (Nat.le_floor ((le_div_iff₀ hh).mpr hjp))]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico N₁ N₂) Pg term]
  refine add_le_add ((Finset.sum_le_sum fun j hj ↦ hgood j (Finset.mem_filter.mp hj).1
    (Finset.mem_filter.mp hj).2).trans ?_) ((Finset.sum_le_sum fun j hj ↦
    hbad j (Finset.filter_subset _ _ hj)).trans ?_) <;> rw [Finset.sum_const, nsmul_eq_mul]
  · rw [← Nat.cast_sub hN]; exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Nat.card_Ico N₁ N₂)) hcg
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hcb

/-- Composite trapezoidal error bound on `[N₁ * h, N₂ * h]` for a bounded piecewise-Lipschitz
integrable function `f` with jump set `P`. -/
theorem abs_discreteTrap_sub_integral_le_of_piecewise {f : ℝ → ℝ} {h M L : ℝ} {N₁ N₂ : ℕ}
    {P : Finset ℝ} (hh : 0 < h) (hL : 0 ≤ L) (hN : N₁ ≤ N₂)
    (hf_int : IntervalIntegrable f volume ((N₁ : ℝ) * h) ((N₂ : ℝ) * h))
    (hf_bdd : ∀ τ ∈ Icc ((N₁ : ℝ) * h) ((N₂ : ℝ) * h), |f τ| ≤ M)
    (hf_lip : ∀ j ∈ Finset.Ico N₁ N₂,
      (∀ p ∈ P, p ∉ Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)) →
      ∀ x ∈ Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h),
        ∀ y ∈ Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h), |f x - f y| ≤ L * |x - y|) :
    |discreteTrap h N₁ N₂ (fun j ↦ f ((j : ℝ) * h)) -
        ∫ τ in Icc ((N₁ : ℝ) * h) ((N₂ : ℝ) * h), f τ| ≤
      (3 / 2 * L * (((N₂ : ℝ) - (N₁ : ℝ)) * h) + 4 * (P.card : ℝ) * M) * h := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hf_bdd ((N₁ : ℝ) * h) ⟨le_rfl, by gcongr⟩)
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by gcongr),
    discreteTrap_eq_sum_Ico, ← sum_Ico_intervalIntegral_eq hh.le hN hf_int,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_Ico_piecewise_panel_le hh
    (c_good := 3 / 2 * L * h * h) (c_bad := 2 * M * h) (by positivity) (by positivity) hN P _
    (fun j hj hno ↦ ?_) (fun j hj ↦ ?_)).trans_eq (by ring)) <;>
    (obtain ⟨hN1j, hjN2⟩ := Finset.mem_Ico.mp hj; set a := (j : ℝ) * h
     set b := ((j + 1 : ℕ) : ℝ) * h; have hab : a ≤ b := by dsimp [a, b]; gcongr; exact j.le_succ
     have hba : b - a = h := by dsimp [a, b]; push_cast; ring)
  · rw [show h * ((f a + f b) / 2) = ∫ _ in a..b, ((f a + f b) / 2) by simp [hba]; ring,
      ← intervalIntegral.integral_sub intervalIntegrable_const
        (intervalIntegrable_panel hh.le hN1j hjN2 hf_int)]
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := L * h / 2) (f := fun τ ↦ (f a + f b) / 2 - f τ) fun τ hτ ↦ by
        rw [uIoc_of_le hab] at hτ
        have h1 := hf_lip j hj hno a ⟨le_rfl, hab⟩ τ ⟨hτ.1.le, hτ.2⟩
        have h2 := hf_lip j hj hno b ⟨hab, le_rfl⟩ τ ⟨hτ.1.le, hτ.2⟩
        rw [abs_of_nonpos (sub_nonpos.mpr hτ.1.le), neg_sub] at h1
        rw [abs_of_nonneg (sub_nonneg.mpr hτ.2)] at h2
        rw [Real.norm_eq_abs, show (f a + f b) / 2 - f τ = ((f a - f τ) + (f b - f τ)) / 2 by
          ring, abs_div, show |(2 : ℝ)| = 2 by norm_num]
        linarith [abs_add_le (f a - f τ) (f b - f τ),
          show L * (τ - a) + L * (b - τ) = L * h by rw [← hba]; ring]
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), hba] at hn; nlinarith [sq_nonneg h]
  · have hbd x (hx : x ∈ Icc a b) : |f x| ≤ M := hf_bdd x ⟨le_trans (by dsimp [a]; gcongr) hx.1,
      hx.2.trans (by dsimp [b]; gcongr; exact hjN2)⟩
    have ht1 : |h * ((f a + f b) / 2)| ≤ M * h := by
      rw [abs_mul, abs_of_pos hh, abs_div, show |(2 : ℝ)| = 2 by norm_num]
      nlinarith [abs_add_le (f a) (f b), hbd a ⟨le_rfl, hab⟩, hbd b ⟨hab, le_rfl⟩]
    have ht2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := M)
      (f := f) fun τ hτ ↦ by rw [uIoc_of_le hab, Real.norm_eq_abs] at *; exact hbd τ ⟨hτ.1.le, hτ.2⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab), hba] at ht2
    exact (abs_sub _ _).trans (by linarith)

private lemma abs_piecewiseLinearAge_sub_le_cell {f : ℝ → ℝ} {h : ℝ} {N j : ℕ} (hh : 0 < h)
    (hj : j < N) {τ : ℝ} (hτ : τ ∈ Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)) :
    |piecewiseLinearAge h N (fun k ↦ f ((k : ℝ) * h)) τ - f τ| ≤
      max |f ((j : ℝ) * h) - f τ| |f (((j + 1 : ℕ) : ℝ) * h) - f τ| := by
  set θ := (τ - (j : ℝ) * h) / h; have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hτ.1) hh.le
  have hθ1 : θ ≤ 1 := (div_le_one hh).mpr (by push_cast at hτ; linarith [hτ.2])
  rw [piecewiseLinearAge_cell _ hh hj hτ, show (1 - θ) * f ((j : ℝ) * h) +
    θ * f (((j + 1 : ℕ) : ℝ) * h) - f τ =
    (1 - θ) * (f ((j : ℝ) * h) - f τ) + θ * (f (((j + 1 : ℕ) : ℝ) * h) - f τ) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hθ1),
    abs_of_nonneg hθ0]; nlinarith [le_max_left |f ((j : ℝ) * h) - f τ|
      |f (((j + 1 : ℕ) : ℝ) * h) - f τ|, le_max_right |f ((j : ℝ) * h) - f τ|
      |f (((j + 1 : ℕ) : ℝ) * h) - f τ|]

/-- `L¹` error bound for piecewise-linear age interpolation of a bounded piecewise-Lipschitz
integrable function `f` on `[0, N * h]` with jump set `P`. -/
theorem integral_abs_piecewiseLinearAge_sub_le_of_piecewise {f : ℝ → ℝ} {h M L : ℝ} {N : ℕ}
    {P : Finset ℝ} (hh : 0 < h) (hL : 0 ≤ L)
    (hf_int : IntervalIntegrable f volume 0 ((N : ℝ) * h))
    (hf_bdd : ∀ τ ∈ Icc 0 ((N : ℝ) * h), |f τ| ≤ M)
    (hf_lip : ∀ j ∈ Finset.Ico 0 N,
      (∀ p ∈ P, p ∉ Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h)) →
      ∀ x ∈ Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h),
        ∀ y ∈ Icc ((j : ℝ) * h) (((j + 1 : ℕ) : ℝ) * h), |f x - f y| ≤ L * |x - y|) :
    ∫ τ in Icc 0 ((N : ℝ) * h), |piecewiseLinearAge h N (fun j ↦ f ((j : ℝ) * h)) τ - f τ| ≤
      (2 * L * ((N : ℝ) * h) + 4 * (P.card : ℝ) * M) * h := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hf_bdd 0 ⟨le_rfl, by positivity⟩)
  have hdiff_int : IntervalIntegrable (fun τ ↦
      |piecewiseLinearAge h N (fun j ↦ f ((j : ℝ) * h)) τ - f τ|) volume ((0 : ℕ) * h)
      ((N : ℝ) * h) := by
    simpa using ((continuousOn_piecewiseLinearAge h N _).intervalIntegrable_of_Icc
      (by positivity) |>.sub hf_int).abs
  rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le (by positivity :
      (0 : ℝ) ≤ (N : ℝ) * h), show (0 : ℝ) = ((0 : ℕ) : ℝ) * h by simp,
    ← sum_Ico_intervalIntegral_eq hh.le (Nat.zero_le N) hdiff_int]
  refine (sum_Ico_piecewise_panel_le hh (c_good := 2 * L * h * h) (c_bad := 2 * M * h)
    (by positivity) (by positivity) (Nat.zero_le N) P _ (fun j hj hno ↦ ?_)
    (fun j hj ↦ ?_)).trans_eq (by simp; ring) <;>
    (obtain ⟨_, hjN⟩ := Finset.mem_Ico.mp hj; set a := (j : ℝ) * h; set b := ((j + 1 : ℕ) : ℝ) * h
     have hab : a ≤ b := by dsimp [a, b]; gcongr; exact j.le_succ
     have hba : b - a = h := by dsimp [a, b]; push_cast; ring)
  · exact ((intervalIntegral.integral_mono_on (g := fun _ ↦ L * h) hab
      (intervalIntegrable_panel hh.le (Nat.zero_le j) hjN hdiff_int) intervalIntegrable_const
      fun τ hτ ↦ (abs_piecewiseLinearAge_sub_le_cell hh hjN hτ).trans (max_le
        ((hf_lip j hj hno a ⟨le_rfl, hab⟩ τ hτ).trans (mul_le_mul_of_nonneg_left
          (by rw [abs_of_nonpos (sub_nonpos.mpr hτ.1)]; linarith [hτ.2]) hL))
        ((hf_lip j hj hno b ⟨hab, le_rfl⟩ τ hτ).trans (mul_le_mul_of_nonneg_left
          (by rw [abs_of_nonneg (sub_nonneg.mpr hτ.2)]; linarith [hτ.1]) hL)))).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, hba])).trans
        (by nlinarith [sq_nonneg h])
  · have hbd x (hx : x ∈ Icc a b) : |f x| ≤ M :=
      hf_bdd x ⟨le_trans (by positivity) hx.1, hx.2.trans (by dsimp [b]; gcongr; exact hjN)⟩
    exact (intervalIntegral.integral_mono_on (g := fun _ ↦ 2 * M) hab
      (intervalIntegrable_panel hh.le (Nat.zero_le j) hjN hdiff_int) intervalIntegrable_const
      fun τ hτ ↦ (abs_piecewiseLinearAge_sub_le_cell hh hjN hτ).trans (max_le
        ((abs_sub _ _).trans (by linarith [hbd a ⟨le_rfl, hab⟩, hbd τ hτ]))
        ((abs_sub _ _).trans (by linarith [hbd b ⟨hab, le_rfl⟩, hbd τ hτ])))).trans_eq
      (by rw [intervalIntegral.integral_const, smul_eq_mul, hba]; ring)

/-- `L¹` translation error bound on `[c, d]` for a bounded piecewise-Lipschitz integrable function
`f` with finite jump set `P`. -/
theorem integral_abs_shift_le_of_piecewise {f : ℝ → ℝ} {c d δ M L : ℝ} {P : Finset ℝ}
    (hcd : c ≤ d) (hδ : 0 ≤ δ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf_int : IntervalIntegrable f volume c (d + δ)) (hf_bdd : ∀ τ ∈ Icc c (d + δ), |f τ| ≤ M)
    (hf_lip : ∀ u ∈ Icc c (d + δ), ∀ v ∈ Icc c (d + δ), u ≤ v → (∀ p ∈ P, p ∉ Icc u v) →
      |f u - f v| ≤ L * |u - v|) :
    ∫ τ in c..d, |f (τ + δ) - f τ| ≤ ((d - c) * L + 2 * (P.card : ℝ) * M) * δ := by
  have h1 := hf_int.mono_set (by rw [uIcc_of_le hcd, uIcc_of_le (by linarith)]; gcongr; linarith)
  have h2 : IntervalIntegrable (fun τ ↦ f (τ + δ)) volume c d := by
    have h2' := (hf_int.mono_set (by
      rw [uIcc_of_le (by linarith : c + δ ≤ d + δ), uIcc_of_le (by linarith)]
      exact Icc_subset_Icc (by linarith) le_rfl)).comp_add_right δ
    rw [add_sub_cancel_right, add_sub_cancel_right] at h2'
    exact h2'
  have hg := (intervalIntegrable_iff_integrableOn_Ioc_of_le hcd).mp (h2.sub h1).abs
  let B : Set ℝ := ⋃ p ∈ P, Icc (p - δ) p
  have hBm : MeasurableSet B := Finset.measurableSet_biUnion P fun _ _ ↦ measurableSet_Icc
  have hvB : volume B ≤ (P.card : ℝ≥0∞) * ENNReal.ofReal δ :=
    (measure_biUnion_finset_le P _).trans (by simp [Real.volume_Icc])
  have hv1 : volume.real (Ioc c d ∩ B) ≤ (P.card : ℝ) * δ := by
    simpa [Measure.real_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ] using
      ENNReal.toReal_mono (by finiteness) ((measure_mono inter_subset_right).trans hvB)
  have hv2 : volume.real (Ioc c d \ B) ≤ d - c := by
    simpa [Measure.real_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hcd)] using
      ENNReal.toReal_mono (by simp : volume (Ioc c d) ≠ ⊤) (measure_mono sdiff_subset)
  have hbad : ∫ τ in Ioc c d ∩ B, |f (τ + δ) - f τ| ≤ (P.card : ℝ) * δ * (2 * M) :=
    ((setIntegral_mono_on (hg.mono_set inter_subset_left) (integrableOn_const (C := 2 * M)
      (ne_top_of_le_ne_top (by finiteness) ((measure_mono inter_subset_right).trans hvB)))
      (measurableSet_Ioc.inter hBm) fun τ hτ ↦ by
        linarith [abs_sub (f (τ + δ)) (f τ), hf_bdd (τ + δ) ⟨by linarith [hτ.1.1, hδ],
          by linarith [hτ.1.2]⟩, hf_bdd τ ⟨hτ.1.1.le, hτ.1.2.trans (by linarith)⟩]).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hv1 (by positivity))
  have hgood : ∫ τ in Ioc c d \ B, |f (τ + δ) - f τ| ≤ (d - c) * (L * δ) :=
    ((setIntegral_mono_on (hg.mono_set sdiff_subset) (integrableOn_const (C := L * δ)
      (ne_top_of_le_ne_top (by simp) (measure_mono sdiff_subset)))
      (measurableSet_Ioc.diff hBm) fun τ hτ ↦ by
        rw [abs_sub_comm]; exact (hf_lip τ ⟨hτ.1.1.le, hτ.1.2.trans (by linarith)⟩ (τ + δ)
          ⟨by linarith [hτ.1.1, hδ], by linarith [hτ.1.2]⟩ (by linarith) fun p hp hI ↦
            hτ.2 (mem_iUnion₂.mpr ⟨p, hp, ⟨by linarith [hI.2], hI.1⟩⟩)).trans_eq
          (by rw [abs_of_nonpos (by linarith)]; ring)).trans_eq
      (by rw [setIntegral_const, smul_eq_mul])).trans
        (mul_le_mul_of_nonneg_right hv2 (by positivity))
  rw [intervalIntegral.integral_of_le hcd, ← Set.inter_union_sdiff (Ioc c d) B, setIntegral_union
    (disjoint_sdiff_self_right.mono_left inter_subset_right) (measurableSet_Ioc.diff hBm)
    (hg.mono_set inter_subset_left) (hg.mono_set sdiff_subset)]; linarith

/-! ## `PreyPredatorSpace` Embedding for Exact and Piecewise-Linear States -/

/-- Canonical `PreyPredatorSpace τ_max` embedding of `(xv, uv)` via `MemLp` projection. -/
@[nolint defsWithUnderscore]
noncomputable def exactStateLp (τ_max xv : ℝ) (uv : ℝ → ℝ) : PreyPredatorSpace τ_max :=
  WithLp.toLp 1 (xv, @dite _ (MemLp uv 1 (AgeMeasure τ_max)) (Classical.propDecidable _)
    (fun h ↦ h.toLp uv) (fun _ ↦ 0))
/-- Function-level unfolding of `exactStateLp`. -/
theorem exactStateLp_def (τ_max : ℝ) : exactStateLp τ_max = fun xv uv ↦ WithLp.toLp 1 (xv,
    @dite _ (MemLp uv 1 (AgeMeasure τ_max)) (Classical.propDecidable _)
      (fun h ↦ h.toLp uv) (fun _ ↦ 0)) := by rfl
/-- Explicit formula for `exactStateLp`. -/
@[simp, grind =] theorem exactStateLp_apply (τ_max xv : ℝ) (uv : ℝ → ℝ) :
    exactStateLp τ_max xv uv = WithLp.toLp 1 (xv, @dite _ (MemLp uv 1 (AgeMeasure τ_max))
      (Classical.propDecidable _) (fun h ↦ h.toLp uv) (fun _ ↦ 0)) := by rfl
/-- First coordinate of `exactStateLp`. -/
theorem exactStateLp_fst (τ_max xv : ℝ) (uv : ℝ → ℝ) :
    (exactStateLp τ_max xv uv).fst = xv := by rfl
/-- Almost-everywhere representative of `(exactStateLp τ_max xv uv).snd` on `[0, τ_max]`. -/
theorem exactStateLp_snd_coe_ae {τ_max : ℝ} (xv : ℝ) {uv : ℝ → ℝ}
    (huv : IntegrableOn uv (Icc 0 τ_max) volume) :
    ((exactStateLp τ_max xv uv).snd : ℝ → ℝ) =ᵐ[AgeMeasure τ_max] uv := by
  have hm : MemLp uv 1 (AgeMeasure τ_max) := memLp_one_iff_integrable.mpr huv
  change (((@dite _ (MemLp uv 1 (AgeMeasure τ_max)) (Classical.propDecidable _)
    (fun h ↦ h.toLp uv) (fun _ ↦ 0)) : AgeLpSpace τ_max) : ℝ → ℝ) =ᵐ[AgeMeasure τ_max] uv
  rw [dite_eq_left_of_eq_true (eq_true hm)]; exact hm.coeFn_toLp
/-- Exact `PreyPredatorSpace` distance between two embedded integrable states. -/
theorem norm_exactStateLp_sub_eq {τ_max xv₁ xv₂ : ℝ} {uv₁ uv₂ : ℝ → ℝ}
    (h1 : IntegrableOn uv₁ (Icc 0 τ_max) volume) (h2 : IntegrableOn uv₂ (Icc 0 τ_max) volume) :
    ‖exactStateLp τ_max xv₁ uv₁ - exactStateLp τ_max xv₂ uv₂‖ =
      |xv₁ - xv₂| + ∫ τ in Icc 0 τ_max, |uv₁ τ - uv₂ τ| := by
  rw [norm_preyPredatorSpace_eq, show (exactStateLp τ_max xv₁ uv₁ -
      exactStateLp τ_max xv₂ uv₂).fst = xv₁ - xv₂ from rfl,
    show (exactStateLp τ_max xv₁ uv₁ - exactStateLp τ_max xv₂ uv₂).snd =
      (exactStateLp τ_max xv₁ uv₁).snd - (exactStateLp τ_max xv₂ uv₂).snd from rfl,
    norm_ageLpSpace_sub_eq]; congr 1; refine integral_congr_ae ?_
  filter_upwards [exactStateLp_snd_coe_ae xv₁ h1, exactStateLp_snd_coe_ae xv₂ h2] with τ h₁ h₂
  rw [h₁, h₂]
/-- Upper bound `‖exactStateLp τ_max xv uv‖ ≤ |xv| + ∫_{Ici 0} |uv|`. -/
theorem norm_exactStateLp_le {τ_max xv : ℝ} {uv : ℝ → ℝ} (huv : IntegrableOn uv (Ici 0) volume) :
    ‖exactStateLp τ_max xv uv‖ ≤ |xv| + ∫ τ in Ici 0, |uv τ| := by
  rw [norm_preyPredatorSpace_eq_abs_add_integral, exactStateLp_fst, integral_congr_ae
    ((exactStateLp_snd_coe_ae xv (huv.mono_set Icc_subset_Ici_self)).mono
      fun _ hτ ↦ congrArg abs hτ)]
  simp_rw [← Real.norm_eq_abs]; exact add_le_add le_rfl (setIntegral_mono_set huv.norm
    (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall Icc_subset_Ici_self))
/-- Exact equality equating `exactStateLp ((N₂ : ℝ) * h) X (piecewiseLinearAge h N₂ U)` and
`eulerStateLp h N₂ X U`. -/
theorem exactStateLp_piecewiseLinearAge_eq (h : ℝ) (N₂ : ℕ) (X : ℝ) (U : ℕ → ℝ) :
    exactStateLp ((N₂ : ℝ) * h) X (piecewiseLinearAge h N₂ U) = eulerStateLp h N₂ X U := by
  refine WithLp.ofLp_injective _ (Prod.ext ?_ (Lp.ext ?_))
  · change (exactStateLp ((N₂ : ℝ) * h) X (piecewiseLinearAge h N₂ U)).fst =
      (eulerStateLp h N₂ X U).fst
    simp
  · change (((exactStateLp ((N₂ : ℝ) * h) X (piecewiseLinearAge h N₂ U)).snd :
      AgeLpSpace ((N₂ : ℝ) * h)) : ℝ → ℝ) =ᵐ[AgeMeasure ((N₂ : ℝ) * h)]
      ((eulerStateLp h N₂ X U).snd : ℝ → ℝ)
    exact (exactStateLp_snd_coe_ae X
      (continuousOn_piecewiseLinearAge h N₂ U).integrableOn_Icc).trans
      (eulerStateLp_snd_coe_ae h N₂ X U).symm

end Papers.arxiv_2502_19748
