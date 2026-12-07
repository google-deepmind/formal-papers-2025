module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khanh-Hung Giang-Tran, Nam Ho-Nguyen, Fatma
   Kılınç-Karzan, Lingqing Shen, "Convergence, Duality and Well-Posedness in Convex Bilevel
   Optimization", arXiv:2509.18304, https://arxiv.org/abs/2509.18304. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2509_18304.Basic

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Super-Optimality and Lagrange Duality Equivalence

Formalization of Section 2 of `arXiv:2509.18304v2` (`main.tex`),
establishing the equivalence between strong Lagrange duality ($d^* = f^*$) and the guarantee that
every weak asymptotic sequence has upper-level objective values converging to $f^*$, together with
the two-dimensional counterexample demonstrating super-optimality when strong duality fails.

## Main declarations

- `Papers.arxiv_2509_18304.exists_dual_value_sequence`: existence of a feasible sequence
  $\{x_t\} \subset X$ with $g(x_t) \to g^*$ and $\limsup_{t \to \infty} f(x_t) \le d^*$.
- `Papers.arxiv_2509_18304.strongDuality_iff_forall_weakAsymptoticSeq_strong`: equivalence
  between strong duality $d^* = f^*$ and strong asymptotic objective convergence for all weak
  asymptotic sequences.
- `Papers.arxiv_2509_18304.counterExampleSet`,
  `Papers.arxiv_2509_18304.counterExampleF`,
  `Papers.arxiv_2509_18304.counterExampleG`,
  `Papers.arxiv_2509_18304.isBilevelSolvable_counterExample`,
  `Papers.arxiv_2509_18304.lowerOptVal_counterExample`,
  `Papers.arxiv_2509_18304.bilevelOptVal_counterExample`,
  `Papers.arxiv_2509_18304.exists_weakAsymptoticSeq_not_strong_counterExample`,
  `Papers.arxiv_2509_18304.not_hasStrongDuality_counterExample`: counterexample where weak
  asymptotic convergence does not imply strong asymptotic convergence.

## Source correspondence

Anchored to `main.tex` (`arXiv:2509.18304v2`):

- `\label{ex:counter-example}`: `counterExampleSet`, `counterExampleF`,
  `counterExampleG`, `isBilevelSolvable_counterExample`, `lowerOptVal_counterExample`,
  `bilevelOptVal_counterExample`, `exists_weakAsymptoticSeq_not_strong_counterExample`,
  `not_hasStrongDuality_counterExample`.
- `\label{thm:duality-equivalence}`: `strongDuality_iff_forall_weakAsymptoticSeq_strong`.
- `\label{lemma:dual-value-sequence}`: `exists_dual_value_sequence`.
-/

public section

namespace Papers.arxiv_2509_18304

open Filter Topology

section DualityEquivalence

private lemma tendsto_add_one_atTop :
    Filter.Tendsto (fun t : ℕ ↦ (t : ℝ) + 1) atTop atTop :=
  Filter.tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop

private lemma tendsto_const_div_add_one (C : ℝ) :
    Filter.Tendsto (fun t : ℕ ↦ C / ((t : ℝ) + 1)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop tendsto_add_one_atTop

private lemma tendsto_one_div_sqrt_add_one :
    Filter.Tendsto (fun t : ℕ ↦ 1 / Real.sqrt ((t : ℝ) + 1)) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_add_one_atTop)

private lemma limsup_coe_le_of_eventually_le {u : ℕ → ℝ} {b : EReal}
    (h : ∀ c : ℝ, b < (c : EReal) → ∀ᶠ t : ℕ in atTop, u t ≤ c) :
    Filter.limsup (fun t ↦ (u t : EReal)) atTop ≤ b := by
  rw [Filter.limsup_le_iff']
  intro a ha
  cases a using EReal.rec with
  | bot => exact absurd ha not_lt_bot
  | top => exact Filter.Eventually.of_forall fun _ ↦ le_top
  | coe c =>
    filter_upwards [h c ha] with t ht
    exact EReal.coe_le_coe_iff.mpr ht

private lemma exists_dual_value_sequence_of_ne_bot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} {f g : E → ℝ} (h : IsBilevelSolvable X f g)
    (hd : lagrangeDualVal X f g ≠ ⊥) :
    ∃ x : ℕ → E, (∀ t, x t ∈ X) ∧
      Filter.Tendsto (fun t ↦ g (x t)) atTop (nhds (lowerOptVal X g)) ∧
      Filter.limsup (fun t ↦ (f (x t) : EReal)) atTop ≤ lagrangeDualVal X f g := by
  set gStar := lowerOptVal X g
  set fStar := bilevelOptVal X f g
  set dStar := lagrangeDualVal X f g
  have hd_ne_top : dStar ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (lagrangeDualVal_le_bilevelOptVal h) (EReal.coe_lt_top fStar))
  have hbot_lt : ⊥ < dStar := bot_lt_iff_ne_bot.mpr hd
  dsimp only [dStar] at hbot_lt
  rw [lagrangeDualVal_def, lt_sSup_iff] at hbot_lt
  rcases hbot_lt with ⟨_, ⟨lam₀, hlam₀ : 0 ≤ lam₀, rfl⟩, hq₀_bot⟩
  have hq₀_top : lagrangeDualFn X f g lam₀ ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (lagrangeDualFn_le_bilevelOptVal h lam₀) (EReal.coe_lt_top fStar))
  set r₀ := (lagrangeDualFn X f g lam₀).toReal
  have hr₀_eq : ((r₀ : ℝ) : EReal) = lagrangeDualFn X f g lam₀ :=
    EReal.coe_toReal hq₀_top (ne_of_gt hq₀_bot)
  have hq_finite : ∀ lam : ℝ, lam₀ ≤ lam →
      ((lagrangeDualFn X f g lam).toReal : EReal) = lagrangeDualFn X f g lam ∧
        r₀ ≤ (lagrangeDualFn X f g lam).toReal ∧ (lagrangeDualFn X f g lam).toReal ≤ fStar := by
    intro lam hlam
    have hge : ((r₀ : ℝ) : EReal) ≤ lagrangeDualFn X f g lam :=
      hr₀_eq.le.trans (lagrangeDualFn_monotoneOn h.bddBelow_g hlam₀ (hlam₀.trans hlam) hlam)
    have hle : lagrangeDualFn X f g lam ≤ (fStar : EReal) :=
      lagrangeDualFn_le_bilevelOptVal h lam
    have hcoe : ((lagrangeDualFn X f g lam).toReal : EReal) = lagrangeDualFn X f g lam :=
      EReal.coe_toReal (ne_of_lt (lt_of_le_of_lt hle (EReal.coe_lt_top fStar)))
        (ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe r₀) hge))
    exact ⟨hcoe, by rw [← EReal.coe_le_coe_iff, hcoe]; exact hge,
      by rw [← EReal.coe_le_coe_iff, hcoe]; exact hle⟩
  have hex : ∀ t : ℕ, ∃ x ∈ X,
      f x + ((t : ℝ) + 1 + lam₀) * (g x - gStar) ≤
        (lagrangeDualFn X f g ((t : ℝ) + 1 + lam₀)).toReal + 1 / ((t : ℝ) + 1) := by
    intro t
    set n : ℝ := (t : ℝ) + 1
    have hn : 0 < n := by positivity
    set r_t := (lagrangeDualFn X f g (n + lam₀)).toReal
    have hr_t_eq : ((r_t : ℝ) : EReal) = lagrangeDualFn X f g (n + lam₀) :=
      (hq_finite (n + lam₀) (le_add_of_nonneg_left (le_of_lt hn))).1
    have hlt : lagrangeDualFn X f g (n + lam₀) < ((r_t + 1 / n : ℝ) : EReal) := by
      rw [← hr_t_eq, EReal.coe_lt_coe_iff]
      exact lt_add_of_pos_right r_t (one_div_pos.mpr hn)
    rw [lagrangeDualFn_def, sInf_lt_iff] at hlt
    rcases hlt with ⟨_, ⟨x, hxX, rfl⟩, hx_lt⟩
    exact ⟨x, hxX, le_of_lt (EReal.coe_lt_coe_iff.mp hx_lt)⟩
  choose x hxX hx_bound using hex
  refine ⟨x, hxX, ?_, ?_⟩
  · have hg_nonneg : ∀ t : ℕ, 0 ≤ g (x t) - gStar := fun t ↦
      sub_nonneg.mpr (lowerOptVal_le h.bddBelow_g (hxX t))
    have hg_upper : ∀ t : ℕ, g (x t) - gStar ≤ (fStar + 1 - r₀) / ((t : ℝ) + 1) := by
      intro t
      set n : ℝ := (t : ℝ) + 1
      have hn : 0 < n := by positivity
      have hn1 : 1 ≤ n := by simp [n]
      have hr_t_le : (lagrangeDualFn X f g (n + lam₀)).toReal ≤ fStar :=
        (hq_finite (n + lam₀) (le_add_of_nonneg_left (le_of_lt hn))).2.2
      have hinv_le : 1 / n ≤ 1 := div_le_one_of_le₀ hn1 (le_of_lt hn)
      have hlow : r₀ ≤ f (x t) + lam₀ * (g (x t) - gStar) := by
        rw [← EReal.coe_le_coe_iff, hr₀_eq]
        exact lagrangeDualFn_le_eval lam₀ (hxX t)
      have hhigh := hx_bound t
      rw [le_div_iff₀ hn]
      nlinarith
    have hsub := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_div_add_one (fStar + 1 - r₀)) hg_nonneg hg_upper
    simpa using hsub.add_const gStar
  · refine limsup_coe_le_of_eventually_le fun c ha ↦ ?_
    have hd_coe : ((dStar.toReal : ℝ) : EReal) = dStar := EReal.coe_toReal hd_ne_top hd
    have hdc : dStar.toReal < c := by rw [← EReal.coe_lt_coe_iff, hd_coe]; exact ha
    filter_upwards [(tendsto_const_div_add_one 1).eventually (gt_mem_nhds (sub_pos.mpr hdc))]
      with t ht
    set n : ℝ := (t : ℝ) + 1
    have hn : 0 < n := by positivity
    have hlam_ge : lam₀ ≤ n + lam₀ := le_add_of_nonneg_left (le_of_lt hn)
    have hlam_nonneg : 0 ≤ n + lam₀ := hlam₀.trans hlam_ge
    have hr_t_eq : ((lagrangeDualFn X f g (n + lam₀)).toReal : EReal) =
        lagrangeDualFn X f g (n + lam₀) := (hq_finite (n + lam₀) hlam_ge).1
    have hr_t_le_d : (lagrangeDualFn X f g (n + lam₀)).toReal ≤ dStar.toReal := by
      rw [← EReal.coe_le_coe_iff, hr_t_eq, hd_coe]
      dsimp only [dStar]
      rw [lagrangeDualVal_def]
      exact le_sSup ⟨n + lam₀, hlam_nonneg, rfl⟩
    have hnl_nonneg : 0 ≤ (n + lam₀) * (g (x t) - gStar) :=
      mul_nonneg hlam_nonneg (sub_nonneg.mpr (lowerOptVal_le h.bddBelow_g (hxX t)))
    linarith [hx_bound t]

private lemma exists_dual_value_sequence_of_eq_bot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} {f g : E → ℝ} (h : IsBilevelSolvable X f g)
    (hd : lagrangeDualVal X f g = ⊥) :
    ∃ x : ℕ → E, (∀ t, x t ∈ X) ∧
      Filter.Tendsto (fun t ↦ g (x t)) atTop (nhds (lowerOptVal X g)) ∧
      Filter.limsup (fun t ↦ (f (x t) : EReal)) atTop ≤ lagrangeDualVal X f g := by
  set gStar := lowerOptVal X g
  set fStar := bilevelOptVal X f g
  have hq_bot : ∀ lam : ℝ, 0 ≤ lam → lagrangeDualFn X f g lam = ⊥ := by
    intro lam hlam
    refine le_bot_iff.mp ?_
    rw [← hd, lagrangeDualVal_def]
    exact le_sSup ⟨lam, hlam, rfl⟩
  have hex_z : ∀ t : ℕ, ∃ z ∈ X, f z + ((t : ℝ) + 1) * (g z - gStar) ≤ -((t : ℝ) + 1) := by
    intro t
    set n : ℝ := (t : ℝ) + 1
    have hlt : lagrangeDualFn X f g n < ((-n : ℝ) : EReal) := by
      rw [hq_bot n (by positivity)]
      exact EReal.bot_lt_coe (-n)
    rw [lagrangeDualFn_def, sInf_lt_iff] at hlt
    rcases hlt with ⟨_, ⟨z, hzX, rfl⟩, hz_lt⟩
    exact ⟨z, hzX, le_of_lt (EReal.coe_lt_coe_iff.mp hz_lt)⟩
  choose z hzX hz_bound using hex_z
  rcases h.nonempty_bilevelOptSet with ⟨xStar, hxStar⟩
  have hxStarX : xStar ∈ X := bilevelOptSet_subset hxStar
  have hgxStar : g xStar = gStar := g_eq_lowerOptVal_of_mem_bilevelOptSet hxStar
  have hfxStar : f xStar = fStar := f_eq_bilevelOptVal_of_mem_bilevelOptSet hxStar
  let Δ : ℕ → ℝ := fun t ↦ g (z t) - gStar
  let m : ℕ → ℝ := fun t ↦ max 1 (Δ t)
  let θ : ℕ → ℝ := fun t ↦ 1 / (Real.sqrt ((t : ℝ) + 1) * m t)
  let x : ℕ → E := fun t ↦ θ t • z t + (1 - θ t) • xStar
  have hΔ_nonneg : ∀ t, 0 ≤ Δ t := fun t ↦ sub_nonneg.mpr (lowerOptVal_le h.bddBelow_g (hzX t))
  have hm_ge_one : ∀ t, 1 ≤ m t := fun t ↦ le_max_left 1 (Δ t)
  have hΔ_le_m : ∀ t, Δ t ≤ m t := fun t ↦ le_max_right 1 (Δ t)
  have hθ_pos : ∀ t, 0 < θ t := fun t ↦
    one_div_pos.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity))
      (lt_of_lt_of_le zero_lt_one (hm_ge_one t)))
  have hθ_le_one : ∀ t, θ t ≤ 1 := by
    intro t
    have hprod1 : 1 ≤ Real.sqrt ((t : ℝ) + 1) * m t :=
      one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by simp)) (hm_ge_one t)
    exact div_le_one_of_le₀ hprod1 (zero_le_one.trans hprod1)
  have hxX : ∀ t, x t ∈ X := fun t ↦
    h.convex_X (hzX t) hxStarX (le_of_lt (hθ_pos t)) (sub_nonneg.mpr (hθ_le_one t))
      (add_sub_cancel (θ t) 1)
  refine ⟨x, hxX, ?_, ?_⟩
  · have hg_nonneg : ∀ t, 0 ≤ g (x t) - gStar := fun t ↦
      sub_nonneg.mpr (lowerOptVal_le h.bddBelow_g (hxX t))
    have hg_upper : ∀ t, g (x t) - gStar ≤ 1 / Real.sqrt ((t : ℝ) + 1) := by
      intro t
      have hconv := h.convexOn_g.2 (hzX t) hxStarX (le_of_lt (hθ_pos t))
        (sub_nonneg.mpr (hθ_le_one t)) (add_sub_cancel (θ t) 1)
      simp only [smul_eq_mul] at hconv
      rw [hgxStar] at hconv
      have hsqrt_pos : 0 < Real.sqrt ((t : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
      have hm_pos : 0 < m t := lt_of_lt_of_le zero_lt_one (hm_ge_one t)
      have hstep1 : g (x t) - gStar ≤ θ t * Δ t := by dsimp only [x, Δ]; linarith
      have hstep2 : θ t * Δ t ≤ 1 / Real.sqrt ((t : ℝ) + 1) := by
        dsimp only [θ]
        rw [one_div_mul_eq_div, div_le_div_iff₀ (mul_pos hsqrt_pos hm_pos) hsqrt_pos]
        nlinarith [hΔ_le_m t]
      exact hstep1.trans hstep2
    have hsub := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_sqrt_add_one hg_nonneg hg_upper
    simpa using hsub.add_const gStar
  · rw [hd]
    have hfx_upper : ∀ t : ℕ, f (x t) ≤ -Real.sqrt ((t : ℝ) + 1) + |fStar| := by
      intro t
      set n : ℝ := (t : ℝ) + 1
      have hn_pos : 0 < n := by positivity
      have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
      have hm_pos : 0 < m t := lt_of_lt_of_le zero_lt_one (hm_ge_one t)
      have hconv := h.convexOn_f.2 (hzX t) hxStarX (le_of_lt (hθ_pos t))
        (sub_nonneg.mpr (hθ_le_one t)) (add_sub_cancel (θ t) 1)
      have hfz : f (z t) ≤ -n * (1 + Δ t) := by
        have hb := hz_bound t; dsimp only [Δ, n] at hb ⊢; linarith
      have hratio : 1 ≤ (1 + Δ t) / m t :=
        (one_le_div hm_pos).mpr (max_le (by linarith [hΔ_nonneg t]) (by linarith))
      have hsq_id : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt (le_of_lt hn_pos)
      have hterm1 : θ t * f (z t) ≤ -Real.sqrt n := by
        have hmul1 : θ t * f (z t) ≤ θ t * (-n * (1 + Δ t)) :=
          mul_le_mul_of_nonneg_left hfz (le_of_lt (hθ_pos t))
        have hmul2 : θ t * (-n * (1 + Δ t)) = -(Real.sqrt n * ((1 + Δ t) / m t)) := by
          dsimp only [θ]
          have h1 : 1 / (Real.sqrt n * m t) * (-n * (1 + Δ t)) =
              1 / (Real.sqrt n * m t) * (-(Real.sqrt n * Real.sqrt n) * (1 + Δ t)) := by
            congr 2; rw [hsq_id]
          rw [h1]; field_simp [ne_of_gt hsqrt_pos, ne_of_gt hm_pos]
        have hmul3 : Real.sqrt n ≤ Real.sqrt n * ((1 + Δ t) / m t) :=
          le_mul_of_one_le_right (le_of_lt hsqrt_pos) hratio
        linarith
      have hterm2 : (1 - θ t) * fStar ≤ |fStar| := by
        have h1θ_nonneg : 0 ≤ 1 - θ t := sub_nonneg.mpr (hθ_le_one t)
        calc
          (1 - θ t) * fStar ≤ |(1 - θ t) * fStar| := le_abs_self _
          _ = (1 - θ t) * |fStar| := by rw [abs_mul, abs_of_nonneg h1θ_nonneg]
          _ ≤ 1 * |fStar| := mul_le_mul_of_nonneg_right (by linarith [hθ_pos t]) (abs_nonneg fStar)
          _ = |fStar| := one_mul _
      simp only [smul_eq_mul] at hconv
      rw [hfxStar] at hconv
      linarith
    refine limsup_coe_le_of_eventually_le fun c _ ↦ ?_
    have h3 : Filter.Tendsto (fun t : ℕ ↦ -Real.sqrt ((t : ℝ) + 1) + |fStar|) atTop atBot :=
      Filter.tendsto_atBot_add_const_right atTop |fStar|
        (Filter.tendsto_neg_atTop_atBot.comp (Real.tendsto_sqrt_atTop.comp tendsto_add_one_atTop))
    filter_upwards [h3.eventually (Iic_mem_atBot c)] with t ht
    exact (hfx_upper t).trans ht

/-- Existence of a dual-achieving lower-optimal sequence:
there exists $\{x_t\} \subset X$ with $\lim_{t \to \infty} g(x_t) = g^*$ and
$\limsup_{t \to \infty} f(x_t) \le d^*$. -/
theorem exists_dual_value_sequence {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {f g : E → ℝ} (h : IsBilevelSolvable X f g) :
    ∃ x : ℕ → E, (∀ t, x t ∈ X) ∧
      Filter.Tendsto (fun t ↦ g (x t)) Filter.atTop (nhds (lowerOptVal X g)) ∧
      Filter.limsup (fun t ↦ (f (x t) : EReal)) Filter.atTop ≤ lagrangeDualVal X f g := by
  by_cases hd : lagrangeDualVal X f g = ⊥
  · exact exists_dual_value_sequence_of_eq_bot h hd
  · exact exists_dual_value_sequence_of_ne_bot h hd

/-- Equivalence between strong Lagrange duality and strong asymptotic objective convergence:
under standing convexity and solvability (`IsBilevelSolvable`),
every weak asymptotic sequence is a strong asymptotic sequence if and only if strong duality
$d^* = f^*$ holds. -/
theorem strongDuality_iff_forall_weakAsymptoticSeq_strong {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {X : Set E} {f g : E → ℝ} (h : IsBilevelSolvable X f g) :
    (∀ x : ℕ → E, IsWeakAsymptoticSeq X f g x → IsStrongAsymptoticSeq X f g x) ↔
      HasStrongDuality X f g := by
  set gStar := lowerOptVal X g
  set fStar := bilevelOptVal X f g
  constructor
  · intro hall
    rw [lagrangeDualVal_eq_bilevelOptVal_iff h]
    rcases exists_dual_value_sequence h with ⟨x, hxX, hgx, hlimsup_d⟩
    have hweak : IsWeakAsymptoticSeq X f g x :=
      (isWeakAsymptoticSeq_def X f g x).mpr
        ⟨hxX, hlimsup_d.trans (lagrangeDualVal_le_bilevelOptVal h), hgx⟩
    rcases (isStrongAsymptoticSeq_def X f g x).mp (hall x hweak) with ⟨_, hfx, _⟩
    rw [← (EReal.tendsto_coe.mpr hfx).limsup_eq]
    exact hlimsup_d
  · intro hsd x hx
    rcases (isWeakAsymptoticSeq_def X f g x).mp hx with ⟨hxX, hlimsup, hgx⟩
    refine (isStrongAsymptoticSeq_def X f g x).mpr ⟨hxX, ?_, hgx⟩
    rw [← EReal.tendsto_coe]
    refine tendsto_of_le_liminf_of_limsup_le ?_ hlimsup
    rw [Filter.le_liminf_iff']
    intro a ha
    cases a using EReal.rec with
    | bot => exact Filter.Eventually.of_forall fun _ ↦ bot_le
    | top => exact absurd ha not_top_lt
    | coe c =>
      have hcf : c < fStar := EReal.coe_lt_coe_iff.mp ha
      set eps : ℝ := (fStar - c) / 2
      have heps : 0 < eps := by dsimp only [eps]; linarith
      have hlt_dual : ((fStar - eps : ℝ) : EReal) < lagrangeDualVal X f g := by
        rw [(hasStrongDuality_def X f g).mp hsd, EReal.coe_lt_coe_iff]; linarith
      rw [lagrangeDualVal_def, lt_sSup_iff] at hlt_dual
      rcases hlt_dual with ⟨_, ⟨lam, hlam : 0 ≤ lam, rfl⟩, hq_gt⟩
      have hscaled : Filter.Tendsto (fun t : ℕ ↦ lam * (g (x t) - gStar)) atTop (nhds 0) := by
        dsimp only [gStar]; simpa using (hgx.sub_const (lowerOptVal X g)).const_mul lam
      filter_upwards [hscaled.eventually (gt_mem_nhds heps)] with t ht
      have hreal_le : fStar - eps ≤ f (x t) + lam * (g (x t) - gStar) :=
        EReal.coe_le_coe_iff.mp ((le_of_lt hq_gt).trans (lagrangeDualFn_le_eval lam (hxX t)))
      have hcfx : c < f (x t) := by dsimp only [eps] at *; linarith
      exact EReal.coe_le_coe_iff.mpr (le_of_lt hcfx)

end DualityEquivalence

section Counterexample

/-- Feasible set $X := \{x \in \mathbb{R}^2 : x_1 \ge 1,\; 0 \le x_2 \le 1\}$ in the
super-optimality counterexample. -/
def counterExampleSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 1 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

lemma counterExampleSet_def :
    counterExampleSet = {x : EuclideanSpace ℝ (Fin 2) | 1 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  unfold counterExampleSet; rfl

@[simp]
lemma mem_counterExampleSet_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ counterExampleSet ↔ 1 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by
  rw [counterExampleSet_def]; rfl

/-- Upper-level objective $f(x) := x_2^2 - 2x_2 + [100 - x_1]_+^2$ in `\label{eq:counter}`. -/
def counterExampleF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 1) ^ 2 - 2 * x 1 + (max 0 (100 - x 0)) ^ 2

lemma counterExampleF_def :
    counterExampleF = fun x : EuclideanSpace ℝ (Fin 2) ↦
      (x 1) ^ 2 - 2 * x 1 + (max 0 (100 - x 0)) ^ 2 := by
  unfold counterExampleF; rfl

@[simp]
lemma counterExampleF_apply (x : EuclideanSpace ℝ (Fin 2)) :
    counterExampleF x = (x 1) ^ 2 - 2 * x 1 + (max 0 (100 - x 0)) ^ 2 := by
  rw [counterExampleF_def]

/-- Lower-level objective $g(x) := x_2^2 / x_1$ in `\label{eq:counter}`. -/
noncomputable def counterExampleG (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 1) ^ 2 / x 0

lemma counterExampleG_def :
    counterExampleG = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 2 / x 0 := by
  unfold counterExampleG; rfl

@[simp]
lemma counterExampleG_apply (x : EuclideanSpace ℝ (Fin 2)) :
    counterExampleG x = (x 1) ^ 2 / x 0 := by
  rw [counterExampleG_def]

private def counterPoint (u v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![u, v]

@[simp]
private lemma counterPoint_zero (u v : ℝ) : counterPoint u v 0 = u := rfl

@[simp]
private lemma counterPoint_one (u v : ℝ) : counterPoint u v 1 = v := rfl

private lemma continuous_coord (i : Fin 2) :
    Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x i :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i

private lemma weighted_sq_le {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    subst hb'; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]

private lemma convex_counterExampleSet : Convex ℝ counterExampleSet := by
  intro x hx y hy a b ha hb hab
  rcases mem_counterExampleSet_iff.mp hx with ⟨hx0, hx1_lo, hx1_hi⟩
  rcases mem_counterExampleSet_iff.mp hy with ⟨hy0, hy1_lo, hy1_hi⟩
  rw [mem_counterExampleSet_iff]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma convexOn_counterExampleF : ConvexOn ℝ counterExampleSet counterExampleF := by
  refine ⟨convex_counterExampleSet, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [counterExampleF_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hquad := weighted_sq_le (u := x 1) (v := y 1) ha hb hab
  have huv_eq : 100 - (a * x 0 + b * y 0) = a * (100 - x 0) + b * (100 - y 0) := by
    have hb' : b = 1 - a := by linarith
    subst hb'; ring
  have hmax_le : max 0 (100 - (a * x 0 + b * y 0)) ≤
      a * max 0 (100 - x 0) + b * max 0 (100 - y 0) := by
    rw [huv_eq]
    exact max_le (add_nonneg (mul_nonneg ha (le_max_left 0 _)) (mul_nonneg hb (le_max_left 0 _)))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right 0 _) hb))
  have hsq1 := pow_le_pow_left₀ (le_max_left 0 (100 - (a * x 0 + b * y 0))) hmax_le 2
  have hsq2 := weighted_sq_le (u := max 0 (100 - x 0)) (v := max 0 (100 - y 0)) ha hb hab
  linarith

private lemma convexOn_counterExampleG : ConvexOn ℝ counterExampleSet counterExampleG := by
  refine ⟨convex_counterExampleSet, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 1 ≤ x 0 := (mem_counterExampleSet_iff.mp hx).1
  have hy0 : 1 ≤ y 0 := (mem_counterExampleSet_iff.mp hy).1
  have hx0_pos : 0 < x 0 := by linarith
  have hy0_pos : 0 < y 0 := by linarith
  have hden_pos : 0 < a * x 0 + b * y 0 := by nlinarith
  simp only [counterExampleG_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hrhs : a * ((x 1) ^ 2 / x 0) + b * ((y 1) ^ 2 / y 0) =
      (a * (x 1) ^ 2 * y 0 + b * (y 1) ^ 2 * x 0) / (x 0 * y 0) := by
    field_simp [ne_of_gt hx0_pos, ne_of_gt hy0_pos]
  rw [hrhs, div_le_div_iff₀ hden_pos (mul_pos hx0_pos hy0_pos)]
  have hdiff : (a * (x 1) ^ 2 * y 0 + b * (y 1) ^ 2 * x 0) * (a * x 0 + b * y 0) -
      (a * x 1 + b * y 1) ^ 2 * (x 0 * y 0) = a * b * (x 1 * y 0 - y 1 * x 0) ^ 2 := by
    have hb' : b = 1 - a := by linarith
    subst hb'; ring
  have hnn : 0 ≤ a * b * (x 1 * y 0 - y 1 * x 0) ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

private lemma bddBelow_counterExampleG : BddBelow (counterExampleG '' counterExampleSet) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [counterExampleG_apply]
  exact div_nonneg (sq_nonneg _) (by linarith [(mem_counterExampleSet_iff.mp hx).1])

/-- Optimal value $g^* = 0$ of the lower-level problem in `\label{ex:counter-example}`. -/
theorem lowerOptVal_counterExample : lowerOptVal counterExampleSet counterExampleG = 0 := by
  refine le_antisymm ?_ ?_
  · have hle := lowerOptVal_le bddBelow_counterExampleG (x := counterPoint 1 0) (by simp)
    have hg₀ : counterExampleG (counterPoint 1 0) = 0 := by simp
    linarith
  · rw [lowerOptVal_def]
    refine le_csInf ⟨counterExampleG (counterPoint 1 0), counterPoint 1 0, by simp, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [counterExampleG_apply]
    exact div_nonneg (sq_nonneg _) (by linarith [(mem_counterExampleSet_iff.mp hx).1])

/-- Lower-level optimal set $X_g = \{(s, 0) \in \mathbb{R}^2 : s \ge 1\}$ in
`\label{ex:counter-example}`. -/
lemma mem_lowerOptSet_counterExample_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ lowerOptSet counterExampleSet counterExampleG ↔ 1 ≤ x 0 ∧ x 1 = 0 := by
  rw [mem_lowerOptSet_iff, lowerOptVal_counterExample, mem_counterExampleSet_iff,
    counterExampleG_apply]
  constructor
  · rintro ⟨⟨hx0, _, _⟩, hdiv⟩
    have hsq : (x 1) ^ 2 = 0 := (div_eq_zero_iff.mp hdiv).resolve_right (by linarith)
    exact ⟨hx0, sq_eq_zero_iff.mp hsq⟩
  · rintro ⟨hx0, hx1⟩
    exact ⟨⟨hx0, by simp [hx1], by simp [hx1]⟩, by simp [hx1]⟩

private lemma bddBelow_counterExampleF :
    BddBelow (counterExampleF '' lowerOptSet counterExampleSet counterExampleG) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [counterExampleF_apply, (mem_lowerOptSet_counterExample_iff.mp hx).2]
  nlinarith [sq_nonneg (max 0 (100 - x 0))]

/-- Optimal value $f^* = 0$ of the bilevel problem in `\label{ex:counter-example}`. -/
theorem bilevelOptVal_counterExample :
    bilevelOptVal counterExampleSet counterExampleF counterExampleG = 0 := by
  have hp₁ : counterPoint 100 0 ∈ lowerOptSet counterExampleSet counterExampleG :=
    mem_lowerOptSet_counterExample_iff.mpr ⟨by simp, by simp⟩
  refine le_antisymm ?_ ?_
  · have hle := bilevelOptVal_le bddBelow_counterExampleF hp₁
    have hf₁ : counterExampleF (counterPoint 100 0) = 0 := by simp
    linarith
  · rw [bilevelOptVal_def]
    refine le_csInf ⟨counterExampleF (counterPoint 100 0), counterPoint 100 0, hp₁, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [counterExampleF_apply, (mem_lowerOptSet_counterExample_iff.mp hx).2]
    nlinarith [sq_nonneg (max 0 (100 - x 0))]

/-- Bilevel optimal set $X^* = \{(s, 0) \in \mathbb{R}^2 : s \ge 100\}$ in
`\label{ex:counter-example}`. -/
lemma mem_bilevelOptSet_counterExample_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ bilevelOptSet counterExampleSet counterExampleF counterExampleG ↔ 100 ≤ x 0 ∧ x 1 = 0 := by
  rw [mem_bilevelOptSet_iff, bilevelOptVal_counterExample, mem_lowerOptSet_counterExample_iff,
    counterExampleF_apply]
  constructor
  · rintro ⟨⟨_, hx1⟩, hf⟩
    rw [hx1] at hf
    have hmax : max 0 (100 - x 0) = 0 := sq_eq_zero_iff.mp (by linarith)
    have hle : 100 - x 0 ≤ 0 := max_eq_left_iff.mp hmax
    exact ⟨by linarith, hx1⟩
  · rintro ⟨hx0, hx1⟩
    refine ⟨⟨by linarith, hx1⟩, ?_⟩
    have hmax : max 0 (100 - x 0) = 0 := max_eq_left (by linarith)
    simp [hx1, hmax]

private lemma isClosed_halfplane_zero (c : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin 2) | c ≤ x 0 ∧ x 1 = 0} :=
  (isClosed_le continuous_const (continuous_coord 0)).inter
    (isClosed_eq (continuous_coord 1) continuous_const)

/-- Standing convexity and solvability (`IsBilevelSolvable`) holds for the counterexample
instance. -/
theorem isBilevelSolvable_counterExample :
    IsBilevelSolvable counterExampleSet counterExampleF counterExampleG where
  isClosed_X := by
    rw [counterExampleSet_def]
    exact (isClosed_le continuous_const (continuous_coord 0)).inter
      ((isClosed_le continuous_const (continuous_coord 1)).inter
        (isClosed_le (continuous_coord 1) continuous_const))
  convex_X := convex_counterExampleSet
  convexOn_f := convexOn_counterExampleF
  convexOn_g := convexOn_counterExampleG
  bddBelow_g := bddBelow_counterExampleG
  nonempty_lowerOptSet := ⟨counterPoint 1 0, mem_lowerOptSet_counterExample_iff.mpr ⟨by simp, rfl⟩⟩
  isClosed_lowerOptSet := by
    convert isClosed_halfplane_zero 1 using 1
    exact Set.ext fun _ ↦ mem_lowerOptSet_counterExample_iff
  bddBelow_f := bddBelow_counterExampleF
  nonempty_bilevelOptSet :=
    ⟨counterPoint 100 0, mem_bilevelOptSet_counterExample_iff.mpr ⟨by simp, rfl⟩⟩
  isClosed_bilevelOptSet := by
    convert isClosed_halfplane_zero 100 using 1
    exact Set.ext fun _ ↦ mem_bilevelOptSet_counterExample_iff

/-- The sequence $x_t := (t + 1, 1) \in X$ satisfies `IsWeakAsymptoticSeq` with
$g(x_t) = 1/(t+1) \to 0 = g^*$ and $f(x_t) \to -1 < 0 = f^*$, hence fails
`IsStrongAsymptoticSeq`. -/
theorem exists_weakAsymptoticSeq_not_strong_counterExample :
    ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
      IsWeakAsymptoticSeq counterExampleSet counterExampleF counterExampleG x ∧
        ¬ IsStrongAsymptoticSeq counterExampleSet counterExampleF counterExampleG x := by
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun t ↦ counterPoint ((t : ℝ) + 1) 1
  have hxX : ∀ t, x t ∈ counterExampleSet := fun t ↦
    mem_counterExampleSet_iff.mpr ⟨by simp [x], by simp [x], by simp [x]⟩
  have hgx : Filter.Tendsto (fun t ↦ counterExampleG (x t)) atTop
      (nhds (lowerOptVal counterExampleSet counterExampleG)) := by
    rw [lowerOptVal_counterExample]
    simpa [x] using tendsto_const_div_add_one 1
  have hfx_neg1 : Filter.Tendsto (fun t ↦ counterExampleF (x t)) atTop (nhds (-1)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 99) fun t ht ↦ ?_
    have ht_real : (99 : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr ht
    have hmax : max 0 (100 - ((t : ℝ) + 1)) = 0 := max_eq_left (by linarith)
    simp [x, hmax]; norm_num
  refine ⟨x, ?_, ?_⟩
  · refine (isWeakAsymptoticSeq_def counterExampleSet counterExampleF counterExampleG x).mpr
      ⟨hxX, ?_, hgx⟩
    rw [(EReal.tendsto_coe.mpr hfx_neg1).limsup_eq, bilevelOptVal_counterExample,
      EReal.coe_le_coe_iff]
    norm_num
  · intro hstrong
    rcases (isStrongAsymptoticSeq_def counterExampleSet counterExampleF counterExampleG x).mp
      hstrong with ⟨_, hfx_zero, _⟩
    rw [bilevelOptVal_counterExample] at hfx_zero
    have heq := tendsto_nhds_unique hfx_neg1 hfx_zero
    norm_num at heq

/-- Strong Lagrange duality fails for the counterexample instance. -/
theorem not_hasStrongDuality_counterExample :
    ¬ HasStrongDuality counterExampleSet counterExampleF counterExampleG := by
  rcases exists_weakAsymptoticSeq_not_strong_counterExample with ⟨x, hweak, hnot_strong⟩
  exact fun hsd ↦ hnot_strong
    ((strongDuality_iff_forall_weakAsymptoticSeq_strong isBilevelSolvable_counterExample).mpr
      hsd x hweak)

end Counterexample

end Papers.arxiv_2509_18304
