module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beomhan Baek, Minhak Song, Chulhee Yun,
   "Implicit Bias of Per-sample Adam on Separable Data: Departure from the Full-batch Regime",
   arXiv:2510.26303 (v3), https://arxiv.org/abs/2510.26303. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2510_26303.ApproxAdam
public import Papers.arxiv_2510_26303.Defs

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Basic.Real.Basic
import Papers.arxiv_2510_26303.TechnicalLemmas

/-!
# Epoch-Wise and Proxy Approximations for `Inc-Adam`

Epoch-wise cyclic update approximation (`prop:approxAdam`), its $\mathcal{O}(r^{-a/2})$ rate
under polynomial learning rates, and the uniform-averaging `AdamProxy` approximation as
$\beta_2 \to 1^-$ (`prop:approxAdamProxy`).

All results are proved under standard Lean axioms. Anchored to `arXiv:2510.26303v3`
(`0_main_iclr2026.tex`, `1_appendix.tex`): Section 2 & Appendix D (`prop:approxAdam`) and
Section 4 & Appendix F (`prop:approxAdamProxy`). See `Papers/arxiv_2510_26303/README.md`
(`## Formalization Notes`) for statement-level discrepancies (`HasAsymptoticLRRatio η` and
factor $N$ in `prop:approxAdamProxy`).
-/

public section

namespace Papers.arxiv_2510_26303

open Filter Topology
open scoped InnerProductSpace

private theorem euclid_sum_apply {d : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin d)) (k : Fin d) : (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, PiLp.add_apply, ih]

private theorem abs_sqrt_sub_sqrt_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have h1 : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b :=
    abs_sub_le_iff.mpr ⟨by linarith [Real.sqrt_nonneg b], by linarith [Real.sqrt_nonneg a]⟩
  have h2 : |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) = |a - b| := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)), ← abs_mul,
      show (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) =
        Real.sqrt a ^ 2 - Real.sqrt b ^ 2 by ring, Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [← Real.sqrt_sq (abs_nonneg _)]; exact Real.sqrt_le_sqrt
    (by rw [sq]; exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq h2)

private theorem abs_div_sub_div_le_of_half {a b a' b' : ℝ} (hb : 0 < b)
    (hdiff : |b' - b| ≤ b / 2) :
    0 < b' ∧ |a' / b' - a / b| ≤ 2 * (|a' - a| / b + |a / b| * (|b' - b| / b)) := by
  have hb'_ge : b / 2 ≤ b' := by linarith [(abs_le.mp hdiff).1]
  have hb'_pos : 0 < b' := by linarith
  refine ⟨hb'_pos, ?_⟩
  rw [show a' / b' - a / b = ((a' - a) - (a / b) * (b' - b)) / b' by
    field_simp [hb.ne', hb'_pos.ne']; ring, abs_div, abs_of_pos hb'_pos]
  exact ((div_le_div_of_nonneg_right ((abs_sub _ _).trans (by rw [abs_mul])) hb'_pos.le).trans
    (div_le_div_of_nonneg_left (by positivity) (by linarith) hb'_ge)).trans_eq (by ring)

/-! ### Epoch-Wise Approximation for `Inc-Adam` (`prop:approxAdam`) -/
private theorem incAdam_epoch_telescope {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (η : ℕ → ℝ) (β₁ β₂ : ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    incAdamW ℓ x η β₁ β₂ w₀ ((r + 1) * N) - incAdamW ℓ x η β₁ β₂ w₀ (r * N) =
      -∑ s : Fin N, η (r * N + s.val) •
        entryDivSqrt (incAdamM ℓ x η β₁ β₂ w₀ (r * N + s.val))
          (incAdamV ℓ x η β₁ β₂ w₀ (r * N + s.val)) := by
  have h : ∀ n : ℕ, incAdamW ℓ x η β₁ β₂ w₀ (r * N + n) - incAdamW ℓ x η β₁ β₂ w₀ (r * N) =
      -∑ s ∈ Finset.range n, η (r * N + s) •
        entryDivSqrt (incAdamM ℓ x η β₁ β₂ w₀ (r * N + s))
          (incAdamV ℓ x η β₁ β₂ w₀ (r * N + s)) := fun n ↦ by
    induction n with | zero => simp | succ n ih =>
      rw [← add_assoc, incAdamW_succ, Finset.sum_range_succ, neg_add, sub_right_comm, ih,
        sub_eq_add_neg]
  rw [add_mul, one_mul, h N]
  congr 1; exact (Fin.sum_univ_eq_sum_range (fun s ↦ η (r * N + s) •
    entryDivSqrt (incAdamM ℓ x η β₁ β₂ w₀ (r * N + s))
      (incAdamV ℓ x η β₁ β₂ w₀ (r * N + s))) N).symm
private theorem cyclic_zero_sum {N : ℕ} (i : Fin N) (f : Fin N → ℝ) :
    ∑ j : Fin N, (0 : ℝ) ^ cyclicDiff i j * f j = f i := by
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by
    rw [zero_pow (mt (cyclicDiff_eq_zero_iff i j).mp hji.symm), zero_mul]) (fun h ↦ absurd
    (Finset.mem_univ i) h), cyclicDiff_self, pow_zero, one_mul]
private theorem sum_cyclic_sq_pos {N d : ℕ} (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) {β₂ : ℝ} (hβ₂ : 0 ≤ β₂)
    (i : Fin N) (u : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    0 < ∑ j : Fin N, β₂ ^ cyclicDiff i j * (sampleGrad ℓ x j u k) ^ 2 :=
  lt_of_lt_of_le (by
    rw [cyclicDiff_self, pow_zero, one_mul]
    exact sq_pos_of_ne_zero (sampleGrad_ne_zero ℓ hnz i u k))
    (Finset.single_le_sum (f := fun j : Fin N ↦ β₂ ^ cyclicDiff i j * (sampleGrad ℓ x j u k) ^ 2)
      (fun _ _ ↦ by positivity) (Finset.mem_univ i))
private theorem cyclic_ratio_abs_le_sqrt {N : ℕ} [NeZero N] {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (hβ₂1 : β₂ < 1) (i : Fin N) (g : Fin N → ℝ) :
    |∑ j : Fin N, β₁ ^ cyclicDiff i j * g j| ≤
      Real.sqrt N * Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff i j * (g j) ^ 2) := by
  rcases eq_or_lt_of_le (hβ₁.trans h12) with hβ₂0 | hβ₂0
  · have hβ₁0 : β₁ = 0 := le_antisymm (by linarith) hβ₁; subst hβ₁0; subst hβ₂0
    rw [cyclic_zero_sum, cyclic_zero_sum, Real.sqrt_sq_eq_abs]
    have h1N : (1 : ℝ) ≤ Real.sqrt N := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast NeZero.pos N)
    nlinarith [abs_nonneg (g i)]
  · refine abs_sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ _ ↦ pow_nonneg hβ₁ _)
      (fun _ _ ↦ pow_pos hβ₂0 _) (Nat.cast_nonneg N)
      ((Finset.sum_le_sum fun j _ ↦ ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]))
    rw [← pow_mul, mul_comm _ 2, pow_mul, div_le_one (pow_pos hβ₂0 _)]
    exact pow_le_pow_left₀ (sq_nonneg β₁)
      (by nlinarith : β₁ ^ 2 < β₂).le _
private theorem incAdamConst_bounds {N : ℕ} [NeZero N] {β₁ β₂ : ℝ}
    (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (hβ₂1 : β₂ < 1) :
    0 < incAdamConst N β₁ β₂ ∧ incAdamConst N β₁ β₂ ≤ Real.sqrt N := by
  have hβ₁1 : β₁ < 1 := lt_of_le_of_lt h12 hβ₂1; have hβ₂0 : 0 ≤ β₂ := hβ₁.trans h12
  have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁1; have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have h1β₁N : 0 < 1 - β₁ ^ N := sub_pos.mpr (pow_lt_one₀ hβ₁ hβ₁1 (NeZero.ne N))
  have h1β₂N : 0 < 1 - β₂ ^ N := sub_pos.mpr (pow_lt_one₀ hβ₂0 hβ₂1 (NeZero.ne N))
  rw [incAdamConst_def]
  refine ⟨mul_pos (div_pos h1β₁ h1β₁N) (Real.sqrt_pos.mpr (div_pos h1β₂N h1β₂)), ?_⟩
  have hfac1 : (1 - β₁) / (1 - β₁ ^ N) ≤ 1 := by
    rw [div_le_one h1β₁N, ← one_le_div h1β₁, ← sum_pow_fin_eq hβ₁1.ne]
    simpa using Finset.single_le_sum (f := fun j : Fin N ↦ β₁ ^ j.val)
      (fun j _ ↦ pow_nonneg hβ₁ _) (Finset.mem_univ (⟨0, NeZero.pos N⟩ : Fin N))
  have hfac2 : Real.sqrt ((1 - β₂ ^ N) / (1 - β₂)) ≤ Real.sqrt N := Real.sqrt_le_sqrt <| by
    rw [← sum_pow_fin_eq hβ₂1.ne]
    exact (Finset.sum_le_sum fun j _ ↦ pow_le_one₀ hβ₂0 hβ₂1.le).trans_eq (by simp)
  exact (mul_le_mul hfac1 hfac2 (Real.sqrt_nonneg _) zero_le_one).trans_eq (one_mul _)
private theorem tendsto_epoch_lr_ratio {N : ℕ} [NeZero N] {η : ℕ → ℝ}
    (hη : IsAdmissibleLR η) (hrat : HasAsymptoticLRRatio η) :
    Tendsto (fun r : ℕ ↦ 1 - η ((r + 1) * N) / η (r * N)) atTop (𝓝 0) := by
  have hpos := ((isAdmissibleLR_def η).mp hη).1; rw [hasAsymptoticLRRatio_iff] at hrat
  have hlim : ∀ n : ℕ, Tendsto (fun r : ℕ ↦ η (r * N + n) / η (r * N)) atTop (𝓝 1) := fun n ↦ by
    induction n with | zero => simp [div_self (hpos _).ne'] | succ n ih =>
      have hstep : Tendsto (fun r : ℕ ↦ η (r * N + n + 1) / η (r * N + n)) atTop (𝓝 1) :=
        hrat.comp (tendsto_atTop_atTop.mpr fun b ↦
          ⟨b, fun r hr ↦ by have := NeZero.pos N; nlinarith⟩)
      have hm : Tendsto (fun r ↦ (η (r * N + n) / η (r * N)) *
          (η (r * N + n + 1) / η (r * N + n))) atTop (𝓝 1) := by simpa using ih.mul hstep
      exact hm.congr fun r ↦ by rw [← add_assoc]; field_simp [(hpos _).ne']
  simpa [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((hlim N).congr fun r ↦ by rw [add_mul, one_mul])
private theorem incAdam_epoch_err_bound_zero {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {η : ℕ → ℝ}
    (hη : IsAdmissibleLR η) (w₀ : EuclideanSpace ℝ (Fin d)) (r : ℕ) :
    let w := incAdamW ℓ x η 0 0 w₀
    lInfNorm (-(η (r * N))⁻¹ • (w ((r + 1) * N) - w (r * N)) -
        incAdamEpochTerm ℓ x 0 0 (w (r * N))) ≤
      (N : ℝ) * (1 - η ((r + 1) * N) / η (r * N)) := by
  rw [isAdmissibleLR_def] at hη; obtain ⟨hη_pos, hη_anti, _, _, _⟩ := hη
  have h1sub : 0 ≤ 1 - η ((r + 1) * N) / η (r * N) := sub_nonneg.mpr <|
    (div_le_one (hη_pos _)).mpr (hη_anti (Nat.mul_le_mul_right N (Nat.le_succ r)))
  rw [lInfNorm_le_iff (mul_nonneg (Nat.cast_nonneg N) h1sub)]; intro k
  set w := incAdamW ℓ x η 0 0 w₀
  have hsign_eq : ∀ (s : Fin N) (u : EuclideanSpace ℝ (Fin d)),
      Real.sign (sampleGrad ℓ x s u k) = -Real.sign (x s k) := fun s u ↦ by
    rw [sampleGrad_apply]; have hd := ℓ.deriv_neg ⟪u, x s⟫_ℝ
    rcases lt_trichotomy (x s k) 0 with h | h | h
    · rw [Real.sign_of_neg h, Real.sign_of_pos (mul_pos_of_neg_of_neg hd h)]; norm_num
    · simp [h]
    · rw [Real.sign_of_pos h, Real.sign_of_neg (mul_neg_of_neg_of_pos hd h)]
  have hstep_sign : ∀ s : Fin N,
      incAdamM ℓ x η 0 0 w₀ (r * N + s.val) k /
          Real.sqrt (incAdamV ℓ x η 0 0 w₀ (r * N + s.val) k) = -Real.sign (x s k) := fun s ↦ by
    have hall : ∀ t : ℕ, incAdamM ℓ x η 0 0 w₀ t = sampleGrad ℓ x (Fin.ofNat N t) (w t) :=
      fun t ↦ by cases t <;> simp [incAdamM_zero, incAdamM_succ, w]
    rw [← incAdamM_abs_eq_sqrt_v_of_zero, hall, ofNat_mul_add_fin, div_abs_eq_sign, hsign_eq]
  have hepoch : incAdamEpochTerm ℓ x 0 0 (w (r * N)) k = ∑ s : Fin N, -Real.sign (x s k) := by
    rw [incAdamEpochTerm_apply, incAdamConst_def, zero_pow (NeZero.ne N), sub_zero, div_one,
      Real.sqrt_one, mul_one, one_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [cyclic_zero_sum, cyclic_zero_sum, Real.sqrt_sq_eq_abs, div_abs_eq_sign, hsign_eq]
  rw [show (-(η (r * N))⁻¹ • (w ((r + 1) * N) - w (r * N)) -
        incAdamEpochTerm ℓ x 0 0 (w (r * N))) k =
      ∑ s : Fin N, (η (r * N + s.val) / η (r * N) - 1) * (-Real.sign (x s k)) by
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, incAdam_epoch_telescope, PiLp.neg_apply,
      euclid_sum_apply, hepoch, neg_mul, mul_neg, neg_neg, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, entryDivSqrt_apply, hstep_sign s]; ring]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  have hle1 : η (r * N + s.val) / η (r * N) ≤ 1 :=
    (div_le_one (hη_pos _)).mpr (hη_anti (Nat.le_add_right _ _))
  have hge : η ((r + 1) * N) / η (r * N) ≤ η (r * N + s.val) / η (r * N) :=
    div_le_div_of_nonneg_right (hη_anti (by rw [add_mul, one_mul]; omega)) (hη_pos _).le
  rw [abs_mul, abs_neg, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
  exact (mul_le_mul (by linarith) (abs_sign_le_one _) (abs_nonneg _) h1sub).trans_eq (mul_one _)
private noncomputable def incAdamErr (N : ℕ) (η : ℕ → ℝ) (β s K c : ℝ) (r : ℕ) : ℝ :=
  s * (1 - β) * Real.exp (K * η (r * N)) * c * η (r * N) +
    s * (Real.exp (K * η (r * N)) - 1) + β ^ (r * N + 1)
private theorem incAdamErr_nonneg {N : ℕ} {η : ℕ → ℝ} {β s K c : ℝ} {r : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hs : 0 ≤ s) (hK : 0 ≤ K) (hc : 0 ≤ c) (hη : 0 ≤ η (r * N)) :
    0 ≤ incAdamErr N η β s K c r := by
  have h2 : 0 ≤ Real.exp (K * η (r * N)) - 1 := sub_nonneg.mpr (Real.one_le_exp (by positivity))
  have h1 : 0 ≤ 1 - β := sub_nonneg.mpr hβ1; dsimp [incAdamErr]; positivity
private theorem incAdamErr_mono_step {N : ℕ} {η : ℕ → ℝ} {β s K c : ℝ} {r t : ℕ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hs : 0 ≤ s) (hc : 0 ≤ c)
    (hηt : η t ≤ η (r * N)) (hrt : r * N ≤ t) :
    s * (1 - β) * Real.exp (K * η (r * N)) * c * η t +
        s * (Real.exp (K * η (r * N)) - 1) + β ^ (t + 1) ≤ incAdamErr N η β s K c r := by
  have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ1
  have h1 := mul_le_mul_of_nonneg_left hηt (by positivity :
    0 ≤ s * (1 - β) * Real.exp (K * η (r * N)) * c)
  have h2 : β ^ (t + 1) ≤ β ^ (r * N + 1) := pow_le_pow_of_le_one hβ0 hβ1 (by omega)
  dsimp [incAdamErr]; linarith
private theorem tendsto_incAdamErr {N : ℕ} [NeZero N] {η : ℕ → ℝ}
    (hη_zero : Tendsto η atTop (𝓝 0)) {β s K c : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Tendsto (incAdamErr N η β s K c) atTop (𝓝 0) := by
  have hmul : Tendsto (fun r : ℕ ↦ r * N) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ by have := NeZero.pos N; nlinarith⟩
  have hηr : Tendsto (fun r : ℕ ↦ η (r * N)) atTop (𝓝 0) := hη_zero.comp hmul
  have hexp : Tendsto (fun r : ℕ ↦ Real.exp (K * η (r * N))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp
      (by simpa using hηr.const_mul K : Tendsto (fun r ↦ K * η (r * N)) atTop (𝓝 0))
  refine (?_ : Tendsto (fun r ↦ incAdamErr N η β s K c r) atTop (𝓝 0)); dsimp only [incAdamErr]
  simpa using ((((hexp.const_mul (s * (1 - β))).mul_const c).mul hηr).add
    ((hexp.sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul s)).add
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hβ0 hβ1).comp ((tendsto_add_atTop_nat 1).comp hmul))
private theorem incAdam_epoch_err_bound_pos {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) {η : ℕ → ℝ}
    (hη : IsAdmissibleLR η) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (hβ₂0 : 0 < β₂)
    (hβ₂1 : β₂ < 1) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ (R₁ : ℕ) (c₂ c₂' c_b C_p : ℝ), 0 < c₂ ∧ 0 < c₂' ∧ 0 < c_b ∧ 0 < C_p ∧ ∀ r ≥ R₁,
        let w := incAdamW ℓ x η β₁ β₂ w₀
        let K := adamUpdateBoundConst β₁ β₂ * (N : ℝ) * l1DataRadius x
        lInfNorm (-(η (r * N))⁻¹ • (w ((r + 1) * N) - w (r * N)) -
            incAdamEpochTerm ℓ x β₁ β₂ (w (r * N))) ≤
          (N : ℝ) * (2 * (incAdamErr N η β₁ 1 K c₂ r / c_b +
            C_p * (Real.sqrt (incAdamErr N η β₂ 3 (2 * K) c₂' r) / c_b)) +
            C_p * (1 - η ((r + 1) * N) / η (r * N))) := by
  have h1β₂ : 0 < 1 - β₂ := sub_pos.mpr hβ₂1
  have h1β₂N : 0 < 1 - β₂ ^ N := sub_pos.mpr (pow_lt_one₀ hβ₂0.le hβ₂1 (NeZero.ne N))
  obtain ⟨t₁, c₂, c₂', hc₂, hc₂', hmom⟩ := lemma_approx_momentums ℓ hnz hη hβ₁ h12 hβ₂0 hβ₂1
  rw [isAdmissibleLR_def] at hη; obtain ⟨hη_pos, hη_anti, _, hη_zero, _⟩ := hη
  set α := adamUpdateBoundConst β₁ β₂; set D := l1DataRadius x; set K := α * (N : ℝ) * D
  set c_b := Real.sqrt (((1 - β₂) / (1 - β₂ ^ N)) * β₂ ^ N)
  set C_p := incAdamConst N β₁ β₂ * Real.sqrt N
  have hcb_pos : 0 < c_b := Real.sqrt_pos.mpr (mul_pos (div_pos h1β₂ h1β₂N) (pow_pos hβ₂0 N))
  have hCp_pos : 0 < C_p := mul_pos (incAdamConst_bounds hβ₁ h12 hβ₂1).1
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N)))
  have hD0 : 0 ≤ D := (lOneNorm_nonneg _).trans (lOneNorm_le_l1DataRadius x ⟨0, NeZero.pos N⟩)
  have hα0 : 0 < α :=
    adamUpdateBoundConst_pos hβ₁ (by nlinarith : β₁ ^ 2 < β₂) hβ₂1
  have hK0 : 0 ≤ K := by positivity
  have hsq_lim : Tendsto (fun r ↦ Real.sqrt (incAdamErr N η β₂ 3 (2 * K) c₂' r) / c_b)
      atTop (𝓝 0) := by
    simpa [Function.comp_def, Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp
      (tendsto_incAdamErr (N := N) hη_zero hβ₂0.le hβ₂1)).div_const c_b
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.mp
    (hsq_lim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨max (t₁ + 1) R₂, c₂, c₂', c_b, C_p, hc₂, hc₂', hcb_pos, hCp_pos, fun r hr ↦ ?_⟩
  have hηr0 : 0 < η (r * N) := hη_pos (r * N)
  have h1sub : 0 ≤ 1 - η ((r + 1) * N) / η (r * N) := sub_nonneg.mpr <|
    (div_le_one hηr0).mpr (hη_anti (Nat.mul_le_mul_right N (Nat.le_succ r)))
  have hEv_nn : 0 ≤ incAdamErr N η β₂ 3 (2 * K) c₂' r :=
    incAdamErr_nonneg hβ₂0.le hβ₂1.le (by norm_num) (mul_nonneg zero_le_two hK0) hc₂'.le hηr0.le
  rw [lInfNorm_le_iff (by
    have := incAdamErr_nonneg hβ₁ (h12.trans hβ₂1.le) zero_le_one hK0 hc₂.le hηr0.le; positivity)]
  intro k; set w := incAdamW ℓ x η β₁ β₂ w₀; set m := incAdamM ℓ x η β₁ β₂ w₀
  set v := incAdamV ℓ x η β₁ β₂ w₀; set w_r := w (r * N)
  set p : Fin N → ℝ := fun s ↦ incAdamConst N β₁ β₂ *
    (∑ j : Fin N, β₁ ^ cyclicDiff s j * sampleGrad ℓ x j w_r k) /
      Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff s j * (sampleGrad ℓ x j w_r k) ^ 2)
  rw [show (-(η (r * N))⁻¹ • (w ((r + 1) * N) - w (r * N)) -
        incAdamEpochTerm ℓ x β₁ β₂ w_r) k = ∑ s : Fin N, ((η (r * N + s.val) / η (r * N)) *
        (m (r * N + s.val) k / Real.sqrt (v (r * N + s.val) k) - p s) +
        (η (r * N + s.val) / η (r * N) - 1) * p s) by
    rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, incAdam_epoch_telescope, PiLp.neg_apply,
      euclid_sum_apply, incAdamEpochTerm_apply, neg_mul, mul_neg, neg_neg, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [PiLp.smul_apply, smul_eq_mul, entryDivSqrt_apply]; dsimp [p, m, v]; ring]
  refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
  set t := r * N + s.val
  obtain ⟨hm_b, hv_b⟩ := hmom w₀ r s k (by
    have := le_trans (le_max_left _ _) hr; have := NeZero.pos N; nlinarith)
  set M_0 := Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦ |sampleGrad ℓ x j w_r k|)
  have hM0_pos : 0 < M_0 := lt_of_lt_of_le (abs_pos.mpr (sampleGrad_ne_zero ℓ hnz s w_r k))
    (Finset.le_sup' (f := fun j : Fin N ↦ |sampleGrad ℓ x j w_r k|) (Finset.mem_univ s))
  set a := incAdamApproxM ℓ x β₁ s w_r k; set b := Real.sqrt (incAdamApproxV ℓ x β₂ s w_r k)
  have hcbM : c_b * M_0 ≤ b := by
    rw [← le_div_iff₀' hcb_pos]; refine Finset.sup'_le _ _ fun j _ ↦ (le_div_iff₀' hcb_pos).mpr ?_
    rw [show c_b * |sampleGrad ℓ x j w_r k| =
      Real.sqrt (((1 - β₂) / (1 - β₂ ^ N)) * β₂ ^ N * (sampleGrad ℓ x j w_r k) ^ 2) by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq_eq_abs]]
    refine Real.sqrt_le_sqrt ?_; rw [incAdamApproxV_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (pow_le_pow_of_le_one hβ₂0.le hβ₂1.le (cyclicDiff_lt s j).le) (sq_nonneg _)).trans
      (Finset.single_le_sum (f := fun i : Fin N ↦ β₂ ^ cyclicDiff s i *
        (sampleGrad ℓ x i w_r k) ^ 2) (fun _ _ ↦ by positivity) (Finset.mem_univ j)))
      (div_pos h1β₂ h1β₂N).le
  have hb_pos : 0 < b := lt_of_lt_of_le (mul_pos hcb_pos hM0_pos) hcbM
  have hab_eq : a / b = p s := by
    dsimp [a, b, p]; rw [incAdamApproxM_apply, incAdamApproxV_apply, incAdamConst_def,
      Real.sqrt_mul (div_pos h1β₂ h1β₂N).le, Real.sqrt_div h1β₂.le, Real.sqrt_div h1β₂N.le]
    field_simp [(Real.sqrt_pos.mpr h1β₂).ne', (Real.sqrt_pos.mpr h1β₂N).ne']
  have hp_le : |p s| ≤ C_p := by
    have hden := Real.sqrt_pos.mpr (sum_cyclic_sq_pos ℓ hnz hβ₂0.le s w_r k)
    dsimp [p, C_p]; rw [mul_div_assoc, abs_mul, abs_div,
      abs_of_pos (incAdamConst_bounds hβ₁ h12 hβ₂1).1, abs_of_pos hden]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hden).mpr
      (cyclic_ratio_abs_le_sqrt hβ₁ h12 hβ₂1 s _)) (incAdamConst_bounds hβ₁ h12 hβ₂1).1.le
  have hη_le : η t ≤ η (r * N) := hη_anti (Nat.le_add_right _ _)
  have hεm_le := incAdamErr_mono_step (N := N) (K := K) hβ₁ (h12.trans hβ₂1.le) zero_le_one hc₂.le
    hη_le (Nat.le_add_right _ _)
  have hεv_le := incAdamErr_mono_step (N := N) (K := 2 * K) hβ₂0.le hβ₂1.le
    (by norm_num : (0 : ℝ) ≤ 3) hc₂'.le hη_le (Nat.le_add_right _ _)
  rw [one_mul, one_mul] at hεm_le; dsimp only at hv_b
  rw [show 2 * α * (N : ℝ) * D * η (r * N) = 2 * K * η (r * N) by dsimp [K]; ring] at hv_b
  have hm_div : |m t k - a| / b ≤ incAdamErr N η β₁ 1 K c₂ r / c_b :=
    (div_le_div₀ (mul_nonneg (incAdamErr_nonneg hβ₁ (h12.trans hβ₂1.le)
        zero_le_one hK0 hc₂.le hηr0.le) hM0_pos.le)
      (hm_b.trans (mul_le_mul_of_nonneg_right hεm_le hM0_pos.le))
      (mul_pos hcb_pos hM0_pos) hcbM).trans_eq (mul_div_mul_right _ _ hM0_pos.ne')
  have hv_div : |Real.sqrt (v t k) - b| / b ≤
      Real.sqrt (incAdamErr N η β₂ 3 (2 * K) c₂' r) / c_b := by
    have hM20_le : Finset.univ.sup' Finset.univ_nonempty (fun j : Fin N ↦
        |sampleGrad ℓ x j w_r k| ^ 2) ≤ M_0 ^ 2 := Finset.sup'_le _ _ fun j _ ↦
      pow_le_pow_left₀ (abs_nonneg _)
        (Finset.le_sup' (f := fun i : Fin N ↦ |sampleGrad ℓ x i w_r k|) (Finset.mem_univ j)) 2
    have h1 : |Real.sqrt (v t k) - b| ≤ Real.sqrt (incAdamErr N η β₂ 3 (2 * K) c₂' r) * M_0 :=
      (abs_sqrt_sub_sqrt_le (incAdamV_pos ℓ hnz η hβ₂0.le hβ₂1 w₀ t k).le (by
        rw [incAdamApproxV_apply]; exact mul_nonneg (div_pos h1β₂ h1β₂N).le
          (Finset.sum_nonneg fun _ _ ↦ by positivity))).trans
        <| (Real.sqrt_le_sqrt (hv_b.trans (mul_le_mul hεv_le hM20_le
          ((sq_nonneg _).trans (Finset.le_sup' (f := fun j : Fin N ↦
            |sampleGrad ℓ x j w_r k| ^ 2) (Finset.mem_univ s))) hEv_nn))).trans_eq
          (by rw [Real.sqrt_mul hEv_nn, Real.sqrt_sq hM0_pos.le])
    exact (div_le_div₀ (mul_nonneg (Real.sqrt_nonneg _) hM0_pos.le) h1
      (mul_pos hcb_pos hM0_pos) hcbM).trans_eq (mul_div_mul_right _ _ hM0_pos.ne')
  have hrat_err : |m t k / Real.sqrt (v t k) - p s| ≤
      2 * (incAdamErr N η β₁ 1 K c₂ r / c_b +
        C_p * (Real.sqrt (incAdamErr N η β₂ 3 (2 * K) c₂' r) / c_b)) := by
    rw [← hab_eq]
    have h1 := (abs_div_sub_div_le_of_half (a := a) (a' := m t k) hb_pos
      (((div_le_iff₀ hb_pos).mp hv_div).trans
        ((mul_le_mul_of_nonneg_right (hR₂ r (le_trans (le_max_right _ _) hr)) hb_pos.le).trans_eq
          (by ring)))).2
    have h2 : |a / b| * (|Real.sqrt (v t k) - b| / b) ≤
        C_p * (Real.sqrt (incAdamErr N η β₂ 3 (2 * K) c₂' r) / c_b) := by
      rw [hab_eq]; exact mul_le_mul hp_le hv_div (by positivity) hCp_pos.le
    exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add hm_div h2) zero_le_two)
  have hlr1 : |η t / η (r * N)| ≤ 1 := by
    rw [abs_of_pos (div_pos (hη_pos t) hηr0)]; exact (div_le_one hηr0).mpr hη_le
  have ht1 := (mul_le_mul hlr1 hrat_err (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hlr2 : |η t / η (r * N) - 1| ≤ 1 - η ((r + 1) * N) / η (r * N) := by
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one hηr0).mpr hη_le)), neg_sub]
    linarith [div_le_div_of_nonneg_right
      (hη_anti (show t ≤ (r + 1) * N by dsimp [t]; rw [add_mul, one_mul]; omega)) hηr0.le]
  have ht2 := (mul_le_mul hlr2 hp_le (abs_nonneg _) h1sub).trans_eq (mul_comm _ _)
  rw [← abs_mul] at ht1 ht2; exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
/-- Epoch-wise approximation of `Inc-Adam` (`prop:approxAdam`). Requires
`HasAsymptoticLRRatio η` to factor $\eta_{rN}$ out of the epoch sum. -/
theorem prop_approxAdam {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) {η : ℕ → ℝ}
    (hη : IsAdmissibleLR η) (hrat : HasAsymptoticLRRatio η) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁)
    (h12 : β₁ ≤ β₂) (hβ₂1 : β₂ < 1) (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ ε : ℕ → EuclideanSpace ℝ (Fin d), Tendsto ε atTop (𝓝 0) ∧ ∀ r : ℕ,
        incAdamW ℓ x η β₁ β₂ w₀ ((r + 1) * N) - incAdamW ℓ x η β₁ β₂ w₀ (r * N) =
          -η (r * N) • (incAdamEpochTerm ℓ x β₁ β₂ (incAdamW ℓ x η β₁ β₂ w₀ (r * N)) + ε r) := by
  have hη_pos := ((isAdmissibleLR_def η).mp hη).1
  have hη_zero := ((isAdmissibleLR_def η).mp hη).2.2.2.1; set w := incAdamW ℓ x η β₁ β₂ w₀
  set ε : ℕ → EuclideanSpace ℝ (Fin d) := fun r ↦
    -(η (r * N))⁻¹ • (w ((r + 1) * N) - w (r * N)) - incAdamEpochTerm ℓ x β₁ β₂ (w (r * N))
  refine ⟨ε, ?_, fun r ↦ by
    dsimp [ε]; rw [add_sub_cancel, smul_smul, neg_mul, mul_neg, neg_neg,
      mul_inv_cancel₀ (hη_pos _).ne', one_smul]⟩
  have hratio_lim := tendsto_epoch_lr_ratio (N := N) hη hrat
  rcases eq_or_lt_of_le (hβ₁.trans h12) with hβ₂0 | hβ₂0
  · have hβ₁0 : β₁ = 0 := le_antisymm (by linarith) hβ₁; subst hβ₁0; subst hβ₂0
    refine squeeze_zero_norm' (Eventually.of_forall fun r ↦ (norm_le_sqrt_mul_lInfNorm _).trans
      (mul_le_mul_of_nonneg_left (incAdam_epoch_err_bound_zero ℓ hη w₀ r)
        (Real.sqrt_nonneg _))) ?_
    simpa using (hratio_lim.const_mul (N : ℝ)).const_mul (Real.sqrt d)
  · obtain ⟨R₁, c₂, c₂', c_b, C_p, _, _, _, _, hbd⟩ :=
      incAdam_epoch_err_bound_pos ℓ hnz hη hβ₁ h12 hβ₂0 hβ₂1 w₀
    set K := adamUpdateBoundConst β₁ β₂ * (N : ℝ) * l1DataRadius x
    have hEm := tendsto_incAdamErr (N := N) (s := 1) (K := K) (c := c₂) hη_zero hβ₁
      (lt_of_le_of_lt h12 hβ₂1)
    have hEv := tendsto_incAdamErr (N := N) (s := 3) (K := 2 * K) (c := c₂') hη_zero hβ₂0.le hβ₂1
    have hsq : Tendsto (fun r ↦ Real.sqrt (incAdamErr N η β₂ 3 (2 * K) c₂' r) / c_b)
        atTop (𝓝 0) := by simpa [Function.comp_def, Real.sqrt_zero] using
        ((Real.continuous_sqrt.tendsto 0).comp hEv).div_const c_b
    refine squeeze_zero_norm' ?_ (by
      simpa using (((((hEm.div_const c_b).add (hsq.const_mul C_p)).const_mul 2).add
        (hratio_lim.const_mul C_p)).const_mul (N : ℝ)).const_mul (Real.sqrt d) :
      Tendsto (fun r ↦ Real.sqrt d * ((N : ℝ) * (2 * (incAdamErr N η β₁ 1 K c₂ r / c_b +
        C_p * (Real.sqrt (incAdamErr N η β₂ 3 (2 * K) c₂' r) / c_b)) +
        C_p * (1 - η ((r + 1) * N) / η (r * N))))) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop R₁] with r hr
    exact (norm_le_sqrt_mul_lInfNorm _).trans
      (mul_le_mul_of_nonneg_left (hbd r hr) (Real.sqrt_nonneg _))
private theorem pow_le_const_mul_rpow {N : ℕ} [NeZero N] {β a : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (ha1 : a ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ 1, β ^ (r * N + 1) ≤ C * (r : ℝ) ^ (-a) := by
  rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
  · exact ⟨1, zero_lt_one, fun r _ ↦ by rw [zero_pow (Nat.succ_ne_zero _), one_mul]; positivity⟩
  · set u := β⁻¹ - 1; have hu : 0 < u := sub_pos.mpr ((one_lt_inv₀ hβ_pos).mpr hβ1)
    have hbern : ∀ m : ℕ, 1 + (m : ℝ) * u ≤ (1 + u) ^ m := fun m ↦ by
      induction m with | zero => simp | succ k ih =>
        rw [pow_succ]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg k) (sq_nonneg u)]
    refine ⟨u⁻¹, inv_pos.mpr hu, fun r hr ↦ ?_⟩
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hinv_le : (r : ℝ) * u ≤ (β ^ r)⁻¹ := by
      have h1 := hbern r; rw [show 1 + u = β⁻¹ by dsimp [u]; ring, inv_pow] at h1; linarith
    have hβr : β ^ r ≤ u⁻¹ * (r : ℝ)⁻¹ := by
      have h1 := inv_anti₀ (mul_pos hr_pos hu) hinv_le; rwa [inv_inv, mul_inv, mul_comm] at h1
    have hr_rpow : (r : ℝ)⁻¹ ≤ (r : ℝ) ^ (-a) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) (by linarith)
    exact (pow_le_pow_of_le_one hβ_pos.le hβ1.le (by have := NeZero.pos N; nlinarith)).trans
      (hβr.trans (mul_le_mul_of_nonneg_left hr_rpow (inv_pos.mpr hu).le))
private theorem incAdamErr_polyLR_le {N : ℕ} [NeZero N] {a β s K c : ℝ}
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hc : 0 ≤ c) :
    ∃ L : ℝ, 0 < L ∧ ∀ r ≥ 1, incAdamErr N (polyLR a) β s K c r ≤ L * (r : ℝ) ^ (-a) := by
  have hη := isAdmissibleLR_polyLR ha0 ha1; have hη_pos := ((isAdmissibleLR_def _).mp hη).1
  obtain ⟨C₁, hC₁, hpow⟩ := pow_le_const_mul_rpow (N := N) hβ0 hβ1 ha1
  set M := Real.exp (K * polyLR a 0); set L := s * (1 - β) * M * c + s * K * M + C₁
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1; refine ⟨L, by positivity, fun r hr ↦ ?_⟩
  have hpoly : polyLR a (r * N) ≤ (r : ℝ) ^ (-a) := by
    rw [polyLR_apply]
    refine Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (by omega)) ?_ (by linarith)
    have : (r : ℝ) ≤ (r * N : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right r (NeZero.pos N)
    linarith
  have hexp : Real.exp (K * polyLR a (r * N)) ≤ M := Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (((isAdmissibleLR_def _).mp hη).2.1 (Nat.zero_le _)) hK)
  have hexp_sub : Real.exp (K * polyLR a (r * N)) - 1 ≤ K * M * (r : ℝ) ^ (-a) := by
    have h1 : Real.exp (K * polyLR a (r * N)) - 1 ≤
        K * polyLR a (r * N) * Real.exp (K * polyLR a (r * N)) := by
      have h := mul_le_mul_of_nonneg_right
        (by linarith [Real.add_one_le_exp (-(K * polyLR a (r * N)))] :
          1 - K * polyLR a (r * N) ≤ Real.exp (-(K * polyLR a (r * N))))
        (Real.exp_pos (K * polyLR a (r * N))).le
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h; linarith
    exact h1.trans <| (mul_le_mul (mul_le_mul_of_nonneg_left hpoly hK) hexp (Real.exp_pos _).le
      (by positivity)).trans_eq (by ring)
  have ht1 := mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ s * (1 - β))) hc) hpoly (hη_pos _).le
    (by positivity)
  have ht2 := (mul_le_mul_of_nonneg_left hexp_sub hs).trans_eq
    (by ring : s * (K * M * (r : ℝ) ^ (-a)) = s * K * M * (r : ℝ) ^ (-a))
  dsimp [incAdamErr, L]; linarith [hpow r hr]
/-- Quantitative $\mathcal{O}(r^{-a/2})$ epoch-wise approximation of `Inc-Adam` under
polynomial learning rates $\eta_t = (t + 2)^{-a}$ for $a \in (0, 1]$ (`prop:approxAdam`). -/
theorem prop_approxAdam_polyLR {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) {a : ℝ} (ha0 : 0 < a)
    (ha1 : a ≤ 1) {β₁ β₂ : ℝ} (hβ₁ : 0 ≤ β₁) (h12 : β₁ ≤ β₂) (hβ₂1 : β₂ < 1)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ ε : ℕ → EuclideanSpace ℝ (Fin d), Tendsto ε atTop (𝓝 0) ∧
      (∀ r : ℕ, incAdamW ℓ x (polyLR a) β₁ β₂ w₀ ((r + 1) * N) -
            incAdamW ℓ x (polyLR a) β₁ β₂ w₀ (r * N) = -polyLR a (r * N) •
            (incAdamEpochTerm ℓ x β₁ β₂ (incAdamW ℓ x (polyLR a) β₁ β₂ w₀ (r * N)) + ε r)) ∧
      ∃ C : ℝ, 0 < C ∧ ∃ R : ℕ, ∀ r ≥ R, lInfNorm (ε r) ≤ C * (r : ℝ) ^ (-a / 2) := by
  have hη := isAdmissibleLR_polyLR ha0 ha1; have hη_pos := ((isAdmissibleLR_def _).mp hη).1
  set w := incAdamW ℓ x (polyLR a) β₁ β₂ w₀; set ε : ℕ → EuclideanSpace ℝ (Fin d) := fun r ↦
    -(polyLR a (r * N))⁻¹ • (w ((r + 1) * N) - w (r * N)) -
      incAdamEpochTerm ℓ x β₁ β₂ (w (r * N))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have hlr_rate : ∀ r ≥ 1, 1 - polyLR a ((r + 1) * N) / polyLR a (r * N) ≤
      a * (r : ℝ) ^ (-a / 2) := fun r hr ↦ by
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have h2 : a * (N : ℝ) / ((r : ℝ) * N + 2) ≤ a * (r : ℝ)⁻¹ :=
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hr_pos hN_pos)
        (by linarith)).trans_eq (by field_simp [hr_pos.ne', hN_pos.ne'])
    have h3 : (r : ℝ)⁻¹ ≤ (r : ℝ) ^ (-a / 2) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr) (by linarith)
    exact (polyLR_epoch_ratio_bound ha0 ha1 N r).trans
      (h2.trans (mul_le_mul_of_nonneg_left h3 ha0.le))
  have hrate : ∃ C : ℝ, 0 < C ∧ ∃ R : ℕ, ∀ r ≥ R, lInfNorm (ε r) ≤ C * (r : ℝ) ^ (-a / 2) := by
    rcases eq_or_lt_of_le (hβ₁.trans h12) with hβ₂0 | hβ₂0
    · have hβ₁0 : β₁ = 0 := le_antisymm (by linarith) hβ₁; subst hβ₁0; subst hβ₂0
      exact ⟨(N : ℝ) * a, mul_pos hN_pos ha0, 1, fun r hr ↦
        (incAdam_epoch_err_bound_zero ℓ hη w₀ r).trans
          ((mul_le_mul_of_nonneg_left (hlr_rate r hr) hN_pos.le).trans_eq (by ring))⟩
    · obtain ⟨R₁, c₂, c₂', c_b, C_p, hc₂, hc₂', hcb, hCp, hbd⟩ :=
        incAdam_epoch_err_bound_pos ℓ hnz hη hβ₁ h12 hβ₂0 hβ₂1 w₀
      set K := adamUpdateBoundConst β₁ β₂ * (N : ℝ) * l1DataRadius x
      have hD0 : 0 ≤ l1DataRadius x :=
        (lOneNorm_nonneg _).trans (lOneNorm_le_l1DataRadius x ⟨0, NeZero.pos N⟩)
      have hα0 : 0 ≤ adamUpdateBoundConst β₁ β₂ := (adamUpdateBoundConst_pos hβ₁
        (by nlinarith : β₁ ^ 2 < β₂) hβ₂1).le
      have hK0 : 0 ≤ K := by positivity
      obtain ⟨K_m, hKm, hEm⟩ := incAdamErr_polyLR_le (N := N) ha0 ha1 hβ₁
        (lt_of_le_of_lt h12 hβ₂1) zero_le_one hK0 hc₂.le
      obtain ⟨K_v, hKv, hEv⟩ := incAdamErr_polyLR_le (N := N) ha0 ha1 hβ₂0.le hβ₂1
        (by norm_num : (0 : ℝ) ≤ 3) (by positivity : 0 ≤ 2 * K) hc₂'.le
      set C := (N : ℝ) * (2 * (K_m / c_b + C_p * (Real.sqrt K_v / c_b)) + C_p * a)
      refine ⟨C, by positivity, max R₁ 1, fun r hr ↦ ?_⟩
      have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
      have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
      have hEm_le : incAdamErr N (polyLR a) β₁ 1 K c₂ r ≤ K_m * (r : ℝ) ^ (-a / 2) :=
        (hEm r hr1).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hr1) (by linarith)) hKm.le)
      have hEv_le : Real.sqrt (incAdamErr N (polyLR a) β₂ 3 (2 * K) c₂' r) ≤
          Real.sqrt K_v * (r : ℝ) ^ (-a / 2) := (Real.sqrt_le_sqrt (hEv r hr1)).trans_eq <| by
          rw [Real.sqrt_mul hKv.le, Real.sqrt_eq_rpow ((r : ℝ) ^ (-a)),
            ← Real.rpow_mul hr_pos.le]; congr 2; ring
      exact (hbd r (le_trans (le_max_left _ _) hr)).trans ((mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
          ((div_le_div_of_nonneg_right hEm_le hcb.le).trans_eq (mul_div_right_comm _ _ _))
          ((mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hEv_le hcb.le) hCp.le).trans_eq
            (by ring : C_p * (Real.sqrt K_v * (r : ℝ) ^ (-a / 2) / c_b) =
              C_p * (Real.sqrt K_v / c_b) * (r : ℝ) ^ (-a / 2)))) zero_le_two)
          ((mul_le_mul_of_nonneg_left (hlr_rate r hr1) hCp.le).trans_eq
            (by ring : C_p * (a * (r : ℝ) ^ (-a / 2)) = C_p * a * (r : ℝ) ^ (-a / 2))))
        hN_pos.le).trans_eq (by set Rpow := (r : ℝ) ^ (-a / 2); dsimp [C]; ring))
  obtain ⟨C, hC, R, hR⟩ := hrate
  refine ⟨ε, squeeze_zero_norm' ?_ (by
    simpa [neg_div] using ((((tendsto_rpow_neg_atTop (half_pos ha0)).comp
      tendsto_natCast_atTop_atTop).const_mul C).const_mul (Real.sqrt d)) :
    Tendsto (fun r : ℕ ↦ Real.sqrt d * (C * (r : ℝ) ^ (-a / 2))) atTop (𝓝 0)),
    fun r ↦ by dsimp [ε]; rw [add_sub_cancel, smul_smul, neg_mul, mul_neg, neg_neg,
      mul_inv_cancel₀ (hη_pos _).ne', one_smul], C, hC, R, hR⟩
  filter_upwards [eventually_ge_atTop R] with r hr
  exact (norm_le_sqrt_mul_lInfNorm _).trans
    (mul_le_mul_of_nonneg_left (hR r hr) (Real.sqrt_nonneg _))
/-! ### Uniform-Averaging `AdamProxy` Approximation (`prop:approxAdamProxy`) -/
/-- Uniform error bound $N^2 (1 - \sqrt{\beta_2^{N-1}})$ between `incAdamEpochTerm` and the
rescaled `AdamProxy` update, vanishing as $\beta_2 \to 1^-$. -/
noncomputable def adamProxyApproxBound (N : ℕ) (β₂ : ℝ) : ℝ :=
  (N : ℝ) ^ 2 * (1 - Real.sqrt (β₂ ^ (N - 1)))
theorem adamProxyApproxBound_def (N : ℕ) (β₂ : ℝ) :
    adamProxyApproxBound N β₂ = (N : ℝ) ^ 2 * (1 - Real.sqrt (β₂ ^ (N - 1))) := by rfl
private theorem sum_cyclicDiff_pow {N : ℕ} [NeZero N] {β : ℝ} (hβ1 : β ≠ 1) (j : Fin N) :
    ∑ i : Fin N, β ^ cyclicDiff i j = (1 - β ^ N) / (1 - β) := by
  let e : Fin N ≃ Fin N :=
    { toFun := fun i ↦ ⟨cyclicDiff i j, cyclicDiff_lt i j⟩
      invFun := fun k ↦ Fin.ofNat N (k.val + j.val)
      left_inv := fun i ↦ by
        ext; simp only [Fin.val_ofNat, cyclicDiff_def]
        rw [Nat.mod_add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right,
          Nat.mod_eq_of_lt i.isLt]
      right_inv := fun k ↦ by
        ext; simp only [cyclicDiff_def, Fin.val_ofNat]; have hk := k.isLt; have hj := j.isLt
        by_cases h : k.val + j.val < N
        · rw [Nat.mod_eq_of_lt h, show k.val + j.val + N - j.val = k.val + N by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hk]
        · have hmod : (k.val + j.val) % N = k.val + j.val - N := calc
            (k.val + j.val) % N = ((k.val + j.val - N) + N) % N := by congr 1; omega
            _ = k.val + j.val - N := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, show k.val + j.val - N + N - j.val = k.val by omega, Nat.mod_eq_of_lt hk] }
  rw [← sum_pow_fin_eq hβ1]; exact Finset.sum_equiv e (fun _ ↦ by simp) fun _ _ ↦ rfl
/-- Approximation of `Inc-Adam` by the uniform-averaging proxy `AdamProxy` as $\beta_2 \to 1^-$
(`prop:approxAdamProxy`), repaired with the factor $N$ and `HasAsymptoticLRRatio η`. -/
theorem prop_approxAdamProxy {N d : ℕ} [NeZero N] (ℓ : SurrogateLoss)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hnz : HasNonzeroCoords x) {η : ℕ → ℝ}
    (hη : IsAdmissibleLR η) (hrat : HasAsymptoticLRRatio η) :
    ∃ epsBound : ℝ → ℝ, Tendsto epsBound (𝓝[<] 1) (𝓝 0) ∧
      ∀ (w₀ : EuclideanSpace ℝ (Fin d)) (β₁ β₂ : ℝ), 0 ≤ β₁ → β₁ ≤ β₂ → β₂ < 1 →
        ∃ ε : ℕ → EuclideanSpace ℝ (Fin d), (∀ r : ℕ,
            incAdamW ℓ x η β₁ β₂ w₀ ((r + 1) * N) - incAdamW ℓ x η β₁ β₂ w₀ (r * N) =
              -η (r * N) •
                (((N : ℝ) * Real.sqrt ((1 - β₂ ^ N) / (1 - β₂))) •
                  adamProxyUpdate ℓ x (incAdamW ℓ x η β₁ β₂ w₀ (r * N)) + ε r)) ∧
          IsBoundedUnder (· ≤ ·) atTop (fun r ↦ lInfNorm (ε r)) ∧
          Filter.limsup (fun r ↦ lInfNorm (ε r)) atTop ≤ epsBound β₂ := by
  refine ⟨adamProxyApproxBound N, ?_, fun w₀ β₁ β₂ hβ₁ h12 hβ₂1 ↦ ?_⟩
  · have hcont : Continuous (adamProxyApproxBound N) := by
      rw [show adamProxyApproxBound N = fun β₂ ↦ (N : ℝ) ^ 2 * (1 - Real.sqrt (β₂ ^ (N - 1))) from
        funext (adamProxyApproxBound_def N)]
      exact continuous_const.mul (continuous_const.sub ((continuous_pow (N - 1)).sqrt))
    exact (by simpa [adamProxyApproxBound_def] using hcont.tendsto 1 :
      Tendsto (adamProxyApproxBound N) (𝓝 1) (𝓝 0)).mono_left nhdsWithin_le_nhds
  · obtain ⟨ε₀, hε₀_lim, hε₀_eq⟩ := prop_approxAdam ℓ hnz hη hrat hβ₁ h12 hβ₂1 w₀
    set w := incAdamW ℓ x η β₁ β₂ w₀; set C_prx := (N : ℝ) * Real.sqrt ((1 - β₂ ^ N) / (1 - β₂))
    set ε : ℕ → EuclideanSpace ℝ (Fin d) := fun r ↦
      (incAdamEpochTerm ℓ x β₁ β₂ (w (r * N)) - C_prx • adamProxyUpdate ℓ x (w (r * N))) + ε₀ r
    have hdiff_le : ∀ u : EuclideanSpace ℝ (Fin d),
        lInfNorm (incAdamEpochTerm ℓ x β₁ β₂ u - C_prx • adamProxyUpdate ℓ x u) ≤
          adamProxyApproxBound N β₂ := fun u ↦ by
      have hβ₂0 : 0 ≤ β₂ := hβ₁.trans h12; have hβ₁1 : β₁ < 1 := lt_of_le_of_lt h12 hβ₂1
      have h1β₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
      have h1β₁N : 0 < 1 - β₁ ^ N := sub_pos.mpr (pow_lt_one₀ hβ₁ hβ₁1 (NeZero.ne N))
      rw [lInfNorm_le_iff (by
        rw [adamProxyApproxBound_def]; exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (pow_le_one₀ hβ₂0 hβ₂1.le))))]
      intro k; set B₀ := Real.sqrt (∑ j : Fin N, (sampleGrad ℓ x j u k) ^ 2)
      let i₀ : Fin N := ⟨0, NeZero.pos N⟩
      have hB₀_pos : 0 < B₀ := Real.sqrt_pos.mpr (lt_of_lt_of_le
        (sq_pos_of_ne_zero (sampleGrad_ne_zero ℓ hnz i₀ u k))
        (Finset.single_le_sum (f := fun j : Fin N ↦ (sampleGrad ℓ x j u k) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)))
      have hprx_eq : C_prx * adamProxyUpdate ℓ x u k = incAdamConst N β₁ β₂ *
          ∑ i : Fin N, (∑ j : Fin N, β₁ ^ cyclicDiff i j * sampleGrad ℓ x j u k) / B₀ := by
        rw [← Finset.sum_div, Finset.sum_comm]
        have hswap : ∑ j : Fin N, ∑ i : Fin N, β₁ ^ cyclicDiff i j * sampleGrad ℓ x j u k =
            ((1 - β₁ ^ N) / (1 - β₁)) * ((N : ℝ) * empGrad ℓ x u k) := by
          simp_rw [← Finset.sum_mul, sum_cyclicDiff_pow hβ₁1.ne, ← Finset.mul_sum]
          congr 1; rw [empGrad_def, PiLp.smul_apply, smul_eq_mul, euclid_sum_apply,
            ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)), one_mul]
        rw [hswap, incAdamConst_def, adamProxyUpdate_apply]; dsimp [C_prx, B₀]
        field_simp [h1β₁.ne', h1β₁N.ne']
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hprx_eq, incAdamEpochTerm_apply,
        ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
        abs_of_pos (incAdamConst_bounds hβ₁ h12 hβ₂1).1]
      have hterm : ∀ i : Fin N,
          |(∑ j : Fin N, β₁ ^ cyclicDiff i j * sampleGrad ℓ x j u k) /
              Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff i j * (sampleGrad ℓ x j u k) ^ 2) -
            (∑ j : Fin N, β₁ ^ cyclicDiff i j * sampleGrad ℓ x j u k) / B₀| ≤
          Real.sqrt N * (1 - Real.sqrt (β₂ ^ (N - 1))) := fun i ↦ by
        set A := ∑ j : Fin N, β₁ ^ cyclicDiff i j * sampleGrad ℓ x j u k
        set B := Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff i j * (sampleGrad ℓ x j u k) ^ 2)
        have hB_pos : 0 < B := Real.sqrt_pos.mpr (sum_cyclic_sq_pos ℓ hnz hβ₂0 i u k)
        have hB_le : B ≤ B₀ := Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦
          (mul_le_mul_of_nonneg_right (pow_le_one₀ hβ₂0 hβ₂1.le)
            (sq_nonneg _)).trans_eq (one_mul _))
        have hB_ge : Real.sqrt (β₂ ^ (N - 1)) * B₀ ≤ B := by
          rw [← Real.sqrt_mul (pow_nonneg hβ₂0 _), Finset.mul_sum]
          exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one hβ₂0 hβ₂1.le (Nat.le_sub_one_of_lt (cyclicDiff_lt i j)))
            (sq_nonneg _))
        rw [show A / B - A / B₀ = (A / B) * (1 - B / B₀) by field_simp [hB_pos.ne', hB₀_pos.ne'],
          abs_mul, abs_of_nonneg (sub_nonneg.mpr ((div_le_one hB₀_pos).mpr hB_le))]
        exact mul_le_mul (by rw [abs_div, abs_of_pos hB_pos, div_le_iff₀ hB_pos]; exact
          cyclic_ratio_abs_le_sqrt hβ₁ h12 hβ₂1 i _)
          (by linarith [(le_div_iff₀ hB₀_pos).mpr hB_ge])
          (sub_nonneg.mpr ((div_le_one hB₀_pos).mpr hB_le)) (Real.sqrt_nonneg _)
      have hsum : |∑ i : Fin N, ((∑ j : Fin N, β₁ ^ cyclicDiff i j * sampleGrad ℓ x j u k) /
                Real.sqrt (∑ j : Fin N, β₂ ^ cyclicDiff i j * (sampleGrad ℓ x j u k) ^ 2) -
              (∑ j : Fin N, β₁ ^ cyclicDiff i j * sampleGrad ℓ x j u k) / B₀)| ≤
          (N : ℝ) * (Real.sqrt N * (1 - Real.sqrt (β₂ ^ (N - 1)))) :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
      refine (mul_le_mul (incAdamConst_bounds hβ₁ h12 hβ₂1).2 hsum (abs_nonneg _)
        (Real.sqrt_nonneg _)).trans_eq ?_
      rw [adamProxyApproxBound_def, show Real.sqrt N * ((N : ℝ) *
          (Real.sqrt N * (1 - Real.sqrt (β₂ ^ (N - 1))))) =
        (Real.sqrt N * Real.sqrt N) * (N : ℝ) * (1 - Real.sqrt (β₂ ^ (N - 1))) by ring,
        Real.mul_self_sqrt (Nat.cast_nonneg N), sq]
    have hle : ∀ r : ℕ, lInfNorm (ε r) ≤ adamProxyApproxBound N β₂ + lInfNorm (ε₀ r) := fun r ↦
      (lInfNorm_add_le _ _).trans (add_le_add (hdiff_le (w (r * N))) le_rfl)
    have hg_lim : Tendsto (fun r ↦ adamProxyApproxBound N β₂ + lInfNorm (ε₀ r)) atTop
        (𝓝 (adamProxyApproxBound N β₂)) := by
      simpa using tendsto_const_nhds.add (squeeze_zero (fun r ↦ lInfNorm_nonneg _)
        (fun r ↦ lInfNorm_le_norm _) (by simpa using hε₀_lim.norm))
    refine ⟨ε, fun r ↦ by rw [hε₀_eq r]; congr 1; dsimp [ε, C_prx, w]; abel, ?_, ?_⟩
    · obtain ⟨M, hM⟩ := hg_lim.isBoundedUnder_le
      exact ⟨M, Filter.eventually_map.mpr ((Filter.eventually_map.mp hM).mono fun r hr ↦
        (hle r).trans hr)⟩
    · exact (Filter.limsup_le_limsup (Eventually.of_forall hle)
        (isCoboundedUnder_le_of_le atTop fun r ↦ lInfNorm_nonneg (ε r))
        hg_lim.isBoundedUnder_le).trans_eq hg_lim.limsup_eq
end Papers.arxiv_2510_26303
