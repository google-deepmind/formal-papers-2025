module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqian Qin, Aviv Gibali, Cuijie Zhang,
   Yuchao Tang, "Nonlinear three-operator splitting algorithms with momentum for monotone
   inclusions", arXiv:2511.14050, https://arxiv.org/abs/2511.14050. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14050.ORFBS

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Weak and Linear Convergence of Nonlinear ORFBS with Momentum

Remaining results of Section 3.3 of *Nonlinear three-operator splitting algorithms with momentum
for monotone inclusions* (`arXiv:2511.14050v1`):

1. **Coercivity of the Lyapunov function (`orfbsS_lower_bound`)**: uniform positive-definite
   quadratic lower bound
   $c_1 \|x_k - x^*\|_S^2 + c_2 \|x_k - x_{k-1}\|_S^2 \le S_k(x^*)$ for all $k \ge 1$.
2. **Weak convergence (Theorem 3.5, repaired)**: `orfbs_tendsto_toWeakSpace`
   under $1 - (1 + \varepsilon_6)\gamma^2\mu^2 > 0$ and $\nu_k \ge \varepsilon > 0$, proved via
   Minty's trick on $B$ and weighted Opial uniqueness on $a_k = x_k + \gamma S^{-1} B x_{k-1}$.
3. **Specializations (Remark 3.3, Eq. (57))**: classical ORFBS
   (`orfbs_classical_step_eq_resolvent`, `orfbs_classical_tendsto_toWeakSpace`) and the
   four-operator splitting scheme (`fourOpORFBS_iff_isORFBSSeq`,
   `fourOpORFBS_tendsto_toWeakSpace`).
4. **Linear convergence (Theorem 3.6, repaired)**:
   `orfbs_rlinear_of_stronglyMonotone_A` under strong monotonicity of $A$.

## Source correspondence

- `momentum.tex:1059-1148` (Theorem 3.5): `orfbsS_lower_bound`,
  `orfbs_tendsto_toWeakSpace`.
- `momentum.tex:1150-1180` (Remark 3.3):
  `orfbs_classical_step_eq_resolvent`, `orfbs_classical_tendsto_toWeakSpace`,
  `fourOpORFBS_iff_isORFBSSeq`, `fourOpORFBS_tendsto_toWeakSpace`.
- `momentum.tex:1186-1293` (Theorem 3.6):
  `orfbs_rlinear_of_stronglyMonotone_A`.

## Formalization Notes

- Theorem 3.5: original conditions (i)–(iii) are mutually inconsistent when
  $\mu > 0$ and $1 - (1 + \varepsilon_6)\gamma^2\mu^2 > 0$, and fail at the equality boundary.
  Replaced with $1 - (1 + \varepsilon_6)\gamma^2\mu^2 > 0$ and $\nu_k \ge \varepsilon > 0$; the
  weak-limit identification step uses Minty's trick on $B$.
- Theorem 3.6: original lower bound on $\alpha$ and $\varepsilon_8$ contradict
  Theorem 3.5(i) and omit $L_k = 0$ guards in $\nu / (2 L_k)$; repaired with consistent bounds
  and a $k$-independent rate $r \in (0, 1)$. See `Errata.lean` and `README.md#formalization-notes`.
-/

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2511_14050

open MonotoneOperator

public section

section LyapunovCoercivityAndWeakConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma metricNorm_uk_le' {S : H →L[ℝ] H} {lMin lMax : ℝ}
    {hS : IsMetricOperator S lMin lMax} {A : H → Set H} {B C : H → H}
    {M : ℕ → H → H} {L : ℕ → ℝ} {γ : ℝ}
    (hM : MomentumKernelAssumption hS M (fun _ ↦ γ) L γ)
    {xPrev₀ : H} {x y u : ℕ → H} (hseq : IsORFBSSeq hS A B C M γ xPrev₀ x y u)
    {k : ℕ} (hk : 1 ≤ k) :
    metricNorm (metricInv hS) (u k) ≤ L (k - 1) * metricNorm S (y (k - 1) - x (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel, (hseq m).2.2]
  exact hM.lipschitz_kernel m (y m) (x m)

private lemma two_mul_inner_ge_neg {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) {c : ℝ} (hc : 0 ≤ c) (a b : H)
    (ha : metricNorm (metricInv hS) a ≤ c * metricNorm S b) (z : H) :
    -(c * metricNorm S b ^ 2 + c * metricNorm S z ^ 2) ≤ 2 * ⟪a, z⟫_ℝ := by
  have hcs := (neg_le_abs ⟪a, z⟫_ℝ).trans (abs_inner_le_metricNormInv hS a z)
  have h1 : metricNorm (metricInv hS) a * metricNorm S z ≤
      (c * metricNorm S b) * metricNorm S z :=
    mul_le_mul_of_nonneg_right ha (metricNorm_nonneg S z)
  have hsq : 0 ≤ c * (metricNorm S b - metricNorm S z) ^ 2 :=
    mul_nonneg hc (sq_nonneg _)
  linarith [show c * (metricNorm S b - metricNorm S z) ^ 2 =
    c * metricNorm S b ^ 2 + c * metricNorm S z ^ 2 -
      2 * ((c * metricNorm S b) * metricNorm S z) by ring]

omit [CompleteSpace H] in
private lemma metricNorm_add_sq_le_two {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) (u v : H) :
    metricNorm S (u + v) ^ 2 ≤ 2 * metricNorm S u ^ 2 + 2 * metricNorm S v ^ 2 := by
  rw [metricNorm_add_sq hS]
  have hcs := (le_abs_self ⟪u, S v⟫_ℝ).trans (abs_inner_metric_le hS u v)
  have hsq : 0 ≤ (metricNorm S u - metricNorm S v) ^ 2 := sq_nonneg _
  linarith [show (metricNorm S u - metricNorm S v) ^ 2 =
    metricNorm S u ^ 2 + metricNorm S v ^ 2 - 2 * (metricNorm S u * metricNorm S v) by ring]

omit [CompleteSpace H] in
private lemma quad_lower_bound_of_monotone_lipschitz {S : H →L[ℝ] H} {lMin lMax : ℝ}
    (hS : IsMetricOperator S lMin lMax) {ε m A' : ℝ}
    (hε : 0 < ε) (hm0 : 0 ≤ m) (hA' : 0 < A') (hm_lt : m * (1 + A') < A') :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ {δ : ℝ}, A' + ε ≤ δ → ∀ w d v : H,
      0 ≤ ⟪S (w - d), v⟫_ℝ →
      metricNorm S v ≤ m * metricNorm S (w - d) →
      c₁ * metricNorm S w ^ 2 + c₂ * metricNorm S d ^ 2 ≤
        metricNorm S (w + v) ^ 2 - (1 - δ) * metricNorm S w ^ 2 + A' * metricNorm S d ^ 2 := by
  have hm_lt_A' : m < A' := by nlinarith
  have hm_lt1 : m < 1 := by nlinarith
  by_cases hA1 : 1 ≤ A'
  · set θ : ℝ := min (ε / 4) (1 / 2)
    have hθ_pos : 0 < θ := lt_min (by linarith) (by norm_num)
    have hθ_le_half : θ ≤ 1 / 2 := min_le_right _ _
    have hθ_le_eps : θ ≤ ε / 4 := min_le_left _ _
    refine ⟨ε / 2, by linarith, 4 * θ / 3, by positivity, fun {δ} hδ w d v hmono _ ↦ ?_⟩
    set W := metricNorm S w
    set D := metricNorm S d
    set V := metricNorm S v
    have hW : 0 ≤ W := metricNorm_nonneg S w
    have hD : 0 ≤ D := metricNorm_nonneg S d
    have hBoundA : (W - V) ^ 2 ≤ metricNorm S (w + v) ^ 2 := by
      rw [metricNorm_add_sq hS]
      have hcs := (neg_le_abs ⟪w, S v⟫_ℝ).trans (abs_inner_metric_le hS w v)
      linarith [show (W - V) ^ 2 = W ^ 2 - 2 * (W * V) + V ^ 2 by ring]
    have hBoundB : W ^ 2 + (V - D) ^ 2 - D ^ 2 ≤ metricNorm S (w + v) ^ 2 := by
      rw [metricNorm_add_sq hS]
      have hsp : ⟪w, S v⟫_ℝ = ⟪S (w - d), v⟫_ℝ + ⟪d, S v⟫_ℝ := by
        rw [map_sub, inner_sub_left, hS.inner_symm w v, hS.inner_symm d v]; ring
      have hcs := (neg_le_abs ⟪d, S v⟫_ℝ).trans (abs_inner_metric_le hS d v)
      linarith [show (V - D) ^ 2 = V ^ 2 - 2 * (D * V) + D ^ 2 by ring]
    have htri : D ≤ |V - D| + |W - V| + W := by
      have h1 : D - V ≤ |V - D| := by rw [abs_sub_comm]; exact le_abs_self _
      have h2 : V - W ≤ |W - V| := by rw [abs_sub_comm]; exact le_abs_self _
      linarith
    have hD_sq : D ^ 2 ≤ 3 * ((V - D) ^ 2 + (W - V) ^ 2 + W ^ 2) := by
      have h1 := pow_le_pow_left₀ hD htri 2
      have h2 : 0 ≤ (|V - D| - |W - V|) ^ 2 + (|V - D| - W) ^ 2 + (|W - V| - W) ^ 2 := by
        positivity
      linarith [show (|V - D| + |W - V| + W) ^ 2 +
        ((|V - D| - |W - V|) ^ 2 + (|V - D| - W) ^ 2 + (|W - V| - W) ^ 2) =
        3 * (|V - D| ^ 2 + |W - V| ^ 2 + W ^ 2) by ring, sq_abs (V - D), sq_abs (W - V)]
    have hmix : metricNorm S (w + v) ^ 2 =
        (1 - θ) * metricNorm S (w + v) ^ 2 + θ * metricNorm S (w + v) ^ 2 := by ring
    have h1 : (1 - θ) * (W ^ 2 + (V - D) ^ 2 - D ^ 2) ≤ (1 - θ) * metricNorm S (w + v) ^ 2 :=
      mul_le_mul_of_nonneg_left hBoundB (by linarith)
    have h2 : θ * (W - V) ^ 2 ≤ θ * metricNorm S (w + v) ^ 2 :=
      mul_le_mul_of_nonneg_left hBoundA hθ_pos.le
    have h3 : θ * ((V - D) ^ 2 + (W - V) ^ 2) ≤
        (1 - θ) * (V - D) ^ 2 + θ * (W - V) ^ 2 := by
      have : θ * (V - D) ^ 2 ≤ (1 - θ) * (V - D) ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    have h4 : (1 / 3) * D ^ 2 - W ^ 2 ≤ (V - D) ^ 2 + (W - V) ^ 2 := by linarith
    have h5 : θ * ((1 / 3) * D ^ 2 - W ^ 2) ≤ θ * ((V - D) ^ 2 + (W - V) ^ 2) :=
      mul_le_mul_of_nonneg_left h4 hθ_pos.le
    have h6 : 1 * D ^ 2 ≤ A' * D ^ 2 := mul_le_mul_of_nonneg_right hA1 (sq_nonneg D)
    have h7 : (A' + ε) * W ^ 2 ≤ δ * W ^ 2 := mul_le_mul_of_nonneg_right hδ (sq_nonneg W)
    have hAW : 0 ≤ A' * W ^ 2 := by positivity
    have hθW : 2 * θ * W ^ 2 ≤ (ε / 2) * W ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg W)
    linarith [show (1 - θ) * (W ^ 2 + (V - D) ^ 2 - D ^ 2) + θ * (W - V) ^ 2 +
      (θ * ((V - D) ^ 2 + (W - V) ^ 2) - ((1 - θ) * (V - D) ^ 2 + θ * (W - V) ^ 2)) +
      (θ * (1 / 3 * D ^ 2 - W ^ 2) - θ * ((V - D) ^ 2 + (W - V) ^ 2)) -
      (1 - (A' + ε)) * W ^ 2 + A' * D ^ 2 =
      A' * W ^ 2 + (ε - 2 * θ) * W ^ 2 + (A' - 1) * D ^ 2 + 4 * θ / 3 * D ^ 2 by ring]
  · push Not at hA1
    set k₁ : ℝ := min ε (A' - m)
    set k₂ : ℝ := min (A' - m) (min (A' - m ^ 2) (A' - m ^ 2 / A'))
    have hk₁_pos : 0 < k₁ := lt_min hε (sub_pos.mpr hm_lt_A')
    have hk₂_pos : 0 < k₂ := by
      refine lt_min (sub_pos.mpr hm_lt_A') (lt_min ?_ ?_)
      · nlinarith
      · rw [sub_pos, div_lt_iff₀ hA']
        nlinarith
    refine ⟨k₁, hk₁_pos, k₂, hk₂_pos, fun {δ} hδ w d v hmono hlip ↦ ?_⟩
    set W := metricNorm S w
    set D := metricNorm S d
    set V := metricNorm S v
    set Z := metricNorm S (w - d)
    have hW : 0 ≤ W := metricNorm_nonneg S w
    have hD : 0 ≤ D := metricNorm_nonneg S d
    have hV : 0 ≤ V := metricNorm_nonneg S v
    have hZ : 0 ≤ Z := metricNorm_nonneg S (w - d)
    have hVZ : V ≤ m * Z := hlip
    have hδW : (A' + ε) * W ^ 2 ≤ δ * W ^ 2 := mul_le_mul_of_nonneg_right hδ (sq_nonneg W)
    have hBoundA : (W - V) ^ 2 ≤ metricNorm S (w + v) ^ 2 := by
      rw [metricNorm_add_sq hS]
      have hcs := (neg_le_abs ⟪w, S v⟫_ℝ).trans (abs_inner_metric_le hS w v)
      linarith [show (W - V) ^ 2 = W ^ 2 - 2 * (W * V) + V ^ 2 by ring]
    by_cases hZ0 : Z = 0
    · have hV0 : V = 0 := le_antisymm (by rw [hZ0, mul_zero] at hVZ; exact hVZ) hV
      have hWv : W ^ 2 ≤ metricNorm S (w + v) ^ 2 := by
        have h1 := hBoundA; rw [hV0, sub_zero] at h1; exact h1
      have hk1 : k₁ * W ^ 2 ≤ (A' + ε) * W ^ 2 :=
        mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by linarith)) (sq_nonneg W)
      have hk2 : k₂ * D ^ 2 ≤ A' * D ^ 2 :=
        mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by linarith)) (sq_nonneg D)
      linarith [show W ^ 2 - (1 - δ) * W ^ 2 = δ * W ^ 2 by ring]
    · have hZ_pos : 0 < Z := lt_of_le_of_ne hZ (Ne.symm hZ0)
      set z : H := w - d
      set t : ℝ := -⟪S z, d⟫_ℝ / Z ^ 2
      set d' : H := d + t • z
      have hd'_orth : ⟪S z, d'⟫_ℝ = 0 := by
        dsimp only [d', t]
        rw [inner_add_right, inner_smul_right, hS.inner_symm z z, ← metricNorm_sq hS]
        field_simp [hZ_pos.ne']
        ring
      have hD_orth : D ^ 2 = metricNorm S d' ^ 2 + t ^ 2 * Z ^ 2 := by
        have heq : d = d' + (-t) • z := by dsimp only [d']; module
        calc D ^ 2 = metricNorm S (d' + (-t) • z) ^ 2 := by rw [← heq]
          _ = metricNorm S d' ^ 2 + 2 * ⟪d', S ((-t) • z)⟫_ℝ +
                metricNorm S ((-t) • z) ^ 2 := metricNorm_add_sq hS _ _
          _ = metricNorm S d' ^ 2 + t ^ 2 * Z ^ 2 := by
              rw [map_smul, inner_smul_right, real_inner_comm, hd'_orth,
                metricNorm_smul, mul_pow, sq_abs]
              ring
      have hW_orth : W ^ 2 = metricNorm S d' ^ 2 + (1 - t) ^ 2 * Z ^ 2 := by
        have heq : w = d' + (1 - t) • z := by dsimp only [d', z]; module
        calc W ^ 2 = metricNorm S (d' + (1 - t) • z) ^ 2 := by rw [← heq]
          _ = metricNorm S d' ^ 2 + 2 * ⟪d', S ((1 - t) • z)⟫_ℝ +
                metricNorm S ((1 - t) • z) ^ 2 := metricNorm_add_sq hS _ _
          _ = metricNorm S d' ^ 2 + (1 - t) ^ 2 * Z ^ 2 := by
              rw [map_smul, inner_smul_right, real_inner_comm, hd'_orth,
                metricNorm_smul, mul_pow, sq_abs]
              ring
      by_cases ht_le1 : t ≤ 1
      · set P := metricNorm S d'
        have hP : 0 ≤ P := metricNorm_nonneg S d'
        have h2PZ : 2 * P * Z ≤ W ^ 2 + D ^ 2 := by
          have h1 : 0 ≤ (1 / 2) * (2 * P - Z) ^ 2 + 2 * (t - 1 / 2) ^ 2 * Z ^ 2 := by
            positivity
          linarith [show W ^ 2 + D ^ 2 - 2 * P * Z =
            (1 / 2) * (2 * P - Z) ^ 2 + 2 * (t - 1 / 2) ^ 2 * Z ^ 2 +
              (W ^ 2 - (P ^ 2 + (1 - t) ^ 2 * Z ^ 2)) + (D ^ 2 - (P ^ 2 + t ^ 2 * Z ^ 2)) by ring]
        have h2PV : 2 * P * V ≤ m * (W ^ 2 + D ^ 2) := by
          have h1 : 2 * P * V ≤ m * (2 * P * Z) := by
            have := mul_le_mul_of_nonneg_left hVZ (by positivity : 0 ≤ 2 * P)
            linarith
          exact h1.trans (mul_le_mul_of_nonneg_left h2PZ hm0)
        have hwv_sq : W ^ 2 - 2 * P * V + V ^ 2 ≤ metricNorm S (w + v) ^ 2 := by
          rw [metricNorm_add_sq hS]
          have hw_split : ⟪w, S v⟫_ℝ = ⟪d', S v⟫_ℝ + (1 - t) * ⟪S z, v⟫_ℝ := by
            have heq : w = d' + (1 - t) • z := by dsimp only [d', z]; module
            rw [heq, inner_add_left, real_inner_smul_left, hS.inner_symm z v]
          have h1t_nn : 0 ≤ (1 - t) * ⟪S z, v⟫_ℝ := mul_nonneg (by linarith) hmono
          have hcs := (neg_le_abs ⟪d', S v⟫_ℝ).trans (abs_inner_metric_le hS d' v)
          linarith
        have hV2 : 0 ≤ V ^ 2 := sq_nonneg V
        have hk1 : k₁ * W ^ 2 ≤ (A' - m + ε) * W ^ 2 :=
          mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (by linarith)) (sq_nonneg W)
        have hk2 : k₂ * D ^ 2 ≤ (A' - m) * D ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg D)
        linarith
      · push Not at ht_le1
        have hZ2_le : Z ^ 2 ≤ D ^ 2 - W ^ 2 := by
          have hdiff : D ^ 2 - W ^ 2 = (2 * t - 1) * Z ^ 2 := by linarith
          have h2t : 1 * Z ^ 2 ≤ (2 * t - 1) * Z ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg Z)
          linarith
        have hV2_le : V ^ 2 ≤ m ^ 2 * (D ^ 2 - W ^ 2) := by
          have h1 : V ^ 2 ≤ (m * Z) ^ 2 := pow_le_pow_left₀ hV hVZ 2
          rw [mul_pow] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hZ2_le (sq_nonneg m))
        by_cases hW_le_mD : W ≤ m * D
        · have hW2_mD : W ^ 2 ≤ m ^ 2 * D ^ 2 := by
            have h1 := pow_le_pow_left₀ hW hW_le_mD 2
            rwa [mul_pow] at h1
          have h1mA : ε * W ^ 2 - m ^ 2 * D ^ 2 ≤ (A' + ε - 1) * W ^ 2 := by
            nlinarith [sq_nonneg W, sq_nonneg D]
          have hnn : 0 ≤ metricNorm S (w + v) ^ 2 := sq_nonneg _
          have hk1 : k₁ * W ^ 2 ≤ ε * W ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg W)
          have hk2 : k₂ * D ^ 2 ≤ (A' - m ^ 2) * D ^ 2 :=
            mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) (sq_nonneg D)
          linarith
        · push Not at hW_le_mD
          have hV_lt_W : V < W := by
            have hZ_lt_D : Z < D := by nlinarith [sq_pos_of_pos hZ_pos, sq_nonneg W]
            nlinarith
          have hAMGM : 2 * W * V ≤ A' * W ^ 2 + (m ^ 2 / A') * Z ^ 2 := by
            have hsq : 0 ≤ (A' * W - m * Z) ^ 2 := sq_nonneg _
            have h1 : 2 * A' * (m * W * Z) ≤ A' * (A' * W ^ 2 + (m ^ 2 / A') * Z ^ 2) := by
              have hmul : A' * ((m ^ 2 / A') * Z ^ 2) = m ^ 2 * Z ^ 2 := by
                field_simp [hA'.ne']
              linarith [show (A' * W - m * Z) ^ 2 =
                A' * (A' * W ^ 2) + m ^ 2 * Z ^ 2 - 2 * A' * (m * W * Z) by ring]
            have h2 : m * W * Z ≤ (1 / 2) * (A' * W ^ 2 + (m ^ 2 / A') * Z ^ 2) :=
              le_of_mul_le_mul_left (by linarith) hA'
            have h3 : W * V ≤ m * W * Z := by
              have := mul_le_mul_of_nonneg_left hVZ hW
              linarith
            linarith
          have hZ2_D2 : (m ^ 2 / A') * Z ^ 2 ≤ (m ^ 2 / A') * D ^ 2 :=
            mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg W]) (by positivity)
          have hk1 : k₁ * W ^ 2 ≤ ε * W ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg W)
          have hk2 : k₂ * D ^ 2 ≤ (A' - m ^ 2 / A') * D ^ 2 :=
            mul_le_mul_of_nonneg_right
              ((min_le_right _ _).trans (min_le_right _ _)) (sq_nonneg D)
          linarith [show (W - V) ^ 2 = W ^ 2 - 2 * W * V + V ^ 2 by ring, sq_nonneg V]

/-- **Coercivity of the ORFBS Lyapunov function (`orfbsS`)**: under `ThreeOperatorAssumption`,
`MomentumKernelAssumption` with $\gamma_k \equiv \gamma$,
$0 < 1 - (1 + \varepsilon_6)\gamma^2\mu^2$, and $\nu_k \ge \varepsilon > 0$ for all $k \ge 1$,
there exist constants $c_1 > 0$ and $c_2 > 0$ (independent of $k$ and $x^*$) such that for all
$x^* \in \mathcal{H}$ and all $k \ge 1$,
$c_1 \|x_k - x^*\|_S^2 + c_2 \|x_k - x_{k-1}\|_S^2 \le S_k(x^*)$. -/
theorem orfbsS_lower_bound {S : H →L[ℝ] H} {lMin lMax : ℝ}
    {hS : IsMetricOperator S lMin lMax} {A : H → Set H} {B C : H → H} {μ β : ℝ}
    (hThree : ThreeOperatorAssumption hS A B C μ β)
    {M : ℕ → H → H} {L : ℕ → ℝ} {γ : ℝ}
    (hM : MomentumKernelAssumption hS M (fun _ ↦ γ) L γ)
    {ε₅ ε₆ α ε : ℝ} (hε₅ : 0 < ε₅) (hε₆ : 0 < ε₆) (hα : 0 < α)
    (hdenom : 0 < 1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) (hε : 0 < ε)
    (hnu : ∀ k ≥ 1, orfbsNu μ β γ ε₅ ε₆ α L k ≥ ε)
    {xPrev₀ : H} {x y u : ℕ → H} (hseq : IsORFBSSeq hS A B C M γ xPrev₀ x y u) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ (xStar : H) {k : ℕ}, 1 ≤ k →
      c₁ * metricNorm S (x k - xStar) ^ 2 + c₂ * metricNorm S (x k - x (k - 1)) ^ 2 ≤
        orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u k xStar := by
  have hγ : 0 < γ := hM.gamma_pos
  have hμ : 0 ≤ μ := hThree.mu_nonneg
  have hβ : 0 < β := hThree.beta_pos
  set m : ℝ := γ * μ
  have hm0 : 0 ≤ m := mul_nonneg hγ.le hμ
  set A' : ℝ := (α + γ * μ * (ε₅ * μ + 1)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2)
  have hA'_pos : 0 < A' := by
    dsimp only [A']; exact div_pos (by positivity) hdenom
  have hA'_lt_nu : ∀ k ≥ 1, A' + ε ≤ 1 - L (k - 1) := by
    intro k hk
    have h1 := hnu k hk
    rw [orfbsNu_apply] at h1
    have hLk_nn : 0 ≤ L k := hM.L_nonneg k
    have hLk2_nn : 0 ≤ γ * L k ^ 2 * μ := by positivity
    have hgb_nn : 0 ≤ γ * β / 2 := by positivity
    have hge5_nn : 0 ≤ γ / ε₅ := by positivity
    have hA'e6 : A' * (1 + ε₆⁻¹) =
        ((α + γ * μ * (ε₅ * μ + 1)) * (1 + ε₆⁻¹)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) := by
      dsimp only [A']; ring
    have hA'_le : A' ≤ A' * (1 + ε₆⁻¹) := by
      have : 0 < ε₆⁻¹ := inv_pos.mpr hε₆
      nlinarith
    linarith
  have hγ_lt_ε₅ : γ < ε₅ := by
    have h1 := hnu 1 le_rfl
    rw [orfbsNu_apply] at h1
    have hL0 : 0 ≤ L 0 := hM.L_nonneg 0
    have hL1 : 0 ≤ L 1 := hM.L_nonneg 1
    have hLk2 : 0 ≤ γ * L 1 ^ 2 * μ := by positivity
    have hgb : 0 ≤ γ * β / 2 := by positivity
    have hA'e6_nn : 0 ≤ ((α + γ * μ * (ε₅ * μ + 1)) * (1 + ε₆⁻¹)) /
        (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) := by
      have : 0 < 1 + ε₆⁻¹ := by positivity
      exact div_nonneg (by positivity) hdenom.le
    have hdiv_lt : γ / ε₅ < 1 := by linarith
    exact (div_lt_one hε₅).mp hdiv_lt
  have hm_lt1 : m < 1 := by
    have hm2 : m ^ 2 < 1 := by
      have : 0 ≤ ε₆ * γ ^ 2 * μ ^ 2 := by positivity
      nlinarith [show m ^ 2 = γ ^ 2 * μ ^ 2 by dsimp only [m]; ring]
    nlinarith
  have hm_lt : m * (1 + A') < A' := by
    have hnum : m * (1 + m) < α + γ * μ * (ε₅ * μ + 1) := by
      have h1 : γ ^ 2 * μ ^ 2 ≤ ε₅ * γ * μ ^ 2 := by
        have : 0 ≤ (ε₅ - γ) * γ * μ ^ 2 := by
          have : 0 ≤ ε₅ - γ := sub_nonneg.mpr hγ_lt_ε₅.le
          positivity
        linarith
      dsimp only [m]
      linarith [show (γ * μ) * (1 + γ * μ) = γ * μ + γ ^ 2 * μ ^ 2 by ring,
        show α + γ * μ * (ε₅ * μ + 1) = α + γ * μ + ε₅ * γ * μ ^ 2 by ring]
    have hden_le : 1 - (1 + ε₆) * γ ^ 2 * μ ^ 2 ≤ (1 - m) * (1 + m) := by
      have : 0 ≤ ε₆ * γ ^ 2 * μ ^ 2 := by positivity
      nlinarith [show m ^ 2 = γ ^ 2 * μ ^ 2 by dsimp only [m]; ring]
    have hA'_gt : m / (1 - m) < A' := by
      dsimp only [A']
      rw [div_lt_iff₀ (sub_pos.mpr hm_lt1), div_mul_eq_mul_div, lt_div_iff₀ hdenom]
      have h1 : m * (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) ≤ m * ((1 - m) * (1 + m)) :=
        mul_le_mul_of_nonneg_left hden_le hm0
      have h2 : (m * (1 + m)) * (1 - m) < (α + γ * μ * (ε₅ * μ + 1)) * (1 - m) :=
        mul_lt_mul_of_pos_right hnum (sub_pos.mpr hm_lt1)
      linarith [show m * ((1 - m) * (1 + m)) = (m * (1 + m)) * (1 - m) by ring]
    rw [div_lt_iff₀ (sub_pos.mpr hm_lt1)] at hA'_gt
    nlinarith
  obtain ⟨c₁, hc₁, c₂, hc₂, hquad⟩ :=
    quad_lower_bound_of_monotone_lipschitz hS hε hm0 hA'_pos hm_lt
  refine ⟨c₁, hc₁, c₂, hc₂, fun xStar {k} hk ↦ ?_⟩
  have hprev_k : seqPrev xPrev₀ x k = x (k - 1) := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl
  rw [orfbsS_apply, hprev_k]
  have hu_bd := two_mul_inner_ge_neg hS (hM.L_nonneg (k - 1)) (u k)
    (y (k - 1) - x (k - 1)) (metricNorm_uk_le' hM hseq hk) (x k - xStar)
  have hshift : (x k + γ • metricInv hS (B (x (k - 1)))) -
      (γ • metricInv hS (B xStar) + xStar) =
      (x k - xStar) + γ • metricInv hS (B (x (k - 1)) - B xStar) := by
    rw [map_sub, smul_sub]; abel
  have hmono : 0 ≤ ⟪S ((x k - xStar) - (x k - x (k - 1))),
      γ • metricInv hS (B (x (k - 1)) - B xStar)⟫_ℝ := by
    have hdiff : (x k - xStar) - (x k - x (k - 1)) = x (k - 1) - xStar := by abel
    rw [hdiff, inner_smul_right, hS.inner_symm, apply_metricInv, real_inner_comm]
    exact mul_nonneg hγ.le (hThree.monotone_B (x (k - 1)) xStar)
  have hlip : metricNorm S (γ • metricInv hS (B (x (k - 1)) - B xStar)) ≤
      m * metricNorm S ((x k - xStar) - (x k - x (k - 1))) := by
    have hdiff : (x k - xStar) - (x k - x (k - 1)) = x (k - 1) - xStar := by abel
    rw [hdiff, metricNorm_smul, abs_of_pos hγ, metricNorm_apply_metricInv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hThree.lipschitz_B (x (k - 1)) xStar) hγ.le
  have hq := hquad (hA'_lt_nu k hk) (x k - xStar) (x k - x (k - 1))
    (γ • metricInv hS (B (x (k - 1)) - B xStar)) hmono hlip
  rw [hshift]
  dsimp only [A'] at hq
  linarith

/-- **Theorem 3.5 (`momentum.tex:1059-1148`, weak convergence of Algorithm 3.3, repaired)**:
under `ThreeOperatorAssumption`, `MomentumKernelAssumption` with constant step size
$\gamma_k \equiv \gamma > 0$, $0 < 1 - (1 + \varepsilon_6)\gamma^2\mu^2$, and
$\nu_k \ge \varepsilon > 0$ for all $k \ge 1$, the sequence $\{x_k\}$ generated by
Algorithm 3.3 converges weakly to the unique zero $x^* \in \mathrm{zer}(A + B + C)$. -/
theorem orfbs_tendsto_toWeakSpace {S : H →L[ℝ] H} {lMin lMax : ℝ}
    {hS : IsMetricOperator S lMin lMax} {A : H → Set H} {B C : H → H} {μ β : ℝ}
    (hThree : ThreeOperatorAssumption hS A B C μ β)
    {M : ℕ → H → H} {L : ℕ → ℝ} {γ : ℝ}
    (hM : MomentumKernelAssumption hS M (fun _ ↦ γ) L γ)
    {ε₅ ε₆ α ε : ℝ} (hε₅ : 0 < ε₅) (hε₆ : 0 < ε₆) (hα : 0 < α)
    (hdenom : 0 < 1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) (hε : 0 < ε)
    (hnu : ∀ k ≥ 1, orfbsNu μ β γ ε₅ ε₆ α L k ≥ ε)
    {xPrev₀ : H} {x y u : ℕ → H} (hseq : IsORFBSSeq hS A B C M γ xPrev₀ x y u) :
    ∃! xStar : H,
      xStar ∈ zeroSet (opAdd A (ofFun fun z ↦ B z + C z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hSinv := isMetricOperator_metricInv_uncond hS
  have hγ : 0 < γ := hM.gamma_pos
  have hμ : 0 ≤ μ := hThree.mu_nonneg
  have hβ : 0 < β := hThree.beta_pos
  obtain ⟨c₁, hc₁, c₂, hc₂, hS_lower⟩ :=
    orfbsS_lower_bound hThree hM hε₅ hε₆ hα hdenom hε hnu hseq
  set A' : ℝ := (α + γ * μ * (ε₅ * μ + 1)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2)
  have hA'_pos : 0 < A' := by dsimp only [A']; exact div_pos (by positivity) hdenom
  -- Step 1: Lyapunov descent and asymptotic regularity for every `z ∈ zer(A + B + C)`
  have hlyap_of_mem : ∀ z ∈ zeroSet (opAdd A (ofFun fun w ↦ B w + C w)),
      (∀ k ≥ 1, orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u k z ≤
        orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u 1 z) ∧
      Tendsto (fun k ↦ ⟪B (x k) - B z, x k - z⟫_ℝ) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ metricNorm S (x k - x (k - 1)) ^ 2) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ metricNorm S (y k - x k) ^ 2) atTop (𝓝 0) ∧
      ∃ l ≥ 0, Tendsto (fun k ↦ orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u k z) atTop (𝓝 l) := by
    intro z hz
    let V : ℕ → ℝ := fun k ↦ orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u k z
    let d : ℕ → ℝ := fun k ↦
      2 * γ * ⟪B (x k) - B z, x k - z⟫_ℝ +
        α * metricNorm S (x k - x (k - 1)) ^ 2 +
        orfbsNu μ β γ ε₅ ε₆ α L k * metricNorm S (y k - x k) ^ 2
    have hV_nn : ∀ k ≥ 1, 0 ≤ V k := fun k hk ↦
      le_trans (by positivity) (hS_lower z hk)
    have hd_nn : ∀ k ≥ 1, 0 ≤ d k := by
      intro k hk
      have h1 : 0 ≤ 2 * γ * ⟪B (x k) - B z, x k - z⟫_ℝ :=
        mul_nonneg (by positivity) (hThree.monotone_B (x k) z)
      have h2 : 0 ≤ α * metricNorm S (x k - x (k - 1)) ^ 2 := by positivity
      have h3 : 0 ≤ orfbsNu μ β γ ε₅ ε₆ α L k * metricNorm S (y k - x k) ^ 2 :=
        mul_nonneg (le_trans hε.le (hnu k hk)) (sq_nonneg _)
      dsimp only [d]; linarith
    obtain ⟨hV_bd, _, hd_lim, l, hl0, hl⟩ := lyapunov_descent_summable_and_tendsto hV_nn hd_nn
      fun k hk ↦ by
        dsimp only [V, d]
        linarith [orfbsS_succ_add_inner_le hThree hM hε₅ hε₆ hα hdenom hseq hz hk]
    have hB_lim : Tendsto (fun k ↦ ⟪B (x k) - B z, x k - z⟫_ℝ) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m ↦ d (m + 1) / (2 * γ)) atTop (𝓝 0) := by
        simpa using ((tendsto_add_atTop_iff_nat 1).mpr hd_lim).div_const _
      refine (tendsto_add_atTop_iff_nat 1).mp
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
          (fun m ↦ hThree.monotone_B (x (m + 1)) z) (fun m ↦ ?_))
      rw [le_div_iff₀' (by positivity : 0 < 2 * γ)]
      have h2 : 0 ≤ α * metricNorm S (x (m + 1) - x (m + 1 - 1)) ^ 2 := by positivity
      have h3 : 0 ≤ orfbsNu μ β γ ε₅ ε₆ α L (m + 1) * metricNorm S (y (m + 1) - x (m + 1)) ^ 2 :=
        mul_nonneg (le_trans hε.le (hnu (m + 1) (Nat.succ_pos m))) (sq_nonneg _)
      dsimp only [d]; linarith
    have hdx_lim : Tendsto (fun k ↦ metricNorm S (x k - x (k - 1)) ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun m ↦ d (m + 1) / α) atTop (𝓝 0) := by
        simpa using ((tendsto_add_atTop_iff_nat 1).mpr hd_lim).div_const α
      refine (tendsto_add_atTop_iff_nat 1).mp
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
          (fun _ ↦ sq_nonneg _) (fun m ↦ ?_))
      rw [le_div_iff₀' hα]
      have h1 : 0 ≤ 2 * γ * ⟪B (x (m + 1)) - B z, x (m + 1) - z⟫_ℝ :=
        mul_nonneg (by positivity) (hThree.monotone_B (x (m + 1)) z)
      have h3 : 0 ≤ orfbsNu μ β γ ε₅ ε₆ α L (m + 1) * metricNorm S (y (m + 1) - x (m + 1)) ^ 2 :=
        mul_nonneg (le_trans hε.le (hnu (m + 1) (Nat.succ_pos m))) (sq_nonneg _)
      dsimp only [d]; linarith
    have hdy_lim : Tendsto (fun k ↦ metricNorm S (y k - x k) ^ 2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ d (k + 1) / ε) atTop (𝓝 0) := by
        simpa using ((tendsto_add_atTop_iff_nat 1).mpr hd_lim).div_const ε
      refine (tendsto_add_atTop_iff_nat 1).mp
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
          (fun _ ↦ sq_nonneg _) (fun m ↦ ?_))
      rw [le_div_iff₀' hε]
      have h1 : 0 ≤ 2 * γ * ⟪B (x (m + 1)) - B z, x (m + 1) - z⟫_ℝ :=
        mul_nonneg (by positivity) (hThree.monotone_B (x (m + 1)) z)
      have h2 : 0 ≤ α * metricNorm S (x (m + 1) - x (m + 1 - 1)) ^ 2 := by positivity
      have hnu_m := hnu (m + 1) (Nat.succ_pos m)
      have hmul := mul_le_mul_of_nonneg_right hnu_m
        (sq_nonneg (metricNorm S (y (m + 1) - x (m + 1))))
      dsimp only [d]; linarith
    exact ⟨hV_bd, hB_lim, hdx_lim, hdy_lim, l, hl0, hl⟩
  obtain ⟨z₀, hz₀⟩ := hThree.nonempty_zer
  obtain ⟨hV_bd₀, _, hdx_sq_lim, hdy_sq_lim, _, _, _⟩ := hlyap_of_mem z₀ hz₀
  have hdx_lim : Tendsto (fun k ↦ metricNorm S (x k - x (k - 1))) atTop (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp hdx_sq_lim
    rw [Real.sqrt_zero] at h0
    exact h0.congr fun k ↦ Real.sqrt_sq (metricNorm_nonneg S _)
  have hdy_lim : Tendsto (fun k ↦ metricNorm S (y k - x k)) atTop (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp hdy_sq_lim
    rw [Real.sqrt_zero] at h0
    exact h0.congr fun k ↦ Real.sqrt_sq (metricNorm_nonneg S _)
  -- Boundedness of `{x k}`
  have hx_bdd : Bornology.IsBounded (Set.range x) := by
    set V₁ := max 0 (orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u 1 z₀)
    have hV₁_nn : 0 ≤ V₁ := le_max_left _ _
    have hsqrt_pos : 0 < Real.sqrt (c₁ * lMin) :=
      Real.sqrt_pos.mpr (mul_pos hc₁ hS.pos_lower)
    set R : ℝ := max ‖x 0 - z₀‖ (Real.sqrt V₁ / Real.sqrt (c₁ * lMin)) + ‖z₀‖
    refine isBounded_iff_forall_norm_le.mpr ⟨R, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hxk_z : ‖x k - z₀‖ ≤ max ‖x 0 - z₀‖ (Real.sqrt V₁ / Real.sqrt (c₁ * lMin)) := by
      cases k with
      | zero => exact le_max_left _ _
      | succ m =>
        refine le_max_of_le_right ?_
        have hlow := hS_lower z₀ (Nat.succ_pos m)
        have hup := hV_bd₀ (m + 1) (Nat.succ_pos m)
        have hl : lMin * ‖x (m + 1) - z₀‖ ^ 2 ≤ metricNorm S (x (m + 1) - z₀) ^ 2 := by
          rw [metricNorm_sq hS]; exact hS.lower_le _
        have h1 : (c₁ * lMin) * ‖x (m + 1) - z₀‖ ^ 2 ≤ V₁ := by
          have : 0 ≤ c₂ * metricNorm S (x (m + 1) - x (m + 1 - 1)) ^ 2 := by positivity
          have : c₁ * (lMin * ‖x (m + 1) - z₀‖ ^ 2) ≤
              c₁ * metricNorm S (x (m + 1) - z₀) ^ 2 :=
            mul_le_mul_of_nonneg_left hl hc₁.le
          have : orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u (m + 1) z₀ ≤ V₁ :=
            hup.trans (le_max_right _ _)
          linarith
        have h2 : ‖x (m + 1) - z₀‖ ^ 2 ≤ V₁ / (c₁ * lMin) :=
          (le_div_iff₀' (mul_pos hc₁ hS.pos_lower)).mpr h1
        have h3 := Real.sqrt_le_sqrt h2
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div hV₁_nn] at h3
        exact h3
    dsimp only [R]
    linarith [norm_le_norm_sub_add (x k) z₀]
  have hx_comp : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace hx_bdd
  -- Residual sequence `Δ k ∈ (A + B + C)(y k)` converging to `0`
  let Δ : ℕ → H := fun k ↦
    M k (x k) - M k (y k) - ((B (x k) + C (x k)) - (B (y k) + C (y k))) + γ⁻¹ • u k
  have hΔ_mem : ∀ k : ℕ, Δ k ∈ opAdd A (ofFun fun w ↦ B w + C w) (y k) := by
    intro k
    refine ⟨M k (x k) - (B (x k) + C (x k)) + γ⁻¹ • u k - M k (y k),
      (hseq k).1, B (y k) + C (y k), rfl, ?_⟩
    dsimp only [Δ]; abel
  have hΔ_lim : Tendsto Δ atTop (𝓝 0) := by
    have hΔ_metric : ∀ m : ℕ, metricNorm (metricInv hS) (Δ (m + 1)) ≤
        (2 / γ + (μ + β)) * metricNorm S (y (m + 1) - x (m + 1)) +
          γ⁻¹ * metricNorm S (y m - x m) := by
      intro m
      dsimp only [Δ]
      have h1 : metricNorm (metricInv hS) (M (m + 1) (x (m + 1)) - M (m + 1) (y (m + 1))) ≤
          (2 / γ) * metricNorm S (y (m + 1) - x (m + 1)) := by
        have hlip := hM.isMetricLipschitz_kernel (m + 1) (x (m + 1)) (y (m + 1))
        rwa [show x (m + 1) - y (m + 1) = -(y (m + 1) - x (m + 1)) by abel,
          metricNorm_neg] at hlip
      have h2 : metricNorm (metricInv hS)
          ((B (x (m + 1)) + C (x (m + 1))) - (B (y (m + 1)) + C (y (m + 1)))) ≤
          (μ + β) * metricNorm S (y (m + 1) - x (m + 1)) := by
        have heq : (B (x (m + 1)) + C (x (m + 1))) - (B (y (m + 1)) + C (y (m + 1))) =
            (B (x (m + 1)) - B (y (m + 1))) + (C (x (m + 1)) - C (y (m + 1))) := by abel
        rw [heq]
        have htri := metricNorm_add_le hSinv
          (B (x (m + 1)) - B (y (m + 1))) (C (x (m + 1)) - C (y (m + 1)))
        have hB := hThree.lipschitz_B (x (m + 1)) (y (m + 1))
        have hC := (hThree.cocoercive_C.isMetricLipschitz hβ) (x (m + 1)) (y (m + 1))
        rw [show x (m + 1) - y (m + 1) = -(y (m + 1) - x (m + 1)) by abel,
          metricNorm_neg] at hB hC
        linarith
      have h3 : metricNorm (metricInv hS) (γ⁻¹ • u (m + 1)) ≤
          γ⁻¹ * metricNorm S (y m - x m) := by
        rw [metricNorm_smul, abs_of_pos (inv_pos.mpr hγ)]
        have hu := metricNorm_uk_le' hM hseq (Nat.succ_pos m)
        rw [Nat.succ_sub_one] at hu
        have hu1 := hu.trans
          (mul_le_of_le_one_left (metricNorm_nonneg S _) (hM.L_lt_one m).le)
        exact mul_le_mul_of_nonneg_left hu1 (inv_nonneg.mpr hγ.le)
      have htri1 := metricNorm_add_le hSinv
        (M (m + 1) (x (m + 1)) - M (m + 1) (y (m + 1)) -
          ((B (x (m + 1)) + C (x (m + 1))) - (B (y (m + 1)) + C (y (m + 1)))))
        (γ⁻¹ • u (m + 1))
      have htri2 := metricNorm_add_le hSinv
        (M (m + 1) (x (m + 1)) - M (m + 1) (y (m + 1)))
        (-((B (x (m + 1)) + C (x (m + 1))) - (B (y (m + 1)) + C (y (m + 1)))))
      rw [← sub_eq_add_neg, metricNorm_neg] at htri2
      linarith
    have hrhs : Tendsto (fun m ↦
        (2 / γ + (μ + β)) * metricNorm S (y (m + 1) - x (m + 1)) +
          γ⁻¹ * metricNorm S (y m - x m)) atTop (𝓝 0) := by
      have h1 := ((tendsto_add_atTop_iff_nat 1).mpr hdy_lim).const_mul (2 / γ + (μ + β))
      have h2 := hdy_lim.const_mul γ⁻¹
      simpa using h1.add h2
    have hΔ_m : Tendsto (fun k ↦ metricNorm (metricInv hS) (Δ k)) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
          (fun _ ↦ metricNorm_nonneg _ _) hΔ_metric)
    have hs_pos : 0 < Real.sqrt (max lMax 1)⁻¹ := Real.sqrt_pos.mpr hSinv.pos_lower
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have h0 : Tendsto (fun k ↦ metricNorm (metricInv hS) (Δ k) / Real.sqrt (max lMax 1)⁻¹)
        atTop (𝓝 0) := by
      simpa only [zero_div] using hΔ_m.div_const (Real.sqrt (max lMax 1)⁻¹)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    exact (le_div_iff₀' hs_pos).mpr (sqrt_lower_mul_norm_le_metricNorm hSinv (Δ k))
  -- Step 2: Weighted Opial sequence `a k = x k + γ S⁻¹ B x_{k-1}`
  let T : H → H := fun z ↦ z + γ • metricInv hS (B z)
  let a : ℕ → H := fun k ↦ x k + γ • metricInv hS (B (seqPrev xPrev₀ x k))
  have ha_sub_Tx : Tendsto (fun k ↦ a k - T (x k)) atTop (𝓝 0) := by
    have hnorm_le : ∀ m : ℕ, metricNorm S (a (m + 1) - T (x (m + 1))) ≤
        (γ * μ) * metricNorm S (x (m + 1) - x m) := by
      intro m
      have heq : a (m + 1) - T (x (m + 1)) =
          -(γ • metricInv hS (B (x (m + 1)) - B (x m))) := by
        dsimp only [a, T]; rw [seqPrev_succ, map_sub, smul_sub]; abel
      rw [heq, metricNorm_neg, metricNorm_smul, abs_of_pos hγ, metricNorm_apply_metricInv,
        mul_assoc]
      exact mul_le_mul_of_nonneg_left (hThree.lipschitz_B (x (m + 1)) (x m)) hγ.le
    have h0 : Tendsto (fun m ↦ (γ * μ) * metricNorm S (x (m + 1) - x m)) atTop (𝓝 0) := by
      simpa using ((tendsto_add_atTop_iff_nat 1).mpr hdx_lim).const_mul (γ * μ)
    have hm_lim : Tendsto (fun k ↦ metricNorm S (a k - T (x k))) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp
        (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
          (fun _ ↦ metricNorm_nonneg _ _) hnorm_le)
    have hs_pos : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hS.pos_lower
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hdiv : Tendsto (fun k ↦ metricNorm S (a k - T (x k)) / Real.sqrt lMin) atTop (𝓝 0) := by
      simpa only [zero_div] using hm_lim.div_const (Real.sqrt lMin)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    exact (le_div_iff₀' hs_pos).mpr (sqrt_lower_mul_norm_le_metricNorm hS _)
  -- Helper: any weakly convergent subsequence of `x` converges to a zero `xHat` of `A + B + C`
  -- and maps under `T` to the weak limit of `a` along the same subsequence
  have hsubseq_id : ∀ (σ : ℕ → ℕ), StrictMono σ → ∀ xHat aHat : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (σ n))) atTop (𝓝 (toWeakSpace ℝ H xHat)) →
      Tendsto (fun n ↦ toWeakSpace ℝ H (a (σ n))) atTop (𝓝 (toWeakSpace ℝ H aHat)) →
      xHat ∈ zeroSet (opAdd A (ofFun fun w ↦ B w + C w)) ∧ aHat = T xHat := by
    intro σ hσ xHat aHat hx_lim ha_lim
    -- First show `xHat ∈ zer(A + B + C)` via `y (σ n) ⇀ xHat` and `Δ (σ n) → 0`
    have hy_sub_x : Tendsto (fun n ↦ y (σ n) - x (σ n)) atTop (𝓝 0) := by
      have hs_pos : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hS.pos_lower
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have h0 : Tendsto (fun n ↦ metricNorm S (y (σ n) - x (σ n)) / Real.sqrt lMin)
          atTop (𝓝 0) := by
        have h1 := (hdy_lim.comp hσ.tendsto_atTop).div_const (Real.sqrt lMin)
        rwa [zero_div] at h1
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      exact (le_div_iff₀' hs_pos).mpr (sqrt_lower_mul_norm_le_metricNorm hS _)
    have hy_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (y (σ n))) atTop
        (𝓝 (toWeakSpace ℝ H xHat)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx_lim ⊢
      intro f
      have hdiff : Tendsto (fun n ↦ f (y (σ n) - x (σ n))) atTop (𝓝 0) := by
        have h1 := (f.continuous.tendsto 0).comp hy_sub_x
        rwa [f.map_zero] at h1
      have hadd := ((hx_lim f).add hdiff).congr fun n ↦ by rw [← f.map_add, add_sub_cancel]
      rwa [add_zero] at hadd
    have hxHat_mem : xHat ∈ zeroSet (opAdd A (ofFun fun w ↦ B w + C w)) := by
      rw [mem_zeroSet_iff]
      exact (hThree.maximalMonotone_sum).mem_of_tendsto_toWeakSpace_of_tendsto
        hy_weak (hΔ_lim.comp hσ.tendsto_atTop) (fun n ↦ hΔ_mem (σ n))
    refine ⟨hxHat_mem, ?_⟩
    -- Next apply Minty's trick on `B` to identify `aHat = T xHat`
    obtain ⟨_, hB_inner, _, _, _⟩ := hlyap_of_mem xHat hxHat_mem
    have hTx_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (T (x (σ n)))) atTop
        (𝓝 (toWeakSpace ℝ H aHat)) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at ha_lim ⊢
      intro f
      have hdiff : Tendsto (fun n ↦ f (a (σ n) - T (x (σ n)))) atTop (𝓝 0) := by
        have h1 := (f.continuous.tendsto 0).comp (ha_sub_Tx.comp hσ.tendsto_atTop)
        rwa [f.map_zero] at h1
      have hsub := ((ha_lim f).sub hdiff).congr fun n ↦ by rw [← f.map_sub, sub_sub_cancel]
      rwa [sub_zero] at hsub
    have hBx_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (B (x (σ n)))) atTop
        (𝓝 (toWeakSpace ℝ H (γ⁻¹ • S (aHat - xHat)))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hx_lim hTx_weak ⊢
      intro f
      let g : H →L[ℝ] ℝ := f.comp (γ⁻¹ • S)
      have hlim1 := hTx_weak g
      have hlim2 := hx_lim g
      have heq : ∀ n : ℕ, g (T (x (σ n))) - g (x (σ n)) = f (B (x (σ n))) := fun n ↦ by
        dsimp only [g, T]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          smul_apply, smul_apply]
        have hvec : γ⁻¹ • S (x (σ n) + γ • metricInv hS (B (x (σ n)))) - γ⁻¹ • S (x (σ n)) =
            B (x (σ n)) := by
          rw [map_add, map_smul S γ, apply_metricInv, smul_add, smul_smul,
            inv_mul_cancel₀ hγ.ne', one_smul]
          abel
        rw [← f.map_sub, hvec]
      have hres := (hlim1.sub hlim2).congr heq
      have hglim : g aHat - g xHat = f (γ⁻¹ • S (aHat - xHat)) := by
        dsimp only [g]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          smul_apply, smul_apply, ← f.map_sub, ← smul_sub, ← map_sub S]
      rwa [hglim] at hres
    obtain ⟨KB, hKB⟩ := hThree.lipschitz_B.lipschitzWith hμ
    have hB_max : IsMaximalMonotone (ofFun B) :=
      isMaximalMonotone_ofFun_of_continuous hThree.monotone_B hKB.continuous
    have hmem_B : γ⁻¹ • S (aHat - xHat) ∈ ofFun B xHat := by
      refine hB_max.2 xHat (γ⁻¹ • S (aHat - xHat)) fun u' bu' hbu' ↦ ?_
      rw [mem_ofFun_iff] at hbu'
      subst hbu'
      have hstep : ∀ n : ℕ, 0 ≤
          ⟪B (x (σ n)) - B xHat, x (σ n) - xHat⟫_ℝ +
          ⟪B (x (σ n)) - B xHat, xHat - u'⟫_ℝ +
          ⟪B xHat - B u', x (σ n) - u'⟫_ℝ := fun n ↦ by
        have hmono_n := hThree.monotone_B (x (σ n)) u'
        linarith [show ⟪B (x (σ n)) - B u', x (σ n) - u'⟫_ℝ =
          ⟪B (x (σ n)) - B xHat, x (σ n) - xHat⟫_ℝ +
          ⟪B (x (σ n)) - B xHat, xHat - u'⟫_ℝ +
          ⟪B xHat - B u', x (σ n) - u'⟫_ℝ by
            rw [show B (x (σ n)) - B u' = (B (x (σ n)) - B xHat) + (B xHat - B u') by abel,
              show x (σ n) - u' = (x (σ n) - xHat) + (xHat - u') by abel,
              inner_add_left, inner_add_right, inner_add_right]]
      have h1 : Tendsto (fun n ↦ ⟪B (x (σ n)) - B xHat, x (σ n) - xHat⟫_ℝ) atTop (𝓝 0) :=
        hB_inner.comp hσ.tendsto_atTop
      have h2 : Tendsto (fun n ↦ ⟪B (x (σ n)) - B xHat, xHat - u'⟫_ℝ) atTop
          (𝓝 ⟪γ⁻¹ • S (aHat - xHat) - B xHat, xHat - u'⟫_ℝ) := by
        have h := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hBx_weak)
          (innerSL ℝ (xHat - u'))
        convert h.sub (tendsto_const_nhds (x := ⟪xHat - u', B xHat⟫_ℝ)) using 2 with n
        · rw [real_inner_comm, inner_sub_right]; rfl
        · rw [real_inner_comm, inner_sub_right]; rfl
      have h3 : Tendsto (fun n ↦ ⟪B xHat - B u', x (σ n) - u'⟫_ℝ) atTop
          (𝓝 ⟪B xHat - B u', xHat - u'⟫_ℝ) := by
        have h := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx_lim)
          (innerSL ℝ (B xHat - B u'))
        convert h.sub (tendsto_const_nhds (x := ⟪B xHat - B u', u'⟫_ℝ)) using 2 with n
        · rw [inner_sub_right]; rfl
        · rw [inner_sub_right]; rfl
      have hlim_sum := le_of_tendsto_of_tendsto' tendsto_const_nhds ((h1.add h2).add h3) hstep
      have heq_inner : 0 + ⟪γ⁻¹ • S (aHat - xHat) - B xHat, xHat - u'⟫_ℝ +
          ⟪B xHat - B u', xHat - u'⟫_ℝ =
          ⟪γ⁻¹ • S (aHat - xHat) - B u', xHat - u'⟫_ℝ := by
        rw [zero_add, ← inner_add_left]; congr 1; abel
      rw [heq_inner] at hlim_sum
      rwa [real_inner_comm]
    rw [mem_ofFun_iff] at hmem_B
    calc aHat = xHat + (aHat - xHat) := by abel
      _ = xHat + metricInv hS (S (aHat - xHat)) := by
          congr 1; exact (metricInv_apply hS (aHat - xHat)).symm
      _ = xHat + γ • metricInv hS (γ⁻¹ • S (aHat - xHat)) := by
          have hsmul : metricInv hS (γ⁻¹ • S (aHat - xHat)) =
              γ⁻¹ • metricInv hS (S (aHat - xHat)) := map_smul (metricInv hS) γ⁻¹ _
          rw [hsmul, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
      _ = T xHat := by dsimp only [T]; rw [hmem_B]
  -- Apply `existsUnique_mem_and_tendsto_toWeakSpace_metricOpial` on `D = T '' zer(A + B + C)`
  let D : Set H := T '' zeroSet (opAdd A (ofFun fun w ↦ B w + C w))
  have hD_ne : D.Nonempty := hThree.nonempty_zer.image T
  have hdist : ∀ w ∈ D, ∃ l : ℝ, Tendsto (fun k ↦ metricNorm S (a k - w)) atTop (𝓝 l) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, _, _, hdy_z, l, _, hl⟩ := hlyap_of_mem z hz
    have hrem : Tendsto (fun m ↦
        orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u (m + 1) z -
          metricNorm S (a (m + 1) - T z) ^ 2) atTop (𝓝 0) := by
      have hu_lim : Tendsto (fun m ↦ 2 * ⟪u (m + 1), x (m + 1) - z⟫_ℝ) atTop (𝓝 0) := by
        obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hx_bdd
        have hR_nn : 0 ≤ R := (norm_nonneg (x 0)).trans (hR (x 0) (mem_range_self 0))
        set Bz : ℝ := Real.sqrt lMax * (R + ‖z‖)
        have hBz_nn : 0 ≤ Bz := by dsimp only [Bz]; positivity
        have hubd : ∀ m : ℕ, |2 * ⟪u (m + 1), x (m + 1) - z⟫_ℝ| ≤
            2 * Bz * metricNorm S (y m - x m) := by
          intro m
          rw [abs_mul, abs_of_pos zero_lt_two]
          have hcs := abs_inner_le_metricNormInv hS (u (m + 1)) (x (m + 1) - z)
          have hu1 := (metricNorm_uk_le' hM hseq (Nat.succ_pos m)).trans
            (mul_le_of_le_one_left (metricNorm_nonneg S _) (hM.L_lt_one m).le)
          rw [Nat.succ_sub_one] at hu1
          have hxz : metricNorm S (x (m + 1) - z) ≤ Bz := by
            have h1 := metricNorm_le_sqrt_upper_mul_norm hS (x (m + 1) - z)
            have h2 : ‖x (m + 1) - z‖ ≤ R + ‖z‖ := by
              have hxm := hR (x (m + 1)) (mem_range_self _)
              linarith [norm_sub_le (x (m + 1)) z]
            exact h1.trans (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _))
          have hmul := mul_le_mul hu1 hxz (metricNorm_nonneg S _) (metricNorm_nonneg S _)
          linarith
        have hrhs0 : Tendsto (fun m ↦ 2 * Bz * metricNorm S (y m - x m)) atTop (𝓝 0) := by
          simpa using hdy_lim.const_mul (2 * Bz)
        refine tendsto_zero_iff_norm_tendsto_zero.mpr
          (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs0
            (fun _ ↦ norm_nonneg _) fun m ↦ ?_)
        simpa only [Real.norm_eq_abs] using hubd m
      have hL_lim : Tendsto (fun m ↦ L m * metricNorm S (y m - x m) ^ 2) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdy_sq_lim
          (fun m ↦ mul_nonneg (hM.L_nonneg m) (sq_nonneg _))
          (fun m ↦ mul_le_of_le_one_left (sq_nonneg _) (hM.L_lt_one m).le)
      have hA_lim : Tendsto (fun m ↦ A' * metricNorm S (x (m + 1) - x m) ^ 2) atTop (𝓝 0) := by
        simpa using ((tendsto_add_atTop_iff_nat 1).mpr hdx_sq_lim).const_mul A'
      have hsum0 : Tendsto (fun m ↦
          2 * ⟪u (m + 1), x (m + 1) - z⟫_ℝ + L m * metricNorm S (y m - x m) ^ 2 +
            A' * metricNorm S (x (m + 1) - x m) ^ 2) atTop (𝓝 0) := by
        simpa using (hu_lim.add hL_lim).add hA_lim
      refine hsum0.congr fun m ↦ ?_
      dsimp only [a, T, A']
      rw [orfbsS_apply, Nat.add_sub_cancel, seqPrev_succ]
      have heq : (x (m + 1) + γ • metricInv hS (B (x m))) - (γ • metricInv hS (B z) + z) =
          (x (m + 1) + γ • metricInv hS (B (x m))) - (z + γ • metricInv hS (B z)) := by abel
      rw [heq]
      ring
    have hV_shift := (tendsto_add_atTop_iff_nat 1).mpr hl
    have ha_sq : Tendsto (fun k ↦ metricNorm S (a k - T z) ^ 2) atTop (𝓝 l) :=
      (tendsto_add_atTop_iff_nat 1).mp (by simpa using hV_shift.sub hrem)
    refine ⟨Real.sqrt l, ?_⟩
    exact ((Real.continuous_sqrt.tendsto l).comp ha_sq).congr fun k ↦
      Real.sqrt_sq (metricNorm_nonneg S _)
  have hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ w : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (a (φ n))) atTop (𝓝 (toWeakSpace ℝ H w)) → w ∈ D := by
    intro φ hφ w hw_lim
    obtain ⟨xHat, ψ, hψ, hx_sub⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      hx_comp (u := fun n ↦ x (φ n)) fun n ↦ mem_range_self _
    obtain ⟨hxHat_mem, hw_eq⟩ := hsubseq_id (fun n ↦ φ (ψ n)) (hφ.comp hψ) xHat w hx_sub
      (hw_lim.comp hψ.tendsto_atTop)
    exact ⟨xHat, hxHat_mem, hw_eq.symm⟩
  obtain ⟨aStar, ⟨⟨xStar, hxStar, rfl⟩, ha_tendsto⟩, _⟩ :=
    existsUnique_mem_and_tendsto_toWeakSpace_metricOpial hS hD_ne hdist hcluster
  have hT_inj : Function.Injective T := by
    intro u₁ u₂ hu_eq
    have h1 : S (u₁ - u₂) + γ • (B u₁ - B u₂) = 0 := by
      have h2 : S (T u₁ - T u₂) = 0 := by rw [hu_eq, sub_self, map_zero]
      have h3 : T u₁ - T u₂ = (u₁ - u₂) + γ • metricInv hS (B u₁ - B u₂) := by
        dsimp only [T]; rw [map_sub, smul_sub]; abel
      rw [h3, map_add, map_smul, apply_metricInv] at h2
      exact h2
    have h2 : ⟪S (u₁ - u₂) + γ • (B u₁ - B u₂), u₁ - u₂⟫_ℝ = 0 := by rw [h1, inner_zero_left]
    rw [inner_add_left, real_inner_smul_left, hS.inner_symm, ← metricNorm_sq hS] at h2
    have hB_nn : 0 ≤ γ * ⟪B u₁ - B u₂, u₁ - u₂⟫_ℝ :=
      mul_nonneg hγ.le (hThree.monotone_B u₁ u₂)
    have hsq0 : metricNorm S (u₁ - u₂) ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have hnorm0 : metricNorm S (u₁ - u₂) = 0 := sq_eq_zero_iff.mp hsq0
    exact sub_eq_zero.mp ((metricNorm_eq_zero_iff hS).mp hnorm0)
  have hx_tendsto : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop
      (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨xTil, τ, hτ, hx_sub⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
      hx_comp (u := fun n ↦ x (ν (σ n))) fun n ↦ mem_range_self _
    have hcomp_mono : StrictMono (fun n ↦ ν (σ (τ n))) := hνσ.comp hτ
    obtain ⟨_, ha_eq⟩ := hsubseq_id (fun n ↦ ν (σ (τ n))) hcomp_mono xTil (T xStar) hx_sub
      (ha_tendsto.comp hcomp_mono.tendsto_atTop)
    have hxTil_eq : xTil = xStar := hT_inj ha_eq.symm
    exact ⟨fun n ↦ σ (τ n), hxTil_eq ▸ hx_sub⟩
  exact ⟨xStar, ⟨hxStar, hx_tendsto⟩, fun y' ⟨_, hy'⟩ ↦
    (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy' hx_tendsto)⟩

end LyapunovCoercivityAndWeakConvergence

section Remark33Specializations

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Remark 3.3 (1) (reduction to classical ORFBS)**: when $S = \mathrm{Id}$,
$M_k \equiv \gamma^{-1}\mathrm{Id}$, and $u_0 = 0$, we have $u_k = 0$ for all $k$ and
Algorithm 3.3 reduces to the classical outer reflected forward-backward splitting iteration
$y_k = J_{\gamma A}(x_k - \gamma B x_k - \gamma C x_k)$,
$x_{k+1} = y_k - \gamma B x_k + \gamma B x_{k-1}$. -/
theorem orfbs_classical_step_eq_resolvent {A : H → Set H} (hA : IsMaximalMonotone A)
    {B C : H → H} {γ : ℝ} (hγ : 0 < γ) {xPrev₀ : H} {x y u : ℕ → H}
    (hseq : IsORFBSSeq isMetricOperator_id A B C
      (fun _ z ↦ γ⁻¹ • z) γ xPrev₀ x y u) (hu₀ : u 0 = 0) (k : ℕ) :
    u k = 0 ∧
      y k = resolvent A γ (x k - γ • B (x k) - γ • C (x k)) ∧
      x (k + 1) = y k - γ • B (x k) + γ • B (seqPrev xPrev₀ x k) := by
  have hu_all : ∀ j : ℕ, u j = 0 := by
    intro j
    induction j with
    | zero => exact hu₀
    | succ j _ =>
      have hu := (hseq j).2.2
      simp only [ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hγ.ne',
        one_smul, sub_self] at hu
      exact hu
  obtain ⟨hmem, hx_next, _⟩ := hseq k
  rw [hu_all k] at hmem
  have hy_eq : y k = resolvent A γ (x k - γ • B (x k) - γ • C (x k)) := by
    refine (hA.eq_resolvent_iff_mem hγ).mpr ?_
    have heq : γ⁻¹ • ((x k - γ • B (x k) - γ • C (x k)) - y k) =
        γ⁻¹ • x k - (B (x k) + C (x k)) + γ⁻¹ • (0 : H) - γ⁻¹ • y k := by
      simp only [smul_sub, smul_zero, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
      abel
    rwa [heq]
  have hx_eq : x (k + 1) = y k - γ • B (x k) + γ • B (seqPrev xPrev₀ x k) := by
    have hinv_id : ∀ z : H, metricInv isMetricOperator_id z = z := fun z ↦ by
      simpa using apply_metricInv isMetricOperator_id z
    simpa [hinv_id] using hx_next
  exact ⟨hu_all k, hy_eq, hx_eq⟩

/-- **Remark 3.3 (1) (weak convergence of classical ORFBS)**: under
$1 - \frac{\gamma\beta}{2} - \frac{\gamma}{\varepsilon_5} -
\frac{(\alpha + \gamma\mu(\varepsilon_5\mu + 1))(1 + \varepsilon_6^{-1})}
{1 - (1 + \varepsilon_6)\gamma^2\mu^2} \ge \varepsilon > 0$,
the classical ORFBS iteration converges weakly to the unique zero of $A + B + C$. -/
theorem orfbs_classical_tendsto_toWeakSpace {A : H → Set H} {B C : H → H} {μ β : ℝ}
    (hThree : ThreeOperatorAssumption isMetricOperator_id A B C μ β)
    {γ ε₅ ε₆ α ε : ℝ} (hγ : 0 < γ) (hε₅ : 0 < ε₅) (hε₆ : 0 < ε₆) (hα : 0 < α)
    (hdenom : 0 < 1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) (hε : 0 < ε)
    (hstep : 1 - γ * β / 2 - γ / ε₅ -
      ((α + γ * μ * (ε₅ * μ + 1)) * (1 + ε₆⁻¹)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) ≥ ε)
    {xPrev₀ : H} {x y : ℕ → H}
    (hclass : ∀ k : ℕ,
      y k = resolvent A γ (x k - γ • B (x k) - γ • C (x k)) ∧
      x (k + 1) = y k - γ • B (x k) + γ • B (seqPrev xPrev₀ x k)) :
    ∃! xStar : H,
      xStar ∈ zeroSet (opAdd A (ofFun fun z ↦ B z + C z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hM : MomentumKernelAssumption isMetricOperator_id
      (fun (_ : ℕ) (z : H) ↦ γ⁻¹ • z) (fun _ ↦ γ) (fun _ ↦ 0) γ := by
    refine ⟨hγ, fun _ ↦ le_rfl, fun _ ↦ le_rfl, fun _ ↦ zero_lt_one, fun _ x' y' ↦ ?_⟩
    have heq : (γ • (γ⁻¹ • x') - ContinuousLinearMap.id ℝ H x') -
        (γ • (γ⁻¹ • y') - ContinuousLinearMap.id ℝ H y') = 0 := by
      simp only [ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hγ.ne',
        one_smul, sub_self]
    rw [heq, metricNorm_zero, zero_mul]
  have hinv_id : ∀ z : H, metricInv isMetricOperator_id z = z := fun z ↦ by
    simpa using apply_metricInv isMetricOperator_id z
  have hseq : IsORFBSSeq isMetricOperator_id A B C
      (fun _ z ↦ γ⁻¹ • z) γ xPrev₀ x y (fun _ ↦ 0) := by
    intro k
    obtain ⟨hyk, hxk⟩ := hclass k
    refine ⟨?_, ?_, ?_⟩
    · have hmem := (hThree.maximalMonotone_A.eq_resolvent_iff_mem hγ).mp hyk
      have heq : γ⁻¹ • ((x k - γ • B (x k) - γ • C (x k)) - y k) =
          γ⁻¹ • x k - (B (x k) + C (x k)) + γ⁻¹ • (0 : H) - γ⁻¹ • y k := by
        simp only [smul_sub, smul_zero, smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
        abel
      rwa [← heq]
    · simpa [hinv_id] using hxk
    · simp only [ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hγ.ne',
        one_smul, sub_self]
  have hnu : ∀ k ≥ 1, orfbsNu μ β γ ε₅ ε₆ α (fun _ ↦ 0) k ≥ ε := by
    intro _ _
    rw [orfbsNu_apply]
    linarith
  exact orfbs_tendsto_toWeakSpace hThree hM hε₅ hε₆ hα hdenom hε hnu hseq

/-- **Remark 3.3 (2) (equivalence with the four-operator splitting iteration
Eq. (57))**: for $A = A_1 + A_2$ with $A_1$ maximally monotone, $S = \mathrm{Id}$,
$\gamma_k \equiv \gamma > 0$, $M_k \equiv \gamma^{-1}\mathrm{Id} - A_2$, and
$u_0 = -\gamma(A_2 y_{-1} - A_2 x_{-1})$, Algorithm 3.3 is equivalent for all $k \in \mathbb{N}$
to the four-operator scheme Eq. (57):
$y_k = J_{\gamma A_1}(x_k - \gamma(A_2 + B + C)x_k - \gamma(A_2 y_{k-1} - A_2 x_{k-1}))$,
$x_{k+1} = y_k - \gamma B x_k + \gamma B x_{k-1}$. -/
theorem fourOpORFBS_iff_isORFBSSeq {A₁ : H → Set H} (hA₁ : IsMaximalMonotone A₁)
    (A₂ B C : H → H) {γ : ℝ} (hγ : 0 < γ) {xPrev₀ yPrev₀ : H} {x y : ℕ → H} :
    (∀ k : ℕ,
      y k = resolvent A₁ γ
        (x k - γ • (A₂ (x k) + B (x k) + C (x k)) -
          γ • (A₂ (seqPrev yPrev₀ y k) - A₂ (seqPrev xPrev₀ x k))) ∧
      x (k + 1) = y k - γ • B (x k) + γ • B (seqPrev xPrev₀ x k)) ↔
    IsORFBSSeq isMetricOperator_id (opAdd A₁ (ofFun A₂)) B C
      (fun _ z ↦ γ⁻¹ • z - A₂ z) γ xPrev₀ x y
      (fun k ↦ -(γ • (A₂ (seqPrev yPrev₀ y k) - A₂ (seqPrev xPrev₀ x k)))) := by
  have hs : ∀ z : H, γ⁻¹ • (γ • z) = z := fun z ↦ by
    rw [smul_smul, inv_mul_cancel₀ hγ.ne', one_smul]
  have hinv_id : ∀ z : H, metricInv isMetricOperator_id z = z := fun z ↦ by
    simpa using apply_metricInv isMetricOperator_id z
  constructor
  · intro hfour k
    obtain ⟨hyk, hxk⟩ := hfour k
    refine ⟨?_, ?_, ?_⟩
    · have hmem₁ := (hA₁.eq_resolvent_iff_mem hγ).mp hyk
      refine ⟨γ⁻¹ • ((x k - γ • (A₂ (x k) + B (x k) + C (x k)) -
          γ • (A₂ (seqPrev yPrev₀ y k) - A₂ (seqPrev xPrev₀ x k))) - y k),
        hmem₁, A₂ (y k), rfl, ?_⟩
      simp only [smul_sub, smul_add, smul_neg, hs]
      abel
    · simpa [hinv_id] using hxk
    · simp only [ContinuousLinearMap.id_apply, seqPrev_succ, smul_sub, smul_smul,
        mul_inv_cancel₀ hγ.ne', one_smul]
      abel
  · intro hseq k
    obtain ⟨hmem, hxk, _⟩ := hseq k
    refine ⟨(hA₁.eq_resolvent_iff_mem hγ).mpr ?_, ?_⟩
    · rcases hmem with ⟨a₁, ha₁, _, rfl, heq⟩
      have ha₁_eq : a₁ = γ⁻¹ • ((x k - γ • (A₂ (x k) + B (x k) + C (x k)) -
          γ • (A₂ (seqPrev yPrev₀ y k) - A₂ (seqPrev xPrev₀ x k))) - y k) := by
        have h1 : a₁ = ((γ⁻¹ • x k - A₂ (x k)) - (B (x k) + C (x k)) +
            γ⁻¹ • (-(γ • (A₂ (seqPrev yPrev₀ y k) - A₂ (seqPrev xPrev₀ x k)))) -
            (γ⁻¹ • y k - A₂ (y k))) - A₂ (y k) := by
          calc a₁ = (a₁ + A₂ (y k)) - A₂ (y k) := by abel
            _ = _ := by rw [heq]
        rw [h1]
        simp only [smul_sub, smul_add, smul_neg, hs]
        abel
      rwa [← ha₁_eq]
    · simpa [hinv_id] using hxk

/-- **Remark 3.3 (2) (weak convergence of the four-operator splitting scheme
Eq. (57))**: under
$1 - 2\gamma L_0 - \gamma^3 L_0^2 \mu - \frac{\gamma\beta}{2} - \frac{\gamma}{\varepsilon_5} -
\frac{(\alpha + \gamma\mu(\varepsilon_5\mu + 1))(1 + \varepsilon_6^{-1})}
{1 - (1 + \varepsilon_6)\gamma^2\mu^2} \ge \varepsilon > 0$
with $A_1$ and $A_1 + A_2$ maximally monotone and $A_2$ $L_0$-Lipschitz, any sequence generated by
Eq. (57) converges weakly to the unique zero of $A_1 + A_2 + B + C$. -/
theorem fourOpORFBS_tendsto_toWeakSpace {A₁ : H → Set H} (hA₁ : IsMaximalMonotone A₁)
    {A₂ B C : H → H} {L₀ μ β : ℝ}
    (hA₁₂ : IsMaximalMonotone (opAdd A₁ (ofFun A₂))) (hL₀ : 0 ≤ L₀)
    (hA₂_lip : IsMetricLipschitz isMetricOperator_id L₀ A₂)
    (hB_mono : IsMonotoneOperator B) (hμ : 0 ≤ μ)
    (hB_lip : IsMetricLipschitz isMetricOperator_id μ B)
    (hβ : 0 < β) (hC_coc : IsMetricCocoercive isMetricOperator_id β C)
    (hzer : (zeroSet (opAdd (opAdd A₁ (ofFun A₂)) (ofFun fun z ↦ B z + C z))).Nonempty)
    {γ ε₅ ε₆ α ε : ℝ} (hγ : 0 < γ) (hε₅ : 0 < ε₅) (hε₆ : 0 < ε₆) (hα : 0 < α)
    (hdenom : 0 < 1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) (hε : 0 < ε)
    (hstep : 1 - 2 * γ * L₀ - γ ^ 3 * L₀ ^ 2 * μ - γ * β / 2 - γ / ε₅ -
      ((α + γ * μ * (ε₅ * μ + 1)) * (1 + ε₆⁻¹)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) ≥ ε)
    {xPrev₀ yPrev₀ : H} {x y : ℕ → H}
    (hfour : ∀ k : ℕ,
      y k = resolvent A₁ γ
        (x k - γ • (A₂ (x k) + B (x k) + C (x k)) -
          γ • (A₂ (seqPrev yPrev₀ y k) - A₂ (seqPrev xPrev₀ x k))) ∧
      x (k + 1) = y k - γ • B (x k) + γ • B (seqPrev xPrev₀ x k)) :
    ∃! xStar : H,
      xStar ∈ zeroSet (opAdd (opAdd A₁ (ofFun A₂)) (ofFun fun z ↦ B z + C z)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hThree : ThreeOperatorAssumption isMetricOperator_id
      (opAdd A₁ (ofFun A₂)) B C μ β :=
    ⟨hA₁₂, hB_mono, hμ, hB_lip, hβ, hC_coc, hzer⟩
  have hγL_lt_one : γ * L₀ < 1 := by
    have h1 : 0 ≤ γ * L₀ := mul_nonneg hγ.le hL₀
    have h2 : 0 ≤ γ ^ 3 * L₀ ^ 2 * μ := by positivity
    have h3 : 0 ≤ γ * β / 2 := by positivity
    have h4 : 0 ≤ γ / ε₅ := by positivity
    have h5 : 0 ≤ ((α + γ * μ * (ε₅ * μ + 1)) * (1 + ε₆⁻¹)) /
        (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) := by
      have : 0 < 1 + ε₆⁻¹ := by positivity
      exact div_nonneg (by positivity) hdenom.le
    linarith
  have hM : MomentumKernelAssumption isMetricOperator_id
      (fun _ z ↦ γ⁻¹ • z - A₂ z) (fun _ ↦ γ) (fun _ ↦ γ * L₀) γ := by
    refine ⟨hγ, fun _ ↦ le_rfl, fun _ ↦ mul_nonneg hγ.le hL₀, fun _ ↦ hγL_lt_one, ?_⟩
    intro _ z y'
    have hlin : (γ • (γ⁻¹ • z - A₂ z) - ContinuousLinearMap.id ℝ H z) -
        (γ • (γ⁻¹ • y' - A₂ y') - ContinuousLinearMap.id ℝ H y') = -(γ • (A₂ z - A₂ y')) := by
      simp only [ContinuousLinearMap.id_apply, smul_sub, smul_smul, mul_inv_cancel₀ hγ.ne',
        one_smul]; abel
    rw [hlin, metricNorm_neg, metricNorm_smul, abs_of_pos hγ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hA₂_lip z y') hγ.le
  have hnu : ∀ k ≥ 1, orfbsNu μ β γ ε₅ ε₆ α (fun _ ↦ γ * L₀) k ≥ ε := by
    intro _ _
    rw [orfbsNu_apply]
    linarith [show γ * (γ * L₀) ^ 2 * μ = γ ^ 3 * L₀ ^ 2 * μ by ring]
  exact orfbs_tendsto_toWeakSpace hThree hM hε₅ hε₆ hα hdenom hε hnu
    ((fourOpORFBS_iff_isORFBSSeq hA₁ A₂ B C hγ).mp hfour)

end Remark33Specializations

section Theorem36LinearConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Theorem 3.6 (`momentum.tex:1186-1293`, $R$-linear convergence of Algorithm 3.3, repaired)**:
under `ThreeOperatorAssumption`, $\rho$-strong monotonicity of $A$ w.r.t. $S$ ($\rho > 0$),
`MomentumKernelAssumption` with constant step size $\gamma_k \equiv \gamma > 0$,
$0 < 1 - (1 + \varepsilon_6)\gamma^2\mu^2$, and $\nu_k \ge \varepsilon > 0$ for all $k \ge 1$,
the sequence $\{x_k\}$ generated by Algorithm 3.3 converges $R$-linearly to a zero
$x^* \in \mathrm{zer}(A + B + C)$ with a $k$-independent contraction rate $r \in (0, 1)$. -/
theorem orfbs_rlinear_of_stronglyMonotone_A {S : H →L[ℝ] H} {lMin lMax : ℝ}
    {hS : IsMetricOperator S lMin lMax} {A : H → Set H} {B C : H → H} {μ β ρ : ℝ}
    (hThree : ThreeOperatorAssumption hS A B C μ β)
    (hρ : 0 < ρ) (hA_strong : IsSetMetricStronglyMonotone hS ρ A)
    {M : ℕ → H → H} {L : ℕ → ℝ} {γ : ℝ}
    (hM : MomentumKernelAssumption hS M (fun _ ↦ γ) L γ)
    {ε₅ ε₆ α ε : ℝ} (hε₅ : 0 < ε₅) (hε₆ : 0 < ε₆) (hα : 0 < α)
    (hdenom : 0 < 1 - (1 + ε₆) * γ ^ 2 * μ ^ 2) (hε : 0 < ε)
    (hnu : ∀ k ≥ 1, orfbsNu μ β γ ε₅ ε₆ α L k ≥ ε)
    {xPrev₀ : H} {x y u : ℕ → H} (hseq : IsORFBSSeq hS A B C M γ xPrev₀ x y u) :
    ∃ xStar ∈ zeroSet (opAdd A (ofFun fun z ↦ B z + C z)),
      ∃ K ≥ 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖x k - xStar‖ ≤ K * r ^ k := by
  obtain ⟨xStar, hxStar⟩ := hThree.nonempty_zer
  refine ⟨xStar, hxStar, ?_⟩
  obtain ⟨c₁, hc₁, c₂, hc₂, hS_lower⟩ :=
    orfbsS_lower_bound hThree hM hε₅ hε₆ hα hdenom hε hnu hseq
  have hγ : 0 < γ := hM.gamma_pos
  have hμ : 0 ≤ μ := hThree.mu_nonneg
  let V : ℕ → ℝ := fun k ↦ orfbsS hS B μ γ ε₅ ε₆ α L xPrev₀ x y u k xStar
  set s : ℝ := min 1 (α / (4 * γ ^ 3 * ρ * μ ^ 2 + 1))
  have hs_pos : 0 < s := lt_min zero_lt_one (by positivity)
  have hs_le1 : s ≤ 1 := min_le_left _ _
  have hs_bound : s * (2 * γ ^ 3 * ρ * μ ^ 2) ≤ α / 2 := by
    have h1 : s ≤ α / (4 * γ ^ 3 * ρ * μ ^ 2 + 1) := min_le_right _ _
    have h2 : s * (4 * γ ^ 3 * ρ * μ ^ 2 + 1) ≤ α := (le_div_iff₀ (by positivity)).mp h1
    have h3 : 0 ≤ s * (2 * γ ^ 3 * ρ * μ ^ 2) := by positivity
    linarith [show s * (4 * γ ^ 3 * ρ * μ ^ 2 + 1) =
      2 * (s * (2 * γ ^ 3 * ρ * μ ^ 2)) + s by ring]
  -- Step 1: Coercive one-step descent from `orfbs_step_strong_core` and `ε₇ = (2 * γ)⁻¹`
  have hdesc : ∀ k ≥ 1,
      V (k + 1) + (s * γ * ρ) * metricNorm S (x (k + 1) - xStar) ^ 2 +
        (α / 2) * metricNorm S (x k - x (k - 1)) ^ 2 +
        ε * metricNorm S (y k - x k) ^ 2 ≤ V k := by
    intro k hk
    have hcore := orfbs_step_strong_core hThree hM hA_strong hε₅ hε₆ hα hdenom hseq hxStar hk
    have hprev_k : seqPrev xPrev₀ x k = x (k - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl
    have hyk_split : x (k + 1) - xStar =
        (y k - xStar) + (-γ) • metricInv hS (B (x k) - B (x (k - 1))) := by
      have hx_next := (hseq k).2.1
      rw [hprev_k] at hx_next
      rw [hx_next, map_sub, smul_sub]
      module
    have hx_young : metricNorm S (x (k + 1) - xStar) ^ 2 ≤
        2 * metricNorm S (y k - xStar) ^ 2 +
          2 * γ ^ 2 * μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2 := by
      have h1 := metricNorm_add_sq_le_two hS
        (y k - xStar) ((-γ) • metricInv hS (B (x k) - B (x (k - 1))))
      rw [metricNorm_smul S (-γ), abs_neg, abs_of_pos hγ, metricNorm_apply_metricInv] at h1
      have hB_sq : (γ * metricNorm (metricInv hS) (B (x k) - B (x (k - 1)))) ^ 2 ≤
          γ ^ 2 * μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2 := by
        have hp := pow_le_pow_left₀ (metricNorm_nonneg _ _)
          (hThree.lipschitz_B (x k) (x (k - 1))) 2
        rw [mul_pow] at hp ⊢
        calc γ ^ 2 * metricNorm (metricInv hS) (B (x k) - B (x (k - 1))) ^ 2
            ≤ γ ^ 2 * (μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2) :=
              mul_le_mul_of_nonneg_left hp (sq_nonneg γ)
          _ = γ ^ 2 * μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2 := by ring
      rw [hyk_split]
      linarith
    have hy_lower : (s * γ * ρ) * metricNorm S (x (k + 1) - xStar) ^ 2 -
        (s * (2 * γ ^ 3 * ρ * μ ^ 2)) * metricNorm S (x k - x (k - 1)) ^ 2 ≤
        2 * γ * ρ * metricNorm S (y k - xStar) ^ 2 := by
      have h1 : s * (2 * γ * ρ * metricNorm S (y k - xStar) ^ 2) ≤
          1 * (2 * γ * ρ * metricNorm S (y k - xStar) ^ 2) :=
        mul_le_mul_of_nonneg_right hs_le1 (by positivity)
      have h2 := mul_le_mul_of_nonneg_left hx_young (by positivity : 0 ≤ s * γ * ρ)
      linarith [show s * (2 * γ * ρ * metricNorm S (y k - xStar) ^ 2) =
        2 * ((s * γ * ρ) * metricNorm S (y k - xStar) ^ 2) by ring,
        show (s * γ * ρ) * (2 * γ ^ 2 * μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2) =
          (s * (2 * γ ^ 3 * ρ * μ ^ 2)) * metricNorm S (x k - x (k - 1)) ^ 2 by ring]
    have hB_nn : 0 ≤ 2 * γ * ⟪B (x k) - B xStar, x k - xStar⟫_ℝ :=
      mul_nonneg (by positivity) (hThree.monotone_B (x k) xStar)
    have hnu_ge : ε * metricNorm S (y k - x k) ^ 2 ≤
        orfbsNu μ β γ ε₅ ε₆ α L k * metricNorm S (y k - x k) ^ 2 :=
      mul_le_mul_of_nonneg_right (hnu k hk) (sq_nonneg _)
    have hα_ge : (α / 2) * metricNorm S (x k - x (k - 1)) ^ 2 ≤
        (α - s * (2 * γ ^ 3 * ρ * μ ^ 2)) * metricNorm S (x k - x (k - 1)) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    dsimp only [V]
    linarith
  -- Step 2: Upper bound `V (k + 1)` in terms of the three descent terms
  set A' : ℝ := (α + γ * μ * (ε₅ * μ + 1)) / (1 - (1 + ε₆) * γ ^ 2 * μ ^ 2)
  have hA'_pos : 0 < A' := by dsimp only [A']; exact div_pos (by positivity) hdenom
  set C₁ : ℝ := 3 + 4 * γ ^ 2 * μ ^ 2
  set C₂ : ℝ := (8 * γ ^ 2 * μ ^ 2 + 2 * A') * γ ^ 2 * μ ^ 2
  set C₃ : ℝ := 8 * γ ^ 2 * μ ^ 2 + 2 * A' + 2
  have hC₁ : 0 < C₁ := by dsimp only [C₁]; positivity
  have hC₂ : 0 < C₂ + 1 := by dsimp only [C₂]; positivity
  have hC₃ : 0 < C₃ := by dsimp only [C₃]; positivity
  have hV_upper : ∀ k ≥ 1, V (k + 1) ≤
      C₁ * metricNorm S (x (k + 1) - xStar) ^ 2 +
      (C₂ + 1) * metricNorm S (x k - x (k - 1)) ^ 2 +
      C₃ * metricNorm S (y k - x k) ^ 2 := by
    intro k hk
    have hprev_k : seqPrev xPrev₀ x k = x (k - 1) := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl
    have hstep_sq : metricNorm S (x (k + 1) - x k) ^ 2 ≤
        2 * metricNorm S (y k - x k) ^ 2 +
          2 * γ ^ 2 * μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2 := by
      have hdiff : x (k + 1) - x k =
          (y k - x k) + (-γ) • metricInv hS (B (x k) - B (x (k - 1))) := by
        have hx_next := (hseq k).2.1
        rw [hprev_k] at hx_next
        rw [hx_next, map_sub, smul_sub]
        module
      have h1 := metricNorm_add_sq_le_two hS
        (y k - x k) ((-γ) • metricInv hS (B (x k) - B (x (k - 1))))
      rw [metricNorm_smul S (-γ), abs_neg, abs_of_pos hγ, metricNorm_apply_metricInv] at h1
      have hB_sq : (γ * metricNorm (metricInv hS) (B (x k) - B (x (k - 1)))) ^ 2 ≤
          γ ^ 2 * μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2 := by
        have hp := pow_le_pow_left₀ (metricNorm_nonneg _ _)
          (hThree.lipschitz_B (x k) (x (k - 1))) 2
        rw [mul_pow] at hp ⊢
        calc γ ^ 2 * metricNorm (metricInv hS) (B (x k) - B (x (k - 1))) ^ 2
            ≤ γ ^ 2 * (μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2) :=
              mul_le_mul_of_nonneg_left hp (sq_nonneg γ)
          _ = γ ^ 2 * μ ^ 2 * metricNorm S (x k - x (k - 1)) ^ 2 := by ring
      rw [hdiff]
      linarith
    have hshift_sq : metricNorm S
        ((x (k + 1) + γ • metricInv hS (B (x k))) - (γ • metricInv hS (B xStar) + xStar)) ^ 2 ≤
        (2 + 4 * γ ^ 2 * μ ^ 2) * metricNorm S (x (k + 1) - xStar) ^ 2 +
          4 * γ ^ 2 * μ ^ 2 * metricNorm S (x (k + 1) - x k) ^ 2 := by
      have heq : (x (k + 1) + γ • metricInv hS (B (x k))) -
          (γ • metricInv hS (B xStar) + xStar) =
          (x (k + 1) - xStar) + γ • metricInv hS (B (x k) - B xStar) := by
        rw [map_sub, smul_sub]; abel
      have h1 := metricNorm_add_sq_le_two hS
        (x (k + 1) - xStar) (γ • metricInv hS (B (x k) - B xStar))
      rw [metricNorm_smul, abs_of_pos hγ, metricNorm_apply_metricInv] at h1
      have hB_sq : (γ * metricNorm (metricInv hS) (B (x k) - B xStar)) ^ 2 ≤
          γ ^ 2 * μ ^ 2 * metricNorm S (x k - xStar) ^ 2 := by
        have hp := pow_le_pow_left₀ (metricNorm_nonneg _ _) (hThree.lipschitz_B (x k) xStar) 2
        rw [mul_pow] at hp ⊢
        calc γ ^ 2 * metricNorm (metricInv hS) (B (x k) - B xStar) ^ 2
            ≤ γ ^ 2 * (μ ^ 2 * metricNorm S (x k - xStar) ^ 2) :=
              mul_le_mul_of_nonneg_left hp (sq_nonneg γ)
          _ = γ ^ 2 * μ ^ 2 * metricNorm S (x k - xStar) ^ 2 := by ring
      have hxk_sq : metricNorm S (x k - xStar) ^ 2 ≤
          2 * metricNorm S (x (k + 1) - xStar) ^ 2 +
            2 * metricNorm S (x (k + 1) - x k) ^ 2 := by
        have hsp : x k - xStar = (x (k + 1) - xStar) + (-(x (k + 1) - x k)) := by abel
        have h2 := metricNorm_add_sq_le_two hS (x (k + 1) - xStar) (-(x (k + 1) - x k))
        rw [metricNorm_neg] at h2
        rwa [hsp]
      have hmul := mul_le_mul_of_nonneg_left hxk_sq (by positivity : 0 ≤ 2 * γ ^ 2 * μ ^ 2)
      rw [heq]
      linarith
    have hu_bd : 2 * ⟪u (k + 1), x (k + 1) - xStar⟫_ℝ ≤
        1 * metricNorm S (y k - x k) ^ 2 + 1 * metricNorm S (x (k + 1) - xStar) ^ 2 := by
      have huk1 : metricNorm (metricInv hS) (u (k + 1)) ≤ metricNorm S (y k - x k) := by
        rw [(hseq k).2.2]
        exact (hM.lipschitz_kernel k (y k) (x k)).trans
          (mul_le_of_le_one_left (metricNorm_nonneg S _) (hM.L_lt_one k).le)
      have hcs := (le_abs_self ⟪u (k + 1), x (k + 1) - xStar⟫_ℝ).trans
        (abs_inner_le_metricNormInv hS (u (k + 1)) (x (k + 1) - xStar))
      have h1 : metricNorm (metricInv hS) (u (k + 1)) * metricNorm S (x (k + 1) - xStar) ≤
          metricNorm S (y k - x k) * metricNorm S (x (k + 1) - xStar) :=
        mul_le_mul_of_nonneg_right huk1 (metricNorm_nonneg S _)
      have hsq : 0 ≤ (metricNorm S (y k - x k) - metricNorm S (x (k + 1) - xStar)) ^ 2 :=
        sq_nonneg _
      linarith [show (metricNorm S (y k - x k) - metricNorm S (x (k + 1) - xStar)) ^ 2 =
        metricNorm S (y k - x k) ^ 2 + metricNorm S (x (k + 1) - xStar) ^ 2 -
          2 * (metricNorm S (y k - x k) * metricNorm S (x (k + 1) - xStar)) by ring]
    have hL_bd : L k * metricNorm S (y k - x k) ^ 2 ≤ 1 * metricNorm S (y k - x k) ^ 2 :=
      mul_le_mul_of_nonneg_right (hM.L_lt_one k).le (sq_nonneg _)
    have hstep_mul := mul_le_mul_of_nonneg_left hstep_sq
      (by positivity : 0 ≤ 4 * γ ^ 2 * μ ^ 2 + A')
    have hdx_nn : 0 ≤ metricNorm S (x k - x (k - 1)) ^ 2 := sq_nonneg _
    dsimp only [V, C₁, C₂, C₃]
    rw [orfbsS_apply, Nat.add_sub_cancel, seqPrev_succ]
    dsimp only [A'] at hstep_mul ⊢
    linarith
  -- Step 3: Global contraction rate `t > 0` and `rlinear_of_lyapunov_contraction`
  set t : ℝ := min ((s * γ * ρ) / C₁) (min ((α / 2) / (C₂ + 1)) (ε / C₃))
  have ht : 0 < t := lt_min (div_pos (by positivity) hC₁)
    (lt_min (div_pos (by positivity) hC₂) (div_pos hε hC₃))
  have hstep : ∀ k ≥ 1, (1 + t) * V (k + 1) ≤ V k := by
    intro k hk
    have ht1 : t * C₁ ≤ s * γ * ρ := (le_div_iff₀ hC₁).mp (min_le_left _ _)
    have ht2 : t * (C₂ + 1) ≤ α / 2 :=
      (le_div_iff₀ hC₂).mp ((min_le_right _ _).trans (min_le_left _ _))
    have ht3 : t * C₃ ≤ ε :=
      (le_div_iff₀ hC₃).mp ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := mul_le_mul_of_nonneg_left (hV_upper k hk) ht.le
    have h1 := mul_le_mul_of_nonneg_right ht1 (sq_nonneg (metricNorm S (x (k + 1) - xStar)))
    have h2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg (metricNorm S (x k - x (k - 1))))
    have h3 := mul_le_mul_of_nonneg_right ht3 (sq_nonneg (metricNorm S (y k - x k)))
    have hd := hdesc k hk
    linarith [show (1 + t) * V (k + 1) = V (k + 1) + t * V (k + 1) by ring]
  refine rlinear_of_lyapunov_contraction hS ht hc₁ (fun k hk ↦ ?_) hstep
  have hnn : 0 ≤ c₂ * metricNorm S (x k - x (k - 1)) ^ 2 := mul_nonneg hc₂.le (sq_nonneg _)
  linarith [hS_lower xStar hk]

end Theorem36LinearConvergence

end

end Papers.arxiv_2511_14050
