module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuo Ye, Gennian Ge, "On the Maximum Size of
   Codes Under the Damerau-Levenshtein Metric", arXiv:2507.04806 (v1),
   https://arxiv.org/abs/2507.04806. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2507_04806.BlockCodeBalls

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Upper Bound on Codes Correcting Block-Deletions and Adjacent Block-Transpositions

This module formalizes the MGF / Chernoff run-count tail bound and Theorem V.1
(`\label{thm_upperboundblock}`, lines 781–786 and 815–843) of Zuo Ye and Gennian Ge, "On the
Maximum Size of Codes Under the Damerau-Levenshtein Metric" (`arXiv:2507.04806v1`), under
standard Lean axioms, building on the block error-ball and array-decomposition bounds
(Equation (19)) in `Papers.«arxiv-2507.04806».BlockCodeBalls`.

## Main declarations

- **MGF / Chernoff tail bound on low-run words and Theorem V.1 (`\label{thm_upperboundblock}`)**:
  `blockTailFactor`, `card_wordRunBelow_le_mgf`, `card_lowRunCode_le`,
  `upperboundblock_of_dvd`, `card_image_take_eq_of_isBlockDelTransCode`,
  `blockCode_prefix_truncation_counterexample`, `upperboundblock`.

## Source correspondence

- Section V (`\label{sec_boundblock}`, lines 781–843; see `BlockCodeBalls` for Definition V.1
  and Equation (19)):
  - Auxiliary function $f(q)$ and Theorem V.1 (`\label{thm_upperboundblock}`, lines 781–786):
    `blockTailFactor`, `upperboundblock_of_dvd`, `upperboundblock`.
  - MGF / Chernoff bound on low-run words (lines 815–835): `card_wordRunBelow_le_mgf`,
    `card_lowRunCode_le`.
  - Prefix truncation for $b \nmid n$ (lines 790–795): `card_image_take_eq_of_isBlockDelTransCode`
    and `blockCode_prefix_truncation_counterexample`.
-/

@[expose] public section

open scoped Finset BigOperators List

namespace Papers.arxiv_2507_04806
/-! ### Section 3: MGF / Chernoff Run-Count Tail Bound for $\mathcal{C}_2$ -/

/-- The auxiliary function $f(q)$ defined in Theorem V.1 (`\label{thm_upperboundblock}`). -/
noncomputable def blockTailFactor (q : ℕ) : ℝ :=
  min (1 / (q : ℝ))
    (min (((q : ℝ) - 1) / (2 * (q : ℝ)))
      ((((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 - 3 * (q : ℝ) + 6)) *
        (1 / (q : ℝ) - ((q : ℝ) - 1) * Real.log q / (2 * (q : ℝ) ^ 3))))

/-- Definitional unfolding of `blockTailFactor`. -/
theorem blockTailFactor_def (q : ℕ) :
    blockTailFactor q =
      min (1 / (q : ℝ))
        (min (((q : ℝ) - 1) / (2 * (q : ℝ)))
          ((((q : ℝ) - 1) ^ 2 / ((q : ℝ) ^ 2 - 3 * (q : ℝ) + 6)) *
            (1 / (q : ℝ) - ((q : ℝ) - 1) * Real.log q / (2 * (q : ℝ) ^ 3)))) := rfl

private theorem sum_mgf_wordsOfLength {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (lam : ℝ) :
    ∑ z ∈ wordsOfLength q (m + 1), Real.exp (-lam * ((runCount z : ℝ) - 1)) =
      (q : ℝ) ^ (m + 1) *
        (1 / (q : ℝ) + (1 - 1 / (q : ℝ)) * Real.exp (-lam)) ^ m := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  induction m with
  | zero =>
    have hcard : #(wordsOfLength q 1) = q := by simp
    have hsum :
        ∑ z ∈ wordsOfLength q 1, Real.exp (-lam * ((runCount z : ℝ) - 1)) =
          ∑ _z ∈ wordsOfLength q 1, (1 : ℝ) := by
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hlen : z.length = 1 := mem_wordsOfLength.mp hz
      rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩
      simp
    rw [hsum, Finset.sum_const, hcard, nsmul_eq_mul, mul_one, pow_one, pow_zero, mul_one]
  | succ m ih =>
    have hdecomp :
        wordsOfLength q (m + 2) =
          (Finset.univ : Finset (Fin q)).biUnion fun a ↦
            (wordsOfLength q (m + 1)).image (List.cons a) := rfl
    rw [hdecomp, Finset.sum_biUnion]
    · have hinner :
          ∀ a : Fin q,
            ∑ z ∈ (wordsOfLength q (m + 1)).image (List.cons a),
              Real.exp (-lam * ((runCount z : ℝ) - 1)) =
              ∑ w ∈ wordsOfLength q (m + 1),
                Real.exp (-lam * ((runCount (a :: w) : ℝ) - 1)) := fun a ↦
        Finset.sum_image fun _ _ _ _ h ↦ (List.cons.inj h).2
      simp_rw [hinner]
      rw [Finset.sum_comm]
      have hfiber :
          ∀ w ∈ wordsOfLength q (m + 1),
            ∑ a : Fin q, Real.exp (-lam * ((runCount (a :: w) : ℝ) - 1)) =
              ((q : ℝ) * (1 / (q : ℝ) + (1 - 1 / (q : ℝ)) * Real.exp (-lam))) *
                Real.exp (-lam * ((runCount w : ℝ) - 1)) := by
        intro w hw
        have hw_len : w.length = m + 1 := mem_wordsOfLength.mp hw
        rcases List.exists_cons_of_length_eq_add_one hw_len with ⟨b, u, rfl⟩
        have hterm :
            ∀ a : Fin q,
              Real.exp (-lam * ((runCount (a :: b :: u) : ℝ) - 1)) =
                (if a = b then (1 : ℝ) else Real.exp (-lam)) *
                  Real.exp (-lam * ((runCount (b :: u) : ℝ) - 1)) := by
          intro a
          rw [runCount_cons_cons]
          by_cases hab : a = b
          · simp [hab]
          · simp only [hab, ↓reduceIte, Nat.cast_add, Nat.cast_one]
            have hexp :
                -lam * ((runCount (b :: u) : ℝ) + 1 - 1) =
                  -lam + -lam * ((runCount (b :: u) : ℝ) - 1) := by ring
            rw [hexp, Real.exp_add]
        simp_rw [hterm, ← Finset.sum_mul]
        congr 1
        have hsplit_sum :
            ∑ a : Fin q, (if a = b then (1 : ℝ) else Real.exp (-lam)) =
              1 + ((q : ℝ) - 1) * Real.exp (-lam) := by
          rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
          simp only [Finset.filter_eq', Finset.mem_univ, ↓reduceIte, Finset.card_singleton,
            one_smul, Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ b),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        rw [hsplit_sum]
        field_simp [hq_ne]
      rw [Finset.sum_congr rfl hfiber, ← Finset.mul_sum, ih]
      ring
    · intro a _ b _ hab
      rw [Function.onFun, Finset.disjoint_left]
      intro z hza hzb
      rcases Finset.mem_image.mp hza with ⟨w₁, _, rfl⟩
      rcases Finset.mem_image.mp hzb with ⟨w₂, _, hEq⟩
      exact hab (List.cons.inj hEq).1.symm

/-- MGF / Chernoff upper bound on the number of words of length $m + 1$ over $\Sigma_q$ with at
most $r_0$ runs:
$|\{\mathbf{z} \in \Sigma_q^{m+1} : r(\mathbf{z}) \le r_0\}| \le
q^{m+1} e^{\lambda (r_0 - 1)}
\left(\frac{1}{q} + \left(1 - \frac{1}{q}\right) e^{-\lambda}\right)^m$
for every $\lambda \ge 0$. -/
theorem card_wordRunBelow_le_mgf {q : ℕ} (hq : 2 ≤ q) (m : ℕ) (r0 : ℝ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    (((wordsOfLength q (m + 1)).filter (fun z ↦ (runCount z : ℝ) ≤ r0)).card : ℝ) ≤
      (q : ℝ) ^ (m + 1) * Real.exp (lam * (r0 - 1)) *
        (1 / (q : ℝ) + (1 - 1 / (q : ℝ)) * Real.exp (-lam)) ^ m := by
  let S := (wordsOfLength q (m + 1)).filter (fun z ↦ (runCount z : ℝ) ≤ r0)
  have h1 :
      (S.card : ℝ) ≤
        ∑ z ∈ S, Real.exp (lam * (r0 - 1)) * Real.exp (-lam * ((runCount z : ℝ) - 1)) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    have hzr : (runCount z : ℝ) ≤ r0 := (Finset.mem_filter.mp hz).2
    rw [Nat.cast_one, ← Real.exp_add]
    have harg : 0 ≤ lam * (r0 - 1) + -lam * ((runCount z : ℝ) - 1) := by nlinarith
    exact Real.one_le_exp harg
  have h2 :
      ∑ z ∈ S, Real.exp (lam * (r0 - 1)) * Real.exp (-lam * ((runCount z : ℝ) - 1)) ≤
        ∑ z ∈ wordsOfLength q (m + 1),
          Real.exp (lam * (r0 - 1)) * Real.exp (-lam * ((runCount z : ℝ) - 1)) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ ↦ ?_
    positivity
  conv_rhs at h2 => rw [← Finset.mul_sum, sum_mgf_wordsOfLength hq m lam]
  linarith [h1.trans h2]

private theorem log_mgf_quad_bound {q : ℕ} (hq : 2 ≤ q) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1 / 5) :
    Real.log (1 / (q : ℝ) + (1 - 1 / (q : ℝ)) * Real.exp (-lam)) +
      (1 - 1 / (q : ℝ)) * lam ≤ 1 / ((q : ℝ) - 1) * lam ^ 2 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  let p : ℝ := 1 - 1 / (q : ℝ)
  have hp_pos : 0 < p := by
    dsimp only [p]
    rw [sub_pos, div_lt_one hq_pos]
    linarith
  have hp_ge_half : 1 / 2 ≤ p := by
    dsimp only [p]
    rw [le_sub_comm, div_le_iff₀ hq_pos]
    linarith
  have hp_lt_one : p < 1 := by
    dsimp only [p]
    linarith [div_pos one_pos hq_pos]
  let g : ℝ → ℝ := fun u ↦ 1 - p + p * Real.exp (-u)
  have hg_pos : ∀ u : ℝ, 0 < g u := fun u ↦ by
    dsimp only [g]
    have : 0 < 1 - p := by linarith
    have : 0 < p * Real.exp (-u) := by positivity
    linarith
  have hg_ge : ∀ u : ℝ, 0 ≤ u → u ≤ 1 / 5 → 4 / 5 ≤ g u := by
    intro u _ hu1
    have hexp_ge : 4 / 5 ≤ Real.exp (-u) := by
      have h1 := Real.add_one_le_exp (-u)
      linarith
    dsimp only [g]
    nlinarith
  let φ : ℝ → ℝ := fun u ↦ Real.log (g u) + p * u
  let ψ : ℝ → ℝ := fun u ↦ -p * Real.exp (-u) / g u + p
  let χ : ℝ → ℝ := fun u ↦ 2 / ((q : ℝ) - 1) * u - ψ u
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (ψ u) u := by
    intro u
    have hg_d : HasDerivAt g (-p * Real.exp (-u)) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := hasDerivAt_neg u
      have h2 := (Real.hasDerivAt_exp (-u)).comp u h1
      simpa [g, mul_comm, mul_left_comm, mul_assoc] using (h2.const_mul p).const_add (1 - p)
    have hlog := hg_d.log (ne_of_gt (hg_pos u))
    have hlin := (hasDerivAt_id u).const_mul p
    convert hlog.add hlin using 1
    · ext y; dsimp only [φ, Pi.add_apply, id_eq]
    · dsimp only [ψ]; ring
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (p * (1 - p) * Real.exp (-u) / (g u) ^ 2) u := by
    intro u
    have hg_d : HasDerivAt g (-p * Real.exp (-u)) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := hasDerivAt_neg u
      have h2 := (Real.hasDerivAt_exp (-u)).comp u h1
      simpa [g, mul_comm, mul_left_comm, mul_assoc] using (h2.const_mul p).const_add (1 - p)
    have hnum_d : HasDerivAt (fun x : ℝ ↦ -p * Real.exp (-x)) (p * Real.exp (-u)) u := by
      have h1 : HasDerivAt (fun x : ℝ ↦ -x) (-1) u := hasDerivAt_neg u
      have h2 := (Real.hasDerivAt_exp (-u)).comp u h1
      simpa [mul_comm, mul_left_comm, mul_assoc] using h2.const_mul (-p)
    have hquot := (hnum_d.div hg_d (ne_of_gt (hg_pos u))).add_const p
    convert hquot using 1
    dsimp only [g]
    field_simp [ne_of_gt (hg_pos u)]
    ring
  have hχ_mono : MonotoneOn χ (Set.Icc 0 (1 / 5)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 5)) ?_ ?_ ?_
    · intro u _
      exact (((continuous_const.mul continuous_id).sub
        (((continuous_const.mul (Real.continuous_exp.comp continuous_neg)).div
          (continuous_const.add (continuous_const.mul (Real.continuous_exp.comp continuous_neg)))
          (fun x ↦ ne_of_gt (hg_pos x))).add continuous_const))).continuousWithinAt
    · intro u _
      exact (((hasDerivAt_id u).const_mul (2 / ((q : ℝ) - 1))).sub
        (hψ_deriv u)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hd : HasDerivAt χ
          (2 / ((q : ℝ) - 1) - p * (1 - p) * Real.exp (-u) / (g u) ^ 2) u := by
        convert ((hasDerivAt_id u).const_mul (2 / ((q : ℝ) - 1))).sub (hψ_deriv u) using 1
        · ext y; dsimp only [χ, Pi.sub_apply, id_eq]
        · ring
      rw [hd.deriv, sub_nonneg]
      have hexp_le1 : Real.exp (-u) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith [hu.1]
      have hg_lo : 4 / 5 ≤ g u := hg_ge u (le_of_lt hu.1) (le_of_lt hu.2)
      have hg2_lo : 16 / 25 ≤ (g u) ^ 2 := by nlinarith
      have hnum_le : p * (1 - p) * Real.exp (-u) ≤ p * (1 - p) := by
        have : 0 ≤ p * (1 - p) := by nlinarith
        nlinarith
      have hp1p : p * (1 - p) = ((q : ℝ) - 1) / (q : ℝ) ^ 2 := by
        dsimp only [p]
        field_simp [ne_of_gt hq_pos]
        ring
      have hpoly : 25 * ((q : ℝ) - 1) * ((q : ℝ) - 1) ≤ 2 * (16 * (q : ℝ) ^ 2) := by
        nlinarith
      calc
        p * (1 - p) * Real.exp (-u) / (g u) ^ 2
          ≤ (p * (1 - p)) / (16 / 25) := div_le_div₀ (by nlinarith) hnum_le (by positivity) hg2_lo
        _ = 25 * ((q : ℝ) - 1) / (16 * (q : ℝ) ^ 2) := by rw [hp1p]; ring
        _ ≤ 2 / ((q : ℝ) - 1) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          exact hpoly
  have hψ_le : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 5), ψ u ≤ 2 / ((q : ℝ) - 1) * u := by
    intro u hu
    have h0 := hχ_mono ⟨le_rfl, by norm_num⟩ hu hu.1
    have hχ0 : χ 0 = 0 := by simp [χ, ψ, g]
    linarith [show χ u = 2 / ((q : ℝ) - 1) * u - ψ u from rfl]
  let ω : ℝ → ℝ := fun u ↦ 1 / ((q : ℝ) - 1) * u ^ 2 - φ u
  have hω_mono : MonotoneOn ω (Set.Icc 0 (1 / 5)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 5)) ?_ ?_ ?_
    · intro u _
      have hg_cont : Continuous g :=
        continuous_const.add (continuous_const.mul (Real.continuous_exp.comp continuous_neg))
      exact (((continuous_const.mul (continuous_pow 2)).sub
        ((hg_cont.log fun x ↦ ne_of_gt (hg_pos x)).add
          (continuous_const.mul continuous_id)))).continuousWithinAt
    · intro u _
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 / ((q : ℝ) - 1) * x ^ 2)
          (2 / ((q : ℝ) - 1) * u) u := by
        convert ((hasDerivAt_pow 2 u).const_mul (1 / ((q : ℝ) - 1))) using 1
        field_simp [ne_of_gt hq1_pos]; ring
      exact (hd1.sub (hφ_deriv u)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 / ((q : ℝ) - 1) * x ^ 2)
          (2 / ((q : ℝ) - 1) * u) u := by
        convert ((hasDerivAt_pow 2 u).const_mul (1 / ((q : ℝ) - 1))) using 1
        field_simp [ne_of_gt hq1_pos]; ring
      have hd : HasDerivAt ω (2 / ((q : ℝ) - 1) * u - ψ u) u := by
        convert hd1.sub (hφ_deriv u) using 1
      rw [hd.deriv, sub_nonneg]
      exact hψ_le u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  have hω_ge := hω_mono ⟨le_rfl, by norm_num⟩ ⟨hlam0, hlam1⟩ hlam0
  have hω0 : ω 0 = 0 := by simp [ω, φ, g]
  have hres : φ lam ≤ 1 / ((q : ℝ) - 1) * lam ^ 2 := by
    dsimp only [ω] at hω_ge
    linarith
  simpa [φ, g, p, one_div] using hres

private theorem tendsto_sqrt_log_div_atTop (c : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (c * Real.log n / (n : ℝ))) Filter.atTop (nhds 0) := by
  have h1 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (nhds 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h2 : Filter.Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ)) Filter.atTop (nhds 0) :=
    h1.comp tendsto_natCast_atTop_atTop
  have h3 : Filter.Tendsto (fun n : ℕ ↦ c * (Real.log n / (n : ℝ))) Filter.atTop (nhds 0) := by
    simpa using h2.const_mul c
  have h4 : Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (c * Real.log n / (n : ℝ)))
      Filter.atTop (nhds (Real.sqrt 0)) := by
    have heq : (fun n : ℕ ↦ Real.sqrt (c * Real.log n / (n : ℝ))) =
        Real.sqrt ∘ (fun n : ℕ ↦ c * (Real.log n / (n : ℝ))) := by
      funext n; dsimp [Function.comp_def]; ring_nf
    rw [heq]
    exact (Real.continuous_sqrt.tendsto 0).comp h3
  simpa using h4

private theorem eventually_le_of_tendsto_nhds {f : ℕ → ℝ} {L b : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds L)) (hb : L < b) :
    ∀ᶠ n : ℕ in Filter.atTop, f n ≤ b := by
  filter_upwards [(Metric.tendsto_nhds.mp hf) (b - L) (by linarith)] with n hn
  rw [Real.dist_eq, abs_lt] at hn
  linarith

private theorem eventually_ge_of_tendsto_nhds {f : ℕ → ℝ} {L a : ℝ}
    (hf : Filter.Tendsto f Filter.atTop (nhds L)) (ha : a < L) :
    ∀ᶠ n : ℕ in Filter.atTop, a ≤ f n := by
  filter_upwards [(Metric.tendsto_nhds.mp hf) (L - a) (by linarith)] with n hn
  rw [Real.dist_eq, abs_lt] at hn
  linarith

/-- Chernoff / MGF upper bound on $|\mathcal{C}_2|$ when $b \mid n$: for sufficiently large $n$
divisible by $b$, the set $\mathcal{C}_2 = \{\mathbf{x} \in \Sigma_q^n : \forall i,
r(A(\mathbf{x})_i) \le r_0\}$ with $r_0 = (1 - 1/q - \epsilon)(n/b - 1) + 2s + 1$ and
$\epsilon = \sqrt{\frac{4(s+t+1)\ln n}{n \ln q}}$ satisfies
$|\mathcal{C}_2| \le \frac{(1.21)^{(s+t+1)b} q^n}{n^{s+t+1}}$. -/
theorem card_lowRunCode_le {q s t b : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (ht : 1 ≤ t) (hb : 1 ≤ b) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, b ∣ n →
      let eps := Real.sqrt (4 * ((s + t + 1 : ℕ) : ℝ) * Real.log n / ((n : ℝ) * Real.log q))
      let r0 := (1 - 1 / (q : ℝ) - eps) * ((n / b - 1 : ℕ) : ℝ) + 2 * (s : ℝ) + 1
      ∀ C₂ : Finset (List (Fin q)),
        (∀ x ∈ C₂, x.length = n) →
        (∀ x ∈ C₂, ∀ i : Fin b, (runCount (wordToRows b (n / b) x i) : ℝ) ≤ r0) →
        (C₂.card : ℝ) ≤
          (1.21 : ℝ) ^ ((s + t + 1) * b) * (q : ℝ) ^ n / (n : ℝ) ^ (s + t + 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  let c : ℝ := 4 * ((s + t + 1 : ℕ) : ℝ) / Real.log q
  have hc_pos : 0 < c := by positivity
  have heps_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (c * Real.log n / (n : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_sqrt_log_div_atTop c
  have hrem_tendsto :
      Filter.Tendsto (fun n : ℕ ↦
        ((b : ℝ) * (q : ℝ) + 2 * (b : ℝ) * (s : ℝ) * (q : ℝ)) *
          Real.sqrt (c * Real.log n / (n : ℝ)))
        Filter.atTop (nhds 0) := by
    simpa using heps_tendsto.const_mul ((b : ℝ) * (q : ℝ) + 2 * (b : ℝ) * (s : ℝ) * (q : ℝ))
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop,
      Real.sqrt (c * Real.log n / (n : ℝ)) ≤ 2 / (5 * ((q : ℝ) - 1)) :=
    eventually_le_of_tendsto_nhds heps_tendsto (by positivity)
  have hev2 : ∀ᶠ n : ℕ in Filter.atTop,
      ((b : ℝ) * (q : ℝ) + 2 * (b : ℝ) * (s : ℝ) * (q : ℝ)) *
        Real.sqrt (c * Real.log n / (n : ℝ)) ≤ 1 / 2 :=
    eventually_le_of_tendsto_nhds hrem_tendsto (by norm_num)
  rcases Filter.eventually_atTop.mp (hev1.and hev2) with ⟨N₁, hN₁⟩
  refine ⟨max N₁ (max (2 * b) 3), fun n hn hdvd ↦ ?_⟩
  dsimp only
  set eps : ℝ := Real.sqrt (4 * ((s + t + 1 : ℕ) : ℝ) * Real.log n / ((n : ℝ) * Real.log q))
  set r0 : ℝ := (1 - 1 / (q : ℝ) - eps) * ((n / b - 1 : ℕ) : ℝ) + 2 * (s : ℝ) + 1
  intro C₂ hC₂_len hC₂_run
  have hn_ge_N₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_ge_2b : 2 * b ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_ge_3 : 3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have heps_eq : eps = Real.sqrt (c * Real.log n / (n : ℝ)) := by
    dsimp only [eps, c]
    congr 1
    ring
  have ⟨heps_le, hrem_le⟩ := hN₁ n hn_ge_N₁
  rw [← heps_eq] at heps_le hrem_le
  have heps_nonneg : 0 ≤ eps := Real.sqrt_nonneg _
  have heps_sq : eps ^ 2 = c * Real.log n / (n : ℝ) := by
    rw [heps_eq, Real.sq_sqrt (by positivity)]
  have hnb_ge2 : 2 ≤ n / b := (Nat.le_div_iff_mul_le hb).mpr (by linarith)
  let m : ℕ := n / b - 1
  have hm_add1 : m + 1 = n / b := Nat.sub_add_cancel (by omega)
  have hbm_add_b : b * (m + 1) = n := by
    rw [hm_add1]
    exact Nat.mul_div_cancel' hdvd
  let S_row := (wordsOfLength q (m + 1)).filter (fun z ↦ (runCount z : ℝ) ≤ r0)
  have hC₂_sub : C₂ ⊆ (Fintype.piFinset fun _ : Fin b ↦ S_row).image (rowsToWord b (m + 1)) := by
    intro x hx
    have hlen_x : x.length = b * (m + 1) := (hC₂_len x hx).trans hbm_add_b.symm
    refine Finset.mem_image.mpr ⟨wordToRows b (m + 1) x, ?_, rowsToWord_wordToRows hlen_x⟩
    rw [Fintype.mem_piFinset]
    intro i
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [mem_wordsOfLength]
      exact length_wordToRows hlen_x i
    · simpa [hm_add1] using hC₂_run x hx i
  have hcard_C₂_nat : C₂.card ≤ S_row.card ^ b := by
    calc
      C₂.card ≤ #((Fintype.piFinset fun _ : Fin b ↦ S_row).image (rowsToWord b (m + 1))) :=
        Finset.card_le_card hC₂_sub
      _ ≤ #(Fintype.piFinset fun _ : Fin b ↦ S_row) := Finset.card_image_le
      _ = S_row.card ^ b := by simp
  let lam : ℝ := ((q : ℝ) - 1) / 2 * eps
  have hlam0 : 0 ≤ lam := by positivity
  have hlam1 : lam ≤ 1 / 5 := by
    dsimp only [lam]
    have : ((q : ℝ) - 1) * eps ≤ 2 / 5 := by
      have h1 := mul_le_mul_of_nonneg_left heps_le (le_of_lt hq1_pos)
      have h2 : ((q : ℝ) - 1) * (2 / (5 * ((q : ℝ) - 1))) = 2 / 5 := by
        field_simp [ne_of_gt hq1_pos]
      linarith
    linarith
  have hrow_mgf := card_wordRunBelow_le_mgf hq m r0 hlam0
  let p : ℝ := 1 - 1 / (q : ℝ)
  have hbase_pos : 0 < 1 / (q : ℝ) + p * Real.exp (-lam) := by
    have : 0 < 1 / (q : ℝ) := by positivity
    have : 0 ≤ p := by
      dsimp only [p]
      rw [sub_nonneg, div_le_one hq_pos]
      linarith
    positivity
  have hsingle_row :
      (S_row.card : ℝ) ≤
        (q : ℝ) ^ (m + 1) *
          Real.exp (-((q : ℝ) - 1) / 4 * (m : ℝ) * eps ^ 2 + 2 * (s : ℝ) * lam) := by
    have hlog_b := log_mgf_quad_bound hq hlam0 hlam1
    have hpow_b :
        (1 / (q : ℝ) + p * Real.exp (-lam)) ^ m ≤
          Real.exp ((m : ℝ) * (-p * lam + 1 / ((q : ℝ) - 1) * lam ^ 2)) := by
      have h1 : 1 / (q : ℝ) + p * Real.exp (-lam) ≤
          Real.exp (-p * lam + 1 / ((q : ℝ) - 1) * lam ^ 2) := by
        rw [← Real.log_le_iff_le_exp hbase_pos]
        dsimp only [p] at hlog_b ⊢
        linarith
      calc
        (1 / (q : ℝ) + p * Real.exp (-lam)) ^ m
          ≤ (Real.exp (-p * lam + 1 / ((q : ℝ) - 1) * lam ^ 2)) ^ m :=
            pow_le_pow_left₀ (le_of_lt hbase_pos) h1 m
        _ = Real.exp ((m : ℝ) * (-p * lam + 1 / ((q : ℝ) - 1) * lam ^ 2)) := by
            rw [← Real.exp_nat_mul]
    calc
      (S_row.card : ℝ) ≤
          (q : ℝ) ^ (m + 1) * Real.exp (lam * (r0 - 1)) *
            (1 / (q : ℝ) + p * Real.exp (-lam)) ^ m := by
        simpa [S_row, p] using hrow_mgf
      _ ≤ (q : ℝ) ^ (m + 1) * Real.exp (lam * (r0 - 1)) *
            Real.exp ((m : ℝ) * (-p * lam + 1 / ((q : ℝ) - 1) * lam ^ 2)) := by
        gcongr
      _ = (q : ℝ) ^ (m + 1) *
            Real.exp (lam * (r0 - 1) +
              (m : ℝ) * (-p * lam + 1 / ((q : ℝ) - 1) * lam ^ 2)) := by
        rw [mul_assoc, ← Real.exp_add]
      _ ≤ (q : ℝ) ^ (m + 1) *
            Real.exp (-((q : ℝ) - 1) / 4 * (m : ℝ) * eps ^ 2 + 2 * (s : ℝ) * lam) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hr0_eq : r0 - 1 = (p - eps) * (m : ℝ) + 2 * (s : ℝ) := by
          dsimp only [p, m]
          linarith
        rw [hr0_eq]
        dsimp only [lam]
        field_simp [ne_of_gt hq1_pos]
        ring_nf
        exact le_rfl
  have hreal_C₂ : (C₂.card : ℝ) ≤ (S_row.card : ℝ) ^ b := by exact_mod_cast hcard_C₂_nat
  have hpow_C₂ :
      (S_row.card : ℝ) ^ b ≤
        (q : ℝ) ^ n *
          Real.exp ((b : ℝ) *
            (-((q : ℝ) - 1) / 4 * (m : ℝ) * eps ^ 2 + 2 * (s : ℝ) * lam)) := by
    calc
      (S_row.card : ℝ) ^ b
        ≤ ((q : ℝ) ^ (m + 1) *
            Real.exp (-((q : ℝ) - 1) / 4 * (m : ℝ) * eps ^ 2 + 2 * (s : ℝ) * lam)) ^ b :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hsingle_row b
      _ = ((q : ℝ) ^ (m + 1)) ^ b *
            (Real.exp (-((q : ℝ) - 1) / 4 * (m : ℝ) * eps ^ 2 + 2 * (s : ℝ) * lam)) ^ b :=
          mul_pow _ _ b
      _ = (q : ℝ) ^ n *
            Real.exp ((b : ℝ) *
              (-((q : ℝ) - 1) / 4 * (m : ℝ) * eps ^ 2 + 2 * (s : ℝ) * lam)) := by
          rw [← pow_mul, Nat.mul_comm (m + 1) b, hbm_add_b, ← Real.exp_nat_mul]
  have hexp_bound :
      (b : ℝ) * (-((q : ℝ) - 1) / 4 * (m : ℝ) * eps ^ 2 + 2 * (s : ℝ) * lam) ≤
        -((s + t + 1 : ℕ) : ℝ) * Real.log n + 1 / 2 := by
    have hbm_eq : (b : ℝ) * (m : ℝ) = (n : ℝ) - (b : ℝ) := by
      have hm_nat : b * m + b = n := by
        have : b * m + b = b * (m + 1) := (Nat.mul_succ b m).symm
        omega
      have hm_real : (b : ℝ) * (m : ℝ) + (b : ℝ) = (n : ℝ) := by exact_mod_cast hm_nat
      linarith
    have hlog_le : Real.log q ≤ (q : ℝ) - 1 := Real.log_le_sub_one_of_pos hq_pos
    have hratio : 1 ≤ ((q : ℝ) - 1) / Real.log q := by
      rw [le_div_iff₀ hlogq_pos]
      linarith
    have hmain_term :
        ((s + t + 1 : ℕ) : ℝ) * Real.log n ≤
          ((q : ℝ) - 1) / 4 * (n : ℝ) * eps ^ 2 := by
      have hcalc :
          ((q : ℝ) - 1) / 4 * (n : ℝ) * eps ^ 2 =
            (((q : ℝ) - 1) / Real.log q) * (((s + t + 1 : ℕ) : ℝ) * Real.log n) := by
        rw [heps_sq]
        dsimp only [c]
        field_simp [ne_of_gt hn_pos, ne_of_gt hlogq_pos]
      rw [hcalc]
      have hnonneg_rhs : 0 ≤ ((s + t + 1 : ℕ) : ℝ) * Real.log n := by positivity
      exact le_mul_of_one_le_left hnonneg_rhs hratio
    have hrem_term :
        ((q : ℝ) - 1) / 4 * (b : ℝ) * eps ^ 2 + 2 * (b : ℝ) * (s : ℝ) * lam ≤ 1 / 2 := by
      have heps_le1 : eps ≤ 1 := by
        have : 2 / (5 * ((q : ℝ) - 1)) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith
        linarith
      have heps_sq_le : eps ^ 2 ≤ eps := by
        calc
          eps ^ 2 = eps * eps := sq eps
          _ ≤ eps * 1 := mul_le_mul_of_nonneg_left heps_le1 heps_nonneg
          _ = eps := mul_one eps
      have h1 : ((q : ℝ) - 1) / 4 * (b : ℝ) * eps ^ 2 ≤ (b : ℝ) * (q : ℝ) * eps := by
        have hq_fac : ((q : ℝ) - 1) / 4 ≤ (q : ℝ) := by linarith
        calc
          ((q : ℝ) - 1) / 4 * (b : ℝ) * eps ^ 2
            = (((q : ℝ) - 1) / 4) * ((b : ℝ) * eps ^ 2) := by ring
          _ ≤ (q : ℝ) * ((b : ℝ) * eps) := by
              refine mul_le_mul hq_fac ?_ (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left heps_sq_le (by positivity)
          _ = (b : ℝ) * (q : ℝ) * eps := by ring
      have h2 : 2 * (b : ℝ) * (s : ℝ) * lam ≤ 2 * (b : ℝ) * (s : ℝ) * (q : ℝ) * eps := by
        dsimp only [lam]
        have hq_fac : ((q : ℝ) - 1) / 2 ≤ (q : ℝ) := by linarith
        calc
          2 * (b : ℝ) * (s : ℝ) * (((q : ℝ) - 1) / 2 * eps)
            = (2 * (b : ℝ) * (s : ℝ) * eps) * (((q : ℝ) - 1) / 2) := by ring
          _ ≤ (2 * (b : ℝ) * (s : ℝ) * eps) * (q : ℝ) :=
              mul_le_mul_of_nonneg_left hq_fac (by positivity)
          _ = 2 * (b : ℝ) * (s : ℝ) * (q : ℝ) * eps := by ring
      linarith
    have hexp_rewrite :
        (b : ℝ) * (-((q : ℝ) - 1) / 4 * (m : ℝ) * eps ^ 2 + 2 * (s : ℝ) * lam) =
          -(((q : ℝ) - 1) / 4 * (n : ℝ) * eps ^ 2) +
            (((q : ℝ) - 1) / 4 * (b : ℝ) * eps ^ 2 + 2 * (b : ℝ) * (s : ℝ) * lam) := by
      calc
        (b : ℝ) * (-((q : ℝ) - 1) / 4 * (m : ℝ) * eps ^ 2 + 2 * (s : ℝ) * lam)
          = -((q : ℝ) - 1) / 4 * ((b : ℝ) * (m : ℝ)) * eps ^ 2 +
              2 * (b : ℝ) * (s : ℝ) * lam := by ring
        _ = -((q : ℝ) - 1) / 4 * ((n : ℝ) - (b : ℝ)) * eps ^ 2 +
              2 * (b : ℝ) * (s : ℝ) * lam := by rw [hbm_eq]
        _ = -(((q : ℝ) - 1) / 4 * (n : ℝ) * eps ^ 2) +
              (((q : ℝ) - 1) / 4 * (b : ℝ) * eps ^ 2 + 2 * (b : ℝ) * (s : ℝ) * lam) := by ring
    linarith
  have hexp_final :
      Real.exp ((b : ℝ) * (-((q : ℝ) - 1) / 4 * (m : ℝ) * eps ^ 2 + 2 * (s : ℝ) * lam)) ≤
        (1.21 : ℝ) ^ ((s + t + 1) * b) / (n : ℝ) ^ (s + t + 1) := by
    have h1 :
        Real.exp ((b : ℝ) * (-((q : ℝ) - 1) / 4 * (m : ℝ) * eps ^ 2 + 2 * (s : ℝ) * lam)) ≤
          Real.exp (1 / 2) / (n : ℝ) ^ (s + t + 1) := by
      calc
        Real.exp ((b : ℝ) * (-((q : ℝ) - 1) / 4 * (m : ℝ) * eps ^ 2 + 2 * (s : ℝ) * lam))
          ≤ Real.exp (-((s + t + 1 : ℕ) : ℝ) * Real.log n + 1 / 2) :=
              Real.exp_le_exp.mpr hexp_bound
        _ = Real.exp (1 / 2) * Real.exp (-(((s + t + 1 : ℕ) : ℝ) * Real.log n)) := by
          rw [← Real.exp_add]; ring_nf
        _ = Real.exp (1 / 2) * (Real.exp (((s + t + 1 : ℕ) : ℝ) * Real.log n))⁻¹ := by
          rw [Real.exp_neg]
        _ = Real.exp (1 / 2) / (n : ℝ) ^ (s + t + 1) := by
          rw [Real.exp_nat_mul, Real.exp_log hn_pos, ← div_eq_mul_inv]
    have he_le : Real.exp (1 / 2) ≤ (1.21 : ℝ) ^ ((s + t + 1) * b) := by
      have he_eighth : Real.exp (1 / 8) ≤ 8 / 7 := by
        have hneg : (7 : ℝ) / 8 ≤ Real.exp (-(1 / 8 : ℝ)) := by
          linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
        rw [Real.exp_neg] at hneg
        have hpos : (0 : ℝ) < Real.exp (1 / 8) := Real.exp_pos _
        rw [le_inv_comm₀ (by norm_num) hpos] at hneg
        linarith
      have he_half : Real.exp (1 / 2) ≤ (1.21 : ℝ) ^ 3 := by
        have hpow4 : Real.exp (1 / 2) = (Real.exp (1 / 8)) ^ 4 := by
          rw [← Real.exp_nat_mul]
          norm_num
        rw [hpow4]
        calc
          (Real.exp (1 / 8)) ^ 4 ≤ (8 / 7 : ℝ) ^ 4 :=
            pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he_eighth 4
          _ ≤ (1.21 : ℝ) ^ 3 := by norm_num
      have hexp_ge3 : 3 ≤ (s + t + 1) * b := by
        have : 3 ≤ s + t + 1 := by omega
        nlinarith
      exact he_half.trans (pow_le_pow_right₀ (by norm_num) hexp_ge3)
    exact h1.trans (div_le_div_of_nonneg_right he_le (by positivity))
  calc
    (C₂.card : ℝ) ≤ (S_row.card : ℝ) ^ b := hreal_C₂
    _ ≤ (q : ℝ) ^ n *
          Real.exp ((b : ℝ) * (-((q : ℝ) - 1) / 4 * (m : ℝ) * eps ^ 2 + 2 * (s : ℝ) * lam)) :=
        hpow_C₂
    _ ≤ (q : ℝ) ^ n * ((1.21 : ℝ) ^ ((s + t + 1) * b) / (n : ℝ) ^ (s + t + 1)) := by
        gcongr
    _ = (1.21 : ℝ) ^ ((s + t + 1) * b) * (q : ℝ) ^ n / (n : ℝ) ^ (s + t + 1) := by
        ring

/-! ### Section 4: Divisibility Reduction and Theorem V.1 (`\label{thm_upperboundblock}`) -/

/-- Theorem V.1 (`\label{thm_upperboundblock}`) in the case $b \mid n$: for sufficiently large $n$
divisible by $b$, any $(s, t, b)$-block-deletion-transposition correcting code
$\mathcal{C} \subseteq \Sigma_q^n$ satisfies
$|\mathcal{C}| \le \left(\frac{(2s)^s (4t)^t (bq)^{s+t}}{\mu q^{sb}(q-1)^{s+t}} +
\frac{(1.21)^{(s+t+1)b}}{n}\right) \frac{q^n}{n^{s+t}}$. -/
theorem upperboundblock_of_dvd {q s t b : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (ht : 1 ≤ t) (hb : 1 ≤ b)
    {μ : ℝ} (hμ0 : 0 < μ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, b ∣ n →
      let eps := Real.sqrt (4 * ((s + t + 1 : ℕ) : ℝ) * Real.log n / ((n : ℝ) * Real.log q))
      (1 - eps * (q : ℝ) / ((q : ℝ) - 1)) ^ (s + t) * (1 - (b : ℝ) / (n : ℝ)) ^ (s + t) ≥ μ →
      ∀ C : Finset (List (Fin q)),
        (∀ x ∈ C, x.length = n) →
        IsBlockDelTransCode s t b C →
        (C.card : ℝ) ≤
          (((2 * s : ℕ) : ℝ) ^ s * ((4 * t : ℕ) : ℝ) ^ t * ((b * q : ℕ) : ℝ) ^ (s + t) /
            (μ * (q : ℝ) ^ (s * b) * ((q : ℝ) - 1) ^ (s + t)) +
            (1.21 : ℝ) ^ ((s + t + 1) * b) / (n : ℝ)) *
            ((q : ℝ) ^ n / (n : ℝ) ^ (s + t)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  rcases card_lowRunCode_le hq hs ht hb with ⟨N_low, hN_low⟩
  let c : ℝ := 4 * ((s + t + 1 : ℕ) : ℝ) / Real.log q
  have hc_pos : 0 < c := by positivity
  have heps_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ Real.sqrt (c * Real.log n / (n : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_sqrt_log_div_atTop c
  have hev_eps : ∀ᶠ n : ℕ in Filter.atTop,
      Real.sqrt (c * Real.log n / (n : ℝ)) ≤ 1 / (4 * (q : ℝ)) :=
    eventually_le_of_tendsto_nhds heps_tendsto (by positivity)
  rcases Filter.eventually_atTop.mp hev_eps with ⟨N_eps, hN_eps⟩
  let N_lin : ℕ := b * (32 * s + 64 * t + 22)
  refine ⟨max N_low (max N_eps N_lin), fun n hn hdvd ↦ ?_⟩
  dsimp only
  set eps : ℝ := Real.sqrt (4 * ((s + t + 1 : ℕ) : ℝ) * Real.log n / ((n : ℝ) * Real.log q))
  intro hμ_cond C hC_len hC_code
  have hn_low : N_low ≤ n := le_trans (le_max_left _ _) hn
  have hn_eps : N_eps ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_lin : N_lin ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := by
      have : 1 ≤ b * (32 * s + 64 * t + 22) := by nlinarith
      omega
    positivity
  have heps_eq : eps = Real.sqrt (c * Real.log n / (n : ℝ)) := by
    dsimp only [eps, c]
    congr 1
    ring
  have heps_le : eps ≤ 1 / (4 * (q : ℝ)) := by
    rw [heps_eq]
    exact hN_eps n hn_eps
  have heps_nonneg : 0 ≤ eps := Real.sqrt_nonneg _
  let k : ℕ := n / b
  have hbk : b * k = n := Nat.mul_div_cancel' hdvd
  have hk_ge : 32 * s + 64 * t + 22 ≤ k := by
    have : b * (32 * s + 64 * t + 22) ≤ b * k := by omega
    exact Nat.le_of_mul_le_mul_left this hb
  let m : ℕ := k - 1
  have hm_add1 : m + 1 = k := Nat.sub_add_cancel (by omega)
  let r0 : ℝ := (1 - 1 / (q : ℝ) - eps) * (m : ℝ) + 2 * (s : ℝ) + 1
  let C₁ : Finset (List (Fin q)) :=
    C.filter (fun x ↦ ∃ i : Fin b, r0 < (runCount (wordToRows b k x i) : ℝ))
  let C₂ : Finset (List (Fin q)) :=
    C.filter (fun x ↦ ¬∃ i : Fin b, r0 < (runCount (wordToRows b k x i) : ℝ))
  have hcard_split : C.card = C₁.card + C₂.card := by
    have hunion : C₁ ∪ C₂ = C := by
      ext x
      simp only [C₁, C₂, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint C₁ C₂ := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hC₂_bound :
      (C₂.card : ℝ) ≤
        (1.21 : ℝ) ^ ((s + t + 1) * b) * (q : ℝ) ^ n / (n : ℝ) ^ (s + t + 1) := by
    refine hN_low n hn_low hdvd C₂
      (fun x hx ↦ hC_len x (Finset.mem_filter.mp hx).1)
      (fun x hx i ↦ ?_)
    have hnot := (Finset.mem_filter.mp hx).2
    push Not at hnot
    exact hnot i
  have hp_lo : 1 / 4 ≤ 1 - 1 / (q : ℝ) - eps := by
    have h1q : 1 / (q : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hq_pos (by norm_num)]
      linarith
    have h4q : 1 / (4 * (q : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hm_ge : (4 * (8 * s + 16 * t + 5) : ℝ) ≤ (m : ℝ) := by
    have : 4 * (8 * s + 16 * t + 5) ≤ m := by
      dsimp only [m]
      omega
    exact_mod_cast this
  have hpm_ge : (8 * (s : ℝ) + 16 * (t : ℝ) + 5) ≤ (1 - 1 / (q : ℝ) - eps) * (m : ℝ) := by
    nlinarith
  have hr0_ge : (10 * (s : ℝ) + 16 * (t : ℝ) + 5) ≤ r0 := by
    dsimp only [r0]
    linarith
  have hC₁_code : IsChannelCode (blockDelTransBall s t b) C₁ :=
    (isBlockDelTransCode_iff_isChannelCode s t b C₁).mp
      (isBlockDelTransCode_subset (Finset.filter_subset _ C) hC_code)
  have hC₁_sub_U : ∀ x ∈ C₁, blockDelTransBall s t b x ⊆ wordsOfLength q (n - s * b) := by
    intro x hx
    have hlen_x : x.length = n := hC_len x (Finset.mem_filter.mp hx).1
    have hsb : s * b ≤ n := by
      have : s * b ≤ k * b := Nat.mul_le_mul_right b (by omega)
      have : k * b = b * k := Nat.mul_comm k b
      omega
    exact blockDelTransBall_subset_wordsOfLength hlen_x hsb
  have hnum_nn : 0 ≤ (1 - 1 / (q : ℝ) - eps) * (m : ℝ) := by nlinarith
  let base_ball : ℝ :=
    (((1 - 1 / (q : ℝ) - eps) * (m : ℝ)) / (2 * (s : ℝ))) ^ s *
      (((1 - 1 / (q : ℝ) - eps) * (m : ℝ)) / (4 * (t : ℝ))) ^ t
  have hbase_pos : 0 < base_ball := by
    dsimp only [base_ball]
    have hnum_pos : 0 < (1 - 1 / (q : ℝ) - eps) * (m : ℝ) := by linarith
    positivity
  have hball_ge : ∀ x ∈ C₁, base_ball ≤ (#(blockDelTransBall s t b x) : ℝ) := by
    intro x hx
    have hlen_x : x.length = b * k := (hC_len x (Finset.mem_filter.mp hx).1).trans hbk.symm
    rcases (Finset.mem_filter.mp hx).2 with ⟨i, hi_gt⟩
    have hr_real : (10 * (s : ℝ) + 16 * (t : ℝ) + 5) < (runCount (wordToRows b k x i) : ℝ) :=
      lt_of_le_of_lt hr0_ge hi_gt
    have hr_nat : max (4 * s + 1) (4 * t + 2) ≤ runCount (wordToRows b k x i) := by
      have hcast :
          ((max (4 * s + 1) (4 * t + 2) : ℕ) : ℝ) ≤ (runCount (wordToRows b k x i) : ℝ) := by
        have hle : ((max (4 * s + 1) (4 * t + 2) : ℕ) : ℝ) ≤ 10 * (s : ℝ) + 16 * (t : ℝ) + 5 := by
          rcases le_total (4 * s + 1) (4 * t + 2) with hmax | hmax
          · rw [max_eq_right hmax]
            push_cast
            linarith [show (1 : ℝ) ≤ (s : ℝ) by exact_mod_cast hs,
              show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht]
          · rw [max_eq_left hmax]
            push_cast
            linarith [show (1 : ℝ) ≤ (s : ℝ) by exact_mod_cast hs,
              show (1 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht]
        linarith
      exact_mod_cast hcast
    have heq14 := eq_blockupperbound1 hs ht (by omega : s ≤ k) hlen_x i hr_nat
    have hf1 :
        (((1 - 1 / (q : ℝ) - eps) * (m : ℝ)) / (2 * (s : ℝ))) ^ s ≤
          (((runCount (wordToRows b k x i) : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s := by
      refine pow_le_pow_left₀ (by positivity) ?_ s
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp only [r0] at hi_gt
      linarith
    have hf2 :
        (((1 - 1 / (q : ℝ) - eps) * (m : ℝ)) / (4 * (t : ℝ))) ^ t ≤
          (((runCount (wordToRows b k x i) : ℝ) - 2) / (4 * (t : ℝ))) ^ t := by
      refine pow_le_pow_left₀ (by positivity) ?_ t
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      dsimp only [r0] at hi_gt
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    have hmul := mul_le_mul hf1 hf2 (by positivity) (le_trans (by positivity) hf1)
    exact hmul.trans heq14
  have hpack :=
    card_code_le_sum_weights (blockDelTransBall s t b) C₁ (wordsOfLength q (n - s * b))
      (fun _ ↦ 1 / base_ball) hC₁_code hC₁_sub_U
      (fun _ _ ↦ by positivity)
      (fun x hx ↦ by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, one_le_div hbase_pos]
        exact hball_ge x hx)
  rw [Finset.sum_const, card_wordsOfLength, nsmul_eq_mul, Nat.cast_pow, mul_one_div] at hpack
  have hC₁_bound :
      (C₁.card : ℝ) ≤
        (((2 * s : ℕ) : ℝ) ^ s * ((4 * t : ℕ) : ℝ) ^ t * ((b * q : ℕ) : ℝ) ^ (s + t) /
          (μ * (q : ℝ) ^ (s * b) * ((q : ℝ) - 1) ^ (s + t))) *
          ((q : ℝ) ^ n / (n : ℝ) ^ (s + t)) := by
    have hsub_pow : (q : ℝ) ^ (n - s * b) * (q : ℝ) ^ (s * b) = (q : ℝ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel (by
        have : s * b ≤ k * b := Nat.mul_le_mul_right b (by omega)
        have : k * b = b * k := Nat.mul_comm k b
        omega)]
    have h1_sub_q :
        1 - 1 / (q : ℝ) - eps =
          (((q : ℝ) - 1) / (q : ℝ)) * (1 - eps * (q : ℝ) / ((q : ℝ) - 1)) := by
      field_simp [ne_of_gt hq_pos, ne_of_gt hq1_pos]
    have hm_div_n : (m : ℝ) = ((n : ℝ) / (b : ℝ)) * (1 - (b : ℝ) / (n : ℝ)) := by
      have hm_nat : b * m + b = n := by
        calc
          b * m + b = b * (m + 1) := (Nat.mul_succ b m).symm
          _ = b * k := by rw [hm_add1]
          _ = n := hbk
      have hm_real : (b : ℝ) * (m : ℝ) + (b : ℝ) = (n : ℝ) := by exact_mod_cast hm_nat
      have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
      field_simp [ne_of_gt hb_pos, ne_of_gt hn_pos]
      linarith
    have hbase_rewrite :
        base_ball =
          (((q : ℝ) - 1) / ((b : ℝ) * (q : ℝ))) ^ (s + t) * (n : ℝ) ^ (s + t) *
            ((1 - eps * (q : ℝ) / ((q : ℝ) - 1)) ^ (s + t) * (1 - (b : ℝ) / (n : ℝ)) ^ (s + t)) /
            (((2 * s : ℕ) : ℝ) ^ s * ((4 * t : ℕ) : ℝ) ^ t) := by
      have hprod_m :
          (1 - 1 / (q : ℝ) - eps) * (m : ℝ) =
            (((q : ℝ) - 1) / ((b : ℝ) * (q : ℝ))) * (n : ℝ) *
              ((1 - eps * (q : ℝ) / ((q : ℝ) - 1)) * (1 - (b : ℝ) / (n : ℝ))) := by
        rw [h1_sub_q, hm_div_n]
        have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
        field_simp [ne_of_gt hq_pos, ne_of_gt hb_pos]
      dsimp only [base_ball]
      conv_lhs => rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, hprod_m]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      rw [mul_pow, mul_pow, mul_pow]
    have hμ_factor_pos :
        0 < (1 - eps * (q : ℝ) / ((q : ℝ) - 1)) ^ (s + t) * (1 - (b : ℝ) / (n : ℝ)) ^ (s + t) :=
      lt_of_lt_of_le hμ0 hμ_cond
    have hbase_ge_μ :
        (((q : ℝ) - 1) / ((b : ℝ) * (q : ℝ))) ^ (s + t) * (n : ℝ) ^ (s + t) * μ /
          (((2 * s : ℕ) : ℝ) ^ s * ((4 * t : ℕ) : ℝ) ^ t) ≤ base_ball := by
      rw [hbase_rewrite]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hnonneg :
          0 ≤ (((q : ℝ) - 1) / ((b : ℝ) * (q : ℝ))) ^ (s + t) * (n : ℝ) ^ (s + t) := by
        positivity
      exact mul_le_mul_of_nonneg_left hμ_cond hnonneg
    have hbase_μ_pos :
        0 < (((q : ℝ) - 1) / ((b : ℝ) * (q : ℝ))) ^ (s + t) * (n : ℝ) ^ (s + t) * μ /
          (((2 * s : ℕ) : ℝ) ^ s * ((4 * t : ℕ) : ℝ) ^ t) := by
      positivity
    calc
      (C₁.card : ℝ) ≤ (q : ℝ) ^ (n - s * b) / base_ball := hpack
      _ ≤ (q : ℝ) ^ (n - s * b) /
            ((((q : ℝ) - 1) / ((b : ℝ) * (q : ℝ))) ^ (s + t) * (n : ℝ) ^ (s + t) * μ /
              (((2 * s : ℕ) : ℝ) ^ s * ((4 * t : ℕ) : ℝ) ^ t)) :=
          div_le_div_of_nonneg_left (by positivity) hbase_μ_pos hbase_ge_μ
      _ = (((2 * s : ℕ) : ℝ) ^ s * ((4 * t : ℕ) : ℝ) ^ t * ((b * q : ℕ) : ℝ) ^ (s + t) /
            (μ * (q : ℝ) ^ (s * b) * ((q : ℝ) - 1) ^ (s + t))) *
            ((q : ℝ) ^ n / (n : ℝ) ^ (s + t)) := by
          have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
          rw [← hsub_pow]
          simp only [Nat.cast_mul, Nat.cast_ofNat]
          rw [div_pow, mul_pow]
          field_simp [ne_of_gt hq_pos, ne_of_gt hb_pos, ne_of_gt hq1_pos,
            ne_of_gt hn_pos, ne_of_gt hμ0]
  rw [hcard_split, Nat.cast_add]
  have hsum_eq :
      (((2 * s : ℕ) : ℝ) ^ s * ((4 * t : ℕ) : ℝ) ^ t * ((b * q : ℕ) : ℝ) ^ (s + t) /
        (μ * (q : ℝ) ^ (s * b) * ((q : ℝ) - 1) ^ (s + t)) +
        (1.21 : ℝ) ^ ((s + t + 1) * b) / (n : ℝ)) *
        ((q : ℝ) ^ n / (n : ℝ) ^ (s + t)) =
      (((2 * s : ℕ) : ℝ) ^ s * ((4 * t : ℕ) : ℝ) ^ t * ((b * q : ℕ) : ℝ) ^ (s + t) /
        (μ * (q : ℝ) ^ (s * b) * ((q : ℝ) - 1) ^ (s + t))) *
        ((q : ℝ) ^ n / (n : ℝ) ^ (s + t)) +
      (1.21 : ℝ) ^ ((s + t + 1) * b) * (q : ℝ) ^ n / (n : ℝ) ^ (s + t + 1) := by
    rw [add_mul]
    congr 1
    rw [pow_succ]
    field_simp [ne_of_gt hn_pos]
  rw [hsum_eq]
  exact add_le_add hC₁_bound hC₂_bound

private theorem hasBlockDelTransSeq_take_sub_mul {α : Type*} [DecidableEq α] (b : ℕ) :
    ∀ (s : ℕ) (w : List α), s * b ≤ w.length →
      HasBlockDelTransSeq b s 0 w (w.take (w.length - s * b))
  | 0, w, _ => by
      simpa [Nat.zero_mul, Nat.sub_zero, List.take_length] using HasBlockDelTransSeq.refl (b := b) w
  | s + 1, w, hlen => by
      have hsb : s * b ≤ w.length := by nlinarith
      have ih := hasBlockDelTransSeq_take_sub_mul b s w hsb
      let u := w.take (w.length - s * b)
      have hu_len : u.length = w.length - s * b := List.length_take_of_le (Nat.sub_le _ _)
      have hmul_eq : (s + 1) * b = s * b + b := by ring
      have hstep : w.take (w.length - (s + 1) * b) ∈ blockDel1 b u := by
        rw [mem_blockDel1_iff]
        refine ⟨u.length - b, by omega, ?_⟩
        have hdrop : u.drop (u.length - b + b) = [] := List.drop_eq_nil_of_le (by omega)
        rw [hdrop, List.append_nil, List.take_take]
        congr 1; omega
      exact HasBlockDelTransSeq.del ih hstep

/-- In the $b \nmid n$ proof reduction of Theorem V.1 (`main.tex`, line 792), the first assertion
$|\mathcal{C}'| = |\mathcal{C}|$ for the prefix-truncated set
$\mathcal{C}' = \{\mathbf{x}_{[1, \lfloor n/b \rfloor b]} : \mathbf{x} \in \mathcal{C}\}$ does hold
whenever $s \ge 1$, $b \ge 1$, and $sb \le n$ (because $n - sb \le n - b \le \lfloor n/b \rfloor b$,
so two codewords sharing their length-$\lfloor n/b \rfloor b$ prefix share the trailing-$sb$-deleted
word in their $(s, t, b)$-balls). -/
theorem card_image_take_eq_of_isBlockDelTransCode {α : Type*} [DecidableEq α] {s t b n : ℕ}
    (hs : 1 ≤ s) (hb : 1 ≤ b) (hsn : s * b ≤ n) (C : Finset (List α))
    (hClen : ∀ x ∈ C, x.length = n) (hC : IsBlockDelTransCode s t b C) :
    #(C.image (fun x ↦ x.take ((n / b) * b))) = #C := by
  refine Finset.card_image_of_injOn fun x hx y hy hEq ↦ ?_
  by_contra hne
  have hdisj := hC x hx y hy hne
  have hm_ge : n - s * b ≤ (n / b) * b := by
    have hmod : n % b < b := Nat.mod_lt n (by omega)
    have hdiv : b * (n / b) + n % b = n := Nat.div_add_mod n b
    have hmul : b ≤ s * b := Nat.le_mul_of_pos_left b (by omega)
    have hcomm : (n / b) * b = b * (n / b) := Nat.mul_comm _ _
    omega
  have htake_eq : x.take (n - s * b) = y.take (n - s * b) := by
    have h1 : (x.take ((n / b) * b)).take (n - s * b) = x.take (n - s * b) := by
      rw [List.take_take, Nat.min_eq_left hm_ge]
    have h2 : (y.take ((n / b) * b)).take (n - s * b) = y.take (n - s * b) := by
      rw [List.take_take, Nat.min_eq_left hm_ge]
    rw [← h1, ← h2, hEq]
  have hmem_x : x.take (n - s * b) ∈ blockDelTransBall s t b x := by
    rw [mem_blockDelTransBall]
    exact ⟨0, Nat.zero_le t, by simpa [hClen x hx] using
      hasBlockDelTransSeq_take_sub_mul b s x (by rw [hClen x hx]; exact hsn)⟩
  have hmem_y : x.take (n - s * b) ∈ blockDelTransBall s t b y := by
    rw [htake_eq, mem_blockDelTransBall]
    exact ⟨0, Nat.zero_le t, by simpa [hClen y hy] using
      hasBlockDelTransSeq_take_sub_mul b s y (by rw [hClen y hy]; exact hsn)⟩
  exact Finset.disjoint_left.mp hdisj hmem_x hmem_y

/-- Explicit counterexample showing why naive prefix truncation $\mathcal{C}' =
\{\mathbf{x}_{[1, \lfloor n/b \rfloor b]} : \mathbf{x} \in \mathcal{C}\}$ does not preserve
$(s, t, b)$-correctability when $b \nmid n$: for $q = 2, s = 1, t = 1, b = 2, n = 7$,
$\mathcal{C} = \{0000000, 0000101\}$ is a $(1, 1, 2)$-code, whereas its length-$6$ prefix set
$\{000000, 000010\}$ has overlapping balls containing $0000$. -/
theorem blockCode_prefix_truncation_counterexample :
    let x : List (Fin 2) := [0, 0, 0, 0, 0, 0, 0]
    let y : List (Fin 2) := [0, 0, 0, 0, 1, 0, 1]
    IsBlockDelTransCode 1 1 2 ({x, y} : Finset (List (Fin 2))) ∧
      ¬IsBlockDelTransCode 1 1 2 ({x.take 6, y.take 6} : Finset (List (Fin 2))) := by
  intro x y
  have hdisj_xy : Disjoint (blockDelTransBall 1 1 2 x) (blockDelTransBall 1 1 2 y) := by
    have hzero_gen : ∀ {s₀ t₀ : ℕ} {x₀ z : List (Fin 2)},
        (∀ a ∈ x₀, a = 0) → HasBlockDelTransSeq 2 s₀ t₀ x₀ z → ∀ a ∈ z, a = 0 := by
      intro s₀ t₀ x₀ z hx₀ hseq'
      induction hseq' with
      | refl _ => exact hx₀
      | del _ hzy ih =>
        rcases mem_blockDel1_iff.mp hzy with ⟨i, -, rfl⟩
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact ih hx₀ a (List.mem_of_mem_take ha)
        · exact ih hx₀ a (List.mem_of_mem_drop ha)
      | trans _ hzy ih =>
        rcases mem_blockTransSphere1_iff.mp hzy with ⟨-, i, -, rfl⟩
        rw [blockTranspose0_def]
        split_ifs
        · intro a ha
          simp only [List.mem_append] at ha
          rcases ha with ((ha | ha) | ha) | ha
          · exact ih hx₀ a (List.mem_of_mem_take ha)
          · exact ih hx₀ a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
          · exact ih hx₀ a (List.mem_of_mem_drop (List.mem_of_mem_take ha))
          · exact ih hx₀ a (List.mem_of_mem_drop ha)
        · exact ih hx₀
    have hzero : ∀ w ∈ blockDelTransBall 1 1 2 x, ∀ a ∈ w, a = 0 := by
      intro w hw
      rcases mem_blockDelTransBall.mp hw with ⟨t', -, hseq⟩
      exact hzero_gen (by decide) hseq
    have hcnt_pos : ∀ {s₀ t₀ : ℕ} {y₀ z : List (Fin 2)},
        y₀ = y → s₀ = 1 → t₀ ≤ 1 → HasBlockDelTransSeq 2 s₀ t₀ y₀ z → 1 ≤ z.count 1 := by
      intro s₀ t₀ y₀ z hy₀ hs₀ ht₀ hseq'
      induction hseq' with
      | refl _ => omega
      | @del s₁ t₁ _ u v hseq₁ huv _ =>
        subst hy₀
        have hs₁ : s₁ = 0 := by omega
        subst hs₁
        cases hseq₁ with
        | refl _ =>
          rcases mem_blockDel1_iff.mp huv with ⟨i, hi, rfl⟩
          have hi6 : i < 6 := by simp [y] at hi; omega
          have hcases : ∀ j : Fin 6, 1 ≤ (y.take j.val ++ y.drop (j.val + 2)).count 1 := by
            decide
          exact hcases ⟨i, hi6⟩
        | @trans _ t₂ _ y₁ u₁ hseq₂ htr =>
          have ht₂ : t₂ = 0 := by omega
          subst ht₂
          cases hseq₂ with
          | refl _ =>
            rcases mem_blockTransSphere1_iff.mp htr with ⟨-, j, hj, rfl⟩
            have hj4 : j < 4 := by simp [y] at hj; omega
            rcases mem_blockDel1_iff.mp huv with ⟨i, hi, rfl⟩
            have hi6 : i < 6 := by
              have hlen_tr : (blockTranspose0 2 y j).length = 7 := by
                rw [length_blockTranspose0]; rfl
              omega
            have hcases :
                ∀ (j' : Fin 4) (i' : Fin 6),
                  1 ≤ ((blockTranspose0 2 y j'.val).take i'.val ++
                    (blockTranspose0 2 y j'.val).drop (i'.val + 2)).count 1 := by
              decide
            exact hcases ⟨j, hj4⟩ ⟨i, hi6⟩
      | @trans s₁ t₁ _ u v _ hzv ih =>
        rcases mem_blockTransSphere1_iff.mp hzv with ⟨-, i, hi, rfl⟩
        rw [blockTranspose0_def]
        split_ifs
        have hsplit :
            u.count 1 = (u.take i ++ (u.drop i).take 2 ++
                (u.drop (i + 2)).take 2 ++ u.drop (i + 2 * 2)).count 1 := by
          congr 1
          rw [← List.take_append_drop i u, ← List.take_append_drop 2 (u.drop i),
            List.drop_drop, ← List.take_append_drop 2 (u.drop (i + 2)), List.drop_drop,
            show i + 2 + 2 = i + 2 * 2 by omega]
          simp [List.append_assoc]
        simp only [List.count_append] at hsplit ⊢
        have := ih hy₀ hs₀ (by omega)
        omega
    have hone : ∀ w ∈ blockDelTransBall 1 1 2 y, (1 : Fin 2) ∈ w := by
      intro w hw
      rcases mem_blockDelTransBall.mp hw with ⟨t', ht', hseq⟩
      exact List.count_pos_iff.mp (by have := hcnt_pos rfl rfl ht' hseq; omega)
    rw [Finset.disjoint_left]
    intro w hwx hwy
    exact absurd (hzero w hwx 1 (hone w hwy)) (by decide)
  constructor
  · intro u hu v hv huv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact absurd rfl huv
    · exact hdisj_xy
    · exact hdisj_xy.symm
    · exact absurd rfl huv
  · intro hcode
    have hdisj := hcode (x.take 6) (by simp) (y.take 6) (by simp) (by decide)
    have hmem1 : ([0, 0, 0, 0] : List (Fin 2)) ∈ blockDelTransBall 1 1 2 (x.take 6) := by
      rw [mem_blockDelTransBall]
      refine ⟨0, Nat.zero_le 1, HasBlockDelTransSeq.del (HasBlockDelTransSeq.refl _) ?_⟩
      rw [mem_blockDel1_iff]
      exact ⟨0, by decide, by decide⟩
    have hmem2 : ([0, 0, 0, 0] : List (Fin 2)) ∈ blockDelTransBall 1 1 2 (y.take 6) := by
      rw [mem_blockDelTransBall]
      refine ⟨0, Nat.zero_le 1, HasBlockDelTransSeq.del (HasBlockDelTransSeq.refl _) ?_⟩
      rw [mem_blockDel1_iff]
      exact ⟨4, by decide, by decide⟩
    exact Finset.disjoint_left.mp hdisj hmem1 hmem2

/-- Theorem V.1 (`\label{thm_upperboundblock}`): let $q \ge 2$, $s, t, b \ge 1$, and
$0 < \mu < 1$. For all sufficiently large $n$ satisfying
$\left(1 - \frac{\epsilon q}{q - 1}\right)^{s+t} \left(1 - \frac{b}{n}\right)^{s+t} \ge \mu$,
any $(s, t, b)$-block-deletion-transposition correcting code $\mathcal{C} \subseteq \Sigma_q^n$
satisfies
$|\mathcal{C}| \le \left(\frac{(2s)^s (4t)^t (bq)^{s+t}}{\mu q^{sb}(q-1)^{s+t}} +
\frac{(1.21)^{(s+t+1)b}}{n}\right) \frac{q^n}{n^{s+t}}$. -/
theorem upperboundblock {q s t b : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (ht : 1 ≤ t) (hb : 1 ≤ b)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      let eps := Real.sqrt (4 * ((s + t + 1 : ℕ) : ℝ) * Real.log n / ((n : ℝ) * Real.log q))
      (1 - eps * (q : ℝ) / ((q : ℝ) - 1)) ^ (s + t) * (1 - (b : ℝ) / (n : ℝ)) ^ (s + t) ≥ μ →
      ∀ C : Finset (List (Fin q)),
        (∀ x ∈ C, x.length = n) →
        IsBlockDelTransCode s t b C →
        (C.card : ℝ) ≤
          (((2 * s : ℕ) : ℝ) ^ s * ((4 * t : ℕ) : ℝ) ^ t * ((b * q : ℕ) : ℝ) ^ (s + t) /
            (μ * (q : ℝ) ^ (s * b) * ((q : ℝ) - 1) ^ (s + t)) +
            (1.21 : ℝ) ^ ((s + t + 1) * b) / (n : ℝ)) *
            ((q : ℝ) ^ n / (n : ℝ) ^ (s + t)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hlogq_pos : 0 < Real.log q := Real.log_pos (by linarith)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by positivity
  let μ' : ℝ := (1 + μ) / 2
  have hμ'_pos : 0 < μ' := by dsimp only [μ']; linarith
  have hμ'_lt1 : μ' < 1 := by dsimp only [μ']; linarith
  have hμ_lt_μ' : μ < μ' := by dsimp only [μ']; linarith
  rcases upperboundblock_of_dvd hq hs ht hb hμ0 with ⟨N_dvd, hN_dvd⟩
  rcases upperboundblock_of_dvd hq hs ht hb hμ'_pos with ⟨N_dvd', hN_dvd'⟩
  let c : ℝ := 4 * ((s + t + 1 : ℕ) : ℝ) / Real.log q
  have heps_tendsto :
      Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (c * Real.log m / (m : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_sqrt_log_div_atTop c
  have hfactor_tendsto :
      Filter.Tendsto
        (fun m : ℕ ↦
          (1 - Real.sqrt (c * Real.log m / (m : ℝ)) * (q : ℝ) / ((q : ℝ) - 1)) ^ (s + t) *
            (1 - (b : ℝ) / (m : ℝ)) ^ (s + t))
        Filter.atTop (nhds 1) := by
    have h1 :
        Filter.Tendsto
          (fun m : ℕ ↦ 1 - Real.sqrt (c * Real.log m / (m : ℝ)) * (q : ℝ) / ((q : ℝ) - 1))
          Filter.atTop (nhds (1 - 0 * (q : ℝ) / ((q : ℝ) - 1))) :=
      tendsto_const_nhds.sub
        ((heps_tendsto.mul_const (q : ℝ)).div_const ((q : ℝ) - 1))
    have h2 :
        Filter.Tendsto (fun m : ℕ ↦ 1 - (b : ℝ) / (m : ℝ)) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    simpa using (h1.pow (s + t)).mul (h2.pow (s + t))
  have hev_μ' : ∀ᶠ m : ℕ in Filter.atTop,
      μ' ≤ (1 - Real.sqrt (c * Real.log m / (m : ℝ)) * (q : ℝ) / ((q : ℝ) - 1)) ^ (s + t) *
        (1 - (b : ℝ) / (m : ℝ)) ^ (s + t) :=
    eventually_ge_of_tendsto_nhds hfactor_tendsto hμ'_lt1
  rcases Filter.eventually_atTop.mp hev_μ' with ⟨N_μ', hN_μ'⟩
  let A : ℝ :=
    ((2 * s : ℕ) : ℝ) ^ s * ((4 * t : ℕ) : ℝ) ^ t * ((b * q : ℕ) : ℝ) ^ (s + t) /
      ((q : ℝ) ^ (s * b) * ((q : ℝ) - 1) ^ (s + t))
  have hA_pos : 0 < A := by
    dsimp only [A]
    positivity
  let K : ℝ := (1.21 : ℝ) ^ ((s + t + 1) * b)
  have hK_pos : 0 < K := by positivity
  have hratio_tendsto :
      Filter.Tendsto
        (fun n : ℕ ↦
          (A / μ') * ((n : ℝ) / ((n : ℝ) - (b : ℝ))) ^ (s + t) +
            (K / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - (b : ℝ))) ^ (s + t + 1))
        Filter.atTop (nhds (A / μ')) := by
    have hnn :
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - (b : ℝ))) Filter.atTop (nhds 1) := by
      have hsub :
          Filter.Tendsto (fun n : ℕ ↦ 1 - (b : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      have hinv := hsub.inv₀ (by norm_num)
      have hev_eq :
          (fun n : ℕ ↦ (1 - (b : ℝ) / (n : ℝ))⁻¹) =ᶠ[Filter.atTop]
            (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - (b : ℝ))) := by
        filter_upwards [Filter.eventually_ge_atTop (b + 1)] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by
          have : 1 ≤ n := by omega
          positivity
        have hnb_ne : (n : ℝ) - (b : ℝ) ≠ 0 := by
          have : (b + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
        field_simp [ne_of_gt hn_pos, hnb_ne]
      simpa using hinv.congr' hev_eq
    have h1 := (hnn.pow (s + t)).const_mul (A / μ')
    have h2 :
        Filter.Tendsto
          (fun n : ℕ ↦ (K / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - (b : ℝ))) ^ (s + t + 1))
          Filter.atTop (nhds (0 * 1 ^ (s + t + 1))) :=
      (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).mul (hnn.pow (s + t + 1))
    simpa using h1.add h2
  have hA_gap : A / μ' < A / μ :=
    div_lt_div_of_pos_left hA_pos hμ0 hμ_lt_μ'
  have hev_ratio : ∀ᶠ n : ℕ in Filter.atTop,
      (A / μ') * ((n : ℝ) / ((n : ℝ) - (b : ℝ))) ^ (s + t) +
        (K / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - (b : ℝ))) ^ (s + t + 1) ≤ A / μ :=
    eventually_le_of_tendsto_nhds hratio_tendsto hA_gap
  rcases Filter.eventually_atTop.mp hev_ratio with ⟨N_rat, hN_rat⟩
  let N₀ := max N_dvd (max (max N_dvd' N_μ' + b) (max N_rat (2 * b + 1)))
  refine ⟨N₀, fun n hn ↦ ?_⟩
  dsimp only
  set eps : ℝ := Real.sqrt (4 * ((s + t + 1 : ℕ) : ℝ) * Real.log n / ((n : ℝ) * Real.log q))
  intro hμ_cond C hC_len hC_code
  by_cases hdvd : b ∣ n
  · exact hN_dvd n (le_trans (le_max_left _ _) hn) hdvd hμ_cond C hC_len hC_code
  · let n' : ℕ := (n / b) * b
    let r : ℕ := n % b
    have hn_eq : n' + r = n := Nat.div_add_mod' n b
    have hr_lt : r < b := Nat.mod_lt n hb
    have hn'_dvd : b ∣ n' := dvd_mul_left b (n / b)
    have hn_ge_rest : max (max N_dvd' N_μ' + b) (max N_rat (2 * b + 1)) ≤ n :=
      le_trans (le_max_right _ _) hn
    have hn_ge_Nrat : N_rat ≤ n :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn_ge_rest)
    have hn_ge_2b1 : 2 * b + 1 ≤ n :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn_ge_rest)
    have hn'_ge_max : max N_dvd' N_μ' ≤ n' := by
      have : max N_dvd' N_μ' + b ≤ n :=
        le_trans (le_max_left _ _) hn_ge_rest
      omega
    have hn'_pos : (0 : ℝ) < (n' : ℝ) := by
      have : 1 ≤ n' := by omega
      positivity
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := by omega
      positivity
    let C_suf : List (Fin q) → Finset (List (Fin q)) := fun w ↦
      (C.filter (fun x ↦ x.drop n' = w)).image (fun x ↦ x.take n')
    have hC_part : C.card = ∑ w ∈ wordsOfLength q r, (C_suf w).card := by
      have hcard_each :
          ∀ w ∈ wordsOfLength q r, (C_suf w).card = (C.filter (fun x ↦ x.drop n' = w)).card := by
        intro w _
        refine Finset.card_image_of_injOn fun x hx y hy hEq ↦ ?_
        have hx_drop : x.drop n' = w := (Finset.mem_filter.mp hx).2
        have hy_drop : y.drop n' = w := (Finset.mem_filter.mp hy).2
        calc
          x = x.take n' ++ x.drop n' := (List.take_append_drop n' x).symm
          _ = y.take n' ++ y.drop n' := by rw [hEq, hx_drop, hy_drop]
          _ = y := List.take_append_drop n' y
      rw [Finset.sum_congr rfl hcard_each]
      have hbi : C = (wordsOfLength q r).biUnion (fun w ↦ C.filter (fun x ↦ x.drop n' = w)) := by
        ext x
        simp only [Finset.mem_biUnion, Finset.mem_filter, mem_wordsOfLength]
        constructor
        · intro hx
          refine ⟨x.drop n', ?_, hx, rfl⟩
          rw [List.length_drop, hC_len x hx]
          omega
        · rintro ⟨_, _, hx, _⟩
          exact hx
      conv_lhs => rw [hbi]
      exact Finset.card_biUnion fun w₁ _ w₂ _ hne ↦ by
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x hx₁ hx₂
        exact hne ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2)
    have hCw_bound :
        ∀ w ∈ wordsOfLength q r,
          ((C_suf w).card : ℝ) ≤
            (A / μ' + K / (n' : ℝ)) * ((q : ℝ) ^ n' / (n' : ℝ) ^ (s + t)) := by
      intro w hw
      have hCw_len : ∀ x' ∈ C_suf w, x'.length = n' := by
        intro x' hx'
        rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
        rw [List.length_take, Nat.min_eq_left]
        rw [hC_len x (Finset.mem_filter.mp hx).1]
        omega
      have hCw_code : IsBlockDelTransCode s t b (C_suf w) := by
        intro x' hx' y' hy' hne'
        rcases Finset.mem_image.mp hx' with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp hy' with ⟨y, hy, rfl⟩
        have hxC : x ∈ C := (Finset.mem_filter.mp hx).1
        have hyC : y ∈ C := (Finset.mem_filter.mp hy).1
        have hxy : x ≠ y := fun h ↦ hne' (by rw [h])
        rw [Finset.disjoint_left]
        intro z' hzx' hzy'
        have hx_eq : x.take n' ++ w = x := by
          rw [← (Finset.mem_filter.mp hx).2]
          exact List.take_append_drop n' x
        have hy_eq : y.take n' ++ w = y := by
          rw [← (Finset.mem_filter.mp hy).2]
          exact List.take_append_drop n' y
        have hz_x : z' ++ w ∈ blockDelTransBall s t b x := by
          rw [← hx_eq]
          exact append_right_mem_blockDelTransBall w hzx'
        have hz_y : z' ++ w ∈ blockDelTransBall s t b y := by
          rw [← hy_eq]
          exact append_right_mem_blockDelTransBall w hzy'
        exact Finset.disjoint_left.mp (hC_code x hxC y hyC hxy) hz_x hz_y
      have hμ'_cond_n' :
          let eps' :=
            Real.sqrt (4 * ((s + t + 1 : ℕ) : ℝ) * Real.log n' / ((n' : ℝ) * Real.log q))
          (1 - eps' * (q : ℝ) / ((q : ℝ) - 1)) ^ (s + t) * (1 - (b : ℝ) / (n' : ℝ)) ^ (s + t) ≥
            μ' := by
        dsimp only
        have heps'_eq :
            Real.sqrt (4 * ((s + t + 1 : ℕ) : ℝ) * Real.log n' / ((n' : ℝ) * Real.log q)) =
              Real.sqrt (c * Real.log n' / (n' : ℝ)) := by
          dsimp only [c]
          congr 1
          ring
        rw [heps'_eq]
        exact hN_μ' n' (le_trans (le_max_right _ _) hn'_ge_max)
      have hraw :=
        hN_dvd' n' (le_trans (le_max_left _ _) hn'_ge_max) hn'_dvd hμ'_cond_n'
          (C_suf w) hCw_len hCw_code
      have hA_eq :
          ((2 * s : ℕ) : ℝ) ^ s * ((4 * t : ℕ) : ℝ) ^ t * ((b * q : ℕ) : ℝ) ^ (s + t) /
            (μ' * (q : ℝ) ^ (s * b) * ((q : ℝ) - 1) ^ (s + t)) = A / μ' := by
        dsimp only [A]
        field_simp [ne_of_gt hμ'_pos, ne_of_gt hq_pos, ne_of_gt hq1_pos]
      rw [hA_eq] at hraw
      exact hraw
    have hC_real :
        (C.card : ℝ) ≤
          (q : ℝ) ^ r * ((A / μ' + K / (n' : ℝ)) * ((q : ℝ) ^ n' / (n' : ℝ) ^ (s + t))) := by
      rw [hC_part, Nat.cast_sum]
      calc
        ∑ w ∈ wordsOfLength q r, ((C_suf w).card : ℝ)
          ≤ ∑ _w ∈ wordsOfLength q r,
              (A / μ' + K / (n' : ℝ)) * ((q : ℝ) ^ n' / (n' : ℝ) ^ (s + t)) :=
            Finset.sum_le_sum hCw_bound
        _ = (q : ℝ) ^ r * ((A / μ' + K / (n' : ℝ)) * ((q : ℝ) ^ n' / (n' : ℝ) ^ (s + t))) := by
            rw [Finset.sum_const, card_wordsOfLength, nsmul_eq_mul, Nat.cast_pow]
    have hnn'_le : (n : ℝ) / (n' : ℝ) ≤ (n : ℝ) / ((n : ℝ) - (b : ℝ)) := by
      have hnb_pos : 0 < (n : ℝ) - (b : ℝ) := by
        have : (2 * b + 1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge_2b1
        linarith
      have hnb_le_n' : (n : ℝ) - (b : ℝ) ≤ (n' : ℝ) := by
        have : n ≤ n' + b := by omega
        have : (n : ℝ) ≤ (n' : ℝ) + (b : ℝ) := by exact_mod_cast this
        linarith
      exact div_le_div_of_nonneg_left (by positivity) hnb_pos hnb_le_n'
    have hrat := hN_rat n hn_ge_Nrat
    have hcoeff_le :
        (A / μ') * ((n : ℝ) / (n' : ℝ)) ^ (s + t) +
          (K / (n' : ℝ)) * ((n : ℝ) / (n' : ℝ)) ^ (s + t) ≤ A / μ + K / (n : ℝ) := by
      have h1 :
          (A / μ') * ((n : ℝ) / (n' : ℝ)) ^ (s + t) ≤
            (A / μ') * ((n : ℝ) / ((n : ℝ) - (b : ℝ))) ^ (s + t) := by
        gcongr
      have h2 :
          (K / (n' : ℝ)) * ((n : ℝ) / (n' : ℝ)) ^ (s + t) ≤
            (K / (n : ℝ)) * ((n : ℝ) / ((n : ℝ) - (b : ℝ))) ^ (s + t + 1) := by
        have heq_k :
            (K / (n' : ℝ)) * ((n : ℝ) / (n' : ℝ)) ^ (s + t) =
              (K / (n : ℝ)) * ((n : ℝ) / (n' : ℝ)) ^ (s + t + 1) := by
          rw [pow_succ]
          field_simp [ne_of_gt hn_pos, ne_of_gt hn'_pos]
        rw [heq_k]
        gcongr
      have hK_nonneg : 0 ≤ K / (n : ℝ) := by positivity
      linarith
    have hrewrite :
        (q : ℝ) ^ r * ((A / μ' + K / (n' : ℝ)) * ((q : ℝ) ^ n' / (n' : ℝ) ^ (s + t))) =
          ((A / μ') * ((n : ℝ) / (n' : ℝ)) ^ (s + t) +
            (K / (n' : ℝ)) * ((n : ℝ) / (n' : ℝ)) ^ (s + t)) *
            ((q : ℝ) ^ n / (n : ℝ) ^ (s + t)) := by
      have hqr : (q : ℝ) ^ r * (q : ℝ) ^ n' = (q : ℝ) ^ n := by
        rw [← pow_add, Nat.add_comm r n', hn_eq]
      rw [div_pow]
      calc
        (q : ℝ) ^ r * ((A / μ' + K / (n' : ℝ)) * ((q : ℝ) ^ n' / (n' : ℝ) ^ (s + t)))
          = (A / μ' + K / (n' : ℝ)) * (((q : ℝ) ^ r * (q : ℝ) ^ n') / (n' : ℝ) ^ (s + t)) := by
            ring
        _ = (A / μ' + K / (n' : ℝ)) * ((q : ℝ) ^ n / (n' : ℝ) ^ (s + t)) := by rw [hqr]
        _ = ((A / μ') * ((n : ℝ) ^ (s + t) / (n' : ℝ) ^ (s + t)) +
              (K / (n' : ℝ)) * ((n : ℝ) ^ (s + t) / (n' : ℝ) ^ (s + t))) *
              ((q : ℝ) ^ n / (n : ℝ) ^ (s + t)) := by
            field_simp [ne_of_gt hn_pos, ne_of_gt hn'_pos]
    have hfinal :
        (C.card : ℝ) ≤ (A / μ + K / (n : ℝ)) * ((q : ℝ) ^ n / (n : ℝ) ^ (s + t)) := by
      calc
        (C.card : ℝ)
          ≤ (q : ℝ) ^ r * ((A / μ' + K / (n' : ℝ)) * ((q : ℝ) ^ n' / (n' : ℝ) ^ (s + t))) :=
            hC_real
        _ = ((A / μ') * ((n : ℝ) / (n' : ℝ)) ^ (s + t) +
              (K / (n' : ℝ)) * ((n : ℝ) / (n' : ℝ)) ^ (s + t)) *
              ((q : ℝ) ^ n / (n : ℝ) ^ (s + t)) := hrewrite
        _ ≤ (A / μ + K / (n : ℝ)) * ((q : ℝ) ^ n / (n : ℝ) ^ (s + t)) := by
            gcongr
    have hA_μ :
        A / μ =
          ((2 * s : ℕ) : ℝ) ^ s * ((4 * t : ℕ) : ℝ) ^ t * ((b * q : ℕ) : ℝ) ^ (s + t) /
            (μ * (q : ℝ) ^ (s * b) * ((q : ℝ) - 1) ^ (s + t)) := by
      dsimp only [A]
      ring
    simpa [hA_μ, K] using hfinal

end Papers.arxiv_2507_04806
