module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Couronné, Sandro Gallo, Leonardo T.
   Rolla, "The critical curve of long-range percolation on oriented trees", arXiv:2510.03922,
   https://arxiv.org/abs/2510.03922v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2510_03922.YaglomLimit


/-!
# Explicit $l = 1, k = 2$ Curve Formula and Convexity Conjecture

This module formalizes the remaining results of Couronné, Gallo, and Rolla (`arXiv:2510.03922`,
Sections 1 and 3):

1. **Explicit curves for $l = 1, k = 2$ (Section 1, `\eqref{eq:pcexplicit}` and line 176)**:
   `qc_one_two_eq`, `pc_one_two_eq`, and `twoEdgeProb_pc_one_two_mem_criticalSurface`.
2. **Section 3 ansatz and Conjecture `conj:convexity`**:
   - `AssumptionConjectureLiteral` (literal line 706 statement) and
     `not_assumptionConjectureLiteral` (disproof for all $d \ge 2, k \ge 2$ at $n = k + 1$).
   - `AssumptionConjecture` (the asymptotic small-$p$ ansatz $r_n^{(M)}(p, q) \le C p$ for
     $n \ge N(p, q)$) and `assumptionConjecture_two` (unconditional verification at $k = 2$).
   - `ConjectureConvexity` (Section 1 Conjecture `conj:convexity`, line 255, with
     $\delta \le d^{-1}$).
   - `hasDerivWithinAt_qc_zero_of_assumption` ($q_c'(0) = -d^{1-k}$ under
     `AssumptionConjecture`) and `conjectureConvexity_of_assumption`.
   - `conjectureConvexity_two` (unconditional verification of `conj:convexity` at $k = 2$,
     Section 1, line 252).

## Main declarations

- `Papers.arxiv_2510_03922.qc_one_two_eq`: explicit formula for $q_c(p)$ at
  $l = 1, k = 2$.
- `Papers.arxiv_2510_03922.pc_one_two_eq` and
  `Papers.arxiv_2510_03922.twoEdgeProb_pc_one_two_mem_criticalSurface`: equation
  `\eqref{eq:pcexplicit}` for $p_c(q)$ and critical surface membership at $l = 1, k = 2$.
- `Papers.arxiv_2510_03922.AssumptionConjectureLiteral` and
  `Papers.arxiv_2510_03922.not_assumptionConjectureLiteral`: literal line 706 bound and its
  disproof at $n = k + 1$.
- `Papers.arxiv_2510_03922.AssumptionConjecture` and
  `Papers.arxiv_2510_03922.assumptionConjecture_two`: repaired asymptotic assumption
  `\eqref{eq:assumption_conjecture}` and unconditional verification for $k = 2$.
- `Papers.arxiv_2510_03922.ConjectureConvexity`: Conjecture `conj:convexity`
  ($\delta \le d^{-1}$).
- `Papers.arxiv_2510_03922.hasDerivWithinAt_qc_zero_of_assumption`: $q_c'(0) = -d^{1-k}$.
- `Papers.arxiv_2510_03922.conjectureConvexity_of_assumption`: conditional proof of
  `ConjectureConvexity`.
- `Papers.arxiv_2510_03922.conjectureConvexity_two`: unconditional proof of `ConjectureConvexity`
  for $k = 2$.

## Source correspondence

- `multirange251208.tex`, Section 1 (lines 170–176
  `\eqref{eq:pcexplicit}`, lines 250–260 `conj:convexity`) and Section 3 (lines 699–786,
  `\eqref{eq:assumption_conjecture}`).

## Formalization Notes

- In `multirange251208.tex`, Section 3 (line 706,
  `\eqref{eq:assumption_conjecture}`) states the bound
  $\mathbb{P}(Y_{n-k} = 1 \mid Y_{n-1} = 1) \le C(k, d) p$ for **all** $n > k$ (and all
  $p < \frac{1}{2d}$, $\frac{1}{2d^k} < q < \frac{2}{d^k}$). This fails at $n = k + 1$ for every
  $d \ge 2, k \ge 2$ (`not_assumptionConjectureLiteral`): on horizon $M = k + 1$ with
  $q = d^{-k}$, opening the two length-$k$ edges from depth $1$ and depth $k$ gives
  $r_{k+1}^{(k+1)}(p, q) \ge q^2 = d^{-2k}$, exceeding $C p$ for small $p$. Section 3 uses the
  asymptotic small-$p$ form `AssumptionConjecture` (holding for $n \ge N(p, q)$), which is proved
  unconditionally for $k = 2$ (`assumptionConjecture_two`).
-/

@[expose] public section

open Filter MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal unitInterval Finset

namespace Papers.arxiv_2510_03922

/-! ### 1. Explicit formula for $q_c(p)$ when $l = 1, k = 2$ (Section 1, line 176) -/

section ExplicitOneTwo

/-- **Explicit formula for $q_c(p)$ at $l = 1, k = 2$ (`arXiv:2510.03922`, Section 1, line 176)**:
For every $d \ge 2$ and $p \in [0, 1/d)$,
$$q_c(p) = \frac{1}{2d} + \frac{1}{2d^2} -
  \frac{\sqrt{(d - 1)(3dp + d + p - 1)}}{2d^2 \sqrt{1 - p}}.$$ -/
theorem qc_one_two_eq (d : ℕ) (hd : 2 ≤ d) (p : unitInterval) (hp : (p : ℝ) < 1 / (d : ℝ)) :
    qc d 1 2 p =
      1 / (2 * (d : ℝ)) + 1 / (2 * (d : ℝ) ^ 2) -
        Real.sqrt (((d : ℝ) - 1) * (3 * (d : ℝ) * (p : ℝ) + (d : ℝ) + (p : ℝ) - 1)) /
          (2 * (d : ℝ) ^ 2 * Real.sqrt (1 - (p : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  by_cases hp0 : (p : ℝ) = 0
  · have hp_zero : p = 0 := Subtype.ext hp0
    rw [hp_zero, qc_zero_eq d hd zero_lt_one (by omega : 1 < 2), Set.Icc.coe_zero]
    have hrad0 : ((d : ℝ) - 1) * (3 * (d : ℝ) * 0 + (d : ℝ) + 0 - 1) = ((d : ℝ) - 1) ^ 2 := by ring
    rw [hrad0, Real.sqrt_sq hd1_pos.le, sub_zero, Real.sqrt_one, mul_one]
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp [hd_ne]
    ring
  · have hp_pos : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm hp0)
    have h1p_pos : 0 < 1 - (p : ℝ) := by
      have hinv_lt1 : 1 / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by linarith)
      linarith
    have hrad_nonneg : 0 ≤ ((d : ℝ) - 1) * (3 * (d : ℝ) * (p : ℝ) + (d : ℝ) + (p : ℝ) - 1) := by
      refine mul_nonneg hd1_pos.le ?_
      nlinarith [p.2.1]
    have hq_pos : 0 < qc d 1 2 p := by
      have hlb := prop_easybounds_lower d hd zero_lt_one (by omega : 1 < 2) p
        (by simpa [pow_one] using hp.le)
      have hpd_lt1 : (p : ℝ) * (d : ℝ) ^ 1 < 1 := by
        rw [pow_one]
        have := mul_lt_mul_of_pos_right hp hd_pos
        rwa [div_mul_cancel₀ 1 hd_pos.ne'] at this
      exact lt_of_lt_of_le (div_pos (by linarith) (by positivity)) hlb
    have hq_le_inv2 : qc d 1 2 p ≤ 1 / (d : ℝ) ^ 2 := by
      have h0 := qc_zero_eq d hd zero_lt_one (by omega : 1 < 2)
      have hp_ge0 : (0 : unitInterval) ≤ p := Subtype.coe_le_coe.mp p.2.1
      have hanti := qc_antitone d hd zero_lt_one (by omega : 1 < 2) hp_ge0
      linarith
    have hq_lt1 : qc d 1 2 p < 1 := by
      have hd2_gt1 : (1 : ℝ) < (d : ℝ) ^ 2 := by nlinarith
      have : 1 / (d : ℝ) ^ 2 < 1 := (div_lt_one (by positivity)).mpr hd2_gt1
      linarith
    let q : unitInterval := ⟨qc d 1 2 p, hq_pos.le, hq_lt1.le⟩
    have hrho : rhoQ (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) = (d : ℝ)⁻¹ :=
      rhoQ_twoEdge_qc_eq d hd zero_lt_one (by omega : 1 < 2) p hp_pos hq_pos
    have hroot : (transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2)).charpoly.eval
        ((d : ℝ)⁻¹) = 0 := by
      have hr := rhoQ_isRoot_charpoly (twoEdgeLengths 1 2) (twoEdgeProb p q) (by omega : 0 < 2)
      rwa [hrho, Polynomial.IsRoot.def] at hr
    rw [charpoly_twoEdge_one_two_eval_inv_d] at hroot
    have hq_lt_mid : (q : ℝ) < (d + 1 : ℝ) / (2 * (d : ℝ) ^ 2) := by
      have hq_le' : (q : ℝ) ≤ 1 / (d : ℝ) ^ 2 := hq_le_inv2
      have h1 : 1 / (d : ℝ) ^ 2 < (d + 1 : ℝ) / (2 * (d : ℝ) ^ 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hdiff_pos : 0 < (d + 1 : ℝ) / (2 * (d : ℝ) ^ 2) - (q : ℝ) := by linarith
    have hsq_eq :
        ((d + 1 : ℝ) / (2 * (d : ℝ) ^ 2) - (q : ℝ)) ^ 2 =
          (((d : ℝ) - 1) * (3 * (d : ℝ) * (p : ℝ) + (d : ℝ) + (p : ℝ) - 1)) /
            ((2 * (d : ℝ) ^ 2) ^ 2 * (1 - (p : ℝ))) := by
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      have h1p_ne : 1 - (p : ℝ) ≠ 0 := h1p_pos.ne'
      have hroot_mul :
          ((q : ℝ) ^ 2 - (q : ℝ) / (d : ℝ) - (q : ℝ) / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 3 -
            (p : ℝ) * ((q : ℝ) ^ 2 - (q : ℝ) / (d : ℝ) - (q : ℝ) / (d : ℝ) ^ 2 +
              1 / (d : ℝ) ^ 2)) * (4 * (d : ℝ) ^ 4) = 0 := by
        rw [hroot, zero_mul]
      have hden_ne : (2 * (d : ℝ) ^ 2) ^ 2 * (1 - (p : ℝ)) ≠ 0 := by positivity
      rw [eq_div_iff hden_ne]
      field_simp [hd_ne, h1p_ne] at hroot_mul ⊢
      linarith
    have hsqrt_eq :
        (d + 1 : ℝ) / (2 * (d : ℝ) ^ 2) - (q : ℝ) =
          Real.sqrt (((d : ℝ) - 1) * (3 * (d : ℝ) * (p : ℝ) + (d : ℝ) + (p : ℝ) - 1)) /
            (2 * (d : ℝ) ^ 2 * Real.sqrt (1 - (p : ℝ))) := by
      have h1 : (d + 1 : ℝ) / (2 * (d : ℝ) ^ 2) - (q : ℝ) =
          Real.sqrt (((d + 1 : ℝ) / (2 * (d : ℝ) ^ 2) - (q : ℝ)) ^ 2) :=
        (Real.sqrt_sq hdiff_pos.le).symm
      rw [h1, hsq_eq, Real.sqrt_div hrad_nonneg,
        Real.sqrt_mul (sq_nonneg (2 * (d : ℝ) ^ 2)), Real.sqrt_sq (by positivity)]
    have hsplit : (d + 1 : ℝ) / (2 * (d : ℝ) ^ 2) =
        1 / (2 * (d : ℝ)) + 1 / (2 * (d : ℝ) ^ 2) := by
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      field_simp [hd_ne]
    change (q : ℝ) = _
    linarith

/-- **Equation `\eqref{eq:pcexplicit}` of `arXiv:2510.03922`**:
For every $d \ge 2$ and $q \in [0, 1/d^2)$,
$$p_c(q) = \frac{q^2 - \frac{q}{d} - \frac{q}{d^2} + \frac{1}{d^3}}{q^2 - \frac{q}{d} -
\frac{q}{d^2} + \frac{1}{d^2}}.$$ -/
theorem pc_one_two_eq (d : ℕ) (hd : 2 ≤ d) (q : unitInterval)
    (hq : (q : ℝ) < 1 / (d : ℝ) ^ 2) :
    pc d 1 2 q =
      ((q : ℝ) ^ 2 - (q : ℝ) / d - (q : ℝ) / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 3) /
        ((q : ℝ) ^ 2 - (q : ℝ) / d - (q : ℝ) / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 2) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos hd_pos 2
  have hden_pos : 0 < (q : ℝ) ^ 2 - (q : ℝ) / d - (q : ℝ) / (d : ℝ) ^ 2 + 1 / (d : ℝ) ^ 2 := by
    have h1 : (q : ℝ) / d + (q : ℝ) / (d : ℝ) ^ 2 < 1 / (d : ℝ) ^ 2 := by
      have hsum_lt : (q : ℝ) / d + (q : ℝ) / (d : ℝ) ^ 2 ≤
          (1 / (d : ℝ) ^ 2) / d + (1 / (d : ℝ) ^ 2) / (d : ℝ) ^ 2 := by
        gcongr
      have hlt_one : 1 / (d : ℝ) + 1 / (d : ℝ) ^ 2 < 1 := by
        have h1d : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd_ge2
        have h1d2 : 1 / (d : ℝ) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by nlinarith)
        linarith
      calc (q : ℝ) / d + (q : ℝ) / (d : ℝ) ^ 2
          ≤ (1 / (d : ℝ) ^ 2) / d + (1 / (d : ℝ) ^ 2) / (d : ℝ) ^ 2 := hsum_lt
        _ = (1 / (d : ℝ) + 1 / (d : ℝ) ^ 2) / (d : ℝ) ^ 2 := by ring
        _ < 1 / (d : ℝ) ^ 2 := div_lt_div_of_pos_right hlt_one hd2_pos
    linarith [sq_nonneg (q : ℝ)]
  by_cases hq0 : (q : ℝ) = 0
  · have hq_zero : q = 0 := Subtype.ext hq0
    rw [hq_zero, pc_zero_eq d hd zero_lt_one (by omega : 1 < 2), Set.Icc.coe_zero]
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp [hd_ne]
    ring
  · have hq_pos : 0 < (q : ℝ) := lt_of_le_of_ne q.2.1 (Ne.symm hq0)
    have hlen_def : twoEdgeLengths 1 2 = ![1, 2] := rfl
    have hk_mono : StrictMono (twoEdgeLengths 1 2) := by
      intro a b hab; rw [hlen_def]; fin_cases a <;> fin_cases b <;> simp_all
    have hk_pos : ∀ j : Fin 2, 0 < twoEdgeLengths 1 2 j := fun j ↦ by
      rw [hlen_def]; fin_cases j <;> simp
    have hk_le : ∀ j : Fin 2, twoEdgeLengths 1 2 j ≤ 2 := fun j ↦ by
      rw [hlen_def]; fin_cases j <;> simp
    have hrho0_lt : rhoQ (twoEdgeLengths 1 2) (twoEdgeProb 0 q) (km := 2) < (d : ℝ)⁻¹ := by
      rw [rhoQ_twoEdge_p_zero d hd zero_lt_one (by omega : 1 < 2) q]
      have h1 : (q : ℝ) ^ ((2 : ℝ)⁻¹) < (1 / (d : ℝ) ^ 2) ^ ((2 : ℝ)⁻¹) :=
        Real.rpow_lt_rpow q.2.1 hq (by norm_num)
      have h2 : (1 / (d : ℝ) ^ 2) ^ ((2 : ℝ)⁻¹) = (d : ℝ)⁻¹ := by
        rw [one_div, ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_neg hd_pos.le,
          ← Real.rpow_mul hd_pos.le]
        norm_num
        exact Real.rpow_neg_one (d : ℝ)
      linarith
    have hcont : Continuous (fun p : unitInterval ↦
        rhoQ (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2)) := by
      refine (continuous_rhoQ (twoEdgeLengths 1 2) (by omega : 0 < 2)).comp ?_
      refine continuous_pi fun j ↦ ?_
      fin_cases j
      · exact continuous_id
      · exact continuous_const
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp
      (isOpen_lt hcont continuous_const) 0 hrho0_lt
    have hpc_pos : 0 < pc d 1 2 q := by
      have hinv_d_pos : 0 < 1 / (d : ℝ) := by positivity
      refine lt_of_lt_of_le (lt_min hδ_pos hinv_d_pos) ?_
      refine le_csInf (pc_supercritSet_nonempty d hd zero_lt_one (by omega : 1 < 2) q) ?_
      rintro r ⟨hr0, hr1, htr⟩
      by_contra hlt_r
      push Not at hlt_r
      let pr : unitInterval := Set.projIcc 0 1 zero_le_one r
      have hpr_val : (pr : ℝ) = r :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩)
      have hdist : dist pr 0 < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg pr.2.1,
          hpr_val]
        exact lt_of_lt_of_le hlt_r (min_le_left _ _)
      have h0 := theta_eq_zero_of_rhoQ_lt_inv_d d hd (twoEdgeLengths 1 2) hk_mono hk_pos hk_le
        (twoEdgeProb pr q) (by omega : 0 < 2) (hball hdist)
      change thetaTwo d 1 2 pr q = 0 at h0
      linarith
    have hpc_lt1 : pc d 1 2 q < 1 := by
      have hlt_inv := pc_lt_inv_d_pow d hd zero_lt_one (by omega : 1 < 2) q hq_pos
      have h1_lt_d : (1 : ℝ) / (d : ℝ) ^ 1 < 1 := by
        rw [pow_one, div_lt_one hd_pos]; linarith
      exact hlt_inv.trans h1_lt_d
    let pc_u : unitInterval := ⟨pc d 1 2 q, hpc_pos.le, hpc_lt1.le⟩
    have hrho : rhoQ (twoEdgeLengths 1 2) (twoEdgeProb pc_u q) (km := 2) = (d : ℝ)⁻¹ :=
      rhoQ_twoEdge_pc_eq d hd zero_lt_one (by omega : 1 < 2) q hq_pos hpc_pos
    have hroot : (transMatrix (twoEdgeLengths 1 2) (twoEdgeProb pc_u q) (km := 2)).charpoly.eval
        ((d : ℝ)⁻¹) = 0 := by
      have hr := rhoQ_isRoot_charpoly (twoEdgeLengths 1 2) (twoEdgeProb pc_u q) (by omega : 0 < 2)
      rwa [hrho, Polynomial.IsRoot.def] at hr
    rw [charpoly_twoEdge_one_two_eval_inv_d] at hroot
    change (pc_u : ℝ) = _
    rw [eq_div_iff hden_pos.ne']
    linarith

/-- For $d \ge 2$ and $q \in [0, 1/d^2)$, the point `(p_c(q), q)` lies on the critical surface
`criticalSurface d (twoEdgeLengths 1 2)`. -/
theorem twoEdgeProb_pc_one_two_mem_criticalSurface (d : ℕ) (hd : 2 ≤ d) (q : unitInterval)
    (hq : (q : ℝ) < 1 / (d : ℝ) ^ 2) :
    let pc_u : unitInterval := ⟨pc d 1 2 q, pc_nonneg d 1 2 q, pc_le_one d 1 2 q⟩
    twoEdgeProb pc_u q ∈ criticalSurface d (twoEdgeLengths 1 2) := by
  intro pc_u
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hpc_pos : 0 < (pc_u : ℝ) := by
    by_cases hq0 : (q : ℝ) = 0
    · have hq_zero : q = 0 := Subtype.ext hq0
      change 0 < pc d 1 2 q
      rw [hq_zero, pc_zero_eq d hd zero_lt_one (by omega : 1 < 2)]
      positivity
    · have hq_pos : 0 < (q : ℝ) := lt_of_le_of_ne q.2.1 (Ne.symm hq0)
      have hlen_def : twoEdgeLengths 1 2 = ![1, 2] := rfl
      have hk_mono : StrictMono (twoEdgeLengths 1 2) := by
        intro a b hab; rw [hlen_def]; fin_cases a <;> fin_cases b <;> simp_all
      have hk_pos : ∀ j : Fin 2, 0 < twoEdgeLengths 1 2 j := fun j ↦ by
        rw [hlen_def]; fin_cases j <;> simp
      have hk_le : ∀ j : Fin 2, twoEdgeLengths 1 2 j ≤ 2 := fun j ↦ by
        rw [hlen_def]; fin_cases j <;> simp
      have hrho0_lt : rhoQ (twoEdgeLengths 1 2) (twoEdgeProb 0 q) (km := 2) < (d : ℝ)⁻¹ := by
        rw [rhoQ_twoEdge_p_zero d hd zero_lt_one (by omega : 1 < 2) q]
        have h1 : (q : ℝ) ^ ((2 : ℝ)⁻¹) < (1 / (d : ℝ) ^ 2) ^ ((2 : ℝ)⁻¹) :=
          Real.rpow_lt_rpow q.2.1 hq (by norm_num)
        have h2 : (1 / (d : ℝ) ^ 2) ^ ((2 : ℝ)⁻¹) = (d : ℝ)⁻¹ := by
          rw [one_div, ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_neg hd_pos.le,
            ← Real.rpow_mul hd_pos.le]
          norm_num
          exact Real.rpow_neg_one (d : ℝ)
        linarith
      have hcont : Continuous (fun p : unitInterval ↦
          rhoQ (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2)) := by
        refine (continuous_rhoQ (twoEdgeLengths 1 2) (by omega : 0 < 2)).comp ?_
        refine continuous_pi fun j ↦ ?_
        fin_cases j
        · exact continuous_id
        · exact continuous_const
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp
        (isOpen_lt hcont continuous_const) 0 hrho0_lt
      change 0 < pc d 1 2 q
      refine lt_of_lt_of_le (lt_min hδ_pos (by positivity : 0 < 1 / (d : ℝ))) ?_
      refine le_csInf (pc_supercritSet_nonempty d hd zero_lt_one (by omega : 1 < 2) q) ?_
      rintro r ⟨hr0, hr1, htr⟩
      by_contra hlt_r
      push Not at hlt_r
      let pr : unitInterval := Set.projIcc 0 1 zero_le_one r
      have hpr_val : (pr : ℝ) = r :=
        congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hr0.le, hr1.le⟩)
      have hdist : dist pr 0 < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg pr.2.1,
          hpr_val]
        exact lt_of_lt_of_le hlt_r (min_le_left _ _)
      have h0 := theta_eq_zero_of_rhoQ_lt_inv_d d hd (twoEdgeLengths 1 2) hk_mono hk_pos hk_le
        (twoEdgeProb pr q) (by omega : 0 < 2) (hball hdist)
      change thetaTwo d 1 2 pr q = 0 at h0
      linarith
  have hpc_lt1 : (pc_u : ℝ) < 1 := by
    have hle_inv : (pc_u : ℝ) ≤ 1 / (d : ℝ) := by
      have hp0 : (0 : unitInterval) ≤ q := Subtype.coe_le_coe.mp q.2.1
      have hanti := pc_antitone d hd zero_lt_one (by omega : 1 < 2) hp0
      have h0 := pc_zero_eq d hd zero_lt_one (by omega : 1 < 2)
      rw [pow_one] at h0
      change pc d 1 2 q ≤ 1 / (d : ℝ)
      linarith
    have hinv_lt1 : 1 / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by linarith)
    exact lt_of_le_of_lt hle_inv hinv_lt1
  rw [criticalSurface_def]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let p1_val : ℝ := min ((pc_u : ℝ) + ε / 2) (((pc_u : ℝ) + 1) / 2)
    have hp1_gt : (pc_u : ℝ) < p1_val := lt_min (by linarith) (by linarith)
    have hp1_pos : 0 < p1_val := lt_trans hpc_pos hp1_gt
    have hp1_lt1 : p1_val < 1 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    let p1 : unitInterval := ⟨p1_val, hp1_pos.le, hp1_lt1.le⟩
    refine ⟨twoEdgeProb p1 q, ?_, ?_⟩
    · exact thetaTwo_pos_of_gt_pc (pc_supercritSet_nonempty d hd zero_lt_one (by omega : 1 < 2) q)
        hp1_gt
    · rw [dist_pi_lt_iff hε]
      intro j
      fin_cases j
      · change dist pc_u p1 < ε
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        have hp1_le : p1_val ≤ (pc_u : ℝ) + ε / 2 := min_le_left _ _
        change -(ε) < (pc_u : ℝ) - (p1 : ℝ) ∧ (pc_u : ℝ) - (p1 : ℝ) < ε
        have hp1_eq : (p1 : ℝ) = p1_val := rfl
        rw [hp1_eq]
        constructor <;> linarith
      · change dist q q < ε
        simpa using hε
  · rw [Metric.mem_closure_iff]
    intro ε hε
    let p0_val : ℝ := max ((pc_u : ℝ) - ε / 2) ((pc_u : ℝ) / 2)
    have hp0_pos : 0 < p0_val := lt_max_of_lt_right (half_pos hpc_pos)
    have hp0_lt : p0_val < (pc_u : ℝ) := max_lt (by linarith) (half_lt_self hpc_pos)
    have hp0_lt1 : p0_val < 1 := lt_trans hp0_lt hpc_lt1
    let p0 : unitInterval := ⟨p0_val, hp0_pos.le, hp0_lt1.le⟩
    refine ⟨twoEdgeProb p0 q, ?_, ?_⟩
    · exact thetaTwo_eq_zero_of_lt_pc hp0_pos hp0_lt1 hp0_lt
    · rw [dist_pi_lt_iff hε]
      intro j
      fin_cases j
      · change dist pc_u p0 < ε
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        have hp0_ge : (pc_u : ℝ) - ε / 2 ≤ p0_val := le_max_left _ _
        change -(ε) < (pc_u : ℝ) - (p0 : ℝ) ∧ (pc_u : ℝ) - (p0 : ℝ) < ε
        have hp0_eq : (p0 : ℝ) = p0_val := rfl
        rw [hp0_eq]
        constructor <;> linarith
      · change dist q q < ε
        simpa using hε

end ExplicitOneTwo

/-! ### 2. Section 3 ansatz (`\eqref{eq:assumption_conjecture}`) and `conj:convexity` -/

section SectionThreeAssumption

/-- **Literal Section 3 Assumption (`\eqref{eq:assumption_conjecture}`) of `arXiv:2510.03922`**:
The paper (Section 3, line 706) states verbatim: for fixed $d \ge 2$, $m = 2$, $l = 1$, and
$k \ge 2$, there exists $C(k, d) > 0$ such that for all $p < \frac{1}{2d}$,
$\frac{1}{2d^k} < q < \frac{2}{d^k}$, and **all** $n > k$ (realized on any window $[0, M]$ with
$M \ge n$),
$$\mathbb{P}(Y_{n-k} = 1 \mid Y_{n-1} = 1) \le C(k, d) p.$$
As proved in `not_assumptionConjectureLiteral`, this literal formulation fails at $M = n = k + 1$
for every $d \ge 2$ and $k \ge 2$. -/
def AssumptionConjectureLiteral (d : ℕ) (hd : 2 ≤ d) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (p q : unitInterval),
      (p : ℝ) < 1 / (2 * (d : ℝ)) →
      1 / (2 * (d : ℝ) ^ k) < (q : ℝ) →
      (q : ℝ) < 2 / (d : ℝ) ^ k →
      ∀ M n : ℕ, k < n → n ≤ M →
        condBackReachProb d hd 1 k p q M n ≤ C * (p : ℝ)

private lemma d_pow_ge_four (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k) :
    (0 : ℝ) < d ∧ (2 : ℝ) ≤ d ∧ (0 : ℝ) < (d : ℝ) ^ k ∧ (4 : ℝ) ≤ (d : ℝ) ^ k := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd_pos k
  have hdk_ge4 : (4 : ℝ) ≤ (d : ℝ) ^ k := by
    have h1 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h2 : (2 : ℝ) ^ k ≤ (d : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hd_ge2 k
    linarith
  exact ⟨hd_pos, hd_ge2, hdk_pos, hdk_ge4⟩

/-- **Disproof of literal line 706 (`arXiv:2510.03922`, Section 3,
`\eqref{eq:assumption_conjecture}`)**:
For every $d \ge 2$ and $k \ge 2$, `AssumptionConjectureLiteral d hd k` is false (even restricted
to $p > 0$). At $M = n = k + 1$ and $q = d^{-k} \in (\frac{1}{2d^k}, \frac{2}{d^k})$, opening the
two distinct length-$k$ edges `(rayVertex 1, rayVertex (k + 1))` and
`(rayVertex k, rayVertex (2 * k))` makes $Y_{k+1 - k}^{(k+1)} = Y_1^{(k+1)} = 1$ and
$Y_{k+1 - 1}^{(k+1)} = Y_k^{(k+1)} = 1$, so $r_{k+1}^{(k+1)}(p, q) \ge q^2 = d^{-2k} > C p$
for sufficiently small $p > 0$. -/
theorem not_assumptionConjectureLiteral (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k) :
    ¬ AssumptionConjectureLiteral d hd k := by
  rintro ⟨C, hC, hAssump⟩
  obtain ⟨hd_pos, hd_ge2, hdk_pos, hdk_ge4⟩ := d_pow_ge_four d hd hk
  let q_val : ℝ := 1 / (d : ℝ) ^ k
  have hq_pos : 0 < q_val := by positivity
  have hq_lt1 : q_val < 1 := by
    dsimp [q_val]
    rw [div_lt_one hdk_pos]
    linarith
  let q : unitInterval := ⟨q_val, hq_pos.le, hq_lt1.le⟩
  have hq_low : 1 / (2 * (d : ℝ) ^ k) < (q : ℝ) := by
    dsimp [q, q_val]
    rw [div_lt_div_iff₀ (by positivity) hdk_pos]
    linarith
  have hq_high : (q : ℝ) < 2 / (d : ℝ) ^ k := by
    dsimp [q, q_val]
    rw [div_lt_div_iff₀ hdk_pos hdk_pos]
    linarith
  let p_val : ℝ := min (1 / (4 * (d : ℝ))) (1 / (2 * (C + 1) * (d : ℝ) ^ (2 * k)))
  have hp_pos : 0 < p_val := by dsimp [p_val]; positivity
  have hp_lt_2d : p_val < 1 / (2 * (d : ℝ)) := by
    refine lt_of_le_of_lt (min_le_left _ _) ?_
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hp_lt1 : p_val < 1 := by
    have : 1 / (2 * (d : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    exact lt_trans hp_lt_2d this
  let p : unitInterval := ⟨p_val, hp_pos.le, hp_lt1.le⟩
  have hbound := hAssump p q hp_lt_2d hq_low hq_high (k + 1) (k + 1) (by omega) le_rfl
  let len := twoEdgeLengths 1 k
  let prob := twoEdgeProb p q
  have hlen_def : len = ![1, k] := rfl
  have hk_mono : StrictMono len := by
    intro a b hab; rw [hlen_def]; fin_cases a <;> fin_cases b <;> simp_all
    omega
  have hlen1 : len 1 = k := rfl
  have hprob1 : prob 1 = q := rfl
  let e₁ : LongRangeEdge d len :=
    LongRangeEdge.mk' (rayVertex d hd 1) (rayVertex d hd (1 + k)) 1
      ((rayVertex_isPrefix_iff d hd _ _).mpr (Nat.le_add_right 1 k))
      (by simp only [rayVertex_length, hlen1])
  let e₂ : LongRangeEdge d len :=
    LongRangeEdge.mk' (rayVertex d hd k) (rayVertex d hd (k + k)) 1
      ((rayVertex_isPrefix_iff d hd _ _).mpr (Nat.le_add_right k k))
      (by simp only [rayVertex_length, hlen1])
  have he12_ne : e₁ ≠ e₂ := by
    intro h
    have hv := congrArg (fun e : LongRangeEdge d len ↦ e.1.1.length) h
    simp only [e₁, e₂, LongRangeEdge.mk'_fst, rayVertex_length] at hv
    omega
  have htype₁ : e₁.typeIdx = 1 :=
    LongRangeEdge.typeIdx_mk' hk_mono _ _ 1 _ _
  have htype₂ : e₂.typeIdx = 1 :=
    LongRangeEdge.typeIdx_mk' hk_mono _ _ 1 _ _
  have hS_sub : { ω : LongRangeEdge d len → Bool | ω e₁ = true ∧ ω e₂ = true } ⊆
      { ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - k) ω = true } ∩
      { ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - 1) ω = true } := by
    intro ω ⟨hω1, hω2⟩
    have hidx_k : (((k + 1 : ℕ) : ℤ) - k) = 1 := by omega
    have hidx_1 : (((k + 1 : ℕ) : ℤ) - 1) = k := by omega
    refine ⟨?_, ?_⟩
    · simp only [Set.mem_ofPred_eq]
      rw [hidx_k, rayBackReach_eq_true_iff_of_pos d hd len (k + 1) (by omega)]
      refine ⟨k + k, by omega, Relation.ReflTransGen.single ?_⟩
      have hsub1 : k + 1 - Int.toNat 1 = k := by omega
      rw [hsub1]
      exact ⟨e₂.2, hω2⟩
    · simp only [Set.mem_ofPred_eq]
      rw [hidx_1, rayBackReach_eq_true_iff_of_pos d hd len (k + 1) (by omega)]
      refine ⟨1 + k, by omega, Relation.ReflTransGen.single ?_⟩
      have hsubk : k + 1 - Int.toNat (k : ℤ) = 1 := by omega
      rw [hsubk]
      exact ⟨e₁.2, hω1⟩
  have hind : IndepFun (fun ω : LongRangeEdge d len → Bool ↦ ω e₁)
      (fun ω : LongRangeEdge d len → Bool ↦ ω e₂) (percMeasure d len prob) := by
    have hdisj : Disjoint ({e₁} : Set (LongRangeEdge d len)) {e₂} :=
      Set.disjoint_singleton.mpr he12_ne
    have hind_rest := indepFun_domRestrict_bernoulliProdMeasure
      (edgeProbVec d len prob) hdisj
    rw [← percMeasure_def] at hind_rest
    exact hind_rest.comp (measurable_pi_apply ⟨e₁, Set.mem_singleton e₁⟩)
      (measurable_pi_apply ⟨e₂, Set.mem_singleton e₂⟩)
  have hprob_e : ∀ e : LongRangeEdge d len, e.typeIdx = 1 →
      (percMeasure d len prob).real { ω | ω e = true } = (q : ℝ) := by
    intro e he
    rw [percMeasure_def, bernoulliProdMeasure_real_eval_true, edgeProbVec_apply, he, hprob1]
  have hinter_pair :
      (percMeasure d len prob).real { ω | ω e₁ = true ∧ ω e₂ = true } = (q : ℝ) ^ 2 := by
    have hpre : { ω : LongRangeEdge d len → Bool | ω e₁ = true ∧ ω e₂ = true } =
        (fun ω ↦ ω e₁) ⁻¹' {true} ∩ (fun ω ↦ ω e₂) ⁻¹' {true} := rfl
    rw [hpre, Measure.real,
      (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
        {true} {true} (MeasurableSet.singleton true) (MeasurableSet.singleton true),
      ENNReal.toReal_mul, ← Measure.real, ← Measure.real]
    change (percMeasure d len prob).real { ω | ω e₁ = true } *
        (percMeasure d len prob).real { ω | ω e₂ = true } = (q : ℝ) ^ 2
    rw [hprob_e e₁ htype₁, hprob_e e₂ htype₂, sq]
  have hnum_ge : (q : ℝ) ^ 2 ≤ (percMeasure d len prob).real
      ({ ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - k) ω = true } ∩
       { ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - 1) ω = true }) := by
    rw [← hinter_pair]
    exact measureReal_mono hS_sub
  have hden_le : (percMeasure d len prob).real
      { ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - 1) ω = true } ≤ 1 :=
    measureReal_le_one
  have hden_pos : 0 < (percMeasure d len prob).real
      { ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - 1) ω = true } := by
    have hmono : (percMeasure d len prob).real
        ({ ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - k) ω = true } ∩
         { ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - 1) ω = true }) ≤
        (percMeasure d len prob).real
          { ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - 1) ω = true } :=
      measureReal_mono Set.inter_subset_right
    have hq2_pos : 0 < (q : ℝ) ^ 2 := pow_pos hq_pos 2
    linarith
  have hcond_ge : (q : ℝ) ^ 2 ≤ condBackReachProb d hd 1 k p q (k + 1) (k + 1) := by
    rw [condBackReachProb_def]
    have hdiv_step : (q : ℝ) ^ 2 / 1 ≤
        (percMeasure d len prob).real
          ({ ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - k) ω = true } ∩
           { ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - 1) ω = true }) /
          (percMeasure d len prob).real
            { ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - 1) ω = true } := by
      calc (q : ℝ) ^ 2 / 1
          = (q : ℝ) ^ 2 := div_one _
        _ ≤ (percMeasure d len prob).real
              ({ ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - k) ω = true } ∩
               { ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - 1) ω = true }) := hnum_ge
        _ ≤ (percMeasure d len prob).real
              ({ ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - k) ω = true } ∩
               { ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - 1) ω = true }) /
              (percMeasure d len prob).real
                { ω | rayBackReach d hd len (k + 1) (((k + 1 : ℕ) : ℤ) - 1) ω = true } := by
            rw [le_div_iff₀ hden_pos]
            exact mul_le_of_le_one_right (by exact measureReal_nonneg) hden_le
    linarith [div_one ((q : ℝ) ^ 2)]
  have hCp_lt : C * (p : ℝ) < (q : ℝ) ^ 2 := by
    have hp_le2 : p_val ≤ 1 / (2 * (C + 1) * (d : ℝ) ^ (2 * k)) := min_le_right _ _
    have hq2_eq : (q : ℝ) ^ 2 = 1 / (d : ℝ) ^ (2 * k) := by
      dsimp [q, q_val]
      rw [div_pow, one_pow, ← pow_mul, mul_comm k 2]
    have h1 : C * p_val ≤ C / (2 * (C + 1) * (d : ℝ) ^ (2 * k)) := by
      calc C * p_val ≤ C * (1 / (2 * (C + 1) * (d : ℝ) ^ (2 * k))) :=
            mul_le_mul_of_nonneg_left hp_le2 hC.le
        _ = C / (2 * (C + 1) * (d : ℝ) ^ (2 * k)) := by ring
    have h2 : C / (2 * (C + 1) * (d : ℝ) ^ (2 * k)) < 1 / (d : ℝ) ^ (2 * k) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hd_pos (2 * k)]
    change C * p_val < (q : ℝ) ^ 2
    rw [hq2_eq]
    linarith
  linarith

/-- **Repaired Section 3 Assumption (`\eqref{eq:assumption_conjecture}`) of `arXiv:2510.03922`**:
For fixed $d \ge 2$, $m = 2$, $l = 1$, and $k \ge 2$, there exists a constant $C(k, d) > 0$
such that for all $0 < p < \frac{1}{2d}$ and $\frac{1}{2d^k} < q < \frac{2}{d^k}$, the
asymptotic Yaglom bound
$$\mathbb{P}_{p,q}(Y_{n-k}^{(M)} = 1 \mid Y_{n-1}^{(M)} = 1) \le C(k, d) p$$
holds for all sufficiently large $n$ and all horizons $M \ge n$. This is the asymptotic form used
in lines 734–785 of the paper and holds unconditionally for $k = 2$ (`assumptionConjecture_two`).
-/
def AssumptionConjecture (d : ℕ) (hd : 2 ≤ d) (k : ℕ) : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (p q : unitInterval),
      0 < (p : ℝ) →
      (p : ℝ) < 1 / (2 * (d : ℝ)) →
      1 / (2 * (d : ℝ) ^ k) < (q : ℝ) →
      (q : ℝ) < 2 / (d : ℝ) ^ k →
      ∃ N : ℕ, k ≤ N ∧ ∀ M n : ℕ, N ≤ n → n ≤ M →
        condBackReachProb d hd 1 k p q M n ≤ C * (p : ℝ)

/-- **Unconditional verification of `AssumptionConjecture` for $k = 2$**:
For every $d \ge 2$, `AssumptionConjecture d hd 2` holds with constant $C = 9 d$, combining the
explicit Yaglom bound $r_{p, q} \le 8 d p$ (`yaglomBackRatio_two_le`) with Yaglom convergence
$r_n^{(M)}(p, q) \to r_{p, q}$ (`tendsto_condBackReachProb`). -/
theorem assumptionConjecture_two (d : ℕ) (hd : 2 ≤ d) :
    AssumptionConjecture d hd 2 := by
  refine ⟨9 * (d : ℝ), by positivity, fun p q hp0 hp1 hq0 hq1 ↦ ?_⟩
  have hp_lt1 : (p : ℝ) < 1 := by
    have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
    have : 1 / (2 * (d : ℝ)) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hq_pos : 0 < (q : ℝ) := lt_trans (by positivity) hq0
  have hq_lt1 : (q : ℝ) < 1 := by
    have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
    have hd2_ge4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
    have : 2 / (d : ℝ) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hy_le := yaglomBackRatio_two_le d hd p q hp0 hp1 hq0 hq1
  have hε : 0 < (d : ℝ) * (p : ℝ) := mul_pos (Nat.cast_pos.mpr (by omega)) hp0
  obtain ⟨N, h2N, hN⟩ := tendsto_condBackReachProb d hd (by omega : 2 ≤ 2) hp0 hp_lt1 hq_pos hq_lt1
    ((d : ℝ) * (p : ℝ)) hε
  refine ⟨N, h2N, fun M n hnN hnM ↦ ?_⟩
  have hdist := abs_lt.mp (hN M n hnN hnM)
  linarith

/-- **Conjecture `conj:convexity` of `arXiv:2510.03922` (Section 1, line 255)**:
For the two-edge model ($m = 2$) with $l = 1$ and $k \ge 2$, there exists
$\delta = \delta(k, d) \in (0, d^{-1}]$ such that $p \mapsto q_c(p)$ is not concave on
$[0, \delta]$. (The bound $\delta \le d^{-1}$ restricts $[0, \delta]$ to the critical-curve
domain $[0, 1/d]$ where $q_c(p)$ is nontrivial; on $[0, 1]$ any positive decreasing curve
vanishing at $1/d$ would fail concavity trivially.) -/
def ConjectureConvexity (d k : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ δ ≤ (d : ℝ)⁻¹ ∧
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) δ)
      (fun x : ℝ ↦ qc d 1 k (Set.projIcc 0 1 zero_le_one x))

end SectionThreeAssumption

/-! ### 3. Conditional proof of $q_c'(0) = -d^{1-k}$ and Conjecture `conj:convexity` -/

section ConditionalConvexity

/-- Upper bound on $q_c(p)$ for small $p > 0$ under `AssumptionConjecture`:
$$q_c(p) \le \frac{1 - p d}{d^k - C p^2 d}.$$ -/
theorem qc_le_of_assumption (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k)
    {C : ℝ} (hC : 0 < C)
    (hAssump : ∀ (p q : unitInterval),
      0 < (p : ℝ) →
      (p : ℝ) < 1 / (2 * (d : ℝ)) →
      1 / (2 * (d : ℝ) ^ k) < (q : ℝ) →
      (q : ℝ) < 2 / (d : ℝ) ^ k →
      ∃ N : ℕ, k ≤ N ∧ ∀ M n : ℕ, N ≤ n → n ≤ M →
        condBackReachProb d hd 1 k p q M n ≤ C * (p : ℝ))
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp_lt : (p : ℝ) < 1 / (4 * (d : ℝ)))
    (hCp : C * (p : ℝ) ≤ 1)
    (hCp2 : C * (p : ℝ) ^ 2 * (d : ℝ) < (d : ℝ) ^ k / 4) :
    qc d 1 k p ≤ (1 - (p : ℝ) * (d : ℝ)) / ((d : ℝ) ^ k - C * (p : ℝ) ^ 2 * (d : ℝ)) := by
  obtain ⟨hd_pos, hd_ge2, hdk_pos, hdk_ge4⟩ := d_pow_ge_four d hd hk
  have hpd_lt : (p : ℝ) * (d : ℝ) < 1 / 4 := by
    have := mul_lt_mul_of_pos_right hp_lt hd_pos
    have hrhs : 1 / (4 * (d : ℝ)) * (d : ℝ) = 1 / 4 := by field_simp [hd_pos.ne']
    linarith
  have hden_pos : 0 < (d : ℝ) ^ k - C * (p : ℝ) ^ 2 * (d : ℝ) := by linarith
  have hCp2_nonneg : 0 ≤ C * (p : ℝ) ^ 2 * (d : ℝ) := by positivity
  let u : ℝ := (1 - (p : ℝ) * (d : ℝ)) / ((d : ℝ) ^ k - C * (p : ℝ) ^ 2 * (d : ℝ))
  have hpd_nonneg : 0 ≤ (p : ℝ) * (d : ℝ) := mul_nonneg p.2.1 hd_pos.le
  have hu_gt_low : 1 / (2 * (d : ℝ) ^ k) < u := by
    dsimp [u]
    rw [div_lt_div_iff₀ (by positivity) hden_pos]
    have h1 : (3 / 4 : ℝ) * (d : ℝ) ^ k < (1 - (p : ℝ) * (d : ℝ)) * (d : ℝ) ^ k :=
      mul_lt_mul_of_pos_right (by linarith) hdk_pos
    nlinarith
  have hu_lt_high : u < 2 / (d : ℝ) ^ k := by
    dsimp [u]
    rw [div_lt_div_iff₀ hden_pos hdk_pos]
    have h1 : (1 - (p : ℝ) * (d : ℝ)) * (d : ℝ) ^ k ≤ 1 * (d : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (by linarith) hdk_pos.le
    linarith
  have h2dk_le1 : 2 / (d : ℝ) ^ k ≤ 1 := by
    rw [div_le_one hdk_pos]
    linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let q_val : ℝ := min (u + ε) ((u + 2 / (d : ℝ) ^ k) / 2)
  have hq_gt_u : u < q_val := lt_min (by linarith) (by linarith)
  have hq_gt_low : 1 / (2 * (d : ℝ) ^ k) < q_val := lt_trans hu_gt_low hq_gt_u
  have hq_lt_high : q_val < 2 / (d : ℝ) ^ k := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hq_pos : 0 < q_val := lt_trans (by positivity) hq_gt_low
  have hq_lt1 : q_val < 1 := lt_of_lt_of_le hq_lt_high h2dk_le1
  let q : unitInterval := ⟨q_val, hq_pos.le, hq_lt1.le⟩
  have hp_lt_2d : (p : ℝ) < 1 / (2 * (d : ℝ)) := by
    have : 1 / (4 * (d : ℝ)) < 1 / (2 * (d : ℝ)) :=
      div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
    linarith
  have ha0 : 0 ≤ (p : ℝ) * (1 - C * (p : ℝ) * (q : ℝ)) := by
    refine mul_nonneg p.2.1 ?_
    nlinarith [q.2.1, q.2.2, hC.le, p.2.1]
  have ha1 : (p : ℝ) * (1 - C * (p : ℝ) * (q : ℝ)) ≤ 1 := by
    have hCpq_nonneg : 0 ≤ C * (p : ℝ) * (q : ℝ) :=
      mul_nonneg (mul_nonneg hC.le p.2.1) q.2.1
    have h1 : 1 - C * (p : ℝ) * (q : ℝ) ≤ 1 := by linarith
    have hp1 : (p : ℝ) ≤ 1 := p.2.2
    nlinarith [p.2.1]
  have hsuper :
      1 < (p : ℝ) * (1 - C * (p : ℝ) * (q : ℝ)) * (d : ℝ) ^ 1 + (q : ℝ) * (d : ℝ) ^ k := by
    have hmul : 1 - (p : ℝ) * (d : ℝ) < q_val * ((d : ℝ) ^ k - C * (p : ℝ) ^ 2 * (d : ℝ)) :=
      (div_lt_iff₀ hden_pos).mp hq_gt_u
    change 1 < (p : ℝ) * (1 - C * (p : ℝ) * q_val) * (d : ℝ) ^ 1 + q_val * (d : ℝ) ^ k
    rw [pow_one]
    linarith
  have hrec_gt_pair : ∃ N : ℕ, k ≤ N ∧ ∀ i : ℕ, N ≤ i →
      (p : ℝ) * (1 - C * (p : ℝ) * (q : ℝ)) *
        rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) +
        (q : ℝ) * rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - k) ≤
      rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) i := by
    obtain ⟨N, hkN, hN⟩ := hAssump p q hp0 hp_lt_2d hq_gt_low hq_lt_high
    refine ⟨N, hkN, fun i hiN ↦ ?_⟩
    have hik : k ≤ i := le_trans hkN hiN
    have hrec := rayReachProb_twoEdge_l_one_rec_cond d hd hk p q hik le_rfl
    have hr_le : condBackReachProb d hd 1 k p q i i ≤ C * (p : ℝ) := hN i i hiN le_rfl
    have hu_nonneg : 0 ≤ rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) :=
      rayReachProb_nonneg d hd _ _ _
    have hpq_nonneg : 0 ≤ (p : ℝ) * (q : ℝ) := mul_nonneg p.2.1 q.2.1
    have hterm :
        (p : ℝ) * (q : ℝ) * condBackReachProb d hd 1 k p q i i *
          rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) ≤
        (p : ℝ) * (q : ℝ) * (C * (p : ℝ)) *
          rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) := by
      gcongr
    rw [hrec]
    linarith
  obtain ⟨N, hkN, hrec_gt⟩ := hrec_gt_pair
  have htheta : 0 < thetaTwo d 1 k p q :=
    thetaTwo_pos_of_rec_gt_at d hd zero_lt_one (by omega : 1 < k) p q ha0 ha1 hq_pos N hkN
      hsuper hrec_gt
  have hproj : Set.projIcc (0 : ℝ) 1 zero_le_one q_val = q :=
    Set.projIcc_of_mem zero_le_one ⟨hq_pos.le, hq_lt1.le⟩
  have hmem : q_val ∈
      { x : ℝ | 0 < x ∧ x < 1 ∧ 0 < thetaTwo d 1 k p (Set.projIcc 0 1 zero_le_one x) } :=
    ⟨hq_pos, hq_lt1, by rwa [hproj]⟩
  have hbdd : BddBelow
      { x : ℝ | 0 < x ∧ x < 1 ∧ 0 < thetaTwo d 1 k p (Set.projIcc 0 1 zero_le_one x) } :=
    ⟨0, fun _ hx ↦ hx.1.le⟩
  calc qc d 1 k p ≤ q_val := csInf_le hbdd hmem
    _ ≤ u + ε := min_le_left _ _

/-- **Derivative $q_c'(0) = -d^{1-k}$ under `AssumptionConjecture` (`arXiv:2510.03922`, Section 3,
line 762)**:
For every $d \ge 2$ and $k \ge 2$, if `AssumptionConjecture d hd k` holds, then $p \mapsto q_c(p)$
has right-hand derivative $-d^{1-k}$ at $p = 0$. -/
theorem hasDerivWithinAt_qc_zero_of_assumption (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k)
    (hAssump : AssumptionConjecture d hd k) :
    HasDerivWithinAt (fun x : ℝ ↦ qc d 1 k (Set.projIcc 0 1 zero_le_one x))
      (-(d : ℝ) ^ (1 - (k : ℤ))) (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹)) 0 := by
  obtain ⟨C, hC, hC_bound⟩ := hAssump
  obtain ⟨hd_pos, hd_ge2, hdk_pos, hdk_ge4⟩ := d_pow_ge_four d hd hk
  have hinv_le1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hqc0 : qc d 1 k (Set.projIcc 0 1 zero_le_one 0) = 1 / (d : ℝ) ^ k := by
    have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Set.projIcc_left zero_le_one
    rw [h0]
    exact qc_zero_eq d hd zero_lt_one (by omega : 1 < k)
  have hpow_zpow : -(d : ℝ) ^ (1 - (k : ℤ)) = -(d : ℝ) / (d : ℝ) ^ k := by
    rw [zpow_sub₀ hd_pos.ne', zpow_one, zpow_natCast]
    ring
  rw [hpow_zpow, hasDerivWithinAt_iff_tendsto_slope]
  have hnhds : 𝓝[Set.Icc (0 : ℝ) ((d : ℝ)⁻¹) \ {(0 : ℝ)}] 0 =
      𝓝[Set.Ioc (0 : ℝ) ((d : ℝ)⁻¹)] 0 := by
    congr 1
    ext x
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hne⟩; exact ⟨lt_of_le_of_ne hx0 (Ne.symm hne), hx1⟩
    · rintro ⟨hx0, hx1⟩; exact ⟨⟨hx0.le, hx1⟩, hx0.ne'⟩
  rw [hnhds]
  let slopeU : ℝ → ℝ := fun x ↦
    (-(d : ℝ) + C * x * (d : ℝ) / (d : ℝ) ^ k) / ((d : ℝ) ^ k - C * x ^ 2 * (d : ℝ))
  have hlimU : Tendsto slopeU (𝓝[Set.Ioc (0 : ℝ) ((d : ℝ)⁻¹)] 0)
      (𝓝 (-(d : ℝ) / (d : ℝ) ^ k)) := by
    have hcont : ContinuousAt slopeU 0 := by
      refine ContinuousAt.div
        (continuousAt_const.add
          (((continuousAt_const.mul continuousAt_id).mul continuousAt_const).div_const _))
        (continuousAt_const.sub
          ((continuousAt_const.mul (continuous_pow 2).continuousAt).mul continuousAt_const)) ?_
      simp [hdk_pos.ne']
    have hval : slopeU 0 = -(d : ℝ) / (d : ℝ) ^ k := by simp [slopeU]
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlimU ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rcases hx with ⟨hx_pos, hx_le⟩
    have hx_le1 : x ≤ 1 := hx_le.trans hinv_le1
    let px : unitInterval := Set.projIcc 0 1 zero_le_one x
    have hpx_val : (px : ℝ) = x :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx_pos.le, hx_le1⟩)
    have hpx_le : (px : ℝ) ≤ 1 / (d : ℝ) ^ 1 := by
      rw [hpx_val, pow_one, one_div]; exact hx_le
    have hlb := prop_easybounds_lower d hd zero_lt_one (by omega : 1 < k) px hpx_le
    rw [pow_one, hpx_val] at hlb
    simp only [slope, smul_eq_mul, vsub_eq_sub, sub_zero, hqc0]
    change -(d : ℝ) / (d : ℝ) ^ k ≤ x⁻¹ * (qc d 1 k px - 1 / (d : ℝ) ^ k)
    have hlin : -(d : ℝ) / (d : ℝ) ^ k =
        x⁻¹ * ((1 - x * (d : ℝ)) / (d : ℝ) ^ k - 1 / (d : ℝ) ^ k) := by
      field_simp [hx_pos.ne', hdk_pos.ne']
      ring
    rw [hlin]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hx_pos.le)
  · let δ₀ : ℝ := min (1 / (4 * (d : ℝ))) (min (1 / C) (1 / (2 * C * (d : ℝ))))
    have hδ₀_pos : 0 < δ₀ := by
      dsimp [δ₀]
      positivity
    have hIoo : Set.Ioo (0 : ℝ) δ₀ ∈ 𝓝[Set.Ioc (0 : ℝ) ((d : ℝ)⁻¹)] 0 := by
      have hsub : Set.Ioc (0 : ℝ) ((d : ℝ)⁻¹) ∩ Set.Ioo (-δ₀) δ₀ ⊆ Set.Ioo (0 : ℝ) δ₀ :=
        fun x hx ↦ ⟨hx.1.1, hx.2.2⟩
      exact Filter.mem_of_superset
        (inter_mem_nhdsWithin (Set.Ioc (0 : ℝ) ((d : ℝ)⁻¹))
          (Ioo_mem_nhds (neg_lt_zero.mpr hδ₀_pos) hδ₀_pos)) hsub
    filter_upwards [self_mem_nhdsWithin, hIoo] with x hx hx_small
    rcases hx with ⟨hx_pos, hx_le⟩
    rcases hx_small with ⟨_, hx_lt_δ₀⟩
    have hx_le1 : x ≤ 1 := hx_le.trans hinv_le1
    let px : unitInterval := Set.projIcc 0 1 zero_le_one x
    have hpx_val : (px : ℝ) = x :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx_pos.le, hx_le1⟩)
    have hx_lt_4d : x < 1 / (4 * (d : ℝ)) := lt_of_lt_of_le hx_lt_δ₀ (min_le_left _ _)
    have hx_lt_C : x < 1 / C :=
      lt_of_lt_of_le hx_lt_δ₀ ((min_le_right _ _).trans (min_le_left _ _))
    have hx_lt_2Cd : x < 1 / (2 * C * (d : ℝ)) :=
      lt_of_lt_of_le hx_lt_δ₀ ((min_le_right _ _).trans (min_le_right _ _))
    have hCp : C * (px : ℝ) ≤ 1 := by
      rw [hpx_val]
      have := mul_lt_mul_of_pos_left hx_lt_C hC
      rw [mul_one_div_cancel hC.ne'] at this
      exact this.le
    have hCp2 : C * (px : ℝ) ^ 2 * (d : ℝ) < (d : ℝ) ^ k / 4 := by
      rw [hpx_val]
      have h1 : C * x * (d : ℝ) < 1 / 2 := by
        have := mul_lt_mul_of_pos_left hx_lt_2Cd (mul_pos hC hd_pos)
        have hrhs : C * (d : ℝ) * (1 / (2 * C * (d : ℝ))) = 1 / 2 := by
          field_simp [hC.ne', hd_pos.ne']
        linarith
      have hx_lt1 : x < 1 := hx_lt_4d.trans (by
        rw [div_lt_one (by positivity)]; linarith)
      have hx2_le_x : x ^ 2 ≤ x := by nlinarith [hx_pos.le, hx_lt1.le]
      have hCd_nonneg : 0 ≤ C * (d : ℝ) := by positivity
      have h2 : C * x ^ 2 * (d : ℝ) ≤ C * x * (d : ℝ) := by
        calc C * x ^ 2 * (d : ℝ) = (C * (d : ℝ)) * x ^ 2 := by ring
          _ ≤ (C * (d : ℝ)) * x := mul_le_mul_of_nonneg_left hx2_le_x hCd_nonneg
          _ = C * x * (d : ℝ) := by ring
      linarith
    have hub := qc_le_of_assumption d hd hk hC hC_bound px (hpx_val ▸ hx_pos)
      (hpx_val ▸ hx_lt_4d) hCp hCp2
    rw [hpx_val] at hub
    have hden_pos : 0 < (d : ℝ) ^ k - C * x ^ 2 * (d : ℝ) := by
      rw [← hpx_val]; linarith
    simp only [slope, smul_eq_mul, vsub_eq_sub, sub_zero, hqc0]
    change x⁻¹ * (qc d 1 k px - 1 / (d : ℝ) ^ k) ≤ slopeU x
    have hsub_eq :
        (1 - x * (d : ℝ)) / ((d : ℝ) ^ k - C * x ^ 2 * (d : ℝ)) - 1 / (d : ℝ) ^ k =
          x * (-(d : ℝ) + C * x * (d : ℝ) / (d : ℝ) ^ k) /
            ((d : ℝ) ^ k - C * x ^ 2 * (d : ℝ)) := by
      rw [div_sub_div _ _ hden_pos.ne' hdk_pos.ne',
        div_eq_div_iff (mul_ne_zero hden_pos.ne' hdk_pos.ne') hden_pos.ne']
      field_simp [hdk_pos.ne']
      ring
    have hlin : slopeU x =
        x⁻¹ * ((1 - x * (d : ℝ)) / ((d : ℝ) ^ k - C * x ^ 2 * (d : ℝ)) - 1 / (d : ℝ) ^ k) := by
      rw [hsub_eq]
      dsimp [slopeU]
      field_simp [hx_pos.ne', hden_pos.ne']
    rw [hlin]
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hx_pos.le)

/-- General geometric criterion (`arXiv:2510.03922`, Section 3, line 760):
whenever $p \mapsto q_c(p)$ has right-hand derivative $-d^{1-k}$ at $p = 0$, it fails to be
concave on $[0, \delta]$ for every $\delta > 0$ (and hence satisfies `ConjectureConvexity d k`). -/
theorem not_concaveOn_Icc_zero_of_hasDerivWithinAt (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k)
    (hderiv : HasDerivWithinAt (fun x : ℝ ↦ qc d 1 k (Set.projIcc 0 1 zero_le_one x))
      (-(d : ℝ) ^ (1 - (k : ℤ))) (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹)) 0)
    (δ : ℝ) (hδ : 0 < δ) :
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) δ)
      (fun x : ℝ ↦ qc d 1 k (Set.projIcc 0 1 zero_le_one x)) := by
  intro hconc
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd_pos k
  have hinv_le1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let f : ℝ → ℝ := fun x ↦ qc d 1 k (Set.projIcc 0 1 zero_le_one x)
  have hf0 : f 0 = 1 / (d : ℝ) ^ k := by
    have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Set.projIcc_left zero_le_one
    dsimp [f]; rw [h0]; exact qc_zero_eq d hd zero_lt_one (by omega : 1 < k)
  let p₁ : ℝ := min (δ / 2) (1 / (2 * (d : ℝ)))
  have hp₁_pos : 0 < p₁ := by dsimp [p₁]; positivity
  have hp₁_le_δ : p₁ ≤ δ := (min_le_left _ _).trans (by linarith)
  have hp₁_lt_inv : p₁ < (d : ℝ)⁻¹ := by
    refine lt_of_le_of_lt (min_le_right _ _) ?_
    rw [one_div]
    exact inv_strictAnti₀ hd_pos (by linarith)
  have hp₁_le1 : p₁ ≤ 1 := hp₁_lt_inv.le.trans hinv_le1
  let pp₁ : unitInterval := Set.projIcc 0 1 zero_le_one p₁
  have hpp₁_val : (pp₁ : ℝ) = p₁ :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hp₁_pos.le, hp₁_le1⟩)
  have hgt_line : (1 - p₁ * (d : ℝ)) / (d : ℝ) ^ k < f p₁ := by
    have hgt := qc_gt_line d hd zero_lt_one (by omega : 1 < k) pp₁
      (hpp₁_val ▸ hp₁_pos) (by rw [hpp₁_val, pow_one, one_div]; exact hp₁_lt_inv)
    rwa [pow_one, hpp₁_val] at hgt
  let s₁ : ℝ := (f p₁ - f 0) / p₁
  have hpow_zpow : -(d : ℝ) ^ (1 - (k : ℤ)) = -(d : ℝ) / (d : ℝ) ^ k := by
    rw [zpow_sub₀ hd_pos.ne', zpow_one, zpow_natCast]
    ring
  have hs₁_gt : -(d : ℝ) ^ (1 - (k : ℤ)) < s₁ := by
    rw [hpow_zpow]
    dsimp [s₁]
    rw [hf0, lt_div_iff₀ hp₁_pos]
    have hmul : 1 - p₁ * (d : ℝ) < f p₁ * (d : ℝ) ^ k := (div_lt_iff₀ hdk_pos).mp hgt_line
    have hdiv_mul : -(d : ℝ) / (d : ℝ) ^ k * p₁ * (d : ℝ) ^ k = -p₁ * (d : ℝ) := by
      field_simp [hdk_pos.ne']
    by_contra hle
    push Not at hle
    have hmul2 := mul_le_mul_of_nonneg_right hle hdk_pos.le
    rw [sub_mul, one_div_mul_cancel hdk_pos.ne', hdiv_mul] at hmul2
    linarith
  have hslope_ge : ∀ x ∈ Set.Ioo (0 : ℝ) p₁, s₁ ≤ slope f 0 x := by
    intro x hx
    rcases hx with ⟨hx_pos, hx_lt_p₁⟩
    let t : ℝ := x / p₁
    have ht0 : 0 ≤ t := div_nonneg hx_pos.le hp₁_pos.le
    have ht1 : t ≤ 1 := (div_le_one hp₁_pos).mpr hx_lt_p₁.le
    have h1t0 : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hsum1 : (1 - t) + t = 1 := sub_add_cancel 1 t
    have hcomb : (1 - t) • (0 : ℝ) + t • p₁ = x := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      dsimp [t]
      exact div_mul_cancel₀ x hp₁_pos.ne'
    have hcv := hconc.2 ⟨le_rfl, hδ.le⟩ ⟨hp₁_pos.le, hp₁_le_δ⟩ h1t0 ht0 hsum1
    rw [hcomb] at hcv
    simp only [smul_eq_mul] at hcv
    change (1 - t) * f 0 + t * f p₁ ≤ f x at hcv
    simp only [slope, smul_eq_mul, vsub_eq_sub, sub_zero]
    have hdiff : t * (f p₁ - f 0) ≤ f x - f 0 := by linarith
    have ht_eq : t * (f p₁ - f 0) = x * s₁ := by
      dsimp [t, s₁]
      field_simp [hp₁_pos.ne']
    rw [ht_eq] at hdiff
    calc s₁ = x⁻¹ * (x * s₁) := by field_simp [hx_pos.ne']
      _ ≤ x⁻¹ * (f x - f 0) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hx_pos.le)
  rw [hasDerivWithinAt_iff_tendsto_slope] at hderiv
  have hnhds : 𝓝[Set.Icc (0 : ℝ) ((d : ℝ)⁻¹) \ {(0 : ℝ)}] 0 =
      𝓝[Set.Ioc (0 : ℝ) ((d : ℝ)⁻¹)] 0 := by
    congr 1
    ext x
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, hne⟩; exact ⟨lt_of_le_of_ne hx0 (Ne.symm hne), hx1⟩
    · rintro ⟨hx0, hx1⟩; exact ⟨⟨hx0.le, hx1⟩, hx0.ne'⟩
  rw [hnhds] at hderiv
  have hIoo_base : Set.Ioo (0 : ℝ) p₁ ∈ 𝓝[Set.Ioc (0 : ℝ) ((d : ℝ)⁻¹)] 0 := by
    have hsub : Set.Ioc (0 : ℝ) ((d : ℝ)⁻¹) ∩ Set.Ioo (-p₁) p₁ ⊆ Set.Ioo (0 : ℝ) p₁ :=
      fun x hx ↦ ⟨hx.1.1, hx.2.2⟩
    exact Filter.mem_of_superset
      (inter_mem_nhdsWithin (Set.Ioc (0 : ℝ) ((d : ℝ)⁻¹))
        (Ioo_mem_nhds (neg_lt_zero.mpr hp₁_pos) hp₁_pos)) hsub
  have hlim_ge : s₁ ≤ -(d : ℝ) ^ (1 - (k : ℤ)) := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ x in 𝓝[Set.Ioc (0 : ℝ) ((d : ℝ)⁻¹)] 0,
        s₁ ≤ -(d : ℝ) ^ (1 - (k : ℤ)) + ε := by
      filter_upwards [hIoo_base, Metric.tendsto_nhds.mp hderiv ε hε] with x hx hdist
      rw [Real.dist_eq, abs_lt] at hdist
      have hs := hslope_ge x hx
      linarith
    have : (𝓝[Set.Ioc (0 : ℝ) ((d : ℝ)⁻¹)] 0).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioc (inv_pos.mpr hd_pos).ne]; exact ⟨le_rfl, (inv_pos.mpr hd_pos).le⟩)
    exact hev.exists.choose_spec
  linarith

/-- **Conditional proof of Conjecture `conj:convexity` (`arXiv:2510.03922`, Section 3, line 760)**:
For every $d \ge 2$ and $k \ge 2$, `AssumptionConjecture d hd k` implies `ConjectureConvexity d k`.
-/
theorem conjectureConvexity_of_assumption (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k)
    (hAssump : AssumptionConjecture d hd k) :
    ConjectureConvexity d k := by
  have hinv_pos : 0 < (d : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  refine ⟨(d : ℝ)⁻¹, hinv_pos, le_rfl, ?_⟩
  exact not_concaveOn_Icc_zero_of_hasDerivWithinAt d hd hk
    (hasDerivWithinAt_qc_zero_of_assumption d hd hk hAssump) (d : ℝ)⁻¹ hinv_pos

end ConditionalConvexity

/-! ### 4. Unconditional proof of Conjecture `conj:convexity` for $k = 2$ (Section 1, line 252) -/

section UnconditionalCaseTwo

/-- **Unconditional derivative $q_c'(0) = -d^{-1}$ for $l = 1, k = 2$ (`arXiv:2510.03922`,
Section 1, line 252)**:
From the explicit formula `qc_one_two_eq`, $p \mapsto q_c(p)$ has right-hand derivative $-d^{-1}$
at $p = 0$. -/
theorem hasDerivWithinAt_qc_one_two_zero (d : ℕ) (hd : 2 ≤ d) :
    HasDerivWithinAt (fun x : ℝ ↦ qc d 1 2 (Set.projIcc 0 1 zero_le_one x))
      (-(d : ℝ) ^ (1 - (2 : ℤ))) (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹)) 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by linarith
  have hinv_le1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  let g : ℝ → ℝ := fun x ↦
    1 / (2 * (d : ℝ)) + 1 / (2 * (d : ℝ) ^ 2) -
      Real.sqrt (((d : ℝ) - 1) * (3 * (d : ℝ) * x + (d : ℝ) + x - 1)) /
        (2 * (d : ℝ) ^ 2 * Real.sqrt (1 - x))
  have hg_zero : g 0 = 1 / (d : ℝ) ^ 2 := by
    dsimp [g]
    have hrad0 : ((d : ℝ) - 1) * (3 * (d : ℝ) * 0 + (d : ℝ) + 0 - 1) = ((d : ℝ) - 1) ^ 2 := by ring
    rw [hrad0, Real.sqrt_sq hd1_pos.le, sub_zero, Real.sqrt_one, mul_one]
    have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
    field_simp [hd_ne]
    ring
  have hg_deriv :
      HasDerivWithinAt g (-(d : ℝ) ^ (1 - (2 : ℤ))) (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹)) 0 := by
    let numRad : ℝ → ℝ := fun x ↦ ((d : ℝ) - 1) * (3 * (d : ℝ) * x + (d : ℝ) + x - 1)
    let denRad : ℝ → ℝ := fun x ↦ 1 - x
    have hnum_deriv : HasDerivWithinAt numRad (((d : ℝ) - 1) * (3 * (d : ℝ) + 1))
        (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹)) 0 := by
      have hlin : HasDerivWithinAt (fun x : ℝ ↦ 3 * (d : ℝ) * x + (d : ℝ) + x - 1)
          (3 * (d : ℝ) + 1) (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹)) 0 := by
        simpa using ((((hasDerivWithinAt_id (0 : ℝ) (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹))).const_mul
          (3 * (d : ℝ))).add_const (d : ℝ)).add
          (hasDerivWithinAt_id (0 : ℝ) (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹)))).sub_const 1
      simpa [numRad] using hlin.const_mul ((d : ℝ) - 1)
    have hden_deriv : HasDerivWithinAt denRad (-1) (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹)) 0 := by
      have h1 : HasDerivWithinAt (fun x : ℝ ↦ -x + 1) (-1) (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹)) 0 := by
        simpa using
          (hasDerivWithinAt_id (0 : ℝ) (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹))).neg.add_const (1 : ℝ)
      have heq : (fun x : ℝ ↦ -x + 1) = denRad := by
        ext x; dsimp [denRad]; ring
      rwa [heq] at h1
    have hnum0_ne : numRad 0 ≠ 0 := by
      dsimp [numRad]
      nlinarith
    have hden0_ne : denRad 0 ≠ 0 := by simp [denRad]
    have hsqrt_num : HasDerivWithinAt (fun x ↦ Real.sqrt (numRad x))
        ((((d : ℝ) - 1) * (3 * (d : ℝ) + 1)) / (2 * Real.sqrt (numRad 0)))
        (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹)) 0 :=
      hnum_deriv.sqrt hnum0_ne
    have hsqrt_den : HasDerivWithinAt (fun x ↦ 2 * (d : ℝ) ^ 2 * Real.sqrt (denRad x))
        (2 * (d : ℝ) ^ 2 * (-1 / (2 * Real.sqrt (denRad 0))))
        (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹)) 0 :=
      (hden_deriv.sqrt hden0_ne).const_mul (2 * (d : ℝ) ^ 2)
    have hden_full0 : 2 * (d : ℝ) ^ 2 * Real.sqrt (denRad 0) ≠ 0 := by
      simp [denRad, hd_pos.ne']
    have hquot := HasDerivWithinAt.div hsqrt_num hsqrt_den hden_full0
    have hfull : HasDerivWithinAt
        (fun x ↦ (1 / (2 * (d : ℝ)) + 1 / (2 * (d : ℝ) ^ 2)) -
          Real.sqrt (numRad x) / (2 * (d : ℝ) ^ 2 * Real.sqrt (denRad x)))
        (0 - (((((d : ℝ) - 1) * (3 * (d : ℝ) + 1)) / (2 * Real.sqrt (numRad 0))) *
              (2 * (d : ℝ) ^ 2 * Real.sqrt (denRad 0)) -
            Real.sqrt (numRad 0) * (2 * (d : ℝ) ^ 2 * (-1 / (2 * Real.sqrt (denRad 0))))) /
          (2 * (d : ℝ) ^ 2 * Real.sqrt (denRad 0)) ^ 2)
        (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹)) 0 :=
      HasDerivWithinAt.sub
        (hasDerivWithinAt_const (0 : ℝ) (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹))
          (1 / (2 * (d : ℝ)) + 1 / (2 * (d : ℝ) ^ 2)))
        hquot
    have hsqrt_num0 : Real.sqrt (numRad 0) = (d : ℝ) - 1 := by
      have : numRad 0 = ((d : ℝ) - 1) ^ 2 := by dsimp [numRad]; ring
      rw [this, Real.sqrt_sq hd1_pos.le]
    have hsqrt_den0 : Real.sqrt (denRad 0) = 1 := by simp [denRad]
    have hslope_val :
        0 - (((((d : ℝ) - 1) * (3 * (d : ℝ) + 1)) / (2 * Real.sqrt (numRad 0))) *
              (2 * (d : ℝ) ^ 2 * Real.sqrt (denRad 0)) -
            Real.sqrt (numRad 0) * (2 * (d : ℝ) ^ 2 * (-1 / (2 * Real.sqrt (denRad 0))))) /
          (2 * (d : ℝ) ^ 2 * Real.sqrt (denRad 0)) ^ 2 =
        -(d : ℝ) ^ (1 - (2 : ℤ)) := by
      rw [hsqrt_num0, hsqrt_den0]
      have hd_ne : (d : ℝ) ≠ 0 := hd_pos.ne'
      have hd1_ne : (d : ℝ) - 1 ≠ 0 := hd1_pos.ne'
      have hzpow : -(d : ℝ) ^ (1 - (2 : ℤ)) = -(d : ℝ)⁻¹ := by
        have : (1 : ℤ) - 2 = -1 := by norm_num
        rw [this, zpow_neg_one]
      rw [hzpow]
      field_simp [hd_ne, hd1_ne]
      ring
    rw [hslope_val] at hfull
    exact hfull
  refine hg_deriv.congr_of_eventuallyEq ?_ ?_
  · have hIco : Set.Ico (0 : ℝ) ((d : ℝ)⁻¹) ∈ 𝓝[Set.Icc (0 : ℝ) ((d : ℝ)⁻¹)] 0 := by
      have hsub : Set.Icc (0 : ℝ) ((d : ℝ)⁻¹) ∩ Set.Iio ((d : ℝ)⁻¹) ⊆
          Set.Ico (0 : ℝ) ((d : ℝ)⁻¹) := fun x hx ↦ ⟨hx.1.1, hx.2⟩
      exact Filter.mem_of_superset
        (inter_mem_nhdsWithin (Set.Icc (0 : ℝ) ((d : ℝ)⁻¹))
          (Iio_mem_nhds (inv_pos.mpr hd_pos))) hsub
    filter_upwards [hIco] with x hx
    rcases hx with ⟨hx0, hx_lt⟩
    have hx_le1 : x ≤ 1 := hx_lt.le.trans hinv_le1
    let px : unitInterval := Set.projIcc 0 1 zero_le_one x
    have hpx_val : (px : ℝ) = x :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨hx0, hx_le1⟩)
    have hq := qc_one_two_eq d hd px (by rw [hpx_val, one_div]; exact hx_lt)
    rw [hpx_val] at hq
    exact hq
  · have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Set.projIcc_left zero_le_one
    rw [h0, qc_zero_eq d hd zero_lt_one (by omega : 1 < 2), hg_zero]

/-- **Unconditional verification of Conjecture `conj:convexity` for $k = 2$ (`arXiv:2510.03922`,
Section 1, line 252)**:
For every $d \ge 2$ and every $\delta > 0$, $p \mapsto q_c(p)$ for $l = 1, k = 2$ is not concave
on $[0, \delta]$. -/
theorem not_concaveOn_Icc_zero_two (d : ℕ) (hd : 2 ≤ d) (δ : ℝ) (hδ : 0 < δ) :
    ¬ ConcaveOn ℝ (Set.Icc (0 : ℝ) δ)
      (fun x : ℝ ↦ qc d 1 2 (Set.projIcc 0 1 zero_le_one x)) :=
  not_concaveOn_Icc_zero_of_hasDerivWithinAt d hd le_rfl
    (hasDerivWithinAt_qc_one_two_zero d hd) δ hδ

/-- **Conjecture `conj:convexity` holds unconditionally for $l = 1, k = 2$ (`arXiv:2510.03922`,
Section 1, line 252)**:
For every $d \ge 2$, `ConjectureConvexity d 2` holds under standard Lean axioms. -/
theorem conjectureConvexity_two (d : ℕ) (hd : 2 ≤ d) : ConjectureConvexity d 2 :=
  let hinv_pos : 0 < (d : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (by omega))
  ⟨(d : ℝ)⁻¹, hinv_pos, le_rfl, not_concaveOn_Icc_zero_two d hd (d : ℝ)⁻¹ hinv_pos⟩

end UnconditionalCaseTwo

end Papers.arxiv_2510_03922
