module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaohan Li, Yunpeng Shi, Gilad Lerman,
   "Cycle-Sync: Robust Global Camera Pose Estimation through Enhanced Cycle-Consistent
   Synchronization", arXiv:2511.02329 (v1), https://arxiv.org/abs/2511.02329. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_02329.ErdosRenyiComplexity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Independence.Kernel.IndepFun

/-!
# Counterexamples and Non-Vacuity Witnesses for Appendix Derivations

This module formalizes standard-Lean-axioms counterexamples and joint non-vacuity witnesses for
five intermediate derivation steps in `main.tex`
(`arXiv:2511.02329v1`):

1. **Claim 1 (`main.tex:513`)**: in Case 1 of Theorem A.1's proof, even when all standing and
   local hypotheses of Case 1 hold simultaneously (witnessed by `claim1_setup_nonvacuity_witness`),
   the unnormalized cone-coordinate bound $x^* - y^* z^* < -\sin \alpha^*$ fails when
   $\gamma_{ij}^*$ is nearly orthogonal to $\gamma_{ki}^*$
   (`claim1_cone_coord_bound_counterexample`).
2. **Equation (`eqn:gamma_diff`) (`main.tex:518`)**: the chordal-distance bound omits a factor of
   $\pi$ and asserts $\|\gamma - \gamma^*\| \le \tilde s^*$ inside Case 1
   ($\max(\tilde s_{ik}^*, \tilde s_{jk}^*) < 1 / C_\alpha$), whereas
   $\tilde s^*(\gamma, \gamma^*) < \|\gamma - \gamma^*\|$ holds for every pair of distinct unit
   vectors (`eqn_gamma_diff_chordal_bound_counterexample`), including the entire Case 1 regime.
3. **Equation (`eq:lower`) (`main.tex:717`)**: the intermediate denominator step asserts
   $\frac{1}{2\sqrt{K(2+K)}} \le \frac{1}{1 + K + \sqrt{K(2+K)}}$ for $K = \frac{e C_\alpha}{\mu}$,
   whereas the strict reverse inequality holds for every $K > 0$
   (`eq_lower_intermediate_step_counterexample`).
4. **Equation (`eq:lambdaN`) (`main.tex:698`)**: with $x = \frac{1}{2} n p^2$ ($n p^2 = 2x$), the
   asymptotic tail bound asserts for sufficiently large $n$ that
   $\exp\!\left(-\frac{2c_1}{3}\frac{x}{\log x}\right) < \exp\!\left(-\frac{c_1}{2} x\right)$,
   which fails for all $x \ge e^{4/3}$ and is refuted asymptotically for every $c_1 > 0$
   (`eq_lambdaN_exponent_counterexample`).
5. **Equations (`eq:order_p`), (`eq:lambdaN`), and Table 1 (`main.tex:654, 698, 728–735`)**:
   with the true single-edge Chernoff exponent $-\frac{c_1}{3\sqrt{\log n}} n p^2$ from
   `eq:lambdaij`, at $p = c_0 \sqrt{\log n / n}$ the $n^2$-pair union-bound term
   $n^2 \exp\!\left(-\frac{c_1}{3\sqrt{\log n}} n p^2\right)$ exceeds $1$ for arbitrarily large
   $n$ for every $c_0, c_1 > 0$ (`eq_order_p_union_bound_counterexample`), and on the Erdős–Rényi
   + independent edge-corruption probability space `(erOmega n, erMeasure n p q)` itself the
   edges-only high-probability bound `1 - 3 * n ^ (-γ) ≤ P(maxBadNeighborRatio < 4 c₁ / √(log n))`
   fails at large $n$ (`eq_order_p_erMeasure_counterexample`); polynomial concentration holds in the
   sharp regime $p \ge c_0 n^{-1/2} (\log n)^{3/4}$ (`taab_erdos_renyi_sample_complexity`,
   `taab_erdos_renyi_exact_recovery`).

## Main declarations

- `Papers.arxiv_2511_02329.claim1_setup_nonvacuity_witness`
- `Papers.arxiv_2511_02329.claim1_cone_coord_bound_counterexample`
- `Papers.arxiv_2511_02329.eqn_gamma_diff_chordal_bound_counterexample`
- `Papers.arxiv_2511_02329.eq_lower_intermediate_step_counterexample`
- `Papers.arxiv_2511_02329.eq_lambdaN_exponent_counterexample`
- `Papers.arxiv_2511_02329.eq_order_p_union_bound_counterexample`
- `Papers.arxiv_2511_02329.eq_order_p_erMeasure_counterexample`

## Source correspondence

Formalized from `main.tex` (`arXiv:2511.02329v1`), Appendix
"Proofs of theory" (`main.tex:513`, `main.tex:518`) and Appendix "Explanation of the Order of
Complexity for T-AAB in Table 1" (`main.tex:654`, `main.tex:698`,
`main.tex:717`, `main.tex:728–735`).

## Formalization Notes

Documents and refutes the five intermediate appendix derivation steps listed above (`main.tex:513`,
`main.tex:518`, `main.tex:654`, `main.tex:698`, `main.tex:717`, `main.tex:728–735`); see
`README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2511_02329

open Real WithLp
open scoped InnerProductSpace

private lemma euc3_norm_sq_eq (x y z : ℝ) :
    ‖WithLp.toLp 2 (![x, y, z] : Fin 3 → ℝ)‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma euc3_inner_eq (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪WithLp.toLp 2 (![x₁, y₁, z₁] : Fin 3 → ℝ),
      WithLp.toLp 2 (![x₂, y₂, z₂] : Fin 3 → ℝ)⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, dotProduct,
    Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

private lemma euc3_norm_eq_one_of_sq {v : EuclideanSpace ℝ (Fin 3)} (h : ‖v‖ ^ 2 = 1) :
    ‖v‖ = 1 := by
  nlinarith [norm_nonneg v]

private lemma angularCorruption_self_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) : angularCorruption u u = 0 := by
  have hne : u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hu; norm_num at hu
  rw [angularCorruption_def, InnerProductGeometry.angle_self hne, zero_div]

private lemma angularCorruption_le_half_norm_sub {u v : EuclideanSpace ℝ (Fin 3)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    angularCorruption u v ≤ ‖u - v‖ / 2 := by
  rw [angularCorruption_def, InnerProductGeometry.norm_sub_eq_two_mul_sin_half_angle hu hv]
  have h0 : 0 ≤ InnerProductGeometry.angle u v / 2 :=
    div_nonneg (InnerProductGeometry.angle_nonneg u v) zero_le_two
  have hpi : InnerProductGeometry.angle u v / 2 ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_right (InnerProductGeometry.angle_le_pi u v) zero_le_two
  have hjordan : (2 / Real.pi) * (InnerProductGeometry.angle u v / 2) ≤
      Real.sin (InnerProductGeometry.angle u v / 2) :=
    Real.mul_le_sin h0 hpi
  have hdiv : InnerProductGeometry.angle u v / Real.pi =
      (2 / Real.pi) * (InnerProductGeometry.angle u v / 2) := by
    field_simp [Real.pi_ne_zero]
  linarith

private lemma stabilityConst_pi_div_six_eq :
    stabilityConst (Real.pi / 6) = 4 * (Real.sqrt 3 + 2 * Real.sqrt 2) := by
  rw [stabilityConst_def, Real.cos_pi_div_six, Real.sin_pi_div_six]
  have hsqrt : Real.sqrt (5 - 4 * (Real.sqrt 3 / 2) ^ 2) = Real.sqrt 2 := by
    congr 1
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    linarith
  rw [hsqrt]
  ring

private lemma stabilityConst_pi_div_six_bounds :
    18 < stabilityConst (Real.pi / 6) ∧ stabilityConst (Real.pi / 6) < 20 := by
  rw [stabilityConst_pi_div_six_eq]
  have h3_lo : (17 / 10 : ℝ) < Real.sqrt 3 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have h3_hi : Real.sqrt 3 < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h2_lo : (7 / 5 : ℝ) < Real.sqrt 2 :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2_hi : Real.sqrt 2 < 3 / 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  constructor <;> linarith

private lemma exists_claim1_counterexample_tuple :
    ∃ (α αStar : ℝ)
      (γijStar γik γkj γikStar γkjStar : EuclideanSpace ℝ (Fin 3)),
      0 < α ∧ α < Real.pi / 2 ∧
      ‖γijStar‖ = 1 ∧ ‖γik‖ = 1 ∧ ‖γkj‖ = 1 ∧ ‖γikStar‖ = 1 ∧ ‖γkjStar‖ = 1 ∧
      γijStar ∈ aabConeSet (-γkjStar) (-γikStar) ∧
      α < InnerProductGeometry.angle γik (-γkj) ∧
      InnerProductGeometry.angle γik (-γkj) < Real.pi - α ∧
      max (angularCorruption γik γikStar) (angularCorruption (-γkj) (-γkjStar)) <
        1 / stabilityConst α ∧
      0 < ⟪γijStar, -γik⟫_ℝ - ⟪γijStar, -γkj⟫_ℝ * ⟪-γkj, -γik⟫_ℝ ∧
      0 < αStar ∧ αStar < Real.pi ∧
      Real.cos αStar = Real.cos α + 2 / stabilityConst α ∧
      ¬ (⟪γijStar, -γikStar⟫_ℝ - ⟪γijStar, -γkjStar⟫_ℝ * ⟪-γkjStar, -γikStar⟫_ℝ <
        -Real.sin αStar) := by
  let α : ℝ := Real.pi / 6
  let γikStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
  let γkjStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -1, 0]
  let γijStar : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![-(1 / 100), -(Real.sqrt 9999 / 100), 0]
  let γik : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-1, 0, 0]
  let γkj : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![-(3 / 100), -(Real.sqrt 9991 / 100), 0]
  let c : ℝ := Real.cos α + 2 / stabilityConst α
  let αStar : ℝ := Real.arccos c
  have hα_pos : 0 < α := by dsimp [α]; linarith [Real.pi_pos]
  have hα_lt : α < Real.pi / 2 := by dsimp [α]; linarith [Real.pi_pos]
  have hγijStar_norm : ‖γijStar‖ = 1 := by
    refine euc3_norm_eq_one_of_sq ?_
    rw [euc3_norm_sq_eq]
    have h9999 : Real.sqrt 9999 ^ 2 = 9999 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [h9999]
    norm_num
  have hγik_norm : ‖γik‖ = 1 := by
    refine euc3_norm_eq_one_of_sq ?_
    rw [euc3_norm_sq_eq]
    norm_num
  have hγkj_norm : ‖γkj‖ = 1 := by
    refine euc3_norm_eq_one_of_sq ?_
    rw [euc3_norm_sq_eq]
    have h9991 : Real.sqrt 9991 ^ 2 = 9991 := Real.sq_sqrt (by norm_num)
    ring_nf
    rw [h9991]
    norm_num
  have hγikStar_norm : ‖γikStar‖ = 1 := hγik_norm
  have hγkjStar_norm : ‖γkjStar‖ = 1 := by
    refine euc3_norm_eq_one_of_sq ?_
    rw [euc3_norm_sq_eq]
    norm_num
  have hneg_kjStar : -γkjStar = WithLp.toLp 2 ![0, 1, 0] := by
    ext i; fin_cases i <;> simp [γkjStar]
  have hneg_ikStar : -γikStar = WithLp.toLp 2 ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [γikStar]
  have hneg_kj : -γkj = WithLp.toLp 2 ![3 / 100, Real.sqrt 9991 / 100, 0] := by
    ext i; fin_cases i <;> simp [γkj]
  have hneg_ik : -γik = WithLp.toLp 2 ![1, 0, 0] := hneg_ikStar
  have hcone : γijStar ∈ aabConeSet (-γkjStar) (-γikStar) := by
    rw [mem_aabConeSet_iff]
    refine ⟨hγijStar_norm, 100, Real.sqrt 9999, 1, by norm_num,
      Real.sqrt_pos.mpr (by norm_num), by norm_num, ?_⟩
    rw [hneg_kjStar, hneg_ikStar]
    ext i
    fin_cases i <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      simp [γijStar]
    ring
  have hneg_kj_norm : ‖-γkj‖ = 1 := by rw [norm_neg, hγkj_norm]
  have hneg_kjStar_norm : ‖-γkjStar‖ = 1 := by rw [norm_neg, hγkjStar_norm]
  have hinner_ik_jk : ⟪γik, -γkj⟫_ℝ = -(3 / 100) := by
    rw [hneg_kj, euc3_inner_eq]
    ring
  have hcos_ik_jk : Real.cos (InnerProductGeometry.angle γik (-γkj)) = -(3 / 100) := by
    rw [InnerProductGeometry.cos_angle, hγik_norm, hneg_kj_norm, mul_one, div_one, hinner_ik_jk]
  have h3_gt1 : (1 : ℝ) < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hθ_lo : α < InnerProductGeometry.angle γik (-γkj) := by
    have hcos_lt : Real.cos (InnerProductGeometry.angle γik (-γkj)) < Real.cos α := by
      rw [hcos_ik_jk]
      dsimp [α]
      rw [Real.cos_pi_div_six]
      linarith
    have hα_mem : α ∈ Set.Icc 0 Real.pi :=
      ⟨hα_pos.le, by dsimp [α]; linarith [Real.pi_pos]⟩
    have hang_mem : InnerProductGeometry.angle γik (-γkj) ∈ Set.Icc 0 Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    exact (Real.strictAntiOn_cos.lt_iff_gt hang_mem hα_mem).mp hcos_lt
  have hθ_hi : InnerProductGeometry.angle γik (-γkj) < Real.pi - α := by
    have hcos_lt : Real.cos (Real.pi - α) < Real.cos (InnerProductGeometry.angle γik (-γkj)) := by
      rw [Real.cos_pi_sub, hcos_ik_jk]
      dsimp [α]
      rw [Real.cos_pi_div_six]
      linarith
    have hang_mem : InnerProductGeometry.angle γik (-γkj) ∈ Set.Icc 0 Real.pi :=
      ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    have hpi_mem : Real.pi - α ∈ Set.Icc 0 Real.pi :=
      ⟨by dsimp [α]; linarith [Real.pi_pos], by dsimp [α]; linarith [Real.pi_pos]⟩
    exact (Real.strictAntiOn_cos.lt_iff_gt hpi_mem hang_mem).mp hcos_lt
  obtain ⟨hC_lo, hC_hi⟩ := stabilityConst_pi_div_six_bounds
  have hC_pos : 0 < stabilityConst α := by dsimp [α]; linarith
  have hcorr1 : angularCorruption γik γikStar = 0 :=
    angularCorruption_self_of_norm_eq_one hγik_norm
  have hcorr2 : angularCorruption (-γkj) (-γkjStar) < 1 / stabilityConst α := by
    have hsub : -γkj - -γkjStar =
        WithLp.toLp 2 ![3 / 100, Real.sqrt 9991 / 100 - 1, 0] := by
      rw [hneg_kj, hneg_kjStar]
      ext i
      fin_cases i <;>
        dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        simp
    have h9991_lo : (999 / 10 : ℝ) < Real.sqrt 9991 :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have h9991_sq : Real.sqrt 9991 ^ 2 = 9991 := Real.sq_sqrt (by norm_num)
    have hnorm_sq : ‖-γkj - -γkjStar‖ ^ 2 = 2 - 2 * Real.sqrt 9991 / 100 := by
      rw [hsub, euc3_norm_sq_eq]
      ring_nf
      rw [h9991_sq]
      ring
    have hnorm_lt : ‖-γkj - -γkjStar‖ < 1 / 20 := by
      have hsq_lt : ‖-γkj - -γkjStar‖ ^ 2 < (1 / 20 : ℝ) ^ 2 := by
        rw [hnorm_sq]
        linarith
      nlinarith [norm_nonneg (-γkj - -γkjStar)]
    have hle := angularCorruption_le_half_norm_sub hneg_kj_norm hneg_kjStar_norm
    have hinv : (1 / 20 : ℝ) < 1 / stabilityConst α :=
      one_div_lt_one_div_of_lt hC_pos (by dsimp [α]; exact hC_hi)
    linarith
  have hcorr_max :
      max (angularCorruption γik γikStar) (angularCorruption (-γkj) (-γkjStar)) <
        1 / stabilityConst α := by
    rw [hcorr1, max_lt_iff]
    exact ⟨div_pos one_pos hC_pos, hcorr2⟩
  have hcase1 : 0 < ⟪γijStar, -γik⟫_ℝ - ⟪γijStar, -γkj⟫_ℝ * ⟪-γkj, -γik⟫_ℝ := by
    rw [hneg_ik, hneg_kj]
    have hx : ⟪γijStar, WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)⟫_ℝ = -(1 / 100) := by
      rw [euc3_inner_eq]; ring
    have hy : ⟪γijStar, WithLp.toLp 2 (![3 / 100, Real.sqrt 9991 / 100, 0] : Fin 3 → ℝ)⟫_ℝ =
        -(3 + Real.sqrt 9999 * Real.sqrt 9991) / 10000 := by
      rw [euc3_inner_eq]; ring
    have hz : ⟪WithLp.toLp 2 (![3 / 100, Real.sqrt 9991 / 100, 0] : Fin 3 → ℝ),
        WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)⟫_ℝ = 3 / 100 := by
      rw [euc3_inner_eq]; ring
    rw [hx, hy, hz]
    have hprod_gt : (9991 : ℝ) < Real.sqrt 9999 * Real.sqrt 9991 := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have h3_hi : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hc_pos : 0 < c := by
    dsimp [c, α]
    rw [Real.cos_pi_div_six]
    have hdiv_pos : 0 < 2 / stabilityConst (Real.pi / 6) := by positivity
    linarith
  have hc_lt : c < 71 / 72 := by
    dsimp [c, α]
    rw [Real.cos_pi_div_six]
    have hdiv_lt : 2 / stabilityConst (Real.pi / 6) < 1 / 9 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith
  have hc_lt_one : c < 1 := by linarith
  have hαStar_pos : 0 < αStar := Real.arccos_pos.mpr hc_lt_one
  have hαStar_lt : αStar < Real.pi := Real.arccos_lt_pi.mpr (by linarith)
  have hcos_αStar : Real.cos αStar = c := Real.cos_arccos (by linarith) hc_lt_one.le
  have hsin_αStar_gt : (1 / 100 : ℝ) < Real.sin αStar := by
    rw [Real.sin_arccos]
    have hsq : (1 / 100 : ℝ) ^ 2 < 1 - c ^ 2 := by nlinarith
    exact Real.lt_sqrt_of_sq_lt hsq
  have hcoordStar :
      ⟪γijStar, -γikStar⟫_ℝ - ⟪γijStar, -γkjStar⟫_ℝ * ⟪-γkjStar, -γikStar⟫_ℝ = -(1 / 100) := by
    rw [hneg_ikStar, hneg_kjStar]
    have hx : ⟪γijStar, WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)⟫_ℝ = -(1 / 100) := by
      rw [euc3_inner_eq]; ring
    have hy : ⟪γijStar, WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ)⟫_ℝ = -(Real.sqrt 9999 / 100) := by
      rw [euc3_inner_eq]; ring
    have hz : ⟪WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ),
        WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)⟫_ℝ = 0 := by
      rw [euc3_inner_eq]; ring
    rw [hx, hy, hz]
    ring
  refine ⟨α, αStar, γijStar, γik, γkj, γikStar, γkjStar, hα_pos, hα_lt,
    hγijStar_norm, hγik_norm, hγkj_norm, hγikStar_norm, hγkjStar_norm,
    hcone, hθ_lo, hθ_hi, hcorr_max, hcase1, hαStar_pos, hαStar_lt, hcos_αStar, ?_⟩
  rw [hcoordStar]
  linarith

/-- Non-vacuity witness for Claim 1 (`main.tex:513`): all standing and local hypotheses of
Case 1 in Theorem A.1's proof are jointly satisfiable on unit vectors in
`EuclideanSpace ℝ (Fin 3)`. -/
theorem claim1_setup_nonvacuity_witness :
    ∃ (α αStar : ℝ)
      (γijStar γik γkj γikStar γkjStar : EuclideanSpace ℝ (Fin 3)),
      0 < α ∧ α < Real.pi / 2 ∧
      ‖γijStar‖ = 1 ∧ ‖γik‖ = 1 ∧ ‖γkj‖ = 1 ∧ ‖γikStar‖ = 1 ∧ ‖γkjStar‖ = 1 ∧
      γijStar ∈ aabConeSet (-γkjStar) (-γikStar) ∧
      α < InnerProductGeometry.angle γik (-γkj) ∧
      InnerProductGeometry.angle γik (-γkj) < Real.pi - α ∧
      max (angularCorruption γik γikStar) (angularCorruption (-γkj) (-γkjStar)) <
        1 / stabilityConst α ∧
      0 < ⟪γijStar, -γik⟫_ℝ - ⟪γijStar, -γkj⟫_ℝ * ⟪-γkj, -γik⟫_ℝ ∧
      0 < αStar ∧ αStar < Real.pi ∧
      Real.cos αStar = Real.cos α + 2 / stabilityConst α := by
  obtain ⟨α, αStar, γijStar, γik, γkj, γikStar, γkjStar,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, _⟩ :=
    exists_claim1_counterexample_tuple
  exact ⟨α, αStar, γijStar, γik, γkj, γikStar, γkjStar,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩

/-- Counterexample refuting Claim 1 (`main.tex:513`): even under all standing and Case 1
hypotheses of Theorem A.1's proof, the unnormalized cone-coordinate inequality
`⟪γijStar, -γikStar⟫_ℝ - ⟪γijStar, -γkjStar⟫_ℝ * ⟪-γkjStar, -γikStar⟫_ℝ < -Real.sin αStar`
is false. -/
theorem claim1_cone_coord_bound_counterexample :
    ¬ (∀ (α αStar : ℝ)
      (γijStar γik γkj γikStar γkjStar : EuclideanSpace ℝ (Fin 3)),
      0 < α → α < Real.pi / 2 →
      ‖γijStar‖ = 1 → ‖γik‖ = 1 → ‖γkj‖ = 1 → ‖γikStar‖ = 1 → ‖γkjStar‖ = 1 →
      γijStar ∈ aabConeSet (-γkjStar) (-γikStar) →
      α < InnerProductGeometry.angle γik (-γkj) →
      InnerProductGeometry.angle γik (-γkj) < Real.pi - α →
      max (angularCorruption γik γikStar) (angularCorruption (-γkj) (-γkjStar)) <
        1 / stabilityConst α →
      0 < ⟪γijStar, -γik⟫_ℝ - ⟪γijStar, -γkj⟫_ℝ * ⟪-γkj, -γik⟫_ℝ →
      0 < αStar → αStar < Real.pi →
      Real.cos αStar = Real.cos α + 2 / stabilityConst α →
      ⟪γijStar, -γikStar⟫_ℝ - ⟪γijStar, -γkjStar⟫_ℝ * ⟪-γkjStar, -γikStar⟫_ℝ <
        -Real.sin αStar) := by
  intro hall
  obtain ⟨α, αStar, γijStar, γik, γkj, γikStar, γkjStar,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hnot⟩ :=
    exists_claim1_counterexample_tuple
  exact hnot (hall α αStar γijStar γik γkj γikStar γkjStar
    h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15)

/-- Counterexample refuting Eq. (`eqn:gamma_diff`) (`main.tex:518`) across the entire unit sphere
(including Case 1's local regime `max (s̃_ik*) (s̃_jk*) < 1 / C_α`): for every pair of distinct
unit vectors `γ ≠ γStar`, `angularCorruption γ γStar < ‖γ - γStar‖` (by the exact chordal-distance
identity `2 * Real.sin (Real.pi * s̃ / 2)` and Jordan's inequality). -/
theorem eqn_gamma_diff_chordal_bound_counterexample :
    ∀ γ γStar : EuclideanSpace ℝ (Fin 3),
      ‖γ‖ = 1 → ‖γStar‖ = 1 → γ ≠ γStar →
      angularCorruption γ γStar < ‖γ - γStar‖ := by
  intro γ γStar hγ hγStar hne
  have hs_ne : angularCorruption γ γStar ≠ 0 :=
    (angularCorruption_eq_zero_iff hγ hγStar).not.mpr hne
  have hs_pos : 0 < angularCorruption γ γStar :=
    lt_of_le_of_ne (angularCorruption_nonneg γ γStar) hs_ne.symm
  have hs_le : angularCorruption γ γStar ≤ 1 := angularCorruption_le_one γ γStar
  have hθ_nn : 0 ≤ Real.pi * angularCorruption γ γStar / 2 := by positivity
  have hθ_le : Real.pi * angularCorruption γ γStar / 2 ≤ Real.pi / 2 := by
    nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin hθ_nn hθ_le
  have heq : (2 / Real.pi) * (Real.pi * angularCorruption γ γStar / 2) =
      angularCorruption γ γStar := by
    field_simp [Real.pi_ne_zero]
  rw [norm_sub_eq_two_mul_sin_pi_div_two_mul hγ hγStar]
  linarith

/-- Pointwise reversal of the intermediate inequality in Eq. (`eq:lower`) (`main.tex:717`):
for every `K > 0` (including every in-domain
`K = Real.exp 1 * stabilityConst α / μ > 2 * Real.exp 1`),
`1 / (1 + K + Real.sqrt (K * (2 + K))) < 1 / (2 * Real.sqrt (K * (2 + K)))`. -/
theorem eq_lower_intermediate_step_counterexample :
    ∀ {K : ℝ}, 0 < K →
      1 / (1 + K + Real.sqrt (K * (2 + K))) < 1 / (2 * Real.sqrt (K * (2 + K))) := by
  intro K hK
  have hprod_pos : 0 < K * (2 + K) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (K * (2 + K)) := Real.sqrt_pos.mpr hprod_pos
  have hsq : Real.sqrt (K * (2 + K)) ^ 2 < (1 + K) ^ 2 := by
    rw [Real.sq_sqrt hprod_pos.le]
    nlinarith
  have hlt : Real.sqrt (K * (2 + K)) < 1 + K := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- Asymptotic refutation of the exponent comparison in Eq. (`eq:lambdaN`) (`main.tex:698`):
substituting `x = (1 / 2) * n * p ^ 2` (`n * p ^ 2 = 2 * x`), Eq. (`eq:lambdaN`) asserts for
sufficiently large `n` that
`Real.exp (-(2 * c₁ / 3) * (x / Real.log x)) < Real.exp (-(c₁ / 2) * x)`.
For every `c₁ > 0` and every threshold `X : ℝ`, this fails at `x = max X (Real.exp (4 / 3))`
(and indeed for all `x ≥ Real.exp (4 / 3)`). -/
theorem eq_lambdaN_exponent_counterexample :
    ∀ {c₁ : ℝ}, 0 < c₁ →
      ¬ (∃ X : ℝ, ∀ x : ℝ, X ≤ x →
        Real.exp (-(2 * c₁ / 3) * (x / Real.log x)) < Real.exp (-(c₁ / 2) * x)) := by
  intro c₁ hc1 ⟨X, hX⟩
  let x : ℝ := max X (Real.exp (4 / 3))
  have hx_ge_X : X ≤ x := le_max_left _ _
  have hx_ge_exp : Real.exp (4 / 3) ≤ x := le_max_right _ _
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_ge_exp
  have hlog_ge : 4 / 3 ≤ Real.log x := by
    rw [← Real.log_exp (4 / 3)]
    exact Real.log_le_log (Real.exp_pos _) hx_ge_exp
  have hlog_pos : 0 < Real.log x := by linarith only [hlog_ge]
  have hlt := hX x hx_ge_X
  rw [Real.exp_lt_exp] at hlt
  have hmul : (2 * c₁ / 3) * (x / Real.log x) ≤ (c₁ / 2) * x := by
    have hdiv : 2 / (3 * Real.log x) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only [hlog_ge]
    calc (2 * c₁ / 3) * (x / Real.log x)
        = (c₁ * x) * (2 / (3 * Real.log x)) := by ring
      _ ≤ (c₁ * x) * (1 / 2) := mul_le_mul_of_nonneg_left hdiv (mul_nonneg hc1.le hx_pos.le)
      _ = (c₁ / 2) * x := by ring
  linarith only [hlt, hmul]

/-- Counterexample refuting the Appendix Section B / Table 1 union-bound decay at
`p = c₀ * Real.sqrt (Real.log n / n)` (`eq:order_p`, `main.tex:654, 698, 728–735`): with the
true single-edge Chernoff exponent `-(c₁ / (3 * Real.sqrt (Real.log n))) * (n * p ^ 2)` from
`eq:lambdaij` (`badCycleRatio_tail_le`), for any `c₀ > 0` and `c₁ > 0` there is no threshold `N`
beyond which the `n ^ 2`-pair union-bound term stays below `1` (witnessed at `n = 2 ^ (m ^ 2)`
for large `m`). -/
theorem eq_order_p_union_bound_counterexample :
    ¬ (∃ c₀ c₁ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let p : ℝ := c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
      (n : ℝ) ^ 2 *
        Real.exp (-(c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) * ((n : ℝ) * p ^ 2)) < 1) := by
  intro ⟨c₀, c₁, hc0, hc1, N, hN⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (c₁ * c₀ ^ 2)
  let m : ℕ := N + k + 2
  let n : ℕ := 2 ^ (m ^ 2)
  have hm_ge_two : 2 ≤ m := by omega
  have hm_le_sq : m ≤ m ^ 2 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hm_sq_lt_n : m ^ 2 < n := Nat.lt_two_pow_self
  have hN_le_n : N ≤ n := by omega
  have hlt := hN n hN_le_n
  dsimp only at hlt
  have hn_cast : (n : ℝ) = (2 : ℝ) ^ (m ^ 2) := by
    dsimp [n]
    push_cast
    rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by rw [hn_cast]; positivity
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog_n_eq : Real.log (n : ℝ) = (m : ℝ) ^ 2 * Real.log 2 := by
    rw [hn_cast, Real.log_pow]
    push_cast
    ring
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := by
    rw [hlog_n_eq]
    exact mul_pos (sq_pos_of_pos hm_pos) hlog2_pos
  have hsqrt_log2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr hlog2_pos
  have hsqrt_log2_lt : Real.sqrt (Real.log 2) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by simpa using hlog2_lt)
  have hsqrt_log_n_eq : Real.sqrt (Real.log (n : ℝ)) = (m : ℝ) * Real.sqrt (Real.log 2) := by
    rw [hlog_n_eq, Real.sqrt_mul (sq_nonneg (m : ℝ)), Real.sqrt_sq hm_pos.le]
  have hp_sq : (n : ℝ) * (c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2 =
      c₀ ^ 2 * ((m : ℝ) ^ 2 * Real.log 2) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_n_pos.le hn_pos.le), hlog_n_eq]
    field_simp [hn_pos.ne']
  have hexp_arg :
      -(c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) *
          ((n : ℝ) * (c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2) =
        -(c₁ * c₀ ^ 2 * Real.sqrt (Real.log 2) / 3) * (m : ℝ) := by
    rw [hp_sq, hsqrt_log_n_eq]
    calc -(c₁ / (3 * ((m : ℝ) * Real.sqrt (Real.log 2)))) *
          (c₀ ^ 2 * ((m : ℝ) ^ 2 * Real.log 2))
        = -(c₁ / (3 * ((m : ℝ) * Real.sqrt (Real.log 2)))) *
            (c₀ ^ 2 * ((m : ℝ) ^ 2 * Real.sqrt (Real.log 2) ^ 2)) := by
          rw [Real.sq_sqrt hlog2_pos.le]
      _ = -(c₁ * c₀ ^ 2 * Real.sqrt (Real.log 2) / 3) * (m : ℝ) := by
          field_simp [hm_pos.ne', hsqrt_log2_pos.ne']
  have hn_sq_exp : (n : ℝ) ^ 2 = Real.exp (2 * ((m : ℝ) ^ 2 * Real.log 2)) := by
    rw [← Real.exp_log hn_pos, ← Real.exp_nat_mul, Nat.cast_ofNat, hlog_n_eq]
  have hprod_exp :
      (n : ℝ) ^ 2 *
          Real.exp (-(c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) *
            ((n : ℝ) * (c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2)) =
        Real.exp (2 * ((m : ℝ) ^ 2 * Real.log 2) +
          -(c₁ * c₀ ^ 2 * Real.sqrt (Real.log 2) / 3) * (m : ℝ)) := by
    rw [hn_sq_exp, hexp_arg, ← Real.exp_add]
  have hk_lt_m : (k : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : k < m)
  have hcoeff_lt : c₁ * c₀ ^ 2 * Real.sqrt (Real.log 2) / 3 < (m : ℝ) := by
    have hprod_pos : 0 < c₁ * c₀ ^ 2 := mul_pos hc1 (sq_pos_of_pos hc0)
    have h1 : c₁ * c₀ ^ 2 * Real.sqrt (Real.log 2) < c₁ * c₀ ^ 2 := by
      simpa using mul_lt_mul_of_pos_left hsqrt_log2_lt hprod_pos
    linarith
  have hlin_le : (c₁ * c₀ ^ 2 * Real.sqrt (Real.log 2) / 3) * (m : ℝ) ≤ (m : ℝ) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right hcoeff_lt.le hm_pos.le
  have hquad_le : (m : ℝ) * (m : ℝ) ≤ 2 * ((m : ℝ) ^ 2 * Real.log 2) := by
    have h1 : (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
    have h2 : (m : ℝ) ^ 2 * 1 ≤ (m : ℝ) ^ 2 * (2 * Real.log 2) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg (m : ℝ))
    linarith
  have harg_nonneg :
      0 ≤ 2 * ((m : ℝ) ^ 2 * Real.log 2) +
        -(c₁ * c₀ ^ 2 * Real.sqrt (Real.log 2) / 3) * (m : ℝ) := by
    linarith
  have hone_le :
      (1 : ℝ) ≤
        (n : ℝ) ^ 2 *
          Real.exp (-(c₁ / (3 * Real.sqrt (Real.log (n : ℝ)))) *
            ((n : ℝ) * (c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))) ^ 2)) := by
    rw [hprod_exp]
    exact Real.one_le_exp harg_nonneg
  linarith

section ErdosRenyiCounterexample

open MeasureTheory ProbabilityTheory

private lemma pair_erMeasure_lower_bound_at
    {c₀ c₁ : ℝ} (hc0 : 0 < c₀) (hc1 : 0 < c₁)
    {m n : ℕ} (hm4 : 4 ≤ m) (hn_eq : n = 2 ^ (m ^ 4))
    (hm_ceil_96 : Nat.ceil (96 / c₀ ^ 2) ≤ m)
    (hm_ceil_48 : Nat.ceil (48 * c₁ + 8 / c₀ ^ 2) ≤ m)
    (hp : c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1)
    (hq : c₁ / Real.sqrt (Real.log (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1)
    {u₀ v₀ : Fin n} (huv : u₀ ≠ v₀)
    (E_edge : Finset (Sym2 (Fin n)))
    (hE_edge : ∀ k : Fin n, k ≠ u₀ → k ≠ v₀ → s(u₀, k) ∉ E_edge ∧ s(v₀, k) ∉ E_edge)
    (A : Set (Sym2 (Fin n) → Bool))
    (pA : ({e : Sym2 (Fin n) // e ∈ E_edge} → Bool) → Prop)
    (hA : A = {g | pA (fun e ↦ g e.1)}) :
    let pVal : ℝ := c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
    let qVal : ℝ := c₁ / Real.sqrt (Real.log (n : ℝ))
    let p : unitInterval := ⟨pVal, hp⟩
    let q : unitInterval := ⟨qVal, hq⟩
    let S : ℝ := Real.sqrt (Real.log (n : ℝ))
    let j₀ : ℕ := Nat.ceil (6 * c₁ * c₀ ^ 2 * S)
    (erMeasure n p q).fst A * ENNReal.ofReal ((1 / 2 : ℝ) * qVal ^ j₀) ≤
      (erMeasure n p q) ((A ×ˢ Set.univ) ∩
        {ω | 0 < (commonNeighborsFinset (erGraph ω) u₀ v₀).card ∧
          (4 * c₁ / S) * ((commonNeighborsFinset (erGraph ω) u₀ v₀).card : ℝ) ≤
            ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u₀ v₀).card : ℝ)}) := by
  have hm_le_pow4 : m ≤ m ^ 4 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hn16 : 16 ≤ n := by
    have h1 : 4 ≤ m ^ 4 := by omega
    rw [hn_eq]
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (m ^ 4) := Nat.pow_le_pow_right (by norm_num) h1
  let pVal : ℝ := c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  let qVal : ℝ := c₁ / Real.sqrt (Real.log (n : ℝ))
  let p : unitInterval := ⟨pVal, hp⟩
  let q : unitInterval := ⟨qVal, hq⟩
  have hn_cast : (n : ℝ) = (2 : ℝ) ^ (m ^ 4) := by
    rw [hn_eq]; push_cast; rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog_n_eq : Real.log (n : ℝ) = (m : ℝ) ^ 4 * Real.log 2 := by
    rw [hn_cast, Real.log_pow]; push_cast; ring
  have hlog_n_pos : 0 < Real.log (n : ℝ) := by
    rw [hlog_n_eq]
    exact mul_pos (pow_pos hm_pos 4) hlog2_pos
  let L : ℝ := Real.log (n : ℝ)
  have hL_eq : L = (m : ℝ) ^ 4 * Real.log 2 := hlog_n_eq
  let S : ℝ := Real.sqrt L
  have hS_eq : S = (m : ℝ) ^ 2 * Real.sqrt (Real.log 2) := by
    dsimp [S, L]
    rw [hlog_n_eq, Real.sqrt_mul (by positivity),
      show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hlog_n_pos
  have hsqrt_log2_lt : Real.sqrt (Real.log 2) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by simpa using hlog2_hi)
  have hS_le_m2 : S ≤ (m : ℝ) ^ 2 := by
    rw [hS_eq]
    nlinarith [sq_nonneg (m : ℝ)]
  have hp_sq : pVal ^ 2 = c₀ ^ 2 * L / (n : ℝ) := by
    dsimp [pVal, L]
    rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_n_pos.le hn_pos.le)]
    ring
  let S₀ : Finset (Fin n) := (Finset.univ.erase u₀).erase v₀
  let SSub := {k : Fin n // k ∈ S₀}
  have hS0_card : S₀.card = n - 2 := by
    dsimp [S₀]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v₀⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u₀), Finset.card_univ, Fintype.card_fin]
    omega
  have hSSub_card : (Finset.univ : Finset SSub).card = n - 2 := by
    rw [Finset.card_univ, Fintype.card_coe, hS0_card]
  have hm_half : (n : ℝ) / 2 ≤ ((n - 2 : ℕ) : ℝ) := by
    have h1 : n ≤ 2 * (n - 2) := by omega
    have h2 : (n : ℝ) ≤ 2 * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  have hm_le_n : ((n - 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (Nat.sub_le n 2)
  let M : ℝ := ((n - 2 : ℕ) : ℝ) * pVal ^ 2
  have hM_lo : c₀ ^ 2 * L / 2 ≤ M := by
    dsimp [M]
    rw [hp_sq]
    have hmul : ((n : ℝ) / 2) * (c₀ ^ 2 * L / (n : ℝ)) ≤
        ((n - 2 : ℕ) : ℝ) * (c₀ ^ 2 * L / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hm_half (by positivity)
    have heq : ((n : ℝ) / 2) * (c₀ ^ 2 * L / (n : ℝ)) = c₀ ^ 2 * L / 2 := by
      field_simp [hn_pos.ne']
    linarith
  have hM_hi : M ≤ c₀ ^ 2 * L := by
    dsimp [M]
    rw [hp_sq]
    have hmul : ((n - 2 : ℕ) : ℝ) * (c₀ ^ 2 * L / (n : ℝ)) ≤
        (n : ℝ) * (c₀ ^ 2 * L / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hm_le_n (by positivity)
    have heq : (n : ℝ) * (c₀ ^ 2 * L / (n : ℝ)) = c₀ ^ 2 * L := by
      field_simp [hn_pos.ne']
    linarith
  have hM_ge24 : 24 ≤ M := by
    have hceil96 : (96 / c₀ ^ 2 : ℝ) ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hm_ceil_96)
    have hm4_ge : (m : ℝ) ≤ (m : ℝ) ^ 4 := by exact_mod_cast hm_le_pow4
    have h1 : 96 ≤ c₀ ^ 2 * (m : ℝ) ^ 4 := by
      have h2 : 96 ≤ c₀ ^ 2 * (m : ℝ) := by
        calc 96 = c₀ ^ 2 * (96 / c₀ ^ 2) := by field_simp [hc0.ne']
          _ ≤ c₀ ^ 2 * (m : ℝ) := mul_le_mul_of_nonneg_left hceil96 (by positivity)
      have h3 : c₀ ^ 2 * (m : ℝ) ≤ c₀ ^ 2 * (m : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_left hm4_ge (sq_nonneg c₀)
      linarith
    have h2 : c₀ ^ 2 * (m : ℝ) ^ 4 / 4 ≤ c₀ ^ 2 * L / 2 := by
      rw [hL_eq]
      have : 0 ≤ c₀ ^ 2 * (m : ℝ) ^ 4 := by positivity
      nlinarith
    linarith
  have h2exp_le : 2 * Real.exp (-M / 12) ≤ 1 / 2 := by
    have h27 : (27 / 10 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow2 : (27 / 10 : ℝ) ^ 2 < Real.exp 1 ^ 2 :=
      pow_lt_pow_left₀ h27 (by norm_num) (by norm_num)
    have hexp2_eq : Real.exp 1 ^ 2 = Real.exp 2 := by rw [← Real.exp_nat_mul]; norm_num
    rw [hexp2_eq] at hpow2
    have hexp2_gt4 : (4 : ℝ) < Real.exp 2 := by linarith
    have hexp_le : Real.exp (-M / 12) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    rw [Real.exp_neg] at hexp_le
    have hinv : (Real.exp 2)⁻¹ ≤ 1 / 4 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) hexp2_gt4.le
    linarith
  let N_map : (Sym2 (Fin n) → Bool) → Finset SSub :=
    fun g ↦ Finset.univ.filter fun k : SSub ↦ g s(u₀, k.1) = true ∧ g s(v₀, k.1) = true
  have hdisj : ∀ (k : SSub), s(u₀, k.1) ≠ s(v₀, k.1) := by
    intro k h
    have hkv : k.1 ≠ v₀ := (Finset.mem_erase.mp k.2).1
    rcases Sym2.eq_iff.mp h with ⟨huv', _⟩ | ⟨_, hkv'⟩
    · exact huv huv'
    · exact hkv hkv'
  have hpair_disj : Pairwise fun k₁ k₂ : SSub ↦
      s(u₀, k₁.1) ≠ s(u₀, k₂.1) ∧ s(u₀, k₁.1) ≠ s(v₀, k₂.1) ∧
      s(v₀, k₁.1) ≠ s(u₀, k₂.1) ∧ s(v₀, k₁.1) ≠ s(v₀, k₂.1) := by
    intro k₁ k₂ hne
    have hk1u : k₁.1 ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp k₁.2).2).1
    have hk1v : k₁.1 ≠ v₀ := (Finset.mem_erase.mp k₁.2).1
    have hval : k₁.1 ≠ k₂.1 := fun h ↦ hne (Subtype.ext h)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases Sym2.eq_iff.mp h with ⟨_, h12⟩ | ⟨_, h1u⟩
      · exact hval h12
      · exact hk1u h1u
    · rcases Sym2.eq_iff.mp h with ⟨huv', _⟩ | ⟨_, h1v⟩
      · exact huv huv'
      · exact hk1v h1v
    · rcases Sym2.eq_iff.mp h with ⟨hvu', _⟩ | ⟨_, h1u⟩
      · exact huv hvu'.symm
      · exact hk1u h1u
    · rcases Sym2.eq_iff.mp h with ⟨_, h12⟩ | ⟨_, h1v⟩
      · exact hval h12
      · exact hk1v h1v
  let X : SSub → (Sym2 (Fin n) → Bool) → ℝ :=
    fun k g ↦ if g s(u₀, k.1) = true ∧ g s(v₀, k.1) = true then (1 : ℝ) else 0
  have hX_sum : ∀ g, ∑ k : SSub, X k g = ((N_map g).card : ℝ) := fun g ↦ by
    dsimp [X, N_map]
    rw [Finset.card_filter, Nat.cast_sum]
    simp [Nat.cast_ite]
  have hX_indep : ProbabilityTheory.iIndepFun X (erMeasure n p q).fst :=
    erMeasure_fst_iIndepFun_pair p q (fun k : SSub ↦ s(u₀, k.1)) (fun k : SSub ↦ s(v₀, k.1))
      hdisj hpair_disj
  have hX_mean : ∑ k : SSub, (erMeasure n p q).fst[X k] =
      ((Finset.univ : Finset SSub).card : ℝ) * pVal ^ 2 := by
    have hterm : ∀ k : SSub, (erMeasure n p q).fst[X k] = pVal ^ 2 := fun k ↦
      erMeasure_fst_integral_pair p q (hdisj k)
    simp_rw [hterm, Finset.sum_const, nsmul_eq_mul]
  have hM_eq_mean : ((Finset.univ : Finset SSub).card : ℝ) * pVal ^ 2 = M := by
    rw [hSSub_card]
  have hconc : (erMeasure n p q).fst.real
      {g | M / 2 < ((N_map g).card : ℝ) ∧ ((N_map g).card : ℝ) < 3 * M / 2} ≥ 1 / 2 := by
    have htail := bernoulli_sum_abs_sub_le_two_mul_exp hX_indep
      (fun _ _ ↦ (Measurable.of_discrete : Measurable _).aemeasurable)
      (fun _ _ ↦ Filter.Eventually.of_forall fun g ↦ by
        change (if g s(u₀, _) = true ∧ g s(v₀, _) = true then (1 : ℝ) else 0) ∈ Set.Icc (0 : ℝ) 1
        split_ifs <;> norm_num)
      (sq_nonneg pVal) hX_mean (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    rw [hM_eq_mean] at htail
    have hexp_eq' : -((1 / 2 : ℝ) ^ 2 / 3) * pVal ^ 2 *
        ((Finset.univ : Finset SSub).card : ℝ) = -M / 12 := by
      calc -((1 / 2 : ℝ) ^ 2 / 3) * pVal ^ 2 * ((Finset.univ : Finset SSub).card : ℝ)
          = -((1 / 2 : ℝ) ^ 2 / 3) * (((Finset.univ : Finset SSub).card : ℝ) * pVal ^ 2) := by
              ring
        _ = -M / 12 := by rw [hM_eq_mean]; ring
    rw [hexp_eq'] at htail
    let GoodG : Set (Sym2 (Fin n) → Bool) :=
      {g | M / 2 < ((N_map g).card : ℝ) ∧ ((N_map g).card : ℝ) < 3 * M / 2}
    have hcompl_sub : GoodGᶜ ⊆
        {g | (1 / 2 : ℝ) * M ≤ |∑ k ∈ Finset.univ, X k g - M|} := by
      intro g hg
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, GoodG, not_and_or, not_lt] at hg
      simp only [Set.mem_ofPred_eq, hX_sum g]
      rcases hg with h | h
      · exact (le_abs.mpr (Or.inr (by linarith only [h])))
      · exact (le_abs.mpr (Or.inl (by linarith only [h])))
    have hcompl_bd : (erMeasure n p q).fst.real GoodGᶜ ≤ 1 / 2 :=
      (measureReal_mono hcompl_sub).trans (htail.trans h2exp_le)
    have hc_eq := measureReal_compl (μ := (erMeasure n p q).fst) (s := GoodG)
      MeasurableSet.of_discrete
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hc_eq
    have hc_eq' : (erMeasure n p q).fst.real GoodGᶜ = 1 - (erMeasure n p q).fst.real GoodG := by
      simpa [measureReal_def] using hc_eq
    linarith only [hc_eq', hcompl_bd]
  let GoodKs : Finset (Finset SSub) :=
    Finset.univ.filter fun K ↦ M / 2 < (K.card : ℝ) ∧ (K.card : ℝ) < 3 * M / 2
  let j₀ : ℕ := Nat.ceil (6 * c₁ * c₀ ^ 2 * S)
  have hj0_le_Mhalf : (j₀ : ℝ) ≤ M / 2 := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hceil48 : 48 * c₁ + 8 / c₀ ^ 2 ≤ (m : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hm_ceil_48)
    have hm_m2 : (m : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm1]
    have h48_m2 : 8 * (6 * c₁ * c₀ ^ 2 + 1) ≤ c₀ ^ 2 * (m : ℝ) ^ 2 := by
      have h1 : 48 * c₁ * c₀ ^ 2 + 8 ≤ c₀ ^ 2 * (m : ℝ) := by
        calc 48 * c₁ * c₀ ^ 2 + 8 = c₀ ^ 2 * (48 * c₁ + 8 / c₀ ^ 2) := by
              field_simp [hc0.ne']
          _ ≤ c₀ ^ 2 * (m : ℝ) := mul_le_mul_of_nonneg_left hceil48 (by positivity)
      have h2 : c₀ ^ 2 * (m : ℝ) ≤ c₀ ^ 2 * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hm_m2 (sq_nonneg c₀)
      linarith only [h1, h2]
    have hj0_lt : (j₀ : ℝ) < (6 * c₁ * c₀ ^ 2 + 1) * (m : ℝ) ^ 2 := by
      have hc : (j₀ : ℝ) < 6 * c₁ * c₀ ^ 2 * S + 1 := Nat.ceil_lt_add_one (by positivity)
      have hS_bd : 6 * c₁ * c₀ ^ 2 * S ≤ 6 * c₁ * c₀ ^ 2 * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hS_le_m2 (by positivity)
      have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm1]
      linarith only [hc, hS_bd, hm2]
    have hMhalf_ge : c₀ ^ 2 * (m : ℝ) ^ 4 / 8 ≤ M / 2 := by
      have hL_half : (m : ℝ) ^ 4 / 2 ≤ L := by
        rw [hL_eq]
        have hpow_nn : 0 ≤ (m : ℝ) ^ 4 := by positivity
        nlinarith only [hlog2_lo, hpow_nn]
      have h1 : c₀ ^ 2 * (m : ℝ) ^ 4 / 4 ≤ c₀ ^ 2 * L / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hL_half (sq_nonneg c₀)
        linarith only [hmul]
      linarith only [h1, hM_lo]
    have hquad : (6 * c₁ * c₀ ^ 2 + 1) * (m : ℝ) ^ 2 ≤ c₀ ^ 2 * (m : ℝ) ^ 4 / 8 := by
      have hm2_nn : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
      have hmul := mul_le_mul_of_nonneg_right h48_m2 hm2_nn
      have hmul' : 8 * ((6 * c₁ * c₀ ^ 2 + 1) * (m : ℝ) ^ 2) ≤ c₀ ^ 2 * (m : ℝ) ^ 4 := by
        calc 8 * ((6 * c₁ * c₀ ^ 2 + 1) * (m : ℝ) ^ 2)
            = 8 * (6 * c₁ * c₀ ^ 2 + 1) * (m : ℝ) ^ 2 := by ring
          _ ≤ (c₀ ^ 2 * (m : ℝ) ^ 2) * (m : ℝ) ^ 2 := hmul
          _ = c₀ ^ 2 * (m : ℝ) ^ 4 := by ring
      linarith only [hmul']
    linarith only [hj0_lt, hquad, hMhalf_ge]
  have hGood_exists : ∀ K ∈ GoodKs, ∃ J : Finset SSub,
      J ⊆ K ∧ (J.card : ℕ) = Nat.ceil ((4 * c₁ / S) * (K.card : ℝ)) := by
    intro K hK
    have hK_bd := (Finset.mem_filter.mp hK).2
    let jK : ℕ := Nat.ceil ((4 * c₁ / S) * (K.card : ℝ))
    have hjK_le : (jK : ℝ) ≤ (j₀ : ℝ) := by
      refine Nat.cast_le.mpr (Nat.ceil_mono ?_)
      have h1 : (4 * c₁ / S) * (K.card : ℝ) ≤ (4 * c₁ / S) * (3 * (c₀ ^ 2 * L) / 2) := by
        refine mul_le_mul_of_nonneg_left (by linarith only [hK_bd.2, hM_hi]) (by positivity)
      have h2 : (4 * c₁ / S) * (3 * (c₀ ^ 2 * L) / 2) = 6 * c₁ * c₀ ^ 2 * S := by
        have hL_sq : L = S ^ 2 := (Real.sq_sqrt hlog_n_pos.le).symm
        rw [hL_sq]
        field_simp [hS_pos.ne']
        norm_num
      linarith only [h1, h2]
    have hjK_le_K : jK ≤ K.card := by
      have hR : (jK : ℝ) ≤ (K.card : ℝ) := by linarith only [hjK_le, hj0_le_Mhalf, hK_bd.1]
      exact Nat.cast_le.mp hR
    exact Finset.exists_subset_card_eq hjK_le_K
  choose J_fn hJ_sub hJ_card using hGood_exists
  let E_bad_pair : Set (erOmega n) :=
    {ω | 0 < (commonNeighborsFinset (erGraph ω) u₀ v₀).card ∧
      (4 * c₁ / S) * ((commonNeighborsFinset (erGraph ω) u₀ v₀).card : ℝ) ≤
        ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u₀ v₀).card : ℝ)}
  have hrect_sub : ∀ K (hK : K ∈ GoodKs),
      ((A ∩ {g : Sym2 (Fin n) → Bool | N_map g = K}) ×ˢ
        {h : Sym2 (Fin n) → Bool | ∀ k ∈ J_fn K hK, h s(u₀, k.1) = true}) ⊆
        (A ×ˢ Set.univ) ∩ E_bad_pair := by
    intro K hK ω ⟨⟨hωA, hω1⟩, hω2⟩
    simp only [Set.mem_ofPred_eq] at hω1 hω2
    have hK_bd := (Finset.mem_filter.mp hK).2
    have hK_pos : 0 < K.card := by
      have hKR : (0 : ℝ) < (K.card : ℝ) := by linarith only [hM_ge24, hK_bd.1]
      exact Nat.cast_pos.mp hKR
    have hN_card : (commonNeighborsFinset (erGraph ω) u₀ v₀).card = K.card := by
      have hbij : (commonNeighborsFinset (erGraph ω) u₀ v₀).card = (N_map ω.1).card := by
        refine Finset.card_bij (fun k hk ↦ ⟨k, by
            have hmem := (mem_commonNeighborsFinset (erGraph ω) u₀ v₀ k).mp hk
            exact Finset.mem_erase.mpr ⟨hmem.2.ne.symm,
              Finset.mem_erase.mpr ⟨hmem.1.ne.symm, Finset.mem_univ k⟩⟩⟩)
          ?_ ?_ ?_
        · intro k hk
          have hmem := (mem_commonNeighborsFinset (erGraph ω) u₀ v₀ k).mp hk
          have h1 := (erGraph_adj ω).mp hmem.1
          have h2 := (erGraph_adj ω).mp hmem.2
          simp only [N_map, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨h1.2, h2.2⟩
        · intro k₁ _ k₂ _ h; injection h
        · intro k hk
          have hmem := (Finset.mem_filter.mp hk).2
          have hku : u₀ ≠ k.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1.symm
          have hkv : v₀ ≠ k.1 := (Finset.mem_erase.mp k.2).1.symm
          refine ⟨k.1, (mem_commonNeighborsFinset (erGraph ω) u₀ v₀ k.1).mpr ?_, rfl⟩
          exact ⟨(erGraph_adj ω).mpr ⟨hku, hmem.1⟩, (erGraph_adj ω).mpr ⟨hkv, hmem.2⟩⟩
      rw [hbij, hω1]
    have hJ_sub_bad : (J_fn K hK).image Subtype.val ⊆
        badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u₀ v₀ := by
      intro k hk
      rcases Finset.mem_image.mp hk with ⟨ks, hks_mem, rfl⟩
      have hks_K : ks ∈ K := hJ_sub K hK hks_mem
      rw [← hω1] at hks_K
      have hks_edges := (Finset.mem_filter.mp hks_K).2
      have hku : u₀ ≠ ks.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp ks.2).2).1.symm
      have hkv : v₀ ≠ ks.1 := (Finset.mem_erase.mp ks.2).1.symm
      have hadj1 : (erGraph ω).Adj u₀ ks.1 := (erGraph_adj ω).mpr ⟨hku, hks_edges.1⟩
      have hadj2 : (erGraph ω).Adj v₀ ks.1 := (erGraph_adj ω).mpr ⟨hkv, hks_edges.2⟩
      rw [mem_badCommonNeighborsFinset]
      refine ⟨hadj1, hadj2, fun ⟨hgood, _⟩ ↦ ?_⟩
      have hfalse := ((mem_erGoodEdges ω).mp hgood).2
      have htrue := hω2 ks hks_mem
      rw [htrue] at hfalse
      contradiction
    have hcard_bad : (J_fn K hK).card ≤
        (badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u₀ v₀).card := by
      calc (J_fn K hK).card
          = ((J_fn K hK).image Subtype.val).card :=
            (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ (badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u₀ v₀).card :=
            Finset.card_le_card hJ_sub_bad
    have hceil_le : (4 * c₁ / S) * (K.card : ℝ) ≤ ((J_fn K hK).card : ℝ) := by
      rw [hJ_card K hK]
      exact Nat.le_ceil _
    have hcard_badR : ((J_fn K hK).card : ℝ) ≤
        ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) u₀ v₀).card : ℝ) := by
      exact_mod_cast hcard_bad
    refine ⟨⟨hωA, Set.mem_univ _⟩, ?_⟩
    simp only [Set.mem_ofPred_eq, E_bad_pair, hN_card]
    exact ⟨hK_pos, by linarith only [hceil_le, hcard_badR]⟩
  have hB_meas : ∀ K (hK : K ∈ GoodKs),
      ENNReal.ofReal (qVal ^ j₀) ≤
        (erMeasure n p q).snd {h : Sym2 (Fin n) → Bool | ∀ k ∈ J_fn K hK, h s(u₀, k.1) = true} := by
    intro K hK
    let E_J : Finset (Sym2 (Fin n)) := (J_fn K hK).image (fun k : SSub ↦ s(u₀, k.1))
    have hinj : Function.Injective (fun k : SSub ↦ s(u₀, k.1)) := by
      intro k₁ k₂ h
      have hk1u : u₀ ≠ k₁.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp k₁.2).2).1.symm
      rcases Sym2.eq_iff.mp h with ⟨_, h12⟩ | ⟨_, h1u⟩
      · exact Subtype.ext h12
      · exact absurd h1u.symm hk1u
    have hEJ_card : E_J.card = (J_fn K hK).card := Finset.card_image_of_injective _ hinj
    have hB_pi : {h : Sym2 (Fin n) → Bool | ∀ k ∈ J_fn K hK, h s(u₀, k.1) = true} =
        Set.univ.pi (fun e : Sym2 (Fin n) ↦
          if e ∈ E_J then ({true} : Set Bool) else Set.univ) := by
      ext h
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro hh e
        by_cases he : e ∈ E_J
        · simp only [he, ↓reduceIte, Set.mem_singleton_iff]
          rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
          exact hh k hk
        · simp only [he, ↓reduceIte]; exact Set.mem_univ _
      · intro hh k hk
        have he : s(u₀, k.1) ∈ E_J := Finset.mem_image.mpr ⟨k, hk, rfl⟩
        have hh' := hh s(u₀, k.1)
        simp only [he, ↓reduceIte, Set.mem_singleton_iff] at hh'
        exact hh'
    rw [hB_pi, erMeasure_snd_pi_bool]
    simp only [↓reduceIte, hEJ_card, hJ_card K hK]
    have hjK_le : Nat.ceil ((4 * c₁ / S) * (K.card : ℝ)) ≤ j₀ := by
      have hK_bd := (Finset.mem_filter.mp hK).2
      refine Nat.ceil_mono ?_
      have h1 : (4 * c₁ / S) * (K.card : ℝ) ≤ (4 * c₁ / S) * (3 * (c₀ ^ 2 * L) / 2) :=
        mul_le_mul_of_nonneg_left (by linarith only [hK_bd.2, hM_hi]) (by positivity)
      have h2 : (4 * c₁ / S) * (3 * (c₀ ^ 2 * L) / 2) = 6 * c₁ * c₀ ^ 2 * S := by
        have hL_sq : L = S ^ 2 := (Real.sq_sqrt hlog_n_pos.le).symm
        rw [hL_sq]
        field_simp [hS_pos.ne']
        norm_num
      linarith only [h1, h2]
    have hq_nn : 0 ≤ qVal := hq.1
    rw [ENNReal.ofReal_pow hq_nn j₀, ENNReal.ofReal_pow hq_nn _]
    have hle1 : ENNReal.ofReal qVal ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hq.2
    exact pow_le_pow_right_of_le_one' hle1 hjK_le
  have hsum_A : ENNReal.ofReal (1 / 2 : ℝ) ≤
      ∑ K ∈ GoodKs, (erMeasure n p q).fst {g : Sym2 (Fin n) → Bool | N_map g = K} := by
    have hdisj_A : Set.PairwiseDisjoint (GoodKs : Set (Finset SSub))
        (fun K ↦ {g : Sym2 (Fin n) → Bool | N_map g = K}) := by
      intro K₁ _ K₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro g hg1 hg2
      exact hne (hg1.symm.trans hg2)
    rw [← measure_biUnion_finset hdisj_A (fun _ _ ↦ MeasurableSet.of_discrete)]
    have hbi_eq : (⋃ K ∈ GoodKs, {g : Sym2 (Fin n) → Bool | N_map g = K}) =
        {g | M / 2 < ((N_map g).card : ℝ) ∧ ((N_map g).card : ℝ) < 3 * M / 2} := by
      ext g
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, GoodKs, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ⟨K, hK, rfl⟩; exact hK
      · intro hg; exact ⟨N_map g, hg, rfl⟩
    rw [← hbi_eq, Measure.real] at hconc
    calc ENNReal.ofReal (1 / 2 : ℝ)
        ≤ ENNReal.ofReal ((erMeasure n p q).fst
            (⋃ K ∈ GoodKs, {g : Sym2 (Fin n) → Bool | N_map g = K})).toReal :=
          ENNReal.ofReal_le_ofReal hconc
      _ = (erMeasure n p q).fst (⋃ K ∈ GoodKs, {g : Sym2 (Fin n) → Bool | N_map g = K}) :=
          ENNReal.ofReal_toReal (measure_ne_top _ _)
  let extG : ({e : Sym2 (Fin n) // ¬ e ∈ E_edge} → Bool) → (Sym2 (Fin n) → Bool) :=
    fun f e ↦ if he : e ∈ E_edge then false else f ⟨e, he⟩
  have hsplit_fst : ∀ K : Finset SSub,
      (erMeasure n p q).fst (A ∩ {g : Sym2 (Fin n) → Bool | N_map g = K}) =
        (erMeasure n p q).fst A *
          (erMeasure n p q).fst {g : Sym2 (Fin n) → Bool | N_map g = K} := by
    intro K
    have hB_eq : {g : Sym2 (Fin n) → Bool | N_map g = K} =
        {g : Sym2 (Fin n) → Bool | N_map (extG fun e ↦ g e.1) = K} := by
      ext g
      simp only [Set.mem_ofPred_eq]
      have hN_eq : N_map (extG fun e ↦ g e.1) = N_map g := by
        dsimp [N_map]
        refine Finset.filter_congr fun k _ ↦ ?_
        have hku : k.1 ≠ u₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp k.2).2).1
        have hkv : k.1 ≠ v₀ := (Finset.mem_erase.mp k.2).1
        have hnot := hE_edge k.1 hku hkv
        have h1 : extG (fun e ↦ g e.1) s(u₀, k.1) = g s(u₀, k.1) := by
          simp only [extG, hnot.1, ↓reduceDIte]
        have h2 : extG (fun e ↦ g e.1) s(v₀, k.1) = g s(v₀, k.1) := by
          simp only [extG, hnot.2, ↓reduceDIte]
        rw [h1, h2]
      rw [hN_eq]
    exact erMeasure_fst_inter_of_disjoint_coords p q (fun e ↦ e ∈ E_edge) pA hA
      (fun f ↦ N_map (extG f) = K) hB_eq
  have hbi_sub : (⋃ K ∈ GoodKs.attach,
      ((A ∩ {g : Sym2 (Fin n) → Bool | N_map g = K.1}) ×ˢ
        {h : Sym2 (Fin n) → Bool | ∀ k ∈ J_fn K.1 K.2, h s(u₀, k.1) = true})) ⊆
      (A ×ˢ Set.univ) ∩ E_bad_pair := by
    intro ω hω
    rcases Set.mem_iUnion₂.mp hω with ⟨K, _, hmem⟩
    exact hrect_sub K.1 K.2 hmem
  have hdisj_rect : Set.PairwiseDisjoint (GoodKs.attach : Set {K // K ∈ GoodKs})
      (fun K ↦ (A ∩ {g : Sym2 (Fin n) → Bool | N_map g = K.1}) ×ˢ
        {h : Sym2 (Fin n) → Bool | ∀ k ∈ J_fn K.1 K.2, h s(u₀, k.1) = true}) := by
    intro K₁ _ K₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (Subtype.ext (h1.1.2.symm.trans h2.1.2))
  calc (erMeasure n p q).fst A * ENNReal.ofReal ((1 / 2 : ℝ) * qVal ^ j₀)
      = (erMeasure n p q).fst A *
          (ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal (qVal ^ j₀)) := by
          rw [ENNReal.ofReal_mul (by norm_num)]
    _ ≤ (erMeasure n p q).fst A *
          ((∑ K ∈ GoodKs, (erMeasure n p q).fst {g : Sym2 (Fin n) → Bool | N_map g = K}) *
            ENNReal.ofReal (qVal ^ j₀)) := by gcongr
    _ = ∑ K ∈ GoodKs,
          ((erMeasure n p q).fst A *
            (erMeasure n p q).fst {g : Sym2 (Fin n) → Bool | N_map g = K}) *
            ENNReal.ofReal (qVal ^ j₀) := by
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun K _ ↦ ?_
          ring
    _ = ∑ K ∈ GoodKs,
          (erMeasure n p q).fst (A ∩ {g : Sym2 (Fin n) → Bool | N_map g = K}) *
            ENNReal.ofReal (qVal ^ j₀) := by
          refine Finset.sum_congr rfl fun K _ ↦ ?_
          rw [hsplit_fst K]
    _ = ∑ K ∈ GoodKs.attach,
          (erMeasure n p q).fst (A ∩ {g : Sym2 (Fin n) → Bool | N_map g = K.1}) *
            ENNReal.ofReal (qVal ^ j₀) :=
          (Finset.sum_attach GoodKs fun K ↦
            (erMeasure n p q).fst (A ∩ {g | N_map g = K}) * ENNReal.ofReal (qVal ^ j₀)).symm
    _ ≤ ∑ K ∈ GoodKs.attach,
          (erMeasure n p q).fst (A ∩ {g : Sym2 (Fin n) → Bool | N_map g = K.1}) *
            (erMeasure n p q).snd {h : Sym2 (Fin n) → Bool | ∀ k ∈ J_fn K.1 K.2,
              h s(u₀, k.1) = true} := by
          refine Finset.sum_le_sum fun K _ ↦ ?_
          have := hB_meas K.1 K.2
          gcongr
    _ = ∑ K ∈ GoodKs.attach,
          (erMeasure n p q)
            ((A ∩ {g : Sym2 (Fin n) → Bool | N_map g = K.1}) ×ˢ
              {h : Sym2 (Fin n) → Bool | ∀ k ∈ J_fn K.1 K.2, h s(u₀, k.1) = true}) := by
          refine Finset.sum_congr rfl fun K _ ↦ ?_
          exact (erMeasure_prod_set p q _ _).symm
    _ = (erMeasure n p q) (⋃ K ∈ GoodKs.attach,
          ((A ∩ {g : Sym2 (Fin n) → Bool | N_map g = K.1}) ×ˢ
            {h : Sym2 (Fin n) → Bool | ∀ k ∈ J_fn K.1 K.2, h s(u₀, k.1) = true})) :=
          (measure_biUnion_finset hdisj_rect fun _ _ ↦ MeasurableSet.of_discrete).symm
    _ ≤ (erMeasure n p q) ((A ×ˢ Set.univ) ∩ E_bad_pair) := measure_mono hbi_sub

private lemma eq_order_p_erMeasure_counterexample_at
    {c₀ c₁ γ : ℝ} (hc0 : 0 < c₀) (hc1 : 0 < c₁) (hγ : 0 < γ)
    {m n : ℕ} (hm4 : 4 ≤ m) (hn_eq : n = 2 ^ (m ^ 4))
    (hm_ceil_4 : Nat.ceil (4 / c₀) ≤ m)
    (hm_ceil_96 : Nat.ceil (96 / c₀ ^ 2) ≤ m)
    (hm_ceil_48 : Nat.ceil (48 * c₁ + 8 / c₀ ^ 2) ≤ m)
    (hm_ceil_K : Nat.ceil (2 * (2 * (6 * c₁ * c₀ ^ 2 + 1) * Real.sqrt (1 / c₁) + 3) / γ) + 1 ≤ m)
    (hp : c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1)
    (hq : c₁ / Real.sqrt (Real.log (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1)
    (hprob : 1 - 3 * (n : ℝ) ^ (-γ) ≤
      (erMeasure n ⟨c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)), hp⟩
          ⟨c₁ / Real.sqrt (Real.log (n : ℝ)), hq⟩).real
        {ω | maxBadNeighborRatio (erGraph ω) (erGoodEdges ω) <
          4 * c₁ / Real.sqrt (Real.log (n : ℝ))}) :
    False := by
  let Kconst : ℝ := 2 * (6 * c₁ * c₀ ^ 2 + 1) * Real.sqrt (1 / c₁)
  have hm_le_pow4 : m ≤ m ^ 4 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hn16 : 16 ≤ n := by
    have h1 : 4 ≤ m ^ 4 := by omega
    rw [hn_eq]
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ (m ^ 4) := Nat.pow_le_pow_right (by norm_num) h1
  let pVal : ℝ := c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
  let qVal : ℝ := c₁ / Real.sqrt (Real.log (n : ℝ))
  let p : unitInterval := ⟨pVal, hp⟩
  let q : unitInterval := ⟨qVal, hq⟩
  have hn_cast : (n : ℝ) = (2 : ℝ) ^ (m ^ 4) := by
    rw [hn_eq]; push_cast; rfl
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog_n_eq : Real.log (n : ℝ) = (m : ℝ) ^ 4 * Real.log 2 := by
    rw [hn_cast, Real.log_pow]; push_cast; ring
  have hlog_n_pos : 0 < Real.log (n : ℝ) := by
    rw [hlog_n_eq]
    exact mul_pos (pow_pos hm_pos 4) hlog2_pos
  let L : ℝ := Real.log (n : ℝ)
  have hL_eq : L = (m : ℝ) ^ 4 * Real.log 2 := hlog_n_eq
  let S : ℝ := Real.sqrt L
  have hS_eq : S = (m : ℝ) ^ 2 * Real.sqrt (Real.log 2) := by
    dsimp [S, L]
    rw [hlog_n_eq, Real.sqrt_mul (by positivity),
      show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hlog_n_pos
  have hsqrt_log2_lt : Real.sqrt (Real.log 2) < 1 :=
    (Real.sqrt_lt' one_pos).mpr (by simpa using hlog2_hi)
  have hS_le_m2 : S ≤ (m : ℝ) ^ 2 := by
    rw [hS_eq]
    nlinarith [sq_nonneg (m : ℝ)]
  let M_pairs : ℕ := n / 4
  have h4M_le : 4 * M_pairs ≤ n := by omega
  let uP : Fin M_pairs → Fin n := fun t ↦ ⟨2 * t.1, by omega⟩
  let vP : Fin M_pairs → Fin n := fun t ↦ ⟨2 * t.1 + 1, by omega⟩
  have huvP : ∀ t : Fin M_pairs, uP t ≠ vP t := fun t h ↦ by
    have hv := congrArg Fin.val h
    simp only [uP, vP] at hv
    omega
  let eP : Fin M_pairs → Sym2 (Fin n) := fun t ↦ s(uP t, vP t)
  have heP_inj : Function.Injective eP := by
    intro t₁ t₂ h
    rcases Sym2.eq_iff.mp h with ⟨hu, _⟩ | ⟨huv', _⟩
    · have hu' := congrArg Fin.val hu
      simp only [uP] at hu'
      exact Fin.ext (by omega)
    · have huv'' := congrArg Fin.val huv'
      simp only [uP, vP] at huv''
      omega
  let E_edge : Finset (Sym2 (Fin n)) := Finset.univ.image eP
  have hE_edge_card : E_edge.card = M_pairs := by
    rw [Finset.card_image_of_injective _ heP_inj, Finset.card_univ, Fintype.card_fin]
  have hE_edge_disj : ∀ (t : Fin M_pairs) (k : Fin n),
      k ≠ uP t → k ≠ vP t → s(uP t, k) ∉ E_edge ∧ s(vP t, k) ∉ E_edge := by
    intro t k hku hkv
    constructor
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨t', _, ht'⟩
      rcases Sym2.eq_iff.mp ht' with ⟨hu, hk⟩ | ⟨_, hv⟩
      · have hu' := congrArg Fin.val hu
        simp only [uP] at hu'
        have htt' : t' = t := Fin.ext (by omega)
        rw [htt'] at hk
        exact hkv hk.symm
      · have hv'' := congrArg Fin.val hv
        simp only [uP, vP] at hv''
        omega
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨t', _, ht'⟩
      rcases Sym2.eq_iff.mp ht' with ⟨hv, _⟩ | ⟨hk, hv⟩
      · have hv' := congrArg Fin.val hv
        simp only [uP, vP] at hv'
        omega
      · have hv' := congrArg Fin.val hv
        simp only [vP] at hv'
        have htt' : t' = t := Fin.ext (by omega)
        rw [htt'] at hk
        exact hku hk.symm
  let A : Fin M_pairs → Set (Sym2 (Fin n) → Bool) := fun t ↦
    {g | (∀ t' : Fin M_pairs, t'.1 < t.1 → g (eP t') = false) ∧ g (eP t) = true}
  have hA_coords : ∀ t : Fin M_pairs, ∃ pA : ({e : Sym2 (Fin n) // e ∈ E_edge} → Bool) → Prop,
      A t = {g | pA (fun e ↦ g e.1)} := by
    intro t
    refine ⟨fun f ↦
      (∀ t' : Fin M_pairs, t'.1 < t.1 →
        f ⟨eP t', Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ = false) ∧
      f ⟨eP t, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ = true, rfl⟩
  have hA_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M_pairs)) A := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro g hg1 hg2
    rcases lt_trichotomy t₁.1 t₂.1 with hlt | heq | hgt
    · have h1 := hg1.2
      have h2 := hg2.1 t₁ hlt
      rw [h1] at h2
      contradiction
    · exact hne (Fin.ext heq)
    · have h1 := hg1.1 t₂ hgt
      have h2 := hg2.2
      rw [h2] at h1
      contradiction
  have hA_union : (⋃ t : Fin M_pairs, A t) =
      (Set.univ.pi fun e : Sym2 (Fin n) ↦
        if e ∈ E_edge then ({false} : Set Bool) else Set.univ)ᶜ := by
    ext g
    simp only [Set.mem_iUnion, Set.mem_compl_iff, Set.mem_univ_pi]
    constructor
    · rintro ⟨t, ht⟩ hpi
      have he := hpi (eP t)
      have hmem : eP t ∈ E_edge := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      simp only [hmem, ↓reduceIte, Set.mem_singleton_iff] at he
      rw [ht.2] at he
      contradiction
    · intro hnot
      push Not at hnot
      rcases hnot with ⟨e, he⟩
      by_cases hmem : e ∈ E_edge
      · simp only [hmem, ↓reduceIte, Set.mem_singleton_iff] at he
        rcases Finset.mem_image.mp hmem with ⟨t_ex, _, rfl⟩
        have hex : ∃ k : ℕ, ∃ hk : k < M_pairs, g (eP ⟨k, hk⟩) = true := by
          refine ⟨t_ex.1, t_ex.2, ?_⟩
          cases hval : g (eP t_ex) with
          | false => exact absurd hval he
          | true => rfl
        classical
        let k₀ : ℕ := Nat.find hex
        have hk₀_spec : ∃ hk : k₀ < M_pairs, g (eP ⟨k₀, hk⟩) = true := Nat.find_spec hex
        obtain ⟨hk₀_lt, hk₀_true⟩ := hk₀_spec
        refine ⟨⟨k₀, hk₀_lt⟩, ?_, hk₀_true⟩
        intro t' ht'
        have hfalse : ¬ (g (eP t') = true) := fun htrue ↦
          Nat.find_min hex ht' ⟨t'.2, htrue⟩
        cases hv : g (eP t') with
        | false => rfl
        | true => exact absurd hv hfalse
      · simp only [hmem, ↓reduceIte] at he
        exact absurd (Set.mem_univ _) he
  have hsum_A_ge : ENNReal.ofReal (1 / 2 : ℝ) ≤ ∑ t : Fin M_pairs, (erMeasure n p q).fst (A t) := by
    rw [← measure_biUnion_finset (by simpa using hA_disj) (fun _ _ ↦ MeasurableSet.of_discrete)]
    have hbi_eq : (⋃ t ∈ (Finset.univ : Finset (Fin M_pairs)), A t) = ⋃ t : Fin M_pairs, A t := by
      ext g; simp
    rw [hbi_eq, hA_union]
    let Cyl : Set (Sym2 (Fin n) → Bool) :=
      Set.univ.pi fun e : Sym2 (Fin n) ↦ if e ∈ E_edge then ({false} : Set Bool) else Set.univ
    have hCyl_eq : (erMeasure n p q).fst Cyl = ENNReal.ofReal ((1 - pVal) ^ M_pairs) := by
      rw [erMeasure_fst_pi_bool, hE_edge_card]
      dsimp [p]
    have hcompl_eq : (erMeasure n p q).fst Cylᶜ = 1 - (erMeasure n p q).fst Cyl := by
      rw [measure_compl MeasurableSet.of_discrete (measure_ne_top _ _), measure_univ]
    have hMp_ge1 : 1 ≤ (M_pairs : ℝ) * pVal := by
      have hm_pow2 : m ^ 2 ≤ n := by
        have hm24 : m ^ 2 ≤ m ^ 4 := by
          calc m ^ 2 = m ^ 2 * 1 := (mul_one _).symm
            _ ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul_left _ (Nat.one_le_pow 2 m (by omega))
            _ = m ^ 4 := by ring
        have hpow4_lt : m ^ 4 < n := hn_eq ▸ Nat.lt_two_pow_self
        omega
      have hn_ge_m2 : (m : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hm_pow2
      have hL_ge1 : 1 ≤ L := by
        rw [hL_eq]
        have hm4_ge : (2 : ℝ) ≤ (m : ℝ) ^ 4 := by
          have h4 : (4 : ℝ) ^ 4 ≤ (m : ℝ) ^ 4 :=
            pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hm4) 4
          linarith only [h4]
        nlinarith [hlog2_lo]
      have hnL_ge : (m : ℝ) ^ 2 ≤ (n : ℝ) * L := by
        nlinarith [hn_ge_m2, hL_ge1]
      have hsqrt_ge : (m : ℝ) ≤ Real.sqrt ((n : ℝ) * L) := by
        rw [← Real.sqrt_sq hm_pos.le]
        exact Real.sqrt_le_sqrt hnL_ge
      have hM4 : (n : ℝ) / 4 ≤ (M_pairs : ℝ) := by
        have hn_div : 4 * M_pairs = n := by
          have hpow4_ge2 : 2 ≤ m ^ 4 := by
            have h4 : 4 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm4 4
            omega
          have h4dvd : 4 ∣ n := by
            rw [hn_eq]
            have : 2 ^ 2 ∣ 2 ^ (m ^ 4) := Nat.pow_dvd_pow 2 hpow4_ge2
            simpa using this
          omega
        have : 4 * (M_pairs : ℝ) = (n : ℝ) := by exact_mod_cast hn_div
        linarith
      have hprod_id : ((n : ℝ) / 4) * pVal = c₀ * Real.sqrt ((n : ℝ) * L) / 4 := by
        dsimp [pVal, L]
        have hsqrt_id : Real.sqrt (L / (n : ℝ)) * (n : ℝ) = Real.sqrt ((n : ℝ) * L) := by
          rw [Real.sqrt_div hlog_n_pos.le, div_mul_eq_mul_div,
            show Real.sqrt L * (n : ℝ) = (Real.sqrt L * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) by
              rw [mul_assoc, Real.mul_self_sqrt hn_pos.le],
            mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hn_pos).ne',
            ← Real.sqrt_mul hlog_n_pos.le, mul_comm]
        calc ((n : ℝ) / 4) * (c₀ * Real.sqrt (L / (n : ℝ)))
            = (c₀ * (Real.sqrt (L / (n : ℝ)) * (n : ℝ))) / 4 := by ring
          _ = c₀ * Real.sqrt ((n : ℝ) * L) / 4 := by rw [hsqrt_id]
      have hceil4 : 4 / c₀ ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hm_ceil_4)
      have hcm_ge4 : 4 ≤ c₀ * (m : ℝ) := by
        calc 4 = c₀ * (4 / c₀) := by field_simp [hc0.ne']
          _ ≤ c₀ * (m : ℝ) := mul_le_mul_of_nonneg_left hceil4 hc0.le
      calc 1 ≤ c₀ * (m : ℝ) / 4 := by linarith
        _ ≤ c₀ * Real.sqrt ((n : ℝ) * L) / 4 := by
            have := mul_le_mul_of_nonneg_left hsqrt_ge hc0.le
            linarith
        _ = ((n : ℝ) / 4) * pVal := hprod_id.symm
        _ ≤ (M_pairs : ℝ) * pVal := mul_le_mul_of_nonneg_right hM4 hp.1
    have h1mp_le : (1 - pVal) ^ M_pairs ≤ 1 / 2 := by
      have h1sub : (1 - pVal) ^ M_pairs ≤ (Real.exp (-pVal)) ^ M_pairs :=
        pow_le_pow_left₀ (sub_nonneg.mpr hp.2) (Real.one_sub_le_exp_neg pVal) M_pairs
      have hexp_eq : (Real.exp (-pVal)) ^ M_pairs = Real.exp (-((M_pairs : ℝ) * pVal)) := by
        rw [← Real.exp_nat_mul]; ring_nf
      have hexp_le : Real.exp (-((M_pairs : ℝ) * pVal)) ≤ Real.exp (-1) :=
        Real.exp_le_exp.mpr (by linarith)
      have hexp_neg1_le : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        exact inv_anti₀ (by norm_num) h2.le
      exact h1sub.trans (by rw [hexp_eq]; exact hexp_le.trans hexp_neg1_le)
    rw [hcompl_eq, hCyl_eq]
    have hpow_nn : 0 ≤ (1 - pVal) ^ M_pairs := pow_nonneg (sub_nonneg.mpr hp.2) _
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 hpow_nn]
    exact ENNReal.ofReal_le_ofReal (by linarith only [h1mp_le])
  let j₀ : ℕ := Nat.ceil (6 * c₁ * c₀ ^ 2 * S)
  let E_bad_all : Set (erOmega n) :=
    {ω | 4 * c₁ / S ≤ maxBadNeighborRatio (erGraph ω) (erGoodEdges ω)}
  have hsub_all : ∀ t : Fin M_pairs,
      ((A t ×ˢ Set.univ) ∩
        {ω : erOmega n | 0 < (commonNeighborsFinset (erGraph ω) (uP t) (vP t)).card ∧
          (4 * c₁ / S) * ((commonNeighborsFinset (erGraph ω) (uP t) (vP t)).card : ℝ) ≤
            ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) (uP t) (vP t)).card : ℝ)}) ⊆
        E_bad_all := by
    intro t ω ⟨⟨hωA, _⟩, ⟨hN_pos_nat, hB_ge⟩⟩
    have hadj : (erGraph ω).Adj (uP t) (vP t) :=
      (erGraph_adj ω).mpr ⟨huvP t, hωA.2⟩
    have hN_pos : (0 : ℝ) < ((commonNeighborsFinset (erGraph ω) (uP t) (vP t)).card : ℝ) :=
      Nat.cast_pos.mpr hN_pos_nat
    have hdiv_ge : 4 * c₁ / S ≤
        ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) (uP t) (vP t)).card : ℝ) /
          ((commonNeighborsFinset (erGraph ω) (uP t) (vP t)).card : ℝ) :=
      (le_div_iff₀ hN_pos).mpr hB_ge
    exact hdiv_ge.trans (card_bad_div_card_common_le_maxBadNeighborRatio (erGraph ω)
      (erGoodEdges ω) hadj)
  have hdisj_all : Set.PairwiseDisjoint (Finset.univ : Finset (Fin M_pairs))
      (fun t ↦ (A t ×ˢ Set.univ) ∩
        {ω : erOmega n | 0 < (commonNeighborsFinset (erGraph ω) (uP t) (vP t)).card ∧
          (4 * c₁ / S) * ((commonNeighborsFinset (erGraph ω) (uP t) (vP t)).card : ℝ) ≤
            ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) (uP t) (vP t)).card : ℝ)}) := by
    intro t₁ _ t₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    have hd := Set.disjoint_left.mp (hA_disj (Finset.mem_univ t₁) (Finset.mem_univ t₂) hne)
    exact hd h1.1.1 h2.1.1
  have hE_bad_ge : (1 / 4 : ℝ) * qVal ^ j₀ ≤ (erMeasure n p q).real E_bad_all := by
    have hmeas_ge : ENNReal.ofReal ((1 / 4 : ℝ) * qVal ^ j₀) ≤ (erMeasure n p q) E_bad_all := by
      calc ENNReal.ofReal ((1 / 4 : ℝ) * qVal ^ j₀)
          = ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal ((1 / 2 : ℝ) * qVal ^ j₀) := by
            rw [← ENNReal.ofReal_mul (by norm_num)]
            congr 1; ring
        _ ≤ (∑ t : Fin M_pairs, (erMeasure n p q).fst (A t)) *
              ENNReal.ofReal ((1 / 2 : ℝ) * qVal ^ j₀) := by gcongr
        _ = ∑ t : Fin M_pairs, (erMeasure n p q).fst (A t) *
              ENNReal.ofReal ((1 / 2 : ℝ) * qVal ^ j₀) := Finset.sum_mul _ _ _
        _ ≤ ∑ t : Fin M_pairs, (erMeasure n p q) ((A t ×ˢ Set.univ) ∩
              {ω : erOmega n | 0 < (commonNeighborsFinset (erGraph ω) (uP t) (vP t)).card ∧
                (4 * c₁ / S) * ((commonNeighborsFinset (erGraph ω) (uP t) (vP t)).card : ℝ) ≤
                  ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) (uP t) (vP t)).card :
                    ℝ)}) := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            obtain ⟨pA, hpA⟩ := hA_coords t
            exact pair_erMeasure_lower_bound_at hc0 hc1 hm4 hn_eq hm_ceil_96 hm_ceil_48 hp hq
              (huvP t) E_edge (hE_edge_disj t) (A t) pA hpA
        _ = (erMeasure n p q) (⋃ t ∈ (Finset.univ : Finset (Fin M_pairs)),
              ((A t ×ˢ Set.univ) ∩
                {ω : erOmega n | 0 < (commonNeighborsFinset (erGraph ω) (uP t) (vP t)).card ∧
                  (4 * c₁ / S) * ((commonNeighborsFinset (erGraph ω) (uP t) (vP t)).card : ℝ) ≤
                    ((badCommonNeighborsFinset (erGraph ω) (erGoodEdges ω) (uP t) (vP t)).card :
                      ℝ)})) :=
            (measure_biUnion_finset hdisj_all fun _ _ ↦ MeasurableSet.of_discrete).symm
        _ ≤ (erMeasure n p q) E_bad_all := by
            refine measure_mono fun ω hω ↦ ?_
            rcases Set.mem_iUnion₂.mp hω with ⟨t, _, ht⟩
            exact hsub_all t ht
    exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).mp hmeas_ge
  have hE_bad_le : (erMeasure n p q).real E_bad_all ≤ 3 * (n : ℝ) ^ (-γ) := by
    let GoodEv : Set (erOmega n) :=
      {ω | maxBadNeighborRatio (erGraph ω) (erGoodEdges ω) < 4 * c₁ / Real.sqrt (Real.log (n : ℝ))}
    have hsub : E_bad_all ⊆ GoodEvᶜ := by
      intro ω hω hgood
      simp only [Set.mem_ofPred_eq, E_bad_all] at hω
      simp only [Set.mem_ofPred_eq, GoodEv] at hgood
      have hS_eq' : Real.sqrt (Real.log (n : ℝ)) = S := rfl
      rw [hS_eq'] at hgood
      exact absurd (lt_of_le_of_lt hω hgood) (lt_irrefl _)
    have hc_eq := measureReal_compl (μ := erMeasure n p q) (s := GoodEv) MeasurableSet.of_discrete
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at hc_eq
    have hc_eq' : (erMeasure n p q).real GoodEvᶜ = 1 - (erMeasure n p q).real GoodEv := by
      simpa [measureReal_def] using hc_eq
    have hmono := measureReal_mono (μ := erMeasure n p q) hsub
    have hprob' : 1 - 3 * (n : ℝ) ^ (-γ) ≤ (erMeasure n p q).real GoodEv := hprob
    linarith only [hmono, hc_eq', hprob']
  have htail_lt : 3 * (n : ℝ) ^ (-γ) < (1 / 4 : ℝ) * qVal ^ j₀ := by
    have hq_pos : 0 < qVal := div_pos hc1 hS_pos
    have hlog12_lt : Real.log 12 < 3 := by
      have h27 : (27 / 10 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
      have hpow3 : (27 / 10 : ℝ) ^ 3 < Real.exp 1 ^ 3 :=
        pow_lt_pow_left₀ h27 (by norm_num) (by norm_num)
      have hexp3_eq : Real.exp 1 ^ 3 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [hexp3_eq] at hpow3
      exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith only [hpow3])
    have hlog_q_bd : Real.log (S / c₁) ≤ 2 * Real.sqrt (1 / c₁) * (m : ℝ) := by
      let y : ℝ := Real.sqrt (S / c₁)
      have hy_pos : 0 < y := Real.sqrt_pos.mpr (div_pos hS_pos hc1)
      have hlog_sq : Real.log (S / c₁) = 2 * Real.log y := by
        have hsq : y ^ 2 = S / c₁ := Real.sq_sqrt (div_pos hS_pos hc1).le
        rw [← hsq, Real.log_pow]; norm_num
      have hlog_y : Real.log y ≤ y := by
        have h1 := Real.log_le_sub_one_of_pos hy_pos
        linarith only [h1]
      have hy_le : y ≤ Real.sqrt (1 / c₁) * (m : ℝ) := by
        dsimp [y]
        rw [show S / c₁ = (1 / c₁) * S by ring, Real.sqrt_mul (by positivity)]
        have hsqrt_S : Real.sqrt S ≤ (m : ℝ) := by
          rw [← Real.sqrt_sq hm_pos.le]
          exact Real.sqrt_le_sqrt hS_le_m2
        exact mul_le_mul_of_nonneg_left hsqrt_S (Real.sqrt_nonneg _)
      linarith only [hlog_sq, hlog_y, hy_le]
    have hj0_bd : (j₀ : ℝ) ≤ (6 * c₁ * c₀ ^ 2 + 1) * (m : ℝ) ^ 2 := by
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
      have hc : (j₀ : ℝ) < 6 * c₁ * c₀ ^ 2 * S + 1 := Nat.ceil_lt_add_one (by positivity)
      have hS_bd : 6 * c₁ * c₀ ^ 2 * S ≤ 6 * c₁ * c₀ ^ 2 * (m : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hS_le_m2 (by positivity)
      have hm2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm1]
      linarith only [hc, hS_bd, hm2]
    have hprod_bd : (j₀ : ℝ) * Real.log (S / c₁) ≤ Kconst * (m : ℝ) ^ 3 := by
      have h1 : (j₀ : ℝ) * Real.log (S / c₁) ≤
          ((6 * c₁ * c₀ ^ 2 + 1) * (m : ℝ) ^ 2) * (2 * Real.sqrt (1 / c₁) * (m : ℝ)) := by
        by_cases hlog_nn : 0 ≤ Real.log (S / c₁)
        · exact mul_le_mul hj0_bd hlog_q_bd hlog_nn (by positivity)
        · push Not at hlog_nn
          have hL : (j₀ : ℝ) * Real.log (S / c₁) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hlog_nn.le
          exact hL.trans (by positivity)
      calc (j₀ : ℝ) * Real.log (S / c₁)
          ≤ ((6 * c₁ * c₀ ^ 2 + 1) * (m : ℝ) ^ 2) * (2 * Real.sqrt (1 / c₁) * (m : ℝ)) := h1
        _ = Kconst * (m : ℝ) ^ 3 := by dsimp [Kconst]; ring
    have hm_K : Kconst + 3 ≤ (γ / 2) * (m : ℝ) := by
      have h1 : Nat.ceil (2 * (Kconst + 3) / γ) ≤ m := Nat.le_of_succ_le hm_ceil_K
      have h2 : 2 * (Kconst + 3) / γ ≤ (m : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast h1)
      calc Kconst + 3 = (γ / 2) * (2 * (Kconst + 3) / γ) := by field_simp [hγ.ne']
        _ ≤ (γ / 2) * (m : ℝ) := mul_le_mul_of_nonneg_left h2 (by positivity)
    have hpoly : Kconst * (m : ℝ) ^ 3 < (γ / 2) * (m : ℝ) ^ 4 - 3 := by
      have hm_ge4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm4
      have hm3_pos : 0 < (m : ℝ) ^ 3 := pow_pos hm_pos 3
      have hmul : (Kconst + 3) * (m : ℝ) ^ 3 ≤ ((γ / 2) * (m : ℝ)) * (m : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right hm_K hm3_pos.le
      have hm3_ge : (64 : ℝ) ≤ (m : ℝ) ^ 3 := by
        have h64 : (4 : ℝ) ^ 3 ≤ (m : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hm_ge4 3
        linarith only [h64]
      linarith only [hmul, hm3_ge]
    have hlog_cmp : Real.log 12 - γ * L < (j₀ : ℝ) * Real.log qVal := by
      have hq_inv : Real.log qVal = -Real.log (S / c₁) := by
        dsimp [qVal]
        rw [← inv_div S c₁, Real.log_inv]
      rw [hq_inv]
      have hγL : (γ / 2) * (m : ℝ) ^ 4 < γ * L := by
        rw [hL_eq]
        have hm4_pos : 0 < (m : ℝ) ^ 4 := pow_pos hm_pos 4
        have h4 : 0 < γ * (m : ℝ) ^ 4 := mul_pos hγ hm4_pos
        nlinarith only [hlog2_lo, h4]
      linarith only [hlog12_lt, hprod_bd, hpoly, hγL]
    have hexp_cmp : 12 * (n : ℝ) ^ (-γ) < qVal ^ j₀ := by
      rw [Real.rpow_def_of_pos hn_pos]
      have hlhs : 12 * Real.exp (L * (-γ)) = Real.exp (Real.log 12 - γ * L) := by
        rw [Real.exp_sub, Real.exp_log (by norm_num),
          show L * (-γ) = -(γ * L) by ring, Real.exp_neg, div_eq_mul_inv]
      have hrhs : qVal ^ j₀ = Real.exp ((j₀ : ℝ) * Real.log qVal) := by
        rw [← Real.exp_log (pow_pos hq_pos j₀), Real.log_pow]
      rw [hlhs, hrhs, Real.exp_lt_exp]
      exact hlog_cmp
    linarith only [hexp_cmp]
  linarith only [hE_bad_ge, hE_bad_le, htail_lt]

/-- Counterexample refuting Eq. (`eq:order_p`) / Table 1 (`main.tex:654, 698, 728–735`) directly
on the Erdős–Rényi + independent edge-corruption probability space `(erOmega n, erMeasure n p q)`
over graph edges `maxBadNeighborRatio (erGraph ω) (erGoodEdges ω)`:
for every `c₀ > 0`, `c₁ > 0`, and `γ > 0`, taking `p = c₀ * √(log n / n)` and
`q = c₁ / √(log n)` fails to guarantee `maxBadNeighborRatio (erGraph ω) (erGoodEdges ω) <
4 * c₁ / √(log n)` with probability `≥ 1 - 3 * n ^ (-γ)` for all sufficiently large `n`. -/
theorem eq_order_p_erMeasure_counterexample :
    ¬ (∃ c₀ c₁ γ : ℝ, 0 < c₀ ∧ 0 < c₁ ∧ 0 < γ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      let pVal : ℝ := c₀ * Real.sqrt (Real.log (n : ℝ) / (n : ℝ))
      let qVal : ℝ := c₁ / Real.sqrt (Real.log (n : ℝ))
      ∃ (hp : pVal ∈ Set.Icc (0 : ℝ) 1) (hq : qVal ∈ Set.Icc (0 : ℝ) 1),
        1 - 3 * (n : ℝ) ^ (-γ) ≤
          (erMeasure n ⟨pVal, hp⟩ ⟨qVal, hq⟩).real
            {ω | maxBadNeighborRatio (erGraph ω) (erGoodEdges ω) <
              4 * c₁ / Real.sqrt (Real.log (n : ℝ))}) := by
  intro ⟨c₀, c₁, γ, hc0, hc1, hγ, N, hN⟩
  let Kconst : ℝ := 2 * (6 * c₁ * c₀ ^ 2 + 1) * Real.sqrt (1 / c₁)
  let m : ℕ :=
    max N (max 4 (max (Nat.ceil (4 / c₀)) (max (Nat.ceil (96 / c₀ ^ 2))
      (max (Nat.ceil (48 * c₁ + 8 / c₀ ^ 2))
        (Nat.ceil (2 * (Kconst + 3) / γ) + 1)))))
  let n : ℕ := 2 ^ (m ^ 4)
  have hm4 : 4 ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have hm_le_pow4 : m ≤ m ^ 4 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hpow4_lt_n : m ^ 4 < n := Nat.lt_two_pow_self
  have hN_le_m : N ≤ m := le_max_left _ _
  have hN_le_n : N ≤ n := by omega
  obtain ⟨hp, hq, hprob⟩ := hN n hN_le_n
  have hm_ceil_4 : Nat.ceil (4 / c₀) ≤ m :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hm96 : Nat.ceil (96 / c₀ ^ 2) ≤ m :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hm48 : Nat.ceil (48 * c₁ + 8 / c₀ ^ 2) ≤ m :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hmK : Nat.ceil (2 * (Kconst + 3) / γ) + 1 ≤ m :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
  exact eq_order_p_erMeasure_counterexample_at hc0 hc1 hγ hm4 rfl hm_ceil_4 hm96 hm48 hmK hp hq
    hprob

end ErdosRenyiCounterexample

end Papers.arxiv_2511_02329

end

