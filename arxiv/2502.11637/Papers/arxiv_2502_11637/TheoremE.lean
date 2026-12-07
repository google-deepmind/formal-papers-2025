module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Zalinescu, "On the definition of
   "almost LUR (ALUR)" notion", arXiv:2502.11637, https://arxiv.org/abs/2502.11637. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11637.DefinitionsAndCritique

/-!
# Theorem E: Dual Characterization of Sphere-Rotund and $w^*$-ALUR Points

This module formalizes Zălinescu's main constructive theorem (`Theorem E`, `arXiv:2502.11637v2`,
lines 1220–1383), proving `[BaHuLiTr00, Theorem 6]` and `[BaHuLi04, Proposition 2.5]` with
$\lim_m \liminf_n$ in place of $\lim_m \lim_n$:

1. **Open-ball infimum formula** (`openBall_inf_eq`, equation (3)):
   $\inf z^*(B(z, r)) = z^*(z) - r$ for $z^* \in S_{X^*}$ and $r > 0$.
2. **Nested-ball lower bound inequality** (`theoremE_ineq_rz3`, equation (4)):
   $c \le \inf y_n^*(B_n) = y_n^*(x_n) - r_n \le 0$ when $0 \in B_n$.
3. **Six-way equivalence** (`theoremE`) and all six individual pairwise implications
   (`theoremE_a_implies_b`, `theoremE_b_implies_b'`, `theoremE_b'_implies_c`,
   `theoremE_c_implies_d`, `theoremE_d_implies_e`, `theoremE_e_implies_a`), together with the
   `[BaHuLiTr00, Theorem 6]` five-way specialization (`baHuLiTr00_theorem6`) and the
   `[BaHuLi04, Proposition 2.5]` equivalence (`baHuLi04_proposition2_5`).
4. **Concrete intended-domain witnesses** (`theoremE_witness_euclidean2`,
   `theoremE_counterexample_l1_2`) demonstrating joint satisfiability on `EuclideanSpace ℝ (Fin 2)`
   and failure on the non-sphere-rotund functional `pr₁ + pr₂` of `WithLp 1 (ℝ × ℝ)`.

## Main declarations

* `Papers.arxiv_2502_11637.openBall_inf_eq`: equation (3).
* `Papers.arxiv_2502_11637.theoremE_ineq_rz3`: inequality (4).
* `Papers.arxiv_2502_11637.theoremE_a_implies_b`,
  `Papers.arxiv_2502_11637.theoremE_b_implies_b'`,
  `Papers.arxiv_2502_11637.theoremE_b'_implies_c`,
  `Papers.arxiv_2502_11637.theoremE_c_implies_d`,
  `Papers.arxiv_2502_11637.theoremE_d_implies_e`,
  `Papers.arxiv_2502_11637.theoremE_e_implies_a`: the six cycle implications of Theorem E.
* `Papers.arxiv_2502_11637.theoremE`:
  full six-way equivalence `(a) ↔ (b) ↔ (b') ↔ (c) ↔ (d) ↔ (e)`.
* `Papers.arxiv_2502_11637.baHuLiTr00_theorem6`,
  `Papers.arxiv_2502_11637.baHuLi04_proposition2_5`: the five-way `[BaHuLiTr00, Theorem 6]` and
  two-way `[BaHuLi04, Proposition 2.5]` corollaries.
* `Papers.arxiv_2502_11637.theoremE_witness_euclidean2`,
  `Papers.arxiv_2502_11637.theoremE_counterexample_l1_2`: positive and negative witnesses.

## Source correspondence

- `main.tex` (`arXiv:2502.11637v2`):
  - Lines 1217–1244: `theoremE`, `baHuLiTr00_theorem6`, `baHuLi04_proposition2_5`.
  - Lines 1252–1256 (equation (3)): `openBall_inf_eq`.
  - Lines 1259–1278: `theoremE_a_implies_b`.
  - Lines 1280–1288: `theoremE_b_implies_b'`.
  - Lines 1292–1327 (equation (4)): `theoremE_ineq_rz3`, `theoremE_b'_implies_c`.
  - Lines 1329–1330: `theoremE_c_implies_d`.
  - Lines 1332–1340: `theoremE_d_implies_e`.
  - Lines 1342–1383: `theoremE_e_implies_a`.
-/

public section

open Filter Metric NormedSpace Set Topology
open scoped ENNReal

namespace Papers.arxiv_2502_11637

section TheoremE

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- **Equation (3)** (`arXiv:2502.11637v2`, lines 1252–1256): for `z ∈ X`,
`z^* ∈ S_{X^*}`, and `r > 0`, `inf z^*(B(z, r)) = z^*(z) - r`. -/
theorem openBall_inf_eq (z : X) (z' : StrongDual ℝ X) (hz' : ‖z'‖ = 1) {r : ℝ} (hr : 0 < r) :
    sInf (z' '' ball z r) = z' z - r := by
  rw [NormedSpace.sInf_image_ball_eq z' z hr, hz', mul_one]

/-- **Inequality (4)** (`arXiv:2502.11637v2`, lines 1301–1306): if `0 ∈ B(x_n, r_n)` and
`z^* ∈ S_{X^*}`, then `inf z^*(B(x_n, r_n)) = z^*(x_n) - r_n ≤ 0`. -/
theorem theoremE_ineq_rz3 {x_n : X} {r_n : ℝ} (hr : 0 < r_n) (h0 : (0 : X) ∈ ball x_n r_n)
    {z' : StrongDual ℝ X} (hz' : ‖z'‖ = 1) :
    sInf (z' '' ball x_n r_n) = z' x_n - r_n ∧ z' x_n - r_n ≤ 0 := by
  have heq : sInf (z' '' ball x_n r_n) = z' x_n - r_n := openBall_inf_eq x_n z' hz' hr
  refine ⟨heq, ?_⟩
  rw [← heq]
  have hbdd : BddBelow (z' '' ball x_n r_n) := by
    refine ⟨z' x_n - r_n, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hnorm : z' x_n - z' y ≤ r_n := by
      calc z' x_n - z' y = z' (x_n - y) := (map_sub z' x_n y).symm
        _ ≤ ‖z' (x_n - y)‖ := le_abs_self _
        _ ≤ ‖z'‖ * ‖x_n - y‖ := z'.le_opNorm _
        _ = ‖y - x_n‖ := by rw [hz', one_mul, norm_sub_rev]
        _ ≤ r_n := (mem_ball_iff_norm.1 hy).le
    linarith
  calc sInf (z' '' ball x_n r_n) ≤ z' 0 := csInf_le hbdd (mem_image_of_mem z' h0)
    _ = 0 := map_zero z'

/-- **Theorem E (`arXiv:2502.11637v2`, lines 1220–1244)**: for a real normed space `X` and
`x^* ∈ S_{X^*}`, the six conditions `(a)`, `(b)`, `(b')`, `(c)`, `(d)`, and `(e)` are equivalent
when `w^*`-ALUR is defined via $\lim_m \liminf_n$. -/
theorem theoremE (x' : StrongDual ℝ X) (hx' : ‖x'‖ = 1) :
    List.TFAE
      [ isSphereRotundPoint x',
        isWeakStarALURPoint x',
        ∀ u' : ℕ → StrongDual ℝ X, (∀ n, ‖u' n‖ ≤ 1) →
          isAsymptoticallyNormed (fun n ↦ (1 / 2 : ℝ) • (u' n + x'))
            (inclusionInDoubleDual ℝ X '' closedBall (0 : X) 1) →
          Tendsto (fun n ↦ StrongDual.toWeakDual (u' n)) atTop (𝓝 (StrongDual.toWeakDual x')),
        ∀ (c : ℕ → X) (r : ℕ → ℝ), isUnboundedNestedBalls c r →
          BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
          ∀ y' : ℕ → StrongDual ℝ X, (∀ n, ‖y' n‖ = 1) →
          BddBelow (Set.range fun n ↦ sInf (y' n '' ball (c n) (r n))) →
          Tendsto (fun n ↦ StrongDual.toWeakDual (y' n)) atTop (𝓝 (StrongDual.toWeakDual x')),
        ∀ (c : ℕ → X) (r : ℕ → ℝ), isUnboundedNestedBalls c r →
          BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
          ∀ y' : StrongDual ℝ X, ‖y'‖ = 1 → BddBelow (y' '' ⋃ n, ball (c n) (r n)) → y' = x',
        ∀ (c : ℕ → X) (r : ℕ → ℝ), isUnboundedNestedBalls c r →
          BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
          (⋃ n, ball (c n) (r n)) = {z : X | sInf (x' '' ⋃ n, ball (c n) (r n)) < x' z} ] :=
  NormedSpace.tfae_isSphereRotundPoint_strongDual x' hx'

/-- **Theorem E, `(a) => (b)`** (`arXiv:2502.11637v2`, lines 1259–1278). -/
theorem theoremE_a_implies_b {x' : StrongDual ℝ X} (hx' : ‖x'‖ = 1)
    (ha : isSphereRotundPoint x') : isWeakStarALURPoint x' :=
  ((theoremE x' hx').out 1 2).mp ha

/-- **Theorem E, `(b) => (b')`** (`arXiv:2502.11637v2`, lines 1280–1288). -/
theorem theoremE_b_implies_b' {x' : StrongDual ℝ X} (hx' : ‖x'‖ = 1)
    (hb : isWeakStarALURPoint x') :
    ∀ u' : ℕ → StrongDual ℝ X, (∀ n, ‖u' n‖ ≤ 1) →
      isAsymptoticallyNormed (fun n ↦ (1 / 2 : ℝ) • (u' n + x'))
        (inclusionInDoubleDual ℝ X '' closedBall (0 : X) 1) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (u' n)) atTop (𝓝 (StrongDual.toWeakDual x')) :=
  ((theoremE x' hx').out 2 3).mp hb

/-- **Theorem E, `(b') => (c)`** (`arXiv:2502.11637v2`, lines 1292–1327). -/
theorem theoremE_b'_implies_c {x' : StrongDual ℝ X} (hx' : ‖x'‖ = 1)
    (hb' : ∀ u' : ℕ → StrongDual ℝ X, (∀ n, ‖u' n‖ ≤ 1) →
      isAsymptoticallyNormed (fun n ↦ (1 / 2 : ℝ) • (u' n + x'))
        (inclusionInDoubleDual ℝ X '' closedBall (0 : X) 1) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (u' n)) atTop (𝓝 (StrongDual.toWeakDual x'))) :
    ∀ (c : ℕ → X) (r : ℕ → ℝ), isUnboundedNestedBalls c r →
      BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
      ∀ y' : ℕ → StrongDual ℝ X, (∀ n, ‖y' n‖ = 1) →
      BddBelow (Set.range fun n ↦ sInf (y' n '' ball (c n) (r n))) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (y' n)) atTop (𝓝 (StrongDual.toWeakDual x')) :=
  ((theoremE x' hx').out 3 4).mp hb'

/-- **Theorem E, `(c) => (d)`** (`arXiv:2502.11637v2`, lines 1329–1330). -/
theorem theoremE_c_implies_d {x' : StrongDual ℝ X} (hx' : ‖x'‖ = 1)
    (hc : ∀ (c : ℕ → X) (r : ℕ → ℝ), isUnboundedNestedBalls c r →
      BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
      ∀ y' : ℕ → StrongDual ℝ X, (∀ n, ‖y' n‖ = 1) →
      BddBelow (Set.range fun n ↦ sInf (y' n '' ball (c n) (r n))) →
      Tendsto (fun n ↦ StrongDual.toWeakDual (y' n)) atTop (𝓝 (StrongDual.toWeakDual x'))) :
    ∀ (c : ℕ → X) (r : ℕ → ℝ), isUnboundedNestedBalls c r →
      BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
      ∀ y' : StrongDual ℝ X, ‖y'‖ = 1 → BddBelow (y' '' ⋃ n, ball (c n) (r n)) → y' = x' :=
  ((theoremE x' hx').out 4 5).mp hc

/-- **Theorem E, `(d) => (e)`** (`arXiv:2502.11637v2`, lines 1332–1340). -/
theorem theoremE_d_implies_e {x' : StrongDual ℝ X} (hx' : ‖x'‖ = 1)
    (hd : ∀ (c : ℕ → X) (r : ℕ → ℝ), isUnboundedNestedBalls c r →
      BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
      ∀ y' : StrongDual ℝ X, ‖y'‖ = 1 → BddBelow (y' '' ⋃ n, ball (c n) (r n)) → y' = x') :
    ∀ (c : ℕ → X) (r : ℕ → ℝ), isUnboundedNestedBalls c r →
      BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
      (⋃ n, ball (c n) (r n)) = {z : X | sInf (x' '' ⋃ n, ball (c n) (r n)) < x' z} :=
  ((theoremE x' hx').out 5 6).mp hd

/-- **Theorem E, `(e) => (a)`** (`arXiv:2502.11637v2`, lines 1342–1383). -/
theorem theoremE_e_implies_a {x' : StrongDual ℝ X} (hx' : ‖x'‖ = 1)
    (he : ∀ (c : ℕ → X) (r : ℕ → ℝ), isUnboundedNestedBalls c r →
      BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
      (⋃ n, ball (c n) (r n)) = {z : X | sInf (x' '' ⋃ n, ball (c n) (r n)) < x' z}) :
    isSphereRotundPoint x' :=
  ((theoremE x' hx').out 6 1).mp he

/-- **`[BaHuLiTr00, Theorem 6]` under $\lim_m \liminf_n$** (`arXiv:2502.11637v2`, lines 1217–1218):
removing `(b')` from Theorem E yields the five-way equivalence `(a) ↔ (b) ↔ (c) ↔ (d) ↔ (e)`. -/
theorem baHuLiTr00_theorem6 (x' : StrongDual ℝ X) (hx' : ‖x'‖ = 1) :
    List.TFAE
      [ isSphereRotundPoint x',
        isWeakStarALURPoint x',
        ∀ (c : ℕ → X) (r : ℕ → ℝ), isUnboundedNestedBalls c r →
          BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
          ∀ y' : ℕ → StrongDual ℝ X, (∀ n, ‖y' n‖ = 1) →
          BddBelow (Set.range fun n ↦ sInf (y' n '' ball (c n) (r n))) →
          Tendsto (fun n ↦ StrongDual.toWeakDual (y' n)) atTop (𝓝 (StrongDual.toWeakDual x')),
        ∀ (c : ℕ → X) (r : ℕ → ℝ), isUnboundedNestedBalls c r →
          BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
          ∀ y' : StrongDual ℝ X, ‖y'‖ = 1 → BddBelow (y' '' ⋃ n, ball (c n) (r n)) → y' = x',
        ∀ (c : ℕ → X) (r : ℕ → ℝ), isUnboundedNestedBalls c r →
          BddBelow (x' '' ⋃ n, ball (c n) (r n)) →
          (⋃ n, ball (c n) (r n)) = {z : X | sInf (x' '' ⋃ n, ball (c n) (r n)) < x' z} ] := by
  have h6 := theoremE x' hx'
  tfae_have 1 ↔ 2 := h6.out 1 2
  tfae_have 2 ↔ 3 := h6.out 2 4
  tfae_have 3 ↔ 4 := h6.out 4 5
  tfae_have 4 ↔ 5 := h6.out 5 6
  tfae_finish

/-- **`[BaHuLi04, Proposition 2.5]`** (`arXiv:2502.11637v2`, lines 365–373 & 1216–1230):
`x^* ∈ S_{X^*}` is a rotund point of `B_{X^*}` if and only if for every sequence
`{x_n^*} ⊆ B_{X^*}`, asymptotic norming of `{(x_n^* + x^*) / 2}` by `B_X` implies
`w*-lim x_n^* = x^*`. -/
theorem baHuLi04_proposition2_5 (x' : StrongDual ℝ X) (hx' : ‖x'‖ = 1) :
    isSphereRotundPoint x' ↔
      ∀ u' : ℕ → StrongDual ℝ X, (∀ n, ‖u' n‖ ≤ 1) →
        isAsymptoticallyNormed (fun n ↦ (1 / 2 : ℝ) • (u' n + x'))
          (inclusionInDoubleDual ℝ X '' closedBall (0 : X) 1) →
        Tendsto (fun n ↦ StrongDual.toWeakDual (u' n)) atTop (𝓝 (StrongDual.toWeakDual x')) :=
  (theoremE x' hx').out 1 3

/-- **Positive witness for Theorem E**: on the two-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 2)`, every unit functional `x' ∈ S_{X^*}` satisfies all six equivalent
conditions of `theoremE`. -/
theorem theoremE_witness_euclidean2
    (x' : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (hx' : ‖x'‖ = 1) :
    isWeakStarALURPoint x' :=
  NormedSpace.isWeakStarAlmostLURPoint_euclideanSpace_fin_two x' hx'

/-- **Sharpness counterexample for Theorem E**: on `WithLp 1 (ℝ × ℝ)`, the coordinate-sum
functional `x' = pr₁ + pr₂` has norm `1` and is an extreme point of `B_{X^*}`, yet fails both
`isSphereRotundPoint` and `isWeakStarALURPoint`. -/
theorem theoremE_counterexample_l1_2 :
    ¬ isWeakStarALURPoint (WithLp.fstL (1 : ℝ≥0∞) ℝ ℝ ℝ + WithLp.sndL (1 : ℝ≥0∞) ℝ ℝ ℝ) :=
  NormedSpace.not_isWeakStarAlmostLURPoint_strongDual_withLpOne_fst_add_snd

end TheoremE

end Papers.arxiv_2502_11637
