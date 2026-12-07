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

public import Papers.arxiv_2510_03922.CurveStrictMonotonicity
public import Papers.arxiv_2510_03922.PrimitiveConvergence
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative


/-!
# Quasi-Stationary Yaglom Limit and Section 3 Recursion

This module formalizes the Section 3 Perron–Frobenius / quasi-stationary Yaglom limit theory for
the two-edge $l = 1, k \ge 2$ backward Markov chain of Couronné, Gallo, and Rolla
(`arXiv:2510.03922`, Section 3, lines 717–758):

1. **Conditional backward recursion and Yaglom limit $r_{p, q}$**:
   `condBackReachProb`, `rayReachProb_twoEdge_l_one_rec_cond` (`\eqref{eq:recursionci}`),
   `yaglomLimit` ($\lambda$), `yaglomBackRatio` ($r_{p, q}$), and `tendsto_condBackReachProb`
   ($r_i^{(M)}(p, q) \to r_{p, q}$ as $i \to \infty$ uniformly in $M \ge i$).
2. **Asymptotic recursion `\eqref{eq:second_rec}`, $q_c$ fixed-point identity, and $k = 2$ bound**:
   `rayReachProb_twoEdge_l_one_eventually_between`, `thetaTwo_pos_of_rec_gt_at`,
   `thetaTwo_eq_zero_of_rec_le_at`, `qc_eq_yaglomBackRatio`, `yaglomBackRatio_two_eq`, and
   `yaglomBackRatio_two_le`.

## Main declarations

- `Papers.arxiv_2510_03922.condBackReachProb`: conditional probability
  $r_i^{(M)}(p, q) = \mathbb{P}_{p,q}(Y^{(M)}_{i-k} = 1 \mid Y^{(M)}_{i-1} = 1)$.
- `Papers.arxiv_2510_03922.rayReachProb_twoEdge_l_one_rec_cond`: equation
  `\eqref{eq:recursionci}`.
- `Papers.arxiv_2510_03922.yaglomLimit`: normalized Yaglom quasi-stationary distribution
  $\lambda$ on $\{0, 1\}^k \setminus \{\mathbf{0}\}$.
- `Papers.arxiv_2510_03922.yaglomBackRatio`: limiting ratio $r_{p, q} = \lim_i r_i$.
- `Papers.arxiv_2510_03922.tendsto_condBackReachProb`: convergence $r_i^{(M)} \to r_{p, q}$.
- `Papers.arxiv_2510_03922.rayReachProb_twoEdge_l_one_eventually_between`:
  `\eqref{eq:second_rec}`.
- `Papers.arxiv_2510_03922.qc_eq_yaglomBackRatio`: exact fixed-point identity
  $q_c = \frac{1 - p d}{d^k - p r_{p, q_c} d}$.
- `Papers.arxiv_2510_03922.yaglomBackRatio_two_eq` and `yaglomBackRatio_two_le`: explicit
  formula and linear bound $r_{p, q} \le 8 d p$ when $k = 2$.

## Source correspondence

- `multirange251208.tex`, Section 3 (lines 717–758,
  `\eqref{eq:recursionci}`, `\eqref{eq:second_rec}`, Yaglom limit $\lambda$ and $r_{p, q}$, and
  the implicit equation $q_c = \frac{1 - pd}{d^k - p r_{p, q_c} d}$).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix MeasureTheory Polynomial ProbabilityTheory Set Topology
open scoped ENNReal Finset Matrix unitInterval

namespace Papers.arxiv_2510_03922

/-! ### 1. Conditional recursion `\eqref{eq:recursionci}` and Yaglom limit $r_{p, q}$ -/

section YaglomSection

/-- The conditional backward reachability probability
$$r_i^{(M)}(p, q) := \mathbb{P}_{p,q}(Y^{(M)}_{i-k} = 1 \mid Y^{(M)}_{i-l} = 1)
  = \frac{\mathbb{P}_{p,q}(Y^{(M)}_{i-k} = 1 \wedge Y^{(M)}_{i-l} = 1)}
         {\mathbb{P}_{p,q}(Y^{(M)}_{i-l} = 1)}$$
appearing in Section 3 (`\eqref{eq:recursionci}` and `\eqref{eq:assumption_conjecture}`). -/
noncomputable def condBackReachProb (d : ℕ) (hd : 2 ≤ d) (l k : ℕ)
    (p q : unitInterval) (M i : ℕ) : ℝ :=
  (percMeasure d (twoEdgeLengths l k) (twoEdgeProb p q)).real
    ({ ω | rayBackReach d hd (twoEdgeLengths l k) M (i - k : ℤ) ω = true } ∩
     { ω | rayBackReach d hd (twoEdgeLengths l k) M (i - l : ℤ) ω = true }) /
  (percMeasure d (twoEdgeLengths l k) (twoEdgeProb p q)).real
    { ω | rayBackReach d hd (twoEdgeLengths l k) M (i - l : ℤ) ω = true }

theorem condBackReachProb_def (d : ℕ) (hd : 2 ≤ d) (l k : ℕ)
    (p q : unitInterval) (M i : ℕ) :
    condBackReachProb d hd l k p q M i =
      (percMeasure d (twoEdgeLengths l k) (twoEdgeProb p q)).real
        ({ ω | rayBackReach d hd (twoEdgeLengths l k) M (i - k : ℤ) ω = true } ∩
         { ω | rayBackReach d hd (twoEdgeLengths l k) M (i - l : ℤ) ω = true }) /
      (percMeasure d (twoEdgeLengths l k) (twoEdgeProb p q)).real
        { ω | rayBackReach d hd (twoEdgeLengths l k) M (i - l : ℤ) ω = true } :=
  rfl

/-- **Equation `\eqref{eq:recursionci}` of `arXiv:2510.03922`**:
For $d \ge 2$, $l = 1 < k$, $p, q \in [0, 1]$, and $M \ge i \ge k$,
$$u_i = p u_{i-1} + q u_{i-k} - p q r_i u_{i-1}.$$ -/
theorem rayReachProb_twoEdge_l_one_rec_cond (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k)
    (p q : unitInterval) {M i : ℕ} (hik : k ≤ i) (hiM : i ≤ M) :
    rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) i =
      (p : ℝ) * rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) +
        (q : ℝ) * rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - k) -
        (p : ℝ) * (q : ℝ) * condBackReachProb d hd 1 k p q M i *
          rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) := by
  have hrec := rayReachProb_twoEdge_rec d hd zero_lt_one (by omega : 1 < k) p q hik hiM
  rw [hrec, condBackReachProb_def]
  let len := twoEdgeLengths 1 k
  let prob := twoEdgeProb p q
  have hk_mono : StrictMono len := by
    intro a b hab
    have hlen : len = ![1, k] := rfl
    rw [hlen]
    fin_cases a <;> fin_cases b <;> simp_all
    omega
  let A : Set (LongRangeEdge d len → Bool) :=
    { ω | rayBackReach d hd len M (i - k : ℤ) ω = true }
  let B : Set (LongRangeEdge d len → Bool) :=
    { ω | rayBackReach d hd len M (i - 1 : ℤ) ω = true }
  have hB_eq : (percMeasure d len prob).real B = rayReachProb d hd len prob (i - 1) := by
    have h1 : (i - 1 : ℤ) = ((i - 1 : ℕ) : ℤ) := by omega
    have h2 : i - 1 ≤ M := by omega
    dsimp [B]
    rw [h1]
    exact prob_rayBackReach_eq_rayReachProb d hd len hk_mono prob h2
  have hinter_comm :
      ({ ω | rayBackReach d hd len M (i - 1 : ℤ) ω = true } ∩
       { ω | rayBackReach d hd len M (i - k : ℤ) ω = true }) = A ∩ B :=
    Set.inter_comm _ _
  have hmul_div :
      (percMeasure d len prob).real (A ∩ B) / (percMeasure d len prob).real B *
        rayReachProb d hd len prob (i - 1) =
      (percMeasure d len prob).real (A ∩ B) := by
    rw [← hB_eq]
    by_cases hB0 : (percMeasure d len prob).real B = 0
    · have hAB0 : (percMeasure d len prob).real (A ∩ B) = 0 := by
        have hle : (percMeasure d len prob).real (A ∩ B) ≤ (percMeasure d len prob).real B :=
          measureReal_mono Set.inter_subset_right
        have hnonneg : 0 ≤ (percMeasure d len prob).real (A ∩ B) := measureReal_nonneg
        linarith
      rw [hB0, hAB0, mul_zero]
    · exact div_mul_cancel₀ _ hB0
  change (p : ℝ) * rayReachProb d hd len prob (i - 1) +
        (q : ℝ) * rayReachProb d hd len prob (i - k) -
        (p : ℝ) * (q : ℝ) * (percMeasure d len prob).real
          ({ ω | rayBackReach d hd len M (i - 1 : ℤ) ω = true } ∩
           { ω | rayBackReach d hd len M (i - k : ℤ) ω = true }) =
      (p : ℝ) * rayReachProb d hd len prob (i - 1) +
        (q : ℝ) * rayReachProb d hd len prob (i - k) -
        (p : ℝ) * (q : ℝ) *
          ((percMeasure d len prob).real (A ∩ B) / (percMeasure d len prob).real B) *
          rayReachProb d hd len prob (i - 1)
  rw [hinter_comm]
  have hreassoc :
      (p : ℝ) * (q : ℝ) *
          ((percMeasure d len prob).real (A ∩ B) / (percMeasure d len prob).real B) *
          rayReachProb d hd len prob (i - 1) =
        (p : ℝ) * (q : ℝ) *
          ((percMeasure d len prob).real (A ∩ B) / (percMeasure d len prob).real B *
            rayReachProb d hd len prob (i - 1)) := by ring
  rw [hreassoc, hmul_div]

private lemma twoEdge_one_k_props {k : ℕ} (hk : 2 ≤ k) :
    StrictMono (twoEdgeLengths 1 k) ∧
      (∀ j : Fin 2, 0 < twoEdgeLengths 1 k j) ∧
      (∀ j : Fin 2, twoEdgeLengths 1 k j ≤ k) ∧
      Nat.setGcd (Set.range (twoEdgeLengths 1 k)) = 1 := by
  have hlen : twoEdgeLengths 1 k = ![1, k] := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b hab; rw [hlen]; fin_cases a <;> fin_cases b <;> simp_all; omega
  · intro j; rw [hlen]; fin_cases j <;> simp; omega
  · intro j; rw [hlen]; fin_cases j <;> simp; omega
  · have hmem1 : (1 : ℤ) ∈ Ideal.span ((Nat.cast : ℕ → ℤ) '' Set.range (twoEdgeLengths 1 k)) :=
      Ideal.subset_span ⟨1, ⟨0, rfl⟩, rfl⟩
    rw [Submodule.IsPrincipal.mem_iff_eq_smul_generator] at hmem1
    obtain ⟨a, ha⟩ := hmem1
    have hunit : IsUnit (Submodule.IsPrincipal.generator
        (Ideal.span ((Nat.cast : ℕ → ℤ) '' Set.range (twoEdgeLengths 1 k)))) :=
      isUnit_iff_exists_inv.mpr ⟨a, by rw [mul_comm, ← smul_eq_mul]; exact ha.symm⟩
    exact Int.isUnit_iff_natAbs_eq.mp hunit

private theorem transMatrix_twoEdge_isPrimitive {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    Matrix.IsPrimitive (transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) := by
  obtain ⟨_, hk_pos, hk_le, hgcd⟩ := twoEdge_one_k_props hk
  have hk_last : twoEdgeLengths 1 k ⟨2 - 1, by omega⟩ = k := rfl
  have hprim := transMatrix_isPrimitive (by omega : 0 < 2) (twoEdgeLengths 1 k)
    hk_pos (fun j ↦ hk_last ▸ hk_le j) hgcd
    (p := twoEdgeProb p q)
    (fun j ↦ by fin_cases j; exacts [hp0, hq0])
    (fun j ↦ by fin_cases j; exacts [hp1, hq1])
  exact hk_last ▸ hprim

/-- Existence and uniqueness of the normalized Perron–Frobenius left eigenvector (Yaglom limit)
for the primitive two-edge transition matrix $Q(p, q)$ with $l = 1 < k$ and $p, q \in (0, 1)$. -/
theorem yaglom_eigenvector_exists_unique {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    ∃! u : NonzeroState k → ℝ,
      (∀ x, 0 < u x) ∧ (∑ x, u x = 1) ∧
        u ᵥ* transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k) =
          (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) • u := by
  have : NeZero k := ⟨by omega⟩
  let Q : Matrix (NonzeroState k) (NonzeroState k) ℝ :=
    transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)
  have hprim : Q.IsPrimitive := transMatrix_twoEdge_isPrimitive hk hp0 hp1 hq0 hq1
  have hirr : Q.IsIrreducible := hprim.isIrreducible
  obtain ⟨r, u, v, hr_pos, hu_pos, hv_pos, hQv, huQ, hu_sum⟩ :=
    exists_pos_left_right_eigenvector hirr
  have hsr : spectralRadius ℂ (Q.map (↑) : Matrix (NonzeroState k) (NonzeroState k) ℂ) =
      ENNReal.ofReal r :=
    Matrix.spectralRadius_eq_of_mulVec_eq_smul hprim.nonneg hv_pos hQv
  have hrho_eq : rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k) = r := by
    rw [rhoQ_def]
    change (spectralRadius ℂ (Q.map (↑) : Matrix (NonzeroState k) (NonzeroState k) ℂ)).toReal = r
    rw [hsr, ENNReal.toReal_ofReal hr_pos.le]
  rw [hrho_eq]
  refine ⟨u, ⟨hu_pos, hu_sum, huQ⟩, ?_⟩
  rintro w ⟨hw_pos, hw_sum, hwQ⟩
  have hQt_irr : Qᵀ.IsIrreducible := hirr.transpose
  have hQu' : Qᵀ *ᵥ u = r • u := by rwa [Matrix.mulVec_transpose]
  have hQw' : Qᵀ *ᵥ w = r • w := by rwa [Matrix.mulVec_transpose]
  obtain ⟨c, rfl⟩ := hQt_irr.exists_eq_smul_of_mulVec_eq_smul hu_pos hQu' hQw'
  have hsum : ∑ x, (c • u) x = c * ∑ x, u x := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [hu_sum, mul_one] at hsum
  have hc1 : c = 1 := by linarith [hw_sum]
  subst hc1
  exact one_smul ℝ u

/-- Normalized Yaglom quasi-stationary limit $\lambda(\mathbf{x})$ on
$\{0, 1\}^k \setminus \{\mathbf{0}\}$ (`arXiv:2510.03922`, Section 3, line 730): for $k \ge 2$ and
$p, q \in (0, 1)$, $\lambda$ is the unique strictly positive probability distribution satisfying
$\lambda Q(p, q) = \rho_Q(p, q) \lambda$; outside these hypotheses it defaults to `0`. -/
noncomputable def yaglomLimit (k : ℕ) (p q : unitInterval) : NonzeroState k → ℝ :=
  if h : 2 ≤ k ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < (q : ℝ) ∧ (q : ℝ) < 1 then
    Classical.choose (yaglom_eigenvector_exists_unique h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  else 0

theorem yaglomLimit_spec {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    (∀ x, 0 < yaglomLimit k p q x) ∧
      (∑ x, yaglomLimit k p q x = 1) ∧
      yaglomLimit k p q ᵥ* transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k) =
        (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) • yaglomLimit k p q := by
  have hcond : 2 ≤ k ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < (q : ℝ) ∧ (q : ℝ) < 1 :=
    ⟨hk, hp0, hp1, hq0, hq1⟩
  have heq : yaglomLimit k p q =
      Classical.choose (yaglom_eigenvector_exists_unique hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
        hcond.2.2.2.2) := dite_eq_iff.mpr (Or.inl ⟨hcond, rfl⟩)
  rw [heq]
  exact (Classical.choose_spec
    (yaglom_eigenvector_exists_unique hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2)).1

theorem yaglomLimit_eq_of_eigenvector {k : ℕ} (hk : 2 ≤ k) {p q : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    {u : NonzeroState k → ℝ} (hu_pos : ∀ x, 0 < u x) (hu_sum : ∑ x, u x = 1)
    (huQ : u ᵥ* transMatrix (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k) =
      (rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p q) (km := k)) • u) :
    u = yaglomLimit k p q := by
  have hcond : 2 ≤ k ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < (q : ℝ) ∧ (q : ℝ) < 1 :=
    ⟨hk, hp0, hp1, hq0, hq1⟩
  have heq : yaglomLimit k p q =
      Classical.choose (yaglom_eigenvector_exists_unique hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
        hcond.2.2.2.2) := dite_eq_iff.mpr (Or.inl ⟨hcond, rfl⟩)
  rw [heq]
  exact (Classical.choose_spec
    (yaglom_eigenvector_exists_unique hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1
      hcond.2.2.2.2)).2 u ⟨hu_pos, hu_sum, huQ⟩

/-- Limiting conditional backward probability
$$r_{p,q} := \frac{\lambda(\{\mathbf{x} : x_1 = x_k = 1\})}{\lambda(\{\mathbf{x} : x_k = 1\})}$$
from Section 3 (`arXiv:2510.03922`, line 738). Guarded by `hk : 0 < k` (`0` if `k = 0`). -/
noncomputable def yaglomBackRatio (k : ℕ) (p q : unitInterval) : ℝ :=
  if hk : 0 < k then
    (∑ x : NonzeroState k with x.1 ⟨0, hk⟩ = true ∧
        x.1 ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = true, yaglomLimit k p q x) /
      (∑ x : NonzeroState k with x.1 ⟨k - 1, Nat.sub_lt hk zero_lt_one⟩ = true,
        yaglomLimit k p q x)
  else 0

theorem yaglomBackRatio_nonneg (k : ℕ) (p q : unitInterval) :
    0 ≤ yaglomBackRatio k p q := by
  classical
  by_cases hk0 : 0 < k
  · rw [yaglomBackRatio, dite_eq_left_of_eq_true (eq_true hk0)]
    by_cases hcond : 2 ≤ k ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < (q : ℝ) ∧ (q : ℝ) < 1
    · obtain ⟨hpos, _, _⟩ :=
        yaglomLimit_spec hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2
      exact div_nonneg (Finset.sum_nonneg fun x _ ↦ (hpos x).le)
        (Finset.sum_nonneg fun x _ ↦ (hpos x).le)
    · have h0 : yaglomLimit k p q = 0 := by
        rw [yaglomLimit, dite_eq_right_of_eq_false (eq_false hcond)]
      simp [h0]
  · rw [yaglomBackRatio, dite_eq_right_of_eq_false (eq_false hk0)]

theorem yaglomBackRatio_le_one (k : ℕ) (p q : unitInterval) :
    yaglomBackRatio k p q ≤ 1 := by
  classical
  by_cases hk0 : 0 < k
  · rw [yaglomBackRatio, dite_eq_left_of_eq_true (eq_true hk0)]
    by_cases hcond : 2 ≤ k ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < (q : ℝ) ∧ (q : ℝ) < 1
    · obtain ⟨hpos, _, _⟩ :=
        yaglomLimit_spec hcond.1 hcond.2.1 hcond.2.2.1 hcond.2.2.2.1 hcond.2.2.2.2
      let T : Finset (NonzeroState k) := Finset.univ.filter fun x : NonzeroState k ↦
        x.1 ⟨0, hk0⟩ = true ∧ x.1 ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ = true
      let S : Finset (NonzeroState k) := Finset.univ.filter fun x : NonzeroState k ↦
        x.1 ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ = true
      have hsub : T ⊆ S := by
        intro x hx
        simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact hx.2
      have hS_ne : S.Nonempty := ⟨⟨oneState k, oneState_ne_zeroState hk0⟩, by simp [S]⟩
      have hden_pos : 0 < ∑ x ∈ S, yaglomLimit k p q x :=
        Finset.sum_pos (fun x _ ↦ hpos x) hS_ne
      change (∑ x ∈ T, yaglomLimit k p q x) / (∑ x ∈ S, yaglomLimit k p q x) ≤ 1
      rw [div_le_one hden_pos]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ (hpos x).le
    · have h0 : yaglomLimit k p q = 0 := by
        rw [yaglomLimit, dite_eq_right_of_eq_false (eq_false hcond)]
      simp [h0]
  · rw [yaglomBackRatio, dite_eq_right_of_eq_false (eq_false hk0)]
    exact zero_le_one

private theorem measurableSet_rayBackReach' (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (M : ℕ) (s : ℤ) (b : Bool) :
    MeasurableSet { ω : LongRangeEdge d k → Bool | rayBackReach d hd k M s ω = b } := by
  by_cases hs : s ≤ 0
  · have hconst : ∀ ω, rayBackReach d hd k M s ω = true :=
      fun ω ↦ rayBackReach_of_nonpos d hd k M hs ω
    cases b <;> simp [hconst]
  · push Not at hs
    have htrue : { ω : LongRangeEdge d k → Bool | rayBackReach d hd k M s ω = true } =
        ⋃ r : ℕ, ⋃ (_ : M ≤ r),
          { ω | OpenPath k ω (rayVertex d hd (M - s.toNat)) (rayVertex d hd r) } := by
      ext ω
      simp [rayBackReach_eq_true_iff_of_pos d hd k M hs]
    have hmeas_true :
        MeasurableSet { ω : LongRangeEdge d k → Bool | rayBackReach d hd k M s ω = true } := by
      rw [htrue]
      exact MeasurableSet.iUnion fun r ↦ MeasurableSet.iUnion fun _ ↦ measurableSet_openPath k _ _
    cases b
    · have hcompl : { ω : LongRangeEdge d k → Bool | rayBackReach d hd k M s ω = false } =
          { ω | rayBackReach d hd k M s ω = true }ᶜ := by ext ω; simp
      rw [hcompl]; exact hmeas_true.compl
    · exact hmeas_true

private theorem measurableSet_rayWindow' (d : ℕ) (hd : 2 ≤ d) {m : ℕ} (k : Fin m → ℕ)
    (km M i : ℕ) (x : State km) :
    MeasurableSet { ω : LongRangeEdge d k → Bool | rayWindow d hd k km M i ω = x } := by
  have heq : { ω : LongRangeEdge d k → Bool | rayWindow d hd k km M i ω = x } =
      ⋂ r : Fin km, { ω | rayBackReach d hd k M ((i : ℤ) - (km - 1 - r.1)) ω = x r } := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, _root_.funext_iff, rayWindow_apply]
  rw [heq]
  exact MeasurableSet.iInter fun r ↦ measurableSet_rayBackReach' d hd k M _ _

/-- **Yaglom convergence of conditional backward reachability (`arXiv:2510.03922`, Section 3,
lines 734–740)**:
For $d \ge 2$, $k \ge 2$, and $0 < p, q < 1$, $r_i^{(M)}(p, q) \to r_{p, q}$ as $i \to \infty$
uniformly in the horizon $M \ge i$. -/
theorem tendsto_condBackReachProb (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k)
    {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    ∀ ε > 0, ∃ N : ℕ, k ≤ N ∧ ∀ M i : ℕ, N ≤ i → i ≤ M →
      |condBackReachProb d hd 1 k p q M i - yaglomBackRatio k p q| < ε := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hk0 : 0 < k := by omega
  let len := twoEdgeLengths 1 k
  let prob := twoEdgeProb p q
  obtain ⟨hk_mono, hk_pos, hk_le, _⟩ := twoEdge_one_k_props hk
  let Q : Matrix (NonzeroState k) (NonzeroState k) ℝ := transMatrix len prob (km := k)
  have hprim : Q.IsPrimitive := transMatrix_twoEdge_isPrimitive hk hp0 hp1 hq0 hq1
  have hirr : Q.IsIrreducible := hprim.isIrreducible
  obtain ⟨r, u₀, v, hr_pos, hu₀_pos, hv_pos, hQv, hu₀Q, hu₀_sum⟩ :=
    exists_pos_left_right_eigenvector hirr
  have hsr : spectralRadius ℂ (Q.map (↑) : Matrix (NonzeroState k) (NonzeroState k) ℂ) =
      ENNReal.ofReal r :=
    Matrix.spectralRadius_eq_of_mulVec_eq_smul hprim.nonneg hv_pos hQv
  have hrho_eq : rhoQ len prob (km := k) = r := by
    rw [rhoQ_def]
    change (spectralRadius ℂ (Q.map (↑) : Matrix (NonzeroState k) (NonzeroState k) ℂ)).toReal = r
    rw [hsr, ENNReal.toReal_ofReal hr_pos.le]
  have hu₀_eq : u₀ = yaglomLimit k p q :=
    yaglomLimit_eq_of_eigenvector hk hp0 hp1 hq0 hq1 hu₀_pos hu₀_sum (hrho_eq ▸ hu₀Q)
  let x₁ : NonzeroState k := ⟨oneState k, oneState_ne_zeroState hk0⟩
  let T : Finset (NonzeroState k) := Finset.univ.filter fun x : NonzeroState k ↦
    x.1 ⟨0, hk0⟩ = true ∧ x.1 ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ = true
  let S : Finset (NonzeroState k) := Finset.univ.filter fun x : NonzeroState k ↦
    x.1 ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩ = true
  have hS_ne : S.Nonempty := ⟨x₁, by simp [S, x₁]⟩
  have hratio_lim :
      Tendsto (fun t : ℕ ↦ (∑ y ∈ T, (Q ^ t) x₁ y) / (∑ y ∈ S, (Q ^ t) x₁ y))
        atTop (𝓝 (yaglomBackRatio k p q)) := by
    have hlim := tendsto_primitive_row_ratio hprim hr_pos hu₀_pos hv_pos hQv hu₀Q x₁ T S hS_ne
    have hlim_eq : (∑ y ∈ T, u₀ y) / (∑ y ∈ S, u₀ y) = yaglomBackRatio k p q := by
      rw [hu₀_eq, yaglomBackRatio, dite_eq_left_of_eq_true (eq_true hk0)]
    rwa [hlim_eq] at hlim
  have hcond_eq : ∀ M i : ℕ, k ≤ i → i ≤ M →
      condBackReachProb d hd 1 k p q M i =
        (∑ y ∈ T, (Q ^ (i - 1)) x₁ y) / (∑ y ∈ S, (Q ^ (i - 1)) x₁ y) := by
    intro M i hik hiM
    have hi1 : i - 1 ≤ M := by omega
    have hidx0 : ((i - 1 : ℕ) : ℤ) - ((k : ℤ) - 1 - ((0 : ℕ) : ℤ)) = (i - k : ℤ) := by omega
    have hidx0' : ((i - 1 : ℕ) : ℤ) - ((k : ℤ) - 1) = (i - k : ℤ) := by omega
    have hidxk : ((i - 1 : ℕ) : ℤ) - ((k : ℤ) - 1 - ((k - 1 : ℕ) : ℤ)) = (i - 1 : ℤ) := by omega
    have hinter_eq :
        ({ ω : LongRangeEdge d len → Bool | rayBackReach d hd len M (i - k : ℤ) ω = true } ∩
         { ω | rayBackReach d hd len M (i - 1 : ℤ) ω = true }) =
        ⋃ y ∈ T, { ω | rayWindow d hd len k M (i - 1) ω = y.1 } := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, T,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hk_tr, h1_tr⟩
        have hne : rayWindow d hd len k M (i - 1) ω ≠ zeroState k := by
          intro hzero
          have hlast := congrFun hzero ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩
          rw [rayWindow_apply, zeroState_apply, hidxk, h1_tr] at hlast
          exact Bool.false_ne_true hlast.symm
        refine ⟨⟨rayWindow d hd len k M (i - 1) ω, hne⟩, ⟨?_, ?_⟩, rfl⟩
        · simpa only [rayWindow_apply, Nat.cast_zero, sub_zero, hidx0'] using hk_tr
        · simpa only [rayWindow_apply, hidxk] using h1_tr
      · rintro ⟨y, ⟨hy0, hyk⟩, hwin⟩
        have h0' := congrFun hwin ⟨0, hk0⟩
        have hk' := congrFun hwin ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩
        rw [rayWindow_apply] at h0' hk'
        simp only [Nat.cast_zero, sub_zero] at h0'
        rw [hidx0', hy0] at h0'
        rw [hidxk, hyk] at hk'
        exact ⟨h0', hk'⟩
    have hS_eq :
        { ω : LongRangeEdge d len → Bool | rayBackReach d hd len M (i - 1 : ℤ) ω = true } =
        ⋃ y ∈ S, { ω | rayWindow d hd len k M (i - 1) ω = y.1 } := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, S,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h1_tr
        have hne : rayWindow d hd len k M (i - 1) ω ≠ zeroState k := by
          intro hzero
          have hlast := congrFun hzero ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩
          rw [rayWindow_apply, zeroState_apply, hidxk, h1_tr] at hlast
          exact Bool.false_ne_true hlast.symm
        refine ⟨⟨rayWindow d hd len k M (i - 1) ω, hne⟩, ?_, rfl⟩
        simpa only [rayWindow_apply, hidxk] using h1_tr
      · rintro ⟨y, hyk, hwin⟩
        have hk' := congrFun hwin ⟨k - 1, Nat.sub_lt hk0 zero_lt_one⟩
        rw [rayWindow_apply, hidxk, hyk] at hk'
        exact hk'
    have hmeas_win : ∀ y : NonzeroState k,
        MeasurableSet { ω : LongRangeEdge d len → Bool | rayWindow d hd len k M (i - 1) ω = y.1 } :=
      fun y ↦ measurableSet_rayWindow' d hd len k M (i - 1) y.1
    have hdisj_win : ∀ {y₁ y₂ : NonzeroState k}, y₁ ≠ y₂ →
        Disjoint { ω | rayWindow d hd len k M (i - 1) ω = y₁.1 }
          { ω | rayWindow d hd len k M (i - 1) ω = y₂.1 } := by
      intro y₁ y₂ hne
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hne (Subtype.ext (h1.symm.trans h2))
    have hnum_eq :
        (percMeasure d len prob).real
          ({ ω | rayBackReach d hd len M (i - k : ℤ) ω = true } ∩
           { ω | rayBackReach d hd len M (i - 1 : ℤ) ω = true }) =
        ∑ y ∈ T, (Q ^ (i - 1)) x₁ y := by
      rw [hinter_eq, measureReal_biUnion_finset (fun y₁ _ y₂ _ hne ↦ hdisj_win hne)
        (fun y _ ↦ hmeas_win y)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [prob_rayWindow_eq d hd len hk_mono hk_pos hk_le prob hk0 (i - 1) hi1 y.1,
        fullTransMatrix_pow_nonzero len prob (i - 1) x₁ y]
    have hden_eq :
        (percMeasure d len prob).real
          { ω | rayBackReach d hd len M (i - 1 : ℤ) ω = true } =
        ∑ y ∈ S, (Q ^ (i - 1)) x₁ y := by
      rw [hS_eq, measureReal_biUnion_finset (fun y₁ _ y₂ _ hne ↦ hdisj_win hne)
        (fun y _ ↦ hmeas_win y)]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [prob_rayWindow_eq d hd len hk_mono hk_pos hk_le prob hk0 (i - 1) hi1 y.1,
        fullTransMatrix_pow_nonzero len prob (i - 1) x₁ y]
    rw [condBackReachProb_def]
    change (percMeasure d len prob).real
          ({ ω | rayBackReach d hd len M (i - k : ℤ) ω = true } ∩
           { ω | rayBackReach d hd len M (i - 1 : ℤ) ω = true }) /
        (percMeasure d len prob).real
          { ω | rayBackReach d hd len M (i - 1 : ℤ) ω = true } = _
    rw [hnum_eq, hden_eq]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hratio_lim ε hε
  refine ⟨max N₀ k + 1, by omega, fun M i hiN hiM ↦ ?_⟩
  have hik : k ≤ i := by omega
  rw [hcond_eq M i hik hiM]
  exact hN₀ (i - 1) (by omega)

/-! ### 3. Asymptotic recursion `\eqref{eq:second_rec}`, $q_c$ identity, and $k = 2$ bound -/

section SectionThreeEquation

/-- **Equation `\eqref{eq:second_rec}` of `arXiv:2510.03922` (Section 3, line 744)**:
For $d \ge 2$, $k \ge 2$, $0 < p, q < 1$, and every $\varepsilon > 0$, there exists $N \ge k$
such that for all $i \ge N$,
$$p u_{i-1} + q u_{i-k} - p q (r_{p, q} + \varepsilon) u_{i-1} \le u_i \le
  p u_{i-1} + q u_{i-k} - p q (r_{p, q} - \varepsilon) u_{i-1}.$$ -/
theorem rayReachProb_twoEdge_l_one_eventually_between (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k)
    {p q : unitInterval} (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1)
    (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, k ≤ N ∧ ∀ i : ℕ, N ≤ i →
      (p : ℝ) * rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) +
        (q : ℝ) * rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - k) -
        (p : ℝ) * (q : ℝ) * (yaglomBackRatio k p q + ε) *
          rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) ≤
        rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) i ∧
      rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) i ≤
        (p : ℝ) * rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) +
          (q : ℝ) * rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - k) -
          (p : ℝ) * (q : ℝ) * (yaglomBackRatio k p q - ε) *
            rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) := by
  obtain ⟨N, hkN, hN⟩ := tendsto_condBackReachProb d hd hk hp0 hp1 hq0 hq1 ε hε
  refine ⟨N, hkN, fun i hiN ↦ ?_⟩
  have hik : k ≤ i := le_trans hkN hiN
  have hrec := rayReachProb_twoEdge_l_one_rec_cond d hd hk p q hik le_rfl
  have hdist := abs_lt.mp (hN i i hiN le_rfl)
  have hu_nonneg : 0 ≤ rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) :=
    rayReachProb_nonneg d hd _ _ _
  have hpq_nonneg : 0 ≤ (p : ℝ) * (q : ℝ) := mul_nonneg p.2.1 q.2.1
  have h1 : (p : ℝ) * (q : ℝ) * condBackReachProb d hd 1 k p q i i *
      rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) ≤
      (p : ℝ) * (q : ℝ) * (yaglomBackRatio k p q + ε) *
      rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) := by
    gcongr
    linarith
  have h2 : (p : ℝ) * (q : ℝ) * (yaglomBackRatio k p q - ε) *
      rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) ≤
      (p : ℝ) * (q : ℝ) * condBackReachProb d hd 1 k p q i i *
      rayReachProb d hd (twoEdgeLengths 1 k) (twoEdgeProb p q) (i - 1) := by
    gcongr
    linarith
  rw [hrec]
  exact ⟨by linarith, by linarith⟩

private theorem exists_root_twoEdge_super_at (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l)
    (hlk : l < k) {a b : ℝ} (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (hgt : 1 < a * (d : ℝ) ^ l + b * (d : ℝ) ^ k) :
    ∃ r : ℝ, (d : ℝ)⁻¹ < r ∧ r ^ k = a * r ^ (k - l) + b := by
  let g : ℝ → ℝ := fun x ↦ x ^ k - a * x ^ (k - l) - b
  have hcont : Continuous g :=
    (continuous_pow k).sub (continuous_const.mul (continuous_pow (k - l))) |>.sub continuous_const
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hinv_lt2 : (d : ℝ)⁻¹ < 2 := by
    have : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith
  have hg_inv : g ((d : ℝ)⁻¹) < 0 := by
    dsimp [g]
    have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd_pos k
    have hpow_l : ((d : ℝ)⁻¹) ^ (k - l) * (d : ℝ) ^ k = (d : ℝ) ^ l := by
      rw [inv_pow, inv_mul_eq_div, div_eq_iff (pow_ne_zero _ hd_pos.ne'),
        ← pow_add, add_comm l (k - l), Nat.sub_add_cancel (le_of_lt hlk)]
    have hmul : g ((d : ℝ)⁻¹) * (d : ℝ) ^ k = 1 - (a * (d : ℝ) ^ l + b * (d : ℝ) ^ k) := by
      calc (((d : ℝ)⁻¹) ^ k - a * ((d : ℝ)⁻¹) ^ (k - l) - b) * (d : ℝ) ^ k
          = (((d : ℝ)⁻¹) * (d : ℝ)) ^ k - a * (((d : ℝ)⁻¹) ^ (k - l) * (d : ℝ) ^ k) -
              b * (d : ℝ) ^ k := by rw [mul_pow]; ring
        _ = 1 - (a * (d : ℝ) ^ l + b * (d : ℝ) ^ k) := by
              rw [inv_mul_cancel₀ hd_pos.ne', one_pow, hpow_l]; ring
    exact neg_of_mul_neg_left (by linarith : g ((d : ℝ)⁻¹) * (d : ℝ) ^ k < 0) hdk_pos.le
  have hg_two : 0 ≤ g 2 := by
    dsimp [g]
    have h2kl : (2 : ℝ) ^ (k - l) ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ]
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      simpa using this
    have ha_le : a * (2 : ℝ) ^ (k - l) ≤ 1 * (2 : ℝ) ^ (k - 1) :=
      mul_le_mul ha1 h2kl (pow_nonneg (by norm_num) _) zero_le_one
    linarith
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hinv_lt2.le hcont.continuousOn
    ⟨hg_inv.le, hg_two⟩
  refine ⟨r, ?_, ?_⟩
  · by_contra hle
    have heq : r = (d : ℝ)⁻¹ := le_antisymm (not_lt.mp hle) hr_mem.1
    rw [heq] at hr_eq; linarith
  · dsimp [g] at hr_eq; linarith

private theorem exists_root_twoEdge_sub_at (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l)
    (hlk : l < k) {a b : ℝ} (hb0 : 0 < b)
    (hsub : a * (d : ℝ) ^ l + b * (d : ℝ) ^ k < 1) :
    ∃ r : ℝ, 0 < r ∧ r < (d : ℝ)⁻¹ ∧ r ^ k = a * r ^ (k - l) + b := by
  let g : ℝ → ℝ := fun x ↦ x ^ k - a * x ^ (k - l) - b
  have hcont : Continuous g :=
    (continuous_pow k).sub (continuous_const.mul (continuous_pow (k - l))) |>.sub continuous_const
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hinv_pos : 0 < (d : ℝ)⁻¹ := inv_pos.mpr hd_pos
  have hg_zero : g 0 < 0 := by
    dsimp [g]; rw [zero_pow (by omega), zero_pow (by omega)]; linarith
  have hg_inv : 0 < g ((d : ℝ)⁻¹) := by
    dsimp [g]
    have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd_pos k
    have hpow_l : ((d : ℝ)⁻¹) ^ (k - l) * (d : ℝ) ^ k = (d : ℝ) ^ l := by
      rw [inv_pow, inv_mul_eq_div, div_eq_iff (pow_ne_zero _ hd_pos.ne'),
        ← pow_add, add_comm l (k - l), Nat.sub_add_cancel (le_of_lt hlk)]
    have hmul : g ((d : ℝ)⁻¹) * (d : ℝ) ^ k = 1 - (a * (d : ℝ) ^ l + b * (d : ℝ) ^ k) := by
      calc (((d : ℝ)⁻¹) ^ k - a * ((d : ℝ)⁻¹) ^ (k - l) - b) * (d : ℝ) ^ k
          = (((d : ℝ)⁻¹) * (d : ℝ)) ^ k - a * (((d : ℝ)⁻¹) ^ (k - l) * (d : ℝ) ^ k) -
              b * (d : ℝ) ^ k := by rw [mul_pow]; ring
        _ = 1 - (a * (d : ℝ) ^ l + b * (d : ℝ) ^ k) := by
              rw [inv_mul_cancel₀ hd_pos.ne', one_pow, hpow_l]; ring
    exact pos_of_mul_pos_left (by linarith : 0 < g ((d : ℝ)⁻¹) * (d : ℝ) ^ k) hdk_pos.le
  obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hinv_pos.le hcont.continuousOn
    ⟨hg_zero.le, hg_inv.le⟩
  refine ⟨r, ?_, ?_, ?_⟩
  · by_contra hle
    have heq : r = 0 := le_antisymm (not_lt.mp hle) hr_mem.1
    rw [heq] at hr_eq; linarith
  · by_contra hge
    have heq : r = (d : ℝ)⁻¹ := le_antisymm hr_mem.2 (not_lt.mp hge)
    rw [heq] at hr_eq; linarith
  · dsimp [g] at hr_eq; linarith

private lemma twoEdgeLengths_props {l k : ℕ} (hl : 0 < l) (hlk : l < k) :
    StrictMono (twoEdgeLengths l k) ∧
      (∀ j : Fin 2, 0 < twoEdgeLengths l k j) ∧
      (∀ j : Fin 2, twoEdgeLengths l k j ≤ k) := by
  have hlen : twoEdgeLengths l k = ![l, k] := rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x y hab; rw [hlen]; fin_cases x <;> fin_cases y <;> simp_all
  · intro j; rw [hlen]; fin_cases j <;> simp [hl, lt_trans hl hlk]
  · intro j; rw [hlen]; fin_cases j <;> simp [le_of_lt hlk]

private theorem rhoQ_ge_root_of_rec_ge_at (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l)
    (hlk : l < k) (p q : unitInterval) {a : ℝ} (ha0 : 0 ≤ a)
    (hq0 : 0 < (q : ℝ)) (N : ℕ) (hkN : k ≤ N) {ρ : ℝ} (hρ_pos : 0 < ρ)
    (hρ_root : ρ ^ k = a * ρ ^ (k - l) + (q : ℝ))
    (hrec_gt : ∀ i : ℕ, N ≤ i →
      a * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - l) +
        (q : ℝ) * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - k) ≤
      rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) i) :
    ρ ≤ rhoQ (twoEdgeLengths l k) (twoEdgeProb p q) (km := k) := by
  let len := twoEdgeLengths l k
  let prob := twoEdgeProb p q
  obtain ⟨hk_mono, hk_pos, hk_le⟩ := twoEdgeLengths_props hl hlk
  have huN_pos : 0 < rayReachProb d hd len prob N := by
    have hpow : (q : ℝ) ^ N ≤ rayReachProb d hd len prob (N * k) := by
      have h1 := rayReachProb_mul_ge_pow d hd len hk_mono prob 1 N
      have hk1 : N * len 1 = N * k := rfl
      have hq1 : (prob 1 : ℝ) = (q : ℝ) := rfl
      rwa [hk1, hq1] at h1
    have hanti : rayReachProb d hd len prob (N * k) ≤ rayReachProb d hd len prob N :=
      rayReachProb_antitone d hd len prob (Nat.le_mul_of_pos_right N (by omega))
    exact lt_of_lt_of_le (pow_pos hq0 N) (hpow.trans hanti)
  let M : ℝ := max 1 (ρ ^ N)
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let c : ℝ := rayReachProb d hd len prob N / M
  have hc_pos : 0 < c := div_pos huN_pos hM_pos
  have hbase : ∀ i ≤ N, c * ρ ^ i ≤ rayReachProb d hd len prob i := by
    intro i hiN
    have hri_le_M : ρ ^ i ≤ M := by
      by_cases hr1 : ρ ≤ 1
      · exact (pow_le_one₀ hρ_pos.le hr1).trans (le_max_left _ _)
      · push Not at hr1
        exact (pow_le_pow_right₀ hr1.le hiN).trans (le_max_right _ _)
    calc c * ρ ^ i = rayReachProb d hd len prob N * (ρ ^ i / M) := by ring
      _ ≤ rayReachProb d hd len prob N * 1 :=
          mul_le_mul_of_nonneg_left ((div_le_one hM_pos).mpr hri_le_M)
            (rayReachProb_nonneg d hd len prob N)
      _ = rayReachProb d hd len prob N := mul_one _
      _ ≤ rayReachProb d hd len prob i := rayReachProb_antitone d hd len prob hiN
  have hind : ∀ i : ℕ, c * ρ ^ i ≤ rayReachProb d hd len prob i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hiN : i < N
      · exact hbase i hiN.le
      · push Not at hiN
        have hik_ge : k ≤ i := le_trans hkN hiN
        have h1 := ih (i - l) (by omega)
        have h2 := ih (i - k) (by omega)
        have hpow_k : ρ ^ i = ρ ^ (i - k) * ρ ^ k := by rw [← pow_add, Nat.sub_add_cancel hik_ge]
        have hpow_kl : ρ ^ (i - l) = ρ ^ (i - k) * ρ ^ (k - l) := by rw [← pow_add]; congr 1; omega
        calc c * ρ ^ i = c * (ρ ^ (i - k) * ρ ^ k) := by rw [hpow_k]
          _ = c * ρ ^ (i - k) * (a * ρ ^ (k - l) + (q : ℝ)) := by rw [hρ_root]; ring
          _ = a * (c * (ρ ^ (i - k) * ρ ^ (k - l))) + (q : ℝ) * (c * ρ ^ (i - k)) := by ring
          _ = a * (c * ρ ^ (i - l)) + (q : ℝ) * (c * ρ ^ (i - k)) := by rw [← hpow_kl]
          _ ≤ a * rayReachProb d hd len prob (i - l) +
                (q : ℝ) * rayReachProb d hd len prob (i - k) := by gcongr
          _ ≤ rayReachProb d hd len prob i := hrec_gt i hiN
  have hlim := tendsto_rayReachProb_rpow d hd len hk_mono hk_pos hk_le prob (by omega : 0 < k)
  have hc_tendsto : Tendsto (fun n : ℕ ↦ (c * ρ ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 ρ) := by
    have heq : (fun n : ℕ ↦ (c * ρ ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) =
        fun n : ℕ ↦ c ^ (((n + 1 : ℕ) : ℝ)⁻¹) * ρ := by
      ext n
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      rw [Real.mul_rpow hc_pos.le (pow_nonneg hρ_pos.le _), ← Real.rpow_natCast ρ (n + 1),
        ← Real.rpow_mul hρ_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    rw [heq]
    have hpow0 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using ((tendsto_const_nhds (x := c)).rpow hpow0 (Or.inl hc_pos.ne')).mul
      (tendsto_const_nhds (x := ρ))
  exact le_of_tendsto_of_tendsto hc_tendsto (hlim.comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall fun n ↦ Real.rpow_le_rpow
      (mul_nonneg hc_pos.le (pow_nonneg hρ_pos.le _)) (hind (n + 1))
      (inv_nonneg.mpr (Nat.cast_nonneg _)))

private theorem rhoQ_le_root_of_rec_le_at (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l)
    (hlk : l < k) (p q : unitInterval) {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (N : ℕ) (hkN : k ≤ N) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_lt1 : ρ < 1)
    (hρ_root : ρ ^ k = a * ρ ^ (k - l) + b)
    (hrec_le : ∀ i : ℕ, N ≤ i →
      rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) i ≤
        a * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - l) +
          b * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - k)) :
    rhoQ (twoEdgeLengths l k) (twoEdgeProb p q) (km := k) ≤ ρ := by
  let len := twoEdgeLengths l k
  let prob := twoEdgeProb p q
  obtain ⟨hk_mono, hk_pos, hk_le⟩ := twoEdgeLengths_props hl hlk
  let C : ℝ := (ρ ^ N)⁻¹
  have hρN_pos : 0 < ρ ^ N := pow_pos hρ_pos N
  have hC_pos : 0 < C := inv_pos.mpr hρN_pos
  have hind : ∀ i : ℕ, rayReachProb d hd len prob i ≤ C * ρ ^ i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hiN : i < N
      · have hρN_le : ρ ^ N ≤ ρ ^ i := pow_le_pow_of_le_one hρ_pos.le hρ_lt1.le hiN.le
        calc rayReachProb d hd len prob i ≤ 1 := rayReachProb_le_one d hd len prob i
          _ = C * ρ ^ N := (inv_mul_cancel₀ hρN_pos.ne').symm
          _ ≤ C * ρ ^ i := mul_le_mul_of_nonneg_left hρN_le hC_pos.le
      · push Not at hiN
        have hik_ge : k ≤ i := le_trans hkN hiN
        have h1 := ih (i - l) (by omega)
        have h2 := ih (i - k) (by omega)
        have hpow_k : ρ ^ i = ρ ^ (i - k) * ρ ^ k := by rw [← pow_add, Nat.sub_add_cancel hik_ge]
        have hpow_kl : ρ ^ (i - l) = ρ ^ (i - k) * ρ ^ (k - l) := by rw [← pow_add]; congr 1; omega
        calc rayReachProb d hd len prob i
            ≤ a * rayReachProb d hd len prob (i - l) +
                b * rayReachProb d hd len prob (i - k) := hrec_le i hiN
          _ ≤ a * (C * ρ ^ (i - l)) + b * (C * ρ ^ (i - k)) := by gcongr
          _ = C * ρ ^ (i - k) * (a * ρ ^ (k - l) + b) := by rw [hpow_kl]; ring
          _ = C * (ρ ^ (i - k) * ρ ^ k) := by rw [← hρ_root]; ring
          _ = C * ρ ^ i := by rw [← hpow_k]
  have hlim := tendsto_rayReachProb_rpow d hd len hk_mono hk_pos hk_le prob (by omega : 0 < k)
  have hC_tendsto : Tendsto (fun n : ℕ ↦ (C * ρ ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹))
      atTop (𝓝 ρ) := by
    have heq : (fun n : ℕ ↦ (C * ρ ^ (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) =
        fun n : ℕ ↦ C ^ (((n + 1 : ℕ) : ℝ)⁻¹) * ρ := by
      ext n
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      rw [Real.mul_rpow hC_pos.le (pow_nonneg hρ_pos.le _), ← Real.rpow_natCast ρ (n + 1),
        ← Real.rpow_mul hρ_pos.le, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
    rw [heq]
    have hpow0 : Tendsto (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa using ((tendsto_const_nhds (x := C)).rpow hpow0 (Or.inl hC_pos.ne')).mul
      (tendsto_const_nhds (x := ρ))
  exact le_of_tendsto_of_tendsto (hlim.comp (tendsto_add_atTop_nat 1)) hC_tendsto
    (Eventually.of_forall fun n ↦ Real.rpow_le_rpow
      (rayReachProb_nonneg d hd len prob (n + 1)) (hind (n + 1))
      (inv_nonneg.mpr (Nat.cast_nonneg _)))

/-- Threshold-$N$ supercritical criterion from an eventual lower recurrence:
if $0 \le a \le 1$, $q > 0$, $a d^l + q d^k > 1$, and
$u_i \ge a u_{i-l} + q u_{i-k}$ for all $i \ge N$ (with $k \le N$), then $\theta(p, q) > 0$. -/
theorem thetaTwo_pos_of_rec_gt_at (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l)
    (hlk : l < k) (p q : unitInterval) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hq0 : 0 < (q : ℝ)) (N : ℕ) (hkN : k ≤ N)
    (hgt : 1 < a * (d : ℝ) ^ l + (q : ℝ) * (d : ℝ) ^ k)
    (hrec_gt : ∀ i : ℕ, N ≤ i →
      a * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - l) +
        (q : ℝ) * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - k) ≤
      rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) i) :
    0 < thetaTwo d l k p q := by
  obtain ⟨r, hr_gt, hr_root⟩ := exists_root_twoEdge_super_at d hd hl hlk ha1 q.2.2 hgt
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hr_pos : 0 < r := lt_trans (inv_pos.mpr hd_pos) hr_gt
  have hrho := rhoQ_ge_root_of_rec_ge_at d hd hl hlk p q ha0 hq0 N hkN hr_pos hr_root hrec_gt
  obtain ⟨hk_mono, hk_pos, hk_le⟩ := twoEdgeLengths_props hl hlk
  exact theta_pos_of_inv_d_lt_rhoQ d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
    (twoEdgeProb p q) (by omega) (lt_of_lt_of_le hr_gt hrho)

/-- Threshold-$N$ subcritical criterion from an eventual linear upper recurrence:
if $a \ge 0$, $b > 0$, $a d^l + b d^k < 1$, and $u_i \le a u_{i-l} + b u_{i-k}$ for all
$i \ge N$ (with $k \le N$), then $\theta(p, q) = 0$. -/
theorem thetaTwo_eq_zero_of_rec_le_at (d : ℕ) (hd : 2 ≤ d) {l k : ℕ} (hl : 0 < l)
    (hlk : l < k) (p q : unitInterval) {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 < b)
    (N : ℕ) (hkN : k ≤ N)
    (hsub : a * (d : ℝ) ^ l + b * (d : ℝ) ^ k < 1)
    (hrec_le : ∀ i : ℕ, N ≤ i →
      rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) i ≤
        a * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - l) +
          b * rayReachProb d hd (twoEdgeLengths l k) (twoEdgeProb p q) (i - k)) :
    thetaTwo d l k p q = 0 := by
  obtain ⟨r, hr_pos, hr_lt_inv, hr_root⟩ := exists_root_twoEdge_sub_at d hd hl hlk hb0 hsub
  have hd_gt1 : (1 : ℝ) < d := Nat.one_lt_cast.mpr (by omega)
  have hr_lt1 : r < 1 := lt_trans hr_lt_inv (inv_lt_one_of_one_lt₀ hd_gt1)
  have hrho :=
    rhoQ_le_root_of_rec_le_at d hd hl hlk p q ha0 hb0.le N hkN hr_pos hr_lt1 hr_root hrec_le
  obtain ⟨hk_mono, hk_pos, hk_le⟩ := twoEdgeLengths_props hl hlk
  exact theta_eq_zero_of_rhoQ_lt_inv_d d hd (twoEdgeLengths l k) hk_mono hk_pos hk_le
    (twoEdgeProb p q) (by omega) (lt_of_le_of_lt hrho hr_lt_inv)

/-- **Section 3 fixed-point identity for $q_c(p)$ (`arXiv:2510.03922`, Section 3, line 756)**:
For $d \ge 2$, $k \ge 2$, and $0 < p < 1/d$, writing $q_c := q_c(p) \in (0, 1)$,
$$q_c(p) = \frac{1 - p d}{d^k - p \, r_{p, q_c} \, d}.$$ -/
theorem qc_eq_yaglomBackRatio (d : ℕ) (hd : 2 ≤ d) {k : ℕ} (hk : 2 ≤ k)
    (p : unitInterval) (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / (d : ℝ)) :
    let qc_u : unitInterval := ⟨qc d 1 k p, qc_nonneg d 1 k p, qc_le_one d 1 k p⟩
    qc d 1 k p = (1 - (p : ℝ) * (d : ℝ)) /
      ((d : ℝ) ^ k - (p : ℝ) * yaglomBackRatio k p qc_u * (d : ℝ)) := by
  intro qc_u
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hdk_pos : (0 : ℝ) < (d : ℝ) ^ k := pow_pos hd_pos k
  have hdk_ge4 : (4 : ℝ) ≤ (d : ℝ) ^ k := by
    have h1 : (2 : ℝ) ^ 2 ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
    have h2 : (2 : ℝ) ^ k ≤ (d : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hd_ge2 k
    linarith
  have hp_lt1 : (p : ℝ) < 1 := by
    have : 1 / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (by linarith)
    exact lt_trans hp1 this
  have hpd_lt1 : (p : ℝ) * (d : ℝ) < 1 := by
    have := mul_lt_mul_of_pos_right hp1 hd_pos
    rwa [div_mul_cancel₀ 1 hd_pos.ne'] at this
  have hqc_pos : 0 < (qc_u : ℝ) := by
    have hlb := prop_easybounds_lower d hd zero_lt_one (by omega : 1 < k) p
      (by simpa [pow_one] using hp1.le)
    rw [pow_one] at hlb
    exact lt_of_lt_of_le (div_pos (by linarith) hdk_pos) hlb
  have hqc_lt1 : (qc_u : ℝ) < 1 := by
    have hub := prop_easybounds_upper d hd zero_lt_one (by omega : 1 < k) p
      (by simpa [pow_one] using hp1.le)
    rw [pow_one] at hub
    have hdk_inv : (1 - (p : ℝ) * (d : ℝ)) / ((1 - (p : ℝ)) * (d : ℝ) ^ k) < 1 := by
      have hden_pos : 0 < (1 - (p : ℝ)) * (d : ℝ) ^ k := mul_pos (by linarith) hdk_pos
      rw [div_lt_one hden_pos]
      have h1_lt : (1 : ℝ) < (d : ℝ) ^ (k - 1) := by
        have hpow_ge : (d : ℝ) ^ 1 ≤ (d : ℝ) ^ (k - 1) := pow_le_pow_right₀ (by linarith) (by omega)
        rw [pow_one] at hpow_ge
        linarith
      have hdk_eq : (d : ℝ) ^ k = (d : ℝ) * (d : ℝ) ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ k), pow_succ']
      have hdmul : (p : ℝ) * (d : ℝ) ^ k - (p : ℝ) * (d : ℝ) =
          (p : ℝ) * (d : ℝ) * ((d : ℝ) ^ (k - 1) - 1) := by rw [hdk_eq]; ring
      have hrem : 0 ≤ (p : ℝ) * (d : ℝ) * ((d : ℝ) ^ (k - 1) - 1) :=
        mul_nonneg (mul_nonneg p.2.1 hd_pos.le) (by linarith)
      nlinarith
    exact lt_of_le_of_lt hub hdk_inv
  let r : ℝ := yaglomBackRatio k p qc_u
  have hr0 : 0 ≤ r := yaglomBackRatio_nonneg k p qc_u
  have hr1 : r ≤ 1 := yaglomBackRatio_le_one k p qc_u
  have hpr_d_lt1 : (p : ℝ) * r * (d : ℝ) < 1 := by
    have hpr : (p : ℝ) * r ≤ (p : ℝ) := mul_le_of_le_one_right p.2.1 hr1
    nlinarith [mul_le_mul_of_nonneg_right hpr hd_pos.le, hpd_lt1]
  have hden_pos : 0 < (d : ℝ) ^ k - (p : ℝ) * r * (d : ℝ) := by linarith
  have hrho_eq : rhoQ (twoEdgeLengths 1 k) (twoEdgeProb p qc_u) (km := k) = (d : ℝ)⁻¹ :=
    rhoQ_twoEdge_qc_eq d hd zero_lt_one (by omega : 1 < k) p hp0 hqc_pos
  have hnot_gt :
      ¬ (1 - (p : ℝ) * (d : ℝ)) / ((d : ℝ) ^ k - (p : ℝ) * r * (d : ℝ)) < (qc_u : ℝ) := by
    intro hgt
    have hgap : 0 < (qc_u : ℝ) * ((d : ℝ) ^ k - (p : ℝ) * r * (d : ℝ)) - (1 - (p : ℝ) * (d : ℝ)) :=
      sub_pos.mpr ((div_lt_iff₀ hden_pos).mp hgt)
    let ε₀ : ℝ :=
      ((qc_u : ℝ) * ((d : ℝ) ^ k - (p : ℝ) * r * (d : ℝ)) - (1 - (p : ℝ) * (d : ℝ))) /
        (2 * (p : ℝ) * (qc_u : ℝ) * (d : ℝ))
    have hε₀_pos : 0 < ε₀ := div_pos hgap (by positivity)
    let ε : ℝ := min ε₀ (1 / (2 * (qc_u : ℝ)))
    have hε_pos : 0 < ε := lt_min hε₀_pos (by positivity)
    obtain ⟨N, hkN, hbet⟩ := rayReachProb_twoEdge_l_one_eventually_between d hd hk
      hp0 hp_lt1 hqc_pos hqc_lt1 hε_pos
    let a : ℝ := (p : ℝ) * (1 - (qc_u : ℝ) * (r + ε))
    have ha0 : 0 ≤ a := by
      dsimp [a]
      refine mul_nonneg p.2.1 ?_
      have h1 : (qc_u : ℝ) * ε ≤ 1 / 2 := by
        have hle : ε ≤ 1 / (2 * (qc_u : ℝ)) := min_le_right _ _
        have hmul := mul_le_mul_of_nonneg_left hle hqc_pos.le
        have hrhs : (qc_u : ℝ) * (1 / (2 * (qc_u : ℝ))) = 1 / 2 := by field_simp [hqc_pos.ne']
        linarith
      have hqc_half : (qc_u : ℝ) ≤ 1 / 2 := by
        have hub := prop_easybounds_upper d hd zero_lt_one (by omega : 1 < k) p
          (by simpa [pow_one] using hp1.le)
        have hp_half : (p : ℝ) ≤ 1 / 2 := by
          have : 1 / (d : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hd_ge2
          linarith
        have hdk_half : (2 : ℝ) ≤ (1 - (p : ℝ)) * (d : ℝ) ^ k := by nlinarith [hdk_ge4]
        have hnum_le1 : 1 - (p : ℝ) * (d : ℝ) ^ 1 ≤ 1 := by rw [pow_one]; nlinarith [p.2.1, hd_pos]
        have hfrac_le : (1 - (p : ℝ) * (d : ℝ) ^ 1) / ((1 - (p : ℝ)) * (d : ℝ) ^ k) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]
          linarith
        exact hub.trans hfrac_le
      have hprod1 : (qc_u : ℝ) * r ≤ 1 / 2 := by nlinarith [hqc_pos, hqc_half, hr0, hr1]
      linarith
    have ha1 : a ≤ 1 := by
      dsimp [a]
      have hpos_fac : 0 ≤ (qc_u : ℝ) * (r + ε) := mul_nonneg hqc_pos.le (add_nonneg hr0 hε_pos.le)
      nlinarith [p.2.1, p.2.2]
    have hsuper : 1 < a * (d : ℝ) ^ 1 + (qc_u : ℝ) * (d : ℝ) ^ k := by
      dsimp [a]
      rw [pow_one]
      have hε_le : ε ≤ ε₀ := min_le_left _ _
      have hmul : (p : ℝ) * (qc_u : ℝ) * (d : ℝ) * ε ≤
          ((qc_u : ℝ) * ((d : ℝ) ^ k - (p : ℝ) * r * (d : ℝ)) -
            (1 - (p : ℝ) * (d : ℝ))) / 2 := by
        have := mul_le_mul_of_nonneg_left hε_le (by positivity : 0 ≤ (p : ℝ) * (qc_u : ℝ) * (d : ℝ))
        have hrhs : (p : ℝ) * (qc_u : ℝ) * (d : ℝ) * ε₀ =
            ((qc_u : ℝ) * ((d : ℝ) ^ k - (p : ℝ) * r * (d : ℝ)) -
              (1 - (p : ℝ) * (d : ℝ))) / 2 := by
          dsimp [ε₀]; field_simp [hp0.ne', hqc_pos.ne', hd_pos.ne']
        linarith
      linarith
    obtain ⟨ρ, hρ_gt, hρ_root⟩ :=
      exists_root_twoEdge_super_at d hd zero_lt_one (by omega : 1 < k) ha1 qc_u.2.2 hsuper
    have hρ_pos : 0 < ρ := lt_trans (inv_pos.mpr hd_pos) hρ_gt
    have hρ_le := rhoQ_ge_root_of_rec_ge_at d hd zero_lt_one (by omega : 1 < k) p qc_u ha0
      hqc_pos N hkN hρ_pos hρ_root (fun i hiN ↦ by
        have hl := (hbet i hiN).1; dsimp [a]; linarith)
    linarith [hrho_eq, hρ_gt, hρ_le]
  have hnot_lt :
      ¬ (qc_u : ℝ) < (1 - (p : ℝ) * (d : ℝ)) / ((d : ℝ) ^ k - (p : ℝ) * r * (d : ℝ)) := by
    intro hlt
    have hgap : 0 < (1 - (p : ℝ) * (d : ℝ)) - (qc_u : ℝ) * ((d : ℝ) ^ k - (p : ℝ) * r * (d : ℝ)) :=
      sub_pos.mpr ((lt_div_iff₀ hden_pos).mp hlt)
    let ε₀ : ℝ :=
      ((1 - (p : ℝ) * (d : ℝ)) - (qc_u : ℝ) * ((d : ℝ) ^ k - (p : ℝ) * r * (d : ℝ))) /
        (2 * (p : ℝ) * (qc_u : ℝ) * (d : ℝ))
    have hε₀_pos : 0 < ε₀ := div_pos hgap (by positivity)
    let ε : ℝ := min ε₀ (r + 1 / (2 * (qc_u : ℝ)))
    have hε_pos : 0 < ε := lt_min hε₀_pos (by positivity)
    obtain ⟨N, hkN, hbet⟩ := rayReachProb_twoEdge_l_one_eventually_between d hd hk
      hp0 hp_lt1 hqc_pos hqc_lt1 hε_pos
    let a : ℝ := (p : ℝ) * (1 - (qc_u : ℝ) * (r - ε))
    have ha0 : 0 ≤ a := by
      dsimp [a]
      refine mul_nonneg p.2.1 ?_
      have hle : ε - r ≤ 1 / (2 * (qc_u : ℝ)) := by
        have hmin := min_le_right ε₀ (r + 1 / (2 * (qc_u : ℝ)))
        dsimp [ε]; linarith
      have hub : (qc_u : ℝ) * (r - ε) ≤ 1 := by
        nlinarith [hqc_pos, hqc_lt1, hr0, hr1, hε_pos]
      have heq : 1 - (qc_u : ℝ) * (r - ε) = 1 - ((qc_u : ℝ) * r - (qc_u : ℝ) * ε) := by ring
      linarith
    have hsub : a * (d : ℝ) ^ 1 + (qc_u : ℝ) * (d : ℝ) ^ k < 1 := by
      dsimp [a]
      rw [pow_one]
      have hε_le : ε ≤ ε₀ := min_le_left _ _
      have hmul : (p : ℝ) * (qc_u : ℝ) * (d : ℝ) * ε ≤
          ((1 - (p : ℝ) * (d : ℝ)) -
            (qc_u : ℝ) * ((d : ℝ) ^ k - (p : ℝ) * r * (d : ℝ))) / 2 := by
        have := mul_le_mul_of_nonneg_left hε_le (by positivity : 0 ≤ (p : ℝ) * (qc_u : ℝ) * (d : ℝ))
        have hrhs : (p : ℝ) * (qc_u : ℝ) * (d : ℝ) * ε₀ =
            ((1 - (p : ℝ) * (d : ℝ)) -
              (qc_u : ℝ) * ((d : ℝ) ^ k - (p : ℝ) * r * (d : ℝ))) / 2 := by
          dsimp [ε₀]; field_simp [hp0.ne', hqc_pos.ne', hd_pos.ne']
        linarith
      linarith
    obtain ⟨ρ, hρ_pos, hρ_lt_inv, hρ_root⟩ :=
      exists_root_twoEdge_sub_at d hd zero_lt_one (by omega : 1 < k) hqc_pos hsub
    have hd_gt1 : (1 : ℝ) < d := Nat.one_lt_cast.mpr (by omega)
    have hρ_lt1 : ρ < 1 := lt_trans hρ_lt_inv (inv_lt_one_of_one_lt₀ hd_gt1)
    have hrho_le := rhoQ_le_root_of_rec_le_at d hd zero_lt_one (by omega : 1 < k) p qc_u ha0
      hqc_pos.le N hkN hρ_pos hρ_lt1 hρ_root (fun i hiN ↦ by
        have hu := (hbet i hiN).2; dsimp [a]; linarith)
    linarith [hrho_eq, hρ_lt_inv, hrho_le]
  exact le_antisymm (not_lt.mp hnot_gt) (not_lt.mp hnot_lt)

/-- Explicit formula for the $k = 2$ Yaglom ratio $r_{p, q}$ in terms of $\rho_Q(p, q)$:
for $0 < p, q < 1$, $\rho_Q(p, q) > (1 - p) q$ and
$$r_{p, q} = \frac{p}{\rho_Q(p, q) - (1 - p) q}.$$ -/
theorem yaglomBackRatio_two_eq (p q : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1) :
    (1 - (p : ℝ)) * (q : ℝ) < rhoQ (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) ∧
      yaglomBackRatio 2 p q =
        (p : ℝ) / (rhoQ (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) -
          (1 - (p : ℝ)) * (q : ℝ)) := by
  classical
  let s01 : NonzeroState 2 := ⟨![false, true], fun h ↦ by have := congrFun h 1; simp at this⟩
  let s10 : NonzeroState 2 := ⟨![true, false], fun h ↦ by have := congrFun h 0; simp at this⟩
  let s11 : NonzeroState 2 := ⟨![true, true], fun h ↦ by have := congrFun h 0; simp at this⟩
  have hlen : twoEdgeLengths 1 2 = ![1, 2] := rfl
  have hprob : twoEdgeProb p q = ![p, q] := rfl
  have hQ01_11 : transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) s01 s11 =
      (p : ℝ) := by
    rw [transMatrix_def, fullTransMatrix_def, surviveProb_def, hlen, hprob]
    simp [shiftBoolVec_def, s01, s11, Fin.prod_univ_two, _root_.funext_iff, Fin.forall_fin_two]
  have hQ10_11 : transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) s10 s11 = 0 := by
    rw [transMatrix_def, fullTransMatrix_def, shiftBoolVec_def]
    simp [s10, s11, _root_.funext_iff, Fin.forall_fin_two]
  have hQ11_11 : transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) s11 s11 =
      1 - (1 - (p : ℝ)) * (1 - (q : ℝ)) := by
    rw [transMatrix_def, fullTransMatrix_def, surviveProb_def, hlen, hprob]
    simp [shiftBoolVec_def, s11, Fin.prod_univ_two, _root_.funext_iff, Fin.forall_fin_two]
  obtain ⟨hpos, _, huQ⟩ := yaglomLimit_spec (by omega : 2 ≤ 2) hp0 hp1 hq0 hq1
  let u := yaglomLimit 2 p q
  let r := rhoQ (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2)
  have hs11_eq := congrFun huQ s11
  simp only [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] at hs11_eq
  let e : Fin 3 ≃ NonzeroState 2 :=
    { toFun := ![s01, s10, s11]
      invFun := fun x ↦ if x.1 0 then (if x.1 1 then 2 else 1) else 0
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by
        rcases x with ⟨v, hv⟩
        apply Subtype.ext
        by_cases hv0 : v 0 = true <;> by_cases hv1 : v 1 = true
        · ext idx; fin_cases idx <;> simp [s01, s10, s11, hv0, hv1]
        · ext idx; fin_cases idx <;> simp [s01, s10, s11, hv0, hv1]
        · ext idx; fin_cases idx <;> simp [s01, s10, s11, hv0, hv1]
        · exact absurd (_root_.funext fun i ↦ by fin_cases i <;> simp [hv0, hv1]) hv }
  have hsum3 : ∀ f : NonzeroState 2 → ℝ, ∑ x : NonzeroState 2, f x = f s01 + f s10 + f s11 := by
    intro f
    rw [← Fintype.sum_equiv e (fun i ↦ f (e i)) f (fun _ ↦ rfl), Fin.sum_univ_three]
    change f s01 + f s10 + f s11 = f s01 + f s10 + f s11
    ring
  rw [hsum3] at hs11_eq
  change u s01 * transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) s01 s11 +
      u s10 * transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) s10 s11 +
      u s11 * transMatrix (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) s11 s11 = r * u s11
    at hs11_eq
  rw [hQ01_11, hQ10_11, hQ11_11, mul_zero, add_zero] at hs11_eq
  have hcomb : (p : ℝ) * (u s01 + u s11) = (r - (1 - (p : ℝ)) * (q : ℝ)) * u s11 := by linarith
  have hus01_pos : 0 < u s01 := hpos s01
  have hus11_pos : 0 < u s11 := hpos s11
  have hden_pos : 0 < r - (1 - (p : ℝ)) * (q : ℝ) := by
    have hmul_pos : 0 < (r - (1 - (p : ℝ)) * (q : ℝ)) * u s11 := by
      rw [← hcomb]; exact mul_pos hp0 (add_pos hus01_pos hus11_pos)
    exact pos_of_mul_pos_left hmul_pos hus11_pos.le
  have hnum_set :
      (Finset.univ.filter fun x : NonzeroState 2 ↦
        x.1 ⟨0, by omega⟩ = true ∧ x.1 ⟨2 - 1, by omega⟩ = true) = {s11} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨hx0, hx1⟩; apply Subtype.ext; ext i; fin_cases i <;> [exact hx0; exact hx1]
    · rintro rfl; exact ⟨rfl, rfl⟩
  have hden_set :
      (Finset.univ.filter fun x : NonzeroState 2 ↦ x.1 ⟨2 - 1, by omega⟩ = true) =
        {s01, s11} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hx1
      by_cases hx0 : x.1 ⟨0, by omega⟩ = true
      · right; apply Subtype.ext; ext i; fin_cases i <;> [exact hx0; exact hx1]
      · left; apply Subtype.ext; ext i; fin_cases i
        · have hx0' : x.1 0 = false := by cases h : x.1 0 <;> simp_all
          simpa [s01] using hx0'
        · exact hx1
    · rintro (rfl | rfl) <;> rfl
  have hs01_ne_s11 : s01 ≠ s11 := fun h ↦ by
    have := congrArg (fun x : NonzeroState 2 ↦ x.1 0) h; simp [s01, s11] at this
  have hratio_eq : yaglomBackRatio 2 p q = u s11 / (u s01 + u s11) := by
    rw [yaglomBackRatio, dite_eq_left_of_eq_true (eq_true (by omega : 0 < 2))]
    change (∑ x ∈ Finset.univ.filter (fun x : NonzeroState 2 ↦
        x.1 ⟨0, by omega⟩ = true ∧ x.1 ⟨2 - 1, by omega⟩ = true), u x) /
      (∑ x ∈ Finset.univ.filter (fun x : NonzeroState 2 ↦ x.1 ⟨2 - 1, by omega⟩ = true), u x) = _
    rw [hnum_set, hden_set, Finset.sum_singleton, Finset.sum_pair hs01_ne_s11]
  refine ⟨by dsimp [r] at hden_pos; linarith, ?_⟩
  rw [hratio_eq]
  change u s11 / (u s01 + u s11) = (p : ℝ) / (r - (1 - (p : ℝ)) * (q : ℝ))
  rw [div_eq_div_iff (add_pos hus01_pos hus11_pos).ne' hden_pos.ne']
  linarith

/-- Explicit linear bound for the Yaglom ratio when $k = 2$:
for $d \ge 2$, $0 < p < \frac{1}{2d}$, and $\frac{1}{2 d^2} < q < \frac{2}{d^2}$,
$$r_{p, q} \le 8 d p.$$
Together with `tendsto_condBackReachProb`, this shows that the repaired `AssumptionConjecture`
holds unconditionally for $k = 2$. -/
theorem yaglomBackRatio_two_le (d : ℕ) (hd : 2 ≤ d) (p q : unitInterval)
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1 / (2 * (d : ℝ)))
    (hq0 : 1 / (2 * (d : ℝ) ^ 2) < (q : ℝ)) (hq1 : (q : ℝ) < 2 / (d : ℝ) ^ 2) :
    yaglomBackRatio 2 p q ≤ 8 * (d : ℝ) * (p : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_ge2 : (2 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hd
  have hd2_pos : (0 : ℝ) < (d : ℝ) ^ 2 := pow_pos hd_pos 2
  have hd2_ge4 : (4 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hp_lt1 : (p : ℝ) < 1 := by
    have : 1 / (2 * (d : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    linarith
  have hq_pos : 0 < (q : ℝ) := lt_trans (by positivity) hq0
  have hq_lt_half : (q : ℝ) < 1 / 2 := by
    have : 2 / (d : ℝ) ^ 2 ≤ 1 / 2 := by rw [div_le_div_iff₀ hd2_pos zero_lt_two]; linarith
    linarith
  have hq_lt1 : (q : ℝ) < 1 := by linarith
  obtain ⟨hden_pos', hy_eq⟩ := yaglomBackRatio_two_eq p q hp0 hp_lt1 hq_pos hq_lt1
  have hden_pos : 0 < rhoQ (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) -
      (1 - (p : ℝ)) * (q : ℝ) := sub_pos.mpr hden_pos'
  have h0_le : twoEdgeProb 0 q ≤ twoEdgeProb p q := fun j ↦ by
    fin_cases j
    · exact p.2.1
    · exact le_rfl
  have hrho_mono := rhoQ_mono (twoEdgeLengths 1 2) h0_le (by omega : 0 < 2)
  have hrho_zero :
      rhoQ (twoEdgeLengths 1 2) (twoEdgeProb 0 q) (km := 2) = Real.sqrt (q : ℝ) := by
    rw [rhoQ_twoEdge_p_zero d hd zero_lt_one (by omega : 1 < 2) q, Real.sqrt_eq_rpow]
    norm_num
  have hsqrt_le_rho : Real.sqrt (q : ℝ) ≤
      rhoQ (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) := hrho_zero ▸ hrho_mono
  have hsq : (Real.sqrt (q : ℝ)) ^ 2 = (q : ℝ) := Real.sq_sqrt hq_pos.le
  have hsqrt_nonneg : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  have hsqrt_gt : 1 / (2 * (d : ℝ)) < Real.sqrt (q : ℝ) := by
    by_contra hle
    push Not at hle
    have hsq_le := pow_le_pow_left₀ hsqrt_nonneg hle 2
    have hinv_eq : (1 / (2 * (d : ℝ))) ^ 2 = 1 / (4 * (d : ℝ) ^ 2) := by ring
    have hinv_lt : 1 / (4 * (d : ℝ) ^ 2) < 1 / (2 * (d : ℝ) ^ 2) :=
      div_lt_div_of_pos_left zero_lt_one (by positivity) (by linarith)
    linarith
  have hsqrt_lt : Real.sqrt (q : ℝ) < 3 / 4 := by
    by_contra hle
    push Not at hle
    have hsq_ge := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 4) hle 2
    linarith
  have hdiff_gt : 1 / (8 * (d : ℝ)) < Real.sqrt (q : ℝ) - (q : ℝ) := by
    have hfac : Real.sqrt (q : ℝ) - (q : ℝ) = Real.sqrt (q : ℝ) * (1 - Real.sqrt (q : ℝ)) := by
      linarith [hsq]
    have h1 : 1 / (8 * (d : ℝ)) = (1 / (2 * (d : ℝ))) * (1 / 4) := by ring
    have h2 : (1 / (2 * (d : ℝ))) * (1 / 4) < Real.sqrt (q : ℝ) * (1 - Real.sqrt (q : ℝ)) := by
      have ha : 0 < 1 / (2 * (d : ℝ)) := by positivity
      have hb : (0 : ℝ) < 1 / 4 := by norm_num
      nlinarith
    linarith
  have h1p_q_le : (1 - (p : ℝ)) * (q : ℝ) ≤ (q : ℝ) := by nlinarith [p.2.1, hq_pos]
  have hgap_gt : 1 / (8 * (d : ℝ)) <
      rhoQ (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) - (1 - (p : ℝ)) * (q : ℝ) := by
    linarith
  rw [hy_eq, div_le_iff₀ hden_pos]
  have h1 : (p : ℝ) = 8 * (d : ℝ) * (p : ℝ) * (1 / (8 * (d : ℝ))) := by field_simp [hd_pos.ne']
  have h2 : 8 * (d : ℝ) * (p : ℝ) * (1 / (8 * (d : ℝ))) ≤
      8 * (d : ℝ) * (p : ℝ) *
        (rhoQ (twoEdgeLengths 1 2) (twoEdgeProb p q) (km := 2) - (1 - (p : ℝ)) * (q : ℝ)) :=
    mul_le_mul_of_nonneg_left hgap_gt.le (by positivity)
  linarith

end SectionThreeEquation

end YaglomSection

end Papers.arxiv_2510_03922


