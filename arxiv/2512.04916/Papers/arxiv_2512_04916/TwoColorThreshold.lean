module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Lidón, Darío Martínez, Patrick
   Morris, Miquel Ortega, "Monochromatic products in random integer sets",
   arXiv:2512.04916 (v2), https://arxiv.org/abs/2512.04916v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04916.ForbiddenGroup1And2
public import Papers.arxiv_2512_04916.ForbiddenGroup3
public import Papers.arxiv_2512_04916.OneStatementTwoColors

/-!
# Two-Color Product-Schur Threshold Bounds

This module assembles the case analysis for Groups 1, 2, and 3 together with the greedy coloring
reductions and the two-color `(1)`-statement to prove the main two-color results of
*Monochromatic products in random integer sets* (`arXiv:2512.04916v2`), proved under standard Lean
axioms.

## Main declarations

- `proposition_noForbidden_tail`: Proposition `\label{lem:NoForbidden}` — for
  `p(n) ≤ n ^ (-1 / 9) * ω(n)⁻¹`, the random set `[n]_{p(n)} ∩ (n ^ (1 / 9), n]` asymptotically
  almost never contains a forbidden configuration.
- `proposition_noForbidden`: Proposition `\label{lem:NoForbidden_v1}` — for
  `p(n) ≤ n ^ (-1 / 9) * ω(n)⁻¹`, `[n]_{p(n)}` asymptotically almost never contains a forbidden
  configuration.
- `theorem_2_col_0_statement`: Theorem `\label{thm:2_col_0_statement}` — for
  `p(n) ≤ n ^ (-1 / 9) * ω(n)⁻¹`, `[n]_{p(n)}` is asymptotically almost never two-color
  product-Schur.
- `theorem_1_2_zero_of_rpow_sub`: fixed-`ε > 0` `(0)`-statement at exponent `-1 / 9 - ε`.
- `theorem_1_2`: Theorem `\label{thm: 2 col}` — combined two-color `(0)`- and `(1)`-statements
  showing that the product-Schur threshold for `[n]_p` lies between `n ^ (-1 / 9 - o(1))` and
  `n ^ (-1 / 11)`.

## Source correspondence

Formalizes Proposition `\label{lem:NoForbidden}` (`main.tex:438--442`, proof completed at
`main.tex:682--683`), Proposition `\label{lem:NoForbidden_v1}` (`main.tex:425--460`),
Theorem `\label{thm:2_col_0_statement}` (`main.tex:319--435`), and Theorem `\label{thm: 2 col}`
(`main.tex:249--259`, `main.tex:317--322`) from `main.tex`
(`arXiv:2512.04916v2`) under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_04916

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Finset Topology

/-! ### 1. Absence of forbidden configurations in the tail and in `[n]_p` -/

section NoForbidden

private lemma setBernoulli_real_eq_subsets_tail (n : ℕ) (p : unitInterval) (E : Set (Set ℕ)) :
    (setBer((Finset.Icc 1 n : Set ℕ), p)).real E =
      (setBer((Finset.Icc 1 n : Set ℕ), p)).real {S ∈ E | S ⊆ (Finset.Icc 1 n : Set ℕ)} := by
  simp only [measureReal_def, setBernoulli_apply_eq_apply_subsets _ p E]

private lemma tail_forbidden_subset_groups {n : ℕ} {S : Set ℕ}
    (hSn : S ⊆ (Finset.Icc 1 n : Set ℕ))
    (hforb : ∃ M : ForbiddenTuple,
      IsForbiddenConfig (S ∩ {k : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (k : ℝ)}) M) :
    S ∈
      {T : Set ℕ | ∃ M : ForbiddenTuple,
        isTailForbiddenGroup1 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ T} ∪
      ({T : Set ℕ | ∃ M : ForbiddenTuple,
        isTailForbiddenGroup2 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ T} ∪
      {T : Set ℕ | ∃ M : ForbiddenTuple,
        isTailForbiddenGroup3 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ T}) := by
  obtain ⟨M, hM⟩ := hforb
  obtain ⟨hTM, hMS⟩ := isTailForbiddenTuple_mono_sub hSn hM
  by_cases hab : M.a = M.b
  · exact Or.inl ⟨M, isTailForbiddenGroup1_iff.mpr ⟨hTM, hab⟩, hMS⟩
  · right
    by_cases hdef : M.d = M.e ∨ M.d = M.f ∨ M.e = M.f
    · exact Or.inr ⟨M, isTailForbiddenGroup3_iff.mpr ⟨hTM, hab, hdef⟩, hMS⟩
    · push Not at hdef
      exact Or.inl ⟨M, isTailForbiddenGroup2_iff.mpr ⟨hTM, hab, hdef.1, hdef.2.1, hdef.2.2⟩, hMS⟩

/-- If `(p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (ω(n))⁻¹` eventually, then for `S ∼ [n]_{p(n)}`,
the tail subset `S ∩ (n ^ (1 / 9), n]` asymptotically almost never contains a forbidden
configuration. -/
theorem proposition_noForbidden_tail {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple,
          IsForbiddenConfig (S ∩ {k : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (k : ℝ)}) M})
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple,
          isTailForbiddenGroup1 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} +
      ((setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple,
          isTailForbiddenGroup2 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} +
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple,
          isTailForbiddenGroup3 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S}))
      atTop (𝓝 0) := by
    simpa using (tendsto_zero_group1 hp).add ((tendsto_zero_group2 hp).add (tendsto_zero_group3 hp))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ ?_) hsum
  rw [setBernoulli_real_eq_subsets_tail n (p n)]
  calc
    (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ |
          (∃ M : ForbiddenTuple,
            IsForbiddenConfig (S ∩ {k : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (k : ℝ)}) M) ∧
          S ⊆ (Finset.Icc 1 n : Set ℕ)}
        ≤ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
            ({S : Set ℕ | ∃ M : ForbiddenTuple,
              isTailForbiddenGroup1 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} ∪
            ({S : Set ℕ | ∃ M : ForbiddenTuple,
              isTailForbiddenGroup2 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} ∪
            {S : Set ℕ | ∃ M : ForbiddenTuple,
              isTailForbiddenGroup3 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S})) :=
      measureReal_mono fun _ ⟨hforb, hSn⟩ ↦ tail_forbidden_subset_groups hSn hforb
    _ ≤ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
          {S : Set ℕ | ∃ M : ForbiddenTuple,
            isTailForbiddenGroup1 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} +
        (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
          ({S : Set ℕ | ∃ M : ForbiddenTuple,
            isTailForbiddenGroup2 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} ∪
          {S : Set ℕ | ∃ M : ForbiddenTuple,
            isTailForbiddenGroup3 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S}) :=
      measureReal_union_le _ _
    _ ≤ (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
          {S : Set ℕ | ∃ M : ForbiddenTuple,
            isTailForbiddenGroup1 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} +
        ((setBer((Finset.Icc 1 n : Set ℕ), p n)).real
          {S : Set ℕ | ∃ M : ForbiddenTuple,
            isTailForbiddenGroup2 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S} +
        (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
          {S : Set ℕ | ∃ M : ForbiddenTuple,
            isTailForbiddenGroup3 n M ∧ (M.nonOneFinset : Set ℕ) ⊆ S}) :=
      add_le_add le_rfl (measureReal_union_le _ _)

/-- If `(p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (ω(n))⁻¹` eventually, then `[n]_{p(n)}`
asymptotically almost never contains a forbidden configuration. -/
theorem proposition_noForbidden {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple, IsForbiddenConfig S M})
      atTop (𝓝 0) :=
  tendsto_zero_noForbidden_of_tail hp (proposition_noForbidden_tail hp)

end NoForbidden

/-! ### 2. Two-color `(0)`-statement and main threshold theorem -/

section MainTwoColorTheorem

/-- If `(p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (ω(n))⁻¹` eventually, then `[n]_{p(n)}` is
asymptotically almost never two-color product-Schur. -/
theorem theorem_2_col_0_statement {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ProductSchur S})
      atTop (𝓝 0) :=
  tendsto_zero_productSchur_of_noForbidden hp (proposition_noForbidden hp)

/-- Polynomial-slack specialization of the two-color `(0)`-statement: for `ε > 0`, if
`p(n) ≤ n ^ (-1 / 9 - ε)` eventually, then `[n]_{p(n)}` is asymptotically almost never two-color
product-Schur. -/
theorem theorem_1_2_zero_of_rpow_sub {ε : ℝ} (hε : 0 < ε) {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ) - ε)) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ProductSchur S})
      atTop (𝓝 0) := by
  refine theorem_2_col_0_statement ?_
  filter_upwards [hp, eventually_omegaBound_le_rpow hε, eventually_ge_atTop 1] with n hpn hω hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hω_pos : (0 : ℝ) < (omegaBound n : ℝ) := by exact_mod_cast omegaBound_pos hn1
  have hinv_le : ((n : ℝ) ^ ε)⁻¹ ≤ ((omegaBound n : ℝ))⁻¹ :=
    inv_anti₀ hω_pos hω
  calc
    (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ) - ε) := hpn
    _ = (n : ℝ) ^ (-(1 / 9 : ℝ)) * ((n : ℝ) ^ ε)⁻¹ := by
      rw [Real.rpow_sub hn_pos, div_eq_mul_inv]
    _ ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * ((omegaBound n : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg hn_pos.le _)

/-- Combined two-color threshold bounds: there exists an explicit non-negative `o(1)` function
`o : ℕ → ℝ` (namely `o(n) = log ω(n) / log n`) such that for every `p : ℕ → unitInterval`:
- if `p(n) ≤ n ^ (-1 / 9 - o(n))` eventually, then `[n]_{p(n)}` is asymptotically almost never
  two-color product-Schur;
- if `n ^ (-1 / 11) = o(p(n))`, then `[n]_{p(n)}` is asymptotically almost surely two-color
  product-Schur (and in fact non-degenerate product-Schur via `theorem_1_2_one_nondegen`). -/
theorem theorem_1_2 :
    ∃ o : ℕ → ℝ, (∀ n, 0 ≤ o n) ∧ Tendsto o atTop (𝓝 0) ∧
      ∀ p : ℕ → unitInterval,
        ((∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ) - o n)) →
          Tendsto (fun n : ℕ ↦
            (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ProductSchur S})
            atTop (𝓝 0)) ∧
        (((fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 11 : ℝ))) =o[atTop] fun n : ℕ ↦ (p n : ℝ)) →
          Tendsto (fun n : ℕ ↦
            (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ProductSchur S})
            atTop (𝓝 1)) := by
  obtain ⟨o, ho_nonneg, ho_tend, ho_eq⟩ := exists_o_omegaBound_inv
  refine ⟨o, ho_nonneg, ho_tend, fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ theorem_1_2_one p hp⟩⟩
  refine theorem_2_col_0_statement ?_
  filter_upwards [hp, ho_eq] with n hpn heq
  exact heq ▸ hpn

end MainTwoColorTheorem

end Papers.arxiv_2512_04916
