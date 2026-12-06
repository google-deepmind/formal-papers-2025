module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kamal Dingle, Boumediene Hamzi, Marcus
   Hutter, Houman Owhadi, "Retrodicting Chaotic Systems: An Algorithmic Information Theory
   Approach", arXiv:2507.04780v2, https://arxiv.org/abs/2507.04780. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Interval.LogisticErgodic
public import PaperLib.Dynamics.IntervalMap.BetaTransformation

/-!
# One-Dimensional Chaotic Interval Maps: Inverse Branches and $2^n$ Preimages

Formalization of the one-dimensional chaotic maps (logistic, tent, and Bernoulli doubling maps),
their explicit inverse-branch formulas, exact $2^n$ iterated preimage sets, and postcritical
boundary cardinality drops from Section III.A of Kamal Dingle, Boumediene Hamzi, Marcus Hutter,
and Houman Owhadi, *Retrodicting Chaotic Systems: An Algorithmic Information Theory Approach*,
`arXiv:2507.04780v2` (`main_PhysD_revision.tex`).

## Main declarations

* Logistic map inverse branches (`Dynamics.logisticMap`, `Dynamics.fullLogisticMap`):
  `Papers.arxiv_2507_04780.logisticInvMinus`,
  `Papers.arxiv_2507_04780.logisticInvPlus`,
  `Papers.arxiv_2507_04780.logisticMap_eq_iff`,
  `Papers.arxiv_2507_04780.preimage_logisticMap_inter_Icc`,
  `Papers.arxiv_2507_04780.ncard_preimage_fullLogisticMap_eq_two`,
  `Papers.arxiv_2507_04780.ncard_preimage_fullLogisticMap_one`.
* Tent map inverse branches, $2^n$ preimages, and Ulam--von Neumann logistic transfer
  (`Dynamics.tentMap`, `Dynamics.ulamVonNeumannMap`):
  `Papers.arxiv_2507_04780.tentInvLeft`,
  `Papers.arxiv_2507_04780.tentInvRight`,
  `Papers.arxiv_2507_04780.ncard_preimage_tentMap_one`,
  `Papers.arxiv_2507_04780.tentPreimage`,
  `Papers.arxiv_2507_04780.range_tentPreimage_eq`,
  `Papers.arxiv_2507_04780.injective_tentPreimage`,
  `Papers.arxiv_2507_04780.ncard_preimage_iterate_tentMap`,
  `Papers.arxiv_2507_04780.ncard_preimage_iterate_tentMap_one`,
  `Papers.arxiv_2507_04780.ncard_preimage_iterate_tentMap_zero`,
  `Papers.arxiv_2507_04780.logisticFourPreimage`,
  `Papers.arxiv_2507_04780.range_logisticFourPreimage_eq`,
  `Papers.arxiv_2507_04780.ncard_preimage_iterate_fullLogisticMap`,
  `Papers.arxiv_2507_04780.ncard_preimage_iterate_fullLogisticMap_one`,
  `Papers.arxiv_2507_04780.ncard_preimage_iterate_fullLogisticMap_zero`.
* Bernoulli doubling map (`Dynamics.betaMap 2`):
  `Papers.arxiv_2507_04780.bernoulliInvLeft`,
  `Papers.arxiv_2507_04780.bernoulliInvRight`,
  `Papers.arxiv_2507_04780.bernoulliPreimage`,
  `Papers.arxiv_2507_04780.iterate_betaMap_two_eq_fract`,
  `Papers.arxiv_2507_04780.range_bernoulliPreimage_eq`,
  `Papers.arxiv_2507_04780.ncard_preimage_iterate_betaMap_two`,
  `Papers.arxiv_2507_04780.ncard_preimage_betaMap_two_Icc_zero`,
  `Papers.arxiv_2507_04780.ncard_preimage_iterate_betaMap_two_Icc_of_mem_Ioo`,
  `Papers.arxiv_2507_04780.ncard_preimage_iterate_betaMap_two_Icc_zero`,
  `Papers.arxiv_2507_04780.ncard_preimage_iterate_betaMap_two_Icc_one`.

## Source correspondence

Corresponds to `main_PhysD_revision.tex` (`arXiv:2507.04780v2`):
* Section III.A (lines 265–285, 293), Eqs. (5)–(7): logistic map $f(x) = \mu x(1 - x)$ and
  branches $0.5 \pm \sqrt{0.25 - y/\mu}$, tent map and branches $y/2, 1 - y/2$, Bernoulli map
  $(2x \bmod 1)$ and branches $y/2, 0.5 + y/2$, $2^n$ preimages for interior targets, and
  boundary preimage counts at $y \in \{0, 1\}$.

## Formalization Notes

* In `main_PhysD_revision.tex` (`arXiv:2507.04780v2`), Section III.A (lines 281–285), the
  Bernoulli doubling map $f(x) = (2x \bmod 1)$ is written with $x \in [0, 1]$. Under the
  canonical definition `Dynamics.betaMap 2 x = Int.fract (2 * x)`, `betaMap 2 1 = 0`, so on the
  closed interval $[0, 1]$ (`Set.Icc 0 1`) the target $y = 0$ has $3$ one-step preimages
  $\{0, 1/2, 1\}$ (`ncard_preimage_betaMap_two_Icc_zero`) and $2^n + 1$ $n$-step preimages for
  $n \ge 1$ (`ncard_preimage_iterate_betaMap_two_Icc_zero`), while $y = 1$ has $0$ preimages
  (`ncard_preimage_iterate_betaMap_two_Icc_one`). On $[0, 1)$ (`Set.Ico 0 1`), `betaMap 2` is
  uniformly $2^n$-to-$1$ for every $y \in [0, 1)$ (`ncard_preimage_iterate_betaMap_two`), and on
  the open interior $(0, 1)$ both $[0, 1)$ and $[0, 1]$ have identical $2^n$-element preimage
  sets (`ncard_preimage_iterate_betaMap_two_Icc_of_mem_Ioo`).
-/

public section

namespace Papers.arxiv_2507_04780

open Filter Function Set
open Dynamics

/-! ### Section 1: Logistic Map Inverse Branches and Preimage Cardinalities -/

section LogisticPreimages

/-- Lower inverse branch $0.5 - \sqrt{0.25 - y / \mu}$ of the logistic map $L_\mu$. -/
@[nolint defsWithUnderscore] noncomputable def logisticInvMinus (μ y : ℝ) : ℝ :=
  1 / 2 - Real.sqrt (1 / 4 - y / μ)

/-- Definitional unfolding of `logisticInvMinus`. -/
theorem logisticInvMinus_def (μ : ℝ) :
    logisticInvMinus μ = fun y ↦ 1 / 2 - Real.sqrt (1 / 4 - y / μ) := by rfl

@[simp, grind =]
theorem logisticInvMinus_apply (μ y : ℝ) :
    logisticInvMinus μ y = 1 / 2 - Real.sqrt (1 / 4 - y / μ) := by rfl

/-- Upper inverse branch $0.5 + \sqrt{0.25 - y / \mu}$ of the logistic map $L_\mu$. -/
@[nolint defsWithUnderscore] noncomputable def logisticInvPlus (μ y : ℝ) : ℝ :=
  1 / 2 + Real.sqrt (1 / 4 - y / μ)

/-- Definitional unfolding of `logisticInvPlus`. -/
theorem logisticInvPlus_def (μ : ℝ) :
    logisticInvPlus μ = fun y ↦ 1 / 2 + Real.sqrt (1 / 4 - y / μ) := by rfl

@[simp, grind =]
theorem logisticInvPlus_apply (μ y : ℝ) :
    logisticInvPlus μ y = 1 / 2 + Real.sqrt (1 / 4 - y / μ) := by rfl

private lemma sqrt_quarter_sub_div_le_half {μ y : ℝ} (hμ : 0 < μ) (hy₀ : 0 ≤ y) :
    Real.sqrt (1 / 4 - y / μ) ≤ 1 / 2 := by
  have hdiv : 0 ≤ y / μ := div_nonneg hy₀ hμ.le
  calc
    Real.sqrt (1 / 4 - y / μ) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt (by linarith)
    _ = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- For $\mu > 0$ and $y \in [0, \mu / 4]$, the lower inverse branch lies in $[0, 1]$. -/
theorem logisticInvMinus_mem_Icc {μ y : ℝ} (hμ : 0 < μ) (hy : y ∈ Icc (0 : ℝ) (μ / 4)) :
    logisticInvMinus μ y ∈ Icc (0 : ℝ) 1 := by
  rw [logisticInvMinus_apply]
  have hs0 : 0 ≤ Real.sqrt (1 / 4 - y / μ) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 / 4 - y / μ) ≤ 1 / 2 := sqrt_quarter_sub_div_le_half hμ hy.1
  exact ⟨by linarith, by linarith⟩

/-- For $\mu > 0$ and $y \in [0, \mu / 4]$, the upper inverse branch lies in $[0, 1]$. -/
theorem logisticInvPlus_mem_Icc {μ y : ℝ} (hμ : 0 < μ) (hy : y ∈ Icc (0 : ℝ) (μ / 4)) :
    logisticInvPlus μ y ∈ Icc (0 : ℝ) 1 := by
  rw [logisticInvPlus_apply]
  have hs0 : 0 ≤ Real.sqrt (1 / 4 - y / μ) := Real.sqrt_nonneg _
  have hs1 : Real.sqrt (1 / 4 - y / μ) ≤ 1 / 2 := sqrt_quarter_sub_div_le_half hμ hy.1
  exact ⟨by linarith, by linarith⟩

/-- Exact inverse-branch equivalence for `Dynamics.logisticMap` when $\mu > 0$ and
$y \le \mu / 4$: $L_\mu(x) = y$ if and only if $x$ equals one of the two branches
`logisticInvMinus μ y` or `logisticInvPlus μ y`. -/
theorem logisticMap_eq_iff {μ x y : ℝ} (hμ : 0 < μ) (hy : y ≤ μ / 4) :
    logisticMap μ x = y ↔ x = logisticInvMinus μ y ∨ x = logisticInvPlus μ y := by
  rw [logisticMap_eq_vertex_form, logisticInvMinus_apply, logisticInvPlus_apply]
  have hnonneg : 0 ≤ 1 / 4 - y / μ := by
    have hdiv : y / μ ≤ 1 / 4 := (div_le_iff₀ hμ).mpr (by linarith)
    linarith
  have hsq : Real.sqrt (1 / 4 - y / μ) ^ 2 = 1 / 4 - y / μ := Real.sq_sqrt hnonneg
  have hμ_ne : μ ≠ 0 := hμ.ne'
  constructor
  · intro h
    have hpow : (x - 1 / 2) ^ 2 = Real.sqrt (1 / 4 - y / μ) ^ 2 := by
      rw [hsq]
      apply mul_left_cancel₀ hμ_ne
      field_simp [hμ_ne]
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hpow with hpos | hneg
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · rintro (rfl | rfl)
    · rw [show (1 / 2 - Real.sqrt (1 / 4 - y / μ) - 1 / 2) ^ 2 = Real.sqrt (1 / 4 - y / μ) ^ 2
        by ring, hsq]
      field_simp [hμ_ne]; ring
    · rw [show (1 / 2 + Real.sqrt (1 / 4 - y / μ) - 1 / 2) ^ 2 = Real.sqrt (1 / 4 - y / μ) ^ 2
        by ring, hsq]
      field_simp [hμ_ne]; ring

/-- Exact preimage set in $[0, 1]$ of $y \in [0, \mu / 4]$ under $L_\mu$ for $\mu > 0$. -/
theorem preimage_logisticMap_inter_Icc {μ y : ℝ} (hμ : 0 < μ) (hy : y ∈ Icc (0 : ℝ) (μ / 4)) :
    {x ∈ Icc (0 : ℝ) 1 | logisticMap μ x = y} = {logisticInvMinus μ y, logisticInvPlus μ y} := by
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨_, hx⟩ ↦ (logisticMap_eq_iff hμ hy.2).mp hx, fun hx ↦ ?_⟩
  refine ⟨?_, (logisticMap_eq_iff hμ hy.2).mpr hx⟩
  rcases hx with rfl | rfl
  · exact logisticInvMinus_mem_Icc hμ hy
  · exact logisticInvPlus_mem_Icc hμ hy

/-- Membership equivalence in $[0, 1]$ for `Dynamics.logisticMap` inverse branches. -/
theorem mem_preimage_logisticMap_inter_Icc_iff {μ x y : ℝ} (hμ : 0 < μ)
    (hy : y ∈ Icc (0 : ℝ) (μ / 4)) :
    (x ∈ Icc (0 : ℝ) 1 ∧ logisticMap μ x = y) ↔
      x = logisticInvMinus μ y ∨ x = logisticInvPlus μ y := by
  simpa only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff] using
    Set.ext_iff.mp (preimage_logisticMap_inter_Icc hμ hy) x

/-- Distinctness of the two logistic inverse branches whenever $y < \mu / 4$ and $\mu > 0$. -/
theorem logisticInvMinus_ne_logisticInvPlus {μ y : ℝ} (hμ : 0 < μ) (hy : y < μ / 4) :
    logisticInvMinus μ y ≠ logisticInvPlus μ y := by
  rw [logisticInvMinus_apply, logisticInvPlus_apply]
  have hpos : 0 < 1 / 4 - y / μ := by
    have hdiv : y / μ < 1 / 4 := (div_lt_iff₀ hμ).mpr (by linarith)
    linarith
  have hsqrt : 0 < Real.sqrt (1 / 4 - y / μ) := Real.sqrt_pos.mpr hpos
  linarith

/-- Exact preimage set in $[0, 1]$ under `Dynamics.fullLogisticMap` for $y \in [0, 1]$. -/
theorem preimage_fullLogisticMap_inter_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    {x ∈ Icc (0 : ℝ) 1 | fullLogisticMap x = y} =
      {logisticInvMinus 4 y, logisticInvPlus 4 y} := by
  simpa only [fullLogisticMap_def] using
    preimage_logisticMap_inter_Icc (by norm_num)
      (show y ∈ Icc (0 : ℝ) (4 / 4) by norm_num; exact hy)

/-- For every $y \in [0, 1)$, `Dynamics.fullLogisticMap` has exactly $2$ preimages in $[0, 1]$. -/
theorem ncard_preimage_fullLogisticMap_eq_two {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | fullLogisticMap x = y} = 2 := by
  rw [preimage_fullLogisticMap_inter_Icc ⟨hy.1, hy.2.le⟩]
  exact Set.ncard_pair (logisticInvMinus_ne_logisticInvPlus (by norm_num) (by linarith [hy.2]))

/-- At the critical value $y = 1$, `Dynamics.fullLogisticMap` has the unique preimage $1 / 2$ in
$[0, 1]$. -/
theorem preimage_fullLogisticMap_one :
    {x ∈ Icc (0 : ℝ) 1 | fullLogisticMap x = 1} = {1 / 2} := by
  rw [preimage_fullLogisticMap_inter_Icc ⟨zero_le_one, le_rfl⟩,
    logisticInvMinus_apply, logisticInvPlus_apply]
  norm_num

/-- At $y = 1$, the preimage of `Dynamics.fullLogisticMap` in $[0, 1]$ has cardinality $1$. -/
theorem ncard_preimage_fullLogisticMap_one :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | fullLogisticMap x = 1} = 1 := by
  rw [preimage_fullLogisticMap_one, Set.ncard_singleton]

end LogisticPreimages

/-! ### Section 2: Tent Map Inverse Branches, $2^n$ Preimages, and Logistic Transfer -/

section TentAndConjugatePreimages

/-- Left inverse branch $y / 2$ of the tent map `Dynamics.tentMap`. -/
@[nolint defsWithUnderscore] noncomputable def tentInvLeft (y : ℝ) : ℝ := y / 2

/-- Definitional unfolding of `tentInvLeft`. -/
theorem tentInvLeft_def : tentInvLeft = fun y ↦ y / 2 := by rfl

@[simp, grind =]
theorem tentInvLeft_apply (y : ℝ) : tentInvLeft y = y / 2 := by rfl

/-- Right inverse branch $1 - y / 2$ of the tent map `Dynamics.tentMap`. -/
@[nolint defsWithUnderscore] noncomputable def tentInvRight (y : ℝ) : ℝ := 1 - y / 2

/-- Definitional unfolding of `tentInvRight`. -/
theorem tentInvRight_def : tentInvRight = fun y ↦ 1 - y / 2 := by rfl

@[simp, grind =]
theorem tentInvRight_apply (y : ℝ) : tentInvRight y = 1 - y / 2 := by rfl

/-- Exact preimage characterization in $[0, 1]$ for `Dynamics.tentMap` when $y \in [0, 1]$. -/
theorem preimage_tentMap_inter_Icc {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    {x ∈ Icc (0 : ℝ) 1 | tentMap x = y} = {tentInvLeft y, tentInvRight y} := by
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, tentInvLeft_apply,
    tentInvRight_apply]
  constructor
  · rintro ⟨_, htx⟩
    rcases le_total x (1 / 2) with hx_le | hx_ge
    · rw [tentMap_of_le_half hx_le] at htx
      exact Or.inl (by linarith)
    · rw [tentMap_of_half_le hx_ge] at htx
      exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · refine ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
      rw [tentMap_of_le_half (by linarith [hy.2])]
      ring
    · refine ⟨⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
      rw [tentMap_of_half_le (by linarith [hy.2])]
      ring

/-- Distinctness of `tentInvLeft y` and `tentInvRight y` for $y < 1$. -/
theorem tentInvLeft_ne_tentInvRight {y : ℝ} (hy : y < 1) :
    tentInvLeft y ≠ tentInvRight y := by
  rw [tentInvLeft_apply, tentInvRight_apply]
  linarith

/-- For every $y \in [0, 1)$, `Dynamics.tentMap` has exactly $2$ preimages in $[0, 1]$. -/
theorem ncard_preimage_tentMap_eq_two {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | tentMap x = y} = 2 := by
  rw [preimage_tentMap_inter_Icc ⟨hy.1, hy.2.le⟩]
  exact Set.ncard_pair (tentInvLeft_ne_tentInvRight hy.2)

/-- At $y = 1$, `Dynamics.tentMap` has the unique preimage $1 / 2$ in $[0, 1]$. -/
theorem preimage_tentMap_one : {x ∈ Icc (0 : ℝ) 1 | tentMap x = 1} = {1 / 2} := by
  rw [preimage_tentMap_inter_Icc ⟨zero_le_one, le_rfl⟩, tentInvLeft_apply, tentInvRight_apply]
  norm_num

/-- At $y = 1$, `Dynamics.tentMap` has preimage cardinality $1$ in $[0, 1]$. -/
theorem ncard_preimage_tentMap_one :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | tentMap x = 1} = 1 := by
  rw [preimage_tentMap_one, Set.ncard_singleton]

/-- Indexed $k$-th preimage of $y$ under the $n$-th iterate $T^{[n]}$ of `Dynamics.tentMap`,
lying in the dyadic cell $[k / 2^n, (k + 1) / 2^n]$. -/
@[nolint defsWithUnderscore] noncomputable def tentPreimage (n : ℕ) (y : ℝ) (k : Fin (2 ^ n)) : ℝ :=
  if Even k.val then ((k.val : ℝ) + y) / (2 : ℝ) ^ n else ((k.val : ℝ) + 1 - y) / (2 : ℝ) ^ n

/-- Definitional unfolding of `tentPreimage`. -/
theorem tentPreimage_def (n : ℕ) (y : ℝ) :
    tentPreimage n y = fun k : Fin (2 ^ n) ↦
      if Even k.val then ((k.val : ℝ) + y) / (2 : ℝ) ^ n
      else ((k.val : ℝ) + 1 - y) / (2 : ℝ) ^ n := by rfl

@[simp, grind =]
theorem tentPreimage_apply (n : ℕ) (y : ℝ) (k : Fin (2 ^ n)) :
    tentPreimage n y k =
      if Even k.val then ((k.val : ℝ) + y) / (2 : ℝ) ^ n
      else ((k.val : ℝ) + 1 - y) / (2 : ℝ) ^ n := by rfl

private lemma dyadic_Icc_subset_unitInterval (n : ℕ) (k : Fin (2 ^ n)) :
    Icc ((k.val : ℝ) / (2 : ℝ) ^ n) (((k.val : ℝ) + 1) / (2 : ℝ) ^ n) ⊆ Icc (0 : ℝ) 1 := by
  intro x hx
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hk_le : (k.val : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast k.isLt
  exact ⟨(div_nonneg (Nat.cast_nonneg _) hpow_pos.le).trans hx.1,
    hx.2.trans ((div_le_one hpow_pos).mpr hk_le)⟩

/-- For $y \in [0, 1]$, `tentPreimage n y k` lies in the $k$-th dyadic closed subinterval
$[k / 2^n, (k + 1) / 2^n]$. -/
theorem tentPreimage_mem_dyadic_Icc (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (k : Fin (2 ^ n)) :
    tentPreimage n y k ∈ Icc ((k.val : ℝ) / (2 : ℝ) ^ n) (((k.val : ℝ) + 1) / (2 : ℝ) ^ n) := by
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
  rw [tentPreimage_apply]
  split_ifs
  · exact ⟨div_le_div_of_nonneg_right (by linarith [hy.1]) hpow_nn,
      div_le_div_of_nonneg_right (by linarith [hy.2]) hpow_nn⟩
  · exact ⟨div_le_div_of_nonneg_right (by linarith [hy.2]) hpow_nn,
      div_le_div_of_nonneg_right (by linarith [hy.1]) hpow_nn⟩

/-- For $y \in [0, 1]$, every `tentPreimage n y k` belongs to $[0, 1]$. -/
theorem tentPreimage_mem_Icc (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (k : Fin (2 ^ n)) :
    tentPreimage n y k ∈ Icc (0 : ℝ) 1 :=
  dyadic_Icc_subset_unitInterval n k (tentPreimage_mem_dyadic_Icc n hy k)

/-- For $y \in [0, 1]$, `(tentMap^[n]) (tentPreimage n y k) = y` for every $k < 2^n$. -/
theorem iterate_tentMap_tentPreimage (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) (k : Fin (2 ^ n)) :
    (tentMap^[n]) (tentPreimage n y k) = y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k.val = 0 := Nat.lt_one_iff.mp k.isLt
    rw [tentPreimage_apply, hk0]
    simp
  · rw [tentPreimage_apply]
    split_ifs with hk
    · have hdy := tentMap_iterate_dyadic hn k.isLt hy
      simpa [hk] using hdy
    · have h1y : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have hdy := tentMap_iterate_dyadic hn k.isLt h1y
      have harg :
          ((k.val : ℝ) + (1 - y)) / (2 : ℝ) ^ n = ((k.val : ℝ) + 1 - y) / (2 : ℝ) ^ n := by
        ring
      rw [harg, ite_eq_right_iff.mpr fun h ↦ (hk h).elim] at hdy
      linarith

private lemma tentMap_iterate_one_eq_zero {n : ℕ} (hn : 1 ≤ n) : (tentMap^[n]) 1 = 0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact tentMap_one
    · rw [Function.iterate_succ_apply', ih hm, tentMap_zero]

/-- For every $n \in \mathbb{N}$ and $y \in [0, 1]$, the range of `tentPreimage n y` is the entire
preimage set of $y$ under $T^{[n]}$ in $[0, 1]$. -/
theorem range_tentPreimage_eq (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Set.range (tentPreimage n y) = {x ∈ Icc (0 : ℝ) 1 | (tentMap^[n]) x = y} := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    exact ⟨tentPreimage_mem_Icc n hy k, iterate_tentMap_tentPreimage n hy k⟩
  · rintro ⟨hxI, hfx⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨⟨0, by simp⟩, ?_⟩
      simp only [Function.iterate_zero, id_eq] at hfx
      simp [tentPreimage_apply, hfx]
    · rcases eq_or_lt_of_le hxI.2 with rfl | hx_lt1
      · have hy0 : y = 0 := by
          rw [tentMap_iterate_one_eq_zero hn] at hfx
          exact hfx.symm
        have h2pow_pos : 0 < 2 ^ n := by positivity
        let k : Fin (2 ^ n) := ⟨2 ^ n - 1, Nat.sub_lt h2pow_pos one_pos⟩
        have hk_odd : ¬ Even k.val := by
          obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
          rw [Nat.not_even_iff_odd]
          refine ⟨2 ^ d - 1, ?_⟩
          have hd_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
          dsimp [k]
          rw [pow_succ']
          omega
        refine ⟨k, ?_⟩
        rw [tentPreimage_apply, ite_eq_right_iff.mpr fun h ↦ (hk_odd h).elim, hy0]
        have hcast : ((k.val : ℝ) + 1 - 0) = (2 : ℝ) ^ n := by
          dsimp [k]
          rw [Nat.cast_sub (Nat.one_le_pow n 2 (by norm_num)), Nat.cast_one, Nat.cast_pow,
            Nat.cast_ofNat]
          ring
        rw [hcast, div_self (by positivity)]
      · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
        let k : ℕ := ⌊x * (2 : ℝ) ^ n⌋₊
        have hk_lt : k < 2 ^ n :=
          (Nat.floor_lt (mul_nonneg hxI.1 hpow_pos.le)).mpr (by push_cast; nlinarith)
        let t : ℝ := x * (2 : ℝ) ^ n - (k : ℝ)
        have ht_mem : t ∈ Icc (0 : ℝ) 1 :=
          ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg hxI.1 hpow_pos.le)),
            by linarith [Nat.lt_floor_add_one (x * (2 : ℝ) ^ n)]⟩
        have hiter := tentMap_iterate_dyadic hn hk_lt ht_mem
        have harg : ((k : ℝ) + t) / (2 : ℝ) ^ n = x := by
          dsimp [t]
          field_simp [hpow_pos.ne']
          ring
        rw [harg, hfx] at hiter
        refine ⟨⟨k, hk_lt⟩, ?_⟩
        rw [tentPreimage_apply]
        by_cases hke : Even k
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hke).elim]
          rw [ite_eq_left_iff.mpr fun h ↦ (h hke).elim] at hiter
          rw [← hiter] at harg
          exact harg
        · rw [ite_eq_right_iff.mpr fun h ↦ (hke h).elim]
          rw [ite_eq_right_iff.mpr fun h ↦ (hke h).elim] at hiter
          have ht_eq : t = 1 - y := by linarith
          dsimp [t] at ht_eq
          field_simp [hpow_pos.ne']
          linarith

/-- Finiteness of the $n$-step preimage of any $y \in [0, 1]$ under `Dynamics.tentMap`. -/
theorem finite_preimage_iterate_tentMap (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ({x ∈ Icc (0 : ℝ) 1 | (tentMap^[n]) x = y}).Finite :=
  (range_tentPreimage_eq n hy) ▸ Set.finite_range _

/-- For every interior point $y \in (0, 1)$, the indexing `tentPreimage n y` is injective on
`Fin (2 ^ n)`. -/
theorem injective_tentPreimage (n : ℕ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Function.Injective (tentPreimage n y) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hcell : ∀ i : Fin (2 ^ n),
      tentPreimage n y i ∈
        Ioo ((i.val : ℝ) / (2 : ℝ) ^ n) (((i.val : ℝ) + 1) / (2 : ℝ) ^ n) :=
    fun i ↦ by
      rw [tentPreimage_apply]
      split_ifs
      · exact ⟨div_lt_div_of_pos_right (by linarith [hy.1]) hpow_pos,
          div_lt_div_of_pos_right (by linarith [hy.2]) hpow_pos⟩
      · exact ⟨div_lt_div_of_pos_right (by linarith [hy.2]) hpow_pos,
          div_lt_div_of_pos_right (by linarith [hy.1]) hpow_pos⟩
  intro i j hij
  rcases lt_trichotomy i.val j.val with hlt | heq | hgt
  · have hij_le : ((i.val : ℝ) + 1) / (2 : ℝ) ^ n ≤ (j.val : ℝ) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hlt) hpow_pos.le
    linarith [(hcell i).2, (hcell j).1, hij]
  · exact Fin.ext heq
  · have hji_le : ((j.val : ℝ) + 1) / (2 : ℝ) ^ n ≤ (i.val : ℝ) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hgt) hpow_pos.le
    linarith [(hcell j).2, (hcell i).1, hij]

/-- Exact $2^n$ preimage count for `Dynamics.tentMap^[n]` at every interior value $y \in (0, 1)$. -/
theorem ncard_preimage_iterate_tentMap (n : ℕ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | (tentMap^[n]) x = y} = 2 ^ n := by
  rw [← range_tentPreimage_eq n ⟨hy.1.le, hy.2.le⟩,
    Set.ncard_range_of_injective (injective_tentPreimage n hy),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Boundary postcritical drop at $y = 1$: for $n \ge 1$, the $n$-step preimage of $1$ under
`Dynamics.tentMap` in $[0, 1]$ has cardinality $2^{n - 1}$. -/
theorem ncard_preimage_iterate_tentMap_one {n : ℕ} (hn : 1 ≤ n) :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | (tentMap^[n]) x = 1} = 2 ^ (n - 1) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow_eq : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  let f : Fin (2 ^ (n - 1)) → ℝ := fun j ↦ (2 * (j.val : ℝ) + 1) / (2 : ℝ) ^ n
  have hfinj : Function.Injective f := fun i j hij ↦ Fin.ext <| by
    dsimp [f] at hij
    have heq := (div_left_inj₀ hpow_pos.ne').mp hij
    have hval : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact_mod_cast hval
  have hrange : {x ∈ Icc (0 : ℝ) 1 | (tentMap^[n]) x = 1} = Set.range f := by
    rw [← range_tentPreimage_eq n ⟨zero_le_one, le_rfl⟩]
    ext x
    simp only [Set.mem_range, tentPreimage_apply]
    constructor
    · rintro ⟨k, rfl⟩
      have hk_lt : k.val < 2 * 2 ^ (n - 1) := hpow_eq ▸ k.isLt
      by_cases hke : Even k.val
      · obtain ⟨j, hj⟩ := even_iff_two_dvd.mp hke
        refine ⟨⟨j, by omega⟩, ?_⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hke).elim]
        have hkj : (k.val : ℝ) = 2 * (j : ℝ) := by exact_mod_cast hj
        simp [f, hkj]
      · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hke
        refine ⟨⟨j, by omega⟩, ?_⟩
        rw [ite_eq_right_iff.mpr fun h ↦ (hke h).elim]
        have hkj : (k.val : ℝ) = 2 * (j : ℝ) + 1 := by exact_mod_cast hj
        simp only [f, hkj]
        ring
    · rintro ⟨j, rfl⟩
      refine ⟨⟨2 * j.val, by have := j.isLt; omega⟩, ?_⟩
      rw [ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul j.val)).elim]
      simp [f]
  rw [hrange, Set.ncard_range_of_injective hfinj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Boundary postcritical drop at $y = 0$: for $n \ge 1$, the $n$-step preimage of $0$ under
`Dynamics.tentMap` in $[0, 1]$ has cardinality $2^{n - 1} + 1$. -/
theorem ncard_preimage_iterate_tentMap_zero {n : ℕ} (hn : 1 ≤ n) :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | (tentMap^[n]) x = 0} = 2 ^ (n - 1) + 1 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpow_eq : 2 ^ n = 2 * 2 ^ (n - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  let g : Fin (2 ^ (n - 1) + 1) → ℝ := fun j ↦ (2 * (j.val : ℝ)) / (2 : ℝ) ^ n
  have hginj : Function.Injective g := fun i j hij ↦ Fin.ext <| by
    dsimp [g] at hij
    have heq := (div_left_inj₀ hpow_pos.ne').mp hij
    have hval : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact_mod_cast hval
  have hrange : {x ∈ Icc (0 : ℝ) 1 | (tentMap^[n]) x = 0} = Set.range g := by
    rw [← range_tentPreimage_eq n ⟨le_rfl, zero_le_one⟩]
    ext x
    simp only [Set.mem_range, tentPreimage_apply]
    constructor
    · rintro ⟨k, rfl⟩
      have hk_lt : k.val < 2 * 2 ^ (n - 1) := hpow_eq ▸ k.isLt
      by_cases hke : Even k.val
      · obtain ⟨j, hj⟩ := even_iff_two_dvd.mp hke
        refine ⟨⟨j, by omega⟩, ?_⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h hke).elim]
        have hkj : (k.val : ℝ) = 2 * (j : ℝ) := by exact_mod_cast hj
        simp [g, hkj]
      · obtain ⟨j, hj⟩ := Nat.not_even_iff_odd.mp hke
        refine ⟨⟨j + 1, by omega⟩, ?_⟩
        rw [ite_eq_right_iff.mpr fun h ↦ (hke h).elim]
        have hkj : (k.val : ℝ) = 2 * (j : ℝ) + 1 := by exact_mod_cast hj
        simp only [g, hkj, Nat.cast_add, Nat.cast_one]
        ring
    · rintro ⟨j, rfl⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ j.isLt) with hj_lt | hj_eq
      · refine ⟨⟨2 * j.val, by omega⟩, ?_⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h (even_two_mul j.val)).elim]
        simp [g]
      · have h2pow_pos : 0 < 2 ^ n := by positivity
        refine ⟨⟨2 ^ n - 1, Nat.sub_lt h2pow_pos one_pos⟩, ?_⟩
        have hk_odd : ¬ Even (2 ^ n - 1) := by
          obtain ⟨d, rfl⟩ : ∃ d, n = d + 1 := ⟨n - 1, by omega⟩
          rw [Nat.not_even_iff_odd]
          refine ⟨2 ^ d - 1, ?_⟩
          have hd_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by norm_num)
          rw [pow_succ']
          omega
        rw [ite_eq_right_iff.mpr fun h ↦ (hk_odd h).elim]
        have htop : ((2 ^ n - 1 : ℕ) : ℝ) + 1 - 0 = 2 * (j.val : ℝ) := by
          rw [Nat.cast_sub (Nat.one_le_pow n 2 (by norm_num)), Nat.cast_one, hj_eq, hpow_eq]
          push_cast
          ring
        dsimp [g]
        rw [htop]
  rw [hrange, Set.ncard_range_of_injective hginj, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Indexed $k$-th preimage of $y$ under the $n$-th iterate $L_4^{[n]}$ of
`Dynamics.fullLogisticMap`, transported from `tentPreimage` via `ulamVonNeumannMap`. -/
@[nolint defsWithUnderscore]
noncomputable def logisticFourPreimage (n : ℕ) (y : ℝ) (k : Fin (2 ^ n)) : ℝ :=
  ulamVonNeumannMap (tentPreimage n (ulamInvMap y) k)

/-- Definitional unfolding of `logisticFourPreimage`. -/
theorem logisticFourPreimage_def (n : ℕ) (y : ℝ) :
    logisticFourPreimage n y = fun k : Fin (2 ^ n) ↦
      ulamVonNeumannMap (tentPreimage n (ulamInvMap y) k) := by rfl

@[simp, grind =]
theorem logisticFourPreimage_apply (n : ℕ) (y : ℝ) (k : Fin (2 ^ n)) :
    logisticFourPreimage n y k = ulamVonNeumannMap (tentPreimage n (ulamInvMap y) k) := by rfl

/-- Every `logisticFourPreimage n y k` lies in $[0, 1]$. -/
theorem logisticFourPreimage_mem_Icc (n : ℕ) (y : ℝ) (k : Fin (2 ^ n)) :
    logisticFourPreimage n y k ∈ Icc (0 : ℝ) 1 :=
  ulamVonNeumannMap_mem_unitInterval _

private lemma ulamInvMap_zero : ulamInvMap 0 = 0 := by
  simpa only [ulamVonNeumannMap_zero] using
    ulamInvMap_ulamVonNeumannMap (left_mem_Icc.mpr zero_le_one)

private lemma ulamInvMap_one : ulamInvMap 1 = 1 := by
  simpa only [ulamVonNeumannMap_one] using
    ulamInvMap_ulamVonNeumannMap (right_mem_Icc.mpr zero_le_one)

private lemma ulamInvMap_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    ulamInvMap y ∈ Ioo (0 : ℝ) 1 := by
  have hmem := mapsTo_ulamInvMap_Icc ⟨hy.1.le, hy.2.le⟩
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · intro h0
    have hy0 := congrArg ulamVonNeumannMap h0.symm
    rw [ulamVonNeumannMap_ulamInvMap ⟨hy.1.le, hy.2.le⟩, ulamVonNeumannMap_zero] at hy0
    linarith [hy.1]
  · intro h1
    have hy1 := congrArg ulamVonNeumannMap h1
    rw [ulamVonNeumannMap_ulamInvMap ⟨hy.1.le, hy.2.le⟩, ulamVonNeumannMap_one] at hy1
    linarith [hy.2]

/-- For $y \in [0, 1]$, `(fullLogisticMap^[n]) (logisticFourPreimage n y k) = y` for every
$k < 2^n$. -/
theorem iterate_fullLogisticMap_logisticFourPreimage (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1)
    (k : Fin (2 ^ n)) :
    (fullLogisticMap^[n]) (logisticFourPreimage n y k) = y := by
  rw [logisticFourPreimage_apply, ← ulamVonNeumannMap_iterate_tentMap,
    iterate_tentMap_tentPreimage n (mapsTo_ulamInvMap_Icc hy) k, ulamVonNeumannMap_ulamInvMap hy]

private lemma preimage_iterate_fullLogisticMap_eq_image (n : ℕ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    {x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[n]) x = y} =
      ulamVonNeumannMap '' {u ∈ Icc (0 : ℝ) 1 | (tentMap^[n]) u = ulamInvMap y} := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨hxI, hfx⟩
    refine ⟨ulamInvMap x, ⟨mapsTo_ulamInvMap_Icc hxI, ?_⟩, ulamVonNeumannMap_ulamInvMap hxI⟩
    apply injOn_ulamVonNeumannMap_unitInterval
    · exact (mapsTo_tentMap_Icc.iterate n) (mapsTo_ulamInvMap_Icc hxI)
    · exact mapsTo_ulamInvMap_Icc hy
    · rw [ulamVonNeumannMap_iterate_tentMap, ulamVonNeumannMap_ulamInvMap hxI, hfx,
        ulamVonNeumannMap_ulamInvMap hy]
  · rintro ⟨u, ⟨huI, htu⟩, rfl⟩
    refine ⟨mapsTo_ulamVonNeumannMap_unitInterval huI, ?_⟩
    rw [← ulamVonNeumannMap_iterate_tentMap, htu, ulamVonNeumannMap_ulamInvMap hy]

/-- For every $n \in \mathbb{N}$ and $y \in [0, 1]$, the range of `logisticFourPreimage n y`
equals `{x ∈ Icc 0 1 | (fullLogisticMap^[n]) x = y}`. -/
theorem range_logisticFourPreimage_eq (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Set.range (logisticFourPreimage n y) = {x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[n]) x = y} := by
  rw [preimage_iterate_fullLogisticMap_eq_image n hy,
    ← range_tentPreimage_eq n (mapsTo_ulamInvMap_Icc hy), ← Set.range_comp]
  rfl

/-- Finiteness of the $n$-step preimage of any $y \in [0, 1]$ under `Dynamics.fullLogisticMap`. -/
theorem finite_preimage_iterate_fullLogisticMap (n : ℕ) {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    ({x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[n]) x = y}).Finite :=
  (range_logisticFourPreimage_eq n hy) ▸ Set.finite_range _

/-- For every interior point $y \in (0, 1)$, the indexing `logisticFourPreimage n y` is injective
on `Fin (2 ^ n)`. -/
theorem injective_logisticFourPreimage (n : ℕ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Function.Injective (logisticFourPreimage n y) := by
  have hu : ulamInvMap y ∈ Ioo (0 : ℝ) 1 := ulamInvMap_mem_Ioo hy
  intro i j hij
  apply injective_tentPreimage n hu
  exact injOn_ulamVonNeumannMap_unitInterval
    (tentPreimage_mem_Icc n ⟨hu.1.le, hu.2.le⟩ i)
    (tentPreimage_mem_Icc n ⟨hu.1.le, hu.2.le⟩ j) hij

/-- Exact $2^n$ preimage count for `Dynamics.fullLogisticMap^[n]` at every interior value
$y \in (0, 1)$. -/
theorem ncard_preimage_iterate_fullLogisticMap (n : ℕ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[n]) x = y} = 2 ^ n := by
  rw [← range_logisticFourPreimage_eq n ⟨hy.1.le, hy.2.le⟩,
    Set.ncard_range_of_injective (injective_logisticFourPreimage n hy),
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma ncard_preimage_iterate_fullLogisticMap_eq_tent (n : ℕ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[n]) x = y} =
      Set.ncard {u ∈ Icc (0 : ℝ) 1 | (tentMap^[n]) u = ulamInvMap y} := by
  rw [preimage_iterate_fullLogisticMap_eq_image n hy]
  exact Set.InjOn.ncard_image (injOn_ulamVonNeumannMap_unitInterval.mono fun _ hu ↦ hu.1)

/-- Boundary postcritical drop at $y = 1$: for $n \ge 1$, the $n$-step preimage of $1$ under
`Dynamics.fullLogisticMap` in $[0, 1]$ has cardinality $2^{n - 1}$. -/
theorem ncard_preimage_iterate_fullLogisticMap_one {n : ℕ} (hn : 1 ≤ n) :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[n]) x = 1} = 2 ^ (n - 1) := by
  rw [ncard_preimage_iterate_fullLogisticMap_eq_tent n ⟨zero_le_one, le_rfl⟩, ulamInvMap_one]
  exact ncard_preimage_iterate_tentMap_one hn

/-- Boundary postcritical drop at $y = 0$: for $n \ge 1$, the $n$-step preimage of $0$ under
`Dynamics.fullLogisticMap` in $[0, 1]$ has cardinality $2^{n - 1} + 1$. -/
theorem ncard_preimage_iterate_fullLogisticMap_zero {n : ℕ} (hn : 1 ≤ n) :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | (fullLogisticMap^[n]) x = 0} = 2 ^ (n - 1) + 1 := by
  rw [ncard_preimage_iterate_fullLogisticMap_eq_tent n ⟨le_rfl, zero_le_one⟩, ulamInvMap_zero]
  exact ncard_preimage_iterate_tentMap_zero hn

end TentAndConjugatePreimages

/-! ### Section 3: Bernoulli Map Inverse Branches and $2^n$ Preimages -/

section BernoulliPreimages

/-- Left inverse branch $y / 2$ of the Bernoulli doubling map `Dynamics.betaMap 2`. -/
@[nolint defsWithUnderscore] noncomputable def bernoulliInvLeft (y : ℝ) : ℝ := y / 2

/-- Definitional unfolding of `bernoulliInvLeft`. -/
theorem bernoulliInvLeft_def : bernoulliInvLeft = fun y ↦ y / 2 := by rfl

@[simp, grind =]
theorem bernoulliInvLeft_apply (y : ℝ) : bernoulliInvLeft y = y / 2 := by rfl

/-- Right inverse branch $1 / 2 + y / 2$ of the Bernoulli doubling map `Dynamics.betaMap 2`. -/
@[nolint defsWithUnderscore] noncomputable def bernoulliInvRight (y : ℝ) : ℝ := 1 / 2 + y / 2

/-- Definitional unfolding of `bernoulliInvRight`. -/
theorem bernoulliInvRight_def : bernoulliInvRight = fun y ↦ 1 / 2 + y / 2 := by rfl

@[simp, grind =]
theorem bernoulliInvRight_apply (y : ℝ) : bernoulliInvRight y = 1 / 2 + y / 2 := by rfl

/-- Exact one-step preimage characterization in $[0, 1)$ for `Dynamics.betaMap 2`. -/
theorem preimage_betaMap_two_inter_Ico {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    {x ∈ Ico (0 : ℝ) 1 | betaMap 2 x = y} = {bernoulliInvLeft y, bernoulliInvRight y} := by
  ext x
  simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, bernoulliInvLeft_apply,
    bernoulliInvRight_apply, betaMap_apply]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hbx⟩
    by_cases hhalf : x < 1 / 2
    · rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hbx
      exact Or.inl (by linarith)
    · push Not at hhalf
      have harg : (2 : ℝ) * x = (2 * x - 1) + (1 : ℤ) := by push_cast; ring
      rw [harg, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩] at hbx
      exact Or.inr (by linarith)
  · rintro (rfl | rfl)
    · refine ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
      rw [show (2 : ℝ) * (y / 2) = y by ring, Int.fract_eq_self.mpr hy]
    · refine ⟨⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
      rw [show (2 : ℝ) * (1 / 2 + y / 2) = y + (1 : ℤ) by push_cast; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr hy]

/-- Distinctness of the two Bernoulli inverse branches for every $y \in \mathbb{R}$. -/
theorem bernoulliInvLeft_ne_bernoulliInvRight (y : ℝ) :
    bernoulliInvLeft y ≠ bernoulliInvRight y := by
  rw [bernoulliInvLeft_apply, bernoulliInvRight_apply]
  linarith

/-- For every $y \in [0, 1)$, `Dynamics.betaMap 2` has exactly $2$ preimages in $[0, 1)$. -/
theorem ncard_preimage_betaMap_two {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    Set.ncard {x ∈ Ico (0 : ℝ) 1 | betaMap 2 x = y} = 2 := by
  rw [preimage_betaMap_two_inter_Ico hy]
  exact Set.ncard_pair (bernoulliInvLeft_ne_bernoulliInvRight y)

/-- Indexed $k$-th preimage $(k + y) / 2^n$ of $y$ under the $n$-th iterate of the Bernoulli map
`Dynamics.betaMap 2`. -/
@[nolint defsWithUnderscore]
noncomputable def bernoulliPreimage (n : ℕ) (y : ℝ) (k : Fin (2 ^ n)) : ℝ :=
  ((k.val : ℝ) + y) / (2 : ℝ) ^ n

/-- Definitional unfolding of `bernoulliPreimage`. -/
theorem bernoulliPreimage_def (n : ℕ) (y : ℝ) :
    bernoulliPreimage n y = fun k : Fin (2 ^ n) ↦ ((k.val : ℝ) + y) / (2 : ℝ) ^ n := by rfl

@[simp, grind =]
theorem bernoulliPreimage_apply (n : ℕ) (y : ℝ) (k : Fin (2 ^ n)) :
    bernoulliPreimage n y k = ((k.val : ℝ) + y) / (2 : ℝ) ^ n := by rfl

/-- For $y \in [0, 1)$, `bernoulliPreimage n y k` lies in $[k / 2^n, (k + 1) / 2^n)$. -/
theorem bernoulliPreimage_mem_dyadic_Ico (n : ℕ) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1)
    (k : Fin (2 ^ n)) :
    bernoulliPreimage n y k ∈
      Ico ((k.val : ℝ) / (2 : ℝ) ^ n) (((k.val : ℝ) + 1) / (2 : ℝ) ^ n) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [bernoulliPreimage_apply]
  exact ⟨div_le_div_of_nonneg_right (by linarith [hy.1]) hpow_pos.le,
    div_lt_div_of_pos_right (by linarith [hy.2]) hpow_pos⟩

/-- For $y \in [0, 1)$, every `bernoulliPreimage n y k` belongs to $[0, 1)$. -/
theorem bernoulliPreimage_mem_Ico (n : ℕ) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) (k : Fin (2 ^ n)) :
    bernoulliPreimage n y k ∈ Ico (0 : ℝ) 1 := by
  have hmem := bernoulliPreimage_mem_dyadic_Ico n hy k
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hk_le : (k.val : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast k.isLt
  exact ⟨(div_nonneg (Nat.cast_nonneg _) hpow_pos.le).trans hmem.1,
    hmem.2.trans_le ((div_le_one hpow_pos).mpr hk_le)⟩

private lemma fract_two_mul_fract (u : ℝ) : Int.fract (2 * Int.fract u) = Int.fract (2 * u) := by
  have hsplit : (2 : ℝ) * u = 2 * Int.fract u + ((2 * ⌊u⌋ : ℤ) : ℝ) := by
    have hu : u = Int.fract u + (⌊u⌋ : ℝ) := (Int.fract_add_floor u).symm
    push_cast
    linarith
  conv_rhs => rw [hsplit, Int.fract_add_intCast]

/-- Closed-form iterate formula for the Bernoulli doubling map: for $n \ge 1$,
`((betaMap 2)^[n]) x = Int.fract (2 ^ n * x)`. -/
theorem iterate_betaMap_two_eq_fract {n : ℕ} (hn : 1 ≤ n) (x : ℝ) :
    ((betaMap 2)^[n]) x = Int.fract ((2 : ℝ) ^ n * x) := by
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = d + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction d with
  | zero => simp [betaMap_apply]
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, betaMap_apply, fract_two_mul_fract]
    congr 1
    ring

/-- For every $n \in \mathbb{N}$ and $y \in [0, 1)$,
`((betaMap 2)^[n]) (bernoulliPreimage n y k) = y`. -/
theorem iterate_betaMap_two_bernoulliPreimage (n : ℕ) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1)
    (k : Fin (2 ^ n)) :
    ((betaMap 2)^[n]) (bernoulliPreimage n y k) = y := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hk0 : k.val = 0 := Nat.lt_one_iff.mp k.isLt
    rw [bernoulliPreimage_apply, hk0]
    simp
  · have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    rw [iterate_betaMap_two_eq_fract hn, bernoulliPreimage_apply,
      mul_div_cancel₀ _ hpow_ne, show (k.val : ℝ) + y = y + ((k.val : ℤ) : ℝ) by push_cast; ring,
      Int.fract_add_intCast, Int.fract_eq_self.mpr hy]

/-- Injectivity of `bernoulliPreimage n y` on `Fin (2 ^ n)` for all $n \in \mathbb{N}$ and
$y \in \mathbb{R}$. -/
theorem injective_bernoulliPreimage (n : ℕ) (y : ℝ) :
    Function.Injective (bernoulliPreimage n y) := by
  have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  intro i j hij
  simp only [bernoulliPreimage_apply] at hij
  have heq := (div_left_inj₀ hpow_ne).mp hij
  have hval : (i.val : ℝ) = (j.val : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast hval)

/-- For every $n \in \mathbb{N}$ and $y \in [0, 1)$, the range of `bernoulliPreimage n y` is
`{x ∈ Ico 0 1 | ((betaMap 2)^[n]) x = y}`. -/
theorem range_bernoulliPreimage_eq (n : ℕ) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    Set.range (bernoulliPreimage n y) = {x ∈ Ico (0 : ℝ) 1 | ((betaMap 2)^[n]) x = y} := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨k, rfl⟩
    exact ⟨bernoulliPreimage_mem_Ico n hy k, iterate_betaMap_two_bernoulliPreimage n hy k⟩
  · rintro ⟨hxI, hfx⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨⟨0, by simp⟩, ?_⟩
      simp only [Function.iterate_zero, id_eq] at hfx
      simp [bernoulliPreimage_apply, hfx]
    · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
      rw [iterate_betaMap_two_eq_fract hn] at hfx
      let k : ℕ := ⌊(2 : ℝ) ^ n * x⌋₊
      have hk_lt : k < 2 ^ n :=
        (Nat.floor_lt (mul_nonneg hpow_pos.le hxI.1)).mpr (by push_cast; nlinarith [hxI.2])
      have hfloor_eq : (⌊(2 : ℝ) ^ n * x⌋ : ℝ) = (k : ℝ) := by
        rw [← Int.natCast_floor_eq_floor (mul_nonneg hpow_pos.le hxI.1), Int.cast_natCast]
      have hsplit : (2 : ℝ) ^ n * x = (k : ℝ) + y := by
        rw [← hfx, ← hfloor_eq, add_comm, Int.fract_add_floor]
      refine ⟨⟨k, hk_lt⟩, ?_⟩
      rw [bernoulliPreimage_apply, ← hsplit, mul_div_cancel_left₀ _ hpow_pos.ne']

/-- Finiteness of the $n$-step preimage of $y \in [0, 1)$ under `Dynamics.betaMap 2`. -/
theorem finite_preimage_iterate_betaMap_two (n : ℕ) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    ({x ∈ Ico (0 : ℝ) 1 | ((betaMap 2)^[n]) x = y}).Finite :=
  (range_bernoulliPreimage_eq n hy) ▸ Set.finite_range _

/-- For every $n \in \mathbb{N}$ and every $y \in [0, 1)$, the $n$-step preimage of $y$ under
`Dynamics.betaMap 2` in $[0, 1)$ has exact cardinality $2^n$. -/
theorem ncard_preimage_iterate_betaMap_two (n : ℕ) {y : ℝ} (hy : y ∈ Ico (0 : ℝ) 1) :
    Set.ncard {x ∈ Ico (0 : ℝ) 1 | ((betaMap 2)^[n]) x = y} = 2 ^ n := by
  rw [← range_bernoulliPreimage_eq n hy,
    Set.ncard_range_of_injective (injective_bernoulliPreimage n y),
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma iterate_betaMap_two_one {n : ℕ} (hn : 1 ≤ n) :
    ((betaMap 2)^[n]) 1 = 0 := by
  rw [iterate_betaMap_two_eq_fract hn, mul_one]
  exact_mod_cast Int.fract_natCast (2 ^ n)

/-- On the closed interval $[0, 1]$, for any interior target $y \in (0, 1)$, `Dynamics.betaMap 2`
has the same two inverse branches as on $[0, 1)$. -/
theorem preimage_betaMap_two_inter_Icc_of_mem_Ioo {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    {x ∈ Icc (0 : ℝ) 1 | betaMap 2 x = y} = {bernoulliInvLeft y, bernoulliInvRight y} := by
  have hIco : {x ∈ Icc (0 : ℝ) 1 | betaMap 2 x = y} =
      {x ∈ Ico (0 : ℝ) 1 | betaMap 2 x = y} := by
    ext x
    simp only [mem_ofPred_eq, mem_Icc, mem_Ico, and_congr_left_iff]
    intro hbx
    constructor
    · rintro ⟨hx0, hx1⟩
      refine ⟨hx0, lt_of_le_of_ne hx1 ?_⟩
      rintro rfl
      have h0 : betaMap 2 1 = 0 := by simp [betaMap_apply]
      linarith [hy.1]
    · exact fun ⟨hx0, hx1⟩ ↦ ⟨hx0, hx1.le⟩
  rw [hIco, preimage_betaMap_two_inter_Ico ⟨hy.1.le, hy.2⟩]

/-- On $[0, 1]$, the target $y = 0$ has three one-step preimages `{0, 1 / 2, 1}` under
`Dynamics.betaMap 2` (since `betaMap 2 1 = 0`). -/
theorem preimage_betaMap_two_inter_Icc_zero :
    {x ∈ Icc (0 : ℝ) 1 | betaMap 2 x = 0} = {0, 1 / 2, 1} := by
  ext x
  simp only [mem_ofPred_eq, mem_Icc, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hbx⟩
    rcases eq_or_lt_of_le hx1 with rfl | hx_lt
    · exact Or.inr (Or.inr rfl)
    · have hxmem : x ∈ {z ∈ Ico (0 : ℝ) 1 | betaMap 2 z = 0} := ⟨⟨hx0, hx_lt⟩, hbx⟩
      rw [preimage_betaMap_two_inter_Ico ⟨le_rfl, zero_lt_one⟩] at hxmem
      rcases hxmem with rfl | rfl <;> simp [bernoulliInvLeft_apply, bernoulliInvRight_apply]
  · rintro (rfl | rfl | rfl)
    · exact ⟨⟨le_rfl, zero_le_one⟩, by simp [betaMap_apply]⟩
    · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      simp [betaMap_apply]
    · exact ⟨⟨zero_le_one, le_rfl⟩, by simp [betaMap_apply]⟩

/-- On $[0, 1]$, `Dynamics.betaMap 2` has preimage cardinality `3` at $y = 0$ (illustrating why
$[0, 1)$ is used for uniform $2$-to-$1$ branching). -/
theorem ncard_preimage_betaMap_two_Icc_zero :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | betaMap 2 x = 0} = 3 := by
  rw [preimage_betaMap_two_inter_Icc_zero, Set.ncard_insert_of_notMem (by norm_num),
    Set.ncard_pair (by norm_num)]

/-- On $[0, 1]$, for any interior target $y \in (0, 1)$, the range of `bernoulliPreimage n y`
coincides with `{x ∈ Icc 0 1 | ((betaMap 2)^[n]) x = y}`. -/
theorem range_bernoulliPreimage_Icc_of_mem_Ioo (n : ℕ) {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    Set.range (bernoulliPreimage n y) = {x ∈ Icc (0 : ℝ) 1 | ((betaMap 2)^[n]) x = y} := by
  have hIco : {x ∈ Icc (0 : ℝ) 1 | ((betaMap 2)^[n]) x = y} =
      {x ∈ Ico (0 : ℝ) 1 | ((betaMap 2)^[n]) x = y} := by
    ext x
    simp only [mem_ofPred_eq, mem_Icc, mem_Ico, and_congr_left_iff]
    intro hfx
    constructor
    · rintro ⟨hx0, hx1⟩
      refine ⟨hx0, lt_of_le_of_ne hx1 ?_⟩
      rintro rfl
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at hfx; linarith [hy.2]
      · rw [iterate_betaMap_two_one hn] at hfx; linarith [hy.1]
    · exact fun ⟨hx0, hx1⟩ ↦ ⟨hx0, hx1.le⟩
  rw [hIco, range_bernoulliPreimage_eq n ⟨hy.1.le, hy.2⟩]

/-- On $[0, 1]$, for every $n \in \mathbb{N}$ and interior target $y \in (0, 1)$, the $n$-step
preimage of $y$ under `Dynamics.betaMap 2` has exact cardinality $2^n$. -/
theorem ncard_preimage_iterate_betaMap_two_Icc_of_mem_Ioo (n : ℕ) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | ((betaMap 2)^[n]) x = y} = 2 ^ n := by
  rw [← range_bernoulliPreimage_Icc_of_mem_Ioo n hy,
    Set.ncard_range_of_injective (injective_bernoulliPreimage n y),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- On $[0, 1]$, for every $n \ge 1$, the $n$-step preimage of $y = 0$ under `Dynamics.betaMap 2`
is `{1} ∪ Set.range (bernoulliPreimage n 0)`. -/
theorem preimage_iterate_betaMap_two_Icc_zero {n : ℕ} (hn : 1 ≤ n) :
    {x ∈ Icc (0 : ℝ) 1 | ((betaMap 2)^[n]) x = 0} =
      insert (1 : ℝ) (Set.range (bernoulliPreimage n 0)) := by
  ext x
  rw [Set.mem_insert_iff, range_bernoulliPreimage_eq n ⟨le_rfl, zero_lt_one⟩]
  simp only [mem_ofPred_eq, mem_Icc, mem_Ico]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hfx⟩
    rcases eq_or_lt_of_le hx1 with rfl | hx_lt
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨hx0, hx_lt⟩, hfx⟩
  · rintro (rfl | ⟨⟨hx0, hx1⟩, hfx⟩)
    · exact ⟨⟨zero_le_one, le_rfl⟩, iterate_betaMap_two_one hn⟩
    · exact ⟨⟨hx0, hx1.le⟩, hfx⟩

/-- On $[0, 1]$, for every $n \ge 1$, the $n$-step preimage of $y = 0$ under `Dynamics.betaMap 2`
has cardinality $2^n + 1$. -/
theorem ncard_preimage_iterate_betaMap_two_Icc_zero {n : ℕ} (hn : 1 ≤ n) :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | ((betaMap 2)^[n]) x = 0} = 2 ^ n + 1 := by
  have hnot : (1 : ℝ) ∉ Set.range (bernoulliPreimage n 0) := by
    rintro ⟨k, hk⟩
    have hmem := bernoulliPreimage_mem_Ico n ⟨le_rfl, zero_lt_one⟩ k
    rw [hk] at hmem
    exact (lt_irrefl (1 : ℝ)) hmem.2
  rw [preimage_iterate_betaMap_two_Icc_zero hn,
    Set.ncard_insert_of_notMem hnot (Set.finite_range _),
    Set.ncard_range_of_injective (injective_bernoulliPreimage n 0),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- On $[0, 1]$, for every $n \ge 1$, the $n$-step preimage of $y = 1$ under `Dynamics.betaMap 2`
is empty (since `Int.fract < 1`). -/
theorem preimage_iterate_betaMap_two_Icc_one {n : ℕ} (hn : 1 ≤ n) :
    {x ∈ Icc (0 : ℝ) 1 | ((betaMap 2)^[n]) x = 1} = ∅ := by
  ext x
  simp only [mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro _
  rw [iterate_betaMap_two_eq_fract hn]
  exact (Int.fract_lt_one _).ne

/-- On $[0, 1]$, for every $n \ge 1$, the $n$-step preimage of $y = 1$ under `Dynamics.betaMap 2`
has cardinality `0`. -/
theorem ncard_preimage_iterate_betaMap_two_Icc_one {n : ℕ} (hn : 1 ≤ n) :
    Set.ncard {x ∈ Icc (0 : ℝ) 1 | ((betaMap 2)^[n]) x = 1} = 0 := by
  rw [preimage_iterate_betaMap_two_Icc_one hn, Set.ncard_empty]

end BernoulliPreimages

end Papers.arxiv_2507_04780
