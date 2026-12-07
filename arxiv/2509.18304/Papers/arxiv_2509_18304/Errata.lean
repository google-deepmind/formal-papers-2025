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

public import Papers.arxiv_2509_18304.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.EReal.Operations
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Counterexamples for Boundary Regularity Omissions in `arXiv:2509.18304v2`

Formal counterexamples on `EuclideanSpace ℝ (Fin 2)` showing that two propositions in
`main.tex` (`arXiv:2509.18304v2`) require additional boundary
regularity beyond `IsBilevelSolvable`:

1. `\label{prop:dist-g-strong-duality}` (`main.tex:230-247`): under `IsBilevelSolvable` and
   `HasProximityCondition`, strong duality and strong asymptotic
   convergence can fail when `f` has empty subdifferential at every optimal solution $x^* \in X^*$.
2. `\label{prop:compact-equivalence}` (`main.tex:269-288`): under `IsBilevelSolvable` and
   `HasCompactOptimalSet`, strong duality and strong generalized
   Levitin-Polyak well-posedness can fail when `f` fails to be lower semicontinuous at boundary
   points of `X`.

## Main declarations

- `Papers.arxiv_2509_18304.erratum1Set`, `erratum1F`, `erratum1G`,
  `isBilevelSolvable_erratum1`, `hasProximityCondition_erratum1`,
  `not_hasStrongDuality_erratum1`, `erratum_prop_dist_g_strong_duality_counterexample`:
  first counterexample on $\mathbb{R}_+^2$ with $f(x_0, x_1) = -2\sqrt{x_0 x_1}$,
  $g(x_0, x_1) = x_1$.
- `Papers.arxiv_2509_18304.erratum2Set`, `erratum2F`, `erratum2G`,
  `isBilevelSolvable_erratum2`, `hasCompactOptimalSet_erratum2`,
  `not_hasStrongDuality_erratum2`, `erratum_prop_compact_equivalence_counterexample`:
  second counterexample on $[0, 1]^2$ with $f(x_0, x_1) = x_0 + \mathbf{1}_{\{x_1 = 0\}}$,
  $g(x_0, x_1) = x_1$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2509.18304v2`):
- `\label{prop:dist-g-strong-duality}` (`main.tex:230-247`):
  `erratum_prop_dist_g_strong_duality_counterexample`.
- `\label{prop:compact-equivalence}` (`main.tex:269-288`):
  `erratum_prop_compact_equivalence_counterexample`.

## Formalization notes

See `Papers/arxiv_2509_18304/README.md` (`## Formalization Notes`) for mathematical statements,
counterexamples, and repairs.
-/

public section

namespace Papers.arxiv_2509_18304

open Filter Topology

private noncomputable def mkVec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 a + EuclideanSpace.single 1 b

@[simp] private lemma mkVec2_zero (a b : ℝ) : mkVec2 a b 0 = a := by simp [mkVec2]
@[simp] private lemma mkVec2_one (a b : ℝ) : mkVec2 a b 1 = b := by simp [mkVec2]

private lemma isClosed_coord_Ici (i : Fin 2) (c : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin 2) | c ≤ x i} :=
  isClosed_Ici.preimage (PiLp.continuous_apply 2 _ i)
private lemma isClosed_coord_Iic (i : Fin 2) (c : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin 2) | x i ≤ c} :=
  isClosed_Iic.preimage (PiLp.continuous_apply 2 _ i)
private lemma isClosed_coord_eq (i : Fin 2) (c : ℝ) :
    IsClosed {x : EuclideanSpace ℝ (Fin 2) | x i = c} :=
  isClosed_singleton.preimage (PiLp.continuous_apply 2 _ i)

private lemma tendsto_one_div_nat_add_one :
    Filter.Tendsto (fun t : ℕ ↦ 1 / ((t : ℝ) + 1)) atTop (nhds 0) := by
  simp_rw [one_div]
  exact tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

section Counterexample1

/-- Feasible set $X = \mathbb{R}_+^2$ for the counterexample to
`\label{prop:dist-g-strong-duality}`. -/
def erratum1Set : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

lemma erratum1Set_def : erratum1Set = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ 0 ≤ x 1} := by
  unfold erratum1Set; rfl

@[simp] lemma mem_erratum1Set_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ erratum1Set ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by rw [erratum1Set_def]; rfl

/-- Upper-level objective $f(x_0, x_1) = -2\sqrt{x_0 x_1}$ for the counterexample to
`\label{prop:dist-g-strong-duality}`. -/
noncomputable def erratum1F (x : EuclideanSpace ℝ (Fin 2)) : ℝ := -2 * Real.sqrt (x 0 * x 1)

lemma erratum1F_def :
    erratum1F = fun x : EuclideanSpace ℝ (Fin 2) ↦ -2 * Real.sqrt (x 0 * x 1) := by
  unfold erratum1F; rfl

@[simp] lemma erratum1F_apply (x : EuclideanSpace ℝ (Fin 2)) :
    erratum1F x = -2 * Real.sqrt (x 0 * x 1) := by rw [erratum1F_def]

/-- Lower-level objective $g(x_0, x_1) = x_1$ for the counterexample to
`\label{prop:dist-g-strong-duality}`. -/
def erratum1G (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1

lemma erratum1G_def : erratum1G = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := by unfold erratum1G; rfl

@[simp] lemma erratum1G_apply (x : EuclideanSpace ℝ (Fin 2)) : erratum1G x = x 1 := by
  rw [erratum1G_def]

private lemma lowerOptVal_erratum1 : lowerOptVal erratum1Set erratum1G = 0 := by
  have hbdd : BddBelow (erratum1G '' erratum1Set) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (mem_erratum1Set_iff.mp hx).2⟩
  rw [lowerOptVal_def]
  refine le_antisymm (csInf_le hbdd ⟨0, by simp, by simp⟩) (le_csInf ⟨0, 0, by simp, by simp⟩ ?_)
  rintro _ ⟨x, hx, rfl⟩; exact (mem_erratum1Set_iff.mp hx).2

private lemma lowerOptSet_erratum1 :
    lowerOptSet erratum1Set erratum1G = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 = 0} := by
  ext x
  simp only [mem_lowerOptSet_iff, mem_erratum1Set_iff, erratum1G_apply, lowerOptVal_erratum1,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨hx0, _⟩, hx1⟩ ↦ ⟨hx0, hx1⟩, fun ⟨hx0, hx1⟩ ↦ ⟨⟨hx0, by linarith⟩, hx1⟩⟩

private lemma bilevelOptVal_erratum1 : bilevelOptVal erratum1Set erratum1F erratum1G = 0 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ lowerOptSet erratum1Set erratum1G := by
    rw [lowerOptSet_erratum1]; simp
  have hbdd : BddBelow (erratum1F '' lowerOptSet erratum1Set erratum1G) :=
    ⟨0, by rintro _ ⟨x, hx, rfl⟩; rw [lowerOptSet_erratum1] at hx; simp [hx.2]⟩
  rw [bilevelOptVal_def]
  refine le_antisymm (csInf_le hbdd ⟨0, h0, by simp⟩) (le_csInf ⟨0, 0, h0, by simp⟩ ?_)
  rintro _ ⟨x, hx, rfl⟩; rw [lowerOptSet_erratum1] at hx; simp [hx.2]

private lemma bilevelOptSet_erratum1 :
    bilevelOptSet erratum1Set erratum1F erratum1G =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 1 = 0} := by
  ext x
  simp only [mem_bilevelOptSet_iff, lowerOptSet_erratum1, erratum1F_apply, bilevelOptVal_erratum1,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, by simp [hx.2]⟩⟩

private lemma convex_erratum1Set : Convex ℝ erratum1Set := by
  intro x hx y hy a b ha hb _
  rw [mem_erratum1Set_iff] at hx hy ⊢
  exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
    add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩

private lemma sqrt_convex_comb_le {a b c d u v : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * Real.sqrt (a * b) + v * Real.sqrt (c * d) ≤
      Real.sqrt ((u * a + v * c) * (u * b + v * d)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hnonneg : 0 ≤ u * v * (Real.sqrt (a * d) ^ 2 -
      2 * (Real.sqrt (a * d) * Real.sqrt (b * c)) + Real.sqrt (b * c) ^ 2) := by
    calc 0 ≤ u * v * (Real.sqrt (a * d) - Real.sqrt (b * c)) ^ 2 :=
              mul_nonneg (mul_nonneg hu hv) (sq_nonneg _)
      _ = _ := by ring
  rw [Real.sq_sqrt (mul_nonneg ha hd), Real.sq_sqrt (mul_nonneg hb hc)] at hnonneg
  have hprod : Real.sqrt (a * b) * Real.sqrt (c * d) = Real.sqrt (a * d) * Real.sqrt (b * c) := by
    rw [← Real.sqrt_mul (mul_nonneg ha hb), ← Real.sqrt_mul (mul_nonneg ha hd)]; ring_nf
  calc (u * Real.sqrt (a * b) + v * Real.sqrt (c * d)) ^ 2
      = u ^ 2 * Real.sqrt (a * b) ^ 2 + 2 * u * v * (Real.sqrt (a * b) * Real.sqrt (c * d)) +
          v ^ 2 * Real.sqrt (c * d) ^ 2 := by ring
    _ = u ^ 2 * (a * b) + 2 * u * v * (Real.sqrt (a * d) * Real.sqrt (b * c)) +
          v ^ 2 * (c * d) := by
        rw [Real.sq_sqrt (mul_nonneg ha hb), Real.sq_sqrt (mul_nonneg hc hd), hprod]
    _ ≤ u ^ 2 * (a * b) + u * v * (a * d + b * c) + v ^ 2 * (c * d) := by linarith
    _ = (u * a + v * c) * (u * b + v * d) := by ring

/-- Standing convexity and solvability assumption holds for the first
counterexample `(erratum1Set, erratum1F, erratum1G)`. -/
theorem isBilevelSolvable_erratum1 : IsBilevelSolvable erratum1Set erratum1F erratum1G where
  isClosed_X := (isClosed_coord_Ici 0 0).inter (isClosed_coord_Ici 1 0)
  convex_X := convex_erratum1Set
  convexOn_f := ⟨convex_erratum1Set, fun x hx y hy a b ha hb _ ↦ by
    rw [mem_erratum1Set_iff] at hx hy
    simp only [erratum1F_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith [sqrt_convex_comb_le hx.1 hx.2 hy.1 hy.2 ha hb]⟩
  convexOn_g := ⟨convex_erratum1Set, fun x _ y _ a b _ _ _ ↦ by simp⟩
  bddBelow_g := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (mem_erratum1Set_iff.mp hx).2⟩
  nonempty_lowerOptSet := ⟨0, by rw [lowerOptSet_erratum1]; simp⟩
  isClosed_lowerOptSet := by
    rw [lowerOptSet_erratum1]; exact (isClosed_coord_Ici 0 0).inter (isClosed_coord_eq 1 0)
  bddBelow_f := ⟨0, by rintro _ ⟨x, hx, rfl⟩; rw [lowerOptSet_erratum1] at hx; simp [hx.2]⟩
  nonempty_bilevelOptSet := ⟨0, by rw [bilevelOptSet_erratum1]; simp⟩
  isClosed_bilevelOptSet := by
    rw [bilevelOptSet_erratum1]; exact (isClosed_coord_Ici 0 0).inter (isClosed_coord_eq 1 0)

/-- Lower-level proximity condition holds for `(erratum1Set, erratum1G)`:
for every $x \in \mathbb{R}_+^2$, $(x_0, 0) \in X_g$ satisfies
$\mathrm{Dist}(x, X_g) \le x_1 = g(x) - g^*$. -/
theorem hasProximityCondition_erratum1 : HasProximityCondition erratum1Set erratum1G := by
  rw [hasProximityCondition_def]
  intro x hxX hgx; rw [lowerOptVal_erratum1] at hgx
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgx
    (fun _ ↦ Metric.infDist_nonneg) fun t ↦ ?_
  have hy : mkVec2 ((x t) 0) 0 ∈ lowerOptSet erratum1Set erratum1G := by
    rw [lowerOptSet_erratum1]; simp only [mkVec2_zero, mkVec2_one, Set.mem_ofPred_eq, and_true]
    exact (mem_erratum1Set_iff.mp (hxX t)).1
  have hsub : x t - mkVec2 ((x t) 0) 0 = EuclideanSpace.single 1 ((x t) 1) := by
    ext i; fin_cases i <;> simp [mkVec2]
  exact (Metric.infDist_le_dist_of_mem hy).trans_eq (by
    rw [dist_eq_norm, hsub, PiLp.norm_single, Real.norm_eq_abs,
      abs_of_nonneg (mem_erratum1Set_iff.mp (hxX t)).2, erratum1G_apply])

private lemma lagrangeDualFn_erratum1_eq_bot (lam : ℝ) :
    lagrangeDualFn erratum1Set erratum1F erratum1G lam = ⊥ := by
  have hle : ∀ M : ℝ, lagrangeDualFn erratum1Set erratum1F erratum1G lam ≤ (M : EReal) := by
    intro M
    let c : ℝ := |M| + |lam| + 2
    have hc_pos : 0 < c := by
      have : 0 ≤ |M| + |lam| := add_nonneg (abs_nonneg M) (abs_nonneg lam); linarith
    have hx : mkVec2 (c ^ 2) 1 ∈ erratum1Set := by
      rw [mem_erratum1Set_iff]; simp only [mkVec2_zero, mkVec2_one]
      exact ⟨sq_nonneg c, zero_le_one⟩
    have heval : erratum1F (mkVec2 (c ^ 2) 1) +
        lam * (erratum1G (mkVec2 (c ^ 2) 1) - lowerOptVal erratum1Set erratum1G) ≤ M := by
      rw [lowerOptVal_erratum1]
      simp only [erratum1F_apply, erratum1G_apply, mkVec2_zero, mkVec2_one, mul_one, sub_zero]
      rw [Real.sqrt_sq hc_pos.le]
      have hM : -M ≤ |M| := neg_le_abs M; have hlam : lam ≤ |lam| := le_abs_self lam
      dsimp only [c] at *; linarith
    exact (lagrangeDualFn_le_eval (f := erratum1F) (g := erratum1G) lam hx).trans
      (EReal.coe_le_coe_iff.mpr heval)
  cases h : lagrangeDualFn erratum1Set erratum1F erratum1G lam using EReal.rec with
  | bot => rfl
  | top => have h0 := hle 0; rw [h] at h0; simp at h0
  | coe r => have hr := hle (r - 1); rw [h, EReal.coe_le_coe_iff] at hr; linarith

private lemma lagrangeDualVal_erratum1 : lagrangeDualVal erratum1Set erratum1F erratum1G = ⊥ := by
  rw [lagrangeDualVal_def]
  refine le_antisymm (sSup_le ?_) bot_le
  rintro _ ⟨lam, _, rfl⟩; exact (lagrangeDualFn_erratum1_eq_bot lam).le

/-- Strong duality fails for `(erratum1Set, erratum1F, erratum1G)`:
$d^* = -\infty < 0 = f^*$. -/
theorem not_hasStrongDuality_erratum1 : ¬ HasStrongDuality erratum1Set erratum1F erratum1G := by
  rw [hasStrongDuality_def, lagrangeDualVal_erratum1, bilevelOptVal_erratum1]; norm_num

private noncomputable def erratum1Seq (t : ℕ) : EuclideanSpace ℝ (Fin 2) :=
  mkVec2 (((t : ℝ) + 1) ^ 3) (1 / ((t : ℝ) + 1))

private lemma erratum1F_erratum1Seq (t : ℕ) : erratum1F (erratum1Seq t) = -2 * ((t : ℝ) + 1) := by
  have ht : 0 < (t : ℝ) + 1 := by positivity
  simp only [erratum1F_apply, erratum1Seq, mkVec2_zero, mkVec2_one]
  have hprod : ((t : ℝ) + 1) ^ 3 * (1 / ((t : ℝ) + 1)) = ((t : ℝ) + 1) ^ 2 := by field_simp [ht.ne']
  rw [hprod, Real.sqrt_sq ht.le]

private lemma tendsto_erratum1F_erratum1Seq :
    Filter.Tendsto (fun t ↦ erratum1F (erratum1Seq t)) atTop atBot := by
  simp_rw [erratum1F_erratum1Seq]
  exact tendsto_const_nhds.neg_mul_atTop (by norm_num : (-2 : ℝ) < 0)
    ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)

/-- Counterexample to `\label{prop:dist-g-strong-duality}` (`main.tex:230-247`):
`IsBilevelSolvable` and `HasProximityCondition` hold on `(erratum1Set, erratum1F, erratum1G)`,
yet `HasStrongDuality` fails and `erratum1Seq` satisfies `IsWeakAsymptoticSeq` with
`erratum1F (erratum1Seq t) → -∞` (so `IsStrongAsymptoticSeq` fails). -/
theorem erratum_prop_dist_g_strong_duality_counterexample :
    IsBilevelSolvable erratum1Set erratum1F erratum1G ∧
      HasProximityCondition erratum1Set erratum1G ∧
      ¬ HasStrongDuality erratum1Set erratum1F erratum1G ∧
      ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
        IsWeakAsymptoticSeq erratum1Set erratum1F erratum1G x ∧
        Filter.Tendsto (fun t ↦ erratum1F (x t)) atTop atBot ∧
        ¬ IsStrongAsymptoticSeq erratum1Set erratum1F erratum1G x := by
  refine ⟨isBilevelSolvable_erratum1, hasProximityCondition_erratum1, not_hasStrongDuality_erratum1,
    erratum1Seq, ?_, tendsto_erratum1F_erratum1Seq, ?_⟩
  · rw [isWeakAsymptoticSeq_def, bilevelOptVal_erratum1, lowerOptVal_erratum1]
    refine ⟨fun t ↦ ?_, ?_, by simpa [erratum1Seq] using tendsto_one_div_nat_add_one⟩
    · have ht : 0 < (t : ℝ) + 1 := by positivity
      rw [mem_erratum1Set_iff]; simp only [erratum1Seq, mkVec2_zero, mkVec2_one]
      exact ⟨pow_nonneg ht.le 3, one_div_nonneg.mpr ht.le⟩
    · refine (Filter.limsup_le_limsup (Eventually.of_forall fun t ↦ ?_)).trans_eq
        (Filter.limsup_const (0 : EReal))
      rw [EReal.coe_nonpos, erratum1F_erratum1Seq]
      have ht : 0 < (t : ℝ) + 1 := by positivity
      linarith
  · rw [isStrongAsymptoticSeq_def]
    rintro ⟨_, hf, _⟩; exact not_tendsto_nhds_of_tendsto_atBot tendsto_erratum1F_erratum1Seq _ hf

end Counterexample1

section Counterexample2

/-- Feasible set $X = [0, 1]^2$ for the counterexample to `\label{prop:compact-equivalence}`. -/
def erratum2Set : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1}

lemma erratum2Set_def :
    erratum2Set = {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1} := by
  unfold erratum2Set; rfl

@[simp] lemma mem_erratum2Set_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ erratum2Set ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 := by rw [erratum2Set_def]; rfl

/-- Upper-level objective $f(x_0, x_1) = x_0 + \mathbf{1}_{\{x_1 = 0\}}$ for the counterexample to
`\label{prop:compact-equivalence}`. -/
noncomputable def erratum2F (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 0 + if x 1 = 0 then 1 else 0

lemma erratum2F_def :
    erratum2F = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + if x 1 = 0 then 1 else 0 := by
  unfold erratum2F; rfl

@[simp] lemma erratum2F_apply (x : EuclideanSpace ℝ (Fin 2)) :
    erratum2F x = x 0 + if x 1 = 0 then 1 else 0 := by rw [erratum2F_def]

/-- Lower-level objective $g(x_0, x_1) = x_1$ for the counterexample to
`\label{prop:compact-equivalence}`. -/
def erratum2G (x : EuclideanSpace ℝ (Fin 2)) : ℝ := x 1

lemma erratum2G_def : erratum2G = fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := by unfold erratum2G; rfl

@[simp] lemma erratum2G_apply (x : EuclideanSpace ℝ (Fin 2)) : erratum2G x = x 1 := by
  rw [erratum2G_def]

private lemma bddBelow_erratum2G : BddBelow (erratum2G '' erratum2Set) :=
  ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact (mem_erratum2Set_iff.mp hx).2.2.1⟩

private lemma lowerOptVal_erratum2 : lowerOptVal erratum2Set erratum2G = 0 := by
  rw [lowerOptVal_def]
  refine le_antisymm (csInf_le bddBelow_erratum2G ⟨0, by simp, by simp⟩)
    (le_csInf ⟨0, 0, by simp, by simp⟩ ?_)
  rintro _ ⟨x, hx, rfl⟩; exact (mem_erratum2Set_iff.mp hx).2.2.1

private lemma lowerOptSet_erratum2 :
    lowerOptSet erratum2Set erratum2G =
      {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0} := by
  ext x
  simp only [mem_lowerOptSet_iff, mem_erratum2Set_iff, erratum2G_apply, lowerOptVal_erratum2,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨hx0, hx0', _, _⟩, hx1⟩ ↦ ⟨hx0, hx0', hx1⟩,
    fun ⟨hx0, hx0', hx1⟩ ↦ ⟨⟨hx0, hx0', by linarith, by linarith⟩, hx1⟩⟩

private lemma bddBelow_erratum2F : BddBelow (erratum2F '' lowerOptSet erratum2Set erratum2G) :=
  ⟨1, by rintro _ ⟨x, hx, rfl⟩; rw [lowerOptSet_erratum2] at hx
         simp only [erratum2F_apply, hx.2.2, ↓reduceIte]; linarith [hx.1]⟩

private lemma bilevelOptVal_erratum2 : bilevelOptVal erratum2Set erratum2F erratum2G = 1 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ lowerOptSet erratum2Set erratum2G := by
    rw [lowerOptSet_erratum2]; simp
  rw [bilevelOptVal_def]
  refine le_antisymm (csInf_le bddBelow_erratum2F ⟨0, h0, by simp⟩)
    (le_csInf ⟨1, 0, h0, by simp⟩ ?_)
  rintro _ ⟨x, hx, rfl⟩; rw [lowerOptSet_erratum2] at hx
  simp only [erratum2F_apply, hx.2.2, ↓reduceIte]; linarith [hx.1]

private lemma bilevelOptSet_erratum2 : bilevelOptSet erratum2Set erratum2F erratum2G = {0} := by
  ext x
  simp only [mem_bilevelOptSet_iff, lowerOptSet_erratum2, erratum2F_apply, bilevelOptVal_erratum2,
    Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx0, _, hx1⟩, hf⟩; simp only [hx1, ↓reduceIte] at hf
    ext i; fin_cases i
    · simp; linarith
    · simp [hx1]
  · rintro rfl; simp

private lemma convex_erratum2Set : Convex ℝ erratum2Set := by
  intro x hx y hy a b ha hb hab
  rw [mem_erratum2Set_iff] at hx hy ⊢; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1), by nlinarith [hx.2.1, hy.2.1],
    add_nonneg (mul_nonneg ha hx.2.2.1) (mul_nonneg hb hy.2.2.1), by nlinarith [hx.2.2.2, hy.2.2.2]⟩

private lemma convexOn_erratum2F : ConvexOn ℝ erratum2Set erratum2F := by
  refine ⟨convex_erratum2Set, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [mem_erratum2Set_iff] at hx hy
  simp only [erratum2F_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  suffices h : (if a * x 1 + b * y 1 = 0 then (1 : ℝ) else 0) ≤
      a * (if x 1 = 0 then 1 else 0) + b * (if y 1 = 0 then 1 else 0) by
    have hlin : a * (x 0 + if x 1 = 0 then 1 else 0) + b * (y 0 + if y 1 = 0 then 1 else 0) =
        a * x 0 + b * y 0 + (a * (if x 1 = 0 then 1 else 0) + b * (if y 1 = 0 then 1 else 0)) := by
      ring
    rw [hlin]; exact add_le_add_right h (a * x 0 + b * y 0)
  split_ifs with hxy hx1 hy1 hy1
  · linarith
  · rcases mul_eq_zero.mp (show b * y 1 = 0 by nlinarith [hx.2.2.1, hy.2.2.1]) with rfl | hy0
    · linarith
    · exact (hy1 hy0).elim
  · rcases mul_eq_zero.mp (show a * x 1 = 0 by nlinarith [hx.2.2.1, hy.2.2.1]) with rfl | hx0
    · linarith
    · exact (hx1 hx0).elim
  · exfalso
    rcases mul_eq_zero.mp (show a * x 1 = 0 by nlinarith [hx.2.2.1, hy.2.2.1]) with rfl | hx0
    · rcases mul_eq_zero.mp (show b * y 1 = 0 by nlinarith [hx.2.2.1, hy.2.2.1]) with rfl | hy0
      · linarith
      · exact hy1 hy0
    · exact hx1 hx0
  all_goals positivity

/-- Standing convexity and solvability assumption holds for the second
counterexample `(erratum2Set, erratum2F, erratum2G)`. -/
theorem isBilevelSolvable_erratum2 : IsBilevelSolvable erratum2Set erratum2F erratum2G where
  isClosed_X := by
    have heq : erratum2Set =
        ({x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩ {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 1}) ∩
        ({x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 1} ∩ {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 1}) := by
      ext x; simp [erratum2Set, and_assoc]
    rw [heq]
    exact ((isClosed_coord_Ici 0 0).inter (isClosed_coord_Iic 0 1)).inter
      ((isClosed_coord_Ici 1 0).inter (isClosed_coord_Iic 1 1))
  convex_X := convex_erratum2Set
  convexOn_f := convexOn_erratum2F
  convexOn_g := ⟨convex_erratum2Set, fun x _ y _ a b _ _ _ ↦ by simp⟩
  bddBelow_g := bddBelow_erratum2G
  nonempty_lowerOptSet := ⟨0, by rw [lowerOptSet_erratum2]; simp⟩
  isClosed_lowerOptSet := by
    rw [lowerOptSet_erratum2]
    have heq : {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ x 1 = 0} =
        ({x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} ∩ {x : EuclideanSpace ℝ (Fin 2) | x 0 ≤ 1}) ∩
          {x : EuclideanSpace ℝ (Fin 2) | x 1 = 0} := by ext x; simp [and_assoc]
    rw [heq]
    exact ((isClosed_coord_Ici 0 0).inter (isClosed_coord_Iic 0 1)).inter (isClosed_coord_eq 1 0)
  bddBelow_f := bddBelow_erratum2F
  nonempty_bilevelOptSet := ⟨0, by rw [bilevelOptSet_erratum2]; simp⟩
  isClosed_bilevelOptSet := by rw [bilevelOptSet_erratum2]; exact isClosed_singleton

/-- Compactness condition holds for `(erratum2Set, erratum2F, erratum2G)`
since $X^* = \{0\}$. -/
theorem hasCompactOptimalSet_erratum2 : HasCompactOptimalSet erratum2Set erratum2F erratum2G := by
  rw [hasCompactOptimalSet_def, bilevelOptSet_erratum2]; exact isCompact_singleton

private lemma mkVec2_inv_mem_erratum2Set {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (t : ℕ) :
    mkVec2 a (1 / ((t : ℝ) + 1)) ∈ erratum2Set := by
  have ht : 0 < (t : ℝ) + 1 := by positivity
  rw [mem_erratum2Set_iff]; simp only [mkVec2_zero, mkVec2_one]
  exact ⟨ha0, ha1, one_div_nonneg.mpr ht.le, div_le_one_of_le₀ (by linarith) ht.le⟩

private lemma lagrangeDualFn_erratum2_eq_zero {lam : ℝ} (hlam : 0 ≤ lam) :
    lagrangeDualFn erratum2Set erratum2F erratum2G lam = 0 := by
  refine le_antisymm ?_ ?_
  · have hlim : Filter.Tendsto (fun t : ℕ ↦ ((lam * (1 / ((t : ℝ) + 1)) : ℝ) : EReal))
        atTop (nhds (0 : EReal)) := EReal.tendsto_coe.mpr (by
      simpa using tendsto_const_nhds.mul tendsto_one_div_nat_add_one)
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim (Eventually.of_forall fun t ↦ ?_)
    have ht : 0 < (t : ℝ) + 1 := by positivity
    have heval : erratum2F (mkVec2 0 (1 / ((t : ℝ) + 1))) +
        lam * (erratum2G (mkVec2 0 (1 / ((t : ℝ) + 1))) - lowerOptVal erratum2Set erratum2G) =
        lam * (1 / ((t : ℝ) + 1)) := by
      rw [lowerOptVal_erratum2]
      simp only [erratum2F_apply, erratum2G_apply, mkVec2_zero, mkVec2_one,
        ite_eq_right_iff.mpr (fun h ↦ (one_div_ne_zero ht.ne' h).elim), zero_add, sub_zero]
    exact (lagrangeDualFn_le_eval (f := erratum2F) (g := erratum2G) lam
      (mkVec2_inv_mem_erratum2Set le_rfl zero_le_one t)).trans_eq (congrArg Real.toEReal heval)
  · rw [lagrangeDualFn_def]; refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩; rw [lowerOptVal_erratum2, EReal.coe_nonneg]
    have hx0 : 0 ≤ x 0 := (mem_erratum2Set_iff.mp hx).1
    have hx1 : 0 ≤ x 1 := (mem_erratum2Set_iff.mp hx).2.2.1
    have hif : 0 ≤ if x 1 = 0 then (1 : ℝ) else 0 := by split_ifs <;> norm_num
    simp only [erratum2F_apply, erratum2G_apply, sub_zero]; nlinarith

private lemma lagrangeDualVal_erratum2 : lagrangeDualVal erratum2Set erratum2F erratum2G = 0 := by
  rw [lagrangeDualVal_def]
  refine le_antisymm (sSup_le ?_) (le_sSup ⟨0, le_rfl, lagrangeDualFn_erratum2_eq_zero le_rfl⟩)
  rintro _ ⟨lam, hlam, rfl⟩; exact (lagrangeDualFn_erratum2_eq_zero hlam).le

/-- Strong duality fails for `(erratum2Set, erratum2F, erratum2G)`:
$d^* = 0 < 1 = f^*$. -/
theorem not_hasStrongDuality_erratum2 : ¬ HasStrongDuality erratum2Set erratum2F erratum2G := by
  rw [hasStrongDuality_def, lagrangeDualVal_erratum2, bilevelOptVal_erratum2]; norm_num

/-- Counterexample to `\label{prop:compact-equivalence}` (`main.tex:269-288`):
`IsBilevelSolvable` and `HasCompactOptimalSet` hold on `(erratum2Set, erratum2F, erratum2G)`,
yet `HasStrongDuality` fails and $y_t = (1, 1/(t+1))$ satisfies `IsWeakAsymptoticSeq` with no
subsequence converging to $X^* = \{0\}$ (so strong generalized LP well-posedness fails). -/
theorem erratum_prop_compact_equivalence_counterexample :
    IsBilevelSolvable erratum2Set erratum2F erratum2G ∧
      HasCompactOptimalSet erratum2Set erratum2F erratum2G ∧
      ¬ HasStrongDuality erratum2Set erratum2F erratum2G ∧
      ∃ x : ℕ → EuclideanSpace ℝ (Fin 2),
        IsWeakAsymptoticSeq erratum2Set erratum2F erratum2G x ∧
        ¬ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ xBar ∈ bilevelOptSet erratum2Set erratum2F erratum2G,
          Filter.Tendsto (x ∘ φ) atTop (nhds xBar) := by
  refine ⟨isBilevelSolvable_erratum2, hasCompactOptimalSet_erratum2, not_hasStrongDuality_erratum2,
    fun t ↦ mkVec2 1 (1 / ((t : ℝ) + 1)), isWeakAsymptoticSeq_of_isStrongAsymptoticSeq ?_, ?_⟩
  · rw [isStrongAsymptoticSeq_def, bilevelOptVal_erratum2, lowerOptVal_erratum2]
    refine ⟨fun t ↦ mkVec2_inv_mem_erratum2Set zero_le_one le_rfl t, ?_,
      by simpa using tendsto_one_div_nat_add_one⟩
    have hconst : (fun t : ℕ ↦ erratum2F (mkVec2 1 (1 / ((t : ℝ) + 1)))) = fun _ ↦ (1 : ℝ) := by
      ext t; have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      simp only [erratum2F_apply, mkVec2_zero, mkVec2_one,
        ite_eq_right_iff.mpr (fun h ↦ (one_div_ne_zero ht.ne' h).elim), add_zero]
    rw [hconst]; exact tendsto_const_nhds
  · rintro ⟨φ, _, xBar, hxBar, hconv⟩
    rw [bilevelOptSet_erratum2, Set.mem_singleton_iff] at hxBar; subst hxBar
    have hcoord := (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hconv
    simp only [Function.comp_def, mkVec2_zero, PiLp.zero_apply] at hcoord
    exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hcoord)

/-- Direct refutation of strong generalized LP well-posedness for
`(erratum2Set, erratum2F, erratum2G)`. -/
theorem not_isStrongGeneralizedLPWellPosed_erratum2 :
    ¬ IsStrongGeneralizedLPWellPosed erratum2Set erratum2F erratum2G := by
  rw [isStrongGeneralizedLPWellPosed_def]
  intro hwp
  rcases erratum_prop_compact_equivalence_counterexample with ⟨_, _, _, x, hx, hno⟩
  exact hno (hwp x hx)

/-- Direct refutation of generalized LP well-posedness for
`(erratum2Set, erratum2F, erratum2G)`. -/
theorem not_isGeneralizedLPWellPosed_erratum2 :
    ¬ IsGeneralizedLPWellPosed erratum2Set erratum2F erratum2G := by
  rw [isGeneralizedLPWellPosed_def]
  intro hwp
  have hstrong : IsStrongAsymptoticSeq erratum2Set erratum2F erratum2G
      (fun t ↦ mkVec2 1 (1 / ((t : ℝ) + 1))) := by
    rw [isStrongAsymptoticSeq_def, bilevelOptVal_erratum2, lowerOptVal_erratum2]
    refine ⟨fun t ↦ mkVec2_inv_mem_erratum2Set zero_le_one le_rfl t, ?_,
      by simpa using tendsto_one_div_nat_add_one⟩
    have hconst :
        (fun t : ℕ ↦ erratum2F (mkVec2 1 (1 / ((t : ℝ) + 1)))) = fun _ ↦ (1 : ℝ) := by
      ext t; have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      simp only [erratum2F_apply, mkVec2_zero, mkVec2_one,
        ite_eq_right_iff.mpr (fun h ↦ (one_div_ne_zero ht.ne' h).elim), add_zero]
    rw [hconst]; exact tendsto_const_nhds
  rcases hwp _ hstrong with ⟨φ, _, xBar, hxBar, hconv⟩
  rw [bilevelOptSet_erratum2, Set.mem_singleton_iff] at hxBar; subst hxBar
  have hcoord :=
    (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).continuousAt.tendsto.comp hconv
  simp only [Function.comp_def, mkVec2_zero, PiLp.zero_apply] at hcoord
  exact one_ne_zero (tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hcoord)

end Counterexample2

end Papers.arxiv_2509_18304
