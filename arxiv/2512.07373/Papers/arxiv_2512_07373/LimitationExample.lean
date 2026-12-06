module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L.
   Telek, "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.CopositivityExamples

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computational Limitations on Non-Isolated Singular Zeros

Formalization of Example 4.1 (`main.tex:2000-2007`) and Remark 4.2 (`main.tex:2010-2012`) from
Feliu, Ferrer, and Telek (`arXiv:2512.07373v3`, `main.tex`, updated 2026-07-07),
proved completely under standard Lean axioms:

- **Example 4.1 (`main.tex:2000-2007`)**: $f = (x_1 - 2)^2 + (x_2 - 2)^2 - 1$,
  $g = f^2 - 0.001 (56 x_1 + 56 x_2 + 8 x_1 x_2^2 + 8 x_1^2 x_2 + 8 x_1^3 + 8 x_2^3)$, and its
  Viro family $g_t$ (`limitationBaseLaurent`, `limitationSqLaurent`, `limitationLaurent`,
  `limitationViroLaurent`): circle homeomorphism $V_{>0}(f) \simeq_t S^1$, infinite positive
  singular locus $V_{>0}(f) \subseteq \mathrm{Sing}_{>0}(f^2)$, exact specialization
  $g_{1000/1001} = f^2$, membership $1000/1001 \in T \cap S_{\mathrm{faces}}$ with
  $1000/1001 < 1$, strict negativity of $g$ on $V_{>0}(f)$, and $\neg \mathrm{IsCopositive}(g)$.
- **Remark 4.2 (`main.tex:2010-2012`)**: `rmk_wrong_conclusion` and
  `rmk_wrong_conclusion_interior` show that any subset $S' \subseteq S$ (resp. $T' \subseteq T$)
  whose minimum $t_{\mathrm{comp}}$ satisfies $t_{\mathrm{comp}} < 1$ certifies
  $t_* \le t_{\mathrm{comp}} < 1$ and non-copositivity, so false copositivity conclusions can only
  arise when $1 \le t_{\mathrm{comp}}$.

## Formalization notes

- On `main.tex:2005`, the text states that $g$ satisfies the assumptions of Corollary 2.10
  (`main.tex:756-764`, which requires
  $\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$). While
  $\mathcal{A}_- \subseteq \mathrm{conv}(\mathcal{A}_+)$ and
  $\mathrm{vertices}(\mathrm{conv}(\mathcal{A})) \subseteq \mathcal{A}_+$ (`limitation_hypotheses`),
  the four negative exponents $\{(1,0), (3,0), (0,1), (0,3)\}$ lie on the boundary edges of
  $\mathrm{conv}(\mathcal{A}_+)$ (`limitationNegSupport_boundary_not_mem_interior`), placing $g$
  in the boundary regime of Theorem 2.9 (`allFaces_copositivity_criterion` /
  `thm_criterion_copositivity_laurent`) rather than literal Corollary 2.10. Theorem 2.9 still
  applies unconditionally and yields $1000 / 1001 \in S$ and $\neg \mathrm{IsCopositive}(g)$.
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### 1. Example 4.1: Polynomials, signed support, and Viro family -/

section LimitationExample

/-- Base polynomial $f = (x_1 - 2)^2 + (x_2 - 2)^2 - 1 = 7 - 4 x_1 - 4 x_2 + x_1^2 + x_2^2$
of Example 4.1 (`main.tex:2001`). -/
noncomputable def limitationBaseLaurent : LaurentPoly 2 ℝ :=
  AddMonoidAlgebra.single ![0, 0] 7 - AddMonoidAlgebra.single ![1, 0] 4 -
    AddMonoidAlgebra.single ![0, 1] 4 + AddMonoidAlgebra.single ![2, 0] 1 +
    AddMonoidAlgebra.single ![0, 2] 1

theorem limitationBaseLaurent_def :
    limitationBaseLaurent = AddMonoidAlgebra.single ![0, 0] 7 - AddMonoidAlgebra.single ![1, 0] 4 -
      AddMonoidAlgebra.single ![0, 1] 4 + AddMonoidAlgebra.single ![2, 0] 1 +
      AddMonoidAlgebra.single ![0, 2] 1 := by rfl

/-- Square polynomial $f^2$ of Example 4.1 (`main.tex:2001`). -/
noncomputable def limitationSqLaurent : LaurentPoly 2 ℝ := limitationBaseLaurent ^ 2

theorem limitationSqLaurent_def : limitationSqLaurent = limitationBaseLaurent ^ 2 := by rfl

/-- Perturbation polynomial $56 x_1 + 56 x_2 + 8 x_1 x_2^2 + 8 x_1^2 x_2 + 8 x_1^3 + 8 x_2^3$
subtracted with factor $0.001$ in Example 4.1 (`main.tex:2001`). -/
noncomputable def limitationPerturbLaurent : LaurentPoly 2 ℝ :=
  AddMonoidAlgebra.single ![1, 0] 56 + AddMonoidAlgebra.single ![0, 1] 56 +
    AddMonoidAlgebra.single ![1, 2] 8 + AddMonoidAlgebra.single ![2, 1] 8 +
    AddMonoidAlgebra.single ![3, 0] 8 + AddMonoidAlgebra.single ![0, 3] 8

theorem limitationPerturbLaurent_def :
    limitationPerturbLaurent = AddMonoidAlgebra.single ![1, 0] 56 +
      AddMonoidAlgebra.single ![0, 1] 56 + AddMonoidAlgebra.single ![1, 2] 8 +
      AddMonoidAlgebra.single ![2, 1] 8 + AddMonoidAlgebra.single ![3, 0] 8 +
      AddMonoidAlgebra.single ![0, 3] 8 := by rfl

/-- Target non-copositive polynomial
$g = f^2 - 0.001 (56 x_1 + 56 x_2 + 8 x_1 x_2^2 + 8 x_1^2 x_2 + 8 x_1^3 + 8 x_2^3)$
of Example 4.1 (`main.tex:2001`). -/
noncomputable def limitationLaurent : LaurentPoly 2 ℝ :=
  limitationSqLaurent - (1 / 1000 : ℝ) • limitationPerturbLaurent

theorem limitationLaurent_def :
    limitationLaurent = limitationSqLaurent - (1 / 1000 : ℝ) • limitationPerturbLaurent := by rfl

/-- Viro polynomial family
$g_t = 49 - 56(1+0.001)t x_1 - 56(1+0.001)t x_2 + 32 x_1 x_2 - 8(1+0.001)t x_1 x_2^2 -
8(1+0.001)t x_1^2 x_2 + 2 x_1^2 x_2^2 + 30 x_1^2 - 8(1+0.001)t x_1^3 + x_1^4 + 30 x_2^2 -
8(1+0.001)t x_2^3 + x_2^4$ (`main.tex:2003-2004`). -/
noncomputable def limitationViroLaurent (t : ℝ) : LaurentPoly 2 ℝ :=
  AddMonoidAlgebra.single ![0, 0] 49 -
    AddMonoidAlgebra.single ![1, 0] (56 * (1 + 1 / 1000) * t) -
    AddMonoidAlgebra.single ![0, 1] (56 * (1 + 1 / 1000) * t) +
    AddMonoidAlgebra.single ![1, 1] 32 -
    AddMonoidAlgebra.single ![1, 2] (8 * (1 + 1 / 1000) * t) -
    AddMonoidAlgebra.single ![2, 1] (8 * (1 + 1 / 1000) * t) +
    AddMonoidAlgebra.single ![2, 2] 2 +
    AddMonoidAlgebra.single ![2, 0] 30 -
    AddMonoidAlgebra.single ![3, 0] (8 * (1 + 1 / 1000) * t) +
    AddMonoidAlgebra.single ![4, 0] 1 +
    AddMonoidAlgebra.single ![0, 2] 30 -
    AddMonoidAlgebra.single ![0, 3] (8 * (1 + 1 / 1000) * t) +
    AddMonoidAlgebra.single ![0, 4] 1

theorem limitationViroLaurent_def (t : ℝ) : limitationViroLaurent t =
    AddMonoidAlgebra.single ![0, 0] 49 -
      AddMonoidAlgebra.single ![1, 0] (56 * (1 + 1 / 1000) * t) -
      AddMonoidAlgebra.single ![0, 1] (56 * (1 + 1 / 1000) * t) +
      AddMonoidAlgebra.single ![1, 1] 32 -
      AddMonoidAlgebra.single ![1, 2] (8 * (1 + 1 / 1000) * t) -
      AddMonoidAlgebra.single ![2, 1] (8 * (1 + 1 / 1000) * t) +
      AddMonoidAlgebra.single ![2, 2] 2 +
      AddMonoidAlgebra.single ![2, 0] 30 -
      AddMonoidAlgebra.single ![3, 0] (8 * (1 + 1 / 1000) * t) +
      AddMonoidAlgebra.single ![4, 0] 1 +
      AddMonoidAlgebra.single ![0, 2] 30 -
      AddMonoidAlgebra.single ![0, 3] (8 * (1 + 1 / 1000) * t) +
      AddMonoidAlgebra.single ![0, 4] 1 := by rfl

/-- Positive integer exponent support
$\mathcal{A}_+(g) = \{(0,0), (1,1), (2,0), (0,2), (2,2), (4,0), (0,4)\}$. -/
def limitationPosSupport : Finset (Fin 2 → ℤ) :=
  {![0, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 2], ![4, 0], ![0, 4]}

theorem limitationPosSupport_def : limitationPosSupport =
    {![0, 0], ![1, 1], ![2, 0], ![0, 2], ![2, 2], ![4, 0], ![0, 4]} := by rfl

/-- Negative integer exponent support
$\mathcal{A}_-(g) = \{(1,0), (0,1), (1,2), (2,1), (3,0), (0,3)\}$. -/
def limitationNegSupport : Finset (Fin 2 → ℤ) :=
  {![1, 0], ![0, 1], ![1, 2], ![2, 1], ![3, 0], ![0, 3]}

theorem limitationNegSupport_def : limitationNegSupport =
    {![1, 0], ![0, 1], ![1, 2], ![2, 1], ![3, 0], ![0, 3]} := by rfl

/-- The positive and negative integer exponent supports `limitationPosSupport` and
`limitationNegSupport` are disjoint. -/
theorem disjoint_limitationSupports : Disjoint limitationPosSupport limitationNegSupport := by
  rw [limitationNegSupport_def, limitationPosSupport_def, Finset.disjoint_right]
  intro a ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Nonsigned coefficient vector of $g$ on `limitationPosSupport ∪ limitationNegSupport`. -/
noncomputable def limitationCoeff : ↑(limitationPosSupport ∪ limitationNegSupport) → ℝ := fun a ↦
  if a.1 = ![0, 0] then 49
  else if a.1 = ![1, 1] then 32
  else if a.1 = ![2, 0] ∨ a.1 = ![0, 2] then 30
  else if a.1 = ![2, 2] then 2
  else if a.1 = ![4, 0] ∨ a.1 = ![0, 4] then 1
  else if a.1 = ![1, 0] ∨ a.1 = ![0, 1] then 56 * (1 + 1 / 1000)
  else 8 * (1 + 1 / 1000)

theorem limitationCoeff_def : limitationCoeff =
    fun a : ↑(limitationPosSupport ∪ limitationNegSupport) ↦
      if a.1 = ![0, 0] then 49
      else if a.1 = ![1, 1] then 32
      else if a.1 = ![2, 0] ∨ a.1 = ![0, 2] then 30
      else if a.1 = ![2, 2] then 2
      else if a.1 = ![4, 0] ∨ a.1 = ![0, 4] then 1
      else if a.1 = ![1, 0] ∨ a.1 = ![0, 1] then 56 * (1 + 1 / 1000)
      else 8 * (1 + 1 / 1000) := by rfl

/-- All entries of `limitationCoeff` are strictly positive, so `limitationCoeff` belongs to
`posCoeffOrthant ↑(limitationPosSupport ∪ limitationNegSupport)`. -/
theorem limitationCoeff_mem_posCoeffOrthant :
    limitationCoeff ∈ posCoeffOrthant ↑(limitationPosSupport ∪ limitationNegSupport) := by
  rw [mem_posCoeffOrthant_iff]; intro a; dsimp [limitationCoeff]; split_ifs <;> norm_num

private lemma monomialRpow_cast2 (a b : ℤ) (x : Fin 2 → ℝ) :
    Signomial.monomialRpow (castExp ![a, b]) x = x 0 ^ a * x 1 ^ b := by
  rw [Signomial.monomialRpow_def, Fin.prod_univ_two]; simp [Real.rpow_intCast]

private lemma evalLaurent_sub {n : ℕ} (p q : LaurentPoly n ℝ) (x : Fin n → ℝ) :
    evalLaurent (p - q) x = evalLaurent p x - evalLaurent q x := by
  rw [← evalSignomial_laurentToSignomial, map_sub, evalSignomial_sub,
    evalSignomial_laurentToSignomial, evalSignomial_laurentToSignomial]

private lemma evalLaurent_smul {n : ℕ} (r : ℝ) (p : LaurentPoly n ℝ) (x : Fin n → ℝ) :
    evalLaurent (r • p) x = r * evalLaurent p x := by
  rw [← evalSignomial_laurentToSignomial, map_smul, evalSignomial_smul,
    evalSignomial_laurentToSignomial]

@[simp] theorem evalLaurent_limitationBaseLaurent {x : Fin 2 → ℝ} :
    evalLaurent limitationBaseLaurent x = (x 0 - 2) ^ 2 + (x 1 - 2) ^ 2 - 1 := by
  rw [limitationBaseLaurent_def]
  simp only [sub_eq_add_neg, ← AddMonoidAlgebra.single_neg]
  iterate 4 rw [evalLaurent_add]
  simp only [← evalSignomial_laurentToSignomial, laurentToSignomial_single, evalSignomial_single,
    monomialRpow_cast2]
  norm_num; ring

@[simp] theorem evalLaurent_limitationSqLaurent {x : Fin 2 → ℝ}
    (hx : x ∈ Signomial.posOrthant 2) :
    evalLaurent limitationSqLaurent x = ((x 0 - 2) ^ 2 + (x 1 - 2) ^ 2 - 1) ^ 2 := by
  rw [limitationSqLaurent_def, evalLaurent_pow _ 2 hx, evalLaurent_limitationBaseLaurent]

@[simp] theorem evalLaurent_limitationPerturbLaurent {x : Fin 2 → ℝ} :
    evalLaurent limitationPerturbLaurent x =
      56 * x 0 + 56 * x 1 + 8 * x 0 * x 1 ^ 2 + 8 * x 0 ^ 2 * x 1 +
        8 * x 0 ^ 3 + 8 * x 1 ^ 3 := by
  rw [limitationPerturbLaurent_def]
  iterate 5 rw [evalLaurent_add]
  simp only [← evalSignomial_laurentToSignomial, laurentToSignomial_single, evalSignomial_single,
    monomialRpow_cast2]
  norm_num; ring

@[simp] theorem evalLaurent_limitationLaurent {x : Fin 2 → ℝ}
    (hx : x ∈ Signomial.posOrthant 2) :
    evalLaurent limitationLaurent x =
      ((x 0 - 2) ^ 2 + (x 1 - 2) ^ 2 - 1) ^ 2 -
        (1 / 1000 : ℝ) *
          (56 * x 0 + 56 * x 1 + 8 * x 0 * x 1 ^ 2 + 8 * x 0 ^ 2 * x 1 +
            8 * x 0 ^ 3 + 8 * x 1 ^ 3) := by
  rw [limitationLaurent_def, evalLaurent_sub, evalLaurent_smul, evalLaurent_limitationSqLaurent hx,
    evalLaurent_limitationPerturbLaurent]

@[simp] theorem evalLaurent_limitationViroLaurent (t : ℝ) {x : Fin 2 → ℝ} :
    evalLaurent (limitationViroLaurent t) x =
      49 - 56 * (1 + 1 / 1000) * t * x 0 - 56 * (1 + 1 / 1000) * t * x 1 + 32 * x 0 * x 1 -
        8 * (1 + 1 / 1000) * t * x 0 * x 1 ^ 2 - 8 * (1 + 1 / 1000) * t * x 0 ^ 2 * x 1 +
        2 * x 0 ^ 2 * x 1 ^ 2 + 30 * x 0 ^ 2 - 8 * (1 + 1 / 1000) * t * x 0 ^ 3 + x 0 ^ 4 +
        30 * x 1 ^ 2 - 8 * (1 + 1 / 1000) * t * x 1 ^ 3 + x 1 ^ 4 := by
  rw [limitationViroLaurent_def]
  simp only [sub_eq_add_neg, ← AddMonoidAlgebra.single_neg]
  iterate 12 rw [evalLaurent_add]
  simp only [← evalSignomial_laurentToSignomial, laurentToSignomial_single, evalSignomial_single,
    monomialRpow_cast2]
  norm_num; ring

@[simp] theorem viroLaurent_limitationCoeff (t : ℝ) :
    viroLaurent limitationPosSupport limitationNegSupport limitationCoeff
        (unitNegHeight limitationPosSupport limitationNegSupport) t =
      limitationViroLaurent t := by
  rw [viroLaurent_def, laurentOfNonsigned_def, limitationViroLaurent_def]
  simp only [sub_eq_add_neg, ← AddMonoidAlgebra.single_neg]
  let g : (Fin 2 → ℤ) → LaurentPoly 2 ℝ := fun a ↦ AddMonoidAlgebra.single a
    ((if a ∈ limitationPosSupport then (1 : ℝ) else -1) *
      ((if a = ![0, 0] then (49 : ℝ)
        else if a = ![1, 1] then 32
        else if a = ![2, 0] ∨ a = ![0, 2] then 30
        else if a = ![2, 2] then 2
        else if a = ![4, 0] ∨ a = ![0, 4] then 1
        else if a = ![1, 0] ∨ a = ![0, 1] then 56 * (1 + 1 / 1000)
        else 8 * (1 + 1 / 1000)) *
      t ^ (if a ∈ limitationNegSupport then (1 : ℝ) else 0)))
  have hcoe : (∑ a : ↑(limitationPosSupport ∪ limitationNegSupport),
      AddMonoidAlgebra.single a.1 ((if a.1 ∈ limitationPosSupport then (1 : ℝ) else -1) *
        viroCoeff limitationCoeff
          (unitNegHeight limitationPosSupport limitationNegSupport) t a)) =
      ∑ a ∈ limitationPosSupport ∪ limitationNegSupport, g a := by
    rw [← Finset.sum_attach (limitationPosSupport ∪ limitationNegSupport) g]
    exact Finset.sum_congr rfl fun a _ ↦ by
      simp [g, viroCoeff_apply, unitNegHeight_def, limitationCoeff_def]
  rw [hcoe, Finset.sum_union disjoint_limitationSupports, limitationPosSupport_def,
    limitationNegSupport_def]
  iterate 6 rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  iterate 5 rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  have hmP (a : Fin 2 → ℤ) : (a ∈ limitationPosSupport ↔ a ∈ ({![0, 0], ![1, 1], ![2, 0],
      ![0, 2], ![2, 2], ![4, 0], ![0, 4]} : Finset _)) := by rw [limitationPosSupport_def]
  have hmN (a : Fin 2 → ℤ) : (a ∈ limitationNegSupport ↔ a ∈ ({![1, 0], ![0, 1], ![1, 2],
      ![2, 1], ![3, 0], ![0, 3]} : Finset _)) := by rw [limitationNegSupport_def]
  simp only [g, hmP, hmN, Finset.mem_insert, Finset.mem_singleton]
  norm_num [one_mul, neg_one_mul, Real.rpow_zero, Real.rpow_one]
  abel

@[simp] theorem limitationViroLaurent_one_eq : limitationViroLaurent 1 = limitationLaurent := by
  refine laurentToSignomial_injective 2 (evalSignomial_eq_on_posOrthant_iff.mp fun x hx ↦ ?_)
  rw [evalSignomial_laurentToSignomial, evalSignomial_laurentToSignomial,
    evalLaurent_limitationViroLaurent 1, evalLaurent_limitationLaurent hx]
  ring

@[simp] theorem laurentOfNonsigned_limitationCoeff :
    laurentOfNonsigned limitationPosSupport limitationNegSupport limitationCoeff =
      limitationLaurent := by
  have h := viroLaurent_limitationCoeff 1
  rw [viroLaurent_one] at h
  exact h.trans limitationViroLaurent_one_eq

/-- Exact specialization $g_{1000 / 1001} = f^2$ (`main.tex:2005`), proved under standard Lean
axioms. -/
@[simp] theorem limitationViroLaurent_t0_eq :
    limitationViroLaurent (1000 / 1001) = limitationSqLaurent := by
  refine laurentToSignomial_injective 2 (evalSignomial_eq_on_posOrthant_iff.mp fun x hx ↦ ?_)
  rw [evalSignomial_laurentToSignomial, evalSignomial_laurentToSignomial,
    evalLaurent_limitationViroLaurent (1000 / 1001), evalLaurent_limitationSqLaurent hx]
  ring

/-! ### 2. Circle zero locus of $f$ and positive singular locus of $f^2$ -/

/-- Sign-changing witness for `limitationBaseLaurent`: $f(4, 2) = 3 > 0$, $f(2, 2) = -1 < 0$,
and $(3, 2) \in V_{>0}(f)$ (`main.tex:2001`), proved under standard Lean axioms. -/
theorem limitationBaseLaurent_pos_and_neg :
    ((![4, 2] : Fin 2 → ℝ) ∈ Signomial.posOrthant 2 ∧
      0 < evalLaurent limitationBaseLaurent ![4, 2]) ∧
    ((![2, 2] : Fin 2 → ℝ) ∈ Signomial.posOrthant 2 ∧
      evalLaurent limitationBaseLaurent ![2, 2] < 0) ∧
    (![3, 2] : Fin 2 → ℝ) ∈ posZeroSet (laurentToSignomial limitationBaseLaurent) := by
  have h42 : (![4, 2] : Fin 2 → ℝ) ∈ Signomial.posOrthant 2 :=
    Signomial.mem_posOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have h22 : (![2, 2] : Fin 2 → ℝ) ∈ Signomial.posOrthant 2 :=
    Signomial.mem_posOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have h32 : (![3, 2] : Fin 2 → ℝ) ∈ Signomial.posOrthant 2 :=
    Signomial.mem_posOrthant_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  refine ⟨⟨h42, by rw [evalLaurent_limitationBaseLaurent]; norm_num⟩,
    ⟨h22, by rw [evalLaurent_limitationBaseLaurent]; norm_num⟩,
    mem_posZeroSet_iff.mpr ⟨h32, ?_⟩⟩
  rw [evalSignomial_laurentToSignomial, evalLaurent_limitationBaseLaurent]; norm_num

/-- **Circle homeomorphism of $V_{>0}(f)$** (`main.tex:2001`): the positive zero locus of
$f = (x_1 - 2)^2 + (x_2 - 2)^2 - 1$ is the circle of radius $1$ centered at $(2, 2)$ inside
$\mathbb{R}^2_{>0}$ and is homeomorphic to `Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1`,
proved under standard Lean axioms. -/
theorem nonempty_homeomorph_posZeroSet_limitationBase_sphere :
    Nonempty (posZeroSet (laurentToSignomial limitationBaseLaurent) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  let S1 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  let V := posZeroSet (laurentToSignomial limitationBaseLaurent)
  let toFun : V → S1 := fun x ↦ ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![x.1 0 - 2, x.1 1 - 2], by
    have hx := mem_posZeroSet_iff.mp x.2
    have hev := hx.2
    rw [evalSignomial_laurentToSignomial, evalLaurent_limitationBaseLaurent] at hev
    dsimp only [S1]
    rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
    simp only [Fin.sum_univ_two]
    change (x.1 0 - 2) ^ 2 + (x.1 1 - 2) ^ 2 = 1 ^ 2
    linarith⟩
  let invFun : S1 → V := fun θ ↦
    ⟨![(EuclideanSpace.equiv (Fin 2) ℝ θ.1) 0 + 2,
      (EuclideanSpace.equiv (Fin 2) ℝ θ.1) 1 + 2], by
      have hsq : (EuclideanSpace.equiv (Fin 2) ℝ θ.1) 0 ^ 2 +
          (EuclideanSpace.equiv (Fin 2) ℝ θ.1) 1 ^ 2 = 1 := by
        have hθ := (EuclideanSpace.sphere_zero_eq (n := Fin 2) 1 zero_le_one).subset θ.2
        simpa [Fin.sum_univ_two] using hθ
      have h0 : 0 < (EuclideanSpace.equiv (Fin 2) ℝ θ.1) 0 + 2 := by
        nlinarith [sq_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ θ.1) 1)]
      have h1 : 0 < (EuclideanSpace.equiv (Fin 2) ℝ θ.1) 1 + 2 := by
        nlinarith [sq_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ θ.1) 0)]
      have hx_orth : ![((EuclideanSpace.equiv (Fin 2) ℝ) θ.1) 0 + 2,
          ((EuclideanSpace.equiv (Fin 2) ℝ) θ.1) 1 + 2] ∈ Signomial.posOrthant 2 :=
        Signomial.mem_posOrthant_iff.mpr fun i ↦ by fin_cases i <;> [exact h0; exact h1]
      refine mem_posZeroSet_iff.mpr ⟨hx_orth, ?_⟩
      rw [evalSignomial_laurentToSignomial, evalLaurent_limitationBaseLaurent]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith⟩
  have hleft : Function.LeftInverse invFun toFun := fun x ↦ by
    apply Subtype.ext; ext i; dsimp only [toFun, invFun]
    rw [(EuclideanSpace.equiv (Fin 2) ℝ).apply_symm_apply]
    fin_cases i <;> simp
  have hright : Function.RightInverse invFun toFun := fun θ ↦ by
    apply Subtype.ext; apply (EuclideanSpace.equiv (Fin 2) ℝ).injective
    ext i; dsimp only [toFun, invFun]
    rw [(EuclideanSpace.equiv (Fin 2) ℝ).apply_symm_apply]
    fin_cases i <;> simp
  have hcont_to : Continuous toFun := Continuous.subtype_mk
    ((EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact ((continuous_apply 0).comp continuous_subtype_val).sub continuous_const
      · exact ((continuous_apply 1).comp continuous_subtype_val).sub continuous_const)) _
  have hcont_inv : Continuous invFun := Continuous.subtype_mk (continuous_pi fun i ↦ by
    fin_cases i
    · exact ((continuous_apply 0).comp
        ((EuclideanSpace.equiv (Fin 2) ℝ).continuous.comp continuous_subtype_val)).add
        continuous_const
    · exact ((continuous_apply 1).comp
        ((EuclideanSpace.equiv (Fin 2) ℝ).continuous.comp continuous_subtype_val)).add
        continuous_const) _
  exact ⟨⟨⟨toFun, invFun, hleft, hright⟩, hcont_to, hcont_inv⟩⟩

/-- $V_{>0}(f)$ is nonempty and infinite (`main.tex:2001`), proved under standard Lean axioms. -/
theorem nonempty_and_infinite_posZeroSet_limitationBase :
    (posZeroSet (laurentToSignomial limitationBaseLaurent)).Nonempty ∧
      (posZeroSet (laurentToSignomial limitationBaseLaurent)).Infinite := by
  obtain ⟨e⟩ := nonempty_homeomorph_posZeroSet_limitationBase_sphere
  let pt : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0], by
      rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]; simp [Fin.sum_univ_two]⟩
  let φ : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := fun α ↦
    ⟨(EuclideanSpace.equiv (Fin 2) ℝ).symm ![Real.cos α, Real.sin α], by
      rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one]
      simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq α]⟩
  have hinj : Set.InjOn φ (Set.Icc 0 Real.pi) := fun α hα β hβ heq ↦
    Real.injOn_cos hα hβ (by simpa [φ] using congrArg (fun p ↦ p.1 0) heq)
  have hinf_sphere : Infinite (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    Set.infinite_univ_iff.mp
      (((Set.Icc_infinite Real.pi_pos).image hinj).mono fun _ _ ↦ Set.mem_univ _)
  exact ⟨⟨(e.symm pt).1, (e.symm pt).2⟩,
    Set.infinite_coe_iff.mp (e.toEquiv.infinite_iff.mpr hinf_sphere)⟩

/-- Every $x \in V_{>0}(f)$ is a positive singular zero of $f^2$, i.e.
$V_{>0}(f) \subseteq \mathrm{Sing}_{>0}(f^2)$ (`main.tex:2001`), proved under standard Lean
axioms. -/
theorem posZeroSet_limitationBase_subset_posSingSet_limitationSq :
    posZeroSet (laurentToSignomial limitationBaseLaurent) ⊆
      posSingSet (laurentToSignomial limitationSqLaurent) := by
  intro x hx; rw [mem_posZeroSet_iff, evalSignomial_laurentToSignomial] at hx
  rw [mem_posSingSet_iff_fderiv_eq_zero, evalSignomial_laurentToSignomial,
    evalLaurent_limitationSqLaurent hx.1]
  have hf0 : (x 0 - 2) ^ 2 + (x 1 - 2) ^ 2 - 1 = 0 := by
    simpa using hx.2
  have hev0 : evalSignomial (laurentToSignomial limitationSqLaurent) x = 0 := by
    rw [evalSignomial_laurentToSignomial, evalLaurent_limitationSqLaurent hx.1, hf0]; norm_num
  refine ⟨hx.1, by simp [hf0], IsLocalMin.fderiv_eq_zero ?_⟩
  filter_upwards [(Signomial.isOpen_posOrthant 2).mem_nhds hx.1] with y hy
  rw [hev0, evalSignomial_laurentToSignomial, evalLaurent_limitationSqLaurent hy]
  exact sq_nonneg _

/-! ### 3. Polyhedral geometry, boundary note, $t_0 = 1000 / 1001 < 1$, and non-copositivity -/

private lemma affineIndependent_tri (p₀ p₁ p₂ : Fin 2 → ℝ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1) ≠ 0) :
    AffineIndependent ℝ (![p₀, p₁, p₂] : Fin 3 → Fin 2 → ℝ) := by
  rw [affineIndependent_iff]; intro s w hs hcomb i hi
  let p : Fin 3 → (Fin 2 → ℝ) := ![p₀, p₁, p₂]
  let u : Fin 3 → ℝ := fun k ↦ if k ∈ s then w k else 0
  have hus : u 0 + u 1 + u 2 = 0 := by
    have hsub : ∑ x : Fin 3, u x = ∑ x ∈ s, u x :=
      (Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ by simp [u, hx]).symm
    rw [Fin.sum_univ_three] at hsub
    have := hsub.trans ((Finset.sum_congr rfl fun x hx ↦ by simp [u, hx]).trans hs)
    linarith
  have hcoord (j : Fin 2) : u 0 * p₀ j + u 1 * p₁ j + u 2 * p₂ j = 0 := by
    have hcj := congrFun hcomb j; rw [Finset.sum_apply, Pi.zero_apply] at hcj
    have hsub : ∑ x : Fin 3, u x * p x j = ∑ x ∈ s, u x * p x j :=
      (Finset.sum_subset (Finset.subset_univ s) fun x _ hx ↦ by simp [u, hx]).symm
    have hfin : ∑ x ∈ s, u x * p x j = ∑ x ∈ s, (w x • p x) j :=
      Finset.sum_congr rfl fun x hx ↦ by simp [u, hx]
    rw [Fin.sum_univ_three] at hsub
    exact hsub.trans (hfin.trans hcj)
  have h1' : u 1 * (p₁ 0 - p₀ 0) + u 2 * (p₂ 0 - p₀ 0) = 0 := by
    linear_combination hcoord 0 - p₀ 0 * hus
  have h2' : u 1 * (p₁ 1 - p₀ 1) + u 2 * (p₂ 1 - p₀ 1) = 0 := by
    linear_combination hcoord 1 - p₀ 1 * hus
  have hu1 : u 1 = 0 := (mul_eq_zero.mp (show u 1 *
    ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1)) = 0 by
    linear_combination (p₂ 1 - p₀ 1) * h1' - (p₂ 0 - p₀ 0) * h2')).resolve_right hdet
  have hu2 : u 2 = 0 := (mul_eq_zero.mp (show u 2 *
    ((p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1)) = 0 by
    linear_combination (p₁ 0 - p₀ 0) * h2' - (p₁ 1 - p₀ 1) * h1')).resolve_right hdet
  have hu0 : u 0 = 0 := by linarith
  simpa [u, hi] using (by fin_cases i <;> [exact hu0; exact hu1; exact hu2] : u i = 0)

private lemma isFullDim_of_tri_subset (p₀ p₁ p₂ : Fin 2 → ℝ)
    (hdet : (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1) ≠ 0)
    {A : Finset (Fin 2 → ℝ)} (h0 : p₀ ∈ A) (h1 : p₁ ∈ A) (h2 : p₂ ∈ A) : IsFullDim A := by
  rw [isFullDim_iff, supportDim_eq_affineDim_coe, Convex.affineDim_def]
  have htop : vectorSpan ℝ (A : Set (Fin 2 → ℝ)) = ⊤ := by
    rw [eq_top_iff]; intro z _
    let det := (p₁ 0 - p₀ 0) * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * (p₁ 1 - p₀ 1)
    let c₁ := (z 0 * (p₂ 1 - p₀ 1) - (p₂ 0 - p₀ 0) * z 1) / det
    let c₂ := ((p₁ 0 - p₀ 0) * z 1 - z 0 * (p₁ 1 - p₀ 1)) / det
    have hz : z = c₁ • (p₁ -ᵥ p₀) + c₂ • (p₂ -ᵥ p₀) := by
      ext i; fin_cases i <;>
        (dsimp only [c₁, c₂]; simp only [Fin.zero_eta, Fin.mk_one, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, vsub_eq_sub, Pi.sub_apply]; field_simp [show det ≠ 0 from hdet]
         dsimp only [det]; ring)
    rw [hz]; exact (vectorSpan ℝ (A : Set (Fin 2 → ℝ))).add_mem
      ((vectorSpan ℝ _).smul_mem c₁ (vsub_mem_vectorSpan ℝ h1 h0))
      ((vectorSpan ℝ _).smul_mem c₂ (vsub_mem_vectorSpan ℝ h2 h0))
  rw [htop, finrank_top, Module.finrank_fin_fun]

private lemma intrinsicInterior_subset_interior_of_affineSpan_eq_top {n : ℕ} {P : Set (Fin n → ℝ)}
    (htop : affineSpan ℝ P = ⊤) : intrinsicInterior ℝ P ⊆ interior P := by
  rintro x hx
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.mp hx
  obtain ⟨U, hU_sub, hU_open, hyU⟩ := mem_interior.mp hy
  obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hU_open
  refine mem_interior.mpr ⟨V, fun z hz ↦ ?_, hV_open, hyU⟩
  exact hU_sub (show (⟨z, htop ▸ Set.mem_univ z⟩ : affineSpan ℝ P) ∈ (↑) ⁻¹' V from hz)

private lemma truncation_viroSignomial_supportHull_local {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c h : ↑(Apos ∪ Aneg) → ℝ) (t : ℝ) :
    truncation (viroSignomial Apos Aneg c h t) (supportHull (Apos ∪ Aneg)) =
      viroSignomial Apos Aneg c h t := by
  ext a; by_cases ha : a ∈ supportHull (Apos ∪ Aneg)
  · exact truncation_apply_of_mem _ ha
  · rw [truncation_apply_of_notMem _ ha, viroSignomial_def,
      signomialOfNonsigned_apply_of_notMem _ fun hm ↦ ha (subset_supportHull _ hm)]

private lemma limitation_hull_and_interior_points :
    supportHull (castSupport (limitationPosSupport ∪ limitationNegSupport)) =
        supportHull (castSupport limitationPosSupport) ∧
      castExp (![1, 2] : Fin 2 → ℤ) ∈
        interior (supportHull (castSupport limitationPosSupport)) ∧
      castExp (![2, 1] : Fin 2 → ℤ) ∈
        interior (supportHull (castSupport limitationPosSupport)) := by
  let v : Fin 3 → (Fin 2 → ℝ) := ![ ![0, 0], ![4, 0], ![0, 4] ]
  have hv_aff : AffineIndependent ℝ v := affineIndependent_tri ![0, 0] ![4, 0] ![0, 4] (by norm_num)
  have hv_mem (i : Fin 3) : v i ∈ (castSupport limitationPosSupport : Set (Fin 2 → ℝ)) := by
    fin_cases i
    · exact mem_castSupport_iff.mpr
        ⟨![0, 0], by simp [limitationPosSupport_def], by ext j; fin_cases j <;> simp [v]⟩
    · exact mem_castSupport_iff.mpr
        ⟨![4, 0], by simp [limitationPosSupport_def], by ext j; fin_cases j <;> simp [v]⟩
    · exact mem_castSupport_iff.mpr
        ⟨![0, 4], by simp [limitationPosSupport_def], by ext j; fin_cases j <;> simp [v]⟩
  have hcomb (a : Fin 2 → ℤ) (w₀ w₁ w₂ : ℝ) (hw : 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂)
      (hs : w₀ + w₁ + w₂ = 1) (hx : (a 0 : ℝ) = w₁ * 4) (hy : (a 1 : ℝ) = w₂ * 4) :
      castExp a ∈ supportHull (castSupport limitationPosSupport) := by
    rw [supportHull_def]; let w : Fin 3 → ℝ := ![w₀, w₁, w₂]
    have hsum : ∑ i : Fin 3, w i = 1 := by simpa [Fin.sum_univ_three, w, add_assoc] using hs
    have heq : castExp a = ∑ i : Fin 3, w i • v i := by
      ext j; fin_cases j
      · simpa [Fin.sum_univ_three, w, v, add_assoc] using hx
      · simpa [Fin.sum_univ_three, w, v, add_assoc] using hy
    rw [heq]; exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ by
      fin_cases i <;> [exact hw.1; exact hw.2.1; exact hw.2.2])
      hsum fun i _ ↦ subset_convexHull ℝ _ (hv_mem i)
  have hall_pos : (castSupport (limitationPosSupport ∪ limitationNegSupport) :
      Set (Fin 2 → ℝ)) ⊆ supportHull (castSupport limitationPosSupport) := by
    intro y hy; obtain ⟨a, ha, rfl⟩ := mem_castSupport_iff.mp hy
    simp only [Finset.mem_union, limitationPosSupport_def, limitationNegSupport_def,
      Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with (rfl | rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact hcomb _ 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hcomb _ (1/2) (1/4) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hcomb _ (1/2) (1/2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hcomb _ (1/2) 0 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hcomb _ 0 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hcomb _ 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hcomb _ 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hcomb _ (3/4) (1/4) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hcomb _ (3/4) 0 (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hcomb _ (1/4) (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hcomb _ (1/4) (1/2) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hcomb _ (1/4) (3/4) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact hcomb _ (1/4) 0 (3/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hHull_eq : supportHull (castSupport (limitationPosSupport ∪ limitationNegSupport)) =
      supportHull (castSupport limitationPosSupport) := Set.Subset.antisymm
    (by rw [supportHull_def]; exact convexHull_min hall_pos (isPolytope_supportHull _).convex)
    (by rw [supportHull_def, supportHull_def]; exact convexHull_mono (Finset.coe_subset.mpr
      (by rw [castSupport_union]; exact Finset.subset_union_left)))
  have htri_sub : convexHull ℝ (Set.range v) ⊆ supportHull (castSupport limitationPosSupport) :=
    by rw [supportHull_def]; refine convexHull_mono ?_; rintro _ ⟨i, rfl⟩; exact hv_mem i
  have hbar (a : Fin 2 → ℤ) (w₀ w₁ w₂ : ℝ) (hw : 0 < w₀ ∧ 0 < w₁ ∧ 0 < w₂)
      (hs : w₀ + w₁ + w₂ = 1) (hx : (a 0 : ℝ) = w₁ * 4) (hy : (a 1 : ℝ) = w₂ * 4) :
      castExp a ∈ interior (supportHull (castSupport limitationPosSupport)) := by
    refine interior_mono htri_sub ?_
    rw [mem_interior_convexHull_range_iff_barycentricCoords_pos hv_aff]
    have hs' : ∑ i : Fin 3, ![w₀, w₁, w₂] i = 1 := by
      simpa [Fin.sum_univ_three, add_assoc] using hs
    rw [show barycentricCoords v (castExp a) = ![w₀, w₁, w₂] from
      (eq_barycentricCoords_of_sum_eq_one hv_aff hs'
        (by ext j; fin_cases j <;> simpa [Fin.sum_univ_three, v, add_assoc] using
          (by first | exact hx.symm | exact hy.symm : _))).symm]
    intro i; fin_cases i <;> [exact hw.1; exact hw.2.1; exact hw.2.2]
  exact ⟨hHull_eq,
    hbar ![1, 2] (1/4) (1/4) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    hbar ![2, 1] (1/4) (1/2) (1/4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)⟩

/-- The signed support of $g$ satisfies all hypotheses of Theorem 2.9
(`thm_criterion_copositivity_laurent`, `allFaces_copositivity_criterion`): full dimensionality,
nonemptiness of $\mathcal{A}_-$, $\mathcal{A}_- \subseteq \mathrm{conv}(\mathcal{A}_+)$, and
$\mathrm{vertices}(\mathrm{conv}(\mathcal{A})) \subseteq \mathcal{A}_+$, proved under standard
Lean axioms. -/
theorem limitation_hypotheses :
    IsFullDim (castSupport (limitationPosSupport ∪ limitationNegSupport)) ∧
      limitationNegSupport.Nonempty ∧
      (castSupport limitationNegSupport : Set (Fin 2 → ℝ)) ⊆
        supportHull (castSupport limitationPosSupport) ∧
      polytopeVertices
          (supportHull (castSupport (limitationPosSupport ∪ limitationNegSupport))) ⊆
        (castSupport limitationPosSupport : Set (Fin 2 → ℝ)) := by
  obtain ⟨hHull_eq, _, _⟩ := limitation_hull_and_interior_points
  have hm (v : Fin 2 → ℤ) (hv : v ∈ limitationPosSupport) :
      castExp v ∈ castSupport (limitationPosSupport ∪ limitationNegSupport) := by
    rw [castSupport_union, Finset.mem_union]
    exact Or.inl (mem_castSupport_castExp_iff.mpr hv)
  have hfull : IsFullDim (castSupport (limitationPosSupport ∪ limitationNegSupport)) :=
    isFullDim_of_tri_subset (castExp ![0, 0]) (castExp ![4, 0]) (castExp ![0, 4])
      (by simp)
      (hm ![0, 0] (by simp [limitationPosSupport_def]))
      (hm ![4, 0] (by simp [limitationPosSupport_def]))
      (hm ![0, 4] (by simp [limitationPosSupport_def]))
  have hsub : (castSupport limitationNegSupport : Set (Fin 2 → ℝ)) ⊆
      supportHull (castSupport limitationPosSupport) := by
    rw [← hHull_eq]
    exact (Finset.coe_subset.mpr (by rw [castSupport_union]; exact Finset.subset_union_right)).trans
      (subset_supportHull _)
  exact ⟨hfull, ⟨![1, 0], by simp [limitationNegSupport_def]⟩, hsub,
    hHull_eq ▸ polytopeVertices_supportHull_subset _⟩

/-- **Boundary-regime note for Example 4.1** (`main.tex:2005`): while
$\mathcal{A}_-(g) \subseteq \mathrm{conv}(\mathcal{A}_+(g))$ (`limitation_hypotheses`), the four
negative exponents $\{(1,0), (3,0), (0,1), (0,3)\}$ lie on the boundary edges of
$\mathrm{conv}(\mathcal{A}_+(g))$ and outside both its interior and intrinsic interior, so $g$
does not literally satisfy $\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$
of Corollary 2.10, proved under standard Lean axioms. -/
theorem limitationNegSupport_boundary_not_mem_interior :
    (∀ b ∈ ({![1, 0], ![3, 0], ![0, 1], ![0, 3]} : Finset (Fin 2 → ℤ)),
      castExp b ∈ frontier (supportHull (castSupport limitationPosSupport)) ∧
        castExp b ∉ interior (supportHull (castSupport limitationPosSupport)) ∧
        castExp b ∉ intrinsicInterior ℝ (supportHull (castSupport limitationPosSupport))) ∧
      ¬ ((castSupport limitationNegSupport : Set (Fin 2 → ℝ)) ⊆
        intrinsicInterior ℝ (supportHull (castSupport limitationPosSupport))) := by
  let P := supportHull (castSupport limitationPosSupport)
  have hnonneg : ∀ y ∈ P, 0 ≤ y 0 ∧ 0 ≤ y 1 := by
    intro y hy
    rw [show P = convexHull ℝ (castSupport limitationPosSupport : Set (Fin 2 → ℝ)) from
      supportHull_def _] at hy
    refine convexHull_min (t := {z : Fin 2 → ℝ | 0 ≤ z 0 ∧ 0 ≤ z 1}) ?_
      (fun x hx y hy a b ha hb _ ↦
        ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
         add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)⟩) hy
    intro z hz; obtain ⟨a, ha, rfl⟩ := mem_castSupport_iff.mp hz
    simp only [limitationPosSupport_def, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [castExp_def]
  have hspan_top : affineSpan ℝ P = ⊤ := by
    have hv_sub : vectorSpan ℝ (castSupport limitationPosSupport : Set (Fin 2 → ℝ)) = ⊤ := by
      have hfull : IsFullDim (castSupport limitationPosSupport) :=
        isFullDim_of_tri_subset (castExp ![0, 0]) (castExp ![4, 0]) (castExp ![0, 4])
          (by simp)
          (mem_castSupport_castExp_iff.mpr (by simp [limitationPosSupport_def]))
          (mem_castSupport_castExp_iff.mpr (by simp [limitationPosSupport_def]))
          (mem_castSupport_castExp_iff.mpr (by simp [limitationPosSupport_def]))
      rw [isFullDim_iff, supportDim_eq_affineDim_coe, Convex.affineDim_def] at hfull
      exact Submodule.eq_top_of_finrank_eq
        (by rw [Module.finrank_fin_fun]; exact hfull)
    have hv_P : vectorSpan ℝ P = ⊤ := by
      rw [eq_top_iff, ← hv_sub]
      exact vectorSpan_mono ℝ (subset_supportHull (castSupport limitationPosSupport))
    refine AffineSubspace.ext_of_direction_eq ?_ ⟨castExp ![0, 0], subset_affineSpan ℝ P
      (subset_supportHull _ (mem_castSupport_castExp_iff.mpr (by simp [limitationPosSupport_def]))),
      trivial⟩
    rw [direction_affineSpan, AffineSubspace.direction_top, hv_P]
  have hint_eq : intrinsicInterior ℝ P ⊆ interior P :=
    intrinsicInterior_subset_interior_of_affineSpan_eq_top hspan_top
  have hnot_int_of_zero0 {z : Fin 2 → ℝ} (hz0 : z 0 = 0) : z ∉ interior P := by
    intro hz
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := mem_interior.mp hz
    let γ : ℝ → Fin 2 → ℝ := fun t ↦ ![-t, z 1]
    have hγ_cont : Continuous γ := continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_neg
      · exact continuous_const
    have hγ0 : γ 0 = z := by ext i; fin_cases i <;> [simp [γ, hz0]; rfl]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      ((hU_open.preimage hγ_cont).mem_nhds (x := (0 : ℝ)) (by simpa [hγ0] using hzU))
    have hmem : γ (δ / 2) ∈ P := hU_sub (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_pos (half_pos hδ)]; exact half_lt_self hδ))
    linarith [(hnonneg _ hmem).1, show γ (δ / 2) 0 = -(δ / 2) by simp [γ]]
  have hnot_int_of_zero1 {z : Fin 2 → ℝ} (hz1 : z 1 = 0) : z ∉ interior P := by
    intro hz
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := mem_interior.mp hz
    let γ : ℝ → Fin 2 → ℝ := fun t ↦ ![z 0, -t]
    have hγ_cont : Continuous γ := continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_const
      · exact continuous_neg
    have hγ0 : γ 0 = z := by ext i; fin_cases i <;> [rfl; simp [γ, hz1]]
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      ((hU_open.preimage hγ_cont).mem_nhds (x := (0 : ℝ)) (by simpa [hγ0] using hzU))
    have hmem : γ (δ / 2) ∈ P := hU_sub (hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_pos (half_pos hδ)]; exact half_lt_self hδ))
    linarith [(hnonneg _ hmem).2, show γ (δ / 2) 1 = -(δ / 2) by simp [γ]]
  have hsub_P := limitation_hypotheses.2.2.1
  have hbound : ∀ b ∈ ({![1, 0], ![3, 0], ![0, 1], ![0, 3]} : Finset (Fin 2 → ℤ)),
      castExp b ∈ frontier P ∧ castExp b ∉ interior P ∧
        castExp b ∉ intrinsicInterior ℝ P := by
    intro b hb
    have hb_neg : b ∈ limitationNegSupport := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl <;> simp [limitationNegSupport_def]
    have hb_P : castExp b ∈ P := hsub_P (mem_castSupport_castExp_iff.mpr hb_neg)
    have hnot_int : castExp b ∉ interior P := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · exact hnot_int_of_zero1 (by simp)
      · exact hnot_int_of_zero1 (by simp)
      · exact hnot_int_of_zero0 (by simp)
      · exact hnot_int_of_zero0 (by simp)
    exact ⟨⟨subset_closure hb_P, hnot_int⟩, hnot_int, fun hmem ↦ hnot_int (hint_eq hmem)⟩
  refine ⟨hbound, fun hsub ↦ ?_⟩
  exact (hbound ![1, 0] (by simp)).2.2
    (hsub (mem_castSupport_castExp_iff.mpr (by simp [limitationNegSupport_def])))

/-- Critical parameter $t_0 = 1000 / 1001 < 1$ (`main.tex:2005`) belongs to
`laurentInteriorCritParamSet`, `laurentCritParamSet`, and `allFacesCritParamSet`, and the Viro
specialization $g_{t_0} = f^2$ has an infinite (1-dimensional) positive singular zero set, proved
under standard Lean axioms. -/
theorem t0_mem_limitation_critParamSet :
    (0 < (1000 / 1001 : ℝ) ∧ (1000 / 1001 : ℝ) < 1) ∧
      (1000 / 1001 : ℝ) ∈ laurentInteriorCritParamSet limitationPosSupport limitationNegSupport
        limitationCoeff (unitNegHeight limitationPosSupport limitationNegSupport) ∧
      (1000 / 1001 : ℝ) ∈ laurentCritParamSet limitationPosSupport limitationNegSupport
        limitationCoeff (unitNegHeight limitationPosSupport limitationNegSupport) ∧
      (1000 / 1001 : ℝ) ∈ allFacesCritParamSet
        (castSupport limitationPosSupport) (castSupport limitationNegSupport)
        (castSignedFun limitationPosSupport limitationNegSupport limitationCoeff)
        (castSignedFun limitationPosSupport limitationNegSupport
          (unitNegHeight limitationPosSupport limitationNegSupport)) ∧
      (posSingSet (laurentToSignomial (limitationViroLaurent (1000 / 1001)))).Infinite := by
  obtain ⟨hHull_eq, h12_int, _⟩ := limitation_hull_and_interior_points
  obtain ⟨x₀, hx₀⟩ := nonempty_and_infinite_posZeroSet_limitationBase.1
  have hx₀_sing : x₀ ∈ posSingSet (laurentToSignomial (limitationViroLaurent (1000 / 1001))) := by
    rw [limitationViroLaurent_t0_eq]
    exact posZeroSet_limitationBase_subset_posSingSet_limitationSq hx₀
  have hmem_int : (1000 / 1001 : ℝ) ∈ laurentInteriorCritParamSet limitationPosSupport
      limitationNegSupport limitationCoeff
      (unitNegHeight limitationPosSupport limitationNegSupport) := by
    rw [mem_laurentInteriorCritParamSet_iff_posSingSet, viroLaurent_limitationCoeff]
    exact ⟨by norm_num, x₀, hx₀_sing⟩
  let P := supportHull (castSupport limitationPosSupport ∪ castSupport limitationNegSupport)
  have h12_neg : castExp (![1, 2] : Fin 2 → ℤ) ∈ castSupport limitationNegSupport :=
    mem_castSupport_castExp_iff.mpr (by simp [limitationNegSupport_def])
  have hP_int : castExp (![1, 2] : Fin 2 → ℤ) ∈ intrinsicInterior ℝ P := by
    dsimp only [P]
    rw [← castSupport_union, hHull_eq]
    exact interior_subset_intrinsicInterior h12_int
  have hP_min : P = Convex.minimalFace P (castExp (![1, 2] : Fin 2 → ℤ)) :=
    (Convex.eq_minimalFace_iff_mem_intrinsicInterior (isPolytope_supportHull _)
      (Convex.isFace_self P) (intrinsicInterior_subset hP_int)).mpr hP_int
  have hΓ_eq : negCarrierFace (castSupport limitationPosSupport)
      (castSupport limitationNegSupport) = P :=
    Set.Subset.antisymm (isFace_negCarrierFace _ _).subset
      (hP_min ▸ Convex.minimalFace_subset (isFace_negCarrierFace _ _)
        (subset_negCarrierFace _ _ h12_neg))
  have hP_active : P ∈ negActiveFaces (castSupport limitationPosSupport)
      (castSupport limitationNegSupport) :=
    mem_negActiveFaces_iff.mpr ⟨hΓ_eq.symm ▸ Convex.isFace_self P,
      ⟨castExp ![1, 2], subset_supportHull _ (Finset.mem_union_right _ h12_neg), h12_neg⟩⟩
  have hsing_viro :
      x₀ ∈ posSingSet (truncation (viroSignomial (castSupport limitationPosSupport)
        (castSupport limitationNegSupport)
        (castSignedFun limitationPosSupport limitationNegSupport limitationCoeff)
        (castSignedFun limitationPosSupport limitationNegSupport
          (unitNegHeight limitationPosSupport limitationNegSupport)) (1000 / 1001)) P) := by
    dsimp only [P]
    rw [truncation_viroSignomial_supportHull_local, ← laurentToSignomial_viroLaurent,
      viroLaurent_limitationCoeff]
    exact hx₀_sing
  have hmem_crit : (1000 / 1001 : ℝ) ∈ laurentCritParamSet limitationPosSupport
      limitationNegSupport limitationCoeff
      (unitNegHeight limitationPosSupport limitationNegSupport) := by
    rw [laurentCritParamSet_def, mem_critParamSet_iff_posSingSet]
    exact ⟨by norm_num, P, hP_active, x₀, hsing_viro⟩
  have hc' : castSignedFun limitationPosSupport limitationNegSupport limitationCoeff ∈
      posCoeffOrthant ↑(castSupport limitationPosSupport ∪ castSupport limitationNegSupport) :=
    castSignedFun_mem_posCoeffOrthant limitationCoeff_mem_posCoeffOrthant
  have hmem_all : (1000 / 1001 : ℝ) ∈ allFacesCritParamSet
      (castSupport limitationPosSupport) (castSupport limitationNegSupport)
      (castSignedFun limitationPosSupport limitationNegSupport limitationCoeff)
      (castSignedFun limitationPosSupport limitationNegSupport
        (unitNegHeight limitationPosSupport limitationNegSupport)) := by
    rw [mem_allFacesCritParamSet_iff_positiveADiscriminantUnion hc' (by norm_num),
      Signomial.mem_positiveADiscriminantUnion_iff]
    refine ⟨P, ?_, ⟨castExp ![1, 2], subset_supportHull _ (Finset.mem_union_right _ h12_neg)⟩, ?_⟩
    · rw [← supportHull_def]
    · rw [Signomial.mem_truncatedSingularDiscriminant_iff]
      refine ⟨signedCoeffOfNonsigned_mem_nonzeroCoeffSpace
          (viroCoeff_mem_posCoeffOrthant hc' _ (by norm_num)), x₀, ?_⟩
      rw [← isPosSingularZero_truncation_signomialOfNonsigned_iff, ← viroSignomial_def,
        isPosSingularZero_iff, ← mem_posSingSet_iff]
      exact hsing_viro
  have hinf_sing :
      (posSingSet (laurentToSignomial (limitationViroLaurent (1000 / 1001)))).Infinite := by
    rw [limitationViroLaurent_t0_eq]
    exact nonempty_and_infinite_posZeroSet_limitationBase.2.mono
      posZeroSet_limitationBase_subset_posSingSet_limitationSq
  exact ⟨⟨by norm_num, by norm_num⟩, hmem_int, hmem_crit, hmem_all, hinf_sing⟩

/-- **Strict negativity of $g$ on $V_{>0}(f)$ and non-copositivity of $g$** (`main.tex:2001-2005`):
$g(x) < 0$ for every $x \in V_{>0}(f)$, $\neg \mathrm{IsCopositive}(g)$, and the minimum critical
parameter $t_*$ of Theorem 2.9 satisfies $t_* \le 1000 / 1001 < 1$, proved under standard Lean
axioms. -/
theorem evalLaurent_limitationLaurent_neg_on_posZeroSet :
    (∀ x ∈ posZeroSet (laurentToSignomial limitationBaseLaurent),
      x ∈ Signomial.posOrthant 2 ∧ evalLaurent limitationLaurent x < 0) ∧
      ¬ IsCopositive (laurentToSignomial limitationLaurent) ∧
      (∃ t_star, IsLeast (laurentCritParamSet limitationPosSupport limitationNegSupport
          limitationCoeff (unitNegHeight limitationPosSupport limitationNegSupport)) t_star ∧
        t_star ≤ 1000 / 1001 ∧ t_star < 1) := by
  have hneg_on : ∀ x ∈ posZeroSet (laurentToSignomial limitationBaseLaurent),
      x ∈ Signomial.posOrthant 2 ∧ evalLaurent limitationLaurent x < 0 := by
    intro x hx_mem
    obtain ⟨hx, hf0⟩ := mem_posZeroSet_iff.mp hx_mem
    rw [evalSignomial_laurentToSignomial, evalLaurent_limitationBaseLaurent] at hf0
    refine ⟨hx, ?_⟩
    have hsq : ((x 0 - 2) ^ 2 + (x 1 - 2) ^ 2 - 1) ^ 2 = 0 := by rw [hf0]; norm_num
    rw [evalLaurent_limitationLaurent hx, hsq, zero_sub]
    have hx0 := Signomial.mem_posOrthant_iff.mp hx 0
    have hx1 := Signomial.mem_posOrthant_iff.mp hx 1
    exact neg_neg_of_pos (by positivity)
  obtain ⟨x₀, hx₀⟩ := nonempty_and_infinite_posZeroSet_limitationBase.1
  have hnot_cop : ¬ IsCopositive (laurentToSignomial limitationLaurent) := fun hcop ↦ by
    obtain ⟨hx₀_orth, hx₀_neg⟩ := hneg_on x₀ hx₀
    have hnn : 0 ≤ evalLaurent limitationLaurent x₀ := by
      simpa [evalSignomial_laurentToSignomial] using isCopositive_iff.mp hcop x₀ hx₀_orth
    exact not_lt_of_ge hnn hx₀_neg
  obtain ⟨_, _, _, hvert⟩ := limitation_hypotheses
  obtain ⟨⟨t_star, _, _, ht_least⟩, _⟩ := thm_criterion_copositivity_laurent
    disjoint_limitationSupports ⟨![1, 0], by simp [limitationNegSupport_def]⟩ hvert
    limitationCoeff_mem_posCoeffOrthant
    (isLiftingHeight_unitNegHeight limitationPosSupport limitationNegSupport)
  have hle : t_star ≤ 1000 / 1001 := ht_least.2 t0_mem_limitation_critParamSet.2.2.1
  exact ⟨hneg_on, hnot_cop, t_star, ht_least, hle, hle.trans_lt (by norm_num)⟩

/-! ### 4. Remark 4.2: Soundness of computed bounds smaller than $1$ -/

/-- **Remark 4.2** (`main.tex:2010-2012`) under Theorem 2.9:
if a computed subset $S' \subseteq S$ of critical parameters has minimum $t_{\mathrm{comp}}$, then
$t_* \le t_{\mathrm{comp}}$. Whenever $t_{\mathrm{comp}} < 1$, the true minimum satisfies
$t_* < 1$ and the signomial is guaranteed to attain strictly negative values on
$\mathbb{R}^n_{>0}$; hence wrong copositivity conclusions can only occur when
$1 \le t_{\mathrm{comp}}$. Proved under standard Lean axioms. -/
theorem rmk_wrong_conclusion {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hneg : Aneg.Nonempty)
    (hvert : polytopeVertices (supportHull (Apos ∪ Aneg)) ⊆ (Apos : Set (Fin n → ℝ)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h)
    {S' : Set ℝ} (hsub : S' ⊆ allFacesCritParamSet Apos Aneg c h) {t_comp : ℝ}
    (ht_comp : IsLeast S' t_comp) :
    (∀ t_star, IsLeast (allFacesCritParamSet Apos Aneg c h) t_star → t_star ≤ t_comp) ∧
      (t_comp < 1 → ¬ IsCopositive (signomialOfNonsigned Apos Aneg c) ∧
        ∃ x ∈ Signomial.posOrthant n, evalSignomial (signomialOfNonsigned Apos Aneg c) x < 0) ∧
      (IsCopositive (signomialOfNonsigned Apos Aneg c) → 1 ≤ t_comp) := by
  obtain ⟨⟨t_star, _, _, ht_star⟩, hiff⟩ :=
    allFaces_copositivity_criterion hdisj hneg hvert hc hh
  have hle_of : ∀ t₀, IsLeast (allFacesCritParamSet Apos Aneg c h) t₀ → t₀ ≤ t_comp :=
    fun t₀ ht₀ ↦ ht₀.2 (hsub ht_comp.1)
  have hneg_of_lt : t_comp < 1 →
      ¬ IsCopositive (signomialOfNonsigned Apos Aneg c) ∧
        ∃ x ∈ Signomial.posOrthant n, evalSignomial (signomialOfNonsigned Apos Aneg c) x < 0 := by
    intro hlt
    have hnot : ¬ IsCopositive (signomialOfNonsigned Apos Aneg c) := by
      rw [hiff t_star ht_star]
      exact not_le_of_gt ((ht_star.2 (hsub ht_comp.1)).trans_lt hlt)
    refine ⟨hnot, ?_⟩
    rw [isCopositive_iff] at hnot
    push Not at hnot
    exact hnot
  exact ⟨hle_of, hneg_of_lt, fun hcop ↦ by
    by_contra hlt; push Not at hlt; exact (hneg_of_lt hlt).1 hcop⟩

/-- **Remark 4.2 (interior Laurent specialization)** (`main.tex:2010-2012`) under Corollary 2.10:
for any computed subset $T' \subseteq T$ with minimum $t_{\mathrm{comp}}$,
$t_* \le t_{\mathrm{comp}}$, and $t_{\mathrm{comp}} < 1$ certifies non-copositivity on
$\mathbb{R}^n_{>0}$, proved under standard Lean axioms. -/
theorem rmk_wrong_conclusion_interior {n : ℕ}
    [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)} (hdisj : Disjoint Apos Aneg) (hneg : Aneg.Nonempty)
    (hrelint : (castSupport Aneg : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (castSupport Apos)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h)
    {T' : Set ℝ} (hsub : T' ⊆ laurentInteriorCritParamSet Apos Aneg c h) {t_comp : ℝ}
    (ht_comp : IsLeast T' t_comp) :
    (∀ t_star, IsLeast (laurentInteriorCritParamSet Apos Aneg c h) t_star → t_star ≤ t_comp) ∧
      (t_comp < 1 → ¬ IsCopositive (laurentToSignomial (laurentOfNonsigned Apos Aneg c)) ∧
        ∃ x ∈ Signomial.posOrthant n,
          evalLaurent (laurentOfNonsigned Apos Aneg c) x < 0) ∧
      (IsCopositive (laurentToSignomial (laurentOfNonsigned Apos Aneg c)) → 1 ≤ t_comp) := by
  obtain ⟨⟨t_star, _, _, ht_star⟩, hiff⟩ :=
    cor_copositivity_interior hdisj hneg hrelint hc hh
  have hle_of : ∀ t₀, IsLeast (laurentInteriorCritParamSet Apos Aneg c h) t₀ → t₀ ≤ t_comp :=
    fun t₀ ht₀ ↦ ht₀.2 (hsub ht_comp.1)
  have hneg_of_lt : t_comp < 1 →
      ¬ IsCopositive (laurentToSignomial (laurentOfNonsigned Apos Aneg c)) ∧
        ∃ x ∈ Signomial.posOrthant n,
          evalLaurent (laurentOfNonsigned Apos Aneg c) x < 0 := by
    intro hlt
    have hnot : ¬ IsCopositive (laurentToSignomial (laurentOfNonsigned Apos Aneg c)) := by
      rw [hiff t_star ht_star]
      exact not_le_of_gt ((ht_star.2 (hsub ht_comp.1)).trans_lt hlt)
    refine ⟨hnot, ?_⟩
    rw [isCopositive_iff] at hnot
    push Not at hnot
    simpa only [evalSignomial_laurentToSignomial] using hnot
  exact ⟨hle_of, hneg_of_lt, fun hcop ↦ by
    by_contra hlt; push Not at hlt; exact (hneg_of_lt hlt).1 hcop⟩

/-- Applying `rmk_wrong_conclusion` at $S' = \{1000 / 1001\}$ in Example 4.1 certifies via
Theorem 2.9 that $t_* \le 1000 / 1001 < 1$ and $g$ attains strictly negative values on
$\mathbb{R}^2_{>0}$, proved under standard Lean axioms. -/
theorem limitation_wrong_conclusion_example :
    ¬ IsCopositive (laurentToSignomial limitationLaurent) ∧
      ∃ x ∈ Signomial.posOrthant 2, evalLaurent limitationLaurent x < 0 := by
  obtain ⟨_, _, _, hvert⟩ := limitation_hypotheses
  have hu : castSupport (limitationPosSupport ∪ limitationNegSupport) =
      castSupport limitationPosSupport ∪ castSupport limitationNegSupport :=
    castSupport_union _ _
  have hc' : castSignedFun limitationPosSupport limitationNegSupport limitationCoeff ∈
      posCoeffOrthant ↑(castSupport limitationPosSupport ∪ castSupport limitationNegSupport) :=
    castSignedFun_mem_posCoeffOrthant limitationCoeff_mem_posCoeffOrthant
  have hneg' : (castSupport limitationNegSupport).Nonempty :=
    ⟨castExp ![1, 0], mem_castSupport_castExp_iff.mpr (by simp [limitationNegSupport_def])⟩
  obtain ⟨_, hneg_res, _⟩ := rmk_wrong_conclusion
    (disjoint_castSupport_iff.mpr disjoint_limitationSupports) hneg' (hu ▸ hvert) hc'
    (isLiftingHeight_castSignedFun
      (isLiftingHeight_unitNegHeight limitationPosSupport limitationNegSupport))
    (Set.singleton_subset_iff.mpr t0_mem_limitation_critParamSet.2.2.2.1)
    (⟨Set.mem_singleton _, fun _ h ↦ le_of_eq (Set.mem_singleton_iff.mp h).symm⟩ :
      IsLeast {(1000 / 1001 : ℝ)} (1000 / 1001))
  have hres := hneg_res (by norm_num)
  rw [← laurentToSignomial_laurentOfNonsigned, laurentOfNonsigned_limitationCoeff] at hres
  simpa only [evalSignomial_laurentToSignomial] using hres

end LimitationExample

end Papers.arxiv_2512_07373
