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

public import Papers.arxiv_2507_04806.MultiDelMultiTransBall
public import Papers.arxiv_2507_04806.SingleDelSingleTransBall

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic Upper Bounds on $s$-Deletion-$t$-Transposition Codes

This module formalizes Section IV (`\label{sec_bounddeltrans}`, lines 590–760) of Zuo Ye and
Gennian Ge, "On the Maximum Size of Codes Under the Damerau-Levenshtein Metric"
(`arXiv:2507.04806v1`), under standard Lean axioms.

## Main declarations

- **Exact run-count enumeration**: `card_wordsOfLength_runCount_eq`.
- **Subsection IV.A ($1$-deletion-$1$-transposition codes, Equation (16) and Theorem IV.1)**:
  `lambda1Del1Trans`, `threshold1Del1Trans`, `two_le_threshold1Del1Trans`,
  `threshold1Del1Trans_spec`, `threshold1Del1Trans_min`, `eq_upperbound1`, `thm_1del1trans`.
- **Subsection IV.B ($1$-deletion-$t$-transposition codes, Equation (17) and Theorem IV.2)**:
  `fallingFact`, `lambda1DelMultiTrans`, `threshold1DelMultiTrans`,
  `two_le_threshold1DelMultiTrans`, `threshold1DelMultiTrans_spec`,
  `threshold1DelMultiTrans_min`, `eq_upperbound2`, `thm_1delmultitrans`.
- **Subsection IV.C ($s$-deletion-$t$-transposition codes, Equation (18) and Theorem IV.3)**:
  `rThreshold`, `nuMultiDelMultiTrans`, `lambdaMultiDelMultiTrans`,
  `thresholdMultiDelMultiTrans`, `s_add_one_le_thresholdMultiDelMultiTrans`,
  `thresholdMultiDelMultiTrans_spec`, `thresholdMultiDelMultiTrans_min`, `eq_upperbound3`,
  `thm_multidelmultitran`.

## Source correspondence

- Section IV (`\label{sec_bounddeltrans}`, lines 590–760):
  - Exact run-count formula (line 640): `card_wordsOfLength_runCount_eq`.
  - Subsection IV.A (lines 602–658): $\lambda_{q,u}(n)$ and $n_{q,u,\epsilon}$
    (`lambda1Del1Trans`, `threshold1Del1Trans`), Equation (16) (`eq_upperbound1`), and
    Theorem IV.1 (`thm_1del1trans`).
  - Subsection IV.B (lines 660–716): $[m]_t$, $\lambda_{q,t,u}(n)$, and $n_{q,t,u,\epsilon}$
    (`fallingFact`, `lambda1DelMultiTrans`, `threshold1DelMultiTrans`), Equation (17)
    (`eq_upperbound2`), and Theorem IV.2 (`thm_1delmultitrans`).
  - Subsection IV.C (lines 718–760): $r_{s,t}$, $\nu^*(s,t,u)$, $\lambda_{q,s,t,u}(n)$, and
    $n_{q,s,t,u,\epsilon}$ (`rThreshold`, `nuMultiDelMultiTrans`, `lambdaMultiDelMultiTrans`,
    `thresholdMultiDelMultiTrans`), Equation (18) (`eq_upperbound3`), and Theorem IV.3
    (`thm_multidelmultitran`).

## Formalization notes

- **Theorem IV.1 (`\label{thm_1del1trans}`, line 610)**: the threshold condition defining
  $n_{q,u,\epsilon}$ omits the factor $\epsilon$, writing
  $\lambda_{q,u}(n) \le \frac{(u+2)(u+3)q}{[u(u-5)+9](q-1)^2} \cdot \frac{q^n}{n(n-1)}$ instead of
  $\lambda_{q,u}(n) \le \epsilon \frac{(u+2)(u+3)q}{[u(u-5)+9](q-1)^2} \cdot \frac{q^n}{n(n-1)}$
  (whereas Theorems IV.2 and IV.3 include $\epsilon$). `threshold1Del1Trans` uses the $\epsilon$
  factor required to deduce the $(1 + \epsilon)$ bound from Equation (16).
- **Subsection IV.C / Theorem IV.3 (`\label{thm_multidelmultitran}`, line 720)**:
  $\nu(s,t,u) = \frac{[u + 2s + 2t + 1]_{s + t - 1}}{(u - s - t + 1)^s (u + s - t)^t}$ evaluates
  $h(r) = \frac{[r + s + t]_{s + t - 1}}{(r - 2s - 2t)^s (r - 1 - 2t)^t}$ at $r = u + s + t + 1$
  rather than at $r = u + 1$; because $h(r)$ is decreasing for $r \ge r_{s,t}$, the supremum
  over $r \ge u + 1$ is
  $\nu^*(s,t,u) = \frac{[u + s + t + 1]_{s + t - 1}}{(u + 1 - 2s - 2t)^s (u - 2t)^t}$ (for instance,
  at $s = 1, t = 1, u = 7$, $h(10) = 22/7 < 9/2 = \nu^*(1, 1, 7)$). `nuMultiDelMultiTrans` uses
  the exact supremum $\nu^*(s, t, u)$.
-/

@[expose] public section

open scoped Finset BigOperators List

namespace Papers.arxiv_2507_04806

/-! ### Section 1: Exact Run-Count Enumeration -/

/-- Exact enumeration of $q$-ary words of length $m$ with $r$ runs ($1 \le r \le m$):
there are $q (q - 1)^{r - 1} \binom{m - 1}{r - 1}$ sequences in $\Sigma_q^m$ with
$r(\mathbf{y}) = r$. -/
theorem card_wordsOfLength_runCount_eq (q m r : ℕ) (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    #((wordsOfLength q m).filter (fun y ↦ runCount y = r)) =
      q * (q - 1) ^ (r - 1) * Nat.choose (m - 1) (r - 1) := by
  induction m generalizing r with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hr_eq : r = 1 := by omega
      subst hr_eq
      have hall : (wordsOfLength q 1).filter (fun y ↦ runCount y = 1) = wordsOfLength q 1 := by
        ext y; simp only [Finset.mem_filter, mem_wordsOfLength, and_iff_left_iff_imp]
        intro hlen; rcases List.length_eq_one_iff.mp hlen with ⟨a, rfl⟩; rfl
      rw [hall, card_wordsOfLength]; simp
    | succ k =>
      let m' := k + 1
      let P : Finset (Fin q × List (Fin q)) := Finset.univ ×ˢ wordsOfLength q m'
      have hcons_inj : Function.Injective (fun p : Fin q × List (Fin q) ↦ p.1 :: p.2) :=
        fun _ _ h ↦ Prod.ext (List.cons.inj h).1 (List.cons.inj h).2
      have hwords_eq : wordsOfLength q (m' + 1) = P.image (fun p ↦ p.1 :: p.2) := by
        ext y; rw [wordsOfLength_def]
        simp only [P, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_product, Prod.exists]
      have hfilter_eq : #((wordsOfLength q (m' + 1)).filter (fun y ↦ runCount y = r)) =
          #(P.filter (fun p ↦ runCount (p.1 :: p.2) = r)) := by
        rw [hwords_eq, Finset.filter_image, Finset.card_image_of_injective _ hcons_inj]
      let Psame := P.filter (fun p ↦ runCount (p.1 :: p.2) = r ∧ p.2.head? = some p.1)
      let Pdiff := P.filter (fun p ↦ runCount (p.1 :: p.2) = r ∧ p.2.head? ≠ some p.1)
      have hunion : P.filter (fun p ↦ runCount (p.1 :: p.2) = r) = Psame ∪ Pdiff := by
        ext p; simp only [Psame, Pdiff, Finset.mem_filter, Finset.mem_union]; tauto
      have hdisj : Disjoint Psame Pdiff := Finset.disjoint_left.mpr fun _ hp1 hp2 ↦
        (Finset.mem_filter.mp hp2).2.2 (Finset.mem_filter.mp hp1).2.2
      let W (j : ℕ) := (wordsOfLength q m').filter (fun w ↦ runCount w = j)
      have hcard_same : #Psame = #(W r) := by
        refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
        · rintro ⟨a, _ | ⟨b, ws⟩⟩ hp
          · simp [Psame] at hp
          · simp only [Psame, W, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
              true_and, List.head?_cons, Option.some.injEq] at hp ⊢
            rcases hp with ⟨hw, hrc, rfl⟩
            rw [runCount_cons, List.head?_cons] at hrc
            simp only [↓reduceIte, Nat.add_zero] at hrc; exact ⟨hw, hrc⟩
        · rintro ⟨a₁, w₁⟩ hp₁ ⟨a₂, w₂⟩ hp₂ hEq
          dsimp only at hEq; subst hEq; have ha := Option.some.inj
            ((Finset.mem_filter.mp hp₁).2.2.symm.trans (Finset.mem_filter.mp hp₂).2.2)
          subst ha; rfl
        · intro w hw; simp only [W, Finset.mem_filter] at hw
          have hlen := mem_wordsOfLength.mp hw.1
          cases w with
          | nil => simp [m'] at hlen
          | cons b ws =>
            refine ⟨(b, b :: ws), ?_, rfl⟩
            simp only [Psame, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
            refine ⟨hw.1, ?_, rfl⟩
            rw [runCount_cons, List.head?_cons]; simp only [↓reduceIte, Nat.add_zero]; exact hw.2
      have hcard_diff : #Pdiff = (q - 1) * #(W (r - 1)) := by
        have hbi : Pdiff = (W (r - 1)).biUnion (fun w ↦
            (Finset.univ.filter (fun a : Fin q ↦ w.head? ≠ some a)).image (fun a ↦ (a, w))) := by
          ext ⟨a, w⟩
          simp only [Pdiff, W, P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
            true_and, Finset.mem_biUnion, Finset.mem_image]
          constructor
          · rintro ⟨hw, hrc, hhd⟩
            rw [runCount_cons, ite_eq_right (fun h ↦ (hhd h).elim)] at hrc
            exact ⟨w, ⟨hw, by omega⟩, a, hhd, rfl⟩
          · rintro ⟨w', ⟨hw', hrc'⟩, a', hhd', hEq⟩
            rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
            have hlen := mem_wordsOfLength.mp hw'
            have hrc_pos := (runCount_pos_iff w').mpr (by rintro rfl; simp at hlen)
            refine ⟨hw', ?_, hhd'⟩
            rw [runCount_cons, ite_eq_right (fun h ↦ (hhd' h).elim)]; omega
        rw [hbi, Finset.card_biUnion]
        · have hfiber : ∀ w ∈ W (r - 1),
              #((Finset.univ.filter (fun a : Fin q ↦ w.head? ≠ some a)).image
                (fun a ↦ (a, w))) = q - 1 := by
            intro w hw; rw [Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).1]
            have hlen := mem_wordsOfLength.mp (Finset.mem_filter.mp hw).1
            cases w with
            | nil => simp [m'] at hlen
            | cons b ws =>
              have hfilt : Finset.univ.filter (fun a : Fin q ↦ (b :: ws).head? ≠ some a) =
                  Finset.univ.erase b := by ext a; simp [eq_comm]
              rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ,
                Fintype.card_fin]
          rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
        · intro _ _ _ _ hne; rw [Function.onFun, Finset.disjoint_left]; intro _ hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨_, _, hEq⟩; exact hne (Prod.mk.inj hEq).2.symm
      rw [hfilter_eq, hunion, Finset.card_union_of_disjoint hdisj, hcard_same, hcard_diff]
      by_cases hr_one : r = 1
      · subst hr_one
        have hW0 : #(W 0) = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w hw
          have hlen := mem_wordsOfLength.mp hw
          have hne : w ≠ [] := by intro hnil; subst hnil; simp [m'] at hlen
          have hpos := (runCount_pos_iff w).mpr hne; omega
        rw [Nat.sub_self, hW0, MulZeroClass.mul_zero, Nat.add_zero]
        dsimp only [W]; rw [ih 1 le_rfl (by omega : 1 ≤ m')]; simp
      · have hr2 : 2 ≤ r := by omega
        have hW_prev : #(W (r - 1)) = q * (q - 1) ^ (r - 2) * Nat.choose (m' - 1) (r - 2) := by
          dsimp only [W]; have hrec := ih (r - 1) (by omega) (by omega)
          rwa [show r - 1 - 1 = r - 2 by omega] at hrec
        have hW_cur : #(W r) = q * (q - 1) ^ (r - 1) * Nat.choose (m' - 1) (r - 1) := by
          by_cases hrm' : r ≤ m'
          · exact ih r hr1 hrm'
          · have hW_empty : #(W r) = 0 := by
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro w hw
              have := mem_wordsOfLength.mp hw; have := runCount_le_length w; omega
            rw [hW_empty, Nat.choose_eq_zero_of_lt (by omega : m' - 1 < r - 1),
              MulZeroClass.mul_zero]
        rw [hW_cur, hW_prev,
          show (q - 1) * (q * (q - 1) ^ (r - 2) * Nat.choose (m' - 1) (r - 2)) =
            q * (q - 1) ^ (r - 1) * Nat.choose (m' - 1) (r - 2) by
              rw [show r - 1 = (r - 2) + 1 by omega, pow_succ]; ring, ← Nat.mul_add]
        have hpascal : Nat.choose (m' - 1) (r - 1) + Nat.choose (m' - 1) (r - 2) =
            Nat.choose m' (r - 1) := by
          conv_rhs => rw [show m' = (m' - 1) + 1 by omega, show r - 1 = (r - 2) + 1 by omega]
          rw [Nat.choose_succ_succ, show (r - 2).succ = r - 1 by omega]; exact Nat.add_comm _ _
        rw [hpascal]; simp [m']

/-! ### Section 2: Shared Combinatorial, Sphere-Packing, and Asymptotic Helpers -/

/-- Falling factorial $[m]_t \triangleq m(m - 1)\cdots(m - t)$ (product of $t + 1$ consecutive
integers descending from $m$). -/
def fallingFact (m t : ℕ) : ℕ := ∏ i ∈ Finset.range (t + 1), (m - i)
theorem fallingFact_def (m t : ℕ) : fallingFact m t = ∏ i ∈ Finset.range (t + 1), (m - i) := rfl
@[simp, grind =]
theorem fallingFact_zero (m : ℕ) : fallingFact m 0 = m := by simp [fallingFact]

theorem fallingFact_succ_top (m t : ℕ) :
    fallingFact (m + 1) (t + 1) = (m + 1) * fallingFact m t := by
  simp only [fallingFact, Finset.prod_range_succ', Nat.sub_zero, Nat.succ_sub_succ_eq_sub]; ring

theorem fallingFact_pos {m t : ℕ} (htm : t < m) : 0 < fallingFact m t :=
  Finset.prod_pos fun i hi ↦ by have := Finset.mem_range.mp hi; omega

private theorem fallingFact_le_pow_succ {n s t : ℕ} (hs : 1 ≤ s) (htn : t ≤ n) :
    (fallingFact (n + t - 1) (s + t - 1) : ℝ) ≤ (2 : ℝ) ^ (s + t) * (n : ℝ) ^ (s + t) := by
  exact_mod_cast (by
    dsimp only [fallingFact]
    calc ∏ i ∈ Finset.range (s + t - 1 + 1), (n + t - 1 - i)
        ≤ ∏ _i ∈ Finset.range (s + t - 1 + 1), (2 * n) := Finset.prod_le_prod fun _ _ ↦ by omega
      _ = (2 * n) ^ (s + t - 1 + 1) := by rw [Finset.prod_const, Finset.card_range]
      _ = 2 ^ (s + t) * n ^ (s + t) := by rw [show s + t - 1 + 1 = s + t by omega, Nat.mul_pow] :
    fallingFact (n + t - 1) (s + t - 1) ≤ 2 ^ (s + t) * n ^ (s + t))

private theorem fallingFact_step_ratio {a k : ℕ} (hka : k < a) : (fallingFact (a + 1) k : ℝ) =
      (fallingFact a k : ℝ) * (((a : ℝ) + 1) / ((a : ℝ) - (k : ℝ))) := by
  have h1 := fallingFact_succ_top a k
  have h2 : fallingFact (a + 1) (k + 1) = fallingFact (a + 1) k * (a + 1 - (k + 1)) := by
    simp only [fallingFact, Finset.prod_range_succ]
  have hnat : fallingFact (a + 1) k * (a - k) = (a + 1) * fallingFact a k := by
    rw [show a - k = a + 1 - (k + 1) by omega]; exact h2.symm.trans h1
  have hc := congrArg (fun m : ℕ ↦ (m : ℝ)) hnat; push_cast [Nat.cast_sub (le_of_lt hka)] at hc
  have hne : (a : ℝ) - (k : ℝ) ≠ 0 := by
    have : (k : ℝ) < (a : ℝ) := by exact_mod_cast hka
    linarith
  rw [mul_div_assoc', eq_div_iff hne]; linarith

private theorem succ_mul_choose_eq' (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero => cases k with | zero => simp | succ k => simp [Nat.choose_eq_zero_of_lt]
  | succ n ih =>
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ k =>
      have hp : Nat.choose n (k + 1) + Nat.choose n k = Nat.choose (n + 1) (k + 1) := by
        rw [Nat.add_comm]; exact (Nat.choose_succ_succ n k).symm
      calc _ = (n + 1) * Nat.choose n (k + 1) + (n + 1) * Nat.choose n k +
              (Nat.choose n (k + 1) + Nat.choose n k) := by rw [Nat.choose_succ_succ n k]; ring
        _ = (k + 2) * Nat.choose (n + 1) (k + 2) + (k + 1) * Nat.choose (n + 1) (k + 1) +
              Nat.choose (n + 1) (k + 1) := by rw [ih (k + 1), ih k, hp]
        _ = _ := by rw [Nat.choose_succ_succ (n + 1) (k + 1)]; ring

private theorem fallingFact_mul_choose_eq (N k r : ℕ) (hN : 2 ≤ N) :
    fallingFact (N + k - 1) k * Nat.choose (N - 2) r =
      fallingFact (r + k + 1) k * Nat.choose (N + k - 1) (r + k + 1) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, fallingFact_zero]
    rw [show N - 1 = (N - 2) + 1 by omega]; exact succ_mul_choose_eq' (N - 2) r
  | succ k ih =>
    rw [show N + (k + 1) - 1 = (N + k - 1) + 1 by omega,
      show r + (k + 1) + 1 = (r + k + 1) + 1 by omega, fallingFact_succ_top, fallingFact_succ_top]
    calc _ = ((N + k - 1) + 1) * (fallingFact (N + k - 1) k * Nat.choose (N - 2) r) := by ring
      _ = fallingFact (r + k + 1) k *
            (((N + k - 1) + 1) * Nat.choose (N + k - 1) (r + k + 1)) := by rw [ih]; ring
      _ = _ := by rw [succ_mul_choose_eq' (N + k - 1) (r + k + 1)]; ring

private theorem choose_fallingFact_real_eq {N k r : ℕ} (hN : 2 ≤ N)
    {A D : ℝ} (hff : (fallingFact (N + k - 1) k : ℝ) ≠ 0) (hD : D ≠ 0) :
    A * ((Nat.choose (N - 2) r : ℝ) / D) = (A / (fallingFact (N + k - 1) k : ℝ)) *
        (((fallingFact (r + k + 1) k : ℝ) / D) * (Nat.choose (N + k - 1) (r + k + 1) : ℝ)) := by
  have hb : (fallingFact (N + k - 1) k : ℝ) * (Nat.choose (N - 2) r : ℝ) =
      (fallingFact (r + k + 1) k : ℝ) * (Nat.choose (N + k - 1) (r + k + 1) : ℝ) := by
    exact_mod_cast fallingFact_mul_choose_eq N k r hN
  field_simp [hff, hD]; linear_combination A * hb

private theorem binom_tail_sum_eq (q N a : ℕ) :
    ∑ r ∈ Finset.Ico a (N + 1), (Nat.choose N r : ℝ) * ((q : ℝ) - 1) ^ r =
      (q : ℝ) ^ N - ∑ r ∈ Finset.range a, (Nat.choose N r : ℝ) * ((q : ℝ) - 1) ^ r := by
  have hbin := add_pow ((q : ℝ) - 1) 1 N; rw [show (q : ℝ) - 1 + 1 = (q : ℝ) by ring] at hbin
  have hfull : (q : ℝ) ^ N =
      ∑ r ∈ Finset.range (N + 1), (Nat.choose N r : ℝ) * ((q : ℝ) - 1) ^ r := by
    rw [hbin]; exact Finset.sum_congr rfl fun r _ ↦ by ring
  by_cases ha : a ≤ N + 1
  · have hsplit := Finset.sum_range_add_sum_Ico
      (fun r ↦ (Nat.choose N r : ℝ) * ((q : ℝ) - 1) ^ r) ha
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty,
      ← Finset.sum_range_add_sum_Ico _ (by omega : N + 1 ≤ a), ← hfull,
      Finset.sum_eq_zero fun r hr ↦ by
        rw [Nat.choose_eq_zero_of_lt (by have := (Finset.mem_Ico.mp hr).1; omega),
          Nat.cast_zero, zero_mul],
      add_zero, sub_self]

private theorem sum_Icc_split_of_eq_zero {B u M : ℕ} (hBu : B ≤ u + 1) {f : ℕ → ℝ}
    (hf : ∀ r, M < r → f r = 0) :
    ∑ r ∈ Finset.Icc B M, f r = ∑ r ∈ Finset.Icc B u, f r + ∑ r ∈ Finset.Icc (u + 1) M, f r := by
  by_cases huM : u ≤ M
  · rw [show Finset.Icc B M = Finset.Icc B u ∪ Finset.Icc (u + 1) M by
        ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
      Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega)]
  · rw [Finset.Icc_eq_empty (a := u + 1) (b := M) (by omega), Finset.sum_empty, add_zero]
    exact Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun r hr hnot ↦ by
      simp only [Finset.mem_Icc] at hr hnot; exact hf r (by omega)

private theorem mul_four_pow_mul_pow_q {q t n : ℕ} (ht : 1 ≤ t) :
    (q : ℝ) * (4 * (t : ℝ)) ^ t * (q : ℝ) ^ (n + t - 1) =
      (4 * (q : ℝ) * (t : ℝ)) ^ t * (q : ℝ) ^ n := by
  have h1 : (q : ℝ) * (q : ℝ) ^ (n + t - 1) = (q : ℝ) ^ t * (q : ℝ) ^ n := by
    rw [← pow_succ', show n + t - 1 + 1 = t + n by omega, pow_add]
  calc _ = (4 * (t : ℝ)) ^ t * ((q : ℝ) * (q : ℝ) ^ (n + t - 1)) := by ring
    _ = _ := by rw [h1, show 4 * (q : ℝ) * (t : ℝ) = 4 * (t : ℝ) * (q : ℝ) by ring, mul_pow]; ring

private theorem tail_fallingFact_sum_le {q M k u : ℕ} {A nu : ℝ} {D : ℕ → ℝ}
    (hq : 2 ≤ q) (hM2 : 2 ≤ M) (hA : 0 ≤ A)
    (hratio : ∀ r ∈ Finset.Icc (u + 1) (M - 2), (fallingFact (r + k + 1) k : ℝ) / D r ≤ nu) :
    (A / (fallingFact (M + k - 1) k : ℝ)) * ∑ r ∈ Finset.Icc (u + 1) (M - 2),
        ((fallingFact (r + k + 1) k : ℝ) * ((q : ℝ) - 1) ^ r / D r) *
          (Nat.choose (M + k - 1) (r + k + 1) : ℝ) ≤
    (A * nu / ((fallingFact (M + k - 1) k : ℝ) * ((q : ℝ) - 1) ^ (k + 1))) *
      ((q : ℝ) ^ (M + k - 1) - ∑ r ∈ Finset.range (u + k + 2),
          (Nat.choose (M + k - 1) r : ℝ) * ((q : ℝ) - 1) ^ r) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hff_pos : (0 : ℝ) < (fallingFact (M + k - 1) k : ℝ) :=
    Nat.cast_pos.mpr (fallingFact_pos (by omega))
  have hstep : ∀ r ∈ Finset.Icc (u + 1) (M - 2),
      ((fallingFact (r + k + 1) k : ℝ) * ((q : ℝ) - 1) ^ r / D r) *
        (Nat.choose (M + k - 1) (r + k + 1) : ℝ) ≤
      (nu / ((q : ℝ) - 1) ^ (k + 1)) *
        ((Nat.choose (M + k - 1) (r + k + 1) : ℝ) * ((q : ℝ) - 1) ^ (r + k + 1)) := by
    intro r hr; have hrat := hratio r hr
    have hpow : ((q : ℝ) - 1) ^ (r + k + 1) = ((q : ℝ) - 1) ^ r * ((q : ℝ) - 1) ^ (k + 1) := by
      rw [← pow_add, Nat.add_assoc]
    calc ((fallingFact (r + k + 1) k : ℝ) * ((q : ℝ) - 1) ^ r / D r) *
          (Nat.choose (M + k - 1) (r + k + 1) : ℝ)
        = ((fallingFact (r + k + 1) k : ℝ) / D r) *
            (((q : ℝ) - 1) ^ r * (Nat.choose (M + k - 1) (r + k + 1) : ℝ)) := by ring
      _ ≤ nu * (((q : ℝ) - 1) ^ r * (Nat.choose (M + k - 1) (r + k + 1) : ℝ)) := by gcongr
      _ = (nu / ((q : ℝ) - 1) ^ (k + 1)) *
            ((Nat.choose (M + k - 1) (r + k + 1) : ℝ) * ((q : ℝ) - 1) ^ (r + k + 1)) := by
          rw [hpow]; field_simp [ne_of_gt hq1_pos]
  have hreindex : ∑ r ∈ Finset.Icc (u + 1) (M - 2), (nu / ((q : ℝ) - 1) ^ (k + 1)) *
          ((Nat.choose (M + k - 1) (r + k + 1) : ℝ) * ((q : ℝ) - 1) ^ (r + k + 1)) =
      (nu / ((q : ℝ) - 1) ^ (k + 1)) * ∑ r ∈ Finset.Ico (u + k + 2) (M + k),
          (Nat.choose (M + k - 1) r : ℝ) * ((q : ℝ) - 1) ^ r := by
    rw [← Finset.mul_sum]; congr 1
    refine Finset.sum_bij (fun r _ ↦ r + k + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
    · intro r hr; have := Finset.mem_Icc.mp hr; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro r hr; have := Finset.mem_Ico.mp hr
      exact ⟨r - k - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  have htail := binom_tail_sum_eq q (M + k - 1) (u + k + 2)
  rw [show M + k - 1 + 1 = M + k by omega] at htail
  calc (A / (fallingFact (M + k - 1) k : ℝ)) * ∑ r ∈ Finset.Icc (u + 1) (M - 2),
          ((fallingFact (r + k + 1) k : ℝ) * ((q : ℝ) - 1) ^ r / D r) *
            (Nat.choose (M + k - 1) (r + k + 1) : ℝ)
      ≤ (A / (fallingFact (M + k - 1) k : ℝ)) * ((nu / ((q : ℝ) - 1) ^ (k + 1)) *
            ∑ r ∈ Finset.Ico (u + k + 2) (M + k),
              (Nat.choose (M + k - 1) r : ℝ) * ((q : ℝ) - 1) ^ r) := by
        rw [← hreindex]; exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (by positivity)
    _ = (A * nu / ((fallingFact (M + k - 1) k : ℝ) * ((q : ℝ) - 1) ^ (k + 1))) *
          ((q : ℝ) ^ (M + k - 1) - ∑ r ∈ Finset.range (u + k + 2),
              (Nat.choose (M + k - 1) r : ℝ) * ((q : ℝ) - 1) ^ r) := by
        rw [htail]; field_simp [ne_of_gt hff_pos, ne_of_gt hq1_pos]

private theorem exists_poly_le_pow (C : ℝ) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, C * (n : ℝ) ^ K ≤ (2 : ℝ) ^ n := by
  let M : ℝ := max C 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have htend : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ K / (2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt K (by norm_num : (1 : ℝ) < 2)
  rcases Metric.tendsto_atTop.mp (by simpa using htend.const_mul M) 1 zero_lt_one with ⟨N₀, hN₀⟩
  refine ⟨N₀, fun n hn ↦ ?_⟩; have h2_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlt1 : M * ((n : ℝ) ^ K / (2 : ℝ) ^ n) < 1 := by
    have hd := hN₀ n hn; rw [Real.dist_eq, sub_zero] at hd; exact (abs_lt.mp hd).2
  have h1 := mul_le_mul_of_nonneg_right hlt1.le h2_pos.le
  have h2 : M * ((n : ℝ) ^ K / (2 : ℝ) ^ n) * (2 : ℝ) ^ n = M * (n : ℝ) ^ K := by
    field_simp [ne_of_gt h2_pos]
  exact (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity)).trans (by linarith)

private theorem exists_poly_bound_threshold {q nFloor nMin u K : ℕ} (M : ℝ) {c : ℝ}
    {lam rhs : ℕ → ℝ} (hq : 2 ≤ q) (hfl : nFloor ≤ nMin) (huK : u ≤ K) (hc : 0 < c)
    (hlam : ∀ n ≥ nMin, lam n ≤ M * (n : ℝ) ^ u)
    (hrhs : ∀ n ≥ nMin, c * ((q : ℝ) ^ n / (n : ℝ) ^ (K - u)) ≤ rhs n) :
    ∃ n₀ : ℕ, nFloor ≤ n₀ ∧ ∀ n ≥ n₀, lam n ≤ rhs n := by
  rcases exists_poly_le_pow (M / c) K with ⟨N₁, hN₁⟩
  refine ⟨max nMin (max N₁ 1), hfl.trans (le_max_left _ _), fun n hn ↦ ?_⟩
  have hn_min : nMin ≤ n := le_trans (le_max_left _ _) hn
  have hn_N1 : N₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn); positivity
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hM_bound : M * (n : ℝ) ^ K ≤ c * (q : ℝ) ^ n := by
    have hmul := mul_le_mul_of_nonneg_right (hN₁ n hn_N1) hc.le
    have hdiv_cancel : (M / c) * (n : ℝ) ^ K * c = M * (n : ℝ) ^ K := by field_simp [ne_of_gt hc]
    have h2_le_q : (2 : ℝ) ^ n ≤ (q : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) hq_real n
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) n]
  have hM_div : M * (n : ℝ) ^ u ≤ c * ((q : ℝ) ^ n / (n : ℝ) ^ (K - u)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    calc M * (n : ℝ) ^ u * (n : ℝ) ^ (K - u) = M * ((n : ℝ) ^ u * (n : ℝ) ^ (K - u)) := by ring
      _ = M * (n : ℝ) ^ K := by rw [← pow_add]; congr 2; omega
      _ ≤ c * (q : ℝ) ^ n := hM_bound
  exact (hlam n hn_min).trans (hM_div.trans (hrhs n hn_min))

private theorem sum_range_add_Icc_choose_le {q m n B u : ℕ} {Cw : ℝ} {w : ℕ → ℝ}
    (hq : 2 ≤ q) (hmn : m ≤ n) (hn1 : 1 ≤ n) (hBu : B ≤ u + 1) (hCw : 1 ≤ Cw)
    (hw : ∀ r ∈ Finset.Icc B u, 0 ≤ w r ∧ w r ≤ Cw) :
    (q : ℝ) * ∑ r ∈ Finset.range B, (Nat.choose m r : ℝ) * ((q : ℝ) - 1) ^ r +
      (q : ℝ) * ∑ r ∈ Finset.Icc B u, w r * ((Nat.choose m r : ℝ) * ((q : ℝ) - 1) ^ r) ≤
    Cw * (q : ℝ) * ((u + 1 : ℕ) : ℝ) * (q : ℝ) ^ u * (n : ℝ) ^ u := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hterm : ∀ r ≤ u, (Nat.choose m r : ℝ) * ((q : ℝ) - 1) ^ r ≤ (q : ℝ) ^ u * (n : ℝ) ^ u :=
    fun r hr ↦ (mul_le_mul
      ((by exact_mod_cast Nat.choose_le_pow m r : (Nat.choose m r : ℝ) ≤ (m : ℝ) ^ r).trans
        ((pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hmn) r).trans
          (pow_le_pow_right₀ hn_real hr)))
      ((pow_le_pow_left₀ hq1_pos.le (by linarith) r).trans (pow_le_pow_right₀ (by linarith) hr))
      (pow_nonneg hq1_pos.le r) (by positivity)).trans_eq (mul_comm _ _)
  have hs1 : ∑ r ∈ Finset.range B, (Nat.choose m r : ℝ) * ((q : ℝ) - 1) ^ r ≤
      (#(Finset.range B) : ℝ) * (Cw * ((q : ℝ) ^ u * (n : ℝ) ^ u)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_le_sum fun r hr ↦ ?_
    exact (hterm r (by have := Finset.mem_range.mp hr; omega)).trans
      (by nlinarith [show (0 : ℝ) ≤ (q : ℝ) ^ u * (n : ℝ) ^ u by positivity])
  have hs2 : ∑ r ∈ Finset.Icc B u, w r * ((Nat.choose m r : ℝ) * ((q : ℝ) - 1) ^ r) ≤
      (#(Finset.Icc B u) : ℝ) * (Cw * ((q : ℝ) ^ u * (n : ℝ) ^ u)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun r hr ↦ mul_le_mul (hw r hr).2 (hterm r (Finset.mem_Icc.mp hr).2)
      (by positivity) (by positivity)
  have hcard : ((#(Finset.range B) + #(Finset.Icc B u) : ℕ) : ℝ) ≤ ((u + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by rw [Finset.card_range, Nat.card_Icc]; omega :
      #(Finset.range B) + #(Finset.Icc B u) ≤ u + 1)
  rw [Nat.cast_add] at hcard; have hsum_card := mul_le_mul_of_nonneg_right hcard
    (show (0 : ℝ) ≤ Cw * ((q : ℝ) ^ u * (n : ℝ) ^ u) by positivity)
  have hassoc : Cw * (q : ℝ) * ((u + 1 : ℕ) : ℝ) * (q : ℝ) ^ u * (n : ℝ) ^ u =
      (q : ℝ) * (((u + 1 : ℕ) : ℝ) * (Cw * ((q : ℝ) ^ u * (n : ℝ) ^ u))) := by ring
  nlinarith [show (0 : ℝ) ≤ (q : ℝ) by positivity]

private theorem delTransBall_subset_wordsOfLength {q s t n : ℕ} (hsn : s ≤ n)
    {x : List (Fin q)} (hx : x ∈ wordsOfLength q n) :
    delTransBall s t x ⊆ wordsOfLength q (n - s) := by
  intro y hy; rw [delTransBall_eq_transBallSet_delBall] at hy
  rcases mem_transBallSet.mp hy with ⟨z, hz, hyz⟩
  rcases mem_delBall.mp hz with ⟨_, hzlen⟩
  have := hsn; have := mem_wordsOfLength.mp hx; have := length_eq_of_mem_transBall hyz
  rw [mem_wordsOfLength]; omega

private theorem sum_delTransBall_weight_ge_one {q s t n B : ℕ} (hsn : s ≤ n)
    (x : List (Fin q)) (hx : x ∈ wordsOfLength q n) (g : ℕ → ℝ)
    (hg_nonneg : ∀ r, B < r → 0 ≤ g r) (f : ℕ → ℝ)
    (hf : ∀ y ∈ delTransBall s t x, B < runCount y →
      0 < f (runCount x) ∧ f (runCount x) ≤ (#(delTransBall s t x) : ℝ) ∧
        1 / f (runCount x) ≤ g (runCount y)) :
    1 ≤ ∑ y ∈ delTransBall s t x, if runCount y ≤ B then (1 : ℝ) else g (runCount y) := by
  have hx_len : x.length = n := mem_wordsOfLength.mp hx
  by_cases hex : ∃ y ∈ delTransBall s t x, runCount y ≤ B
  · rcases hex with ⟨y₀, hy₀, hrB⟩
    have hle := Finset.single_le_sum
      (f := fun y ↦ if runCount y ≤ B then (1 : ℝ) else g (runCount y))
      (fun y _ ↦ by
        split_ifs with h
        · exact zero_le_one
        · exact hg_nonneg _ (by omega)) hy₀
    split_ifs at hle; exact hle
  · push Not at hex
    have hne : (delTransBall s t x).Nonempty := by
      refine ⟨x.drop s, ?_⟩; rw [delTransBall_eq_transBallSet_delBall]
      refine mem_transBallSet.mpr ⟨x.drop s, ?_, self_mem_transBall t _⟩
      rw [mem_delBall]; exact ⟨List.drop_sublist s x, by simp [hx_len, Nat.sub_add_cancel hsn]⟩
    rcases hne with ⟨y₀, hy₀⟩
    rcases hf y₀ hy₀ (hex y₀ hy₀) with ⟨hf_pos_x, hball_ge, _⟩
    calc
      (1 : ℝ) ≤ (#(delTransBall s t x) : ℝ) / f (runCount x) := (one_le_div hf_pos_x).mpr hball_ge
      _ = ∑ _y ∈ delTransBall s t x, 1 / f (runCount x) := by
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, one_div]
      _ ≤ ∑ y ∈ delTransBall s t x, if runCount y ≤ B then 1 else g (runCount y) := by
          refine Finset.sum_le_sum fun y hy ↦ ?_; have hry : B < runCount y := hex y hy
          split_ifs with h
          · omega
          · exact (hf y hy hry).2.2

private theorem card_code_le_sum_runCount_weight {q s t n B : ℕ} (hq : 2 ≤ q) (hsn : s + 1 ≤ n)
    (hB1 : 1 ≤ B) (g : ℕ → ℝ) (hg : ∀ r ∈ Finset.Icc (B + 1) (n - s), 0 ≤ g r)
    (C : Finset (List (Fin q))) (hClen : ∀ x ∈ C, x ∈ wordsOfLength q n)
    (hC : IsDelTransCode s t C) (hw1 : ∀ x ∈ C,
      1 ≤ ∑ y ∈ delTransBall s t x, if runCount y ≤ B then (1 : ℝ) else g (runCount y)) :
    (C.card : ℝ) ≤
      (q : ℝ) * ∑ r ∈ Finset.range B, (Nat.choose (n - s - 1) r : ℝ) * ((q : ℝ) - 1) ^ r +
        (q : ℝ) * ∑ r ∈ Finset.Icc B (n - s - 1),
          (Nat.choose (n - s - 1) r : ℝ) * ((q : ℝ) - 1) ^ r * g (r + 1) := by
  let w : List (Fin q) → ℝ := fun y ↦ if runCount y ≤ B then 1 else g (runCount y)
  have hw0 : ∀ y ∈ wordsOfLength q (n - s), 0 ≤ w y := fun y hy ↦ by
    dsimp only [w]; split_ifs with hle
    · exact zero_le_one
    · have hlen := mem_wordsOfLength.mp hy
      exact hg (runCount y) (Finset.mem_Icc.mpr ⟨by omega, (runCount_le_length y).trans hlen.le⟩)
  have hlp : (C.card : ℝ) ≤ ∑ y ∈ wordsOfLength q (n - s), w y :=
    card_code_le_sum_weights (delTransBall s t) C (wordsOfLength q (n - s)) w
      ((isDelTransCode_iff_isChannelCode s t C).mp hC)
      (fun x hx ↦ delTransBall_subset_wordsOfLength (by omega) (hClen x hx)) hw0 hw1
  have hmaps : ∀ y ∈ wordsOfLength q (n - s), runCount y ∈ Finset.Icc 1 (n - s) := fun y hy ↦ by
    have hlen := mem_wordsOfLength.mp hy
    exact Finset.mem_Icc.mpr ⟨(runCount_pos_iff y).mpr (by rintro rfl; simp at hlen; omega),
      (runCount_le_length y).trans hlen.le⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps,
    sum_Icc_split_of_eq_zero (by omega : 1 ≤ B + 1) fun r hr ↦ by
      rw [Finset.filter_eq_empty_iff.mpr fun y hy ↦ by
        have := mem_wordsOfLength.mp hy; have := runCount_le_length y; omega,
        Finset.sum_empty]] at hlp
  have hfiber_val : ∀ r : ℕ, 1 ≤ r →
      ∑ y ∈ (wordsOfLength q (n - s)).filter (fun y ↦ runCount y = r), w y =
        (q : ℝ) * (Nat.choose (n - s - 1) (r - 1) : ℝ) * ((q : ℝ) - 1) ^ (r - 1) *
          (if r ≤ B then 1 else g r) := fun r hr1 ↦ by
    by_cases hrm : r ≤ n - s
    · have hconst : ∑ y ∈ (wordsOfLength q (n - s)).filter (fun y ↦ runCount y = r), w y =
          ∑ _y ∈ (wordsOfLength q (n - s)).filter (fun y ↦ runCount y = r),
            (if r ≤ B then 1 else g r) := Finset.sum_congr
        rfl fun y hy ↦ by dsimp only [w]; rw [(Finset.mem_filter.mp hy).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul,
        card_wordsOfLength_runCount_eq q (n - s) r hr1 hrm, Nat.cast_mul, Nat.cast_mul,
        Nat.cast_pow, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]; ring
    · rw [Finset.filter_eq_empty_iff.mpr fun y hy ↦ by
          have := mem_wordsOfLength.mp hy; have := runCount_le_length y; omega,
        Finset.sum_empty, Nat.choose_eq_zero_of_lt (by omega : n - s - 1 < r - 1)]; simp
  have hpart1 : ∑ r ∈ Finset.Icc 1 B,
        ∑ y ∈ (wordsOfLength q (n - s)).filter (fun y ↦ runCount y = r), w y =
      (q : ℝ) * ∑ r ∈ Finset.range B, (Nat.choose (n - s - 1) r : ℝ) * ((q : ℝ) - 1) ^ r := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun r _ ↦ r - 1)
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun r₁ hr₁ r₂ hr₂ hEq ↦ by
        have := (Finset.mem_Icc.mp hr₁).1; have := (Finset.mem_Icc.mp hr₂).1; omega)
      (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hr; omega⟩,
        by omega⟩) (fun r hr ↦ ?_)
    rcases Finset.mem_Icc.mp hr with ⟨hr1, hrB⟩
    rw [hfiber_val r hr1]; simp only [hrB, ↓reduceIte]; ring
  have hpart2 : ∑ r ∈ Finset.Icc (B + 1) (n - s),
        ∑ y ∈ (wordsOfLength q (n - s)).filter (fun y ↦ runCount y = r), w y =
      (q : ℝ) * ∑ r ∈ Finset.Icc B (n - s - 1),
        (Nat.choose (n - s - 1) r : ℝ) * ((q : ℝ) - 1) ^ r * g (r + 1) := by
    rw [Finset.mul_sum]; refine Finset.sum_bij (fun r _ ↦ r - 1)
      (fun r hr ↦ by have := Finset.mem_Icc.mp hr; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun r₁ hr₁ r₂ hr₂ hEq ↦ by
        have := (Finset.mem_Icc.mp hr₁).1; have := (Finset.mem_Icc.mp hr₂).1; omega)
      (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hr; omega,
        by have := Finset.mem_Icc.mp hr; omega⟩, by omega⟩)
      (fun r hr ↦ ?_)
    rcases Finset.mem_Icc.mp hr with ⟨hrB1, hrm⟩
    rw [hfiber_val r (by omega)]; simp only [show ¬ r ≤ B by omega, ↓reduceIte]
    rw [show r - 1 + 1 = r by omega]; ring
  linarith

/-! ### Section 3: Subsection IV.A — Theorem IV.1 (`\label{thm_1del1trans}`) -/

/-- Auxiliary function $\lambda_{q,u}(n)$ from Subsection IV.A (line 606). -/
noncomputable def lambda1Del1Trans (q u n : ℕ) : ℝ :=
  (q : ℝ) * ∑ r ∈ Finset.range 4, (Nat.choose (n - 2) r : ℝ) * ((q : ℝ) - 1) ^ r +
    (q : ℝ) * ∑ r ∈ Finset.Icc 4 u,
      (((q : ℝ) - 1) ^ r / (((r : ℝ) - 1) * ((r : ℝ) - 6) + 9)) * (Nat.choose (n - 2) r : ℝ) -
    ((u + 2 : ℝ) * (u + 3 : ℝ) * (q : ℝ)) /
      (((u : ℝ) * ((u : ℝ) - 5) + 9) * (n : ℝ) * ((n : ℝ) - 1) * ((q : ℝ) - 1) ^ 2) *
      ∑ r ∈ Finset.range (u + 3), (Nat.choose n r : ℝ) * ((q : ℝ) - 1) ^ r
theorem lambda1Del1Trans_def (q u n : ℕ) : lambda1Del1Trans q u n =
      (q : ℝ) * ∑ r ∈ Finset.range 4, (Nat.choose (n - 2) r : ℝ) * ((q : ℝ) - 1) ^ r +
        (q : ℝ) * ∑ r ∈ Finset.Icc 4 u,
          (((q : ℝ) - 1) ^ r / (((r : ℝ) - 1) * ((r : ℝ) - 6) + 9)) * (Nat.choose (n - 2) r : ℝ) -
        ((u + 2 : ℝ) * (u + 3 : ℝ) * (q : ℝ)) /
          (((u : ℝ) * ((u : ℝ) - 5) + 9) * (n : ℝ) * ((n : ℝ) - 1) * ((q : ℝ) - 1) ^ 2) *
          ∑ r ∈ Finset.range (u + 3), (Nat.choose n r : ℝ) * ((q : ℝ) - 1) ^ r := rfl

private theorem quad_shift_pos (x : ℝ) : 0 < (x - 1) * (x - 6) + 9 := by
  nlinarith [sq_nonneg (x - 7 / 2)]

private theorem quad_base_pos (x : ℝ) : 0 < x * (x - 5) + 9 := by
  nlinarith [sq_nonneg (x - 5 / 2)]

private theorem bernoulli_shift_le (k : ℕ) {a a' b : ℝ} (hb : 0 < b)
    (ha : a = b + (k : ℝ)) (ha' : a' = b + 1) : a / b ≤ (a' / b) ^ k := by
  have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / b by
    have hb_inv : (0 : ℝ) ≤ 1 / b := by positivity
    linarith) k
  rw [mul_one_div, one_add_div (ne_of_gt hb), one_add_div (ne_of_gt hb), ← ha, ← ha'] at h1
  exact h1

/-- Existence of a threshold $n_0 \ge 2$ beyond which $\lambda_{q,u}(n) \le
\epsilon \frac{(u+2)(u+3)q}{[u(u-5)+9](q-1)^2} \cdot \frac{q^n}{n(n-1)}$. -/
theorem exists_threshold1Del1Trans {q u : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hu : 4 ≤ u) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, lambda1Del1Trans q u n ≤
        ε * (((u + 2 : ℝ) * (u + 3 : ℝ) * (q : ℝ)) /
          (((u : ℝ) * ((u : ℝ) - 5) + 9) * ((q : ℝ) - 1) ^ 2) *
          ((q : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)))) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hqu_pos : 0 < (u : ℝ) * ((u : ℝ) - 5) + 9 := quad_base_pos (u : ℝ)
  let c : ℝ := ε * (((u + 2 : ℝ) * (u + 3 : ℝ) * (q : ℝ)) /
    (((u : ℝ) * ((u : ℝ) - 5) + 9) * ((q : ℝ) - 1) ^ 2))
  have hc_pos : 0 < c := by positivity
  refine exists_poly_bound_threshold (nMin := u + 3)
    (1 * (q : ℝ) * ((u + 1 : ℕ) : ℝ) * (q : ℝ) ^ u)
    hq (by omega) (by omega : u ≤ u + 2) hc_pos (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · have hn_real : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 7 ≤ n)
    have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
    have hsub_nonneg : 0 ≤ ((u + 2 : ℝ) * (u + 3 : ℝ) * (q : ℝ)) /
        (((u : ℝ) * ((u : ℝ) - 5) + 9) * (n : ℝ) * ((n : ℝ) - 1) * ((q : ℝ) - 1) ^ 2) *
        ∑ r ∈ Finset.range (u + 3), (Nat.choose n r : ℝ) * ((q : ℝ) - 1) ^ r :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ ↦ by positivity)
    have hpos := sum_range_add_Icc_choose_le (m := n - 2) (n := n) (B := 4) (u := u) (Cw := 1)
      (w := fun r ↦ 1 / (((r : ℝ) - 1) * ((r : ℝ) - 6) + 9)) hq (by omega) (by omega) (by omega)
      le_rfl (fun r _ ↦ ⟨by have := quad_shift_pos (r : ℝ); positivity,
        (div_le_one (quad_shift_pos (r : ℝ))).mpr (by nlinarith [sq_nonneg ((r : ℝ) - 7 / 2)])⟩)
    have heq2 : ∑ r ∈ Finset.Icc 4 u, (1 / (((r : ℝ) - 1) * ((r : ℝ) - 6) + 9)) *
          ((Nat.choose (n - 2) r : ℝ) * ((q : ℝ) - 1) ^ r) =
      ∑ r ∈ Finset.Icc 4 u, (((q : ℝ) - 1) ^ r / (((r : ℝ) - 1) * ((r : ℝ) - 6) + 9)) *
          (Nat.choose (n - 2) r : ℝ) := Finset.sum_congr rfl fun r _ ↦ by ring
    dsimp only [lambda1Del1Trans]; rw [← heq2]; linarith
  · have hn_real : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 7 ≤ n)
    rw [show u + 2 - u = 2 by omega, show ε * (((u + 2 : ℝ) * (u + 3 : ℝ) * (q : ℝ)) /
        (((u : ℝ) * ((u : ℝ) - 5) + 9) * ((q : ℝ) - 1) ^ 2) *
        ((q : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)))) =
        c * ((q : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1))) by dsimp only [c]; ring]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (pow_nonneg (by positivity) n)
      (by nlinarith) (by nlinarith)) hc_pos.le

/-- The threshold $n_{q,u,\epsilon}$ in Theorem IV.1 (`\label{thm_1del1trans}`). -/
noncomputable def threshold1Del1Trans (q u : ℕ) (ε : ℝ) : ℕ := by classical
  exact if h : ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, lambda1Del1Trans q u n ≤
      ε * (((u + 2 : ℝ) * (u + 3 : ℝ) * (q : ℝ)) /
        (((u : ℝ) * ((u : ℝ) - 5) + 9) * ((q : ℝ) - 1) ^ 2) *
        ((q : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)))) then Nat.find h else 0

theorem two_le_threshold1Del1Trans {q u : ℕ} {ε : ℝ}
    (hq : 2 ≤ q) (hu : 4 ≤ u) (hε : 0 < ε) : 2 ≤ threshold1Del1Trans q u ε := by
  classical
  have hex := exists_threshold1Del1Trans hq hu hε; simp only [threshold1Del1Trans, hex, ↓reduceDIte]
  exact (Nat.find_spec hex).1
theorem threshold1Del1Trans_spec {q u : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hu : 4 ≤ u) (hε : 0 < ε) {n : ℕ}
    (hn : threshold1Del1Trans q u ε ≤ n) :
    lambda1Del1Trans q u n ≤ ε * (((u + 2 : ℝ) * (u + 3 : ℝ) * (q : ℝ)) /
        (((u : ℝ) * ((u : ℝ) - 5) + 9) * ((q : ℝ) - 1) ^ 2) *
        ((q : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1)))) := by
  classical
  have hex := exists_threshold1Del1Trans hq hu hε
  simp only [threshold1Del1Trans, hex, ↓reduceDIte] at hn ⊢; exact (Nat.find_spec hex).2 n hn
theorem threshold1Del1Trans_min {q u : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hu : 4 ≤ u) (hε : 0 < ε) {m : ℕ}
    (hm : m < threshold1Del1Trans q u ε) :
    ¬ (2 ≤ m ∧ ∀ n ≥ m, lambda1Del1Trans q u n ≤ ε * (((u + 2 : ℝ) * (u + 3 : ℝ) * (q : ℝ)) /
          (((u : ℝ) * ((u : ℝ) - 5) + 9) * ((q : ℝ) - 1) ^ 2) *
          ((q : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1))))) := by
  classical
  have hex := exists_threshold1Del1Trans hq hu hε
  exact Nat.find_min hex (by simpa only [threshold1Del1Trans, hex, ↓reduceDIte] using hm)

/-- Equation (16) (`\label{eq_upperbound1}`, line 648). -/
theorem eq_upperbound1 {q u n : ℕ} (hq : 2 ≤ q) (hu : 4 ≤ u) (hn : 2 ≤ n)
    (C : Finset (List (Fin q))) (hClen : ∀ x ∈ C, x ∈ wordsOfLength q n)
    (hC : IsDelTransCode 1 1 C) :
    (C.card : ℝ) ≤ lambda1Del1Trans q u n + ((u + 2 : ℝ) * (u + 3 : ℝ) * (q : ℝ)) /
        (((u : ℝ) * ((u : ℝ) - 5) + 9) * ((q : ℝ) - 1) ^ 2) *
        ((q : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  let g : ℕ → ℝ := fun r ↦ 1 / (((r : ℝ) - 2) * ((r : ℝ) - 7) + 9)
  have hg_pos : ∀ r : ℕ, 0 < g r := fun r ↦ by
    dsimp only [g]; have := quad_shift_pos ((r : ℝ) - 1)
    rw [show ((r : ℝ) - 2) * ((r : ℝ) - 7) + 9 =
      (((r : ℝ) - 1) - 1) * (((r : ℝ) - 1) - 6) + 9 by ring]; positivity
  have hlp := card_code_le_sum_runCount_weight (s := 1) (t := 1) (B := 4) hq (by omega)
    (by omega) g (fun r _ ↦ (hg_pos r).le) C hClen hC (fun x hx ↦
      sum_delTransBall_weight_ge_one (by omega) x (hClen x hx) g (fun r _ ↦ (hg_pos r).le)
        (fun r ↦ (r : ℝ) * ((r : ℝ) - 5) + 9) (fun y hy hry5 ↦ by
          have hx_len : x.length = n := mem_wordsOfLength.mp (hClen x hx)
          have hry_ch := runCount_le_add_two_mul_of_mem_delTransBall (s := 1) (t := 1) hy
          have hrx3 : 3 ≤ runCount x := by omega
          refine ⟨quad_base_pos (runCount x : ℝ), by exact_mod_cast
            card_delTransBall_one_one_ge_of_three_le_runCount (x := x) (by omega) hrx3, ?_⟩
          have hry_real : (5 : ℝ) ≤ (runCount y : ℝ) := by exact_mod_cast hry5
          have hry_le : (runCount y : ℝ) ≤ (runCount x : ℝ) + 2 := by
            exact_mod_cast (by omega : runCount y ≤ runCount x + 2)
          have hqy_pos : 0 < ((runCount y : ℝ) - 2) * ((runCount y : ℝ) - 7) + 9 := by
            have := quad_shift_pos ((runCount y : ℝ) - 1); linarith
          dsimp only [g]; exact one_div_le_one_div_of_le hqy_pos (by nlinarith)))
  rw [show n - 1 - 1 = n - 2 by omega,
    sum_Icc_split_of_eq_zero (by omega : 4 ≤ u + 1) (fun r hr ↦ by
      rw [Nat.choose_eq_zero_of_lt hr, Nat.cast_zero, zero_mul, zero_mul]), mul_add] at hlp
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hu_real : (4 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnn1_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  have hqu_pos : 0 < (u : ℝ) * ((u : ℝ) - 5) + 9 := quad_base_pos (u : ℝ)
  let nu1 : ℝ := ((u + 2 : ℝ) * (u + 3 : ℝ)) / ((u : ℝ) * ((u : ℝ) - 5) + 9)
  have hmid_eq : (q : ℝ) * ∑ r ∈ Finset.Icc 4 u,
      (Nat.choose (n - 2) r : ℝ) * ((q : ℝ) - 1) ^ r * g (r + 1) =
    (q : ℝ) * ∑ r ∈ Finset.Icc 4 u,
      (((q : ℝ) - 1) ^ r / (((r : ℝ) - 1) * ((r : ℝ) - 6) + 9)) * (Nat.choose (n - 2) r : ℝ) := by
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [g]; rw [Nat.cast_add, Nat.cast_one]; ring
  have hff_n : (fallingFact n 1 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
    simp only [fallingFact, Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.sub_zero]
    rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hff_n_pos : (0 : ℝ) < (fallingFact n 1 : ℝ) := by rw [hff_n]; exact hnn1_pos
  have htail_rew : (q : ℝ) * ∑ r ∈ Finset.Icc (u + 1) (n - 2),
      (Nat.choose (n - 2) r : ℝ) * ((q : ℝ) - 1) ^ r * g (r + 1) =
    ((q : ℝ) / (fallingFact n 1 : ℝ)) * ∑ r ∈ Finset.Icc (u + 1) (n - 2),
        ((fallingFact (r + 2) 1 : ℝ) * ((q : ℝ) - 1) ^ r /
          (((r : ℝ) - 1) * ((r : ℝ) - 6) + 9)) * (Nat.choose n (r + 2) : ℝ) := by
    rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hden_r : 0 < ((r : ℝ) - 1) * ((r : ℝ) - 6) + 9 := quad_shift_pos (r : ℝ)
    have hcf := choose_fallingFact_real_eq (N := n) (k := 1) (r := r) hn
      (A := (q : ℝ) * ((q : ℝ) - 1) ^ r)
      (D := ((r : ℝ) - 1) * ((r : ℝ) - 6) + 9)
      (by simp only [Nat.add_sub_cancel]; exact ne_of_gt hff_n_pos) (ne_of_gt hden_r)
    simp only [Nat.add_sub_cancel] at hcf; dsimp only [g]; rw [Nat.cast_add, Nat.cast_one,
      show ((r : ℝ) + 1 - 2) * ((r : ℝ) + 1 - 7) + 9 = ((r : ℝ) - 1) * ((r : ℝ) - 6) + 9 by ring]
    calc _ = (q : ℝ) * ((q : ℝ) - 1) ^ r *
            ((Nat.choose (n - 2) r : ℝ) / (((r : ℝ) - 1) * ((r : ℝ) - 6) + 9)) := by ring
      _ = _ := by rw [hcf]; ring
  have htail_le := tail_fallingFact_sum_le (M := n) (k := 1) (u := u) (A := (q : ℝ)) (nu := nu1)
    (D := fun r ↦ ((r : ℝ) - 1) * ((r : ℝ) - 6) + 9) hq hn (by positivity) (fun r hr ↦ by
      have hff_r : (fallingFact (r + 2) 1 : ℝ) = ((r : ℝ) + 1) * ((r : ℝ) + 2) := by
        rw [show r + 2 = (r + 1) + 1 by omega]
        simp only [fallingFact, Finset.prod_range_succ, Finset.prod_range_zero, one_mul,
          Nat.sub_zero, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_add, Nat.cast_one]; ring
      rw [show r + 1 + 1 = r + 2 by omega, hff_r]; dsimp only [nu1]
      rw [div_le_div_iff₀ (quad_shift_pos (r : ℝ)) hqu_pos]
      have hr_real : (u : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
      nlinarith [hu_real, hr_real, show 0 ≤ (r : ℝ) - (u : ℝ) - 1 by linarith,
        show 0 ≤ (10 * (u : ℝ) - 3) * (r : ℝ) - (13 * (u : ℝ) + 72) by
          nlinarith [hu_real, hr_real]])
  rw [Nat.add_sub_cancel, show u + 1 + 2 = u + 3 by omega] at htail_le
  have htail_le' : ((q : ℝ) / (fallingFact n 1 : ℝ)) * ∑ r ∈ Finset.Icc (u + 1) (n - 2),
        ((fallingFact (r + 2) 1 : ℝ) * ((q : ℝ) - 1) ^ r /
          (((r : ℝ) - 1) * ((r : ℝ) - 6) + 9)) * (Nat.choose n (r + 2) : ℝ) ≤
      ((q : ℝ) * nu1 / ((fallingFact n 1 : ℝ) * ((q : ℝ) - 1) ^ 2)) *
        ((q : ℝ) ^ n - ∑ r ∈ Finset.range (u + 3), (Nat.choose n r : ℝ) * ((q : ℝ) - 1) ^ r) := by
    convert htail_le using 4 with r
  set S := ∑ r ∈ Finset.range (u + 3), (Nat.choose n r : ℝ) * ((q : ℝ) - 1) ^ r
  have hcombine : ((q : ℝ) * nu1 / ((fallingFact n 1 : ℝ) * ((q : ℝ) - 1) ^ 2)) *
      ((q : ℝ) ^ n - S) = ((u + 2 : ℝ) * (u + 3 : ℝ) * (q : ℝ)) /
        (((u : ℝ) * ((u : ℝ) - 5) + 9) * ((q : ℝ) - 1) ^ 2) *
        ((q : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1))) -
      ((u + 2 : ℝ) * (u + 3 : ℝ) * (q : ℝ)) /
        (((u : ℝ) * ((u : ℝ) - 5) + 9) * (n : ℝ) * ((n : ℝ) - 1) * ((q : ℝ) - 1) ^ 2) * S := by
    dsimp only [nu1]; rw [hff_n]; field_simp [ne_of_gt hqu_pos, show (n : ℝ) ≠ 0 by linarith,
      show (n : ℝ) - 1 ≠ 0 by linarith, ne_of_gt hq1_pos]
  dsimp only [lambda1Del1Trans, S] at *; rw [hmid_eq, htail_rew] at hlp; linarith

/-- Theorem IV.1 (`\label{thm_1del1trans}`, line 609). -/
theorem thm_1del1trans {q u n : ℕ} {ε : ℝ}
    (hq : 2 ≤ q) (hu : 4 ≤ u) (hε0 : 0 < ε) (hn : threshold1Del1Trans q u ε ≤ n)
    (C : Finset (List (Fin q))) (hClen : ∀ x ∈ C, x ∈ wordsOfLength q n)
    (hC : IsDelTransCode 1 1 C) : (C.card : ℝ) ≤ (1 + ε) * ((u + 2 : ℝ) * (u + 3 : ℝ) * (q : ℝ)) /
        (((u : ℝ) * ((u : ℝ) - 5) + 9) * ((q : ℝ) - 1) ^ 2) *
        ((q : ℝ) ^ n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have heq := eq_upperbound1 hq hu ((two_le_threshold1Del1Trans hq hu hε0).trans hn)
    C hClen hC
  have hlam := threshold1Del1Trans_spec hq hu hε0 hn
  have h1 := heq.trans (add_le_add_left hlam _); exact h1.trans (le_of_eq (by ring))

/-! ### Section 4: Subsection IV.B — Theorem IV.2 (`\label{thm_1delmultitrans}`) -/

/-- Auxiliary function $\lambda_{q,t,u}(n)$ from Subsection IV.B (lines 664–665). -/
noncomputable def lambda1DelMultiTrans (q t u n : ℕ) : ℝ :=
  (q : ℝ) * ∑ r ∈ Finset.range (10 * t + 2), (Nat.choose (n - 2) r : ℝ) * ((q : ℝ) - 1) ^ r +
    ((q : ℝ) * (4 * (t : ℝ)) ^ t / (fallingFact (n + t - 1) t : ℝ)) *
      ∑ r ∈ Finset.Icc (10 * t + 2) u, ((fallingFact (r + t + 1) t : ℝ) * ((q : ℝ) - 1) ^ r /
          (((r : ℝ) + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 2) ^ t)) *
          (Nat.choose (n + t - 1) (r + t + 1) : ℝ) -
    ((q : ℝ) * (4 * (t : ℝ)) ^ t / ((fallingFact (n + t - 1) t : ℝ) * ((q : ℝ) - 1) ^ (t + 1))) *
      ((fallingFact (u + t + 2) t : ℝ) /
        (((u : ℝ) + 2 - 2 * (t : ℝ)) * ((u : ℝ) - 6 * (t : ℝ) - 1) ^ t)) *
      ∑ r ∈ Finset.range (u + t + 2), (Nat.choose (n + t - 1) r : ℝ) * ((q : ℝ) - 1) ^ r
theorem lambda1DelMultiTrans_def (q t u n : ℕ) :
    lambda1DelMultiTrans q t u n = (q : ℝ) * ∑ r ∈ Finset.range (10 * t + 2),
          (Nat.choose (n - 2) r : ℝ) * ((q : ℝ) - 1) ^ r +
        ((q : ℝ) * (4 * (t : ℝ)) ^ t / (fallingFact (n + t - 1) t : ℝ)) *
          ∑ r ∈ Finset.Icc (10 * t + 2) u, ((fallingFact (r + t + 1) t : ℝ) * ((q : ℝ) - 1) ^ r /
              (((r : ℝ) + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 2) ^ t)) *
              (Nat.choose (n + t - 1) (r + t + 1) : ℝ) - ((q : ℝ) * (4 * (t : ℝ)) ^ t /
            ((fallingFact (n + t - 1) t : ℝ) * ((q : ℝ) - 1) ^ (t + 1))) *
          ((fallingFact (u + t + 2) t : ℝ) /
            (((u : ℝ) + 2 - 2 * (t : ℝ)) * ((u : ℝ) - 6 * (t : ℝ) - 1) ^ t)) *
          ∑ r ∈ Finset.range (u + t + 2),
            (Nat.choose (n + t - 1) r : ℝ) * ((q : ℝ) - 1) ^ r := rfl

private theorem ratio1DelMultiTrans_antitone {t r₁ r₂ : ℕ} (ht : 1 ≤ t)
    (hr₁ : 10 * t + 3 ≤ r₁) (hrr : r₁ ≤ r₂) : (fallingFact (r₂ + t + 1) t : ℝ) /
        (((r₂ : ℝ) + 1 - 2 * (t : ℝ)) * ((r₂ : ℝ) - 6 * (t : ℝ) - 2) ^ t) ≤
      (fallingFact (r₁ + t + 1) t : ℝ) /
        (((r₁ : ℝ) + 1 - 2 * (t : ℝ)) * ((r₁ : ℝ) - 6 * (t : ℝ) - 2) ^ t) := by
  induction r₂, hrr using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    refine le_trans ?_ ih; have hr_ge : 10 * t + 3 ≤ r := le_trans hr₁ hr
    have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hr_real : 10 * (t : ℝ) + 3 ≤ (r : ℝ) := by exact_mod_cast hr_ge
    have hff_pos : (0 : ℝ) < (fallingFact (r + t + 1) t : ℝ) :=
      Nat.cast_pos.mpr (fallingFact_pos (by omega))
    have hden1_pos : (0 : ℝ) < (r : ℝ) + 1 - 2 * (t : ℝ) := by linarith
    have hden2_pos : (0 : ℝ) < (r : ℝ) - 6 * (t : ℝ) - 2 := by linarith
    have hden3_pos : (0 : ℝ) < (r : ℝ) - 6 * (t : ℝ) - 1 := by linarith
    have hbern : ((r : ℝ) - 5 * (t : ℝ) - 2) / ((r : ℝ) - 6 * (t : ℝ) - 2) ≤
        (((r : ℝ) - 6 * (t : ℝ) - 1) / ((r : ℝ) - 6 * (t : ℝ) - 2)) ^ t :=
      bernoulli_shift_le t hden2_pos (by ring) (by ring)
    have hcubic : ((r : ℝ) + (t : ℝ) + 2) / ((r : ℝ) + 1) ≤
        (((r : ℝ) + 2 - 2 * (t : ℝ)) / ((r : ℝ) + 1 - 2 * (t : ℝ))) *
          (((r : ℝ) - 5 * (t : ℝ) - 2) / ((r : ℝ) - 6 * (t : ℝ) - 2)) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : ((r : ℝ) + 1) * (((r : ℝ) + 2 - 2 * (t : ℝ)) * ((r : ℝ) - 5 * (t : ℝ) - 2)) -
          ((r : ℝ) + (t : ℝ) + 2) * (((r : ℝ) + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 2)) =
          6 * (t : ℝ) * ((t : ℝ) + 1) * ((r : ℝ) - 2 * (t : ℝ)) := by ring
      have hpos : 0 ≤ 6 * (t : ℝ) * ((t : ℝ) + 1) * ((r : ℝ) - 2 * (t : ℝ)) := by
        have : 0 ≤ (r : ℝ) - 2 * (t : ℝ) := by linarith
        positivity
      linarith
    have hstep_ff := fallingFact_step_ratio (a := r + t + 1) (k := t) (by omega)
    have hcast_r : ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 := Nat.cast_succ r
    rw [hcast_r, show r + 1 + t + 1 = r + t + 1 + 1 by omega, hstep_ff]
    have hstep_simpl : (((r + t + 1 : ℕ) : ℝ) + 1) / (((r + t + 1 : ℕ) : ℝ) - (t : ℝ)) =
        ((r : ℝ) + (t : ℝ) + 2) / ((r : ℝ) + 1) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
    rw [hstep_simpl, show (r : ℝ) + 1 - 6 * (t : ℝ) - 2 = (r : ℝ) - 6 * (t : ℝ) - 1 by ring]
    have hden1_next : (0 : ℝ) < (r : ℝ) + 1 + 1 - 2 * (t : ℝ) := by linarith
    have hrhs_rewrite : ((fallingFact (r + t + 1) t : ℝ) *
          ((((r : ℝ) + 2 - 2 * (t : ℝ)) / ((r : ℝ) + 1 - 2 * (t : ℝ))) *
            (((r : ℝ) - 6 * (t : ℝ) - 1) / ((r : ℝ) - 6 * (t : ℝ) - 2)) ^ t)) /
        (((r : ℝ) + 1 + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 1) ^ t) =
      (fallingFact (r + t + 1) t : ℝ) /
        (((r : ℝ) + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 2) ^ t) := by
      rw [div_pow]
      field_simp [ne_of_gt hden1_pos, ne_of_gt hden2_pos, ne_of_gt hden3_pos, ne_of_gt hden1_next]
      rw [mul_comm (((r : ℝ) - (t : ℝ) * 6 - 1) ^ t),
        mul_div_mul_right _ _ (pow_ne_zero t (show (r : ℝ) - (t : ℝ) * 6 - 1 ≠ 0 by linarith))]
      ring
    rw [← hrhs_rewrite]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hcubic.trans (mul_le_mul_of_nonneg_left hbern (div_nonneg (by linarith) hden1_pos.le)))
        hff_pos.le)
      (mul_pos hden1_next (pow_pos hden3_pos t)).le

private theorem sum1DelMultiTrans_eq {q t n B U : ℕ} (ht : 1 ≤ t) (hB : 10 * t + 2 ≤ B)
    (hn : 2 ≤ n) : (q : ℝ) * ∑ r ∈ Finset.Icc B U, ((4 * (t : ℝ)) ^ t /
          (((r : ℝ) + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 2) ^ t)) *
          ((Nat.choose (n - 2) r : ℝ) * ((q : ℝ) - 1) ^ r) =
      ((q : ℝ) * (4 * (t : ℝ)) ^ t / (fallingFact (n + t - 1) t : ℝ)) *
        ∑ r ∈ Finset.Icc B U, ((fallingFact (r + t + 1) t : ℝ) * ((q : ℝ) - 1) ^ r /
            (((r : ℝ) + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 2) ^ t)) *
            (Nat.choose (n + t - 1) (r + t + 1) : ℝ) := by
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hff_n_pos : (0 : ℝ) < (fallingFact (n + t - 1) t : ℝ) :=
      Nat.cast_pos.mpr (fallingFact_pos (by omega))
  rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
  have hr_real : 10 * (t : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast (hB.trans hr1)
  have hdp : (0 : ℝ) < ((r : ℝ) + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 2) ^ t := by
    have : (0 : ℝ) < (r : ℝ) + 1 - 2 * (t : ℝ) := by linarith
    have : (0 : ℝ) < (r : ℝ) - 6 * (t : ℝ) - 2 := by linarith
    positivity
  have hcf := choose_fallingFact_real_eq (N := n) (k := t) (r := r) hn
    (A := (q : ℝ) * (4 * (t : ℝ)) ^ t * ((q : ℝ) - 1) ^ r)
    (D := ((r : ℝ) + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 2) ^ t)
    (ne_of_gt hff_n_pos) (ne_of_gt hdp)
  calc (q : ℝ) * (((4 * (t : ℝ)) ^ t /
        (((r : ℝ) + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 2) ^ t)) *
        ((Nat.choose (n - 2) r : ℝ) * ((q : ℝ) - 1) ^ r))
      = (q : ℝ) * (4 * (t : ℝ)) ^ t * ((q : ℝ) - 1) ^ r * ((Nat.choose (n - 2) r : ℝ) /
            (((r : ℝ) + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 2) ^ t)) := by ring
    _ = _ := by rw [hcf]; ring

/-- Existence of a threshold $n_0 \ge 2$ beyond which $\lambda_{q,t,u}(n) \le
\epsilon \frac{(4qt)^t [u + t + 2]_t}{(q - 1)^{t + 1}(u + 2 - 2t)(u - 6t - 1)^t} \cdot
\frac{q^n}{[n + t - 1]_t}$. -/
theorem exists_threshold1DelMultiTrans {q t u : ℕ} {ε : ℝ}
    (hq : 2 ≤ q) (ht : 1 ≤ t) (hu : 10 * t + 2 ≤ u) (hε : 0 < ε) :
    ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, lambda1DelMultiTrans q t u n ≤
        ε * (((4 * (q : ℝ) * (t : ℝ)) ^ t * (fallingFact (u + t + 2) t : ℝ)) /
          (((q : ℝ) - 1) ^ (t + 1) * ((u : ℝ) + 2 - 2 * (t : ℝ)) *
            ((u : ℝ) - 6 * (t : ℝ) - 1) ^ t) *
          ((q : ℝ) ^ n / (fallingFact (n + t - 1) t : ℝ))) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hu_real : 10 * (t : ℝ) + 2 ≤ (u : ℝ) := by exact_mod_cast hu
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hu_den1 : (0 : ℝ) < (u : ℝ) + 2 - 2 * (t : ℝ) := by linarith
  have hu_den2 : (0 : ℝ) < (u : ℝ) - 6 * (t : ℝ) - 1 := by linarith
  have hff_u_pos : (0 : ℝ) < (fallingFact (u + t + 2) t : ℝ) :=
      Nat.cast_pos.mpr (fallingFact_pos (by omega))
  let c : ℝ := ε * (((4 * (q : ℝ) * (t : ℝ)) ^ t * (fallingFact (u + t + 2) t : ℝ)) /
    (((q : ℝ) - 1) ^ (t + 1) * ((u : ℝ) + 2 - 2 * (t : ℝ)) * ((u : ℝ) - 6 * (t : ℝ) - 1) ^ t))
  have hc_pos : 0 < c := (by positivity); have hc' : 0 < c / (2 : ℝ) ^ (1 + t) := by positivity
  refine exists_poly_bound_threshold (nMin := u + t + 2)
    ((4 * (t : ℝ)) ^ t * (q : ℝ) * ((u + 1 : ℕ) : ℝ) * (q : ℝ) ^ u)
    hq (by omega) (by omega : u ≤ u + t + 1) hc' (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · have hff_n_pos : (0 : ℝ) < (fallingFact (n + t - 1) t : ℝ) :=
      Nat.cast_pos.mpr (fallingFact_pos (by omega))
    have hsub_nonneg : 0 ≤ ((q : ℝ) * (4 * (t : ℝ)) ^ t / ((fallingFact (n + t - 1) t : ℝ) *
        ((q : ℝ) - 1) ^ (t + 1))) * ((fallingFact (u + t + 2) t : ℝ) /
        (((u : ℝ) + 2 - 2 * (t : ℝ)) *
        ((u : ℝ) - 6 * (t : ℝ) - 1) ^ t)) * ∑ r ∈ Finset.range (u + t + 2),
        (Nat.choose (n + t - 1) r : ℝ) * ((q : ℝ) - 1) ^ r :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hcw : (1 : ℝ) ≤ (4 * (t : ℝ)) ^ t := one_le_pow₀ (by linarith)
    have hpos := sum_range_add_Icc_choose_le (m := n - 2) (n := n) (B := 10 * t + 2) (u := u)
      (Cw := (4 * (t : ℝ)) ^ t) (w := fun r ↦ (4 * (t : ℝ)) ^ t /
        (((r : ℝ) + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 2) ^ t))
      hq (by omega) (by omega) (by omega) hcw (fun r hr ↦ by
        have hr_real : 10 * (t : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hr).1
        have h1 : (1 : ℝ) ≤ (r : ℝ) + 1 - 2 * (t : ℝ) := by linarith
        have h2 : (1 : ℝ) ≤ (r : ℝ) - 6 * (t : ℝ) - 2 := by linarith
        have hdp : (0 : ℝ) < ((r : ℝ) + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 2) ^ t := by
          positivity
        have h1le := one_le_mul_of_one_le_of_one_le h1
          (one_le_pow₀ h2 : (1 : ℝ) ≤ ((r : ℝ) - 6 * (t : ℝ) - 2) ^ t)
        exact ⟨by positivity, (div_le_iff₀ hdp).mpr
          (by nlinarith [show (0 : ℝ) ≤ (4 * (t : ℝ)) ^ t by positivity])⟩)
    have heq2 := sum1DelMultiTrans_eq (q := q) (U := u) ht le_rfl (by omega : 2 ≤ n)
    dsimp only [lambda1DelMultiTrans]; linarith
  · have hff_n_pos : (0 : ℝ) < (fallingFact (n + t - 1) t : ℝ) :=
      Nat.cast_pos.mpr (fallingFact_pos (by omega))
    have hff_le_pow : (fallingFact (n + t - 1) t : ℝ) ≤
        (2 : ℝ) ^ (1 + t) * (n : ℝ) ^ (u + t + 1 - u) := by
      simpa [show u + t + 1 - u = 1 + t by omega] using
        fallingFact_le_pow_succ (n := n) (s := 1) (t := t) le_rfl (by omega)
    calc (c / (2 : ℝ) ^ (1 + t)) * ((q : ℝ) ^ n / (n : ℝ) ^ (u + t + 1 - u))
        = c * ((q : ℝ) ^ n / ((2 : ℝ) ^ (1 + t) * (n : ℝ) ^ (u + t + 1 - u))) := by ring
      _ ≤ c * ((q : ℝ) ^ n / (fallingFact (n + t - 1) t : ℝ)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (pow_nonneg (by positivity) n) hff_n_pos hff_le_pow) hc_pos.le
      _ = _ := by dsimp only [c]; ring

/-- The threshold $n_{q,t,u,\epsilon}$ in Theorem IV.2 (`\label{thm_1delmultitrans}`). -/
noncomputable def threshold1DelMultiTrans (q t u : ℕ) (ε : ℝ) : ℕ := by classical
  exact if h : ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n ≥ n₀, lambda1DelMultiTrans q t u n ≤
      ε * (((4 * (q : ℝ) * (t : ℝ)) ^ t * (fallingFact (u + t + 2) t : ℝ)) /
        (((q : ℝ) - 1) ^ (t + 1) * ((u : ℝ) + 2 - 2 * (t : ℝ)) *
          ((u : ℝ) - 6 * (t : ℝ) - 1) ^ t) *
        ((q : ℝ) ^ n / (fallingFact (n + t - 1) t : ℝ))) then Nat.find h else 0

theorem two_le_threshold1DelMultiTrans {q t u : ℕ} {ε : ℝ} (hq : 2 ≤ q) (ht : 1 ≤ t)
    (hu : 10 * t + 2 ≤ u) (hε : 0 < ε) :
    2 ≤ threshold1DelMultiTrans q t u ε := by
  classical
  have hex := exists_threshold1DelMultiTrans hq ht hu hε
  simp only [threshold1DelMultiTrans, hex, ↓reduceDIte]; exact (Nat.find_spec hex).1

theorem threshold1DelMultiTrans_spec {q t u : ℕ} {ε : ℝ} (hq : 2 ≤ q) (ht : 1 ≤ t)
    (hu : 10 * t + 2 ≤ u) (hε : 0 < ε) {n : ℕ}
    (hn : threshold1DelMultiTrans q t u ε ≤ n) : lambda1DelMultiTrans q t u n ≤
      ε * (((4 * (q : ℝ) * (t : ℝ)) ^ t * (fallingFact (u + t + 2) t : ℝ)) /
        (((q : ℝ) - 1) ^ (t + 1) * ((u : ℝ) + 2 - 2 * (t : ℝ)) *
          ((u : ℝ) - 6 * (t : ℝ) - 1) ^ t) *
        ((q : ℝ) ^ n / (fallingFact (n + t - 1) t : ℝ))) := by
  classical
  have hex := exists_threshold1DelMultiTrans hq ht hu hε
  simp only [threshold1DelMultiTrans, hex, ↓reduceDIte] at hn ⊢; exact (Nat.find_spec hex).2 n hn
theorem threshold1DelMultiTrans_min {q t u : ℕ} {ε : ℝ} (hq : 2 ≤ q) (ht : 1 ≤ t)
    (hu : 10 * t + 2 ≤ u) (hε : 0 < ε) {m : ℕ} (hm : m < threshold1DelMultiTrans q t u ε) :
    ¬ (2 ≤ m ∧ ∀ n ≥ m, lambda1DelMultiTrans q t u n ≤
        ε * (((4 * (q : ℝ) * (t : ℝ)) ^ t * (fallingFact (u + t + 2) t : ℝ)) /
          (((q : ℝ) - 1) ^ (t + 1) * ((u : ℝ) + 2 - 2 * (t : ℝ)) *
            ((u : ℝ) - 6 * (t : ℝ) - 1) ^ t) *
          ((q : ℝ) ^ n / (fallingFact (n + t - 1) t : ℝ)))) := by
  classical
  have hex := exists_threshold1DelMultiTrans hq ht hu hε
  exact Nat.find_min hex (by simpa only [threshold1DelMultiTrans, hex, ↓reduceDIte] using hm)

/-- Equation (17) (`\label{eq_upperbound2}`, line 709). -/
theorem eq_upperbound2 {q t u n : ℕ} (hq : 2 ≤ q) (ht : 1 ≤ t) (hu : 10 * t + 2 ≤ u)
    (hn : 2 ≤ n) (C : Finset (List (Fin q))) (hClen : ∀ x ∈ C, x ∈ wordsOfLength q n)
    (hC : IsDelTransCode 1 t C) : (C.card : ℝ) ≤ lambda1DelMultiTrans q t u n +
      ((4 * (q : ℝ) * (t : ℝ)) ^ t * (fallingFact (u + t + 2) t : ℝ)) /
        (((q : ℝ) - 1) ^ (t + 1) * ((u : ℝ) + 2 - 2 * (t : ℝ)) *
          ((u : ℝ) - 6 * (t : ℝ) - 1) ^ t) * ((q : ℝ) ^ n / (fallingFact (n + t - 1) t : ℝ)) := by
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  let g : ℕ → ℝ := fun r ↦
    1 / (((r : ℝ) - 2 * (t : ℝ)) * (((r : ℝ) - 6 * (t : ℝ) - 3) / (4 * (t : ℝ))) ^ t)
  have hg_pos : ∀ r : ℕ, 10 * t + 3 ≤ r → 0 < g r := fun r hr ↦ by
    dsimp only [g]
    have hry : 10 * (t : ℝ) + 3 ≤ (r : ℝ) := by exact_mod_cast hr
    have : (0 : ℝ) < (r : ℝ) - 2 * (t : ℝ) := by linarith
    have : (0 : ℝ) < (r : ℝ) - 6 * (t : ℝ) - 3 := by linarith
    positivity
  have hlp := card_code_le_sum_runCount_weight (s := 1) (t := t) (B := 10 * t + 2) hq (by omega)
    (by omega) g (fun r hr ↦ (hg_pos r (Finset.mem_Icc.mp hr).1).le) C hClen hC
    (fun x hx ↦
      sum_delTransBall_weight_ge_one (by omega) x (hClen x hx) g (fun r hr ↦ (hg_pos r hr).le)
        (fun r ↦ (r : ℝ) * (((r : ℝ) - 4 * (t : ℝ) - 3) / (4 * (t : ℝ))) ^ t)
        (fun y hy hry_gt ↦ by
          have hry_ch := runCount_le_add_two_mul_of_mem_delTransBall (s := 1) (t := t) hy
          have hrx_ge : 8 * t + 3 ≤ runCount x := by omega
          have hrx_real : 8 * (t : ℝ) + 3 ≤ (runCount x : ℝ) := by exact_mod_cast hrx_ge
          have hrx_pos : (0 : ℝ) < (runCount x : ℝ) := by linarith
          have hrx_sub : (0 : ℝ) < (runCount x : ℝ) - 4 * (t : ℝ) - 3 := by linarith
          refine ⟨mul_pos hrx_pos (pow_pos (div_pos hrx_sub (by positivity)) t),
            card_delTransBall_one_real_ge x ht hrx_ge, ?_⟩
          have hry_real : 10 * (t : ℝ) + 3 ≤ (runCount y : ℝ) := by exact_mod_cast hry_gt
          have hry_le : (runCount y : ℝ) ≤ (runCount x : ℝ) + 2 * (t : ℝ) := by
            exact_mod_cast (by omega : runCount y ≤ runCount x + 2 * t)
          dsimp only [g]; have hy1 : (0 : ℝ) < (runCount y : ℝ) - 2 * (t : ℝ) := by linarith
          have hy2 : (0 : ℝ) < (runCount y : ℝ) - 6 * (t : ℝ) - 3 := by linarith
          have hfac2 : 0 ≤ ((runCount y : ℝ) - 6 * (t : ℝ) - 3) / (4 * (t : ℝ)) := by positivity
          exact one_div_le_one_div_of_le (by positivity) (mul_le_mul (by linarith)
            (pow_le_pow_left₀ hfac2 (div_le_div_of_nonneg_right (by linarith) (by positivity)) t)
            (pow_nonneg hfac2 t) (by positivity))))
  rw [show n - 1 - 1 = n - 2 by omega,
    sum_Icc_split_of_eq_zero (by omega : 10 * t + 2 ≤ u + 1) (fun r hr ↦ by
      rw [Nat.choose_eq_zero_of_lt hr, Nat.cast_zero, zero_mul, zero_mul]), mul_add] at hlp
  have hff_n_pos : (0 : ℝ) < (fallingFact (n + t - 1) t : ℝ) :=
      Nat.cast_pos.mpr (fallingFact_pos (by omega))
  have hg_rewrite : ∀ B U : ℕ, (q : ℝ) * ∑ r ∈ Finset.Icc B U,
      (Nat.choose (n - 2) r : ℝ) * ((q : ℝ) - 1) ^ r * g (r + 1) =
    (q : ℝ) * ∑ r ∈ Finset.Icc B U, ((4 * (t : ℝ)) ^ t /
        (((r : ℝ) + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 2) ^ t)) *
        ((Nat.choose (n - 2) r : ℝ) * ((q : ℝ) - 1) ^ r) := fun B U ↦ by
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [g]; rw [Nat.cast_add, Nat.cast_one, div_pow,
      show (r : ℝ) + 1 - 6 * (t : ℝ) - 3 = (r : ℝ) - 6 * (t : ℝ) - 2 by ring]
    field_simp [show (4 * (t : ℝ)) ^ t ≠ 0 by positivity]
  have hmid_eq := (hg_rewrite (10 * t + 2) u).trans
    (sum1DelMultiTrans_eq (q := q) ht le_rfl hn)
  have htail_rew : (q : ℝ) * ∑ r ∈ Finset.Icc (u + 1) (n - 2),
      (Nat.choose (n - 2) r : ℝ) * ((q : ℝ) - 1) ^ r * g (r + 1) =
    ((q : ℝ) * (4 * (t : ℝ)) ^ t / (fallingFact (n + t - 1) t : ℝ)) *
      ∑ r ∈ Finset.Icc (u + 1) (n - 2), ((fallingFact (r + t + 1) t : ℝ) * ((q : ℝ) - 1) ^ r /
          (((r : ℝ) + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 2) ^ t)) *
          (Nat.choose (n + t - 1) (r + t + 1) : ℝ) :=
    (hg_rewrite (u + 1) (n - 2)).trans (sum1DelMultiTrans_eq (q := q) ht (by omega) hn)
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hu_real : 10 * (t : ℝ) + 2 ≤ (u : ℝ) := by exact_mod_cast hu
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hu_den1 : (0 : ℝ) < (u : ℝ) + 2 - 2 * (t : ℝ) := by linarith
  have hu_den2 : (0 : ℝ) < (u : ℝ) - 6 * (t : ℝ) - 1 := by linarith
  let nu2 : ℝ := (fallingFact (u + t + 2) t : ℝ) /
    (((u : ℝ) + 2 - 2 * (t : ℝ)) * ((u : ℝ) - 6 * (t : ℝ) - 1) ^ t)
  have htail_le := tail_fallingFact_sum_le (M := n) (k := t) (u := u)
    (A := (q : ℝ) * (4 * (t : ℝ)) ^ t) (nu := nu2)
    (D := fun r ↦ ((r : ℝ) + 1 - 2 * (t : ℝ)) * ((r : ℝ) - 6 * (t : ℝ) - 2) ^ t)
    hq hn (by positivity) (fun r hr ↦ by
      have hanti := ratio1DelMultiTrans_antitone ht (by omega : 10 * t + 3 ≤ u + 1)
        (Finset.mem_Icc.mp hr).1
      have hcast_u : ((u + 1 : ℕ) : ℝ) = (u : ℝ) + 1 := Nat.cast_succ u
      rw [show u + 1 + t + 1 = u + t + 2 by omega, hcast_u] at hanti; convert hanti using 2; ring)
  set S2 := ∑ r ∈ Finset.range (u + t + 2), (Nat.choose (n + t - 1) r : ℝ) * ((q : ℝ) - 1) ^ r
  have hterm1 : ((q : ℝ) * (4 * (t : ℝ)) ^ t * nu2 /
      ((fallingFact (n + t - 1) t : ℝ) * ((q : ℝ) - 1) ^ (t + 1))) *
      ((q : ℝ) ^ (n + t - 1) - S2) =
    ((4 * (q : ℝ) * (t : ℝ)) ^ t * (fallingFact (u + t + 2) t : ℝ)) /
      (((q : ℝ) - 1) ^ (t + 1) * ((u : ℝ) + 2 - 2 * (t : ℝ)) * ((u : ℝ) - 6 * (t : ℝ) - 1) ^ t) *
      ((q : ℝ) ^ n / (fallingFact (n + t - 1) t : ℝ)) -
    ((q : ℝ) * (4 * (t : ℝ)) ^ t / ((fallingFact (n + t - 1) t : ℝ) * ((q : ℝ) - 1) ^ (t + 1))) *
      ((fallingFact (u + t + 2) t : ℝ) / (((u : ℝ) + 2 - 2 * (t : ℝ)) *
        ((u : ℝ) - 6 * (t : ℝ) - 1) ^ t)) * S2 := by
    rw [mul_sub, show ((q : ℝ) * (4 * (t : ℝ)) ^ t * nu2 /
        ((fallingFact (n + t - 1) t : ℝ) * ((q : ℝ) - 1) ^ (t + 1))) *
        (q : ℝ) ^ (n + t - 1) = (nu2 / ((fallingFact (n + t - 1) t : ℝ) *
        ((q : ℝ) - 1) ^ (t + 1))) * ((4 * (q : ℝ) * (t : ℝ)) ^ t * (q : ℝ) ^ n) by
      rw [← mul_four_pow_mul_pow_q ht]; ring]
    dsimp only [nu2]
    field_simp [ne_of_gt hff_n_pos, ne_of_gt hq1_pos, ne_of_gt hu_den1, ne_of_gt hu_den2]
  dsimp only [lambda1DelMultiTrans]; rw [hmid_eq, htail_rew] at hlp; linarith

/-- Theorem IV.2 (`\label{thm_1delmultitrans}`, line 669). -/
theorem thm_1delmultitrans {q t u n : ℕ} {ε : ℝ}
    (hq : 2 ≤ q) (ht : 1 ≤ t) (hu : 10 * t + 2 ≤ u) (hε0 : 0 < ε)
    (hn : threshold1DelMultiTrans q t u ε ≤ n)
    (C : Finset (List (Fin q))) (hClen : ∀ x ∈ C, x ∈ wordsOfLength q n)
    (hC : IsDelTransCode 1 t C) :
    (C.card : ℝ) ≤ (1 + ε) * (((4 * (q : ℝ) * (t : ℝ)) ^ t * (fallingFact (u + t + 2) t : ℝ)) /
        (((q : ℝ) - 1) ^ (t + 1) * ((u : ℝ) + 2 - 2 * (t : ℝ)) *
          ((u : ℝ) - 6 * (t : ℝ) - 1) ^ t)) *
        ((q : ℝ) ^ n / (fallingFact (n + t - 1) t : ℝ)) := by
  have heq := eq_upperbound2 hq ht hu
    ((two_le_threshold1DelMultiTrans hq ht hu hε0).trans hn) C hClen hC
  have hlam := threshold1DelMultiTrans_spec hq ht hu hε0 hn
  have h1 := heq.trans (add_le_add_left hlam _); exact h1.trans (le_of_eq (by ring))

/-! ### Section 5: Subsection IV.C — Theorem IV.3 (`\label{thm_multidelmultitran}`) -/

/-- Run-count threshold $r_{s,t} \triangleq \max\{4s + 2t + 1, 6t + 2\}$ from Subsection IV.C. -/
def rThreshold (s t : ℕ) : ℕ := max (4 * s + 2 * t + 1) (6 * t + 2)
theorem rThreshold_def (s t : ℕ) : rThreshold s t = max (4 * s + 2 * t + 1) (6 * t + 2) := rfl

/-- Sharp supremum factor $\nu^*(s, t, u) \triangleq
\frac{[u + s + t + 1]_{s + t - 1}}{(u + 1 - 2s - 2t)^s (u - 2t)^t}$, evaluating
$h(r) = \frac{[r + s + t]_{s + t - 1}}{(r - 2s - 2t)^s (r - 1 - 2t)^t}$ at $r = u + 1$. -/
noncomputable def nuMultiDelMultiTrans (s t u : ℕ) : ℝ :=
  (fallingFact (u + s + t + 1) (s + t - 1) : ℝ) /
    ((((u : ℝ) + 1 - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s) * (((u : ℝ) - 2 * (t : ℝ)) ^ t))
theorem nuMultiDelMultiTrans_def (s t u : ℕ) : nuMultiDelMultiTrans s t u =
    (fallingFact (u + s + t + 1) (s + t - 1) : ℝ) /
      ((((u : ℝ) + 1 - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s) * (((u : ℝ) - 2 * (t : ℝ)) ^ t)) := rfl

/-- Auxiliary function $\lambda_{q,s,t,u}(n)$ from Subsection IV.C (lines 722–723) with
$\nu^*(s, t, u)$. -/
noncomputable def lambdaMultiDelMultiTrans (q s t u n : ℕ) : ℝ :=
  (q : ℝ) * ∑ r ∈ Finset.range (rThreshold s t - 1),
      (Nat.choose (n - s - 1) r : ℝ) * ((q : ℝ) - 1) ^ r +
    ∑ r ∈ Finset.Icc (rThreshold s t - 1) u,
      ((q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t * ((q : ℝ) - 1) ^ r /
        (((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s * ((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t)) *
        (Nat.choose (n - s - 1) r : ℝ) -
    ((q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t / ((q : ℝ) - 1) ^ (s + t)) *
      (nuMultiDelMultiTrans s t u / (fallingFact (n + t - 1) (s + t - 1) : ℝ)) *
      ∑ r ∈ Finset.range (u + s + t + 1), (Nat.choose (n + t - 1) r : ℝ) * ((q : ℝ) - 1) ^ r
theorem lambdaMultiDelMultiTrans_def (q s t u n : ℕ) : lambdaMultiDelMultiTrans q s t u n =
    (q : ℝ) * ∑ r ∈ Finset.range (rThreshold s t - 1),
        (Nat.choose (n - s - 1) r : ℝ) * ((q : ℝ) - 1) ^ r +
      ∑ r ∈ Finset.Icc (rThreshold s t - 1) u,
        ((q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t * ((q : ℝ) - 1) ^ r /
          (((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s * ((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t)) *
          (Nat.choose (n - s - 1) r : ℝ) -
      ((q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t / ((q : ℝ) - 1) ^ (s + t)) *
        (nuMultiDelMultiTrans s t u / (fallingFact (n + t - 1) (s + t - 1) : ℝ)) *
        ∑ r ∈ Finset.range (u + s + t + 1), (Nat.choose (n + t - 1) r : ℝ) * ((q : ℝ) - 1) ^ r :=
    rfl

private theorem ratioMultiDelMultiTrans_antitone {s t r₁ r₂ : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hr₁ : rThreshold s t ≤ r₁) (hrr : r₁ ≤ r₂) :
    (fallingFact (r₂ + s + t) (s + t - 1) : ℝ) / ((((r₂ : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s) *
          (((r₂ : ℝ) - 1 - 2 * (t : ℝ)) ^ t)) ≤
      (fallingFact (r₁ + s + t) (s + t - 1) : ℝ) / ((((r₁ : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s) *
          (((r₁ : ℝ) - 1 - 2 * (t : ℝ)) ^ t)) := by
  induction r₂, hrr using Nat.le_induction with
  | base => exact le_rfl
  | succ r hr ih =>
    refine le_trans ?_ ih; have hr_ge : rThreshold s t ≤ r := le_trans hr₁ hr
    have hs_ge : 4 * s + 2 * t + 1 ≤ r := (le_max_left _ _).trans hr_ge
    have ht_ge : 6 * t + 2 ≤ r := (le_max_right _ _).trans hr_ge
    have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
    have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hr_s_real : 4 * (s : ℝ) + 2 * (t : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hs_ge
    have hr_t_real : 6 * (t : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast ht_ge
    have hff_pos : (0 : ℝ) < (fallingFact (r + s + t) (s + t - 1) : ℝ) :=
      Nat.cast_pos.mpr (fallingFact_pos (by omega))
    have hden1_pos : (0 : ℝ) < (r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ) := by linarith
    have hden2_pos : (0 : ℝ) < (r : ℝ) - 1 - 2 * (t : ℝ) := by linarith
    have hbern1 : ((r : ℝ) - (s : ℝ) - 2 * (t : ℝ)) / ((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ≤
        (((r : ℝ) + 1 - 2 * (s : ℝ) - 2 * (t : ℝ)) / ((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ))) ^ s :=
      bernoulli_shift_le s hden1_pos (by ring) (by ring)
    have hbern2 : ((r : ℝ) - 1 - (t : ℝ)) / ((r : ℝ) - 1 - 2 * (t : ℝ)) ≤
        (((r : ℝ) - 2 * (t : ℝ)) / ((r : ℝ) - 1 - 2 * (t : ℝ))) ^ t :=
      bernoulli_shift_le t hden2_pos (by ring) (by ring)
    have hcubic : ((r : ℝ) + (s : ℝ) + (t : ℝ) + 1) / ((r : ℝ) + 1) ≤
        (((r : ℝ) - (s : ℝ) - 2 * (t : ℝ)) / ((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ))) *
          (((r : ℝ) - 1 - (t : ℝ)) / ((r : ℝ) - 1 - 2 * (t : ℝ))) := by
      rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpoly : ((r : ℝ) + 1) * (((r : ℝ) - (s : ℝ) - 2 * (t : ℝ)) * ((r : ℝ) - 1 - (t : ℝ))) -
          ((r : ℝ) + (s : ℝ) + (t : ℝ) + 1) *
            (((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) * ((r : ℝ) - 1 - 2 * (t : ℝ))) =
        (2 * (s : ℝ) ^ 2 + 3 * (s : ℝ) * (t : ℝ) + 2 * (t : ℝ) ^ 2 + (s : ℝ) + 2 * (t : ℝ)) *
          ((r : ℝ) - (4 * (s : ℝ) + 2 * (t : ℝ) + 1)) +
        (8 * (s : ℝ) ^ 3 + 12 * (s : ℝ) ^ 2 * (t : ℝ) + 6 * (s : ℝ) * (t : ℝ) ^ 2 +
          4 * (s : ℝ) ^ 2 + 6 * (s : ℝ) * (t : ℝ) + 2 * (t : ℝ) ^ 2 + 2 * (t : ℝ)) := by ring
      have h1 : 0 ≤ (2 * (s : ℝ) ^ 2 + 3 * (s : ℝ) * (t : ℝ) + 2 * (t : ℝ) ^ 2 +
          (s : ℝ) + 2 * (t : ℝ)) * ((r : ℝ) - (4 * (s : ℝ) + 2 * (t : ℝ) + 1)) :=
        mul_nonneg (by positivity) (by linarith)
      have h2 : 0 ≤ 8 * (s : ℝ) ^ 3 + 12 * (s : ℝ) ^ 2 * (t : ℝ) + 6 * (s : ℝ) * (t : ℝ) ^ 2 +
          4 * (s : ℝ) ^ 2 + 6 * (s : ℝ) * (t : ℝ) + 2 * (t : ℝ) ^ 2 + 2 * (t : ℝ) := by positivity
      linarith
    have hstep_ff := fallingFact_step_ratio (a := r + s + t) (k := s + t - 1) (by omega)
    rw [Nat.cast_succ r, show r + 1 + s + t = r + s + t + 1 by omega, hstep_ff]
    have hstep_simpl : (((r + s + t : ℕ) : ℝ) + 1) /
        (((r + s + t : ℕ) : ℝ) - ((s + t - 1 : ℕ) : ℝ)) =
      ((r : ℝ) + (s : ℝ) + (t : ℝ) + 1) / ((r : ℝ) + 1) := by
      have hst_cast : ((s + t - 1 : ℕ) : ℝ) = (s : ℝ) + (t : ℝ) - 1 := by
        have hsub : ((s + t - 1 : ℕ) : ℝ) = ((s + t : ℕ) : ℝ) - ((1 : ℕ) : ℝ) :=
          Nat.cast_sub (by omega : 1 ≤ s + t)
        rw [Nat.cast_add, Nat.cast_one] at hsub; exact hsub
      rw [Nat.cast_add, Nat.cast_add, hst_cast]
      rw [show (r : ℝ) + (s : ℝ) + (t : ℝ) - ((s : ℝ) + (t : ℝ) - 1) = (r : ℝ) + 1 by ring]
    rw [hstep_simpl]
    have hden1_next : (0 : ℝ) < (r : ℝ) + 1 - 2 * (s : ℝ) - 2 * (t : ℝ) := by linarith
    have hden2_next : (0 : ℝ) < (r : ℝ) - 2 * (t : ℝ) := by linarith
    have hrhs_rewrite : ((fallingFact (r + s + t) (s + t - 1) : ℝ) *
          ((((r : ℝ) + 1 - 2 * (s : ℝ) - 2 * (t : ℝ)) / ((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ))) ^ s *
          (((r : ℝ) - 2 * (t : ℝ)) / ((r : ℝ) - 1 - 2 * (t : ℝ))) ^ t)) /
        ((((r : ℝ) + 1 - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s) *
          (((r : ℝ) + 1 - 1 - 2 * (t : ℝ)) ^ t)) =
      (fallingFact (r + s + t) (s + t - 1) : ℝ) /
        ((((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s) * (((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t)) := by
      have hsub_t : (r : ℝ) + 1 - 1 - 2 * (t : ℝ) = (r : ℝ) - 2 * (t : ℝ) := by ring
      rw [hsub_t, div_pow, div_pow]
      field_simp [ne_of_gt hden1_pos, ne_of_gt hden2_pos, ne_of_gt hden1_next, ne_of_gt hden2_next]
    rw [← hrhs_rewrite]
    have hden_next_pos : (0 : ℝ) < (((r : ℝ) + 1 - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s) *
          (((r : ℝ) + 1 - 1 - 2 * (t : ℝ)) ^ t) := by
      have : (0 : ℝ) < (r : ℝ) + 1 - 1 - 2 * (t : ℝ) := by linarith
      positivity
    have hnonneg2 : 0 ≤ ((r : ℝ) - 1 - (t : ℝ)) / ((r : ℝ) - 1 - 2 * (t : ℝ)) :=
      div_nonneg (by linarith) (by linarith)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (hcubic.trans (mul_le_mul hbern1 hbern2 hnonneg2 (by positivity))) hff_pos.le)
      hden_next_pos.le

private theorem sumMultiDelMultiTrans_eq {q s t n B U : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hB : rThreshold s t - 1 ≤ B) (hsn : s + 1 ≤ n) :
    ∑ r ∈ Finset.Icc B U, ((q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t * ((q : ℝ) - 1) ^ r /
          (((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s * ((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t)) *
          (Nat.choose (n - s - 1) r : ℝ) = ((q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t /
          (fallingFact (n + t - 1) (s + t - 1) : ℝ)) *
        ∑ r ∈ Finset.Icc B U, ((fallingFact (r + s + t) (s + t - 1) : ℝ) * ((q : ℝ) - 1) ^ r /
            (((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s * ((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t)) *
            (Nat.choose (n + t - 1) (r + s + t) : ℝ) := by
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hrst_s : 4 * s + 2 * t + 1 ≤ rThreshold s t := le_max_left _ _
  have hrst_t : 6 * t + 2 ≤ rThreshold s t := le_max_right _ _
  have hff_n_pos : (0 : ℝ) < (fallingFact (n + t - 1) (s + t - 1) : ℝ) :=
    Nat.cast_pos.mpr (fallingFact_pos (by omega))
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r hr ↦ ?_
  rcases Finset.mem_Icc.mp hr with ⟨hr1, hr2⟩
  have hden_pos : (0 : ℝ) < ((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s *
        ((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t := by
    have : 4 * (s : ℝ) + 2 * (t : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (by have := hrst_s; have := hr1; omega : 4 * s + 2 * t ≤ r)
    have : 6 * (t : ℝ) + 1 ≤ (r : ℝ) := by
      exact_mod_cast (by have := hrst_t; have := hr1; omega : 6 * t + 1 ≤ r)
    have : (0 : ℝ) < (r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ) := by linarith
    have : (0 : ℝ) < (r : ℝ) - 1 - 2 * (t : ℝ) := by linarith
    positivity
  have hcf := choose_fallingFact_real_eq (N := n - s + 1) (k := s + t - 1) (r := r) (by omega)
    (A := (q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t * ((q : ℝ) - 1) ^ r)
    (D := ((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s * ((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t)
    (by rw [show n - s + 1 + (s + t - 1) - 1 = n + t - 1 by omega]; exact ne_of_gt hff_n_pos)
    (ne_of_gt hden_pos)
  rw [show n - s + 1 - 2 = n - s - 1 by omega,
    show n - s + 1 + (s + t - 1) - 1 = n + t - 1 by omega,
    show r + (s + t - 1) + 1 = r + s + t by omega] at hcf
  calc _ = (q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t * ((q : ℝ) - 1) ^ r *
          ((Nat.choose (n - s - 1) r : ℝ) / (((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s *
              ((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t)) := by ring
    _ = _ := by rw [hcf]; ring

/-- Existence of a threshold $n_0 \ge s + 1$ beyond which $\lambda_{q,s,t,u}(n) \le
\epsilon \cdot \frac{(2s)^s (4qt)^t \nu^*(s, t, u)}{(q - 1)^{s + t}} \cdot
\frac{q^n}{[n + t - 1]_{s + t - 1}}$. -/
theorem exists_thresholdMultiDelMultiTrans {q s t u : ℕ} {ε : ℝ}
    (hq : 2 ≤ q) (hs : 1 ≤ s) (ht : 1 ≤ t) (hu : rThreshold s t - 1 ≤ u) (hε : 0 < ε) :
    ∃ n₀ : ℕ, s + 1 ≤ n₀ ∧ ∀ n ≥ n₀, lambdaMultiDelMultiTrans q s t u n ≤
        ε * (((2 * (s : ℝ)) ^ s * (4 * (q : ℝ) * (t : ℝ)) ^ t * nuMultiDelMultiTrans s t u) /
          ((q : ℝ) - 1) ^ (s + t) *
          ((q : ℝ) ^ n / (fallingFact (n + t - 1) (s + t - 1) : ℝ))) := by
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs;
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hrst_s : 4 * s + 2 * t + 1 ≤ rThreshold s t := le_max_left _ _
  have hrst_t : 6 * t + 2 ≤ rThreshold s t := le_max_right _ _
  have hu_s_real : 4 * (s : ℝ) + 2 * (t : ℝ) ≤ (u : ℝ) := by
    exact_mod_cast (by omega : 4 * s + 2 * t ≤ u)
  have hu_t_real : 6 * (t : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast (by omega : 6 * t + 1 ≤ u)
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hnu_pos : 0 < nuMultiDelMultiTrans s t u := by
    dsimp only [nuMultiDelMultiTrans]
    have hff : (0 : ℝ) < (fallingFact (u + s + t + 1) (s + t - 1) : ℝ) :=
      Nat.cast_pos.mpr (fallingFact_pos (by omega))
    have hd1 : (0 : ℝ) < (u : ℝ) + 1 - 2 * (s : ℝ) - 2 * (t : ℝ) := by linarith
    have hd2 : (0 : ℝ) < (u : ℝ) - 2 * (t : ℝ) := by linarith
    exact div_pos hff (mul_pos (pow_pos hd1 s) (pow_pos hd2 t))
  let c : ℝ := ε * (((2 * (s : ℝ)) ^ s * (4 * (q : ℝ) * (t : ℝ)) ^ t * nuMultiDelMultiTrans s t u) /
    ((q : ℝ) - 1) ^ (s + t))
  have hc_pos : 0 < c := (by positivity); have hc' : 0 < c / (2 : ℝ) ^ (s + t) := by positivity
  refine exists_poly_bound_threshold (nMin := u + s + 1)
    (1 * (q : ℝ) * ((u + 1 : ℕ) : ℝ) * (q : ℝ) ^ u)
    hq (by omega) (by omega : u ≤ u + s + t) hc' (fun n hn ↦ ?_) (fun n hn ↦ ?_)
  · have hff_n_pos : (0 : ℝ) < (fallingFact (n + t - 1) (s + t - 1) : ℝ) :=
    Nat.cast_pos.mpr (fallingFact_pos (by omega))
    have hsub_nonneg : 0 ≤ ((q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t /
        ((q : ℝ) - 1) ^ (s + t)) * (nuMultiDelMultiTrans s t u /
        (fallingFact (n + t - 1) (s + t - 1) : ℝ)) * ∑ r ∈ Finset.range (u + s + t + 1),
        (Nat.choose (n + t - 1) r : ℝ) * ((q : ℝ) - 1) ^ r :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
    have hpos := sum_range_add_Icc_choose_le (m := n - s - 1) (n := n)
      (B := rThreshold s t - 1) (u := u) (Cw := 1)
      (w := fun r ↦ ((2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t) /
        (((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s * ((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t))
      hq (by omega) (by omega) (by omega) le_rfl (fun r hr ↦ by
        have hr_s : 4 * (s : ℝ) + 2 * (t : ℝ) ≤ (r : ℝ) := by
          exact_mod_cast (by have := (Finset.mem_Icc.mp hr).1; omega : 4 * s + 2 * t ≤ r)
        have hr_t : 6 * (t : ℝ) + 1 ≤ (r : ℝ) := by
          exact_mod_cast (by have := (Finset.mem_Icc.mp hr).1; omega : 6 * t + 1 ≤ r)
        have hd1 : (0 : ℝ) < (r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ) := by linarith
        have hd2 : (0 : ℝ) < (r : ℝ) - 1 - 2 * (t : ℝ) := by linarith
        refine ⟨by positivity, (div_le_one (by positivity)).mpr (mul_le_mul
          (pow_le_pow_left₀ (by positivity) (by linarith) s)
          (pow_le_pow_left₀ (by positivity) (by linarith) t) (by positivity) (by positivity))⟩)
    have heq2 : (q : ℝ) * ∑ r ∈ Finset.Icc (rThreshold s t - 1) u,
        (((2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t) / (((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s *
            ((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t)) *
          ((Nat.choose (n - s - 1) r : ℝ) * ((q : ℝ) - 1) ^ r) =
      ∑ r ∈ Finset.Icc (rThreshold s t - 1) u,
        ((q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t * ((q : ℝ) - 1) ^ r /
          (((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s * ((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t)) *
          (Nat.choose (n - s - 1) r : ℝ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
    dsimp only [lambdaMultiDelMultiTrans]; linarith
  · have hff_n_pos : (0 : ℝ) < (fallingFact (n + t - 1) (s + t - 1) : ℝ) :=
    Nat.cast_pos.mpr (fallingFact_pos (by omega))
    have hff_le_pow : (fallingFact (n + t - 1) (s + t - 1) : ℝ) ≤
        (2 : ℝ) ^ (s + t) * (n : ℝ) ^ (u + s + t - u) := by
      rw [show u + s + t - u = s + t by omega]; exact fallingFact_le_pow_succ hs (by omega)
    calc (c / (2 : ℝ) ^ (s + t)) * ((q : ℝ) ^ n / (n : ℝ) ^ (u + s + t - u))
        = c * ((q : ℝ) ^ n / ((2 : ℝ) ^ (s + t) * (n : ℝ) ^ (u + s + t - u))) := by ring
      _ ≤ c * ((q : ℝ) ^ n / (fallingFact (n + t - 1) (s + t - 1) : ℝ)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (pow_nonneg (by positivity) n) hff_n_pos hff_le_pow) hc_pos.le
      _ = _ := by dsimp only [c]; ring

/-- The threshold $n_{q,s,t,u,\epsilon}$ in Theorem IV.3 (`\label{thm_multidelmultitran}`). -/
noncomputable def thresholdMultiDelMultiTrans (q s t u : ℕ) (ε : ℝ) : ℕ := by classical
  exact if h : ∃ n₀ : ℕ, s + 1 ≤ n₀ ∧ ∀ n ≥ n₀, lambdaMultiDelMultiTrans q s t u n ≤
      ε * (((2 * (s : ℝ)) ^ s * (4 * (q : ℝ) * (t : ℝ)) ^ t * nuMultiDelMultiTrans s t u) /
        ((q : ℝ) - 1) ^ (s + t) *
        ((q : ℝ) ^ n / (fallingFact (n + t - 1) (s + t - 1) : ℝ))) then Nat.find h else 0

theorem s_add_one_le_thresholdMultiDelMultiTrans {q s t u : ℕ} {ε : ℝ} (hq : 2 ≤ q)
    (hs : 1 ≤ s) (ht : 1 ≤ t) (hu : rThreshold s t - 1 ≤ u) (hε : 0 < ε) :
    s + 1 ≤ thresholdMultiDelMultiTrans q s t u ε := by
  classical
  have hex := exists_thresholdMultiDelMultiTrans hq hs ht hu hε
  simp only [thresholdMultiDelMultiTrans, hex, ↓reduceDIte]; exact (Nat.find_spec hex).1

theorem thresholdMultiDelMultiTrans_spec {q s t u : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    (ht : 1 ≤ t) (hu : rThreshold s t - 1 ≤ u) (hε : 0 < ε) {n : ℕ}
    (hn : thresholdMultiDelMultiTrans q s t u ε ≤ n) : lambdaMultiDelMultiTrans q s t u n ≤
      ε * (((2 * (s : ℝ)) ^ s * (4 * (q : ℝ) * (t : ℝ)) ^ t * nuMultiDelMultiTrans s t u) /
        ((q : ℝ) - 1) ^ (s + t) * ((q : ℝ) ^ n / (fallingFact (n + t - 1) (s + t - 1) : ℝ))) := by
  classical
  have hex := exists_thresholdMultiDelMultiTrans hq hs ht hu hε
  simp only [thresholdMultiDelMultiTrans, hex, ↓reduceDIte] at hn ⊢
  exact (Nat.find_spec hex).2 n hn

theorem thresholdMultiDelMultiTrans_min {q s t u : ℕ} {ε : ℝ} (hq : 2 ≤ q) (hs : 1 ≤ s)
    (ht : 1 ≤ t) (hu : rThreshold s t - 1 ≤ u) (hε : 0 < ε) {m : ℕ}
    (hm : m < thresholdMultiDelMultiTrans q s t u ε) :
    ¬ (s + 1 ≤ m ∧ ∀ n ≥ m, lambdaMultiDelMultiTrans q s t u n ≤ ε * (((2 * (s : ℝ)) ^ s *
          (4 * (q : ℝ) * (t : ℝ)) ^ t * nuMultiDelMultiTrans s t u) / ((q : ℝ) - 1) ^ (s + t) *
          ((q : ℝ) ^ n / (fallingFact (n + t - 1) (s + t - 1) : ℝ)))) := by
  classical
  have hex := exists_thresholdMultiDelMultiTrans hq hs ht hu hε
  exact Nat.find_min hex (by simpa only [thresholdMultiDelMultiTrans, hex, ↓reduceDIte] using hm)

/-- Equation (18) (`\label{eq_upperbound3}`, line 753). -/
theorem eq_upperbound3 {q s t u n : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (ht : 1 ≤ t)
    (hu : rThreshold s t - 1 ≤ u) (hn : s + 1 ≤ n)
    (C : Finset (List (Fin q))) (hClen : ∀ x ∈ C, x ∈ wordsOfLength q n)
    (hC : IsDelTransCode s t C) : (C.card : ℝ) ≤ lambdaMultiDelMultiTrans q s t u n +
      ((2 * (s : ℝ)) ^ s * (4 * (q : ℝ) * (t : ℝ)) ^ t * nuMultiDelMultiTrans s t u) /
        ((q : ℝ) - 1) ^ (s + t) * ((q : ℝ) ^ n / (fallingFact (n + t - 1) (s + t - 1) : ℝ)) := by
  have hs_real : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have ht_real : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hrst_s : 4 * s + 2 * t + 1 ≤ rThreshold s t := le_max_left _ _
  have hrst_t : 6 * t + 2 ≤ rThreshold s t := le_max_right _ _
  let g : ℕ → ℝ := fun r ↦ 1 / ((((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ) - 1) / (2 * (s : ℝ))) ^ s *
      (((r : ℝ) - 2 * (t : ℝ) - 2) / (4 * (t : ℝ))) ^ t)
  have hg_pos : ∀ r : ℕ, rThreshold s t ≤ r → 0 < g r := fun r hr ↦ by
    dsimp only [g]
    have hry_s : 4 * (s : ℝ) + 2 * (t : ℝ) + 1 ≤ (r : ℝ) := by
      exact_mod_cast (by omega : 4 * s + 2 * t + 1 ≤ r)
    have hry_t : 6 * (t : ℝ) + 2 ≤ (r : ℝ) := by exact_mod_cast (by omega : 6 * t + 2 ≤ r)
    have : (0 : ℝ) < (r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ) - 1 := by linarith
    have : (0 : ℝ) < (r : ℝ) - 2 * (t : ℝ) - 2 := by linarith
    positivity
  have hlp := card_code_le_sum_runCount_weight (s := s) (t := t) (B := rThreshold s t - 1) hq
    hn (by omega) g
    (fun r hr ↦ (hg_pos r (by have := (Finset.mem_Icc.mp hr).1; omega)).le) C hClen hC
    (fun x hx ↦ sum_delTransBall_weight_ge_one (by omega) x (hClen x hx) g
      (fun r hr ↦ (hg_pos r (by omega)).le)
      (fun r ↦ (((r : ℝ) - 1 - 2 * (s : ℝ)) / (2 * (s : ℝ))) ^ s *
        (((r : ℝ) - 2) / (4 * (t : ℝ))) ^ t)
      (fun y hy hry_gt ↦ by
        have hry_ch := runCount_le_add_two_mul_of_mem_delTransBall (s := s) (t := t) hy
        have hrx_ge : max (4 * s + 1) (4 * t + 2) ≤ runCount x := max_le (by omega) (by omega)
        have hrx_s : 4 * (s : ℝ) + 1 ≤ (runCount x : ℝ) := by
          exact_mod_cast (le_max_left _ _).trans hrx_ge
        have hrx_t : 4 * (t : ℝ) + 2 ≤ (runCount x : ℝ) := by
          exact_mod_cast (le_max_right _ _).trans hrx_ge
        have hrx_sub1 : (0 : ℝ) < (runCount x : ℝ) - 1 - 2 * (s : ℝ) := by linarith
        have hrx_sub2 : (0 : ℝ) < (runCount x : ℝ) - 2 := by linarith
        refine ⟨by positivity, card_delTransBall_real_ge x hs ht hrx_ge, ?_⟩
        have hry_s : 4 * (s : ℝ) + 2 * (t : ℝ) + 1 ≤ (runCount y : ℝ) := by
          exact_mod_cast (by omega : 4 * s + 2 * t + 1 ≤ runCount y)
        have hry_t : 6 * (t : ℝ) + 2 ≤ (runCount y : ℝ) := by
          exact_mod_cast (by omega : 6 * t + 2 ≤ runCount y)
        have hry_le : (runCount y : ℝ) ≤ (runCount x : ℝ) + 2 * (t : ℝ) := by
          exact_mod_cast (by omega : runCount y ≤ runCount x + 2 * t)
        dsimp only [g]
        have hf1 : (0 : ℝ) < (runCount y : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ) - 1 := by linarith
        have hf2 : (0 : ℝ) < (runCount y : ℝ) - 2 * (t : ℝ) - 2 := by linarith
        have hfac1 : 0 ≤ ((runCount y : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ) - 1) / (2 * (s : ℝ)) := by
          positivity
        have hfac2 : 0 ≤ ((runCount y : ℝ) - 2 * (t : ℝ) - 2) / (4 * (t : ℝ)) := by positivity
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul
          (pow_le_pow_left₀ hfac1 (div_le_div_of_nonneg_right (by linarith) (by positivity)) s)
          (pow_le_pow_left₀ hfac2 (div_le_div_of_nonneg_right (by linarith) (by positivity)) t)
          (pow_nonneg hfac2 t) (by positivity))))
  rw [sum_Icc_split_of_eq_zero (by omega : rThreshold s t - 1 ≤ u + 1) (fun r hr ↦ by
      rw [Nat.choose_eq_zero_of_lt hr, Nat.cast_zero, zero_mul, zero_mul]), mul_add] at hlp
  have hg_simpl : ∀ r : ℕ, rThreshold s t - 1 ≤ r →
      (q : ℝ) * ((Nat.choose (n - s - 1) r : ℝ) * ((q : ℝ) - 1) ^ r * g (r + 1)) =
        ((q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t * ((q : ℝ) - 1) ^ r /
          (((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s * ((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t)) *
          (Nat.choose (n - s - 1) r : ℝ) := by
    intro r hr; dsimp only [g]; rw [Nat.cast_add, Nat.cast_one, div_pow, div_pow]
    have hr_s : 4 * (s : ℝ) + 2 * (t : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast (by omega : 4 * s + 2 * t ≤ r)
    have hr_t : 6 * (t : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 6 * t + 1 ≤ r)
    have hd1 : (0 : ℝ) < (r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ) := by linarith
    have hd2 : (0 : ℝ) < (r : ℝ) - 1 - 2 * (t : ℝ) := by linarith
    rw [show (r : ℝ) + 1 - 2 * (s : ℝ) - 2 * (t : ℝ) - 1 = (r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ) by
        ring, show (r : ℝ) + 1 - 2 * (t : ℝ) - 2 = (r : ℝ) - 1 - 2 * (t : ℝ) by ring]
    field_simp [pow_ne_zero s (ne_of_gt hd1), pow_ne_zero t (ne_of_gt hd2),
      show (2 * (s : ℝ)) ^ s ≠ 0 by positivity, show (4 * (t : ℝ)) ^ t ≠ 0 by positivity]
  have hmid_eq := (Finset.mul_sum (Finset.Icc (rThreshold s t - 1) u) _ (q : ℝ)).trans
    (Finset.sum_congr rfl fun r hr ↦ hg_simpl r (Finset.mem_Icc.mp hr).1)
  have hff_n_pos : (0 : ℝ) < (fallingFact (n + t - 1) (s + t - 1) : ℝ) :=
    Nat.cast_pos.mpr (fallingFact_pos (by omega))
  have htail_rew : (q : ℝ) * ∑ r ∈ Finset.Icc (u + 1) (n - s - 1),
      (Nat.choose (n - s - 1) r : ℝ) * ((q : ℝ) - 1) ^ r * g (r + 1) =
    ((q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t /
        (fallingFact (n + t - 1) (s + t - 1) : ℝ)) *
      ∑ r ∈ Finset.Icc (u + 1) (n - s - 1),
        ((fallingFact (r + s + t) (s + t - 1) : ℝ) * ((q : ℝ) - 1) ^ r /
          (((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s * ((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t)) *
          (Nat.choose (n + t - 1) (r + s + t) : ℝ) := by
    rw [Finset.mul_sum]; exact (Finset.sum_congr rfl fun r hr ↦ hg_simpl r
      (by have := (Finset.mem_Icc.mp hr).1; omega)).trans
      (sumMultiDelMultiTrans_eq hs ht (by omega) hn)
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  let nu3 := nuMultiDelMultiTrans s t u
  have hrst_u : rThreshold s t ≤ u + 1 := Nat.le_add_of_sub_le hu
  have htail_le := tail_fallingFact_sum_le (M := n - s + 1) (k := s + t - 1) (u := u)
    (A := (q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t) (nu := nu3)
    (D := fun r ↦ ((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s *
      ((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t) hq (by omega) (by positivity) (fun r hr ↦ by
      have hanti := ratioMultiDelMultiTrans_antitone hs ht hrst_u (Finset.mem_Icc.mp hr).1
      rw [show r + (s + t - 1) + 1 = r + s + t by omega]
      refine hanti.trans_eq ?_; dsimp only [nu3, nuMultiDelMultiTrans]
      rw [show u + 1 + s + t = u + s + t + 1 by omega, Nat.cast_add, Nat.cast_one,
        show (u : ℝ) + 1 - 1 - 2 * (t : ℝ) = (u : ℝ) - 2 * (t : ℝ) by ring])
  rw [show n - s + 1 - 2 = n - s - 1 by omega,
    show n - s + 1 + (s + t - 1) - 1 = n + t - 1 by omega, show s + t - 1 + 1 = s + t by omega,
    show u + (s + t - 1) + 2 = u + s + t + 1 by omega] at htail_le
  have htail_eq : ∑ r ∈ Finset.Icc (u + 1) (n - s - 1),
      ((fallingFact (r + (s + t - 1) + 1) (s + t - 1) : ℝ) * ((q : ℝ) - 1) ^ r /
        (((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s * ((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t)) *
        (Nat.choose (n + t - 1) (r + (s + t - 1) + 1) : ℝ) =
    ∑ r ∈ Finset.Icc (u + 1) (n - s - 1),
      ((fallingFact (r + s + t) (s + t - 1) : ℝ) * ((q : ℝ) - 1) ^ r /
        (((r : ℝ) - 2 * (s : ℝ) - 2 * (t : ℝ)) ^ s * ((r : ℝ) - 1 - 2 * (t : ℝ)) ^ t)) *
        (Nat.choose (n + t - 1) (r + s + t) : ℝ) :=
    Finset.sum_congr rfl fun r _ ↦ by rw [show r + (s + t - 1) + 1 = r + s + t by omega]
  rw [htail_eq] at htail_le
  set S3 := ∑ r ∈ Finset.range (u + s + t + 1), (Nat.choose (n + t - 1) r : ℝ) * ((q : ℝ) - 1) ^ r
  have hterm1 : ((q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t * nu3 /
      ((fallingFact (n + t - 1) (s + t - 1) : ℝ) * ((q : ℝ) - 1) ^ (s + t))) *
      ((q : ℝ) ^ (n + t - 1) - S3) =
    ((2 * (s : ℝ)) ^ s * (4 * (q : ℝ) * (t : ℝ)) ^ t * nuMultiDelMultiTrans s t u) /
      ((q : ℝ) - 1) ^ (s + t) * ((q : ℝ) ^ n / (fallingFact (n + t - 1) (s + t - 1) : ℝ)) -
    ((q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t / ((q : ℝ) - 1) ^ (s + t)) *
      (nuMultiDelMultiTrans s t u / (fallingFact (n + t - 1) (s + t - 1) : ℝ)) * S3 := by
    rw [mul_sub, show ((q : ℝ) * (2 * (s : ℝ)) ^ s * (4 * (t : ℝ)) ^ t * nu3 /
        ((fallingFact (n + t - 1) (s + t - 1) : ℝ) * ((q : ℝ) - 1) ^ (s + t))) *
        (q : ℝ) ^ (n + t - 1) = ((2 * (s : ℝ)) ^ s * nu3 /
        ((fallingFact (n + t - 1) (s + t - 1) : ℝ) * ((q : ℝ) - 1) ^ (s + t))) *
        ((4 * (q : ℝ) * (t : ℝ)) ^ t * (q : ℝ) ^ n) by rw [← mul_four_pow_mul_pow_q ht]; ring]
    dsimp only [nu3]; field_simp [ne_of_gt hff_n_pos, ne_of_gt hq1_pos]
  dsimp only [lambdaMultiDelMultiTrans]; rw [hmid_eq, htail_rew] at hlp; linarith

/-- Theorem IV.3 (`\label{thm_multidelmultitran}`, line 726). -/
theorem thm_multidelmultitran {q s t u n : ℕ} {ε : ℝ}
    (hq : 2 ≤ q) (hs : 1 ≤ s) (ht : 1 ≤ t) (hu : rThreshold s t - 1 ≤ u)
    (hε0 : 0 < ε) (hn : thresholdMultiDelMultiTrans q s t u ε ≤ n)
    (C : Finset (List (Fin q))) (hClen : ∀ x ∈ C, x ∈ wordsOfLength q n)
    (hC : IsDelTransCode s t C) : (C.card : ℝ) ≤
      (1 + ε) * (((2 * (s : ℝ)) ^ s * (4 * (q : ℝ) * (t : ℝ)) ^ t * nuMultiDelMultiTrans s t u) /
        ((q : ℝ) - 1) ^ (s + t)) * ((q : ℝ) ^ n / (fallingFact (n + t - 1) (s + t - 1) : ℝ)) := by
  exact ((eq_upperbound3 hq hs ht hu
    ((s_add_one_le_thresholdMultiDelMultiTrans hq hs ht hu hε0).trans hn) C hClen hC).trans
    (add_le_add_left (thresholdMultiDelMultiTrans_spec hq hs ht hu hε0 hn) _)).trans
    (le_of_eq (by ring))

end Papers.arxiv_2507_04806
