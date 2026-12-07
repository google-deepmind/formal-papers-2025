module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hengfeng Liu, Chunming Tang, Cuiling Fan,
   "Capacity-Achieving Codes for Noisy Insertion Channels", arXiv:2509.24161 (v2),
   https://arxiv.org/abs/2509.24161v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24161.Preliminaries

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Component Error-Correcting Codes for Signature Errors

This module formalizes the three component error-correcting code constructions of Section 3 of
Liu, Tang, and Fan, *Capacity-Achieving Codes for Noisy Insertion Channels*
(`arXiv:2509.24161v2`), corresponding to the three signature alteration types of Lemma 1:
1. **Construction 1 (`codeCab`, $C_{(a,b)}(n)$)**: codes correcting up to one point substitution
   by a complementary symbol (Theorem 3, `codeCab_corrects_complPointSub` and
   `codeCab_unique_of_eq_or_complPointSub`), the pigeonhole size lower bound
   $|C_{(a,b)}(n)| \ge \frac{q^{n-2}}{2n}$ (Corollary 4, `exists_card_codeCab_ge`), and the
   explicit $33$-codeword enumeration of $C_{(0,0)}(6)$ for $q = 4$ (Example 4,
   `codeCab_four_six_zero_zero_eq` and `card_codeCab_four_six_zero_zero`).
2. **Construction 2 (`codeCT`, $C_{T(c,d)}(n)$)**: modified $q$-ary Varshamov–Tenengolts codes
   with weight modulus $2q$ and step-indicator syndrome modulus $n$, together with proofs that
   $C_{T(c,d)}(n)$ corrects a single point deletion (`codeCT_corrects_pointDeletion`) and a
   single point insertion (`codeCT_corrects_pointInsertion`).
3. **Definition 6 and Construction 3 (`IsPBoundedSingleDelCode`, `codeSVT`,
   $SVT_{(e,f,g)}(n, P, q)$)**: $P$-bounded single-deletion-correcting codes and $q$-ary shifted
   Varshamov–Tenengolts codes, together with the proof of Lemma 2
   (`isPBoundedSingleDelCode_codeSVT`).

## Main declarations

* `Papers.arxiv_2509_24161.weightSum`, `Papers.arxiv_2509_24161.posWeightSum`,
  `Papers.arxiv_2509_24161.codeCab`: symbol sum $\sum_{i=1}^n u_i$, positional weight sum
  $\sum_{i=1}^n i u_i$, and Construction 1 code $C_{(a,b)}(n)$.
* `Papers.arxiv_2509_24161.codeCab_corrects_complPointSub`,
  `Papers.arxiv_2509_24161.codeCab_unique_of_eq_or_complPointSub`: Theorem 3 unique recovery
  under a point substitution by a complementary symbol.
* `Papers.arxiv_2509_24161.exists_card_codeCab_ge`,
  `Papers.arxiv_2509_24161.example4Codewords`,
  `Papers.arxiv_2509_24161.codeCab_four_six_zero_zero_eq`,
  `Papers.arxiv_2509_24161.card_codeCab_four_six_zero_zero`: Corollary 4 lower bound and exact
  Example 4 enumeration.
* `Papers.arxiv_2509_24161.betaTail`, `Papers.arxiv_2509_24161.betaSeq`,
  `Papers.arxiv_2509_24161.natPosSum`, `Papers.arxiv_2509_24161.vtBetaSyndrome`,
  `Papers.arxiv_2509_24161.codeCT`: step-indicator sequence $\beta(u)$, syndrome
  $\sum_{i=1}^n (i-1)\beta_i$, and Construction 2 code $C_{T(c,d)}(n)$.
* `Papers.arxiv_2509_24161.codeCT_corrects_pointDeletion`,
  `Papers.arxiv_2509_24161.codeCT_corrects_pointInsertion`: single-deletion and
  single-insertion correction for $C_{T(c,d)}(n)$.
* `Papers.arxiv_2509_24161.IsPBoundedSingleDelCode`,
  `Papers.arxiv_2509_24161.svtPosSyndrome`, `Papers.arxiv_2509_24161.svtParitySyndrome`,
  `Papers.arxiv_2509_24161.codeSVT`,
  `Papers.arxiv_2509_24161.isPBoundedSingleDelCode_codeSVT`: Definition 6, Construction 3 code
  $SVT_{(e,f,g)}(n, P, q)$, and Lemma 2.

## Source correspondence

* `Capacity-Achieving_Codes_for_Noisy_Insertion_Channels_20260311164203.tex` (`arXiv:2509.24161v2`):
  * Section 3, Construction 1 (`\label{correct a complementary symbol}`, line 283) and Theorem 3
    (line 290): `weightSum`, `posWeightSum`, `codeCab`, `codeCab_corrects_complPointSub`,
    `codeCab_unique_of_eq_or_complPointSub`.
  * Section 3, Corollary 4 (`\label{cab}`, line 316) and Example 4 (line 322):
    `exists_card_codeCab_ge`, `example4Codewords`, `codeCab_four_six_zero_zero_eq`,
    `card_codeCab_four_six_zero_zero`.
  * Section 3, Construction 2 (`\label{qVT}`, line 343): `betaSeq`, `vtBetaSyndrome`, `codeCT`,
    `codeCT_corrects_pointDeletion`, `codeCT_corrects_pointInsertion`.
  * Section 3, Definition 6 (line 359), Construction 3 (`\label{SVT code}`, line 363), and
    Lemma 2 (line 383): `IsPBoundedSingleDelCode`, `svtPosSyndrome`, `svtParitySyndrome`,
    `codeSVT`, `isPBoundedSingleDelCode_codeSVT`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_24161

/-! ### Construction 1: Codes correcting a complementary point substitution -/

/-- Total symbol weight $\sum_{i=1}^n u_i$ of a sequence $u \in \mathbb{Z}_q^n$. -/
def weightSum {q : ℕ} : List (Fin q) → ℕ
  | [] => 0
  | a :: xs => a.val + weightSum xs

@[simp, grind =]
theorem weightSum_nil (q : ℕ) : weightSum ([] : List (Fin q)) = 0 :=
  rfl

@[simp, grind =]
theorem weightSum_cons {q : ℕ} (a : Fin q) (xs : List (Fin q)) :
    weightSum (a :: xs) = a.val + weightSum xs :=
  rfl

@[simp]
theorem weightSum_append {q : ℕ} (u w : List (Fin q)) :
    weightSum (u ++ w) = weightSum u + weightSum w := by
  induction u with
  | nil => simp
  | cons a us ih =>
    simp only [List.cons_append, weightSum_cons, ih]
    omega

/-- 1-indexed positional weight sum $\sum_{i=1}^n i u_i$ of a sequence $u \in \mathbb{Z}_q^n$. -/
def posWeightSum {q : ℕ} : List (Fin q) → ℕ
  | [] => 0
  | a :: xs => a.val + weightSum xs + posWeightSum xs

@[simp, grind =]
theorem posWeightSum_nil (q : ℕ) : posWeightSum ([] : List (Fin q)) = 0 :=
  rfl

@[simp, grind =]
theorem posWeightSum_cons {q : ℕ} (a : Fin q) (xs : List (Fin q)) :
    posWeightSum (a :: xs) = a.val + weightSum xs + posWeightSum xs :=
  rfl

@[simp]
theorem posWeightSum_append {q : ℕ} (u w : List (Fin q)) :
    posWeightSum (u ++ w) = posWeightSum u + u.length * weightSum w + posWeightSum w := by
  induction u with
  | nil => simp
  | cons a us ih =>
    simp only [List.cons_append, List.length_cons, posWeightSum_cons, weightSum_append, ih]
    ring

/-- The code $C_{(a,b)}(n)$ correcting a point substitution by a complementary symbol
(Construction 1, Equation 8). -/
def codeCab (q n a b : ℕ) : Finset (List (Fin q)) :=
  (wordsOfLength q n).filter fun u ↦
    weightSum u % (2 * q) = a % (2 * q) ∧ posWeightSum u % (q * n) = b % (q * n)

theorem codeCab_def (q n a b : ℕ) :
    codeCab q n a b =
      (wordsOfLength q n).filter fun u ↦
        weightSum u % (2 * q) = a % (2 * q) ∧ posWeightSum u % (q * n) = b % (q * n) :=
  rfl

@[simp, grind =]
theorem mem_codeCab {q n a b : ℕ} {u : List (Fin q)} :
    u ∈ codeCab q n a b ↔
      u.length = n ∧
        weightSum u % (2 * q) = a % (2 * q) ∧
        posWeightSum u % (q * n) = b % (q * n) := by
  simp [codeCab]

/-- Equation (9): replacing symbol $w$ at 0-based index $|u|$ by its complement
$\overline{w} = q - 1 - w$ changes $\sum_{i=1}^n u_i$ by $q - 1 - 2w$. -/
theorem int_weightSum_complPointSub {q : ℕ} (u v : List (Fin q)) (w : Fin q) :
    (weightSum (u ++ [complSymbol w] ++ v) : ℤ) - (weightSum (u ++ [w] ++ v) : ℤ) =
      (q : ℤ) - 1 - 2 * (w.val : ℤ) := by
  have hw : (w.val : ℤ) < (q : ℤ) := by exact_mod_cast w.isLt
  have hrev : ((complSymbol w).val : ℤ) = (q : ℤ) - 1 - (w.val : ℤ) := by
    rw [val_complSymbol]
    omega
  simp only [List.append_assoc, List.singleton_append, weightSum_append, weightSum_cons,
    Nat.cast_add, hrev]
  ring

/-- Equation (10): replacing symbol $w$ at 1-based position $i = |u| + 1$ by its
complement $\overline{w} = q - 1 - w$ changes $\sum_{j=1}^n j u_j$ by $i(q - 1 - 2w)$. -/
theorem int_posWeightSum_complPointSub {q : ℕ} (u v : List (Fin q)) (w : Fin q) :
    (posWeightSum (u ++ [complSymbol w] ++ v) : ℤ) - (posWeightSum (u ++ [w] ++ v) : ℤ) =
      ((u.length : ℤ) + 1) * ((q : ℤ) - 1 - 2 * (w.val : ℤ)) := by
  have hw : (w.val : ℤ) < (q : ℤ) := by exact_mod_cast w.isLt
  have hrev : ((complSymbol w).val : ℤ) = (q : ℤ) - 1 - (w.val : ℤ) := by
    rw [val_complSymbol]
    omega
  simp only [List.append_assoc, List.singleton_append, posWeightSum_append, posWeightSum_cons,
    weightSum_cons, Nat.cast_add, Nat.cast_mul, hrev]
  ring

/-- When $q$ is even, a single complement substitution alters the total weight modulo $2q$, so a
corrupted word cannot have the same weight residue modulo $2q$ as an uncorrupted codeword. -/
theorem weightSum_mod_ne_of_isComplPointSub {q : ℕ} (hq : Even q) {u y : List (Fin q)}
    (hsub : IsComplPointSub u y) :
    weightSum y % (2 * q) ≠ weightSum u % (2 * q) := by
  rcases hsub with ⟨u₁, u₂, w, rfl, rfl⟩
  intro hmod
  have hdiff := int_weightSum_complPointSub u₁ u₂ w
  have hdvd : (2 * (q : ℤ)) ∣
      ((weightSum (u₁ ++ [complSymbol w] ++ u₂) : ℤ) - (weightSum (u₁ ++ [w] ++ u₂) : ℤ)) := by
    have hm : (weightSum (u₁ ++ [complSymbol w] ++ u₂) : ℤ) % (2 * (q : ℤ)) =
        (weightSum (u₁ ++ [w] ++ u₂) : ℤ) % (2 * (q : ℤ)) := by
      exact_mod_cast hmod
    exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hm, sub_self, Int.zero_emod])
  rw [hdiff] at hdvd
  rcases hq with ⟨k, rfl⟩
  rcases hdvd with ⟨m, hm⟩
  have hw_lt : (w.val : ℤ) < ((k + k : ℕ) : ℤ) := by exact_mod_cast w.isLt
  have h1 : (m : ℤ) = 0 := by nlinarith
  have hm0 : ((k + k : ℕ) : ℤ) - 1 - 2 * (w.val : ℤ) = 0 := by
    rw [h1, mul_zero] at hm
    exact hm
  omega

/-- Theorem 3: The code $C_{(a,b)}(n)$ corrects a point substitution by a complementary symbol. -/
theorem codeCab_corrects_complPointSub {q n a b : ℕ} (hq : Even q)
    {u₁ u₂ y : List (Fin q)} (hu₁ : u₁ ∈ codeCab q n a b) (hu₂ : u₂ ∈ codeCab q n a b)
    (h₁ : IsComplPointSub u₁ y) (h₂ : IsComplPointSub u₂ y) :
    u₁ = u₂ := by
  rw [mem_codeCab] at hu₁ hu₂
  rcases h₁ with ⟨p₁, s₁, w₁, rfl, hy₁⟩
  rcases h₂ with ⟨p₂, s₂, w₂, rfl, hy₂⟩
  have hdiff_w₁ := int_weightSum_complPointSub p₁ s₁ w₁
  have hdiff_w₂ := int_weightSum_complPointSub p₂ s₂ w₂
  rw [← hy₁] at hdiff_w₁
  rw [← hy₂] at hdiff_w₂
  have hmod_w :
      ((weightSum (p₁ ++ [w₁] ++ s₁) : ℤ) - (weightSum (p₂ ++ [w₂] ++ s₂) : ℤ)) %
        (2 * (q : ℤ)) = 0 := by
    have hm : (weightSum (p₁ ++ [w₁] ++ s₁) : ℤ) % (2 * (q : ℤ)) =
        (weightSum (p₂ ++ [w₂] ++ s₂) : ℤ) % (2 * (q : ℤ)) := by
      exact_mod_cast hu₁.2.1.trans hu₂.2.1.symm
    rw [Int.sub_emod, hm, sub_self, Int.zero_emod]
  have hdvd_w : (2 * (q : ℤ)) ∣ (2 * ((w₁.val : ℤ) - (w₂.val : ℤ))) := by
    have hlin : 2 * ((w₁.val : ℤ) - (w₂.val : ℤ)) =
        (weightSum (p₁ ++ [w₁] ++ s₁) : ℤ) - (weightSum (p₂ ++ [w₂] ++ s₂) : ℤ) := by
      linarith
    rw [hlin]
    exact Int.dvd_of_emod_eq_zero hmod_w
  have hw_eq : w₁ = w₂ := by
    rcases hdvd_w with ⟨m, hm⟩
    have hw₁ : (w₁.val : ℤ) < (q : ℤ) := by exact_mod_cast w₁.isLt
    have hw₂ : (w₂.val : ℤ) < (q : ℤ) := by exact_mod_cast w₂.isLt
    have hm0 : m = 0 := by nlinarith
    rw [hm0, mul_zero] at hm
    exact Fin.ext (by omega)
  subst hw_eq
  have hdiff_p₁ := int_posWeightSum_complPointSub p₁ s₁ w₁
  have hdiff_p₂ := int_posWeightSum_complPointSub p₂ s₂ w₁
  rw [← hy₁] at hdiff_p₁
  rw [← hy₂] at hdiff_p₂
  have hmod_p :
      ((posWeightSum (p₂ ++ [w₁] ++ s₂) : ℤ) - (posWeightSum (p₁ ++ [w₁] ++ s₁) : ℤ)) %
        ((q : ℤ) * (n : ℤ)) = 0 := by
    have hm : (posWeightSum (p₂ ++ [w₁] ++ s₂) : ℤ) % ((q : ℤ) * (n : ℤ)) =
        (posWeightSum (p₁ ++ [w₁] ++ s₁) : ℤ) % ((q : ℤ) * (n : ℤ)) := by
      exact_mod_cast hu₂.2.2.trans hu₁.2.2.symm
    rw [Int.sub_emod, hm, sub_self, Int.zero_emod]
  have hdvd_p :
      ((q : ℤ) * (n : ℤ)) ∣
        (((p₁.length : ℤ) - (p₂.length : ℤ)) * ((q : ℤ) - 1 - 2 * (w₁.val : ℤ))) := by
    have hlin :
        ((p₁.length : ℤ) - (p₂.length : ℤ)) * ((q : ℤ) - 1 - 2 * (w₁.val : ℤ)) =
          (posWeightSum (p₂ ++ [w₁] ++ s₂) : ℤ) - (posWeightSum (p₁ ++ [w₁] ++ s₁) : ℤ) := by
      linarith
    rw [hlin]
    exact Int.dvd_of_emod_eq_zero hmod_p
  have hp_len : p₁.length = p₂.length := by
    have hlen₁ : p₁.length + 1 + s₁.length = n := by
      have h := hu₁.1
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_cons] at h
      omega
    have hlen₂ : p₂.length + 1 + s₂.length = n := by
      have h := hu₂.1
      simp only [List.append_assoc, List.singleton_append, List.length_append,
        List.length_cons] at h
      omega
    have hw₁ : (w₁.val : ℤ) < (q : ℤ) := by exact_mod_cast w₁.isLt
    rcases hq with ⟨k, rfl⟩
    have hne_zero : ((k + k : ℕ) : ℤ) - 1 - 2 * (w₁.val : ℤ) ≠ 0 := by omega
    rcases hdvd_p with ⟨m, hm⟩
    by_contra hne
    have hm_ne : m ≠ 0 := by
      intro hm0
      rw [hm0, mul_zero] at hm
      rcases mul_eq_zero.mp hm with h1 | h2
      · apply hne
        omega
      · exact hne_zero h2
    have habs_m : 1 ≤ |m| := Int.one_le_abs hm_ne
    have habs_p : |(p₁.length : ℤ) - (p₂.length : ℤ)| ≤ (n : ℤ) - 1 := by
      rw [abs_le]
      constructor <;> omega
    have habs_w : |((k + k : ℕ) : ℤ) - 1 - 2 * (w₁.val : ℤ)| ≤ ((k + k : ℕ) : ℤ) - 1 := by
      rw [abs_le]
      constructor <;> omega
    have hprod_lt :
        |((p₁.length : ℤ) - (p₂.length : ℤ)) * (((k + k : ℕ) : ℤ) - 1 - 2 * (w₁.val : ℤ))| <
          ((k + k : ℕ) : ℤ) * (n : ℤ) := by
      rw [abs_mul]
      have h1 :
          |(p₁.length : ℤ) - (p₂.length : ℤ)| *
            |((k + k : ℕ) : ℤ) - 1 - 2 * (w₁.val : ℤ)| ≤
          ((n : ℤ) - 1) * (((k + k : ℕ) : ℤ) - 1) :=
        mul_le_mul habs_p habs_w (abs_nonneg _) (by omega)
      have h2 : ((n : ℤ) - 1) * (((k + k : ℕ) : ℤ) - 1) < ((k + k : ℕ) : ℤ) * (n : ℤ) := by
        nlinarith
      exact lt_of_le_of_lt h1 h2
    have hprod_ge :
        ((k + k : ℕ) : ℤ) * (n : ℤ) ≤
          |((p₁.length : ℤ) - (p₂.length : ℤ)) * (((k + k : ℕ) : ℤ) - 1 - 2 * (w₁.val : ℤ))| := by
      rw [hm, abs_mul]
      have hpos : 0 ≤ ((k + k : ℕ) : ℤ) * (n : ℤ) := by positivity
      rw [abs_of_nonneg hpos]
      nlinarith
    linarith
  have hy_eq : p₁ ++ [complSymbol w₁] ++ s₁ = p₂ ++ [complSymbol w₁] ++ s₂ :=
    hy₁.symm.trans hy₂
  have hp_eq : p₁ = p₂ := by
    have htake := congrArg (List.take p₁.length) hy_eq
    simp only [List.append_assoc, List.take_left] at htake
    have hp_len' : p₂.length = p₁.length := hp_len.symm
    conv_rhs at htake => rw [← hp_len', List.take_left]
    exact htake
  subst hp_eq
  have hs_eq : s₁ = s₂ := by
    simpa using hy_eq
  rw [hs_eq]

/-- Up-to-one-error uniqueness for $C_{(a,b)}(n)$: if $u_1, u_2 \in C_{(a,b)}(n)$ both transform
into $y$ by either $0$ or $1$ complementary point substitution, then $u_1 = u_2$. -/
theorem codeCab_unique_of_eq_or_complPointSub {q n a b : ℕ} (hq : Even q)
    {u₁ u₂ y : List (Fin q)} (hu₁ : u₁ ∈ codeCab q n a b) (hu₂ : u₂ ∈ codeCab q n a b)
    (h₁ : y = u₁ ∨ IsComplPointSub u₁ y) (h₂ : y = u₂ ∨ IsComplPointSub u₂ y) :
    u₁ = u₂ := by
  rcases h₁ with rfl | h₁
  · rcases h₂ with rfl | h₂
    · rfl
    · exfalso
      have hmod : weightSum y % (2 * q) = weightSum u₂ % (2 * q) :=
        (mem_codeCab.mp hu₁).2.1.trans (mem_codeCab.mp hu₂).2.1.symm
      exact weightSum_mod_ne_of_isComplPointSub hq h₂ hmod
  · rcases h₂ with rfl | h₂
    · exfalso
      have hmod : weightSum y % (2 * q) = weightSum u₁ % (2 * q) :=
        (mem_codeCab.mp hu₂).2.1.trans (mem_codeCab.mp hu₁).2.1.symm
      exact weightSum_mod_ne_of_isComplPointSub hq h₁ hmod
    · exact codeCab_corrects_complPointSub hq hu₁ hu₂ h₁ h₂

/-! ### Corollary 4 and Example 4 -/

/-- Pigeonhole principle lower bound for $C_{(a,b)}(n)$ (Corollary 4): for any
$q \ge 1$ and $n \ge 1$, there exist $a < 2q$ and $b < qn$ such that
$|C_{(a,b)}(n)| \ge \frac{q^{n-2}}{2n}$. -/
theorem exists_card_codeCab_ge {q n : ℕ} (hq : 1 ≤ q) (hn : 1 ≤ n) :
    ∃ a < 2 * q, ∃ b < q * n,
      ((q : ℝ) ^ ((n : ℝ) - 2)) / (2 * (n : ℝ)) ≤ ((codeCab q n a b).card : ℝ) := by
  let idxSet : Finset (ℕ × ℕ) := Finset.Iio (2 * q) ×ˢ Finset.Iio (q * n)
  have hidx_nonempty : idxSet.Nonempty := by
    refine ⟨(0, 0), ?_⟩
    simp only [idxSet, Finset.mem_product, Finset.mem_Iio]
    exact ⟨by omega, Nat.mul_pos hq hn⟩
  have hidx_card : idxSet.card = 2 * q * (q * n) := by
    simp [idxSet]
  have hsum :
      (wordsOfLength q n).card ≤ ∑ p ∈ idxSet, (codeCab q n p.1 p.2).card := by
    have hsub :
        wordsOfLength q n ⊆ idxSet.biUnion (fun p ↦ codeCab q n p.1 p.2) := by
      intro u hu
      rw [mem_wordsOfLength] at hu
      rw [Finset.mem_biUnion]
      refine ⟨(weightSum u % (2 * q), posWeightSum u % (q * n)), ?_, ?_⟩
      · simp only [idxSet, Finset.mem_product, Finset.mem_Iio]
        exact ⟨Nat.mod_lt _ (by omega), Nat.mod_lt _ (by nlinarith)⟩
      · rw [mem_codeCab]
        refine ⟨hu, ?_, ?_⟩
        · rw [Nat.mod_mod]
        · rw [Nat.mod_mod]
    exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  rw [card_wordsOfLength] at hsum
  have hsum' :
      ∑ _ ∈ idxSet, (q ^ n : ℕ) ≤ ∑ p ∈ idxSet, idxSet.card * (codeCab q n p.1 p.2).card := by
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum]
    exact Nat.mul_le_mul_left idxSet.card hsum
  obtain ⟨p, hp, hmax⟩ := Finset.exists_le_of_sum_le hidx_nonempty hsum'
  simp only [idxSet, Finset.mem_product, Finset.mem_Iio] at hp
  refine ⟨p.1, hp.1, p.2, hp.2, ?_⟩
  rw [hidx_card] at hmax
  have hmax_real : ((q : ℝ) ^ n) ≤ (2 * (q : ℝ) * ((q : ℝ) * (n : ℝ))) *
      ((codeCab q n p.1 p.2).card : ℝ) := by
    exact_mod_cast hmax
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hrpow : (q : ℝ) ^ ((n : ℝ) - 2) = ((q : ℝ) ^ n) / ((q : ℝ) * (q : ℝ)) := by
    rw [Real.rpow_sub hq_pos, Real.rpow_natCast, Real.rpow_two, sq]
  rw [hrpow, div_div]
  rw [div_le_iff₀ (by positivity)]
  linarith

/-- The explicit list of $33$ codewords of $C_{(0,0)}(6)$ over $\mathbb{Z}_4$ from Example 4. -/
def example4Codewords : List (List (Fin 4)) :=
  [[0, 0, 0, 0, 0, 0], [0, 3, 2, 3, 0, 0], [0, 3, 3, 1, 1, 0], [1, 1, 3, 3, 0, 0],
   [1, 2, 2, 2, 1, 0], [1, 2, 3, 0, 2, 0], [1, 2, 3, 1, 0, 1], [1, 3, 0, 3, 1, 0],
   [1, 3, 1, 1, 2, 0], [1, 3, 1, 2, 0, 1], [1, 3, 2, 0, 1, 1], [2, 0, 3, 2, 1, 0],
   [2, 1, 1, 3, 1, 0], [2, 1, 2, 1, 2, 0], [2, 1, 2, 2, 0, 1], [2, 1, 3, 0, 1, 1],
   [2, 2, 0, 2, 2, 0], [2, 2, 0, 3, 0, 1], [2, 2, 1, 0, 3, 0], [2, 2, 1, 1, 1, 1],
   [2, 2, 2, 0, 0, 2], [2, 3, 0, 0, 2, 1], [2, 3, 0, 1, 0, 2], [3, 0, 1, 2, 2, 0],
   [3, 0, 1, 3, 0, 1], [3, 0, 2, 0, 3, 0], [3, 0, 2, 1, 1, 1], [3, 0, 3, 0, 0, 2],
   [3, 1, 0, 1, 3, 0], [3, 1, 0, 2, 1, 1], [3, 1, 1, 0, 2, 1], [3, 1, 1, 1, 0, 2],
   [3, 2, 0, 0, 1, 2]]

/-- Verification of Example 4: `example4Codewords` consists of $33$ distinct sequences, each
belonging to $C_{(0,0)}(6)$ over $\mathbb{Z}_4$. -/
theorem example4Codewords_valid :
    example4Codewords.length = 33 ∧
      example4Codewords.Nodup ∧
      ∀ u ∈ example4Codewords,
        u.length = 6 ∧ weightSum u % 8 = 0 ∧ posWeightSum u % 24 = 0 := by
  decide

private lemma mem_example4Codewords_of_mem_codeCab_tuple :
    ∀ a b c d e f : Fin 4,
      (a.val + b.val + c.val + d.val + e.val + f.val) % 8 = 0 →
      (a.val + 2 * b.val + 3 * c.val + 4 * d.val + 5 * e.val + 6 * f.val) % 24 = 0 →
      [a, b, c, d, e, f] ∈ example4Codewords := by
  decide

/-- Verification of Example 4: `example4Codewords` is the complete list of all $33$ codewords of
$C_{(0,0)}(6)$ over $\mathbb{Z}_4$. -/
theorem codeCab_four_six_zero_zero_eq :
    codeCab 4 6 0 0 = example4Codewords.toFinset := by
  have hval := example4Codewords_valid
  ext u
  rw [mem_codeCab, List.mem_toFinset]
  constructor
  · rintro ⟨hlen, hw, hp⟩
    match u with
    | [a, b, c, d, e, f] =>
      have hw' : (a.val + b.val + c.val + d.val + e.val + f.val) % 8 = 0 := by
        simpa [weightSum, Nat.add_assoc] using hw
      have hp' :
          (a.val + 2 * b.val + 3 * c.val + 4 * d.val + 5 * e.val + 6 * f.val) % 24 = 0 := by
        have hpos :
            posWeightSum ([a, b, c, d, e, f] : List (Fin 4)) =
              a.val + 2 * b.val + 3 * c.val + 4 * d.val + 5 * e.val + 6 * f.val := by
          simp only [posWeightSum, weightSum]
          ring
        simpa [hpos] using hp
      exact mem_example4Codewords_of_mem_codeCab_tuple a b c d e f hw' hp'
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hlen
  · intro hu
    exact hval.2.2 u hu

/-- Verification of Example 4: $|C_{(0,0)}(6)| = 33$ for $q = 4$. -/
theorem card_codeCab_four_six_zero_zero :
    (codeCab 4 6 0 0).card = 33 := by
  have hval := example4Codewords_valid
  rw [codeCab_four_six_zero_zero_eq, List.toFinset_card_of_nodup hval.2.1, hval.1]

/-- Verification of Example 4: $|C_{(0,0)}(6)| \ge 33 > \frac{4^4}{12}$ for $q = 4$. -/
theorem card_codeCab_four_six_zero_zero_ge :
    33 ≤ (codeCab 4 6 0 0).card :=
  card_codeCab_four_six_zero_zero.ge

/-! ### Step-indicator sequence $\beta(x)$ and deletion decomposition -/

/-- Auxiliary step-indicator sequence for the tail of a sequence after previous symbol `prev`:
records $1$ if `prev ≤ b` and $0$ if `b < prev`. -/
def betaTail {q : ℕ} (prev : Fin q) : List (Fin q) → List ℕ
  | [] => []
  | b :: xs => (if prev ≤ b then 1 else 0) :: betaTail b xs

@[simp, grind =]
theorem betaTail_nil {q : ℕ} (prev : Fin q) : betaTail prev ([] : List (Fin q)) = [] :=
  rfl

@[simp, grind =]
theorem betaTail_cons {q : ℕ} (prev b : Fin q) (xs : List (Fin q)) :
    betaTail prev (b :: xs) = (if prev ≤ b then 1 else 0) :: betaTail b xs :=
  rfl

@[simp, grind =]
theorem length_betaTail {q : ℕ} (prev : Fin q) (xs : List (Fin q)) :
    (betaTail prev xs).length = xs.length := by
  induction xs generalizing prev with
  | nil => rfl
  | cons b xs ih => simp [ih b]

theorem mem_betaTail_le_one {q : ℕ} (prev : Fin q) (xs : List (Fin q)) :
    ∀ c ∈ betaTail prev xs, c ≤ 1 := by
  induction xs generalizing prev with
  | nil => simp
  | cons b xs ih =>
    intro c hc
    simp only [betaTail_cons, List.mem_cons] at hc
    rcases hc with rfl | hc
    · split_ifs <;> omega
    · exact ih b c hc

/-- The binary step-indicator sequence $\beta(x) = (\beta_1, \dots, \beta_n) \in \{0, 1\}^n$
(Constructions 2, 3, and 5), where $\beta_1 = 1$ and $\beta_i = 1$ if $x_i \ge x_{i-1}$ and
$0$ if $x_i < x_{i-1}$ for $2 \le i \le n$. -/
def betaSeq {q : ℕ} : List (Fin q) → List ℕ
  | [] => []
  | a :: xs => 1 :: betaTail a xs

@[simp, grind =]
theorem betaSeq_nil (q : ℕ) : betaSeq ([] : List (Fin q)) = [] :=
  rfl

@[simp, grind =]
theorem betaSeq_cons {q : ℕ} (a : Fin q) (xs : List (Fin q)) :
    betaSeq (a :: xs) = 1 :: betaTail a xs :=
  rfl

@[simp, grind =]
theorem length_betaSeq {q : ℕ} (x : List (Fin q)) : (betaSeq x).length = x.length := by
  cases x with
  | nil => rfl
  | cons a xs => simp

theorem mem_betaSeq_le_one {q : ℕ} (x : List (Fin q)) :
    ∀ c ∈ betaSeq x, c ≤ 1 := by
  cases x with
  | nil => simp
  | cons a xs =>
    intro c hc
    simp only [betaSeq_cons, List.mem_cons] at hc
    rcases hc with rfl | hc
    · omega
    · exact mem_betaTail_le_one a xs c hc

/-- 1-indexed positional sum $\sum_{i=1}^m i b_i$ of a natural-number sequence. -/
def natPosSum : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + bs.sum + natPosSum bs

@[simp, grind =]
theorem natPosSum_nil : natPosSum [] = 0 :=
  rfl

@[simp, grind =]
theorem natPosSum_cons (b : ℕ) (bs : List ℕ) :
    natPosSum (b :: bs) = b + bs.sum + natPosSum bs :=
  rfl

@[simp]
theorem natPosSum_append (u w : List ℕ) :
    natPosSum (u ++ w) = natPosSum u + u.length * w.sum + natPosSum w := by
  induction u with
  | nil => simp
  | cons b us ih =>
    simp only [List.cons_append, List.length_cons, natPosSum_cons, List.sum_append, ih]
    ring

/-! ### Structural decomposition of equal single-deletion descendants -/

/-- If two equal-length lists $x$ and $y$ yield the same list after deleting index $k_1$ from $x$
and index $k_2$ from $y$ ($k_1 \le k_2 < |x|$), then $x = u ++ [v_1] ++ m ++ w$ and
$y = u ++ m ++ [v_2] ++ w$ with $|u| = k_1$ and $|m| = k_2 - k_1$. -/
theorem exists_append_of_eraseIdx_eq {α : Type*} {x y : List α} {k₁ k₂ : ℕ}
    (hlen : x.length = y.length) (hle : k₁ ≤ k₂) (hk₂ : k₂ < x.length)
    (heq : x.eraseIdx k₁ = y.eraseIdx k₂) :
    ∃ (u m w : List α) (v₁ v₂ : α),
      u.length = k₁ ∧
      m.length = k₂ - k₁ ∧
      x = u ++ [v₁] ++ m ++ w ∧
      y = u ++ m ++ [v₂] ++ w := by
  induction k₁ generalizing x y k₂ with
  | zero =>
    cases x with
    | nil =>
      simp only [List.length_nil] at hk₂
      omega
    | cons v₁ xs =>
      have hk₂_y : k₂ < y.length := hlen ▸ hk₂
      let m := y.take k₂
      let v₂ := y[k₂]'hk₂_y
      let w := y.drop (k₂ + 1)
      have hy_split : y = m ++ [v₂] ++ w := by
        simp [m, v₂, w]
      have hm_len : m.length = k₂ := List.length_take_of_le hk₂_y.le
      have hy_erase : y.eraseIdx k₂ = m ++ w := by
        rw [hy_split, ← hm_len, List.append_assoc, List.singleton_append,
          List.eraseIdx_append_of_length_le (le_rfl)]
        simp
      rw [List.eraseIdx_zero, hy_erase] at heq
      refine ⟨[], m, w, v₁, v₂, rfl, by omega, ?_, ?_⟩
      · simpa using congrArg (v₁ :: ·) heq
      · simp [hy_split]
  | succ k₁ ih =>
    cases k₂ with
    | zero => omega
    | succ k₂ =>
      cases x with
      | nil =>
        simp only [List.length_nil] at hk₂
        omega
      | cons a xs =>
        cases y with
        | nil =>
          simp only [List.length_nil, List.length_cons] at hlen
          omega
        | cons b ys =>
          simp only [List.eraseIdx_cons_succ, List.cons.injEq] at heq
          rcases heq with ⟨rfl, heq'⟩
          obtain ⟨u, m, w, v₁, v₂, hu_len, hm_len, hxs, hys⟩ :=
            ih (by simpa using hlen) (by omega) (by simpa using hk₂) heq'
          refine ⟨a :: u, m, w, v₁, v₂, by simp [hu_len], by omega, ?_, ?_⟩
          · simp [hxs]
          · simp [hys]

/-! ### Binary VT and $P$-bounded SVT uniqueness on $\{0, 1\}$-sequences -/

private lemma sum_le_length_of_le_one (m : List ℕ) (hm : ∀ c ∈ m, c ≤ 1) :
    m.sum ≤ m.length := by
  induction m with
  | nil => simp
  | cons c ms ih =>
    have hc : c ≤ 1 := hm c List.mem_cons_self
    have hms := ih (fun x hx ↦ hm x (List.mem_cons_of_mem c hx))
    simp only [List.sum_cons, List.length_cons]
    omega

private lemma eq_zero_of_add_mod_eq {x d M : ℕ} (hd : d < M) (h : (x + d) % M = x % M) :
    d = 0 := by
  have hposM : 0 < M := lt_of_le_of_lt (Nat.zero_le _) hd
  have h1 : (x % M + d) % M = x % M := by
    rwa [← Nat.mod_add_mod] at h
  have hx : x % M < M := Nat.mod_lt _ hposM
  by_cases hsum : x % M + d < M
  · rw [Nat.mod_eq_of_lt hsum] at h1
    omega
  · have hlt : x % M + d - M < M := by omega
    have heq : (x % M + d) % M = x % M + d - M := by
      have hge : M ≤ x % M + d := by omega
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]
    rw [heq] at h1
    omega

private lemma eq_of_binary_shift_natPosSum_mod_eq {u m w : List ℕ} {b M : ℕ}
    (hb : b ≤ 1) (hm : ∀ c ∈ m, c ≤ 1) (hM : m.length < M)
    (hmod : natPosSum (u ++ [b] ++ m ++ w) % M = natPosSum (u ++ m ++ [b] ++ w) % M) :
    [b] ++ m = m ++ [b] := by
  have hpos₁ :
      natPosSum (u ++ [b] ++ m ++ w) =
        natPosSum u + u.length * (b + m.sum) + (b + m.sum + natPosSum m) +
          (u.length + 1 + m.length) * w.sum + natPosSum w := by
    simp only [List.append_assoc, List.singleton_append, natPosSum_append, natPosSum_cons,
      List.sum_append, List.sum_cons, List.length_cons]
    ring
  have hpos₂ :
      natPosSum (u ++ m ++ [b] ++ w) =
        natPosSum u + u.length * (m.sum + b) + (natPosSum m + m.length * b + b) +
          (u.length + 1 + m.length) * w.sum + natPosSum w := by
    rw [show u ++ m ++ [b] ++ w = u ++ (m ++ [b]) ++ w by simp]
    simp only [List.append_assoc, List.singleton_append, natPosSum_append, natPosSum_cons,
      List.sum_append, List.sum_cons]
    ring
  have hsum_le : m.sum ≤ m.length := sum_le_length_of_le_one m hm
  interval_cases b
  · have hdiff :
        natPosSum (u ++ [0] ++ m ++ w) = natPosSum (u ++ m ++ [0] ++ w) + m.sum := by
      rw [hpos₁, hpos₂]
      ring
    have hmsum_zero : m.sum = 0 := by
      have hm1 : (natPosSum (u ++ m ++ [0] ++ w) + m.sum) % M =
          natPosSum (u ++ m ++ [0] ++ w) % M := by
        rw [← hdiff, hmod]
      exact eq_zero_of_add_mod_eq (hsum_le.trans_lt hM) hm1
    have hall_zero : ∀ c ∈ m, c = 0 := by
      intro c hc
      have hle : c ≤ m.sum := List.le_sum_of_mem hc
      omega
    clear hpos₁ hpos₂ hdiff hmod hsum_le hM
    induction m with
    | nil => rfl
    | cons c ms ih =>
      have hc0 : c = 0 := hall_zero c List.mem_cons_self
      subst hc0
      have ih' := ih (fun x hx ↦ hm x (List.mem_cons_of_mem 0 hx))
        (by simpa using hmsum_zero) (fun x hx ↦ hall_zero x (List.mem_cons_of_mem 0 hx))
      simpa using congrArg (0 :: ·) ih'
  · have hdiff :
        natPosSum (u ++ m ++ [1] ++ w) =
          natPosSum (u ++ [1] ++ m ++ w) + (m.length - m.sum) := by
      have hsub : m.length + m.sum - m.sum = m.length := Nat.add_sub_cancel m.length m.sum
      rw [hpos₁, hpos₂]
      zify [hsum_le]
      ring
    have hrem_zero : m.length - m.sum = 0 := by
      have hm1 : (natPosSum (u ++ [1] ++ m ++ w) + (m.length - m.sum)) % M =
          natPosSum (u ++ [1] ++ m ++ w) % M := by
        rw [← hdiff, hmod]
      exact eq_zero_of_add_mod_eq (by omega) hm1
    have hmsum_eq : m.sum = m.length := by omega
    have hall_one : ∀ c ∈ m, c = 1 := by
      clear hpos₁ hpos₂ hdiff hmod hrem_zero hM hsum_le
      induction m with
      | nil => simp
      | cons c ms ih =>
        have hc : c ≤ 1 := hm c List.mem_cons_self
        have hms : ms.sum ≤ ms.length :=
          sum_le_length_of_le_one ms (fun x hx ↦ hm x (List.mem_cons_of_mem c hx))
        simp only [List.sum_cons, List.length_cons] at hmsum_eq
        have hc1 : c = 1 := by omega
        intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact hc1
        · exact ih (fun y hy ↦ hm y (List.mem_cons_of_mem c hy)) (by omega) x hx
    clear hpos₁ hpos₂ hdiff hmod hrem_zero hM hsum_le
    induction m with
    | nil => rfl
    | cons c ms ih =>
      have hc1 : c = 1 := hall_one c List.mem_cons_self
      subst hc1
      have ih' := ih (fun x hx ↦ hm x (List.mem_cons_of_mem 1 hx))
        (by
          simp only [List.sum_cons, List.length_cons] at hmsum_eq
          omega)
        (fun x hx ↦ hall_one x (List.mem_cons_of_mem 1 hx))
      simpa using congrArg (1 :: ·) ih'

/-- If two $\{0, 1\}$-sequences $\beta_1, \beta_2$ of equal length yield the same sequence after
deleting index $k_1$ from $\beta_1$ and index $k_2$ from $\beta_2$ with $|k_1 - k_2| < M$, have the
same parity $\sum \beta_1 \equiv \sum \beta_2 \pmod 2$, and satisfy
$\sum i \beta_{1,i} \equiv \sum i \beta_{2,i} \pmod M$, then $\beta_1 = \beta_2$. -/
theorem eq_of_eraseIdx_eq_of_natPosSum_mod_eq {β₁ β₂ : List ℕ} {k₁ k₂ M : ℕ}
    (hβ₁ : ∀ c ∈ β₁, c ≤ 1) (hβ₂ : ∀ c ∈ β₂, c ≤ 1)
    (hlen : β₁.length = β₂.length) (hk₁ : k₁ < β₁.length) (hk₂ : k₂ < β₁.length)
    (hdist : k₁ ≤ k₂ + (M - 1) ∧ k₂ ≤ k₁ + (M - 1) ∧ 1 ≤ M)
    (heq : β₁.eraseIdx k₁ = β₂.eraseIdx k₂)
    (hpar : β₁.sum % 2 = β₂.sum % 2)
    (hpos : natPosSum β₁ % M = natPosSum β₂ % M) :
    β₁ = β₂ := by
  have aux :
      ∀ {A B : List ℕ} {i₁ i₂ : ℕ},
        (∀ c ∈ A, c ≤ 1) → (∀ c ∈ B, c ≤ 1) →
        A.length = B.length → i₁ ≤ i₂ → i₂ < A.length → i₂ - i₁ < M →
        A.eraseIdx i₁ = B.eraseIdx i₂ →
        A.sum % 2 = B.sum % 2 →
        natPosSum A % M = natPosSum B % M →
        A = B := by
    intro A B i₁ i₂ hA hB hAB hi₁₂ hi₂ hdiff herase hsum hnat
    obtain ⟨u, m, w, b₁, b₂, _, hm_len, rfl, rfl⟩ :=
      exists_append_of_eraseIdx_eq hAB hi₁₂ hi₂ herase
    have hb₁ : b₁ ≤ 1 := hA b₁ (by simp)
    have hb₂ : b₂ ≤ 1 := hB b₂ (by simp)
    have hm : ∀ c ∈ m, c ≤ 1 := fun c hc ↦ hA c (by simp [hc])
    have hb_eq : b₁ = b₂ := by
      simp only [List.append_assoc, List.singleton_append, List.sum_append, List.sum_cons] at hsum
      omega
    subst hb_eq
    have hmid := eq_of_binary_shift_natPosSum_mod_eq hb₁ hm (hm_len ▸ hdiff) hnat
    simpa [List.append_assoc] using congrArg (fun z ↦ u ++ (z ++ w)) hmid
  rcases le_total k₁ k₂ with hle | hle
  · exact aux hβ₁ hβ₂ hlen hle hk₂ (by omega) heq hpar hpos
  · exact (aux hβ₂ hβ₁ hlen.symm hle (hlen ▸ hk₁) (by omega) heq.symm hpar.symm hpos.symm).symm

/-! ### Effect of a symbol deletion on `betaTail` and `betaSeq` -/

private lemma step_triangle_choice {q : ℕ} (a v b : Fin q) :
    (if a ≤ b then (1 : ℕ) else 0) = (if v ≤ b then 1 else 0) ∨
      (if a ≤ b then (1 : ℕ) else 0) = (if a ≤ v then 1 else 0) := by
  by_cases hab : a ≤ b
  · by_cases hvb : v ≤ b
    · left
      simp [hab, hvb]
    · right
      have hav : a ≤ v := hab.trans (not_le.mp hvb).le
      simp [hab, hav]
  · by_cases hvb : v ≤ b
    · right
      have hav : ¬ a ≤ v := fun h ↦ hab (h.trans hvb)
      simp [hab, hav]
    · left
      simp [hab, hvb]

private lemma betaTail_eraseIdx_exists {q : ℕ} (prev : Fin q) (xs : List (Fin q)) (k : ℕ)
    (hk : k < xs.length) :
    ∃ k' : ℕ, (k' = k ∨ k' = k + 1) ∧ k' < xs.length ∧
      betaTail prev (xs.eraseIdx k) = (betaTail prev xs).eraseIdx k' := by
  induction xs generalizing prev k with
  | nil =>
    simp only [List.length_nil] at hk
    omega
  | cons v ws ih =>
    cases k with
    | zero =>
      cases ws with
      | nil =>
        exact ⟨0, Or.inl rfl, by simp, rfl⟩
      | cons b ys =>
        simp only [List.eraseIdx_zero, betaTail_cons]
        rcases step_triangle_choice prev v b with h1 | h2
        · refine ⟨0, Or.inl rfl, by simp, ?_⟩
          simp [h1]
        · refine ⟨1, Or.inr rfl, by simp, ?_⟩
          simp [h2]
    | succ k =>
      have hk_ws : k < ws.length := by simpa using hk
      obtain ⟨k', hk'_cases, hk'_lt, hk'_eq⟩ := ih v k hk_ws
      refine ⟨k' + 1, ?_, by simpa using hk'_lt, ?_⟩
      · rcases hk'_cases with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp [betaTail_cons, hk'_eq]

/-- Deleting symbol index $k$ ($k < |x|$, $|x| \ge 2$) from a word $x \in \mathbb{Z}_q^n$ deletes
a single bit at index $k'$ from `(betaSeq x).tail`, where:
- if $k = 0$, $k' = 0$;
- if $k \ge 1$, $k' \in \{k - 1, k\}$ and $k' < |x| - 1$. -/
theorem betaSeq_tail_eraseIdx_exists {q : ℕ} (x : List (Fin q)) (k : ℕ)
    (hx : 2 ≤ x.length) (hk : k < x.length) :
    ∃ k' : ℕ, (k' = k - 1 ∨ k' = k) ∧ k' < x.length - 1 ∧
      (betaSeq (x.eraseIdx k)).tail = ((betaSeq x).tail).eraseIdx k' := by
  cases x with
  | nil =>
    simp only [List.length_nil] at hx
    omega
  | cons a xs =>
    cases k with
    | zero =>
      cases xs with
      | nil =>
        simp only [List.length_singleton] at hx
        omega
      | cons b ys =>
        refine ⟨0, Or.inl rfl, by simp, ?_⟩
        rfl
    | succ k =>
      have hk_xs : k < xs.length := by simpa using hk
      obtain ⟨k', hk'_cases, hk'_lt, hk'_eq⟩ := betaTail_eraseIdx_exists a xs k hk_xs
      refine ⟨k', ?_, by simpa using hk'_lt, ?_⟩
      · rcases hk'_cases with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simpa using hk'_eq

/-- Deleting symbol index $k$ ($k < |x|$) from $x \in \mathbb{Z}_q^n$ deletes a single bit at
index $k' \in \{k, k + 1\}$ from $\beta(x) = \mathrm{betaSeq}\; x$. -/
theorem betaSeq_eraseIdx_exists {q : ℕ} (x : List (Fin q)) (k : ℕ) (hk : k < x.length) :
    ∃ k' : ℕ, (k' = k ∨ k' = k + 1) ∧ k' < x.length ∧
      betaSeq (x.eraseIdx k) = (betaSeq x).eraseIdx k' := by
  cases x with
  | nil =>
    simp only [List.length_nil] at hk
    omega
  | cons a xs =>
    cases k with
    | zero =>
      cases xs with
      | nil =>
        exact ⟨0, Or.inl rfl, by simp, rfl⟩
      | cons b ys =>
        exact ⟨1, Or.inr rfl, by simp, rfl⟩
    | succ k =>
      have hk_xs : k < xs.length := by simpa using hk
      obtain ⟨k', hk'_cases, hk'_lt, hk'_eq⟩ := betaTail_eraseIdx_exists a xs k hk_xs
      refine ⟨k' + 1, ?_, by simpa using hk'_lt, ?_⟩
      · rcases hk'_cases with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
      · simp [betaSeq_cons, hk'_eq]

/-! ### Uniqueness of $q$-ary word recovery from `(x.eraseIdx k, v, betaSeq x)` -/

private lemma all_eq_of_cons_eq_append {α : Type*} {b₀ b₁ : α} {L : List α}
    (h : b₀ :: L = L ++ [b₁]) : (∀ x ∈ L, x = b₀) ∧ b₁ = b₀ := by
  induction L generalizing b₀ with
  | nil =>
    simp only [List.nil_append, List.cons.injEq, and_true] at h
    exact ⟨by simp, h.symm⟩
  | cons c L' ih =>
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htail⟩
    obtain ⟨hall, hb₁⟩ := ih htail
    refine ⟨?_, hb₁⟩
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · exact hall x hx

private lemma betaTail_append {q : ℕ} (prev : Fin q) (u : List (Fin q)) (a : Fin q)
    (w : List (Fin q)) :
    betaTail prev (u ++ a :: w) =
      betaTail prev (u ++ [a]) ++ betaTail a w := by
  induction u generalizing prev with
  | nil => rfl
  | cons b us ih =>
    simp [betaTail_cons, ih b]

private lemma betaTail_snoc {q : ℕ} (prev : Fin q) (ms : List (Fin q)) (v : Fin q) :
    betaTail prev (ms ++ [v]) =
      betaTail prev ms ++
        [if (prev :: ms).getLast (List.cons_ne_nil prev ms) ≤ v then 1 else 0] := by
  induction ms generalizing prev with
  | nil => rfl
  | cons b ms ih =>
    simp only [List.cons_append, betaTail_cons, ih b]
    rfl

private lemma le_and_getLast_le_of_betaTail_eq_one {q : ℕ} (prev : Fin q) (ms : List (Fin q))
    (hall : ∀ x ∈ betaTail prev ms, x = 1) :
    (∀ c ∈ ms, prev ≤ c) ∧ prev ≤ (prev :: ms).getLast (List.cons_ne_nil prev ms) := by
  induction ms generalizing prev with
  | nil => simp
  | cons b ms ih =>
    have hb1 : (if prev ≤ b then (1 : ℕ) else 0) = 1 :=
      hall _ List.mem_cons_self
    have hprev_b : prev ≤ b := by
      split_ifs at hb1 with h
      exact h
    obtain ⟨hms, hlast⟩ := ih b (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))
    refine ⟨?_, le_trans hprev_b hlast⟩
    intro c hc
    simp only [List.mem_cons] at hc
    rcases hc with rfl | hc
    · exact hprev_b
    · exact le_trans hprev_b (hms c hc)

private lemma gt_getLast_of_betaTail_eq_zero {q : ℕ} (prev : Fin q) (ms : List (Fin q))
    (hall : ∀ x ∈ betaTail prev ms, x = 0) :
    (prev :: ms).getLast (List.cons_ne_nil prev ms) ≤ prev := by
  induction ms generalizing prev with
  | nil => simp
  | cons b ms ih =>
    have hb0 : (if prev ≤ b then (1 : ℕ) else 0) = 0 :=
      hall _ List.mem_cons_self
    have hprev_b : b < prev := by
      split_ifs at hb0 with h
      exact not_le.mp h
    have hlast := ih b (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))
    exact le_trans hlast hprev_b.le

private lemma all_eq_of_betaTail_eq_one_and_getLast_le {q : ℕ} {a : Fin q} {ms : List (Fin q)}
    (hall : ∀ x ∈ betaTail a ms, x = 1)
    (hlast : (a :: ms).getLast (List.cons_ne_nil a ms) ≤ a) :
    ∀ c ∈ ms, c = a := by
  induction ms generalizing a with
  | nil => simp
  | cons b ms' ih =>
    have hb1 : (if a ≤ b then (1 : ℕ) else 0) = 1 := hall _ List.mem_cons_self
    have hab : a ≤ b := by
      split_ifs at hb1 with hle
      exact hle
    have htail : ∀ x ∈ betaTail b ms', x = 1 :=
      fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
    have hlast_b := (le_and_getLast_le_of_betaTail_eq_one b ms' htail).2
    have hlast' : (b :: ms').getLast (List.cons_ne_nil b ms') ≤ a := hlast
    have hbeq : b = a := le_antisymm (le_trans hlast_b hlast') hab
    subst hbeq
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · rfl
    · exact ih htail hlast' c hc

private lemma cons_eq_append_of_betaTail_eq {q : ℕ} (v : Fin q) (m : List (Fin q))
    (h : (betaTail v m).take m.length =
      match m with
      | [] => []
      | a :: ms => betaTail a (ms ++ [v])) :
    [v] ++ m = m ++ [v] := by
  cases m with
  | nil => rfl
  | cons a ms =>
    simp only [betaTail_cons, List.length_cons, List.take_succ_cons] at h
    rw [List.take_of_length_le (by simp), betaTail_snoc a ms v] at h
    obtain ⟨hall, hlast_eq⟩ := all_eq_of_cons_eq_append h
    by_cases hva : v ≤ a
    · simp only [hva, ↓reduceIte] at hall hlast_eq
      have hlast_le : (a :: ms).getLast (List.cons_ne_nil a ms) ≤ v := by
        split_ifs at hlast_eq with hle
        exact hle
      obtain ⟨hms_ge, ha_last⟩ := le_and_getLast_le_of_betaTail_eq_one a ms hall
      have hav : a = v := le_antisymm (le_trans ha_last hlast_le) hva
      subst hav
      have hall_eq_a : ∀ c ∈ ms, c = a :=
        all_eq_of_betaTail_eq_one_and_getLast_le hall hlast_le
      have hms_comm : a :: ms = ms ++ [a] := by
        clear h hlast_eq hva hlast_le hms_ge ha_last hall
        induction ms with
        | nil => rfl
        | cons b ms' ih =>
          have hba : b = a := hall_eq_a b List.mem_cons_self
          subst hba
          simpa using congrArg (b :: ·) (ih (fun c hc ↦ hall_eq_a c (List.mem_cons_of_mem b hc)))
      simpa using congrArg (a :: ·) hms_comm
    · have hav : a < v := not_le.mp hva
      simp only [hva, ↓reduceIte] at hall hlast_eq
      have hlast_gt : v < (a :: ms).getLast (List.cons_ne_nil a ms) := by
        split_ifs at hlast_eq with hle
        exact not_le.mp hle
      have hlast_le := gt_getLast_of_betaTail_eq_zero a ms hall
      exfalso
      exact not_lt_of_ge hlast_le (lt_trans hav hlast_gt)

private lemma betaTail_cons_append {q : ℕ} (v a : Fin q) (ms w : List (Fin q)) :
    betaTail v (a :: (ms ++ w)) =
      betaTail v (a :: ms) ++ betaTail ((a :: ms).getLast (List.cons_ne_nil a ms)) w := by
  induction ms generalizing v a with
  | nil => rfl
  | cons b ms' ih =>
    simp only [List.cons_append, betaTail_cons]
    exact congrArg (_ :: ·) (ih a b)

private lemma drop_betaTail_append_of_eq {q : ℕ} (u₀ : Fin q) (us rest : List (Fin q)) :
    List.drop us.length (betaTail u₀ (us ++ rest)) =
      betaTail ((u₀ :: us).getLast (List.cons_ne_nil u₀ us)) rest := by
  induction us generalizing u₀ with
  | nil => rfl
  | cons u₁ us' ih =>
    simp only [List.cons_append, List.length_cons, betaTail_cons, List.drop_succ_cons]
    exact ih u₁

/-- Fundamental $q$-ary VT reconstruction lemma: if two sequences $x, y \in \mathbb{Z}_q^n$ yield
the same sequence after deleting one symbol at index $k_1$ vs $k_2$, have the same deleted symbol
value ($\sum x_i \equiv \sum y_i \pmod q$), and have the same step-indicator sequence
$\beta(x) = \beta(y)$ (or `(betaSeq x).tail = (betaSeq y).tail`), then $x = y$. -/
theorem eq_of_eraseIdx_eq_of_betaSeq_tail_eq {q : ℕ} {x y : List (Fin q)} {k₁ k₂ : ℕ}
    (hlen : x.length = y.length) (hk₁ : k₁ < x.length) (hk₂ : k₂ < x.length)
    (herase : x.eraseIdx k₁ = y.eraseIdx k₂)
    (hw : weightSum x % q = weightSum y % q)
    (hbeta : (betaSeq x).tail = (betaSeq y).tail) :
    x = y := by
  have aux :
      ∀ {A B : List (Fin q)} {i₁ i₂ : ℕ},
        A.length = B.length → i₁ ≤ i₂ → i₂ < A.length →
        A.eraseIdx i₁ = B.eraseIdx i₂ →
        weightSum A % q = weightSum B % q →
        (betaSeq A).tail = (betaSeq B).tail →
        A = B := by
    intro A B i₁ i₂ hAB hi₁₂ hi₂ her hsum hbt
    obtain ⟨u, m, w, v₁, v₂, _, _, rfl, rfl⟩ :=
      exists_append_of_eraseIdx_eq hAB hi₁₂ hi₂ her
    have hv_eq : v₁ = v₂ := by
      have hsum₁ : weightSum (u ++ [v₁] ++ m ++ w) =
          v₁.val + (weightSum u + weightSum m + weightSum w) := by
        simp only [List.append_assoc, List.singleton_append, weightSum_append, weightSum_cons]
        omega
      have hsum₂ : weightSum (u ++ m ++ [v₂] ++ w) =
          v₂.val + (weightSum u + weightSum m + weightSum w) := by
        simp only [List.append_assoc, List.singleton_append, weightSum_append, weightSum_cons]
        omega
      rw [hsum₁, hsum₂] at hsum
      have hmod : v₁.val % q = v₂.val % q :=
        Nat.ModEq.add_right_cancel' (weightSum u + weightSum m + weightSum w) hsum
      rw [Nat.mod_eq_of_lt v₁.isLt, Nat.mod_eq_of_lt v₂.isLt] at hmod
      exact Fin.ext hmod
    subst hv_eq
    cases m with
    | nil => simp
    | cons a ms =>
      have hslice :
          (betaTail v₁ (a :: ms)).take (a :: ms).length = betaTail a (ms ++ [v₁]) := by
        cases u with
        | nil =>
          simp only [List.nil_append, List.cons_append, betaSeq_cons, List.tail_cons] at hbt
          have h1 := betaTail_cons_append v₁ a ms w
          have h2 :
              betaTail a (ms ++ v₁ :: w) =
                betaTail a (ms ++ [v₁]) ++ betaTail v₁ w :=
            betaTail_append a ms v₁ w
          simp only [List.singleton_append, List.append_assoc] at hbt
          rw [h1, h2] at hbt
          have htake := congrArg (List.take (a :: ms).length) hbt
          have hlen1 : (betaTail v₁ (a :: ms)).length = (a :: ms).length :=
            length_betaTail v₁ (a :: ms)
          have hlen2 : (betaTail a (ms ++ [v₁])).length = (a :: ms).length := by
            simp
          rw [List.take_append_of_le_length hlen1.ge,
            List.take_append_of_le_length hlen2.ge,
            List.take_of_length_le hlen1.le,
            List.take_of_length_le hlen2.le] at htake
          rw [List.take_of_length_le hlen1.le]
          exact htake
        | cons u₀ us =>
          have hbt' :
              betaTail u₀ (us ++ v₁ :: a :: (ms ++ w)) =
                betaTail u₀ (us ++ a :: (ms ++ v₁ :: w)) := by
            simpa only [List.cons_append, betaSeq_cons, List.tail_cons, List.singleton_append,
              List.append_assoc, List.nil_append] using hbt
          have hleft := drop_betaTail_append_of_eq u₀ us (v₁ :: a :: (ms ++ w))
          have hright := drop_betaTail_append_of_eq u₀ us (a :: (ms ++ v₁ :: w))
          have hbt_drop := congrArg (List.drop us.length) hbt'
          rw [hleft, hright] at hbt_drop
          have h1 :
              betaTail (List.getLast (u₀ :: us) (List.cons_ne_nil u₀ us))
                  (v₁ :: a :: (ms ++ w)) =
                (if List.getLast (u₀ :: us) (List.cons_ne_nil u₀ us) ≤ v₁ then 1 else 0) ::
                  betaTail v₁ (a :: (ms ++ w)) := rfl
          have h2 :
              betaTail (List.getLast (u₀ :: us) (List.cons_ne_nil u₀ us))
                  (a :: (ms ++ v₁ :: w)) =
                (if List.getLast (u₀ :: us) (List.cons_ne_nil u₀ us) ≤ a then 1 else 0) ::
                  betaTail a (ms ++ v₁ :: w) := rfl
          have htail :
              betaTail v₁ (a :: (ms ++ w)) = betaTail a (ms ++ v₁ :: w) := by
            rw [h1, h2] at hbt_drop
            exact congrArg List.tail hbt_drop
          have h3 := betaTail_cons_append v₁ a ms w
          have h4 := betaTail_append a ms v₁ w
          rw [h3, h4] at htail
          have htake := congrArg (List.take (a :: ms).length) htail
          have hlen1 : (betaTail v₁ (a :: ms)).length = (a :: ms).length :=
            length_betaTail v₁ (a :: ms)
          have hlen2 : (betaTail a (ms ++ [v₁])).length = (a :: ms).length := by
            simp
          rw [List.take_append_of_le_length hlen1.ge,
            List.take_append_of_le_length hlen2.ge,
            List.take_of_length_le hlen1.le,
            List.take_of_length_le hlen2.le] at htake
          rw [List.take_of_length_le hlen1.le]
          exact htake
      have hmid := cons_eq_append_of_betaTail_eq v₁ (a :: ms) hslice
      simpa [List.append_assoc] using congrArg (fun z ↦ u ++ (z ++ w)) hmid
  rcases le_total k₁ k₂ with hle | hle
  · exact aux hlen hle hk₂ herase hw hbeta
  · exact (aux hlen.symm hle (hlen ▸ hk₁) herase.symm hw.symm hbeta.symm).symm

/-! ### Construction 2: Modified $q$-ary Varshamov–Tenengolts code $C_{T(c,d)}(n)$ -/

/-- The modified $q$-ary VT syndrome $\sum_{i=1}^n (i - 1)\beta_i$ (Construction 2, Equation 14). -/
def vtBetaSyndrome {q : ℕ} (u : List (Fin q)) : ℕ :=
  natPosSum (betaSeq u).tail

theorem vtBetaSyndrome_def {q : ℕ} (u : List (Fin q)) :
    vtBetaSyndrome u = natPosSum (betaSeq u).tail :=
  rfl

/-- The modified $q$-ary Varshamov–Tenengolts code $C_{T(c,d)}(n)$ (Construction 2,
Equation 14). -/
def codeCT (q n c d : ℕ) : Finset (List (Fin q)) :=
  (wordsOfLength q n).filter fun u ↦
    weightSum u % (2 * q) = c % (2 * q) ∧ vtBetaSyndrome u % n = d % n

theorem codeCT_def (q n c d : ℕ) :
    codeCT q n c d =
      (wordsOfLength q n).filter fun u ↦
        weightSum u % (2 * q) = c % (2 * q) ∧ vtBetaSyndrome u % n = d % n :=
  rfl

@[simp, grind =]
theorem mem_codeCT {q n c d : ℕ} {u : List (Fin q)} :
    u ∈ codeCT q n c d ↔
      u.length = n ∧
        weightSum u % (2 * q) = c % (2 * q) ∧
        vtBetaSyndrome u % n = d % n := by
  simp [codeCT]

/-- If $u \in C_{T(c,d)}(n)$, then $\sum_{i=1}^n u_i \equiv c \pmod q$. -/
theorem weightSum_mod_q_of_mem_codeCT {q n c d : ℕ} {u : List (Fin q)}
    (hu : u ∈ codeCT q n c d) :
    weightSum u % q = c % q := by
  have h2q := (mem_codeCT.mp hu).2.1
  have hdvd : q ∣ 2 * q := ⟨2, by ring⟩
  rw [← Nat.mod_mod_of_dvd (weightSum u) hdvd, h2q, Nat.mod_mod_of_dvd c hdvd]

/-- Construction 2 single-deletion correction: if two codewords $u_1, u_2 \in C_{T(c,d)}(n)$ share
a common single-deletion descendant (`u₁.eraseIdx k₁ = u₂.eraseIdx k₂`), then $u_1 = u_2$. -/
theorem codeCT_corrects_pointDeletion {q n c d : ℕ}
    {u₁ u₂ : List (Fin q)} (hu₁ : u₁ ∈ codeCT q n c d) (hu₂ : u₂ ∈ codeCT q n c d)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < u₁.length) (hk₂ : k₂ < u₂.length)
    (herase : u₁.eraseIdx k₁ = u₂.eraseIdx k₂) :
    u₁ = u₂ := by
  have hlen₁ : u₁.length = n := (mem_codeCT.mp hu₁).1
  have hlen₂ : u₂.length = n := (mem_codeCT.mp hu₂).1
  have hlen : u₁.length = u₂.length := hlen₁.trans hlen₂.symm
  have hw_mod : weightSum u₁ % q = weightSum u₂ % q :=
    (weightSum_mod_q_of_mem_codeCT hu₁).trans (weightSum_mod_q_of_mem_codeCT hu₂).symm
  by_cases hn2 : n < 2
  · interval_cases n
    · omega
    · cases u₁ with
      | nil => simp at hlen₁
      | cons a₁ xs₁ =>
        cases xs₁ with
        | nil =>
          cases u₂ with
          | nil => simp at hlen₂
          | cons a₂ xs₂ =>
            cases xs₂ with
            | nil =>
              simp only [weightSum_cons, weightSum_nil, add_zero,
                Nat.mod_eq_of_lt a₁.isLt, Nat.mod_eq_of_lt a₂.isLt] at hw_mod
              exact congrArg (· :: []) (Fin.ext hw_mod)
            | cons _ _ => simp at hlen₂
        | cons _ _ => simp at hlen₁
  · have hn_ge : 2 ≤ n := by omega
    obtain ⟨k'₁, _, hk'₁_lt, hk'₁_eq⟩ :=
      betaSeq_tail_eraseIdx_exists u₁ k₁ (hlen₁ ▸ hn_ge) hk₁
    obtain ⟨k'₂, _, hk'₂_lt, hk'₂_eq⟩ :=
      betaSeq_tail_eraseIdx_exists u₂ k₂ (hlen₂ ▸ hn_ge) hk₂
    have hbt_erase :
        ((betaSeq u₁).tail).eraseIdx k'₁ = ((betaSeq u₂).tail).eraseIdx k'₂ := by
      rw [← hk'₁_eq, ← hk'₂_eq, herase]
    have hbt_len₁ : (betaSeq u₁).tail.length = n - 1 := by
      simp [hlen₁]
    have hbt_len₂ : (betaSeq u₂).tail.length = n - 1 := by
      simp [hlen₂]
    have hbt_eq : (betaSeq u₁).tail = (betaSeq u₂).tail := by
      have aux_vt :
          ∀ {A B : List ℕ} {i₁ i₂ : ℕ},
            (∀ x ∈ A, x ≤ 1) → (∀ x ∈ B, x ≤ 1) →
            A.length = B.length → A.length < n → i₁ ≤ i₂ → i₂ < A.length →
            A.eraseIdx i₁ = B.eraseIdx i₂ →
            natPosSum A % n = natPosSum B % n →
            A = B := by
        intro A B i₁ i₂ hA hB hAB hAn hi₁₂ hi₂ her hnat
        obtain ⟨u, m, w, b₁, b₂, _, hm_len, rfl, rfl⟩ :=
          exists_append_of_eraseIdx_eq hAB hi₁₂ hi₂ her
        have hb₁ : b₁ ≤ 1 := hA b₁ (by simp)
        have hb₂ : b₂ ≤ 1 := hB b₂ (by simp)
        have hm : ∀ x ∈ m, x ≤ 1 := fun x hx ↦ hA x (by simp [hx])
        have hm_lt : m.length < n := by
          simp only [List.append_assoc, List.length_append] at hAn
          omega
        by_cases hbeq : b₁ = b₂
        · subst hbeq
          have hmid := eq_of_binary_shift_natPosSum_mod_eq hb₁ hm hm_lt hnat
          simpa [List.append_assoc] using congrArg (fun z ↦ u ++ (z ++ w)) hmid
        · exfalso
          have hpos₁ :
              natPosSum (u ++ [b₁] ++ m ++ w) =
                natPosSum u + u.length * (b₁ + m.sum) + (b₁ + m.sum + natPosSum m) +
                  (u.length + 1 + m.length) * w.sum + natPosSum w := by
            simp only [List.append_assoc, List.singleton_append, natPosSum_append,
              natPosSum_cons, List.sum_append, List.sum_cons, List.length_cons]
            ring
          have hpos₂ :
              natPosSum (u ++ m ++ [b₂] ++ w) =
                natPosSum u + u.length * (m.sum + b₂) + (natPosSum m + m.length * b₂ + b₂) +
                  (u.length + 1 + m.length) * w.sum + natPosSum w := by
            rw [show u ++ m ++ [b₂] ++ w = u ++ (m ++ [b₂]) ++ w by simp]
            simp only [List.append_assoc, List.singleton_append, natPosSum_append,
              natPosSum_cons, List.sum_append, List.sum_cons]
            ring
          have hw_le : w.sum ≤ w.length :=
            sum_le_length_of_le_one w (fun x hx ↦ hA x (by simp [hx]))
          have hm_le : m.sum ≤ m.length :=
            sum_le_length_of_le_one m hm
          have hlen_tot : u.length + 1 + m.length + w.length < n := by
            simp only [List.append_assoc, List.singleton_append, List.length_append,
              List.length_cons] at hAn
            omega
          interval_cases b₁ <;> interval_cases b₂
          · exact hbeq rfl
          · have hdiff :
                natPosSum (u ++ m ++ [1] ++ w) =
                  natPosSum (u ++ [0] ++ m ++ w) + (u.length + 1 + m.length - m.sum) := by
              rw [hpos₁, hpos₂]
              have hle_sub : m.sum ≤ u.length + 1 + m.length := by omega
              zify [hle_sub]
              ring
            have hd_pos : 1 ≤ u.length + 1 + m.length - m.sum := by omega
            have hd_lt : u.length + 1 + m.length - m.sum < n := by omega
            have hm1 :
                (natPosSum (u ++ [0] ++ m ++ w) + (u.length + 1 + m.length - m.sum)) % n =
                  natPosSum (u ++ [0] ++ m ++ w) % n := by
              rw [← hdiff, hnat]
            have hz := eq_zero_of_add_mod_eq hd_lt hm1
            omega
          · have hdiff :
                natPosSum (u ++ [1] ++ m ++ w) =
                  natPosSum (u ++ m ++ [0] ++ w) + (u.length + 1 + m.sum) := by
              rw [hpos₁, hpos₂]
              ring
            have hd_pos : 1 ≤ u.length + 1 + m.sum := by omega
            have hd_lt : u.length + 1 + m.sum < n := by omega
            have hm1 :
                (natPosSum (u ++ m ++ [0] ++ w) + (u.length + 1 + m.sum)) % n =
                  natPosSum (u ++ m ++ [0] ++ w) % n := by
              rw [← hdiff, hnat]
            have hz := eq_zero_of_add_mod_eq hd_lt hm1
            omega
          · exact hbeq rfl
      have hA : ∀ x ∈ (betaSeq u₁).tail, x ≤ 1 :=
        fun x hx ↦ mem_betaSeq_le_one u₁ x (List.mem_of_mem_tail hx)
      have hB : ∀ x ∈ (betaSeq u₂).tail, x ≤ 1 :=
        fun x hx ↦ mem_betaSeq_le_one u₂ x (List.mem_of_mem_tail hx)
      have hvt_mod : natPosSum (betaSeq u₁).tail % n = natPosSum (betaSeq u₂).tail % n :=
        (mem_codeCT.mp hu₁).2.2.trans (mem_codeCT.mp hu₂).2.2.symm
      rcases le_total k'₁ k'₂ with hle | hle
      · exact aux_vt hA hB (hbt_len₁.trans hbt_len₂.symm) (by omega) hle
          (by omega) hbt_erase hvt_mod
      · exact (aux_vt hB hA (hbt_len₂.trans hbt_len₁.symm) (by omega) hle
          (by omega) hbt_erase.symm hvt_mod.symm).symm
    exact eq_of_eraseIdx_eq_of_betaSeq_tail_eq hlen hk₁ (hlen ▸ hk₂) herase hw_mod hbt_eq

/-- Equivalence between common single-insertion descendants and common single-deletion
descendants: if $y$ is obtained from $u_1$ by a point insertion and also from $u_2$ by a point
insertion, then either $u_1 = u_2$ or $u_1$ and $u_2$ share a common single-deletion
descendant. -/
theorem eraseIdx_eq_of_isPointInsertion {q : ℕ} {u₁ u₂ y : List (Fin q)}
    (h₁ : IsPointInsertion u₁ y) (h₂ : IsPointInsertion u₂ y) :
    u₁ = u₂ ∨ ∃ (k₁ k₂ : ℕ), k₁ < u₁.length ∧ k₂ < u₂.length ∧
      u₁.eraseIdx k₁ = u₂.eraseIdx k₂ := by
  rcases h₁ with ⟨p₁, s₁, r₁, rfl, hy₁⟩
  rcases h₂ with ⟨p₂, s₂, r₂, rfl, hy₂⟩
  have hy_eq : p₁ ++ [r₁] ++ s₁ = p₂ ++ [r₂] ++ s₂ := hy₁.symm.trans hy₂
  have aux_lt :
      ∀ {p₁ s₁ p₂ s₂ : List (Fin q)} {r₁ r₂ : Fin q},
        p₁ ++ [r₁] ++ s₁ = p₂ ++ [r₂] ++ s₂ →
        p₁.length < p₂.length →
        ∃ (k₁ k₂ : ℕ), k₁ < (p₁ ++ s₁).length ∧ k₂ < (p₂ ++ s₂).length ∧
          (p₁ ++ s₁).eraseIdx k₁ = (p₂ ++ s₂).eraseIdx k₂ := by
    intro p₁ s₁ p₂ s₂ r₁ r₂ heq hlt
    have hp₂_split : p₂ = p₁ ++ [r₁] ++ p₂.drop (p₁.length + 1) := by
      have htake := congrArg (List.take p₂.length) heq
      have htake_rhs : List.take p₂.length (p₂ ++ [r₂] ++ s₂) = p₂ := by
        rw [List.append_assoc, List.take_left]
      have htake_lhs : List.take p₂.length (p₁ ++ [r₁] ++ s₁) =
          p₁ ++ [r₁] ++ List.take (p₂.length - (p₁.length + 1)) s₁ := by
        rw [List.append_assoc, List.take_append,
          List.take_of_length_le (Nat.le_of_lt hlt)]
        have hk : p₂.length - p₁.length = (p₂.length - (p₁.length + 1)) + 1 := by omega
        rw [hk, List.singleton_append, List.take_succ_cons]
        simp [List.append_assoc]
      rw [htake_lhs, htake_rhs] at htake
      have hdrop := congrArg (List.drop (p₁.length + 1)) htake
      have hdl :
          List.drop (p₁.length + 1)
              (p₁ ++ [r₁] ++ List.take (p₂.length - (p₁.length + 1)) s₁) =
            List.take (p₂.length - (p₁.length + 1)) s₁ := by
        rw [List.append_assoc, List.drop_append]
        have hdrop0 : List.drop (p₁.length + 1) p₁ = [] := List.drop_of_length_le (by omega)
        have hlen0 : p₁.length + 1 - p₁.length = 1 := by omega
        rw [hdrop0, hlen0, List.nil_append, List.singleton_append, List.drop_succ_cons,
          List.drop_zero]
      rw [hdl] at hdrop
      rw [hdrop] at htake
      exact htake.symm
    let m := p₂.drop (p₁.length + 1)
    have hs₁_split : s₁ = m ++ [r₂] ++ s₂ := by
      have h2 : p₁ ++ [r₁] ++ s₁ = p₁ ++ [r₁] ++ (m ++ [r₂] ++ s₂) := by
        calc p₁ ++ [r₁] ++ s₁ = p₂ ++ [r₂] ++ s₂ := heq
          _ = (p₁ ++ [r₁] ++ m) ++ [r₂] ++ s₂ := by rw [hp₂_split]
          _ = p₁ ++ [r₁] ++ (m ++ [r₂] ++ s₂) := by simp
      exact List.append_cancel_left h2
    refine ⟨p₁.length + m.length, p₁.length, ?_, ?_, ?_⟩
    · rw [hs₁_split]
      simp
    · rw [hp₂_split]
      simp
    · rw [hs₁_split, hp₂_split]
      have he1 :
          (p₁ ++ (m ++ [r₂] ++ s₂)).eraseIdx (p₁.length + m.length) = p₁ ++ m ++ s₂ := by
        rw [show p₁ ++ (m ++ [r₂] ++ s₂) = (p₁ ++ m) ++ (r₂ :: s₂) by simp,
          show p₁.length + m.length = (p₁ ++ m).length by simp,
          List.eraseIdx_append_of_length_le le_rfl]
        simp
      have he2 :
          ((p₁ ++ [r₁] ++ m) ++ s₂).eraseIdx p₁.length = p₁ ++ m ++ s₂ := by
        rw [show (p₁ ++ [r₁] ++ m) ++ s₂ = p₁ ++ (r₁ :: (m ++ s₂)) by simp,
          List.eraseIdx_append_of_length_le le_rfl]
        simp
      rw [he1, he2]
  rcases lt_trichotomy p₁.length p₂.length with hlt | heq | hgt
  · exact Or.inr (aux_lt hy_eq hlt)
  · left
    have hp_eq : p₁ = p₂ := by
      have htake := congrArg (List.take p₁.length) hy_eq
      simp only [List.append_assoc, List.take_left] at htake
      have heq' : p₂.length = p₁.length := heq.symm
      conv_rhs at htake => rw [← heq', List.take_left]
      exact htake
    subst hp_eq
    have hy_eq' : p₁ ++ ([r₁] ++ s₁) = p₁ ++ ([r₂] ++ s₂) := by
      simpa [List.append_assoc] using hy_eq
    have hrs_eq : [r₁] ++ s₁ = [r₂] ++ s₂ := List.append_cancel_left hy_eq'
    simp only [List.singleton_append, List.cons.injEq] at hrs_eq
    rw [hrs_eq.2]
  · obtain ⟨k₁, k₂, hk₁, hk₂, her⟩ := aux_lt hy_eq.symm hgt
    exact Or.inr ⟨k₂, k₁, hk₂, hk₁, her.symm⟩

/-- Construction 2 single-insertion correction: the code $C_{T(c,d)}(n)$ is able to correct a
point insertion. -/
theorem codeCT_corrects_pointInsertion {q n c d : ℕ}
    {u₁ u₂ y : List (Fin q)} (hu₁ : u₁ ∈ codeCT q n c d) (hu₂ : u₂ ∈ codeCT q n c d)
    (h₁ : IsPointInsertion u₁ y) (h₂ : IsPointInsertion u₂ y) :
    u₁ = u₂ := by
  rcases eraseIdx_eq_of_isPointInsertion h₁ h₂ with rfl | ⟨k₁, k₂, hk₁, hk₂, herase⟩
  · rfl
  · exact codeCT_corrects_pointDeletion hu₁ hu₂ hk₁ hk₂ herase

/-! ### Definition 6, Construction 3 ($SVT_{(e,f,g)}(n, P, q)$), and Lemma 2 -/

/-- A code $\mathcal{C} \subseteq \mathbb{Z}_q^n$ is a $P$-bounded single-deletion-correcting code
(Definition 6) if any single deletion can be uniquely corrected whenever the deleted symbol's
location is constrained to a window $\{j, j+1, \dots, j+P-1\}$ of $P$ consecutive positions. -/
def IsPBoundedSingleDelCode {q : ℕ} (n P : ℕ) (C : Finset (List (Fin q))) : Prop :=
  C ⊆ wordsOfLength q n ∧
    ∀ x₁ ∈ C, ∀ x₂ ∈ C, ∀ (j k₁ k₂ : ℕ),
      j ≤ k₁ → k₁ < j + P →
      j ≤ k₂ → k₂ < j + P →
      k₁ < x₁.length → k₂ < x₂.length →
      x₁.eraseIdx k₁ = x₂.eraseIdx k₂ →
      x₁ = x₂

@[simp, grind =]
theorem isPBoundedSingleDelCode_iff {q n P : ℕ} (C : Finset (List (Fin q))) :
    IsPBoundedSingleDelCode n P C ↔
      C ⊆ wordsOfLength q n ∧
        ∀ x₁ ∈ C, ∀ x₂ ∈ C, ∀ (j k₁ k₂ : ℕ),
          j ≤ k₁ → k₁ < j + P →
          j ≤ k₂ → k₂ < j + P →
          k₁ < x₁.length → k₂ < x₂.length →
          x₁.eraseIdx k₁ = x₂.eraseIdx k₂ →
          x₁ = x₂ :=
  Iff.rfl

/-- The positional step-indicator syndrome $\sum_{i=1}^n i \beta_i$ of Construction 3
(Equation 15). -/
def svtPosSyndrome {q : ℕ} (x : List (Fin q)) : ℕ :=
  natPosSum (betaSeq x)

theorem svtPosSyndrome_def {q : ℕ} (x : List (Fin q)) :
    svtPosSyndrome x = natPosSum (betaSeq x) :=
  rfl

/-- The step-indicator weight syndrome $\sum_{i=1}^n \beta_i$ of Construction 3 (Equation 15). -/
def svtParitySyndrome {q : ℕ} (x : List (Fin q)) : ℕ :=
  (betaSeq x).sum

theorem svtParitySyndrome_def {q : ℕ} (x : List (Fin q)) :
    svtParitySyndrome x = (betaSeq x).sum :=
  rfl

/-- The $q$-ary shifted Varshamov–Tenengolts code $SVT_{(e,f,g)}(n, P, q)$ (Construction 3,
Equation 15). -/
def codeSVT (q n P e f g : ℕ) : Finset (List (Fin q)) :=
  (wordsOfLength q n).filter fun x ↦
    svtPosSyndrome x % (P + 1) = e % (P + 1) ∧
      weightSum x % q = f % q ∧
      svtParitySyndrome x % 2 = g % 2

theorem codeSVT_def (q n P e f g : ℕ) :
    codeSVT q n P e f g =
      (wordsOfLength q n).filter fun x ↦
        svtPosSyndrome x % (P + 1) = e % (P + 1) ∧
          weightSum x % q = f % q ∧
          svtParitySyndrome x % 2 = g % 2 :=
  rfl

@[simp, grind =]
theorem mem_codeSVT {q n P e f g : ℕ} {x : List (Fin q)} :
    x ∈ codeSVT q n P e f g ↔
      x.length = n ∧
        svtPosSyndrome x % (P + 1) = e % (P + 1) ∧
        weightSum x % q = f % q ∧
        svtParitySyndrome x % 2 = g % 2 := by
  simp [codeSVT]

/-- Lemma 2: For any parameters $e, f, g$, the $q$-ary shifted VT code
$SVT_{(e,f,g)}(n, P, q)$ is a $P$-bounded single-deletion-correcting code. -/
theorem isPBoundedSingleDelCode_codeSVT (q n P e f g : ℕ) :
    IsPBoundedSingleDelCode n P (codeSVT q n P e f g) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro x₁ hx₁ x₂ hx₂ j k₁ k₂ hjk₁ hk₁P hjk₂ hk₂P hk₁_len hk₂_len herase
  rw [mem_codeSVT] at hx₁ hx₂
  have hlen : x₁.length = x₂.length := hx₁.1.trans hx₂.1.symm
  obtain ⟨k'₁, hk'₁_cases, hk'₁_lt, hk'₁_eq⟩ := betaSeq_eraseIdx_exists x₁ k₁ hk₁_len
  obtain ⟨k'₂, hk'₂_cases, hk'₂_lt, hk'₂_eq⟩ := betaSeq_eraseIdx_exists x₂ k₂ hk₂_len
  have hbeta_erase : (betaSeq x₁).eraseIdx k'₁ = (betaSeq x₂).eraseIdx k'₂ := by
    rw [← hk'₁_eq, ← hk'₂_eq, herase]
  have hdist : k'₁ ≤ k'₂ + (P + 1 - 1) ∧ k'₂ ≤ k'₁ + (P + 1 - 1) ∧ 1 ≤ P + 1 := by
    rcases hk'₁_cases with rfl | rfl <;> rcases hk'₂_cases with rfl | rfl <;> omega
  have hbeta_eq : betaSeq x₁ = betaSeq x₂ :=
    eq_of_eraseIdx_eq_of_natPosSum_mod_eq
      (mem_betaSeq_le_one x₁) (mem_betaSeq_le_one x₂)
      (by simp [hlen]) (by simpa using hk'₁_lt) (by simpa [hlen] using hk'₂_lt)
      hdist hbeta_erase
      (hx₁.2.2.2.trans hx₂.2.2.2.symm)
      (hx₁.2.1.trans hx₂.2.1.symm)
  exact eq_of_eraseIdx_eq_of_betaSeq_tail_eq hlen hk₁_len (hlen ▸ hk₂_len) herase
    (hx₁.2.2.1.trans hx₂.2.2.1.symm) (congrArg List.tail hbeta_eq)

end Papers.arxiv_2509_24161
