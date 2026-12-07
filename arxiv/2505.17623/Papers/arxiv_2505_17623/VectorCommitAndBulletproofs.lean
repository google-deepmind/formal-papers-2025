module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Rahimi, Babak H. Khalaj, Mohammad Ali
   Maddah-Ali, "\texttt{Range-Arithmetic}: Verifiable Deep Learning Inference on an Untrusted
   Party", arXiv:2505.17623, https://arxiv.org/abs/2505.17623. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17623.MultilinearAndSchwartzZippel
public import Mathlib.Algebra.Module.Defs
public import Mathlib.Data.Fin.Tuple.Basic
import CslibFrontier.Foundations.Data.MvPolynomial.SchwartzZippel
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Module
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vector Commitments, Inner-Product Argument, Polynomial Commitment, and Range Proofs

Formalizes the cryptographic building blocks from Section 2.2 (Algorithm 3),
Section 2.3 (Algorithm 2), and Section 2.5 (Algorithm 6)
of `arXiv:2505.17623`.

Group operations in the prime-order group `G` are written additively as an `F`-module
`[AddCommGroup G] [Module F G]` (matching `Cslib.Crypto.PrimeOrderGroupFamily`), so the
multi-exponentiation `g^a = ∏ i, g_i^{a_i}` is written `vectorCommit g a = ∑ i, a i • g i`.

## Main definitions

* `Papers.arxiv_2505_17623.vectorCommit`, `Papers.arxiv_2505_17623.pedersenVecCommit`,
  `Papers.arxiv_2505_17623.vecInner`: vector commitments and inner products.
* `Papers.arxiv_2505_17623.IpaTranscript`, `Papers.arxiv_2505_17623.ipaVerify`,
  `Papers.arxiv_2505_17623.ipaHonestTranscript`: Bulletproofs recursive inner-product argument
  (Algorithm 3, `main.tex:576-612`).
* `Papers.arxiv_2505_17623.mleBasisVec`, `Papers.arxiv_2505_17623.polyCommitOpenP`:
  multilinear polynomial commitment opening via inner-product reduction (Algorithm 2,
  `main.tex:615-629`).
* `Papers.arxiv_2505_17623.natBitVec`, `Papers.arxiv_2505_17623.rangeDelta`,
  `Papers.arxiv_2505_17623.rangeL`, `Papers.arxiv_2505_17623.rangeR`,
  `Papers.arxiv_2505_17623.rangeT`, `Papers.arxiv_2505_17623.rangePPrime`,
  `Papers.arxiv_2505_17623.rangeErrorPoly`: aggregated Bulletproofs range proof
  (Algorithm 6, `main.tex:719-746`).

## Main results

* `Papers.arxiv_2505_17623.ipa_fold_invariant`, `Papers.arxiv_2505_17623.ipa_protocol_complete`,
  `Papers.arxiv_2505_17623.ipaTranscriptGroupElems_eq`: algebraic folding invariant, completeness,
  and `2 log₂ n` group-element communication bound for Algorithm 3.
* `Papers.arxiv_2505_17623.polyCommit_eval_eq_inner`,
  `Papers.arxiv_2505_17623.polyCommit_ipa_complete`: completeness of Algorithm 2.
* `Papers.arxiv_2505_17623.rangeProof_inner_eq`,
  `Papers.arxiv_2505_17623.rangeProof_commit_eq`: completeness of Algorithm 6.
* `Papers.arxiv_2505_17623.rangeErrorPoly_eq_zero_iff`,
  `Papers.arxiv_2505_17623.rangeProof_soundness_bound`: exact algebraic characterization and
  Schwartz–Zippel soundness bound for the aggregated range proof reduction.
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial
open scoped ENNReal

/-! ### Vector Commitments and Inner Products -/

/-- Multi-scalar vector commitment `∑ i, a i • g i` (written `g^a` in multiplicative notation,
`main.tex:195`). -/
@[expose] def vectorCommit {ι F G : Type*} [Fintype ι] [Semiring F] [AddCommMonoid G]
    [Module F G] (g : ι → G) (a : ι → F) : G :=
  ∑ i : ι, a i • g i

/-- Dual-generator vector commitment `∑ i, a i • g i + ∑ i, b i • h i` (written `g^a h^b`,
`main.tex:262`). -/
@[expose] def pedersenVecCommit {ι F G : Type*} [Fintype ι] [Semiring F] [AddCommMonoid G]
    [Module F G] (g h : ι → G) (a b : ι → F) : G :=
  vectorCommit g a + vectorCommit h b

/-- Standard inner product `⟨a, b⟩ = ∑ i, a i * b i` (`main.tex:195`). -/
@[expose] def vecInner {ι F : Type*} [Fintype ι] [Semiring F] (a b : ι → F) : F :=
  ∑ i : ι, a i * b i

/-- Definitional unfolding lemma for `vectorCommit`. -/
theorem vectorCommit_def {ι F G : Type*} [Fintype ι] [Semiring F] [AddCommMonoid G]
    [Module F G] (g : ι → G) (a : ι → F) :
    vectorCommit g a = ∑ i : ι, a i • g i := rfl

/-- Commitment to the zero vector vanishes. -/
theorem vectorCommit_zero {ι F G : Type*} [Fintype ι] [Semiring F] [AddCommMonoid G]
    [Module F G] (g : ι → G) : vectorCommit g (0 : ι → F) = 0 := by
  simp [vectorCommit]

/-- Definitional unfolding lemma for `pedersenVecCommit`. -/
theorem pedersenVecCommit_def {ι F G : Type*} [Fintype ι] [Semiring F] [AddCommMonoid G]
    [Module F G] (g h : ι → G) (a b : ι → F) :
    pedersenVecCommit g h a b = vectorCommit g a + vectorCommit h b := rfl

/-- Definitional unfolding lemma for `vecInner`. -/
theorem vecInner_def {ι F : Type*} [Fintype ι] [Semiring F] (a b : ι → F) :
    vecInner a b = ∑ i : ι, a i * b i := rfl

/-- Vector commitments are additive in the committed vector. -/
theorem vectorCommit_add {ι F G : Type*} [Fintype ι] [Semiring F] [AddCommMonoid G]
    [Module F G] (g : ι → G) (a b : ι → F) :
    vectorCommit g (fun i => a i + b i) = vectorCommit g a + vectorCommit g b := by
  simp only [vectorCommit, add_smul, Finset.sum_add_distrib]

/-- Vector commitments preserve subtraction in the committed vector. -/
theorem vectorCommit_sub {ι F G : Type*} [Fintype ι] [Ring F] [AddCommGroup G]
    [Module F G] (g : ι → G) (a b : ι → F) :
    vectorCommit g (fun i => a i - b i) = vectorCommit g a - vectorCommit g b := by
  simp only [vectorCommit, sub_smul, Finset.sum_sub_distrib]

/-- Vector commitments are homogeneous with respect to scalar multiplication. -/
theorem vectorCommit_smul {ι F G : Type*} [Fintype ι] [Semiring F] [AddCommMonoid G]
    [Module F G] (g : ι → G) (c : F) (a : ι → F) :
    vectorCommit g (fun i => c * a i) = c • vectorCommit g a := by
  simp only [vectorCommit, mul_smul, Finset.smul_sum]

/-- Reindexing generators and coordinates along a bijection preserves `vectorCommit`. -/
theorem vectorCommit_equiv {ι κ F G : Type*} [Fintype ι] [Fintype κ] [Semiring F]
    [AddCommMonoid G] [Module F G] (e : ι ≃ κ) (g : κ → G) (a : κ → F) :
    vectorCommit (g ∘ e) (a ∘ e) = vectorCommit g a :=
  Fintype.sum_equiv e _ _ fun _ => rfl

/-- Reindexing coordinates along a bijection preserves `vecInner`. -/
theorem vecInner_equiv {ι κ F : Type*} [Fintype ι] [Fintype κ] [Semiring F]
    (e : ι ≃ κ) (a b : κ → F) :
    vecInner (a ∘ e) (b ∘ e) = vecInner a b :=
  Fintype.sum_equiv e _ _ fun _ => rfl

/-! ### Section 2.2 & Algorithm 3: Bulletproofs Inner-Product Argument -/

/-- Left-half embedding `Fin (2^k) → Fin (2^(k+1))`. -/
@[expose] def leftHalf {k : ℕ} (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨i.val, by have := i.isLt; rw [pow_succ]; omega⟩

/-- Right-half embedding `Fin (2^k) → Fin (2^(k+1))`. -/
@[expose] def rightHalf {k : ℕ} (i : Fin (2 ^ k)) : Fin (2 ^ (k + 1)) :=
  ⟨2 ^ k + i.val, by have := i.isLt; rw [pow_succ]; omega⟩

/-- Index value of `rightHalf i`. -/
theorem rightHalf_val {k : ℕ} (i : Fin (2 ^ k)) : (rightHalf i).val = 2 ^ k + i.val := rfl

/-- Splitting a sum over `Fin (2^(k+1))` into its left and right halves of length `2^k`. -/
theorem sum_pow_two_succ {M : Type*} [AddCommMonoid M] {k : ℕ}
    (f : Fin (2 ^ (k + 1)) → M) :
    ∑ i : Fin (2 ^ (k + 1)), f i =
      (∑ i : Fin (2 ^ k), f (leftHalf i)) + ∑ i : Fin (2 ^ k), f (rightHalf i) := by
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ, mul_two]
  rw [Fintype.sum_equiv (finCongr hpow) _ (fun j => f (finCongr hpow.symm j))
    (fun i => by simp)]
  exact Fin.sum_univ_add (fun j => f (finCongr hpow.symm j))

/-- Left half `v[:n']` of a length-`2^(k+1)` vector. -/
@[expose] def ipaLeft {α : Type*} {k : ℕ} (v : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun i => v (leftHalf i)

/-- Entrywise projection for `ipaLeft`. -/
theorem ipaLeft_apply {α : Type*} {k : ℕ} (v : Fin (2 ^ (k + 1)) → α) (i : Fin (2 ^ k)) :
    ipaLeft v i = v (leftHalf i) := rfl

/-- Right half `v[n':]` of a length-`2^(k+1)` vector. -/
@[expose] def ipaRight {α : Type*} {k : ℕ} (v : Fin (2 ^ (k + 1)) → α) : Fin (2 ^ k) → α :=
  fun i => v (rightHalf i)

/-- Entrywise projection for `ipaRight`. -/
theorem ipaRight_apply {α : Type*} {k : ℕ} (v : Fin (2 ^ (k + 1)) → α) (i : Fin (2 ^ k)) :
    ipaRight v i = v (rightHalf i) := rfl

/-- Cross inner product `c_L = ⟨a[:n'], b[n':]⟩` (Algorithm 3 line 598). -/
@[expose] def ipaCrossL {F : Type*} [Semiring F] {k : ℕ}
    (a b : Fin (2 ^ (k + 1)) → F) : F :=
  vecInner (ipaLeft a) (ipaRight b)

/-- Cross inner product `c_R = ⟨a[n':], b[:n']⟩` (Algorithm 3 line 599). -/
@[expose] def ipaCrossR {F : Type*} [Semiring F] {k : ℕ}
    (a b : Fin (2 ^ (k + 1)) → F) : F :=
  vecInner (ipaRight a) (ipaLeft b)

/-- Prover message `L = g[n':]^{a[:n']} h[:n']^{b[n':]} u^{c_L}` (Algorithm 3 line 600). -/
@[expose] def ipaCommitL {F G : Type*} [Semiring F] [AddCommMonoid G] [Module F G] {k : ℕ}
    (g h : Fin (2 ^ (k + 1)) → G) (u : G) (a b : Fin (2 ^ (k + 1)) → F) : G :=
  pedersenVecCommit (ipaRight g) (ipaLeft h) (ipaLeft a) (ipaRight b) + ipaCrossL a b • u

/-- Prover message `R = g[:n']^{a[n':]} h[n':]^{b[:n']} u^{c_R}` (Algorithm 3 line 601). -/
@[expose] def ipaCommitR {F G : Type*} [Semiring F] [AddCommMonoid G] [Module F G] {k : ℕ}
    (g h : Fin (2 ^ (k + 1)) → G) (u : G) (a b : Fin (2 ^ (k + 1)) → F) : G :=
  pedersenVecCommit (ipaLeft g) (ipaRight h) (ipaRight a) (ipaLeft b) + ipaCrossR a b • u

/-- Folded generator vector `g' = g[:n']^{x⁻¹} ∘ g[n':]^x` (Algorithm 3 line 604). -/
@[expose] def ipaFoldG {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}
    (g : Fin (2 ^ (k + 1)) → G) (x : F) : Fin (2 ^ k) → G :=
  fun i => x⁻¹ • ipaLeft g i + x • ipaRight g i

/-- Entrywise projection for `ipaFoldG`. -/
theorem ipaFoldG_apply {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}
    (g : Fin (2 ^ (k + 1)) → G) (x : F) (i : Fin (2 ^ k)) :
    ipaFoldG g x i = x⁻¹ • ipaLeft g i + x • ipaRight g i := rfl

/-- Folded generator vector `h' = h[:n']^x ∘ h[n':]^{x⁻¹}` (Algorithm 3 line 604). -/
@[expose] def ipaFoldH {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}
    (h : Fin (2 ^ (k + 1)) → G) (x : F) : Fin (2 ^ k) → G :=
  fun i => x • ipaLeft h i + x⁻¹ • ipaRight h i

/-- Entrywise projection for `ipaFoldH`. -/
theorem ipaFoldH_apply {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}
    (h : Fin (2 ^ (k + 1)) → G) (x : F) (i : Fin (2 ^ k)) :
    ipaFoldH h x i = x • ipaLeft h i + x⁻¹ • ipaRight h i := rfl

/-- Folded witness vector `a' = x a[:n'] + x⁻¹ a[n':]` (Algorithm 3 line 605). -/
@[expose] def ipaFoldA {F : Type*} [Field F] {k : ℕ}
    (a : Fin (2 ^ (k + 1)) → F) (x : F) : Fin (2 ^ k) → F :=
  fun i => x * ipaLeft a i + x⁻¹ * ipaRight a i

/-- Folded witness vector `b' = x⁻¹ b[:n'] + x b[n':]` (Algorithm 3 line 605). -/
@[expose] def ipaFoldB {F : Type*} [Field F] {k : ℕ}
    (b : Fin (2 ^ (k + 1)) → F) (x : F) : Fin (2 ^ k) → F :=
  fun i => x⁻¹ * ipaLeft b i + x * ipaRight b i

/-- Folded commitment `P' = L^{x^2} P R^{x^{-2}}` (Algorithm 3 line 604). -/
@[expose] def ipaFoldP {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (P L R : G) (x : F) : G :=
  x ^ 2 • L + P + x⁻¹ ^ 2 • R

/-- Definitional unfolding lemma for `ipaFoldP`. -/
theorem ipaFoldP_def {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (P L R : G) (x : F) : ipaFoldP P L R x = x ^ 2 • L + P + x⁻¹ ^ 2 • R := rfl

/-- **Folding invariant of Algorithm 3 (`main.tex:597-606`)**: for any
nonzero verifier challenge `x`, folding preserves the combined Pedersen–inner-product relation
`P = g^a h^b u^{⟨a, b⟩}`. -/
theorem ipa_fold_invariant {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}
    (g h : Fin (2 ^ (k + 1)) → G) (u P : G) (a b : Fin (2 ^ (k + 1)) → F)
    {x : F} (hx : x ≠ 0) (hP : P = pedersenVecCommit g h a b + vecInner a b • u) :
    ipaFoldP P (ipaCommitL g h u a b) (ipaCommitR g h u a b) x =
      pedersenVecCommit (ipaFoldG g x) (ipaFoldH h x) (ipaFoldA a x) (ipaFoldB b x) +
        vecInner (ipaFoldA a x) (ipaFoldB b x) • u := by
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  have hx'x : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
  have hg_term :
      vectorCommit (ipaFoldG g x) (ipaFoldA a x) =
        x ^ 2 • vectorCommit (ipaRight g) (ipaLeft a) +
        vectorCommit g a +
        x⁻¹ ^ 2 • vectorCommit (ipaLeft g) (ipaRight a) := by
    have hsplit : vectorCommit g a =
        vectorCommit (ipaLeft g) (ipaLeft a) + vectorCommit (ipaRight g) (ipaRight a) :=
      sum_pow_two_succ (f := fun i => a i • g i)
    rw [hsplit]
    simp only [vectorCommit, ipaFoldG, ipaFoldA, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_add, ← mul_smul, add_mul, add_smul]
    have c1 : (x * ipaLeft a i) * x⁻¹ = ipaLeft a i := by
      rw [mul_right_comm, hxx, one_mul]
    have c2 : (x * ipaLeft a i) * x = x ^ 2 * ipaLeft a i := by ring
    have c3 : (x⁻¹ * ipaRight a i) * x⁻¹ = x⁻¹ ^ 2 * ipaRight a i := by ring
    have c4 : (x⁻¹ * ipaRight a i) * x = ipaRight a i := by
      rw [mul_right_comm, hx'x, one_mul]
    rw [c1, c2, c3, c4]
    abel
  have hh_term :
      vectorCommit (ipaFoldH h x) (ipaFoldB b x) =
        x ^ 2 • vectorCommit (ipaLeft h) (ipaRight b) +
        vectorCommit h b +
        x⁻¹ ^ 2 • vectorCommit (ipaRight h) (ipaLeft b) := by
    have hsplit : vectorCommit h b =
        vectorCommit (ipaLeft h) (ipaLeft b) + vectorCommit (ipaRight h) (ipaRight b) :=
      sum_pow_two_succ (f := fun i => b i • h i)
    rw [hsplit]
    simp only [vectorCommit, ipaFoldH, ipaFoldB, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [smul_add, ← mul_smul, add_mul, add_smul]
    have c1 : (x⁻¹ * ipaLeft b i) * x = ipaLeft b i := by
      rw [mul_right_comm, hx'x, one_mul]
    have c2 : (x⁻¹ * ipaLeft b i) * x⁻¹ = x⁻¹ ^ 2 * ipaLeft b i := by ring
    have c3 : (x * ipaRight b i) * x = x ^ 2 * ipaRight b i := by ring
    have c4 : (x * ipaRight b i) * x⁻¹ = ipaRight b i := by
      rw [mul_right_comm, hxx, one_mul]
    rw [c1, c2, c3, c4]
    abel
  have hinner :
      vecInner (ipaFoldA a x) (ipaFoldB b x) =
        x ^ 2 * ipaCrossL a b + vecInner a b + x⁻¹ ^ 2 * ipaCrossR a b := by
    have hsplit : vecInner a b =
        vecInner (ipaLeft a) (ipaLeft b) + vecInner (ipaRight a) (ipaRight b) :=
      sum_pow_two_succ (f := fun i => a i * b i)
    rw [hsplit]
    simp only [vecInner, ipaCrossL, ipaCrossR, ipaFoldA, ipaFoldB,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc
      (x * ipaLeft a i + x⁻¹ * ipaRight a i) * (x⁻¹ * ipaLeft b i + x * ipaRight b i)
          = (x * x⁻¹) * (ipaLeft a i * ipaLeft b i) +
            x ^ 2 * (ipaLeft a i * ipaRight b i) +
            x⁻¹ ^ 2 * (ipaRight a i * ipaLeft b i) +
            (x⁻¹ * x) * (ipaRight a i * ipaRight b i) := by ring
      _ = x ^ 2 * (ipaLeft a i * ipaRight b i) +
          (ipaLeft a i * ipaLeft b i + ipaRight a i * ipaRight b i) +
          x⁻¹ ^ 2 * (ipaRight a i * ipaLeft b i) := by rw [hxx, hx'x]; ring
  rw [hP, ipaFoldP, ipaCommitL, ipaCommitR, pedersenVecCommit, pedersenVecCommit,
    pedersenVecCommit, pedersenVecCommit, hg_term, hh_term, hinner]
  simp only [smul_add, add_smul, ← mul_smul]
  abel

/-- Transcript of a `k`-round recursive inner-product argument (Algorithm 3, `main.tex:592-608`).
Each folding round sends two group elements `(L, R)`, ending with final scalars `(a, b)`. -/
inductive IpaTranscript (G F : Type*) : ℕ → Type _ where
  /-- Base case `n = 1` (`k = 0`): prover sends scalars `a, b ∈ F`. -/
  | base (a b : F) : IpaTranscript G F 0
  /-- Recursive step `n = 2^(k+1)`: prover sends `L, R ∈ G` and the sub-transcript. -/
  | step {k : ℕ} (L R : G) (rest : IpaTranscript G F k) : IpaTranscript G F (k + 1)

/-- Number of group elements transmitted in an `IpaTranscript`. -/
@[expose] def ipaTranscriptGroupElems {G F : Type*} : ∀ {k : ℕ}, IpaTranscript G F k → ℕ
  | 0, .base _ _ => 0
  | _ + 1, .step _ _ rest => 2 + ipaTranscriptGroupElems rest

/-- A `k`-round IPA transcript (`n = 2^k`) transmits exactly `2 k = 2 log₂ n` group elements
(`main.tex:265`). -/
theorem ipaTranscriptGroupElems_eq {G F : Type*} {k : ℕ} (tr : IpaTranscript G F k) :
    ipaTranscriptGroupElems tr = 2 * k := by
  induction tr with
  | base _ _ => rfl
  | step _ _ _ ih =>
    simp only [ipaTranscriptGroupElems, ih]
    omega

/-- Honest prover transcript for the recursive `INNERPRODUCT` function (Algorithm 3
`main.tex:592-608`) given verifier challenges `xs : Fin k → F`. -/
@[expose] def ipaHonestTranscript {F G : Type*} [Field F] [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ}, (Fin (2 ^ k) → G) → (Fin (2 ^ k) → G) → G →
      (Fin (2 ^ k) → F) → (Fin (2 ^ k) → F) → (Fin k → F) → IpaTranscript G F k
  | 0, _, _, _, a, b, _ => .base (a ⟨0, by decide⟩) (b ⟨0, by decide⟩)
  | _ + 1, g, h, u, a, b, xs =>
    let x := xs 0
    .step (ipaCommitL g h u a b) (ipaCommitR g h u a b)
      (ipaHonestTranscript (ipaFoldG g x) (ipaFoldH h x) u (ipaFoldA a x) (ipaFoldB b x)
        (Fin.tail xs))

/-- Verifier acceptance predicate for the recursive `INNERPRODUCT` function (Algorithm 3
`main.tex:592-608`). -/
@[expose] def ipaVerify {F G : Type*} [Field F] [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ}, (Fin (2 ^ k) → G) → (Fin (2 ^ k) → G) → G → G →
      (Fin k → F) → IpaTranscript G F k → Prop
  | 0, g, h, u, P, _, .base a b =>
    P = a • g ⟨0, by decide⟩ + b • h ⟨0, by decide⟩ + (a * b) • u
  | _ + 1, g, h, u, P, xs, .step L R rest =>
    let x := xs 0
    ipaVerify (ipaFoldG g x) (ipaFoldH h x) u (ipaFoldP P L R x) (Fin.tail xs) rest

/-- Base case of `ipaVerify`. -/
theorem ipaVerify_base {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (g h : Fin (2 ^ 0) → G) (u P : G) (xs : Fin 0 → F) (a b : F) :
    ipaVerify g h u P xs (.base a b) ↔
      P = a • g ⟨0, by decide⟩ + b • h ⟨0, by decide⟩ + (a * b) • u := Iff.rfl

/-- Recursive step of `ipaVerify`. -/
theorem ipaVerify_step {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}
    (g h : Fin (2 ^ (k + 1)) → G) (u P : G) (xs : Fin (k + 1) → F)
    (L R : G) (rest : IpaTranscript G F k) :
    ipaVerify g h u P xs (.step L R rest) ↔
      ipaVerify (ipaFoldG g (xs 0)) (ipaFoldH h (xs 0)) u (ipaFoldP P L R (xs 0))
        (Fin.tail xs) rest := Iff.rfl

private theorem sum_fin_pow_zero {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ 0) → M) :
    ∑ i : Fin (2 ^ 0), f i = f ⟨0, by decide⟩ :=
  Finset.sum_eq_single ⟨0, by decide⟩
    (fun j _ hj => absurd (Fin.ext (by have := j.isLt; simp at this; omega)) hj)
    (fun h => absurd (Finset.mem_univ _) h)

/-- Completeness of the recursive `INNERPRODUCT` subprotocol: whenever
`P = g^a h^b u^{⟨a, b⟩}` and all round challenges are nonzero, the honest prover transcript is
accepted. -/
theorem ipaVerify_honest {F G : Type*} [Field F] [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ} (g h : Fin (2 ^ k) → G) (u P : G) (a b : Fin (2 ^ k) → F) (xs : Fin k → F),
      (∀ i, xs i ≠ 0) →
      P = pedersenVecCommit g h a b + vecInner a b • u →
      ipaVerify g h u P xs (ipaHonestTranscript g h u a b xs)
  | 0, g, h, u, P, a, b, _, _, hP => by
    rw [ipaHonestTranscript, ipaVerify, hP, pedersenVecCommit, vectorCommit, vectorCommit,
      vecInner, sum_fin_pow_zero, sum_fin_pow_zero, sum_fin_pow_zero]
  | _ + 1, g, h, u, P, a, b, xs, hxs, hP => by
    simp only [ipaHonestTranscript, ipaVerify]
    exact ipaVerify_honest (ipaFoldG g (xs 0)) (ipaFoldH h (xs 0)) u
      (ipaFoldP P (ipaCommitL g h u a b) (ipaCommitR g h u a b) (xs 0))
      (ipaFoldA a (xs 0)) (ipaFoldB b (xs 0)) (Fin.tail xs)
      (fun i => hxs i.succ)
      (ipa_fold_invariant g h u P a b (hxs 0) hP)

/-- **Completeness of Algorithm 3 (`main.tex:576-612`)**: if
`P = g^a h^b` and `c = ⟨a, b⟩`, then after scaling `u_new = x₀ • u` and `P_new = P + c • u_new`,
the honest prover convinces the verifier for any nonzero challenges. -/
theorem ipa_protocol_complete {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}
    (g h : Fin (2 ^ k) → G) (u P : G) (c : F) (a b : Fin (2 ^ k) → F)
    (x₀ : F) (xs : Fin k → F) (hxs : ∀ i, xs i ≠ 0)
    (hP : P = pedersenVecCommit g h a b) (hc : c = vecInner a b) :
    ipaVerify g h (x₀ • u) (P + c • (x₀ • u)) xs
      (ipaHonestTranscript g h (x₀ • u) a b xs) :=
  ipaVerify_honest g h (x₀ • u) (P + c • (x₀ • u)) a b xs hxs (by rw [hP, hc])

/-! ### Section 2.3 & Algorithm 2: Polynomial Commitment Scheme -/

/-- The Lagrange basis evaluation vector `b_i = χ_i(z)` for `i ∈ {0, 1}^v` (`main.tex:278-282`). -/
@[expose] def mleBasisVec {v : ℕ} {F : Type*} [CommRing F] (z : Fin v → F) :
    (Fin v → Bool) → F :=
  fun i => lagrangeBasisEval i z

/-- Combined commitment `P = P₁ + h^b` formed by prover and verifier in Step 1 of Algorithm 2
(`main.tex:625`). -/
@[expose] def polyCommitOpenP {ι F G : Type*} [Fintype ι] [Semiring F] [AddCommMonoid G]
    [Module F G] (P₁ : G) (h : ι → G) (b : ι → F) : G :=
  P₁ + vectorCommit h b

/-- Definitional unfolding lemma for `polyCommitOpenP`. -/
theorem polyCommitOpenP_def {ι F G : Type*} [Fintype ι] [Semiring F] [AddCommMonoid G]
    [Module F G] (P₁ : G) (h : ι → G) (b : ι → F) :
    polyCommitOpenP P₁ h b = P₁ + vectorCommit h b := rfl

/-- Evaluating a multilinear extension `mle a` at `z` equals the inner product `⟨a, b⟩` where
`b_i = χ_i(z)` (`main.tex:274-282`). -/
theorem polyCommit_eval_eq_inner {v : ℕ} {F : Type*} [CommRing F]
    (a : (Fin v → Bool) → F) (z : Fin v → F) :
    MvPolynomial.eval z (mle a) = vecInner a (mleBasisVec z) :=
  eval_mle_eq_equation a z

/-- **Completeness of Algorithm 2 (`main.tex:615-629`)**: given an honest
commitment `P₁ = g^a` to the evaluation table of a `v`-variate multilinear polynomial `mle a`
(ordered along any bijection `e : (Fin v → Bool) ≃ Fin (2^v)`), forming `P = P₁ + h^b` with
`b = (χ_i(z))` and running Algorithm 3 on `(g, h, u, P, mle a (z), a, b)` succeeds. -/
theorem polyCommit_ipa_complete {v : ℕ} {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v))
    (g h : Fin (2 ^ v) → G) (u P₁ : G) (a : (Fin v → Bool) → F) (z : Fin v → F)
    (x₀ : F) (xs : Fin v → F) (hxs : ∀ i, xs i ≠ 0)
    (hP₁ : P₁ = vectorCommit g (a ∘ e.symm)) :
    ipaVerify g h (x₀ • u)
      (polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm) + MvPolynomial.eval z (mle a) • (x₀ • u))
      xs (ipaHonestTranscript g h (x₀ • u) (a ∘ e.symm) (mleBasisVec z ∘ e.symm) xs) := by
  refine ipa_protocol_complete g h u (polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm))
    (MvPolynomial.eval z (mle a)) (a ∘ e.symm) (mleBasisVec z ∘ e.symm) x₀ xs hxs ?_ ?_
  · rw [polyCommitOpenP, hP₁, pedersenVecCommit]
  · rw [polyCommit_eval_eq_inner a z]
    exact (vecInner_equiv e.symm a (mleBasisVec z)).symm

/-! ### Section 2.5 & Algorithm 6: Aggregated Range Proof Protocol -/

/-- Little-endian `n`-bit binary decomposition of a natural number `x` into `{0, 1}^n ⊆ F^n`. -/
@[expose] def natBitVec {F : Type*} [Semiring F] (n : ℕ) (x : ℕ) : Fin n → F :=
  fun b => if Nat.testBit x b.val then 1 else 0

/-- Every entry of `natBitVec n x` is `0` or `1`. -/
theorem natBitVec_zero_or_one {F : Type*} [Semiring F] (n x : ℕ) (b : Fin n) :
    natBitVec (F := F) n x b = 0 ∨ natBitVec (F := F) n x b = 1 := by
  unfold natBitVec
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Binary reconstruction: if `x < 2^n`, then `∑ b : Fin n, natBitVec n x b * 2^b = x` in any
semiring `F` (`main.tex:731`). -/
theorem sum_natBitVec_mul_pow_two {F : Type*} [Semiring F] :
    ∀ (n x : ℕ), x < 2 ^ n →
      ∑ b : Fin n, natBitVec (F := F) n x b * (2 : F) ^ b.val = (x : F)
  | 0, x, hx => by
    have hx0 : x = 0 := by omega
    subst hx0
    simp
  | n + 1, x, hx => by
    rw [Fin.sum_univ_succ]
    have hlow : x / 2 < 2 ^ n := by rw [pow_succ'] at hx; omega
    have ih := sum_natBitVec_mul_pow_two (F := F) n (x / 2) hlow
    have htail :
        ∑ b : Fin n, natBitVec (F := F) (n + 1) x b.succ * (2 : F) ^ b.succ.val =
          (∑ b : Fin n, natBitVec (F := F) n (x / 2) b * (2 : F) ^ b.val) * 2 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [natBitVec, Fin.val_succ, Nat.testBit_succ, pow_succ, mul_assoc]
    rw [htail, ih]
    have h0 : natBitVec (F := F) (n + 1) x 0 * (2 : F) ^ (0 : Fin (n + 1)).val =
        ((x % 2 : ℕ) : F) := by
      simp only [natBitVec, Fin.val_zero, pow_zero, mul_one, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
    rw [h0]
    have hdiv : x % 2 + x / 2 * 2 = x := by omega
    calc
      ((x % 2 : ℕ) : F) + ((x / 2 : ℕ) : F) * 2
          = ((x % 2 + x / 2 * 2 : ℕ) : F) := by push_cast; rfl
      _ = (x : F) := by rw [hdiv]

/-- Concatenated `m * n`-bit vector `a_L` for `m` values in `[0, 2^n - 1]` (Algorithm 6 line 731).
-/
@[expose] def aggBitVec {m n : ℕ} {F : Type*} [Semiring F] (vals : Fin m → ℕ) :
    Fin m × Fin n → F :=
  fun k => natBitVec n (vals k.1) k.2

/-- Complement bit vector `a_R = a_L - 1^{mn}` (Algorithm 6 line 732). -/
@[expose] def aggBitComplement {m n : ℕ} {F : Type*} [Ring F]
    (aL : Fin m × Fin n → F) : Fin m × Fin n → F :=
  fun k => aL k - 1

/-- Powers of `y`, indexed linearly over `Fin m × Fin n` via `finProdFinEquiv`. -/
@[expose] def yPowVec {m n : ℕ} {F : Type*} [Semiring F] (y : F) : Fin m × Fin n → F :=
  fun k => y ^ (finProdFinEquiv k).val

/-- Entrywise projection lemma for `yPowVec`. -/
theorem yPowVec_apply {m n : ℕ} {F : Type*} [Semiring F] (y : F) (k : Fin m × Fin n) :
    yPowVec y k = y ^ (finProdFinEquiv k).val := rfl

/-- Powers of `z`, `z^m = (1, z, ..., z^{m-1})`. -/
@[expose] def zPowVec {m : ℕ} {F : Type*} [Semiring F] (z : F) : Fin m → F :=
  fun j => z ^ j.val

/-- The offset scalar `δ(y, z) = (z - z^2) ⟨1^{mn}, y^{mn}⟩ - ∑_{j=1}^m z^{j+2} ⟨1^n, 2^n⟩`
(Algorithm 6 line 739). -/
@[expose] def rangeDelta (m n : ℕ) {F : Type*} [Ring F] (y z : F) : F :=
  (z - z ^ 2) * (∑ k : Fin m × Fin n, yPowVec y k) -
    ∑ j : Fin m, z ^ (j.val + 3) * (∑ b : Fin n, (2 : F) ^ b.val)

/-- Left masked vector `ℓ = a_L - z · 1^{mn}` (Algorithm 6 line 735). -/
@[expose] def rangeL {m n : ℕ} {F : Type*} [Ring F]
    (aL : Fin m × Fin n → F) (z : F) : Fin m × Fin n → F :=
  fun k => aL k - z

/-- Entrywise projection lemma for `rangeL`. -/
theorem rangeL_apply {m n : ℕ} {F : Type*} [Ring F]
    (aL : Fin m × Fin n → F) (z : F) (k : Fin m × Fin n) :
    rangeL aL z k = aL k - z := rfl

/-- Right masked vector `r = y^{mn} ∘ (a_R + z · 1^{mn}) + ∑_{j=1}^m z^{1+j} (0 || 2^n || 0)`
(Algorithm 6 line 735). -/
@[expose] def rangeR {m n : ℕ} {F : Type*} [Ring F]
    (aR : Fin m × Fin n → F) (y z : F) : Fin m × Fin n → F :=
  fun k => yPowVec y k * (aR k + z) + z ^ (k.1.val + 2) * (2 : F) ^ k.2.val

/-- Entrywise projection lemma for `rangeR`. -/
theorem rangeR_apply {m n : ℕ} {F : Type*} [Ring F]
    (aR : Fin m × Fin n → F) (y z : F) (k : Fin m × Fin n) :
    rangeR aR y z k = yPowVec y k * (aR k + z) + z ^ (k.1.val + 2) * (2 : F) ^ k.2.val := rfl

/-- Claimed inner product `q(z) = ⟨z^m, v⟩` (Algorithm 6 line 736). -/
@[expose] def rangeQ {m : ℕ} {F : Type*} [Semiring F] (z : F) (v : Fin m → F) : F :=
  vecInner (zPowVec z) v

/-- Definitional unfolding lemma for `rangeQ`. -/
theorem rangeQ_def {m : ℕ} {F : Type*} [Semiring F] (z : F) (v : Fin m → F) :
    rangeQ z v = vecInner (zPowVec z) v := rfl

/-- Claimed inner product `t = δ(y, z) + z^2 · q(z)` (Algorithm 6 line 740). -/
@[expose] def rangeT {m : ℕ} (n : ℕ) {F : Type*} [Ring F]
    (y z : F) (v : Fin m → F) : F :=
  rangeDelta m n y z + z ^ 2 * rangeQ z v

/-- Definitional unfolding lemma for `rangeT`. -/
theorem rangeT_def {m : ℕ} (n : ℕ) {F : Type*} [Ring F]
    (y z : F) (v : Fin m → F) :
    rangeT n y z v = rangeDelta m n y z + z ^ 2 * rangeQ z v := rfl

/-- Rescaled generator vector `h'_k = (y⁻¹)^k • h_k` (Algorithm 6 line 739). -/
@[expose] def rangeHPrime {m n : ℕ} {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (h : Fin m × Fin n → G) (y : F) : Fin m × Fin n → G :=
  fun k => (y⁻¹) ^ (finProdFinEquiv k).val • h k

/-- Entrywise projection lemma for `rangeHPrime`. -/
theorem rangeHPrime_apply {m n : ℕ} {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (h : Fin m × Fin n → G) (y : F) (k : Fin m × Fin n) :
    rangeHPrime h y k = (y⁻¹) ^ (finProdFinEquiv k).val • h k := rfl

/-- Verifier's derived commitment `P''` for `(ℓ, r)` in Step 11 of Algorithm 6 (`main.tex:741`). -/
@[expose] def rangePPrime {m n : ℕ} {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (A : G) (g h : Fin m × Fin n → G) (y z : F) : G :=
  A + vectorCommit g (fun _ => -z) +
    vectorCommit (rangeHPrime h y) (fun k => z * yPowVec y k) +
    ∑ j : Fin m, ∑ b : Fin n, (z ^ (j.val + 2) * (2 : F) ^ b.val) • rangeHPrime h y (j, b)

/-- Exact algebraic expansion of `⟨ℓ, r⟩ - t` in powers of `y` and `z` for arbitrary vectors
`aL`, `aR`, `v`. -/
theorem rangeProof_error_expansion {m n : ℕ} {F : Type*} [CommRing F]
    (aL aR : Fin m × Fin n → F) (v : Fin m → F) (y z : F) :
    vecInner (rangeL aL z) (rangeR aR y z) - rangeT n y z v =
      (∑ k : Fin m × Fin n, (aL k * aR k) * yPowVec y k) +
      z * (∑ k : Fin m × Fin n, (aL k - aR k - 1) * yPowVec y k) +
      ∑ j : Fin m, z ^ (j.val + 2) * ((∑ b : Fin n, aL (j, b) * (2 : F) ^ b.val) - v j) := by
  have h1 :
      vecInner (rangeL aL z) (rangeR aR y z) =
        (∑ k : Fin m × Fin n, (aL k - z) * (yPowVec y k * (aR k + z))) +
        ∑ k : Fin m × Fin n, (aL k - z) * (z ^ (k.1.val + 2) * (2 : F) ^ k.2.val) := by
    simp only [vecInner, rangeL, rangeR, mul_add, Finset.sum_add_distrib]
  have h2 :
      ∑ k : Fin m × Fin n, (aL k - z) * (yPowVec y k * (aR k + z)) =
        (∑ k : Fin m × Fin n, (aL k * aR k) * yPowVec y k) +
        z * (∑ k : Fin m × Fin n, (aL k - aR k - 1) * yPowVec y k) +
        (z - z ^ 2) * (∑ k : Fin m × Fin n, yPowVec y k) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have h3 :
      ∑ k : Fin m × Fin n, (aL k - z) * (z ^ (k.1.val + 2) * (2 : F) ^ k.2.val) =
        (∑ j : Fin m, z ^ (j.val + 2) * (∑ b : Fin n, aL (j, b) * (2 : F) ^ b.val)) -
        ∑ j : Fin m, z ^ (j.val + 3) * (∑ b : Fin n, (2 : F) ^ b.val) := by
    rw [Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have h4 :
      z ^ 2 * rangeQ z v = ∑ j : Fin m, z ^ (j.val + 2) * v j := by
    simp only [rangeQ, vecInner, zPowVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have h5 :
      (∑ j : Fin m, z ^ (j.val + 2) * (∑ b : Fin n, aL (j, b) * (2 : F) ^ b.val)) -
        ∑ j : Fin m, z ^ (j.val + 2) * v j =
      ∑ j : Fin m, z ^ (j.val + 2) * ((∑ b : Fin n, aL (j, b) * (2 : F) ^ b.val) - v j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, h2, h3, rangeT, rangeDelta, h4]
  calc
    (∑ k : Fin m × Fin n, aL k * aR k * yPowVec y k) +
        z * (∑ k : Fin m × Fin n, (aL k - aR k - 1) * yPowVec y k) +
        (z - z ^ 2) * (∑ k : Fin m × Fin n, yPowVec y k) +
        ((∑ j : Fin m, z ^ (j.val + 2) * (∑ b : Fin n, aL (j, b) * (2 : F) ^ b.val)) -
          ∑ j : Fin m, z ^ (j.val + 3) * (∑ b : Fin n, (2 : F) ^ b.val)) -
        ((z - z ^ 2) * (∑ k : Fin m × Fin n, yPowVec y k) -
          (∑ j : Fin m, z ^ (j.val + 3) * (∑ b : Fin n, (2 : F) ^ b.val)) +
          ∑ j : Fin m, z ^ (j.val + 2) * v j)
        = (∑ k : Fin m × Fin n, aL k * aR k * yPowVec y k) +
          z * (∑ k : Fin m × Fin n, (aL k - aR k - 1) * yPowVec y k) +
          ((∑ j : Fin m, z ^ (j.val + 2) * (∑ b : Fin n, aL (j, b) * (2 : F) ^ b.val)) -
            ∑ j : Fin m, z ^ (j.val + 2) * v j) := by ring
    _ = _ := by rw [h5]

/-- **Completeness of Algorithm 6 inner product (Step 10 / 12, `main.tex:740-742`)**: if each
`vals j < 2^n` and `v j = vals j`, then `aL = aggBitVec vals` and `aR = aggBitComplement aL`
satisfy `⟨ℓ, r⟩ = t`. -/
theorem rangeProof_inner_eq {m n : ℕ} {F : Type*} [CommRing F]
    (vals : Fin m → ℕ) (hvals : ∀ j, vals j < 2 ^ n) (y z : F) :
    let aL : Fin m × Fin n → F := aggBitVec vals
    let aR : Fin m × Fin n → F := aggBitComplement aL
    let v : Fin m → F := fun j => (vals j : F)
    vecInner (rangeL aL z) (rangeR aR y z) = rangeT n y z v := by
  intro aL aR v
  rw [← sub_eq_zero, rangeProof_error_expansion]
  have hterm1 : ∀ k : Fin m × Fin n, aL k * aR k = 0 := fun k => by
    rcases natBitVec_zero_or_one (F := F) n (vals k.1) k.2 with h0 | h1
    · simp [aL, aR, aggBitVec, aggBitComplement, h0]
    · simp [aL, aR, aggBitVec, aggBitComplement, h1]
  have hterm2 : ∀ k : Fin m × Fin n, aL k - aR k - 1 = 0 := fun k => by
    simp [aR, aggBitComplement]
  have hterm3 : ∀ j : Fin m, (∑ b : Fin n, aL (j, b) * (2 : F) ^ b.val) - v j = 0 := fun j => by
    rw [sub_eq_zero]
    exact sum_natBitVec_mul_pow_two n (vals j) (hvals j)
  simp only [hterm1, hterm2, hterm3, zero_mul, mul_zero, Finset.sum_const_zero, add_zero]

/-- **Completeness of Algorithm 6 commitment check (Step 11 / 12, `main.tex:741-742`)**: for
`y ≠ 0` and `A = g^{a_L} h^{a_R}`, the verifier's derived commitment `P''` equals
`g^ℓ (h')^r`. -/
theorem rangeProof_commit_eq {m n : ℕ} {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (g h : Fin m × Fin n → G) (A : G) (aL aR : Fin m × Fin n → F) {y : F} (hy : y ≠ 0) (z : F)
    (hA : A = pedersenVecCommit g h aL aR) :
    rangePPrime A g h y z =
      pedersenVecCommit g (rangeHPrime h y) (rangeL aL z) (rangeR aR y z) := by
  have hgl : vectorCommit g aL + vectorCommit g (fun _ => -z) = vectorCommit g (rangeL aL z) := by
    rw [← vectorCommit_add]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [rangeL, sub_eq_add_neg]
  have hhr :
      vectorCommit h aR + vectorCommit (rangeHPrime h y) (fun k => z * yPowVec y k) +
        ∑ j : Fin m, ∑ b : Fin n, (z ^ (j.val + 2) * (2 : F) ^ b.val) • rangeHPrime h y (j, b) =
      vectorCommit (rangeHPrime h y) (rangeR aR y z) := by
    have hsum :
        (∑ j : Fin m, ∑ b : Fin n,
          (z ^ (j.val + 2) * (2 : F) ^ b.val) • rangeHPrime h y (j, b)) =
        ∑ k : Fin m × Fin n, (z ^ (k.1.val + 2) * (2 : F) ^ k.2.val) • rangeHPrime h y k :=
      (Fintype.sum_prod_type
        (fun k : Fin m × Fin n => (z ^ (k.1.val + 2) * (2 : F) ^ k.2.val) • rangeHPrime h y k)).symm
    rw [hsum]
    simp only [vectorCommit, rangeHPrime, rangeR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hyk : yPowVec y k * (y⁻¹) ^ (finProdFinEquiv k).val = 1 := by
      rw [yPowVec, ← mul_pow, mul_inv_cancel₀ hy, one_pow]
    simp only [← mul_smul, ← add_smul]
    congr 1
    calc
      aR k + z * yPowVec y k * (y⁻¹) ^ (finProdFinEquiv k).val +
          z ^ (k.1.val + 2) * (2 : F) ^ k.2.val * (y⁻¹) ^ (finProdFinEquiv k).val
          = aR k * 1 + z * yPowVec y k * (y⁻¹) ^ (finProdFinEquiv k).val +
            z ^ (k.1.val + 2) * (2 : F) ^ k.2.val * (y⁻¹) ^ (finProdFinEquiv k).val := by ring
      _ = aR k * (yPowVec y k * (y⁻¹) ^ (finProdFinEquiv k).val) +
            z * yPowVec y k * (y⁻¹) ^ (finProdFinEquiv k).val +
            z ^ (k.1.val + 2) * (2 : F) ^ k.2.val * (y⁻¹) ^ (finProdFinEquiv k).val := by rw [hyk]
      _ = (yPowVec y k * (aR k + z) + z ^ (k.1.val + 2) * (2 : F) ^ k.2.val) *
            (y⁻¹) ^ (finProdFinEquiv k).val := by ring
  rw [rangePPrime, hA, pedersenVecCommit, pedersenVecCommit, ← hgl, ← hhr]
  abel

/-- The bivariate error polynomial in `(Y, Z) = (X 0, X 1)` measuring the range-proof inner-product
discrepancy `⟨ℓ(Z), r(Y, Z)⟩ - (δ(Y, Z) + Z^2 ⟨Z^m, v⟩)`. -/
@[expose] noncomputable def rangeErrorPoly {m n : ℕ} {F : Type*} [CommRing F]
    (aL aR : Fin m × Fin n → F) (v : Fin m → F) : MvPolynomial (Fin 2) F :=
  (∑ k : Fin m × Fin n,
      monomial (Finsupp.single (0 : Fin 2) (finProdFinEquiv k).val) (aL k * aR k)) +
    (∑ k : Fin m × Fin n,
      monomial (Finsupp.single (0 : Fin 2) (finProdFinEquiv k).val + Finsupp.single (1 : Fin 2) 1)
        (aL k - aR k - 1)) +
    ∑ j : Fin m,
      monomial (Finsupp.single (1 : Fin 2) (j.val + 2))
        ((∑ b : Fin n, aL (j, b) * (2 : F) ^ b.val) - v j)

/-- Definitional unfolding lemma for `rangeErrorPoly`. -/
theorem rangeErrorPoly_def {m n : ℕ} {F : Type*} [CommRing F]
    (aL aR : Fin m × Fin n → F) (v : Fin m → F) :
    rangeErrorPoly aL aR v =
      (∑ k : Fin m × Fin n,
          monomial (Finsupp.single (0 : Fin 2) (finProdFinEquiv k).val) (aL k * aR k)) +
        (∑ k : Fin m × Fin n,
          monomial
            (Finsupp.single (0 : Fin 2) (finProdFinEquiv k).val + Finsupp.single (1 : Fin 2) 1)
            (aL k - aR k - 1)) +
        ∑ j : Fin m,
          monomial (Finsupp.single (1 : Fin 2) (j.val + 2))
            ((∑ b : Fin n, aL (j, b) * (2 : F) ^ b.val) - v j) := rfl

/-- Evaluating `rangeErrorPoly aL aR v` at `![y, z]` recovers `⟨ℓ, r⟩ - t`. -/
theorem eval_rangeErrorPoly {m n : ℕ} {F : Type*} [CommRing F]
    (aL aR : Fin m × Fin n → F) (v : Fin m → F) (y z : F) :
    MvPolynomial.eval ![y, z] (rangeErrorPoly aL aR v) =
      vecInner (rangeL aL z) (rangeR aR y z) - rangeT n y z v := by
  rw [rangeProof_error_expansion, rangeErrorPoly, map_add, map_add, map_sum, map_sum, map_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp [eval_monomial, yPowVec]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [eval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      simp only [Finsupp.prod_single_index, pow_zero, pow_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, yPowVec]
      ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [eval_monomial, Finsupp.prod_single_index, pow_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    ring

/-- **Exact algebraic soundness of Algorithm 6**: `rangeErrorPoly aL aR v = 0` iff every entry of
`aL` is a Boolean bit `{0, 1}`, `aR = aL - 1`, and each `n`-bit block of `aL` reconstructs `v j`.
-/
theorem rangeErrorPoly_eq_zero_iff {m n : ℕ} {F : Type*} [CommRing F] [IsDomain F]
    (aL aR : Fin m × Fin n → F) (v : Fin m → F) :
    rangeErrorPoly aL aR v = 0 ↔
      (∀ k, (aL k = 0 ∨ aL k = 1) ∧ aR k = aL k - 1) ∧
      (∀ j, ∑ b : Fin n, aL (j, b) * (2 : F) ^ b.val = v j) := by
  constructor
  · intro hzero
    have hcoeff : ∀ d : Fin 2 →₀ ℕ, (rangeErrorPoly aL aR v).coeff d = 0 := fun d => by
      rw [hzero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    have h1 : ∀ k : Fin m × Fin n, aL k * aR k = 0 := fun k => by
      have hc := hcoeff (Finsupp.single (0 : Fin 2) (finProdFinEquiv k).val)
      simp only [rangeErrorPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
      have hs1 :
          (∑ k' : Fin m × Fin n,
            if Finsupp.single (0 : Fin 2) (finProdFinEquiv k').val =
                Finsupp.single (0 : Fin 2) (finProdFinEquiv k).val
            then aL k' * aR k' else 0) = aL k * aR k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'
          refine ite_eq_right fun heq => False.elim (hk' ?_)
          have h0 : (finProdFinEquiv k').val = (finProdFinEquiv k).val := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
            simpa using this
          exact finProdFinEquiv.injective (Fin.ext h0)
        · intro h; exact absurd (Finset.mem_univ k) h
      have hs2 :
          (∑ k' : Fin m × Fin n,
            if Finsupp.single (0 : Fin 2) (finProdFinEquiv k').val +
                Finsupp.single (1 : Fin 2) 1 =
                Finsupp.single (0 : Fin 2) (finProdFinEquiv k).val
            then aL k' - aR k' - 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k' _ => ite_eq_right fun heq => False.elim ?_
        have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp at h1'
      have hs3 :
          (∑ j : Fin m,
            if Finsupp.single (1 : Fin 2) (j.val + 2) =
                Finsupp.single (0 : Fin 2) (finProdFinEquiv k).val
            then (∑ b : Fin n, aL (j, b) * (2 : F) ^ b.val) - v j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ite_eq_right fun heq => False.elim ?_
        have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp at h1'
      rw [hs1, hs2, hs3, add_zero, add_zero] at hc
      exact hc
    have h2 : ∀ k : Fin m × Fin n, aL k - aR k - 1 = 0 := fun k => by
      have hc := hcoeff (Finsupp.single (0 : Fin 2) (finProdFinEquiv k).val +
        Finsupp.single (1 : Fin 2) 1)
      simp only [rangeErrorPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
      have hs1 :
          (∑ k' : Fin m × Fin n,
            if Finsupp.single (0 : Fin 2) (finProdFinEquiv k').val =
                Finsupp.single (0 : Fin 2) (finProdFinEquiv k).val +
                  Finsupp.single (1 : Fin 2) 1
            then aL k' * aR k' else 0) = 0 := by
        refine Finset.sum_eq_zero fun k' _ => ite_eq_right fun heq => False.elim ?_
        have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp at h1'
      have hs2 :
          (∑ k' : Fin m × Fin n,
            if Finsupp.single (0 : Fin 2) (finProdFinEquiv k').val +
                Finsupp.single (1 : Fin 2) 1 =
                Finsupp.single (0 : Fin 2) (finProdFinEquiv k).val +
                  Finsupp.single (1 : Fin 2) 1
            then aL k' - aR k' - 1 else 0) = aL k - aR k - 1 := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro k' _ hk'
          refine ite_eq_right fun heq => False.elim (hk' ?_)
          have h0 : (finProdFinEquiv k').val = (finProdFinEquiv k).val := by
            have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) heq
            simpa using this
          exact finProdFinEquiv.injective (Fin.ext h0)
        · intro h; exact absurd (Finset.mem_univ k) h
      have hs3 :
          (∑ j : Fin m,
            if Finsupp.single (1 : Fin 2) (j.val + 2) =
                Finsupp.single (0 : Fin 2) (finProdFinEquiv k).val +
                  Finsupp.single (1 : Fin 2) 1
            then (∑ b : Fin n, aL (j, b) * (2 : F) ^ b.val) - v j else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ite_eq_right fun heq => False.elim ?_
        have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp at h1'
      rw [hs1, hs2, hs3, zero_add, add_zero] at hc
      exact hc
    have h3 : ∀ j : Fin m, (∑ b : Fin n, aL (j, b) * (2 : F) ^ b.val) - v j = 0 := fun j => by
      have hc := hcoeff (Finsupp.single (1 : Fin 2) (j.val + 2))
      simp only [rangeErrorPoly, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hc
      have hs1 :
          (∑ k' : Fin m × Fin n,
            if Finsupp.single (0 : Fin 2) (finProdFinEquiv k').val =
                Finsupp.single (1 : Fin 2) (j.val + 2)
            then aL k' * aR k' else 0) = 0 := by
        refine Finset.sum_eq_zero fun k' _ => ite_eq_right fun heq => False.elim ?_
        have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp at h1'
      have hs2 :
          (∑ k' : Fin m × Fin n,
            if Finsupp.single (0 : Fin 2) (finProdFinEquiv k').val +
                Finsupp.single (1 : Fin 2) 1 =
                Finsupp.single (1 : Fin 2) (j.val + 2)
            then aL k' - aR k' - 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun k' _ => ite_eq_right fun heq => False.elim ?_
        have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
        simp at h1'
      have hs3 :
          (∑ j' : Fin m,
            if Finsupp.single (1 : Fin 2) (j'.val + 2) =
                Finsupp.single (1 : Fin 2) (j.val + 2)
            then (∑ b : Fin n, aL (j', b) * (2 : F) ^ b.val) - v j' else 0) =
          (∑ b : Fin n, aL (j, b) * (2 : F) ^ b.val) - v j := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'
          refine ite_eq_right fun heq => False.elim (hj' ?_)
          have h1' := congrArg (fun f : Fin 2 →₀ ℕ => f 1) heq
          simp only [Finsupp.single_eq_same] at h1'
          exact Fin.ext (by omega)
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [hs1, hs2, hs3, zero_add, zero_add] at hc
      exact hc
    refine ⟨fun k => ?_, fun j => sub_eq_zero.mp (h3 j)⟩
    have haR : aR k = aL k - 1 := eq_of_sub_eq_zero <| by
      calc
        aR k - (aL k - 1) = -(aL k - aR k - 1) := by ring
        _ = 0 := by rw [h2 k, neg_zero]
    have hmul : aL k * (aL k - 1) = 0 := haR ▸ h1 k
    rcases mul_eq_zero.mp hmul with h0 | h1'
    · exact ⟨Or.inl h0, haR⟩
    · exact ⟨Or.inr (sub_eq_zero.mp h1'), haR⟩
  · rintro ⟨hbits, hrecon⟩
    rw [rangeErrorPoly]
    have hs1 : ∀ k, aL k * aR k = 0 := fun k => by
      rcases (hbits k).1 with h0 | h1
      · simp [(hbits k).2, h0]
      · simp [(hbits k).2, h1]
    have hs2 : ∀ k, aL k - aR k - 1 = 0 := fun k => by
      rw [(hbits k).2]; ring
    have hs3 : ∀ j, (∑ b : Fin n, aL (j, b) * (2 : F) ^ b.val) - v j = 0 := fun j =>
      sub_eq_zero.mpr (hrecon j)
    simp only [hs1, hs2, hs3, map_zero, Finset.sum_const_zero, add_zero]

/-- If every entry of `aL` is in `{0, 1}` and block `j` reconstructs `v j`, then `v j` is the
field cast of a natural number strictly less than `2^n`. -/
theorem exists_nat_lt_pow_of_bit_decomp {n : ℕ} {F : Type*} [Semiring F]
    {a : Fin n → F} (hbits : ∀ b, a b = 0 ∨ a b = 1) :
    ∃ x : ℕ, x < 2 ^ n ∧ (x : F) = ∑ b : Fin n, a b * (2 : F) ^ b.val := by
  classical
  let bitNat : Fin n → ℕ := fun b => if a b = 0 then 0 else 1
  refine ⟨∑ b : Fin n, bitNat b * 2 ^ b.val, ?_, ?_⟩
  · have hle : ∑ b : Fin n, bitNat b * 2 ^ b.val ≤ ∑ b : Fin n, 2 ^ b.val := by
      refine Finset.sum_le_sum fun b _ => ?_
      dsimp [bitNat]
      split_ifs <;> simp
    have hgeom : ∀ k : ℕ, (∑ b : Fin k, 2 ^ b.val) + 1 = 2 ^ k := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [pow_succ, mul_two]
        omega
    exact Nat.lt_of_le_of_lt hle (Nat.lt_of_succ_le (hgeom n).le)
  · push_cast
    refine Finset.sum_congr rfl fun b _ => ?_
    rcases hbits b with h0 | h1
    · simp [bitNat, h0]
    · by_cases hz : (1 : F) = 0
      · simp [bitNat, h1, hz]
      · simp [bitNat, h1, hz]

/-- Total degree bound on `rangeErrorPoly`: at most `max (m * n) (m + 1)`. -/
theorem totalDegree_rangeErrorPoly_le {m n : ℕ} {F : Type*} [CommRing F]
    (aL aR : Fin m × Fin n → F) (v : Fin m → F) :
    (rangeErrorPoly aL aR v).totalDegree ≤ max (m * n) (m + 1) := by
  rw [rangeErrorPoly]
  refine (totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine (totalDegree_monomial_le _ _).trans ?_
      simp only [Finsupp.sum_single_index, id_eq]
      exact le_trans (Nat.le_of_lt (finProdFinEquiv k).isLt) (le_max_left _ _)
    · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k _ => ?_)
      refine (totalDegree_monomial_le _ _).trans ?_
      have hsum : (Finsupp.single (0 : Fin 2) (finProdFinEquiv k).val +
          Finsupp.single (1 : Fin 2) 1).sum (fun _ => id) = (finProdFinEquiv k).val + 1 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
        simp only [Finsupp.sum_single_index, id_eq]
      rw [hsum]
      exact le_trans (finProdFinEquiv k).isLt (le_max_left _ _)
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_monomial_le _ _).trans ?_
    simp only [Finsupp.sum_single_index, id_eq]
    have hj : j.val + 2 ≤ m + 1 := by omega
    exact le_trans hj (le_max_right _ _)

/-- **Soundness of the aggregated range proof reduction (Algorithm 6, `main.tex:719-746`)**: if
some coordinate `v j` is not the cast of an `n`-bit natural number in `[0, 2^n - 1]`, then for
ANY prover commitment vectors `aL, aR`, the probability over uniform random `(y, z) ∈ F × F` that
the inner-product equation `⟨ℓ, r⟩ = t` holds is at most `max (m * n) (m + 1) / |F|`. -/
theorem rangeProof_soundness_bound {m n : ℕ} {F : Type*} [Field F] [Fintype F]
    (aL aR : Fin m × Fin n → F) (v : Fin m → F)
    (hbad : ¬ ∀ j : Fin m, ∃ x : ℕ, x < 2 ^ n ∧ v j = (x : F)) :
    (Cslib.Probability.PMF.uniformOfFintype (Fin 2 → F)).toOuterMeasure
        {yz : Fin 2 → F |
          vecInner (rangeL aL (yz 1)) (rangeR aR (yz 0) (yz 1)) =
            rangeT n (yz 0) (yz 1) v} ≤
      ((max (m * n) (m + 1) : ℕ) : ℝ≥0∞) / Fintype.card F := by
  classical
  have hne : rangeErrorPoly aL aR v ≠ 0 := by
    intro h0
    rw [rangeErrorPoly_eq_zero_iff] at h0
    apply hbad
    intro j
    obtain ⟨x, hxlt, hxeq⟩ := exists_nat_lt_pow_of_bit_decomp (fun b => (h0.1 (j, b)).1)
    exact ⟨x, hxlt, (h0.2 j).symm.trans hxeq.symm⟩
  have hcount :
      (Finset.univ.filter fun yz : Fin 2 → F =>
        MvPolynomial.eval yz (rangeErrorPoly aL aR v) = 0).card * Fintype.card F ≤
      max (m * n) (m + 1) * Fintype.card F ^ 2 :=
    MvPolynomial.card_filter_eval_eq_zero_mul_card_le hne (totalDegree_rangeErrorPoly_le aL aR v)
  have hfilter :
      (Finset.univ.filter fun yz : Fin 2 → F =>
        vecInner (rangeL aL (yz 1)) (rangeR aR (yz 0) (yz 1)) = rangeT n (yz 0) (yz 1) v) =
      (Finset.univ.filter fun yz : Fin 2 → F =>
        MvPolynomial.eval yz (rangeErrorPoly aL aR v) = 0) := by
    ext yz
    have hyz : ![yz 0, yz 1] = yz := by
      funext i
      fin_cases i <;> rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    conv_rhs => rw [← hyz]
    rw [eval_rangeErrorPoly, sub_eq_zero]
  rw [Cslib.Probability.PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun, Fintype.card_fin]
  have hF_ne_zero : (Fintype.card F : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hF_ne_top : (Fintype.card F : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpow_ne_zero : ((Fintype.card F ^ 2 : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero 2 Fintype.card_ne_zero)
  have hpow_ne_top : ((Fintype.card F ^ 2 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [← div_eq_mul_inv, ENNReal.div_le_iff_le_mul (Or.inl hpow_ne_zero) (Or.inl hpow_ne_top),
    div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (Or.inl hF_ne_zero) (Or.inl hF_ne_top)]
  have hset :
      (Finset.univ.filter fun x : Fin 2 → F =>
        x ∈ {yz : Fin 2 → F |
          vecInner (rangeL aL (yz 1)) (rangeR aR (yz 0) (yz 1)) =
            rangeT n (yz 0) (yz 1) v}).card =
      (Finset.univ.filter fun yz : Fin 2 → F =>
        MvPolynomial.eval yz (rangeErrorPoly aL aR v) = 0).card := by
    rw [← hfilter]
    rfl
  rw [hset]
  exact_mod_cast hcount

end Papers.arxiv_2505_17623

