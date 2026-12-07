module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yvain Bruned, Yingtong Hou, "Renormalising
   Feynman diagrams with multi-indices", arXiv:2501.08151 (v3),
   https://arxiv.org/abs/2501.08151v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_08151.MultiIndex
public import Mathlib.Algebra.MvPolynomial.Derivation
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Data.Nat.Choose.Multinomial

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Index Insertion Products, Extraction-Contraction Coproducts, and Twisted Antipodes

Formalizes the multi-index insertion algebra, reduced and full extraction-contraction coproducts,
twisted antipodes, and insertion rules of Bruned and Hou (`arXiv:2501.08151v3`, Sections 3.2 and
4.2): `derivD` and `derivD_pow_monomial`, `insertMRaw` / `insertM` (`insertion_product`, L2050),
`simInsertMRaw` / `barSimInsertMRaw` (`multiple_insertion`, L2096–2104, L2235–2240),
`extractCoeffM` and Proposition `LOT_coproduct2` (`dual_Delta`, L2120–2221), `deltaMFull`,
`deltaM`, `projNegM`, `deltaMMinus`, `deltaMMinusUnproj`, `deltaMHat` (L2701–2709, L2951),
`antipodeM` and `antipodeMHat` (L2714–2722, L2958–2964), and rules `IsRuleMultiIndex`,
`projRuleM`, `deltaMRule`, `deltaMMinusRule` (`def:rules`, L2058, L2909).
-/

namespace Papers.arxiv_2501_08151

open scoped BigOperators TensorProduct

public section

/-! ### The Derivation `D = \sum_k z_{k+1} \partial_{z_k}` -/

/-- The derivation `D = \sum_{k \in \mathbb{N}} z_{k+1} \partial_{z_k}` on raw polynomials. -/
noncomputable def derivD : Derivation ℝ (MvPolynomial ℕ ℝ) (MvPolynomial ℕ ℝ) :=
  MvPolynomial.mkDerivation ℝ fun k ↦ MvPolynomial.X (k + 1)

/-- Unfolding lemma for `derivD`. -/
theorem derivD_def :
    derivD = MvPolynomial.mkDerivation ℝ fun k ↦ MvPolynomial.X (k + 1) := by rfl

@[simp] theorem derivD_X (k : ℕ) : derivD (MvPolynomial.X k) = MvPolynomial.X (k + 1) := by
  simp [derivD]

@[simp] theorem derivD_iterate_X (r k : ℕ) :
    derivD^[r] (MvPolynomial.X k) = MvPolynomial.X (k + r) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply', ih, derivD_X, Nat.add_assoc]

/-- Iterates of `derivD` map `0` to `0`. -/
theorem derivD_iterate_zero (r : ℕ) : derivD^[r] (0 : MvPolynomial ℕ ℝ) = 0 := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- `derivD^[r]` is additive. -/
theorem derivD_iterate_add (r : ℕ) (p q : MvPolynomial ℕ ℝ) :
    derivD^[r] (p + q) = derivD^[r] p + derivD^[r] q := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, map_add]

/-- `derivD^[r]` commutes with scalar multiplication. -/
theorem derivD_iterate_smul (r : ℕ) (c : ℝ) (p : MvPolynomial ℕ ℝ) :
    derivD^[r] (c • p) = c • derivD^[r] p := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, derivD.map_smul]

/-- Positive iterates of `derivD` annihilate `1`. -/
theorem derivD_iterate_one_of_ne_zero {r : ℕ} (hr : r ≠ 0) :
    derivD^[r] (1 : MvPolynomial ℕ ℝ) = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
  rw [Function.iterate_succ_apply, Derivation.map_one_eq_zero, derivD_iterate_zero]

/-- Action of `derivD` on a monomial in terms of partial derivatives. -/
theorem derivD_monomial_eq_sum_pderiv (β : RawMultiIndex) (a : ℝ) :
    derivD (MvPolynomial.monomial β a) =
      ∑ k ∈ β.support, MvPolynomial.X (k + 1) *
        MvPolynomial.pderiv k (MvPolynomial.monomial β a) := by
  classical
  induction β using Finsupp.induction with
  | zero =>
    rw [MvPolynomial.monomial_zero', MvPolynomial.C_eq_algebraMap, Derivation.map_algebraMap,
      Finsupp.support_zero, Finset.sum_empty]
  | single_add k c γ hk hc ih =>
    have hmul : MvPolynomial.monomial (Finsupp.single k c + γ) a =
        (MvPolynomial.X k : MvPolynomial ℕ ℝ) ^ c * MvPolynomial.monomial γ a := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    have hsupp : (Finsupp.single k c + γ).support = insert k γ.support := by
      ext j
      simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply,
        Finset.mem_insert]
      by_cases hjk : j = k
      · subst hjk; simp [hc]
      · simp [hjk, Ne.symm hjk]
    have hpderiv_k : MvPolynomial.pderiv k (MvPolynomial.monomial γ a) = 0 := by
      rw [MvPolynomial.pderiv_monomial, Finsupp.notMem_support_iff.mp hk, Nat.cast_zero,
        mul_zero, MvPolynomial.monomial_zero]
    have hrest :
        (∑ j ∈ γ.support, MvPolynomial.X (j + 1) *
            MvPolynomial.pderiv j (MvPolynomial.X k ^ c * MvPolynomial.monomial γ a)) =
          ∑ j ∈ γ.support, MvPolynomial.X k ^ c *
            (MvPolynomial.X (j + 1) * MvPolynomial.pderiv j (MvPolynomial.monomial γ a)) :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hne : k ≠ j := fun h ↦ hk (h ▸ hj)
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne hne]
        simp only [smul_eq_mul, mul_zero, smul_zero, add_zero]; ring
    rw [hmul, hsupp, Finset.sum_insert hk, hrest, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul,
      Finset.mul_sum]
    simp only [Derivation.leibniz, smul_eq_mul, Derivation.leibniz_pow, derivD_X,
      MvPolynomial.pderiv_X_self, mul_one, nsmul_eq_mul, hpderiv_k, mul_zero, zero_add]
    ring

/-- Explicit monomial formula for `derivD`. -/
theorem derivD_monomial (β : RawMultiIndex) (a : ℝ) :
    derivD (MvPolynomial.monomial β a) =
      ∑ k ∈ β.support,
        MvPolynomial.monomial (β - Finsupp.single k 1 + Finsupp.single (k + 1) 1)
          (a * (β k : ℝ)) := by
  rw [derivD_monomial_eq_sum_pderiv]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      one_mul, add_comm]

/-- Iterated Leibniz rule for `derivD` on a binary product. -/
theorem derivD_iterate_mul (L : ℕ) (p q : MvPolynomial ℕ ℝ) :
    derivD^[L] (p * q) =
      ∑ x ∈ Finset.antidiagonal L,
        (L.choose x.1 : ℝ) • (derivD^[x.1] p * derivD^[x.2] q) := by
  suffices h : ∀ n : ℕ, derivD^[n] (p * q) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) • (derivD^[j] p * derivD^[n - j] q) by
    rw [h L, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦
      (L.choose a : ℝ) • (derivD^[a] p * derivD^[b] q))]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep : ∀ j ∈ Finset.range (n + 1),
        derivD ((n.choose j : ℝ) • (derivD^[j] p * derivD^[n - j] q)) =
          (n.choose j : ℝ) • (derivD^[j + 1] p * derivD^[n - j] q) +
            (n.choose j : ℝ) • (derivD^[j] p * derivD^[n - j + 1] q) := fun j _ ↦ by
      rw [derivD.map_smul, Derivation.leibniz, smul_add, Function.iterate_succ_apply',
        Function.iterate_succ_apply', smul_eq_mul, smul_eq_mul, mul_comm (derivD^[n - j] q),
        add_comm]
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_range_succ,
      Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ']
    have hcomb :
        (∑ j ∈ Finset.range n, (n.choose j : ℝ) • (derivD^[j + 1] p * derivD^[n - j] q)) +
          ∑ j ∈ Finset.range n,
            (n.choose (j + 1) : ℝ) • (derivD^[j + 1] p * derivD^[n - (j + 1) + 1] q) =
        ∑ j ∈ Finset.range n,
          ((n + 1).choose (j + 1) : ℝ) • (derivD^[j + 1] p * derivD^[n - j] q) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by
        have hjlt : j < n := Finset.mem_range.mp hj
        rw [show n - (j + 1) + 1 = n - j by omega, ← add_smul, ← Nat.cast_add, Nat.choose_succ_succ]
    simp only [Nat.sub_self, Nat.sub_zero, Nat.choose_self, Nat.choose_zero_right,
      Nat.cast_one, one_smul, Nat.succ_sub_succ_eq_sub]
    calc _ = ((∑ j ∈ Finset.range n, (n.choose j : ℝ) • (derivD^[j + 1] p * derivD^[n - j] q)) +
            ∑ j ∈ Finset.range n,
              (n.choose (j + 1) : ℝ) • (derivD^[j + 1] p * derivD^[n - (j + 1) + 1] q)) +
          derivD^[0] p * derivD^[n + 1] q + derivD^[n + 1] p * derivD^[0] q := by abel
      _ = _ := by rw [hcomb]

/-- Multinomial Leibniz rule for `derivD^[L]` acting on a finite product. -/
theorem derivD_iterate_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (L : ℕ)
    (f : ι → MvPolynomial ℕ ℝ) :
    derivD^[L] (∏ i ∈ s, f i) =
      ∑ ℓ ∈ s.piAntidiag L,
        (Nat.multinomial s ℓ : ℝ) • ∏ i ∈ s, derivD^[ℓ i] (f i) := by
  induction s using Finset.cons_induction generalizing L with
  | empty =>
    rw [Finset.prod_empty, Finset.piAntidiag_empty]
    by_cases hL : L = 0
    · subst hL; simp
    · simp [hL, derivD_iterate_one_of_ne_zero hL]
  | cons a s ha ih =>
    rw [Finset.prod_cons, derivD_iterate_mul, Finset.piAntidiag_cons, Finset.sum_disjiUnion]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp_sum : p.1 + p.2 = L := Finset.mem_antidiagonal.mp hp
    rw [ih p.2, Finset.mul_sum, Finset.smul_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓ_mem := Finset.mem_piAntidiag.mp hℓ
    have hℓa : ℓ a = 0 := by by_contra h; exact ha (hℓ_mem.2 a h)
    have hneq : ∀ i ∈ s, i ≠ a := fun i hi h ↦ ha (h ▸ hi)
    rw [Finset.prod_cons]
    have hprod_eq : (∏ i ∈ s, derivD^[ℓ i + if i = a then p.1 else 0] (f i)) =
        ∏ i ∈ s, derivD^[ℓ i] (f i) := Finset.prod_congr rfl fun i hi ↦ by simp [hneq i hi]
    have hmult : Nat.multinomial (s.cons a ha) (fun t ↦ ℓ t + if t = a then p.1 else 0) =
        L.choose p.1 * Nat.multinomial s ℓ := by
      rw [Finset.cons_eq_insert, Nat.multinomial_insert ha]
      have hsum_s : (∑ i ∈ s, (ℓ i + if i = a then p.1 else 0)) = p.2 :=
        (Finset.sum_congr rfl fun i hi ↦ by simp [hneq i hi]).trans hℓ_mem.1
      have hm_s : Nat.multinomial s (fun t ↦ ℓ t + if t = a then p.1 else 0) =
          Nat.multinomial s ℓ := Nat.multinomial_congr fun i hi ↦ by simp [hneq i hi]
      simp only [hℓa, ↓reduceIte, zero_add, hsum_s, hp_sum, hm_s]
    change (L.choose p.1 : ℝ) • (derivD^[p.1] (f a) *
        ((Nat.multinomial s ℓ : ℝ) • ∏ i ∈ s, derivD^[ℓ i] (f i))) =
      (Nat.multinomial (s.cons a ha) (fun t ↦ ℓ t + if t = a then p.1 else 0) : ℝ) •
        (derivD^[ℓ a + if a = a then p.1 else 0] (f a) *
          ∏ i ∈ s, derivD^[ℓ i + if i = a then p.1 else 0] (f i))
    simp only [hℓa, ↓reduceIte, zero_add, hprod_eq, hmult, Nat.cast_mul, mul_smul_comm, smul_smul]

/-- Monomial written as a product of variables `z_{k_i}`. -/
theorem monomial_sum_single_eq_prod {ι : Type*} (s : Finset ι) (k : ι → ℕ) :
    MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (k i) 1) (1 : ℝ) =
      ∏ i ∈ s, MvPolynomial.X (k i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- Multinomial Leibniz expansion of `D^L` on any monomial `a \prod_{i \in s} z_{k_i}`. -/
theorem derivD_pow_monomial {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : ι → ℕ)
    (L : ℕ) (a : ℝ) :
    derivD^[L] (MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (k i) 1) a) =
      ∑ ℓ ∈ s.piAntidiag L,
        MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (k i + ℓ i) 1)
          (a * (Nat.multinomial s ℓ : ℝ)) := by
  have hsmul : MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (k i) 1) a =
      a • ∏ i ∈ s, MvPolynomial.X (k i) := by
    rw [← monomial_sum_single_eq_prod, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [hsmul, derivD_iterate_smul, derivD_iterate_prod, Finset.smul_sum]
  exact Finset.sum_congr rfl fun ℓ _ ↦ by
    simp only [derivD_iterate_X, ← monomial_sum_single_eq_prod, MvPolynomial.smul_monomial,
      smul_eq_mul, mul_one]

/-- `derivD^[L]` preserves `multiNorm` and increases `multiEdgeSum` by `L` on monomials. -/
theorem derivD_iterate_support_norm_edgeSum {β γ : RawMultiIndex} {L : ℕ}
    (hγ : γ ∈ (derivD^[L] (MvPolynomial.monomial β 1)).support) :
    multiNorm γ = multiNorm β ∧ multiEdgeSum γ = multiEdgeSum β + L := by
  classical
  induction L generalizing γ with
  | zero =>
    rw [Function.iterate_zero_apply] at hγ
    have hne := MvPolynomial.mem_support_iff.mp hγ
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with hEq
    · subst hEq; simp
    · exact absurd rfl hne
  | succ L ih =>
    rw [Function.iterate_succ_apply'] at hγ
    set p := derivD^[L] (MvPolynomial.monomial β 1)
    have hne := MvPolynomial.mem_support_iff.mp hγ
    rw [p.as_sum, map_sum, MvPolynomial.coeff_sum] at hne
    obtain ⟨δ, hδ, hδne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [derivD_monomial, MvPolynomial.coeff_sum] at hδne
    obtain ⟨k, hk, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hδne
    rw [MvPolynomial.coeff_monomial] at hkne
    split_ifs at hkne with hEq
    · subst hEq
      obtain ⟨hN, hE⟩ := ih hδ
      have hsplit := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
        (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)))
      have hn := congrArg multiNorm hsplit
      have he := congrArg multiEdgeSum hsplit
      simp only [multiNorm_add, multiNorm_single, multiEdgeSum_add, multiEdgeSum_single,
        mul_one] at hn he ⊢
      omega
    · exact absurd rfl hkne

/-! ### Insertion Product, Simultaneous Insertion, and Invariants -/

/-- Iterated partial derivative `\partial_{z_{k_1}} \cdots \partial_{z_{k_n}}`. -/
noncomputable def pderivList : List ℕ → MvPolynomial ℕ ℝ → MvPolynomial ℕ ℝ
  | [], p => p
  | k :: ks, p => pderivList ks (MvPolynomial.pderiv k p)

@[simp] theorem pderivList_nil (p : MvPolynomial ℕ ℝ) : pderivList [] p = p := by rfl
@[simp] theorem pderivList_cons (k : ℕ) (ks : List ℕ) (p : MvPolynomial ℕ ℝ) :
    pderivList (k :: ks) p = pderivList ks (MvPolynomial.pderiv k p) := by rfl

/-- `pderivList` is invariant under permutations of the derivative indices. -/
theorem pderivList_perm {l₁ l₂ : List ℕ} (h : l₁.Perm l₂) (p : MvPolynomial ℕ ℝ) :
    pderivList l₁ p = pderivList l₂ p := by
  induction h generalizing p with
  | nil => rfl
  | cons _ _ ih => exact ih _
  | swap _ _ _ => simp only [pderivList_cons]; rw [MvPolynomial.pderiv_comm]
  | trans _ _ ih₁ ih₂ => exact (ih₁ p).trans (ih₂ p)

/-- Single multi-index insertion `z^\beta \blacktriangleright z^\alpha` on raw multi-indices. -/
noncomputable def insertMRaw (β α : RawMultiIndex) : MvPolynomial ℕ ℝ :=
  ∑ k ∈ α.support,
    derivD^[k] (MvPolynomial.monomial β 1) * MvPolynomial.pderiv k (MvPolynomial.monomial α 1)

/-- Unfolding lemma for `insertMRaw`. -/
theorem insertMRaw_def (β α : RawMultiIndex) :
    insertMRaw β α = ∑ k ∈ α.support,
      derivD^[k] (MvPolynomial.monomial β 1) * MvPolynomial.pderiv k (MvPolynomial.monomial α 1) :=
  by rfl

/-- Single multi-index insertion `z^\beta \blacktriangleright z^\alpha` on populated
multi-indices. -/
noncomputable def insertM (β α : MultiIndex) : MvPolynomial ℕ ℝ :=
  insertMRaw β.1 α.1

/-- Total number of components (with multiplicity) of a multi-index forest. -/
def forestCard (M : MultiIndexForest) : ℕ :=
  M.sum fun _ c ↦ c

@[simp] theorem forestCard_zero : forestCard 0 = 0 := by simp [forestCard]
@[simp] theorem forestCard_single (β : MultiIndex) (c : ℕ) :
    forestCard (Finsupp.single β c) = c := by simp [forestCard]
@[simp] theorem forestCard_add (M₁ M₂ : MultiIndexForest) :
    forestCard (M₁ + M₂) = forestCard M₁ + forestCard M₂ :=
  Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- A multi-index forest has cardinality `0` iff it is empty. -/
theorem forestCard_eq_zero_iff (M : MultiIndexForest) : forestCard M = 0 ↔ M = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  ext β; rw [Finsupp.zero_apply]; by_contra hβ
  have hle : M β ≤ forestCard M := Finset.single_le_sum (f := fun b ↦ M b)
    (fun _ _ ↦ Nat.zero_le _) (Finsupp.mem_support_iff.mpr hβ)
  omega

/-- Total half-edge sum of a multi-index forest. -/
def forestMultiEdgeSum (M : MultiIndexForest) : ℕ :=
  M.sum fun β c ↦ c * multiEdgeSum β.1

@[simp] theorem forestMultiEdgeSum_zero : forestMultiEdgeSum 0 = 0 := by simp [forestMultiEdgeSum]
@[simp] theorem forestMultiEdgeSum_single (β : MultiIndex) (c : ℕ) :
    forestMultiEdgeSum (Finsupp.single β c) = c * multiEdgeSum β.1 := by simp [forestMultiEdgeSum]
@[simp] theorem forestMultiEdgeSum_add (M₁ M₂ : MultiIndexForest) :
    forestMultiEdgeSum (M₁ + M₂) = forestMultiEdgeSum M₁ + forestMultiEdgeSum M₂ :=
  Finsupp.sum_add_index' (fun _ ↦ Nat.zero_mul _) (fun _ _ _ ↦ Nat.add_mul _ _ _)

/-- Underlying multiset of populated multi-indices in a forest. -/
def forestToMultiset (M : MultiIndexForest) : Multiset MultiIndex :=
  M.sum fun β c ↦ Multiset.replicate c β

@[simp] theorem forestToMultiset_zero : forestToMultiset 0 = 0 := by simp [forestToMultiset]
@[simp] theorem forestToMultiset_single (β : MultiIndex) (c : ℕ) :
    forestToMultiset (Finsupp.single β c) = Multiset.replicate c β :=
  Finsupp.sum_single_index (Multiset.replicate_zero β)
@[simp] theorem forestToMultiset_add (M₁ M₂ : MultiIndexForest) :
    forestToMultiset (M₁ + M₂) = forestToMultiset M₁ + forestToMultiset M₂ :=
  Finsupp.sum_add_index' (fun _ ↦ Multiset.replicate_zero _)
    (fun _ _ _ ↦ Multiset.replicate_add _ _ _)

private theorem sum_map_forestToMultiset (f : MultiIndex → ℕ) (M : MultiIndexForest) :
    ((forestToMultiset M).map f).sum = M.sum fun β c ↦ c * f β := by
  classical
  induction M using Finsupp.induction with
  | zero => simp
  | single_add β c M _ _ ih =>
    rw [forestToMultiset_add, forestToMultiset_single, Multiset.map_add, Multiset.sum_add,
      Multiset.map_replicate, Multiset.sum_replicate, smul_eq_mul, ih]
    symm
    rw [Finsupp.sum_add_index' (h := fun b n ↦ n * f b) (fun _ ↦ Nat.zero_mul _)
      (fun _ _ _ ↦ Nat.add_mul _ _ _),
      Finsupp.sum_single_index (h := fun b n ↦ n * f b) (Nat.zero_mul _)]

/-- Recursive simultaneous insertion along a list of multi-indices over an index set `s`. -/
noncomputable def simInsertListOn (s : Finset ℕ) :
    List MultiIndex → MvPolynomial ℕ ℝ → MvPolynomial ℕ ℝ
  | [], p => p
  | β :: L, p =>
      ∑ k ∈ s, derivD^[k] (MvPolynomial.monomial β.1 1) *
        simInsertListOn s L (MvPolynomial.pderiv k p)

/-- Permutation invariance of `simInsertListOn`. -/
theorem simInsertListOn_perm (s : Finset ℕ) {L₁ L₂ : List MultiIndex} (h : L₁.Perm L₂)
    (p : MvPolynomial ℕ ℝ) :
    simInsertListOn s L₁ p = simInsertListOn s L₂ p := by
  induction h generalizing p with
  | nil => rfl
  | cons _ _ ih => exact Finset.sum_congr rfl fun _ _ ↦ congrArg _ (ih _)
  | swap _ _ _ =>
    simp only [simInsertListOn, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [MvPolynomial.pderiv_comm]; ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ p).trans (ih₂ p)

/-- Explicit `Fin`-tuple expansion of `simInsertListOn`. -/
theorem simInsertListOn_eq_sum_fin (s : Finset ℕ) (L : List MultiIndex) (p : MvPolynomial ℕ ℝ) :
    simInsertListOn s L p =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin L.length ↦ s),
        (∏ i : Fin L.length, derivD^[k i] (MvPolynomial.monomial (L.get i).1 1)) *
          pderivList (List.ofFn k) p := by
  induction L generalizing p with
  | nil => simp [simInsertListOn]
  | cons β L ih =>
    simp only [simInsertListOn, ih, Finset.mul_sum, List.length_cons]
    let e : (ℕ × (Fin L.length → ℕ)) ≃ (Fin (L.length + 1) → ℕ) :=
      { toFun := fun x ↦ Fin.cons x.1 x.2
        invFun := fun k ↦ (k 0, fun i ↦ k i.succ)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := fun k ↦ by ext i; cases i using Fin.cases <;> simp }
    rw [← Finset.sum_product']
    refine Finset.sum_equiv e (fun ⟨k₀, k'⟩ ↦ ?_) (fun ⟨k₀, k'⟩ _ ↦ ?_)
    · simp only [Finset.mem_product, Fintype.mem_piFinset, e, Equiv.coe_fn_mk]
      refine ⟨fun ⟨h0, h'⟩ i ↦ ?_, fun h ↦ ⟨by simpa using h 0, fun i ↦ by simpa using h i.succ⟩⟩
      cases i using Fin.cases <;> simp [h0, h']
    · simp only [e, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
        List.ofFn_succ, pderivList_cons, mul_assoc]; rfl

/-- Order-independent simultaneous insertion `M \star_\mathbf{M} z^\alpha`. -/
noncomputable def simInsertMRaw (M : MultiIndexForest) (α : RawMultiIndex) : MvPolynomial ℕ ℝ :=
  Quot.liftOn (forestToMultiset M)
    (fun L ↦ simInsertListOn α.support L (MvPolynomial.monomial α 1))
    fun _ _ h ↦ simInsertListOn_perm α.support h (MvPolynomial.monomial α 1)

/-- Evaluating `simInsertMRaw` along any ordered list representing `M`. -/
theorem simInsertMRaw_eq_sum_fin {M : MultiIndexForest} {L : List MultiIndex}
    (hL : (L : Multiset MultiIndex) = forestToMultiset M) (α : RawMultiIndex) :
    simInsertMRaw M α =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin L.length ↦ α.support),
        (∏ i : Fin L.length, derivD^[k i] (MvPolynomial.monomial (L.get i).1 1)) *
          pderivList (List.ofFn k) (MvPolynomial.monomial α 1) := by
  have h1 : simInsertMRaw M α = simInsertListOn α.support L (MvPolynomial.monomial α 1) := by
    rw [simInsertMRaw, ← hL]; rfl
  rw [h1, simInsertListOn_eq_sum_fin]

@[simp] theorem simInsertMRaw_zero (α : RawMultiIndex) :
    simInsertMRaw 0 α = MvPolynomial.monomial α 1 := by
  have h : (([] : List MultiIndex) : Multiset MultiIndex) = forestToMultiset 0 := by simp
  rw [simInsertMRaw, ← h]; rfl

@[simp] theorem simInsertMRaw_single_one (β : MultiIndex) (α : RawMultiIndex) :
    simInsertMRaw (Finsupp.single β 1) α = insertMRaw β.1 α := by
  have h : (([β] : List MultiIndex) : Multiset MultiIndex) =
      forestToMultiset (Finsupp.single β 1) := by simp
  rw [simInsertMRaw, ← h]; rfl

private theorem simInsertListOn_zero (s : Finset ℕ) (L : List MultiIndex) :
    simInsertListOn s L 0 = 0 := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [simInsertListOn, ih]

private theorem simInsertListOn_support_invariants (s : Finset ℕ) (L : List MultiIndex)
    {p : MvPolynomial ℕ ℝ} {N E : ℕ}
    (hp : ∀ δ ∈ p.support, multiNorm δ = N ∧ multiEdgeSum δ = E)
    {γ : RawMultiIndex} (hγ : γ ∈ (simInsertListOn s L p).support) :
    L.length ≤ N ∧
      multiNorm γ + L.length = (L.map fun β ↦ multiNorm β.1).sum + N ∧
      multiEdgeSum γ = (L.map fun β ↦ multiEdgeSum β.1).sum + E := by
  classical
  induction L generalizing p N E γ with
  | nil =>
    obtain ⟨hN, hE⟩ := hp γ hγ
    exact ⟨Nat.zero_le _, by simpa using hN, by simpa using hE⟩
  | cons β L ih =>
    have hne := MvPolynomial.mem_support_iff.mp hγ
    rw [simInsertListOn, MvPolynomial.coeff_sum] at hne
    obtain ⟨k, _, hkne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    rw [MvPolynomial.coeff_mul] at hkne
    obtain ⟨⟨a, b⟩, hab, hab_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hkne
    have hab_eq : a + b = γ := Finset.mem_antidiagonal.mp hab
    have ha : a ∈ (derivD^[k] (MvPolynomial.monomial β.1 1)).support :=
      MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hab_ne)
    have hb : b ∈ (simInsertListOn s L (MvPolynomial.pderiv k p)).support :=
      MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hab_ne)
    have hpd : ∀ δ' ∈ (MvPolynomial.pderiv k p).support,
        1 ≤ N ∧ k ≤ E ∧ multiNorm δ' = N - 1 ∧ multiEdgeSum δ' = E - k := by
      intro δ' hδ'
      have hne' := MvPolynomial.mem_support_iff.mp hδ'
      rw [p.as_sum, map_sum, MvPolynomial.coeff_sum] at hne'
      obtain ⟨δ, hδ, hδne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne'
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.coeff_monomial] at hδne
      split_ifs at hδne with hEq
      · subst hEq
        have hsplit := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
          (Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp (right_ne_zero_of_mul hδne))))
        obtain ⟨hN, hE⟩ := hp δ hδ
        have hn := congrArg multiNorm hsplit
        have he := congrArg multiEdgeSum hsplit
        simp only [multiNorm_add, multiNorm_single, multiEdgeSum_add, multiEdgeSum_single,
          mul_one] at hn he
        omega
      · exact absurd rfl hδne
    have hpk_ne : MvPolynomial.pderiv k p ≠ 0 := fun h0 ↦ by
      rw [h0, simInsertListOn_zero] at hb; simp at hb
    obtain ⟨δ₀, hδ₀⟩ := MvPolynomial.support_nonempty.mpr hpk_ne
    obtain ⟨hN1, hkE, _, _⟩ := hpd δ₀ hδ₀
    obtain ⟨hLle, hbN, hbE⟩ := ih (fun δ' hδ' ↦ ⟨(hpd δ' hδ').2.2.1, (hpd δ' hδ').2.2.2⟩) hb
    obtain ⟨haN, haE⟩ := derivD_iterate_support_norm_edgeSum ha
    have hγN : multiNorm γ = multiNorm a + multiNorm b := by rw [← hab_eq, multiNorm_add]
    have hγE : multiEdgeSum γ = multiEdgeSum a + multiEdgeSum b := by
      rw [← hab_eq, multiEdgeSum_add]
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

/-- Exact norm, edge-sum, and cardinality invariants for monomials in `simInsertMRaw M α`. -/
theorem simInsertMRaw_support_invariants {M : MultiIndexForest} {α γ : RawMultiIndex}
    (hγ : γ ∈ (simInsertMRaw M α).support) :
    forestCard M ≤ multiNorm α ∧
      multiNorm γ + forestCard M = forestMultiNorm M + multiNorm α ∧
      multiEdgeSum γ = forestMultiEdgeSum M + multiEdgeSum α := by
  classical
  obtain ⟨L, hL⟩ := Quot.exists_rep (forestToMultiset M)
  have hL' : (L : Multiset MultiIndex) = forestToMultiset M := hL
  have hEq : simInsertMRaw M α = simInsertListOn α.support L (MvPolynomial.monomial α 1) := by
    rw [simInsertMRaw, ← hL']; rfl
  rw [hEq] at hγ
  have hp : ∀ δ ∈ (MvPolynomial.monomial α (1 : ℝ)).support,
      multiNorm δ = multiNorm α ∧ multiEdgeSum δ = multiEdgeSum α := fun δ hδ ↦ by
    have hne := MvPolynomial.mem_support_iff.mp hδ
    rw [MvPolynomial.coeff_monomial] at hne
    split_ifs at hne with heq
    · subst heq; exact ⟨rfl, rfl⟩
    · exact absurd rfl hne
  obtain ⟨h1, h2, h3⟩ := simInsertListOn_support_invariants α.support L hp hγ
  have hcard : L.length = forestCard M := by
    have := sum_map_forestToMultiset (fun _ ↦ 1) M
    rw [← hL'] at this
    simpa [forestCard, mul_one] using this
  have hfn : (L.map fun β ↦ multiNorm β.1).sum = forestMultiNorm M := by
    have := sum_map_forestToMultiset (fun β ↦ multiNorm β.1) M
    rw [← hL', ← forestMultiNorm_def] at this; exact this
  have hfe : (L.map fun β ↦ multiEdgeSum β.1).sum = forestMultiEdgeSum M := by
    have := sum_map_forestToMultiset (fun β ↦ multiEdgeSum β.1) M
    rw [← hL'] at this; exact this
  omega

/-- Every forest satisfies `2 * forestCard M ≤ forestMultiNorm M`. -/
theorem two_mul_forestCard_le_forestMultiNorm (M : MultiIndexForest) :
    2 * forestCard M ≤ forestMultiNorm M := by
  classical
  induction M using Finsupp.induction with
  | zero => simp
  | single_add β _ _ _ _ ih =>
    simp only [forestCard_add, forestCard_single, forestMultiNorm_add, forestMultiNorm_single]
    have := β.two_le_multiNorm; nlinarith

/-- Strict norm decrease for both `α` and every component of `M ≠ 0`. -/
theorem multiNorm_lt_of_mem_support_simInsertMRaw {M : MultiIndexForest} (hM : M ≠ 0)
    {α : MultiIndex} {γ : RawMultiIndex} (hγ : γ ∈ (simInsertMRaw M α.1).support) :
    multiNorm α.1 < multiNorm γ ∧ ∀ β ∈ M.support, multiNorm β.1 < multiNorm γ := by
  obtain ⟨_, hnorm, _⟩ := simInsertMRaw_support_invariants hγ
  have h2 := two_mul_forestCard_le_forestMultiNorm M
  have hpos := Nat.pos_iff_ne_zero.mpr (mt (forestCard_eq_zero_iff M).mp hM)
  refine ⟨by omega, fun β hβ ↦ ?_⟩
  let M' := M - Finsupp.single β 1
  have hsplit : M' + Finsupp.single β 1 = M := tsub_add_cancel_of_le
    (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hβ)))
  have hc := congrArg forestCard hsplit
  have hn := congrArg forestMultiNorm hsplit
  simp only [forestCard_add, forestCard_single, forestMultiNorm_add, forestMultiNorm_single,
    one_mul] at hc hn
  have h2' := two_mul_forestCard_le_forestMultiNorm M'
  have hα2 := α.two_le_multiNorm
  omega

/-- Exact additivity of degree under simultaneous insertion. -/
theorem multiDegRaw_of_mem_support_simInsertMRaw (d : ℕ) (ℓ : ℝ) {M : MultiIndexForest}
    {α : MultiIndex} {γ : RawMultiIndex} (hγ : γ ∈ (simInsertMRaw M α.1).support) :
    multiDegRaw d ℓ γ =
      (M.sum fun β c ↦ (c : ℝ) * multiDeg d ℓ β) + multiDeg d ℓ α := by
  obtain ⟨_, hnorm, hedge⟩ := simInsertMRaw_support_invariants hγ
  have hα2 := α.two_le_multiNorm
  have h2 := two_mul_forestCard_le_forestMultiNorm M
  have hsum_deg : ∀ N : MultiIndexForest, (N.sum fun β c ↦ (c : ℝ) * multiDeg d ℓ β) =
      (ℓ / 2) * (forestMultiEdgeSum N : ℝ) +
        (d : ℝ) * ((forestMultiNorm N - forestCard N : ℕ) : ℝ) := by
    classical
    intro N
    induction N using Finsupp.induction with
    | zero => simp
    | single_add β c N _ _ ih =>
      rw [Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by push_cast; ring),
        Finsupp.sum_single_index (by simp), ih]
      simp only [forestMultiEdgeSum_add, forestMultiEdgeSum_single, forestMultiNorm_add,
        forestMultiNorm_single, forestCard_add, forestCard_single, multiDeg_def]
      have hβ2 := β.two_le_multiNorm
      have hN2 := two_mul_forestCard_le_forestMultiNorm N
      have hmul : c * (multiNorm β.1 - 1) + c = c * multiNorm β.1 := by
        rw [← Nat.mul_succ, show (multiNorm β.1 - 1).succ = multiNorm β.1 by omega]
      rw [show c * multiNorm β.1 + forestMultiNorm N - (c + forestCard N) =
          c * (multiNorm β.1 - 1) + (forestMultiNorm N - forestCard N) by omega]
      push_cast; ring
  rw [multiDegRaw_def, hsum_deg M, multiDeg_def, hedge,
    show multiNorm γ - 1 = (forestMultiNorm M - forestCard M) + (multiNorm α.1 - 1) by omega]
  push_cast; ring

/-! ### Extraction Coefficient `E(M, α, β)`, Proposition `LOT_coproduct2`, and Coproducts -/

/-- Coefficient of a finite product in `MvPolynomial ℕ ℝ` via `Finset.piAntidiag`. -/
theorem coeff_prod_eq_sum_piAntidiag {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → MvPolynomial ℕ ℝ) (β : RawMultiIndex) :
    (∏ i ∈ s, f i).coeff β = ∑ d ∈ s.piAntidiag β, ∏ i ∈ s, (f i).coeff (d i) := by
  let _ : AddCancelCommMonoid RawMultiIndex :=
    { (inferInstance : AddCommMonoid RawMultiIndex) with
      add_left_cancel := fun _ _ _ h ↦ Finsupp.ext fun k ↦ Nat.add_left_cancel (congrArg (· k) h) }
  induction s using Finset.cons_induction generalizing β with
  | empty =>
    rw [Finset.prod_empty, Finset.piAntidiag_empty, MvPolynomial.coeff_one]
    by_cases hβ : β = 0
    · subst hβ; simp
    · simp [hβ, Ne.symm hβ]
  | cons a s ha ih =>
    rw [Finset.prod_cons, MvPolynomial.coeff_mul, Finset.piAntidiag_cons ha β,
      Finset.sum_disjiUnion]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [ih p.2, Finset.mul_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hda : d a = 0 := by by_contra h; exact ha ((Finset.mem_piAntidiag.mp hd).2 a h)
    rw [Finset.prod_cons]
    change (f a).coeff p.1 * ∏ i ∈ s, (f i).coeff (d i) =
      (f a).coeff (d a + if a = a then p.1 else 0) *
        ∏ i ∈ s, (f i).coeff (d i + if i = a then p.1 else 0)
    simp only [hda, ↓reduceIte, zero_add]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by simp [show i ≠ a from fun h ↦ ha (h ▸ hi)]

/-- Explicit ordered extraction-contraction coefficient from Proposition `LOT_coproduct2`. -/
noncomputable def extractCoeffList (L : List MultiIndex) (M : MultiIndexForest)
    (α β : MultiIndex) : ℝ :=
  ∑ k ∈ Fintype.piFinset (fun _ : Fin L.length ↦ α.1.support),
    ∑ d ∈ (Finset.univ : Finset (Option (Fin L.length))).piAntidiag β.1,
      ((symmFactorM β : ℝ) / ((forestSymmFactorM M : ℝ) * (symmFactorM α : ℝ))) *
        (rawInnerM (pderivList (List.ofFn k) (MvPolynomial.monomial α.1 1))
          (MvPolynomial.monomial (d none) 1) / (rawSymmFactorM (d none) : ℝ)) *
        ∏ i : Fin L.length,
          (rawInnerM (derivD^[k i] (MvPolynomial.monomial (L.get i).1 1))
            (MvPolynomial.monomial (d (some i)) 1) / (rawSymmFactorM (d (some i)) : ℝ))

/-- Core algebraic identity of Proposition `LOT_coproduct2` on ordered forest listings. -/
theorem extractCoeffList_eq (L : List MultiIndex) (M : MultiIndexForest) (α β : MultiIndex) :
    extractCoeffList L M α β =
      (simInsertListOn α.1.support L (MvPolynomial.monomial α.1 1)).coeff β.1 *
        ((symmFactorM β : ℝ) / ((forestSymmFactorM M : ℝ) * (symmFactorM α : ℝ))) := by
  classical
  have hdiv : ∀ (p : MvPolynomial ℕ ℝ) (δ : RawMultiIndex),
      rawInnerM p (MvPolynomial.monomial δ 1) / (rawSymmFactorM δ : ℝ) = p.coeff δ := fun p δ ↦ by
    rw [rawInnerM_monomial_right]
    exact mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (rawSymmFactorM_pos δ).ne')
  simp only [extractCoeffList, hdiv, mul_assoc, ← Finset.mul_sum]
  rw [mul_comm, simInsertListOn_eq_sum_fin, MvPolynomial.coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let g : Option (Fin L.length) → MvPolynomial ℕ ℝ := fun o ↦
    match o with
    | none => pderivList (List.ofFn k) (MvPolynomial.monomial α.1 1)
    | some i => derivD^[k i] (MvPolynomial.monomial (L.get i).1 1)
  have hprod : (∏ i : Fin L.length, derivD^[k i] (MvPolynomial.monomial (L.get i).1 1)) *
      pderivList (List.ofFn k) (MvPolynomial.monomial α.1 1) =
        ∏ o : Option (Fin L.length), g o := by
    rw [Fintype.prod_option, mul_comm]
  rw [hprod, coeff_prod_eq_sum_piAntidiag]
  exact Finset.sum_congr rfl fun d _ ↦ (Fintype.prod_option fun o ↦ (g o).coeff (d o)).symm

/-- Extraction-contraction coefficient `E(M, z^\alpha, z^\beta)` (Proposition `LOT_coproduct2`). -/
noncomputable def extractCoeffM (M : MultiIndexForest) (α β : MultiIndex) : ℝ :=
  Quot.liftOn (forestToMultiset M) (fun L ↦ extractCoeffList L M α β) fun _ _ h ↦ by
    rw [extractCoeffList_eq, extractCoeffList_eq, simInsertListOn_perm _ h]

/-- Explicit inner-product expansion of `extractCoeffM` along any ordered listing of `M`. -/
theorem extractCoeffM_eq_explicit {M : MultiIndexForest} {L : List MultiIndex}
    (hL : (L : Multiset MultiIndex) = forestToMultiset M) (α β : MultiIndex) :
    extractCoeffM M α β = extractCoeffList L M α β := by
  rw [extractCoeffM, ← hL]; rfl

/-- Proposition `LOT_coproduct2`: `extractCoeffM` equals the rescaled coefficient of
`simInsertMRaw M α.1` at `β.1`. -/
theorem extractCoeffM_eq (M : MultiIndexForest) (α β : MultiIndex) :
    extractCoeffM M α β =
      (simInsertMRaw M α.1).coeff β.1 *
        ((symmFactorM β : ℝ) / ((forestSymmFactorM M : ℝ) * (symmFactorM α : ℝ))) := by
  obtain ⟨L, hL⟩ := Quot.exists_rep (forestToMultiset M)
  have hL' : (L : Multiset MultiIndex) = forestToMultiset M := hL
  have hsim : simInsertMRaw M α.1 =
      simInsertListOn α.1.support L (MvPolynomial.monomial α.1 1) := by
    rw [simInsertMRaw, ← hL']; rfl
  rw [extractCoeffM_eq_explicit hL', hsim, extractCoeffList_eq]

/-- Nonvanishing of `extractCoeffM M α β` implies `β.1 ∈ (simInsertMRaw M α.1).support`. -/
theorem mem_support_simInsertMRaw_of_extractCoeffM_ne_zero {M : MultiIndexForest}
    {α β : MultiIndex} (h : extractCoeffM M α β ≠ 0) :
    β.1 ∈ (simInsertMRaw M α.1).support := by
  rw [extractCoeffM_eq] at h
  exact MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul h)

/-- Finiteness of the set of pairs `(M, α)` with `M ≠ 0` and `extractCoeffM M α β ≠ 0`. -/
theorem finite_extractCoeffM_support (β : MultiIndex) :
    Set.Finite { p : MultiIndexForest × MultiIndex |
      p.1 ≠ 0 ∧ extractCoeffM p.1 p.2 β ≠ 0 } := by
  classical
  let S : Finset MultiIndex := (finite_multiIndex_le (multiNorm β.1) (multiEdgeSum β.1)).toFinset
  let T : Set MultiIndexForest :=
    { M : MultiIndexForest | M.support ⊆ S ∧ ∀ μ : MultiIndex, M μ ≤ multiNorm β.1 }
  have hT_fin : T.Finite := by
    let enc : T → (S → Fin (multiNorm β.1 + 1)) := fun x μ ↦
      ⟨x.1 μ.1, Nat.lt_succ_of_le (x.2.2 μ.1)⟩
    refine Set.finite_coe_iff.mp (Finite.of_injective enc fun x y hxy ↦ Subtype.ext ?_)
    ext μ
    by_cases hμ : μ ∈ S
    · simpa [enc] using congrArg Fin.val (congrFun hxy ⟨μ, hμ⟩)
    · have h0 : ∀ z : T, z.1 μ = 0 := fun z ↦
        Finsupp.notMem_support_iff.mp fun hm ↦ hμ (z.2.1 hm)
      rw [h0 x, h0 y]
  refine (hT_fin.prod (finite_multiIndex_le (multiNorm β.1) (multiEdgeSum β.1))).subset ?_
  rintro ⟨M, α⟩ ⟨hM, hcoeff⟩
  change M ≠ 0 at hM; change extractCoeffM M α β ≠ 0 at hcoeff
  change (M.support ⊆ S ∧ ∀ μ, M μ ≤ multiNorm β.1) ∧
    (multiNorm α.1 ≤ multiNorm β.1 ∧ multiEdgeSum α.1 ≤ multiEdgeSum β.1)
  have hsupp := mem_support_simInsertMRaw_of_extractCoeffM_ne_zero hcoeff
  obtain ⟨hcard_le, _, hedge⟩ := simInsertMRaw_support_invariants hsupp
  obtain ⟨hα_lt, hM_lt⟩ := multiNorm_lt_of_mem_support_simInsertMRaw hM hsupp
  refine ⟨⟨fun μ hμ ↦ ?_, fun μ ↦ ?_⟩, le_of_lt hα_lt, by omega⟩
  · rw [Set.Finite.mem_toFinset]
    have hμ_edge : multiEdgeSum μ.1 ≤ forestMultiEdgeSum M :=
      le_trans
        (Nat.le_mul_of_pos_left _ (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hμ)))
        (Finset.single_le_sum (f := fun b ↦ M b * multiEdgeSum b.1) (fun _ _ ↦ Nat.zero_le _) hμ)
    exact ⟨le_of_lt (hM_lt μ hμ), by omega⟩
  · by_cases hμ : μ ∈ M.support
    · have hle : M μ ≤ forestCard M :=
        Finset.single_le_sum (f := fun b ↦ M b) (fun _ _ ↦ Nat.zero_le _) hμ
      omega
    · rw [Finsupp.notMem_support_iff.mp hμ]; exact Nat.zero_le _

private theorem forestInnerM_X_one (α : MultiIndex) : forestInnerM (MvPolynomial.X α) 1 = 0 := by
  rw [← forestMonomialM_single_one α, ← forestMonomialM_zero]
  refine forestInnerM_monomial_ne fun h ↦ ?_
  have := congrArg (fun F : MultiIndexForest ↦ F α) h; simp at this

private theorem forestInnerM_one_X (α : MultiIndex) : forestInnerM 1 (MvPolynomial.X α) = 0 := by
  rw [forestInnerM_comm, forestInnerM_X_one]

private theorem forestInnerM_X_ne {α β : MultiIndex} (h : α ≠ β) :
    forestInnerM (MvPolynomial.X α) (MvPolynomial.X β) = 0 := by
  rw [← forestMonomialM_single_one α, ← forestMonomialM_single_one β]
  exact forestInnerM_monomial_ne fun heq ↦ h ((Finsupp.single_left_inj Nat.one_ne_zero).mp heq)

/-- Finite support of a predicate-filtered reduced extraction-contraction coproduct. -/
noncomputable def deltaMSupportWhere (P : MultiIndexForest → MultiIndex → Prop)
    (β : MultiIndex) : Finset (MultiIndexForest × MultiIndex) :=
  ((finite_extractCoeffM_support β).subset (t := { p : MultiIndexForest × MultiIndex |
    p.1 ≠ 0 ∧ P p.1 p.2 ∧ extractCoeffM p.1 p.2 β ≠ 0 }) fun _ hp ↦ ⟨hp.1, hp.2.2⟩).toFinset

@[simp] theorem mem_deltaMSupportWhere {P : MultiIndexForest → MultiIndex → Prop} {β : MultiIndex}
    {p : MultiIndexForest × MultiIndex} :
    p ∈ deltaMSupportWhere P β ↔ p.1 ≠ 0 ∧ P p.1 p.2 ∧ extractCoeffM p.1 p.2 β ≠ 0 := by
  simp [deltaMSupportWhere]

/-- Predicate-filtered reduced extraction-contraction coproduct helper. -/
noncomputable def deltaMWhere (P : MultiIndexForest → MultiIndex → Prop) (β : MultiIndex) :
    MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg :=
  ∑ p ∈ deltaMSupportWhere P β,
    extractCoeffM p.1 p.2 β • (forestMonomialM p.1 ⊗ₜ[ℝ] MvPolynomial.X p.2)

/-- General adjoint identity for `deltaMWhere` when the filter holds. -/
theorem tensorInnerM_deltaMWhere_of_pos {P : MultiIndexForest → MultiIndex → Prop}
    {M : MultiIndexForest} (hM : M ≠ 0) {α : MultiIndex} (hP : P M α) (β : MultiIndex) :
    tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] MvPolynomial.X α) (deltaMWhere P β) =
      rawInnerM (simInsertMRaw M α.1) (MvPolynomial.monomial β.1 1) := by
  classical
  rw [deltaMWhere, map_sum]
  have hterm : ∀ p ∈ deltaMSupportWhere P β,
      tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] MvPolynomial.X α)
        (extractCoeffM p.1 p.2 β • (forestMonomialM p.1 ⊗ₜ[ℝ] MvPolynomial.X p.2)) =
      if p = (M, α) then
        rawInnerM (simInsertMRaw M α.1) (MvPolynomial.monomial β.1 1)
      else 0 := by
    intro ⟨M', α'⟩ _
    rw [map_smul, smul_eq_mul, tensorInnerM_tmul]
    by_cases h1 : M = M' <;> by_cases h2 : α = α'
    · subst h1; subst h2
      rw [← forestMonomialM_single_one α, forestInnerM_monomial_self, forestInnerM_monomial_self,
        forestSymmFactorM_single_one, extractCoeffM_eq, rawInnerM_monomial_right,
        symmFactorM_def]
      have hposM : (forestSymmFactorM M : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (forestSymmFactorM_pos M).ne'
      have hposα : (symmFactorM α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (symmFactorM_pos α).ne'
      simp only [↓reduceIte]; field_simp [hposM, hposα]
    · rw [forestInnerM_X_ne h2, mul_zero, mul_zero]; simp [Ne.symm h2]
    · rw [forestInnerM_monomial_ne h1, zero_mul, mul_zero]; simp [Ne.symm h1]
    · rw [forestInnerM_monomial_ne h1, zero_mul, mul_zero]; simp [Ne.symm h1]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [mem_deltaMSupportWhere]
  split_ifs with h1
  · rfl
  · have hzero : extractCoeffM M α β = 0 := by by_contra hne; exact h1 ⟨hM, hP, hne⟩
    rw [extractCoeffM_eq] at hzero
    have hfac : (symmFactorM β : ℝ) / ((forestSymmFactorM M : ℝ) * (symmFactorM α : ℝ)) ≠ 0 :=
      div_ne_zero (Nat.cast_ne_zero.mpr (symmFactorM_pos β).ne')
        (mul_ne_zero (Nat.cast_ne_zero.mpr (forestSymmFactorM_pos M).ne')
          (Nat.cast_ne_zero.mpr (symmFactorM_pos α).ne'))
    rw [rawInnerM_monomial_right, (mul_eq_zero.mp hzero).resolve_right hfac, zero_mul]

/-- General vanishing identity for `deltaMWhere` when the filter fails. -/
theorem tensorInnerM_deltaMWhere_of_not {P : MultiIndexForest → MultiIndex → Prop}
    {M : MultiIndexForest} {α : MultiIndex} (h : ¬ (M ≠ 0 ∧ P M α)) (β : MultiIndex) :
    tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] MvPolynomial.X α) (deltaMWhere P β) = 0 := by
  rw [deltaMWhere, map_sum]
  refine Finset.sum_eq_zero fun ⟨M', α'⟩ hp ↦ ?_
  rw [mem_deltaMSupportWhere] at hp
  rw [map_smul, smul_eq_mul, tensorInnerM_tmul]
  by_cases h1 : M = M'
  · subst h1
    rw [forestInnerM_X_ne (fun hα ↦ by subst hα; exact h ⟨hp.1, hp.2.1⟩), mul_zero, mul_zero]
  · rw [forestInnerM_monomial_ne h1, zero_mul, mul_zero]

/-- Pairing `deltaMWhere P β` with `forestMonomialM M ⊗ₜ[ℝ] 1` always vanishes. -/
theorem tensorInnerM_deltaMWhere_one (P : MultiIndexForest → MultiIndex → Prop)
    (M : MultiIndexForest) (β : MultiIndex) :
    tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] 1) (deltaMWhere P β) = 0 := by
  rw [deltaMWhere, map_sum]
  exact Finset.sum_eq_zero fun p _ ↦ by
    rw [map_smul, smul_eq_mul, tensorInnerM_tmul, forestInnerM_one_X, mul_zero, mul_zero]

/-- Full (degree-unrestricted) reduced extraction-contraction coproduct `\Delta_\mathbf{M}`. -/
noncomputable def deltaMFull (β : MultiIndex) : MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg :=
  deltaMWhere (fun _ _ ↦ True) β

/-- Degree-truncated reduced coproduct `\Delta_\mathbf{M}` restricted to `\mathcal{M}_-`. -/
noncomputable def deltaM (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg :=
  deltaMWhere (fun M _ ↦ IsNegDegMultiForest d ℓ M) β

/-- Adjoint identity `dual_Delta` for `deltaMFull`. -/
theorem tensorInnerM_deltaMFull {M : MultiIndexForest} (hM : M ≠ 0) (α β : MultiIndex) :
    tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] MvPolynomial.X α) (deltaMFull β) =
      rawInnerM (simInsertMRaw M α.1) (MvPolynomial.monomial β.1 1) :=
  tensorInnerM_deltaMWhere_of_pos hM trivial β

/-- Adjoint identity `dual_Delta` for `deltaM` on divergent forests `M \in \mathcal{M}_-`. -/
theorem tensorInnerM_deltaM_of_negDeg {d : ℕ} {ℓ : ℝ} {M : MultiIndexForest}
    (hM : IsNegDegMultiForest d ℓ M) (α β : MultiIndex) :
    tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] MvPolynomial.X α) (deltaM d ℓ β) =
      rawInnerM (simInsertMRaw M α.1) (MvPolynomial.monomial β.1 1) :=
  tensorInnerM_deltaMWhere_of_pos ((isNegDegMultiForest_iff d ℓ M).mp hM).1 hM β

/-- Vanishing of `deltaM` outside `\mathcal{M}_-`. -/
theorem tensorInnerM_deltaM_of_not_negDeg {d : ℕ} {ℓ : ℝ} {M : MultiIndexForest}
    (hM : ¬ IsNegDegMultiForest d ℓ M) (α β : MultiIndex) :
    tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] MvPolynomial.X α) (deltaM d ℓ β) = 0 :=
  tensorInnerM_deltaMWhere_of_not (fun h ↦ hM h.2) β

/-! ### Full Coproducts `\Delta_\mathbf{M}^-`, `\hat\Delta_\mathbf{M}^-`, and Projections -/

/-- Canonical algebra projection `\pi_\mathbf{M}^- : \langle \mathcal{M} \rangle \to
\langle \mathcal{M}_- \rangle`. -/
noncomputable def projNegM (d : ℕ) (ℓ : ℝ) : MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg :=
  MvPolynomial.aeval fun β ↦ by
    classical
    exact if IsNegDegMultiIndex d ℓ β then MvPolynomial.X β else 0

@[simp] theorem projNegM_X (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    projNegM d ℓ (MvPolynomial.X β) = by
      classical
      exact if IsNegDegMultiIndex d ℓ β then MvPolynomial.X β else 0 := by simp [projNegM]

/-- `projNegM` is idempotent. -/
theorem projNegM_idem (d : ℕ) (ℓ : ℝ) (x : MultiIndexForestAlg) :
    projNegM d ℓ (projNegM d ℓ x) = projNegM d ℓ x := by
  classical
  have hcomp : (projNegM d ℓ).comp (projNegM d ℓ) = projNegM d ℓ := by
    apply MvPolynomial.algHom_ext; intro β
    simp only [AlgHom.comp_apply, projNegM_X]
    split_ifs with h
    · simp only [projNegM_X, h, ↓reduceIte]
    · simp
  exact AlgHom.congr_fun hcomp x

/-- Degree-truncated simultaneous insertion `\bar\star_\mathbf{M}` allowing the empty forest. -/
noncomputable def barSimInsertMRaw (d : ℕ) (ℓ : ℝ) (M : MultiIndexForest)
    (α : RawMultiIndex) : MvPolynomial ℕ ℝ := by
  classical
  exact if IsNegDegMultiForestOrEmpty d ℓ M then simInsertMRaw M α else 0

@[simp] theorem barSimInsertMRaw_zero (d : ℕ) (ℓ : ℝ) (α : RawMultiIndex) :
    barSimInsertMRaw d ℓ 0 α = MvPolynomial.monomial α 1 := by
  classical
  simp [barSimInsertMRaw]

/-- Full degree-projected extraction-contraction coproduct `\Delta_\mathbf{M}^-` on generators. -/
noncomputable def deltaMMinus (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg :=
  1 ⊗ₜ[ℝ] MvPolynomial.X β + projNegM d ℓ (MvPolynomial.X β) ⊗ₜ[ℝ] 1 + deltaM d ℓ β

/-- Multiplicative extension of `\Delta_\mathbf{M}^-` to `\langle \mathcal{M} \rangle`. -/
noncomputable def deltaMMinusAlg (d : ℕ) (ℓ : ℝ) :
    MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg :=
  MvPolynomial.aeval (deltaMMinus d ℓ)

@[simp] theorem deltaMMinusAlg_X (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    deltaMMinusAlg d ℓ (MvPolynomial.X β) = deltaMMinus d ℓ β := by simp [deltaMMinusAlg]

/-- Unprojected primitive-term variant of `\Delta_\mathbf{M}^-` on generators. -/
noncomputable def deltaMMinusUnproj (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg :=
  1 ⊗ₜ[ℝ] MvPolynomial.X β + MvPolynomial.X β ⊗ₜ[ℝ] 1 + deltaM d ℓ β

/-- Multiplicative extension of `deltaMMinusUnproj`. -/
noncomputable def deltaMMinusUnprojAlg (d : ℕ) (ℓ : ℝ) :
    MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg :=
  MvPolynomial.aeval (deltaMMinusUnproj d ℓ)

@[simp] theorem deltaMMinusUnprojAlg_X (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    deltaMMinusUnprojAlg d ℓ (MvPolynomial.X β) = deltaMMinusUnproj d ℓ β := by
  simp [deltaMMinusUnprojAlg]

/-- Reduced projected coproduct `\hat\Delta_\mathbf{M} = (\mathrm{id} \otimes \pi_\mathbf{M}^-)
\Delta_\mathbf{M}`. -/
noncomputable def deltaMHatReduced (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg :=
  Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (projNegM d ℓ) (deltaM d ℓ β)

/-- Projected coproduct `\hat\Delta_\mathbf{M}^- = (\mathrm{id} \otimes \pi_\mathbf{M}^-)
\Delta_\mathbf{M}^-`. -/
noncomputable def deltaMHat (d : ℕ) (ℓ : ℝ) :
    MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg :=
  (Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (projNegM d ℓ)).comp
    (deltaMMinusAlg d ℓ)

/-- Action of `deltaMHat` on a generator `z^\beta`. -/
theorem deltaMHat_X (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    deltaMHat d ℓ (MvPolynomial.X β) =
      1 ⊗ₜ[ℝ] projNegM d ℓ (MvPolynomial.X β) + projNegM d ℓ (MvPolynomial.X β) ⊗ₜ[ℝ] 1 +
        deltaMHatReduced d ℓ β := by
  simp [deltaMHat, deltaMMinus, deltaMHatReduced]

/-- Adjoint identity between `\bar\star_\mathbf{M}` and `\Delta_\mathbf{M}^-`. -/
theorem tensorInnerM_deltaMMinus (d : ℕ) (ℓ : ℝ) (M : MultiIndexForest) (α β : MultiIndex) :
    tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] MvPolynomial.X α) (deltaMMinus d ℓ β) =
      rawInnerM (barSimInsertMRaw d ℓ M α.1) (MvPolynomial.monomial β.1 1) := by
  classical
  rw [deltaMMinus, map_add, map_add, tensorInnerM_tmul, tensorInnerM_tmul, forestInnerM_X_one,
    mul_zero, add_zero]
  by_cases hM : M = 0
  · subst hM
    have hnot : ¬ IsNegDegMultiForest d ℓ 0 := fun h ↦ ((isNegDegMultiForest_iff d ℓ 0).mp h).1 rfl
    rw [tensorInnerM_deltaM_of_not_negDeg hnot, add_zero, ← forestMonomialM_zero,
      forestInnerM_monomial_self, forestSymmFactorM_zero, Nat.cast_one, one_mul,
      barSimInsertMRaw_zero, rawInnerM_monomial_right, MvPolynomial.coeff_monomial]
    by_cases hα : α = β
    · subst hα
      rw [← forestMonomialM_single_one α, forestInnerM_monomial_self, forestSymmFactorM_single_one,
        symmFactorM_def]; simp
    · have hne : α.1 ≠ β.1 := fun h ↦ hα (Subtype.ext h)
      rw [forestInnerM_X_ne hα]; simp [hne]
  · rw [← forestMonomialM_zero, forestInnerM_monomial_ne hM, zero_mul, zero_add]
    by_cases hneg : IsNegDegMultiForest d ℓ M
    · have hor := (isNegDegMultiForestOrEmpty_iff d ℓ M).mpr
        ((isNegDegMultiForest_iff d ℓ M).mp hneg).2
      rw [tensorInnerM_deltaM_of_negDeg hneg, barSimInsertMRaw]; simp only [hor, ↓reduceIte]
    · have hnor : ¬ IsNegDegMultiForestOrEmpty d ℓ M := fun h ↦
        hneg ((isNegDegMultiForest_iff d ℓ M).mpr ⟨hM, (isNegDegMultiForestOrEmpty_iff d ℓ M).mp h⟩)
      rw [tensorInnerM_deltaM_of_not_negDeg hneg, barSimInsertMRaw]
      simp only [hnor, ↓reduceIte, rawInnerM_monomial_right, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply, zero_mul]

/-- Pairing `deltaMMinus d ℓ β` with `forestMonomialM M ⊗ₜ[ℝ] 1` recovers the projection. -/
theorem tensorInnerM_deltaMMinus_one (d : ℕ) (ℓ : ℝ) (M : MultiIndexForest) (β : MultiIndex) :
    tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] 1) (deltaMMinus d ℓ β) =
      forestInnerM (forestMonomialM M) (projNegM d ℓ (MvPolynomial.X β)) := by
  rw [deltaMMinus, map_add, map_add, deltaM, tensorInnerM_deltaMWhere_one, add_zero,
    tensorInnerM_tmul, tensorInnerM_tmul, forestInnerM_one_X, mul_zero, zero_add,
    ← forestMonomialM_zero, forestInnerM_monomial_self, forestSymmFactorM_zero, Nat.cast_one,
    mul_one]

/-! ### Twisted Antipodes `\mathcal{A}_\mathbf{M}` and `\hat{\mathcal{A}}_\mathbf{M}` -/

/-- Strict norm decrease for components appearing in the support of `deltaM`. -/
theorem multiNorm_lt_of_mem_deltaMSupportNeg {d : ℕ} {ℓ : ℝ} {β : MultiIndex}
    {p : MultiIndexForest × MultiIndex}
    (hp : p ∈ deltaMSupportWhere (fun M _ ↦ IsNegDegMultiForest d ℓ M) β)
    {γ : MultiIndex} (hγ : γ ∈ p.1.support) :
    multiNorm γ.1 < multiNorm β.1 := by
  rw [mem_deltaMSupportWhere] at hp
  exact (multiNorm_lt_of_mem_support_simInsertMRaw hp.1
    (mem_support_simInsertMRaw_of_extractCoeffM_ne_zero hp.2.2)).2 γ hγ

/-- Value of any `AlgHom` from `MultiIndexForestAlg` on a forest monomial. -/
theorem algHom_forestMonomialM {A : Type*} [CommSemiring A] [Algebra ℝ A]
    (f : MultiIndexForestAlg →ₐ[ℝ] A) (M : MultiIndexForest) :
    f (forestMonomialM M) = ∏ γ ∈ M.support, (f (MvPolynomial.X γ)) ^ (M γ) := by
  rw [forestMonomialM_def, MvPolynomial.monomial_eq, map_mul, map_one, map_one, one_mul,
    Finsupp.prod, map_prod]
  exact Finset.prod_congr rfl fun γ _ ↦ map_pow f (MvPolynomial.X γ) (M γ)

private noncomputable def antipodeGenAux (d : ℕ) (ℓ : ℝ) (g : MultiIndex → MultiIndexForestAlg)
    (β : MultiIndex) : MultiIndexForestAlg := by
  classical
  exact if IsNegDegMultiIndex d ℓ β then
    - MvPolynomial.X β -
      ∑ p ∈ (deltaMSupportWhere (fun M _ ↦ IsNegDegMultiForest d ℓ M) β).attach,
        extractCoeffM p.1.1 p.1.2 β •
          ((∏ γ ∈ p.1.1.support.attach,
              have hlt : multiNorm γ.1.1 < multiNorm β.1 :=
                multiNorm_lt_of_mem_deltaMSupportNeg p.2 γ.2
              (antipodeGenAux d ℓ g γ.1) ^ (p.1.1 γ.1)) * g p.1.2)
  else 0
termination_by multiNorm β.1

private theorem aeval_antipodeGenAux_of_negDeg (d : ℕ) (ℓ : ℝ)
    (h : MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg) {β : MultiIndex}
    (hβ : IsNegDegMultiIndex d ℓ β) :
    (MvPolynomial.aeval (R := ℝ) (antipodeGenAux d ℓ fun α ↦ h (MvPolynomial.X α)) :
        MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg) (MvPolynomial.X β) =
      - MvPolynomial.X β -
        Algebra.TensorProduct.lmul' ℝ
          (Algebra.TensorProduct.map
            (MvPolynomial.aeval (R := ℝ) (antipodeGenAux d ℓ fun α ↦ h (MvPolynomial.X α)) :
              MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg)
            h (deltaM d ℓ β)) := by
  rw [MvPolynomial.aeval_X, antipodeGenAux]
  simp only [hβ, ↓reduceIte, deltaM, deltaMWhere, map_sum, map_smul,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
  congr 1
  rw [← Finset.sum_attach (s := deltaMSupportWhere (fun M _ ↦ IsNegDegMultiForest d ℓ M) β)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 2
  rw [algHom_forestMonomialM, ← Finset.prod_attach (s := p.1.1.support)]
  exact Finset.prod_congr rfl fun γ _ ↦ by simp

/-- Twisted antipode `\mathcal{A}_\mathbf{M} : \langle \mathcal{M} \rangle \to
\langle \mathcal{M} \rangle`. -/
noncomputable def antipodeM (d : ℕ) (ℓ : ℝ) : MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg :=
  MvPolynomial.aeval (antipodeGenAux d ℓ fun α ↦ AlgHom.id ℝ MultiIndexForestAlg (MvPolynomial.X α))

/-- `antipodeM` vanishes on generators outside `\mathbf{M}_-`. -/
theorem antipodeM_X_of_not_negDeg {d : ℕ} {ℓ : ℝ} {β : MultiIndex}
    (hβ : ¬ IsNegDegMultiIndex d ℓ β) :
    antipodeM d ℓ (MvPolynomial.X β) = 0 := by
  rw [antipodeM, MvPolynomial.aeval_X, antipodeGenAux]; simp only [hβ, ↓reduceIte]

/-- `antipodeM` vanishes on forests containing a positive-degree component. -/
theorem antipodeM_forestMonomialM_of_not_negDeg {d : ℕ} {ℓ : ℝ} {M : MultiIndexForest}
    (hM : ¬ IsNegDegMultiForestOrEmpty d ℓ M) :
    antipodeM d ℓ (forestMonomialM M) = 0 := by
  rw [algHom_forestMonomialM]
  simp only [isNegDegMultiForestOrEmpty_iff, not_forall] at hM
  obtain ⟨γ, hγ, hnot⟩ := hM
  exact Finset.prod_eq_zero hγ (by
    rw [antipodeM_X_of_not_negDeg hnot, zero_pow (Finsupp.mem_support_iff.mp hγ)])

/-- Recursive defining identity of the twisted antipode `\mathcal{A}_\mathbf{M}`. -/
theorem antipodeM_X_of_negDeg {d : ℕ} {ℓ : ℝ} {β : MultiIndex}
    (hβ : IsNegDegMultiIndex d ℓ β) :
    antipodeM d ℓ (MvPolynomial.X β) =
      - MvPolynomial.X β -
        Algebra.TensorProduct.lmul' ℝ
          (Algebra.TensorProduct.map (antipodeM d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)
            (deltaM d ℓ β)) :=
  aeval_antipodeGenAux_of_negDeg d ℓ (AlgHom.id ℝ MultiIndexForestAlg) hβ

/-- Antipode cancellation `\mu_\mathbf{M} \circ (\mathcal{A}_\mathbf{M} \otimes \mathrm{id})
\circ \Delta_\mathbf{M}^-(z^\beta) = 0` for `z^\beta \in \mathbf{M}_-`. -/
theorem lmul_antipodeM_deltaMMinus {d : ℕ} {ℓ : ℝ} {β : MultiIndex}
    (hβ : IsNegDegMultiIndex d ℓ β) :
    Algebra.TensorProduct.lmul' ℝ
      (Algebra.TensorProduct.map (antipodeM d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)
        (deltaMMinus d ℓ β)) = 0 := by
  rw [deltaMMinus, projNegM_X]
  simp only [hβ, ↓reduceIte, map_add, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
    Algebra.TensorProduct.lmul'_apply_tmul, one_mul, mul_one, antipodeM_X_of_negDeg hβ]
  abel

/-- Hopf antipode `\hat{\mathcal{A}}_\mathbf{M} : \langle \mathcal{M} \rangle \to
\langle \mathcal{M}_- \rangle`. -/
noncomputable def antipodeMHat (d : ℕ) (ℓ : ℝ) : MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg :=
  MvPolynomial.aeval (antipodeGenAux d ℓ fun α ↦ projNegM d ℓ (MvPolynomial.X α))

/-- `antipodeMHat` vanishes on generators outside `\mathbf{M}_-`. -/
theorem antipodeMHat_X_of_not_negDeg {d : ℕ} {ℓ : ℝ} {β : MultiIndex}
    (hβ : ¬ IsNegDegMultiIndex d ℓ β) :
    antipodeMHat d ℓ (MvPolynomial.X β) = 0 := by
  rw [antipodeMHat, MvPolynomial.aeval_X, antipodeGenAux]; simp only [hβ, ↓reduceIte]

/-- Recursive defining identity of `\hat{\mathcal{A}}_\mathbf{M}`. -/
theorem antipodeMHat_X_of_negDeg {d : ℕ} {ℓ : ℝ} {β : MultiIndex}
    (hβ : IsNegDegMultiIndex d ℓ β) :
    antipodeMHat d ℓ (MvPolynomial.X β) =
      - MvPolynomial.X β -
        Algebra.TensorProduct.lmul' ℝ
          (Algebra.TensorProduct.map (antipodeMHat d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)
            (deltaMHatReduced d ℓ β)) := by
  have h := aeval_antipodeGenAux_of_negDeg d ℓ (projNegM d ℓ) hβ
  rw [antipodeMHat, h, deltaMHatReduced]
  congr 2
  rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, AlgHom.comp_id, AlgHom.id_comp]

/-- Antipode cancellation `\mu_\mathbf{M} \circ (\hat{\mathcal{A}}_\mathbf{M} \otimes
\mathrm{id}) \circ \hat\Delta_\mathbf{M}^-(z^\beta) = 0` for `z^\beta \in \mathbf{M}_-`. -/
theorem lmul_antipodeMHat_deltaMHat {d : ℕ} {ℓ : ℝ} {β : MultiIndex}
    (hβ : IsNegDegMultiIndex d ℓ β) :
    Algebra.TensorProduct.lmul' ℝ
      (Algebra.TensorProduct.map (antipodeMHat d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)
        (deltaMHat d ℓ (MvPolynomial.X β))) = 0 := by
  rw [deltaMHat_X, projNegM_X]
  simp only [hβ, ↓reduceIte, map_add, Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply,
    Algebra.TensorProduct.lmul'_apply_tmul, one_mul, mul_one, antipodeMHat_X_of_negDeg hβ]
  abel

/-- `\hat{\mathcal{A}}_\mathbf{M} = \pi_\mathbf{M}^- \circ \mathcal{A}_\mathbf{M}`. -/
theorem projNegM_comp_antipodeM_eq_antipodeMHat (d : ℕ) (ℓ : ℝ) :
    (projNegM d ℓ).comp (antipodeM d ℓ) = antipodeMHat d ℓ := by
  suffices h : ∀ n : ℕ, ∀ β : MultiIndex, multiNorm β.1 < n →
      projNegM d ℓ (antipodeM d ℓ (MvPolynomial.X β)) = antipodeMHat d ℓ (MvPolynomial.X β) by
    exact MvPolynomial.algHom_ext fun β ↦ h (multiNorm β.1 + 1) β (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro β hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ n ih =>
    intro β hlt
    by_cases hβ : IsNegDegMultiIndex d ℓ β
    · rw [antipodeM, antipodeMHat, MvPolynomial.aeval_X, MvPolynomial.aeval_X, antipodeGenAux,
        antipodeGenAux]
      simp only [hβ, ↓reduceIte, map_sub, map_neg, map_sum, map_smul, map_mul, map_prod, map_pow]
      congr 1
      · rw [projNegM_X]; simp only [hβ, ↓reduceIte]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        congr 2
        refine Finset.prod_congr rfl fun γ _ ↦ ?_
        have hγ := ih γ.1 (Nat.lt_of_lt_of_le (multiNorm_lt_of_mem_deltaMSupportNeg p.2 γ.2)
          (Nat.le_of_lt_succ hlt))
        simp only [antipodeM, antipodeMHat, MvPolynomial.aeval_X] at hγ
        rw [hγ]
    · rw [antipodeM_X_of_not_negDeg hβ, antipodeMHat_X_of_not_negDeg hβ, map_zero]

/-! ### Rules of Insertion -/

/-- A raw multi-index satisfies a rule `R \subseteq \mathbb{N}` iff all arities lie in `R`. -/
def IsRuleMultiIndex (R : Set ℕ) (β : RawMultiIndex) : Prop :=
  ∀ k ∈ β.support, k ∈ R

@[simp] theorem isRuleMultiIndex_iff (R : Set ℕ) (β : RawMultiIndex) :
    IsRuleMultiIndex R β ↔ ∀ k ∈ β.support, k ∈ R := by rfl

/-- Projection of raw multi-index polynomials onto monomials obeying a rule `R`. -/
noncomputable def projRuleRaw (R : Set ℕ) (p : MvPolynomial ℕ ℝ) : MvPolynomial ℕ ℝ := by
  classical
  exact ∑ γ ∈ p.support, if IsRuleMultiIndex R γ then MvPolynomial.monomial γ (p.coeff γ) else 0

/-- Coefficient of `projRuleRaw R p` at a raw multi-index `γ`. -/
theorem coeff_projRuleRaw (R : Set ℕ) (p : MvPolynomial ℕ ℝ) (γ : RawMultiIndex) :
    (projRuleRaw R p).coeff γ = by
      classical
      exact if IsRuleMultiIndex R γ then p.coeff γ else 0 := by
  classical
  rw [projRuleRaw, MvPolynomial.coeff_sum]
  have hterm : ∀ δ ∈ p.support,
      (if IsRuleMultiIndex R δ then MvPolynomial.monomial δ (p.coeff δ) else 0).coeff γ =
        if δ = γ then (if IsRuleMultiIndex R γ then p.coeff γ else 0) else 0 := fun δ _ ↦ by
    by_cases hR : IsRuleMultiIndex R δ <;> by_cases hEq : δ = γ
    · subst hEq; simp only [hR, ↓reduceIte, MvPolynomial.coeff_monomial]
    · simp only [hR, hEq, ↓reduceIte, MvPolynomial.coeff_monomial]
    · subst hEq; simp only [hR, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · simp only [hR, hEq, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem _
  · rfl
  · rfl
  · exact (MvPolynomial.notMem_support_iff.mp hmem).symm
  · rfl

/-- Algebra projection `\pi_\mathcal{R}` onto `\langle \mathcal{M}_\mathcal{R} \rangle`. -/
noncomputable def projRuleM (R : Set ℕ) : MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg :=
  MvPolynomial.aeval fun β ↦ by
    classical
    exact if IsRuleMultiIndex R β.1 then MvPolynomial.X β else 0

@[simp] theorem projRuleM_X (R : Set ℕ) (β : MultiIndex) :
    projRuleM R (MvPolynomial.X β) = by
      classical
      exact if IsRuleMultiIndex R β.1 then MvPolynomial.X β else 0 := by simp [projRuleM]

/-- Rule-projected single insertion `\blacktriangleright_\mathcal{R}`. -/
noncomputable def insertMRawRule (R : Set ℕ) (β α : RawMultiIndex) : MvPolynomial ℕ ℝ := by
  classical
  exact if IsRuleMultiIndex R α then projRuleRaw R (insertMRaw β α) else 0

/-- Rule-projected simultaneous insertion `\star_{\mathbf{M}_\mathcal{R}}`. -/
noncomputable def simInsertMRawRule (R : Set ℕ) (M : MultiIndexForest) (α : RawMultiIndex) :
    MvPolynomial ℕ ℝ := by
  classical
  exact if IsRuleMultiIndex R α then projRuleRaw R (simInsertMRaw M α) else 0

/-- Rule-projected full simultaneous insertion `\bar\star_{\mathbf{M}_\mathcal{R}}`. -/
noncomputable def barSimInsertMRawRule (d : ℕ) (ℓ : ℝ) (R : Set ℕ) (M : MultiIndexForest)
    (α : RawMultiIndex) : MvPolynomial ℕ ℝ := by
  classical
  exact if IsRuleMultiIndex R α then projRuleRaw R (barSimInsertMRaw d ℓ M α) else 0

/-- Rule-projected reduced coproduct `\Delta_{\mathbf{M}_\mathcal{R}}` on generators. -/
noncomputable def deltaMRule (d : ℕ) (ℓ : ℝ) (R : Set ℕ) (β : MultiIndex) :
    MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg := by
  classical
  exact if IsRuleMultiIndex R β.1 then
    Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (projRuleM R) (deltaM d ℓ β)
  else 0

/-- Rule-projected full coproduct `\Delta_{\mathbf{M}_\mathcal{R}}^-` on generators. -/
noncomputable def deltaMMinusRule (d : ℕ) (ℓ : ℝ) (R : Set ℕ) (β : MultiIndex) :
    MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg := by
  classical
  exact if IsRuleMultiIndex R β.1 then
    1 ⊗ₜ[ℝ] MvPolynomial.X β + projNegM d ℓ (MvPolynomial.X β) ⊗ₜ[ℝ] 1 + deltaMRule d ℓ R β
  else 0

/-- Multiplicative extension of `deltaMMinusRule`. -/
noncomputable def deltaMMinusRuleAlg (d : ℕ) (ℓ : ℝ) (R : Set ℕ) :
    MultiIndexForestAlg →ₐ[ℝ] MultiIndexForestAlg ⊗[ℝ] MultiIndexForestAlg :=
  MvPolynomial.aeval (deltaMMinusRule d ℓ R)

@[simp] theorem deltaMMinusRuleAlg_X (d : ℕ) (ℓ : ℝ) (R : Set ℕ) (β : MultiIndex) :
    deltaMMinusRuleAlg d ℓ R (MvPolynomial.X β) = deltaMMinusRule d ℓ R β := by
  simp [deltaMMinusRuleAlg]

/-- `deltaMRule` agrees with `deltaMWhere` filtered by negative degree and rule `R`. -/
theorem deltaMRule_eq_deltaMWhere (d : ℕ) (ℓ : ℝ) (R : Set ℕ) {β : MultiIndex}
    (hβ : IsRuleMultiIndex R β.1) :
    deltaMRule d ℓ R β =
      deltaMWhere (fun M α ↦ IsNegDegMultiForest d ℓ M ∧ IsRuleMultiIndex R α.1) β := by
  classical
  rw [deltaMRule]; simp only [hβ, ↓reduceIte, deltaM, deltaMWhere, map_sum]
  have hsub : deltaMSupportWhere (fun M α ↦ IsNegDegMultiForest d ℓ M ∧ IsRuleMultiIndex R α.1) β
      ⊆ deltaMSupportWhere (fun M _ ↦ IsNegDegMultiForest d ℓ M) β := fun p hp ↦ by
    simp only [mem_deltaMSupportWhere] at hp ⊢; exact ⟨hp.1, hp.2.1.1, hp.2.2⟩
  symm
  refine Finset.sum_subset_zero_on_sdiff hsub (fun p hp ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_sdiff, mem_deltaMSupportWhere] at hp
    have hnot : ¬ IsRuleMultiIndex R p.2.1 := fun hR ↦ hp.2 ⟨hp.1.1, ⟨hp.1.2.1, hR⟩, hp.1.2.2⟩
    simp only [map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, projRuleM_X, hnot,
      ↓reduceIte, TensorProduct.tmul_zero, smul_zero]
  · simp only [mem_deltaMSupportWhere] at hp
    simp only [map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, projRuleM_X, hp.2.1.2,
      ↓reduceIte]

/-- Adjoint identity between `\bar\star_{\mathbf{M}_\mathcal{R}}` and
`\Delta_{\mathbf{M}_\mathcal{R}}^-`. -/
theorem tensorInnerM_deltaMMinusRule (d : ℕ) (ℓ : ℝ) (R : Set ℕ) (M : MultiIndexForest)
    (θ β : MultiIndex) :
    tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] MvPolynomial.X θ) (deltaMMinusRule d ℓ R β) =
      rawInnerM (barSimInsertMRawRule d ℓ R M θ.1) (MvPolynomial.monomial β.1 1) := by
  classical
  rw [deltaMMinusRule, barSimInsertMRawRule, rawInnerM_monomial_right]
  by_cases hβ : IsRuleMultiIndex R β.1
  · simp only [hβ, ↓reduceIte, map_add, deltaMRule_eq_deltaMWhere d ℓ R hβ]
    by_cases hθ : IsRuleMultiIndex R θ.1
    · simp only [hθ, ↓reduceIte, coeff_projRuleRaw, hβ]
      have hterm := tensorInnerM_deltaMMinus d ℓ M θ β
      rw [deltaMMinus, map_add, map_add, rawInnerM_monomial_right] at hterm
      rw [← hterm]; congr 1
      by_cases hM : IsNegDegMultiForest d ℓ M
      · rw [tensorInnerM_deltaMWhere_of_pos ((isNegDegMultiForest_iff d ℓ M).mp hM).1 ⟨hM, hθ⟩,
          tensorInnerM_deltaM_of_negDeg hM]
      · rw [tensorInnerM_deltaMWhere_of_not (fun h ↦ hM h.2.1),
          tensorInnerM_deltaM_of_not_negDeg hM]
    · simp only [hθ, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_mul]
      have hne : θ ≠ β := fun h ↦ hθ (h ▸ hβ)
      rw [tensorInnerM_deltaMWhere_of_not (fun h ↦ hθ h.2.2), add_zero, tensorInnerM_tmul,
        tensorInnerM_tmul, forestInnerM_X_ne hne, forestInnerM_X_one, mul_zero, mul_zero, add_zero]
  · simp only [hβ, ↓reduceIte, map_zero]
    by_cases hθ : IsRuleMultiIndex R θ.1
    · simp only [hθ, ↓reduceIte, coeff_projRuleRaw, hβ, zero_mul]
    · simp only [hθ, ↓reduceIte, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, zero_mul]

/-! ### Unfolding Lemmas and Projection Identities -/

theorem insertM_def (β α : MultiIndex) : insertM β α = insertMRaw β.1 α.1 := by rfl
theorem forestCard_def (M : MultiIndexForest) : forestCard M = M.sum fun _ c ↦ c := by rfl
theorem forestMultiEdgeSum_def (M : MultiIndexForest) :
    forestMultiEdgeSum M = M.sum fun β c ↦ c * multiEdgeSum β.1 := by rfl
theorem forestToMultiset_def (M : MultiIndexForest) :
    forestToMultiset M = M.sum fun β c ↦ Multiset.replicate c β := by rfl
theorem simInsertMRaw_def (M : MultiIndexForest) (α : RawMultiIndex) :
    simInsertMRaw M α = Quot.liftOn (forestToMultiset M)
      (fun L ↦ simInsertListOn α.support L (MvPolynomial.monomial α 1))
      fun _ _ h ↦ simInsertListOn_perm α.support h (MvPolynomial.monomial α 1) := by rfl
theorem extractCoeffM_def (M : MultiIndexForest) (α β : MultiIndex) :
    extractCoeffM M α β = Quot.liftOn (forestToMultiset M) (fun L ↦ extractCoeffList L M α β)
      fun _ _ h ↦ by rw [extractCoeffList_eq, extractCoeffList_eq, simInsertListOn_perm _ h] := by
  rfl
theorem deltaMSupportWhere_def (P : MultiIndexForest → MultiIndex → Prop) (β : MultiIndex) :
    deltaMSupportWhere P β =
      ((finite_extractCoeffM_support β).subset (t := { p : MultiIndexForest × MultiIndex |
        p.1 ≠ 0 ∧ P p.1 p.2 ∧ extractCoeffM p.1 p.2 β ≠ 0 })
        fun _ hp ↦ ⟨hp.1, hp.2.2⟩).toFinset := by rfl
theorem deltaMWhere_def (P : MultiIndexForest → MultiIndex → Prop) (β : MultiIndex) :
    deltaMWhere P β = ∑ p ∈ deltaMSupportWhere P β,
      extractCoeffM p.1 p.2 β • (forestMonomialM p.1 ⊗ₜ[ℝ] MvPolynomial.X p.2) := by rfl
theorem deltaMFull_def (β : MultiIndex) : deltaMFull β = deltaMWhere (fun _ _ ↦ True) β := by rfl
theorem deltaM_def (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    deltaM d ℓ β = deltaMWhere (fun M _ ↦ IsNegDegMultiForest d ℓ M) β := by rfl
theorem tensorInnerM_deltaM_one (d : ℕ) (ℓ : ℝ) (M : MultiIndexForest) (β : MultiIndex) :
    tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] 1) (deltaM d ℓ β) = 0 :=
  tensorInnerM_deltaMWhere_one _ M β
theorem tensorInnerM_deltaM_eq_rawInnerM (d : ℕ) (ℓ : ℝ) (M : MultiIndexForest)
    (α β : MultiIndex) :
    tensorInnerM (forestMonomialM M ⊗ₜ[ℝ] MvPolynomial.X α) (deltaM d ℓ β) = by
      classical
      exact if IsNegDegMultiForest d ℓ M then
        rawInnerM (simInsertMRaw M α.1) (MvPolynomial.monomial β.1 1) else 0 := by
  classical
  split_ifs with hM
  · exact tensorInnerM_deltaM_of_negDeg hM α β
  · exact tensorInnerM_deltaM_of_not_negDeg hM α β
theorem projNegM_def (d : ℕ) (ℓ : ℝ) :
    projNegM d ℓ = MvPolynomial.aeval fun β ↦ by
      classical
      exact if IsNegDegMultiIndex d ℓ β then MvPolynomial.X β else 0 := by rfl
theorem projNegM_X_of_negDeg {d : ℕ} {ℓ : ℝ} {β : MultiIndex} (h : IsNegDegMultiIndex d ℓ β) :
    projNegM d ℓ (MvPolynomial.X β) = MvPolynomial.X β := by
  classical
  rw [projNegM_X, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]
theorem projNegM_X_of_not_negDeg {d : ℕ} {ℓ : ℝ} {β : MultiIndex}
    (h : ¬ IsNegDegMultiIndex d ℓ β) : projNegM d ℓ (MvPolynomial.X β) = 0 := by
  classical
  rw [projNegM_X, ite_eq_right_iff.mpr fun hp ↦ absurd hp h]
theorem projNegM_monomial (d : ℕ) (ℓ : ℝ) (M : MultiIndexForest) :
    projNegM d ℓ (forestMonomialM M) = by
      classical
      exact if IsNegDegMultiForestOrEmpty d ℓ M then forestMonomialM M else 0 := by
  classical
  rw [algHom_forestMonomialM]
  split_ifs with hM
  · rw [forestMonomialM_def, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
    exact Finset.prod_congr rfl fun γ hγ ↦ by
      rw [projNegM_X_of_negDeg ((isNegDegMultiForestOrEmpty_iff d ℓ M).mp hM γ hγ)]
  · rw [isNegDegMultiForestOrEmpty_iff] at hM; push Not at hM
    obtain ⟨γ, hγ, hnot⟩ := hM
    exact Finset.prod_eq_zero hγ (by
      rw [projNegM_X_of_not_negDeg hnot, zero_pow (Finsupp.mem_support_iff.mp hγ)])
theorem projNegM_comp_projNegM (d : ℕ) (ℓ : ℝ) :
    (projNegM d ℓ).comp (projNegM d ℓ) = projNegM d ℓ :=
  AlgHom.ext (projNegM_idem d ℓ)
theorem barSimInsertMRaw_def (d : ℕ) (ℓ : ℝ) (M : MultiIndexForest) (α : RawMultiIndex) :
    barSimInsertMRaw d ℓ M α = by
      classical
      exact if IsNegDegMultiForestOrEmpty d ℓ M then simInsertMRaw M α else 0 := by rfl
theorem deltaMMinus_def (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    deltaMMinus d ℓ β =
      1 ⊗ₜ[ℝ] MvPolynomial.X β + projNegM d ℓ (MvPolynomial.X β) ⊗ₜ[ℝ] 1 + deltaM d ℓ β := by
  rfl
theorem deltaMMinusAlg_def (d : ℕ) (ℓ : ℝ) :
    deltaMMinusAlg d ℓ = MvPolynomial.aeval (deltaMMinus d ℓ) := by rfl
theorem deltaMMinusUnproj_def (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    deltaMMinusUnproj d ℓ β =
      1 ⊗ₜ[ℝ] MvPolynomial.X β + MvPolynomial.X β ⊗ₜ[ℝ] 1 + deltaM d ℓ β := by rfl
theorem deltaMMinusUnprojAlg_def (d : ℕ) (ℓ : ℝ) :
    deltaMMinusUnprojAlg d ℓ = MvPolynomial.aeval (deltaMMinusUnproj d ℓ) := by rfl
theorem deltaMHatReduced_def (d : ℕ) (ℓ : ℝ) (β : MultiIndex) : deltaMHatReduced d ℓ β =
    Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (projNegM d ℓ)
      (deltaM d ℓ β) := by rfl
theorem deltaMHat_def (d : ℕ) (ℓ : ℝ) : deltaMHat d ℓ =
    (Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (projNegM d ℓ)).comp
      (deltaMMinusAlg d ℓ) := by rfl
theorem deltaMHat_apply (d : ℕ) (ℓ : ℝ) (x : MultiIndexForestAlg) : deltaMHat d ℓ x =
    Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (projNegM d ℓ)
      (deltaMMinusAlg d ℓ x) := by rfl
theorem deltaMMinus_eq_unproj_of_negDeg {d : ℕ} {ℓ : ℝ} {β : MultiIndex}
    (h : IsNegDegMultiIndex d ℓ β) : deltaMMinus d ℓ β = deltaMMinusUnproj d ℓ β := by
  rw [deltaMMinus_def, deltaMMinusUnproj_def, projNegM_X_of_negDeg h]
theorem projNegM_left_deltaM (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    Algebra.TensorProduct.map (projNegM d ℓ) (AlgHom.id ℝ MultiIndexForestAlg) (deltaM d ℓ β) =
      deltaM d ℓ β := by
  classical
  rw [deltaM_def, deltaMWhere_def, map_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [mem_deltaMSupportWhere] at hp
  have hor : IsNegDegMultiForestOrEmpty d ℓ p.1 :=
    (isNegDegMultiForestOrEmpty_iff d ℓ p.1).mpr ((isNegDegMultiForest_iff d ℓ p.1).mp hp.2.1).2
  rw [map_smul, Algebra.TensorProduct.map_tmul, AlgHom.id_apply, projNegM_monomial,
    ite_eq_left_iff.mpr fun hn ↦ absurd hor hn]
theorem projNegM_left_deltaMMinus (d : ℕ) (ℓ : ℝ) (β : MultiIndex) :
    Algebra.TensorProduct.map (projNegM d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)
        (deltaMMinus d ℓ β) = deltaMMinus d ℓ β := by
  rw [deltaMMinus_def, map_add, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply, AlgHom.id_apply, ← AlgHom.comp_apply,
    projNegM_comp_projNegM, projNegM_left_deltaM]
theorem projNegM_left_deltaMMinusAlg (d : ℕ) (ℓ : ℝ) :
    (Algebra.TensorProduct.map (projNegM d ℓ) (AlgHom.id ℝ MultiIndexForestAlg)).comp
        (deltaMMinusAlg d ℓ) = deltaMMinusAlg d ℓ :=
  MvPolynomial.algHom_ext fun β ↦ by simp [projNegM_left_deltaMMinus]
theorem antipodeMHat_apply (d : ℕ) (ℓ : ℝ) (x : MultiIndexForestAlg) :
    antipodeMHat d ℓ x = projNegM d ℓ (antipodeM d ℓ x) :=
  (AlgHom.congr_fun (projNegM_comp_antipodeM_eq_antipodeMHat d ℓ) x).symm
theorem antipodeM_comp_projNegM (d : ℕ) (ℓ : ℝ) :
    (antipodeM d ℓ).comp (projNegM d ℓ) = antipodeM d ℓ :=
  MvPolynomial.algHom_ext fun β ↦ by
    classical
    rw [AlgHom.comp_apply, projNegM_X]
    split_ifs with h
    · rfl
    · rw [map_zero, antipodeM_X_of_not_negDeg h]
theorem antipodeMHat_comp_projNegM (d : ℕ) (ℓ : ℝ) :
    (antipodeMHat d ℓ).comp (projNegM d ℓ) = antipodeMHat d ℓ := by
  rw [← projNegM_comp_antipodeM_eq_antipodeMHat, AlgHom.comp_assoc, antipodeM_comp_projNegM]
theorem projRuleRaw_def (R : Set ℕ) (p : MvPolynomial ℕ ℝ) :
    projRuleRaw R p = by
      classical
      exact ∑ γ ∈ p.support,
        if IsRuleMultiIndex R γ then MvPolynomial.monomial γ (p.coeff γ) else 0 := by rfl
theorem projRuleM_def (R : Set ℕ) :
    projRuleM R = MvPolynomial.aeval fun β ↦ by
      classical
      exact if IsRuleMultiIndex R β.1 then MvPolynomial.X β else 0 := by rfl
theorem insertMRawRule_def (R : Set ℕ) (β α : RawMultiIndex) :
    insertMRawRule R β α = by
      classical
      exact if IsRuleMultiIndex R α then projRuleRaw R (insertMRaw β α) else 0 := by rfl
theorem simInsertMRawRule_def (R : Set ℕ) (M : MultiIndexForest) (α : RawMultiIndex) :
    simInsertMRawRule R M α = by
      classical
      exact if IsRuleMultiIndex R α then projRuleRaw R (simInsertMRaw M α) else 0 := by rfl
theorem barSimInsertMRawRule_def (d : ℕ) (ℓ : ℝ) (R : Set ℕ) (M : MultiIndexForest)
    (α : RawMultiIndex) :
    barSimInsertMRawRule d ℓ R M α = by
      classical
      exact if IsRuleMultiIndex R α then projRuleRaw R (barSimInsertMRaw d ℓ M α) else 0 := by rfl
theorem deltaMRule_def (d : ℕ) (ℓ : ℝ) (R : Set ℕ) (β : MultiIndex) :
    deltaMRule d ℓ R β = by
      classical
      exact if IsRuleMultiIndex R β.1 then
        Algebra.TensorProduct.map (AlgHom.id ℝ MultiIndexForestAlg) (projRuleM R) (deltaM d ℓ β)
      else 0 := by rfl
theorem deltaMMinusRule_def (d : ℕ) (ℓ : ℝ) (R : Set ℕ) (β : MultiIndex) :
    deltaMMinusRule d ℓ R β = by
      classical
      exact if IsRuleMultiIndex R β.1 then
        1 ⊗ₜ[ℝ] MvPolynomial.X β + projNegM d ℓ (MvPolynomial.X β) ⊗ₜ[ℝ] 1 + deltaMRule d ℓ R β
      else 0 := by rfl
theorem deltaMMinusRuleAlg_def (d : ℕ) (ℓ : ℝ) (R : Set ℕ) :
    deltaMMinusRuleAlg d ℓ R = MvPolynomial.aeval (deltaMMinusRule d ℓ R) := by rfl

end

end Papers.arxiv_2501_08151
