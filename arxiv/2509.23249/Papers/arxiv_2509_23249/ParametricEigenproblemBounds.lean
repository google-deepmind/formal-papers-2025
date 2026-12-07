module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Fanaskov, Vladislav Trifonov,
   Alexander Rudikov, Ekaterina Muravleva, Ivan Oseledets, "Deep Learning for Subspace
   Regression", arXiv:2509.23249 (v4), https://arxiv.org/abs/2509.23249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_23249.ParametricEigenproblem
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Sym.Card
import Mathlib.Tactic

/-!
# Theorem 3 Parts 4 and 5: Fixed-`k` Upper Bound and Fixed-`D` Lower Bound

This module formalizes Parts 4 and 5 of Theorem 3 in `arXiv:2509.23249v4` (`subreg.tex`),
establishing `#_F(k, D) ≤ k D^{log_2 k}` and `#_G(k, D) ≥ k^{D - 1} / (D - 1)!` under
standard Lean axioms.

## Main declarations

* Part 4 (`subreg.tex:163`, Appendix D.3): `card_factorization_tuples_eq`,
  `card_factorization_tuples_le`, `divisorSum_le_mul_rpow_logb`, `theorem3_part4_upper_bound`.
* Strict-gap API: `IsStrictGapKSubset`, `isStrictGapKSubset_def`, `basePerturb_strictGap_of_gap`,
  `range_image_eq_of_isStrictGapKSubset`, `strictGapKSubset_finite`,
  `strictGapKSubset_ncard_le_countGk`.
* Part 5 (`subreg.tex:164`, Appendix D.4): `choose_le_strictGapKSubset_ncard`,
  `choose_le_countGk`, `theorem3_part5_lower_bound`.

## Source correspondence

- Section 2.3 (`subreg.tex:163-164`, Theorem 3 Parts 4–5) and Appendix D (`subreg.tex:630-716`).
- Part 6 lives in `ParametricEigenproblemAsymptotics.lean`; Parts 2–3 refutations live in
  `ParametricEigenproblemRefutations.lean` (logged in `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2509_23249

/-! ### 1. Theorem 3 Part 4: Prime Factorization Divisor Bound -/

private lemma natCard_natTuples_sum_eq (D a : ℕ) :
    Nat.card {g : Fin D → ℕ // ∑ j : Fin D, g j = a} = (D + a - 1).choose a := by
  let e : {g : Fin D → ℕ // ∑ j : Fin D, g j = a} ≃ Sym (Fin D) a :=
    { toFun := fun g ↦
        ⟨∑ j : Fin D, Multiset.replicate (g.1 j) j, by simp [Multiset.card_sum, g.2]⟩
      invFun := fun s ↦ ⟨fun j ↦ s.1.count j, by
        have hsum : ∑ j : Fin D, s.1.count j = s.1.card := by
          rw [← Multiset.toFinset_sum_count_eq s.1]
          exact (Finset.sum_subset (Finset.subset_univ _)
            fun j _ hj ↦ Multiset.count_eq_zero.mpr (by simpa using hj)).symm
        exact hsum.trans s.2⟩
      left_inv := fun g ↦ by ext j; simp [Multiset.count_sum', Multiset.count_replicate]
      right_inv := fun s ↦ by
        ext1; ext x; simp [Multiset.count_sum', Multiset.count_replicate] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Sym.card_sym_eq_choose, Fintype.card_fin]

/-- Exact stars-and-bars formula for `#{i : ModeIndex D | ∏ j, i_j = p}`, equal to
`∏ q ∈ p.primeFactors, choose (v_q(p) + D - 1) v_q(p)`. -/
theorem card_factorization_tuples_eq {D p : ℕ} (hp : 1 ≤ p) :
    ((eligibleModes p D).filter fun i ↦ (∏ j : Fin D, (i j : ℕ)) = p).card =
      ∏ q ∈ p.primeFactors, Nat.choose (p.factorization q + D - 1) (p.factorization q) := by
  have hp0 : p ≠ 0 := by omega
  let S := (eligibleModes p D).filter fun i ↦ (∏ j : Fin D, (i j : ℕ)) = p
  have hS_eq : S.card = Nat.card {i : ModeIndex D // (∏ j : Fin D, (i j : ℕ)) = p} := by
    rw [← Fintype.card_coe S, ← Nat.card_eq_fintype_card]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
    simp only [S, Finset.mem_filter, mem_eligibleModes_iff]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.le, h⟩⟩
  let e : {i : ModeIndex D // (∏ j : Fin D, (i j : ℕ)) = p} ≃
      ((q : p.primeFactors) → {g : Fin D → ℕ // ∑ j : Fin D, g j = p.factorization q.1}) :=
    { toFun := fun i q ↦ ⟨fun j ↦ (i.1 j : ℕ).factorization q.1, by
        have hprod := Nat.factorization_prod (fun j _ ↦ (i.1 j).ne_zero) (S := Finset.univ)
        rw [i.2] at hprod
        simpa [Finsupp.finsetSum_apply] using (congrArg (fun f : ℕ →₀ ℕ ↦ f q.1) hprod).symm⟩
      invFun := fun f ↦
        ⟨fun j ↦ ⟨∏ q : p.primeFactors, q.1 ^ (f q).1 j,
            Finset.prod_pos fun q _ ↦ pow_pos (Nat.prime_of_mem_primeFactors q.2).pos _⟩, by
          calc ∏ j : Fin D, ∏ q : p.primeFactors, q.1 ^ (f q).1 j
              = ∏ q : p.primeFactors, q.1 ^ (∑ j : Fin D, (f q).1 j) := by
                  rw [Finset.prod_comm]
                  exact Finset.prod_congr rfl fun q _ ↦ by rw [Finset.prod_pow_eq_pow_sum]
            _ = ∏ q ∈ p.primeFactors, q ^ p.factorization q := by
                  simp_rw [fun q : p.primeFactors ↦ (f q).2]
                  exact Finset.prod_coe_sort p.primeFactors (fun q ↦ q ^ p.factorization q)
            _ = p := by
                  rw [← Nat.support_factorization p]
                  exact Nat.prod_factorization_pow_eq_self hp0⟩
      left_inv := fun i ↦ by
        ext j; apply PNat.coe_inj.mp
        change (∏ q : p.primeFactors, q.1 ^ (i.1 j : ℕ).factorization q.1) = (i.1 j : ℕ)
        rw [Finset.prod_coe_sort p.primeFactors (fun q ↦ q ^ (i.1 j : ℕ).factorization q)]
        have hdvd : (i.1 j : ℕ) ∣ p :=
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)).trans (dvd_of_eq i.2)
        rw [← Finset.prod_subset (Nat.primeFactors_mono hdvd hp0)]
        · rw [← Nat.support_factorization (i.1 j : ℕ)]
          exact Nat.prod_factorization_pow_eq_self (i.1 j).ne_zero
        · intro q _ hqn; simp [Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])]
      right_inv := fun f ↦ by
        ext q j; change (∏ r : p.primeFactors, r.1 ^ (f r).1 j).factorization q.1 = (f q).1 j
        have hne : ∀ r ∈ (Finset.univ : Finset p.primeFactors), r.1 ^ (f r).1 j ≠ 0 :=
          fun r _ ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors r.2).ne_zero
        rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
        have hterm : ∀ r : p.primeFactors,
            (r.1 ^ (f r).1 j).factorization q.1 = if r = q then (f q).1 j else 0 := fun r ↦ by
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            (Nat.prime_of_mem_primeFactors r.2).factorization, Finsupp.single_apply]
          by_cases hrq : r = q
          · subst hrq; simp
          · have hval : r.1 ≠ q.1 := fun h ↦ hrq (Subtype.ext h); simp [hval, hrq]
        simp_rw [hterm]; simp }
  rw [hS_eq, Nat.card_congr e, Nat.card_pi]; simp_rw [natCard_natTuples_sum_eq]
  rw [← Finset.prod_coe_sort p.primeFactors
    (fun q ↦ Nat.choose (p.factorization q + D - 1) (p.factorization q))]
  exact Finset.prod_congr rfl fun q _ ↦ by rw [add_comm D (p.factorization q)]

private lemma choose_add_sub_one_le_pow {D : ℕ} (hD : 1 ≤ D) (a : ℕ) :
    Nat.choose (a + D - 1) a ≤ D ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hmul : (a + 1) * Nat.choose (a + 1 + D - 1) (a + 1) =
        (a + D) * Nat.choose (a + D - 1) a := by
      rw [show a + 1 + D - 1 = (a + D - 1) + 1 by omega, mul_comm, ← Nat.add_one_mul_choose_eq,
        show (a + D - 1) + 1 = a + D by omega, mul_comm]
    have hstep : (a + 1) * Nat.choose (a + 1 + D - 1) (a + 1) ≤ (a + 1) * D ^ (a + 1) :=
      calc (a + 1) * Nat.choose (a + 1 + D - 1) (a + 1)
          = (a + D) * Nat.choose (a + D - 1) a := hmul
        _ ≤ ((a + 1) * D) * D ^ a := Nat.mul_le_mul (by nlinarith) ih
        _ = (a + 1) * D ^ (a + 1) := by rw [pow_succ]; ring
    exact Nat.le_of_mul_le_mul_left hstep (Nat.succ_pos a)

/-- Prime-power upper bound `#{i : ModeIndex D | ∏ j, i_j = p} ≤ D ^ Ω(p)` for
`1 ≤ D` and `1 ≤ p`. -/
theorem card_factorization_tuples_le {D p : ℕ} (hD : 1 ≤ D) (hp : 1 ≤ p) :
    ((eligibleModes p D).filter fun i ↦ (∏ j : Fin D, (i j : ℕ)) = p).card ≤
      D ^ (ArithmeticFunction.cardFactors p) := by
  rw [card_factorization_tuples_eq hp]
  calc ∏ q ∈ p.primeFactors, Nat.choose (p.factorization q + D - 1) (p.factorization q)
      ≤ ∏ q ∈ p.primeFactors, D ^ (p.factorization q) :=
        Finset.prod_le_prod fun q _ ↦ choose_add_sub_one_le_pow hD _
    _ = D ^ (ArithmeticFunction.cardFactors p) := by
        rw [Finset.prod_pow_eq_pow_sum, ArithmeticFunction.cardFactors_eq_sum_factorization,
          Finsupp.sum, Nat.support_factorization]

private lemma two_pow_cardFactors_le {p : ℕ} (hp : 1 ≤ p) :
    2 ^ (ArithmeticFunction.cardFactors p) ≤ p := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    ← Finset.prod_pow_eq_pow_sum]
  calc ∏ q ∈ p.primeFactors, 2 ^ (p.factorization q)
      ≤ ∏ q ∈ p.primeFactors, q ^ (p.factorization q) :=
        Finset.prod_le_prod fun q hq ↦
          Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hq).two_le _
    _ = p := by
        rw [← Nat.support_factorization p]; exact Nat.prod_factorization_pow_eq_self (by omega)

/-- For all `1 ≤ D` and `1 ≤ k`, `D_D(k) ≤ k * D ^ (log_2 k)`. -/
theorem divisorSum_le_mul_rpow_logb {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) :
    (divisorSum D k : ℝ) ≤ (k : ℝ) * (D : ℝ) ^ Real.logb 2 k := by
  rw [divisorSum_def]
  have hmaps : ∀ i ∈ eligibleModes k D, (∏ j : Fin D, (i j : ℕ)) ∈ Finset.Icc 1 k := fun i hi ↦
    Finset.mem_Icc.mpr ⟨Finset.prod_pos fun j _ ↦ (i j).pos, mem_eligibleModes_iff.mp hi⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]; push_cast
  calc ∑ p ∈ Finset.Icc 1 k,
        (((eligibleModes k D).filter fun i ↦ (∏ j : Fin D, (i j : ℕ)) = p).card : ℝ)
      ≤ ∑ p ∈ Finset.Icc 1 k, ((D ^ ArithmeticFunction.cardFactors p : ℕ) : ℝ) :=
        Finset.sum_le_sum fun p hp ↦ by
          have hfilt : ((eligibleModes k D).filter fun i ↦ (∏ j : Fin D, (i j : ℕ)) = p) =
              ((eligibleModes p D).filter fun i ↦ (∏ j : Fin D, (i j : ℕ)) = p) := by
            ext i; simp only [Finset.mem_filter, mem_eligibleModes_iff]
            exact ⟨fun ⟨_, h⟩ ↦ ⟨h.le, h⟩, fun ⟨_, h⟩ ↦ ⟨h.le.trans (Finset.mem_Icc.mp hp).2, h⟩⟩
          rw [hfilt]; exact_mod_cast card_factorization_tuples_le hD (Finset.mem_Icc.mp hp).1
    _ ≤ ∑ _ ∈ Finset.Icc 1 k, (D : ℝ) ^ Real.logb 2 k :=
        Finset.sum_le_sum fun p hp ↦ by
          rw [Nat.cast_pow, ← Real.rpow_natCast]
          refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hD) ?_
          rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast hk),
            show (2 : ℝ) ^ (ArithmeticFunction.cardFactors p : ℝ) =
              ((2 ^ ArithmeticFunction.cardFactors p : ℕ) : ℝ) by
              rw [Real.rpow_natCast, Nat.cast_pow]; norm_num]
          exact_mod_cast (two_pow_cardFactors_le (Finset.mem_Icc.mp hp).1).trans
            (Finset.mem_Icc.mp hp).2
    _ = (k : ℝ) * (D : ℝ) ^ Real.logb 2 k := by simp [Finset.sum_const, Nat.card_Icc]

/-- Theorem 3 Part 4 (`subreg.tex:163`): `#_F(k, D) ≤ k D^{log_2 k}` for all `1 ≤ D, 1 ≤ k`
and every valid ordering selector `ord`. -/
theorem theorem3_part4_upper_bound {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k)
    {ord : (Fin D → ℝ) → ℕ → ModeIndex D} (hord : IsValidOrderingSelector D ord) :
    (countFk ord k : ℝ) ≤ (k : ℝ) * (D : ℝ) ^ Real.logb 2 k :=
  (by exact_mod_cast countFk_le_divisorSum hord hk :
    (countFk ord k : ℝ) ≤ (divisorSum D k : ℝ)).trans (divisorSum_le_mul_rpow_logb hD hk)

/-! ### 2. Theorem 3 Part 5: Fixed-`D` Lower Bound on `#_G(k, D)` -/

/-- A `k`-element finset `S` of mode indices is a strict-gap `k`-subset if some positive
coefficient vector `a` assigns injective lattice energies on `S` strictly below every mode
outside `S`. -/
def IsStrictGapKSubset (D k : ℕ) (S : Finset (ModeIndex D)) : Prop :=
  S.card = k ∧ ∃ a : Fin D → ℝ, IsPosCoeffs a ∧ Set.InjOn (latticeEnergy D a) S ∧
    ∀ i ∈ S, ∀ j ∉ S, latticeEnergy D a i < latticeEnergy D a j

/-- Definitional expansion of `IsStrictGapKSubset`. -/
theorem isStrictGapKSubset_def (D k : ℕ) (S : Finset (ModeIndex D)) :
    IsStrictGapKSubset D k S ↔
      S.card = k ∧ ∃ a : Fin D → ℝ, IsPosCoeffs a ∧ Set.InjOn (latticeEnergy D a) S ∧
        ∀ i ∈ S, ∀ j ∉ S, latticeEnergy D a i < latticeEnergy D a j := Iff.rfl

private lemma sq_sub_one_pos {r : ℕ} (hr : 2 ≤ r) : (0 : ℝ) < (r : ℝ) ^ 2 - 1 := by
  have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  nlinarith

private lemma finite_sublevel_latticeEnergy {D : ℕ} {a : Fin D → ℝ} (ha : IsPosCoeffs a)
    (M : ℝ) : {i : ModeIndex D | latticeEnergy D a i ≤ M}.Finite := by
  have ha' := (isPosCoeffs_def a).mp ha
  have hbound : ∀ j : Fin D, ∃ B : ℕ, ∀ i : ModeIndex D,
      latticeEnergy D a i ≤ M → (i j : ℕ) ≤ B := fun j ↦ by
    refine ⟨Nat.floor (Real.sqrt (max M 0 / a j)) + 1, fun i hi ↦ ?_⟩
    have hterm : a j * (i j : ℝ) ^ 2 ≤ latticeEnergy D a i := by
      rw [latticeEnergy_def]; exact Finset.single_le_sum (f := fun r ↦ a r * (i r : ℝ) ^ 2)
        (fun r _ ↦ mul_nonneg (ha' r).le (sq_nonneg _)) (Finset.mem_univ j)
    have hsq : (i j : ℝ) ^ 2 ≤ max M 0 / a j := by
      rw [le_div_iff₀ (ha' j)]; linarith [hterm.trans hi, le_max_left M 0]
    have hreal : (i j : ℝ) ≤ Real.sqrt (max M 0 / a j) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (i j : ℕ))]; exact Real.sqrt_le_sqrt hsq
    exact le_of_lt (by exact_mod_cast lt_of_le_of_lt hreal (Nat.lt_floor_add_one _))
  choose B hB using hbound
  let embed : {i : ModeIndex D | latticeEnergy D a i ≤ M} →
      (Fin D → Fin (Finset.univ.sup B + 1)) := fun i j ↦
    ⟨(i.1 j : ℕ), Nat.lt_succ_of_le (le_trans (hB j i.1 i.2) (Finset.le_sup (Finset.mem_univ j)))⟩
  exact @Set.toFinite _ _ (Finite.of_injective embed fun x y hxy ↦ by
    ext j; simpa [embed, PNat.coe_inj] using congrArg Fin.val (congrFun hxy j))

private lemma exists_gap_bound {D : ℕ} {S : Finset (ModeIndex D)} (hS : S.Nonempty)
    {a : Fin D → ℝ} (ha : IsPosCoeffs a)
    (hgap : ∀ i ∈ S, ∀ j ∉ S, latticeEnergy D a i < latticeEnergy D a j) :
    ∃ M E_next : ℝ, (∀ i ∈ S, latticeEnergy D a i ≤ M) ∧ M < E_next ∧
      (∀ j ∉ S, E_next ≤ latticeEnergy D a j) := by
  let M : ℝ := S.sup' hS (latticeEnergy D a)
  have hM : ∀ i ∈ S, latticeEnergy D a i ≤ M := fun i hi ↦ Finset.le_sup' (latticeEnergy D a) hi
  have hF_fin : {j : ModeIndex D | j ∉ S ∧ latticeEnergy D a j ≤ M + 1}.Finite :=
    (finite_sublevel_latticeEnergy ha (M + 1)).subset fun _ hj ↦ hj.2
  let F := hF_fin.toFinset
  by_cases hF : F.Nonempty
  · refine ⟨M, F.inf' hF (latticeEnergy D a), hM, ?_, fun j hj ↦ ?_⟩
    · obtain ⟨j₀, hj₀, hj₀_eq⟩ := Finset.exists_mem_eq_inf' hF (latticeEnergy D a)
      obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hS (latticeEnergy D a)
      rw [hj₀_eq]; simpa [M, hi₀_eq] using hgap i₀ hi₀ j₀ ((hF_fin.mem_toFinset).mp hj₀).1
    · by_cases hle : latticeEnergy D a j ≤ M + 1
      · exact Finset.inf'_le _ (hF_fin.mem_toFinset.mpr ⟨hj, hle⟩)
      · obtain ⟨j₀, hj₀⟩ := hF
        linarith [le_of_not_ge hle, Finset.inf'_le (latticeEnergy D a) hj₀,
          (hF_fin.mem_toFinset.mp hj₀).2]
  · refine ⟨M, M + 1, hM, by linarith, fun j hj ↦ ?_⟩
    by_contra hlt; exact hF ⟨j, hF_fin.mem_toFinset.mpr ⟨hj, (not_le.mp hlt).le⟩⟩

/-- Given a strict energy gap between a nonempty finite mode set `S` and its complement,
perturbing `a` via `exists_basePerturb_injOn` preserves the gap while making `latticeEnergy D a'`
injective on `S`. -/
theorem basePerturb_strictGap_of_gap {D : ℕ} {S : Finset (ModeIndex D)} (hS : S.Nonempty)
    {a : Fin D → ℝ} (ha : IsPosCoeffs a)
    (hgap : ∀ i ∈ S, ∀ j ∉ S, latticeEnergy D a i < latticeEnergy D a j) :
    ∃ a' : Fin D → ℝ, IsPosCoeffs a' ∧ Set.InjOn (latticeEnergy D a') S ∧
      ∀ i ∈ S, ∀ j ∉ S, latticeEnergy D a' i < latticeEnergy D a' j := by
  obtain ⟨M, E_next, hM, hlt, hE⟩ := exists_gap_bound hS ha hgap
  let B : ℕ := (S.sup fun i ↦ Finset.univ.sup fun r : Fin D ↦ (i r : ℕ) ^ 2) + 2
  let v : Fin D → ℝ := fun r ↦ (B : ℝ) ^ (r : ℕ)
  have hv_nn : ∀ i : ModeIndex D, 0 ≤ latticeEnergy D v i := fun i ↦ by
    rw [latticeEnergy_def]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (by positivity) (sq_nonneg _)
  let Smax : ℝ := S.sup' hS (latticeEnergy D v)
  have hSmax_nn : 0 ≤ Smax := let ⟨i₀, hi₀⟩ := hS; (hv_nn i₀).trans (Finset.le_sup' _ hi₀)
  let δ : ℝ := (E_next - M) / (Smax + 1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hlt) (by linarith)
  have hbd : ∀ i ∈ S, ∀ r : Fin D, (i r : ℕ) ^ 2 < B := fun i hi r ↦ by
    have h1 := Finset.le_sup (f := fun j : Fin D ↦ (i j : ℕ) ^ 2) (Finset.mem_univ r)
    have h2 := Finset.le_sup (f := fun u ↦ Finset.univ.sup fun j : Fin D ↦ (u j : ℕ) ^ 2) hi
    omega
  obtain ⟨t, ht_mem, ha', hinj, hlin⟩ := exists_basePerturb_injOn ha S (by omega) hbd hδ
  refine ⟨fun r ↦ a r + t * v r, ha', hinj, fun i hi j hj ↦ ?_⟩
  rw [hlin i, hlin j]
  have ht_bd : t * latticeEnergy D v i < E_next - M :=
    calc t * latticeEnergy D v i ≤ t * (Smax + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [Finset.le_sup' (latticeEnergy D v) hi])
            ht_mem.1.le
      _ < δ * (Smax + 1) := mul_lt_mul_of_pos_right ht_mem.2 (by linarith)
      _ = E_next - M := div_mul_cancel₀ _ (by linarith)
  linarith [hM i hi, hE j hj, mul_nonneg ht_mem.1.le (hv_nn j)]

private lemma exists_cut_finset (n : ℕ) (hn : 1 ≤ n) :
    ∀ (d : ℕ) (vals : Finset ℝ) (lo : ℝ),
      (∀ x ∈ vals, lo < x) → n ≤ vals.card → vals.card - n = d →
      ∃ C : ℝ, lo < C ∧ (vals.filter fun x ↦ C < x).card = n ∧ ∀ x ∈ vals, x ≠ C := by
  intro d; induction d with
  | zero =>
    intro vals lo hlo hcard hdiff
    have hne : vals.Nonempty := Finset.card_pos.mp (by omega); let m := vals.min' hne
    refine ⟨(lo + m) / 2, by linarith [hlo m (Finset.min'_mem vals hne)], ?_,
      fun x hx ↦ by linarith [Finset.min'_le vals x hx, hlo m (Finset.min'_mem vals hne)]⟩
    have hfilt : vals.filter (fun x ↦ (lo + m) / 2 < x) = vals := Finset.filter_true_of_mem
      fun x hx ↦ by linarith [Finset.min'_le vals x hx, hlo m (Finset.min'_mem vals hne)]
    rw [hfilt]; omega
  | succ d ih =>
    intro vals lo hlo hcard hdiff
    have hne : vals.Nonempty := Finset.card_pos.mp (by omega)
    let m := vals.min' hne; have hm_mem : m ∈ vals := Finset.min'_mem vals hne
    obtain ⟨C, hmC, hcnt, hneC⟩ := ih (vals.erase m) m
      (fun x hx ↦ lt_of_le_of_ne (Finset.min'_le vals x (Finset.mem_erase.mp hx).2)
        (Finset.mem_erase.mp hx).1.symm)
      (by rw [Finset.card_erase_of_mem hm_mem]; omega)
      (by rw [Finset.card_erase_of_mem hm_mem]; omega)
    refine ⟨C, lt_trans (hlo m hm_mem) hmC, ?_, fun x hx ↦ ?_⟩
    · have hfilt : vals.filter (fun x ↦ C < x) = (vals.erase m).filter (fun x ↦ C < x) := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hx, hCx⟩ ↦ ⟨⟨fun hxm ↦ by subst hxm; linarith, hx⟩, hCx⟩,
          fun ⟨⟨_, hx⟩, hCx⟩ ↦ ⟨hx, hCx⟩⟩
      rwa [hfilt]
    · by_cases hxm : x = m
      · subst hxm; linarith
      · exact hneC x (Finset.mem_erase.mpr ⟨hxm, hx⟩)

private lemma snoc_one_injective (D : ℕ) :
    Function.Injective (fun i : ModeIndex D ↦ Fin.snoc (α := fun _ ↦ ℕ+) i 1) :=
  fun _ _ h ↦ funext fun r ↦ PNat.coe_inj.mp (by
    have hr := congrFun h r.castSucc; simpa using congrArg PNat.val hr)

private lemma latticeEnergy_snoc {D : ℕ} (a : Fin D → ℝ) (C : ℝ) (i : ModeIndex D) (r : ℕ+) :
    latticeEnergy (D + 1) (Fin.snoc (α := fun _ ↦ ℝ) a C) (Fin.snoc (α := fun _ ↦ ℕ+) i r) =
      latticeEnergy D a i + C * (r : ℝ) ^ 2 := by
  simp only [latticeEnergy_def, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]

private lemma latticeEnergy_one_le {D : ℕ} {a : Fin D → ℝ} (ha : IsPosCoeffs a)
    (i : ModeIndex D) : latticeEnergy D a (fun _ ↦ 1) ≤ latticeEnergy D a i := by
  have ha' := (isPosCoeffs_def a).mp ha
  simp only [latticeEnergy_def, PNat.val_ofNat, Nat.cast_one, one_pow]
  refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ (ha' r).le
  have : (1 : ℝ) ≤ ((i r : ℕ) : ℝ) := by exact_mod_cast (i r).pos
  nlinarith

private lemma one_mem_of_isStrictGapKSubset {D k : ℕ} (hk : 1 ≤ k) {S : Finset (ModeIndex D)}
    (hS : IsStrictGapKSubset D k S) : (fun _ : Fin D ↦ (1 : ℕ+)) ∈ S := by
  by_contra hnot; rcases hS with ⟨hcard, a, ha, _, hgap⟩
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  linarith [latticeEnergy_one_le ha i₀, hgap i₀ hi₀ (fun _ ↦ 1) hnot]

private lemma exists_lift_strictGapKSubset_eq {D k : ℕ} (hk : 1 ≤ k)
    {S₀ : Finset (ModeIndex D)} (hS₀ : IsStrictGapKSubset D k S₀) :
    ∃ S : Finset (ModeIndex (D + 1)), IsStrictGapKSubset (D + 1) k S ∧
      ∀ i : ModeIndex D, Fin.snoc (α := fun _ ↦ ℕ+) i 1 ∈ S ↔ i ∈ S₀ := by
  rcases hS₀ with ⟨hcard₀, a₀, ha₀, hinj₀, hgap₀⟩
  obtain ⟨M₀, E_next, hM₀, hlt₀, hE₀⟩ :=
    exists_gap_bound (Finset.card_pos.mp (by omega)) ha₀ hgap₀
  let oneD : ModeIndex D := fun _ ↦ 1
  have honeD_mem : oneD ∈ S₀ := one_mem_of_isStrictGapKSubset hk ⟨hcard₀, a₀, ha₀, hinj₀, hgap₀⟩
  have ha₀' := (isPosCoeffs_def a₀).mp ha₀
  let C : ℝ := E_next - latticeEnergy D a₀ oneD + 1
  have hC : 0 < C := by linarith [hM₀ oneD honeD_mem]
  let S : Finset (ModeIndex (D + 1)) := S₀.image fun i ↦ Fin.snoc (α := fun _ ↦ ℕ+) i 1
  have hmemS : ∀ i : ModeIndex D, Fin.snoc (α := fun _ ↦ ℕ+) i 1 ∈ S ↔ i ∈ S₀ := fun i ↦ by
    simp [S, (snoc_one_injective D).eq_iff]
  have ha' : IsPosCoeffs (Fin.snoc (α := fun _ ↦ ℝ) a₀ C) := (isPosCoeffs_def _).mpr fun j ↦ by
    induction j using Fin.lastCases with | last => simpa using hC | cast r => simpa using ha₀' r
  have hgapS : ∀ x ∈ S, ∀ y ∉ S,
      latticeEnergy (D + 1) (Fin.snoc (α := fun _ ↦ ℝ) a₀ C) x <
        latticeEnergy (D + 1) (Fin.snoc (α := fun _ ↦ ℝ) a₀ C) y := fun x hx y hy ↦ by
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    have hdecom : y = Fin.snoc (α := fun _ ↦ ℕ+) (Fin.init y) (y (Fin.last D)) :=
      (Fin.snoc_init_self y).symm
    conv_rhs => rw [hdecom]
    rw [latticeEnergy_snoc, latticeEnergy_snoc]
    by_cases hy1 : y (Fin.last D) = 1
    · have hy_not : Fin.init y ∉ S₀ := fun hmem ↦
        hy ((hy1 ▸ hdecom) ▸ Finset.mem_image.mpr ⟨Fin.init y, hmem, rfl⟩)
      rw [hy1]; simp only [PNat.val_ofNat, Nat.cast_one, one_pow, mul_one]
      linarith [hM₀ i hi, hE₀ (Fin.init y) hy_not]
    · have hr2 : (2 : ℝ) ≤ ((y (Fin.last D) : ℕ) : ℝ) := by
        have := (y (Fin.last D)).pos
        have : (y (Fin.last D) : ℕ) ≠ 1 := fun h ↦ hy1 (PNat.coe_inj.mp h)
        exact_mod_cast (by omega : 2 ≤ (y (Fin.last D) : ℕ))
      have hsq : (4 : ℝ) ≤ ((y (Fin.last D) : ℕ) : ℝ) ^ 2 := by nlinarith
      have h4 : 4 * C ≤ C * ((y (Fin.last D) : ℕ) : ℝ) ^ 2 := by nlinarith
      simp only [PNat.val_ofNat, Nat.cast_one, one_pow, mul_one]
      nlinarith [latticeEnergy_one_le ha₀ (Fin.init y), hM₀ i hi, hM₀ oneD honeD_mem]
  obtain ⟨a'', ha'', hinj'', hgap''⟩ := basePerturb_strictGap_of_gap
    ⟨Fin.snoc (α := fun _ ↦ ℕ+) oneD 1, (hmemS oneD).mpr honeD_mem⟩ ha' hgapS
  exact ⟨S, ⟨by rw [Finset.card_image_of_injective _ (snoc_one_injective D), hcard₀],
    a'', ha'', hinj'', hgap''⟩, hmemS⟩

private lemma exists_cut_tailP {D k m : ℕ} (hmk : m < k) {S₀ : Finset (ModeIndex D)}
    {a₀ : Fin D → ℝ} (hinj₀ : Set.InjOn (latticeEnergy D a₀) S₀)
    (honeD_mem : (fun _ : Fin D ↦ (1 : ℕ+)) ∈ S₀)
    {M₀ E_next : ℝ} (hM₀ : ∀ i ∈ S₀, latticeEnergy D a₀ i ≤ M₀) (hlt₀ : M₀ < E_next) :
    ∃ (C_lo T₀ C : ℝ) (N : ℕ) (tailP : Finset (ModeIndex D × ℕ)),
      T₀ ∈ Set.Ioo M₀ E_next ∧ 0 < C_lo ∧ C_lo < C ∧
      Nat.ceil (Real.sqrt ((E_next - latticeEnergy D a₀ (fun _ ↦ 1)) / C_lo + 1)) + 2 ≤ N ∧
      tailP ⊆ S₀ ×ˢ Finset.Icc 2 N ∧ tailP.card = k - m ∧
      (∀ p ∈ tailP, C < (T₀ - latticeEnergy D a₀ p.1) / ((p.2 : ℝ) ^ 2 - 1)) ∧
      (∀ p ∈ S₀ ×ˢ Finset.Icc 2 N, p ∉ tailP →
        (T₀ - latticeEnergy D a₀ p.1) / ((p.2 : ℝ) ^ 2 - 1) < C) := by
  let oneD : ModeIndex D := fun _ ↦ 1; let E_min := latticeEnergy D a₀ oneD
  let mid : ℝ := (M₀ + E_next) / 2
  let C_lo : ℝ := (mid - E_min) / (((k - m + 1 : ℕ) : ℝ) ^ 2)
  let N : ℕ := max (k - m + 2) (Nat.ceil (Real.sqrt ((E_next - E_min) / C_lo + 1)) + 2)
  let P := S₀ ×ˢ Finset.Icc 2 N
  have hmid1 : M₀ < mid := by dsimp [mid]; linarith
  have hmid2 : mid < E_next := by dsimp [mid]; linarith
  have hC_lo : 0 < C_lo :=
    div_pos (by linarith [hM₀ oneD honeD_mem]) (by positivity)
  let badT0 : Finset ℝ := (P ×ˢ P).image fun q ↦
    ((((q.2.2 : ℕ) : ℝ) ^ 2 - 1) * latticeEnergy D a₀ q.1.1 -
      (((q.1.2 : ℕ) : ℝ) ^ 2 - 1) * latticeEnergy D a₀ q.2.1) /
      (((q.2.2 : ℕ) : ℝ) ^ 2 - ((q.1.2 : ℕ) : ℝ) ^ 2)
  obtain ⟨T₀, hT₀_mem, hT₀_not⟩ := ((Set.Ioo_infinite hmid2).sdiff badT0.finite_toSet).nonempty
  let c : ModeIndex D × ℕ → ℝ := fun p ↦ (T₀ - latticeEnergy D a₀ p.1) / ((p.2 : ℝ) ^ 2 - 1)
  have hc_inj : Set.InjOn c P := by
    rintro ⟨i₁, r₁⟩ h1 ⟨i₂, r₂⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc] at h1 h2
    by_cases hr : r₁ = r₂
    · subst hr; dsimp [c] at heq
      exact Prod.ext (hinj₀ h1.1 h2.1 (by
        linarith [(div_left_inj₀ (sq_sub_one_pos h1.2.1).ne').mp heq])) rfl
    · exfalso
      have hdiff_ne : (r₂ : ℝ) ^ 2 - (r₁ : ℝ) ^ 2 ≠ 0 := by
        have : (2 : ℝ) ≤ r₁ := by exact_mod_cast h1.2.1
        have : (2 : ℝ) ≤ r₂ := by exact_mod_cast h2.2.1
        have : ((r₂ : ℝ) - r₁) * ((r₂ : ℝ) + r₁) ≠ 0 :=
          mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast Ne.symm hr)) (by linarith)
        intro h0; apply this; linarith
      dsimp [c] at heq
      rw [div_eq_div_iff (sq_sub_one_pos h1.2.1).ne' (sq_sub_one_pos h2.2.1).ne'] at heq
      have hT₀_eq : T₀ = ((((r₂ : ℕ) : ℝ) ^ 2 - 1) * latticeEnergy D a₀ i₁ -
          (((r₁ : ℕ) : ℝ) ^ 2 - 1) * latticeEnergy D a₀ i₂) /
          (((r₂ : ℕ) : ℝ) ^ 2 - ((r₁ : ℕ) : ℝ) ^ 2) := by field_simp [hdiff_ne]; linarith
      exact hT₀_not (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨((i₁, r₁), (i₂, r₂)),
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h1.1, Finset.mem_Icc.mpr h1.2⟩,
          Finset.mem_product.mpr ⟨h2.1, Finset.mem_Icc.mpr h2.2⟩⟩, hT₀_eq.symm⟩))
  let L := P.filter fun p ↦ C_lo < c p
  have hL_card : k - m ≤ L.card := by
    let Rsub := (Finset.Icc 2 (k - m + 1)).image fun r ↦ (oneD, r)
    have hsub : Rsub ⊆ L := by
      intro p hp; rcases Finset.mem_image.mp hp with ⟨r, hr, rfl⟩; rw [Finset.mem_Icc] at hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨honeD_mem,
        Finset.mem_Icc.mpr ⟨hr.1, hr.2.trans (le_trans (by omega) (le_max_left _ _))⟩⟩, ?_⟩
      dsimp [c]; rw [lt_div_iff₀ (sq_sub_one_pos hr.1)]
      have hr_le : (r : ℝ) ^ 2 - 1 < ((k - m + 1 : ℕ) : ℝ) ^ 2 := by
        have : (r : ℝ) ≤ ((k - m + 1 : ℕ) : ℝ) := by exact_mod_cast hr.2
        nlinarith [show (0 : ℝ) ≤ r by positivity]
      calc C_lo * ((r : ℝ) ^ 2 - 1) < C_lo * ((k - m + 1 : ℕ) : ℝ) ^ 2 :=
            mul_lt_mul_of_pos_left hr_le hC_lo
        _ < T₀ - E_min := by rw [div_mul_cancel₀ _ (by positivity)]; linarith [hT₀_mem.1]
    have hRcard : Rsub.card = k - m := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2), Nat.card_Icc]
      omega
    exact hRcard ▸ Finset.card_le_card hsub
  let vals := L.image c
  have hvals_card : k - m ≤ vals.card := by
    rwa [Finset.card_image_of_injOn
      (hc_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _)))]
  obtain ⟨C, hC_gt, hC_card, hC_ne⟩ := exists_cut_finset (k - m) (by omega) (vals.card - (k - m))
    vals C_lo (fun x hx ↦ by
      rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩; exact (Finset.mem_filter.mp hp).2)
    hvals_card rfl
  let tailP := L.filter fun p ↦ C < c p
  have htailP_card : tailP.card = k - m := by
    have hfilt : tailP.image c = vals.filter (fun x ↦ C < x) := by
      ext x; simp only [Finset.mem_image, Finset.mem_filter, tailP, vals]
      exact ⟨fun ⟨p, ⟨h1, h2⟩, h3⟩ ↦ ⟨⟨p, h1, h3⟩, h3 ▸ h2⟩,
        fun ⟨⟨p, h1, h2⟩, h3⟩ ↦ ⟨p, ⟨h1, h2.symm ▸ h3⟩, h2⟩⟩
    rw [← Finset.card_image_of_injOn (hc_inj.mono (Finset.coe_subset.mpr
      ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))), hfilt, hC_card]
  refine ⟨C_lo, T₀, C, N, tailP, ⟨hmid1.trans hT₀_mem.1, hT₀_mem.2⟩, hC_lo, hC_gt,
    le_max_right _ _, (Finset.filter_subset _ _).trans (Finset.filter_subset _ _), htailP_card,
    fun p hp ↦ (Finset.mem_filter.mp hp).2, fun p hpP hpnot ↦ ?_⟩
  have hle : c p ≤ C := by
    by_contra hlt; have hlt' := lt_of_not_ge hlt
    exact hpnot (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpP, hC_gt.trans hlt'⟩, hlt'⟩)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  by_cases hpL : p ∈ L
  · exact hC_ne _ (Finset.mem_image.mpr ⟨p, hpL, rfl⟩) heq
  · have : c p ≤ C_lo := not_lt.mp fun h ↦ hpL (Finset.mem_filter.mpr ⟨hpP, h⟩); linarith

private lemma exists_lift_strictGapKSubset_lt {D k m : ℕ} (hm1 : 1 ≤ m) (hmk : m < k)
    {S₀ : Finset (ModeIndex D)} (hS₀ : IsStrictGapKSubset D m S₀) :
    ∃ S : Finset (ModeIndex (D + 1)), IsStrictGapKSubset (D + 1) k S ∧
      ∀ i : ModeIndex D, Fin.snoc (α := fun _ ↦ ℕ+) i 1 ∈ S ↔ i ∈ S₀ := by
  rcases hS₀ with ⟨hcard₀, a₀, ha₀, hinj₀, hgap₀⟩
  obtain ⟨M₀, E_next, hM₀, hlt₀, hE₀⟩ :=
    exists_gap_bound (Finset.card_pos.mp (by omega)) ha₀ hgap₀
  let oneD : ModeIndex D := fun _ ↦ 1
  have honeD_mem : oneD ∈ S₀ := one_mem_of_isStrictGapKSubset hm1 ⟨hcard₀, a₀, ha₀, hinj₀, hgap₀⟩
  have ha₀' := (isPosCoeffs_def a₀).mp ha₀
  obtain ⟨C_lo, T₀, C, N, tailP, hT₀_mem, hC_lo, hC_gt, hN_ge,
      htailP_sub, htailP_card, htail_gt, hP_lt⟩ :=
    exists_cut_tailP hmk hinj₀ honeD_mem hM₀ hlt₀
  let toMode : ModeIndex D × ℕ → ModeIndex (D + 1) :=
    fun p ↦ Fin.snoc (α := fun _ ↦ ℕ+) p.1 p.2.toPNat'
  have htail_mem : ∀ p ∈ tailP, p.1 ∈ S₀ ∧ 2 ≤ p.2 ∧ p.2 ≤ N := fun p hp ↦ by
    have := Finset.mem_product.mp (htailP_sub hp); exact ⟨this.1, Finset.mem_Icc.mp this.2⟩
  have htoMode_inj : Set.InjOn toMode tailP := by
    rintro ⟨i₁, r₁⟩ h1 ⟨i₂, r₂⟩ h2 heq
    have hlast : r₁ = r₂ := by
      have hl := congrArg PNat.val (congrFun heq (Fin.last D))
      have hr1 : 0 < r₁ := by have := (htail_mem _ h1).2.1; omega
      have hr2 : 0 < r₂ := by have := (htail_mem _ h2).2.1; omega
      simp only [toMode, Fin.snoc_last, Nat.toPNat'_coe, hr1, hr2, ↓reduceIte] at hl; exact hl
    exact Prod.ext (by ext j; simpa [toMode] using congrArg PNat.val (congrFun heq j.castSucc))
      hlast
  let S : Finset (ModeIndex (D + 1)) :=
    (S₀.image fun i ↦ Fin.snoc (α := fun _ ↦ ℕ+) i 1) ∪ tailP.image toMode
  have hdisj : Disjoint (S₀.image fun i ↦ Fin.snoc (α := fun _ ↦ ℕ+) i 1) (tailP.image toMode) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ by
      rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hx2 with ⟨⟨j, r⟩, hp, hEq⟩
      have hl := congrArg PNat.val (congrFun hEq (Fin.last D))
      simp only [Fin.snoc_last, PNat.val_ofNat, toMode, Nat.toPNat'_coe] at hl
      have := (htail_mem _ hp).2.1; split_ifs at hl <;> omega
  have hmemS : ∀ i : ModeIndex D, Fin.snoc (α := fun _ ↦ ℕ+) i 1 ∈ S ↔ i ∈ S₀ := fun i ↦ by
    refine ⟨fun h ↦ ?_, fun hi ↦ Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)⟩
    rcases Finset.mem_union.mp h with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨j, hj, hEq⟩; exact (snoc_one_injective D) hEq ▸ hj
    · rcases Finset.mem_image.mp h2 with ⟨⟨j, r⟩, hp, hEq⟩
      have hl := congrArg PNat.val (congrFun hEq (Fin.last D))
      simp only [toMode, Fin.snoc_last, PNat.val_ofNat, Nat.toPNat'_coe] at hl
      have := (htail_mem _ hp).2.1; split_ifs at hl <;> omega
  have hS_card : S.card = k := by
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (snoc_one_injective D),
      Finset.card_image_of_injOn htoMode_inj, hcard₀, htailP_card]; omega
  have ha' : IsPosCoeffs (Fin.snoc (α := fun _ ↦ ℝ) a₀ C) := (isPosCoeffs_def _).mpr fun j ↦ by
    induction j using Fin.lastCases with
    | last => simpa using lt_trans hC_lo hC_gt | cast r => simpa using ha₀' r
  have hgapS : ∀ x ∈ S, ∀ y ∉ S,
      latticeEnergy (D + 1) (Fin.snoc (α := fun _ ↦ ℝ) a₀ C) x <
        latticeEnergy (D + 1) (Fin.snoc (α := fun _ ↦ ℝ) a₀ C) y := fun x hx y hy ↦ by
    have hlt_S : latticeEnergy (D + 1) (Fin.snoc (α := fun _ ↦ ℝ) a₀ C) x < T₀ + C := by
      rcases Finset.mem_union.mp hx with hx1 | hx2
      · rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
        rw [latticeEnergy_snoc]; simp only [PNat.val_ofNat, Nat.cast_one, one_pow, mul_one]
        linarith [hM₀ i hi, hT₀_mem.1]
      · rcases Finset.mem_image.mp hx2 with ⟨⟨i, r⟩, hp, rfl⟩
        have hCp := htail_gt _ hp; dsimp [toMode]; rw [latticeEnergy_snoc]
        have hr0 : 0 < r := by have := (htail_mem _ hp).2.1; omega
        simp only [Nat.toPNat'_coe, hr0, ↓reduceIte]
        rw [lt_div_iff₀ (sq_sub_one_pos (htail_mem _ hp).2.1)] at hCp; linarith
    have hgt_S : T₀ + C < latticeEnergy (D + 1) (Fin.snoc (α := fun _ ↦ ℝ) a₀ C) y := by
      have hdecom : y = Fin.snoc (α := fun _ ↦ ℕ+) (Fin.init y) (y (Fin.last D)) :=
        (Fin.snoc_init_self y).symm
      conv_rhs => rw [hdecom]
      rw [latticeEnergy_snoc]
      by_cases hj : Fin.init y ∈ S₀
      · by_cases hy1 : y (Fin.last D) = 1
        · exact absurd ((hy1 ▸ hdecom) ▸ (hmemS (Fin.init y)).mpr hj) hy
        · let r : ℕ := (y (Fin.last D) : ℕ)
          have hr2 : 2 ≤ r := by
            have := (y (Fin.last D)).pos; have : r ≠ 1 := fun h ↦ hy1 (PNat.coe_inj.mp h); omega
          have hc_lt : (T₀ - latticeEnergy D a₀ (Fin.init y)) / ((r : ℝ) ^ 2 - 1) < C := by
            by_cases hrN : r ≤ N
            · refine hP_lt (Fin.init y, r)
                (Finset.mem_product.mpr ⟨hj, Finset.mem_Icc.mpr ⟨hr2, hrN⟩⟩) fun hp ↦ ?_
              apply hy (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(Fin.init y, r), hp, ?_⟩))
              ext q; induction q using Fin.lastCases with
              | last =>
                apply PNat.coe_inj.mp
                simp only [toMode, Fin.snoc_last, Nat.toPNat'_coe, (by omega : 0 < r), ↓reduceIte]
                rfl
              | cast j => simp [toMode, Fin.init_def]
            · have hE_diff : 0 < E_next - latticeEnergy D a₀ oneD := by
                linarith [hM₀ oneD honeD_mem, hlt₀]
              let s := Real.sqrt ((E_next - latticeEnergy D a₀ oneD) / C_lo + 1)
              have hs_lt : s < (r : ℝ) := by
                have h1 : (Nat.ceil s : ℝ) + 2 ≤ r := by
                  exact_mod_cast hN_ge.trans (Nat.lt_of_not_ge hrN).le
                linarith [Nat.le_ceil s]
              have hsq : (E_next - latticeEnergy D a₀ oneD) / C_lo + 1 < (r : ℝ) ^ 2 := by
                have h0 : 0 ≤ s := Real.sqrt_nonneg _
                have hsq_eq : s ^ 2 = (E_next - latticeEnergy D a₀ oneD) / C_lo + 1 :=
                  Real.sq_sqrt (by positivity)
                nlinarith
              have hdiv : (T₀ - latticeEnergy D a₀ (Fin.init y)) / ((r : ℝ) ^ 2 - 1) < C_lo := by
                rw [div_lt_iff₀ (sq_sub_one_pos hr2)]
                have hprod := mul_lt_mul_of_pos_left (by linarith :
                  (E_next - latticeEnergy D a₀ oneD) / C_lo < (r : ℝ) ^ 2 - 1) hC_lo
                rw [mul_div_cancel₀ _ hC_lo.ne'] at hprod
                linarith [hT₀_mem.2, latticeEnergy_one_le ha₀ (Fin.init y)]
              exact lt_trans hdiv hC_gt
          rw [div_lt_iff₀ (sq_sub_one_pos hr2)] at hc_lt
          change T₀ + C < latticeEnergy D a₀ (Fin.init y) + C * (r : ℝ) ^ 2; linarith
      · have hr1 : (1 : ℝ) ≤ ((y (Fin.last D) : ℕ) : ℝ) := by exact_mod_cast (y (Fin.last D)).pos
        have hsq1 : (1 : ℝ) ≤ ((y (Fin.last D) : ℕ) : ℝ) ^ 2 := by nlinarith
        have hC_le : C ≤ C * ((y (Fin.last D) : ℕ) : ℝ) ^ 2 :=
          le_mul_of_one_le_right (lt_trans hC_lo hC_gt).le hsq1
        linarith [hE₀ (Fin.init y) hj, hT₀_mem.2]
    exact lt_trans hlt_S hgt_S
  obtain ⟨a'', ha'', hinj'', hgap''⟩ :=
    basePerturb_strictGap_of_gap (Finset.card_pos.mp (by omega : 0 < S.card)) ha' hgapS
  exact ⟨S, ⟨hS_card, a'', ha'', hinj'', hgap''⟩, hmemS⟩

private lemma exists_lift_strictGapKSubset {D k m : ℕ} (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hmk : m ≤ k)
    {S₀ : Finset (ModeIndex D)} (hS₀ : IsStrictGapKSubset D m S₀) :
    ∃ S : Finset (ModeIndex (D + 1)), IsStrictGapKSubset (D + 1) k S ∧
      ∀ i : ModeIndex D, Fin.snoc (α := fun _ ↦ ℕ+) i 1 ∈ S ↔ i ∈ S₀ := by
  by_cases hmk_eq : m = k
  · subst hmk_eq; exact exists_lift_strictGapKSubset_eq hk hS₀
  · exact exists_lift_strictGapKSubset_lt hm1 (lt_of_le_of_ne hmk hmk_eq) hS₀

/-- Under any eigenvalue-valid ordering `σ` for `a`, a `k`-element mode set `S` separated by a
strict energy gap from its complement equals `(Finset.range k).image σ`. -/
theorem range_image_eq_of_isStrictGapKSubset {D k : ℕ} {S : Finset (ModeIndex D)}
    (hcard : S.card = k) {a : Fin D → ℝ}
    (hgap : ∀ i ∈ S, ∀ j ∉ S, latticeEnergy D a i < latticeEnergy D a j)
    {σ : ℕ → ModeIndex D} (hσ : IsEigenOrdering D a σ) :
    (Finset.range k).image σ = S := by
  have hσ' := (isEigenOrdering_def D a σ).mp hσ
  have hsub : (Finset.range k).image σ ⊆ S := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩; rw [Finset.mem_range] at hm
    by_contra hnot; let e : ℕ ≃ ModeIndex D := Equiv.ofBijective σ hσ'.1
    have himg : S.image e.symm ⊆ Finset.range m := fun n hn ↦ by
      rcases Finset.mem_image.mp hn with ⟨i, hi, rfl⟩; rw [Finset.mem_range]
      have hσ_eq : σ (e.symm i) = i := e.apply_symm_apply i
      have hlt : eigenEnergy D a (σ (e.symm i)) < eigenEnergy D a (σ m) := by
        rw [hσ_eq, eigenEnergy_lt_iff_latticeEnergy_lt]; exact hgap i hi (σ m) hnot
      by_contra hge; exact (not_le_of_gt hlt) (hσ'.2 (not_lt.mp hge))
    have hcard_le : S.card ≤ m := by
      rw [← Finset.card_image_of_injective S e.symm.injective]
      exact (Finset.card_le_card himg).trans (Finset.card_range m).le
    omega
  refine Finset.eq_of_subset_of_card_le hsub ?_
  rw [Finset.card_image_of_injective _ hσ'.1.injective, Finset.card_range, hcard]

/-- For `1 ≤ D`, the set of strict-gap `k`-subsets of `ModeIndex D` is finite. -/
theorem strictGapKSubset_finite (D k : ℕ) (hD : 1 ≤ D) :
    {S : Finset (ModeIndex D) | IsStrictGapKSubset D k S}.Finite := by
  refine (eligibleModes k D).powerset.finite_toSet.subset fun S hS ↦ ?_
  rcases hS with ⟨hcard, a, ha, _, hgap⟩; rw [Finset.mem_coe, Finset.mem_powerset]
  have hσ := (isValidOrderingSelector_def D (canonicalEigenOrder D hD)).mp
    (isValidOrderingSelector_canonicalEigenOrder D hD) a ha
  rw [← range_image_eq_of_isStrictGapKSubset hcard hgap hσ]
  intro i hi; rcases Finset.mem_image.mp hi with ⟨m, hm, rfl⟩
  exact prod_le_of_pos_le ha hσ (Finset.mem_range.mp hm)

private lemma sum_Icc_choose (D k : ℕ) (hD : 1 ≤ D) (hk : 1 ≤ k) :
    ∑ m ∈ Finset.Icc 1 k, Nat.choose (m + D - 2) (D - 1) = Nat.choose (k + D - 1) D := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, show 1 + D - 2 = D - 1 by omega,
      show 1 + D - 1 = D by omega, Nat.choose_self, Nat.choose_self]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    have hd : D - 1 + 1 = D := by omega
    rw [show k + 1 + D - 2 = k + D - 1 by omega, show k + 1 + D - 1 = (k + D - 1) + 1 by omega]
    conv_rhs => rw [← hd, Nat.choose_succ_succ', hd]
    omega

/-- There exist at least `Nat.choose (k + D - 2) (D - 1)` strict-gap `k`-subsets in dimension
`D` for all `1 ≤ D` and `1 ≤ k`. -/
theorem choose_le_strictGapKSubset_ncard {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k) :
    Nat.choose (k + D - 2) (D - 1) ≤
      {S : Finset (ModeIndex D) | IsStrictGapKSubset D k S}.ncard := by
  induction D, hD using Nat.le_induction generalizing k with
  | base =>
    rw [show Nat.choose (k + 1 - 2) (1 - 1) = 1 by simp]
    let f₁ : ℕ → ModeIndex 1 := fun r _ ↦ (r + 1).toPNat'
    let S : Finset (ModeIndex 1) := (Finset.range k).image f₁
    have hinj_r : Function.Injective f₁ := fun _ _ h ↦ by
      simpa [f₁] using congrArg PNat.val (congrFun h 0)
    have hS : IsStrictGapKSubset 1 k S := by
      refine ⟨by dsimp only [S]; rw [Finset.card_image_of_injective _ hinj_r, Finset.card_range],
        fun _ ↦ 1, (isPosCoeffs_def _).mpr fun _ ↦ zero_lt_one, ?_, ?_⟩
      · intro i₁ _ i₂ _ heq
        simp only [latticeEnergy_def, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, one_mul] at heq
        ext j; rw [Subsingleton.elim j 0]; apply PNat.coe_inj.mp
        have h2 : (i₁ 0 : ℕ) ^ 2 = (i₂ 0 : ℕ) ^ 2 := by exact_mod_cast heq
        nlinarith
      · intro i hi j hj; rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
        have hr_lt : r + 1 ≤ k := Nat.succ_le_of_lt (Finset.mem_range.mp hr)
        have hjp : 0 < (j 0 : ℕ) := (j 0).pos
        have hj_gt : k < (j 0 : ℕ) := by
          by_contra hle; apply hj
          refine Finset.mem_image.mpr ⟨(j 0 : ℕ) - 1, Finset.mem_range.mpr (by omega), ?_⟩
          ext q; rw [Subsingleton.elim q 0]; apply PNat.coe_inj.mp
          simp only [f₁, Nat.toPNat'_coe, (by omega : 0 < (j 0 : ℕ) - 1 + 1), ↓reduceIte]; omega
        rw [latticeEnergy_def, latticeEnergy_def, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Finset.sum_singleton, one_mul, one_mul]
        have hlt_real : ((f₁ r 0 : ℕ) : ℝ) < ((j 0 : ℕ) : ℝ) := by
          simp only [f₁, Nat.toPNat'_coe, Nat.succ_pos r, ↓reduceIte]
          exact_mod_cast lt_of_le_of_lt hr_lt hj_gt
        nlinarith [show (0 : ℝ) ≤ ((f₁ r 0 : ℕ) : ℝ) by positivity]
    exact (Set.ncard_pos (strictGapKSubset_finite 1 k le_rfl)).mpr ⟨S, hS⟩
  | succ D hD ih =>
    let liftProp := fun (m : Finset.Icc 1 k)
        (S₀ : {S₀ : Finset (ModeIndex D) | IsStrictGapKSubset D m.1 S₀}) ↦
      exists_lift_strictGapKSubset hk (Finset.mem_Icc.mp m.2).1 (Finset.mem_Icc.mp m.2).2 S₀.2
    let lift : (Σ m : Finset.Icc 1 k, {S₀ : Finset (ModeIndex D) | IsStrictGapKSubset D m.1 S₀}) →
        {S : Finset (ModeIndex (D + 1)) | IsStrictGapKSubset (D + 1) k S} :=
      fun ⟨m, S₀⟩ ↦ ⟨(liftProp m S₀).choose, (liftProp m S₀).choose_spec.1⟩
    have hlift_inj : Function.Injective lift := by
      rintro ⟨⟨m₁, hm₁⟩, ⟨S₁, hS₁⟩⟩ ⟨⟨m₂, hm₂⟩, ⟨S₂, hS₂⟩⟩ heq; dsimp only [lift] at heq
      have hS0_eq : S₁ = S₂ := by
        ext i; have hi := Finset.ext_iff.mp (congrArg Subtype.val heq)
          (Fin.snoc (α := fun _ ↦ ℕ+) i 1)
        simpa [← (liftProp ⟨m₁, hm₁⟩ ⟨S₁, hS₁⟩).choose_spec.2 i,
          ← (liftProp ⟨m₂, hm₂⟩ ⟨S₂, hS₂⟩).choose_spec.2 i] using hi
      have hm₁_eq : S₁.card = m₁ := hS₁.1; have hm₂_eq : S₂.card = m₂ := hS₂.1
      have hm_eq : m₁ = m₂ := by rw [← hm₁_eq, ← hm₂_eq, hS0_eq]
      subst hm_eq; exact congrArg (Sigma.mk _) (Subtype.ext hS0_eq)
    have : ∀ m : Finset.Icc 1 k,
        Finite {S₀ : Finset (ModeIndex D) | IsStrictGapKSubset D m.1 S₀} :=
      fun m ↦ (strictGapKSubset_finite D m.1 hD).to_subtype
    have : Finite {S : Finset (ModeIndex (D + 1)) | IsStrictGapKSubset (D + 1) k S} :=
      (strictGapKSubset_finite (D + 1) k (by omega)).to_subtype
    have hle_card := Nat.card_le_card_of_injective lift hlift_inj
    rw [Nat.card_sigma] at hle_card
    have hsum_eq : ∑ m : Finset.Icc 1 k,
          Nat.card {S₀ : Finset (ModeIndex D) | IsStrictGapKSubset D m.1 S₀} =
        ∑ m ∈ Finset.Icc 1 k, {S₀ : Finset (ModeIndex D) | IsStrictGapKSubset D m S₀}.ncard := by
      rw [← Finset.sum_coe_sort (Finset.Icc 1 k)
        (fun m ↦ {S₀ : Finset (ModeIndex D) | IsStrictGapKSubset D m S₀}.ncard)]
      exact Finset.sum_congr rfl fun m _ ↦ Nat.card_coe_set_eq _
    rw [hsum_eq, Nat.card_coe_set_eq] at hle_card
    calc Nat.choose (k + (D + 1) - 2) ((D + 1) - 1)
        = ∑ m ∈ Finset.Icc 1 k, Nat.choose (m + D - 2) (D - 1) := (sum_Icc_choose D k hD hk).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 k, {S₀ : Finset (ModeIndex D) | IsStrictGapKSubset D m S₀}.ncard :=
          Finset.sum_le_sum fun m hm ↦ ih (Finset.mem_Icc.mp hm).1
      _ ≤ {S : Finset (ModeIndex (D + 1)) | IsStrictGapKSubset (D + 1) k S}.ncard := hle_card

private lemma span_eigenfun_injective (D : ℕ) :
    Function.Injective (fun S : Finset (ModeIndex D) ↦
      Submodule.span ℝ ((eigenfun D) '' (S : Set (ModeIndex D)))) := by
  intro S₁ S₂ heq; dsimp only at heq; ext i
  have hmem : ∀ {S : Finset (ModeIndex D)} {x : ModeIndex D},
      eigenfun D x ∈ Submodule.span ℝ ((eigenfun D) '' (S : Set (ModeIndex D))) ↔ x ∈ S :=
    fun {S x} ↦ ⟨fun hx ↦ by
        by_contra hn; exact (linearIndependent_eigenfun D).notMem_span_image hn hx,
      fun hx ↦ Submodule.subset_span (Set.mem_image_of_mem _ hx)⟩
  rw [← hmem (S := S₁), heq, hmem (S := S₂)]

/-- Every strict-gap `k`-subset yields a distinct top-`k` eigenspace in `setGk ord k`, so the
number of strict-gap `k`-subsets lower-bounds `countGk ord k`. -/
theorem strictGapKSubset_ncard_le_countGk {D k : ℕ}
    {ord : (Fin D → ℝ) → ℕ → ModeIndex D} (hord : IsValidOrderingSelector D ord) :
    {S : Finset (ModeIndex D) | IsStrictGapKSubset D k S}.ncard ≤ countGk ord k := by
  rw [countGk_def]
  let f : Finset (ModeIndex D) → Submodule ℝ ((Fin D → ℝ) → ℝ) :=
    fun S ↦ Submodule.span ℝ ((eigenfun D) '' (S : Set (ModeIndex D)))
  have hinj : Set.InjOn f {S : Finset (ModeIndex D) | IsStrictGapKSubset D k S} :=
    fun _ _ _ _ h ↦ span_eigenfun_injective D h
  have himg : f '' {S : Finset (ModeIndex D) | IsStrictGapKSubset D k S} ⊆ setGk ord k := by
    rintro _ ⟨S, ⟨hcard, a, ha, _, hgap⟩, rfl⟩
    have himg := range_image_eq_of_isStrictGapKSubset hcard hgap
      ((isValidOrderingSelector_def D ord).mp hord a ha)
    rw [setGk_def]; refine ⟨a, ha, ?_⟩
    dsimp only [f]; rw [eigenspaceUpTo_def, ← himg]; congr 2; ext i; simp
  calc {S : Finset (ModeIndex D) | IsStrictGapKSubset D k S}.ncard
      = (f '' {S : Finset (ModeIndex D) | IsStrictGapKSubset D k S}).ncard :=
        hinj.ncard_image.symm
    _ ≤ (setGk ord k).ncard := Set.ncard_le_ncard himg (finite_setGk hord k)

/-- Exact combinatorial lower bound `Nat.choose (k + D - 2) (D - 1) ≤ #_G(k, D)` for all
`1 ≤ D, 1 ≤ k` and every valid ordering selector `ord`. -/
theorem choose_le_countGk {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k)
    {ord : (Fin D → ℝ) → ℕ → ModeIndex D} (hord : IsValidOrderingSelector D ord) :
    Nat.choose (k + D - 2) (D - 1) ≤ countGk ord k :=
  (choose_le_strictGapKSubset_ncard hD hk).trans (strictGapKSubset_ncard_le_countGk hord)

private lemma pow_le_descFactorial_add_sub_one (k r : ℕ) (hk : 1 ≤ k) :
    k ^ r ≤ (k + r - 1).descFactorial r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [show k + (r + 1) - 1 = (k + r - 1) + 1 by omega, Nat.succ_descFactorial_succ, pow_succ']
    exact (Nat.mul_le_mul_left k ih).trans (Nat.mul_le_mul_right _ (by omega))

/-- Theorem 3 Part 5 (`subreg.tex:164`): `k^{D - 1} / (D - 1)! ≤ #_G(k, D)` for all
`1 ≤ D, 1 ≤ k` and every valid ordering selector `ord`. -/
theorem theorem3_part5_lower_bound {D k : ℕ} (hD : 1 ≤ D) (hk : 1 ≤ k)
    {ord : (Fin D → ℝ) → ℕ → ModeIndex D} (hord : IsValidOrderingSelector D ord) :
    (k : ℝ) ^ (D - 1) / ((D - 1).factorial : ℝ) ≤ (countGk ord k : ℝ) := by
  have hnat : k ^ (D - 1) ≤ (D - 1).factorial * Nat.choose (k + D - 2) (D - 1) := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose (k + D - 2) (D - 1),
      show k + D - 2 = k + (D - 1) - 1 by omega]
    exact pow_le_descFactorial_add_sub_one k (D - 1) hk
  have hfac : (0 : ℝ) < ((D - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (D - 1)
  have hdiv : (k : ℝ) ^ (D - 1) / ((D - 1).factorial : ℝ) ≤
      (Nat.choose (k + D - 2) (D - 1) : ℝ) := by
    rw [div_le_iff₀ hfac, mul_comm]; exact_mod_cast hnat
  exact hdiv.trans (by exact_mod_cast choose_le_countGk hD hk hord)

end Papers.arxiv_2509_23249
