module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amik Raj Behera, Nutan Limaye, Varun
   Ramanathan, and Srikanth Srinivasan, "New Bounds for the Ideal Proof System in Positive
   Characteristic", lipics-icalp-2025-22, DOI: https://doi.org/10.4230/LIPIcs.ICALP.2025.22.
   Original paper copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.lipics_icalp_2025_22.Defs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tight Degree Lower Bounds for Inverses of Random Linear Forms (§2.1)

Formalizes Section 2.1 of Behera, Limaye, Ramanathan, and Srinivasan (LIPIcs ICALP 2025):

* **Fact 16** (`fact_16_top_coeff_multilinear`, plus `fact_16_literal_counterexample` for the
  missing `(-1)^n` sign in the literal statement `paper.md:299-303`).
* **Claim 18** (`claim_18_monomial_coeff`): the coefficient of `∏ᵢ zᵢ^(2^(i-1))` in
  `∏_{T ≠ ∅} (∑_{i ∈ T} zᵢ - β)` is `1` over every commutative ring.
* **Lemma 17** (`lemma_17_random_linear_inverse_degree`): over any strict field extension
  `F ⊂ F'` and finite subset `S ⊆ F`, the multilinear polynomial agreeing with
  `1 / (∑ᵢ αᵢ xᵢ - β)` on `{0, 1}^n` has full degree `n` with probability at least
  `1 - (2^n - 1) / |S|`.
* **Lemma 19** (`lemma_19_all_restrictions_full_degree`, `lemma_19_exists_good_alpha`):
  simultaneous full degree over all subsets `U ⊆ [n]` with failure probability `< 2^(2n) / |S|`,
  plus `lemma_19_coeff_not_in_subfield` clarifying that the leading coefficient lies in `F' \ {0}`.
-/

public section

namespace Papers.lipics_icalp_2025_22

open Finset MvPolynomial
open Cslib.BitString

/-! ### Fact 16 (Top Coefficient of a Multilinear Polynomial) -/

/-- Counterexample to the literal sign in Fact 16 (`paper.md:299-303`): for `n = 1` and `f(x₀) = x₀`
over `ℚ`, the top coefficient `λ_{[1]}` is `1`, whereas `∑_{a ∈ {0,1}} (-1)^|a| f(a) = -1`. -/
theorem fact_16_literal_counterexample :
    ∃ (f : MvPolynomial (Fin 1) ℚ), IsMultilinear f ∧
      f.coeff (subsetDeg Finset.univ) ≠
        ∑ a : Fin 1 → Bool, (-1 : ℚ) ^ (weight a) * MvPolynomial.eval (bitPoint a) f := by
  refine ⟨X 0, ?_, ?_⟩
  · intro i
    rw [degreeOf_X]
    split_ifs <;> omega
  · have hlhs : (X 0 : MvPolynomial (Fin 1) ℚ).coeff (subsetDeg Finset.univ) = 1 := by
      have hdeg : subsetDeg (Finset.univ : Finset (Fin 1)) = Finsupp.single 0 1 :=
        Finsupp.ext fun i => by fin_cases i; simp [subsetDeg_apply]
      rw [hdeg, coeff_X]
      simp
    have hrhs : (∑ a : Fin 1 → Bool, (-1 : ℚ) ^ (weight a) *
        MvPolynomial.eval (bitPoint a) (X 0)) = -1 := by
      have hsum : (Finset.univ : Finset (Fin 1 → Bool)) =
          {fun _ => false, fun _ => true} := by
        ext a
        simp only [mem_univ, mem_insert, mem_singleton, true_iff]
        cases h : a 0
        · left; funext i; fin_cases i; exact h
        · right; funext i; fin_cases i; exact h
      rw [hsum, Finset.sum_pair (by intro h; have := congrFun h 0; simp at this)]
      have hw0 : weight (fun _ : Fin 1 => false) = 0 := by simp [weight]
      have hw1 : weight (fun _ : Fin 1 => true) = 1 := by simp [weight]
      simp [hw0, hw1, bitPoint]
    rw [hlhs, hrhs]
    norm_num

/-- **Fact 16 (sharp repaired sign, `paper.md:299-303`)**: for any multilinear polynomial
`f ∈ R[x₁, …, xₙ]`, the coefficient of the top monomial `∏ᵢ xᵢ` equals
`∑_{a ∈ {0,1}^n} (-1)^(n - |a|) f(a)`. -/
theorem fact_16_top_coeff_multilinear {n : ℕ} {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin n) R} (hf : IsMultilinear f) :
    f.coeff (subsetDeg Finset.univ) =
      ∑ a : Fin n → Bool, (-1 : R) ^ (n - weight a) * MvPolynomial.eval (bitPoint a) f := by
  classical
  -- Rewrite each evaluation as a sum over `d ∈ f.support`.
  have heval : ∀ a : Fin n → Bool,
      MvPolynomial.eval (bitPoint a) f =
        ∑ d ∈ f.support, f.coeff d *
          if d.support ⊆ univ.filter (fun i => a i = true) then 1 else 0 := fun a => by
    rw [eval_eq]
    refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    by_cases hsub : d.support ⊆ univ.filter (fun i => a i = true)
    · simp only [hsub, ↓reduceIte]
      refine Finset.prod_eq_one fun i hi => ?_
      have hia : a i = true := (Finset.mem_filter.1 (hsub hi)).2
      simp [bitPoint, hia]
    · simp only [hsub, ↓reduceIte]
      obtain ⟨i, hid, hia_not⟩ := Finset.not_subset.1 hsub
      have hia : a i = false := by
        cases h : a i
        · rfl
        · exact absurd (Finset.mem_filter.2 ⟨mem_univ i, h⟩) hia_not
      have hdi : d i ≠ 0 := Finsupp.mem_support_iff.1 hid
      exact Finset.prod_eq_zero hid (by simp [bitPoint, bitVal, hia, zero_pow hdi])
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  -- Evaluate the inner sum over `a : Fin n → Bool` for each `d ∈ f.support`.
  have hinner : ∀ d ∈ f.support,
      (∑ a : Fin n → Bool, (-1 : R) ^ (n - weight a) *
        (f.coeff d * if d.support ⊆ univ.filter (fun i => a i = true) then 1 else 0)) =
        if d = subsetDeg Finset.univ then f.coeff d else 0 := fun d hd => by
    have hfactor : (∑ a : Fin n → Bool, (-1 : R) ^ (n - weight a) *
        (f.coeff d * if d.support ⊆ univ.filter (fun i => a i = true) then 1 else 0)) =
        f.coeff d * ∑ a : Fin n → Bool,
          if d.support ⊆ univ.filter (fun i => a i =
            true) then (-1 : R) ^ (n - weight a) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> ring
    rw [hfactor]
    -- Reindex `a : Fin n → Bool` via `S = {i | a i = true} : Finset (Fin n)`.
    let eBool : (Fin n → Bool) ≃ Finset (Fin n) :=
      { toFun := fun a => univ.filter (fun i => a i = true)
        invFun := fun S i => decide (i ∈ S)
        left_inv := fun a => by funext i; cases h : a i <;> simp [h]
        right_inv := fun S => by ext i; simp }
    have hreidx : (∑ a : Fin n → Bool,
        if d.support ⊆ univ.filter (fun i => a i = true) then (-1 : R) ^ (n - weight a) else 0) =
        ∑ S : Finset (Fin n), if d.support ⊆ S then (-1 : R) ^ (n - S.card) else 0 := by
      refine Fintype.sum_equiv eBool _ _ fun a => ?_
      simp [eBool, weight]
    rw [hreidx, ← Finset.sum_filter]
    -- Biject `{S | d.support ⊆ S}` with `d.supportᶜ.powerset` via `V ↦ d.support ∪ V`.
    have hbij : (∑ S ∈ univ.filter (fun S : Finset (Fin n) => d.support ⊆ S),
        (-1 : R) ^ (n - S.card)) =
        ∑ V ∈ d.supportᶜ.powerset, (-1 : R) ^ (d.supportᶜ.card - V.card) := by
      refine Finset.sum_bij (fun S _ => S \ d.support) ?_ ?_ ?_ ?_
      · intro S hS
        rw [Finset.mem_powerset]
        intro i hi
        exact Finset.mem_compl.2 (Finset.mem_sdiff.1 hi).2
      · intro S₁ hS₁ S₂ hS₂ hEq
        have h1 := (Finset.mem_filter.1 hS₁).2
        have h2 := (Finset.mem_filter.1 hS₂).2
        rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, hEq]
      · intro V hV
        refine ⟨d.support ∪ V, Finset.mem_filter.2 ⟨mem_univ _, Finset.subset_union_left⟩, ?_⟩
        have hdisj : Disjoint d.support V :=
          Finset.disjoint_right.2 fun i hi =>
            Finset.mem_compl.1 (Finset.mem_powerset.1 hV hi)
        exact Finset.union_sdiff_cancel_left hdisj
      · intro S hS
        have hsub := (Finset.mem_filter.1 hS).2
        have hcard1 : (S \ d.support).card = S.card - d.support.card :=
          Finset.card_sdiff_of_subset hsub
        have hcard2 : d.supportᶜ.card = n - d.support.card := by
          simp [Finset.card_compl]
        have hle1 : d.support.card ≤ S.card := Finset.card_le_card hsub
        have hle2 : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
        congr 1
        omega
    rw [hbij]
    -- Sum `∑ V ⊆ U, (-1)^(|U| - |V|) = (1 + (-1))^|U| = if U = ∅ then 1 else 0`.
    have hbinom : ∀ U : Finset (Fin n),
        (∑ V ∈ U.powerset, (-1 : R) ^ (U.card - V.card)) = if U = ∅ then 1 else 0 := fun U => by
      have hsum_eq : (∑ V ∈ U.powerset, (-1 : R) ^ (U.card - V.card)) =
          ∑ V ∈ U.powerset, (1 : R) ^ V.card * (-1 : R) ^ (U.card - V.card) := by
        refine Finset.sum_congr rfl fun V _ => by rw [one_pow, one_mul]
      rw [hsum_eq,
        Finset.sum_powerset_apply_card (f := fun k => (1 : R) ^ k * (-1 : R) ^ (U.card - k))]
      have hadd : ((-1 : R) + 1) ^ U.card =
          ∑ k ∈ range (U.card + 1), (1 : R) ^ k * (-1 : R) ^ (U.card - k) * U.card.choose k := by
        rw [add_comm, add_pow]
      have h1 : (∑ k ∈ range (U.card + 1),
          (U.card.choose k : R) * ((1 : R) ^ k * (-1 : R) ^ (U.card - k))) =
          ((-1 : R) + 1) ^ U.card := by
        rw [hadd]
        refine Finset.sum_congr rfl fun k _ => by ring
      have h2 : (∑ k ∈ range (U.card + 1),
          U.card.choose k • ((1 : R) ^ k * (-1 : R) ^ (U.card - k))) = ((-1 : R) + 1) ^ U.card := by
        simpa only [nsmul_eq_mul] using h1
      rw [h2, neg_add_cancel]
      by_cases hU : U = ∅
      · simp [hU]
      · have hpos : U.card ≠ 0 := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hU)
        simp [hU, zero_pow hpos]
    rw [hbinom]
    have hdeq : d.supportᶜ = ∅ ↔ d = subsetDeg Finset.univ := by
      constructor
      · intro hc
        have hsup : d.support = Finset.univ := (Finset.compl_eq_empty_iff d.support).1 hc
        ext i
        have hi : i ∈ d.support := hsup ▸ mem_univ i
        have hpos : d i ≠ 0 := Finsupp.mem_support_iff.1 hi
        have hle : d i ≤ 1 :=
          le_trans ((MvPolynomial.degreeOf_eq_sup i f) ▸
            Finset.le_sup (f := fun m : Fin n →₀ ℕ => m i) hd) (hf i)
        simp only [subsetDeg_apply, mem_univ, ↓reduceIte]
        omega
      · intro hEq
        subst hEq
        rw [Finset.compl_eq_empty_iff]
        ext i
        simp [subsetDeg_apply]
    by_cases hU : d.supportᶜ = ∅
    · have hd_eq := hdeq.1 hU
      simp only [hU, ↓reduceIte, mul_one]
      simp [hd_eq]
    · simp only [hU, mt hdeq.2 hU, ↓reduceIte, mul_zero]
  rw [Finset.sum_congr rfl hinner]
  by_cases hmem : subsetDeg (Finset.univ : Finset (Fin n)) ∈ f.support
  · rw [Finset.sum_eq_single (subsetDeg Finset.univ) (fun d _ hne => by simp [hne])
      (fun h => absurd hmem h)]
    simp
  · rw [Finset.sum_eq_zero (fun d hd => by
      simp [show d ≠ subsetDeg Finset.univ from fun hEq => hmem (hEq ▸ hd)])]
    exact Finsupp.notMem_support_iff.1 hmem

/-- Sign-shifted form of Fact 16 used in the proof of Lemma 17 (`paper.md:319-323`). -/
theorem neg_one_pow_mul_top_coeff_multilinear {n : ℕ} {R : Type*} [CommRing R]
    {f : MvPolynomial (Fin n) R} (hf : IsMultilinear f) :
    (-1 : R) ^ n * f.coeff (subsetDeg Finset.univ) =
      ∑ a : Fin n → Bool, (-1 : R) ^ (weight a) * MvPolynomial.eval (bitPoint a) f := by
  rw [fact_16_top_coeff_multilinear hf, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, ← pow_add]
  have hw : weight a ≤ n := (Finset.card_le_univ _).trans (by simp)
  have heq : n + (n - weight a) = 2 * (n - weight a) + weight a := by omega
  rw [heq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul]

/-! ### Claim 18 (Surviving Monomial in the Product of Linear Forms) -/

/-- The linear form `L_T(z) = ∑_{i ∈ T} zᵢ` for a subset `T ⊆ Fin n`. -/
@[nolint defsWithUnderscore]
noncomputable def linearFormSubset {n : ℕ} {R : Type*} [CommSemiring R]
    (T : Finset (Fin n)) : MvPolynomial (Fin n) R :=
  ∑ i ∈ T, X i

/-- The target exponent vector `z₁^1 z₂^2 ⋯ zₙ^(2^(n-1))` of Claim 18 (`paper.md:343`). -/
@[nolint defsWithUnderscore]
noncomputable def claim18Deg (n : ℕ) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i : Fin n => 2 ^ i.1

/-- The product `∏_{∅ ≠ T ⊆ [n]} (L_T(z) - β)` of Claim 18 (`paper.md:343`). -/
@[nolint defsWithUnderscore]
noncomputable def claim18Poly {R : Type*} [CommRing R] (n : ℕ) (β : R) : MvPolynomial (Fin n) R :=
  ∏ T ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
    (linearFormSubset T - MvPolynomial.C β)

/-- Total degree of `claim18Deg n` equals `2^n - 1`. -/
theorem sum_claim18Deg (n : ℕ) : (claim18Deg n).sum (fun _ k => k) = 2 ^ n - 1 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have h : (∑ i : Fin n, claim18Deg n i) = ∑ i ∈ range n, 2 ^ i :=
    Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) n
  rw [h]
  clear h
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rw [pow_succ]
    omega

/-- **Claim 18 (`paper.md:343-346`)**: the coefficient of `∏_{i=1}^n zᵢ^(2^(i-1))` in
`∏_{∅ ≠ T ⊆ [n]} (L_T(z) - β)` is `1` over every commutative ring `R`. -/
theorem claim_18_monomial_coeff {R : Type*} [CommRing R] (n : ℕ) (β : R) :
    (claim18Poly n β).coeff (claim18Deg n) = 1 := by
  classical
  induction n with
  | zero =>
    have hempty : ((Finset.univ : Finset (Fin 0)).powerset.erase ∅) = ∅ := by
      ext T; simp [Finset.eq_empty_of_isEmpty T]
    have hdeg0 : claim18Deg 0 = 0 := Finsupp.ext fun i => Fin.elim0 i
    rw [claim18Poly, hempty, Finset.prod_empty, hdeg0, coeff_one]
    simp
  | succ k ih =>
    -- Split nonempty subsets of `Fin (k + 1)` by membership of `Fin.last k`.
    let S_all := (Finset.univ : Finset (Fin (k + 1))).powerset.erase ∅
    let S_no := S_all.filter (fun T => Fin.last k ∉ T)
    let S_yes := S_all.filter (fun T => Fin.last k ∈ T)
    have hpart : claim18Poly (k + 1) β =
        (∏ T ∈ S_no, (linearFormSubset T - MvPolynomial.C β)) *
        (∏ T ∈ S_yes, (linearFormSubset T - MvPolynomial.C β)) := by
      rw [claim18Poly, ← Finset.prod_filter_mul_prod_filter_not S_all (fun T => Fin.last k ∈ T),
        mul_comm]
    -- The `S_no` product equals `rename Fin.castSucc (claim18Poly k β)`.
    have hP_no : (∏ T ∈ S_no, (linearFormSubset T - MvPolynomial.C β)) =
        rename Fin.castSucc (claim18Poly k β) := by
      rw [claim18Poly, map_prod]
      refine (Finset.prod_bij
        (fun T _ => T.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩)
        ?_ ?_ ?_ ?_).symm
      · intro T hT
        have hne : T ≠ ∅ := (Finset.mem_erase.1 hT).1
        refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨?_, Finset.mem_powerset.2 (subset_univ _)⟩,
          ?_⟩
        · intro hmap
          exact hne (Finset.map_eq_empty.1 hmap)
        · simp only [Finset.mem_map, Function.Embedding.coeFn_mk, not_exists, not_and]
          intro i _ hi
          exact Fin.castSucc_ne_last i hi
      · intro T₁ _ T₂ _ hEq
        exact Finset.map_injective _ hEq
      · intro T hT
        obtain ⟨hTall, hnotlast⟩ := Finset.mem_filter.1 hT
        have hne : T ≠ ∅ := (Finset.mem_erase.1 hTall).1
        let U : Finset (Fin k) := univ.filter (fun i => i.castSucc ∈ T)
        refine ⟨U, Finset.mem_erase.2 ⟨?_, Finset.mem_powerset.2 (subset_univ _)⟩, ?_⟩
        · intro hU0
          apply hne
          ext j
          simp only [Finset.notMem_empty, iff_false]
          intro hj
          cases j using Fin.lastCases with
          | last => exact hnotlast hj
          | cast i =>
            have : i ∈ U := Finset.mem_filter.2 ⟨mem_univ i, hj⟩
            rw [hU0] at this
            exact Finset.notMem_empty i this
        · ext j
          simp only [Finset.mem_map, Function.Embedding.coeFn_mk, U, Finset.mem_filter,
            mem_univ, true_and]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hj
            cases j using Fin.lastCases with
            | last => exact absurd hj hnotlast
            | cast i => exact ⟨i, hj, rfl⟩
      · intro T _
        simp only [map_sub, rename_C, linearFormSubset, map_sum, rename_X, Finset.sum_map,
          Function.Embedding.coeFn_mk]
    -- The `S_yes` product equals `∏ U ⊆ Fin k, (X (Fin.last k) + R U)` where `R U` avoids `last k`.
    let R_sub (U : Finset (Fin k)) : MvPolynomial (Fin (k + 1)) R :=
      rename Fin.castSucc (linearFormSubset U - MvPolynomial.C β)
    have hP_yes : (∏ T ∈ S_yes, (linearFormSubset T - MvPolynomial.C β)) =
        ∏ U ∈ (Finset.univ : Finset (Fin k)).powerset, (X (Fin.last k) + R_sub U) := by
      refine (Finset.prod_bij
        (fun U _ => insert (Fin.last k) (U.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩))
        ?_ ?_ ?_ ?_).symm
      · intro U _
        refine Finset.mem_filter.2 ⟨Finset.mem_erase.2
          ⟨Finset.insert_ne_empty _ _, Finset.mem_powerset.2 (subset_univ _)⟩,
          Finset.mem_insert_self _ _⟩
      · intro U₁ _ U₂ _ hEq
        have h1 : Fin.last k ∉ U₁.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := by
          simp [Fin.castSucc_ne_last]
        have h2 : Fin.last k ∉ U₂.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := by
          simp [Fin.castSucc_ne_last]
        have herase := congrArg (fun S => S.erase (Fin.last k)) hEq
        rw [Finset.erase_insert h1, Finset.erase_insert h2] at herase
        exact Finset.map_injective _ herase
      · intro T hT
        have hlast : Fin.last k ∈ T := (Finset.mem_filter.1 hT).2
        let U : Finset (Fin k) := univ.filter (fun i => i.castSucc ∈ T)
        refine ⟨U, Finset.mem_powerset.2 (subset_univ _), ?_⟩
        ext j
        simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, U,
          Finset.mem_filter, mem_univ, true_and]
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp [hlast]
        · constructor
          · rintro (h | ⟨i', hi', hEq⟩)
            · exact absurd h (Fin.castSucc_ne_last i)
            · exact (Fin.castSucc_injective k hEq) ▸ hi'
          · intro hi
            exact Or.inr ⟨i, hi, rfl⟩
      · intro U _
        have hnot : Fin.last k ∉ U.map ⟨Fin.castSucc, Fin.castSucc_injective k⟩ := by
          simp [Fin.castSucc_ne_last]
        simp only [linearFormSubset, Finset.sum_insert hnot, Finset.sum_map,
          Function.Embedding.coeFn_mk, R_sub, map_sub, map_sum, rename_X, rename_C]
        ring
    -- Helper: `rename Fin.castSucc g` has `degreeOf (Fin.last k) = 0`.
    have hdeg_cast : ∀ g : MvPolynomial (Fin k) R,
        (rename Fin.castSucc g).degreeOf (Fin.last k) = 0 := fun g => by
      rw [MvPolynomial.degreeOf_eq_sup]
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
      by_contra hne
      have hpos : m (Fin.last k) ≠ 0 := by omega
      have hv : Fin.last k ∈ (rename Fin.castSucc g).vars :=
        (mem_vars_iff_mem_support _).2 ⟨m, hm, Finsupp.mem_support_iff.2 hpos⟩
      rcases Finset.mem_image.1 (vars_rename Fin.castSucc g hv) with ⟨i, _, hi⟩
      exact Fin.castSucc_ne_last i hi
    -- Expand `∏ U, (X (Fin.last k) + R_sub U)` via `Finset.prod_add`.
    set P_k := (Finset.univ : Finset (Fin k)).powerset with hPk_def
    have hPk_card : P_k.card = 2 ^ k := by simp [P_k]
    rw [hpart, hP_no, hP_yes, Finset.prod_add, Finset.mul_sum, coeff_sum]
    -- Only `W = P_k` reaches exponent `2 ^ k` in `Fin.last k`.
    have hzero_term : ∀ W ∈ P_k.powerset, W ≠ P_k →
        (rename Fin.castSucc (claim18Poly k β) *
          ((∏ _U ∈ W, (X (Fin.last k) : MvPolynomial (Fin (k + 1)) R)) *
           ∏ U ∈ P_k \ W, R_sub U)).coeff (claim18Deg (k + 1)) = 0 := fun W hW hne => by
      have hWlt : W.card < 2 ^ k := by
        rw [← hPk_card]
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.mem_powerset.1 hW, hne⟩)
      have hdeg_term : (rename Fin.castSucc (claim18Poly k β) *
          ((∏ _U ∈ W, (X (Fin.last k) : MvPolynomial (Fin (k + 1)) R)) *
           ∏ U ∈ P_k \ W, R_sub U)).degreeOf (Fin.last k) ≤ W.card := by
        refine (degreeOf_mul_le _ _ _).trans ?_
        rw [hdeg_cast, zero_add]
        refine (degreeOf_mul_le _ _ _).trans ?_
        have h1 : (∏ _U ∈ W, (X (Fin.last k) : MvPolynomial (Fin (k + 1)) R)).degreeOf
            (Fin.last k) ≤ W.card := by
          rw [Finset.prod_const]
          refine (degreeOf_pow_le _ _ _).trans ?_
          rcases subsingleton_or_nontrivial R with _ | _
          · rw [Subsingleton.elim (X (Fin.last k)) (0 : MvPolynomial (Fin (k + 1)) R),
              degreeOf_zero]; omega
          · rw [degreeOf_X]; simp
        have h2 : (∏ U ∈ P_k \ W, R_sub U).degreeOf (Fin.last k) = 0 := by
          have hle : (∏ U ∈ P_k \ W, R_sub U).degreeOf (Fin.last k) ≤
              ∑ U ∈ P_k \ W, (R_sub U).degreeOf (Fin.last k) := by
            induction (P_k \ W) using Finset.cons_induction with
            | empty => simp
            | cons a s ha ihs =>
              rw [Finset.prod_cons, Finset.sum_cons]
              exact (degreeOf_mul_le _ _ _).trans (Nat.add_le_add_left ihs _)
          have hsum0 : ∑ U ∈ P_k \ W, (R_sub U).degreeOf (Fin.last k) = 0 :=
            Finset.sum_eq_zero fun U _ => hdeg_cast _
          omega
        omega
      by_contra hnz
      have hle : claim18Deg (k + 1) (Fin.last k) ≤
          (rename Fin.castSucc (claim18Poly k β) *
            ((∏ _U ∈ W, (X (Fin.last k) : MvPolynomial (Fin (k + 1)) R)) *
             ∏ U ∈ P_k \ W, R_sub U)).degreeOf (Fin.last k) := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun m : Fin (k + 1) →₀ ℕ => m (Fin.last k))
          (mem_support_iff.2 hnz)
      have hval : claim18Deg (k + 1) (Fin.last k) = 2 ^ k := by simp [claim18Deg]
      omega
    rw [Finset.sum_eq_single P_k hzero_term (fun h => absurd (Finset.mem_powerset.2 Subset.rfl) h)]
    rw [Finset.sdiff_self, Finset.prod_empty, mul_one, Finset.prod_const, hPk_card]
    -- Simplify `(rename Fin.castSucc p * X (Fin.last k) ^ 2^k).coeff (claim18Deg (k + 1))`.
    have hsplit : claim18Deg (k + 1) =
        Finsupp.single (Fin.last k) (2 ^ k) + (claim18Deg k).mapDomain Fin.castSucc := by
      ext j
      cases j using Fin.lastCases with
      | last =>
        have h0 : (claim18Deg k).mapDomain Fin.castSucc (Fin.last k) = 0 :=
          Finsupp.mapDomain_of_notMem_range (claim18Deg k) (Fin.last k)
            (by rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i hi)
        simp only [Finsupp.add_apply, Finsupp.single_eq_same, h0, add_zero]
        rfl
      | cast i =>
        have h1 : (claim18Deg k).mapDomain Fin.castSucc i.castSucc = claim18Deg k i :=
          Finsupp.mapDomain_apply_of_injective (Fin.castSucc_injective k) (claim18Deg k) i
        have hne : Fin.last k ≠ i.castSucc := (Fin.castSucc_ne_last i).symm
        simp only [Finsupp.add_apply, Finsupp.single_apply, hne, ↓reduceIte, zero_add, h1]
        rfl
    rw [hsplit, X_pow_eq_monomial, mul_comm, coeff_monomial_mul,
      coeff_rename_mapDomain _ (Fin.castSucc_injective k), one_mul]
    exact ih

/-! ### Lemma 17 (Degree Lower Bound for Inverse of a Random Linear Form) -/

/-- The unique multilinear polynomial in `F'[x₁, …, xₙ]` agreeing with
`1 / (∑ᵢ αᵢ xᵢ - β)` on `{0, 1}^n` (`paper.md:307-312`). -/
@[nolint defsWithUnderscore]
noncomputable def linearInversePoly {F F' : Type*} [Field F] [Field F'] [Algebra F F'] {n : ℕ}
    (α : Fin n → F) (β : F') : MvPolynomial (Fin n) F' :=
  multilinearExtension fun a : Fin n → Bool =>
    (∑ i : Fin n, algebraMap F F' (α i) * bitPoint a i - β)⁻¹

/-- `linearInversePoly α β` is multilinear. -/
theorem isMultilinear_linearInversePoly {F F' : Type*} [Field F] [Field F'] [Algebra F F'] {n : ℕ}
    (α : Fin n → F) (β : F') : IsMultilinear (linearInversePoly α β) :=
  (isMultilinear_iff_mem_restrictDegree _).2 (multilinearExtension_mem_restrictDegree _)

/-- `linearInversePoly α β` evaluates to `(∑ᵢ αᵢ aᵢ - β)⁻¹` at every Boolean point `a`. -/
@[simp] theorem eval_bitPoint_linearInversePoly {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} (α : Fin n → F) (β : F') (a : Fin n → Bool) :
    MvPolynomial.eval (bitPoint a) (linearInversePoly α β) =
      (∑ i : Fin n, algebraMap F F' (α i) * bitPoint a i - β)⁻¹ :=
  eval_multilinearExtension _ a

/-- The denominator `∑ᵢ αᵢ aᵢ - β` is nonzero for every `a ∈ {0, 1}^n` when `β ∈ F' \ F`. -/
theorem linear_eval_sub_ne_zero {F F' : Type*} [Field F] [Field F'] [Algebra F F'] {n : ℕ}
    (α : Fin n → F) {β : F'} (hβ : β ∉ Set.range (algebraMap F F')) (a : Fin n → Bool) :
    ∑ i : Fin n, algebraMap F F' (α i) * bitPoint a i - β ≠ 0 := by
  intro h0
  apply hβ
  refine ⟨∑ i : Fin n, α i * bitPoint a i, ?_⟩
  rw [map_sum, ← sub_eq_zero]
  convert h0 using 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul]
  cases a i <;> simp [bitPoint, bitVal]

/-- `linearInversePoly α β` has total degree at most `n`. -/
theorem totalDegree_linearInversePoly_le {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} (α : Fin n → F) (β : F') : (linearInversePoly α β).totalDegree ≤ n :=
  (totalDegree_multilinearExtension_le _).trans (by simp)

/-- For `β ∈ F' \ F`, `linearInversePoly α β` has full degree `n` iff its top monomial coefficient
is nonzero. -/
theorem totalDegree_linearInversePoly_eq_iff {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} (α : Fin n → F) {β : F'} (hβ : β ∉ Set.range (algebraMap F F')) :
    (linearInversePoly α β).totalDegree = n ↔
      (linearInversePoly α β).coeff (subsetDeg Finset.univ) ≠ 0 := by
  classical
  have hml := isMultilinear_linearInversePoly α β
  constructor
  · intro hdeg
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have h0 : subsetDeg (Finset.univ : Finset (Fin 0)) = 0 := Finsupp.ext fun i => Fin.elim0 i
      rw [h0]
      have hev := eval_bitPoint_linearInversePoly α β Fin.elim0
      have hconst : MvPolynomial.eval (bitPoint (Fin.elim0 : Fin 0 → Bool))
          (linearInversePoly α β) = (linearInversePoly α β).coeff 0 := by
        rw [eval_eq']
        have hsub : (linearInversePoly α β).support ⊆ {0} := fun d _ =>
          Finset.mem_singleton.2 (Finsupp.ext fun i => Fin.elim0 i)
        by_cases hmem : (0 : Fin 0 →₀ ℕ) ∈ (linearInversePoly α β).support
        · rw [Finset.sum_eq_single 0 (fun d hd hne => absurd (Finset.mem_singleton.1 (hsub hd)) hne)
            (fun h => absurd hmem h)]
          simp
        · rw [Finset.sum_eq_zero (fun d hd => absurd (Finset.mem_singleton.1 (hsub hd))
              (fun h => hmem (h ▸ hd)))]
          exact (Finsupp.notMem_support_iff.1 hmem).symm
      rw [← hconst, hev]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_sub, ne_eq, inv_eq_zero, neg_eq_zero]
      intro hβ0
      exact hβ ⟨0, by simp [hβ0]⟩
    · rw [totalDegree] at hdeg
      have hne_supp : (linearInversePoly α β).support.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty.1 hempty, Finset.sup_empty, bot_eq_zero] at hdeg
        omega
      obtain ⟨d, hd, hdmax⟩ := Finset.exists_mem_eq_sup _ hne_supp (fun s => s.sum fun _ e => e)
      rw [hdeg] at hdmax
      have hd1 : ∀ i, d i ≤ 1 := fun i => by
        have hle : d i ≤ (linearInversePoly α β).degreeOf i := by
          rw [MvPolynomial.degreeOf_eq_sup]
          exact Finset.le_sup (f := fun m : Fin n →₀ ℕ => m i) hd
        exact hle.trans (hml i)
      have hdeq : d = subsetDeg Finset.univ := by
        have hsum_eq : ∑ i : Fin n, d i = n := by
          rw [← Finsupp.sum_fintype d (fun _ e => e) (fun _ => rfl)]
          exact hdmax.symm
        ext i
        simp only [subsetDeg_apply, mem_univ, ↓reduceIte]
        by_contra hne
        have hdi0 : d i = 0 := by have := hd1 i; omega
        have hlt : ∑ j : Fin n, d j < ∑ _j : Fin n, (1 : ℕ) :=
          Finset.sum_lt_sum (fun j _ => hd1 j) ⟨i, mem_univ i, by omega⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one] at hlt
        omega
      exact mem_support_iff.1 (hdeq ▸ hd)
  · intro hnz
    refine le_antisymm (totalDegree_linearInversePoly_le α β) ?_
    rw [totalDegree]
    have hle := Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e)
      (mem_support_iff.2 hnz)
    have hcard : (subsetDeg (Finset.univ : Finset (Fin n))).sum (fun _ e => e) = n := by
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
      simp [subsetDeg_apply]
    omega

/-- **Lemma 17 (failure-probability form, `paper.md:307-342`)**: for a strict field extension
`F ⊂ F'`, fixed `β ∈ F' \ F`, and finite subset `S ⊆ F`, the fraction of `α ∈ S^n` for which
`deg f_α < n` is at most `(2^n - 1) / |S|`. -/
theorem lemma_17_random_linear_inverse_degree_lt {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} {β : F'}
    (hβ : β ∉ Set.range (algebraMap F F')) (S : Finset F) :
    (#{α ∈ Fintype.piFinset fun _ : Fin n => S | (linearInversePoly α β).totalDegree < n} : ℚ≥0) /
        (#S ^ n : ℚ≥0) ≤
      ((2 ^ n - 1 : ℕ) : ℚ≥0) / (#S : ℚ≥0) := by
  classical
  -- Construct the numerator polynomial `N(z) ∈ F'[z₁, …, zₙ]`.
  let P_all := (Finset.univ : Finset (Fin n)).powerset
  let N_term (V : Finset (Fin n)) : MvPolynomial (Fin n) F' :=
    MvPolynomial.C ((-1 : F') ^ V.card) *
      ∏ T ∈ P_all.erase V, (linearFormSubset T - MvPolynomial.C β)
  let N : MvPolynomial (Fin n) F' := ∑ V ∈ P_all, N_term V
  -- Bound the total degree of each `N_term V` by `2^n - 1`, and by `2^n - 2` when `V ≠ ∅`.
  have hlin_deg : ∀ T : Finset (Fin n),
      (linearFormSubset T - MvPolynomial.C β : MvPolynomial (Fin n) F').totalDegree ≤ 1 :=
        fun T => by
    refine (totalDegree_sub _ _).trans (max_le ?_ (by rw [totalDegree_C]; omega))
    exact totalDegree_finsetSum_le fun i _ => by rw [totalDegree_X]
  have hterm_deg : ∀ V ∈ P_all, (N_term V).totalDegree ≤ 2 ^ n - 1 := fun V hV => by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ T ∈ P_all.erase V, (linearFormSubset T - MvPolynomial.C β).totalDegree
        ≤ ∑ _T ∈ P_all.erase V, 1 :=
          Finset.sum_le_sum (f := fun T => (linearFormSubset T - MvPolynomial.C β).totalDegree)
            fun T _ => hlin_deg T
      _ = (P_all.erase V).card := by simp
      _ = 2 ^ n - 1 := by rw [Finset.card_erase_of_mem hV]; simp [P_all]
  have hN_deg : N.totalDegree ≤ 2 ^ n - 1 :=
    totalDegree_finsetSum_le hterm_deg
  have hterm_deg_ne : ∀ V ∈ P_all, V ≠ ∅ → (N_term V).totalDegree ≤ 2 ^ n - 2 := fun V hV hVne => by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    have h0mem : ∅ ∈ P_all.erase V :=
      Finset.mem_erase.2 ⟨hVne.symm, Finset.mem_powerset.2 (Finset.empty_subset _)⟩
    rw [← Finset.add_sum_erase _ _ h0mem]
    have h0deg : (linearFormSubset (∅ : Finset (Fin n)) - MvPolynomial.C β).totalDegree = 0 := by
      have : (linearFormSubset (∅ : Finset (Fin n)) - MvPolynomial.C β : MvPolynomial (Fin n) F') =
          MvPolynomial.C (-β) := by simp [linearFormSubset]
      rw [this, totalDegree_C]
    rw [h0deg, zero_add]
    calc ∑ T ∈ (P_all.erase V).erase ∅, (linearFormSubset T - MvPolynomial.C β).totalDegree
        ≤ ∑ _T ∈ (P_all.erase V).erase ∅, 1 :=
          Finset.sum_le_sum (f := fun T => (linearFormSubset T - MvPolynomial.C β).totalDegree)
            fun T _ => hlin_deg T
      _ = ((P_all.erase V).erase ∅).card := by simp
      _ = 2 ^ n - 2 := by
        rw [Finset.card_erase_of_mem h0mem, Finset.card_erase_of_mem hV]
        simp only [P_all, Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
        omega
  -- Show `N.coeff (claim18Deg n) = 1`, hence `N ≠ 0`.
  have hN_coeff : N.coeff (claim18Deg n) = 1 := by
    rw [coeff_sum]
    have h0mem : ∅ ∈ P_all := Finset.mem_powerset.2 (Finset.empty_subset _)
    rw [Finset.sum_eq_single ∅]
    · simp only [N_term, Finset.card_empty, pow_zero, map_one, one_mul]
      exact claim_18_monomial_coeff n β
    · intro V hV hVne
      have hdeg := hterm_deg_ne V hV hVne
      have hpos : 2 ≤ 2 ^ n := by
        have hn : 1 ≤ n := by
          by_contra hn0
          have hn' : n = 0 := by omega
          subst hn'
          exact hVne (Finset.eq_empty_of_isEmpty V)
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      by_contra hnz
      have hle : (claim18Deg n).sum (fun _ e => e) ≤ (N_term V).totalDegree :=
        Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) (mem_support_iff.2 hnz)
      rw [sum_claim18Deg] at hle
      omega
    · intro h; exact absurd h0mem h
  have hN_ne : N ≠ 0 := by
    intro h0
    simp [h0] at hN_coeff
  -- Relate `eval (algebraMap F F' ∘ α) N = 0` to `(linearInversePoly α β).totalDegree < n`.
  have heval_N : ∀ α : Fin n → F,
      MvPolynomial.eval (algebraMap F F' ∘ α) N =
        (∏ V ∈ P_all, (∑ i ∈ V, algebraMap F F' (α i) - β)) *
          ((-1 : F') ^ n * (linearInversePoly α β).coeff (subsetDeg Finset.univ)) := fun α => by
    rw [neg_one_pow_mul_top_coeff_multilinear (isMultilinear_linearInversePoly α β)]
    -- Reindex `a : Fin n → Bool` by `V = {i | a i = true} ∈ P_all`.
    let eBool : (Fin n → Bool) ≃ Finset (Fin n) :=
      { toFun := fun a => univ.filter (fun i => a i = true)
        invFun := fun V i => decide (i ∈ V)
        left_inv := fun a => by funext i; cases h : a i <;> simp [h]
        right_inv := fun V => by ext i; simp }
    have hsum_V : (∑ a : Fin n → Bool, (-1 : F') ^ weight a *
        MvPolynomial.eval (bitPoint a) (linearInversePoly α β)) =
        ∑ V ∈ P_all, (-1 : F') ^ V.card * (∑ i ∈ V, algebraMap F F' (α i) - β)⁻¹ := by
      have hP : P_all = Finset.univ := by ext V; simp [P_all]
      rw [hP]
      refine Fintype.sum_equiv eBool _ _ fun a => ?_
      rw [eval_bitPoint_linearInversePoly]
      have hlin : (∑ i : Fin n, algebraMap F F' (α i) * bitPoint a i) =
          ∑ i ∈ eBool a, algebraMap F F' (α i) := by
        have hterm : ∀ i : Fin n, algebraMap F F' (α i) * bitPoint a i =
            if i ∈ eBool a then algebraMap F F' (α i) else 0 := fun i => by
          simp only [eBool, Equiv.coe_fn_mk, Finset.mem_filter, mem_univ, true_and]
          cases h : a i <;> simp [bitPoint, h]
        simp_rw [hterm, ← Finset.sum_filter]
        congr 1
        ext i; simp
      rw [hlin]
      rfl
    rw [hsum_V, Finset.mul_sum]
    simp only [N, map_sum]
    refine Finset.sum_congr rfl fun V hV => ?_
    simp only [N_term, map_mul, eval_C, map_prod, map_sub, linearFormSubset, map_sum, eval_X,
      Function.comp_apply]
    have hdenom_ne : ∑ i ∈ V, algebraMap F F' (α i) - β ≠ 0 := by
      have h := linear_eval_sub_ne_zero α hβ (eBool.symm V)
      convert h using 2
      have hterm : ∀ i : Fin n, algebraMap F F' (α i) * bitPoint (eBool.symm V) i =
          if i ∈ V then algebraMap F F' (α i) else 0 := fun i => by
        by_cases hi : i ∈ V <;> simp [eBool, bitPoint, hi]
      simp_rw [hterm, ← Finset.sum_filter]
      congr 1
      ext i; simp
    rw [← Finset.mul_prod_erase P_all _ hV]
    field_simp [hdenom_ne]
  -- Every `α` with `deg < n` is a root of `N` at `algebraMap F F' ∘ α`.
  let ι := algebraMap F F'
  let S' : Finset F' := S.image ι
  have hS'_card : S'.card = S.card := Finset.card_image_of_injective S ι.injective
  have hcard_le : #{α ∈ Fintype.piFinset fun _ : Fin n => S |
        (linearInversePoly α β).totalDegree < n} ≤
      #{x ∈ Fintype.piFinset fun _ : Fin n => S' | MvPolynomial.eval x N = 0} := by
    refine Finset.card_le_card_of_injOn (fun α => ι ∘ α) ?_ ?_
    · intro α hα
      obtain ⟨hαS, hlt⟩ := Finset.mem_filter.1 hα
      refine Finset.mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i =>
        Finset.mem_image_of_mem ι (Fintype.mem_piFinset.1 hαS i), ?_⟩
      rw [heval_N α]
      have hcoeff0 : (linearInversePoly α β).coeff (subsetDeg Finset.univ) = 0 := by
        by_contra hnz
        have hdeg := (totalDegree_linearInversePoly_eq_iff α hβ).2 hnz
        omega
      rw [hcoeff0, mul_zero, mul_zero]
    · intro α₁ _ α₂ _ hEq
      funext i
      exact ι.injective (congrFun hEq i)
  have hsz := theorem_13_polynomial_identity_lemma hN_ne hN_deg S'
  rw [hS'_card, Fintype.card_fin] at hsz
  refine le_trans ?_ hsz
  gcongr

/-- **Lemma 17 (`paper.md:307-317`)**: over any strict field extension `F ⊂ F'`, fixed `β ∈ F' \ F`,
and nonempty finite subset `S ⊆ F`,
`Pr_{α ~ S^n}[deg f_α = n] ≥ 1 - (2^n - 1) / |S|`. -/
theorem lemma_17_random_linear_inverse_degree {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} {β : F'}
    (hβ : β ∉ Set.range (algebraMap F F')) {S : Finset F} (hS : S.Nonempty) :
    (1 : ℚ) - ((2 ^ n - 1 : ℕ) : ℚ) / (#S : ℚ) ≤
      (#{α ∈ Fintype.piFinset fun _ : Fin n => S | (linearInversePoly α β).totalDegree = n} : ℚ) /
        (#S ^ n : ℚ) := by
  classical
  have hSpos : (0 : ℚ) < (#S : ℚ) := Nat.cast_pos.2 hS.card_pos
  have hpowpos : (0 : ℚ) < (#S ^ n : ℚ) := pow_pos hSpos n
  have hlt_q : (#{α ∈ Fintype.piFinset fun _ : Fin n => S |
        (linearInversePoly α β).totalDegree < n} : ℚ) / (#S ^ n : ℚ) ≤
      ((2 ^ n - 1 : ℕ) : ℚ) / (#S : ℚ) := by
    exact_mod_cast lemma_17_random_linear_inverse_degree_lt hβ S
  have hcompl : #{α ∈ Fintype.piFinset fun _ : Fin n => S | (linearInversePoly α β).totalDegree =
    n} +
      #{α ∈ Fintype.piFinset fun _ : Fin n => S | (linearInversePoly α β).totalDegree < n} =
      #S ^ n := by
    have hsplit := Finset.card_filter_add_card_filter_not (s := Fintype.piFinset fun _ : Fin n => S)
      (p := fun α => (linearInversePoly α β).totalDegree = n)
    have hiff : ∀ α : Fin n → F, ¬ (linearInversePoly α β).totalDegree = n ↔
        (linearInversePoly α β).totalDegree < n := fun α => by
      have hle := totalDegree_linearInversePoly_le α β
      omega
    simp_rw [hiff] at hsplit
    rw [hsplit, Fintype.card_piFinset_const]
  have hadd : (#{α ∈ Fintype.piFinset fun _ : Fin n => S |
        (linearInversePoly α β).totalDegree = n} : ℚ) / (#S ^ n : ℚ) +
      (#{α ∈ Fintype.piFinset fun _ : Fin n => S |
        (linearInversePoly α β).totalDegree < n} : ℚ) / (#S ^ n : ℚ) = 1 := by
    rw [← add_div, ← Nat.cast_add, hcompl, Nat.cast_pow, div_self hpowpos.ne']
  linarith

/-! ### Lemma 19 (Simultaneous Full Degree for All Restrictions) -/

/-- The unique multilinear polynomial in `F'[x₁, …, xₙ]` agreeing with `1 / (∑_{i ∈ U} αᵢ xᵢ - β)`
on `{0, 1}^n` (`paper.md:350-355`). -/
@[nolint defsWithUnderscore]
noncomputable def restrictedLinearInversePoly {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} (α : Fin n → F) (β : F') (U : Finset (Fin n)) : MvPolynomial (Fin n) F' :=
  multilinearExtension fun a : Fin n → Bool =>
    (∑ i ∈ U, algebraMap F F' (α i) * bitPoint a i - β)⁻¹

/-- `restrictedLinearInversePoly α β U` is multilinear. -/
theorem isMultilinear_restrictedLinearInversePoly {F F' : Type*} [Field F] [Field F']
    [Algebra F F'] {n : ℕ} (α : Fin n → F) (β : F') (U : Finset (Fin n)) :
    IsMultilinear (restrictedLinearInversePoly α β U) :=
  (isMultilinear_iff_mem_restrictDegree _).2 (multilinearExtension_mem_restrictDegree _)

/-- `restrictedLinearInversePoly α β U` agrees with `1 / (∑_{i ∈ U} αᵢ aᵢ - β)` on `{0, 1}^n`. -/
@[simp] theorem eval_bitPoint_restrictedLinearInversePoly {F F' : Type*} [Field F] [Field F']
    [Algebra F F'] {n : ℕ} (α : Fin n → F) (β : F') (U : Finset (Fin n)) (a : Fin n → Bool) :
    MvPolynomial.eval (bitPoint a) (restrictedLinearInversePoly α β U) =
      (∑ i ∈ U, algebraMap F F' (α i) * bitPoint a i - β)⁻¹ :=
  eval_multilinearExtension _ a

/-- `restrictedLinearInversePoly α β U` is obtained by renaming `linearInversePoly` from `Fin |U|`
into `Fin n` via an equivalence `e : Fin |U| ≃ U`. -/
theorem restrictedLinearInversePoly_eq_rename {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} (α : Fin n → F) (β : F') (U : Finset (Fin n)) (e : Fin U.card ≃ U) :
    restrictedLinearInversePoly α β U =
      rename (fun j : Fin U.card => (e j).1) (linearInversePoly (fun j => α (e j).1) β) := by
  classical
  have hinj : Function.Injective (fun j : Fin U.card => (e j).1) :=
    Subtype.val_injective.comp e.injective
  have hml_rhs : IsMultilinear (rename (fun j : Fin U.card => (e j).1)
      (linearInversePoly (fun j => α (e j).1) β)) := by
    intro i
    rw [MvPolynomial.degreeOf_eq_sup]
    refine Finset.sup_le fun d hd => ?_
    -- Any monomial `d` in the support of `rename f p` has the form `m.mapDomain f`.
    have hex : ∃ m ∈ (linearInversePoly (fun j => α (e j).1) β).support,
        m.mapDomain (fun j : Fin U.card => (e j).1) = d := by
      by_contra h
      push Not at h
      have h0 : (rename (fun j : Fin U.card => (e j).1)
          (linearInversePoly (fun j => α (e j).1) β)).coeff d = 0 := by
        refine coeff_rename_eq_zero _ _ _ fun m hm => ?_
        have hne : m ∉ (linearInversePoly (fun j => α (e j).1) β).support := fun hmem => h m hmem hm
        exact Finsupp.notMem_support_iff.1 hne
      exact (mem_support_iff.1 hd) h0
    obtain ⟨m, hm, rfl⟩ := hex
    by_cases hi : i ∈ U
    · have hval : (e (e.symm ⟨i, hi⟩)).1 = i := by simp
      rw [← hval, Finsupp.mapDomain_apply_of_injective hinj]
      have hle : m (e.symm ⟨i, hi⟩) ≤
          (linearInversePoly (fun j => α (e j).1) β).degreeOf (e.symm ⟨i, hi⟩) := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun s : Fin U.card →₀ ℕ => s _) hm
      exact hle.trans (isMultilinear_linearInversePoly _ _ _)
    · rw [Finsupp.mapDomain_of_notMem_range]
      · omega
      · rintro ⟨j, hj⟩
        exact hi (hj ▸ (e j).2)
  refine eq_of_isMultilinear_of_eval_bitPoint_eq
    (isMultilinear_restrictedLinearInversePoly α β U) hml_rhs fun a => ?_
  rw [eval_bitPoint_restrictedLinearInversePoly, eval_rename]
  have hcomp : bitPoint (R := F') a ∘ (fun j : Fin U.card => (e j).1) =
      bitPoint (R := F') (fun j : Fin U.card => a (e j).1) := by
    funext j; rfl
  rw [hcomp, eval_bitPoint_linearInversePoly]
  congr 2
  rw [← Finset.sum_attach U (fun i => algebraMap F F' (α i) * bitPoint a i)]
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

/-- `totalDegree` of `restrictedLinearInversePoly α β U` equals that of `linearInversePoly`
on `U`. -/
theorem totalDegree_restrictedLinearInversePoly {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} (α : Fin n → F) (β : F') (U : Finset (Fin n)) (e : Fin U.card ≃ U) :
    (restrictedLinearInversePoly α β U).totalDegree =
      (linearInversePoly (fun j => α (e j).1) β).totalDegree := by
  rw [restrictedLinearInversePoly_eq_rename α β U e]
  exact totalDegree_rename_of_injective (Subtype.val_injective.comp e.injective) _

/-- `coeff (subsetDeg U)` of `restrictedLinearInversePoly α β U` equals the top coefficient of
`linearInversePoly` on `U`. -/
theorem coeff_subsetDeg_restrictedLinearInversePoly {F F' : Type*} [Field F] [Field F']
    [Algebra F F'] {n : ℕ} (α : Fin n → F) (β : F') (U : Finset (Fin n)) (e : Fin U.card ≃ U) :
    (restrictedLinearInversePoly α β U).coeff (subsetDeg U) =
      (linearInversePoly (fun j => α (e j).1) β).coeff (subsetDeg Finset.univ) := by
  classical
  have hinj : Function.Injective (fun j : Fin U.card => (e j).1) :=
    Subtype.val_injective.comp e.injective
  have hmap : (subsetDeg (Finset.univ : Finset (Fin U.card))).mapDomain
      (fun j : Fin U.card => (e j).1) = subsetDeg U := by
    ext i
    by_cases hi : i ∈ U
    · have hval : (e (e.symm ⟨i, hi⟩)).1 = i := by simp
      have hma : (subsetDeg (Finset.univ : Finset (Fin U.card))).mapDomain
          (fun j : Fin U.card => (e j).1) (e (e.symm ⟨i, hi⟩)).1 =
          subsetDeg (Finset.univ : Finset (Fin U.card)) (e.symm ⟨i, hi⟩) :=
        Finsupp.mapDomain_apply_of_injective hinj _ _
      rw [← hval, hma]
      simp [subsetDeg_apply, hi]
    · rw [Finsupp.mapDomain_of_notMem_range _ i (by rintro ⟨j, hj⟩; exact hi (hj ▸ (e j).2))]
      simp [subsetDeg_apply, hi]
  rw [restrictedLinearInversePoly_eq_rename α β U e, ← hmap, coeff_rename_mapDomain _ hinj]

/-- `restrictedLinearInversePoly α β U` only depends on variables in `U`. -/
theorem coeff_restrictedLinearInversePoly_eq_zero_of_not_subset {F F' : Type*} [Field F] [Field F']
    [Algebra F F'] {n : ℕ} (α : Fin n → F) (β : F') (U : Finset (Fin n))
    {d : Fin n →₀ ℕ} (hnot : ¬ d.support ⊆ U) :
    (restrictedLinearInversePoly α β U).coeff d = 0 := by
  classical
  obtain ⟨e⟩ := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm |> Nonempty.intro
  rw [restrictedLinearInversePoly_eq_rename α β U e]
  refine coeff_rename_eq_zero _ _ _ fun m hm => ?_
  obtain ⟨i, hid, hiU⟩ := Finset.not_subset.1 hnot
  have hdi0 : d i = 0 := by
    rw [← hm, Finsupp.mapDomain_of_notMem_range _ i (by rintro ⟨j, hj⟩; exact hiU (hj ▸ (e j).2))]
  exact absurd hdi0 (Finsupp.mem_support_iff.1 hid)

/-- **Lemma 19 (`paper.md:350-360`)**: for a strict field extension `F ⊂ F'`, `β ∈ F' \ F`, and
nonempty finite subset `S ⊆ F`, the probability that some nonempty `U ⊆ [n]` has
`deg f_{α, U} < |U|` is at most `∑_{∅ ≠ U ⊆ [n]} (2^|U| - 1) / |S| < 2^(2n) / |S|`. -/
theorem lemma_19_all_restrictions_full_degree {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} {β : F'}
    (hβ : β ∉ Set.range (algebraMap F F')) {S : Finset F} (hS : S.Nonempty) :
    (#{α ∈ Fintype.piFinset fun _ : Fin n => S |
          ∃ U : Finset (Fin n), U.Nonempty ∧
            (restrictedLinearInversePoly α β U).totalDegree < U.card} : ℚ≥0) /
        (#S ^ n : ℚ≥0) ≤
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
        ((2 ^ U.card - 1 : ℕ) : ℚ≥0) / (#S : ℚ≥0) ∧
    (∑ U ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
        ((2 ^ U.card - 1 : ℕ) : ℚ≥0) / (#S : ℚ≥0)) <
      ((2 ^ (2 * n) : ℕ) : ℚ≥0) / (#S : ℚ≥0) := by
  classical
  have hSpos : (0 : ℚ≥0) < (#S : ℚ≥0) := Nat.cast_pos.2 hS.card_pos
  constructor
  · -- Union bound over `∅ ≠ U ⊆ [n]`.
    let bad (U : Finset (Fin n)) :=
      (Fintype.piFinset fun _ : Fin n => S).filter fun α =>
        (restrictedLinearInversePoly α β U).totalDegree < U.card
    have hsub : ((Fintype.piFinset fun _ : Fin n => S).filter fun α =>
        ∃ U : Finset (Fin n), U.Nonempty ∧
          (restrictedLinearInversePoly α β U).totalDegree < U.card) ⊆
        ((Finset.univ : Finset (Fin n)).powerset.erase ∅).biUnion bad := by
      intro α hα
      obtain ⟨hαS, U, hUne, hlt⟩ := Finset.mem_filter.1 hα
      exact Finset.mem_biUnion.2 ⟨U, Finset.mem_erase.2
        ⟨Finset.nonempty_iff_ne_empty.1 hUne, Finset.mem_powerset.2 (subset_univ _)⟩,
        Finset.mem_filter.2 ⟨hαS, hlt⟩⟩
    have hcard_le : (#{α ∈ Fintype.piFinset fun _ : Fin n => S |
          ∃ U : Finset (Fin n), U.Nonempty ∧
            (restrictedLinearInversePoly α β U).totalDegree < U.card} : ℚ≥0) / (#S ^ n : ℚ≥0) ≤
        ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅,
          ((bad U).card : ℚ≥0) / (#S ^ n : ℚ≥0) := by
      rw [← Finset.sum_div]
      gcongr
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    refine hcard_le.trans (Finset.sum_le_sum fun U _ => ?_)
    -- Relate `(bad U).card / |S|^n` to `bad_U / |S|^|U|` by factoring out `Uᶜ`.
    let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
    let e' : Fin (n - U.card) ≃ (Uᶜ : Finset (Fin n)) :=
      (Fintype.equivFinOfCardEq (by simp)).symm
    let splitEquiv : (Fin n → F) ≃ (Fin U.card → F) × (Fin (n - U.card) → F) :=
      { toFun := fun α => (fun j => α (e j).1, fun k => α (e' k).1)
        invFun := fun p i =>
          if hi : i ∈ U then p.1 (e.symm ⟨i, hi⟩)
          else p.2 (e'.symm ⟨i, Finset.mem_compl.2 hi⟩)
        left_inv := fun α => by
          funext i
          by_cases hi : i ∈ U
          · simp [hi]
          · simp [hi]
        right_inv := fun p => by
          ext j
          · simp [(e j).2]
          · have hnot : (e' j).1 ∉ U := Finset.mem_compl.1 (e' j).2
            simp [hnot] }
    have hbad_card : (bad U).card =
        #{γ ∈ Fintype.piFinset fun _ : Fin U.card => S |
            (linearInversePoly γ β).totalDegree < U.card} * S.card ^ (n - U.card) := by
      have hprod : (bad U).card =
          ((Fintype.piFinset fun _ : Fin U.card => S).filter (fun γ =>
            (linearInversePoly γ β).totalDegree < U.card) ×ˢ
            (Fintype.piFinset fun _ : Fin (n - U.card) => S)).card := by
        refine Finset.card_bij (fun α _ => splitEquiv α) ?_ ?_ ?_
        · intro α hα
          obtain ⟨hαS, hlt⟩ := Finset.mem_filter.1 hα
          have hαS' := Fintype.mem_piFinset.1 hαS
          refine Finset.mem_product.2 ⟨Finset.mem_filter.2
            ⟨Fintype.mem_piFinset.2 fun j => hαS' (e j).1, ?_⟩,
            Fintype.mem_piFinset.2 fun k => hαS' (e' k).1⟩
          change (linearInversePoly (fun j => α (e j).1) β).totalDegree < U.card
          rwa [← totalDegree_restrictedLinearInversePoly α β U e]
        · intro α₁ _ α₂ _ hEq
          exact splitEquiv.injective hEq
        · rintro ⟨γ, δ⟩ hmem
          obtain ⟨hγ, hδ⟩ := Finset.mem_product.1 hmem
          obtain ⟨hγS, hlt⟩ := Finset.mem_filter.1 hγ
          refine ⟨splitEquiv.symm (γ, δ), Finset.mem_filter.2 ⟨?_, ?_⟩,
            splitEquiv.apply_symm_apply _⟩
          · refine Fintype.mem_piFinset.2 fun i => ?_
            by_cases hi : i ∈ U
            · simp only [splitEquiv, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte]
              exact Fintype.mem_piFinset.1 hγS _
            · simp only [splitEquiv, Equiv.coe_fn_symm_mk, hi, ↓reduceDIte]
              exact Fintype.mem_piFinset.1 hδ _
          · rw [totalDegree_restrictedLinearInversePoly _ β U e]
            have hfun : (fun j : Fin U.card => splitEquiv.symm (γ, δ) (e j).1) = γ := by
              funext j
              simp [splitEquiv, (e j).2]
            rwa [hfun]
      rw [hprod, Finset.card_product, Fintype.card_piFinset_const]
    have hUle : U.card ≤ n := (Finset.card_le_univ U).trans (by simp)
    have hpow : (#S ^ n : ℚ≥0) = (#S ^ U.card : ℚ≥0) * (#S ^ (n - U.card) : ℚ≥0) := by
      rw [← pow_add, Nat.add_sub_of_le hUle]
    have hpow_ne : (#S ^ (n - U.card) : ℚ≥0) ≠ 0 := (pow_pos hSpos _).ne'
    rw [hbad_card, Nat.cast_mul, Nat.cast_pow, hpow, mul_div_mul_right _ _ hpow_ne]
    exact lemma_17_random_linear_inverse_degree_lt hβ S
  · -- Show `∑_{U ≠ ∅} (2^|U| - 1) < 2^(2n)`.
    rw [← Finset.sum_div]
    refine div_lt_div_of_pos_right ?_ hSpos
    have hnat : ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅, (2 ^ U.card - 1) <
        2 ^ (2 * n) := by
      have hle : ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset.erase ∅, (2 ^ U.card - 1) ≤
          ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset, 2 ^ U.card - 1 := by
        have h0mem : ∅ ∈ (Finset.univ : Finset (Fin n)).powerset :=
          Finset.mem_powerset.2 (Finset.empty_subset _)
        rw [← Finset.add_sum_erase _ _ h0mem]
        simp only [Finset.card_empty, pow_zero, Nat.add_sub_cancel_left]
        exact Finset.sum_le_sum fun U _ => Nat.sub_le _ _
      have h3 : ∑ U ∈ (Finset.univ : Finset (Fin n)).powerset, 2 ^ U.card = 3 ^ n := by
        rw [Finset.sum_powerset_apply_card (f := fun k => 2 ^ k)]
        simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        have hadd := add_pow 2 1 n
        simp only [one_pow, mul_one, show (2 : ℕ) + 1 = 3 by norm_num] at hadd
        rw [hadd]
        exact Finset.sum_congr rfl fun k _ => mul_comm _ _
      have h3lt : 3 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by norm_num) n
      have h4eq : 4 ^ n = 2 ^ (2 * n) := by rw [pow_mul]; norm_num
      have h3pos : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
      omega
    exact_mod_cast hnat

/-- Existence corollary of Lemma 19 (`paper.md:362`): if `|S| ≥ 2^(2n)`, there exists `α ∈ S^n`
such that for *every* `U ⊆ [n]` (including `U = ∅`), `f_{α, U}` has full degree `|U|` and nonzero
coefficient on `∏_{i ∈ U} xᵢ`. -/
theorem lemma_19_exists_good_alpha {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} {β : F'}
    (hβ : β ∉ Set.range (algebraMap F F')) {S : Finset F} (hS : 2 ^ (2 * n) ≤ S.card) :
    ∃ α : Fin n → F, (∀ i, α i ∈ S) ∧
      ∀ U : Finset (Fin n),
        (restrictedLinearInversePoly α β U).totalDegree = U.card ∧
        (restrictedLinearInversePoly α β U).coeff (subsetDeg U) ≠ 0 := by
  classical
  have hSpos : 0 < S.card := lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hS
  have hSne : S.Nonempty := Finset.card_pos.1 hSpos
  have hbound := lemma_19_all_restrictions_full_degree (n := n) hβ hSne
  have hlt1 : (#{α ∈ Fintype.piFinset fun _ : Fin n => S |
        ∃ U : Finset (Fin n), U.Nonempty ∧
          (restrictedLinearInversePoly α β U).totalDegree < U.card}
            : ℚ≥0) / (#S ^ n : ℚ≥0) < 1 := by
    refine lt_of_le_of_lt hbound.1 (lt_of_lt_of_le hbound.2 ?_)
    rw [div_le_one (Nat.cast_pos.2 hSpos)]
    exact_mod_cast hS
  have hpow_pos : (0 : ℚ≥0) < (#S ^ n : ℚ≥0) := pow_pos (Nat.cast_pos.2 hSpos) n
  rw [div_lt_one hpow_pos] at hlt1
  have hcard_lt : #{α ∈ Fintype.piFinset fun _ : Fin n => S |
        ∃ U : Finset (Fin n), U.Nonempty ∧
          (restrictedLinearInversePoly α β U).totalDegree < U.card} <
      (Fintype.piFinset fun _ : Fin n => S).card := by
    rw [Fintype.card_piFinset_const]
    exact_mod_cast hlt1
  have hex : ∃ α ∈ Fintype.piFinset fun _ : Fin n => S,
      ¬ ∃ U : Finset (Fin n), U.Nonempty ∧
        (restrictedLinearInversePoly α β U).totalDegree < U.card := by
    by_contra hall
    push Not at hall
    have heq : (Fintype.piFinset fun _ : Fin n => S).filter (fun α =>
        ∃ U : Finset (Fin n), U.Nonempty ∧
          (restrictedLinearInversePoly α β U).totalDegree < U.card) =
        Fintype.piFinset fun _ : Fin n => S :=
      Finset.filter_true_of_mem hall
    rw [heq] at hcard_lt
    exact lt_irrefl _ hcard_lt
  obtain ⟨α, hαS, hgood⟩ := hex
  push Not at hgood
  refine ⟨α, Fintype.mem_piFinset.1 hαS, fun U => ?_⟩
  let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  have hdeg : (restrictedLinearInversePoly α β U).totalDegree = U.card := by
    rw [totalDegree_restrictedLinearInversePoly α β U e]
    refine le_antisymm (totalDegree_linearInversePoly_le _ _) ?_
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · simp
    · rw [← totalDegree_restrictedLinearInversePoly α β U e]
      exact hgood U hUne
  refine ⟨hdeg, ?_⟩
  rw [coeff_subsetDeg_restrictedLinearInversePoly α β U e,
    ← totalDegree_linearInversePoly_eq_iff _ hβ, ← totalDegree_restrictedLinearInversePoly α β U e]
  exact hdeg

/-- Clarification of the prose slip on `paper.md:362`: the leading coefficient `c` of `f_{α, U}`
lies in `F' \ {0}` rather than the subfield `F \ {0}` (already for `U = ∅`, `c = -β⁻¹ ∉ F`). -/
theorem lemma_19_coeff_not_in_subfield {F F' : Type*} [Field F] [Field F'] [Algebra F F']
    {n : ℕ} (α : Fin n → F) {β : F'} (hβ : β ∉ Set.range (algebraMap F F')) :
    (restrictedLinearInversePoly α β ∅).coeff (subsetDeg ∅) ∉ Set.range (algebraMap F F') := by
  classical
  let e : Fin (∅ : Finset (Fin n)).card ≃ (∅ : Finset (Fin n)) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  rw [coeff_subsetDeg_restrictedLinearInversePoly α β ∅ e]
  set p := linearInversePoly (fun j : Fin (∅ : Finset (Fin n)).card => α (e j).1) β
  have hcoeff : p.coeff (subsetDeg Finset.univ) = -β⁻¹ := by
    have h0 : subsetDeg (Finset.univ : Finset (Fin (∅ : Finset (Fin n)).card)) = 0 :=
      Finsupp.ext fun j => Fin.elim0 (Fin.cast Finset.card_empty j)
    rw [h0]
    let a0 : Fin (∅ : Finset (Fin n)).card → Bool := fun j =>
      Fin.elim0 (Fin.cast Finset.card_empty j)
    have hev : MvPolynomial.eval (bitPoint a0) p =
        (∑ i : Fin (∅ : Finset (Fin n)).card,
          algebraMap F F' (α (e i).1) * bitPoint a0 i - β)⁻¹ :=
      eval_bitPoint_linearInversePoly _ β a0
    have hconst : MvPolynomial.eval (bitPoint a0) p = p.coeff 0 := by
      rw [eval_eq']
      have hsub : p.support ⊆ {0} := fun d _ =>
        Finset.mem_singleton.2 (Finsupp.ext fun i => Fin.elim0 (Fin.cast Finset.card_empty i))
      by_cases hmem : (0 : Fin (∅ : Finset (Fin n)).card →₀ ℕ) ∈ p.support
      · rw [Finset.sum_eq_single 0 (fun d hd hne => absurd (Finset.mem_singleton.1 (hsub hd)) hne)
          (fun h => absurd hmem h)]
        rw [Finset.prod_eq_one (fun i _ => Fin.elim0 (Fin.cast Finset.card_empty i)), mul_one]
      · rw [Finset.sum_eq_zero (fun d hd => absurd (Finset.mem_singleton.1 (hsub hd))
            (fun h => hmem (h ▸ hd)))]
        exact (Finsupp.notMem_support_iff.1 hmem).symm
    rw [← hconst, hev]
    have hsum0 : (∑ i : Fin (∅ : Finset (Fin n)).card,
        algebraMap F F' (α (e i).1) * bitPoint a0 i) = 0 :=
      Finset.sum_eq_zero fun i _ => Fin.elim0 (Fin.cast Finset.card_empty i)
    rw [hsum0]
    simp
  rw [hcoeff]
  rintro ⟨c, hc⟩
  apply hβ
  refine ⟨-c⁻¹, ?_⟩
  have hβ0 : β ≠ 0 := fun h => hβ ⟨0, by simp [h]⟩
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc
    exact (neg_ne_zero.2 (inv_ne_zero hβ0)) hc.symm
  rw [map_neg, map_inv₀]
  have h1 : algebraMap F F' c = -β⁻¹ := hc
  rw [h1, inv_neg, inv_inv, neg_neg]

end Papers.lipics_icalp_2025_22
