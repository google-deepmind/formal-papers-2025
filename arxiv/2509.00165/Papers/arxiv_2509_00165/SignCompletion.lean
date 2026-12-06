module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Türkü Özlüm Çelik, Pierre A. Haas,
   Georgy Scholten, Kexin Wang, Giulio Zucal, "Strata of Ecological Coexistence via
   Grassmannians", arXiv:2509.00165, https://arxiv.org/abs/2509.00165. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.OrientedMatroid.Chirotope
public import Papers.arxiv_2509_00165.Grassmannian

import Mathlib.Basic.Sign.Basic

/-!
# Oriented Matroid Sign Completions and Open-Density Genericity

This module formalizes Definition 3.2 (`def:partial_sign`, repaired Equation (18) `eq:partialsign`),
Equation (19) (`ineq:3_term_gr_pl`), Corollary 3.3 (`thm:comb_grass_gs`), and Definition 3.4
(`def:signcompletion`) of `arXiv:2509.00165` (`main_update.tex`), together with the open-density /
genericity theorem closing the bridge between strict sign completions and unconditional ecological
impossibility (`IsImpossibleEcology σ`).

## Main declarations

- `partialSignAssignment`: Definition 3.2 (`def:partial_sign`, repaired Eq. (18)), prescribing the
  `1 + n²` signs of `p_{[1..n]}` and `p_{T_i ∪ {n+k}}` (with exact ascending-order sign
  `(-1)^(n - 1 - i)`).
- `extendSignToTuple`, `SatisfiesGrassmannPlucker3`, `SatisfiesFeasibilitySigns`,
  `SatisfiesStabilitySigns`, `IsValidSignCompletion`:
  Definition 3.4 (`def:signcompletion`), combining partial sign extension, feasibility sign
  positivity (Eq. (12)), stability sign positivity (repaired Eq. (16)), and 3-term oriented
  Grassmann–Plücker relations (Eq. (19)).
- `validSignCompletion_of_paramMatrix`:
  Corollary 3.3 (`thm:comb_grass_gs`), showing that any generic `(a, B) ∈ S_n(σ)` induces a valid
  sign completion via `OrientedMatroid.vectorChirotope`.
- `exists_validSignCompletion_of_nonempty`, `isImpossibleEcology_of_no_validSignCompletion`:
  open-density theorem proving that every nonempty feasible–stable stratum `S_n(σ)` contains a
  point with all `C(2n, n)` Plücker coordinates nonzero, so nonexistence of strict valid sign
  completions unconditionally implies `S_n(σ) = ∅`.
-/

public section

namespace Papers.arxiv_2509_00165

open Matrix Polynomial

/-! ### 1. Partial Sign Assignments and Valid Sign Completions -/

section SignCompletions

/-- The partial sign assignment `χ̄(σ)` assigning the `1 + n²` Plücker coordinates
`p_{[1,...,n]}` and `p_{T_i ∪ {n+k}}` (with exact sign `(-1)^(n - 1 - i)` in ascending column
order) and `none` (`?`) to all other bases. -/
@[expose] def partialSignAssignment {n : ℕ} (σ : EcologySignPattern n)
    (S : PluckerBasis n) : Option ℤˣ :=
  if S = leftBasis n then some (∏ i : Fin n, σ.a i)
  else
    match ((List.finRange n).flatMap fun i ↦ (List.finRange n).map fun k ↦ (i, k)).find?
        (fun ik ↦ decide (S = singleReplaceBasis ik.1 ik.2)) with
    | some ik => some ((-1 : ℤˣ) ^ (n - 1 - ik.1.val) * σ.B ik.1 ik.2 *
        ∏ m ∈ Finset.univ.erase ik.1, σ.a m)
    | none => none

theorem singleReplaceBasis_ne_leftBasis {n : ℕ} (i k : Fin n) :
    singleReplaceBasis i k ≠ leftBasis n := by
  intro h
  have hmem : Fin.natAdd n k ∈ (leftBasis n).1 := h ▸ Finset.mem_insert_self _ _
  simp only [leftBasis_val, Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding,
    Fin.castAddOrderEmb_apply, true_and] at hmem
  rcases hmem with ⟨c, hc⟩
  have := congrArg Fin.val hc
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  have := c.isLt; omega

theorem singleReplaceBasis_injective {n : ℕ} {i₁ k₁ i₂ k₂ : Fin n}
    (h : singleReplaceBasis i₁ k₁ = singleReplaceBasis i₂ k₂) : i₁ = i₂ ∧ k₁ = k₂ := by
  have hset : (singleReplaceBasis i₁ k₁).1 = (singleReplaceBasis i₂ k₂).1 := congrArg Subtype.val h
  have hk : k₁ = k₂ := by
    have hmem : Fin.natAdd n k₁ ∈ (singleReplaceBasis i₂ k₂).1 :=
      hset ▸ Finset.mem_insert_self _ _
    simp only [singleReplaceBasis_val, leftBasis_val, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, Fin.castAddOrderEmb_apply,
      true_and] at hmem
    rcases hmem with heq | ⟨_, c, hc⟩
    · exact Fin.natAdd_injective n _ heq
    · exfalso
      have := congrArg Fin.val hc
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := c.isLt; omega
  have hi : i₁ = i₂ := by
    by_contra hne
    have hmem : Fin.castAdd n i₂ ∈ (singleReplaceBasis i₁ k₁).1 := by
      simp only [singleReplaceBasis_val, leftBasis_val, Finset.mem_insert, Finset.mem_erase,
        Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, Fin.castAddOrderEmb_apply,
        true_and]
      right
      exact ⟨fun heq ↦ hne (Fin.ext (by simpa using congrArg Fin.val heq)).symm, i₂, rfl⟩
    rw [hset] at hmem
    simp only [singleReplaceBasis_val, Finset.mem_insert, Finset.mem_erase] at hmem
    rcases hmem with heq | ⟨hneq, _⟩
    · have := congrArg Fin.val heq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at this
      have := i₂.isLt; omega
    · exact hneq rfl
  exact ⟨hi, hk⟩

@[simp]
theorem partialSignAssignment_leftBasis {n : ℕ} (σ : EcologySignPattern n) :
    partialSignAssignment σ (leftBasis n) = some (∏ i : Fin n, σ.a i) := by
  simp [partialSignAssignment]

@[simp]
theorem partialSignAssignment_singleReplaceBasis {n : ℕ} (σ : EcologySignPattern n) (i k : Fin n) :
    partialSignAssignment σ (singleReplaceBasis i k) =
      some ((-1 : ℤˣ) ^ (n - 1 - i.val) * σ.B i k * ∏ m ∈ Finset.univ.erase i, σ.a m) := by
  unfold partialSignAssignment
  simp only [singleReplaceBasis_ne_leftBasis i k, ↓reduceIte]
  cases hfind : ((List.finRange n).flatMap fun i' ↦ (List.finRange n).map fun k' ↦ (i', k')).find?
      (fun ik ↦ decide (singleReplaceBasis i k = singleReplaceBasis ik.1 ik.2)) with
  | none =>
    exfalso
    have hmem : (i, k) ∈
        (List.finRange n).flatMap fun i' ↦ (List.finRange n).map fun k' ↦ (i', k') := by
      simp
    have := List.find?_eq_none.mp hfind (i, k) hmem
    simp at this
  | some ik =>
    have hpred := List.find?_some hfind
    simp only [decide_eq_true_eq] at hpred
    rcases singleReplaceBasis_injective hpred with ⟨h1, h2⟩
    simp [← h1, ← h2]

/-- Characterization of `partialSignAssignment σ S = some u`. -/
theorem partialSignAssignment_eq_some_iff {n : ℕ} (σ : EcologySignPattern n)
    (S : PluckerBasis n) (u : ℤˣ) :
    partialSignAssignment σ S = some u ↔
      (S = leftBasis n ∧ u = ∏ i : Fin n, σ.a i) ∨
        ∃ i k : Fin n, S = singleReplaceBasis i k ∧
          u = (-1 : ℤˣ) ^ (n - 1 - i.val) * σ.B i k * ∏ m ∈ Finset.univ.erase i, σ.a m := by
  constructor
  · intro hu
    unfold partialSignAssignment at hu
    split_ifs at hu with hL
    · left; exact ⟨hL, (Option.some.inj hu).symm⟩
    · cases hfind : ((List.finRange n).flatMap fun i' ↦
          (List.finRange n).map fun k' ↦ (i', k')).find?
          (fun ik ↦ decide (S = singleReplaceBasis ik.1 ik.2)) with
      | none => simp [hfind] at hu
      | some ik =>
        simp only [hfind, Option.some.injEq] at hu
        have hS := List.find?_some hfind
        simp only [decide_eq_true_eq] at hS
        exact Or.inr ⟨ik.1, ik.2, hS, hu.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨i, k, rfl, rfl⟩)
    · exact partialSignAssignment_leftBasis σ
    · exact partialSignAssignment_singleReplaceBasis σ i k

/-- Unique alternating extension of a sign map `χ : PluckerBasis n → ℤˣ` to all ordered `n`-tuples
`Fin n → Fin (n + n)` (returning `0` on repeated indices). -/
noncomputable def extendSignToTuple {n : ℕ} (χ : PluckerBasis n → ℤˣ)
    (f : Fin n → Fin (n + n)) : SignType :=
  if hf : Function.Injective f then
    let S : PluckerBasis n := ⟨Finset.univ.image f, by
      rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩
    let τ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective
        (fun r ↦ (S.1.orderIsoOfFin S.2).symm ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
        (by
          refine (Finite.injective_iff_bijective).mp fun r₁ r₂ h ↦ ?_
          have h1 := congrArg (fun x ↦ ((S.1.orderIsoOfFin S.2) x).1) h
          exact hf (by simpa using h1))
    SignType.sign (Equiv.Perm.sign τ : ℤ) * unitToSignType (χ S)
  else 0

theorem extendSignToTuple_def {n : ℕ} (χ : PluckerBasis n → ℤˣ) (f : Fin n → Fin (n + n)) :
    extendSignToTuple χ f =
      if hf : Function.Injective f then
        let S : PluckerBasis n := ⟨Finset.univ.image f, by
          rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩
        let τ : Equiv.Perm (Fin n) :=
          Equiv.ofBijective
            (fun r ↦ (S.1.orderIsoOfFin S.2).symm
              ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
            ((Finite.injective_iff_bijective).mp fun r₁ r₂ h ↦ hf (by
              simpa using congrArg (fun x ↦ ((S.1.orderIsoOfFin S.2) x).1) h))
        SignType.sign (Equiv.Perm.sign τ : ℤ) * unitToSignType (χ S)
      else 0 := by rfl

/-- Three-term oriented Grassmann–Plücker condition on a complete sign assignment
`χ : PluckerBasis n → ℤˣ`. -/
@[expose] def SatisfiesGrassmannPlucker3 {n : ℕ} (χ : PluckerBasis n → ℤˣ) : Prop :=
  2 ≤ n → ∀ (a b c d : Fin (n + n)) (γ : Fin (n - 2) → Fin (n + n)),
    0 ≤ extendSignToTuple χ (OrientedMatroid.prependTwo a d γ) *
        extendSignToTuple χ (OrientedMatroid.prependTwo b c γ) →
    0 ≤ extendSignToTuple χ (OrientedMatroid.prependTwo c d γ) *
        extendSignToTuple χ (OrientedMatroid.prependTwo a b γ) →
    0 ≤ extendSignToTuple χ (OrientedMatroid.prependTwo a c γ) *
        extendSignToTuple χ (OrientedMatroid.prependTwo b d γ)

/-- Feasibility sign constraint (from the Plücker steady-state sums and `p_{[n+1..2n]} > 0`):
for each species `i`, at least one term `(-1)^i χ({j} ∪ S_i)` is `+1`. -/
@[expose] def SatisfiesFeasibilitySigns {n : ℕ} (χ : PluckerBasis n → ℤˣ) : Prop :=
  ∀ i : Fin n, ∃ j : Fin n, (-1 : ℤˣ) ^ i.val * χ (feasBasis j i) = 1

/-- Stability sign constraint (from the mixed Plücker characteristic-polynomial expansion): for
each `i < n`, at least one summand in `c_i` has positive sign (for `i = 0`, this forces
`χ([n+1..2n]) = +1`). -/
@[expose] def SatisfiesStabilitySigns {n : ℕ} (σ : EcologySignPattern n)
    (χ : PluckerBasis n → ℤˣ) : Prop :=
  ∀ i : Fin n, ∃ I ∈ Finset.univ.powersetCard i.val,
    Equiv.Perm.sign (shufflePerm I) * (∏ j ∈ Iᶜ, σ.a j) * χ (mixedBasis I) * χ (leftBasis n) = 1

/-- A complete sign assignment `χ : PluckerBasis n → ℤˣ` is a *valid sign completion* of `σ` if it
extends `partialSignAssignment σ` and satisfies the feasibility sign constraints, stability sign
constraints, and 3-term Grassmann–Plücker relations. -/
@[expose] def IsValidSignCompletion {n : ℕ} (σ : EcologySignPattern n)
    (χ : PluckerBasis n → ℤˣ) : Prop :=
  (∀ S s, partialSignAssignment σ S = some s → χ S = s) ∧
  SatisfiesFeasibilitySigns χ ∧
  SatisfiesStabilitySigns σ χ ∧
  SatisfiesGrassmannPlucker3 χ

private lemma extendSignToTuple_eq_vectorChirotope {n : ℕ} {M : Matrix (Fin n) (Fin (n + n)) ℝ}
    (hrank : M.rank = n) (χ : PluckerBasis n → ℤˣ)
    (hmatch : ∀ S : PluckerBasis n, unitToSignType (χ S) = SignType.sign (pluckerCoord M S))
    (f : Fin n → Fin (n + n)) :
    extendSignToTuple χ f = OrientedMatroid.vectorChirotope M hrank f := by
  rw [OrientedMatroid.vectorChirotope_apply, extendSignToTuple]
  split_ifs with hf
  · let S : PluckerBasis n := ⟨Finset.univ.image f, by
      rw [Finset.card_image_of_injective _ hf, Finset.card_fin]⟩
    let τ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective
        (fun r ↦ (S.1.orderIsoOfFin S.2).symm ⟨f r, Finset.mem_image_of_mem f (Finset.mem_univ r)⟩)
        (by
          refine (Finite.injective_iff_bijective).mp fun r₁ r₂ h ↦ ?_
          have h1 := congrArg (fun x ↦ ((S.1.orderIsoOfFin S.2) x).1) h
          exact hf (by simpa using h1))
    have hf_eq : f = (S.emb : Fin n → Fin (n + n)) ∘ τ := by
      funext r
      change f r = ((S.1.orderIsoOfFin S.2) (τ r)).1
      simp [τ]
    have hdet : (M.submatrix id f).det = (Equiv.Perm.sign τ : ℤ) * pluckerCoord M S := by
      rw [hf_eq]
      exact Matrix.pluckerMinor_comp_perm M S.emb τ
    change SignType.sign (Equiv.Perm.sign τ : ℤ) * unitToSignType (χ S) =
      SignType.sign (M.submatrix id f).det
    rw [hmatch S, hdet, sign_mul, sign_intCast]
  · have h0 : (M.submatrix id f).det = 0 := Matrix.pluckerMinor_eq_zero_of_not_injective M f hf
    rw [h0, sign_zero]

/-- Any generic point `(a, B) ∈ S_n(σ)` whose parameter matrix `M = [diag(a) | B]` has all Plücker
coordinates nonzero induces a valid sign completion `χ` of `σ`. -/
theorem validSignCompletion_of_paramMatrix {n : ℕ} {σ : EcologySignPattern n}
    {a : Fin n → ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hmem : (a, B) ∈ feasibleStableStratum σ)
    (hgen : ∀ S : PluckerBasis n, pluckerCoord (paramMatrix a B) S ≠ 0) :
    ∃ χ : PluckerBasis n → ℤˣ, IsValidSignCompletion σ χ := by
  have hmem' := (mem_feasibleStableStratum_iff_steadyState σ a B).mp hmem
  rcases hmem' with ⟨hsign, hB_unit, hfeas, hstab⟩
  let M := paramMatrix a B
  let χ : PluckerBasis n → ℤˣ := fun S ↦ if 0 < pluckerCoord M S then 1 else -1
  have hmatch : ∀ S : PluckerBasis n, unitToSignType (χ S) = SignType.sign (pluckerCoord M S) := by
    intro S
    dsimp [χ]
    split_ifs with h
    · exact (sign_eq_one_iff.mpr h).symm
    · have hlt : pluckerCoord M S < 0 := lt_of_le_of_ne (le_of_not_gt h) (hgen S)
      exact (sign_eq_neg_one_iff.mpr hlt).symm
  have ha_ne : ∀ i, a i ≠ 0 := fun i hi ↦ by
    have := hsign.1 i
    rw [hi, sign_zero] at this
    rcases Int.units_eq_one_or (σ.a i) with h | h <;> simp [h] at this
  have hrank : M.rank = n := by
    refine le_antisymm (Matrix.rank_le_height M) ?_
    have hdet : (M.submatrix id (Fin.castAdd n)).det ≠ 0 := by
      have hunit := ((inPluckerChart_paramMatrix_iff a B).mpr ha_ne).isUnit_det.ne_zero
      have hsub : M.submatrix id (Fin.castAdd n) = M.pluckerSubmatrix (Fin.castAdd n) := by
        ext r c; simp [Matrix.pluckerSubmatrix_apply]
      rw [hsub]; exact hunit
    simpa using (Matrix.rank_of_det_ne_zero hdet).symm.trans_le (Matrix.rank_submatrix_le M id _)
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · -- 1. Extends partialSignAssignment σ
    intro S s hs
    apply unitToSignType_injective
    rw [hmatch S]
    unfold partialSignAssignment at hs
    split_ifs at hs with hleft
    · subst hleft
      have hs_eq : s = ∏ i : Fin n, σ.a i := Option.some.inj hs.symm
      rw [hs_eq, pluckerCoord_paramMatrix_leftBasis, sign_prod, unitToSignType_prod]
      exact Finset.prod_congr rfl fun i _ ↦ hsign.1 i
    · cases hfind : ((List.finRange n).flatMap fun i' ↦
          (List.finRange n).map fun k' ↦ (i', k')).find?
          (fun ik ↦ decide (S = singleReplaceBasis ik.1 ik.2)) with
      | none => simp [hfind] at hs
      | some ik =>
        simp only [hfind, Option.some.injEq] at hs
        have hS := List.find?_some hfind
        simp only [decide_eq_true_eq] at hS
        rw [← hs, hS, pluckerCoord_paramMatrix_singleReplace, sign_mul, sign_mul, sign_pow,
          sign_prod, show SignType.sign (-1 : ℝ) = unitToSignType (-1 : ℤˣ) by norm_num,
          hsign.2 ik.1 ik.2, Finset.prod_congr rfl (fun m _ ↦ hsign.1 m), ← unitToSignType_pow,
          ← unitToSignType_prod, ← unitToSignType_mul, ← unitToSignType_mul]
  · -- 2. Feasibility sign condition
    intro i
    have hpos : 0 < adjSteadyState a B i :=
      ((mem_feasibleStableStratum_iff_hurwitzStable σ a B).mp hmem).2.1 i
    rw [adjSteadyState_eq_sum_pluckerCoord, Finset.mul_sum] at hpos
    by_contra! hall
    have hle : ∑ j : Fin n, (-1 : ℝ) ^ i.val * pluckerCoord M (feasBasis j i) ≤ 0 := by
      refine Finset.sum_nonpos fun j _ ↦ ?_
      have hneg1 : (-1 : ℤˣ) ^ i.val * χ (feasBasis j i) = -1 := by
        rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ i.val * χ (feasBasis j i)) with h | h
        · exact absurd h (hall j)
        · exact h
      have hsign_term : SignType.sign ((-1 : ℝ) ^ i.val * pluckerCoord M (feasBasis j i)) = -1 := by
        rw [sign_mul, sign_pow, show SignType.sign (-1 : ℝ) = unitToSignType (-1 : ℤˣ) by norm_num,
          ← hmatch (feasBasis j i), ← unitToSignType_pow, ← unitToSignType_mul, hneg1]
        rfl
      exact (sign_eq_neg_one_iff.mp hsign_term).le
    linarith
  · -- 3. Stability sign condition
    intro i
    have hpos : 0 < (jacobian B (steadyState a B)).charpoly.coeff i.val :=
      charpoly_coeff_pos_of_isHurwitzStable hstab i.isLt.le
    rw [charpoly_jacobian_coeff_eq_sum_pluckerCoord ha_ne B (steadyState a B) i.isLt.le] at hpos
    by_contra! hall
    have hle : ∑ I ∈ Finset.univ.powersetCard i.val,
        ((Equiv.Perm.sign (shufflePerm I) : ℤ) : ℝ) *
          (∏ j ∈ Iᶜ, a j) * (∏ k ∈ Iᶜ, steadyState a B k) *
          (pluckerCoord M (mixedBasis I) / pluckerCoord M (leftBasis n)) ≤ 0 := by
      refine Finset.sum_nonpos fun I hI ↦ ?_
      have hneg1 : Equiv.Perm.sign (shufflePerm I) * (∏ j ∈ Iᶜ, σ.a j) *
          χ (mixedBasis I) * χ (leftBasis n) = -1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign (shufflePerm I) * (∏ j ∈ Iᶜ, σ.a j) *
            χ (mixedBasis I) * χ (leftBasis n)) with h | h
        · exact absurd h (hall I hI)
        · exact h
      have hx_prod_pos : 0 < ∏ k ∈ Iᶜ, steadyState a B k := Finset.prod_pos fun k _ ↦ hfeas k
      have ha_prod_sign : SignType.sign (∏ j ∈ Iᶜ, a j) = unitToSignType (∏ j ∈ Iᶜ, σ.a j) := by
        rw [sign_prod, unitToSignType_prod]
        exact Finset.prod_congr rfl fun j _ ↦ hsign.1 j
      have hdiv_sign :
          SignType.sign (pluckerCoord M (mixedBasis I) / pluckerCoord M (leftBasis n)) =
            unitToSignType (χ (mixedBasis I) * χ (leftBasis n)) := by
        rw [div_eq_mul_inv, sign_mul, sign_inv_real, ← hmatch (mixedBasis I),
          ← hmatch (leftBasis n), unitToSignType_mul]
      have hterm_sign : SignType.sign (((Equiv.Perm.sign (shufflePerm I) : ℤ) : ℝ) *
          (∏ j ∈ Iᶜ, a j) * (∏ k ∈ Iᶜ, steadyState a B k) *
          (pluckerCoord M (mixedBasis I) / pluckerCoord M (leftBasis n))) = -1 := by
        rw [sign_mul, sign_mul, sign_mul, sign_intCast, ha_prod_sign,
          sign_eq_one_iff.mpr hx_prod_pos, mul_one, hdiv_sign]
        change unitToSignType (Equiv.Perm.sign (shufflePerm I)) *
            unitToSignType (∏ j ∈ Iᶜ, σ.a j) *
            unitToSignType (χ (mixedBasis I) * χ (leftBasis n)) = -1
        rw [← unitToSignType_mul, ← unitToSignType_mul, ← mul_assoc, hneg1]
        rfl
      exact (sign_eq_neg_one_iff.mp hterm_sign).le
    linarith
  · -- 4. 3-term Grassmann–Plücker relations via OrientedMatroid.vectorChirotope
    intro hn a' b' c' d' γ h1 h2
    simp only [extendSignToTuple_eq_vectorChirotope hrank χ hmatch] at h1 h2 ⊢
    exact (OrientedMatroid.vectorChirotope M hrank).grassmannPlucker hn a' b' c' d' γ h1 h2

end SignCompletions

/-! ### 2. Open-Density / Genericity Theorem -/

section Genericity

private lemma exists_eval_ne_zero_of_isOpen_nonempty_fin :
    ∀ {m : ℕ} {U : Set (Fin m → ℝ)} (_ : IsOpen U) (_ : U.Nonempty)
      {p : MvPolynomial (Fin m) ℝ} (_ : p ≠ 0),
      ∃ x ∈ U, MvPolynomial.eval x p ≠ 0
  | 0, U, _, ⟨x, hx⟩, p, hp => by
    refine ⟨x, hx, ?_⟩
    have heq : ∀ q : MvPolynomial (Fin 0) ℝ,
        MvPolynomial.isEmptyRingEquiv ℝ (Fin 0) q = MvPolynomial.eval x q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C r => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg]
      | mul_X _ i _ => exact Fin.elim0 i
    intro h0
    apply hp
    apply (MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).injective
    rw [heq p, h0, map_zero]
  | m + 1, U, hU, ⟨x₀, hx₀⟩, p, hp => by
    let q : Polynomial (MvPolynomial (Fin m) ℝ) := MvPolynomial.finSuccEquiv ℝ m p
    have hq_ne : q ≠ 0 := fun h ↦ hp ((MvPolynomial.finSuccEquiv ℝ m).injective (by simp [q, h]))
    let k : ℕ := q.natDegree
    have hcoeff_ne : q.coeff k ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq_ne
    rw [Metric.isOpen_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU x₀ hx₀
    let V : Set (Fin m → ℝ) := Metric.ball (Fin.tail x₀) ε
    have hV_open : IsOpen V := Metric.isOpen_ball
    have hV_ne : V.Nonempty := ⟨Fin.tail x₀, Metric.mem_ball_self hε⟩
    obtain ⟨y, hy, hy_ne⟩ :=
      exists_eval_ne_zero_of_isOpen_nonempty_fin hV_open hV_ne hcoeff_ne
    let r : ℝ[X] := q.map (MvPolynomial.eval y)
    have hr_ne : r ≠ 0 := by
      intro hr0
      have := congrArg (fun f : ℝ[X] ↦ f.coeff k) hr0
      simp only [r, Polynomial.coeff_map, Polynomial.coeff_zero] at this
      exact hy_ne this
    have hinf : (Set.Ioo (x₀ 0 - ε) (x₀ 0 + ε)).Infinite := Set.Ioo_infinite (by linarith)
    have hfin : {t : ℝ | r.eval t = 0}.Finite := r.roots.toFinset.finite_toSet.subset fun t ht ↦ by
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hr_ne]
      exact ht
    obtain ⟨t, ht_mem, ht_ne⟩ := (hinf.sdiff hfin).nonempty
    refine ⟨Fin.cons t y, ?_, ?_⟩
    · apply hball
      rw [Metric.mem_ball, dist_pi_lt_iff hε]
      intro i
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simp only [Fin.cons_zero, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
      · exact (dist_pi_lt_iff hε).mp hy j
    · rw [MvPolynomial.eval_eq_eval_mv_eval']
      exact ht_ne

/-- Universal Plücker minor polynomial `det((paramMatrix aPoly BPoly)_S)` over
`MvPolynomial (ParamIdx n) ℝ`. -/
noncomputable def pluckerMinorPoly {n : ℕ} (S : PluckerBasis n) :
    MvPolynomial (ParamIdx n) ℝ :=
  pluckerCoord (paramMatrix (aPoly n) (BPoly n)) S

private lemma eval_pluckerMinorPoly {n : ℕ} (a : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (S : PluckerBasis n) :
    MvPolynomial.eval (paramHomeomorph n (a, B)) (pluckerMinorPoly S) =
      pluckerCoord (paramMatrix a B) S := by
  rw [pluckerMinorPoly, pluckerCoord_def, pluckerCoord_def, Matrix.pluckerMinor_def,
    Matrix.pluckerMinor_def, RingHom.map_det]
  congr 1
  ext r c
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.pluckerSubmatrix_apply,
    paramMatrix_apply]
  split_ifs with hlt
  · simp only [Matrix.diagonal_apply, aPoly_apply]
    split_ifs <;> simp
  · simp [BPoly_apply]

private lemma pluckerMinorPoly_ne_zero {n : ℕ} (S : PluckerBasis n) :
    pluckerMinorPoly S ≠ 0 := by
  let I : Finset (Fin n) := Finset.univ.filter fun i ↦ Fin.castAdd n i ∈ S.1
  let J : Finset (Fin n) := Finset.univ.filter fun j ↦ Fin.natAdd n j ∈ S.1
  have hS_split : S.1 = I.map (Fin.castAddOrderEmb n).toEmbedding ∪
      J.map (Fin.natAddOrderEmb n).toEmbedding := by
    ext x
    simp only [Finset.mem_union, Finset.mem_map, RelEmbedding.coe_toEmbedding,
      Fin.castAddOrderEmb_apply, Fin.natAddOrderEmb_apply, I, J, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases hlt : x.val < n
    · have hx : x = Fin.castAdd n ⟨x.val, hlt⟩ := by ext; simp
      rw [hx]
      constructor
      · intro hm; left; exact ⟨⟨x.val, hlt⟩, hm, rfl⟩
      · rintro (⟨i', hi', h⟩ | ⟨j', _, h⟩)
        · have : i' = ⟨x.val, hlt⟩ := Fin.ext (by simpa using congrArg Fin.val h)
          exact this ▸ hi'
        · exfalso; have := congrArg Fin.val h; simp at this; omega
    · have hx : x = Fin.natAdd n ⟨x.val - n, by omega⟩ := by ext; simp; omega
      rw [hx]
      constructor
      · intro hm; right; exact ⟨⟨x.val - n, by omega⟩, hm, rfl⟩
      · rintro (⟨i', _, h⟩ | ⟨j', hj', h⟩)
        · exfalso; have := congrArg Fin.val h; simp at this; have := i'.isLt; omega
        · have : j' = ⟨x.val - n, by omega⟩ := Fin.ext (by simpa using congrArg Fin.val h)
          exact this ▸ hj'
  have hdisj : Disjoint (I.map (Fin.castAddOrderEmb n).toEmbedding)
      (J.map (Fin.natAddOrderEmb n).toEmbedding) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding, Fin.castAddOrderEmb_apply,
      Fin.natAddOrderEmb_apply] at h1 h2
    rcases h1 with ⟨i, _, rfl⟩; rcases h2 with ⟨j, _, hj⟩
    have := congrArg Fin.val hj; simp at this; have := i.isLt; omega
  have hcard_eq : Iᶜ.card = J.card := by
    have h1 := S.2
    rw [hS_split, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map] at h1
    have h2 : I.card + Iᶜ.card = n := by rw [Finset.card_add_card_compl, Fintype.card_fin]
    omega
  let e : ↥(Iᶜ) ≃ ↥J := Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hcard_eq])
  let a : Fin n → ℝ := fun _ ↦ 1
  let B : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r c ↦
    if hr : r ∈ Iᶜ then if (e ⟨r, hr⟩).1 = c then 1 else 0 else 0
  have hdet_ne : pluckerCoord (paramMatrix a B) S ≠ 0 := by
    let colRow : Fin n → Fin n := fun c ↦
      if h : (S.emb c).val < n then ⟨(S.emb c).val, h⟩
      else
        let j : Fin n := ⟨(S.emb c).val - n, by have := (S.emb c).isLt; omega⟩
        if hj : j ∈ J then (e.symm ⟨j, hj⟩).1 else j
    have hcol_inj : Function.Injective colRow := by
      intro c₁ c₂ hEq
      have hm1 : S.emb c₁ ∈ S.1 := Finset.orderEmbOfFin_mem S.1 S.2 c₁
      have hm2 : S.emb c₂ ∈ S.1 := Finset.orderEmbOfFin_mem S.1 S.2 c₂
      apply S.emb.injective
      dsimp only [colRow] at hEq
      by_cases hlt1 : (S.emb c₁).val < n <;> by_cases hlt2 : (S.emb c₂).val < n
      · simp only [hlt1, hlt2, ↓reduceDIte] at hEq
        exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hEq)
      · exfalso
        have h1' : S.emb c₁ = Fin.castAdd n ⟨(S.emb c₁).val, hlt1⟩ := by ext; simp
        have h2' : S.emb c₂ =
            Fin.natAdd n ⟨(S.emb c₂).val - n, by have := (S.emb c₂).isLt; omega⟩ := by
          ext; simp; omega
        have hi1 : (⟨(S.emb c₁).val, hlt1⟩ : Fin n) ∈ I := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h1' ▸ hm1⟩
        have hj2 : (⟨(S.emb c₂).val - n, by have := (S.emb c₂).isLt; omega⟩ : Fin n) ∈ J := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h2' ▸ hm2⟩
        simp only [hlt1, hlt2, hj2, ↓reduceDIte] at hEq
        exact (Finset.mem_compl.mp (hEq ▸ (e.symm ⟨_, hj2⟩).2)) hi1
      · exfalso
        have h1' : S.emb c₁ =
            Fin.natAdd n ⟨(S.emb c₁).val - n, by have := (S.emb c₁).isLt; omega⟩ := by
          ext; simp; omega
        have h2' : S.emb c₂ = Fin.castAdd n ⟨(S.emb c₂).val, hlt2⟩ := by ext; simp
        have hj1 : (⟨(S.emb c₁).val - n, by have := (S.emb c₁).isLt; omega⟩ : Fin n) ∈ J := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h1' ▸ hm1⟩
        have hi2 : (⟨(S.emb c₂).val, hlt2⟩ : Fin n) ∈ I := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h2' ▸ hm2⟩
        simp only [hlt1, hlt2, hj1, ↓reduceDIte] at hEq
        exact (Finset.mem_compl.mp (hEq.symm ▸ (e.symm ⟨_, hj1⟩).2)) hi2
      · have h1' : S.emb c₁ =
            Fin.natAdd n ⟨(S.emb c₁).val - n, by have := (S.emb c₁).isLt; omega⟩ := by
          ext; simp; omega
        have h2' : S.emb c₂ =
            Fin.natAdd n ⟨(S.emb c₂).val - n, by have := (S.emb c₂).isLt; omega⟩ := by
          ext; simp; omega
        have hj1 : (⟨(S.emb c₁).val - n, by have := (S.emb c₁).isLt; omega⟩ : Fin n) ∈ J := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h1' ▸ hm1⟩
        have hj2 : (⟨(S.emb c₂).val - n, by have := (S.emb c₂).isLt; omega⟩ : Fin n) ∈ J := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h2' ▸ hm2⟩
        simp only [hlt1, hlt2, hj1, hj2, ↓reduceDIte] at hEq
        have heq_sub : e.symm ⟨_, hj1⟩ = e.symm ⟨_, hj2⟩ := Subtype.ext hEq
        have hj_eq : (S.emb c₁).val - n = (S.emb c₂).val - n :=
          congrArg (fun x : ↥J ↦ x.1.val) (e.symm.injective heq_sub)
        exact Fin.ext (by omega)
    let π : Equiv.Perm (Fin n) :=
      Equiv.ofBijective colRow (Finite.injective_iff_bijective.mp hcol_inj)
    have hmat : ((paramMatrix a B).pluckerSubmatrix S.emb).submatrix π id = 1 := by
      ext c₁ c₂
      simp only [Matrix.submatrix_apply, id_eq, Matrix.pluckerSubmatrix_apply, Matrix.one_apply,
        paramMatrix_apply]
      have hm2 : S.emb c₂ ∈ S.1 := Finset.orderEmbOfFin_mem S.1 S.2 c₂
      by_cases hlt2 : (S.emb c₂).val < n
      · simp only [hlt2, ↓reduceDIte, Matrix.diagonal_apply]
        have hπ2 : π c₂ = ⟨(S.emb c₂).val, hlt2⟩ := by simp [π, colRow, hlt2]
        rw [← hπ2]
        by_cases hc : c₁ = c₂ <;> simp [hc, a]
      · simp only [hlt2, ↓reduceDIte, B, Matrix.of_apply]
        have h2' : S.emb c₂ =
            Fin.natAdd n ⟨(S.emb c₂).val - n, by have := (S.emb c₂).isLt; omega⟩ := by
          ext; simp; omega
        have hj2 : (⟨(S.emb c₂).val - n, by have := (S.emb c₂).isLt; omega⟩ : Fin n) ∈ J := by
          rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, h2' ▸ hm2⟩
        have hπ2 : π c₂ = (e.symm ⟨_, hj2⟩).1 := by simp [π, colRow, hlt2, hj2]
        by_cases hc : c₁ = c₂
        · subst hc
          have hr : π c₁ ∈ Iᶜ := hπ2 ▸ (e.symm ⟨_, hj2⟩).2
          have heval : (e ⟨π c₁, hr⟩).1 =
              ⟨(S.emb c₁).val - n, by have := (S.emb c₁).isLt; omega⟩ := by
            have hsub : (⟨π c₁, hr⟩ : ↥(Iᶜ)) = e.symm ⟨_, hj2⟩ := Subtype.ext hπ2
            rw [hsub, Equiv.apply_symm_apply]
          simp [hr, heval]
        · simp only [hc, ↓reduceIte]
          split_ifs with hr heq
          · exfalso
            have hsub : e ⟨π c₁, hr⟩ = ⟨_, hj2⟩ := Subtype.ext heq
            have hπ1 : π c₁ = (e.symm ⟨_, hj2⟩).1 := by rw [← hsub, Equiv.symm_apply_apply]
            exact hc (π.injective (hπ1.trans hπ2.symm))
          · rfl
          · rfl
    have hdet1 : (((paramMatrix a B).pluckerSubmatrix S.emb).submatrix π id).det = 1 := by
      rw [hmat, Matrix.det_one]
    rw [Matrix.det_permute] at hdet1
    intro h0
    rw [pluckerCoord_def, Matrix.pluckerMinor_def] at h0
    rw [h0, mul_zero] at hdet1
    norm_num at hdet1
  intro hzero
  have h1 := eval_pluckerMinorPoly a B S
  rw [hzero, map_zero] at h1
  exact hdet_ne h1.symm

/-- **Open-Density / Genericity Theorem**: every nonempty feasible–stable stratum `S_n(σ)`
contains a generic point `(a, B)` whose parameter matrix `[diag(a) | B]` has all `C(2n, n)`
Plücker coordinates strictly nonzero, and therefore admits a strict valid sign completion
`χ : PluckerBasis n → ℤˣ`. -/
theorem exists_validSignCompletion_of_nonempty {n : ℕ} {σ : EcologySignPattern n}
    (hne : (feasibleStableStratum σ).Nonempty) :
    ∃ χ : PluckerBasis n → ℤˣ, IsValidSignCompletion σ χ := by
  let P : MvPolynomial (ParamIdx n) ℝ := ∏ S : PluckerBasis n, pluckerMinorPoly S
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun S _ ↦ pluckerMinorPoly_ne_zero S
  let e := Fintype.equivFin (ParamIdx n)
  let U : Set (Fin (Fintype.card (ParamIdx n)) → ℝ) :=
    (fun x ↦ (paramHomeomorph n).symm (x ∘ e)) ⁻¹' feasibleStableStratum σ
  have hU_open : IsOpen U := (isOpen_feasibleStableStratum σ).preimage
    ((paramHomeomorph n).symm.continuous.comp (continuous_pi fun i ↦ continuous_apply (e i)))
  have hU_ne : U.Nonempty := by
    obtain ⟨p, hp⟩ := hne
    refine ⟨paramHomeomorph n p ∘ e.symm, ?_⟩
    change (paramHomeomorph n).symm (fun i ↦ paramHomeomorph n p (e.symm (e i))) ∈
      feasibleStableStratum σ
    simpa using hp
  let pFin : MvPolynomial (Fin (Fintype.card (ParamIdx n))) ℝ := MvPolynomial.rename e P
  have hpFin_ne : pFin ≠ 0 := fun h ↦
    hP_ne ((MvPolynomial.rename_injective e e.injective) (by simpa [pFin] using h))
  obtain ⟨x, hxU, hxP⟩ := exists_eval_ne_zero_of_isOpen_nonempty_fin hU_open hU_ne hpFin_ne
  rcases hab : (paramHomeomorph n).symm (x ∘ e) with ⟨a, B⟩
  have hmem : (a, B) ∈ feasibleStableStratum σ := by simpa [U, hab] using hxU
  have heq_x : paramHomeomorph n (a, B) = x ∘ e := by
    rw [← hab, (paramHomeomorph n).apply_symm_apply]
  have hP_eval : MvPolynomial.eval (paramHomeomorph n (a, B)) P ≠ 0 := by
    rw [heq_x, ← MvPolynomial.eval_rename]
    exact hxP
  have hgen : ∀ S : PluckerBasis n, pluckerCoord (paramMatrix a B) S ≠ 0 := by
    intro S
    rw [← eval_pluckerMinorPoly a B S]
    rw [map_prod, Finset.prod_ne_zero_iff] at hP_eval
    exact hP_eval S (Finset.mem_univ S)
  exact validSignCompletion_of_paramMatrix hmem hgen

/-- **Unconditional Impossibility Bridge**: if a sign pattern `σ` admits no strict valid sign
completion `χ : PluckerBasis n → ℤˣ`, then `S_n(σ) = ∅` (`IsImpossibleEcology σ`). -/
theorem isImpossibleEcology_of_no_validSignCompletion {n : ℕ} {σ : EcologySignPattern n}
    (hno : ∀ χ : PluckerBasis n → ℤˣ, ¬ IsValidSignCompletion σ χ) :
    IsImpossibleEcology σ := by
  rw [isImpossibleEcology_iff, Set.eq_empty_iff_forall_notMem]
  intro p hp
  obtain ⟨χ, hχ⟩ := exists_validSignCompletion_of_nonempty ⟨p, hp⟩
  exact hno χ hχ

end Genericity

end Papers.arxiv_2509_00165
