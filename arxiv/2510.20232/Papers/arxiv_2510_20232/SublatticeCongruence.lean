module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khai-Hoan Nguyen-Dang, Nguyen Thai Hung,
   "α-monogeneity of pure number fields: criterion and density", arXiv:2510.20232v3,
   https://arxiv.org/abs/2510.20232v2, DOI: https://doi.org/10.1142/S1793042126501228. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2510_20232.Criterion
public import TauCeti.NumberTheory.NumberField.Index.Basic
public import TauCeti.NumberTheory.NumberField.Monogenic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Index Bounds and Sublattice Congruence Modulo Ramified Primes

Establishes the index divisibility and sublattice power-residue congruence underlying
Corollary `\label{cor:intro-comparison}` (2) and (3) for $n \ge 3$ under standard Lean axioms.

When $K = \mathbb{Q}(\alpha)$ is a monogenic pure number field ($\alpha^n = m$ squarefree,
$n \ge 3$) with $I = [\mathcal{O}_K : \mathbb{Z}[\alpha]] > 1$ and $M = n(n - 1)/2$, we prove
$\gcd(I, m) = 1$, $I^2 \mid n^n$, and for every prime $q \mid m$ that $\pm I^{M - 1}$ is an
$M$-th power modulo $q$.

## Main declarations

* `Papers.«arxiv-2510.20232».monogenicObstructionParamSet`: the set of integers $m$ coprime to $I$
  satisfying $\pm I^{M - 1} \equiv c_1^M \pmod{q}$ at every prime $q \mid m$.
* `Papers.«arxiv-2510.20232».index_coprime_and_sq_dvd_pow`: proves $\gcd(I, |m|) = 1$ and
  $I^2 \mid n^n$ for squarefree $m$.
* `Papers.«arxiv-2510.20232».exists_modEq_pow_of_isPureGenerator_of_isMonogenic`: derives
  $\pm I^{M - 1} \equiv c_1^M \pmod{q}$ via the transition matrix between power bases of
  $\mathcal{O}_K$ and $\mathbb{Z}[\alpha]$.
* `Papers.«arxiv-2510.20232».exists_index_mem_monogenicObstructionParamSet`: packages the finite
  obstruction dichotomy $1 < I$, $I^2 \mid n^n$, and $m \in \mathrm{monogenicObstructionParamSet}$.

## Source correspondence

From `revised_IJNT_2.tex`, Section `\label{sec:intro}`:
* `\label{cor:intro-comparison}` (2) and (3) (sublattice congruence input):
  `index_coprime_and_sq_dvd_pow`, `exists_modEq_pow_of_isPureGenerator_of_isMonogenic`,
  `exists_index_mem_monogenicObstructionParamSet`.
-/

@[expose] public section

namespace Papers.arxiv_2510_20232

open Polynomial NumberField TauCeti.NumberField

/-! ### Index Bounds and Sublattice Power-Residue Congruence -/

section SublatticeCongruence

/-- Parameter set of integers $m$ coprime to $I$ such that at every prime $q \mid m$,
$\pm I^{M - 1}$ is an $M$-th power modulo $q$, where $M = n(n - 1)/2$. -/
def monogenicObstructionParamSet (n I : ℕ) : Set ℤ :=
  let M := n * (n - 1) / 2
  {m : ℤ | I.Coprime m.natAbs ∧ ∀ q : ℕ, q.Prime → (q : ℤ) ∣ m →
    ∃ c₁ : ℤ, (I : ZMod q) ^ (M - 1) = (c₁ : ZMod q) ^ M ∨
      -((I : ZMod q) ^ (M - 1)) = (c₁ : ZMod q) ^ M}

/-- Definitional unfolding of `monogenicObstructionParamSet`. -/
theorem monogenicObstructionParamSet_def (n I : ℕ) :
    monogenicObstructionParamSet n I =
      let M := n * (n - 1) / 2
      {m : ℤ | I.Coprime m.natAbs ∧ ∀ q : ℕ, q.Prime → (q : ℤ) ∣ m →
        ∃ c₁ : ℤ, (I : ZMod q) ^ (M - 1) = (c₁ : ZMod q) ^ M ∨
          -((I : ZMod q) ^ (M - 1)) = (c₁ : ZMod q) ^ M} := rfl

/-- Membership characterization for `monogenicObstructionParamSet`. -/
@[simp, grind =]
theorem mem_monogenicObstructionParamSet_iff {n I : ℕ} {m : ℤ} :
    m ∈ monogenicObstructionParamSet n I ↔
      I.Coprime m.natAbs ∧ ∀ q : ℕ, q.Prime → (q : ℤ) ∣ m →
        ∃ c₁ : ℤ, (I : ZMod q) ^ (n * (n - 1) / 2 - 1) = (c₁ : ZMod q) ^ (n * (n - 1) / 2) ∨
          -((I : ZMod q) ^ (n * (n - 1) / 2 - 1)) = (c₁ : ZMod q) ^ (n * (n - 1) / 2) :=
  Iff.rfl

/-- When `m` is squarefree, every prime dividing `I = [𝓞 K : ℤ[α]]` is coprime to `m`, and
`I ^ 2 ∣ n ^ n`. -/
theorem index_coprime_and_sq_dvd_pow {n : ℕ} {m : ℤ} {K : Type*} [Field K] [NumberField K]
    {α : 𝓞 K} (h : IsPureGenerator n m α) (hsq : Squarefree m) :
    h.toIntegralPrimitiveElement.index.Coprime m.natAbs ∧
      h.toIntegralPrimitiveElement.index ^ 2 ∣ n ^ n := by
  set I := h.toIntegralPrimitiveElement.index
  have hcop : I.Coprime m.natAbs := by
    refine Nat.coprime_of_dvd fun p hp hpI hpm ↦ ?_
    have hsup := (prime_dvd_index_iff_prime_support h p).mp ⟨hp, hpI⟩
    have hpmZ : (p : ℤ) ∣ m := Int.natCast_dvd.mpr hpm
    rcases hsup with ⟨_, hm2⟩ | ⟨_, _, hmp2⟩
    · have hp2 : (p : ℤ) ^ 2 ∣ m := by
        rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl] at hm2
        exact pow_dvd_iff_le_emultiplicity.mpr hm2
      rw [sq] at hp2
      exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hsq (p : ℤ) hp2)
    · have hp2mZ : ¬ (p : ℤ) ^ 2 ∣ m := by
        rw [sq]
        intro h2
        exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hsq (p : ℤ) h2)
      have h1 : emultiplicity (p : ℤ) (m ^ p - m) = 1 := by
        have h1le : 1 ≤ emultiplicity (p : ℤ) m := by
          rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, ← pow_dvd_iff_le_emultiplicity, pow_one]
          exact hpmZ
        have hlt : emultiplicity (p : ℤ) m < 2 := by
          by_contra hge
          apply hp2mZ
          rw [show (2 : ℕ∞) = ((2 : ℕ) : ℕ∞) from rfl] at hge
          exact pow_dvd_iff_le_emultiplicity.mpr (not_lt.mp hge)
        have hm1 : emultiplicity (p : ℤ) m = 1 :=
          le_antisymm (Order.le_of_lt_add_one hlt) h1le
        have hpm_iff := emultiplicity_pow_prime_pow_sub_of_emultiplicity_eq_one hp le_rfl hm1
        exact hpm_iff.2
      rw [h1] at hmp2
      exact absurd hmp2 (by norm_num)
  refine ⟨hcop, ?_⟩
  have hdisc := discr_pure_eq_index_sq_mul_discr h
  have hdvdZ : (I : ℤ) ^ 2 ∣ (n : ℤ) ^ n * m ^ (n - 1) := by
    refine ⟨(-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * NumberField.discr K, ?_⟩
    have hmul : (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc
      (n : ℤ) ^ n * m ^ (n - 1) =
          (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) *
            ((-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * (n : ℤ) ^ n * m ^ (n - 1)) := by
          rw [← mul_assoc, ← mul_assoc, hmul, one_mul]
      _ = (-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * ((I : ℤ) ^ 2 * NumberField.discr K) := by
          rw [hdisc]
      _ = (I : ℤ) ^ 2 * ((-1 : ℤ) ^ ((n - 1) * (n - 2) / 2) * NumberField.discr K) := by ring
  have hdvdN : I ^ 2 ∣ n ^ n * m.natAbs ^ (n - 1) := by
    rw [← Int.natAbs_dvd_natAbs] at hdvdZ
    simpa [Int.natAbs_mul, Int.natAbs_pow] using hdvdZ
  exact ((hcop.pow_left 2).pow_right (n - 1)).dvd_of_dvd_mul_right hdvdN

private lemma nat_sum_range (n : ℕ) : ∑ j ∈ Finset.range n, j = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.add_sub_cancel]
    cases k with
    | zero => simp
    | succ m =>
      have h2 : (m + 2) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      rw [show m + 1 - 1 = m from rfl, h2, Nat.add_mul_div_left _ _ zero_lt_two]

private lemma sum_fin_val (n : ℕ) : ∑ j : Fin n, (j : ℕ) = n * (n - 1) / 2 := by
  rw [← nat_sum_range n, ← Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n]

/-- For a monogenic pure field `K = ℚ(α)` (`3 ≤ n`) with index `I = [𝓞 K : ℤ[α]]`, every `q : ℕ`
with `(q : ℤ) ∣ m` satisfies `± I ^ (M - 1) ≡ c₁ ^ M (mod q)` for some `c₁ : ℤ`, where
`M = n * (n - 1) / 2`. -/
theorem exists_modEq_pow_of_isPureGenerator_of_isMonogenic {n : ℕ} (hn : 3 ≤ n) {m : ℤ}
    {K : Type*} [Field K] [NumberField K] {α : 𝓞 K} (h : IsPureGenerator n m α)
    (hmono : IsMonogenic K) {q : ℕ} (hqm : (q : ℤ) ∣ m) :
    let I := h.toIntegralPrimitiveElement.index
    let M := n * (n - 1) / 2
    ∃ c₁ : ℤ, (I : ZMod q) ^ (M - 1) = (c₁ : ZMod q) ^ M ∨
      -((I : ZMod q) ^ (M - 1)) = (c₁ : ZMod q) ^ M := by
  classical
  set I := h.toIntegralPrimitiveElement.index
  set M := n * (n - 1) / 2
  have hI_pos : 0 < I := IntegralPrimitiveElement.index_pos h.toIntegralPrimitiveElement
  have hM_pos : 1 ≤ M := by
    refine Nat.le_div_iff_mul_le zero_lt_two |>.mpr ?_
    have h1 : 2 ≤ n - 1 := by omega
    calc 1 * 2 = 2 := by norm_num
      _ ≤ 3 * 2 := by norm_num
      _ ≤ n * (n - 1) := Nat.mul_le_mul hn h1
  rw [isMonogenic_def] at hmono
  obtain ⟨θ, hθ⟩ := hmono
  let S₂ : Subalgebra ℤ (𝓞 K) := Algebra.adjoin ℤ {α}
  let L₂ : AddSubgroup (𝓞 K) := S₂.toSubmodule.toAddSubgroup
  let pbα := Algebra.adjoin.powerBasis' α.isIntegral
  have hdimα : pbα.dim = n := by
    rw [Algebra.adjoin.powerBasis'_dim, h.minpoly_int, Polynomial.natDegree_X_pow_sub_C]
  let bα : Module.Basis (Fin n) ℤ S₂ := pbα.basis.reindex (finCongr hdimα)
  have hbα_apply : ∀ j : Fin n, (bα j : 𝓞 K) = α ^ (j : ℕ) := fun j ↦ by
    dsimp only [bα]
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow, Subalgebra.coe_pow]
    rw [show (pbα.gen : 𝓞 K) = α from
      congrArg Subtype.val (Algebra.adjoin.powerBasis'_gen α.isIntegral)]
    rfl
  have hθ_rat : Algebra.adjoin ℚ {(θ : K)} = ⊤ :=
    adjoin_rat_eq_top_of_adjoin_int_eq_top hθ
  let tθ : IntegralPrimitiveElement K := ⟨θ, hθ_rat⟩
  let pbθ := Algebra.adjoin.powerBasis' θ.isIntegral
  have hdimθ : pbθ.dim = n := by
    have hfr := tθ.finrank_adjoin
    rw [IntegralPrimitiveElement.adjoin_def, (Algebra.adjoin.powerBasis' θ.isIntegral).finrank]
      at hfr
    rw [hfr, NumberField.RingOfIntegers.rank K, h.finrank_eq]
  let eTop : Algebra.adjoin ℤ ({θ} : Set (𝓞 K)) ≃ₗ[ℤ] 𝓞 K :=
    LinearEquiv.ofTop (Algebra.adjoin ℤ ({θ} : Set (𝓞 K))).toSubmodule
      (Algebra.toSubmodule_eq_top.mpr hθ)
  let bθ : Module.Basis (Fin n) ℤ (𝓞 K) :=
    (pbθ.basis.reindex (finCongr hdimθ)).map eTop
  have hbθ_apply : ∀ j : Fin n, bθ j = θ ^ (j : ℕ) := fun j ↦ by
    dsimp only [bθ]
    rw [Module.Basis.map_apply, Module.Basis.reindex_apply]
    change ((pbθ.basis ((finCongr hdimθ).symm j) : Algebra.adjoin ℤ ({θ} : Set (𝓞 K))) : 𝓞 K) =
      θ ^ (j : ℕ)
    rw [PowerBasis.basis_eq_pow, Subalgebra.coe_pow]
    rw [show (pbθ.gen : 𝓞 K) = θ from
      congrArg Subtype.val (Algebra.adjoin.powerBasis'_gen θ.isIntegral)]
    rfl
  have hIθ_mem : (I : ℤ) • θ ∈ S₂ := by
    let N := h.toIntegralPrimitiveElement.adjoin.toSubmodule
    let _ : Fintype (𝓞 K ⧸ N) := Fintype.ofFinite _
    have hcard : Nat.card (𝓞 K ⧸ N) = Fintype.card (𝓞 K ⧸ N) := Nat.card_eq_fintype_card
    have hq0 : I • N.mkQ θ = 0 := by
      rw [show I = Nat.card (𝓞 K ⧸ N) from
        IntegralPrimitiveElement.index_def h.toIntegralPrimitiveElement, hcard]
      obtain ⟨d, hd⟩ := addOrderOf_dvd_card (x := N.mkQ θ)
      rw [hd, mul_nsmul, addOrderOf_nsmul_eq_zero, smul_zero]
    rw [← map_nsmul, Submodule.mkQ_apply, ← natCast_zsmul] at hq0
    have hmem_adj : (I : ℤ) • θ ∈ h.toIntegralPrimitiveElement.adjoin :=
      (Submodule.Quotient.mk_eq_zero N).mp hq0
    rwa [IntegralPrimitiveElement.adjoin_def, h.coe_toIntegralPrimitiveElement] at hmem_adj
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let c : Fin n → ℤ := fun i ↦ bα.repr ⟨(I : ℤ) • θ, hIθ_mem⟩ i
  let c₀ : ℤ := c i₀
  let c₁ : ℤ := c i₁
  let θ' : 𝓞 K := (I : ℤ) • θ - (c₀ : 𝓞 K)
  have hθ'_mem : θ' ∈ S₂ :=
    S₂.sub_mem hIθ_mem (S₂.intCast_mem c₀)
  have hθ'_rat : Algebra.adjoin ℚ {(θ' : K)} = ⊤ := by
    rw [eq_top_iff, ← hθ_rat, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
    have hθ'K : (θ' : K) = (I : K) * (θ : K) - (c₀ : K) := by
      simp only [θ', map_sub, zsmul_eq_mul, map_intCast, RingOfIntegers.coe_eq_algebraMap]
      norm_cast
    have hIK : (I : K) ≠ 0 := Nat.cast_ne_zero.mpr hI_pos.ne'
    have hθ_eq : (θ : K) = algebraMap ℚ K (I : ℚ)⁻¹ * ((θ' : K) + algebraMap ℚ K (c₀ : ℚ)) := by
      rw [hθ'K, map_inv₀, map_natCast, map_intCast]
      field_simp [hIK]
      ring
    rw [hθ_eq]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
      (Subalgebra.add_mem _ (Algebra.subset_adjoin (Set.mem_singleton _))
        (Subalgebra.algebraMap_mem _ _))
  let tθ' : IntegralPrimitiveElement K := ⟨θ', hθ'_rat⟩
  let S₁ : Subalgebra ℤ (𝓞 K) := Algebra.adjoin ℤ {θ'}
  let L₁ : AddSubgroup (𝓞 K) := S₁.toSubmodule.toAddSubgroup
  let pbθ' := Algebra.adjoin.powerBasis' θ'.isIntegral
  have hdimθ' : pbθ'.dim = n := by
    have hfr := tθ'.finrank_adjoin
    rw [IntegralPrimitiveElement.adjoin_def, (Algebra.adjoin.powerBasis' θ'.isIntegral).finrank]
      at hfr
    rw [hfr, NumberField.RingOfIntegers.rank K, h.finrank_eq]
  let bθ' : Module.Basis (Fin n) ℤ S₁ := pbθ'.basis.reindex (finCongr hdimθ')
  have hbθ'_apply : ∀ j : Fin n, (bθ' j : 𝓞 K) = θ' ^ (j : ℕ) := fun j ↦ by
    dsimp only [bθ']
    rw [Module.Basis.reindex_apply]
    change ((pbθ'.basis ((finCongr hdimθ').symm j) : Algebra.adjoin ℤ ({θ'} : Set (𝓞 K))) :
      𝓞 K) = θ' ^ (j : ℕ)
    rw [PowerBasis.basis_eq_pow, Subalgebra.coe_pow]
    rw [show (pbθ'.gen : 𝓞 K) = θ' from
      congrArg Subtype.val (Algebra.adjoin.powerBasis'_gen θ'.isIntegral)]
    rfl
  have hL₁_le_L₂ : L₁ ≤ L₂ := by
    intro x hx
    exact (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hθ'_mem) : S₁ ≤ S₂) hx
  have hL₁_index : L₁.index = I ^ M := by
    rw [AddSubgroup.index_eq_natAbs_det bθ L₁ bθ']
    let A : Matrix (Fin n) (Fin n) ℤ := bθ.toMatrix (fun j : Fin n ↦ (bθ' j : 𝓞 K))
    have hpow_expr : ∀ j : Fin n, θ' ^ (j : ℕ) =
        ∑ k ∈ Finset.range ((j : ℕ) + 1),
          (if hk : k < n then
            ((I : ℤ) ^ k * (-c₀) ^ ((j : ℕ) - k) * (Nat.choose (j : ℕ) k : ℤ)) • bθ ⟨k, hk⟩
          else 0) := fun j ↦ by
      have hsub : θ' = (I : ℤ) • θ + (-((c₀ : ℤ) : 𝓞 K)) := sub_eq_add_neg _ _
      rw [hsub, add_pow]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkj : k ≤ (j : ℕ) := Finset.mem_range_succ_iff.mp hk
      have hkn : k < n := lt_of_le_of_lt hkj j.isLt
      rw [dite_eq_left hkn, hbθ_apply, Fin.val_mk, smul_pow, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      ring
    have hA_entry : ∀ i j : Fin n, A i j =
        if (i : ℕ) ≤ (j : ℕ) then
          (I : ℤ) ^ (i : ℕ) * (-c₀) ^ ((j : ℕ) - (i : ℕ)) *
            (Nat.choose (j : ℕ) (i : ℕ) : ℤ)
        else 0 := fun i j ↦ by
      change bθ.toMatrix (fun j : Fin n ↦ (bθ' j : 𝓞 K)) i j = _
      rw [Module.Basis.toMatrix_apply, hbθ'_apply, hpow_expr j, map_sum, Finset.sum_apply']
      by_cases hij : (i : ℕ) ≤ (j : ℕ)
      · rw [ite_eq_left hij, Finset.sum_eq_single (i : ℕ)]
        · rw [dite_eq_left i.isLt, map_zsmul, bθ.repr_self, Finsupp.smul_single, smul_eq_mul,
            mul_one, Finsupp.single_eq_same]
        · intro k hk hki
          have hkj : k ≤ (j : ℕ) := Finset.mem_range_succ_iff.mp hk
          have hkn : k < n := lt_of_le_of_lt hkj j.isLt
          have hne : i ≠ (⟨k, hkn⟩ : Fin n) := fun heq ↦ hki (congrArg Fin.val heq).symm
          rw [dite_eq_left hkn, map_zsmul, bθ.repr_self, Finsupp.smul_single, smul_eq_mul,
            mul_one, Finsupp.single_eq_of_ne hne]
        · intro hi_not; exact absurd (Finset.mem_range_succ_iff.mpr hij) hi_not
      · rw [ite_eq_right hij]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkj : k ≤ (j : ℕ) := Finset.mem_range_succ_iff.mp hk
        have hkn : k < n := lt_of_le_of_lt hkj j.isLt
        have hki : i ≠ (⟨k, hkn⟩ : Fin n) := fun heq ↦ hij (by rw [congrArg Fin.val heq]; exact hkj)
        rw [dite_eq_left hkn, map_zsmul, bθ.repr_self, Finsupp.smul_single, smul_eq_mul,
          mul_one, Finsupp.single_eq_of_ne hki]
    have hA_tri : A.BlockTriangular id := fun i j hij ↦ by
      have hij' : (j : ℕ) < (i : ℕ) := hij
      rw [hA_entry, ite_eq_right (by omega : ¬ (i : ℕ) ≤ (j : ℕ))]
    have hA_diag : ∀ j : Fin n, A j j = (I : ℤ) ^ (j : ℕ) := fun j ↦ by
      rw [hA_entry, ite_eq_left le_rfl, Nat.sub_self, pow_zero, Nat.choose_self]
      ring
    have hdet : bθ.det (fun j : Fin n ↦ (bθ' j : 𝓞 K)) = (I : ℤ) ^ M := by
      change A.det = (I : ℤ) ^ M
      rw [Matrix.det_of_isUpperTriangular hA_tri]
      simp_rw [hA_diag, Finset.prod_pow_eq_pow_sum, sum_fin_val]
      rfl
    rw [hdet, Int.natAbs_pow, Int.natAbs_natCast]
  have hL₂_index : L₂.index = I := by
    have hS₂_eq : S₂ = h.toIntegralPrimitiveElement.adjoin := by
      rw [IntegralPrimitiveElement.adjoin_def, h.coe_toIntegralPrimitiveElement]
    change S₂.toSubmodule.toAddSubgroup.index = I
    rw [hS₂_eq]
    exact (IntegralPrimitiveElement.index_def h.toIntegralPrimitiveElement).symm
  have hrel : L₁.relIndex L₂ = I ^ (M - 1) := by
    have hmul := AddSubgroup.relIndex_mul_index hL₁_le_L₂
    rw [hL₂_index, hL₁_index] at hmul
    have hM1 : M = (M - 1) + 1 := (Nat.sub_add_cancel hM_pos).symm
    conv_rhs at hmul => rw [hM1, pow_succ]
    exact Nat.eq_of_mul_eq_mul_right hI_pos hmul
  let bθ'_S₂ : Fin n → S₂ := fun j ↦ ⟨(bθ' j : 𝓞 K), hL₁_le_L₂ (bθ' j).2⟩
  let B : Matrix (Fin n) (Fin n) ℤ := bα.toMatrix bθ'_S₂
  have hB_det : B.det = (I : ℤ) ^ (M - 1) ∨ B.det = -((I : ℤ) ^ (M - 1)) := by
    have hrel_det := AddSubgroup.relIndex_eq_natAbs_det L₁ L₂ hL₁_le_L₂ bθ' bα
    rw [hrel] at hrel_det
    have hnat : B.det.natAbs = I ^ (M - 1) := hrel_det.symm
    rcases Int.natAbs_eq B.det with hpos | hneg
    · left; rw [hpos, hnat, Nat.cast_pow]
    · right; rw [hneg, hnat, Nat.cast_pow]
  let reprMap : S₂ →ₗ[ℤ] (Fin n →₀ ℤ) := bα.repr.toLinearMap
  have hrepr_apply : ∀ z : S₂, reprMap z = bα.repr z := fun _ ↦ rfl
  let coord : ℕ → S₂ → ℤ := fun k z ↦ if hk : k < n then reprMap z ⟨k, hk⟩ else 0
  have hcoord_add : ∀ k z₁ z₂, coord k (z₁ + z₂) = coord k z₁ + coord k z₂ := fun k z₁ z₂ ↦ by
    dsimp only [coord]
    split_ifs <;> simp [reprMap.map_add]
  have hcoord_smul : ∀ k (a : ℤ) z, coord k (a • z) = a * coord k z := fun k a z ↦ by
    dsimp only [coord]
    split_ifs with hk
    · simp only [LinearMap.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    · simp
  have hcoord_basis : ∀ (k : ℕ) (i : Fin n), coord k (bα i) = if k = i then 1 else 0 :=
    fun k i ↦ by
    dsimp only [coord]
    by_cases hk : k < n
    · rw [dite_eq_left hk, hrepr_apply, bα.repr_self]
      by_cases hki : k = (i : ℕ)
      · have hfin : (⟨k, hk⟩ : Fin n) = i := Fin.ext hki
        rw [ite_eq_left hki, hfin, Finsupp.single_eq_same]
      · have hfin : i ≠ (⟨k, hk⟩ : Fin n) := fun h ↦ hki (congrArg Fin.val h).symm
        rw [ite_eq_right hki, Finsupp.single_eq_of_ne' hfin]
    · rw [dite_eq_right hk, ite_eq_right (fun h ↦ hk (by rw [h]; exact i.isLt))]
  let α_S₂ : S₂ := ⟨α, Algebra.subset_adjoin (Set.mem_singleton α)⟩
  have hcoord_mul_α : ∀ (k : ℕ) (hk : k < n) (z : S₂),
      (coord k (α_S₂ * z) : ZMod q) =
        if k = 0 then 0 else (coord (k - 1) z : ZMod q) := by
    intro k hk z
    have hsum : z = ∑ i : Fin n, (reprMap z i) • bα i := (bα.sum_repr z).symm
    have hmul_sum : α_S₂ * z = ∑ i : Fin n, (reprMap z i) • (α_S₂ * bα i) := by
      conv_lhs => rw [hsum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Algebra.mul_smul_comm]
    have hstep : ∀ i : Fin n, α_S₂ * bα i =
        if hi : (i : ℕ) + 1 < n then bα ⟨(i : ℕ) + 1, hi⟩ else m • bα i₀ := by
      intro i
      apply Subtype.ext
      change α * (bα i : 𝓞 K) = _
      by_cases hi : (i : ℕ) + 1 < n
      · rw [dite_eq_left hi, hbα_apply i, hbα_apply ⟨(i : ℕ) + 1, hi⟩]
        exact (pow_succ' α (i : ℕ)).symm
      · have hval : ((m • bα i₀ : S₂) : 𝓞 K) = m • (bα i₀ : 𝓞 K) := rfl
        rw [dite_eq_right hi, hval, hbα_apply i, hbα_apply i₀, Fin.val_mk, pow_zero,
          zsmul_eq_mul, mul_one]
        have hin : (i : ℕ) + 1 = n := by omega
        rw [← pow_succ', hin, h.pow_int_eq]
        simp
    have hcoord_sum : ∀ s : Finset (Fin n), ∀ g : Fin n → S₂,
        coord k (∑ i ∈ s, g i) = ∑ i ∈ s, coord k (g i) := by
      intro s g
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        dsimp only [coord]
        split_ifs; simp
      | @insert a s has ih =>
        rw [Finset.sum_insert has, Finset.sum_insert has, hcoord_add, ih]
    rw [hmul_sum, hcoord_sum]
    push_cast
    by_cases hk0 : k = 0
    · subst hk0
      rw [ite_eq_left rfl]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [hcoord_smul, hstep i]
      split_ifs with hi
      · have hne0 : (0 : ℕ) ≠ ((⟨(i : ℕ) + 1, hi⟩ : Fin n) : ℕ) := by
          rw [Fin.val_mk]; omega
        rw [hcoord_basis, ite_eq_right hne0]
        simp
      · rw [hcoord_smul, hcoord_basis, ite_eq_left rfl]
        push_cast
        have hqmZ : (m : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m q).mpr hqm
        simp [hqmZ]
    · rw [ite_eq_right hk0]
      have hk1 : k - 1 < n := by omega
      let k₁ : Fin n := ⟨k - 1, hk1⟩
      have hcoord_k₁ : coord (k - 1) z = reprMap z k₁ := by
        dsimp only [coord]; rw [dite_eq_left hk1]
      rw [hcoord_k₁]
      rw [Finset.sum_eq_single k₁]
      · rw [hcoord_smul, hstep k₁]
        have hki_lt : (k₁ : ℕ) + 1 < n := by dsimp [k₁]; omega
        rw [dite_eq_left hki_lt, hcoord_basis]
        have hkeq : k = (k₁ : ℕ) + 1 := by dsimp [k₁]; omega
        rw [ite_eq_left hkeq]
        push_cast; ring
      · intro i _ hik
        rw [hcoord_smul, hstep i]
        split_ifs with hi
        · rw [hcoord_basis]
          have hne : k ≠ (i : ℕ) + 1 := fun heq ↦ hik (Fin.ext (by dsimp [k₁]; omega))
          rw [ite_eq_right hne]
          simp
        · rw [hcoord_smul, hcoord_basis, ite_eq_right hk0]
          simp
      · intro hk₁_not; exact absurd (Finset.mem_univ k₁) hk₁_not
  have hcoord_pow_α_mul : ∀ (r : ℕ) (z : S₂) (j : ℕ),
      (∀ i < j, (coord i z : ZMod q) = 0) →
      (∀ i < j + r, i < n → (coord i (α_S₂ ^ r * z) : ZMod q) = 0) ∧
        (r ≥ 1 → j + r < n → (coord (j + r) (α_S₂ ^ r * z) : ZMod q) = (coord j z : ZMod q)) := by
    intro r
    induction r with
    | zero =>
      intro z j hz
      refine ⟨fun i hi _ ↦ by simpa using hz i hi, fun hr _ ↦ by omega⟩
    | succ r ih =>
      intro z j hz
      obtain ⟨ih_lt, ih_eq⟩ := ih z j hz
      rw [pow_succ', mul_assoc]
      refine ⟨fun i hi hin ↦ ?_, fun _ hjrn ↦ ?_⟩
      · rw [hcoord_mul_α i hin]
        by_cases hi0 : i = 0
        · rw [ite_eq_left hi0]
        · rw [ite_eq_right hi0]
          exact ih_lt (i - 1) (by omega) (by omega)
      · rw [hcoord_mul_α (j + (r + 1)) hjrn, ite_eq_right (by omega : j + (r + 1) ≠ 0)]
        rw [show j + (r + 1) - 1 = j + r by omega]
        by_cases hr0 : r = 0
        · subst hr0; simp
        · exact ih_eq (by omega) (by omega)
  let θ'_S₂ : S₂ := ⟨θ', hθ'_mem⟩
  have hrepr_θ' : ∀ i : Fin n, reprMap θ'_S₂ i = c i - if i = i₀ then c₀ else 0 := by
    intro i
    have heq : θ'_S₂ = ⟨(I : ℤ) • θ, hIθ_mem⟩ - c₀ • bα i₀ := by
      apply Subtype.ext
      have h1val : (c₀ • (bα i₀ : 𝓞 K)) = (c₀ : 𝓞 K) := by
        rw [hbα_apply, Fin.val_mk, pow_zero, zsmul_eq_mul, mul_one]
      change θ' = (I : ℤ) • θ - c₀ • (bα i₀ : 𝓞 K)
      rw [h1val]
    have hsub : reprMap θ'_S₂ = reprMap ⟨(I : ℤ) • θ, hIθ_mem⟩ - c₀ • reprMap (bα i₀) := by
      rw [heq, reprMap.map_sub, reprMap.map_smul]
    rw [hsub, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      hrepr_apply (bα i₀), bα.repr_self, Finsupp.single_apply]
    by_cases hi : i = i₀
    · subst hi; simp [c, hrepr_apply]
    · simp [c, hrepr_apply, hi, Ne.symm hi]
  have hθ'_decomp : θ'_S₂ = ∑ r ∈ Finset.Icc 1 (n - 1),
      (coord r θ'_S₂) • (α_S₂ ^ r * (1 : S₂)) := by
    have hsum : θ'_S₂ = ∑ i : Fin n, (bα.repr θ'_S₂ i) • bα i := (bα.sum_repr θ'_S₂).symm
    have hsplit_fin : (∑ i : Fin n, (bα.repr θ'_S₂ i) • bα i) =
        (bα.repr θ'_S₂ i₀) • bα i₀ +
          ∑ r ∈ Finset.Icc 1 (n - 1), (coord r θ'_S₂) • (α_S₂ ^ r * (1 : S₂)) := by
      rw [← Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ (bα.repr θ'_S₂ i) • bα i)
        (Finset.mem_univ i₀)]
      congr 1
      refine Finset.sum_bij (fun i _ ↦ (i : ℕ)) ?_ ?_ ?_ ?_
      · intro i hi
        have hne : (i : ℕ) ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro r hr
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrn : r < n := by have := (Finset.mem_Icc.mp hr).2; omega
        refine ⟨⟨r, hrn⟩, Finset.mem_erase.mpr ⟨fun heq ↦ ?_, Finset.mem_univ _⟩, rfl⟩
        have : r = 0 := congrArg Fin.val heq
        omega
      · intro i _
        have hcr : bα.repr θ'_S₂ i = coord (i : ℕ) θ'_S₂ := by
          dsimp only [coord]; rw [dite_eq_left i.isLt]; rfl
        have hαr : bα i = α_S₂ ^ (i : ℕ) * (1 : S₂) := by
          apply Subtype.ext
          change (bα i : 𝓞 K) = α ^ (i : ℕ) * 1
          rw [hbα_apply, mul_one]
        rw [hcr, hαr]
    have hb0 : bα.repr θ'_S₂ i₀ = 0 := by
      change reprMap θ'_S₂ i₀ = 0
      rw [hrepr_θ' i₀, ite_eq_left rfl, sub_self]
    exact hsum.trans (hsplit_fin.trans (by rw [hb0, zero_smul, zero_add]))
  have hθ'_pow_coords : ∀ j : ℕ, j < n →
      (∀ i < j, (coord i (θ'_S₂ ^ j) : ZMod q) = 0) ∧
        (coord j (θ'_S₂ ^ j) : ZMod q) = (c₁ : ZMod q) ^ j := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨fun i hi ↦ (Nat.not_lt_zero i hi).elim, ?_⟩
      have h1 : (1 : S₂) = bα i₀ := by
        apply Subtype.ext; change 1 = (bα i₀ : 𝓞 K); rw [hbα_apply, Fin.val_mk, pow_zero]
      rw [pow_zero, h1, hcoord_basis, ite_eq_left rfl]
      simp
    | succ j ih =>
      obtain ⟨ih_lt, ih_eq⟩ := ih (by omega)
      have hmul : θ'_S₂ ^ (j + 1) = ∑ r ∈ Finset.Icc 1 (n - 1),
          (coord r θ'_S₂) • (α_S₂ ^ r * θ'_S₂ ^ j) := by
        calc
          θ'_S₂ ^ (j + 1) = θ'_S₂ * θ'_S₂ ^ j := pow_succ' θ'_S₂ j
          _ = (∑ r ∈ Finset.Icc 1 (n - 1), (coord r θ'_S₂) • (α_S₂ ^ r * (1 : S₂))) *
              θ'_S₂ ^ j := congrArg (· * θ'_S₂ ^ j) hθ'_decomp
          _ = ∑ r ∈ Finset.Icc 1 (n - 1), (coord r θ'_S₂) • (α_S₂ ^ r * θ'_S₂ ^ j) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              rw [smul_mul_assoc, mul_assoc, one_mul]
      have hcoord_sum_i : ∀ i : ℕ, ∀ s : Finset ℕ, ∀ g : ℕ → S₂,
          coord i (∑ r ∈ s, g r) = ∑ r ∈ s, coord i (g r) := by
        intro i s g
        induction s using Finset.induction with
        | empty => dsimp only [coord]; split_ifs <;> simp
        | @insert a s has ihs => rw [Finset.sum_insert has, Finset.sum_insert has, hcoord_add, ihs]
      refine ⟨fun i hi ↦ ?_, ?_⟩
      · rw [hmul, hcoord_sum_i]
        push_cast
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
        rw [hcoord_smul]
        push_cast
        have h0 := (hcoord_pow_α_mul r (θ'_S₂ ^ j) j ih_lt).1 i (by omega) (by omega)
        rw [h0, mul_zero]
      · rw [hmul, hcoord_sum_i]
        push_cast
        have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 (n - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
        rw [Finset.sum_eq_single 1]
        · rw [hcoord_smul]
          push_cast
          have heq1 := (hcoord_pow_α_mul 1 (θ'_S₂ ^ j) j ih_lt).2 le_rfl (by omega)
          rw [heq1, ih_eq]
          have hc1 : coord 1 θ'_S₂ = c₁ := by
            dsimp only [coord]
            rw [dite_eq_left (by omega)]
            change reprMap θ'_S₂ i₁ = c₁
            have hne : i₁ ≠ i₀ := fun heq ↦ by
              have : (1 : ℕ) = 0 := congrArg Fin.val heq
              omega
            rw [hrepr_θ' i₁, ite_eq_right hne, sub_zero]
          rw [hc1, pow_succ']
        · intro r hr hr1
          have hr2 : 2 ≤ r := by
            have := (Finset.mem_Icc.mp hr).1
            omega
          rw [hcoord_smul]
          push_cast
          have h0 := (hcoord_pow_α_mul r (θ'_S₂ ^ j) j ih_lt).1 (j + 1) (by omega) (by omega)
          rw [h0, mul_zero]
        · intro h1_not; exact absurd h1_mem h1_not
  let Bq : Matrix (Fin n) (Fin n) (ZMod q) := B.map (Int.castRingHom (ZMod q))
  have hBq_entry : ∀ i j : Fin n, B i j = coord i (θ'_S₂ ^ (j : ℕ)) := fun i j ↦ by
    have hpow_eq : bθ'_S₂ j = θ'_S₂ ^ (j : ℕ) := by
      apply Subtype.ext
      change (bθ' j : 𝓞 K) = θ' ^ (j : ℕ)
      exact hbθ'_apply j
    rw [show B i j = bα.repr (bθ'_S₂ j) i from rfl, hpow_eq]
    dsimp only [coord]
    rw [dite_eq_left i.isLt]
    rfl
  have hBqT_tri : Bq.transpose.BlockTriangular id := fun i j hij ↦ by
    have hij' : (j : ℕ) < (i : ℕ) := hij
    dsimp only [Matrix.transpose_apply, Bq, Matrix.map_apply, Int.coe_castRingHom]
    rw [hBq_entry j i]
    exact (hθ'_pow_coords i i.isLt).1 j hij'
  have hBq_diag : ∀ j : Fin n, Bq.transpose j j = (c₁ : ZMod q) ^ (j : ℕ) := fun j ↦ by
    dsimp only [Matrix.transpose_apply, Bq, Matrix.map_apply, Int.coe_castRingHom]
    rw [hBq_entry j j]
    exact (hθ'_pow_coords j j.isLt).2
  have hdet_q : ((B.det : ℤ) : ZMod q) = (c₁ : ZMod q) ^ M := by
    have hmap : (B.det : ZMod q) = Bq.det := by
      change Int.castRingHom (ZMod q) B.det = (B.map (Int.castRingHom (ZMod q))).det
      rw [RingHom.map_det (Int.castRingHom (ZMod q)) B]
      rfl
    rw [hmap, ← Matrix.det_transpose Bq, Matrix.det_of_isUpperTriangular hBqT_tri]
    simp_rw [hBq_diag, Finset.prod_pow_eq_pow_sum, sum_fin_val]
    rfl
  refine ⟨c₁, ?_⟩
  rcases hB_det with hpos | hneg
  · left
    have hL : (((I : ℤ) ^ (M - 1) : ℤ) : ZMod q) = (I : ZMod q) ^ (M - 1) := by push_cast; rfl
    rw [← hL, ← hpos]
    exact hdet_q
  · right
    have hL : ((-((I : ℤ) ^ (M - 1)) : ℤ) : ZMod q) = -((I : ZMod q) ^ (M - 1)) := by
      push_cast; rfl
    rw [← hL, ← hneg]
    exact hdet_q

/-- Reduction of any monogenic non-$\alpha$-monogenic pure generator ($n \ge 3$, $m$ squarefree)
to a divisor $I > 1$ with $I^2 \mid n^n$ and $m \in \mathrm{monogenicObstructionParamSet}\ n\ I$. -/
theorem exists_index_mem_monogenicObstructionParamSet {n : ℕ} (hn : 3 ≤ n) {m : ℤ}
    (hsq : Squarefree m) {K : Type*} [Field K] [NumberField K] {α : 𝓞 K}
    (h : IsPureGenerator n m α) (hmono : IsMonogenic K) (hnot : ¬ IsAlphaMonogenic α) :
    ∃ I : ℕ, 1 < I ∧ I ^ 2 ∣ n ^ n ∧ m ∈ monogenicObstructionParamSet n I := by
  let I := h.toIntegralPrimitiveElement.index
  have hI_pos : 0 < I := IntegralPrimitiveElement.index_pos h.toIntegralPrimitiveElement
  have hI_ne_one : I ≠ 1 :=
    mt (isAlphaMonogenic_iff_toIntegralPrimitiveElement_index_eq_one h).mpr hnot
  obtain ⟨hcop, hsq_dvd⟩ := index_coprime_and_sq_dvd_pow h hsq
  refine ⟨I, by omega, hsq_dvd, hcop, fun q _ hqm ↦ ?_⟩
  exact exists_modEq_pow_of_isPureGenerator_of_isMonogenic hn h hmono hqm

end SublatticeCongruence

end Papers.arxiv_2510_20232
