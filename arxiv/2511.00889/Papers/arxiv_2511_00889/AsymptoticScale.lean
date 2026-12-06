module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pawan Singh Mehta and Biswajyoti Saha, "Multiple polylogarithms, a regularisation process and an
admissible open domain of convergence", arXiv:2511.00889 (v1), https://arxiv.org/abs/2511.00889.
Original paper copyright (c) 2025 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Order.PiLex
public import Mathlib.Order.WithBot
public import Mathlib.RingTheory.Adjoin.Basic

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Real.Pi.Wallis
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Variable-Coefficient Asymptotic Scale and Regularised Value

Formalization of Section 2 (lines 296–386) of `MP-Domain.tex`
(`arXiv:2511.00889v1`): the root-of-unity submonoid $\mathcal{S}$, lexicographically minimal
exponents $S$, finite-dimensional periodic coefficient algebra $\mathcal{C}$ with Vandermonde
basis $\mathcal{B}$ and properties (a)–(b), the comparison scale
$\mathcal{E} = ((\log n)^l n^{-m})_{l \in \mathbb{N}, m \in \mathbb{Z}}$, asymptotic expansions
with coefficients in $\mathcal{C}$, uniqueness, truncation gluing, order, regularised value
`regVal`, algebraic closure, and the alternating harmonic and log-harmonic examples.

## Main declarations

- `rootMonoidS`, `finite_rootMonoidS`, `lexExpSetS`, `zero_mem_lexExpSetS`,
  `lexExpSetS_coord_lt`, `finite_lexExpSetS`, `lexExpEquivRootMonoid`: $\mathcal{S}$, $S$, and
  the canonical bijection $S \simeq \mathcal{S}$.
- `coeffAlg`, `pow_mem_coeffAlg_of_mem_rootMonoidS`, `coeffBasisB`, `coeffBasisB_apply`,
  `linearIndependent_coeffBasisB_one_le`, `finiteDimensional_coeffAlg`: subalgebra $\mathcal{C}$
  and Vandermonde basis $\mathcal{B}$.
- `exists_common_period`, `periodic_of_mem_coeffAlg`, `coeffAlg_periodic`, `coeffAlg_bounded`,
  `coeffAlg_eq_zero_of_tendsto_zero`, `coeffAlg_eq_zero_of_isLittleO_one`: periodicity and
  properties (a)–(b) of $\mathcal{C}$.
- `scaleE`, `scaleE_mul_scaleE`, `scaleE_isLittleO_zpow`, `scaleE_isLittleO_scaleE`: comparison
  scale $\mathcal{E}$ and dominance hierarchy.
- `IsAsympCoeffFamily`, `IsAsympExpansion`, `HasAsympExpansion`, `eq_of_isLittleO_asympSum`,
  `IsAsympExpansion.unique`, `hasAsympExpansion_of_eventually_trunc`,
  `hasAsympExpansion_of_forall_trunc`, `asympOrderGe`, `asympOrder`, `le_asympOrder_iff`,
  `asympOrder_eq_coe_iff`: asymptotic expansions (`def-as-exp`), uniqueness, gluing, and order.
- `regVal`, `regVal_eq_coord`, `coeffBasisB_zero_coord_eq_period_avg`, `regVal_eq_period_avg`,
  `regVal_eq_of_isLittleO_one`, `regVal_eq_of_tendsto`: regularised value (`def-reg-val`),
  period-average identity, and $o(1)$ decomposition formula.
- `IsAsympExpansion.congr_eventuallyEq`, `HasAsympExpansion.congr_eventuallyEq`,
  `asympOrder_congr_eventuallyEq`, `regVal_congr_eventuallyEq`, `HasAsympExpansion.zero`,
  `HasAsympExpansion.const`, `HasAsympExpansion.add`, `regVal_add`, `HasAsympExpansion.const_mul`,
  `regVal_const_mul`, `HasAsympExpansion.neg`, `regVal_neg`, `HasAsympExpansion.sub`,
  `regVal_sub`, `HasAsympExpansion.coeff_mul`, `HasAsympExpansion.scaleE_mul`,
  `HasAsympExpansion.mul_scaleE`: finite-modification invariance and algebraic closure.
- `negOneTuple_isRootOfUnity`, `example_negOne_sum`, `hasAsympExpansion_example_negOne_sum`,
  `regVal_example_negOne_sum`, `example_negOne_log_asymptotic`: Section 2 examples.

## Source correspondence

All references are to `MP-Domain.tex` (`arXiv:2511.00889v1`):
- Section 2 (lines 303–337): `rootMonoidS`, `lexExpSetS`, `coeffAlg`, `coeffBasisB`
  (`\eqref{basis}`), `coeffAlg_bounded` (a), `coeffAlg_eq_zero_of_tendsto_zero` (b).
- Definition `\label{def-as-exp}` (lines 339–351): `scaleE`, `IsAsympCoeffFamily`,
  `IsAsympExpansion`, `HasAsympExpansion`, `asympOrderGe`, `asympOrder`.
- Uniqueness & Definition `\label{def-reg-val}` (lines 353–373): `IsAsympExpansion.unique`,
  `regVal`, `IsAsympExpansion.congr_eventuallyEq`.
- Examples (lines 374–382): `example_negOne_sum`, `example_negOne_log_asymptotic`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_00889

open Filter
open scoped Topology

/-! ### 1. Root-of-Unity Submonoid, Lex-Minimal Exponents, and Coefficient Algebra -/

/-- Multiplicative submonoid $\mathcal{S} = \{z_1^{k_1} \cdots z_r^{k_r} : k \in \mathbb{N}^r\}$. -/
def rootMonoidS {r : ℕ} (z : Fin r → ℂ) : Set ℂ :=
  {ξ | ∃ k : Fin r → ℕ, ξ = ∏ i : Fin r, z i ^ k i}
theorem rootMonoidS_def {r : ℕ} (z : Fin r → ℂ) :
    rootMonoidS z = {ξ | ∃ k : Fin r → ℕ, ξ = ∏ i : Fin r, z i ^ k i} := by rfl
@[simp, grind =] theorem mem_rootMonoidS_iff {r : ℕ} {z : Fin r → ℂ} {ξ : ℂ} :
    ξ ∈ rootMonoidS z ↔ ∃ k : Fin r → ℕ, ξ = ∏ i : Fin r, z i ^ k i := by rfl

/-- `1` belongs to `rootMonoidS z`. -/
theorem one_mem_rootMonoidS {r : ℕ} (z : Fin r → ℂ) : (1 : ℂ) ∈ rootMonoidS z := ⟨0, by simp⟩

/-- `rootMonoidS z` is closed under multiplication. -/
theorem mul_mem_rootMonoidS {r : ℕ} {z : Fin r → ℂ} {ξ η : ℂ}
    (hξ : ξ ∈ rootMonoidS z) (hη : η ∈ rootMonoidS z) : ξ * η ∈ rootMonoidS z := by
  obtain ⟨k₁, rfl⟩ := hξ; obtain ⟨k₂, rfl⟩ := hη
  exact ⟨k₁ + k₂, by simp [pow_add, Finset.prod_mul_distrib]⟩

/-- Each coordinate `z i` belongs to `rootMonoidS z`. -/
theorem coord_mem_rootMonoidS {r : ℕ} (z : Fin r → ℂ) (i : Fin r) : z i ∈ rootMonoidS z := by
  classical
  refine ⟨Pi.single i 1, ?_⟩
  rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj]) (by simp)]; simp

private lemma coord_ne_zero {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (i : Fin r) : z i ≠ 0 := by
  obtain ⟨d, hd, hzd⟩ := hz i
  intro h0; rw [h0, zero_pow hd.ne'] at hzd; exact zero_ne_one hzd

private lemma prod_pow_mod_eq {r : ℕ} {z : Fin r → ℂ} {d : Fin r → ℕ}
    (hd : ∀ i, z i ^ d i = 1) (k : Fin r → ℕ) :
    ∏ i : Fin r, z i ^ (k i % d i) = ∏ i : Fin r, z i ^ k i := by
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [← Nat.div_add_mod (k i) (d i), pow_add, pow_mul, hd i, one_pow, one_mul]

/-- When all `z i` are roots of unity, `rootMonoidS z` is finite. -/
theorem finite_rootMonoidS {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) : (rootMonoidS z).Finite := by
  classical
  choose d hd using hz
  let box : Finset (Fin r → ℕ) := Fintype.piFinset fun i ↦ Finset.range (d i)
  refine (box.image fun k ↦ ∏ i : Fin r, z i ^ k i).finite_toSet.subset fun ξ ⟨k, hk⟩ ↦ ?_
  subst hk; refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨fun i ↦ k i % d i, ?_, ?_⟩)
  · simp [box, Fintype.mem_piFinset, fun i ↦ Nat.mod_lt (k i) (hd i).1]
  · exact prod_pow_mod_eq (fun i ↦ (hd i).2) k

/-- Set $S \subseteq \mathbb{N}^r$ of lexicographically minimal exponents for $\mathcal{S}$. -/
def lexExpSetS {r : ℕ} (z : Fin r → ℂ) : Set (Fin r → ℕ) :=
  {k | ∀ k' : Fin r → ℕ, (∏ i : Fin r, z i ^ k' i = ∏ i : Fin r, z i ^ k i) →
    toLex k ≤ toLex k'}
theorem lexExpSetS_def {r : ℕ} (z : Fin r → ℂ) : lexExpSetS z =
    {k | ∀ k' : Fin r → ℕ, (∏ i : Fin r, z i ^ k' i = ∏ i : Fin r, z i ^ k i) →
      toLex k ≤ toLex k'} := by rfl
@[simp, grind =] theorem mem_lexExpSetS_iff {r : ℕ} {z : Fin r → ℂ} {k : Fin r → ℕ} :
    k ∈ lexExpSetS z ↔ ∀ k' : Fin r → ℕ,
      (∏ i : Fin r, z i ^ k' i = ∏ i : Fin r, z i ^ k i) → toLex k ≤ toLex k' := by rfl

/-- The zero exponent tuple `(0, ..., 0)` always belongs to `lexExpSetS z`. -/
theorem zero_mem_lexExpSetS {r : ℕ} (z : Fin r → ℂ) : (0 : Fin r → ℕ) ∈ lexExpSetS z :=
  fun _ _ ↦ Pi.toLex_monotone fun _ ↦ Nat.zero_le _

/-- Every coordinate of `k ∈ lexExpSetS z` is strictly bounded by any positive period `d i`. -/
theorem lexExpSetS_coord_lt {r : ℕ} {z : Fin r → ℂ} {d : Fin r → ℕ}
    (hd : ∀ i, 0 < d i ∧ z i ^ d i = 1) {k : Fin r → ℕ} (hk : k ∈ lexExpSetS z) (i : Fin r) :
    k i < d i := by
  classical
  by_contra hle; rw [not_lt] at hle
  let k' := Function.update k i (k i - d i)
  have hprod : ∏ j : Fin r, z j ^ k' j = ∏ j : Fin r, z j ^ k j := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases hj : j = i
    · subst hj; simp only [k', Function.update_self]
      calc z j ^ (k j - d j) = z j ^ (k j - d j) * z j ^ d j := by rw [(hd j).2, mul_one]
        _ = z j ^ ((k j - d j) + d j) := (pow_add _ _ _).symm
        _ = z j ^ k j := by rw [Nat.sub_add_cancel hle]
    · simp [k', Function.update_of_ne hj]
  exact not_le_of_gt (Pi.toLex_update_lt_self_iff.mpr (Nat.sub_lt_self (hd i).1 hle)) (hk k' hprod)

/-- When all `z i` are roots of unity, `lexExpSetS z` is finite. -/
theorem finite_lexExpSetS {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) : (lexExpSetS z).Finite := by
  classical
  choose d hd using hz
  refine (Fintype.piFinset fun i ↦ Finset.range (d i)).finite_toSet.subset fun k hk ↦ ?_
  simpa [Fintype.mem_piFinset] using fun i ↦ lexExpSetS_coord_lt hd hk i

/-- Canonical bijection between `lexExpSetS z` and `rootMonoidS z`. -/
noncomputable def lexExpEquivRootMonoid {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) : ↥(lexExpSetS z) ≃ ↥(rootMonoidS z) := by
  classical
  refine Equiv.ofBijective (fun k ↦ ⟨∏ i : Fin r, z i ^ k.1 i, ⟨k.1, rfl⟩⟩) ⟨?_, ?_⟩
  · intro k₁ k₂ h
    have hprod : ∏ i : Fin r, z i ^ k₁.1 i = ∏ i : Fin r, z i ^ k₂.1 i := congrArg Subtype.val h
    exact Subtype.ext (toLex.injective (le_antisymm (k₁.2 k₂.1 hprod.symm) (k₂.2 k₁.1 hprod)))
  · rintro ⟨ξ, ⟨k₀, rfl⟩⟩
    choose d hd using hz
    let box : Finset (Fin r → ℕ) := (Fintype.piFinset fun i ↦ Finset.range (d i)).filter
      fun k ↦ ∏ i : Fin r, z i ^ k i = ∏ i : Fin r, z i ^ k₀ i
    let k₁ : Fin r → ℕ := fun i ↦ k₀ i % d i
    have hk₁ : k₁ ∈ box := Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.mod_lt (k₀ i) (hd i).1),
       prod_pow_mod_eq (fun i ↦ (hd i).2) k₀⟩
    have hne : (box.image toLex).Nonempty := ⟨toLex k₁, Finset.mem_image_of_mem _ hk₁⟩
    obtain ⟨k, hkbox, hkl⟩ := Finset.mem_image.mp (Finset.min'_mem (box.image toLex) hne)
    have hk_eq : ∏ i : Fin r, z i ^ k i = ∏ i : Fin r, z i ^ k₀ i := (Finset.mem_filter.mp hkbox).2
    refine ⟨⟨k, fun k' hk' ↦ ?_⟩, Subtype.ext hk_eq⟩
    let k'' : Fin r → ℕ := fun i ↦ k' i % d i
    have hk'' : k'' ∈ box := Finset.mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.mod_lt (k' i) (hd i).1),
       (prod_pow_mod_eq (fun i ↦ (hd i).2) k').trans (hk'.trans hk_eq)⟩
    exact hkl.trans_le ((Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk'')).trans
      (Pi.toLex_monotone fun i ↦ Nat.mod_le _ _))

@[simp, grind =] theorem lexExpEquivRootMonoid_apply {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (k : ↥(lexExpSetS z)) :
    (lexExpEquivRootMonoid hz k : ℂ) = ∏ i : Fin r, z i ^ k.1 i := by rfl

/-- The $\mathbb{C}$-subalgebra $\mathcal{C} \subseteq (\mathbb{N} \to \mathbb{C})$ generated by
the sequences $(z_i^n)_{n \in \mathbb{N}}$ for $1 \le i \le r$. -/
def coeffAlg {r : ℕ} (z : Fin r → ℂ) : Subalgebra ℂ (ℕ → ℂ) :=
  Algebra.adjoin ℂ (Set.range fun i : Fin r ↦ (fun n : ℕ ↦ z i ^ n))
theorem coeffAlg_def {r : ℕ} (z : Fin r → ℂ) :
    coeffAlg z = Algebra.adjoin ℂ (Set.range fun i : Fin r ↦ (fun n : ℕ ↦ z i ^ n)) := by rfl

private lemma basisSeq_mem_coeffAlg {r : ℕ} (z : Fin r → ℂ) (k : Fin r → ℕ) :
    (fun n : ℕ ↦ ∏ i : Fin r, z i ^ (k i * n)) ∈ coeffAlg z := by
  rw [show (fun n : ℕ ↦ ∏ i : Fin r, z i ^ (k i * n)) =
      ∏ i : Fin r, (fun n : ℕ ↦ z i ^ n) ^ k i by ext n; simp [pow_mul, pow_right_comm]]
  exact prod_mem fun i _ ↦ pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _

/-- For every `ξ ∈ rootMonoidS z`, the geometric sequence `n ↦ ξ ^ n` lies in `coeffAlg z`. -/
theorem pow_mem_coeffAlg_of_mem_rootMonoidS {r : ℕ} {z : Fin r → ℂ} {ξ : ℂ}
    (hξ : ξ ∈ rootMonoidS z) : (fun n : ℕ ↦ ξ ^ n) ∈ coeffAlg z := by
  obtain ⟨k, rfl⟩ := hξ
  rw [show (fun n : ℕ ↦ (∏ i : Fin r, z i ^ k i) ^ n) =
      fun n : ℕ ↦ ∏ i : Fin r, z i ^ (k i * n) by ext n; simp [pow_mul, Finset.prod_pow]]
  exact basisSeq_mem_coeffAlg z k

private lemma coeff_eq_zero_of_sum_one_le {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {s : Finset ↥(lexExpSetS z)}
    (c : ↥(lexExpSetS z) → ℂ)
    (hc : ∀ n : ℕ, 1 ≤ n → (∑ k ∈ s, c k * ∏ i : Fin r, z i ^ (k.1 i * n)) = 0) :
    ∀ k ∈ s, c k = 0 := by
  classical
  let m := Fintype.card ↥s; let e : Fin m ≃ ↥s := (Fintype.equivFin ↥s).symm
  let f : Fin m → ℂ := fun j ↦ ∏ i : Fin r, z i ^ (e j).1.1 i
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦
    e.injective (Subtype.ext ((lexExpEquivRootMonoid hz).injective (Subtype.ext (by
      simpa only [lexExpEquivRootMonoid_apply] using h))))
  have hf_ne : ∀ j : Fin m, f j ≠ 0 := fun j ↦
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (coord_ne_zero hz i)
  have hsum : ∀ p : Fin m, ∑ j : Fin m, (c (e j).1 * f j) * f j ^ p.1 = 0 := fun p ↦ by
    have h0 := hc (p.1 + 1) (Nat.succ_le_succ (Nat.zero_le _))
    rw [← Finset.sum_coe_sort s, ← e.sum_comp] at h0
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans h0
    have hpow : ∏ i : Fin r, z i ^ ((e j).1.1 i * (p.1 + 1)) = f j * f j ^ p.1 := by
      simp only [f, pow_mul, pow_succ', Finset.prod_mul_distrib, Finset.prod_pow]
    rw [hpow]; ring
  have hw := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hf_inj hsum
  intro k hk; obtain ⟨j, hj⟩ := e.surjective ⟨k, hk⟩
  have hj' : (e j).1 = k := congrArg Subtype.val hj
  rw [← hj']; exact (mul_eq_zero.mp (congrFun hw j)).resolve_right (hf_ne j)

/-- Basis $\mathcal{B}$ of `coeffAlg z` indexed by `lexExpSetS z`. -/
noncomputable def coeffBasisB {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) :
    Module.Basis ↥(lexExpSetS z) ℂ (coeffAlg z) := by
  classical
  let v : ↥(lexExpSetS z) → coeffAlg z :=
    fun k ↦ ⟨fun n : ℕ ↦ ∏ i : Fin r, z i ^ (k.1 i * n), basisSeq_mem_coeffAlg z k.1⟩
  have hli : LinearIndependent ℂ v := linearIndependent_iff'.mpr fun _ c hc k hk ↦
    coeff_eq_zero_of_sum_one_le hz c
      (fun n _ ↦ by simpa [v] using congrFun (congrArg Subtype.val hc) n) k hk
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    let M : Submodule ℂ (ℕ → ℂ) := Submodule.span ℂ
      (Set.range fun k : ↥(lexExpSetS z) ↦ fun n : ℕ ↦ ∏ i : Fin r, z i ^ (k.1 i * n))
    have hone : (1 : ℕ → ℂ) ∈ M :=
      Submodule.subset_span ⟨⟨0, zero_mem_lexExpSetS z⟩, by ext n; simp⟩
    have hmul : ∀ {a b : ℕ → ℂ}, a ∈ M → b ∈ M → a * b ∈ M := fun {a b} ha hb ↦ by
      refine Submodule.span_induction (p := fun x _ ↦ x * b ∈ M)
        (fun x hx ↦ ?_) (by simp)
        (fun _ _ _ _ hx hy ↦ by rw [add_mul]; exact Submodule.add_mem M hx hy)
        (fun c _ _ hx ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem M c hx) ha
      refine Submodule.span_induction (p := fun y _ ↦ x * y ∈ M)
        (fun y hy ↦ ?_) (by simp)
        (fun _ _ _ _ hy₁ hy₂ ↦ by rw [mul_add]; exact Submodule.add_mem M hy₁ hy₂)
        (fun c _ _ hy ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem M c hy) hb
      obtain ⟨k₁, rfl⟩ := hx; obtain ⟨k₂, rfl⟩ := hy
      obtain ⟨k₃, hk₃⟩ := (lexExpEquivRootMonoid hz).surjective
        ⟨_, mul_mem_rootMonoidS ⟨k₁.1, rfl⟩ ⟨k₂.1, rfl⟩⟩
      have hk₃' : ∏ i : Fin r, z i ^ k₃.1 i =
          (∏ i : Fin r, z i ^ k₁.1 i) * ∏ i : Fin r, z i ^ k₂.1 i := by
        simpa only [lexExpEquivRootMonoid_apply] using congrArg Subtype.val hk₃
      refine Submodule.subset_span ⟨k₃, ?_⟩
      ext n; simp only [Pi.mul_apply, pow_mul, Finset.prod_pow, hk₃', mul_pow]
    let S : Subalgebra ℂ (ℕ → ℂ) :=
      { M with
        one_mem' := hone, mul_mem' := fun ha hb ↦ hmul ha hb
        algebraMap_mem' := fun c ↦ by
          rw [show algebraMap ℂ (ℕ → ℂ) c = c • (1 : ℕ → ℂ) by ext n; simp]
          exact Submodule.smul_mem M c hone }
    have hle : coeffAlg z ≤ S := Algebra.adjoin_le fun _ ⟨i, hi⟩ ↦ by
      obtain ⟨k, hk⟩ := (lexExpEquivRootMonoid hz).surjective ⟨z i, coord_mem_rootMonoidS z i⟩
      have hk' : ∏ j : Fin r, z j ^ k.1 j = z i := by
        simpa only [lexExpEquivRootMonoid_apply] using congrArg Subtype.val hk
      refine Submodule.subset_span ⟨k, ?_⟩
      subst hi; ext n; simp only [pow_mul, Finset.prod_pow, hk']
    intro ⟨a, ha⟩ _
    have hmem : a ∈ Submodule.span ℂ ((coeffAlg z).toSubmodule.subtype '' Set.range v) := by
      rw [← Set.range_comp]; exact hle ha
    rw [← Submodule.map_span, Submodule.mem_map] at hmem
    obtain ⟨b, hb, hba⟩ := hmem
    have hba' : b = ⟨a, ha⟩ := Subtype.ext hba; exact hba' ▸ hb
  exact Module.Basis.mk hli hsp

@[simp, grind =] theorem coeffBasisB_apply {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (k : ↥(lexExpSetS z)) (n : ℕ) :
    ((coeffBasisB hz k : coeffAlg z) : ℕ → ℂ) n = ∏ i : Fin r, z i ^ (k.1 i * n) := by
  unfold coeffBasisB; rw [Module.Basis.mk_apply]

/-- The basis elements of $\mathcal{B}$ remain linearly independent when restricted to
$\{n \in \mathbb{N} : 1 \le n\}$. -/
theorem linearIndependent_coeffBasisB_one_le {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) :
    LinearIndependent ℂ (fun (k : ↥(lexExpSetS z)) (n : {n : ℕ // 1 ≤ n}) ↦
      ∏ i : Fin r, z i ^ (k.1 i * n.1)) :=
  linearIndependent_iff'.mpr fun _ c hc k hk ↦
    coeff_eq_zero_of_sum_one_le hz c (fun n hn ↦ by simpa using congrFun hc ⟨n, hn⟩) k hk

/-- `coeffAlg z` is finite-dimensional over `ℂ`. -/
theorem finiteDimensional_coeffAlg {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) : FiniteDimensional ℂ (coeffAlg z) := by
  have : Finite ↥(lexExpSetS z) := (finite_lexExpSetS hz).to_subtype
  exact (coeffBasisB hz).finiteDimensional_of_finite

/-! ### 2. Periodicity, Boundedness (a), and Zero-Limit Rigidity (b) -/

/-- Existence of a common positive period `D ≥ 1` with `z i ^ D = 1` for all `i`. -/
theorem exists_common_period {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) : ∃ D : ℕ, 1 ≤ D ∧ ∀ i, z i ^ D = 1 := by
  classical
  choose d hd using hz
  refine ⟨∏ i : Fin r, d i, Finset.prod_pos fun i _ ↦ (hd i).1, fun i ↦ ?_⟩
  obtain ⟨q, hq⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
  rw [hq, pow_mul, (hd i).2, one_pow]

/-- Every sequence in `coeffAlg z` is periodic with any common period `D` of `z`. -/
theorem periodic_of_mem_coeffAlg {r : ℕ} {z : Fin r → ℂ} {D : ℕ}
    (hD : ∀ i, z i ^ D = 1) {a : ℕ → ℂ} (ha : a ∈ coeffAlg z) (n : ℕ) :
    a (n + D) = a n := by
  let P : Subalgebra ℂ (ℕ → ℂ) :=
    { carrier := {f | ∀ m, f (m + D) = f m}, one_mem' := fun _ ↦ rfl, zero_mem' := fun _ ↦ rfl
      mul_mem' := fun hf hg m ↦ by simp [hf m, hg m]
      add_mem' := fun hf hg m ↦ by simp [hf m, hg m]
      algebraMap_mem' := fun _ _ ↦ rfl }
  have hle : coeffAlg z ≤ P := Algebra.adjoin_le fun _ ⟨i, hi⟩ m ↦ by subst hi; simp [pow_add, hD i]
  exact hle ha n

/-- Sequences in `coeffAlg z` share a uniform common period `D ≥ 1`. -/
theorem coeffAlg_periodic {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ a ∈ coeffAlg z, ∀ n : ℕ, a (n + D) = a n :=
  let ⟨D, hD1, hD⟩ := exists_common_period hz
  ⟨D, hD1, fun _ ha ↦ periodic_of_mem_coeffAlg hD ha⟩

private lemma periodic_add_mul {a : ℕ → ℂ} {D : ℕ} (hper : ∀ m, a (m + D) = a m)
    (n k : ℕ) : a (n + k * D) = a n := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]

/-- Property (a): every sequence `a ∈ coeffAlg z` is bounded. -/
theorem coeffAlg_bounded {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {a : ℕ → ℂ} (ha : a ∈ coeffAlg z) :
    ∃ C : ℝ, ∀ n : ℕ, ‖a n‖ ≤ C := by
  obtain ⟨D, hD1, hper⟩ := coeffAlg_periodic hz
  refine ⟨∑ j ∈ Finset.range D, ‖a j‖, fun n ↦ ?_⟩
  have hmod : a n = a (n % D) := by
    conv_lhs => rw [← Nat.mod_add_div n D, mul_comm D (n / D)]
    exact periodic_add_mul (hper a ha) (n % D) (n / D)
  rw [hmod]
  exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr (Nat.mod_lt n hD1))

/-- Property (b): if `a ∈ coeffAlg z` tends to `0` at infinity, then `a = 0`. -/
theorem coeffAlg_eq_zero_of_tendsto_zero {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {a : ℕ → ℂ} (ha : a ∈ coeffAlg z)
    (ht : Tendsto a atTop (𝓝 0)) : a = 0 := by
  obtain ⟨D, hD1, hper⟩ := coeffAlg_periodic hz
  ext n; change a n = 0
  have hsub : Tendsto (fun k : ℕ ↦ n + k * D) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun k hk ↦ le_trans (by simpa using hk)
      (le_trans (Nat.mul_le_mul_left k hD1) (Nat.le_add_left _ _))⟩
  have hlim : Tendsto (fun _ : ℕ ↦ a n) atTop (𝓝 0) :=
    (ht.comp hsub).congr fun k ↦ periodic_add_mul (hper a ha) n k
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- Property (b) in Landau form: if `a ∈ coeffAlg z` and `a =o[atTop] 1`, then `a = 0`. -/
theorem coeffAlg_eq_zero_of_isLittleO_one {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {a : ℕ → ℂ} (ha : a ∈ coeffAlg z)
    (ho : a =o[atTop] (fun _ : ℕ ↦ (1 : ℝ))) : a = 0 :=
  coeffAlg_eq_zero_of_tendsto_zero hz ha ((Asymptotics.isLittleO_one_iff ℝ).mp ho)

/-! ### 3. Comparison Scale `scaleE`, Asymptotic Expansions, Uniqueness, Gluing, and `regVal` -/

/-- Comparison scale element $(\log n)^l n^{-m}$ on $\mathbb{N}$ for $l \in \mathbb{N}$ and
$m \in \mathbb{Z}$. -/
noncomputable def scaleE (l : ℕ) (m : ℤ) (n : ℕ) : ℂ :=
  (Real.log (n : ℝ) : ℂ) ^ l * (n : ℂ) ^ (-m)
theorem scaleE_def (l : ℕ) (m : ℤ) (n : ℕ) :
    scaleE l m n = (Real.log (n : ℝ) : ℂ) ^ l * (n : ℂ) ^ (-m) := by rfl

@[simp, grind =] theorem scaleE_zero_zero (n : ℕ) : scaleE 0 0 n = 1 := by simp [scaleE_def]

/-- Multiplicativity of `scaleE` for `1 ≤ n`. -/
theorem scaleE_mul_scaleE (l₁ l₂ : ℕ) (m₁ m₂ : ℤ) {n : ℕ} (hn : 1 ≤ n) :
    scaleE l₁ m₁ n * scaleE l₂ m₂ n = scaleE (l₁ + l₂) (m₁ + m₂) n := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [scaleE_def, pow_add, neg_add, zpow_add₀ hn0]; ring

private lemma norm_scaleE_eq {l : ℕ} {m : ℤ} {n : ℕ} (hn : 1 ≤ n) :
    ‖scaleE l m n‖ = Real.log (n : ℝ) ^ l * (n : ℝ) ^ (-m) := by
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rw [scaleE_def, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hlog,
    norm_zpow, Complex.norm_natCast]

/-- Dominance of power steps: if `A < m`, then `scaleE l m =o[atTop] (n ↦ n^{-A})`. -/
theorem scaleE_isLittleO_zpow (l : ℕ) {m A : ℤ} (hmA : A < m) :
    scaleE l m =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) := by
  have hpos : (0 : ℝ) < (m - A : ℤ) := by exact_mod_cast sub_pos.mpr hmA
  have hlog : (fun n : ℕ ↦ Real.log (n : ℝ) ^ l) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ ((m - A : ℤ) : ℝ) := by
    refine ((isLittleO_log_rpow_rpow_atTop (l : ℝ) hpos).comp_tendsto
      tendsto_natCast_atTop_atTop).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n _
    dsimp only [Function.comp_apply]; rw [Real.rpow_natCast]
  have hmul := hlog.mul_isBigO (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (-m)) atTop)
  refine Asymptotics.isLittleO_norm_left.mp (hmul.congr' ?_ ?_)
  · filter_upwards [eventually_ge_atTop 1] with n hn; rw [norm_scaleE_eq hn]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [Real.rpow_intCast, ← zpow_add₀ (Nat.cast_ne_zero.mpr (by omega))]; congr 1; ring

private lemma zpow_isBigO_scaleE {A m₁ : ℤ} (hAm : m₁ ≤ A) (l : ℕ) :
    (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) =O[atTop] scaleE l m₁ := by
  have hlog_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hlog_ev] with n hn hlog1
  rw [one_mul, norm_scaleE_eq hn, Real.norm_of_nonneg (zpow_nonneg (Nat.cast_nonneg n) _)]
  calc (n : ℝ) ^ (-A) ≤ (n : ℝ) ^ (-m₁) :=
        zpow_le_zpow_right₀ (by exact_mod_cast hn) (neg_le_neg hAm)
    _ = 1 * (n : ℝ) ^ (-m₁) := (one_mul _).symm
    _ ≤ Real.log (n : ℝ) ^ l * (n : ℝ) ^ (-m₁) :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ hlog1) (zpow_nonneg (Nat.cast_nonneg n) _)

/-- Strict dominance in the scale $\mathcal{E}$ when `m₁ < m₂`, or `m₁ = m₂` and `l₂ < l₁`. -/
theorem scaleE_isLittleO_scaleE {l₁ l₂ : ℕ} {m₁ m₂ : ℤ}
    (h : m₁ < m₂ ∨ (m₁ = m₂ ∧ l₂ < l₁)) :
    scaleE l₂ m₂ =o[atTop] scaleE l₁ m₁ := by
  rcases h with hlt | ⟨rfl, hlt⟩
  · exact (scaleE_isLittleO_zpow l₂ hlt).trans_isBigO (zpow_isBigO_scaleE le_rfl l₁)
  · have hlog_o : (fun n : ℕ ↦ Real.log (n : ℝ) ^ l₂) =o[atTop]
        fun n : ℕ ↦ Real.log (n : ℝ) ^ l₁ := by
      refine Asymptotics.isLittleO_of_tendsto' ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with n hn h0
        have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        exact absurd h0 (pow_ne_zero l₁ hpos.ne')
      · have ht : Tendsto (fun n : ℕ ↦ (Real.log (n : ℝ) ^ (l₁ - l₂))⁻¹) atTop (𝓝 0) :=
          ((tendsto_pow_atTop (Nat.sub_ne_zero_of_lt hlt)).comp
            (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
        refine ht.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn
        have hpos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
        have hpow : Real.log (n : ℝ) ^ l₁ =
            Real.log (n : ℝ) ^ l₂ * Real.log (n : ℝ) ^ (l₁ - l₂) := by
          rw [← pow_add, Nat.add_sub_cancel' hlt.le]
        rw [hpow]; field_simp [hpos.ne']
    have hmul := hlog_o.mul_isBigO (Asymptotics.isBigO_refl (fun n : ℕ ↦ (n : ℝ) ^ (-m₁)) atTop)
    refine Asymptotics.isLittleO_norm_left.mp
      (Asymptotics.isLittleO_norm_right.mp (hmul.congr' ?_ ?_)) <;>
      (filter_upwards [eventually_ge_atTop 1] with n hn; rw [norm_scaleE_eq hn])

/-- Predicate on a coefficient family `(a l m)_{l ∈ ℕ, m ∈ ℤ}` in `coeffAlg z`:
every `a l m ∈ coeffAlg z`, `a l m = 0` for `m` sufficiently small, and for each `m` only
finitely many `l` are nonzero. -/
def IsAsympCoeffFamily {r : ℕ} (z : Fin r → ℂ) (a : ℕ → ℤ → ℕ → ℂ) : Prop :=
  (∀ l m, a l m ∈ coeffAlg z) ∧ (∃ m₀ : ℤ, ∀ m < m₀, ∀ l, a l m = 0) ∧
    ∀ m : ℤ, ∃ L : ℕ, ∀ l ≥ L, a l m = 0

@[simp, grind =] theorem isAsympCoeffFamily_iff {r : ℕ} {z : Fin r → ℂ} {a : ℕ → ℤ → ℕ → ℂ} :
    IsAsympCoeffFamily z a ↔ (∀ l m, a l m ∈ coeffAlg z) ∧
      (∃ m₀ : ℤ, ∀ m < m₀, ∀ l, a l m = 0) ∧ ∀ m : ℤ, ∃ L : ℕ, ∀ l ≥ L, a l m = 0 := by rfl

/-- Every coefficient `a l m` of an `IsAsympCoeffFamily z a` belongs to `coeffAlg z`. -/
theorem IsAsympCoeffFamily.mem {r : ℕ} {z : Fin r → ℂ} {a : ℕ → ℤ → ℕ → ℂ}
    (ha : IsAsympCoeffFamily z a) (l : ℕ) (m : ℤ) : a l m ∈ coeffAlg z := ha.1 l m

/-- Asymptotic expansion relation: `a` is an `IsAsympCoeffFamily z a` and for every `A : ℤ`,
truncating at `(m₀, L)` covering all nonzero terms with `m ≤ A` yields an `o(n^{-A})`
remainder. -/
def IsAsympExpansion {r : ℕ} (z : Fin r → ℂ) (u : ℕ → ℂ) (a : ℕ → ℤ → ℕ → ℂ) : Prop :=
  IsAsympCoeffFamily z a ∧ ∀ A : ℤ, ∃ m₀ : ℤ, ∃ L : ℕ,
    (∀ m < m₀, ∀ l, a l m = 0) ∧ (∀ m ≤ A, ∀ l ≥ L, a l m = 0) ∧
    (fun n : ℕ ↦ u n - ∑ m ∈ Finset.Icc m₀ A, ∑ l ∈ Finset.range L, a l m n * scaleE l m n)
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ))

@[simp, grind =] theorem isAsympExpansion_iff {r : ℕ} {z : Fin r → ℂ} {u : ℕ → ℂ}
    {a : ℕ → ℤ → ℕ → ℂ} :
    IsAsympExpansion z u a ↔ IsAsympCoeffFamily z a ∧ ∀ A : ℤ, ∃ m₀ : ℤ, ∃ L : ℕ,
      (∀ m < m₀, ∀ l, a l m = 0) ∧ (∀ m ≤ A, ∀ l ≥ L, a l m = 0) ∧
      (fun n : ℕ ↦ u n - ∑ m ∈ Finset.Icc m₀ A, ∑ l ∈ Finset.range L, a l m n * scaleE l m n)
        =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) := by rfl

/-- Every coefficient `a l m` of an `IsAsympExpansion z u a` belongs to `coeffAlg z`. -/
theorem IsAsympExpansion.coeff_mem {r : ℕ} {z : Fin r → ℂ} {u : ℕ → ℂ} {a : ℕ → ℤ → ℕ → ℂ}
    (ha : IsAsympExpansion z u a) (l : ℕ) (m : ℤ) : a l m ∈ coeffAlg z := ha.1.1 l m

/-- Property that a sequence `u` admits an asymptotic expansion relative to `scaleE` with
coefficients in `coeffAlg z`. -/
def HasAsympExpansion {r : ℕ} (z : Fin r → ℂ) (u : ℕ → ℂ) : Prop :=
  ∃ a, IsAsympExpansion z u a

@[simp, grind =] theorem hasAsympExpansion_iff {r : ℕ} {z : Fin r → ℂ} {u : ℕ → ℂ} :
    HasAsympExpansion z u ↔ ∃ a, IsAsympExpansion z u a := by rfl

private lemma asympSum_eq_of_cover {a : ℕ → ℤ → ℕ → ℂ} {A m₀ m₀' : ℤ} {L L' : ℕ}
    (hm₀ : ∀ m < m₀, ∀ l, a l m = 0) (hm₀' : ∀ m < m₀', ∀ l, a l m = 0)
    (hL : ∀ m ≤ A, ∀ l ≥ L, a l m = 0) (hL' : ∀ m ≤ A, ∀ l ≥ L', a l m = 0) (n : ℕ) :
    ∑ m ∈ Finset.Icc m₀ A, ∑ l ∈ Finset.range L, a l m n * scaleE l m n =
      ∑ m ∈ Finset.Icc m₀' A, ∑ l ∈ Finset.range L', a l m n * scaleE l m n := by
  have hsub : ∀ {m₁ : ℤ} {L₁ : ℕ}, min m₀ m₀' ≤ m₁ → L₁ ≤ max L L' →
      (∀ m < m₁, ∀ l, a l m = 0) → (∀ m ≤ A, ∀ l ≥ L₁, a l m = 0) →
      ∑ m ∈ Finset.Icc m₁ A, ∑ l ∈ Finset.range L₁, a l m n * scaleE l m n =
        ∑ m ∈ Finset.Icc (min m₀ m₀') A, ∑ l ∈ Finset.range (max L L'), a l m n * scaleE l m n := by
    intro m₁ L₁ hm₁_ge hL₁_le hm₁ hL₁
    rw [Finset.sum_subset (Finset.Icc_subset_Icc_left hm₁_ge)]
    · refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_subset
        (Finset.range_mono hL₁_le) fun l _ hl ↦ ?_
      rw [hL₁ m (Finset.mem_Icc.mp hm).2 l (by simpa using hl)]; simp
    · intro m hm_big hm
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hmA : m ≤ A := (Finset.mem_Icc.mp hm_big).2
      rw [hm₁ m (by simp only [Finset.mem_Icc, hmA, and_true, not_le] at hm; exact hm) l]; simp
  exact (hsub (min_le_left _ _) (le_max_left _ _) hm₀ hL).trans
    (hsub (min_le_right _ _) (le_max_right _ _) hm₀' hL').symm

/-- For any `(m₀, L)` covering all nonzero `(l, m)` with `m ≤ A`, the truncated remainder in
`IsAsympExpansion z u a` is `o(n^{-A})`. -/
theorem IsAsympExpansion.isLittleO_of_cover {r : ℕ} {z : Fin r → ℂ} {u : ℕ → ℂ}
    {a : ℕ → ℤ → ℕ → ℂ} (ha : IsAsympExpansion z u a) {A m₀ : ℤ} {L : ℕ}
    (hm₀ : ∀ m < m₀, ∀ l, a l m = 0) (hL : ∀ m ≤ A, ∀ l ≥ L, a l m = 0) :
    (fun n : ℕ ↦ u n - ∑ m ∈ Finset.Icc m₀ A, ∑ l ∈ Finset.range L, a l m n * scaleE l m n)
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) := by
  obtain ⟨m₀', L', hm₀', hL', ho⟩ := ha.2 A
  exact ho.congr_left fun n ↦ by rw [asympSum_eq_of_cover hm₀ hm₀' hL hL' n]

/-- Truncation uniqueness: if a finite `coeffAlg z`-linear combination of `scaleE l m` over
`m ∈ [m₀, A]` and `l < L` is `o(n^{-A})`, then all its coefficients vanish. -/
theorem eq_of_isLittleO_asympSum {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {c : ℕ → ℤ → ℕ → ℂ}
    (hc : ∀ l m, c l m ∈ coeffAlg z) {m₀ A : ℤ} {L : ℕ}
    (ho : (fun n : ℕ ↦ ∑ m ∈ Finset.Icc m₀ A, ∑ l ∈ Finset.range L, c l m n * scaleE l m n)
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ))) :
    ∀ m ∈ Finset.Icc m₀ A, ∀ l ∈ Finset.range L, c l m = 0 := by
  classical
  by_contra hne; push Not at hne
  let M : Finset ℤ := (Finset.Icc m₀ A).filter fun m ↦ ∃ l ∈ Finset.range L, c l m ≠ 0
  have hMne : M.Nonempty :=
    let ⟨m, hm, l, hl, hclm⟩ := hne; ⟨m, Finset.mem_filter.mpr ⟨hm, l, hl, hclm⟩⟩
  let m₁ := M.min' hMne
  have hm₁_mem : m₁ ∈ M := Finset.min'_mem M hMne
  have hm₁_Icc : m₁ ∈ Finset.Icc m₀ A := (Finset.mem_filter.mp hm₁_mem).1
  let K : Finset ℕ := (Finset.range L).filter fun l ↦ c l m₁ ≠ 0
  have hKne : K.Nonempty :=
    let ⟨l, hl, hcl⟩ := (Finset.mem_filter.mp hm₁_mem).2; ⟨l, Finset.mem_filter.mpr ⟨hl, hcl⟩⟩
  let l₀ := K.max' hKne
  have hl₀_mem : l₀ ∈ K := Finset.max'_mem K hKne
  have hl₀_range : l₀ ∈ Finset.range L := (Finset.mem_filter.mp hl₀_mem).1
  have hcO : ∀ l m, c l m =O[atTop] (fun _ : ℕ ↦ (1 : ℂ)) := fun l m ↦
    let ⟨C, hC⟩ := coeffAlg_bounded hz (hc l m)
    Asymptotics.isBigO_iff.mpr ⟨C, Eventually.of_forall fun n ↦ by simpa using hC n⟩
  have hterm_o : ∀ m ∈ Finset.Icc m₀ A, ∀ l ∈ Finset.range L,
      (m = m₁ ∧ l = l₀) ∨ (fun n : ℕ ↦ c l m n * scaleE l m n) =o[atTop] scaleE l₀ m₁ := by
    intro m hm l hl
    rcases lt_trichotomy m m₁ with hlt | rfl | hgt
    · right
      have h0 : c l m = 0 := Classical.not_not.mp fun hnz ↦
        not_le_of_gt hlt (Finset.min'_le M m (Finset.mem_filter.mpr ⟨hm, l, hl, hnz⟩))
      simp [h0]
    · rcases lt_trichotomy l l₀ with hl_lt | hl_eq | hl_gt
      · exact Or.inr (((hcO l m₁).mul_isLittleO
          (scaleE_isLittleO_scaleE (l₁ := l₀) (l₂ := l) (Or.inr ⟨rfl, hl_lt⟩))).congr_right
          fun _ ↦ one_mul _)
      · exact Or.inl ⟨rfl, hl_eq⟩
      · right
        have h0 : c l m₁ = 0 := Classical.not_not.mp fun hnz ↦
          not_le_of_gt hl_gt (Finset.le_max' K l (Finset.mem_filter.mpr ⟨hl, hnz⟩))
        simp [h0]
    · exact Or.inr (((hcO l m).mul_isLittleO
        (scaleE_isLittleO_scaleE (l₁ := l₀) (l₂ := l) (Or.inl hgt))).congr_right
        fun _ ↦ one_mul _)
  have hsum_o := ho.trans_isBigO (zpow_isBigO_scaleE (Finset.mem_Icc.mp hm₁_Icc).2 l₀)
  have hother_o : (fun n : ℕ ↦ ∑ m ∈ Finset.Icc m₀ A, ∑ l ∈ Finset.range L,
      if m = m₁ ∧ l = l₀ then 0 else c l m n * scaleE l m n) =o[atTop] scaleE l₀ m₁ :=
    Asymptotics.IsLittleO.fun_sum fun m hm ↦ Asymptotics.IsLittleO.fun_sum fun l hl ↦ by
      split_ifs with hp; exacts [by simp, (hterm_o m hm l hl).resolve_left hp]
  have hisol : (fun n : ℕ ↦ c l₀ m₁ n * scaleE l₀ m₁ n) =o[atTop] scaleE l₀ m₁ := by
    refine (hsum_o.sub hother_o).congr_left fun n ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single m₁]
    · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single l₀]
      · simp
      · exact fun l _ hne ↦ by simp [hne]
      · exact fun hl ↦ absurd hl₀_range hl
    · intro m _ hne; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_eq_zero fun l _ ↦ by simp [hne]
    · exact fun hm ↦ absurd hm₁_Icc hm
  have hlim : Tendsto (c l₀ m₁) atTop (𝓝 0) := by
    refine hisol.tendsto_div_nhds_zero.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hsc_ne : scaleE l₀ m₁ n ≠ 0 := mul_ne_zero
      (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hlog_pos.ne'))
      (zpow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega)))
    simp [mul_div_cancel_right₀ _ hsc_ne]
  exact (Finset.mem_filter.mp hl₀_mem).2 (coeffAlg_eq_zero_of_tendsto_zero hz (hc l₀ m₁) hlim)

/-- Uniqueness of asymptotic expansions relative to `scaleE` with coefficients in `coeffAlg z`. -/
theorem IsAsympExpansion.unique {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u : ℕ → ℂ} {a b : ℕ → ℤ → ℕ → ℂ}
    (ha : IsAsympExpansion z u a) (hb : IsAsympExpansion z u b) : a = b := by
  ext l m n
  obtain ⟨m₀₁, L₁, hm₀₁, hL₁, _⟩ := ha.2 m; obtain ⟨m₀₂, L₂, hm₀₂, hL₂, _⟩ := hb.2 m
  let m₀ := min m₀₁ m₀₂; let L := max L₁ L₂
  have ha' := ha.isLittleO_of_cover (A := m) (m₀ := m₀) (L := L)
    (fun m' hm' ↦ hm₀₁ m' (lt_of_lt_of_le hm' (min_le_left _ _)))
    (fun m' hm' l' hl' ↦ hL₁ m' hm' l' (le_trans (le_max_left _ _) hl'))
  have hb' := hb.isLittleO_of_cover (A := m) (m₀ := m₀) (L := L)
    (fun m' hm' ↦ hm₀₂ m' (lt_of_lt_of_le hm' (min_le_right _ _)))
    (fun m' hm' l' hl' ↦ hL₂ m' hm' l' (le_trans (le_max_right _ _) hl'))
  have hdiff : (fun n ↦ ∑ m' ∈ Finset.Icc m₀ m, ∑ l' ∈ Finset.range L,
      (a l' m' - b l' m') n * scaleE l' m' n) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-m : ℤ)) :=
    (hb'.sub ha').congr_left fun _ ↦ by
      simp only [sub_mul, Finset.sum_sub_distrib, Pi.sub_apply]; abel
  have hzero := eq_of_isLittleO_asympSum hz
    (fun l' m' ↦ Subalgebra.sub_mem (coeffAlg z) (ha.1.1 l' m') (hb.1.1 l' m')) hdiff
  by_cases hm : m < m₀
  · rw [hm₀₁ m (lt_of_lt_of_le hm (min_le_left _ _)) l,
      hm₀₂ m (lt_of_lt_of_le hm (min_le_right _ _)) l]
  · by_cases hl : l < L
    · exact congrFun (sub_eq_zero.mp
        (hzero m (Finset.mem_Icc.mpr ⟨not_lt.mp hm, le_rfl⟩) l (Finset.mem_range.mpr hl))) n
    · rw [hL₁ m le_rfl l (le_trans (le_max_left _ _) (not_lt.mp hl)),
        hL₂ m le_rfl l (le_trans (le_max_right _ _) (not_lt.mp hl))]

private lemma asympTrunc_drop_gt {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {c : ℕ → ℤ → ℕ → ℂ}
    (hc : ∀ l m, c l m ∈ coeffAlg z) {m₀ A B : ℤ} {L : ℕ} (hAB : A ≤ B) :
    (fun n : ℕ ↦ ∑ m ∈ Finset.Icc m₀ B, ∑ l ∈ Finset.range L, c l m n * scaleE l m n -
        ∑ m ∈ Finset.Icc m₀ A, ∑ l ∈ Finset.range L, c l m n * scaleE l m n)
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) := by
  have hsub : ∀ n, ∑ m ∈ Finset.Icc m₀ B, ∑ l ∈ Finset.range L, c l m n * scaleE l m n -
      ∑ m ∈ Finset.Icc m₀ A, ∑ l ∈ Finset.range L, c l m n * scaleE l m n =
      ∑ m ∈ Finset.Icc (max m₀ (A + 1)) B, ∑ l ∈ Finset.range L, c l m n * scaleE l m n := by
    intro n; rw [sub_eq_iff_eq_add, ← Finset.sum_union]
    · exact Finset.sum_congr (by ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega)
        fun _ _ ↦ rfl
    · rw [Finset.disjoint_left]; intro m hm₁ hm₂; simp only [Finset.mem_Icc] at hm₁ hm₂; omega
  simp_rw [hsub]
  refine Asymptotics.IsLittleO.fun_sum fun m hm ↦ Asymptotics.IsLittleO.fun_sum fun l _ ↦ ?_
  obtain ⟨C, hC⟩ := coeffAlg_bounded hz (hc l m)
  have hcO : c l m =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    Asymptotics.isBigO_iff.mpr ⟨C, Eventually.of_forall fun n ↦ by simpa using hC n⟩
  have hmA : A < m := by simp only [Finset.mem_Icc] at hm; omega
  exact (hcO.mul_isLittleO (scaleE_isLittleO_zpow l hmA)).congr_right fun _ ↦ one_mul _

private lemma zpow_neg_isBigO_zpow_neg {A B : ℤ} (hAB : A ≤ B) :
    (fun n : ℕ ↦ (n : ℝ) ^ (-B : ℤ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [one_mul, Real.norm_of_nonneg (zpow_nonneg (Nat.cast_nonneg n) _),
    Real.norm_of_nonneg (zpow_nonneg (Nat.cast_nonneg n) _)]
  exact zpow_le_zpow_right₀ (by exact_mod_cast hn) (neg_le_neg hAB)

/-- Truncation gluing from sufficiently large precision orders: if for every `A ≥ A₀` there is a
finite `coeffAlg z`-truncation up to `m ≤ A` with `o(n^{-A})` remainder, then `u` admits a full
asymptotic expansion `HasAsympExpansion z u`. -/
theorem hasAsympExpansion_of_eventually_trunc {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u : ℕ → ℂ} (A₀ : ℤ)
    (htrunc : ∀ A : ℤ, A₀ ≤ A → ∃ (m₀ : ℤ) (L : ℕ) (c : ℕ → ℤ → ℕ → ℂ),
      (∀ l m, c l m ∈ coeffAlg z) ∧
      (fun n : ℕ ↦ u n - ∑ m ∈ Finset.Icc m₀ A, ∑ l ∈ Finset.range L, c l m n * scaleE l m n)
        =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ))) :
    HasAsympExpansion z u := by
  classical
  have hex : ∀ B : ℤ, ∃ (m₀ : ℤ) (L : ℕ) (w : ℕ → ℤ → ℕ → ℂ),
      (∀ l m, w l m ∈ coeffAlg z) ∧ (∀ m < m₀, ∀ l, w l m = 0) ∧ (∀ m, ∀ l ≥ L, w l m = 0) ∧
      (A₀ ≤ B →
        (fun n : ℕ ↦ u n - ∑ m ∈ Finset.Icc m₀ B, ∑ l ∈ Finset.range L, w l m n * scaleE l m n)
          =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-B : ℤ))) := fun B ↦ by
    by_cases hB : A₀ ≤ B
    · obtain ⟨m₀, L, c, hc, ho⟩ := htrunc B hB
      refine ⟨m₀, L, fun l m ↦ if m₀ ≤ m ∧ l < L then c l m else 0,
        fun l m ↦ by dsimp only; split_ifs; exacts [hc l m, (coeffAlg z).zero_mem],
        fun m hm _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le_of_gt hm),
        fun _ _ hl ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (not_lt_of_ge hl),
        fun _ ↦ ho.congr_left fun n ↦ ?_⟩
      congr 1; refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l hl ↦ ?_
      dsimp only
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨(Finset.mem_Icc.mp hm).1, Finset.mem_range.mp hl⟩ h]
    · exact ⟨0, 0, 0, fun _ _ ↦ (coeffAlg z).zero_mem, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
        fun h ↦ absurd h hB⟩
  choose m₀f Lf wf hwf_mem hwf_lt hwf_ge hwf_o using hex
  have hwf_cover : ∀ {B M₀ : ℤ} {L : ℕ}, A₀ ≤ B → M₀ ≤ m₀f B → Lf B ≤ L →
      (fun n : ℕ ↦ u n - ∑ m ∈ Finset.Icc M₀ B, ∑ l ∈ Finset.range L, wf B l m n * scaleE l m n)
        =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-B : ℤ)) := fun hB hM₀ hL ↦
    (hwf_o _ hB).congr_left fun n ↦ by
      rw [asympSum_eq_of_cover (hwf_lt _) (fun m hm ↦ hwf_lt _ m (lt_of_lt_of_le hm hM₀))
        (fun m _ ↦ hwf_ge _ m) (fun m _ l hl ↦ hwf_ge _ m l (hL.trans hl)) n]
  have hwf_eq : ∀ {B₁ B₂ : ℤ}, A₀ ≤ B₁ → B₁ ≤ B₂ → ∀ m ≤ B₁, ∀ l, wf B₁ l m = wf B₂ l m := by
    intro B₁ B₂ hB₁ hB₁₂ m hmB₁ l
    let M₀ := min (m₀f B₁) (m₀f B₂); let L := max (Lf B₁) (Lf B₂)
    have ho₁ := hwf_cover (M₀ := M₀) (L := L) hB₁ (min_le_left _ _) (le_max_left _ _)
    have ho₂_raw := (hwf_cover (M₀ := M₀) (L := L) (hB₁.trans hB₁₂) (min_le_right _ _)
      (le_max_right _ _)).trans_isBigO (zpow_neg_isBigO_zpow_neg hB₁₂)
    have ho₂ : (fun n : ℕ ↦ u n -
        ∑ m' ∈ Finset.Icc M₀ B₁, ∑ l' ∈ Finset.range L, wf B₂ l' m' n * scaleE l' m' n)
        =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-B₁ : ℤ)) :=
      (ho₂_raw.add (asympTrunc_drop_gt hz (hwf_mem B₂) (m₀ := M₀) (L := L) hB₁₂)).congr_left
        fun _ ↦ by abel
    have hdiff : (fun n : ℕ ↦ ∑ m' ∈ Finset.Icc M₀ B₁, ∑ l' ∈ Finset.range L,
        (wf B₁ l' m' - wf B₂ l' m') n * scaleE l' m' n)
        =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-B₁ : ℤ)) :=
      (ho₂.sub ho₁).congr_left fun _ ↦ by
        simp only [sub_mul, Finset.sum_sub_distrib, Pi.sub_apply]; abel
    have hzero := eq_of_isLittleO_asympSum hz
      (fun l' m' ↦ Subalgebra.sub_mem (coeffAlg z) (hwf_mem B₁ l' m') (hwf_mem B₂ l' m')) hdiff
    by_cases hm : m < M₀
    · rw [hwf_lt B₁ m (lt_of_lt_of_le hm (min_le_left _ _)) l,
        hwf_lt B₂ m (lt_of_lt_of_le hm (min_le_right _ _)) l]
    · by_cases hl : l < L
      · exact sub_eq_zero.mp
          (hzero m (Finset.mem_Icc.mpr ⟨not_lt.mp hm, hmB₁⟩) l (Finset.mem_range.mpr hl))
      · rw [hwf_ge B₁ m l (le_trans (le_max_left _ _) (not_lt.mp hl)),
          hwf_ge B₂ m l (le_trans (le_max_right _ _) (not_lt.mp hl))]
  let a : ℕ → ℤ → ℕ → ℂ := fun l m ↦ wf (max A₀ m) l m
  have ha_lt : ∀ m < min (m₀f A₀) A₀, ∀ l, a l m = 0 := fun m hm l ↦ by
    dsimp only [a]; rw [max_eq_left (le_of_lt (lt_of_lt_of_le hm (min_le_right _ _)))]
    exact hwf_lt A₀ m (lt_of_lt_of_le hm (min_le_left _ _)) l
  refine ⟨a, ⟨fun l m ↦ hwf_mem (max A₀ m) l m, ⟨min (m₀f A₀) A₀, ha_lt⟩,
    fun m ↦ ⟨Lf (max A₀ m), hwf_ge (max A₀ m) m⟩⟩, fun A ↦ ?_⟩
  let B := max A₀ A; let M₀ := min (m₀f B) (min (m₀f A₀) A₀)
  have ha_eq_B : ∀ m ≤ A, ∀ l, a l m = wf B l m := fun m hmA l ↦
    hwf_eq (le_max_left A₀ m)
      (max_le (le_max_left A₀ A) (hmA.trans (le_max_right A₀ A))) m (le_max_right A₀ m) l
  refine ⟨M₀, Lf B, fun m hm ↦ ha_lt m (lt_of_lt_of_le hm (min_le_right _ _)),
    fun m hmA l hl ↦ by rw [ha_eq_B m hmA l]; exact hwf_ge B m l hl, ?_⟩
  have ho_B := (hwf_cover (M₀ := M₀) (L := Lf B) (le_max_left A₀ A) (min_le_left _ _)
    le_rfl).trans_isBigO (zpow_neg_isBigO_zpow_neg (le_max_right A₀ A))
  have ho_drop := asympTrunc_drop_gt hz (hwf_mem B) (m₀ := M₀) (L := Lf B) (le_max_right A₀ A)
  refine (ho_B.add ho_drop).congr_left fun n ↦ ?_
  have hsum_eq : ∑ m ∈ Finset.Icc M₀ A, ∑ l ∈ Finset.range (Lf B), wf B l m n * scaleE l m n =
      ∑ m ∈ Finset.Icc M₀ A, ∑ l ∈ Finset.range (Lf B), a l m n * scaleE l m n :=
    Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun l _ ↦ by
      rw [ha_eq_B m (Finset.mem_Icc.mp hm).2 l]
  rw [← hsum_eq]; abel

/-- Truncation gluing from all integer orders `A : ℤ`: if for every `A : ℤ` there is a finite
`coeffAlg z`-truncation up to `m ≤ A` with `o(n^{-A})` remainder, then `HasAsympExpansion z u`. -/
theorem hasAsympExpansion_of_forall_trunc {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u : ℕ → ℂ}
    (htrunc : ∀ A : ℤ, ∃ (m₀ : ℤ) (L : ℕ) (c : ℕ → ℤ → ℕ → ℂ),
      (∀ l m, c l m ∈ coeffAlg z) ∧
      (fun n : ℕ ↦ u n - ∑ m ∈ Finset.Icc m₀ A, ∑ l ∈ Finset.range L, c l m n * scaleE l m n)
        =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ))) :
    HasAsympExpansion z u :=
  hasAsympExpansion_of_eventually_trunc hz 0 fun A _ ↦ htrunc A

/-- Predicate asserting that `u` has an asymptotic expansion whose coefficients vanish for all
`m < M`. -/
def asympOrderGe {r : ℕ} (z : Fin r → ℂ) (u : ℕ → ℂ) (M : ℤ) : Prop :=
  ∃ a, IsAsympExpansion z u a ∧ ∀ m < M, ∀ l, a l m = 0

theorem asympOrderGe_def {r : ℕ} (z : Fin r → ℂ) (u : ℕ → ℂ) (M : ℤ) :
    asympOrderGe z u M = (∃ a, IsAsympExpansion z u a ∧ ∀ m < M, ∀ l, a l m = 0) := by rfl

@[simp, grind =] theorem asympOrderGe_iff {r : ℕ} {z : Fin r → ℂ} {u : ℕ → ℂ} {M : ℤ} :
    asympOrderGe z u M ↔ ∃ a, IsAsympExpansion z u a ∧ ∀ m < M, ∀ l, a l m = 0 := by rfl

/-- Order of the asymptotic expansion of `u` relative to `scaleE` and `coeffAlg z`: the smallest
`m : ℤ` for which some coefficient `a l m` is nonzero, or `⊤` when all coefficients vanish (or
when `u` admits no expansion). -/
noncomputable def asympOrder {r : ℕ} (z : Fin r → ℂ) (u : ℕ → ℂ) : WithTop ℤ := by
  classical
  exact if hu : HasAsympExpansion z u then
    if ∃ m : ℤ, ∃ l : ℕ, Classical.choose hu l m ≠ 0 then
      ((sInf {m : ℤ | ∃ l : ℕ, Classical.choose hu l m ≠ 0} : ℤ) : WithTop ℤ)
    else ⊤
  else ⊤

private lemma bddBelow_asympSupport {r : ℕ} {z : Fin r → ℂ} {a : ℕ → ℤ → ℕ → ℂ}
    (ha : IsAsympCoeffFamily z a) : BddBelow {m : ℤ | ∃ l : ℕ, a l m ≠ 0} :=
  let ⟨m₀, hm₀⟩ := ha.2.1
  ⟨m₀, fun m ⟨l, hl⟩ ↦ le_of_not_gt fun hm ↦ hl (hm₀ m hm l)⟩

/-- Lower-bound characterization of `asympOrder`: when `HasAsympExpansion z u` holds,
`(M : WithTop ℤ) ≤ asympOrder z u` iff `asympOrderGe z u M`. -/
theorem le_asympOrder_iff {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u : ℕ → ℂ} (hu : HasAsympExpansion z u) (M : ℤ) :
    ((M : WithTop ℤ) ≤ asympOrder z u) ↔ asympOrderGe z u M := by
  classical
  let a := Classical.choose hu
  have ha : IsAsympExpansion z u a := Classical.choose_spec hu
  have hbdd := bddBelow_asympSupport ha.1
  unfold asympOrder; split_ifs with hne
  · rw [WithTop.coe_le_coe, le_csInf_iff hbdd (show {m : ℤ | ∃ l : ℕ, a l m ≠ 0}.Nonempty from hne),
      asympOrderGe_iff]
    refine ⟨fun hle ↦ ⟨a, ha, fun m hm l ↦
      Classical.not_not.mp fun hnz ↦ not_le_of_gt hm (hle m ⟨l, hnz⟩)⟩, ?_⟩
    rintro ⟨a', ha', hlt⟩ m ⟨l, hnz⟩
    rw [IsAsympExpansion.unique hz ha ha'] at hnz
    exact le_of_not_gt fun hm ↦ hnz (hlt m hm l)
  · simp only [le_top, true_iff, asympOrderGe_iff]
    push Not at hne; exact ⟨a, ha, fun m _ l ↦ hne m l⟩

/-- Characterization of finite asymptotic order `asympOrder z u = (M : WithTop ℤ)` as the smallest
integer `m` with a nonzero coefficient `a l m ≠ 0`. -/
theorem asympOrder_eq_coe_iff {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u : ℕ → ℂ} (M : ℤ) :
    asympOrder z u = (M : WithTop ℤ) ↔
      ∃ a, IsAsympExpansion z u a ∧ (∃ l : ℕ, a l M ≠ 0) ∧ ∀ m < M, ∀ l, a l m = 0 := by
  classical
  unfold asympOrder; split_ifs with hu hne
  · let a := Classical.choose hu
    have ha : IsAsympExpansion z u a := Classical.choose_spec hu
    have hbdd := bddBelow_asympSupport ha.1
    have hSne : {m : ℤ | ∃ l : ℕ, a l m ≠ 0}.Nonempty := hne
    rw [WithTop.coe_inj]
    refine ⟨fun hM ↦ ⟨a, ha, hM ▸ Int.csInf_mem hSne hbdd, fun m hm l ↦
      Classical.not_not.mp fun hnz ↦ not_le_of_gt hm (hM ▸ csInf_le hbdd ⟨l, hnz⟩)⟩, ?_⟩
    rintro ⟨a', ha', hM, hlt⟩
    have heq := IsAsympExpansion.unique hz ha ha'; subst heq
    exact le_antisymm (csInf_le hbdd hM)
      (le_csInf hSne fun m ⟨l, hnz⟩ ↦ le_of_not_gt fun hm ↦ hnz (hlt m hm l))
  · simp only [WithTop.top_ne_coe, false_iff]; push Not at hne
    rintro ⟨a', ha', ⟨l, hnz⟩, _⟩
    rw [IsAsympExpansion.unique hz (Classical.choose_spec hu) ha'] at hne
    exact hnz (hne M l)
  · simp only [WithTop.top_ne_coe, false_iff]; rintro ⟨a', ha', _⟩; exact hu ⟨a', ha'⟩

/-- Regularised value of `u` relative to `scaleE` and `coeffAlg z`: the `(0, ..., 0)`-basis
coordinate of `a 0 0 ∈ coeffAlg z` in `coeffBasisB hz` when `HasAsympExpansion z u` holds, and `0`
otherwise. -/
noncomputable def regVal {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (u : ℕ → ℂ) : ℂ := by
  classical
  exact if hu : HasAsympExpansion z u then
    (coeffBasisB hz).repr ⟨Classical.choose hu 0 0, (Classical.choose_spec hu).coeff_mem 0 0⟩
      ⟨0, zero_mem_lexExpSetS z⟩
  else 0

/-- For any asymptotic expansion `IsAsympExpansion z u a`, `regVal hz u` equals the
`(0, ..., 0)`-coordinate of `a 0 0` in `coeffBasisB hz`. -/
theorem regVal_eq_coord {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u : ℕ → ℂ} {a : ℕ → ℤ → ℕ → ℂ}
    (ha : IsAsympExpansion z u a) :
    regVal hz u =
      (coeffBasisB hz).repr ⟨a 0 0, ha.coeff_mem 0 0⟩ ⟨0, zero_mem_lexExpSetS z⟩ := by
  classical
  have hu : HasAsympExpansion z u := ⟨a, ha⟩
  simp only [regVal, hu, ↓reduceDIte]; congr 2
  exact Subtype.ext (congrFun₂ (IsAsympExpansion.unique hz (Classical.choose_spec hu) ha) 0 0)

private lemma sum_pow_period_eq_zero {ξ : ℂ} {D : ℕ} (hD : ξ ^ D = 1) (hne : ξ ≠ 1) (N : ℕ) :
    ∑ j ∈ Finset.range D, ξ ^ (N + j) = 0 := by
  have hmul : (∑ j ∈ Finset.range D, ξ ^ j) * (ξ - 1) = 0 := by rw [geom_sum_mul, hD, sub_self]
  have hgeom := (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)
  simp_rw [pow_add, ← Finset.mul_sum, hgeom, mul_zero]

private lemma pow_period_eq_one_of_mem_rootMonoidS {r : ℕ} {z : Fin r → ℂ} {D : ℕ}
    (hD : ∀ i, z i ^ D = 1) {ξ : ℂ} (hξ : ξ ∈ rootMonoidS z) : ξ ^ D = 1 := by
  obtain ⟨k, rfl⟩ := hξ; rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ ↦ by rw [pow_right_comm, hD i, one_pow]

/-- The `(0, ..., 0)`-coordinate of `f ∈ coeffAlg z` in `coeffBasisB hz` equals the average of `f`
over any block of length `D ≥ 1` where `z i ^ D = 1` for all `i`. -/
theorem coeffBasisB_zero_coord_eq_period_avg {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {D : ℕ} (hD1 : 1 ≤ D)
    (hD : ∀ i, z i ^ D = 1) {f : ℕ → ℂ} (hf : f ∈ coeffAlg z) (N : ℕ) :
    (coeffBasisB hz).repr ⟨f, hf⟩ ⟨0, zero_mem_lexExpSetS z⟩ =
      (D : ℂ)⁻¹ * ∑ j ∈ Finset.range D, f (N + j) := by
  classical
  let k₀ : ↥(lexExpSetS z) := ⟨0, zero_mem_lexExpSetS z⟩
  let b := coeffBasisB hz; let F : coeffAlg z := ⟨f, hf⟩
  let s : Finset ↥(lexExpSetS z) := (b.repr F).support
  have hf_sum : ∀ n : ℕ, f n = ∑ k ∈ s, b.repr F k * (∏ i : Fin r, z i ^ k.1 i) ^ n := fun n ↦ by
    have hrepr := congrFun (congrArg Subtype.val (b.linearCombination_repr F)) n
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
    exact hrepr.symm.trans (by simp [b, coeffBasisB_apply, pow_mul, Finset.prod_pow, F, s])
  have hk_ne_zero : ∀ k : ↥(lexExpSetS z), k ≠ k₀ →
      b.repr F k * ∑ j ∈ Finset.range D, (∏ i : Fin r, z i ^ k.1 i) ^ (N + j) = 0 := by
    intro k hk_ne
    have hξ_ne : ∏ i : Fin r, z i ^ k.1 i ≠ 1 := fun h1 ↦ hk_ne <|
      (lexExpEquivRootMonoid hz).injective (Subtype.ext (by simpa [k₀] using h1))
    rw [sum_pow_period_eq_zero (pow_period_eq_one_of_mem_rootMonoidS hD ⟨k.1, rfl⟩) hξ_ne N,
      mul_zero]
  have havg : ∑ j ∈ Finset.range D, f (N + j) = b.repr F k₀ * (D : ℂ) := by
    simp_rw [hf_sum, Finset.sum_comm (s := Finset.range D), ← Finset.mul_sum]
    by_cases hk₀ : k₀ ∈ s
    · rw [Finset.sum_eq_single k₀ (fun k _ hne ↦ hk_ne_zero k hne) (fun h ↦ absurd hk₀ h)]
      simp [k₀]
    · rw [Finsupp.notMem_support_iff.mp hk₀, zero_mul]
      exact Finset.sum_eq_zero fun k hk ↦ hk_ne_zero k fun h ↦ hk₀ (h ▸ hk)
  rw [havg, mul_comm (b.repr F k₀), inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Period-average formula for `regVal`: for any common positive period `D ≥ 1` of `z` and any
starting index `N : ℕ`, `regVal hz u` equals `(D : ℂ)⁻¹ * ∑ j ∈ range D, a 0 0 (N + j)`. -/
theorem regVal_eq_period_avg {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u : ℕ → ℂ} {a : ℕ → ℤ → ℕ → ℂ}
    (ha : IsAsympExpansion z u a) {D : ℕ} (hD1 : 1 ≤ D) (hD : ∀ i, z i ^ D = 1) (N : ℕ) :
    regVal hz u = (D : ℂ)⁻¹ * ∑ j ∈ Finset.range D, a 0 0 (N + j) := by
  rw [regVal_eq_coord hz ha]
  exact coeffBasisB_zero_coord_eq_period_avg hz hD1 hD (ha.coeff_mem 0 0) N

/-- Computation of `regVal` from an `o(1)` decomposition: if `HasAsympExpansion z u` holds and `u`
is within `o(1)` of `c + ∑ j ∈ s, α j * (ξ j ^ n * scaleE (l j) (m j) n)` where
`ξ j ∈ rootMonoidS z`, `m j ≤ 0`, and `ξ j ≠ 1` whenever `(l j, m j) = (0, 0)`, then
`regVal hz u = c`. -/
theorem regVal_eq_of_isLittleO_one {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u : ℕ → ℂ} (hu : HasAsympExpansion z u)
    {ι : Type*} (s : Finset ι) (c : ℂ) (α ξ : ι → ℂ) (l : ι → ℕ) (m : ι → ℤ)
    (hξ : ∀ j ∈ s, ξ j ∈ rootMonoidS z) (hm : ∀ j ∈ s, m j ≤ 0)
    (hξ_ne : ∀ j ∈ s, m j = 0 ∧ l j = 0 → ξ j ≠ 1)
    (ho : (fun n : ℕ ↦ u n - (c + ∑ j ∈ s, α j * (ξ j ^ n * scaleE (l j) (m j) n)))
      =o[atTop] (fun _ : ℕ ↦ (1 : ℝ))) :
    regVal hz u = c := by
  obtain ⟨a, ha⟩ := hu; obtain ⟨m₀', L', hm₀', hL', _⟩ := ha.2 0
  let m₀ : ℤ := min (min m₀' 0) (-((∑ j ∈ s, (m j).natAbs : ℕ) : ℤ))
  let L : ℕ := max (max L' 1) (∑ j ∈ s, l j + 1)
  have hm₀_le0 : m₀ ≤ 0 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hL_pos : 0 < L := lt_of_lt_of_le Nat.zero_lt_one
    (le_trans (le_max_right _ _) (le_max_left _ _))
  have hmj_Icc : ∀ j ∈ s, m j ∈ Finset.Icc m₀ 0 := fun j hj ↦ by
    have hle := Finset.single_le_sum (f := fun i ↦ (m i).natAbs) (fun _ _ ↦ Nat.zero_le _) hj
    exact Finset.mem_Icc.mpr ⟨le_trans (min_le_right _ _) (by omega), hm j hj⟩
  have hlj_range : ∀ j ∈ s, l j ∈ Finset.range L := fun j hj ↦ by
    have hle := Finset.single_le_sum (f := l) (fun _ _ ↦ Nat.zero_le _) hj
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Nat.lt_succ_of_le hle) (le_max_right _ _))
  let b : ℕ → ℤ → ℕ → ℂ := fun l' m' ↦
    (if l' = 0 ∧ m' = 0 then fun _ : ℕ ↦ c else 0) +
      ∑ j ∈ s, if l j = l' ∧ m j = m' then α j • (fun n : ℕ ↦ ξ j ^ n) else 0
  have hb_mem : ∀ l' m', b l' m' ∈ coeffAlg z := fun l' m' ↦ by
    refine Subalgebra.add_mem (coeffAlg z)
      (by split_ifs; exacts [(coeffAlg z).algebraMap_mem c, (coeffAlg z).zero_mem])
      (sum_mem fun j hj ↦ ?_)
    split_ifs
    · exact Subalgebra.smul_mem (coeffAlg z) (pow_mem_coeffAlg_of_mem_rootMonoidS (hξ j hj)) (α j)
    · exact (coeffAlg z).zero_mem
  have hb_sum : ∀ n : ℕ,
      ∑ m' ∈ Finset.Icc m₀ 0, ∑ l' ∈ Finset.range L, b l' m' n * scaleE l' m' n =
        c + ∑ j ∈ s, α j * (ξ j ^ n * scaleE (l j) (m j) n) := fun n ↦ by
    simp only [b, Pi.add_apply, Finset.sum_apply, add_mul, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single 0 (fun m' _ hm' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hm'])
          (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨hm₀_le0, le_rfl⟩) h),
        Finset.sum_eq_single 0 (fun l' _ hl' ↦ by simp [hl'])
          (fun h ↦ absurd (Finset.mem_range.mpr hL_pos) h)]
      simp
    · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext l'; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_eq_single (l j)
          (fun l' _ hl' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hl'])
          (fun h ↦ absurd (hlj_range j hj) h),
        Finset.sum_eq_single (m j) (fun m' _ hm' ↦ by simp [Ne.symm hm'])
          (fun h ↦ absurd (hmj_Icc j hj) h)]
      simp [mul_assoc]
  have ha_o := ha.isLittleO_of_cover (A := 0) (m₀ := m₀) (L := L)
    (fun m' hm' ↦ hm₀' m' (lt_of_lt_of_le hm' (le_trans (min_le_left _ _) (min_le_left _ _))))
    (fun m' hm' l' hl' ↦ hL' m' hm' l'
      (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hl'))
  have hb_o : (fun n : ℕ ↦ u n -
      ∑ m' ∈ Finset.Icc m₀ 0, ∑ l' ∈ Finset.range L, b l' m' n * scaleE l' m' n)
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(0 : ℤ))) :=
    ho.congr (fun n ↦ by rw [hb_sum n]) fun _ ↦ by simp
  have hdiff : (fun n : ℕ ↦ ∑ m' ∈ Finset.Icc m₀ 0, ∑ l' ∈ Finset.range L,
      (a l' m' - b l' m') n * scaleE l' m' n)
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-(0 : ℤ))) :=
    (hb_o.sub ha_o).congr_left fun _ ↦ by
      simp only [sub_mul, Finset.sum_sub_distrib, Pi.sub_apply]; abel
  have hab0 : a 0 0 = b 0 0 := sub_eq_zero.mp (eq_of_isLittleO_asympSum hz
    (fun l' m' ↦ Subalgebra.sub_mem (coeffAlg z) (ha.coeff_mem l' m') (hb_mem l' m')) hdiff
    0 (Finset.mem_Icc.mpr ⟨hm₀_le0, le_rfl⟩) 0 (Finset.mem_range.mpr hL_pos))
  obtain ⟨D, hD1, hD⟩ := exists_common_period hz
  rw [regVal_eq_period_avg hz ha hD1 hD 0, hab0]
  have hsum_b0 : ∑ k ∈ Finset.range D, b 0 0 (0 + k) = (D : ℂ) * c := by
    simp only [zero_add, b, and_self, ↓reduceIte, Pi.add_apply, Finset.sum_apply,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    suffices ∑ k ∈ Finset.range D, ∑ j ∈ s,
        (if l j = 0 ∧ m j = 0 then α j • (fun n : ℕ ↦ ξ j ^ n) else 0) k = 0 by
      rw [this, add_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    by_cases hp : l j = 0 ∧ m j = 0
    · simp only [hp.1, hp.2, and_self, ↓reduceIte, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      have h0 := sum_pow_period_eq_zero
        (pow_period_eq_one_of_mem_rootMonoidS hD (hξ j hj)) (hξ_ne j hj ⟨hp.2, hp.1⟩) 0
      simp only [zero_add] at h0; rw [h0, mul_zero]
    · simp only [ite_eq_right_iff.mpr fun h ↦ absurd h hp, Pi.zero_apply, Finset.sum_const_zero]
  rw [hsum_b0, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (by omega))]

/-- Consistency with convergent limits: if `HasAsympExpansion z u` holds and `u` converges to `c`,
then `regVal hz u = c`. -/
theorem regVal_eq_of_tendsto {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u : ℕ → ℂ} (hu : HasAsympExpansion z u)
    {c : ℂ} (ht : Tendsto u atTop (𝓝 c)) : regVal hz u = c := by
  refine regVal_eq_of_isLittleO_one hz hu (∅ : Finset Empty) c
    Empty.elim Empty.elim Empty.elim Empty.elim (by simp) (by simp) (by simp) ?_
  simp only [Finset.sum_empty, add_zero]
  exact (Asymptotics.isLittleO_one_iff ℝ).mpr (by simpa using ht.sub_const c)

/-! ### 4. Finite-Modification Invariance and Algebraic Closure -/

/-- Finite-modification invariance: if `IsAsympExpansion z u a` and `u =ᶠ[atTop] v`, then
`IsAsympExpansion z v a`. -/
theorem IsAsympExpansion.congr_eventuallyEq {r : ℕ} {z : Fin r → ℂ} {u v : ℕ → ℂ}
    {a : ℕ → ℤ → ℕ → ℂ} (ha : IsAsympExpansion z u a) (huv : u =ᶠ[atTop] v) :
    IsAsympExpansion z v a :=
  ⟨ha.1, fun A ↦ by
    obtain ⟨m₀, L, hm₀, hL, ho⟩ := ha.2 A
    refine ⟨m₀, L, hm₀, hL, ho.congr' ?_ EventuallyEq.rfl⟩
    filter_upwards [huv] with n hn; rw [hn]⟩

/-- Finite-modification invariance of `HasAsympExpansion`. -/
theorem HasAsympExpansion.congr_eventuallyEq {r : ℕ} {z : Fin r → ℂ} {u v : ℕ → ℂ}
    (hu : HasAsympExpansion z u) (huv : u =ᶠ[atTop] v) : HasAsympExpansion z v :=
  let ⟨a, ha⟩ := hu; ⟨a, ha.congr_eventuallyEq huv⟩

/-- Two eventually equal sequences have the same `asympOrder`. -/
theorem asympOrder_congr_eventuallyEq {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u v : ℕ → ℂ} (huv : u =ᶠ[atTop] v) :
    asympOrder z u = asympOrder z v := by
  classical
  by_cases hu : HasAsympExpansion z u
  · have hv : HasAsympExpansion z v := hu.congr_eventuallyEq huv
    have heq : Classical.choose hu = Classical.choose hv := IsAsympExpansion.unique hz
      ((Classical.choose_spec hu).congr_eventuallyEq huv) (Classical.choose_spec hv)
    simp only [asympOrder, hu, hv, ↓reduceDIte, heq]
  · have hv : ¬ HasAsympExpansion z v := fun h ↦ hu (h.congr_eventuallyEq huv.symm)
    simp only [asympOrder, hu, hv, ↓reduceDIte]

/-- Two eventually equal sequences have the same `regVal`. -/
theorem regVal_congr_eventuallyEq {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u v : ℕ → ℂ} (huv : u =ᶠ[atTop] v) :
    regVal hz u = regVal hz v := by
  by_cases hu : HasAsympExpansion z u
  · obtain ⟨a, ha⟩ := hu
    rw [regVal_eq_coord hz ha, regVal_eq_coord hz (ha.congr_eventuallyEq huv)]
  · have hv : ¬ HasAsympExpansion z v := fun h ↦ hu (h.congr_eventuallyEq huv.symm)
    unfold regVal
    rw [dite_eq_right_of_eq_false (eq_false hu), dite_eq_right_of_eq_false (eq_false hv)]

/-- The zero sequence admits the zero asymptotic expansion. -/
theorem IsAsympExpansion.zero {r : ℕ} (z : Fin r → ℂ) :
    IsAsympExpansion z (0 : ℕ → ℂ) 0 :=
  ⟨⟨fun _ _ ↦ (coeffAlg z).zero_mem, ⟨0, fun _ _ _ ↦ rfl⟩, fun _ ↦ ⟨0, fun _ _ ↦ rfl⟩⟩,
    fun _ ↦ ⟨0, 0, fun _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, by simp⟩⟩

/-- The zero sequence satisfies `HasAsympExpansion`. -/
theorem HasAsympExpansion.zero {r : ℕ} (z : Fin r → ℂ) : HasAsympExpansion z (0 : ℕ → ℂ) :=
  ⟨0, IsAsympExpansion.zero z⟩

@[simp, grind =] theorem regVal_zero {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) : regVal hz 0 = 0 :=
  regVal_eq_of_tendsto hz (HasAsympExpansion.zero z) tendsto_const_nhds

private lemma isAsympExpansion_single {r : ℕ} {z : Fin r → ℂ} {b : ℕ → ℂ}
    (hb : b ∈ coeffAlg z) (hb_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖b n‖ ≤ C) (l₀ : ℕ) (m₀ : ℤ) :
    IsAsympExpansion z (fun n ↦ b n * scaleE l₀ m₀ n)
      (fun l m ↦ if l = l₀ ∧ m = m₀ then b else 0) := by
  refine ⟨⟨fun l m ↦ by dsimp only; split_ifs; exacts [hb, (coeffAlg z).zero_mem],
    ⟨m₀, fun m hm _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (ne_of_lt hm)⟩,
    fun _ ↦ ⟨l₀ + 1, fun _ hl ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega)⟩⟩,
    fun A ↦ ⟨m₀, l₀ + 1,
      fun m hm _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.2 (ne_of_lt hm),
      fun _ _ _ hl ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.1 (by omega), ?_⟩⟩
  by_cases hA : m₀ ≤ A
  · have hsum : ∀ n : ℕ,
        (∑ m ∈ Finset.Icc m₀ A, ∑ l ∈ Finset.range (l₀ + 1),
          (if l = l₀ ∧ m = m₀ then b else 0) n * scaleE l m n) = b n * scaleE l₀ m₀ n := fun n ↦ by
      rw [Finset.sum_eq_single m₀
          (fun m _ hm ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hm])
          (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨le_rfl, hA⟩) h),
        Finset.sum_eq_single l₀ (fun l _ hl ↦ by simp [hl])
          (fun h ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self l₀)) h)]
      simp
    simp_rw [hsum, sub_self]; exact Asymptotics.isLittleO_zero _ _
  · rw [not_le] at hA
    simp_rw [Finset.Icc_eq_empty_of_lt hA, Finset.sum_empty, sub_zero]
    obtain ⟨C, hC⟩ := hb_bdd
    have hbO : b =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
      Asymptotics.isBigO_iff.mpr ⟨C, Eventually.of_forall fun n ↦ by simpa using hC n⟩
    exact (hbO.mul_isLittleO (scaleE_isLittleO_zpow l₀ hA)).congr_right fun _ ↦ one_mul _

/-- Constant sequence `n ↦ c` has asymptotic expansion concentrated at `(l, m) = (0, 0)`. -/
theorem IsAsympExpansion.const {r : ℕ} (z : Fin r → ℂ) (c : ℂ) :
    IsAsympExpansion z (fun _ : ℕ ↦ c) (fun l m ↦ if l = 0 ∧ m = 0 then fun _ ↦ c else 0) := by
  have h := isAsympExpansion_single (z := z) (b := fun _ ↦ c)
    ((coeffAlg z).algebraMap_mem c) ⟨‖c‖, fun _ ↦ le_rfl⟩ 0 0
  simpa only [scaleE_zero_zero, mul_one] using h

/-- Every constant sequence satisfies `HasAsympExpansion`. -/
theorem HasAsympExpansion.const {r : ℕ} (z : Fin r → ℂ) (c : ℂ) :
    HasAsympExpansion z (fun _ : ℕ ↦ c) :=
  ⟨_, IsAsympExpansion.const z c⟩

/-- The regularised value of a constant sequence `n ↦ c` equals `c`. -/
theorem regVal_const {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (c : ℂ) : regVal hz (fun _ : ℕ ↦ c) = c :=
  regVal_eq_of_tendsto hz (HasAsympExpansion.const z c) tendsto_const_nhds

/-- Sum of two asymptotic expansions. -/
theorem IsAsympExpansion.add {r : ℕ} {z : Fin r → ℂ} {u v : ℕ → ℂ}
    {a b : ℕ → ℤ → ℕ → ℂ} (ha : IsAsympExpansion z u a) (hb : IsAsympExpansion z v b) :
    IsAsympExpansion z (u + v) (a + b) := by
  obtain ⟨m₀₁, hm₀₁⟩ := ha.1.2.1; obtain ⟨m₀₂, hm₀₂⟩ := hb.1.2.1
  refine ⟨⟨fun l m ↦ Subalgebra.add_mem (coeffAlg z) (ha.coeff_mem l m) (hb.coeff_mem l m),
    ⟨min m₀₁ m₀₂, fun m hm l ↦ by
      simp [hm₀₁ m (lt_of_lt_of_le hm (min_le_left _ _)) l,
        hm₀₂ m (lt_of_lt_of_le hm (min_le_right _ _)) l]⟩,
    fun m ↦ by
      obtain ⟨L₁, hL₁⟩ := ha.1.2.2 m; obtain ⟨L₂, hL₂⟩ := hb.1.2.2 m
      exact ⟨max L₁ L₂, fun l hl ↦ by
        simp [hL₁ l (le_trans (le_max_left _ _) hl), hL₂ l (le_trans (le_max_right _ _) hl)]⟩⟩,
    fun A ↦ ?_⟩
  obtain ⟨M₁, L₁, hM₁, hLA₁, _⟩ := ha.2 A; obtain ⟨M₂, L₂, hM₂, hLA₂, _⟩ := hb.2 A
  let M₀ := min M₁ M₂; let L := max L₁ L₂
  have ha' := ha.isLittleO_of_cover (A := A) (m₀ := M₀) (L := L)
    (fun m hm ↦ hM₁ m (lt_of_lt_of_le hm (min_le_left _ _)))
    (fun m hm l hl ↦ hLA₁ m hm l (le_trans (le_max_left _ _) hl))
  have hb' := hb.isLittleO_of_cover (A := A) (m₀ := M₀) (L := L)
    (fun m hm ↦ hM₂ m (lt_of_lt_of_le hm (min_le_right _ _)))
    (fun m hm l hl ↦ hLA₂ m hm l (le_trans (le_max_right _ _) hl))
  refine ⟨M₀, L,
    fun m hm l ↦ by
      simp [hM₁ m (lt_of_lt_of_le hm (min_le_left _ _)) l,
        hM₂ m (lt_of_lt_of_le hm (min_le_right _ _)) l],
    fun m hm l hl ↦ by
      simp [hLA₁ m hm l (le_trans (le_max_left _ _) hl),
        hLA₂ m hm l (le_trans (le_max_right _ _) hl)],
    (ha'.add hb').congr_left fun _ ↦ by
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; abel⟩

/-- Closure of `HasAsympExpansion` under addition. -/
theorem HasAsympExpansion.add {r : ℕ} {z : Fin r → ℂ} {u v : ℕ → ℂ}
    (hu : HasAsympExpansion z u) (hv : HasAsympExpansion z v) :
    HasAsympExpansion z (u + v) :=
  let ⟨a, ha⟩ := hu; let ⟨b, hb⟩ := hv; ⟨a + b, ha.add hb⟩

/-- Additivity of `regVal` on sequences admitting asymptotic expansions. -/
theorem regVal_add {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u v : ℕ → ℂ}
    (hu : HasAsympExpansion z u) (hv : HasAsympExpansion z v) :
    regVal hz (u + v) = regVal hz u + regVal hz v := by
  obtain ⟨a, ha⟩ := hu; obtain ⟨b, hb⟩ := hv
  rw [regVal_eq_coord hz (ha.add hb), regVal_eq_coord hz ha, regVal_eq_coord hz hb]
  have hsub : (⟨(a + b) 0 0, (ha.add hb).coeff_mem 0 0⟩ : coeffAlg z) =
      ⟨a 0 0, ha.coeff_mem 0 0⟩ + ⟨b 0 0, hb.coeff_mem 0 0⟩ := rfl
  rw [hsub, map_add, Finsupp.add_apply]

private lemma isAsympExpansion_mul_bdd {r : ℕ} {z : Fin r → ℂ} {b u : ℕ → ℂ}
    (hb : b ∈ coeffAlg z) (hb_bdd : ∃ C : ℝ, ∀ n : ℕ, ‖b n‖ ≤ C)
    {a : ℕ → ℤ → ℕ → ℂ} (ha : IsAsympExpansion z u a) :
    IsAsympExpansion z (fun n ↦ b n * u n) (fun l m ↦ b * a l m) := by
  obtain ⟨C, hC⟩ := hb_bdd
  have hbO : b =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) :=
    Asymptotics.isBigO_iff.mpr ⟨C, Eventually.of_forall fun n ↦ by simpa using hC n⟩
  obtain ⟨m₀, hm₀⟩ := ha.1.2.1
  refine ⟨⟨fun l m ↦ Subalgebra.mul_mem (coeffAlg z) hb (ha.coeff_mem l m),
    ⟨m₀, fun m hm l ↦ by simp [hm₀ m hm l]⟩,
    fun m ↦ let ⟨L, hL⟩ := ha.1.2.2 m; ⟨L, fun l hl ↦ by simp [hL l hl]⟩⟩, fun A ↦ ?_⟩
  obtain ⟨M₀, L, hM₀, hL, ho⟩ := ha.2 A
  refine ⟨M₀, L, fun m hm l ↦ by simp [hM₀ m hm l], fun m hm l hl ↦ by simp [hL m hm l hl], ?_⟩
  refine ((hbO.mul_isLittleO ho).congr_right fun _ ↦ one_mul _).congr_left fun _ ↦ ?_
  simp only [Pi.mul_apply, mul_sub, Finset.mul_sum, mul_assoc]

/-- Scalar multiple of an asymptotic expansion. -/
theorem IsAsympExpansion.const_mul {r : ℕ} {z : Fin r → ℂ} (c : ℂ) {u : ℕ → ℂ}
    {a : ℕ → ℤ → ℕ → ℂ} (ha : IsAsympExpansion z u a) :
    IsAsympExpansion z (fun n ↦ c * u n) (fun l m n ↦ c * a l m n) :=
  isAsympExpansion_mul_bdd ((coeffAlg z).algebraMap_mem c) ⟨‖c‖, fun _ ↦ le_rfl⟩ ha

/-- Closure of `HasAsympExpansion` under scalar multiplication. -/
theorem HasAsympExpansion.const_mul {r : ℕ} {z : Fin r → ℂ} (c : ℂ) {u : ℕ → ℂ}
    (hu : HasAsympExpansion z u) : HasAsympExpansion z (fun n ↦ c * u n) :=
  let ⟨_, ha⟩ := hu; ⟨_, ha.const_mul c⟩

/-- Scalar homogeneity of `regVal`. -/
theorem regVal_const_mul {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (c : ℂ) (u : ℕ → ℂ) :
    regVal hz (fun n ↦ c * u n) = c * regVal hz u := by
  by_cases hc : c = 0
  · subst hc
    have h0 : (fun n : ℕ ↦ (0 : ℂ) * u n) = 0 := by ext; simp
    rw [h0, regVal_zero hz, zero_mul]
  · by_cases hu : HasAsympExpansion z u
    · obtain ⟨a, ha⟩ := hu
      rw [regVal_eq_coord hz (ha.const_mul c), regVal_eq_coord hz ha]
      have hsub : (⟨fun n ↦ c * a 0 0 n, (ha.const_mul c).coeff_mem 0 0⟩ : coeffAlg z) =
          c • ⟨a 0 0, ha.coeff_mem 0 0⟩ := rfl
      rw [hsub, map_smul, Finsupp.smul_apply, smul_eq_mul]
    · have hcu : ¬ HasAsympExpansion z (fun n ↦ c * u n) := fun h ↦ hu <| by
        simpa [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹
      unfold regVal
      rw [dite_eq_right_of_eq_false (eq_false hcu), dite_eq_right_of_eq_false (eq_false hu),
        mul_zero]

/-- Negation of an asymptotic expansion. -/
theorem IsAsympExpansion.neg {r : ℕ} {z : Fin r → ℂ} {u : ℕ → ℂ} {a : ℕ → ℤ → ℕ → ℂ}
    (ha : IsAsympExpansion z u a) : IsAsympExpansion z (-u) (-a) := by
  have hu : (-u : ℕ → ℂ) = fun n ↦ (-1 : ℂ) * u n := by ext; simp
  have ha' : (-a : ℕ → ℤ → ℕ → ℂ) = fun l m n ↦ (-1 : ℂ) * a l m n := by ext; simp
  rw [hu, ha']; exact ha.const_mul (-1)

/-- Closure of `HasAsympExpansion` under negation. -/
theorem HasAsympExpansion.neg {r : ℕ} {z : Fin r → ℂ} {u : ℕ → ℂ}
    (hu : HasAsympExpansion z u) : HasAsympExpansion z (-u) :=
  let ⟨a, ha⟩ := hu; ⟨-a, ha.neg⟩

/-- Negation commutes with `regVal`. -/
theorem regVal_neg {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) (u : ℕ → ℂ) :
    regVal hz (-u) = -regVal hz u := by
  have h : (-u : ℕ → ℂ) = fun n ↦ (-1 : ℂ) * u n := by ext n; simp
  rw [h, regVal_const_mul, neg_one_mul]

/-- Difference of two asymptotic expansions. -/
theorem IsAsympExpansion.sub {r : ℕ} {z : Fin r → ℂ} {u v : ℕ → ℂ}
    {a b : ℕ → ℤ → ℕ → ℂ} (ha : IsAsympExpansion z u a) (hb : IsAsympExpansion z v b) :
    IsAsympExpansion z (u - v) (a - b) := by
  simpa [sub_eq_add_neg] using ha.add hb.neg

/-- Closure of `HasAsympExpansion` under subtraction. -/
theorem HasAsympExpansion.sub {r : ℕ} {z : Fin r → ℂ} {u v : ℕ → ℂ}
    (hu : HasAsympExpansion z u) (hv : HasAsympExpansion z v) :
    HasAsympExpansion z (u - v) :=
  let ⟨a, ha⟩ := hu; let ⟨b, hb⟩ := hv; ⟨a - b, ha.sub hb⟩

/-- Linearity of `regVal` under subtraction. -/
theorem regVal_sub {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u v : ℕ → ℂ}
    (hu : HasAsympExpansion z u) (hv : HasAsympExpansion z v) :
    regVal hz (u - v) = regVal hz u - regVal hz v := by
  rw [sub_eq_add_neg, regVal_add hz hu hv.neg, regVal_neg, sub_eq_add_neg]

/-- Multiplication of an asymptotic expansion by a bounded periodic sequence `b ∈ coeffAlg z`. -/
theorem IsAsympExpansion.coeff_mul {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {b u : ℕ → ℂ} (hb : b ∈ coeffAlg z)
    {a : ℕ → ℤ → ℕ → ℂ} (ha : IsAsympExpansion z u a) :
    IsAsympExpansion z (fun n ↦ b n * u n) (fun l m ↦ b * a l m) :=
  isAsympExpansion_mul_bdd hb (coeffAlg_bounded hz hb) ha

/-- Closure of `HasAsympExpansion` under multiplication by `b ∈ coeffAlg z`. -/
theorem HasAsympExpansion.coeff_mul {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {b u : ℕ → ℂ} (hb : b ∈ coeffAlg z)
    (hu : HasAsympExpansion z u) : HasAsympExpansion z (fun n ↦ b n * u n) :=
  let ⟨_, ha⟩ := hu; ⟨_, ha.coeff_mul hz hb⟩

/-- Single-term expansion of `n ↦ b n * scaleE l₀ m₀ n` for `b ∈ coeffAlg z`. -/
theorem IsAsympExpansion.scaleE_mul {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {b : ℕ → ℂ} (hb : b ∈ coeffAlg z)
    (l₀ : ℕ) (m₀ : ℤ) :
    IsAsympExpansion z (fun n ↦ b n * scaleE l₀ m₀ n)
      (fun l m ↦ if l = l₀ ∧ m = m₀ then b else 0) :=
  isAsympExpansion_single hb (coeffAlg_bounded hz hb) l₀ m₀

/-- For `b ∈ coeffAlg z`, `n ↦ b n * scaleE l₀ m₀ n` satisfies `HasAsympExpansion`. -/
theorem HasAsympExpansion.scaleE_mul {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {b : ℕ → ℂ} (hb : b ∈ coeffAlg z)
    (l₀ : ℕ) (m₀ : ℤ) :
    HasAsympExpansion z (fun n ↦ b n * scaleE l₀ m₀ n) :=
  ⟨_, IsAsympExpansion.scaleE_mul hz hb l₀ m₀⟩

/-- Shifting an asymptotic expansion by multiplying with `scaleE l₀ m₀`. -/
theorem IsAsympExpansion.mul_scaleE {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u : ℕ → ℂ} {a : ℕ → ℤ → ℕ → ℂ}
    (ha : IsAsympExpansion z u a) (l₀ : ℕ) (m₀ : ℤ) :
    IsAsympExpansion z (fun n ↦ u n * scaleE l₀ m₀ n)
      (fun l' m' ↦ if l₀ ≤ l' then a (l' - l₀) (m' - m₀) else 0) := by
  let a' : ℕ → ℤ → ℕ → ℂ := fun l' m' ↦ if l₀ ≤ l' then a (l' - l₀) (m' - m₀) else 0
  have ha'_mem : ∀ l' m', a' l' m' ∈ coeffAlg z := fun l' m' ↦ by
    dsimp only [a']; split_ifs; exacts [ha.coeff_mem _ _, (coeffAlg z).zero_mem]
  obtain ⟨M_init, hM_init⟩ := ha.1.2.1
  refine ⟨⟨ha'_mem, ⟨M_init + m₀, fun m' hm' l' ↦ ?_⟩, fun m' ↦ ?_⟩, fun A ↦ ?_⟩
  · dsimp only [a']; split_ifs; exacts [hM_init (m' - m₀) (by omega) _, rfl]
  · obtain ⟨L, hL⟩ := ha.1.2.2 (m' - m₀)
    refine ⟨L + l₀, fun l' hl' ↦ ?_⟩
    dsimp only [a']; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : l₀ ≤ l') h]
    exact hL (l' - l₀) (by omega)
  · obtain ⟨M₀, L, hM₀, hL, ho⟩ := ha.2 (A - m₀ + 1)
    refine ⟨M₀ + m₀, L + l₀,
      fun m' hm' _ ↦ by dsimp only [a']; split_ifs; exacts [hM₀ (m' - m₀) (by omega) _, rfl],
      fun m' hm' l' hl' ↦ by
        dsimp only [a']; rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : l₀ ≤ l') h]
        exact hL (m' - m₀) (by omega) (l' - l₀) (by omega), ?_⟩
    have hrem_o : (fun n : ℕ ↦ (u n -
          ∑ m ∈ Finset.Icc M₀ (A - m₀ + 1), ∑ l ∈ Finset.range L, a l m n * scaleE l m n) *
          scaleE l₀ m₀ n) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (-A : ℤ)) := by
      refine (ho.mul (scaleE_isLittleO_zpow l₀ (by omega : m₀ - 1 < m₀))).congr'
        EventuallyEq.rfl ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      rw [← zpow_add₀ (Nat.cast_ne_zero.mpr (by omega))]; congr 1; ring
    have hdrop := asympTrunc_drop_gt hz ha'_mem (m₀ := M₀ + m₀) (L := L + l₀)
      (by omega : A ≤ A + 1)
    refine (hrem_o.add hdrop).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hshift : (∑ m ∈ Finset.Icc M₀ (A - m₀ + 1), ∑ l ∈ Finset.range L,
          a l m n * scaleE l m n) * scaleE l₀ m₀ n =
        ∑ m' ∈ Finset.Icc (M₀ + m₀) (A + 1), ∑ l' ∈ Finset.range (L + l₀),
          a' l' m' n * scaleE l' m' n := by
      have hinner : ∀ m' : ℤ,
          ∑ l' ∈ Finset.range (L + l₀), a' l' m' n * scaleE l' m' n =
            ∑ l ∈ Finset.range L, a l (m' - m₀) n * scaleE (l + l₀) m' n := fun m' ↦ by
        rw [Nat.add_comm L l₀, Finset.sum_range_add]
        have hzero : ∑ l' ∈ Finset.range l₀, a' l' m' n * scaleE l' m' n = 0 :=
          Finset.sum_eq_zero fun l' hl' ↦ by
            dsimp only [a']
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Finset.mem_range.mp hl'))]
            simp
        rw [hzero, zero_add]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        dsimp only [a']
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_right l₀ l) h, Nat.add_sub_cancel_left,
          Nat.add_comm l₀ l]
      simp_rw [hinner, Finset.sum_mul]
      refine Finset.sum_nbij (· + m₀)
        (fun m hm ↦ by simp only [Finset.mem_Icc] at hm ⊢; omega)
        (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun m' hm' ↦ ⟨m' - m₀,
          by simp only [Finset.mem_coe, Finset.mem_Icc] at hm' ⊢; omega, sub_add_cancel _ _⟩)
        fun m _ ↦ ?_
      rw [add_sub_cancel_right]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_assoc, scaleE_mul_scaleE l l₀ m m₀ hn]
    rw [sub_mul, hshift]; abel

/-- Closure of `HasAsympExpansion` under multiplication by `scaleE l₀ m₀`. -/
theorem HasAsympExpansion.mul_scaleE {r : ℕ} {z : Fin r → ℂ}
    (hz : ∀ i, ∃ d : ℕ, 0 < d ∧ z i ^ d = 1) {u : ℕ → ℂ}
    (hu : HasAsympExpansion z u) (l₀ : ℕ) (m₀ : ℤ) :
    HasAsympExpansion z (fun n ↦ u n * scaleE l₀ m₀ n) :=
  let ⟨_, ha⟩ := hu; ⟨_, ha.mul_scaleE hz l₀ m₀⟩

/-! ### 5. Section 2 Examples: Alternating Powers and Alternating Logarithms -/

/-- Every entry of the singleton tuple `![(-1 : ℂ)]` is a root of unity of order `2`. -/
theorem negOneTuple_isRootOfUnity :
    ∀ i : Fin 1, ∃ d : ℕ, 0 < d ∧ (![(-1 : ℂ)] i) ^ d = 1 :=
  fun i ↦ ⟨2, by positivity, by rw [Fin.eq_zero i]; norm_num⟩

private lemma Ioo_zero_succ_eq_insert {n : ℕ} (hn : 1 ≤ n) :
    Finset.Ioo 0 (n + 1) = insert n (Finset.Ioo 0 n) := by
  ext m; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega

/-- Exact closed form for the partial sums `∑_{0 < m < n} (-1)^m` when `1 ≤ n`. -/
theorem example_negOne_sum {n : ℕ} (hn : 1 ≤ n) :
    ∑ m ∈ Finset.Ioo 0 n, (-1 : ℂ) ^ m = -((-1 : ℂ) ^ n) / 2 - 1 / 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h0 : Finset.Ioo 0 1 = ∅ := by ext m; simp; omega
    rw [h0]; norm_num
  | succ k hk ih =>
    rw [Ioo_zero_succ_eq_insert hk, Finset.sum_insert (by simp), ih, pow_succ]; ring

/-- The partial-sum sequence `n ↦ ∑_{0 < m < n} (-1)^m` admits an asymptotic expansion with
coefficients in `coeffAlg ![(-1 : ℂ)]`. -/
theorem hasAsympExpansion_example_negOne_sum :
    HasAsympExpansion ![(-1 : ℂ)] (fun n ↦ ∑ m ∈ Finset.Ioo 0 n, (-1 : ℂ) ^ m) := by
  have hmem : (fun n : ℕ ↦ -((-1 : ℂ) ^ n) / 2 - 1 / 2) ∈ coeffAlg ![(-1 : ℂ)] := by
    have hgen : (fun n : ℕ ↦ (-1 : ℂ) ^ n) ∈ coeffAlg ![(-1 : ℂ)] :=
      Algebra.subset_adjoin ⟨0, by simp⟩
    rw [show (fun n : ℕ ↦ -((-1 : ℂ) ^ n) / 2 - 1 / 2) =
        (-1 / 2 : ℂ) • (fun n : ℕ ↦ (-1 : ℂ) ^ n) + algebraMap ℂ (ℕ → ℂ) (-1 / 2) by
      ext n; simp [Algebra.algebraMap_eq_smul_one]; ring]
    exact Subalgebra.add_mem _ (Subalgebra.smul_mem _ hgen _) ((coeffAlg _).algebraMap_mem _)
  refine (HasAsympExpansion.scaleE_mul negOneTuple_isRootOfUnity hmem 0 0).congr_eventuallyEq ?_
  filter_upwards [eventually_ge_atTop 1] with n hn; simp [example_negOne_sum hn]

/-- The regularised value of `n ↦ ∑_{0 < m < n} (-1)^m` relative to `scaleE` and
`coeffAlg ![(-1 : ℂ)]` equals `-1 / 2`. -/
theorem regVal_example_negOne_sum :
    regVal negOneTuple_isRootOfUnity (fun n ↦ ∑ m ∈ Finset.Ioo 0 n, (-1 : ℂ) ^ m) = -1 / 2 := by
  refine regVal_eq_of_isLittleO_one negOneTuple_isRootOfUnity
    hasAsympExpansion_example_negOne_sum ({()} : Finset Unit) (-1 / 2)
    (fun _ ↦ -1 / 2) (fun _ ↦ -1) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ _ ↦ ⟨fun _ ↦ 1, by simp⟩) (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by norm_num) ?_
  refine (Asymptotics.isLittleO_zero _ _).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  simp only [Finset.sum_singleton, scaleE_zero_zero, mul_one, example_negOne_sum hn]; ring

private noncomputable def altLogSumReal (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ioo 0 n, (-1 : ℝ) ^ m * Real.log (m : ℝ)

private lemma altLogSumReal_succ {n : ℕ} (hn : 1 ≤ n) :
    altLogSumReal (n + 1) = altLogSumReal n + (-1 : ℝ) ^ n * Real.log (n : ℝ) := by
  rw [altLogSumReal, altLogSumReal, Ioo_zero_succ_eq_insert hn, Finset.sum_insert (by simp)]; ring

private lemma two_mul_altLogSumReal_odd (k : ℕ) :
    2 * altLogSumReal (2 * k + 1) - Real.log ((2 * k + 1 : ℕ) : ℝ) =
      Real.log (∏ i ∈ Finset.range k,
        ((2 : ℝ) * i + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3))) := by
  induction k with
  | zero =>
    have h0 : Finset.Ioo 0 1 = ∅ := by ext m; simp; omega
    simp [altLogSumReal, h0]
  | succ k ih =>
    have hstep1 := altLogSumReal_succ (n := 2 * k + 1) (by omega)
    have hstep2 := altLogSumReal_succ (n := 2 * k + 2) (by omega)
    have hodd : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    have heven : (-1 : ℝ) ^ (2 * k + 2) = 1 := Even.neg_one_pow ⟨k + 1, by ring⟩
    have hprod_pos : 0 < ∏ i ∈ Finset.range k,
        ((2 : ℝ) * i + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3)) :=
      Finset.prod_pos fun _ _ ↦ by positivity
    have hfac1_pos : 0 < ((2 : ℝ) * k + 2) / (2 * k + 1) := by positivity
    have hfac2_pos : 0 < ((2 : ℝ) * k + 2) / (2 * k + 3) := by positivity
    rw [Finset.prod_range_succ, Real.log_mul hprod_pos.ne' (mul_pos hfac1_pos hfac2_pos).ne',
      Real.log_mul hfac1_pos.ne' hfac2_pos.ne', Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), ← ih,
      show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by omega, hstep2, hstep1, hodd, heven]
    push_cast; ring

private lemma tendsto_of_even_odd {X : Type*} [TopologicalSpace X] {f : ℕ → X} {x : X}
    (he : Tendsto (fun k ↦ f (2 * k)) atTop (𝓝 x))
    (ho : Tendsto (fun k ↦ f (2 * k + 1)) atTop (𝓝 x)) :
    Tendsto f atTop (𝓝 x) := by
  rw [tendsto_iff_forall_eventually_mem] at he ho ⊢; intro s hs
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (he s hs)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (ho s hs)
  refine eventually_atTop.mpr ⟨max (2 * N₁) (2 * N₂ + 1), fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · exact hN₁ k (by omega)
  · exact hN₂ k (by omega)

/-- Asymptotic formula for the alternating logarithm sum:
`∑_{0 < m < n} (-1)^m log m = -(-1)^n (log n) / 2 + log(π / 2) / 2 + o(1)` as `n → ∞`. -/
theorem example_negOne_log_asymptotic :
    (fun n : ℕ ↦ (∑ m ∈ Finset.Ioo 0 n, (-1 : ℂ) ^ m * (Real.log (m : ℝ) : ℂ)) -
        (-((-1 : ℂ) ^ n) * (Real.log (n : ℝ) : ℂ) / 2 + (Real.log (Real.pi / 2) : ℂ) / 2))
      =o[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  let rem : ℕ → ℝ := fun n ↦
    altLogSumReal n - (-((-1 : ℝ) ^ n) * Real.log (n : ℝ) / 2 + Real.log (Real.pi / 2) / 2)
  have hodd : Tendsto (fun k : ℕ ↦ rem (2 * k + 1)) atTop (𝓝 0) := by
    have hlogW : Tendsto (fun k : ℕ ↦ Real.log (∏ i ∈ Finset.range k,
        ((2 : ℝ) * i + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3))))
        atTop (𝓝 (Real.log (Real.pi / 2))) :=
      (Real.continuousAt_log (by positivity)).tendsto.comp Real.tendsto_prod_pi_div_two
    have hhalf : Tendsto (fun k : ℕ ↦ (Real.log (∏ i ∈ Finset.range k,
        ((2 : ℝ) * i + 2) / (2 * i + 1) * ((2 * i + 2) / (2 * i + 3))) -
        Real.log (Real.pi / 2)) / 2) atTop (𝓝 0) := by
      simpa using (hlogW.sub_const (Real.log (Real.pi / 2))).div_const 2
    refine hhalf.congr fun k ↦ ?_
    have hpow : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    dsimp only [rem]; rw [hpow]; linarith [two_mul_altLogSumReal_odd k]
  have heven_succ : Tendsto (fun k : ℕ ↦ rem (2 * (k + 1))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun k : ℕ ↦ (2 * k + 1 : ℕ)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun _ hk ↦ by omega⟩
    have hinv : Tendsto (fun k : ℕ ↦ 1 + ((2 * k + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.comp hsub)).const_add (1 : ℝ)
    have hlog1 : Tendsto (fun k : ℕ ↦ Real.log (1 + ((2 * k + 1 : ℕ) : ℝ)⁻¹) / 2)
        atTop (𝓝 0) := by
      simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp hinv).div_const 2
    have hadd : Tendsto (fun k ↦ rem (2 * k + 1) + Real.log (1 + ((2 * k + 1 : ℕ) : ℝ)⁻¹) / 2)
        atTop (𝓝 0) := by simpa using hodd.add hlog1
    refine hadd.congr fun k ↦ ?_
    have hstep := altLogSumReal_succ (n := 2 * k + 1) (by omega)
    have hpow1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := Odd.neg_one_pow ⟨k, rfl⟩
    have hpow2 : (-1 : ℝ) ^ (2 * k + 1 + 1) = 1 := Even.neg_one_pow ⟨k + 1, by omega⟩
    have hratio : Real.log (1 + ((2 * k + 1 : ℕ) : ℝ)⁻¹) =
        Real.log ((2 * k + 1 + 1 : ℕ) : ℝ) - Real.log ((2 * k + 1 : ℕ) : ℝ) := by
      have hpos1 : (0 : ℝ) < (2 * k + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (2 * k + 1 + 1 : ℕ) := by positivity
      rw [← Real.log_div hpos2.ne' hpos1.ne']
      congr 1; push_cast; field_simp [hpos1.ne']
    dsimp only [rem]
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, hstep, hpow1, hpow2, hratio]; ring
  have hrem := tendsto_of_even_odd ((tendsto_add_atTop_iff_nat 1).mp heven_succ) hodd
  have hremC : Tendsto (fun n : ℕ ↦ (rem n : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hrem
  refine ((Asymptotics.isLittleO_one_iff ℝ).mpr hremC).congr_left fun n ↦ ?_
  simp only [rem, altLogSumReal]; push_cast; ring

end Papers.arxiv_2511_00889
