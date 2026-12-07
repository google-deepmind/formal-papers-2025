module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Vargas-Montoya, "On the Algebraic
   Independence of $E$- and $G$-Functions, I: A $p$-adic Criterion", arXiv:2502.00768,
   https://arxiv.org/abs/2502.00768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.Analysis.Normed.Ring.UnitBall

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.LinearPMap
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Zorn
import TauCeti.NumberTheory.Padics.Complex.Basic
import TauCeti.NumberTheory.Padics.Complex.RootsOfUnity
import TauCeti.NumberTheory.Padics.Factorial
import TauCeti.NumberTheory.Padics.PadicIntegers
import TauCeti.RingTheory.PowerSeries.OpenDisc.AnalyticSubst
import TauCeti.Topology.MetricSpace.SphericallyComplete

/-!
# Frobenius Fields, Dwork Constants, Uniformizers, and Ingleton Descent

Arithmetic, valuation-theoretic, and non-Archimedean functional-analytic foundations for complete
and finite extensions $K \subseteq \mathbb{C}_p$ of $\mathbb{Q}_p$, Frobenius endomorphisms,
Frobenius fields, uniformizers, Ingleton's ultrametric Hahn-Banach theorem, and Christol's $p$-th
roots of unity factorial coefficients.

## Main declarations

- `intSubring`, `norm_coe_padicComplex`, `completeSpace_of_finiteDimensional`,
  `properSpace_of_finiteDimensional`: valuation rings and metric completeness/properness of finite
  subextensions $K \subseteq \mathbb{C}_p$.
- `IsFrobeniusEnd`, `IsFrobeniusField`, `IsTotallyRamifiedPadic`: isometric property of Frobenius
  endomorphisms (`IsFrobeniusEnd.norm_apply`) and equivalence between Frobenius fields, total
  ramification over $\mathbb{Q}_p$, and residue field cardinality $p$.
- `isFrobeniusField_bot`, `IsDworkConstant`, `isFrobeniusField_adjoin_dworkConstant`: canonical
  examples $\mathbb{Q}_p$ and $\mathbb{Q}_p(\pi_p)$ ($\pi_p^{p-1} + p = 0$).
- `IsUniformizer`, `exists_isUniformizer`: existence and valuation properties of uniformizers of
  finite extensions $K / \mathbb{Q}_p$.
- `exists_continuousLinearMap_extending`, `exists_continuousLinearMap_isUnit_det_map`: Ingleton's
  ultrametric Hahn-Banach extension and $\mathrm{GL}_n(\mathbb{C}_p) \to \mathrm{GL}_n(K)$ descent.
- `rootsOfUnityP`, `christolCoeff`, `christolCoeffK`, `expNilpotentLog`,
  `nilpotentFallingFactorial`, `tsum_christolPowerSum_smul_coeff_expNilpotentLog`,
  `tsum_christolCoeffK_smul_nilpotentFallingFactorial`: Christol's $p$-th roots of unity factorial
  sums, $\mathbb{Z}_p$-integrality, and nilpotent-logarithm vanishing identities.

## Source correspondence

`arXiv:2502.00768v3`, Section 2.2 (`IsFrobeniusEnd`, `IsFrobeniusField`), Section 2.4
(`IsDworkConstant`), Lemma 5.3 (`christolCoeff`,
`tsum_christolCoeffK_smul_nilpotentFallingFactorial`), Section 6 (`IsUniformizer`), and
Proposition 6.5 (`exists_continuousLinearMap_isUnit_det_map`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00768

open scoped IntermediateField Polynomial PowerSeries Matrix

/-! ### 1. Subextensions, Frobenius endomorphisms, and Frobenius fields -/

/-- The valuation subring $\{x \in K : \Vert x \Vert \le 1\}$ of an ultrametric normed field. -/
abbrev intSubring (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K :=
  Subring.unitClosedBall K

/-- Membership in `intSubring K` is equivalent to having norm at most $1$. -/
theorem mem_intSubring_iff {K : Type*} [NormedField K] [IsUltrametricDist K] {x : K} :
    x ∈ intSubring K ↔ ‖x‖ ≤ 1 := Subring.mem_unitClosedBall

/-- Membership in the maximal ideal of `intSubring K` is equivalent to having norm strictly less
than $1$. -/
theorem mem_maximalIdeal_intSubring_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x : intSubring K} : x ∈ IsLocalRing.maximalIdeal (intSubring K) ↔ ‖(x : K)‖ < 1 := by
  rw [TauCeti.maximalIdeal_unitClosedBall, TauCeti.mem_unitBallIdeal]

/-- An element of `intSubring K` is a unit if and only if its norm in $K$ equals $1$. -/
theorem isUnit_intSubring_iff {K : Type*} [NormedField K] [IsUltrametricDist K]
    {x : intSubring K} : IsUnit x ↔ ‖(x : K)‖ = 1 :=
  TauCeti.isUnit_unitClosedBall_iff_norm_eq_one

private lemma norm_algebraMap_padic_eq {p : ℕ} [Fact p.Prime] {L : Type*} [NormedField L]
    [NormedAlgebra ℚ_[p] L] (y : ℚ_[p]) : ‖algebraMap ℚ_[p] L y‖ = ‖y‖ :=
  norm_algebraMap' L y

private lemma norm_natCast_prime_eq_inv (p : ℕ) [Fact p.Prime] {L : Type*} [NormedField L]
    [NormedAlgebra ℚ_[p] L] : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] L) p, norm_algebraMap_padic_eq]; exact Padic.norm_p

section Subextensions
variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])

/-- The coercion from an intermediate field $K \subseteq \mathbb{C}_p$ to $\mathbb{C}_p$ is an
isometry. -/
theorem norm_coe_padicComplex (x : K) : ‖(x : ℂ_[p])‖ = ‖x‖ := rfl

/-- Every finite extension $K / \mathbb{Q}_p$ inside $\mathbb{C}_p$ is complete. -/
theorem completeSpace_of_finiteDimensional [FiniteDimensional ℚ_[p] K] : CompleteSpace K :=
  FiniteDimensional.completeSpace ℚ_[p] K

/-- Every finite extension $K / \mathbb{Q}_p$ inside $\mathbb{C}_p$ is a proper metric space. -/
theorem properSpace_of_finiteDimensional [FiniteDimensional ℚ_[p] K] : ProperSpace K := by
  let hnt : NontriviallyNormedField K :=
    { toNormedField := inferInstance
      non_trivial := by
        obtain ⟨y, hy⟩ := NontriviallyNormedField.non_trivial (α := ℚ_[p])
        exact ⟨algebraMap ℚ_[p] K y, by rwa [norm_algebraMap_padic_eq]⟩ }
  have hwlc : WeaklyLocallyCompactSpace K :=
    (Module.finBasis ℚ_[p] K).equivFunL.toHomeomorph.isClosedEmbedding.weaklyLocallyCompactSpace
  exact @ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K hnt hwlc

end Subextensions

/-- A ring endomorphism $\sigma : L \to L$ of a normed field is a $p$-Frobenius endomorphism if it
is continuous and satisfies $\Vert \sigma(x) - x^p \Vert < 1$ whenever $\Vert x \Vert \le 1$. -/
def IsFrobeniusEnd (p : ℕ) {L : Type*} [NormedField L] (σ : L →+* L) : Prop :=
  Continuous σ ∧ ∀ x : L, ‖x‖ ≤ 1 → ‖σ x - x ^ p‖ < 1

@[simp, grind =] theorem isFrobeniusEnd_iff {p : ℕ} {L : Type*} [NormedField L] (σ : L →+* L) :
    IsFrobeniusEnd p σ ↔ Continuous σ ∧ ∀ x : L, ‖x‖ ≤ 1 → ‖σ x - x ^ p‖ < 1 := Iff.rfl

/-- Every $p$-Frobenius endomorphism on an ultrametric normed $\mathbb{Q}_p$-algebra field fixes
$\mathbb{Q}_p$ elementwise. -/
theorem IsFrobeniusEnd.map_algebraMap_padic {p : ℕ} [Fact p.Prime] {L : Type*} [NormedField L]
    [NormedAlgebra ℚ_[p] L] {σ : L →+* L} (hσ : IsFrobeniusEnd p σ) (y : ℚ_[p]) :
    σ (algebraMap ℚ_[p] L y) = algebraMap ℚ_[p] L y := by
  have hd : DenseRange (Rat.cast : ℚ → ℚ_[p]) := Metric.denseRange_iff.mpr fun q ε hε ↦
    let ⟨r, hr, hrε⟩ := exists_rat_btwn hε
    let ⟨s, hs⟩ := Padic.rat_dense' q (by exact_mod_cast hr : 0 < r)
    ⟨s, by rw [dist_eq_norm, ← Padic.padicNormE.is_norm]; exact lt_trans (by exact_mod_cast hs) hrε⟩
  have hc : Continuous (algebraMap ℚ_[p] L) := (Isometry.of_dist_eq fun a b ↦ by
    simp only [dist_eq_norm, ← map_sub, norm_algebraMap_padic_eq]).continuous
  exact congr_fun (hd.equalizer (hσ.1.comp hc) hc (funext fun q ↦ by simp)) y

/-- Every $p$-Frobenius endomorphism on an ultrametric normed $\mathbb{Q}_p$-algebra field is an
isometry. -/
theorem IsFrobeniusEnd.norm_apply {p : ℕ} [Fact p.Prime] {L : Type*} [NormedField L]
    [IsUltrametricDist L] [NormedAlgebra ℚ_[p] L] {σ : L →+* L} (hσ : IsFrobeniusEnd p σ)
    (x : L) : ‖σ x‖ = ‖x‖ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < p := by positivity
  have hle1 : ∀ z : L, ‖z‖ ≤ 1 → ‖σ z‖ ≤ 1 := fun z hz ↦
    (by ring_nf : ‖σ z‖ = ‖(σ z - z ^ p) + z ^ p‖).trans_le <|
      (IsUltrametricDist.norm_add_le_max _ _).trans <|
        max_le (hσ.2 z hz).le (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz)
  have hle_zpow : ∀ {y : L} (n : ℕ) (m : ℤ), ‖y‖ ^ n ≤ (p : ℝ) ^ m → ‖σ y‖ ^ n ≤ (p : ℝ) ^ m := by
    intro y n m hnm; have hnorm_p : ‖(p : L)‖ = (p : ℝ)⁻¹ := norm_natCast_prime_eq_inv p
    have hz : ‖y ^ n * (p : L) ^ m‖ ≤ 1 := by
      rw [norm_mul, norm_pow, norm_zpow, hnorm_p, inv_zpow]
      exact (mul_le_mul_of_nonneg_right hnm (inv_nonneg.mpr (zpow_nonneg hp_pos.le m))).trans_eq
        (mul_inv_cancel₀ (zpow_ne_zero m hp_pos.ne'))
    have h1 := hle1 (y ^ n * (p : L) ^ m) hz
    rw [map_mul, map_pow, map_zpow₀, map_natCast, norm_mul, norm_pow, norm_zpow, hnorm_p,
      inv_zpow] at h1
    exact (by rw [mul_assoc, inv_mul_cancel₀ (zpow_ne_zero m hp_pos.ne'), mul_one] :
      ‖σ y‖ ^ n = ‖σ y‖ ^ n * ((p : ℝ) ^ m)⁻¹ * (p : ℝ) ^ m).trans_le
      ((mul_le_mul_of_nonneg_right h1 (zpow_nonneg hp_pos.le m)).trans_eq (one_mul _))
  by_cases hx : x = 0; · simp [hx]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hσx_pos : 0 < ‖σ x‖ := norm_pos_iff.mpr (map_ne_zero_iff σ σ.injective |>.mpr hx)
  refine le_antisymm ?_ ?_
  · by_contra! hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p : ℝ) ((one_lt_div hx_pos).mpr hlt)
    rw [div_pow, lt_div_iff₀ (pow_pos hx_pos n)] at hn
    obtain ⟨m, hmlo, hmhi⟩ := exists_mem_Ico_zpow (pow_pos hx_pos n) hp1
    exact not_lt_of_ge (hle_zpow n (m + 1) hmhi.le) (by
      rw [zpow_add_one₀ hp_pos.ne', mul_comm]
      exact (mul_le_mul_of_nonneg_left hmlo hp_pos.le).trans_lt hn)
  · by_contra! hlt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (p : ℝ) ((one_lt_div hσx_pos).mpr hlt)
    rw [div_pow, lt_div_iff₀ (pow_pos hσx_pos n)] at hn
    obtain ⟨m, hmlo, hmhi⟩ := exists_mem_Ico_zpow (pow_pos hσx_pos n) hp1
    have hσinv := hle_zpow n (-(m + 1)) (y := x⁻¹) <| by
      rw [norm_inv, inv_pow, zpow_neg, inv_le_inv₀ (pow_pos hx_pos n) (by positivity),
        zpow_add_one₀ hp_pos.ne', mul_comm]
      exact (mul_le_mul_of_nonneg_left hmlo hp_pos.le).trans hn.le
    rw [map_inv₀, norm_inv, inv_pow, zpow_neg, inv_le_inv₀ (pow_pos hσx_pos n) (by positivity)]
      at hσinv
    exact not_lt_of_ge hσinv hmhi

/-- A finite subextension $K \subseteq \mathbb{C}_p$ of $\mathbb{Q}_p$ is a Frobenius field if
the identity endomorphism of $K$ is a $p$-Frobenius endomorphism. -/
def IsFrobeniusField (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p]) : Prop :=
  FiniteDimensional ℚ_[p] K ∧ IsFrobeniusEnd p (RingHom.id K)

@[simp, grind =] theorem isFrobeniusField_iff {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) :
    IsFrobeniusField p K ↔ FiniteDimensional ℚ_[p] K ∧ IsFrobeniusEnd p (RingHom.id K) := Iff.rfl

/-- A finite subextension $K \subseteq \mathbb{C}_p$ is totally ramified over $\mathbb{Q}_p$ if
every element of `intSubring K` is congruent modulo the maximal ideal to an integer in
$\{0, \dots, p - 1\}$. -/
def IsTotallyRamifiedPadic (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p]) : Prop :=
  FiniteDimensional ℚ_[p] K ∧ ∀ x : K, ‖x‖ ≤ 1 → ∃ a : Fin p, ‖x - (a.val : K)‖ < 1

@[simp, grind =] theorem isTotallyRamifiedPadic_iff {p : ℕ} [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) :
    IsTotallyRamifiedPadic p K ↔
      FiniteDimensional ℚ_[p] K ∧ ∀ x : K, ‖x‖ ≤ 1 → ∃ a : Fin p, ‖x - (a.val : K)‖ < 1 := Iff.rfl

private lemma charP_residueField_intSubring (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) :
    CharP (IsLocalRing.ResidueField (intSubring K)) p := by
  have hp : p.Prime := Fact.out
  rw [CharP.charP_iff_prime_eq_zero hp, ← map_natCast (IsLocalRing.residue (intSubring K)) p,
    ← RingHom.mem_ker, IsLocalRing.ker_residue, mem_maximalIdeal_intSubring_iff]
  change ‖(p : K)‖ < 1
  rw [norm_natCast_prime_eq_inv p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

private lemma residue_intSubring_eq_cast_iff {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] ℂ_[p]} [CharP (IsLocalRing.ResidueField (intSubring K)) p]
    (x₀ : intSubring K) (a : ZMod p) :
    IsLocalRing.residue (intSubring K) x₀ =
        ZMod.castHom dvd_rfl (IsLocalRing.ResidueField (intSubring K)) a ↔
      ‖(x₀ : K) - (a.val : K)‖ < 1 := by
  have ha_eq : ZMod.castHom dvd_rfl (IsLocalRing.ResidueField (intSubring K)) a =
      IsLocalRing.residue (intSubring K) (a.val : intSubring K) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [map_natCast, map_natCast]
  rw [ha_eq, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, IsLocalRing.ker_residue,
    mem_maximalIdeal_intSubring_iff]; rfl

/-- Equivalence between `IsFrobeniusField p K` and `IsTotallyRamifiedPadic p K`. -/
theorem isFrobeniusField_iff_isTotallyRamifiedPadic (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) :
    IsFrobeniusField p K ↔ IsTotallyRamifiedPadic p K := by
  classical
  have hp : p.Prime := Fact.out
  let k := IsLocalRing.ResidueField (intSubring K)
  have _ : CharP k p := charP_residueField_intSubring p K
  let φ : ZMod p →+* k := ZMod.castHom dvd_rfl k
  constructor
  · rintro ⟨hfin, -, hfrob⟩; refine ⟨hfin, fun x hx ↦ ?_⟩
    let x₀ : intSubring K := ⟨x, mem_intSubring_iff.mpr hx⟩
    have hres_eq : IsLocalRing.residue (intSubring K) x₀ =
        (IsLocalRing.residue (intSubring K) x₀) ^ p := by
      rw [← map_pow, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, IsLocalRing.ker_residue,
        mem_maximalIdeal_intSubring_iff]; exact hfrob x hx
    let P : k[X] := Polynomial.X ^ p - Polynomial.X
    have hdeg : P.natDegree = p := by
      dsimp [P]; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt] <;> simp [hp.one_lt]
    have hP_ne : P ≠ 0 := fun h0 ↦ hp.ne_zero (by rw [← hdeg, h0, Polynomial.natDegree_zero])
    have hS_card : (Finset.univ.image φ).card = p := by
      rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, ZMod.card]
    have hS_sub : Finset.univ.image φ ⊆ P.roots.toFinset := fun z hz ↦ by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, ← map_pow, ZMod.pow_card]
    have hcard_le : P.roots.toFinset.card ≤ p :=
      (Multiset.toFinset_card_le _).trans (P.card_roots'.trans hdeg.le)
    have hS_eq := Finset.eq_of_subset_of_card_le hS_sub (by omega)
    have hmem : IsLocalRing.residue (intSubring K) x₀ ∈ Finset.univ.image φ := by
      rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, ← hres_eq]
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp hmem
    exact ⟨⟨a.val, a.val_lt⟩, (residue_intSubring_eq_cast_iff x₀ a).mp ha.symm⟩
  · rintro ⟨hfin, hram⟩; refine ⟨hfin, continuous_id, fun x hx ↦ ?_⟩
    obtain ⟨a, ha⟩ := hram x hx; let x₀ : intSubring K := ⟨x, mem_intSubring_iff.mpr hx⟩
    have h1 : IsLocalRing.residue (intSubring K) x₀ = φ (a.val : ZMod p) :=
      (residue_intSubring_eq_cast_iff x₀ (a.val : ZMod p)).mpr
        (by rwa [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt])
    have h2 : IsLocalRing.residue (intSubring K) (x₀ - x₀ ^ p) = 0 := by
      rw [map_sub, map_pow, h1, ← map_pow, ZMod.pow_card, sub_self]
    rwa [← RingHom.mem_ker, IsLocalRing.ker_residue, mem_maximalIdeal_intSubring_iff] at h2

/-- A finite subextension $K / \mathbb{Q}_p$ is totally ramified over $\mathbb{Q}_p$ if and only if
the residue field of `intSubring K` has cardinality $p$. -/
theorem isTotallyRamifiedPadic_iff_card_residueField (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K] :
    IsTotallyRamifiedPadic p K ↔ Nat.card (IsLocalRing.ResidueField (intSubring K)) = p := by
  classical
  have hp : p.Prime := Fact.out
  let k := IsLocalRing.ResidueField (intSubring K)
  have _ : CharP k p := charP_residueField_intSubring p K
  let φ : ZMod p →+* k := ZMod.castHom dvd_rfl k
  constructor
  · rintro ⟨-, hram⟩
    refine (Nat.card_congr (Equiv.ofBijective φ ⟨φ.injective, fun y ↦ ?_⟩)).symm.trans
      (Nat.card_zmod p)
    obtain ⟨x₀, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨a, ha⟩ := hram x₀.1 (mem_intSubring_iff.mp x₀.2)
    exact ⟨(a.val : ZMod p), ((residue_intSubring_eq_cast_iff x₀ _).mpr
      (by rwa [ZMod.val_natCast, Nat.mod_eq_of_lt a.isLt])).symm⟩
  · intro hcard
    have _ : Finite k := Nat.finite_of_card_ne_zero (hcard ▸ hp.ne_zero)
    let _ : Fintype k := Fintype.ofFinite k
    have hcard_univ : (Finset.univ : Finset k).card = p :=
      (Finset.card_univ.trans Nat.card_eq_fintype_card.symm).trans hcard
    have hcard_img : (Finset.univ.image φ).card = p := by
      rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, ZMod.card]
    have himg_eq := Finset.eq_of_subset_of_card_le (s := Finset.univ.image φ)
      (Finset.subset_univ _) (by omega)
    refine ⟨inferInstance, fun x hx ↦ ?_⟩
    let x₀ : intSubring K := ⟨x, mem_intSubring_iff.mpr hx⟩
    obtain ⟨a, -, ha⟩ := Finset.mem_image.mp (himg_eq ▸ Finset.mem_univ _)
    exact ⟨⟨a.val, a.val_lt⟩, (residue_intSubring_eq_cast_iff x₀ a).mp ha.symm⟩

private lemma padic_exists_fin_norm_sub_lt_one (p : ℕ) [Fact p.Prime] {y : ℚ_[p]} (hy : ‖y‖ ≤ 1) :
    ∃ a : Fin p, ‖y - (a.val : ℚ_[p])‖ < 1 := by
  let z : ℤ_[p] := ⟨y, hy⟩; let a := PadicInt.toZMod z
  have hmem : z - (a.val : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := by
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val,
      sub_self]
  rw [PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton] at hmem
  exact ⟨⟨a.val, a.val_lt⟩, (PadicInt.norm_lt_one_iff_dvd (z - (a.val : ℤ_[p]))).mpr hmem⟩

/-- The base field $\mathbb{Q}_p$ (represented by `⊥ : IntermediateField ℚ_[p] ℂ_[p]`) is a
Frobenius field. -/
theorem isFrobeniusField_bot (p : ℕ) [Fact p.Prime] :
    IsFrobeniusField p (⊥ : IntermediateField ℚ_[p] ℂ_[p]) := by
  rw [isFrobeniusField_iff_isTotallyRamifiedPadic]; refine ⟨inferInstance, fun x hx ↦ ?_⟩
  let B : IntermediateField ℚ_[p] ℂ_[p] := ⊥
  obtain ⟨y, hy_eq⟩ := IntermediateField.mem_bot.mp x.2
  have hy_x : algebraMap ℚ_[p] B y = x := Subtype.ext hy_eq
  obtain ⟨a, ha⟩ := padic_exists_fin_norm_sub_lt_one p (y := y)
    (by rwa [← norm_algebraMap_padic_eq (L := B), hy_x])
  exact ⟨a, by
    rwa [← hy_x, ← map_natCast (algebraMap ℚ_[p] B) a.val, ← map_sub, norm_algebraMap_padic_eq]⟩

/-- Dwork's constant $\pi_p \in \mathbb{C}_p$, defined as a root of $X^{p - 1} + p = 0$. -/
def IsDworkConstant (p : ℕ) [Fact p.Prime] (π_p : ℂ_[p]) : Prop :=
  π_p ^ (p - 1) + (p : ℂ_[p]) = 0

@[simp, grind =] theorem isDworkConstant_iff {p : ℕ} [Fact p.Prime] {π_p : ℂ_[p]} :
    IsDworkConstant p π_p ↔ π_p ^ (p - 1) + (p : ℂ_[p]) = 0 := Iff.rfl

/-- Existence of a Dwork constant $\pi_p \in \mathbb{C}_p$ for every prime $p$. -/
theorem exists_isDworkConstant (p : ℕ) [Fact p.Prime] :
    ∃ π_p : ℂ_[p], IsDworkConstant p π_p := by
  have hp : p.Prime := Fact.out
  let P : ℂ_[p][X] := Polynomial.X ^ (p - 1) + Polynomial.C (p : ℂ_[p])
  have hdeg : P.degree ≠ 0 := by
    dsimp [P]; rw [Polynomial.degree_X_pow_add_C (Nat.sub_pos_of_lt hp.one_lt)]
    exact Nat.cast_ne_zero.mpr (Nat.sub_ne_zero_of_lt hp.one_lt)
  obtain ⟨π_p, hπ⟩ := IsAlgClosed.exists_root P hdeg
  exact ⟨π_p, by simpa [P, IsDworkConstant, Polynomial.IsRoot.def] using hπ⟩

/-- If $\pi_p$ is a Dwork constant, then $\pi_p^{p - 1} = -p$. -/
theorem IsDworkConstant.pow_eq_neg_natCast {p : ℕ} [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) : π_p ^ (p - 1) = -(p : ℂ_[p]) :=
  eq_neg_of_add_eq_zero_left hπ

/-- If $\pi_p$ is a Dwork constant, then $\Vert \pi_p \Vert^{p - 1} = p^{-1}$. -/
theorem IsDworkConstant.norm_pow {p : ℕ} [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) : ‖π_p‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
  rw [← _root_.norm_pow, hπ.pow_eq_neg_natCast, norm_neg, PadicComplex.norm_p]

/-- Any Dwork constant $\pi_p$ has strictly positive norm. -/
theorem IsDworkConstant.norm_pos {p : ℕ} [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) : 0 < ‖π_p‖ := by
  have hp : p.Prime := Fact.out
  refine lt_of_le_of_ne (norm_nonneg _) fun h0 ↦
    inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℝ) ≠ 0) ?_
  have hpow := hπ.norm_pow; rwa [← h0, zero_pow (Nat.sub_ne_zero_of_lt hp.one_lt), eq_comm] at hpow

/-- Any Dwork constant $\pi_p$ is nonzero. -/
theorem IsDworkConstant.ne_zero {p : ℕ} [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) : π_p ≠ 0 := norm_pos_iff.mp hπ.norm_pos

/-- Any Dwork constant $\pi_p$ has norm strictly less than $1$. -/
theorem IsDworkConstant.norm_lt_one {p : ℕ} [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) : ‖π_p‖ < 1 := by
  have hp : p.Prime := Fact.out
  by_contra! hge
  exact not_lt_of_ge (hπ.norm_pow ▸ one_le_pow₀ hge)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

private lemma ultrametric_norm_le_sum_of_pairwise_ne {α G : Type*}
    [NormedAddCommGroup G] [IsUltrametricDist G] (s : Finset α) (f : α → G)
    (hpair : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i ≠ 0 → ‖f i‖ ≠ ‖f j‖) :
    ∀ i ∈ s, ‖f i‖ ≤ ‖∑ j ∈ s, f j‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    intro i hi
    have ih' := ih fun x hx y hy ↦
      hpair x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    by_cases hsum0 : (∑ j ∈ s, f j) = 0
    · rw [Finset.sum_insert has, hsum0, add_zero]
      rcases Finset.mem_insert.mp hi with rfl | his; · exact le_rfl
      exact (hsum0 ▸ ih' i his).trans (by rw [norm_zero]; exact norm_nonneg (f a))
    · obtain ⟨b, hbs, hbmax⟩ := s.exists_max_image (fun x ↦ ‖f x‖)
        (Finset.nonempty_of_ne_empty fun h ↦ by simp [h] at hsum0)
      have hle_b := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (f b)) hbmax
      have hfb0 : f b ≠ 0 := fun h0 ↦ hsum0 (norm_le_zero_iff.mp (by rwa [h0, norm_zero] at hle_b))
      have hne_norm : ‖f a‖ ≠ ‖∑ j ∈ s, f j‖ := fun heq ↦
        hpair b (Finset.mem_insert_of_mem hbs) a (Finset.mem_insert_self a s)
          (fun hba ↦ has (hba ▸ hbs)) hfb0 (heq.trans (le_antisymm hle_b (ih' b hbs))).symm
      rw [Finset.sum_insert has, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne_norm]
      rcases Finset.mem_insert.mp hi with rfl | his
      · exact le_max_left _ _
      · exact (ih' i his).trans (le_max_right _ _)

private lemma int_mul_sub_ne_of_lt {d i j : ℕ} (hij : i ≠ j) (hi : i < d) (hj : j < d)
    (ai aj : ℤ) : ai * (d : ℤ) - (i : ℤ) ≠ aj * (d : ℤ) - (j : ℤ) := by
  intro heq; rcases lt_trichotomy ai aj with hlt | rfl | hgt
  · have h := mul_le_mul_of_nonneg_right (by omega : ai + 1 ≤ aj) (by omega : (0 : ℤ) ≤ d)
    rw [add_mul, one_mul] at h; omega
  · omega
  · have h := mul_le_mul_of_nonneg_right (by omega : aj + 1 ≤ ai) (by omega : (0 : ℤ) ≤ d)
    rw [add_mul, one_mul] at h; omega

/-- For any Dwork constant $\pi_p$, the field $\mathbb{Q}_p(\pi_p) \subseteq \mathbb{C}_p$ is a
Frobenius field. -/
theorem isFrobeniusField_adjoin_dworkConstant (p : ℕ) [Fact p.Prime] {π_p : ℂ_[p]}
    (hπ : IsDworkConstant p π_p) : IsFrobeniusField p ℚ_[p]⟮π_p⟯ := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < p := by positivity
  let P : ℚ_[p][X] := Polynomial.X ^ (p - 1) + Polynomial.C (p : ℚ_[p])
  have hP_monic : P.Monic := Polynomial.monic_X_pow_add_C _ (Nat.sub_ne_zero_of_lt hp.one_lt)
  have haeval_P : Polynomial.aeval π_p P = 0 := by simpa [P, IsDworkConstant] using hπ
  have hint : IsIntegral ℚ_[p] π_p := ⟨P, hP_monic, haeval_P⟩
  rw [isFrobeniusField_iff_isTotallyRamifiedPadic]
  refine ⟨IntermediateField.adjoin.finiteDimensional hint, fun x hx ↦ ?_⟩
  have hx_mem : (x : ℂ_[p]) ∈ Algebra.adjoin ℚ_[p] ({π_p} : Set ℂ_[p]) :=
    SetLike.ext_iff.mp (IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      hint.isAlgebraic) (x : ℂ_[p]) |>.mp x.2
  obtain ⟨Q, hQ⟩ := Algebra.adjoin_singleton_eq_range_aeval ℚ_[p] π_p ▸ hx_mem
  let R : ℚ_[p][X] := Q %ₘ P
  have haeval_R : Polynomial.aeval π_p R = (x : ℂ_[p]) := by
    have h1 := congrArg (Polynomial.aeval π_p) (Polynomial.modByMonic_add_div Q P)
    rw [map_add, map_mul, haeval_P, zero_mul, add_zero] at h1; exact h1.trans hQ
  have hR_deg : R.natDegree < p - 1 := by
    by_cases hR0 : R = 0
    · rw [hR0, Polynomial.natDegree_zero]; exact Nat.sub_pos_of_lt hp.one_lt
    · have hlt := Polynomial.degree_modByMonic_lt Q hP_monic
      rw [Polynomial.degree_eq_natDegree hR0, Polynomial.degree_eq_natDegree hP_monic.ne_zero,
        Polynomial.natDegree_X_pow_add_C] at hlt; exact_mod_cast hlt
  let f : ℕ → ℂ_[p] := fun j ↦ algebraMap ℚ_[p] ℂ_[p] (R.coeff j) * π_p ^ j
  have hR_sum : Polynomial.aeval π_p R = ∑ j ∈ Finset.range (p - 1), f j :=
    (Polynomial.aeval_eq_sum_range' hR_deg π_p).trans
      (Finset.sum_congr rfl fun j _ ↦ by simp [f, Algebra.smul_def])
  have hterm_pow : ∀ {j : ℕ}, R.coeff j ≠ 0 →
      ∃ a : ℤ, ‖f j‖ ^ (p - 1) = (p : ℝ) ^ (a * (p - 1 : ℕ) - (j : ℤ)) := fun {j} hcj ↦ by
    obtain ⟨k, hk⟩ := Padic.padicNormE.image hcj
    refine ⟨-k, ?_⟩
    simp only [f, norm_mul, _root_.norm_pow, norm_algebraMap_padic_eq, mul_pow,
      pow_right_comm ‖π_p‖ _ (p - 1), hπ.norm_pow, inv_pow, hk, Rat.cast_zpow, Rat.cast_natCast]
    rw [← zpow_natCast ((p : ℝ) ^ (-k)), ← zpow_mul, ← zpow_natCast (p : ℝ) j, ← zpow_neg,
      ← zpow_add₀ hp_pos.ne', neg_mul, sub_eq_add_neg]
  have hpair : ∀ i ∈ Finset.range (p - 1), ∀ j ∈ Finset.range (p - 1),
      i ≠ j → f i ≠ 0 → ‖f i‖ ≠ ‖f j‖ := fun i hi j hj hij hfi heq ↦ by
    have hfj : f j ≠ 0 := by rw [← norm_ne_zero_iff, ← heq, norm_ne_zero_iff]; exact hfi
    obtain ⟨ai, hai⟩ := hterm_pow (j := i) (fun h0 ↦ hfi (by simp [f, h0]))
    obtain ⟨aj, haj⟩ := hterm_pow (j := j) (fun h0 ↦ hfj (by simp [f, h0]))
    exact int_mul_sub_ne_of_lt hij (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) ai aj
      (zpow_right_injective₀ hp_pos hp1.ne'
        (hai.symm.trans ((congrArg (· ^ (p - 1)) heq).trans haj)))
  have hle_x : ∀ j ∈ Finset.range (p - 1), ‖f j‖ ≤ ‖x‖ := fun j hj ↦ by
    have h1 := ultrametric_norm_le_sum_of_pairwise_ne (Finset.range (p - 1)) f hpair j hj
    rwa [← hR_sum, haeval_R, norm_coe_padicComplex] at h1
  have hlt_tail : ∀ j ∈ Finset.Ico 1 (p - 1), ‖f j‖ < 1 := fun j hj ↦ by
    have hj_ico := Finset.mem_Ico.mp hj
    refine lt_of_le_of_ne ((hle_x j (Finset.mem_range.mpr hj_ico.2)).trans hx) fun heq1 ↦ ?_
    obtain ⟨aj, haj⟩ := hterm_pow (j := j) (fun h0 ↦ by simp [f, h0] at heq1)
    rw [heq1, one_pow, ← zpow_zero (p : ℝ)] at haj
    exact int_mul_sub_ne_of_lt (by omega : j ≠ 0) hj_ico.2 (Nat.sub_pos_of_lt hp.one_lt) aj 0
      (by simpa using zpow_right_injective₀ hp_pos hp1.ne' haj.symm)
  obtain ⟨a, ha⟩ := padic_exists_fin_norm_sub_lt_one p (y := R.coeff 0)
    (by simpa [f] using (hle_x 0 (Finset.mem_range.mpr (Nat.sub_pos_of_lt hp.one_lt))).trans hx)
  refine ⟨a, ?_⟩
  have htail_norm : ‖(x : ℂ_[p]) - algebraMap ℚ_[p] ℂ_[p] (R.coeff 0)‖ < 1 := by
    rw [show (x : ℂ_[p]) - algebraMap ℚ_[p] ℂ_[p] (R.coeff 0) = ∑ j ∈ Finset.Ico 1 (p - 1), f j by
      rw [← haeval_R, hR_sum, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot (Nat.sub_pos_of_lt hp.one_lt) f]; simp [f]]
    by_cases hne : (Finset.Ico 1 (p - 1)).Nonempty
    · obtain ⟨b, hb, hbmax⟩ := (Finset.Ico 1 (p - 1)).exists_max_image (fun j ↦ ‖f j‖) hne
      exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (norm_nonneg (f b)) hbmax).trans_lt (hlt_tail b hb)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]; exact zero_lt_one
  have ha_norm : ‖algebraMap ℚ_[p] ℂ_[p] (R.coeff 0) - (a.val : ℂ_[p])‖ < 1 := by
    rwa [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) a.val, ← map_sub, norm_algebraMap_padic_eq]
  change ‖(x : ℂ_[p]) - (a.val : ℂ_[p])‖ < 1
  exact (by ring_nf : ‖(x : ℂ_[p]) - (a.val : ℂ_[p])‖ =
      ‖((x : ℂ_[p]) - algebraMap ℚ_[p] ℂ_[p] (R.coeff 0)) +
        (algebraMap ℚ_[p] ℂ_[p] (R.coeff 0) - (a.val : ℂ_[p]))‖).trans_lt <|
    (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt htail_norm ha_norm)

/-! ### 2. Uniformizers of finite extensions $K / \mathbb{Q}_p$ -/

/-- An element $\pi \in K$ of a subextension $K \subseteq \mathbb{C}_p$ is a uniformizer of the
valuation ring `intSubring K` if $\pi \in \mathrm{intSubring}(K)$ and $(\pi)$ equals the maximal
ideal of `intSubring K`. -/
def IsUniformizer {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]} (π : K) : Prop :=
  ∃ hπ : π ∈ intSubring K,
    IsLocalRing.maximalIdeal (intSubring K) = Ideal.span {(⟨π, hπ⟩ : intSubring K)}

@[simp, grind =] theorem isUniformizer_iff {p : ℕ} [Fact p.Prime]
    {K : IntermediateField ℚ_[p] ℂ_[p]} {π : K} :
    IsUniformizer π ↔ ∃ hπ : π ∈ intSubring K,
      IsLocalRing.maximalIdeal (intSubring K) = Ideal.span {(⟨π, hπ⟩ : intSubring K)} := Iff.rfl

section UniformizerProps
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]} {π : K}

/-- Every uniformizer lies in `intSubring K`. -/
theorem IsUniformizer.mem_intSubring (hπ : IsUniformizer π) : π ∈ intSubring K := hπ.1

/-- Every uniformizer has norm strictly less than $1$. -/
theorem IsUniformizer.norm_lt_one (hπ : IsUniformizer π) : ‖π‖ < 1 := by
  obtain ⟨hmem, hspan⟩ := hπ
  exact mem_maximalIdeal_intSubring_iff.mp (hspan ▸ Ideal.subset_span (Set.mem_singleton _))

/-- Every uniformizer has strictly positive norm. -/
theorem IsUniformizer.norm_pos (hπ : IsUniformizer π) : 0 < ‖π‖ := by
  have hp : p.Prime := Fact.out
  obtain ⟨hmem, hspan⟩ := hπ
  have hp_lt : ‖(p : K)‖ < 1 := by
    rw [norm_natCast_prime_eq_inv p]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  let p₀ : intSubring K := ⟨(p : K), mem_intSubring_iff.mpr hp_lt.le⟩
  have hp_mem : p₀ ∈ Ideal.span {⟨π, hmem⟩} := hspan ▸ mem_maximalIdeal_intSubring_iff.mpr hp_lt
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hp_mem
  have hu' : (p : K) = π * (u : K) := congrArg Subtype.val hu
  exact norm_pos_iff.mpr fun h0 ↦
    (Nat.cast_ne_zero.mpr hp.ne_zero) (by rw [h0, zero_mul] at hu'; exact hu')

/-- Every uniformizer is nonzero. -/
theorem IsUniformizer.ne_zero (hπ : IsUniformizer π) : π ≠ 0 := norm_pos_iff.mp hπ.norm_pos

/-- Any element $x \in K$ with $\Vert x \Vert < 1$ satisfies $\Vert x \Vert \le \Vert \pi \Vert$. -/
theorem IsUniformizer.norm_le_of_norm_lt_one (hπ : IsUniformizer π) {x : K} (hx : ‖x‖ < 1) :
    ‖x‖ ≤ ‖π‖ := by
  obtain ⟨hmem, hspan⟩ := hπ
  let x₀ : intSubring K := ⟨x, mem_intSubring_iff.mpr hx.le⟩
  have hx_mem : x₀ ∈ Ideal.span {⟨π, hmem⟩} := hspan ▸ mem_maximalIdeal_intSubring_iff.mpr hx
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hx_mem
  rw [show x = π * (u : K) from congrArg Subtype.val hu, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg π) (mem_intSubring_iff.mp u.2)

/-- The prime $p$ satisfies $\Vert (p : K) \Vert \le \Vert \pi \Vert$ for any uniformizer $\pi$. -/
theorem IsUniformizer.norm_natCast_prime_le (hπ : IsUniformizer π) : ‖(p : K)‖ ≤ ‖π‖ :=
  hπ.norm_le_of_norm_lt_one <| by
    rw [norm_natCast_prime_eq_inv p]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

/-- Valuation characterization of $\pi^m \mathcal{O}_K$: $x \in \pi^m \mathcal{O}_K$ if and only if
$\Vert x \Vert \le \Vert \pi \Vert^m$. -/
theorem IsUniformizer.exists_mem_intSubring_mul_iff (hπ : IsUniformizer π) (m : ℕ) (x : K) :
    (∃ y ∈ intSubring K, x = π ^ m * y) ↔ ‖x‖ ≤ ‖π‖ ^ m :=
  ⟨fun ⟨y, hy, hx⟩ ↦ by
    rw [hx, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg π) m) (mem_intSubring_iff.mp hy),
   fun hx ↦ ⟨x / π ^ m, mem_intSubring_iff.mpr (by rwa [norm_div, norm_pow,
     div_le_one (pow_pos hπ.norm_pos m)]), (mul_div_cancel₀ x (pow_ne_zero m hπ.ne_zero)).symm⟩⟩

/-- Every nonzero element $c \in \mathcal{O}_K$ factors as $c = \pi^r u$ for some $r \in \mathbb{N}$
and unit $u \in \mathcal{O}_K^\times$ ($\Vert u \Vert = 1$). -/
theorem IsUniformizer.exists_eq_pow_mul_of_norm_le_one (hπ : IsUniformizer π) {c : K}
    (hc0 : c ≠ 0) (hc1 : ‖c‖ ≤ 1) : ∃ (r : ℕ) (u : K), ‖u‖ = 1 ∧ c = π ^ r * u := by
  classical
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hπ.norm_pos.le hπ.norm_lt_one
  have hex : ∃ k : ℕ, ¬ ‖c‖ ≤ ‖π‖ ^ k :=
    let ⟨k, hk⟩ := (hlim.eventually (gt_mem_nhds (norm_pos_iff.mpr hc0))).exists
    ⟨k, not_le_of_gt hk⟩
  let R := Nat.find hex
  have hR_spec : ¬ ‖c‖ ≤ ‖π‖ ^ R := Nat.find_spec hex
  have hR_pos : 0 < R := Nat.pos_of_ne_zero fun h0 ↦ hR_spec (by rw [h0, pow_zero]; exact hc1)
  let r := R - 1
  have hr_le : ‖c‖ ≤ ‖π‖ ^ r := by
    by_contra hnot; exact Nat.find_min hex (Nat.sub_lt hR_pos zero_lt_one) hnot
  let u := c / π ^ r
  have hu_eq : c = π ^ r * u := (mul_div_cancel₀ c (pow_ne_zero r hπ.ne_zero)).symm
  refine ⟨r, u, le_antisymm (by rwa [norm_div, norm_pow, div_le_one (pow_pos hπ.norm_pos r)]) ?_,
    hu_eq⟩
  by_contra! hlt
  exact hR_spec <| by
    rw [hu_eq, norm_mul, norm_pow, show R = r + 1 by omega, pow_succ]
    exact mul_le_mul_of_nonneg_left (hπ.norm_le_of_norm_lt_one hlt) (pow_nonneg hπ.norm_pos.le r)

end UniformizerProps

/-- Every finite extension $K / \mathbb{Q}_p$ inside $\mathbb{C}_p$ admits a uniformizer. -/
theorem exists_isUniformizer (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [FiniteDimensional ℚ_[p] K] : ∃ π : K, IsUniformizer π := by
  classical
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < p := by positivity
  let N := (Module.finrank ℚ_[p] K).factorial
  have hN_pos : 0 < N := Nat.factorial_pos _
  have hdisc : ∀ x : K, x ≠ 0 → ‖x‖ < 1 → ∃ m : ℕ, 1 ≤ m ∧ ‖x‖ ^ N = ((p : ℝ)⁻¹) ^ m := by
    intro x hx0 hx1
    have hsp := (NormedAlgebra.norm_eq_spectralNorm (K := ℚ_[p]) (L := K) x).trans
      (spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow ℚ_[p] K x)
    let d := (minpoly ℚ_[p] x).natDegree
    have hd_pos : 0 < d := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral x)
    obtain ⟨q, hNq⟩ := Nat.dvd_factorial hd_pos (minpoly.natDegree_le x)
    have hpow_d : ‖x‖ ^ d = ‖(minpoly ℚ_[p] x).coeff 0‖ := by
      rw [hsp, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        one_div_mul_cancel (Nat.cast_ne_zero.mpr hd_pos.ne'), Real.rpow_one]
    have hc0 : (minpoly ℚ_[p] x).coeff 0 ≠ 0 := by
      rw [← norm_ne_zero_iff, ← hpow_d]; exact pow_ne_zero d (norm_ne_zero_iff.mpr hx0)
    obtain ⟨k, hk⟩ := Padic.padicNormE.image hc0
    have hpow_N : ‖x‖ ^ N = (p : ℝ) ^ (-(k * (q : ℤ))) := by
      change ‖x‖ ^ (Module.finrank ℚ_[p] K).factorial = _
      rw [hNq, pow_mul, hpow_d, hk, Rat.cast_zpow, Rat.cast_natCast, ← zpow_natCast, ← zpow_mul,
        neg_mul]
    have hpow_lt : ‖x‖ ^ N < 1 := pow_lt_one₀ (norm_nonneg x) hx1 hN_pos.ne'
    rw [hpow_N, ← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp1] at hpow_lt
    refine ⟨(k * (q : ℤ)).toNat, by omega, ?_⟩
    rw [hpow_N, inv_pow, ← zpow_natCast, ← zpow_neg]; congr 1; omega
  have hex : ∃ m : ℕ, 1 ≤ m ∧ ∃ x : K, ‖x‖ ^ N = ((p : ℝ)⁻¹) ^ m :=
    ⟨N, hN_pos, (p : K), by rw [norm_natCast_prime_eq_inv p]⟩
  let m₀ := Nat.find hex
  obtain ⟨hm₀_ge, π, hπ_pow⟩ := Nat.find_spec hex
  have hπ_pos : 0 < ‖π‖ := by
    by_contra! hle
    rw [le_antisymm hle (norm_nonneg π), zero_pow hN_pos.ne'] at hπ_pow
    exact (pow_ne_zero m₀ (inv_ne_zero hp_pos.ne')) hπ_pow.symm
  have hπ_lt : ‖π‖ < 1 := by
    by_contra! hge
    exact not_lt_of_ge (hπ_pow ▸ one_le_pow₀ hge)
      (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp1) (by omega))
  refine ⟨π, mem_intSubring_iff.mpr hπ_lt.le, le_antisymm ?_ ?_⟩
  · intro y hy
    rw [mem_maximalIdeal_intSubring_iff] at hy; rw [Ideal.mem_span_singleton]
    by_cases hy0 : (y : K) = 0; · exact ⟨0, by rw [mul_zero]; exact Subtype.ext hy0⟩
    obtain ⟨m, hm1, hy_pow⟩ := hdisc (y : K) hy0 hy
    have hy_le_π : ‖(y : K)‖ ≤ ‖π‖ := le_of_pow_le_pow_left₀ hN_pos.ne' hπ_pos.le <| by
      rw [hy_pow, hπ_pow]
      exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hp1.le)
        (Nat.find_min' hex ⟨hm1, (y : K), hy_pow⟩)
    exact ⟨⟨(y : K) / π, by rwa [mem_intSubring_iff, norm_div, div_le_one hπ_pos]⟩,
      Subtype.ext (mul_div_cancel₀ (y : K) (norm_pos_iff.mp hπ_pos)).symm⟩
  · rwa [Ideal.span_singleton_le_iff_mem, mem_maximalIdeal_intSubring_iff]

/-! ### 3. Ingleton's ultrametric Hahn-Banach theorem and $\mathrm{GL}_n$ descent -/

private lemma exists_oneStep_center {K E : Type*} [NormedField K] [IsUltrametricDist K]
    [TauCeti.SphericallyCompleteSpace K] [NormedAddCommGroup E] [IsUltrametricDist E]
    [Module K E] {U : Submodule K E} {M : ℝ} (hM : 0 ≤ M) (g : U →ₗ[K] K)
    (hg : ∀ u : U, ‖g u‖ ≤ M * ‖u.1‖) (v : E) :
    ∃ c₀ : K, ∀ u : U, ‖c₀ - g u‖ ≤ M * ‖v - u.1‖ := by
  classical
  let S : Set ℝ := Set.range fun u : U ↦ ‖v - u.1‖
  have hS_ne : S.Nonempty := ⟨‖v - (0 : U).1‖, ⟨0, rfl⟩⟩
  have hS_bdd : BddBelow S := ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
  have hex_w : ∀ n : ℕ, ∃ u : U, ‖v - u.1‖ < sInf S + 1 / ((n : ℝ) + 1) := fun n ↦
    let ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_csInf_lt hS_ne (lt_add_of_pos_right (sInf S)
      (by positivity)); ⟨u, hu⟩
  choose w hw using hex_w
  let u : ℕ → U := fun n ↦ Nat.rec (w 0)
    (fun k uk ↦ if ‖v - (w (k + 1)).1‖ ≤ ‖v - uk.1‖ then w (k + 1) else uk) n
  have hu_step : ∀ n : ℕ, ‖v - (u (n + 1)).1‖ ≤ ‖v - (u n).1‖ := fun n ↦ by
    change ‖v - (if ‖v - (w (n + 1)).1‖ ≤ ‖v - (u n).1‖ then w (n + 1) else u n).1‖ ≤ _
    split_ifs with h; · exact h
    exact le_rfl
  have hu_le_w : ∀ n : ℕ, ‖v - (u n).1‖ ≤ ‖v - (w n).1‖ := fun n ↦ by
    rcases n with _ | k; · exact le_rfl
    change ‖v - (if ‖v - (w (k + 1)).1‖ ≤ ‖v - (u k).1‖ then w (k + 1) else u k).1‖ ≤ _
    split_ifs with h; · exact le_rfl
    exact le_of_not_ge h
  have hg_diff : ∀ a b : U, ‖g (a - b)‖ ≤ M * max ‖v - b.1‖ ‖v - a.1‖ := fun a b ↦
    (hg (a - b)).trans <| mul_le_mul_of_nonneg_left
      ((show ‖(a - b).1‖ = ‖(v - b.1) + -(v - a.1)‖ from congrArg norm (by
          change a.1 - b.1 = (v - b.1) + -(v - a.1); abel)).trans_le
        ((IsUltrametricDist.norm_add_le_max _ _).trans_eq (by rw [norm_neg]))) hM
  let r : ℕ → ℝ := fun n ↦ M * ‖v - (u n).1‖
  have hanti : Antitone fun n ↦ Metric.closedBall (g (u n)) (r n) :=
    antitone_nat_of_succ_le fun n ↦ by
      have hmem : g (u (n + 1)) ∈ Metric.closedBall (g (u n)) (r n) := by
        rw [Metric.mem_closedBall, dist_eq_norm, ← map_sub]
        exact (hg_diff (u (n + 1)) (u n)).trans_eq (by dsimp [r]; rw [max_eq_left (hu_step n)])
      rw [IsUltrametricDist.closedBall_eq_of_mem hmem]
      exact Metric.closedBall_subset_closedBall (mul_le_mul_of_nonneg_left (hu_step n) hM)
  obtain ⟨c₀, hc₀⟩ := TauCeti.SphericallyCompleteSpace.nonempty_iInter_closedBall
    (fun n ↦ mul_nonneg hM (norm_nonneg _)) hanti
  refine ⟨c₀, fun y ↦ ?_⟩
  have hbound : ∀ n : ℕ, ‖c₀ - g y‖ ≤ M * (‖v - y.1‖ + 1 / ((n : ℝ) + 1)) := fun n ↦ by
    have hun_le : ‖v - (u n).1‖ ≤ ‖v - y.1‖ + 1 / ((n : ℝ) + 1) :=
      (hu_le_w n).trans ((hw n).le.trans (add_le_add_left (csInf_le hS_bdd ⟨y, rfl⟩) _))
    have hc_un : dist c₀ (g (u n)) ≤ M * (‖v - y.1‖ + 1 / ((n : ℝ) + 1)) :=
      (Metric.mem_closedBall.mp (Set.mem_iInter.mp hc₀ n)).trans
        (mul_le_mul_of_nonneg_left hun_le hM)
    have hun_y : dist (g (u n)) (g y) ≤ M * (‖v - y.1‖ + 1 / ((n : ℝ) + 1)) := by
      rw [dist_eq_norm, ← map_sub]; exact (hg_diff (u n) y).trans
        (mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (by positivity)) hun_le) hM)
    rw [← dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max c₀ (g (u n)) (g y)).trans (max_le hc_un hun_y)
  have hlim : Filter.Tendsto (fun n : ℕ ↦ M * (‖v - y.1‖ + 1 / ((n : ℝ) + 1)))
      Filter.atTop (nhds (M * ‖v - y.1‖)) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim hbound

/-- Ingleton's ultrametric Hahn-Banach theorem for finite extensions $K / \mathbb{Q}_p$: every
bounded $K$-linear functional on a $K$-submodule $W \subseteq \mathbb{C}_p$ extends to a continuous
$K$-linear map $\mathbb{C}_p \to_L K$ with the same operator-norm bound $M$. -/
theorem exists_continuousLinearMap_extending (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K]
    (W : Submodule K ℂ_[p]) {M : ℝ} (hM : 0 ≤ M) (f₀ : W →ₗ[K] K)
    (hf₀ : ∀ w : W, ‖f₀ w‖ ≤ M * ‖(w : ℂ_[p])‖) :
    ∃ f : ℂ_[p] →L[K] K, (∀ w : W, f w = f₀ w) ∧ ∀ x : ℂ_[p], ‖f x‖ ≤ M * ‖x‖ := by
  classical
  let _ : TauCeti.SphericallyCompleteSpace K :=
    @TauCeti.SphericallyCompleteSpace.of_properSpace K _ (properSpace_of_finiteDimensional p K)
  let p₀ : ℂ_[p] →ₗ.[K] K := ⟨W, f₀⟩
  let S : Set (ℂ_[p] →ₗ.[K] K) := { q | ∀ x : q.domain, ‖q x‖ ≤ M * ‖(x : ℂ_[p])‖ }
  have hSc : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hy; have hcd : DirectedOn (· ≤ ·) c := hc.directedOn
    refine ⟨LinearPMap.sSup c hcd, fun x ↦ ?_, fun _ ↦ LinearPMap.le_sSup hcd⟩
    obtain ⟨g, hgc, hgx⟩ := (LinearPMap.mem_domain_sSup_iff ⟨y, hy⟩ hcd).mp x.2
    rw [((LinearPMap.le_sSup hcd hgc).2 (x := ⟨x.1, hgx⟩) (y := x) rfl).symm]
    exact hcs hgc ⟨x.1, hgx⟩
  obtain ⟨q, hp₀q, hqS, hq_max⟩ := zorn_le_nonempty₀ S hSc p₀ hf₀
  have htop : q.domain = ⊤ := by
    rw [eq_top_iff]; intro v _; by_contra hv
    obtain ⟨c₀, hc₀⟩ := exists_oneStep_center (K := K) (E := ℂ_[p]) (U := q.domain) hM q.toFun hqS v
    let q' := q.supSpanSingleton v c₀ hv
    have hq'S : q' ∈ S := by
      rintro ⟨z, hz⟩
      rcases Submodule.mem_sup.mp hz with ⟨u, hu, w, hw, rfl⟩
      rcases Submodule.mem_span_singleton.mp hw with ⟨t, rfl⟩
      rw [LinearPMap.supSpanSingleton_apply_mk q v c₀ hv u hu t]
      by_cases ht0 : t = 0
      · subst ht0; simp only [map_zero, zero_smul, add_zero]; exact hqS ⟨u, hu⟩
      · let u' : q.domain := -(t⁻¹ • ⟨u, hu⟩)
        have hval : q ⟨u, hu⟩ + RingHom.id K t • c₀ = t * (c₀ - q u') := by
          have hlin : q u' = -(t⁻¹ * q ⟨u, hu⟩) := by
            change q.toFun (-(t⁻¹ • ⟨u, hu⟩)) = -(t⁻¹ * q.toFun ⟨u, hu⟩)
            rw [map_neg, map_smul, smul_eq_mul]
          change q ⟨u, hu⟩ + t * c₀ = t * (c₀ - q u')
          rw [hlin, sub_neg_eq_add, mul_add, ← mul_assoc, mul_inv_cancel₀ ht0, one_mul, add_comm]
        have hvec : u + t • v = t • (v - (u' : ℂ_[p])) := by
          rw [smul_sub, sub_eq_add_neg, show -(t • (u' : ℂ_[p])) = u by
            simp [u', smul_smul, mul_inv_cancel₀ ht0], add_comm]
        rw [hval, norm_mul, show (⟨u + t • v, hz⟩ : q'.domain).1 = u + t • v from rfl, hvec,
          Algebra.smul_def, norm_mul, show ‖algebraMap K ℂ_[p] t‖ = ‖t‖ from rfl]
        exact (mul_le_mul_of_nonneg_left (hc₀ u') (norm_nonneg _)).trans_eq (by ring)
    exact hv ((hq_max hq'S (q.left_le_sup _ _)).1
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)))
  let f_lin : ℂ_[p] →ₗ[K] K := q.toFun.comp (LinearEquiv.ofTop q.domain htop).symm.toLinearMap
  have hf_bound : ∀ x : ℂ_[p], ‖f_lin x‖ ≤ M * ‖x‖ := fun x ↦ hqS ⟨x, htop.symm ▸ Submodule.mem_top⟩
  exact ⟨f_lin.mkContinuous M hf_bound, fun w ↦
    (hp₀q.2 (x := w) (y := ⟨w.1, hp₀q.1 w.2⟩) rfl).symm, hf_bound⟩

private lemma exists_coord_bound_subextension (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K]
    {V : Submodule K ℂ_[p]} {d : ℕ} (b : Module.Basis (Fin d) K V) (i : Fin d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v : V, ‖b.coord i v‖ ≤ M * ‖(v : ℂ_[p])‖ := by
  classical
  have _ : ProperSpace K := properSpace_of_finiteDimensional p K
  let g : (Fin d → K) → ℂ_[p] := fun c ↦ ∑ j : Fin d, (c j : ℂ_[p]) * (b j : ℂ_[p])
  have hg_cont : Continuous g := by
    have hstep : ∀ s : Finset (Fin d),
        Continuous (fun c : Fin d → K ↦ ∑ j ∈ s, (c j : ℂ_[p]) * (b j : ℂ_[p])) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s has ih =>
        simp_rw [Finset.sum_insert has]
        exact ((continuous_subtype_val.comp (continuous_apply a)).mul continuous_const).add ih
    exact hstep Finset.univ
  have hg_repr : ∀ v : V, g (b.repr v) = (v : ℂ_[p]) := fun v ↦ by
    have h := congrArg (fun u : V ↦ (u : ℂ_[p])) (b.sum_repr v)
    rw [Submodule.coe_sum] at h; exact h
  have hg_ne : ∀ {c : Fin d → K}, c ≠ 0 → g c ≠ 0 := fun {c} hc h0 ↦ hc <| funext <|
    Fintype.linearIndependent_iff.mp b.linearIndependent c (Subtype.ext <| by
      rw [Submodule.coe_sum, ZeroMemClass.coe_zero]; exact h0)
  let B_set : Set (Fin d → K) := Set.univ.pi fun _ : Fin d ↦ Metric.closedBall (0 : K) 1
  let U_set : Set (Fin d → K) := ⋃ j : Fin d, {c : Fin d → K | ‖c j‖ = 1}
  have hS_comp : IsCompact (B_set ∩ U_set) :=
    (isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : K) 1).inter_right
      (isClosed_iUnion_of_finite fun j ↦ isClosed_eq (continuous_norm.comp (continuous_apply j))
        continuous_const)
  have hS_ne : (B_set ∩ U_set).Nonempty := ⟨Pi.single i 1, fun j _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hji : j = i
    · rw [hji, Pi.single_eq_same, norm_one]
    · rw [Pi.single_eq_of_ne hji, norm_zero]; exact zero_le_one,
    Set.mem_iUnion.mpr ⟨i, by change ‖(Pi.single i (1 : K) : Fin d → K) i‖ = 1; simp⟩⟩
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ := hS_comp.exists_isMinOn hS_ne hg_cont.norm.continuousOn
  have hc₀_ne : c₀ ≠ 0 := by
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hc₀_mem.2
    exact fun h0 ↦ (zero_ne_one : (0 : ℝ) ≠ 1) (by
      change ‖c₀ j‖ = 1 at hj; rwa [h0, Pi.zero_apply, norm_zero] at hj)
  have hδ_pos : 0 < ‖g c₀‖ := norm_pos_iff.mpr (hg_ne hc₀_ne)
  refine ⟨‖g c₀‖⁻¹, by positivity, fun v ↦ ?_⟩
  let c : Fin d → K := b.repr v; change ‖c i‖ ≤ ‖g c₀‖⁻¹ * ‖(v : ℂ_[p])‖
  by_cases hc0 : c = 0; · rw [hc0, Pi.zero_apply, norm_zero]; positivity
  obtain ⟨j₀, -, hj₀_max⟩ := Finset.univ.exists_max_image (fun j ↦ ‖c j‖) ⟨i, Finset.mem_univ i⟩
  have hcj₀_pos : 0 < ‖c j₀‖ := by
    by_contra! hle
    exact hc0 (funext fun j ↦ norm_le_zero_iff.mp ((hj₀_max j (Finset.mem_univ j)).trans hle))
  let c' : Fin d → K := fun j ↦ (c j₀)⁻¹ * c j
  have hc'_mem : c' ∈ B_set ∩ U_set := ⟨fun j _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; change ‖(c j₀)⁻¹ * c j‖ ≤ 1
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hcj₀_pos, mul_one]
    exact hj₀_max j (Finset.mem_univ j), Set.mem_iUnion.mpr ⟨j₀, by
      change ‖(c j₀)⁻¹ * c j₀‖ = 1; rw [inv_mul_cancel₀ (norm_pos_iff.mp hcj₀_pos), norm_one]⟩⟩
  have hmin : ‖g c₀‖ ≤ ‖c j₀‖⁻¹ * ‖(v : ℂ_[p])‖ := (hc₀_min hc'_mem).trans_eq <| by
    dsimp only; rw [show g c' = ((c j₀)⁻¹ : K) * g c by
      dsimp [g, c']; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring,
      hg_repr, norm_mul, norm_coe_padicComplex, norm_inv]
  have h1 : ‖c j₀‖ ≤ ‖g c₀‖⁻¹ * ‖(v : ℂ_[p])‖ := by
    have := mul_le_mul_of_nonneg_left hmin hcj₀_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hcj₀_pos.ne', one_mul, mul_comm] at this
    exact (le_inv_mul_iff₀ hδ_pos).mpr this
  exact (hj₀_max i (Finset.mem_univ i)).trans h1

/-- $\mathrm{GL}_n(\mathbb{C}_p) \to \mathrm{GL}_n(K)$ descent: for any finite extension
$K / \mathbb{Q}_p$ inside $\mathbb{C}_p$ and any $C \in \mathrm{GL}_n(\mathbb{C}_p)$, there exists
a continuous $K$-linear retraction $\varphi : \mathbb{C}_p \to_L K$ ($\varphi(x) = x$ for
$x \in K$) such that $(C.\mathrm{map}(\varphi)).\det$ is a unit in $K$. -/
theorem exists_continuousLinearMap_isUnit_det_map (p : ℕ) [Fact p.Prime]
    (K : IntermediateField ℚ_[p] ℂ_[p]) [FiniteDimensional ℚ_[p] K] {n : ℕ}
    (C : Matrix (Fin n) (Fin n) ℂ_[p]) (hC : IsUnit C.det) :
    ∃ φ : ℂ_[p] →L[K] K, (∀ x : K, φ (x : ℂ_[p]) = x) ∧ IsUnit (C.map φ).det := by
  classical
  let S : Set ℂ_[p] := insert (1 : ℂ_[p]) (Set.range fun ij : Fin n × Fin n ↦ C ij.1 ij.2)
  let V : Submodule K ℂ_[p] := Submodule.span K S
  have _ : FiniteDimensional K V :=
    FiniteDimensional.span_of_finite K (Set.Finite.insert _ (Set.finite_range _))
  let d := Module.finrank K V; let b : Module.Basis (Fin d) K V := Module.finBasis K V
  have hext : ∀ i : Fin d, ∃ lami : ℂ_[p] →L[K] K, ∀ v : V, lami v = b.coord i v := fun i ↦ by
    obtain ⟨M, hM0, hMb⟩ := exists_coord_bound_subextension p K b i
    obtain ⟨lami, hlami, -⟩ := exists_continuousLinearMap_extending p K V hM0 (b.coord i) hMb
    exact ⟨lami, hlami⟩
  choose lam hlami using hext
  let linPoly : ℂ_[p] → MvPolynomial (Fin d) K := fun x ↦
    ∑ i : Fin d, MvPolynomial.C (lam i x) * MvPolynomial.X i
  let P : MvPolynomial (Fin d) K := linPoly 1 * (Matrix.of fun r s ↦ linPoly (C r s)).det
  let evC : MvPolynomial (Fin d) K →+* ℂ_[p] :=
    MvPolynomial.eval₂Hom (algebraMap K ℂ_[p]) (fun i : Fin d ↦ (b i : ℂ_[p]))
  have hev_lin : ∀ {x : ℂ_[p]} (hx : x ∈ V), evC (linPoly x) = x := fun {x} hx ↦ by
    have hrepr := congrArg (fun u : V ↦ (u : ℂ_[p])) (b.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at hrepr; simp only [SetLike.val_smul, Algebra.smul_def] at hrepr
    simpa only [evC, linPoly, map_sum, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
      show ∀ i : Fin d, lam i x = b.repr ⟨x, hx⟩ i from fun i ↦ hlami i ⟨x, hx⟩] using hrepr
  have hP_eval_C : evC P = C.det := by
    dsimp [P]; rw [map_mul, RingHom.map_det evC,
      hev_lin (Submodule.subset_span (Set.mem_insert _ _)), one_mul]
    exact congrArg Matrix.det (Matrix.ext fun r s ↦ by
      simpa using hev_lin (Submodule.subset_span (Set.mem_insert_of_mem (1 : ℂ_[p]) ⟨(r, s), rfl⟩)))
  have hP_ne : P ≠ 0 := fun h0 ↦ hC.ne_zero (by rw [← hP_eval_C, h0, map_zero])
  have _ : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hex_t : ∃ t : Fin d → K, MvPolynomial.eval t P ≠ 0 := by
    by_contra! hall; exact hP_ne (MvPolynomial.funext fun t ↦ by simp [hall t])
  obtain ⟨t, ht⟩ := hex_t; let ψ : ℂ_[p] →L[K] K := ∑ i : Fin d, t i • lam i
  have heval_lin : ∀ x : ℂ_[p], MvPolynomial.eval t (linPoly x) = ψ x := fun x ↦ by
    simp only [ψ, linPoly, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X,
      FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hψ_eval : MvPolynomial.eval t P = ψ 1 * (C.map ψ).det := by
    dsimp [P]; rw [map_mul, RingHom.map_det (MvPolynomial.eval t), heval_lin 1]
    congr 2; exact Matrix.ext fun r s ↦ heval_lin (C r s)
  rw [hψ_eval] at ht; have hψ1_ne : ψ 1 ≠ 0 := left_ne_zero_of_mul ht
  let φ : ℂ_[p] →L[K] K := (ψ 1)⁻¹ • ψ
  refine ⟨φ, fun x ↦ ?_, isUnit_iff_ne_zero.mpr ?_⟩
  · rw [show (x : ℂ_[p]) = x • (1 : ℂ_[p]) by rw [Algebra.smul_def, mul_one]; rfl, map_smul]
    simp [φ, smul_eq_mul, inv_mul_cancel₀ hψ1_ne]
  · rw [show C.map φ = (ψ 1)⁻¹ • C.map ψ from Matrix.ext fun r s ↦ by simp [φ], Matrix.det_smul,
      Fintype.card_fin]
    exact mul_ne_zero (pow_ne_zero n (inv_ne_zero hψ1_ne)) (right_ne_zero_of_mul ht)

/-! ### 4. Christol's $p$-th roots of unity factorial sum and nilpotent-logarithm identity -/

/-- The finite set of $p$-th roots of unity $\{\xi \in \mathbb{C}_p : \xi^p = 1\}$ in
$\mathbb{C}_p$. -/
noncomputable def rootsOfUnityP (p : ℕ) [Fact p.Prime] : Finset ℂ_[p] :=
  @Multiset.toFinset ℂ_[p] (Classical.decEq ℂ_[p])
    (Polynomial.X ^ p - Polynomial.C 1 : ℂ_[p][X]).roots

@[simp, grind =] theorem mem_rootsOfUnityP_iff {p : ℕ} [Fact p.Prime] {ξ : ℂ_[p]} :
    ξ ∈ rootsOfUnityP p ↔ ξ ^ p = 1 := by
  rw [rootsOfUnityP, @Multiset.mem_toFinset ℂ_[p] (Classical.decEq ℂ_[p]),
    Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero (Fact.out : p.Prime).pos 1),
    Polynomial.IsRoot.def]; simp [sub_eq_zero]

/-- `rootsOfUnityP p` has cardinality $p$. -/
@[simp] theorem card_rootsOfUnityP (p : ℕ) [Fact p.Prime] : (rootsOfUnityP p).card = p := by
  let P : ℂ_[p][X] := Polynomial.X ^ p - Polynomial.C 1
  change (@Multiset.toFinset ℂ_[p] (Classical.decEq ℂ_[p]) P.roots).card = p
  rw [@Multiset.toFinset_card_of_nodup ℂ_[p] (Classical.decEq ℂ_[p]) _ (Polynomial.nodup_roots
      (Polynomial.separable_X_pow_sub_C 1 (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
        one_ne_zero)),
    (IsAlgClosed.splits P).natDegree_eq_card_roots.symm, Polynomial.natDegree_X_pow_sub_C]

private lemma isPrimitiveRoot_of_mem_rootsOfUnityP {p : ℕ} [Fact p.Prime] {ξ : ℂ_[p]}
    (hξ : ξ ∈ rootsOfUnityP p) (hξ1 : ξ ≠ 1) : IsPrimitiveRoot ξ p := by
  have hξ_pow := mem_rootsOfUnityP_iff.mp hξ
  refine ⟨hξ_pow, fun l hl ↦ ?_⟩
  exact (((Fact.out : p.Prime).eq_one_or_self_of_dvd _
    (orderOf_dvd_of_pow_eq_one hξ_pow)).resolve_left fun h1 ↦ hξ1 (orderOf_eq_one_iff.mp h1)) ▸
    orderOf_dvd_of_pow_eq_one hl

/-- Power-sum orthogonality $\sum_{\xi^p = 1} \xi^k = p$ if $p \mid k$ and $0$ otherwise. -/
theorem sum_rootsOfUnityP_pow (p : ℕ) [Fact p.Prime] (k : ℕ) :
    ∑ ξ ∈ rootsOfUnityP p, ξ ^ k = if p ∣ k then (p : ℂ_[p]) else 0 := by
  have hp : p.Prime := Fact.out
  split_ifs with hdvd
  · obtain ⟨q, rfl⟩ := hdvd
    rw [Finset.sum_congr rfl fun ξ hξ ↦ by rw [pow_mul, mem_rootsOfUnityP_iff.mp hξ, one_pow],
      Finset.sum_const, card_rootsOfUnityP, nsmul_one]
  · have hex_ne1 : ∃ ζ ∈ rootsOfUnityP p, ζ ≠ 1 := by
      classical
      by_contra! hall
      have hcard := Finset.card_le_card (s := rootsOfUnityP p) (t := {1})
        (fun ξ hξ ↦ Finset.mem_singleton.mpr (hall ξ hξ))
      rw [card_rootsOfUnityP, Finset.card_singleton] at hcard; exact not_lt_of_ge hcard hp.one_lt
    obtain ⟨ζ, hζ_mem, hζ_ne1⟩ := hex_ne1
    have hζ_pow := mem_rootsOfUnityP_iff.mp hζ_mem
    have hζ_ne0 : ζ ≠ 0 := fun h0 ↦ zero_ne_one (by rw [← hζ_pow, h0, zero_pow hp.ne_zero])
    have hζk_ne1 : ζ ^ k ≠ 1 := fun hk1 ↦
      hdvd ((isPrimitiveRoot_of_mem_rootsOfUnityP hζ_mem hζ_ne1).dvd_of_pow_eq_one k hk1)
    let S := ∑ ξ ∈ rootsOfUnityP p, ξ ^ k
    have hmul : ζ ^ k * S = S := by
      dsimp [S]; rw [Finset.mul_sum]
      refine Finset.sum_bij (fun ξ _ ↦ ζ * ξ)
        (fun ξ hξ ↦ mem_rootsOfUnityP_iff.mpr (by
          rw [mul_pow, hζ_pow, mem_rootsOfUnityP_iff.mp hξ, mul_one]))
        (fun _ _ _ _ heq ↦ mul_left_cancel₀ hζ_ne0 heq)
        (fun ξ hξ ↦ ⟨ζ ^ (p - 1) * ξ, mem_rootsOfUnityP_iff.mpr (by
            rw [mul_pow, pow_right_comm, hζ_pow, one_pow, mem_rootsOfUnityP_iff.mp hξ, one_mul]),
          by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.one_le, hζ_pow, one_mul]⟩)
        (fun _ _ ↦ (mul_pow _ _ _).symm)
    exact (mul_eq_zero.mp (by rw [sub_mul, hmul, one_mul, sub_self] : (ζ ^ k - 1) * S = 0)
      ).resolve_left (sub_ne_zero.mpr hζk_ne1)

/-- Exact integer formula $\frac{1}{p}\sum_{\xi^p = 1} (\xi - 1)^j = \sum_{p \mid k} (-1)^{j-k}
\binom{j}{k} \in \mathbb{Z}$. -/
def christolPowerSum (p j : ℕ) : ℤ :=
  ∑ k ∈ (Finset.range (j + 1)).filter (p ∣ ·), (-1 : ℤ) ^ (j - k) * (j.choose k : ℤ)

/-- Exact rational value $\frac{1}{p \, j!}\sum_{\xi^p = 1} (\xi - 1)^j \in \mathbb{Q}$. -/
def christolRat (p j : ℕ) : ℚ := (christolPowerSum p j : ℚ) / (j.factorial : ℚ)

/-- Christol's $p$-th roots of unity factorial sum $\frac{1}{p}\sum_{\xi^p = 1} \frac{(\xi - 1)^j}
{j!} \in \mathbb{C}_p$. -/
noncomputable def christolCoeff (p : ℕ) [Fact p.Prime] (j : ℕ) : ℂ_[p] :=
  (p : ℂ_[p])⁻¹ * ∑ ξ ∈ rootsOfUnityP p, (ξ - 1) ^ j / (j.factorial : ℂ_[p])

/-- Christol's factorial coefficient mapped into any $\mathbb{Q}_p$-algebra $K$. -/
noncomputable def christolCoeffK (p : ℕ) [Fact p.Prime] (K : Type*) [Ring K] [Algebra ℚ_[p] K]
    (j : ℕ) : K := algebraMap ℚ_[p] K (christolRat p j : ℚ_[p])

/-- The average $\frac{1}{p}\sum_{\xi^p = 1} (\xi - 1)^j$ in $\mathbb{C}_p$ equals the integer
`christolPowerSum p j`. -/
theorem inv_natCast_mul_sum_rootsOfUnityP_sub_one_pow (p : ℕ) [Fact p.Prime] (j : ℕ) :
    (p : ℂ_[p])⁻¹ * ∑ ξ ∈ rootsOfUnityP p, (ξ - 1) ^ j = (christolPowerSum p j : ℂ_[p]) := by
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  simp_rw [show ∀ ξ : ℂ_[p], (ξ - 1) ^ j =
      ∑ k ∈ Finset.range (j + 1), ξ ^ k * ((-1 : ℂ_[p]) ^ (j - k) * (j.choose k : ℂ_[p])) from
    fun ξ ↦ by rw [sub_eq_add_neg, add_pow]; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _]
  rw [Finset.sum_comm, show (∑ k ∈ Finset.range (j + 1), ∑ ξ ∈ rootsOfUnityP p,
        ξ ^ k * ((-1 : ℂ_[p]) ^ (j - k) * (j.choose k : ℂ_[p]))) =
      ∑ k ∈ Finset.range (j + 1),
        (if p ∣ k then (p : ℂ_[p]) * ((-1 : ℂ_[p]) ^ (j - k) * (j.choose k : ℂ_[p])) else 0) from
    Finset.sum_congr rfl fun k _ ↦ by
      rw [← Finset.sum_mul, sum_rootsOfUnityP_pow]; split_ifs <;> simp,
    ← Finset.sum_filter, ← Finset.mul_sum, inv_mul_cancel_left₀ hp_ne, christolPowerSum]; simp

/-- `christolCoeff p j` equals the rational number `christolRat p j` cast to $\mathbb{C}_p$. -/
theorem christolCoeff_eq_ratCast (p : ℕ) [Fact p.Prime] (j : ℕ) :
    christolCoeff p j = (christolRat p j : ℂ_[p]) := by
  rw [christolCoeff, ← Finset.sum_div, ← mul_div_assoc,
    inv_natCast_mul_sum_rootsOfUnityP_sub_one_pow, christolRat]; push_cast; rfl

@[simp] theorem christolCoeffK_padicComplex (p : ℕ) [Fact p.Prime] (j : ℕ) :
    christolCoeffK p ℂ_[p] j = christolCoeff p j := by
  rw [christolCoeffK, christolCoeff_eq_ratCast, map_ratCast]

/-- Multiply `christolCoeffK p K j` by `j!` to recover `christolPowerSum p j`. -/
theorem christolCoeffK_mul_factorial (p : ℕ) [Fact p.Prime] (K : Type*) [Ring K] [Algebra ℚ_[p] K]
    (j : ℕ) : christolCoeffK p K j * (j.factorial : K) = (christolPowerSum p j : K) := by
  have hrat : christolRat p j * (j.factorial : ℚ) = (christolPowerSum p j : ℚ) :=
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr j.factorial_ne_zero)
  rw [christolCoeffK, ← map_natCast (algebraMap ℚ_[p] K) j.factorial, ← map_mul,
    show (christolRat p j : ℚ_[p]) * (j.factorial : ℚ_[p]) = (christolPowerSum p j : ℚ_[p]) by
      exact_mod_cast hrat, map_intCast]

@[simp] theorem christolCoeff_zero (p : ℕ) [Fact p.Prime] : christolCoeff p 0 = 1 := by
  have hflt : (Finset.range 1).filter (p ∣ ·) = {0} := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_one_iff, Finset.mem_singleton]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ dvd_zero p⟩⟩
  rw [christolCoeff_eq_ratCast, christolRat, christolPowerSum, hflt]; simp

/-- Every `christolCoeff p j` lies in the image of $\mathbb{Q} \to \mathbb{C}_p$. -/
theorem christolCoeff_mem_range_ratCast (p : ℕ) [Fact p.Prime] (j : ℕ) :
    christolCoeff p j ∈ Set.range (algebraMap ℚ ℂ_[p]) :=
  ⟨christolRat p j, by simpa using (christolCoeff_eq_ratCast p j).symm⟩

/-- Every `christolCoeff p j` belongs to the prime subfield $\mathbb{Q}_p = \bot \subseteq
\mathbb{C}_p$. -/
theorem christolCoeff_mem_bot (p : ℕ) [Fact p.Prime] (j : ℕ) :
    christolCoeff p j ∈ (⊥ : IntermediateField ℚ_[p] ℂ_[p]) :=
  IntermediateField.mem_bot.mpr ⟨(christolRat p j : ℚ_[p]), by
    rw [map_ratCast, christolCoeff_eq_ratCast]⟩

private lemma ofDigits_eq_zero_of_sum_eq_zero (p : ℕ) :
    ∀ l : List ℕ, l.sum = 0 → Nat.ofDigits p l = 0
  | [], _ => rfl
  | d :: tl, h0 => by
    rw [List.sum_cons, Nat.add_eq_zero_iff] at h0
    simp [Nat.ofDigits, h0.1, ofDigits_eq_zero_of_sum_eq_zero p tl h0.2]

private lemma sub_one_mul_padicValNat_factorial_lt {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    (p - 1) * padicValNat p j.factorial < j := by
  rw [Nat.padicValNat_def, Nat.Prime.sub_one_mul_multiplicity_factorial hp]
  refine Nat.sub_lt hj (Nat.pos_of_ne_zero fun h0 ↦ (Nat.ne_of_gt hj) ?_)
  rw [← Nat.ofDigits_digits p j]; exact ofDigits_eq_zero_of_sum_eq_zero p (p.digits j) h0

/-- Integrality bound $\Vert \mathrm{christolCoeff}(p, j) \Vert \le 1$ (equivalently,
$\mathrm{christolRat}(p, j) \in \mathbb{Z}_p$) for all $j \ge 0$. -/
theorem norm_christolCoeff_le_one (p : ℕ) [Fact p.Prime] (j : ℕ) : ‖christolCoeff p j‖ ≤ 1 := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < p := by positivity
  by_cases hj0 : j = 0; · subst hj0; simp
  let R_rat : ℚ := (p : ℚ) * christolRat p j
  have hR_eq : (R_rat : ℂ_[p]) = ∑ ξ ∈ rootsOfUnityP p, (ξ - 1) ^ j / (j.factorial : ℂ_[p]) := by
    have h1 := congrArg ((p : ℂ_[p]) * ·) (christolCoeff_eq_ratCast p j)
    dsimp [christolCoeff] at h1
    rw [mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr hp.ne_zero)] at h1; simpa [R_rat] using h1.symm
  have hterm_lt : ∀ ξ ∈ rootsOfUnityP p, ‖(ξ - 1) ^ j / (j.factorial : ℂ_[p])‖ < 1 := fun ξ hξ ↦ by
    by_cases hξ1 : ξ = 1; · simp [hξ1, zero_pow hj0]
    have hprim := isPrimitiveRoot_of_mem_rootsOfUnityP hξ hξ1
    have hfact_norm : ‖(j.factorial : ℂ_[p])‖ = ((p : ℝ)⁻¹) ^ padicValNat p j.factorial := by
      rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]) j.factorial, norm_algebraMap_padic_eq,
        Padic.norm_natCast_eq_zpow j.factorial_ne_zero, zpow_neg, zpow_natCast, inv_pow]
    have hlt_pow : (‖(ξ - 1) ^ j / (j.factorial : ℂ_[p])‖) ^ (p - 1) < 1 := by
      rw [norm_div, _root_.norm_pow, div_pow, pow_right_comm ‖ξ - 1‖ j (p - 1),
        hprim.norm_sub_one_pow_prime_sub_one, PadicComplex.norm_p, hfact_norm, ← pow_mul,
        mul_comm (padicValNat p j.factorial) (p - 1)]
      exact (div_lt_one (by positivity)).mpr (pow_lt_pow_right_of_lt_one₀ (by positivity)
        (inv_lt_one_of_one_lt₀ hp1) (sub_one_mul_padicValNat_factorial_lt hp
          (Nat.pos_of_ne_zero hj0)))
    by_contra! hge1; exact not_le_of_gt hlt_pow (one_le_pow₀ hge1)
  have hR_lt1 : ‖(R_rat : ℚ_[p])‖ < 1 := by
    rw [← norm_algebraMap_padic_eq (L := ℂ_[p]), map_ratCast, hR_eq]
    obtain ⟨b, hb, hbmax⟩ := (rootsOfUnityP p).exists_max_image
      (fun ξ ↦ ‖(ξ - 1) ^ j / (j.factorial : ℂ_[p])‖)
      (Finset.card_pos.mp (by rw [card_rootsOfUnityP]; exact hp.pos))
    exact (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (norm_nonneg _) hbmax).trans_lt (hterm_lt b hb)
  have hR_le_inv : ‖(R_rat : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    by_cases hR0 : (R_rat : ℚ_[p]) = 0; · rw [hR0, norm_zero]; positivity
    obtain ⟨k, hk⟩ := Padic.padicNormE.image hR0
    have hk' : ‖(R_rat : ℚ_[p])‖ = (p : ℝ) ^ (-k) := by rw [hk, Rat.cast_zpow, Rat.cast_natCast]
    rw [hk'] at hR_lt1 ⊢; rw [← zpow_zero (p : ℝ), zpow_lt_zpow_iff_right₀ hp1] at hR_lt1
    exact (zpow_le_zpow_right₀ hp1.le (by omega : -k ≤ (-1 : ℤ))).trans_eq (zpow_neg_one (p : ℝ))
  rw [christolCoeff_eq_ratCast, ← map_ratCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap_padic_eq,
    show (christolRat p j : ℚ_[p]) = (p : ℚ_[p])⁻¹ * (R_rat : ℚ_[p]) by
      dsimp [R_rat]; push_cast; rw [inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr hp.ne_zero)],
    norm_mul, norm_inv, norm_natCast_prime_eq_inv p, inv_inv]
  exact (mul_le_mul_of_nonneg_left hR_le_inv hp_pos.le).trans_eq (mul_inv_cancel₀ hp_pos.ne')

/-- Norm bound $\Vert \mathrm{christolCoeffK}(p, K, j) \Vert \le 1$ in any normed
$\mathbb{Q}_p$-algebra field $K$. -/
theorem norm_christolCoeffK_le_one (p : ℕ) [Fact p.Prime] (K : Type*) [NormedField K]
    [NormedAlgebra ℚ_[p] K] (j : ℕ) : ‖christolCoeffK p K j‖ ≤ 1 := by
  rw [christolCoeffK, norm_algebraMap_padic_eq, ← norm_algebraMap_padic_eq (L := ℂ_[p]),
    map_ratCast, ← christolCoeff_eq_ratCast]
  exact norm_christolCoeff_le_one p j

/-- Truncated nilpotent matrix exponential $\exp(N \log(1 + X)) = \sum_{r=0}^{n-1} \frac{1}{r!}
N^r (\log(1 + X))^r \in M_n(K\llbracket X \rrbracket)$. -/
noncomputable def expNilpotentLog {K : Type*} [CommRing K] [Algebra ℚ K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K⟦X⟧ :=
  Matrix.of fun i l ↦ ∑ r ∈ Finset.range n,
    PowerSeries.C (algebraMap ℚ K (r.factorial : ℚ)⁻¹ * (N ^ r) i l) * (PowerSeries.log K) ^ r

/-- Matrix falling factorial $\prod_{i=0}^{j-1} ((m - i) I_n + N) \in M_n(K)$. -/
@[expose] def nilpotentFallingFactorial {K : Type*} [Ring K] {n : ℕ} (N : Matrix (Fin n) (Fin n) K)
    (m : ℕ) : ℕ → Matrix (Fin n) (Fin n) K
  | 0 => 1
  | j + 1 => nilpotentFallingFactorial N m j *
      (((m : K) - (j : K)) • (1 : Matrix (Fin n) (Fin n) K) + N)

@[simp] theorem nilpotentFallingFactorial_zero {K : Type*} [Ring K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (m : ℕ) : nilpotentFallingFactorial N m 0 = 1 := rfl

@[simp] theorem nilpotentFallingFactorial_succ {K : Type*} [Ring K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (m j : ℕ) :
    nilpotentFallingFactorial N m (j + 1) =
      nilpotentFallingFactorial N m j *
        (((m : K) - (j : K)) • (1 : Matrix (Fin n) (Fin n) K) + N) := rfl

private lemma one_add_X_mul_derivative_log_pow {K : Type*} [Field K] [CharZero K] (r : ℕ) :
    (1 + PowerSeries.X : K⟦X⟧) * d⁄dX ((PowerSeries.log K) ^ (r + 1)) =
      ((r + 1 : ℕ) : K) • (PowerSeries.log K) ^ r := by
  rw [Derivation.leibniz_pow, Nat.add_sub_cancel, smul_eq_mul ((PowerSeries.log K) ^ r),
    mul_smul_comm, ← mul_assoc, mul_comm (1 + PowerSeries.X) ((PowerSeries.log K) ^ r), mul_assoc,
    mul_comm (1 + PowerSeries.X), PowerSeries.derivative_log_mul_one_add_X, mul_one,
    ← Nat.cast_smul_eq_nsmul K]

private lemma coeff_one_add_X_mul_derivative {R : Type*} [CommRing R] (f : R⟦X⟧) (j : ℕ) :
    PowerSeries.coeff j ((1 + PowerSeries.X) * d⁄dX f) =
      ((j + 1 : ℕ) : R) * PowerSeries.coeff (j + 1) f + (j : R) * PowerSeries.coeff j f := by
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative]
  rcases j with _ | k; · simp [mul_comm]
  rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

/-- When $N^n = 0$, the $j$-th coefficient of $(1 + X)^m \exp(N \log(1 + X))$ multiplied by $j!$
equals the matrix falling factorial `nilpotentFallingFactorial N m j`. -/
theorem factorial_smul_coeff_one_add_X_pow_smul_expNilpotentLog {K : Type*} [Field K] [CharZero K]
    {n : ℕ} {N : Matrix (Fin n) (Fin n) K} (hN : N ^ n = 0) (m j : ℕ) :
    (j.factorial : K) •
        (((1 + PowerSeries.X : K⟦X⟧) ^ m • expNilpotentLog N).map (PowerSeries.coeff j)) =
      nilpotentFallingFactorial N m j := by
  rcases n with _ | d; · exact Matrix.ext fun i ↦ Fin.elim0 i
  let E := expNilpotentLog N
  let F : Matrix (Fin (d + 1)) (Fin (d + 1)) K⟦X⟧ := (1 + PowerSeries.X : K⟦X⟧) ^ m • E
  have hE_deriv : (1 + PowerSeries.X : K⟦X⟧) • E.map d⁄dX = E * N.map PowerSeries.C := by
    refine Matrix.ext fun i l ↦ ?_
    simp only [E, expNilpotentLog, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
      smul_eq_mul, map_sum, Finset.mul_sum, Matrix.mul_apply]
    rw [Finset.sum_range_succ', show d⁄dX (PowerSeries.C (algebraMap ℚ K
      ((0 : ℕ).factorial : ℚ)⁻¹ * (N ^ 0) i l) * (PowerSeries.log K) ^ 0) = 0 by simp, mul_zero,
      add_zero]
    have hlhs : (∑ s ∈ Finset.range d, (1 + PowerSeries.X : K⟦X⟧) * d⁄dX (PowerSeries.C
          (algebraMap ℚ K ((s + 1).factorial : ℚ)⁻¹ * (N ^ (s + 1)) i l) *
            (PowerSeries.log K) ^ (s + 1))) =
        ∑ s ∈ Finset.range d, PowerSeries.C ((s.factorial : K)⁻¹ * (N ^ (s + 1)) i l) *
          (PowerSeries.log K) ^ s := Finset.sum_congr rfl fun s _ ↦ by
      have hfac : algebraMap ℚ K ((s + 1).factorial : ℚ)⁻¹ * ((s + 1 : ℕ) : K) =
          (s.factorial : K)⁻¹ := by
        have hsr : ((s + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero s)
        rw [show algebraMap ℚ K ((s + 1).factorial : ℚ)⁻¹ = ((s + 1).factorial : K)⁻¹ by simp,
          Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm (((s + 1 : ℕ) : K)⁻¹),
          inv_mul_cancel_right₀ hsr]
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
        smul_eq_mul, ← mul_assoc, mul_comm (1 + PowerSeries.X), mul_assoc,
        one_add_X_mul_derivative_log_pow, PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul,
        mul_right_comm _ ((N ^ (s + 1)) i l), hfac]
    have hrhs : (∑ k : Fin (d + 1), (∑ r ∈ Finset.range (d + 1), PowerSeries.C
          (algebraMap ℚ K (r.factorial : ℚ)⁻¹ * (N ^ r) i k) * (PowerSeries.log K) ^ r) *
          PowerSeries.C (N k l)) =
        ∑ r ∈ Finset.range (d + 1), PowerSeries.C ((r.factorial : K)⁻¹ * (N ^ (r + 1)) i l) *
          (PowerSeries.log K) ^ r := by
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hterm : ∀ k : Fin (d + 1), PowerSeries.C (algebraMap ℚ K (r.factorial : ℚ)⁻¹ *
            (N ^ r) i k) * (PowerSeries.log K) ^ r * PowerSeries.C (N k l) =
          PowerSeries.C ((r.factorial : K)⁻¹ * ((N ^ r) i k * N k l)) * (PowerSeries.log K) ^ r :=
        fun k ↦ by rw [mul_right_comm, ← map_mul]; simp [mul_assoc]
      simp_rw [hterm, ← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, ← Matrix.mul_apply, ← pow_succ]
    rw [hlhs, hrhs, Finset.sum_range_succ, hN, Matrix.zero_apply, mul_zero, map_zero, zero_mul,
      add_zero]
  have hF_deriv : (1 + PowerSeries.X : K⟦X⟧) • F.map d⁄dX =
      F * ((m : K) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) + N).map PowerSeries.C := by
    have hm_deriv : (1 + PowerSeries.X : K⟦X⟧) * d⁄dX ((1 + PowerSeries.X : K⟦X⟧) ^ m) =
        (m : K) • (1 + PowerSeries.X : K⟦X⟧) ^ m := by
      rcases m with _ | k; · simp
      rw [Derivation.leibniz_pow, Nat.add_sub_cancel, map_add, PowerSeries.derivative_one,
        PowerSeries.derivative_X, zero_add, smul_eq_mul, mul_one, mul_smul_comm, ← pow_succ',
        ← Nat.cast_smul_eq_nsmul K]
    refine Matrix.ext fun i l ↦ ?_
    have hE_il := congr_fun (congr_fun hE_deriv i) l
    simp only [F, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Derivation.leibniz] at hE_il ⊢
    rw [mul_add, mul_left_comm (1 + PowerSeries.X), hE_il, mul_left_comm (1 + PowerSeries.X),
      hm_deriv, PowerSeries.smul_eq_C_mul]
    simp only [Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, map_add,
      smul_eq_mul, map_mul, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [add_comm]; congr 1
    · rw [Finset.sum_eq_single l (fun k _ hkl ↦ by rw [Matrix.one_apply_ne hkl, map_zero]; ring)
        (by simp), Matrix.one_apply_eq, map_one, map_natCast PowerSeries.C m]; ring
    · exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hF0 : F.map (PowerSeries.coeff 0) = 1 := Matrix.ext fun i l ↦ by
    simp only [F, E, expNilpotentLog, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, map_pow, map_add, map_one,
      PowerSeries.constantCoeff_X, add_zero, one_pow, one_mul, map_sum,
      PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_log]
    rw [Finset.sum_eq_single 0 (fun r _ hr ↦ by rw [zero_pow hr, mul_zero]) (by simp)]; simp
  have hstep : ∀ k : ℕ, ((k + 1 : ℕ) : K) • F.map (PowerSeries.coeff (k + 1)) =
      F.map (PowerSeries.coeff k) * (((m : K) - (k : K)) • 1 + N) := fun k ↦ Matrix.ext fun i l ↦ by
    have hd := congrArg (PowerSeries.coeff k) (congr_fun (congr_fun hF_deriv i) l)
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      coeff_one_add_X_mul_derivative, Matrix.mul_apply, map_sum] at hd
    rw [show (∑ x : Fin (d + 1),
          PowerSeries.coeff k (F i x * PowerSeries.C (((m : K) • 1 + N) x l))) =
          (F.map (PowerSeries.coeff k) * ((m : K) • 1 + N)) i l by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun x _ ↦ by
          rw [Matrix.map_apply, mul_comm (F i x), PowerSeries.coeff_C_mul, mul_comm],
      show (k : K) * PowerSeries.coeff k (F i l) =
          (F.map (PowerSeries.coeff k) *
            ((k : K) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K))) i l by
        rw [Matrix.mul_apply, Finset.sum_eq_single l
          (fun x _ hxl ↦ by rw [Matrix.smul_apply, Matrix.one_apply_ne hxl]; simp) (by simp)]
        simp [mul_comm]] at hd
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [eq_sub_of_add_eq hd, ← Matrix.sub_apply, ← mul_sub,
      show ((m : K) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) + N) -
          (k : K) • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) = ((m : K) - (k : K)) • 1 + N from
        Matrix.ext fun _ _ ↦ by simp [sub_smul]; abel]
  change (j.factorial : K) • F.map (PowerSeries.coeff j) = nilpotentFallingFactorial N m j
  induction j with
  | zero => rw [Nat.factorial_zero, Nat.cast_one, one_smul, hF0, nilpotentFallingFactorial_zero]
  | succ k ih => rw [nilpotentFallingFactorial_succ, ← ih, smul_mul_assoc, Nat.factorial_succ,
      Nat.cast_mul, mul_comm ((k + 1 : ℕ) : K), mul_smul, hstep k]

private lemma subst_one_add_X_pow_sub_one_log (p : ℕ) [Fact p.Prime] :
    (PowerSeries.log ℂ_[p]).subst ((1 + PowerSeries.X : ℂ_[p]⟦X⟧) ^ p - 1) =
      (p : ℂ_[p]) • PowerSeries.log ℂ_[p] := by
  have hp : p.Prime := Fact.out
  let a : ℂ_[p]⟦X⟧ := (1 + PowerSeries.X) ^ p - 1
  have ha0 : PowerSeries.constantCoeff a = 0 := by simp [a]
  have ha_sub : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero' ha0
  let H : ℂ_[p]⟦X⟧ := (PowerSeries.log ℂ_[p]).subst a
  have hderiv_a : d⁄dX a = (p : ℂ_[p]) • (1 + PowerSeries.X) ^ (p - 1) := by
    dsimp [a]; rw [map_sub, PowerSeries.derivative_one, sub_zero, Derivation.leibniz_pow, map_add,
      PowerSeries.derivative_one, PowerSeries.derivative_X, zero_add, smul_eq_mul, mul_one,
      ← Nat.cast_smul_eq_nsmul ℂ_[p]]
  have hderiv_H : d⁄dX H * (1 + PowerSeries.X) = (p : ℂ_[p]) • 1 := by
    dsimp [H]; rw [PowerSeries.derivative_subst ha_sub, hderiv_a, mul_smul_comm, smul_mul_assoc,
      mul_assoc, ← pow_succ, Nat.sub_add_cancel hp.one_le, ← PowerSeries.coe_substAlgHom ha_sub,
      show (1 + PowerSeries.X : ℂ_[p]⟦X⟧) ^ p =
          PowerSeries.substAlgHom ha_sub (1 + PowerSeries.X : ℂ_[p]⟦X⟧) by
        rw [map_add, map_one, PowerSeries.substAlgHom_X]; simp [a],
      ← map_mul, PowerSeries.derivative_log_mul_one_add_X, map_one]
  have hderiv_rhs : d⁄dX ((p : ℂ_[p]) • PowerSeries.log ℂ_[p]) * (1 + PowerSeries.X) =
      (p : ℂ_[p]) • 1 := by
    rw [Derivation.map_smul, smul_mul_assoc, PowerSeries.derivative_log_mul_one_add_X]
  have hu : IsUnit (1 + PowerSeries.X : ℂ_[p]⟦X⟧) :=
    PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  have hderiv_zero : d⁄dX (H - (p : ℂ_[p]) • PowerSeries.log ℂ_[p]) = 0 :=
    hu.mul_left_eq_zero.mp (by rw [map_sub, sub_mul, hderiv_H, hderiv_rhs, sub_self])
  have hconst_zero : PowerSeries.constantCoeff (H - (p : ℂ_[p]) • PowerSeries.log ℂ_[p]) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_smul, PowerSeries.constantCoeff_log, smul_zero,
      sub_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_subst' ha_sub]
    refine finsum_eq_zero_of_forall_eq_zero fun d ↦ ?_
    rcases d with _ | d; · simp
    rw [show PowerSeries.coeff 0 (a ^ (d + 1)) = 0 by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ha0, zero_pow (Nat.succ_ne_zero d)],
      smul_zero]
  refine sub_eq_zero.mp (PowerSeries.ext fun k ↦ ?_)
  rcases k with _ | m; · simpa using hconst_zero
  have hm := congrArg (PowerSeries.coeff m) hderiv_zero
  rw [PowerSeries.coeff_derivative, map_zero] at hm
  exact (mul_eq_zero.mp hm).resolve_right (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m))

private lemma coeff_pow_eq_zero_of_constantCoeff_zero {R : Type*} [CommRing R] {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) :
    ∀ {n m : ℕ}, m < n → PowerSeries.coeff m (f ^ n) = 0
  | 0, _, hm => absurd hm (Nat.not_lt_zero _)
  | n + 1, m, hm => by
    rw [pow_succ, PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    have hpq_eq := Finset.mem_antidiagonal.mp hpq
    by_cases hq0 : pq.2 = 0
    · rw [hq0, PowerSeries.coeff_zero_eq_constantCoeff, hf, mul_zero]
    · rw [coeff_pow_eq_zero_of_constantCoeff_zero hf (by omega : pq.1 < n), zero_mul]

private lemma evalAt_log_sub_one_eq_zero_of_mem_rootsOfUnityP (p : ℕ) [Fact p.Prime] {ξ : ℂ_[p]}
    (hξ : ξ ∈ rootsOfUnityP p) : (PowerSeries.log ℂ_[p]).evalAt (ξ - 1) = 0 := by
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  by_cases hξ1 : ξ = 1
  · subst hξ1; rw [sub_self, PowerSeries.evalAt_at_zero, PowerSeries.constantCoeff_log, map_zero]
  have hb : ‖ξ - 1‖ < (1 : ℝ) :=
    (isPrimitiveRoot_of_mem_rootsOfUnityP hξ hξ1).norm_sub_one_padicComplex_lt_one
  have _ : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let g_poly : ℂ_[p][X] := (1 + Polynomial.X) ^ p - 1
  let g : PowerSeries.OnOpenDisc.subring ℂ_[p] 1 := PowerSeries.OnOpenDisc.polynomialHom g_poly
  have hg_coe : (g : ℂ_[p]⟦X⟧) = (1 + PowerSeries.X : ℂ_[p]⟦X⟧) ^ p - 1 := by simp [g, g_poly]
  have hg_norm : ∀ s : Set.Ioo (0 : ℝ) 1,
      let _ : Fact (0 < (s : ℝ)) := ⟨s.2.1⟩
      ‖TauCeti.PowerSeries.OnOpenDisc.restrict s g‖ < (1 : ℝ) := fun s ↦ by
    let _ : Fact (0 < (s : ℝ)) := ⟨s.2.1⟩
    have hs_pos : 0 < (s : ℝ) := s.2.1
    refine lt_of_le_of_lt (b := (s : ℝ)) (TauCeti.PowerSeries.norm_le_iff.mpr fun n ↦ ?_) s.2.2
    rw [TauCeti.PowerSeries.OnOpenDisc.coe_restrict, hg_coe]
    rcases n with _ | k; · simp [hs_pos.le]
    have hc : PowerSeries.coeff (k + 1) ((1 + PowerSeries.X : ℂ_[p]⟦X⟧) ^ p - 1) =
        (p.choose (k + 1) : ℂ_[p]) := by
      rw [map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr fun h ↦ False.elim
        (Nat.succ_ne_zero k h), sub_zero, add_comm (1 : ℂ_[p]⟦X⟧), add_pow, map_sum]
      simp_rw [one_pow, mul_one, ← map_natCast PowerSeries.C (p.choose _),
        mul_comm _ (PowerSeries.C _), PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_range]
      split_ifs with hlt; · rfl
      symm; exact mod_cast Nat.choose_eq_zero_of_lt (by omega)
    rw [hc]
    exact (mul_le_mul (IsUltrametricDist.norm_natCast_le_one (R := ℂ_[p]) _)
      (pow_le_pow_of_le_one hs_pos.le s.2.2.le (by omega : 1 ≤ k + 1))
      (pow_nonneg hs_pos.le _) zero_le_one).trans_eq (by simp)
  let L : PowerSeries.OnOpenDisc.subring ℂ_[p] 1 :=
    ⟨PowerSeries.log ℂ_[p], PowerSeries.OnOpenDisc.mem_subring.mpr PowerSeries.onOpenDisc_log⟩
  have heval := TauCeti.PowerSeries.OnOpenDisc.evalAt_analyticSubst g hg_norm hb L
  have hg_at_xi : (g : ℂ_[p]⟦X⟧).evalAt (ξ - 1) = 0 := by
    change (PowerSeries.OnOpenDisc.polynomialHom g_poly : ℂ_[p]⟦X⟧).evalAt (ξ - 1) = 0
    rw [PowerSeries.OnOpenDisc.coe_polynomialHom, PowerSeries.evalAt_coe]
    simp [g_poly, add_sub_cancel, mem_rootsOfUnityP_iff.mp hξ]
  rw [hg_at_xi, PowerSeries.evalAt_at_zero, show (L : ℂ_[p]⟦X⟧) = PowerSeries.log ℂ_[p] from rfl,
    PowerSeries.constantCoeff_log, map_zero] at heval
  have hsubst_eq : (TauCeti.PowerSeries.OnOpenDisc.analyticSubst g hg_norm L : ℂ_[p]⟦X⟧) =
      (p : ℂ_[p]) • PowerSeries.log ℂ_[p] := by
    rw [← subst_one_add_X_pow_sub_one_log p, ← hg_coe]
    have ha0 : PowerSeries.constantCoeff (g : ℂ_[p]⟦X⟧) = 0 := by rw [hg_coe]; simp
    have ha_sub := PowerSeries.HasSubst.of_constantCoeff_zero' ha0
    ext m; rw [TauCeti.PowerSeries.OnOpenDisc.coeff_analyticSubst, PowerSeries.coeff_subst' ha_sub]
    have hvan : ∀ n > m,
        PowerSeries.coeff n (L : ℂ_[p]⟦X⟧) * PowerSeries.coeff m ((g : ℂ_[p]⟦X⟧) ^ n) = 0 :=
      fun n hnm ↦ by rw [coeff_pow_eq_zero_of_constantCoeff_zero ha0 hnm, mul_zero]
    have h1 : (∑' n : ℕ, PowerSeries.coeff n (L : ℂ_[p]⟦X⟧) *
          PowerSeries.coeff m ((g : ℂ_[p]⟦X⟧) ^ n)) =
        ∑ n ∈ Finset.range (m + 1), PowerSeries.coeff n (L : ℂ_[p]⟦X⟧) *
          PowerSeries.coeff m ((g : ℂ_[p]⟦X⟧) ^ n) :=
      (hasSum_sum_of_ne_finset_zero fun n hn ↦
        hvan n (by simp only [Finset.mem_range] at hn; omega)).tsum_eq
    have h2 : (∑ᶠ d : ℕ, PowerSeries.coeff d (PowerSeries.log ℂ_[p]) •
          PowerSeries.coeff m ((g : ℂ_[p]⟦X⟧) ^ d)) =
        ∑ d ∈ Finset.range (m + 1), PowerSeries.coeff d (PowerSeries.log ℂ_[p]) •
          PowerSeries.coeff m ((g : ℂ_[p]⟦X⟧) ^ d) :=
      finsum_eq_sum_of_support_subset _ fun n hn ↦ by
        by_contra hnot
        refine Function.mem_support.mp hn ?_
        rw [smul_eq_mul]; exact hvan n (Nat.lt_of_not_ge fun hle ↦
          hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
    rw [h1, h2]; exact Finset.sum_congr rfl fun n _ ↦ by simp [L, smul_eq_mul]
  rw [hsubst_eq, PowerSeries.OnOpenDisc.evalAt_smul PowerSeries.onOpenDisc_log (p : ℂ_[p]) hb,
    smul_eq_mul] at heval
  exact (mul_eq_zero.mp heval).resolve_left hp_ne

private lemma hasSum_christolPowerSum_coeff_log_pow_padic (p : ℕ) [Fact p.Prime] (m r : ℕ) :
    HasSum (fun j : ℕ ↦ (christolPowerSum p j : ℚ_[p]) *
        PowerSeries.coeff j ((1 + PowerSeries.X : ℚ_[p]⟦X⟧) ^ m * (PowerSeries.log ℚ_[p]) ^ r))
      (if r = 0 then (if p ∣ m then 1 else 0) else 0) := by
  have hp_ne : (p : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  let fQ : ℚ_[p]⟦X⟧ := (1 + PowerSeries.X : ℚ_[p]⟦X⟧) ^ m * (PowerSeries.log ℚ_[p]) ^ r
  let fC : ℂ_[p]⟦X⟧ := (1 + PowerSeries.X : ℂ_[p]⟦X⟧) ^ m * (PowerSeries.log ℂ_[p]) ^ r
  have hfC_disc : fC.OnOpenDisc 1 :=
    ((PowerSeries.onOpenDisc_one.add PowerSeries.onOpenDisc_X).pow m).mul
      (PowerSeries.onOpenDisc_log.pow r)
  have hf_coeff : ∀ j : ℕ, algebraMap ℚ_[p] ℂ_[p] (PowerSeries.coeff j fQ) =
      PowerSeries.coeff j fC := fun j ↦ by
    rw [← show PowerSeries.map (algebraMap ℚ_[p] ℂ_[p]) fQ = fC by
      simp [fQ, fC, PowerSeries.map_log], PowerSeries.coeff_map]
  have hsum_xi : ∀ ξ ∈ rootsOfUnityP p, HasSum (fun j : ℕ ↦ PowerSeries.coeff j fC * (ξ - 1) ^ j)
      (if r = 0 then ξ ^ m else 0) := fun ξ hξ ↦ by
    have hb : ‖ξ - 1‖ < 1 := by
      by_cases hξ1 : ξ = 1; · simp [hξ1]
      exact (isPrimitiveRoot_of_mem_rootsOfUnityP hξ hξ1).norm_sub_one_padicComplex_lt_one
    let u1 : PowerSeries.OnOpenDisc.subring ℂ_[p] 1 := ⟨1 + PowerSeries.X,
      PowerSeries.OnOpenDisc.mem_subring.mpr (PowerSeries.onOpenDisc_one.add
        PowerSeries.onOpenDisc_X)⟩
    let u2 : PowerSeries.OnOpenDisc.subring ℂ_[p] 1 := ⟨PowerSeries.log ℂ_[p],
      PowerSeries.OnOpenDisc.mem_subring.mpr PowerSeries.onOpenDisc_log⟩
    have heval_eq : fC.evalAt (ξ - 1) = if r = 0 then ξ ^ m else 0 := by
      have hu_coe : ((u1 ^ m * u2 ^ r : PowerSeries.OnOpenDisc.subring ℂ_[p] 1) : ℂ_[p]⟦X⟧) = fC :=
        rfl
      rw [← hu_coe, (PowerSeries.OnOpenDisc.evalAtHom_apply (R := ℂ_[p]) hb (u1 ^ m * u2 ^ r)).symm,
        map_mul, map_pow, map_pow, PowerSeries.OnOpenDisc.evalAtHom_apply,
        PowerSeries.OnOpenDisc.evalAtHom_apply, show (u1 : ℂ_[p]⟦X⟧).evalAt (ξ - 1) = ξ by
          change ((1 + PowerSeries.X : ℂ_[p]⟦X⟧).evalAt (ξ - 1)) = ξ
          rw [show (1 + PowerSeries.X : ℂ_[p]⟦X⟧) = ((1 + Polynomial.X : ℂ_[p][X]) : ℂ_[p]⟦X⟧) by
            simp, PowerSeries.evalAt_coe]; simp,
        show (u2 : ℂ_[p]⟦X⟧).evalAt (ξ - 1) = 0 from
          evalAt_log_sub_one_eq_zero_of_mem_rootsOfUnityP p hξ]
      rcases r with _ | r <;> simp [zero_pow]
    simpa only [smul_eq_mul, heval_eq] using hfC_disc.hasSum_evalAt hb
  have havg := (hasSum_sum hsum_xi).mul_left (p : ℂ_[p])⁻¹
  have hterm_eq : ∀ j : ℕ, (p : ℂ_[p])⁻¹ *
        (∑ ξ ∈ rootsOfUnityP p, PowerSeries.coeff j fC * (ξ - 1) ^ j) =
      algebraMap ℚ_[p] ℂ_[p] ((christolPowerSum p j : ℚ_[p]) * PowerSeries.coeff j fQ) := fun j ↦ by
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm (p : ℂ_[p])⁻¹, mul_assoc,
      inv_natCast_mul_sum_rootsOfUnityP_sub_one_pow, RingHom.map_mul, map_intCast, hf_coeff j,
      mul_comm]
  have hlim_eq : (p : ℂ_[p])⁻¹ * (∑ ξ ∈ rootsOfUnityP p, if r = 0 then ξ ^ m else 0) =
      algebraMap ℚ_[p] ℂ_[p] (if r = 0 then (if p ∣ m then 1 else 0) else 0) := by
    rcases r with _ | r
    · simp only [↓reduceIte, sum_rootsOfUnityP_pow]; split_ifs <;> simp [inv_mul_cancel₀ hp_ne]
    · simp
  rw [funext hterm_eq, hlim_eq] at havg
  have hiso : Isometry (algebraMap ℚ_[p] ℂ_[p]) :=
    Isometry.of_dist_eq fun x y ↦ by simp only [dist_eq_norm, ← map_sub, norm_algebraMap_padic_eq]
  change HasSum (fun j : ℕ ↦ (christolPowerSum p j : ℚ_[p]) * PowerSeries.coeff j fQ) _
  rw [HasSum, SummationFilter.unconditional_filter] at havg ⊢
  refine hiso.isUniformInducing.isInducing.tendsto_nhds_iff.mpr ?_
  simpa only [Function.comp_def, map_sum] using havg

private lemma hasSum_christolPowerSum_smul_coeff_expNilpotentLog (p : ℕ) [Fact p.Prime]
    {K : Type*} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (m : ℕ) :
    HasSum (fun j : ℕ ↦ (christolPowerSum p j : K) •
        (((1 + PowerSeries.X : K⟦X⟧) ^ m • expNilpotentLog N).map (PowerSeries.coeff j)))
      (if p ∣ m then 1 else 0) := by
  have hcont : Continuous (algebraMap ℚ_[p] K) := (Isometry.of_dist_eq fun x y ↦ by
    simp only [dist_eq_norm, ← map_sub, norm_algebraMap_padic_eq]).continuous
  have hentry : ∀ i l : Fin n, HasSum (fun j : ℕ ↦ ((christolPowerSum p j : K) •
        (((1 + PowerSeries.X : K⟦X⟧) ^ m • expNilpotentLog N).map (PowerSeries.coeff j))) i l)
      ((if p ∣ m then (1 : Matrix (Fin n) (Fin n) K) else 0) i l) := fun i l ↦ by
    rcases n with _ | d; · exact Fin.elim0 i
    have hterm_eq : (fun j : ℕ ↦ ((christolPowerSum p j : K) •
        (((1 + PowerSeries.X : K⟦X⟧) ^ m • expNilpotentLog N).map (PowerSeries.coeff j))) i l) =
        fun j : ℕ ↦ ∑ r ∈ Finset.range (d + 1), (algebraMap ℚ K (r.factorial : ℚ)⁻¹ * (N ^ r) i l) *
          algebraMap ℚ_[p] K ((christolPowerSum p j : ℚ_[p]) * PowerSeries.coeff j
            ((1 + PowerSeries.X : ℚ_[p]⟦X⟧) ^ m * (PowerSeries.log ℚ_[p]) ^ r)) := funext fun j ↦ by
      rw [Matrix.smul_apply, Matrix.map_apply, expNilpotentLog, Matrix.smul_apply, Matrix.of_apply,
        smul_eq_mul, smul_eq_mul, Finset.mul_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have hmap : PowerSeries.coeff j ((1 + PowerSeries.X : K⟦X⟧) ^ m * (PowerSeries.log K) ^ r) =
          algebraMap ℚ_[p] K (PowerSeries.coeff j
            ((1 + PowerSeries.X : ℚ_[p]⟦X⟧) ^ m * (PowerSeries.log ℚ_[p]) ^ r)) := by
        rw [← PowerSeries.coeff_map, show PowerSeries.map (algebraMap ℚ_[p] K)
          ((1 + PowerSeries.X : ℚ_[p]⟦X⟧) ^ m * (PowerSeries.log ℚ_[p]) ^ r) =
          (1 + PowerSeries.X : K⟦X⟧) ^ m * (PowerSeries.log K) ^ r by simp [PowerSeries.map_log]]
      rw [← mul_assoc ((1 + PowerSeries.X : K⟦X⟧) ^ m),
        mul_comm ((1 + PowerSeries.X : K⟦X⟧) ^ m) (PowerSeries.C _), mul_assoc,
        PowerSeries.coeff_C_mul, hmap, RingHom.map_mul, map_intCast]; ring
    rw [hterm_eq]
    have hsum_r := hasSum_sum (s := Finset.range (d + 1)) fun r _ ↦
      ((hasSum_christolPowerSum_coeff_log_pow_padic p m r).map (algebraMap ℚ_[p] K) hcont).mul_left
        (algebraMap ℚ K (r.factorial : ℚ)⁻¹ * (N ^ r) i l)
    have hval : (∑ r ∈ Finset.range (d + 1), (algebraMap ℚ K (r.factorial : ℚ)⁻¹ * (N ^ r) i l) *
          algebraMap ℚ_[p] K (if r = 0 then (if p ∣ m then 1 else 0) else 0)) =
        (if p ∣ m then (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) K) else 0) i l := by
      rw [Finset.sum_eq_single 0 (fun r _ hr ↦ by simp [hr]) (by simp)]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, map_one, pow_zero, one_mul, ↓reduceIte]
      split_ifs <;> simp
    exact hval ▸ hsum_r
  have hpi := Pi.hasSum.mpr fun i : Fin n ↦ Pi.hasSum.mpr fun l : Fin n ↦ hentry i l
  exact hpi.map ({ toFun := Matrix.of, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
    (Fin n → Fin n → K) →+ Matrix (Fin n) (Fin n) K) (Continuous.matrixOf continuous_id)

/-- Summability of Christol's nilpotent-logarithm power-series coefficient series over any normed
$\mathbb{Q}_p$-algebra field $K$. -/
theorem summable_christolPowerSum_smul_coeff_expNilpotentLog (p : ℕ) [Fact p.Prime]
    {K : Type*} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (m : ℕ) :
    Summable fun j : ℕ ↦ (christolPowerSum p j : K) •
      (((1 + PowerSeries.X : K⟦X⟧) ^ m • expNilpotentLog N).map (PowerSeries.coeff j)) :=
  (hasSum_christolPowerSum_smul_coeff_expNilpotentLog p N m).summable

/-- Christol's nilpotent-logarithm identity (power-series coefficient form):
$\sum_{j \ge 0} \mathrm{christolPowerSum}(p, j) \, \mathrm{coeff}_j((1 + X)^m \exp(N \log(1 + X)))
= I_n$ if $p \mid m$ and $0$ otherwise. -/
theorem tsum_christolPowerSum_smul_coeff_expNilpotentLog (p : ℕ) [Fact p.Prime]
    {K : Type*} [NormedField K] [CharZero K] [NormedAlgebra ℚ_[p] K] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) K) (m : ℕ) :
    (∑' j : ℕ, (christolPowerSum p j : K) •
      (((1 + PowerSeries.X : K⟦X⟧) ^ m • expNilpotentLog N).map (PowerSeries.coeff j))) =
      if p ∣ m then 1 else 0 :=
  (hasSum_christolPowerSum_smul_coeff_expNilpotentLog p N m).tsum_eq

private lemma hasSum_christolCoeffK_smul_nilpotentFallingFactorial (p : ℕ) [Fact p.Prime]
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : N ^ n = 0) (m : ℕ) :
    HasSum (fun j : ℕ ↦ christolCoeffK p K j • nilpotentFallingFactorial N m j)
      (if p ∣ m then 1 else 0) := by
  have _ : CharZero K := (RingHom.charZero_iff (algebraMap ℚ_[p] K).injective).mp inferInstance
  have heq : (fun j : ℕ ↦ christolCoeffK p K j • nilpotentFallingFactorial N m j) =
      fun j : ℕ ↦ (christolPowerSum p j : K) •
        (((1 + PowerSeries.X : K⟦X⟧) ^ m • expNilpotentLog N).map (PowerSeries.coeff j)) :=
    funext fun j ↦ by rw [← factorial_smul_coeff_one_add_X_pow_smul_expNilpotentLog hN m j,
      smul_smul, christolCoeffK_mul_factorial]
  exact heq ▸ hasSum_christolPowerSum_smul_coeff_expNilpotentLog p N m

/-- Summability of Christol's falling-factorial matrix series when $N^n = 0$. -/
theorem summable_christolCoeffK_smul_nilpotentFallingFactorial (p : ℕ) [Fact p.Prime]
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : N ^ n = 0) (m : ℕ) :
    Summable fun j : ℕ ↦ christolCoeffK p K j • nilpotentFallingFactorial N m j :=
  (hasSum_christolCoeffK_smul_nilpotentFallingFactorial p hN m).summable

/-- Christol's nilpotent-logarithm vanishing identity (falling-factorial form): when $N^n = 0$,
$\sum_{j \ge 0} \mathrm{christolCoeffK}(p, K, j) \prod_{i=0}^{j-1} ((m - i) I_n + N) = I_n$ if
$p \mid m$ and $0$ otherwise. -/
theorem tsum_christolCoeffK_smul_nilpotentFallingFactorial (p : ℕ) [Fact p.Prime]
    {K : Type*} [NormedField K] [NormedAlgebra ℚ_[p] K] {n : ℕ}
    {N : Matrix (Fin n) (Fin n) K} (hN : N ^ n = 0) (m : ℕ) :
    (∑' j : ℕ, christolCoeffK p K j • nilpotentFallingFactorial N m j) =
      if p ∣ m then 1 else 0 :=
  (hasSum_christolCoeffK_smul_nilpotentFallingFactorial p hN m).tsum_eq

end Papers.arxiv_2502_00768
