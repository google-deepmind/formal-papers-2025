module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, Luca Sabatini,
   "Probabilistic construction of some extremal p-groups", arXiv:2502.05821,
   https://arxiv.org/abs/2502.05821, DOI: https://doi.org/10.1016/j.jalgebra.2025.06.013.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05821.ExteriorIsotropy
public import Papers.arxiv_2502_05821.PoissonBounds
public import Papers.arxiv_2502_05821.SectionFourBounds
public import Papers.arxiv_2502_05821.BonferroniBounds
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import PaperLib.Probability.Distributions.PoissonFactorialLimit
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Random Alternating Bilinear Maps and Extremal Subspace Non-Existence

Formalizes Section 4 (`main.tex`, `arXiv:2502.05821v2`, ll. 446–740)
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- uniform probability measure on $\mathrm{Alt}(\mathbb{F}_p^n, \mathbb{F}_p^m)$, cardinality
  $p^{\binom{n}{2}m}$, and subspace-vanishing / image-containment probabilities;
- Proposition 4.1 (`\label{prop:alt-1}`): tail decay of $N_{\ge 4}$, $\mathrm{Poisson}(\lambda_p)$
  limit in distribution of $N_3$, $K = 3$ and $K = 9$ Bonferroni bounds, and avoidance limit
  $e^{-\lambda_p}$;
- Proposition 4.4 (`\label{prop:alt-2}`): bad-subspace characterization, positive avoidance
  probability for all odd primes $p$ and all $n \ge 2$, and convergence to $1$.
-/

@[expose] public section

namespace Papers.arxiv_2502_05821

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Nat ProbabilityTheory Topology

section ScopedInstances

/-- Discrete measurable space on alternating bilinear maps over `ZMod p`. -/
scoped instance instMeasurableSpaceAltSubmodule {p n m : ℕ} :
    MeasurableSpace (LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)) :=
  ⊤

/-- Singleton sets are measurable in the discrete measurable space on alternating bilinear maps. -/
scoped instance instMeasurableSingletonClassAltSubmodule {p n m : ℕ} :
    MeasurableSingletonClass
      (LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)) :=
  ⟨fun _ ↦ trivial⟩

/-- Every element of `Nat.Primes` is prime. -/
scoped instance instFactPrimeNatPrimes (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- Linear order on `Nat.Primes` inherited from `ℕ`. -/
scoped instance instLinearOrderNatPrimes : LinearOrder Nat.Primes := Subtype.instLinearOrder _

/-- Coercion from `Nat.Primes` to `ℕ` tends to `atTop`. -/
theorem tendsto_coe_natPrimes_atTop : Tendsto (fun p : Nat.Primes ↦ (p : ℕ)) atTop atTop := by
  rw [tendsto_atTop_atTop]
  exact fun b ↦
    let ⟨q, hqb, hqp⟩ := Nat.exists_infinite_primes b; ⟨⟨q, hqp⟩, fun _ hp ↦ hqb.trans hp⟩

end ScopedInstances

section UniformAltMeasure

private abbrev AltMod (p n m : ℕ) :=
  LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)

private lemma finite_altMod (p n m : ℕ) [Fact p.Prime] : Finite (AltMod p n m) :=
  Module.finite_of_finite (ZMod p)

private lemma natCard_eq_pow_finrank_zmod (p : ℕ) [Fact p.Prime] (M : Type*)
    [AddCommGroup M] [Module (ZMod p) M] [FiniteDimensional (ZMod p) M] :
    Nat.card M = p ^ Module.finrank (ZMod p) M := by
  have : Finite M := Module.finite_of_finite (ZMod p)
  let b := Module.Free.chooseBasis (ZMod p) M
  have : Finite (Module.Free.ChooseBasisIndex (ZMod p) M) := Finite.of_injective b b.injective
  rw [Nat.card_congr (b.repr.toEquiv.trans Finsupp.equivFunOnFinite), Nat.card_pi,
    Finset.prod_const, Finset.card_univ, Nat.card_eq_fintype_card, ZMod.card,
    Module.finrank_eq_card_basis b]

/-- Uniform probability measure on $\mathrm{Alt}(\mathbb{F}_p^n, \mathbb{F}_p^m)$. -/
noncomputable def uniformAltBilinMeasure (p n m : ℕ) [Fact p.Prime] :
    Measure (LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)) := by
  have : Finite (LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)) :=
    Module.finite_of_finite (ZMod p)
  let : Fintype (LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)) :=
    Fintype.ofFinite _
  refine (PMF.ofFintype (fun _ ↦
    (Fintype.card (LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)) :
      ℝ≥0∞)⁻¹) ?_).toMeasure
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]

/-- `uniformAltBilinMeasure p n m` is a probability measure. -/
instance isProbabilityMeasure_uniformAltBilinMeasure (p n m : ℕ) [Fact p.Prime] :
    IsProbabilityMeasure (uniformAltBilinMeasure p n m) := by
  dsimp only [uniformAltBilinMeasure]; infer_instance

private lemma altMeasure_union_le (p n m : ℕ) [Fact p.Prime] (s t : Set (AltMod p n m)) :
    (uniformAltBilinMeasure p n m).real (s ∪ t) ≤
      (uniformAltBilinMeasure p n m).real s + (uniformAltBilinMeasure p n m).real t :=
  measureReal_union_le s t

private lemma altMeasure_biUnion_finset_le {ι : Type*} (p n m : ℕ) [Fact p.Prime] (s : Finset ι)
    (f : ι → Set (AltMod p n m)) :
    (uniformAltBilinMeasure p n m).real (⋃ i ∈ s, f i) ≤
      ∑ i ∈ s, (uniformAltBilinMeasure p n m).real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (altMeasure_union_le p n m _ _).trans (add_le_add_right ih _)

private lemma altMeasure_compl_eq_one_sub (p n m : ℕ) [Fact p.Prime] (s : Set (AltMod p n m)) :
    (uniformAltBilinMeasure p n m).real sᶜ = 1 - (uniformAltBilinMeasure p n m).real s := by
  have hadd :=
    measureReal_add_measureReal_compl (μ := uniformAltBilinMeasure p n m) (s := s) trivial
  rw [probReal_univ] at hadd; linarith

private lemma uniformAltBilinMeasure_real_eq_div_natCard (p n m : ℕ) [Fact p.Prime]
    (s : Set (AltMod p n m)) :
    (uniformAltBilinMeasure p n m).real s = (Nat.card s : ℝ) / (Nat.card (AltMod p n m) : ℝ) := by
  classical
  have : Finite (AltMod p n m) := finite_altMod p n m
  let : Fintype (AltMod p n m) := Fintype.ofFinite _
  have hpmf : ∑ _ : AltMod p n m, (Fintype.card (AltMod p n m) : ℝ≥0∞)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)]
  dsimp only [uniformAltBilinMeasure]
  rw [Measure.real, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ (s := s) trivial,
    PMF.toOuterMeasure_apply]
  have hfn : (∑' x : AltMod p n m, s.indicator
      (PMF.ofFintype (fun _ ↦ (Fintype.card (AltMod p n m) : ℝ≥0∞)⁻¹) hpmf) x) =
      ∑ x ∈ Finset.univ.filter (· ∈ s), (Nat.card (AltMod p n m) : ℝ≥0∞)⁻¹ := by
    simp only [tsum_fintype, Set.indicator, ← Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [PMF.ofFintype_apply, Nat.card_eq_fintype_card]
  rw [hfn, Finset.sum_const, nsmul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv, Nat.card_eq_fintype_card (α := s),
    Fintype.card_subtype]

/-- Cardinality $|\mathrm{Alt}(\mathbb{F}_p^n, \mathbb{F}_p^m)| = p^{\binom{n}{2} m}$. -/
theorem natCard_altSubmodule_eq (p n m : ℕ) [Fact p.Prime] :
    Nat.card (LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)) =
      p ^ (n.choose 2 * m) := by
  have : FiniteDimensional (ZMod p) (⋀[ZMod p]^2 (Fin n → ZMod p)) := inferInstance
  have : FiniteDimensional (ZMod p) ((⋀[ZMod p]^2 (Fin n → ZMod p)) →ₗ[ZMod p] (Fin m → ZMod p)) :=
    Module.Finite.linearMap (ZMod p) (ZMod p) (↥(⋀[ZMod p]^2 (Fin n → ZMod p))) (Fin m → ZMod p)
  let e := exteriorPower.altBilinSubmoduleEquiv (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)
  rw [(Nat.card_congr e.toEquiv).symm,
    natCard_eq_pow_finrank_zmod p ((⋀[ZMod p]^2 (Fin n → ZMod p)) →ₗ[ZMod p] (Fin m → ZMod p)),
    Module.finrank_linearMap (R := ZMod p) (S := ZMod p), exteriorPower.finrank_eq,
    Module.finrank_fin_fun, Module.finrank_fin_fun]

/-- Master vanishing probability $\Pr(q \circ \tilde B|_S = 0) = p^{-\dim(S)\dim(U)}$. -/
theorem probReal_comp_subtype_eq_zero {p n m : ℕ} [Fact p.Prime]
    {U : Type*} [AddCommGroup U] [Module (ZMod p) U]
    (q : (Fin m → ZMod p) →ₗ[ZMod p] U) (hq : Function.Surjective q)
    (S : Submodule (ZMod p) (⋀[ZMod p]^2 (Fin n → ZMod p))) :
    (uniformAltBilinMeasure p n m).real
        {B | S ≤ LinearMap.ker (q.comp ((exteriorPower.altBilinSubmoduleEquiv (ZMod p)
          (Fin n → ZMod p) (Fin m → ZMod p)).symm B))} =
      ((p : ℝ) ^ (Module.finrank (ZMod p) S * Module.finrank (ZMod p) U))⁻¹ := by
  have : FiniteDimensional (ZMod p) (⋀[ZMod p]^2 (Fin n → ZMod p)) := inferInstance
  have : Module.Free (ZMod p) ↥S := Module.Free.of_divisionRing (ZMod p) ↥S
  let E := ⋀[ZMod p]^2 (Fin n → ZMod p); let W := Fin m → ZMod p
  let e := exteriorPower.altBilinSubmoduleEquiv (ZMod p) (Fin n → ZMod p) W
  let Φ : (E →ₗ[ZMod p] W) →ₗ[ZMod p] (S →ₗ[ZMod p] U) :=
    { toFun := fun f ↦ (q.comp f).comp S.subtype
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  have hΦ_surj : Function.Surjective Φ := by
    obtain ⟨s, hs⟩ := q.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hq)
    obtain ⟨π, hπ⟩ := S.subtype.exists_leftInverse_of_injective (Submodule.ker_subtype S)
    refine fun g ↦ ⟨(s.comp g).comp π, ?_⟩
    ext x; have hπx : π (S.subtype x) = x := LinearMap.congr_fun hπ x
    change q (s (g (π (S.subtype x)))) = g x; rw [hπx]; exact LinearMap.congr_fun hs (g x)
  have hker_eq : (LinearMap.ker Φ : Set (E →ₗ[ZMod p] W)) = {f | S ≤ LinearMap.ker (q.comp f)} := by
    ext f; simp only [SetLike.mem_coe, LinearMap.mem_ker, Φ]
    exact ⟨fun hf x hx ↦ LinearMap.congr_fun hf ⟨x, hx⟩, fun hle ↦ by ext ⟨x, hx⟩; exact hle hx⟩
  have hrank := Φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hΦ_surj, finrank_top,
    Module.finrank_linearMap (R := ZMod p) (S := ZMod p) (M := ↥S) (N := U),
    Module.finrank_linearMap (R := ZMod p) (S := ZMod p) (M := ↥E) (N := W),
    exteriorPower.finrank_eq, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrank
  have hset_card : Nat.card {B : AltMod p n m | S ≤ LinearMap.ker (q.comp (e.symm B))} =
      Nat.card (LinearMap.ker Φ) := by
    have himg : {B : AltMod p n m | S ≤ LinearMap.ker (q.comp (e.symm B))} =
        e '' (LinearMap.ker Φ : Set (E →ₗ[ZMod p] W)) := by
      ext B; rw [Set.mem_image, hker_eq]
      refine ⟨fun hB ↦ ⟨e.symm B, hB, e.apply_symm_apply B⟩, ?_⟩
      rintro ⟨f, hf, rfl⟩; have hle : S ≤ LinearMap.ker (q.comp f) := hf
      change S ≤ LinearMap.ker (q.comp (e.symm (e f))); rwa [e.symm_apply_apply]
    rw [himg, Nat.card_image_of_injective e.injective]; rfl
  rw [uniformAltBilinMeasure_real_eq_div_natCard, hset_card,
    natCard_eq_pow_finrank_zmod p (LinearMap.ker Φ), natCard_altSubmodule_eq]
  push_cast
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [← show (p : ℝ) ^ (Module.finrank (ZMod p) S * Module.finrank (ZMod p) U) *
      (p : ℝ) ^ Module.finrank (ZMod p) (LinearMap.ker Φ) = (p : ℝ) ^ (n.choose 2 * m) by
    rw [← pow_add, hrank], div_mul_cancel_right₀ (pow_ne_zero _ hp_ne)]

/-- Vanishing probability $\Pr(\tilde B|_S = 0) = p^{-\dim(S) m}$. -/
theorem probReal_wedgeSq_le_ker (p n m : ℕ) [Fact p.Prime]
    (S : Submodule (ZMod p) (⋀[ZMod p]^2 (Fin n → ZMod p))) :
    (uniformAltBilinMeasure p n m).real
        {B | S ≤ LinearMap.ker ((exteriorPower.altBilinSubmoduleEquiv (ZMod p)
          (Fin n → ZMod p) (Fin m → ZMod p)).symm B)} =
      ((p : ℝ) ^ (Module.finrank (ZMod p) S * m))⁻¹ := by
  simpa [Module.finrank_fin_fun] using
    probReal_comp_subtype_eq_zero (LinearMap.id : (Fin m → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p))
      Function.surjective_id S

/-- Simultaneous total isotropy probability $p^{-\dim(\sum_i H_i \wedge H_i) m}$. -/
theorem probReal_forall_iSup_mem_altBilin_eq_zero {ι : Sort*} (p n m : ℕ) [Fact p.Prime]
    (H : ι → Submodule (ZMod p) (Fin n → ZMod p)) :
    (uniformAltBilinMeasure p n m).real
        {B | ∀ i, ∀ x ∈ H i, ∀ y ∈ H i,
          (B : LinearMap.BilinMap (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)) x y = 0} =
      ((p : ℝ) ^ (Module.finrank (ZMod p) ↥(⨆ i, wedgeSq (H i)) * m))⁻¹ := by
  have heq : {B : AltMod p n m | ∀ i, ∀ x ∈ H i, ∀ y ∈ H i, B.1 x y = 0} =
      {B | (⨆ i, wedgeSq (H i)) ≤ LinearMap.ker ((exteriorPower.altBilinSubmoduleEquiv (ZMod p)
        (Fin n → ZMod p) (Fin m → ZMod p)).symm B)} := by
    ext B; exact forall_iSup_mem_altBilin_eq_zero_iff B H
  rw [heq]; exact probReal_wedgeSq_le_ker p n m (⨆ i, wedgeSq (H i))

/-- Simultaneous `bilinSpan B (H i) = ⊥` probability for a family $(H_i)_{i \in \iota}$. -/
theorem probReal_forall_bilinSpan_eq_bot {ι : Sort*} (p n m : ℕ) [Fact p.Prime]
    (H : ι → Submodule (ZMod p) (Fin n → ZMod p)) :
    (uniformAltBilinMeasure p n m).real
        {B | ∀ i,
          bilinSpan (B : LinearMap.BilinMap (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p))
            (H i) = ⊥} =
      ((p : ℝ) ^ (Module.finrank (ZMod p) ↥(⨆ i, wedgeSq (H i)) * m))⁻¹ := by
  have heq : {B : AltMod p n m | ∀ i, bilinSpan B.1 (H i) = ⊥} =
      {B : AltMod p n m | ∀ i, ∀ x ∈ H i, ∀ y ∈ H i, B.1 x y = 0} := by
    ext B; simp only [Set.mem_ofPred_eq, bilinSpan_eq_bot_iff]
  rw [heq]; exact probReal_forall_iSup_mem_altBilin_eq_zero p n m H

/-- Subspace image containment probability $\Pr(B(H, H) \le K) = p^{-\binom{h}{2}(m - k)}$. -/
theorem probReal_bilinSpan_le (p n m : ℕ) [Fact p.Prime]
    (H : Submodule (ZMod p) (Fin n → ZMod p)) {h : ℕ} (hH : Module.finrank (ZMod p) H = h)
    (K : Submodule (ZMod p) (Fin m → ZMod p)) {k : ℕ} (hK : Module.finrank (ZMod p) K = k) :
    (uniformAltBilinMeasure p n m).real
        {B | bilinSpan (B : LinearMap.BilinMap (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)) H ≤ K} =
      ((p : ℝ) ^ (h.choose 2 * (m - k)))⁻¹ := by
  have heq : {B : AltMod p n m | bilinSpan B.1 H ≤ K} =
      {B | wedgeSq H ≤ LinearMap.ker (K.mkQ.comp ((exteriorPower.altBilinSubmoduleEquiv (ZMod p)
        (Fin n → ZMod p) (Fin m → ZMod p)).symm B))} := by
    ext B; simp only [Set.mem_ofPred_eq, bilinSpan_eq_map_wedgeSq, Submodule.map_le_iff_le_comap]
    exact ⟨fun hle z hz ↦ by simpa [Submodule.Quotient.mk_eq_zero] using hle hz,
      fun hle z hz ↦ by simpa [Submodule.Quotient.mk_eq_zero] using hle hz⟩
  have hdim_quot : Module.finrank (ZMod p) ((Fin m → ZMod p) ⧸ K) = m - k := by
    have hq := Submodule.finrank_quotient_add_finrank K
    rw [Module.finrank_fin_fun, hK] at hq; omega
  rw [heq, probReal_comp_subtype_eq_zero K.mkQ (Submodule.mkQ_surjective K) (wedgeSq H),
    finrank_wedgeSq, hH, hdim_quot]

end UniformAltMeasure

section Proposition41

/-- Subspace $H < \mathbb{F}_p^n$ bad for $B \in \mathrm{Alt}(\mathbb{F}_p^n, \mathbb{F}_p^{n-3})$:
$\dim(\mathbb{F}_p^{n-3} / B(H, H)) \ge \dim(\mathbb{F}_p^n / H)$. -/
def IsBadAltSubspace {p n : ℕ} [Fact p.Prime]
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p))
    (H : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  H < ⊤ ∧ Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ H) ≤ Module.finrank (ZMod p)
    ((Fin (n - 3) → ZMod p) ⧸
      bilinSpan (B : LinearMap.BilinMap (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p)) H)

/-- Definitional unfolding of `IsBadAltSubspace`. -/
theorem isBadAltSubspace_def {p n : ℕ} [Fact p.Prime]
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p))
    (H : Submodule (ZMod p) (Fin n → ZMod p)) :
    IsBadAltSubspace B H ↔ H < ⊤ ∧ Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ H) ≤
      Module.finrank (ZMod p) ((Fin (n - 3) → ZMod p) ⧸
        bilinSpan (B : LinearMap.BilinMap (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p)) H) :=
  Iff.rfl

/-- Characterization `IsBadAltSubspace B H ↔ H < ⊤ ∧ dim B(H, H) + 3 ≤ dim H` for $n \ge 3$. -/
theorem isBadAltSubspace_iff {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n)
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p))
    (H : Submodule (ZMod p) (Fin n → ZMod p)) :
    IsBadAltSubspace B H ↔ H < ⊤ ∧ Module.finrank (ZMod p) (bilinSpan
      (B : LinearMap.BilinMap (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p)) H) + 3 ≤
      Module.finrank (ZMod p) H := by
  rw [isBadAltSubspace_def]; refine and_congr_right fun _ ↦ ?_
  have h1 := Submodule.finrank_quotient_add_finrank H
  have h2 := Submodule.finrank_quotient_add_finrank (bilinSpan B.1 H)
  rw [Module.finrank_fin_fun] at h1 h2; omega

/-- No subspace of dimension strictly less than $3$ can be bad when $n \ge 3$. -/
theorem not_isBadAltSubspace_of_finrank_lt_three {p n : ℕ} [Fact p.Prime] (hn : 3 ≤ n)
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p))
    {H : Submodule (ZMod p) (Fin n → ZMod p)} (hH : Module.finrank (ZMod p) H < 3) :
    ¬ IsBadAltSubspace B H := by
  rw [isBadAltSubspace_iff hn]; omega

/-- For $n \ge 4$, a $3$-dimensional subspace $H \le \mathbb{F}_p^n$ is bad iff $B(H, H) = \bot$. -/
theorem isBadAltSubspace_iff_bilinSpan_eq_bot {p n : ℕ} [Fact p.Prime] (hn : 4 ≤ n)
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p))
    {H : Submodule (ZMod p) (Fin n → ZMod p)} (hH : Module.finrank (ZMod p) H = 3) :
    IsBadAltSubspace B H ↔ bilinSpan
      (B : LinearMap.BilinMap (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p)) H = ⊥ := by
  have htop : H < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    have hdim := congrArg (fun M : Submodule (ZMod p) (Fin n → ZMod p) ↦ Module.finrank (ZMod p) M)
      htop
    rw [hH, finrank_top, Module.finrank_fin_fun] at hdim; omega
  rw [isBadAltSubspace_iff (by omega : 3 ≤ n), hH]
  refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun hbot ↦ ⟨htop, by simp [hbot]⟩⟩
  rw [← Submodule.finrank_eq_zero]; omega

/-- Number $N_h(B)$ of $h$-dimensional bad subspaces $H < \mathbb{F}_p^n$ for $B$. -/
noncomputable def badAltSubspaceCount {p n : ℕ} [Fact p.Prime] (h : ℕ)
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p)) : ℕ :=
  Nat.card {H : Submodule (ZMod p) (Fin n → ZMod p) //
    Module.finrank (ZMod p) H = h ∧ IsBadAltSubspace B H}

/-- Definitional unfolding of `badAltSubspaceCount`. -/
theorem badAltSubspaceCount_def {p n : ℕ} [Fact p.Prime] (h : ℕ)
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p)) :
    badAltSubspaceCount h B = Nat.card {H : Submodule (ZMod p) (Fin n → ZMod p) //
      Module.finrank (ZMod p) H = h ∧ IsBadAltSubspace B H} := rfl

/-- Number $N_{\ge 4}(B) = \sum_{h=4}^{n-1} N_h(B)$ of bad subspaces of dimension at least $4$. -/
noncomputable def badAltHighDimCount {p : ℕ} (n : ℕ) [Fact p.Prime]
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p)) : ℕ :=
  ∑ h ∈ Finset.Icc 4 (n - 1), badAltSubspaceCount h B

/-- Definitional unfolding of `badAltHighDimCount`. -/
theorem badAltHighDimCount_def {p : ℕ} (n : ℕ) [Fact p.Prime]
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p)) :
    badAltHighDimCount n B = ∑ h ∈ Finset.Icc 4 (n - 1), badAltSubspaceCount h B := rfl

/-- Total number $N_3(B) + N_{\ge 4}(B)$ of bad proper subspaces for $B$. -/
noncomputable def badAltTotalCount {p : ℕ} (n : ℕ) [Fact p.Prime]
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p)) : ℕ :=
  badAltSubspaceCount 3 B + badAltHighDimCount n B

/-- Definitional unfolding of `badAltTotalCount`. -/
theorem badAltTotalCount_def {p : ℕ} (n : ℕ) [Fact p.Prime]
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p)) :
    badAltTotalCount n B = badAltSubspaceCount 3 B + badAltHighDimCount n B := rfl

private lemma finite_badSubspaceSubtype {p n h : ℕ} [Fact p.Prime] (B : AltMod p n (n - 3)) :
    Finite {H : Submodule (ZMod p) (Fin n → ZMod p) //
      Module.finrank (ZMod p) H = h ∧ IsBadAltSubspace B H} :=
  Finite.of_injective (fun x ↦ (x.1 : Set (Fin n → ZMod p)))
    (fun _ _ h ↦ Subtype.ext (SetLike.coe_injective h))

/-- For $n \ge 5$, `0 < badAltTotalCount n B` iff there exists a bad subspace for `B`. -/
theorem badAltTotalCount_pos_iff {p n : ℕ} [Fact p.Prime] (hn : 5 ≤ n)
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p)) :
    0 < badAltTotalCount n B ↔
      ∃ H : Submodule (ZMod p) (Fin n → ZMod p), IsBadAltSubspace B H := by
  rw [badAltTotalCount_def, badAltHighDimCount_def]; constructor
  · intro hpos
    rcases (by omega : badAltSubspaceCount 3 B ≠ 0 ∨
        ∑ h ∈ Finset.Icc 4 (n - 1), badAltSubspaceCount h B ≠ 0) with h3 | hge4
    · rw [badAltSubspaceCount_def, ← Nat.pos_iff_ne_zero, Nat.card_pos_iff] at h3
      obtain ⟨⟨H, _, hbad⟩, _⟩ := h3; exact ⟨H, hbad⟩
    · obtain ⟨h, _, hh_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hge4
      rw [badAltSubspaceCount_def, ← Nat.pos_iff_ne_zero, Nat.card_pos_iff] at hh_ne
      obtain ⟨⟨H, _, hbad⟩, _⟩ := hh_ne; exact ⟨H, hbad⟩
  · rintro ⟨H, hbad⟩
    have hbad' := (isBadAltSubspace_iff (by omega) B H).mp hbad
    have hlt_n : Module.finrank (ZMod p) H < n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_lt hbad'.1.ne
    rcases eq_or_lt_of_le (by omega : 3 ≤ Module.finrank (ZMod p) H) with h3 | hge4
    · have hpos3 : 0 < badAltSubspaceCount 3 B := by
        rw [badAltSubspaceCount_def, Nat.card_pos_iff]
        exact ⟨⟨H, h3.symm, hbad⟩, finite_badSubspaceSubtype B⟩
      omega
    · have hpos_h : 0 < badAltSubspaceCount (Module.finrank (ZMod p) H) B := by
        rw [badAltSubspaceCount_def, Nat.card_pos_iff]
        exact ⟨⟨H, rfl, hbad⟩, finite_badSubspaceSubtype B⟩
      have hle_sum : badAltSubspaceCount (Module.finrank (ZMod p) H) B ≤
          ∑ h ∈ Finset.Icc 4 (n - 1), badAltSubspaceCount h B :=
        Finset.single_le_sum (f := fun h ↦ badAltSubspaceCount h B) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      omega

/-- For $n \ge 5$, `badAltTotalCount n B = 0` iff no subspace is bad for `B`. -/
theorem badAltTotalCount_eq_zero_iff {p n : ℕ} [Fact p.Prime] (hn : 5 ≤ n)
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p)) :
    badAltTotalCount n B = 0 ↔
      ∀ H : Submodule (ZMod p) (Fin n → ZMod p), ¬ IsBadAltSubspace B H :=
  ⟨fun h0 H hbad ↦ by have := (badAltTotalCount_pos_iff hn B).mpr ⟨H, hbad⟩; omega,
   fun hall ↦ by_contra fun hne ↦
     let ⟨H, hbad⟩ := (badAltTotalCount_pos_iff hn B).mp (Nat.pos_of_ne_zero hne); hall H hbad⟩

private noncomputable def dimSubspaceFinset (p n h : ℕ) [Fact p.Prime] :
    Finset (Submodule (ZMod p) (Fin n → ZMod p)) := by
  classical
  exact Finset.univ.filter (fun H : Submodule (ZMod p) (Fin n → ZMod p) ↦
    Module.finrank (ZMod p) H = h)

private lemma mem_dimSubspaceFinset {p n h : ℕ} [Fact p.Prime]
    {H : Submodule (ZMod p) (Fin n → ZMod p)} :
    H ∈ dimSubspaceFinset p n h ↔ Module.finrank (ZMod p) H = h := by
  classical
  simp [dimSubspaceFinset]

private lemma card_dimSubspaceFinset_real (p n h : ℕ) [Fact p.Prime] :
    ((dimSubspaceFinset p n h).card : ℝ) = qBinom (p : ℝ) n h := by
  classical
  have hc : (dimSubspaceFinset p n h).card = qBinom p n h := by
    dsimp only [dimSubspaceFinset]; rw [Finset.filter_congr_decidable]
    have h0 := Submodule.card_finrank_eq (F := ZMod p) (V := Fin n → ZMod p) h
    rwa [ZMod.card, Module.finrank_fin_fun] at h0
  rw [hc]; exact (Nat.castRingHom ℝ).map_qBinom p n h

private lemma badAltSubspaceCount_eq_sum_indicator {p n : ℕ} [Fact p.Prime] (h : ℕ)
    (B : AltMod p n (n - 3)) :
    badAltSubspaceCount h B =
      ∑ H ∈ dimSubspaceFinset p n h,
        Set.indicator {B' : AltMod p n (n - 3) | IsBadAltSubspace B' H} 1 B := by
  classical
  rw [badAltSubspaceCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  dsimp only [dimSubspaceFinset]; rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  by_cases hh : Module.finrank (ZMod p) H = h <;> by_cases hB : IsBadAltSubspace B H <;>
    simp [hh, hB]

private lemma integral_badAltSubspaceCount_eq_sum {p n : ℕ} [Fact p.Prime] (h : ℕ) :
    ∫ B, (badAltSubspaceCount h B : ℝ) ∂uniformAltBilinMeasure p n (n - 3) =
      ∑ H ∈ dimSubspaceFinset p n h,
        (uniformAltBilinMeasure p n (n - 3)).real {B | IsBadAltSubspace B H} := by
  have : Finite (AltMod p n (n - 3)) := finite_altMod p n (n - 3)
  simp_rw [badAltSubspaceCount_eq_sum_indicator h, Nat.cast_sum]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  refine Finset.sum_congr rfl fun H _ ↦ ?_
  have hfn : (fun B : AltMod p n (n - 3) ↦
      ((Set.indicator {B' : AltMod p n (n - 3) | IsBadAltSubspace B' H} 1 B : ℕ) : ℝ)) =
      Set.indicator {B' : AltMod p n (n - 3) | IsBadAltSubspace B' H} 1 :=
    funext fun B ↦ by by_cases hB : IsBadAltSubspace B H <;> simp [hB]
  rw [hfn, integral_indicator_one (s := {B' | IsBadAltSubspace B' H}) trivial]

/-- Upper bound on $\mathbb{E}[N_h]$ for $n \ge 5$ and $4 \le h \le n - 1$. -/
theorem integral_badAltSubspaceCount_le {p n h : ℕ} [Fact p.Prime] (hn : 5 ≤ n)
    (hh4 : 4 ≤ h) (hhn : h ≤ n - 1) :
    ∫ B, (badAltSubspaceCount h B : ℝ) ∂uniformAltBilinMeasure p n (n - 3) ≤
      16 * ((p : ℝ) ^ (h * (n - h)) * (p : ℝ) ^ ((h - 3) * (n - h)) *
        ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [integral_badAltSubspaceCount_eq_sum]
  let S_H := dimSubspaceFinset p n h; let S_K := dimSubspaceFinset p (n - 3) (h - 3)
  have hH_bound : ∀ H ∈ S_H,
      (uniformAltBilinMeasure p n (n - 3)).real {B | IsBadAltSubspace B H} ≤
        qBinom (p : ℝ) (n - 3) (h - 3) * ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹ := by
    intro H hH; rw [mem_dimSubspaceFinset] at hH
    have hsub : {B : AltMod p n (n - 3) | IsBadAltSubspace B H} ⊆
        ⋃ K ∈ S_K, {B | bilinSpan B.1 H ≤ K} := by
      intro B hB
      have hdim := ((isBadAltSubspace_iff (by omega) B H).mp hB).2; rw [hH] at hdim
      have htop_dim : Module.finrank (ZMod p) (Fin (n - 3) → ZMod p) = n - 3 :=
        Module.finrank_fin_fun _
      let d := (h - 3) - Module.finrank (ZMod p) (bilinSpan B.1 H)
      have hd_le : d ≤ Module.finrank (ZMod p) (Fin (n - 3) → ZMod p) -
          Module.finrank (ZMod p) (bilinSpan B.1 H) := by dsimp only [d]; rw [htop_dim]; omega
      obtain ⟨K, hdimK, hinfK⟩ :=
        Submodule.exists_finrank_eq_add_and_inf_eq (bilinSpan B.1 H) (bilinSpan B.1 H) le_rfl hd_le
      rw [Set.mem_iUnion₂]; refine ⟨K, mem_dimSubspaceFinset.mpr ?_, inf_eq_right.mp hinfK⟩
      dsimp only [d] at hdimK; omega
    have hK_prob : ∀ K ∈ S_K,
        (uniformAltBilinMeasure p n (n - 3)).real {B | bilinSpan B.1 H ≤ K} =
          ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹ := by
      intro K hK; rw [mem_dimSubspaceFinset] at hK
      rw [probReal_bilinSpan_le p n (n - 3) H hH K hK, show (n - 3) - (h - 3) = n - h by omega]
    calc (uniformAltBilinMeasure p n (n - 3)).real {B | IsBadAltSubspace B H}
        ≤ (uniformAltBilinMeasure p n (n - 3)).real (⋃ K ∈ S_K, {B | bilinSpan B.1 H ≤ K}) :=
          measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ ∑ K ∈ S_K, (uniformAltBilinMeasure p n (n - 3)).real {B | bilinSpan B.1 H ≤ K} :=
          altMeasure_biUnion_finset_le p n (n - 3) S_K _
      _ = qBinom (p : ℝ) (n - 3) (h - 3) * ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹ := by
          rw [Finset.sum_congr rfl hK_prob, Finset.sum_const, nsmul_eq_mul,
            card_dimSubspaceFinset_real]
  have hqb1 : qBinom (p : ℝ) n h ≤ 4 * (p : ℝ) ^ (h * (n - h)) := qBinom_le_four_mul_pow hp n h
  have hqb2 : qBinom (p : ℝ) (n - 3) (h - 3) ≤ 4 * (p : ℝ) ^ ((h - 3) * (n - h)) := by
    simpa [show (n - 3) - (h - 3) = n - h by omega] using qBinom_le_four_mul_pow hp (n - 3) (h - 3)
  have hqb2_nn : 0 ≤ qBinom (p : ℝ) (n - 3) (h - 3) := by
    have hqeq : qBinom (p : ℝ) (n - 3) (h - 3) = ((qBinom p (n - 3) (h - 3) : ℕ) : ℝ) := by
      simpa using ((Nat.castRingHom ℝ).map_qBinom p (n - 3) (h - 3)).symm
    rw [hqeq]; exact Nat.cast_nonneg _
  calc ∑ H ∈ S_H, (uniformAltBilinMeasure p n (n - 3)).real {B | IsBadAltSubspace B H}
      ≤ qBinom (p : ℝ) n h * qBinom (p : ℝ) (n - 3) (h - 3) *
          ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹ :=
        (Finset.sum_le_sum hH_bound).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul, card_dimSubspaceFinset_real, mul_assoc])
    _ ≤ (4 * (p : ℝ) ^ (h * (n - h))) * (4 * (p : ℝ) ^ ((h - 3) * (n - h))) *
          ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹ :=
        mul_le_mul_of_nonneg_right (mul_le_mul hqb1 hqb2 hqb2_nn (by positivity)) (by positivity)
    _ = 16 * ((p : ℝ) ^ (h * (n - h)) * (p : ℝ) ^ ((h - 3) * (n - h)) *
          ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹) := by ring

/-- Proposition 4.1(1) expectation bound: $\mathbb{E}[N_{\ge 4}] \le 16(n - 4)p^{-(n - 4)}$. -/
theorem integral_badAltHighDimCount_le {p n : ℕ} [Fact p.Prime] (hn : 5 ≤ n) :
    ∫ B, (badAltHighDimCount n B : ℝ) ∂uniformAltBilinMeasure p n (n - 3) ≤
      16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have : Finite (AltMod p n (n - 3)) := finite_altMod p n (n - 3)
  simp_rw [badAltHighDimCount_def, Nat.cast_sum]
  rw [integral_finsetSum _ fun _ _ ↦ Integrable.of_finite]
  exact (Finset.sum_le_sum fun h hh ↦ integral_badAltSubspaceCount_le hn
    (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hh).2).trans (sum_high_dim_bound_le hp hn)

/-- Proposition 4.1(1) Markov bound: $\Pr(N_{\ge 4} > 0) \le 16(n - 4)p^{-(n - 4)}$. -/
theorem probReal_badAltHighDimCount_pos_le {p n : ℕ} [Fact p.Prime] (hn : 5 ≤ n) :
    (uniformAltBilinMeasure p n (n - 3)).real {B | 0 < badAltHighDimCount n B} ≤
      16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ := by
  have : Finite (AltMod p n (n - 3)) := finite_altMod p n (n - 3)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := uniformAltBilinMeasure p n (n - 3))
    (ae_of_all _ fun B ↦ (Nat.cast_nonneg _ : 0 ≤ (badAltHighDimCount n B : ℝ)))
    Integrable.of_finite (ε := 1)
  have hset : {B : AltMod p n (n - 3) | (1 : ℝ) ≤ (badAltHighDimCount n B : ℝ)} =
      {B | 0 < badAltHighDimCount n B} := by
    ext B; simp only [Set.mem_ofPred_eq, Nat.one_le_cast, Nat.succ_le_iff]
  rw [one_mul, hset] at hmarkov; exact hmarkov.trans (integral_badAltHighDimCount_le hn)

/-- Proposition 4.1(1): for fixed prime $p$, $\mathbb{E}[N_{\ge 4}] \to 0$ as $n \to \infty$. -/
theorem tendsto_integral_badAltHighDimCount_atTop_n (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ ↦ ∫ B, (badAltHighDimCount n B : ℝ) ∂uniformAltBilinMeasure p n (n - 3))
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_high_dim_bound_atTop_n (Fact.out : p.Prime).two_le)
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 5] with n hn; exact integral_badAltHighDimCount_le hn

/-- Proposition 4.1(1): for fixed $n \ge 5$, $\mathbb{E}[N_{\ge 4}] \to 0$ as $p \to \infty$. -/
theorem tendsto_integral_badAltHighDimCount_atTop_p {n : ℕ} (hn : 5 ≤ n) :
    Tendsto (fun p : Nat.Primes ↦
        ∫ B, (badAltHighDimCount n B : ℝ) ∂uniformAltBilinMeasure (p : ℕ) n (n - 3))
      atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_high_dim_bound_atTop_p hn).comp tendsto_coe_natPrimes_atTop)
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ Nat.cast_nonneg _)
    (Eventually.of_forall fun _ ↦ integral_badAltHighDimCount_le hn)

/-- Proposition 4.1(1): for fixed prime $p$, $\Pr(N_{\ge 4} > 0) \to 0$ as $n \to \infty$. -/
theorem tendsto_probReal_badAltHighDimCount_pos_atTop_n (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ ↦
        (uniformAltBilinMeasure p n (n - 3)).real {B | 0 < badAltHighDimCount n B})
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_high_dim_bound_atTop_n (Fact.out : p.Prime).two_le)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 5] with n hn; exact probReal_badAltHighDimCount_pos_le hn

private noncomputable def injThreeTupleFinset (p n k : ℕ) [Fact p.Prime] :
    Finset (Fin k → Submodule (ZMod p) (Fin n → ZMod p)) := by
  classical
  exact (Fintype.piFinset fun _ : Fin k ↦ dimSubspaceFinset p n 3).filter Function.Injective

private lemma mem_injThreeTupleFinset {p n k : ℕ} [Fact p.Prime]
    {f : Fin k → Submodule (ZMod p) (Fin n → ZMod p)} :
    f ∈ injThreeTupleFinset p n k ↔
      (∀ j : Fin k, Module.finrank (ZMod p) (f j) = 3) ∧ Function.Injective f := by
  classical
  simp [injThreeTupleFinset, mem_dimSubspaceFinset]

private lemma card_injThreeTupleFinset (p n k : ℕ) [Fact p.Prime] :
    (injThreeTupleFinset p n k).card = (qBinom p n 3).descFactorial k := by
  classical
  let S3 := dimSubspaceFinset p n 3
  let e : (Fin k ↪ ↥S3) ≃ {f // f ∈ injThreeTupleFinset p n k} :=
    { toFun := fun g ↦ ⟨fun j ↦ (g j).1, mem_injThreeTupleFinset.mpr
        ⟨fun j ↦ (@mem_dimSubspaceFinset p n 3 _ (g j).1).mp (g j).2,
          fun i j hij ↦ g.injective (Subtype.ext hij)⟩⟩
      invFun := fun ⟨f, hf⟩ ↦
        ⟨fun j ↦ ⟨f j, (@mem_dimSubspaceFinset p n 3 _ (f j)).mpr
          ((mem_injThreeTupleFinset.mp hf).1 j)⟩,
          fun i j hij ↦ (mem_injThreeTupleFinset.mp hf).2 (congrArg Subtype.val hij)⟩
      left_inv := fun _ ↦ by ext j; rfl
      right_inv := fun _ ↦ by ext j; rfl }
  have hS3 : Fintype.card ↥S3 = qBinom p n 3 := by
    have hcr := card_dimSubspaceFinset_real p n 3
    have hqeq : qBinom (p : ℝ) n 3 = ((qBinom p n 3 : ℕ) : ℝ) := by
      simpa using ((Nat.castRingHom ℝ).map_qBinom p n 3).symm
    rw [hqeq] at hcr; exact_mod_cast (Fintype.card_coe S3).trans (Nat.cast_injective hcr)
  rw [← Fintype.card_coe, ← Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_fin, hS3]

private lemma badAltThreeCount_eq_sum_indicator {p n : ℕ} [Fact p.Prime] (hn : 4 ≤ n)
    (B : AltMod p n (n - 3)) :
    badAltSubspaceCount 3 B =
      ∑ H ∈ dimSubspaceFinset p n 3,
        Set.indicator {B' : AltMod p n (n - 3) | bilinSpan B'.1 H = ⊥} 1 B := by
  rw [badAltSubspaceCount_eq_sum_indicator 3 B]
  refine Finset.sum_congr rfl fun H hH ↦ ?_
  have hiff := isBadAltSubspace_iff_bilinSpan_eq_bot hn B (mem_dimSubspaceFinset.mp hH)
  by_cases hB : IsBadAltSubspace B H
  · simp [hB, hiff.mp hB]
  · have hnbot : bilinSpan B.1 H ≠ ⊥ := fun hb ↦ hB (hiff.mpr hb)
    simp [hB, hnbot]

private lemma factorialMoment_badAltThreeCount_eq_sum_inj {p n k : ℕ} [Fact p.Prime] (hn : 4 ≤ n) :
    factorialMoment (fun B ↦ (badAltSubspaceCount 3 B : ℝ)) k
        (uniformAltBilinMeasure p n (n - 3)) =
      ∑ f ∈ injThreeTupleFinset p n k,
        ((p : ℝ) ^ (Module.finrank (ZMod p) ↥(⨆ j, wedgeSq (f j)) * (n - 3)))⁻¹ := by
  classical
  let A : Submodule (ZMod p) (Fin n → ZMod p) → Set (AltMod p n (n - 3)) :=
    fun H ↦ {B | bilinSpan B.1 H = ⊥}
  simp_rw [badAltThreeCount_eq_sum_indicator hn]
  rw [factorialMoment_sum_indicator_eq_inj (P := uniformAltBilinMeasure p n (n - 3))
    (dimSubspaceFinset p n 3) (A := A) (fun _ _ ↦ trivial) k]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hinter : (⋂ j : Fin k, A (f j)) = {B : AltMod p n (n - 3) | ∀ j : Fin k, bilinSpan
        (B : LinearMap.BilinMap (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p)) (f j) = ⊥} := by
    ext B; simp [A]
  rw [hinter, probReal_forall_bilinSpan_eq_bot]

/-- Lower bound $(\binom{n}{3}_p)_k p^{-3k(n-3)} \le \mathbb{E}[(N_3)_k]$ for $n \ge 4$. -/
theorem factorialMoment_badAltThreeCount_lower {p n k : ℕ} [Fact p.Prime] (hn : 4 ≤ n) :
    ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ ≤
      factorialMoment (fun B ↦ (badAltSubspaceCount 3 B : ℝ)) k
        (uniformAltBilinMeasure p n (n - 3)) := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [factorialMoment_badAltThreeCount_eq_sum_inj hn]
  have hterm : ∀ f ∈ injThreeTupleFinset p n k,
      ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ ≤
        ((p : ℝ) ^ (Module.finrank (ZMod p) ↥(⨆ j, wedgeSq (f j)) * (n - 3)))⁻¹ := fun f hf ↦
    nat_pow_inv_le_of_le hp1 le_rfl
      (by have := finrank_iSup_wedgeSq_le_three_mul f (mem_injThreeTupleFinset.mp hf).1; nlinarith)
  calc ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹
      = ∑ _f ∈ injThreeTupleFinset p n k, ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ := by
        rw [Finset.sum_const, nsmul_eq_mul, card_injThreeTupleFinset]
    _ ≤ ∑ f ∈ injThreeTupleFinset p n k,
          ((p : ℝ) ^ (Module.finrank (ZMod p) ↥(⨆ j, wedgeSq (f j)) * (n - 3)))⁻¹ :=
        Finset.sum_le_sum hterm

/-- Upper bound $\mathbb{E}[(N_3)_k] \le (\binom{n}{3}_p)_k p^{-3k(n-3)}$ for $n \ge 4, k \le 1$. -/
theorem factorialMoment_badAltThreeCount_le_of_le_one {p n k : ℕ} [Fact p.Prime] (hn : 4 ≤ n)
    (hk : k ≤ 1) :
    factorialMoment (fun B ↦ (badAltSubspaceCount 3 B : ℝ)) k
        (uniformAltBilinMeasure p n (n - 3)) ≤
      ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ := by
  rw [factorialMoment_badAltThreeCount_eq_sum_inj hn]
  have hterm : ∀ f ∈ injThreeTupleFinset p n k,
      ((p : ℝ) ^ (Module.finrank (ZMod p) ↥(⨆ j, wedgeSq (f j)) * (n - 3)))⁻¹ =
        ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ := by
    intro f hf; obtain ⟨hdim, hinj⟩ := mem_injThreeTupleFinset.mp hf
    have hdim_sup : Module.finrank (ZMod p) ↥(⨆ j, f j) = 3 * k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · rw [iSup_of_empty, finrank_bot]
      · have hk_eq : k = 1 := by omega
        subst hk_eq; rw [iSup_unique, hdim default]
    rw [(finrank_iSup_wedgeSq_eq_iff_finrank_eq_three_mul f hinj hdim).mpr hdim_sup, hdim_sup,
      mul_comm (3 * k) (n - 3)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, card_injThreeTupleFinset]

/-- Proposition 4.1(2) upper bound on $\mathbb{E}[(N_3)_k]$ for $n \ge 4$ and $k \ge 2$. -/
theorem factorialMoment_badAltThreeCount_upper {p n k : ℕ} [Fact p.Prime] (hn : 4 ≤ n)
    (hk : 2 ≤ k) :
    factorialMoment (fun B ↦ (badAltSubspaceCount 3 B : ℝ)) k
        (uniformAltBilinMeasure p n (n - 3)) ≤
      ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ +
        ∑ d ∈ Finset.Icc 3 (3 * k - 1),
          qBinom (p : ℝ) n d * qBinom (p : ℝ) d 3 ^ k * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ := by
  classical
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [factorialMoment_badAltThreeCount_eq_sum_inj hn]
  let InjSet := injThreeTupleFinset p n k
  let isIndep : (Fin k → Submodule (ZMod p) (Fin n → ZMod p)) → Prop :=
    fun f ↦ Module.finrank (ZMod p) ↥(⨆ j, f j) = 3 * k
  let DepSet := InjSet.filter (fun f ↦ ¬ isIndep f)
  have hind_part :
      (∑ f ∈ InjSet.filter isIndep,
        ((p : ℝ) ^ (Module.finrank (ZMod p) ↥(⨆ j, wedgeSq (f j)) * (n - 3)))⁻¹) ≤
      ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ := by
    have hterm : ∀ f ∈ InjSet.filter isIndep,
        ((p : ℝ) ^ (Module.finrank (ZMod p) ↥(⨆ j, wedgeSq (f j)) * (n - 3)))⁻¹ =
          ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ := by
      intro f hf; rw [Finset.mem_filter] at hf
      obtain ⟨hdim, hinj⟩ := mem_injThreeTupleFinset.mp hf.1
      rw [(finrank_iSup_wedgeSq_eq_iff_finrank_eq_three_mul f hinj hdim).mpr hf.2, hf.2,
        mul_comm (3 * k) (n - 3)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    have hle_card : ((InjSet.filter isIndep).card : ℝ) ≤
        ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) := by
      rw [← card_injThreeTupleFinset]; exact_mod_cast Finset.card_filter_le _ _
    exact mul_le_mul_of_nonneg_right hle_card (by positivity)
  have hdep_maps : ∀ f ∈ DepSet,
      Module.finrank (ZMod p) ↥(⨆ j, f j) ∈ Finset.Icc 3 (3 * k - 1) := by
    intro f hf; rw [Finset.mem_filter] at hf
    obtain ⟨hdim, _⟩ := mem_injThreeTupleFinset.mp hf.1
    have hlt3k := Nat.lt_of_le_of_ne (finrank_iSup_le_three_mul f hdim) hf.2
    have hge3 : 3 ≤ Module.finrank (ZMod p) ↥(⨆ j, f j) := by
      have hm := Submodule.finrank_mono (le_iSup f (⟨0, by omega⟩ : Fin k))
      rwa [hdim ⟨0, by omega⟩] at hm
    exact Finset.mem_Icc.mpr ⟨hge3, by omega⟩
  have hdep_part :
      (∑ f ∈ DepSet,
        ((p : ℝ) ^ (Module.finrank (ZMod p) ↥(⨆ j, wedgeSq (f j)) * (n - 3)))⁻¹) ≤
      ∑ d ∈ Finset.Icc 3 (3 * k - 1),
        qBinom (p : ℝ) n d * qBinom (p : ℝ) d 3 ^ k * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to hdep_maps]
    refine Finset.sum_le_sum fun d hd ↦ ?_; rw [Finset.mem_Icc] at hd
    let Sd := dimSubspaceFinset p n d
    let DepD := DepSet.filter (fun f : Fin k → Submodule (ZMod p) (Fin n → ZMod p) ↦
      Module.finrank (ZMod p) ↥(⨆ j, f j) = d)
    have hmaps_U : ∀ f ∈ DepD, (⨆ j, f j) ∈ Sd :=
      fun _ hf ↦ mem_dimSubspaceFinset.mpr (Finset.mem_filter.mp hf).2
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_U]
    have hU_bound : ∀ U ∈ Sd,
        (∑ f ∈ DepD.filter (fun f ↦ (⨆ j, f j) = U),
          ((p : ℝ) ^ (Module.finrank (ZMod p) ↥(⨆ j, wedgeSq (f j)) * (n - 3)))⁻¹) ≤
        qBinom (p : ℝ) d 3 ^ k * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ := by
      intro U hU
      let Fib := DepD.filter (fun f ↦ (⨆ j, f j) = U)
      let SubU := Finset.univ.filter (fun H : Submodule (ZMod p) (Fin n → ZMod p) ↦
        H ≤ U ∧ Module.finrank (ZMod p) H = 3)
      have hFib_sub : Fib ⊆ Fintype.piFinset fun _ : Fin k ↦ SubU := by
        intro f hf; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hf
        rw [Fintype.mem_piFinset]; intro j
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,
          (mem_injThreeTupleFinset.mp hf.1.1.1).1 j⟩
        rw [← hf.2]; exact le_iSup f j
      have hSubU_card : (SubU.card : ℝ) = qBinom (p : ℝ) d 3 := by
        have hc := Submodule.card_le_and_finrank_eq (F := ZMod p) (V := Fin n → ZMod p) U 3
        rw [ZMod.card, mem_dimSubspaceFinset.mp hU] at hc
        exact (by exact_mod_cast hc : (SubU.card : ℝ) = ((qBinom p d 3 : ℕ) : ℝ)).trans
          ((Nat.castRingHom ℝ).map_qBinom p d 3)
      have hFib_card : (Fib.card : ℝ) ≤ qBinom (p : ℝ) d 3 ^ k := by
        have hle := Finset.card_le_card hFib_sub
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_fin] at hle
        exact (by exact_mod_cast hle : (Fib.card : ℝ) ≤ ((SubU.card ^ k : ℕ) : ℝ)).trans_eq
          (by rw [Nat.cast_pow, hSubU_card])
      have hterm_U : ∀ f ∈ Fib,
          ((p : ℝ) ^ (Module.finrank (ZMod p) ↥(⨆ j, wedgeSq (f j)) * (n - 3)))⁻¹ ≤
            ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ := by
        intro f hf; rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter] at hf
        obtain ⟨hdim, hinj⟩ := mem_injThreeTupleFinset.mp hf.1.1.1
        have hgap := finrank_iSup_add_one_le_finrank_iSup_wedgeSq_of_finrank_lt f hinj hdim
          (Nat.lt_of_le_of_ne (finrank_iSup_le_three_mul f hdim) hf.1.1.2)
        rw [hf.1.2] at hgap; exact nat_pow_inv_le_of_le hp1 le_rfl (by nlinarith)
      calc ∑ f ∈ Fib, ((p : ℝ) ^ (Module.finrank (ZMod p) ↥(⨆ j, wedgeSq (f j)) * (n - 3)))⁻¹
          ≤ ∑ _f ∈ Fib, ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ := Finset.sum_le_sum hterm_U
        _ = (Fib.card : ℝ) * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ qBinom (p : ℝ) d 3 ^ k * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹ :=
            mul_le_mul_of_nonneg_right hFib_card (by positivity)
    exact (Finset.sum_le_sum hU_bound).trans_eq
      (by rw [Finset.sum_const, nsmul_eq_mul, card_dimSubspaceFinset_real, mul_assoc])
  rw [← Finset.sum_filter_add_sum_filter_not InjSet isIndep]; exact add_le_add hind_part hdep_part

/-- Proposition 4.1(2) moment limit: $\lim_{n \to \infty} \mathbb{E}[(N_3)_k] = \lambda_p^k$. -/
theorem tendsto_factorialMoment_badAltThreeCount_atTop (p : ℕ) [Fact p.Prime] (k : ℕ) :
    Tendsto (fun n : ℕ ↦
        factorialMoment (fun B ↦ (badAltSubspaceCount 3 B : ℝ)) k
          (uniformAltBilinMeasure p n (n - 3)))
      atTop (𝓝 (poissonLambda p ^ k)) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmain := tendsto_descFactorial_qBinom_three_atTop hp k
  rcases le_or_gt k 1 with hk1 | hk2
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain hmain ?_ ?_
    · filter_upwards [eventually_ge_atTop 4] with n hn
      exact factorialMoment_badAltThreeCount_lower hn
    · filter_upwards [eventually_ge_atTop 4] with n hn
      exact factorialMoment_badAltThreeCount_le_of_le_one hn hk1
  · have herr := tendsto_prop41_error_bound_atTop hp k
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hmain (by simpa using hmain.add herr) ?_ ?_
    · filter_upwards [eventually_ge_atTop 4] with n hn
      exact factorialMoment_badAltThreeCount_lower hn
    · filter_upwards [eventually_ge_atTop 4] with n hn
      exact (factorialMoment_badAltThreeCount_upper hn hk2).trans
        (add_le_add_right (sum_prop41_qBinom_error_bound_le (p := p) (n := n) (k := k)
          hp (by omega) hk2) _)

/-- Proposition 4.1(2) Poisson limit: $N_3 \Rightarrow \mathrm{Poisson}(\lambda_p)$. -/
theorem tendstoInDistribution_badAltThreeCount_poisson (p : ℕ) [Fact p.Prime] :
    TendstoInDistribution (fun _ : ℕ ↦ fun B ↦ badAltSubspaceCount 3 B) atTop id
      (fun n : ℕ ↦ uniformAltBilinMeasure p n (n - 3))
      (poissonMeasure (poissonLambdaNNReal p)) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine tendstoInDistribution_poissonMeasure_of_tendsto_factorialMoment
    (P := fun n : ℕ ↦ uniformAltBilinMeasure p n (n - 3))
    (Z := fun _ : ℕ ↦ fun B ↦ badAltSubspaceCount 3 B)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (fun _ ↦ Eventually.of_forall fun n ↦ by
      have : Finite (AltMod p n (n - 3)) := finite_altMod p n (n - 3); exact Integrable.of_finite)
    (fun k ↦ by
      simpa [coe_poissonLambdaNNReal hp] using tendsto_factorialMoment_badAltThreeCount_atTop p k)

/-- Proposition 4.1(2) zero-hit limit: $\lim_{n \to \infty} \Pr(N_3 = 0) = e^{-\lambda_p}$. -/
theorem tendsto_probReal_badAltThreeCount_eq_zero (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ ↦
        (uniformAltBilinMeasure p n (n - 3)).real {B | badAltSubspaceCount 3 B = 0})
      atTop (𝓝 (Real.exp (-poissonLambda p))) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hlim := tendsto_probReal_eq_zero_exp_of_tendsto_factorialMoment
    (P := fun n : ℕ ↦ uniformAltBilinMeasure p n (n - 3))
    (Z := fun _ : ℕ ↦ fun B ↦ badAltSubspaceCount 3 B)
    (y := poissonLambdaNNReal p)
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
    (fun _ ↦ Eventually.of_forall fun n ↦ by
      have : Finite (AltMod p n (n - 3)) := finite_altMod p n (n - 3); exact Integrable.of_finite)
    (fun k ↦ by
      simpa [coe_poissonLambdaNNReal hp] using tendsto_factorialMoment_badAltThreeCount_atTop p k)
  simpa [coe_poissonLambdaNNReal hp] using hlim

private lemma altMeasure_badAltTotalCount_pos_le_add {p n : ℕ} [Fact p.Prime] :
    (uniformAltBilinMeasure p n (n - 3)).real {B | 0 < badAltTotalCount n B} ≤
      (uniformAltBilinMeasure p n (n - 3)).real {B | 0 < badAltSubspaceCount 3 B} +
        (uniformAltBilinMeasure p n (n - 3)).real {B | 0 < badAltHighDimCount n B} := by
  refine (measureReal_mono (fun B hB ↦ ?_) (measure_ne_top _ _)).trans
    (altMeasure_union_le p n (n - 3) _ _)
  simp only [Set.mem_ofPred_eq, Set.mem_union, badAltTotalCount_def] at hB ⊢; omega

private lemma altMeasure_badAltThreeCount_pos_le_bonferroni {p n : ℕ} [Fact p.Prime] (hn : 4 ≤ n)
    (m : ℕ) :
    (uniformAltBilinMeasure p n (n - 3)).real {B | 0 < badAltSubspaceCount 3 B} ≤
      ∑ k ∈ Finset.Icc 1 (2 * m + 1),
        (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
          factorialMoment (fun B ↦ (badAltSubspaceCount 3 B : ℝ)) k
            (uniformAltBilinMeasure p n (n - 3)) := by
  let S3 := dimSubspaceFinset p n 3
  let A : Submodule (ZMod p) (Fin n → ZMod p) → Set (AltMod p n (n - 3)) :=
    fun H ↦ {B | bilinSpan B.1 H = ⊥}
  have hevent : {B : AltMod p n (n - 3) | 0 < badAltSubspaceCount 3 B} = ⋃ H ∈ S3, A H := by
    ext B
    simp only [Set.mem_ofPred_eq, badAltThreeCount_eq_sum_indicator hn, Set.mem_iUnion, exists_prop,
      A]
    refine ⟨fun hpos ↦ ?_, fun ⟨H, hH, hbot⟩ ↦ ?_⟩
    · obtain ⟨H, hH, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      exact ⟨H, hH, by_contra fun hnbot ↦ by simp [hnbot] at hne⟩
    · have h1 : Set.indicator {B' : AltMod p n (n - 3) | bilinSpan B'.1 H = ⊥} 1 B = 1 := by
        simp [hbot]
      have hle := Finset.single_le_sum
        (f := fun H' ↦ Set.indicator {B' : AltMod p n (n - 3) | bilinSpan B'.1 H' = ⊥} 1 B)
        (fun _ _ ↦ Nat.zero_le _) hH
      rw [h1] at hle; exact lt_of_lt_of_le Nat.zero_lt_one hle
  rw [hevent]
  refine (bonferroni_union_upper (P := uniformAltBilinMeasure p n (n - 3)) S3 (A := A)
    (fun _ _ ↦ trivial) m).trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hfm : factorialMoment (fun B ↦ (badAltSubspaceCount 3 B : ℝ)) k
      (uniformAltBilinMeasure p n (n - 3)) =
      (k.factorial : ℝ) * ∑ t ∈ S3.powersetCard k,
        (uniformAltBilinMeasure p n (n - 3)).real (⋂ H ∈ t, A H) := by
    simp_rw [badAltThreeCount_eq_sum_indicator hn]
    exact factorialMoment_sum_indicator_eq_powersetCard (A := A) S3 (fun _ _ ↦ trivial) k
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [hfm]; field_simp [hk_ne]

/-- $K = 3$ Bonferroni upper bound for $\Pr(N_3 + N_{\ge 4} > 0)$ when $n \ge 5$. -/
theorem probReal_badAltTotalCount_pos_le_bonferroni_three {p n : ℕ} [Fact p.Prime] (hn : 5 ≤ n) :
    (uniformAltBilinMeasure p n (n - 3)).real {B | 0 < badAltTotalCount n B} ≤
      (∑ k ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
          ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹) +
        (1 / 6 : ℝ) * (∑ d ∈ Finset.Icc 3 8,
          qBinom (p : ℝ) n d * qBinom (p : ℝ) d 3 ^ 3 * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹) +
        16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ := by
  have hsub := altMeasure_badAltTotalCount_pos_le_add (p := p) (n := n)
  have h3 := altMeasure_badAltThreeCount_pos_le_bonferroni (p := p) (by omega : 4 ≤ n) 1
  have h13 : (∑ k ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
      factorialMoment (fun B ↦ (badAltSubspaceCount 3 B : ℝ)) k
        (uniformAltBilinMeasure p n (n - 3))) ≤
      (∑ k ∈ Finset.Icc 1 3, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
        ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹) +
      (1 / 6 : ℝ) * (∑ d ∈ Finset.Icc 3 8,
        qBinom (p : ℝ) n d * qBinom (p : ℝ) d 3 ^ 3 * ((p : ℝ) ^ ((n - 3) * (d + 1)))⁻¹) := by
    rw [show (Finset.Icc 1 3 : Finset ℕ) = {1, 2, 3} by ext k; simp; omega,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have ht1 :=
      factorialMoment_badAltThreeCount_le_of_le_one (p := p) (by omega : 4 ≤ n) (le_refl 1)
    have ht2 := factorialMoment_badAltThreeCount_lower (p := p) (by omega : 4 ≤ n) (k := 2)
    have ht3 :=
      factorialMoment_badAltThreeCount_upper (p := p) (by omega : 4 ≤ n) (by decide : 2 ≤ 3)
    norm_num [Nat.factorial] at ht1 ht2 ht3 ⊢; linarith
  have hge4 := probReal_badAltHighDimCount_pos_le (p := p) hn; linarith

/-- $K = 9$ Bonferroni upper bound for $\Pr(N_3 + N_{\ge 4} > 0)$ when $n \ge 5$. -/
theorem probReal_badAltTotalCount_pos_le_bonferroni_nine {p n : ℕ} [Fact p.Prime] (hn : 5 ≤ n) :
    (uniformAltBilinMeasure p n (n - 3)).real {B | 0 < badAltTotalCount n B} ≤
      (∑ k ∈ Finset.Icc 1 9, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
          ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹) +
        (∑ k ∈ ({3, 5, 7, 9} : Finset ℕ),
          ((3 * k - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) / (k.factorial : ℝ) *
            (p : ℝ) ^ (-(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ))) +
        16 * ((n - 4 : ℕ) : ℝ) * ((p : ℝ) ^ (n - 4))⁻¹ := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hsub := altMeasure_badAltTotalCount_pos_le_add (p := p) (n := n)
  have h3 := altMeasure_badAltThreeCount_pos_le_bonferroni (p := p) (by omega : 4 ≤ n) 4
  have hpart : (Finset.Icc 1 9 : Finset ℕ) = ({1} ∪ {3, 5, 7, 9} ∪ {2, 4, 6, 8} : Finset ℕ) := by
    ext k; simp; omega
  have hdisj1 : Disjoint ({1} ∪ {3, 5, 7, 9} : Finset ℕ) ({2, 4, 6, 8} : Finset ℕ) := by
    rw [Finset.disjoint_left]; intro k; simp; omega
  have hdisj2 : Disjoint ({1} : Finset ℕ) ({3, 5, 7, 9} : Finset ℕ) := by
    rw [Finset.disjoint_left]; intro k; simp; omega
  have h19 : (∑ k ∈ Finset.Icc 1 9, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
      factorialMoment (fun B ↦ (badAltSubspaceCount 3 B : ℝ)) k
        (uniformAltBilinMeasure p n (n - 3))) ≤
      (∑ k ∈ Finset.Icc 1 9, (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
        ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹) +
      (∑ k ∈ ({3, 5, 7, 9} : Finset ℕ),
        ((3 * k - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) / (k.factorial : ℝ) *
          (p : ℝ) ^ (-(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ))) := by
    rw [hpart, Finset.sum_union hdisj1, Finset.sum_union hdisj2,
      Finset.sum_union hdisj1, Finset.sum_union hdisj2]
    have h1 : (∑ k ∈ ({1} : Finset ℕ), (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
        factorialMoment (fun B ↦ (badAltSubspaceCount 3 B : ℝ)) k
          (uniformAltBilinMeasure p n (n - 3))) ≤
        ∑ k ∈ ({1} : Finset ℕ), (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
          ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ := by
      simp only [Finset.sum_singleton, Nat.sub_self, pow_zero, Nat.factorial_one, Nat.cast_one,
        div_one, one_mul]
      exact factorialMoment_badAltThreeCount_le_of_le_one (by omega : 4 ≤ n) (le_refl (1 : ℕ))
    have hodd : (∑ k ∈ ({3, 5, 7, 9} : Finset ℕ), (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
        factorialMoment (fun B ↦ (badAltSubspaceCount 3 B : ℝ)) k
          (uniformAltBilinMeasure p n (n - 3))) ≤
        (∑ k ∈ ({3, 5, 7, 9} : Finset ℕ), (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
          ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹) +
        (∑ k ∈ ({3, 5, 7, 9} : Finset ℕ),
          ((3 * k - 3 : ℕ) : ℝ) * (4 : ℝ) ^ (k + 1) / (k.factorial : ℝ) *
            (p : ℝ) ^ (-(n : ℤ) + 3 - 9 * (k : ℤ) + (9 * ((k : ℤ) + 1) ^ 2 / 4 : ℤ))) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_odd : (-1 : ℝ) ^ (k - 1) = 1 := by fin_cases hk <;> norm_num
      have hk2 : 2 ≤ k := by fin_cases hk <;> omega
      have hu := (factorialMoment_badAltThreeCount_upper (p := p) (by omega : 4 ≤ n) hk2).trans
        (add_le_add_right (sum_prop41_qBinom_error_bound_le (p := p) (n := n) (k := k)
          hp (by omega) hk2) _)
      rw [hk_odd, one_div]
      exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans_eq (by ring)
    have heven : (∑ k ∈ ({2, 4, 6, 8} : Finset ℕ), (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
        factorialMoment (fun B ↦ (badAltSubspaceCount 3 B : ℝ)) k
          (uniformAltBilinMeasure p n (n - 3))) ≤
        ∑ k ∈ ({2, 4, 6, 8} : Finset ℕ), (-1 : ℝ) ^ (k - 1) / (k.factorial : ℝ) *
          ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) * ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ := by
      refine Finset.sum_le_sum fun k hk ↦ ?_
      have hk_even : (-1 : ℝ) ^ (k - 1) = -1 := by fin_cases hk <;> norm_num
      have hl := factorialMoment_badAltThreeCount_lower (p := p) (by omega : 4 ≤ n) (k := k)
      rw [hk_even]
      have hmul := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (k.factorial : ℝ)⁻¹)
      linarith [show (-1 : ℝ) / (k.factorial : ℝ) *
        factorialMoment (fun B ↦ (badAltSubspaceCount 3 B : ℝ)) k
          (uniformAltBilinMeasure p n (n - 3)) =
        -((k.factorial : ℝ)⁻¹ * factorialMoment (fun B ↦ (badAltSubspaceCount 3 B : ℝ)) k
          (uniformAltBilinMeasure p n (n - 3))) by ring,
        show (-1 : ℝ) / (k.factorial : ℝ) * ((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) *
          ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹ =
        -((k.factorial : ℝ)⁻¹ * (((Nat.descFactorial (qBinom p n 3) k : ℕ) : ℝ) *
          ((p : ℝ) ^ ((n - 3) * (3 * k)))⁻¹)) by ring]
    linarith
  have hge4 := probReal_badAltHighDimCount_pos_le (p := p) hn; linarith

/-- Proposition 4.1(3): $\Pr(\exists H \text{ bad}) < 1$ when $(p \ge 13 \wedge n \ge 12)$ or
$(p \ge 2 \wedge n \ge 160)$. -/
theorem probReal_badAltTotalCount_pos_lt_one {p n : ℕ} [Fact p.Prime]
    (hpn : (13 ≤ p ∧ 12 ≤ n) ∨ (2 ≤ p ∧ 160 ≤ n)) :
    (uniformAltBilinMeasure p n (n - 3)).real {B | 0 < badAltTotalCount n B} < 1 := by
  rcases hpn with ⟨hp, hn⟩ | ⟨hp, hn⟩
  · exact (probReal_badAltTotalCount_pos_le_bonferroni_three (by omega)).trans_lt
      (bonferroni_bound_large_prime_lt_one hp hn)
  · exact (probReal_badAltTotalCount_pos_le_bonferroni_nine (by omega)).trans_lt
      (bonferroni_bound_large_dim_lt_one hp hn)

/-- Proposition 4.1(3) existence theorem: when $(p \ge 13 \wedge n \ge 12)$ or
$(p \ge 2 \wedge n \ge 160)$, there exists $B \in \mathrm{Alt}(\mathbb{F}_p^n, \mathbb{F}_p^{n-3})$
with no bad proper subspaces. -/
theorem exists_no_badAltSubspace {p n : ℕ} [Fact p.Prime]
    (hpn : (13 ≤ p ∧ 12 ≤ n) ∨ (2 ≤ p ∧ 160 ≤ n)) :
    ∃ B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 3) → ZMod p),
      ∀ H : Submodule (ZMod p) (Fin n → ZMod p), H < ⊤ →
        Module.finrank (ZMod p)
            ((Fin (n - 3) → ZMod p) ⧸
              bilinSpan (B : LinearMap.BilinMap (ZMod p) (Fin n → ZMod p)
                (Fin (n - 3) → ZMod p)) H) <
          Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ H) := by
  have hn5 : 5 ≤ n := by omega
  have hlt := probReal_badAltTotalCount_pos_lt_one (p := p) hpn
  have hcompl : {B : AltMod p n (n - 3) | 0 < badAltTotalCount n B}ᶜ =
      {B | badAltTotalCount n B = 0} := by ext B; simp [Nat.pos_iff_ne_zero]
  have hpos : 0 < (uniformAltBilinMeasure p n (n - 3)).real {B | badAltTotalCount n B = 0} := by
    rw [← hcompl, altMeasure_compl_eq_one_sub]; linarith
  obtain ⟨B, hB⟩ := nonempty_of_measureReal_ne_zero hpos.ne'
  rw [Set.mem_ofPred_eq, badAltTotalCount_eq_zero_iff hn5] at hB
  refine ⟨B, fun H hH ↦ ?_⟩
  have hnbad := hB H; rw [isBadAltSubspace_def] at hnbad; push Not at hnbad; exact hnbad hH

/-- Proposition 4.1(3) asymptotic limit: avoidance probability tends to $e^{-\lambda_p}$. -/
theorem tendsto_probReal_no_badAltSubspace_atTop (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ ↦
        (uniformAltBilinMeasure p n (n - 3)).real
          {B | ∀ H : Submodule (ZMod p) (Fin n → ZMod p), ¬ IsBadAltSubspace B H})
      atTop (𝓝 (Real.exp (-poissonLambda p))) := by
  have h3 := tendsto_probReal_badAltThreeCount_eq_zero p
  have hge4 := tendsto_probReal_badAltHighDimCount_pos_atTop_n p
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using h3.sub hge4) h3 ?_ ?_
  · filter_upwards [eventually_ge_atTop 5] with n hn
    have heq : {B : AltMod p n (n - 3) | ∀ H, ¬ IsBadAltSubspace B H} =
        {B | badAltTotalCount n B = 0} := by ext B; exact (badAltTotalCount_eq_zero_iff hn B).symm
    have hsub : {B : AltMod p n (n - 3) | badAltSubspaceCount 3 B = 0} ⊆
        {B | badAltTotalCount n B = 0} ∪ {B | 0 < badAltHighDimCount n B} := by
      intro B hB; simp only [Set.mem_ofPred_eq, Set.mem_union, badAltTotalCount_def] at hB ⊢; omega
    have hm := (measureReal_mono hsub (measure_ne_top _ _)).trans
      (altMeasure_union_le p n (n - 3) _ _)
    rw [heq]; linarith
  · filter_upwards [eventually_ge_atTop 5] with n hn
    refine measureReal_mono (fun B hB ↦ ?_) (measure_ne_top _ _)
    simp only [Set.mem_ofPred_eq] at hB ⊢
    have h0 := (badAltTotalCount_eq_zero_iff hn B).mpr hB
    simp only [badAltTotalCount_def, Nat.add_eq_zero_iff] at h0; exact h0.1

end Proposition41

section Proposition43

/-- Proper subspace $H < \mathbb{F}_p^n$ bad for $(B, F)$ when
$\dim(\mathbb{F}_p^{n-2} / (B(H, H) + F(H))) \ge \dim(\mathbb{F}_p^n / H)$. -/
def IsBadAltWithLinear {p n : ℕ} [Fact p.Prime]
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 2) → ZMod p))
    (F : (Fin n → ZMod p) →ₗ[ZMod p] (Fin (n - 2) → ZMod p))
    (H : Submodule (ZMod p) (Fin n → ZMod p)) : Prop :=
  H < ⊤ ∧ Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ H) ≤ Module.finrank (ZMod p)
    ((Fin (n - 2) → ZMod p) ⧸
      (bilinSpan (B : LinearMap.BilinMap (ZMod p) (Fin n → ZMod p) (Fin (n - 2) → ZMod p)) H ⊔
        H.map F))

/-- Definitional unfolding of `IsBadAltWithLinear`. -/
theorem isBadAltWithLinear_def {p n : ℕ} [Fact p.Prime]
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 2) → ZMod p))
    (F : (Fin n → ZMod p) →ₗ[ZMod p] (Fin (n - 2) → ZMod p))
    (H : Submodule (ZMod p) (Fin n → ZMod p)) :
    IsBadAltWithLinear B F H ↔ H < ⊤ ∧ Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ H) ≤
      Module.finrank (ZMod p) ((Fin (n - 2) → ZMod p) ⧸
        (bilinSpan (B : LinearMap.BilinMap (ZMod p) (Fin n → ZMod p) (Fin (n - 2) → ZMod p)) H ⊔
          H.map F)) :=
  Iff.rfl

private lemma finrank_ker_surjective_two {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    {F : (Fin n → ZMod p) →ₗ[ZMod p] (Fin (n - 2) → ZMod p)} (hF : Function.Surjective F) :
    Module.finrank (ZMod p) (LinearMap.ker F) = 2 := by
  have hrk := F.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hF, finrank_top, Module.finrank_fin_fun,
    Module.finrank_fin_fun] at hrk; omega

private lemma finrank_map_add_finrank_inf_ker {p n : ℕ} [Fact p.Prime]
    (F : (Fin n → ZMod p) →ₗ[ZMod p] (Fin (n - 2) → ZMod p))
    (H : Submodule (ZMod p) (Fin n → ZMod p)) :
    Module.finrank (ZMod p) (H.map F) + Module.finrank (ZMod p) ↥(H ⊓ LinearMap.ker F) =
      Module.finrank (ZMod p) H := by
  have hrk := (F.domRestrict H).finrank_range_add_finrank_ker
  have hrange : LinearMap.range (F.domRestrict H) = H.map F := by ext w; simp [Submodule.mem_map]
  have hker : Module.finrank (ZMod p) (LinearMap.ker (F.domRestrict H)) =
      Module.finrank (ZMod p) ↥(H ⊓ LinearMap.ker F) := by
    have heq : LinearMap.ker (F.domRestrict H) = (H ⊓ LinearMap.ker F).comap H.subtype := by
      ext ⟨x, hx⟩; simp
    rw [heq]; exact (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq
  rwa [hrange, hker] at hrk

/-- Characterization `IsBadAltWithLinear B F H ↔ H < ⊤ ∧ B(H, H) ≤ F(H) ∧ ker F ≤ H`. -/
theorem isBadAltWithLinear_iff {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n)
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 2) → ZMod p))
    {F : (Fin n → ZMod p) →ₗ[ZMod p] (Fin (n - 2) → ZMod p)} (hF : Function.Surjective F)
    (H : Submodule (ZMod p) (Fin n → ZMod p)) :
    IsBadAltWithLinear B F H ↔ H < ⊤ ∧ bilinSpan
      (B : LinearMap.BilinMap (ZMod p) (Fin n → ZMod p) (Fin (n - 2) → ZMod p)) H ≤ H.map F ∧
      LinearMap.ker F ≤ H := by
  rw [isBadAltWithLinear_def]; refine and_congr_right fun _ ↦ ?_
  have h1 := Submodule.finrank_quotient_add_finrank H
  have h2 := Submodule.finrank_quotient_add_finrank (bilinSpan B.1 H ⊔ H.map F)
  rw [Module.finrank_fin_fun] at h1 h2
  have hker2 := finrank_ker_surjective_two hn hF
  have hmap_ker := finrank_map_add_finrank_inf_ker F H
  have hinf_le : Module.finrank (ZMod p) ↥(H ⊓ LinearMap.ker F) ≤ 2 := by
    have hm := Submodule.finrank_mono (inf_le_right : H ⊓ LinearMap.ker F ≤ LinearMap.ker F); omega
  have hsup_ge : Module.finrank (ZMod p) (H.map F) ≤
      Module.finrank (ZMod p) ↥(bilinSpan B.1 H ⊔ H.map F) := Submodule.finrank_mono le_sup_right
  refine ⟨fun hle ↦ ?_, fun ⟨hB_le, hker_le⟩ ↦ ?_⟩
  · exact ⟨sup_eq_right.mp (Submodule.eq_of_le_of_finrank_eq le_sup_right (by omega)).symm,
      inf_eq_right.mp (Submodule.eq_of_le_of_finrank_eq inf_le_right (by omega))⟩
  · rw [sup_eq_right.mpr hB_le] at h2 ⊢; rw [inf_eq_right.mpr hker_le, hker2] at hmap_ker; omega

private lemma probReal_exists_badAltWithLinear_two {p : ℕ} [Fact p.Prime]
    {F : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin (2 - 2) → ZMod p)} (hF : Function.Surjective F) :
    (uniformAltBilinMeasure p 2 (2 - 2)).real
        {B | ∃ H : Submodule (ZMod p) (Fin 2 → ZMod p), IsBadAltWithLinear B F H} = 0 := by
  have hemp : {B : AltMod p 2 (2 - 2) | ∃ H, IsBadAltWithLinear B F H} = ∅ := by
    ext B; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro H hH
    obtain ⟨hH_top, _, hker_le⟩ := (isBadAltWithLinear_iff (le_refl 2) B hF H).mp hH
    have hker_top : LinearMap.ker F = ⊤ := Submodule.eq_top_of_finrank_eq
      (by rw [finrank_ker_surjective_two (le_refl 2) hF, Module.finrank_fin_fun])
    rw [hker_top, top_le_iff] at hker_le; exact ne_of_lt hH_top hker_le
  rw [hemp, measureReal_empty]

/-- For $n = 3$ and surjective $F$, a bad subspace exists iff $B(\ker F, \ker F) = \bot$. -/
theorem isBadAltWithLinear_three_iff {p : ℕ} [Fact p.Prime]
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin 3 → ZMod p) (Fin (3 - 2) → ZMod p))
    {F : (Fin 3 → ZMod p) →ₗ[ZMod p] (Fin (3 - 2) → ZMod p)} (hF : Function.Surjective F) :
    (∃ H : Submodule (ZMod p) (Fin 3 → ZMod p), IsBadAltWithLinear B F H) ↔
      bilinSpan (B : LinearMap.BilinMap (ZMod p) (Fin 3 → ZMod p) (Fin (3 - 2) → ZMod p))
        (LinearMap.ker F) = ⊥ := by
  have hker2 := finrank_ker_surjective_two (by decide : 2 ≤ 3) hF
  have hker_lt : LinearMap.ker F < ⊤ := by
    rw [lt_top_iff_ne_top]; intro htop
    have hdim := congrArg (fun M : Submodule (ZMod p) (Fin 3 → ZMod p) ↦ Module.finrank (ZMod p) M)
      htop
    rw [hker2, finrank_top, Module.finrank_fin_fun] at hdim; omega
  have hkermap : (LinearMap.ker F).map F = ⊥ := by
    ext w; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_bot]
    exact ⟨by rintro ⟨y, hy0, rfl⟩; exact hy0, fun h ↦ ⟨0, by simp, by simp [h]⟩⟩
  refine ⟨fun ⟨H, hH⟩ ↦ ?_, fun hbot ↦ ⟨LinearMap.ker F, ?_⟩⟩
  · obtain ⟨hH_top, hB_le, hker_le⟩ := (isBadAltWithLinear_iff (by decide) B hF H).mp hH
    have hH_lt : Module.finrank (ZMod p) H < 3 := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_lt hH_top.ne
    have hH_ge : 2 ≤ Module.finrank (ZMod p) H := hker2 ▸ Submodule.finrank_mono hker_le
    have hH_eq : LinearMap.ker F = H := Submodule.eq_of_le_of_finrank_eq hker_le (by omega)
    rw [← hH_eq, hkermap, le_bot_iff] at hB_le; exact hB_le
  · rw [isBadAltWithLinear_iff (by decide) B hF]; exact ⟨hker_lt, by simp [hbot]⟩

private lemma probReal_exists_badAltWithLinear_three {p : ℕ} [Fact p.Prime]
    {F : (Fin 3 → ZMod p) →ₗ[ZMod p] (Fin (3 - 2) → ZMod p)} (hF : Function.Surjective F) :
    (uniformAltBilinMeasure p 3 (3 - 2)).real
        {B | ∃ H : Submodule (ZMod p) (Fin 3 → ZMod p), IsBadAltWithLinear B F H} = (p : ℝ)⁻¹ := by
  have hset : {B : AltMod p 3 (3 - 2) | ∃ H, IsBadAltWithLinear B F H} =
      {B : AltMod p 3 (3 - 2) | bilinSpan B.1 (LinearMap.ker F) ≤ ⊥} := by
    ext B; simp only [Set.mem_ofPred_eq, le_bot_iff]; exact isBadAltWithLinear_three_iff B hF
  have hker2 := finrank_ker_surjective_two (by decide : 2 ≤ 3) hF
  rw [hset, probReal_bilinSpan_le p 3 (3 - 2) (LinearMap.ker F) hker2 ⊥ (finrank_bot _ _)]
  norm_num

/-- Union bound for Proposition 4.4 when $n \ge 4$:
$\Pr(\exists H,\, H\text{ bad for }(B, F)) \le 4 p^{-(n - 2)} + 4(n - 3)p^{-2(n - 3)}$. -/
theorem probReal_exists_badAltWithLinear_le {p n : ℕ} [Fact p.Prime] (hn : 4 ≤ n)
    {F : (Fin n → ZMod p) →ₗ[ZMod p] (Fin (n - 2) → ZMod p)} (hF : Function.Surjective F) :
    (uniformAltBilinMeasure p n (n - 2)).real
        {B | ∃ H : Submodule (ZMod p) (Fin n → ZMod p), IsBadAltWithLinear B F H} ≤
      4 * ((p : ℝ) ^ (n - 2))⁻¹ + 4 * ((n - 3 : ℕ) : ℝ) * ((p : ℝ) ^ (2 * (n - 3)))⁻¹ := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hker2 := finrank_ker_surjective_two (by omega : 2 ≤ n) hF
  let Sh (h : ℕ) := Finset.univ.filter (fun H : Submodule (ZMod p) (Fin n → ZMod p) ↦
    LinearMap.ker F ≤ H ∧ H ≤ ⊤ ∧ Module.finrank (ZMod p) H = h)
  have hsub : {B : AltMod p n (n - 2) | ∃ H, IsBadAltWithLinear B F H} ⊆
      ⋃ h ∈ Finset.Icc 2 (n - 1), ⋃ H ∈ Sh h, {B | bilinSpan B.1 H ≤ H.map F} := by
    intro B ⟨H, hH⟩
    obtain ⟨hH_top, hB_le, hker_le⟩ := (isBadAltWithLinear_iff (by omega) B hF H).mp hH
    have hlt_n : Module.finrank (ZMod p) H < n := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_lt hH_top.ne
    have hge2 : 2 ≤ Module.finrank (ZMod p) H := hker2 ▸ Submodule.finrank_mono hker_le
    rw [Set.mem_iUnion₂]
    refine ⟨Module.finrank (ZMod p) H, Finset.mem_Icc.mpr ⟨hge2, by omega⟩, ?_⟩
    rw [Set.mem_iUnion₂]
    exact ⟨H, Finset.mem_filter.mpr ⟨Finset.mem_univ H, hker_le, le_top, rfl⟩, hB_le⟩
  have hterm_h : ∀ h ∈ Finset.Icc 2 (n - 1),
      (uniformAltBilinMeasure p n (n - 2)).real
          (⋃ H ∈ Sh h, {B | bilinSpan B.1 H ≤ H.map F}) ≤
        4 * ((p : ℝ) ^ ((h - 2) * (n - h)) * ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹) := by
    intro h hh; rw [Finset.mem_Icc] at hh
    have hH_prob : ∀ H ∈ Sh h,
        (uniformAltBilinMeasure p n (n - 2)).real {B | bilinSpan B.1 H ≤ H.map F} =
          ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹ := by
      intro H hH; rw [Finset.mem_filter] at hH
      have hmap_dim : Module.finrank (ZMod p) (H.map F) = h - 2 := by
        have hm := finrank_map_add_finrank_inf_ker F H
        rw [inf_eq_right.mpr hH.2.1, hker2, hH.2.2.2] at hm; omega
      rw [probReal_bilinSpan_le p n (n - 2) H hH.2.2.2 (H.map F) hmap_dim,
        show (n - 2) - (h - 2) = n - h by omega]
    have hSh_card : ((Sh h).card : ℝ) = qBinom (p : ℝ) (n - 2) (h - 2) := by
      have hc := Submodule.card_le_and_le_and_finrank_eq (F := ZMod p) (V := Fin n → ZMod p)
        (u := LinearMap.ker F) (a := ⊤) le_top (h - 2)
      have hfilter_eq : Sh h = Finset.univ.filter (fun H : Submodule (ZMod p) (Fin n → ZMod p) ↦
          LinearMap.ker F ≤ H ∧ H ≤ ⊤ ∧
            Module.finrank (ZMod p) H = Module.finrank (ZMod p) (LinearMap.ker F) + (h - 2)) := by
        ext H; simp only [Sh, Finset.mem_filter, Finset.mem_univ, true_and, hker2]
        have hh2 : 2 ≤ h := hh.1
        exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by omega⟩⟩
      rw [hfilter_eq, hc, ZMod.card, finrank_top, Module.finrank_fin_fun, hker2]
      exact (Nat.castRingHom ℝ).map_qBinom p (n - 2) (h - 2)
    have hqb := qBinom_le_four_mul_pow hp (n - 2) (h - 2)
    rw [show (n - 2) - (h - 2) = n - h by omega] at hqb
    calc (uniformAltBilinMeasure p n (n - 2)).real
            (⋃ H ∈ Sh h, {B | bilinSpan B.1 H ≤ H.map F})
        ≤ ∑ H ∈ Sh h, (uniformAltBilinMeasure p n (n - 2)).real
            {B | bilinSpan B.1 H ≤ H.map F} :=
          altMeasure_biUnion_finset_le p n (n - 2) (Sh h) _
      _ = qBinom (p : ℝ) (n - 2) (h - 2) * ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹ := by
          rw [Finset.sum_congr rfl hH_prob, Finset.sum_const, nsmul_eq_mul, hSh_card]
      _ ≤ (4 * (p : ℝ) ^ ((h - 2) * (n - h))) * ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹ :=
          mul_le_mul_of_nonneg_right hqb (by positivity)
      _ = 4 * ((p : ℝ) ^ ((h - 2) * (n - h)) * ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹) := by ring
  calc (uniformAltBilinMeasure p n (n - 2)).real
        {B | ∃ H : Submodule (ZMod p) (Fin n → ZMod p), IsBadAltWithLinear B F H}
      ≤ (uniformAltBilinMeasure p n (n - 2)).real
          (⋃ h ∈ Finset.Icc 2 (n - 1), ⋃ H ∈ Sh h, {B | bilinSpan B.1 H ≤ H.map F}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ h ∈ Finset.Icc 2 (n - 1), (uniformAltBilinMeasure p n (n - 2)).real
          (⋃ H ∈ Sh h, {B | bilinSpan B.1 H ≤ H.map F}) :=
        altMeasure_biUnion_finset_le p n (n - 2) (Finset.Icc 2 (n - 1)) _
    _ ≤ ∑ h ∈ Finset.Icc 2 (n - 1),
          4 * ((p : ℝ) ^ ((h - 2) * (n - h)) * ((p : ℝ) ^ (h.choose 2 * (n - h)))⁻¹) :=
        Finset.sum_le_sum hterm_h
    _ ≤ 4 * ((p : ℝ) ^ (n - 2))⁻¹ + 4 * ((n - 3 : ℕ) : ℝ) * ((p : ℝ) ^ (2 * (n - 3)))⁻¹ :=
        sum_prop43_bound_le hp hn

/-- Proposition 4.4: for odd prime $p$, $n \ge 2$, and surjective $F$,
$\Pr(\exists H \text{ bad for }(B, F)) < 1$. -/
theorem probReal_exists_badAltWithLinear_lt_one {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hn : 2 ≤ n) {F : (Fin n → ZMod p) →ₗ[ZMod p] (Fin (n - 2) → ZMod p)}
    (hF : Function.Surjective F) :
    (uniformAltBilinMeasure p n (n - 2)).real
        {B | ∃ H : Submodule (ZMod p) (Fin n → ZMod p), IsBadAltWithLinear B F H} < 1 := by
  have hp3 : 3 ≤ p := by have hp := (Fact.out : p.Prime).two_le; omega
  rcases eq_or_lt_of_le hn with rfl | hn3
  · rw [probReal_exists_badAltWithLinear_two hF]; exact zero_lt_one
  · rcases eq_or_lt_of_le (show 3 ≤ n by omega) with rfl | hn4
    · rw [probReal_exists_badAltWithLinear_three hF]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < p))
    · exact (probReal_exists_badAltWithLinear_le (by omega : 4 ≤ n) hF).trans_lt
        (prop43_bound_lt_one hp3 (by omega : 4 ≤ n))

/-- Proposition 4.4 existence theorem: for odd prime $p$, $n \ge 2$, and surjective $F$, there
exists $B \in \mathrm{Alt}(\mathbb{F}_p^n, \mathbb{F}_p^{n-2})$ with no bad subspaces. -/
theorem exists_no_badAltWithLinear {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    {F : (Fin n → ZMod p) →ₗ[ZMod p] (Fin (n - 2) → ZMod p)} (hF : Function.Surjective F) :
    ∃ B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin (n - 2) → ZMod p),
      ∀ H : Submodule (ZMod p) (Fin n → ZMod p), ¬ IsBadAltWithLinear B F H := by
  have hlt := probReal_exists_badAltWithLinear_lt_one hp2 hn hF
  have hcompl : {B : AltMod p n (n - 2) | ∃ H, IsBadAltWithLinear B F H}ᶜ =
      {B | ∀ H, ¬ IsBadAltWithLinear B F H} := by ext B; simp
  have hpos : 0 < (uniformAltBilinMeasure p n (n - 2)).real
      {B | ∀ H, ¬ IsBadAltWithLinear B F H} := by
    rw [← hcompl, altMeasure_compl_eq_one_sub]; linarith
  exact nonempty_of_measureReal_ne_zero hpos.ne'

private lemma probReal_no_badAltWithLinear_eq_one_sub (p n : ℕ) [Fact p.Prime]
    (F : (Fin n → ZMod p) →ₗ[ZMod p] (Fin (n - 2) → ZMod p)) :
    (uniformAltBilinMeasure p n (n - 2)).real
        {B | ∀ H : Submodule (ZMod p) (Fin n → ZMod p), ¬ IsBadAltWithLinear B F H} =
      1 - (uniformAltBilinMeasure p n (n - 2)).real
        {B | ∃ H : Submodule (ZMod p) (Fin n → ZMod p), IsBadAltWithLinear B F H} := by
  have hcompl : {B : AltMod p n (n - 2) | ∃ H, IsBadAltWithLinear B F H}ᶜ =
      {B | ∀ H, ¬ IsBadAltWithLinear B F H} := by ext B; simp
  rw [← hcompl, altMeasure_compl_eq_one_sub]

/-- Proposition 4.4 limit in $n$: avoidance probability tends to $1$ as $n \to \infty$. -/
theorem tendsto_probReal_no_badAltWithLinear_atTop_n (p : ℕ) [Fact p.Prime]
    (F : ∀ n : ℕ, (Fin n → ZMod p) →ₗ[ZMod p] (Fin (n - 2) → ZMod p))
    (hF : ∀ n : ℕ, Function.Surjective (F n)) :
    Tendsto (fun n : ℕ ↦
        (uniformAltBilinMeasure p n (n - 2)).real
          {B | ∀ H : Submodule (ZMod p) (Fin n → ZMod p), ¬ IsBadAltWithLinear B (F n) H})
      atTop (𝓝 1) := by
  have hex : Tendsto (fun n : ℕ ↦
      (uniformAltBilinMeasure p n (n - 2)).real
        {B | ∃ H : Submodule (ZMod p) (Fin n → ZMod p), IsBadAltWithLinear B (F n) H})
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_prop43_bound_atTop_n (Fact.out : p.Prime).two_le)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    exact probReal_exists_badAltWithLinear_le hn (hF n)
  simp_rw [probReal_no_badAltWithLinear_eq_one_sub]
  simpa using tendsto_const_nhds.sub hex

/-- Proposition 4.4 limit in $p$: avoidance probability tends to $1$ as $p \to \infty$. -/
theorem tendsto_probReal_no_badAltWithLinear_atTop_p {n : ℕ} (hn : 2 ≤ n)
    (F : ∀ p : Nat.Primes, (Fin n → ZMod p) →ₗ[ZMod p] (Fin (n - 2) → ZMod p))
    (hF : ∀ p : Nat.Primes, Function.Surjective (F p)) :
    Tendsto (fun p : Nat.Primes ↦
        (uniformAltBilinMeasure (p : ℕ) n (n - 2)).real
          {B | ∀ H : Submodule (ZMod p) (Fin n → ZMod p), ¬ IsBadAltWithLinear B (F p) H})
      atTop (𝓝 1) := by
  simp_rw [probReal_no_badAltWithLinear_eq_one_sub]
  suffices h0 : Tendsto (fun p : Nat.Primes ↦
      (uniformAltBilinMeasure (p : ℕ) n (n - 2)).real
        {B | ∃ H : Submodule (ZMod p) (Fin n → ZMod p), IsBadAltWithLinear B (F p) H})
      atTop (𝓝 0) by
    simpa using tendsto_const_nhds.sub h0
  rcases eq_or_lt_of_le hn with rfl | hn3
  · simp_rw [probReal_exists_badAltWithLinear_two (hF _)]
    exact tendsto_const_nhds
  · rcases eq_or_lt_of_le (show 3 ≤ n by omega) with rfl | hn4
    · simp_rw [probReal_exists_badAltWithLinear_three (hF _)]
      exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp
        tendsto_coe_natPrimes_atTop
    · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_prop43_bound_atTop_p (by omega : 4 ≤ n)).comp tendsto_coe_natPrimes_atTop)
        (Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (Eventually.of_forall fun _ ↦ probReal_exists_badAltWithLinear_le (by omega : 4 ≤ n) (hF _))

end Proposition43

end Papers.arxiv_2502_05821
