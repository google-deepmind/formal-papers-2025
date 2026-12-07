module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianira N. Alfarano, Sebastian Degen, "The
   polytope of all $q$-rank functions", arXiv:2505.08018, https://arxiv.org/abs/2505.08018v2.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.QMatroid.Paving
public import PaperLib.Combinatorics.QMatroid.Polymatroid
public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card
public import TauCeti.RingTheory.LaurentSeries.Puiseux.Basic

import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Characteristic Puiseux Polynomial of a Rational $q$-Polymatroid

Formalizes Section 7 of Alfarano and Degen,
*The polytope of all $q$-rank functions* (`arXiv:2505.08018`), over `TauCeti.puiseuxField ℂ`.

## Source correspondence

In `main.tex` (`\label{sec: Puiseux_polyn}`, lines 1121–1265):
- Lines 1125–1130: `puiseuxMonomial`, `puiseuxPow`, `puiseuxVar`, `IsTruncatedPuiseux`.
- Definition 7.1: `subspaceMoebius`, `sum_subspaceMoebius_le`,
  `ratRk`, `charPuiseux`, `qMatroidCharPoly`.
- Remark 7.2: `isTruncatedPuiseux_charPuiseux`,
  `charPuiseux_support_bounds`, `ratRk_top_mem_support_of_isFlat_bot`, `charPuiseux_coeff_int`,
  `charPuiseux_uniform_zero_zmod2_fin2`, `charPuiseux_loopFree_min_exp_counterexample`,
  `qMatroidCharPoly_eq_sum`, `charPuiseux_eq_sum_of_isDenominator_nat`,
  `charPuiseux_eq_of_latticeEquiv`, `charPuiseux_eq_of_equiv`.
- Example 7.3: `example73Subspace`, `example73PavingMatroid`,
  `qMatroidCharPoly_uniform_two_zmod2_fin3`, `qMatroidCharPoly_paving_zmod2_fin3`,
  `charPuiseux_convComb_zmod2_fin3`, `charPuiseux_convComb_zmod2_fin3_eq_first`,
  `charPuiseux_convComb_zmod2_fin3_eq_second`.
- Theorem 7.4:
  `charPuiseux_paving_convComb_eq_first`, `charPuiseux_paving_convComb_eq_second`, and
  `charPuiseux_paving_convComb_ne_at_top_dim`.
- Remark 7.5:
  `paving_collection_eq_flats_of_finrank`, `charPuiseux_paving_convComb_eq_first_flats`.

## Formalization notes

1. **Remark 7.2(a) (L1146)**: claims *"Its minimal exponent is always given by zero and its
   maximal exponent is $\rho(E)$."* This fails even for `M = U_{0,2}(2)`, where
   $\chi_{\mathcal{M}}(t) = 0$ has empty support (`charPuiseux_uniform_zero_zmod2_fin2`), and for
   loop-free positive-rank rational $q$-polymatroids such as
   $\frac{1}{2} \mathcal{M}_{\{\langle 01 \rangle\}} + \frac{1}{2} \mathcal{U}_{1,2}(2)$ on
   $\mathbb{F}_2^2$, where `M.IsFlat ⊥` and `M.rank = 1`, yet $\chi_{\mathcal{M}}(t) = t - t^{1/2}$
   has minimal exponent `1/2 ≠ 0` (`charPuiseux_loopFree_min_exp_counterexample`). The repaired
   sharp facts are `charPuiseux_support_bounds` (`0 ≤ e ≤ ρ(E)`) and
   `ratRk_top_mem_support_of_isFlat_bot` (`M.IsFlat ⊥ → ρ(E) ∈ support`).
2. **Theorem 7.4 setup (L1195)**: writes $1 \le k \le n$, whereas Proposition 5.1 (L740) and
   $p_{\mathcal{M}_i, E} = p_{\mathcal{M}, E} = k$ (L1232) require $1 \le k \le n - 1$. At
   $k = n = 2$ on $\mathbb{F}_2^2$ with $\mathcal{S}_1 = \{E\}$, $\mathcal{S}_2 = \emptyset$,
   and $\lambda = 1/2$, Proposition 5.1's rank formula yields $\mathcal{U}_{1,2}(2)$ and
   $\mathcal{U}_{2,2}(2)$, so $\chi_{\mathcal{M}}(t) = t^{3/2} - 3 t^{1/2} + 2$ differs from Theorem
   7.4(1)'s right-hand side $-t + 2 t^{1/2} - 1$ (`charPuiseux_paving_convComb_ne_at_top_dim`).
-/

public section

namespace Papers.arxiv_2505_08018

open Combinatorics Submodule

/-! ### 1. Truncated Puiseux Series and Rational-Exponent Monomials -/

/-- The monomial $c t^r$ in `TauCeti.puiseuxField ℂ`. -/
noncomputable def puiseuxMonomial (r : ℚ) (c : ℂ) : TauCeti.puiseuxField ℂ :=
  TauCeti.puiseuxField.single ℂ r c
theorem puiseuxMonomial_def (r : ℚ) (c : ℂ) :
    puiseuxMonomial r c = TauCeti.puiseuxField.single ℂ r c := by rfl
@[simp] theorem coe_puiseuxMonomial (r : ℚ) (c : ℂ) :
    (puiseuxMonomial r c : HahnSeries ℚ ℂ) = HahnSeries.single r c :=
  TauCeti.puiseuxField.coe_single r c
/-- The rational power $t^r$ in `TauCeti.puiseuxField ℂ`. -/
noncomputable def puiseuxPow (r : ℚ) : TauCeti.puiseuxField ℂ := TauCeti.puiseuxField.single ℂ r 1
theorem puiseuxPow_def (r : ℚ) : puiseuxPow r = TauCeti.puiseuxField.single ℂ r 1 := by rfl
@[simp] theorem coe_puiseuxPow (r : ℚ) :
    (puiseuxPow r : HahnSeries ℚ ℂ) = HahnSeries.single r 1 := TauCeti.puiseuxField.coe_single r 1
/-- The Puiseux indeterminate $t = t^1$ in `TauCeti.puiseuxField ℂ`. -/
noncomputable def puiseuxVar : TauCeti.puiseuxField ℂ := puiseuxPow 1
theorem puiseuxVar_def : puiseuxVar = puiseuxPow 1 := by rfl
@[simp] theorem coe_puiseuxVar : (puiseuxVar : HahnSeries ℚ ℂ) = HahnSeries.single 1 1 :=
  TauCeti.puiseuxField.coe_single 1 1
@[simp] theorem puiseuxPow_zero : puiseuxPow 0 = 1 := Subtype.ext (by simp)
/-- The unit rational power $t^1$ equals `puiseuxVar`. -/
theorem puiseuxPow_one : puiseuxPow 1 = puiseuxVar := by rfl
/-- Addition of rational exponents corresponds to multiplication of powers. -/
theorem puiseuxPow_add (r s : ℚ) : puiseuxPow (r + s) = puiseuxPow r * puiseuxPow s :=
  Subtype.ext (by simp [HahnSeries.single_mul_single])
/-- Natural-number exponents agree with powers of `puiseuxVar`. -/
theorem puiseuxPow_natCast (n : ℕ) : puiseuxPow (n : ℚ) = puiseuxVar ^ n :=
  Subtype.ext (by simp [puiseuxVar, puiseuxPow])
/-- Factorization of `puiseuxMonomial r c` as `algebraMap ℂ _ c * puiseuxPow r`. -/
theorem puiseuxMonomial_eq_mul (r : ℚ) (c : ℂ) :
    puiseuxMonomial r c = algebraMap ℂ (TauCeti.puiseuxField ℂ) c * puiseuxPow r := by
  rw [puiseuxMonomial, puiseuxPow, TauCeti.puiseuxField.algebraMap_mul_single, mul_one]
/-- Scalar-multiplication factorization $c t^r = c \bullet t^r$. -/
theorem puiseuxMonomial_eq_smul (r : ℚ) (c : ℂ) : puiseuxMonomial r c = c • puiseuxPow r := by
  rw [Algebra.smul_def, puiseuxMonomial_eq_mul]
@[simp] theorem puiseuxMonomial_zero_right (r : ℚ) : puiseuxMonomial r 0 = 0 := by
  simp [puiseuxMonomial]
@[simp] theorem puiseuxMonomial_one_right (r : ℚ) : puiseuxMonomial r 1 = puiseuxPow r := by rfl

/-- A Puiseux series $f \in \mathbb{C}\{\!\{t\}\!\}$ is *truncated* iff its support is finite. -/
def IsTruncatedPuiseux (f : TauCeti.puiseuxField ℂ) : Prop := (f : HahnSeries ℚ ℂ).support.Finite
theorem isTruncatedPuiseux_def (f : TauCeti.puiseuxField ℂ) :
    IsTruncatedPuiseux f ↔ (f : HahnSeries ℚ ℂ).support.Finite := Iff.rfl
@[simp] theorem isTruncatedPuiseux_zero : IsTruncatedPuiseux 0 := by simp [IsTruncatedPuiseux]
@[simp] theorem isTruncatedPuiseux_puiseuxMonomial (r : ℚ) (c : ℂ) :
    IsTruncatedPuiseux (puiseuxMonomial r c) :=
  (Set.finite_singleton r).subset
    (by rw [coe_puiseuxMonomial]; exact HahnSeries.support_single_subset)
@[simp] theorem isTruncatedPuiseux_puiseuxPow (r : ℚ) : IsTruncatedPuiseux (puiseuxPow r) :=
  isTruncatedPuiseux_puiseuxMonomial r 1
/-- Truncated Puiseux series are closed under addition. -/
theorem IsTruncatedPuiseux.add {f g : TauCeti.puiseuxField ℂ}
    (hf : IsTruncatedPuiseux f) (hg : IsTruncatedPuiseux g) : IsTruncatedPuiseux (f + g) :=
  (hf.union hg).subset (HahnSeries.support_add_subset _ _)
/-- Finite sums of truncated Puiseux series are truncated Puiseux series. -/
theorem isTruncatedPuiseux_sum {ι : Type*} (s : Finset ι) {g : ι → TauCeti.puiseuxField ℂ}
    (hg : ∀ i ∈ s, IsTruncatedPuiseux (g i)) : IsTruncatedPuiseux (∑ i ∈ s, g i) :=
  Finset.sum_induction g IsTruncatedPuiseux (fun _ _ ↦ IsTruncatedPuiseux.add)
    isTruncatedPuiseux_zero hg

/-! ### 2. Subspace Möbius Function and Characteristic Puiseux Polynomial -/

section SubspaceMoebius

/-- The Möbius value $\mu(\langle 0 \rangle, X) = (-1)^{\dim X} q^{\binom{\dim X}{2}}$ on
`Submodule F E` over a finite field `F` of cardinality $q = |F|$. -/
noncomputable def subspaceMoebius (F : Type*) {E : Type*} [Field F] [Fintype F]
    [AddCommGroup E] [Module F E] (X : Submodule F E) : ℤ :=
  (-1 : ℤ) ^ Module.finrank F X * (Fintype.card F : ℤ) ^ (Module.finrank F X).choose 2
theorem subspaceMoebius_def (F : Type*) {E : Type*} [Field F] [Fintype F]
    [AddCommGroup E] [Module F E] (X : Submodule F E) :
    subspaceMoebius F X = (-1 : ℤ) ^ Module.finrank F X *
      (Fintype.card F : ℤ) ^ (Module.finrank F X).choose 2 := by rfl
@[simp] theorem subspaceMoebius_bot (F : Type*) {E : Type*} [Field F] [Fintype F]
    [AddCommGroup E] [Module F E] : subspaceMoebius F (⊥ : Submodule F E) = 1 := by
  simp [subspaceMoebius]

private lemma sum_alternating_qBinom (q : ℤ) (d : ℕ) :
    ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ i * q ^ i.choose 2 * qBinom q d i =
      if d = 0 then 1 else 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    let G : ℕ → ℤ := fun j ↦ (-1 : ℤ) ^ j * q ^ j.choose 2 * qBinom q d j
    have hsplit : ∑ i ∈ Finset.range (d + 2), (-1 : ℤ) ^ i * q ^ i.choose 2 * qBinom q (d + 1) i =
        ∑ i ∈ Finset.range (d + 1), ((-1 : ℤ) ^ (i + 1) * q ^ (i + 1).choose 2 *
          (q ^ (d - i) * qBinom q d i) + G (i + 1)) + G 0 := by
      rw [Finset.sum_range_succ']; simp only [G, pow_zero, Nat.choose_zero_succ, one_mul,
        qBinom_zero_right]
      exact congrArg (· + 1) (Finset.sum_congr rfl fun i _ ↦ by rw [qBinom_succ_succ_dual, mul_add])
    have hfirst : ∑ i ∈ Finset.range (d + 1), (-1 : ℤ) ^ (i + 1) * q ^ (i + 1).choose 2 *
          (q ^ (d - i) * qBinom q d i) = -(q ^ d * ∑ i ∈ Finset.range (d + 1), G i) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hid : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have h2 : (i + 1).choose 2 + (d - i) = d + i.choose 2 := by
        have h1 : (i + 1).choose 2 = i + i.choose 2 := by
          simpa [Nat.choose_one_right] using Nat.choose_succ_succ i 1
        omega
      calc (-1 : ℤ) ^ (i + 1) * q ^ (i + 1).choose 2 * (q ^ (d - i) * qBinom q d i)
          = (-1 : ℤ) ^ (i + 1) * (q ^ ((i + 1).choose 2 + (d - i)) * qBinom q d i) := by
            rw [pow_add]; ring
        _ = -(q ^ d * G i) := by rw [h2, pow_add]; dsimp only [G]; rw [pow_succ]; ring
    have hsecond :
        ∑ i ∈ Finset.range (d + 1), G (i + 1) + G 0 = ∑ i ∈ Finset.range (d + 1), G i := by
      rw [← Finset.sum_range_succ' G (d + 1), Finset.sum_range_succ]
      simp [G, qBinom_eq_zero_of_lt q (Nat.lt_succ_self d)]
    rw [hsplit, Finset.sum_add_distrib, add_assoc, hfirst, hsecond,
      show -(q ^ d * ∑ i ∈ Finset.range (d + 1), G i) + ∑ i ∈ Finset.range (d + 1), G i =
        (1 - q ^ d) * ∑ i ∈ Finset.range (d + 1), G i by ring, ih]
    rcases d with _ | d <;> simp

/-- **Subspace Möbius Inversion Sum**: $\sum_{Y \le X} \mu(\langle 0 \rangle, Y) = [X = \bot]$. -/
theorem sum_subspaceMoebius_le {F E : Type*} [Field F] [Fintype F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E] [inst : Fintype (Submodule F E)]
    (X : Submodule F E) [DecidablePred (· ≤ X)] [Decidable (X = ⊥)] :
    ∑ Y ∈ Finset.univ.filter (· ≤ X), subspaceMoebius F Y = if X = ⊥ then 1 else 0 := by
  have : Finite E := Module.finite_of_finite F; cases nonempty_fintype E; classical
  obtain rfl : inst = SetLike.instFintype := Subsingleton.elim _ _
  rw [Finset.filter_congr_decidable]
  have hmaps : ∀ Y ∈ Finset.univ.filter (fun Y : Submodule F E ↦ Y ≤ X),
      Module.finrank F Y ∈ Finset.range (Module.finrank F X + 1) := fun Y hY ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_mono (Finset.mem_filter.mp hY).2))
  have hsum : ∑ Y ∈ Finset.univ.filter (fun Y : Submodule F E ↦ Y ≤ X), subspaceMoebius F Y =
      ∑ i ∈ Finset.range (Module.finrank F X + 1), (-1 : ℤ) ^ i *
        (Fintype.card F : ℤ) ^ i.choose 2 * qBinom (Fintype.card F : ℤ) (Module.finrank F X) i := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun Y : Submodule F E ↦ subspaceMoebius F Y)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.filter_filter, Finset.sum_eq_card_nsmul
        (b := (-1 : ℤ) ^ i * (Fintype.card F : ℤ) ^ i.choose 2) fun Y hY ↦ by
          simp [subspaceMoebius, (Finset.mem_filter.mp hY).2.2],
      Submodule.card_le_and_finrank_eq X i, nsmul_eq_mul, mul_comm]
    exact congrArg _ (RingHom.map_qBinom (Nat.castRingHom ℤ) (Fintype.card F) _ i)
  rw [hsum, sum_alternating_qBinom]; by_cases hX : X = ⊥ <;> simp [hX]

end SubspaceMoebius

section RatRk

variable {F E : Type*} [DivisionRing F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- The unique rational-valued rank function `Submodule F E → ℚ` of a rational $q$-polymatroid. -/
noncomputable def ratRk (M : QPolymatroid F E) (hM : M.IsRational) : Submodule F E → ℚ :=
  (M.isRational_def.mp hM).choose
@[simp] theorem coe_ratRk (M : QPolymatroid F E) (hM : M.IsRational) (X : Submodule F E) :
    (ratRk M hM X : ℝ) = M.rk X := ((M.isRational_def.mp hM).choose_spec X).symm
/-- Uniqueness of the rational rank function `ratRk M hM`. -/
theorem ratRk_unique {M : QPolymatroid F E} (hM : M.IsRational) {r : Submodule F E → ℚ}
    (hr : ∀ X, (r X : ℝ) = M.rk X) : r = ratRk M hM :=
  funext fun X ↦ Rat.cast_injective (α := ℝ) ((hr X).trans (coe_ratRk M hM X).symm)
@[simp] theorem ratRk_bot (M : QPolymatroid F E) (hM : M.IsRational) : ratRk M hM ⊥ = 0 :=
  Rat.cast_injective (α := ℝ) (by simp)
/-- Every subspace has nonnegative rational rank. -/
theorem ratRk_nonneg (M : QPolymatroid F E) (hM : M.IsRational) (X : Submodule F E) :
    0 ≤ ratRk M hM X := by exact_mod_cast (coe_ratRk M hM X).symm ▸ M.rk_nonneg X
/-- Monotonicity of `ratRk M hM` with respect to subspace inclusion. -/
theorem ratRk_mono (M : QPolymatroid F E) (hM : M.IsRational) : Monotone (ratRk M hM) :=
  fun A B hAB ↦ by exact_mod_cast (coe_ratRk M hM A).symm ▸ (coe_ratRk M hM B).symm ▸ M.rk_mono hAB
@[simp] theorem ratRk_toQPolymatroid (M : QMatroid F E) (hM : M.toQPolymatroid.IsRational)
    (X : Submodule F E) : ratRk M.toQPolymatroid hM X = (M.rk X : ℚ) :=
  Rat.cast_injective (α := ℝ) (by simp)
/-- Rationality of a rational-weight convex combination of rational $q$-polymatroids. -/
theorem isRational_convComb {M₁ M₂ : QPolymatroid F E}
    (h₁ : M₁.IsRational) (h₂ : M₂.IsRational) {q : ℚ} (hq0 : 0 ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1) :
    (M₁.convComb M₂ (q : ℝ) hq0 hq1).IsRational :=
  (QPolymatroid.isRational_def _).mpr ⟨fun X ↦ q * ratRk M₁ h₁ X + (1 - q) * ratRk M₂ h₂ X,
    fun X ↦ by simp⟩
@[simp] theorem ratRk_convComb {M₁ M₂ : QPolymatroid F E}
    (h₁ : M₁.IsRational) (h₂ : M₂.IsRational) {q : ℚ} (hq0 : 0 ≤ (q : ℝ)) (hq1 : (q : ℝ) ≤ 1)
    (hM : (M₁.convComb M₂ (q : ℝ) hq0 hq1).IsRational) (X : Submodule F E) :
    ratRk (M₁.convComb M₂ (q : ℝ) hq0 hq1) hM X = q * ratRk M₁ h₁ X + (1 - q) * ratRk M₂ h₂ X :=
  Rat.cast_injective (α := ℝ) (by simp)

end RatRk

section CharPuiseux

variable {F E : Type*} [Field F] [Fintype F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- **Characteristic Puiseux Polynomial** (Definition 7.1):
$\chi_{\mathcal{M}}(t) = \sum_{X \in \mathcal{L}(E)} \mu(\langle 0 \rangle, X)
t^{\rho(E) - \rho(X)} \in \mathbb{C}\{\!\{t\}\!\}$. -/
noncomputable def charPuiseux (M : QPolymatroid F E) (hM : M.IsRational) :
    TauCeti.puiseuxField ℂ :=
  have : Finite E := Module.finite_of_finite F; let _ : Fintype E := Fintype.ofFinite E
  ∑ X : Submodule F E, puiseuxMonomial (ratRk M hM ⊤ - ratRk M hM X) (subspaceMoebius F X : ℂ)
/-- Explicit `Finset.univ` sum characterization of `charPuiseux`. -/
theorem charPuiseux_eq_sum [Fintype (Submodule F E)] (M : QPolymatroid F E) (hM : M.IsRational) :
    charPuiseux M hM = ∑ X : Submodule F E,
        puiseuxMonomial (ratRk M hM ⊤ - ratRk M hM X) (subspaceMoebius F X : ℂ) := by
  unfold charPuiseux; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; congr 1; exact Subsingleton.elim _ _
/-- Congruence of `charPuiseux` along equality of $q$-polymatroids. -/
theorem charPuiseux_congr {M₁ M₂ : QPolymatroid F E} (h : M₁ = M₂)
    (h₁ : M₁.IsRational) (h₂ : M₂.IsRational) : charPuiseux M₁ h₁ = charPuiseux M₂ h₂ := by
  subst h; rfl
/-- Characteristic polynomial of a $q$-matroid `M` inside `TauCeti.puiseuxField ℂ`. -/
noncomputable def qMatroidCharPoly (M : QMatroid F E) : TauCeti.puiseuxField ℂ :=
  charPuiseux M.toQPolymatroid M.toQPolymatroid_isDenominator_one.isRational
theorem qMatroidCharPoly_def (M : QMatroid F E) : qMatroidCharPoly M =
    charPuiseux M.toQPolymatroid M.toQPolymatroid_isDenominator_one.isRational := by rfl

/-! ### 3. Remark 7.2: Truncation, Support Bounds, Specialization, and Invariance -/

/-- **Remark 7.2(a), Truncation**: `charPuiseux M hM` is a truncated Puiseux series. -/
theorem isTruncatedPuiseux_charPuiseux (M : QPolymatroid F E) (hM : M.IsRational) :
    IsTruncatedPuiseux (charPuiseux M hM) := by
  have : Finite E := Module.finite_of_finite F; cases nonempty_fintype E; rw [charPuiseux_eq_sum]
  exact isTruncatedPuiseux_sum Finset.univ fun X _ ↦ isTruncatedPuiseux_puiseuxMonomial _ _

private lemma coeff_charPuiseux_eq_sum_filter [Fintype (Submodule F E)]
    (M : QPolymatroid F E) (hM : M.IsRational) (e : ℚ)
    [DecidablePred fun X : Submodule F E ↦ e = ratRk M hM ⊤ - ratRk M hM X] :
    (charPuiseux M hM : HahnSeries ℚ ℂ).coeff e =
      ((∑ X ∈ Finset.univ.filter (fun X ↦ e = ratRk M hM ⊤ - ratRk M hM X),
        subspaceMoebius F X : ℤ) : ℂ) := by
  rw [charPuiseux_eq_sum, IntermediateField.coe_sum, HahnSeries.coeff_sum, Int.cast_sum,
    Finset.sum_filter]
  exact Finset.sum_congr rfl fun X _ ↦ by
    rw [coe_puiseuxMonomial, HahnSeries.coeff_single]; split_ifs <;> rfl

/-- **Remark 7.2(a), Exponent Bounds**: every support exponent lies in $[0, \rho(E)]$. -/
theorem charPuiseux_support_bounds (M : QPolymatroid F E) (hM : M.IsRational) :
    ∀ e ∈ (charPuiseux M hM : HahnSeries ℚ ℂ).support, 0 ≤ e ∧ e ≤ ratRk M hM ⊤ := by
  have : Finite E := Module.finite_of_finite F; cases nonempty_fintype E; classical
  intro e he; rw [HahnSeries.mem_support, coeff_charPuiseux_eq_sum_filter] at he
  have hne : ∃ X : Submodule F E, e = ratRk M hM ⊤ - ratRk M hM X := by
    by_contra hnot; push Not at hnot
    exact he (by simp [Finset.filter_eq_empty_iff.mpr fun X _ ↦ hnot X])
  obtain ⟨X, rfl⟩ := hne
  exact ⟨by linarith [ratRk_mono M hM (le_top : X ≤ ⊤)], by linarith [ratRk_nonneg M hM X]⟩

/-- **Remark 7.2(a), Maximal Exponent**: when `⊥` is a flat of `M` (i.e. `M` has no loops),
$\rho(E)$ belongs to the support of `charPuiseux M hM` with coefficient `1`. -/
theorem ratRk_top_mem_support_of_isFlat_bot {M : QPolymatroid F E} (hM : M.IsRational)
    (hflat : M.IsFlat ⊥) :
    (charPuiseux M hM : HahnSeries ℚ ℂ).coeff (ratRk M hM ⊤) = 1 ∧
      ratRk M hM ⊤ ∈ (charPuiseux M hM : HahnSeries ℚ ℂ).support := by
  have : Finite E := Module.finite_of_finite F; cases nonempty_fintype E; classical
  have hflt : Finset.univ.filter
      (fun X : Submodule F E ↦ ratRk M hM ⊤ = ratRk M hM ⊤ - ratRk M hM X) = {⊥} := by
    ext X; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun heq ↦ ?_, fun hX ↦ by subst hX; simp⟩
    by_contra hne
    have hlt : M.rk ⊥ < M.rk X := (M.isFlat_iff_forall_gt ⊥).mp hflat X (bot_lt_iff_ne_bot.mpr hne)
    rw [M.rk_bot, ← coe_ratRk M hM X] at hlt
    have hpos : 0 < ratRk M hM X := by exact_mod_cast hlt
    linarith
  have hcoeff : (charPuiseux M hM : HahnSeries ℚ ℂ).coeff (ratRk M hM ⊤) = 1 := by
    rw [coeff_charPuiseux_eq_sum_filter, hflt, Finset.sum_singleton, subspaceMoebius_bot,
      Int.cast_one]
  exact ⟨hcoeff, by rw [HahnSeries.mem_support, hcoeff]; exact one_ne_zero⟩

/-- **Remark 7.2(a), Integer Coefficients**: every coefficient of `charPuiseux M hM` is an
integer. -/
theorem charPuiseux_coeff_int (M : QPolymatroid F E) (hM : M.IsRational) (e : ℚ) :
    ∃ z : ℤ, (charPuiseux M hM : HahnSeries ℚ ℂ).coeff e = (z : ℂ) := by
  have : Finite E := Module.finite_of_finite F; cases nonempty_fintype E; classical
  exact ⟨_, coeff_charPuiseux_eq_sum_filter M hM e⟩

/-- **Remark 7.2(b), Specialization to $q$-Matroids**: `qMatroidCharPoly M` equals
$\sum_{X \in \mathcal{L}(E)} \mu(\langle 0 \rangle, X) t^{\rho(E) - \rho(X)}$. -/
theorem qMatroidCharPoly_eq_sum [Fintype (Submodule F E)] (M : QMatroid F E) :
    qMatroidCharPoly M =
      ∑ X : Submodule F E, (subspaceMoebius F X : ℂ) • puiseuxVar ^ (M.rank - M.rk X) := by
  rw [qMatroidCharPoly, charPuiseux_eq_sum]; refine Finset.sum_congr rfl fun X _ ↦ ?_
  have hexp : ratRk M.toQPolymatroid M.toQPolymatroid_isDenominator_one.isRational ⊤ -
      ratRk M.toQPolymatroid M.toQPolymatroid_isDenominator_one.isRational X =
      ((M.rank - M.rk X : ℕ) : ℚ) := by
    rw [ratRk_toQPolymatroid, ratRk_toQPolymatroid, QMatroid.rk_top, Nat.cast_sub (M.rk_le_rank X)]
  rw [hexp, puiseuxMonomial_eq_smul, puiseuxPow_natCast]

/-- **Remark 7.2(b), $(q, r)$-Polymatroid Polynomial Reduction** (`main.tex`, line 1148):
when `M` has an integer denominator `r` (so `M` is a rescaled $(q, r)$-polymatroid), every
exponent $\rho(E) - \rho(X)$ has the form $e(X) / r$ for $e(X) \in \mathbb{N}$, so
`charPuiseux M hM` becomes a polynomial upon substituting $t \mapsto t^r$. -/
theorem charPuiseux_eq_sum_of_isDenominator_nat [Fintype (Submodule F E)]
    (M : QPolymatroid F E) {r : ℕ} (hr : M.IsDenominator (r : ℚ)) (hM : M.IsRational) :
    ∃ e : Submodule F E → ℕ,
      (∀ X, ratRk M hM ⊤ - ratRk M hM X = (e X : ℚ) / (r : ℚ)) ∧
      charPuiseux M hM = ∑ X : Submodule F E,
        (subspaceMoebius F X : ℂ) • puiseuxPow ((e X : ℚ) / (r : ℚ)) := by
  obtain ⟨hr_pos, hk⟩ := (M.isDenominator_def (r : ℚ)).mp hr
  have hr0 : (r : ℚ) ≠ 0 := hr_pos.ne'
  choose k hk_spec using hk
  have hrk : ∀ X : Submodule F E, ratRk M hM X = (k X : ℚ) / (r : ℚ) := fun X ↦ by
    have hmul : (r : ℚ) * ratRk M hM X = (k X : ℚ) := Rat.cast_injective (α := ℝ) (by
      rw [Rat.cast_mul, coe_ratRk, hk_spec X, Rat.cast_natCast])
    rw [← hmul, mul_div_cancel_left₀ _ hr0]
  have hk_le : ∀ X : Submodule F E, k X ≤ k ⊤ := fun X ↦ by
    have hle : (k X : ℚ) / (r : ℚ) ≤ (k ⊤ : ℚ) / (r : ℚ) := by
      rw [← hrk X, ← hrk ⊤]; exact ratRk_mono M hM le_top
    exact Nat.cast_le.mp ((div_le_div_iff_of_pos_right hr_pos).mp hle)
  refine ⟨fun X ↦ k ⊤ - k X, fun X ↦ ?_, ?_⟩
  · rw [hrk ⊤, hrk X, ← sub_div, Nat.cast_sub (hk_le X)]
  · rw [charPuiseux_eq_sum]; refine Finset.sum_congr rfl fun X _ ↦ ?_
    rw [hrk ⊤, hrk X, ← sub_div, Nat.cast_sub (hk_le X), puiseuxMonomial_eq_smul]

end CharPuiseux

section Invariance

private lemma finrank_le_of_orderIso {F E₁ E₂ : Type*} [DivisionRing F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    (φ : Submodule F E₁ ≃o Submodule F E₂) :
    ∀ (n : ℕ) (X : Submodule F E₁), n ≤ Module.finrank F X → n ≤ Module.finrank F (φ X)
  | 0, _, _ => Nat.zero_le _
  | n + 1, X, hX => by
    obtain ⟨Y, hYX, hdimY⟩ := Submodule.exists_le_and_finrank_eq X (Nat.le_of_succ_le hX)
    have hφlt := Submodule.finrank_lt_finrank_of_lt
      (φ.lt_iff_lt.mpr (lt_of_le_of_ne hYX fun heq ↦ by subst heq; omega))
    have hih := finrank_le_of_orderIso φ n Y hdimY.ge; omega

/-- **Remark 7.2(c), Lattice-Equivalence Invariance**: lattice-equivalent rational
$q$-polymatroids over `F` have equal characteristic Puiseux polynomials. -/
theorem charPuiseux_eq_of_latticeEquiv {F E₁ E₂ : Type*} [Field F] [Fintype F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂}
    (φ : M₁.LatticeEquiv M₂) (hM₁ : M₁.IsRational) (hM₂ : M₂.IsRational) :
    charPuiseux M₁ hM₁ = charPuiseux M₂ hM₂ := by
  have : Finite E₁ := Module.finite_of_finite F; have : Finite E₂ := Module.finite_of_finite F
  cases nonempty_fintype E₁; cases nonempty_fintype E₂
  rw [charPuiseux_eq_sum M₁ hM₁, charPuiseux_eq_sum M₂ hM₂, ← Equiv.sum_comp φ.toOrderIso.toEquiv]
  refine Finset.sum_congr rfl fun X _ ↦ ?_
  have hrkX : ratRk M₂ hM₂ (φ.toOrderIso X) = ratRk M₁ hM₁ X :=
    Rat.cast_injective (α := ℝ) (by rw [coe_ratRk, coe_ratRk, φ.map_rk])
  have hrkTop : ratRk M₂ hM₂ ⊤ = ratRk M₁ hM₁ ⊤ := by
    have h := φ.map_rk ⊤; rw [OrderIso.map_top] at h
    exact Rat.cast_injective (α := ℝ) (by rw [coe_ratRk, coe_ratRk, h])
  have hdim : Module.finrank F (φ.toOrderIso X) = Module.finrank F X := le_antisymm
    ((finrank_le_of_orderIso φ.toOrderIso.symm _ _ le_rfl).trans_eq
      (congrArg (fun Z : Submodule F E₁ ↦ Module.finrank F Z) (φ.toOrderIso.symm_apply_apply X)))
    (finrank_le_of_orderIso φ.toOrderIso _ X le_rfl)
  change puiseuxMonomial _ _ = puiseuxMonomial (ratRk M₂ hM₂ ⊤ - ratRk M₂ hM₂ (φ.toOrderIso X))
    (subspaceMoebius F (φ.toOrderIso X) : ℂ)
  rw [hrkTop, hrkX, show subspaceMoebius F (φ.toOrderIso X) = subspaceMoebius F X by
    simp [subspaceMoebius, hdim]]

/-- **Remark 7.2(c), Isomorphism Invariance**: linearly isomorphic rational $q$-polymatroids have
equal characteristic Puiseux polynomials. -/
theorem charPuiseux_eq_of_equiv {F E₁ E₂ : Type*} [Field F] [Fintype F]
    [AddCommGroup E₁] [Module F E₁] [FiniteDimensional F E₁]
    [AddCommGroup E₂] [Module F E₂] [FiniteDimensional F E₂]
    {M₁ : QPolymatroid F E₁} {M₂ : QPolymatroid F E₂}
    (e : M₁.Equiv M₂) (hM₁ : M₁.IsRational) (hM₂ : M₂.IsRational) :
    charPuiseux M₁ hM₁ = charPuiseux M₂ hM₂ :=
  charPuiseux_eq_of_latticeEquiv e.toLatticeEquiv hM₁ hM₂

end Invariance

/-! ### 4. Theorem 7.4 and Finrank-Symmetric Characteristic Polynomials -/

private lemma charPuiseux_eq_sum_finrank {F E : Type*} [Field F] [Fintype F]
    [AddCommGroup E] [Module F E] [FiniteDimensional F E]
    (M : QPolymatroid F E) (hM : M.IsRational) (g : ℕ → ℚ)
    (hg : ∀ X : Submodule F E, ratRk M hM X = g (Module.finrank F X)) :
    charPuiseux M hM = ∑ i ∈ Finset.range (Module.finrank F E + 1),
      ((qBinom (Fintype.card F) (Module.finrank F E) i : ℕ) : TauCeti.puiseuxField ℂ) *
        ((-1 : TauCeti.puiseuxField ℂ) ^ i *
          (Fintype.card F : TauCeti.puiseuxField ℂ) ^ i.choose 2) *
        puiseuxPow (g (Module.finrank F E) - g i) := by
  have : Finite E := Module.finite_of_finite F; cases nonempty_fintype E; classical
  have hmaps : ∀ X ∈ (Finset.univ : Finset (Submodule F E)),
      Module.finrank F X ∈ Finset.range (Module.finrank F E + 1) := fun X _ ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le X))
  rw [charPuiseux_eq_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
  have htop : ratRk M hM ⊤ = g (Module.finrank F E) := by rw [hg ⊤, finrank_top]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_card_nsmul (b := ((-1 : TauCeti.puiseuxField ℂ) ^ i *
        (Fintype.card F : TauCeti.puiseuxField ℂ) ^ i.choose 2) *
        puiseuxPow (g (Module.finrank F E) - g i)) fun X hX ↦ by
      have hdim : Module.finrank F X = i := (Finset.mem_filter.mp hX).2
      rw [htop, hg X, hdim, puiseuxMonomial_eq_smul, Algebra.smul_def, map_intCast,
        subspaceMoebius, hdim]; push_cast; rfl,
    Submodule.card_finrank_eq i, nsmul_eq_mul, ← mul_assoc]

section PavingConvComb

variable {F E : Type*} [Field F] [Fintype F] [AddCommGroup E] [Module F E] [FiniteDimensional F E]

/-- **Theorem 7.4(1)** (`\label{prop: char_Puiseux_series_paving_conv_comb}`, line 1202):
for $1 \le k$ with $k + 1 \le \dim_F E$, disjoint parameter-$k$ paving collections
$\mathcal{S}_1, \mathcal{S}_2$, and $0 < q < 1$,
$\chi_{\mathcal{M}}(t) = \chi_{\mathcal{M}_1}(t) + (-1)^k |F|^{\binom{k}{2}}
\bigl(|\mathcal{S}_1|(t^q - t) + |\mathcal{S}_2|(t^{1 - q} - 1)\bigr)$. -/
theorem charPuiseux_paving_convComb_eq_first {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k + 1 ≤ Module.finrank F E) {𝒮₁ 𝒮₂ : Set (Submodule F E)} (hdisj : Disjoint 𝒮₁ 𝒮₂)
    (h𝒮₁ : QMatroid.IsPavingCollection k 𝒮₁) (h𝒮₂ : QMatroid.IsPavingCollection k 𝒮₂)
    {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : ((QMatroid.ofPavingCollection hk1 hkn h𝒮₁).toQPolymatroid.convComb
      (QMatroid.ofPavingCollection hk1 hkn h𝒮₂).toQPolymatroid
      (q : ℝ) (Rat.cast_nonneg.mpr hq0.le)
      ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one)).IsRational) :
    charPuiseux ((QMatroid.ofPavingCollection hk1 hkn h𝒮₁).toQPolymatroid.convComb
      (QMatroid.ofPavingCollection hk1 hkn h𝒮₂).toQPolymatroid
      (q : ℝ) (Rat.cast_nonneg.mpr hq0.le)
      ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one)) hM =
      qMatroidCharPoly (QMatroid.ofPavingCollection hk1 hkn h𝒮₁) +
        ((-1 : ℂ) ^ k * (Fintype.card F : ℂ) ^ k.choose 2) •
          ((𝒮₁.ncard : TauCeti.puiseuxField ℂ) * (puiseuxPow q - puiseuxVar) +
            (𝒮₂.ncard : TauCeti.puiseuxField ℂ) * (puiseuxPow (1 - q) - 1)) := by
  set M₁ := QMatroid.ofPavingCollection hk1 hkn h𝒮₁
  set M₂ := QMatroid.ofPavingCollection hk1 hkn h𝒮₂
  set M := M₁.toQPolymatroid.convComb M₂.toQPolymatroid (q : ℝ)
    (Rat.cast_nonneg.mpr hq0.le) ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one)
  have : Finite E := Module.finite_of_finite F; cases nonempty_fintype E; classical
  let h₁ := M₁.toQPolymatroid_isDenominator_one.isRational
  let h₂ := M₂.toQPolymatroid_isDenominator_one.isRational
  have htop1 : ratRk M₁.toQPolymatroid h₁ ⊤ = (k : ℚ) := by
    rw [ratRk_toQPolymatroid, QMatroid.rk_top, QMatroid.ofPavingCollection_rank]
  have htopM : ratRk M hM ⊤ = (k : ℚ) := by
    rw [ratRk_convComb h₁ h₂ _ _ hM, htop1, ratRk_toQPolymatroid, QMatroid.rk_top,
      QMatroid.ofPavingCollection_rank]; ring
  set S₁ : Finset (Submodule F E) := 𝒮₁.toFinset; set S₂ : Finset (Submodule F E) := 𝒮₂.toFinset
  have hsub : charPuiseux M hM - qMatroidCharPoly M₁ =
      ((-1 : ℂ) ^ k * (Fintype.card F : ℂ) ^ k.choose 2) •
        ((𝒮₁.ncard : TauCeti.puiseuxField ℂ) * (puiseuxPow q - puiseuxVar) +
          (𝒮₂.ncard : TauCeti.puiseuxField ℂ) * (puiseuxPow (1 - q) - 1)) := by
    rw [charPuiseux_eq_sum M hM, qMatroidCharPoly, charPuiseux_eq_sum M₁.toQPolymatroid h₁,
      ← Finset.sum_sub_distrib, ← Finset.sum_subset (Finset.subset_univ (S₁ ∪ S₂)),
      Finset.sum_union (Set.disjoint_toFinset.mpr hdisj), Finset.sum_eq_card_nsmul (s := S₁)
        (b := ((-1 : ℂ) ^ k * (Fintype.card F : ℂ) ^ k.choose 2) • (puiseuxPow q - puiseuxVar))
        fun X hX ↦ by
          have hX₁ := Set.mem_toFinset.mp hX; have hdim := h𝒮₁.finrank_eq hX₁
          have hr1 : (M₁.rk X : ℚ) = k - 1 := by
            rw [QMatroid.ofPavingCollection_rk_of_mem hk1 hkn h𝒮₁ hX₁,
              Nat.cast_sub hk1, Nat.cast_one]
          have hr2 : M₂.rk X = k := by
            rw [QMatroid.ofPavingCollection_rk_of_notMem hk1 hkn h𝒮₂
              (Set.disjoint_left.mp hdisj hX₁), hdim, min_self]
          rw [htopM, htop1, ratRk_convComb h₁ h₂ _ _ hM, ratRk_toQPolymatroid,
            ratRk_toQPolymatroid, hr1, hr2, show (k : ℚ) - (q * (k - 1) + (1 - q) * k) = q by ring,
            show (k : ℚ) - (k - 1) = 1 by ring, puiseuxMonomial_eq_smul, puiseuxMonomial_eq_smul,
            puiseuxPow_one, ← smul_sub, subspaceMoebius, hdim]; push_cast; rfl,
      Finset.sum_eq_card_nsmul (s := S₂)
        (b := ((-1 : ℂ) ^ k * (Fintype.card F : ℂ) ^ k.choose 2) • (puiseuxPow (1 - q) - 1))
        fun X hX ↦ by
          have hX₂ := Set.mem_toFinset.mp hX; have hdim := h𝒮₂.finrank_eq hX₂
          have hr2 : (M₂.rk X : ℚ) = k - 1 := by
            rw [QMatroid.ofPavingCollection_rk_of_mem hk1 hkn h𝒮₂ hX₂,
              Nat.cast_sub hk1, Nat.cast_one]
          have hr1 : M₁.rk X = k := by
            rw [QMatroid.ofPavingCollection_rk_of_notMem hk1 hkn h𝒮₁
              (Set.disjoint_right.mp hdisj hX₂), hdim, min_self]
          rw [htopM, htop1, ratRk_convComb h₁ h₂ _ _ hM, ratRk_toQPolymatroid,
            ratRk_toQPolymatroid, hr1, hr2, show (k : ℚ) - (q * k + (1 - q) * (k - 1)) = 1 - q by
              ring, sub_self, puiseuxMonomial_eq_smul, puiseuxMonomial_eq_smul, puiseuxPow_zero,
            ← smul_sub, subspaceMoebius, hdim]; push_cast; rfl,
      ← Set.ncard_eq_toFinset_card' 𝒮₁, ← Set.ncard_eq_toFinset_card' 𝒮₂, nsmul_eq_mul,
      nsmul_eq_mul]
    · simp only [Algebra.smul_def]; ring
    · intro X _ hXn; rw [Finset.mem_union, Set.mem_toFinset, Set.mem_toFinset, not_or] at hXn
      have hr12 : M₂.rk X = M₁.rk X := by
        rw [QMatroid.ofPavingCollection_rk_of_notMem hk1 hkn h𝒮₂ hXn.2,
          QMatroid.ofPavingCollection_rk_of_notMem hk1 hkn h𝒮₁ hXn.1]
      rw [htopM, htop1, ratRk_convComb h₁ h₂ _ _ hM, ratRk_toQPolymatroid, ratRk_toQPolymatroid,
        hr12, show q * (M₁.rk X : ℚ) + (1 - q) * M₁.rk X = M₁.rk X by ring, sub_self]
  linear_combination hsub

/-- **Theorem 7.4(2)** (`\label{prop: char_Puiseux_series_paving_conv_comb}`, line 1207):
under the hypotheses of Theorem 7.4,
$\chi_{\mathcal{M}}(t) = \chi_{\mathcal{M}_2}(t) + (-1)^k |F|^{\binom{k}{2}}
\bigl(|\mathcal{S}_1|(t^q - 1) + |\mathcal{S}_2|(t^{1 - q} - t)\bigr)$. -/
theorem charPuiseux_paving_convComb_eq_second {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k + 1 ≤ Module.finrank F E) {𝒮₁ 𝒮₂ : Set (Submodule F E)} (hdisj : Disjoint 𝒮₁ 𝒮₂)
    (h𝒮₁ : QMatroid.IsPavingCollection k 𝒮₁) (h𝒮₂ : QMatroid.IsPavingCollection k 𝒮₂)
    {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : ((QMatroid.ofPavingCollection hk1 hkn h𝒮₁).toQPolymatroid.convComb
      (QMatroid.ofPavingCollection hk1 hkn h𝒮₂).toQPolymatroid
      (q : ℝ) (Rat.cast_nonneg.mpr hq0.le)
      ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one)).IsRational) :
    charPuiseux ((QMatroid.ofPavingCollection hk1 hkn h𝒮₁).toQPolymatroid.convComb
      (QMatroid.ofPavingCollection hk1 hkn h𝒮₂).toQPolymatroid
      (q : ℝ) (Rat.cast_nonneg.mpr hq0.le)
      ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one)) hM =
      qMatroidCharPoly (QMatroid.ofPavingCollection hk1 hkn h𝒮₂) +
        ((-1 : ℂ) ^ k * (Fintype.card F : ℂ) ^ k.choose 2) •
          ((𝒮₁.ncard : TauCeti.puiseuxField ℂ) * (puiseuxPow q - 1) +
            (𝒮₂.ncard : TauCeti.puiseuxField ℂ) * (puiseuxPow (1 - q) - puiseuxVar)) := by
  have h1q0 : 0 < 1 - q := sub_pos.mpr hq1; have h1q1 : 1 - q < 1 := sub_lt_self 1 hq0
  set M₁ := QMatroid.ofPavingCollection hk1 hkn h𝒮₁
  set M₂ := QMatroid.ofPavingCollection hk1 hkn h𝒮₂
  have hrat := isRational_convComb M₂.toQPolymatroid_isDenominator_one.isRational
    M₁.toQPolymatroid_isDenominator_one.isRational
    (Rat.cast_nonneg.mpr h1q0.le) ((Rat.cast_le.mpr h1q1.le).trans_eq Rat.cast_one)
  have hsymm : M₁.toQPolymatroid.convComb M₂.toQPolymatroid
      (q : ℝ) (Rat.cast_nonneg.mpr hq0.le) ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one) =
      M₂.toQPolymatroid.convComb M₁.toQPolymatroid ((1 - q : ℚ) : ℝ)
        (Rat.cast_nonneg.mpr h1q0.le) ((Rat.cast_le.mpr h1q1.le).trans_eq Rat.cast_one) :=
    QPolymatroid.ext_rk fun X ↦ by
      simp only [QPolymatroid.convComb_rk_apply, Rat.cast_sub, Rat.cast_one]; ring
  rw [charPuiseux_congr hsymm hM hrat,
    charPuiseux_paving_convComb_eq_first hk1 hkn hdisj.symm h𝒮₂ h𝒮₁ h1q0 h1q1 hrat,
    show (1 : ℚ) - (1 - q) = q by ring, add_comm ((𝒮₂.ncard : TauCeti.puiseuxField ℂ) * _)]

omit [Fintype F] in
/-- **Remark 7.5, Paving Collection Recovery** (`main.tex`, lines 1258–1260):
for $1 \le k$ and $k + 1 \le \dim_F E$, a parameter-$k$ paving collection $\mathcal{S}$
coincides with the $k$-dimensional flats of `QMatroid.ofPavingCollection hk1 hkn h𝒮`. -/
theorem paving_collection_eq_flats_of_finrank {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k + 1 ≤ Module.finrank F E) {𝒮 : Set (Submodule F E)}
    (h𝒮 : QMatroid.IsPavingCollection k 𝒮) :
    𝒮 = {X : Submodule F E |
      Module.finrank F X = k ∧ (QMatroid.ofPavingCollection hk1 hkn h𝒮).IsFlat X} := by
  ext X
  simp only [Set.mem_ofPred_eq, QMatroid.ofPavingCollection_isFlat_iff hk1 hkn h𝒮]
  refine ⟨fun hX ↦ ⟨h𝒮.finrank_eq hX, Or.inr (Or.inl hX)⟩, ?_⟩
  rintro ⟨hdim, htop | hXS | ⟨hle, _⟩⟩
  · subst htop; rw [finrank_top] at hdim; omega
  · exact hXS
  · omega

/-- **Remark 7.5, Flat-Determinedness of Theorem 7.4(1)** (`main.tex`, lines 1258–1260):
under the hypotheses of Theorem 7.4, $\chi_{\mathcal{M}}(t)$ is determined solely by
$\chi_{\mathcal{M}_1}(t)$ and the $k$-dimensional flats of $\mathcal{M}_1$ and $\mathcal{M}_2$. -/
theorem charPuiseux_paving_convComb_eq_first_flats {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k + 1 ≤ Module.finrank F E) {𝒮₁ 𝒮₂ : Set (Submodule F E)} (hdisj : Disjoint 𝒮₁ 𝒮₂)
    (h𝒮₁ : QMatroid.IsPavingCollection k 𝒮₁) (h𝒮₂ : QMatroid.IsPavingCollection k 𝒮₂)
    {q : ℚ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : ((QMatroid.ofPavingCollection hk1 hkn h𝒮₁).toQPolymatroid.convComb
      (QMatroid.ofPavingCollection hk1 hkn h𝒮₂).toQPolymatroid
      (q : ℝ) (Rat.cast_nonneg.mpr hq0.le)
      ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one)).IsRational) :
    let M₁ := QMatroid.ofPavingCollection hk1 hkn h𝒮₁
    let M₂ := QMatroid.ofPavingCollection hk1 hkn h𝒮₂
    charPuiseux (M₁.toQPolymatroid.convComb M₂.toQPolymatroid
      (q : ℝ) (Rat.cast_nonneg.mpr hq0.le)
      ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one)) hM =
      qMatroidCharPoly M₁ +
        ((-1 : ℂ) ^ k * (Fintype.card F : ℂ) ^ k.choose 2) •
          (({X : Submodule F E | Module.finrank F X = k ∧ M₁.IsFlat X}.ncard :
              TauCeti.puiseuxField ℂ) * (puiseuxPow q - puiseuxVar) +
            ({X : Submodule F E | Module.finrank F X = k ∧ M₂.IsFlat X}.ncard :
              TauCeti.puiseuxField ℂ) * (puiseuxPow (1 - q) - 1)) := by
  intro M₁ M₂
  rw [charPuiseux_paving_convComb_eq_first hk1 hkn hdisj h𝒮₁ h𝒮₂ hq0 hq1 hM,
    ← paving_collection_eq_flats_of_finrank hk1 hkn h𝒮₁,
    ← paving_collection_eq_flats_of_finrank hk1 hkn h𝒮₂]

end PavingConvComb

/-! ### 5. Example 7.3 on $\mathbb{F}_2^3$ and the $k = n$ Counterexample -/

/-- The coordinate plane $S = \langle e_2, e_3 \rangle \le \mathbb{F}_2^3$ of Example 7.3. -/
def example73Subspace : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
  ((ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2)) ⊔ ((ZMod 2) ∙ (![0, 0, 1] : Fin 3 → ZMod 2))
theorem example73Subspace_def : example73Subspace =
    ((ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2)) ⊔ ((ZMod 2) ∙ (![0, 0, 1] : Fin 3 → ZMod 2)) := by
  rfl
private lemma example73Subspace_finrank : Module.finrank (ZMod 2) example73Subspace = 2 := by
  have he1 : (![0, 1, 0] : Fin 3 → ZMod 2) ≠ 0 := fun h ↦ by have h1 := congrFun h 1; simp at h1
  have he2 : (![0, 0, 1] : Fin 3 → ZMod 2) ∉ (ZMod 2) ∙ (![0, 1, 0] : Fin 3 → ZMod 2) := fun h ↦ by
    rcases Submodule.mem_span_singleton.mp h with ⟨c, hc⟩; have h2 := congrFun hc 2; simp at h2
  rw [example73Subspace, Submodule.finrank_sup_span_singleton he2, finrank_span_singleton he1]
/-- The singleton `{example73Subspace}` is a parameter-$2$ paving collection in $\mathbb{F}_2^3$. -/
theorem example73_plane_isPavingCollection : QMatroid.IsPavingCollection 2
    ({example73Subspace} : Set (Submodule (ZMod 2) (Fin 3 → ZMod 2))) :=
  (QMatroid.isPavingCollection_singleton 2 example73Subspace).mpr example73Subspace_finrank
/-- The rank-$2$ paving $q$-matroid $\mathcal{M}_2$ of Example 7.3 on $\mathbb{F}_2^3$. -/
noncomputable def example73PavingMatroid : QMatroid (ZMod 2) (Fin 3 → ZMod 2) :=
  QMatroid.ofPavingCollection (by decide : 1 ≤ 2)
    (by rw [Module.finrank_fin_fun] : 2 + 1 ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2))
    example73_plane_isPavingCollection
theorem example73PavingMatroid_def : example73PavingMatroid = QMatroid.ofPavingCollection
    (by decide : 1 ≤ 2) (by rw [Module.finrank_fin_fun] : 2 + 1 ≤ Module.finrank (ZMod 2) _)
    example73_plane_isPavingCollection := by rfl
/-- **Example 7.3, Uniform Summand**: $\chi_{\mathcal{U}_{2,3}(2)}(t) = t^2 - 7 t + 6$. -/
theorem qMatroidCharPoly_uniform_two_zmod2_fin3 :
    qMatroidCharPoly (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2) =
      puiseuxVar ^ 2 - 7 * puiseuxVar + 6 := by
  rw [qMatroidCharPoly, charPuiseux_eq_sum_finrank _ _ (fun i ↦ (min 2 i : ℕ)) (fun X ↦ by simp)]
  have hqb2 : qBinom (2 : ℕ) 3 2 = 7 := by
    rw [← qBinom_symm (2 : ℕ) (by decide : 2 ≤ 3), show 3 - 2 = 1 by decide, qBinom_two_three_one]
  simp only [Module.finrank_fin_fun, ZMod.card, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, qBinom_self, hqb2, qBinom_one_right, qBinom_zero_right]
  norm_num [puiseuxPow_one, ← puiseuxPow_natCast]; ring
private lemma example73_moebius_eq : subspaceMoebius (ZMod 2) example73Subspace = 2 := by
  rw [subspaceMoebius, example73Subspace_finrank, ZMod.card]; decide
/-- **Example 7.3, Paving Summand**: $\chi_{\mathcal{M}_2}(t) = t^2 - 5 t + 4$. -/
theorem qMatroidCharPoly_paving_zmod2_fin3 :
    qMatroidCharPoly example73PavingMatroid = puiseuxVar ^ 2 - 5 * puiseuxVar + 4 := by
  classical
  set M₁ := QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2
  have hdiff : qMatroidCharPoly example73PavingMatroid - qMatroidCharPoly M₁ =
      2 * puiseuxVar - 2 := by
    rw [qMatroidCharPoly_eq_sum, qMatroidCharPoly_eq_sum, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single example73Subspace]
    · have hr1 : M₁.rk example73Subspace = 2 := by simp [M₁, example73Subspace_finrank]
      have hr2 : example73PavingMatroid.rk example73Subspace = 1 :=
        QMatroid.ofPavingCollection_rk_of_mem _ _ example73_plane_isPavingCollection rfl
      have htop1 : M₁.rank = 2 := by simp [M₁]
      have htop2 : example73PavingMatroid.rank = 2 := QMatroid.ofPavingCollection_rank _ _ _
      rw [htop1, htop2, hr1, hr2, example73_moebius_eq, Algebra.smul_def, Algebra.smul_def]
      norm_num [map_ofNat]
    · intro X _ hne
      have hr : example73PavingMatroid.rk X = M₁.rk X :=
        (QMatroid.ofPavingCollection_rk_of_notMem _ _ _ hne).trans (by simp [M₁, min_comm])
      have htop : example73PavingMatroid.rank = M₁.rank := by
        rw [example73PavingMatroid, QMatroid.ofPavingCollection_rank]; simp [M₁]
      rw [htop, hr, sub_self]
    · exact fun h ↦ absurd (Finset.mem_univ example73Subspace) h
  rw [qMatroidCharPoly_uniform_two_zmod2_fin3] at hdiff; linear_combination hdiff

/-- **Example 7.3, First Comparison Identity** (`main.tex`, line 1184). -/
theorem charPuiseux_convComb_zmod2_fin3_eq_first (q : ℚ) (hq0 : 0 < q) (hq1 : q < 1)
    (hM : ((QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2).toQPolymatroid.convComb
      example73PavingMatroid.toQPolymatroid (q : ℝ) (Rat.cast_nonneg.mpr hq0.le)
      ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one)).IsRational) :
    let M₁ := QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2
    let M := M₁.toQPolymatroid.convComb example73PavingMatroid.toQPolymatroid
      (q : ℝ) (Rat.cast_nonneg.mpr hq0.le) ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one)
    charPuiseux M hM = qMatroidCharPoly M₁ - 2 + 2 * puiseuxPow (1 - q) ∧
      charPuiseux M hM = qMatroidCharPoly M₁ -
          (subspaceMoebius (ZMod 2) example73Subspace : TauCeti.puiseuxField ℂ) +
        (subspaceMoebius (ZMod 2) example73Subspace : TauCeti.puiseuxField ℂ) *
          puiseuxPow (1 - q) := by
  intro M₁ M
  set M₀ := QMatroid.ofPavingCollection (by decide : 1 ≤ 2)
    (by rw [Module.finrank_fin_fun] : 2 + 1 ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2))
    (QMatroid.isPavingCollection_empty 2)
  have hM₀ : M₀ = M₁ := QMatroid.ofPavingCollection_empty _ _ _
  have hMM₀ : M₀.toQPolymatroid.convComb example73PavingMatroid.toQPolymatroid (q : ℝ)
      (Rat.cast_nonneg.mpr hq0.le) ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one) = M := by
    rw [hM₀]
  have hrat := isRational_convComb M₀.toQPolymatroid_isDenominator_one.isRational
    example73PavingMatroid.toQPolymatroid_isDenominator_one.isRational
    (Rat.cast_nonneg.mpr hq0.le) ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one)
  have hstep := charPuiseux_paving_convComb_eq_first (by decide : 1 ≤ 2)
    (by rw [Module.finrank_fin_fun] : 2 + 1 ≤ Module.finrank (ZMod 2) (Fin 3 → ZMod 2))
    (Set.empty_disjoint _) (QMatroid.isPavingCollection_empty 2) example73_plane_isPavingCollection
    hq0 hq1 hrat
  change charPuiseux _ hrat = qMatroidCharPoly M₀ + _ at hstep
  rw [charPuiseux_congr hMM₀ hrat hM, hM₀, Set.ncard_empty, Set.ncard_singleton, ZMod.card,
    show Nat.choose 2 2 = 1 by decide, Algebra.smul_def] at hstep
  norm_num [map_ofNat] at hstep
  have heq1 : charPuiseux M hM = qMatroidCharPoly M₁ - 2 + 2 * puiseuxPow (1 - q) := by
    linear_combination hstep
  exact ⟨heq1, by rw [heq1, example73_moebius_eq]; norm_num⟩

/-- **Example 7.3, Explicit Characteristic Puiseux Polynomial** (`main.tex`, line 1174):
$\chi_{\mathcal{M}}(t) = t^2 - 7 t + 4 + 2 t^{1 - q}$. -/
theorem charPuiseux_convComb_zmod2_fin3 (q : ℚ) (hq0 : 0 < q) (hq1 : q < 1)
    (hM : ((QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2).toQPolymatroid.convComb
      example73PavingMatroid.toQPolymatroid (q : ℝ) (Rat.cast_nonneg.mpr hq0.le)
      ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one)).IsRational) :
    charPuiseux ((QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2).toQPolymatroid.convComb
      example73PavingMatroid.toQPolymatroid (q : ℝ) (Rat.cast_nonneg.mpr hq0.le)
      ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one)) hM =
      puiseuxVar ^ 2 - 7 * puiseuxVar + 4 + 2 * puiseuxPow (1 - q) := by
  rw [(charPuiseux_convComb_zmod2_fin3_eq_first q hq0 hq1 hM).1,
    qMatroidCharPoly_uniform_two_zmod2_fin3]; ring

/-- **Example 7.3, Second Comparison Identity** (`main.tex`, line 1188). -/
theorem charPuiseux_convComb_zmod2_fin3_eq_second (q : ℚ) (hq0 : 0 < q) (hq1 : q < 1)
    (hM : ((QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2).toQPolymatroid.convComb
      example73PavingMatroid.toQPolymatroid (q : ℝ) (Rat.cast_nonneg.mpr hq0.le)
      ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one)).IsRational) :
    let M := (QMatroid.uniform (ZMod 2) (Fin 3 → ZMod 2) 2).toQPolymatroid.convComb
      example73PavingMatroid.toQPolymatroid (q : ℝ) (Rat.cast_nonneg.mpr hq0.le)
      ((Rat.cast_le.mpr hq1.le).trans_eq Rat.cast_one)
    charPuiseux M hM =
        qMatroidCharPoly example73PavingMatroid - 2 * puiseuxVar + 2 * puiseuxPow (1 - q) ∧
      charPuiseux M hM = qMatroidCharPoly example73PavingMatroid -
          (subspaceMoebius (ZMod 2) example73Subspace : TauCeti.puiseuxField ℂ) * puiseuxVar +
        (subspaceMoebius (ZMod 2) example73Subspace : TauCeti.puiseuxField ℂ) *
          puiseuxPow (1 - q) := by
  intro M; have heq : charPuiseux M hM =
      qMatroidCharPoly example73PavingMatroid - 2 * puiseuxVar + 2 * puiseuxPow (1 - q) := by
    rw [charPuiseux_convComb_zmod2_fin3 q hq0 hq1 hM, qMatroidCharPoly_paving_zmod2_fin3]; ring
  exact ⟨heq, by rw [heq, example73_moebius_eq]; norm_num⟩

/-- **Boundary Counterexample at $k = n$** (`main.tex`, line 1195):
at $k = n = 2$ on $\mathbb{F}_2^2$, $\mathcal{S}_1 = \{\top\}$ and $\mathcal{S}_2 = \emptyset$
satisfy `QMatroid.IsPavingCollection 2` and induce $\mathcal{M}_1 = \mathcal{U}_{1,2}(2)$ and
$\mathcal{M}_2 = \mathcal{U}_{2,2}(2)$ via Proposition 5.1's rank formula, yet at $\lambda = 1/2$,
$\chi_{\mathcal{M}}(t) = t^{3/2} - 3 t^{1/2} + 2$ differs from Theorem 7.4(1)'s right-hand side
$-t + 2 t^{1/2} - 1$. -/
theorem charPuiseux_paving_convComb_ne_at_top_dim :
    let 𝒮₁ : Set (Submodule (ZMod 2) (Fin 2 → ZMod 2)) := {⊤}
    let 𝒮₂ : Set (Submodule (ZMod 2) (Fin 2 → ZMod 2)) := ∅
    let M₁ := QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1
    let M₂ := QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 2
    let M := M₁.toQPolymatroid.convComb M₂.toQPolymatroid
      ((1 / 2 : ℚ) : ℝ) (by norm_num) (by norm_num)
    let hM : M.IsRational := isRational_convComb M₁.toQPolymatroid_isDenominator_one.isRational
      M₂.toQPolymatroid_isDenominator_one.isRational (by norm_num) (by norm_num)
    let rhs₁ : TauCeti.puiseuxField ℂ := qMatroidCharPoly M₁ +
      ((-1 : ℂ) ^ 2 * (Fintype.card (ZMod 2) : ℂ) ^ Nat.choose 2 2) •
        ((𝒮₁.ncard : TauCeti.puiseuxField ℂ) * (puiseuxPow (1 / 2) - puiseuxVar) +
          (𝒮₂.ncard : TauCeti.puiseuxField ℂ) * (puiseuxPow (1 - 1 / 2) - 1))
    Disjoint 𝒮₁ 𝒮₂ ∧ QMatroid.IsPavingCollection 2 𝒮₁ ∧ QMatroid.IsPavingCollection 2 𝒮₂ ∧
      (∀ V : Submodule (ZMod 2) (Fin 2 → ZMod 2),
        (if V = ⊤ then 2 - 1 else min (Module.finrank (ZMod 2) V) 2) = M₁.rk V) ∧
      charPuiseux M hM = puiseuxPow (3 / 2) - 3 * puiseuxPow (1 / 2) + 2 ∧
      rhs₁ = -puiseuxVar + 2 * puiseuxPow (1 / 2) - 1 ∧ charPuiseux M hM ≠ rhs₁ := by
  intro 𝒮₁ 𝒮₂ M₁ M₂ M hM rhs₁
  have hS1 : QMatroid.IsPavingCollection 2 𝒮₁ := by
    rw [QMatroid.isPavingCollection_singleton, finrank_top, Module.finrank_fin_fun]
  have hpw : ∀ V : Submodule (ZMod 2) (Fin 2 → ZMod 2),
      (if V = ⊤ then 2 - 1 else min (Module.finrank (ZMod 2) V) 2) = M₁.rk V := fun V ↦ by
    rw [QMatroid.uniform_rk_apply]; by_cases hV : V = ⊤
    · subst hV; simp
    · simp only [hV, ↓reduceIte]
      have hlt : Module.finrank (ZMod 2) V < 2 := lt_of_le_of_ne
        (by simpa [Module.finrank_fin_fun] using Submodule.finrank_le V) fun heq ↦
        hV (Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using heq))
      omega
  have hrkM : ∀ X : Submodule (ZMod 2) (Fin 2 → ZMod 2), ratRk M hM X =
      (1 / 2 : ℚ) * (min 1 (Module.finrank (ZMod 2) X) : ℕ) +
        (1 / 2 : ℚ) * (min 2 (Module.finrank (ZMod 2) X) : ℕ) := fun X ↦ by
    rw [ratRk_convComb M₁.toQPolymatroid_isDenominator_one.isRational
      M₂.toQPolymatroid_isDenominator_one.isRational _ _ hM, ratRk_toQPolymatroid,
      ratRk_toQPolymatroid, QMatroid.uniform_rk_apply, QMatroid.uniform_rk_apply]; ring
  have hcharM : charPuiseux M hM = puiseuxPow (3 / 2) - 3 * puiseuxPow (1 / 2) + 2 := by
    rw [charPuiseux_eq_sum_finrank M hM
      (fun i ↦ (1 / 2 : ℚ) * (min 1 i : ℕ) + (1 / 2 : ℚ) * (min 2 i : ℕ)) hrkM]
    simp only [Module.finrank_fin_fun, ZMod.card, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, qBinom_self, qBinom_one_right, qBinom_zero_right]
    norm_num; ring
  have hM1 : qMatroidCharPoly M₁ = puiseuxVar - 1 := by
    rw [qMatroidCharPoly, charPuiseux_eq_sum_finrank _ _ (fun i ↦ (min 1 i : ℕ)) fun X ↦ by
      simp [M₁, QMatroid.uniform_rk_apply]]
    simp only [Module.finrank_fin_fun, ZMod.card, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, qBinom_self, qBinom_one_right, qBinom_zero_right]
    norm_num [puiseuxPow_one]; ring
  have hrhs1 : rhs₁ = -puiseuxVar + 2 * puiseuxPow (1 / 2) - 1 := by
    change qMatroidCharPoly M₁ +
        ((-1 : ℂ) ^ 2 * (Fintype.card (ZMod 2) : ℂ) ^ Nat.choose 2 2) •
          ((({⊤} : Set _).ncard : TauCeti.puiseuxField ℂ) * (puiseuxPow (1 / 2) - puiseuxVar) +
            ((∅ : Set _).ncard : TauCeti.puiseuxField ℂ) * (puiseuxPow (1 - 1 / 2) - 1)) = _
    rw [hM1, ZMod.card, show Nat.choose 2 2 = 1 by decide, Set.ncard_singleton, Set.ncard_empty,
      Algebra.smul_def]; norm_num [map_ofNat]; ring
  have hne : charPuiseux M hM ≠ rhs₁ := fun heq ↦ by
    have hc := congrArg (fun f : TauCeti.puiseuxField ℂ ↦ (f : HahnSeries ℚ ℂ).coeff (3 / 2)) heq
    have hlhs : puiseuxPow (3 / 2) - 3 * puiseuxPow (1 / 2) + 2 =
        puiseuxMonomial (3 / 2) 1 - puiseuxMonomial (1 / 2) 3 + puiseuxMonomial 0 2 := by
      simp only [puiseuxMonomial_eq_mul, puiseuxPow_zero, mul_one, map_one, map_ofNat]; ring
    have hrhs : -puiseuxVar + 2 * puiseuxPow (1 / 2) - 1 =
        -puiseuxMonomial 1 1 + puiseuxMonomial (1 / 2) 2 - puiseuxMonomial 0 1 := by
      simp only [puiseuxMonomial_eq_mul, puiseuxVar_def, puiseuxPow_zero, mul_one, map_one,
        map_ofNat]; ring
    rw [hcharM, hrhs1, hlhs, hrhs] at hc
    change ((puiseuxMonomial (3 / 2) 1 : HahnSeries ℚ ℂ) -
        (puiseuxMonomial (1 / 2) 3 : HahnSeries ℚ ℂ) +
        (puiseuxMonomial 0 2 : HahnSeries ℚ ℂ)).coeff (3 / 2) =
      (-(puiseuxMonomial 1 1 : HahnSeries ℚ ℂ) +
        (puiseuxMonomial (1 / 2) 2 : HahnSeries ℚ ℂ) -
        (puiseuxMonomial 0 1 : HahnSeries ℚ ℂ)).coeff (3 / 2) at hc
    simp only [coe_puiseuxMonomial, HahnSeries.coeff_add, HahnSeries.coeff_sub,
      HahnSeries.coeff_neg, HahnSeries.coeff_single] at hc; norm_num at hc
  exact ⟨Set.disjoint_empty 𝒮₁, hS1, QMatroid.isPavingCollection_empty 2, hpw, hcharM, hrhs1, hne⟩

/-- **Remark 7.2(a), Empty-Support Counterexample** (`main.tex`, line 1146):
for $\mathcal{M} = \mathcal{U}_{0,2}(2)$, $\chi_{\mathcal{M}}(t) = 0$ has empty support, so
neither `0` nor $\rho(E) = 0$ lies in the support. -/
theorem charPuiseux_uniform_zero_zmod2_fin2 :
    let M := QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 0
    qMatroidCharPoly M = 0 ∧ (qMatroidCharPoly M : HahnSeries ℚ ℂ).support = ∅ := by
  intro M
  have hzero : qMatroidCharPoly M = 0 := by
    rw [qMatroidCharPoly, charPuiseux_eq_sum_finrank _ _ (fun _ ↦ 0) fun X ↦ by
      simp [M, QMatroid.uniform_rk_apply]]
    simp only [Module.finrank_fin_fun, ZMod.card, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, qBinom_self, qBinom_one_right, qBinom_zero_right]
    norm_num [sub_self, puiseuxPow_zero]
  have hsupp : (qMatroidCharPoly M : HahnSeries ℚ ℂ).support = ∅ := by
    rw [hzero]; simp
  exact ⟨hzero, hsupp⟩

/-- **Remark 7.2(a), Loop-Free Positive-Rank Counterexample** (`main.tex`, line 1146):
on $\mathbb{F}_2^2$ with $\mathcal{S} = \{\langle 01 \rangle\}$, the convex combination
$\mathcal{M} = \frac{1}{2}\mathcal{M}_{\mathcal{S}} + \frac{1}{2}\mathcal{U}_{1,2}(2)$
is loop-free (`M.IsFlat ⊥`) with `M.rank = 1`, yet $\chi_{\mathcal{M}}(t) = t - t^{1/2}$ has
support `{1 / 2, 1}` (`0 ∉ support`, minimal exponent `1 / 2 ≠ 0`). -/
theorem charPuiseux_loopFree_min_exp_counterexample :
    let ℓ : Submodule (ZMod 2) (Fin 2 → ZMod 2) := (ZMod 2) ∙ (![0, 1] : Fin 2 → ZMod 2)
    let hℓ : Module.finrank (ZMod 2) ℓ = 1 :=
      finrank_span_singleton fun h ↦ by have h1 := congrFun h 1; simp at h1
    let h𝒮 : QMatroid.IsPavingCollection 1 ({ℓ} : Set (Submodule (ZMod 2) (Fin 2 → ZMod 2))) :=
      (QMatroid.isPavingCollection_singleton 1 ℓ).mpr hℓ
    let hkn : 1 + 1 ≤ Module.finrank (ZMod 2) (Fin 2 → ZMod 2) :=
      (Module.finrank_fin_fun (R := ZMod 2) (n := 2)).symm ▸ le_rfl
    let M₁ := QMatroid.ofPavingCollection le_rfl hkn h𝒮
    let M₂ := QMatroid.uniform (ZMod 2) (Fin 2 → ZMod 2) 1
    let M := M₁.toQPolymatroid.convComb M₂.toQPolymatroid ((1 / 2 : ℚ) : ℝ)
      (by norm_num) (by norm_num)
    let hM : M.IsRational := isRational_convComb M₁.toQPolymatroid_isDenominator_one.isRational
      M₂.toQPolymatroid_isDenominator_one.isRational (by norm_num) (by norm_num)
    M.IsFlat ⊥ ∧ M.rank = 1 ∧ charPuiseux M hM = puiseuxVar - puiseuxPow (1 / 2) ∧
      (0 : ℚ) ∉ (charPuiseux M hM : HahnSeries ℚ ℂ).support ∧
      (charPuiseux M hM : HahnSeries ℚ ℂ).support = {1 / 2, 1} := by
  intro ℓ hℓ h𝒮 hkn M₁ M₂ M hM
  have hm1_top : M₁.rank = 1 := QMatroid.ofPavingCollection_rank le_rfl hkn h𝒮
  have hm2_top : M₂.rank = 1 := by simp [M₂]
  have hM_rank : M.rank = 1 := by
    rw [QPolymatroid.convComb_rank, QMatroid.toQPolymatroid_rank, QMatroid.toQPolymatroid_rank,
      hm1_top, hm2_top]; norm_num
  have hflat : M.IsFlat ⊥ := (QPolymatroid.isFlat_def M ⊥).mpr fun v hv1 _ ↦ by
    have hv_rk2 : M₂.rk v = 1 := by simp [M₂, QMatroid.uniform_rk_apply, hv1]
    have hv_pos : 0 < M.rk v := by
      rw [QPolymatroid.convComb_rk_apply, QMatroid.toQPolymatroid_rk, QMatroid.toQPolymatroid_rk,
        hv_rk2]
      have h0 : (0 : ℝ) ≤ (M₁.rk v : ℝ) := Nat.cast_nonneg _
      norm_num; linarith
    simpa [bot_sup_eq, M.rk_bot] using hv_pos
  have hM2_char : qMatroidCharPoly M₂ = puiseuxVar - 1 := by
    rw [qMatroidCharPoly, charPuiseux_eq_sum_finrank _ _ (fun i ↦ (min 1 i : ℕ)) fun X ↦ by
      simp [M₂, QMatroid.uniform_rk_apply]]
    simp only [Module.finrank_fin_fun, ZMod.card, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add, qBinom_self, qBinom_one_right, qBinom_zero_right]
    norm_num [puiseuxPow_one]; ring
  set M₀ := QMatroid.ofPavingCollection le_rfl hkn (QMatroid.isPavingCollection_empty 1)
  have hM₀_eq : M₀ = M₂ := QMatroid.ofPavingCollection_empty le_rfl hkn _
  have hsymm : M₁.toQPolymatroid.convComb M₂.toQPolymatroid ((1 / 2 : ℚ) : ℝ)
      (by norm_num) (by norm_num) =
      M₁.toQPolymatroid.convComb M₀.toQPolymatroid ((1 / 2 : ℚ) : ℝ)
      (by norm_num) (by norm_num) := by rw [hM₀_eq]
  have hrat₀ : (M₁.toQPolymatroid.convComb M₀.toQPolymatroid ((1 / 2 : ℚ) : ℝ)
      (by norm_num) (by norm_num)).IsRational :=
    isRational_convComb M₁.toQPolymatroid_isDenominator_one.isRational
      M₀.toQPolymatroid_isDenominator_one.isRational (by norm_num) (by norm_num)
  have hchar_eq : charPuiseux M hM = puiseuxVar - puiseuxPow (1 / 2) := by
    have hstep := charPuiseux_paving_convComb_eq_second le_rfl hkn (Set.disjoint_empty {ℓ})
      h𝒮 (QMatroid.isPavingCollection_empty 1) (q := 1 / 2) (by norm_num) (by norm_num) hrat₀
    change charPuiseux _ hrat₀ = qMatroidCharPoly M₀ + _ at hstep
    rw [charPuiseux_congr hsymm hM hrat₀, hstep, hM₀_eq, hM2_char, Set.ncard_singleton,
      Set.ncard_empty, ZMod.card, show Nat.choose 1 2 = 0 by decide, Algebra.smul_def]
    simp
  have hsupp : (charPuiseux M hM : HahnSeries ℚ ℂ).support = {1 / 2, 1} := by
    ext e; rw [HahnSeries.mem_support, hchar_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    change ((puiseuxVar : HahnSeries ℚ ℂ) -
        (puiseuxPow (1 / 2) : HahnSeries ℚ ℂ)).coeff e ≠ 0 ↔ _
    simp only [coe_puiseuxVar, coe_puiseuxPow, HahnSeries.coeff_sub, HahnSeries.coeff_single]
    by_cases h1 : e = 1 <;> by_cases h2 : e = 1 / 2
    · exfalso; linarith
    · subst h1; norm_num [h2]
    · subst h2; norm_num [h1]
    · have h2' : e ≠ 2⁻¹ := by simpa using h2
      simp [h1, h2']
  have hnot0 : (0 : ℚ) ∉ (charPuiseux M hM : HahnSeries ℚ ℂ).support := by
    rw [hsupp]; norm_num
  exact ⟨hflat, hM_rank, hchar_eq, hnot0, hsupp⟩

end Papers.arxiv_2505_08018
