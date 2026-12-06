module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandra Kowalska, "Sárközy's theorem
   in $\mathbf{F}_2[x]$", arXiv:2510.27573, https://arxiv.org/abs/2510.27573. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.QuadraticInvolution
public import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2510_27573.FourierDefs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Data.Finset.Card
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicative
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Appendix A Arithmetic, Dirichlet Approximation, and Irreducible Counts over $\mathbf{F}_q[x]$

This module formalizes Appendix A (`\label{section_appendix}`) over arbitrary finite fields
`F` (`[Field F] [Finite F]`, cardinality $q = |F|$) and the $\mathbf{F}_2[x]$ irreducible degree
bound used in Section 5 (`\label{original_4_2}`) of Aleksandra Kowalska,
*"Sárközy's theorem in $\mathbf{F}_2[x]$"* (`arXiv:2510.27573`):

1. **Dirichlet approximation in $\mathbf{F}_q((x^{-1}))$ (`\label{dirichlet}`)**:
   - `exists_dirichlet_approx` and `exists_dirichlet_approx_neg`: for any finite field $F$,
     $n \ge 1$, and $\theta \in F((x^{-1}))$, existence of coprime $u, s \in F[x]$ with
     $s \neq 0$, $\deg s < n$, and $|\theta - u/s|_\infty \le q^{-n - \deg s}$.
2. **Pointwise divisor bound (`\label{divisor_bound}`)**:
   - `exists_polyDivisorCount_le_rpow`: for any finite field $F$ and $\varepsilon > 0$,
     $\tau(f) \ll_{\varepsilon, F} q^{\varepsilon \deg f}$ for all nonzero $f \in F[x]$.
3. **Divisor-function moment bound on $G_N(F)$ (`\label{original_A_1}`)**:
   - `polyDivisorCount_mul_le` and `exists_sum_polyDivisorCount_pow_le`: for any finite field $F$,
     $B \in \mathbb{N}$, and $N \ge 1$, $\sum_{0 \neq f \in G_N(F)} \tau(f)^B \le C_{B,F} q^N N^k$.
4. **Polynomial Ramanujan sums (`\label{ramanujamsums}`)**:
   - `ramanujanSum`, `ramanujanSum_eq_sum_units`, `ramanujanSum_eq_sum_monicDivisors_moebius`,
     `ramanujanSum_eq_moebius_of_isCoprime`, and `norm_ramanujanSum_le`:
     $\bigl\|\sum_{a \in (F[x]/(h))^\times} e(ac/h)\bigr\| \le q^{\deg \gcd(c, h)}$ for $h \neq 0$,
     alongside real-valued specialization `ramanujanSumReal` and `abs_ramanujanSumReal_le` on
     $\mathbf{F}_2[x]$.
5. **Irreducible polynomial degree-slice count bound (`\label{original_4_2}`)**:
   - `card_irreducible_natDegree_le` and `card_irreducible_natDegree_le_div`:
     $n \cdot I_n \le 2^n$ for all $n \ge 1$ in $\mathbf{F}_2[x]$.
-/

@[expose] public section

open scoped LaurentSeries Polynomial

namespace Papers.arxiv_2510_27573

private theorem monicAssociate_spec {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) :
    (Polynomial.C f.leadingCoeff⁻¹ * f).Monic ∧
      Associated f (Polynomial.C f.leadingCoeff⁻¹ * f) := by
  have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf
  refine ⟨?_, (associated_unit_mul_left f _
    ((IsUnit.mk0 _ (inv_ne_zero hlc)).map Polynomial.C)).symm⟩
  rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    inv_mul_cancel₀ hlc]

private theorem mul_divByMonic_self_of_monic {F : Type*} [Field F] {d f : F[X]}
    (hdm : d.Monic) (hdf : d ∣ f) : d * (f /ₘ d) = f := by
  have h := Polynomial.modByMonic_add_div f d
  rwa [(Polynomial.modByMonic_eq_zero_iff_dvd hdm).mpr hdf, zero_add] at h

private theorem mul_divByMonic_self {d f : (ZMod 2)[X]} (hd : d ≠ 0) (hdf : d ∣ f) :
    d * (f /ₘ d) = f :=
  mul_divByMonic_self_of_monic (monic_of_ne_zero hd) hdf

private theorem isCoprime_iff_isUnit_gcd {F : Type*} [Field F] [DecidableEq F] (a b : F[X]) :
    IsCoprime a b ↔ IsUnit (EuclideanDomain.gcd a b) := by
  refine ⟨fun hcop ↦ hcop.isUnit_of_dvd'
    (EuclideanDomain.gcd_dvd_left a b) (EuclideanDomain.gcd_dvd_right a b), fun hu ↦ ?_⟩
  obtain ⟨v, hv⟩ := hu
  refine ⟨Polynomial.C ((v⁻¹ : F[X]ˣ).1.coeff 0) * EuclideanDomain.gcdA a b,
    Polynomial.C ((v⁻¹ : F[X]ˣ).1.coeff 0) * EuclideanDomain.gcdB a b, ?_⟩
  have h1 : (v⁻¹ : F[X]ˣ).1 * EuclideanDomain.gcd a b = 1 := by
    rw [← hv]; exact Units.inv_mul v
  have hv_deg : ((v⁻¹ : F[X]ˣ).1).natDegree = 0 :=
    Polynomial.natDegree_eq_zero_of_isUnit (v⁻¹).isUnit
  have hv_eq : Polynomial.C ((v⁻¹ : F[X]ˣ).1.coeff 0) = (v⁻¹ : F[X]ˣ).1 :=
    (Polynomial.eq_C_of_natDegree_eq_zero hv_deg).symm
  rw [hv_eq]
  have hbez := EuclideanDomain.gcd_eq_gcd_ab a b
  calc (v⁻¹ : F[X]ˣ).1 * EuclideanDomain.gcdA a b * a +
        (v⁻¹ : F[X]ˣ).1 * EuclideanDomain.gcdB a b * b
      = (v⁻¹ : F[X]ˣ).1 * (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) := by
        ring
    _ = (v⁻¹ : F[X]ˣ).1 * EuclideanDomain.gcd a b := by rw [← hbez]
    _ = 1 := h1

private theorem isCoprime_div_gcd_monic {F : Type*} [Field F] [DecidableEq F] {a b : F[X]}
    (hg : EuclideanDomain.gcd a b ≠ 0) :
    let g₀ := Polynomial.C (EuclideanDomain.gcd a b).leadingCoeff⁻¹ * EuclideanDomain.gcd a b
    IsCoprime (a /ₘ g₀) (b /ₘ g₀) := by
  intro g₀
  obtain ⟨hg₀m, hassoc⟩ := monicAssociate_spec hg
  have hga : g₀ ∣ a := hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left a b)
  have hgb : g₀ ∣ b := hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right a b)
  have ha : g₀ * (a /ₘ g₀) = a := mul_divByMonic_self_of_monic hg₀m hga
  have hb : g₀ * (b /ₘ g₀) = b := mul_divByMonic_self_of_monic hg₀m hgb
  set c := (EuclideanDomain.gcd a b).leadingCoeff⁻¹
  refine ⟨Polynomial.C c * EuclideanDomain.gcdA a b,
    Polynomial.C c * EuclideanDomain.gcdB a b, mul_left_cancel₀ hg₀m.ne_zero ?_⟩
  calc g₀ * (Polynomial.C c * EuclideanDomain.gcdA a b * (a /ₘ g₀) +
        Polynomial.C c * EuclideanDomain.gcdB a b * (b /ₘ g₀))
      = Polynomial.C c * ((g₀ * (a /ₘ g₀)) * EuclideanDomain.gcdA a b +
          (g₀ * (b /ₘ g₀)) * EuclideanDomain.gcdB a b) := by ring
    _ = Polynomial.C c * (a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b) := by
        rw [ha, hb]
    _ = g₀ := by rw [← EuclideanDomain.gcd_eq_gcd_ab a b]
    _ = g₀ * 1 := (mul_one g₀).symm

/-! ### 0. General finite-field degree slices, completions, and additive characters -/

section FiniteFieldHelpers

/-- Degree slice $G_N(F) = \{f \in F[x] : \deg f < N\}$ over any finite field $F$. -/
noncomputable def polyDegreeLtOf (F : Type*) [Field F] [Finite F] (N : ℕ) : Finset F[X] := by
  classical
  let _ := Fintype.ofFinite F
  exact Finset.univ.image fun v : Fin N → F ↦ ((Polynomial.degreeLTEquiv F N).symm v).1

@[simp] theorem mem_polyDegreeLtOf {F : Type*} [Field F] [Finite F] {N : ℕ} {f : F[X]} :
    f ∈ polyDegreeLtOf F N ↔ f.degree < (N : WithBot ℕ) := by
  classical
  let _ := Fintype.ofFinite F
  rw [polyDegreeLtOf, Finset.mem_image]
  refine ⟨?_, fun hf ↦ ?_⟩
  · rintro ⟨v, _, rfl⟩
    exact Polynomial.mem_degreeLT.mp ((Polynomial.degreeLTEquiv F N).symm v).2
  · refine ⟨Polynomial.degreeLTEquiv F N ⟨f, Polynomial.mem_degreeLT.mpr hf⟩,
      Finset.mem_univ _, ?_⟩
    exact congrArg Subtype.val ((Polynomial.degreeLTEquiv F N).symm_apply_apply _)

theorem mem_polyDegreeLtOf_iff_natDegree_lt {F : Type*} [Field F] [Finite F] {N : ℕ} {f : F[X]}
    (hf : f ≠ 0) : f ∈ polyDegreeLtOf F N ↔ f.natDegree < N := by
  rw [mem_polyDegreeLtOf, Polynomial.degree_eq_natDegree hf, Nat.cast_lt]

@[simp] theorem card_polyDegreeLtOf (F : Type*) [Field F] [Finite F] (N : ℕ) :
    (polyDegreeLtOf F N).card = Nat.card F ^ N := by
  classical
  let _ := Fintype.ofFinite F
  have hinj : Function.Injective fun v : Fin N → F ↦
      ((Polynomial.degreeLTEquiv F N).symm v).1 :=
    Subtype.val_injective.comp (Polynomial.degreeLTEquiv F N).symm.injective
  rw [polyDegreeLtOf, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin, Nat.card_eq_fintype_card]

theorem zero_mem_polyDegreeLtOf (F : Type*) [Field F] [Finite F] (N : ℕ) :
    (0 : F[X]) ∈ polyDegreeLtOf F N := by
  rw [mem_polyDegreeLtOf, Polynomial.degree_zero]; exact WithBot.bot_lt_coe N

theorem add_mem_polyDegreeLtOf {F : Type*} [Field F] [Finite F] {N : ℕ} {f g : F[X]}
    (hf : f ∈ polyDegreeLtOf F N) (hg : g ∈ polyDegreeLtOf F N) :
    f + g ∈ polyDegreeLtOf F N := by
  rw [mem_polyDegreeLtOf] at hf hg ⊢
  exact (Polynomial.degree_add_le f g).trans_lt (max_lt hf hg)

theorem sub_mem_polyDegreeLtOf {F : Type*} [Field F] [Finite F] {N : ℕ} {f g : F[X]}
    (hf : f ∈ polyDegreeLtOf F N) (hg : g ∈ polyDegreeLtOf F N) :
    f - g ∈ polyDegreeLtOf F N := by
  rw [mem_polyDegreeLtOf] at hf hg ⊢
  exact (Polynomial.degree_sub_le f g).trans_lt (max_lt hf hg)

@[simp] theorem polyDegreeLtOf_zmod2 (N : ℕ) : polyDegreeLtOf (ZMod 2) N = polyDegreeLt N := by
  ext f; rw [mem_polyDegreeLtOf, mem_polyDegreeLt]

private theorem two_le_natCard (F : Type*) [Field F] [Finite F] : 2 ≤ Nat.card F := by
  let _ := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]; exact Fintype.one_lt_card

private theorem one_lt_natCard_real (F : Type*) [Field F] [Finite F] : (1 : ℝ) < Nat.card F := by
  exact_mod_cast (two_le_natCard F : 2 ≤ Nat.card F)

/-- Canonical ring embedding $F[x] \hookrightarrow F((x^{-1}))$ at infinity. -/
noncomputable def polyToLaurentInfOf (F : Type*) [Field F] : F[X] →+* LaurentSeries F :=
  (RatFunc.toLaurentInf F).toRingHom.comp (algebraMap F[X] (RatFunc F))

theorem polyToLaurentInfOf_injective (F : Type*) [Field F] :
    Function.Injective (polyToLaurentInfOf F) :=
  (RatFunc.toLaurentInf_injective F).comp (IsFractionRing.injective F[X] (RatFunc F))

theorem polyToLaurentInfOf_ne_zero {F : Type*} [Field F] {f : F[X]} (hf : f ≠ 0) :
    polyToLaurentInfOf F f ≠ 0 :=
  (map_ne_zero_iff (polyToLaurentInfOf F) (polyToLaurentInfOf_injective F)).mpr hf

theorem infNorm_polyToLaurentInfOf {F : Type*} [Field F] {q : ℝ} {f : F[X]} (hf : f ≠ 0) :
    LaurentSeries.infNorm q (polyToLaurentInfOf F f) = q ^ f.natDegree :=
  LaurentSeries.infNorm_toLaurentInf_poly q hf

/-- Embedding of a polynomial fraction $u / s$ into $F((x^{-1}))$. -/
noncomputable def fracToLaurentInfOf (F : Type*) [Field F] (u s : F[X]) : LaurentSeries F :=
  polyToLaurentInfOf F u / polyToLaurentInfOf F s

lemma fracToLaurentInfOf_def (F : Type*) [Field F] (u s : F[X]) :
    fracToLaurentInfOf F u s = polyToLaurentInfOf F u / polyToLaurentInfOf F s := rfl

@[simp] theorem fracToLaurentInfOf_zero_left (F : Type*) [Field F] (s : F[X]) :
    fracToLaurentInfOf F 0 s = 0 := by rw [fracToLaurentInfOf_def, map_zero, zero_div]

theorem fracToLaurentInfOf_add_left (F : Type*) [Field F] (u₁ u₂ s : F[X]) :
    fracToLaurentInfOf F (u₁ + u₂) s =
      fracToLaurentInfOf F u₁ s + fracToLaurentInfOf F u₂ s := by
  rw [fracToLaurentInfOf_def, fracToLaurentInfOf_def, fracToLaurentInfOf_def, map_add, add_div]

theorem fracToLaurentInfOf_mul_cancel {F : Type*} [Field F] {c u s : F[X]} (hc : c ≠ 0) :
    fracToLaurentInfOf F (c * u) (c * s) = fracToLaurentInfOf F u s := by
  rw [fracToLaurentInfOf_def, fracToLaurentInfOf_def, map_mul, map_mul,
    mul_div_mul_left _ _ (polyToLaurentInfOf_ne_zero hc)]

theorem fracToLaurentInfOf_zmod2 (u s : (ZMod 2)[X]) :
    fracToLaurentInfOf (ZMod 2) u s = fracToLaurentInf u s := rfl

/-- Complex additive character $e_F(\alpha) = \psi_F(\alpha_{-1})$ on $F((x^{-1}))$, where
$\psi_F$ is the canonical trace character `AddChar.FiniteField.stdAddChar F`. -/
noncomputable def addCharInfOf (F : Type*) [Field F] [Finite F]
    (α : LaurentSeries F) : ℂ :=
  AddChar.FiniteField.stdAddChar F (α.coeff 1)

lemma addCharInfOf_def (F : Type*) [Field F] [Finite F] (α : LaurentSeries F) :
    addCharInfOf F α = AddChar.FiniteField.stdAddChar F (α.coeff 1) := rfl

@[simp] theorem addCharInfOf_zero (F : Type*) [Field F] [Finite F] :
    addCharInfOf F 0 = 1 := by
  rw [addCharInfOf_def, HahnSeries.coeff_zero, AddChar.map_zero_eq_one]

theorem addCharInfOf_add (F : Type*) [Field F] [Finite F] (α β : LaurentSeries F) :
    addCharInfOf F (α + β) = addCharInfOf F α * addCharInfOf F β := by
  rw [addCharInfOf_def, addCharInfOf_def, addCharInfOf_def, HahnSeries.coeff_add,
    AddChar.map_add_eq_mul]

@[simp] theorem norm_addCharInfOf (F : Type*) [Field F] [Finite F] (α : LaurentSeries F) :
    ‖addCharInfOf F α‖ = 1 := by
  let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩
  let _ : NeZero (ringChar F) := ⟨(CharP.char_is_prime F _).ne_zero⟩
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  rw [addCharInfOf_def, AddChar.FiniteField.stdAddChar_apply, ZMod.stdAddChar_apply,
    Circle.norm_coe]

@[simp] theorem addCharInfOf_polyToLaurentInfOf (F : Type*) [Field F] [Finite F] (f : F[X]) :
    addCharInfOf F (polyToLaurentInfOf F f) = 1 := by
  rw [addCharInfOf_def, polyToLaurentInfOf, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, RatFunc.coeff_toLaurentInf_poly, ite_eq_right (by decide : ¬ ((1 : ℤ) ≤ 0)),
    AddChar.map_zero_eq_one]

theorem addCharInfOf_fracToLaurentInfOf_congr {F : Type*} [Field F] [Finite F] {f₁ f₂ h : F[X]}
    (hcongr : h ∣ f₁ - f₂) :
    addCharInfOf F (fracToLaurentInfOf F f₁ h) = addCharInfOf F (fracToLaurentInfOf F f₂ h) := by
  rcases eq_or_ne h 0 with rfl | hh
  · obtain ⟨q, hq⟩ := hcongr; rw [zero_mul, sub_eq_zero] at hq; rw [hq]
  · obtain ⟨q, hq⟩ := hcongr
    have hf₁ : f₁ = f₂ + h * q := by linear_combination hq
    rw [hf₁, fracToLaurentInfOf_add_left, fracToLaurentInfOf_def F (h * q), map_mul,
      mul_div_cancel_left₀ _ (polyToLaurentInfOf_ne_zero hh), addCharInfOf_add,
      addCharInfOf_polyToLaurentInfOf, mul_one]

private theorem zmod2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide

theorem addCharInfOf_zmod2 (α : LaurentSeries (ZMod 2)) :
    addCharInfOf (ZMod 2) α = (addCharInf α : ℂ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [addCharInfOf_def, AddChar.FiniteField.stdAddChar_zmod_apply, addCharInf_def]
  rcases zmod2_cases (α.coeff 1) with h0 | h1
  · simp [h0]
  · rw [h1, ite_eq_right one_ne_zero]
    have h1coe : (1 : ZMod 2) = ((1 : ℤ) : ZMod 2) := rfl
    rw [h1coe, ZMod.stdAddChar_coe]
    have hexp : (2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ)) =
        (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I]; norm_num

end FiniteFieldHelpers

/-! ### 1. Dirichlet approximation in $F((x^{-1}))$ (`\label{dirichlet}`) -/

section DirichletApprox

/-- Lemma `\label{dirichlet}`: for any finite field $F$ of cardinality $q$, any $n \ge 1$, and
any $\theta \in F((x^{-1}))$, there exist coprime $u, s \in F[x]$ with $s \neq 0$,
$\deg s < n$, and $|\theta - u/s|_\infty \le q^{-n - \deg s}$. -/
theorem exists_dirichlet_approx {F : Type*} [Field F] [Finite F] {n : ℕ} (hn : 1 ≤ n)
    (θ : LaurentSeries F) :
    ∃ s u : F[X],
      s ≠ 0 ∧ IsCoprime u s ∧ s.natDegree < n ∧
      LaurentSeries.infNorm (Nat.card F : ℝ) (θ - fracToLaurentInfOf F u s) ≤
        (Nat.card F : ℝ) ^ (-((n : ℤ) + (s.natDegree : ℤ))) := by
  classical
  let _ := Fintype.ofFinite F
  have hq_pos : (1 : ℝ) < (Nat.card F : ℝ) := one_lt_natCard_real F
  have hcard : Fintype.card (Fin (n - 1) → F) < Fintype.card (polyDegreeLtOf F n) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, card_polyDegreeLtOf,
      Nat.card_eq_fintype_card]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card (by omega)
  obtain ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩, hs12, htail_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun s : polyDegreeLtOf F n ↦
      LaurentSeries.infTailCoords F (n - 1) (polyToLaurentInfOf F s.1 * θ)) hcard
  set s₀ : F[X] := s₁ - s₂
  have hs₀ : s₀ ≠ 0 := sub_ne_zero.mpr (fun h ↦ hs12 (Subtype.ext h))
  have hs₀_deg : s₀.natDegree < n :=
    (mem_polyDegreeLtOf_iff_natDegree_lt hs₀).mp (sub_mem_polyDegreeLtOf hs₁ hs₂)
  have htail0 : LaurentSeries.infTailCoords F (n - 1) (polyToLaurentInfOf F s₀ * θ) = 0 := by
    rw [map_sub, sub_mul, map_sub, htail_eq, sub_self]
  set u₀ : F[X] := LaurentSeries.infPolyPart F (polyToLaurentInfOf F s₀ * θ)
  set r₀ : LaurentSeries F := LaurentSeries.infFracPart F (polyToLaurentInfOf F s₀ * θ)
  have hnorm_r₀ : LaurentSeries.infNorm (Nat.card F : ℝ) r₀ ≤
      (Nat.card F : ℝ) ^ (-(n : ℤ)) := by
    have hle := (LaurentSeries.infTailCoords_eq_zero_iff hq_pos (n - 1)
      (polyToLaurentInfOf F s₀ * θ)).mp htail0
    rwa [show -((n - 1 : ℕ) : ℤ) - 1 = -(n : ℤ) by omega] at hle
  have hdiff₀ : θ - fracToLaurentInfOf F u₀ s₀ = r₀ / polyToLaurentInfOf F s₀ := by
    rw [fracToLaurentInfOf_def, eq_div_iff (polyToLaurentInfOf_ne_zero hs₀), sub_mul,
      div_mul_cancel₀ _ (polyToLaurentInfOf_ne_zero hs₀), mul_comm θ]
    have hsplit : polyToLaurentInfOf F u₀ + r₀ = polyToLaurentInfOf F s₀ * θ :=
      LaurentSeries.toLaurentInf_infPolyPart_add_infFracPart (polyToLaurentInfOf F s₀ * θ)
    rw [← hsplit, add_sub_cancel_left]
  have hbound₀ : LaurentSeries.infNorm (Nat.card F : ℝ) (θ - fracToLaurentInfOf F u₀ s₀) ≤
      (Nat.card F : ℝ) ^ (-((n : ℤ) + (s₀.natDegree : ℤ))) := by
    rw [hdiff₀, LaurentSeries.infNorm_div (by linarith), infNorm_polyToLaurentInfOf hs₀,
      ← zpow_natCast]
    calc LaurentSeries.infNorm (Nat.card F : ℝ) r₀ / (Nat.card F : ℝ) ^ (s₀.natDegree : ℤ)
        ≤ (Nat.card F : ℝ) ^ (-(n : ℤ)) / (Nat.card F : ℝ) ^ (s₀.natDegree : ℤ) :=
          div_le_div_of_nonneg_right hnorm_r₀ (zpow_nonneg (by positivity) _)
      _ = (Nat.card F : ℝ) ^ (-((n : ℤ) + (s₀.natDegree : ℤ))) := by
          rw [← zpow_sub₀ (by positivity)]; ring_nf
  set g : F[X] := EuclideanDomain.gcd u₀ s₀
  have hg₀ : g ≠ 0 := fun h0 ↦ hs₀ (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  obtain ⟨hg_m, hassoc⟩ := monicAssociate_spec hg₀
  set g₀ : F[X] := Polynomial.C g.leadingCoeff⁻¹ * g
  set u : F[X] := u₀ /ₘ g₀
  set s : F[X] := s₀ /ₘ g₀
  have hu : g₀ * u = u₀ :=
    mul_divByMonic_self_of_monic hg_m
      (hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left u₀ s₀))
  have hs : g₀ * s = s₀ :=
    mul_divByMonic_self_of_monic hg_m
      (hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right u₀ s₀))
  have hs_ne : s ≠ 0 := fun hs0 ↦ hs₀ (by rw [← hs, hs0, mul_zero])
  have hs_le : s.natDegree ≤ s₀.natDegree := by
    rw [← hs, Polynomial.natDegree_mul hg_m.ne_zero hs_ne]; omega
  refine ⟨s, u, hs_ne, isCoprime_div_gcd_monic hg₀, lt_of_le_of_lt hs_le hs₀_deg, ?_⟩
  rw [← fracToLaurentInfOf_mul_cancel hg_m.ne_zero, hu, hs]
  exact hbound₀.trans (zpow_le_zpow_right₀ (by linarith) (by omega))

/-- Negative-sign variant of Lemma `\label{dirichlet}` over any finite field $F$:
$\theta = -u/s + \eta$ for coprime $u, s \in F[x]$ with $s \neq 0$, $\deg s < n$, and
$|\eta|_\infty \le q^{-n - \deg s}$. -/
theorem exists_dirichlet_approx_neg {F : Type*} [Field F] [Finite F] {n : ℕ} (hn : 1 ≤ n)
    (θ : LaurentSeries F) :
    ∃ (s u : F[X]) (η : LaurentSeries F),
      s ≠ 0 ∧ IsCoprime u s ∧ s.natDegree < n ∧
      θ = -fracToLaurentInfOf F u s + η ∧
      LaurentSeries.infNorm (Nat.card F : ℝ) η ≤
        (Nat.card F : ℝ) ^ (-((n : ℤ) + (s.natDegree : ℤ))) := by
  obtain ⟨s, u, hs, hcop, hdeg, hbound⟩ := exists_dirichlet_approx hn θ
  refine ⟨s, -u, θ - fracToLaurentInfOf F u s, hs, hcop.neg_left, hdeg, ?_, hbound⟩
  have hneg : -fracToLaurentInfOf F (-u) s = fracToLaurentInfOf F u s := by
    rw [fracToLaurentInfOf_def, fracToLaurentInfOf_def, map_neg, neg_div, neg_neg]
  rw [hneg, add_sub_cancel]

end DirichletApprox

/-! ### 2. Pointwise divisor bound $\tau(f) \ll_{\varepsilon, F} q^{\varepsilon \deg f}$
(`\label{divisor_bound}`) -/

section DivisorBound

private theorem nat_add_one_le_two_pow (k : ℕ) : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ']; push_cast; linarith

private theorem nat_add_one_le_mul_rpow {q : ℝ} (hq2 : 2 ≤ q) {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ k : ℕ, (k + 1 : ℝ) ≤ (K : ℝ) * q ^ (δ * (k : ℝ)) := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_ge (1 / δ)
  refine ⟨max K₀ 1, le_max_right _ _, fun k ↦ ?_⟩
  set K := max K₀ 1
  have hKpos : 0 < K := by omega
  have hq1 : 1 ≤ q := by linarith
  have hδK : 1 ≤ δ * (K : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left
      (hK₀.trans (Nat.cast_le.mpr (le_max_left K₀ 1))) hδ.le
    rwa [mul_one_div_cancel hδ.ne'] at hmul
  set m := k / K
  have hkm : k + 1 ≤ (m + 1) * K := by
    have hr := Nat.mod_lt k hKpos
    calc k + 1 = K * m + k % K + 1 := by rw [Nat.div_add_mod]
      _ ≤ K * m + K := by omega
      _ = (m + 1) * K := by ring
  have hexp : (m : ℝ) ≤ δ * (k : ℝ) := by
    have hmk : ((m * K : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr (Nat.div_mul_le_self k K)
    calc (m : ℝ) = (m : ℝ) * 1 := (mul_one _).symm
      _ ≤ (m : ℝ) * (δ * (K : ℝ)) := mul_le_mul_of_nonneg_left hδK (Nat.cast_nonneg m)
      _ = δ * ((m * K : ℕ) : ℝ) := by push_cast; ring
      _ ≤ δ * (k : ℝ) := mul_le_mul_of_nonneg_left hmk hδ.le
  calc (k + 1 : ℝ) ≤ ((m + 1) * K : ℕ) := by exact_mod_cast hkm
    _ = (m + 1 : ℝ) * (K : ℝ) := by push_cast; ring
    _ ≤ (2 : ℝ) ^ m * (K : ℝ) :=
        mul_le_mul_of_nonneg_right (nat_add_one_le_two_pow m) (Nat.cast_nonneg K)
    _ ≤ q ^ m * (K : ℝ) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hq2 m) (Nat.cast_nonneg K)
    _ = (K : ℝ) * q ^ (m : ℝ) := by rw [mul_comm, Real.rpow_natCast]
    _ ≤ (K : ℝ) * q ^ (δ * (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hq1 hexp)
          (Nat.cast_nonneg K)

/-- Lemma `\label{divisor_bound}`: for any finite field $F$ of cardinality $q$ and every
$\varepsilon > 0$, there exists $C > 0$ such that
$\tau(f) \le C \cdot q^{\varepsilon \deg f}$ for all nonzero $f \in F[x]$. -/
theorem exists_polyDivisorCount_le_rpow (F : Type*) [Field F] [Finite F]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : F[X]}, f ≠ 0 →
      (Polynomial.polyDivisorCount f : ℝ) ≤ C * (Nat.card F : ℝ) ^ (ε * (f.natDegree : ℝ)) := by
  classical
  have hq2 : (2 : ℝ) ≤ (Nat.card F : ℝ) := by exact_mod_cast two_le_natCard F
  have hq1 : (1 : ℝ) ≤ (Nat.card F : ℝ) := by linarith
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / ε)
  have hεM : 1 ≤ ε * (M : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hM hε.le
    rwa [mul_one_div_cancel hε.ne'] at hmul
  let S : Finset F[X] := (polyDegreeLtOf F M).filter Irreducible
  have hK_ex : ∀ P : F[X], ∃ K : ℕ, 1 ≤ K ∧ (Irreducible P →
      ∀ k : ℕ, (k + 1 : ℝ) ≤
        (K : ℝ) * (Nat.card F : ℝ) ^ (ε * (P.natDegree : ℝ) * (k : ℝ))) := by
    intro P
    by_cases hP : Irreducible P
    · obtain ⟨K, hK1, hK⟩ :=
        nat_add_one_le_mul_rpow hq2 (mul_pos hε (Nat.cast_pos.mpr hP.natDegree_pos))
      exact ⟨K, hK1, fun _ ↦ hK⟩
    · exact ⟨1, le_rfl, fun h ↦ absurd h hP⟩
  choose K hK1 hK using hK_ex
  let C : ℝ := ∏ P ∈ S, (K P : ℝ)
  have hC_pos : 0 < C := Finset.prod_pos fun P _ ↦ Nat.cast_pos.mpr (by have := hK1 P; omega)
  let partialC : F[X] → ℝ := fun f ↦ ∏ P ∈ S.filter (· ∣ f), (K P : ℝ)
  have hprod_ge_one : ∀ t : Finset F[X], 1 ≤ ∏ P ∈ t, (K P : ℝ) := by
    intro t
    induction t using Finset.induction with
    | empty => simp
    | insert P t hP ih =>
      rw [Finset.prod_insert hP]
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hK1 P) ih
  have hpartial_ge_one : ∀ f : F[X], 1 ≤ partialC f := fun f ↦ hprod_ge_one _
  have hpartial_le_C : ∀ f : F[X], partialC f ≤ C := by
    intro f; dsimp only [partialC, C]
    rw [← Finset.prod_sdiff (Finset.filter_subset (· ∣ f) S)]
    exact le_mul_of_one_le_left (zero_le_one.trans (hprod_ge_one _)) (hprod_ge_one _)
  refine ⟨C, hC_pos, fun {f} hf ↦ ?_⟩
  have hmain : f ≠ 0 →
      (Polynomial.polyDivisorCount f : ℝ) ≤
        partialC f * (Nat.card F : ℝ) ^ (ε * (f.natDegree : ℝ)) := by
    refine UniqueFactorizationMonoid.induction_on_coprime
      (P := fun q ↦ q ≠ 0 →
        (Polynomial.polyDivisorCount q : ℝ) ≤
          partialC q * (Nat.card F : ℝ) ^ (ε * (q.natDegree : ℝ)))
      f (fun h0 ↦ (h0 rfl).elim) ?_ ?_ ?_
    · intro u hu _
      rw [Polynomial.polyDivisorCount_associated (associated_one_iff_isUnit.mpr hu),
        Polynomial.polyDivisorCount_one, Nat.cast_one,
        Polynomial.natDegree_eq_zero_of_isUnit hu, Nat.cast_zero, mul_zero,
        Real.rpow_zero, mul_one]
      exact hpartial_ge_one u
    · intro P i hPp _
      have hPi : Irreducible P := hPp.irreducible
      rcases Nat.eq_zero_or_pos i with rfl | hi
      · simp only [pow_zero, Polynomial.polyDivisorCount_one, Nat.cast_one,
          Polynomial.natDegree_one, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
        exact hpartial_ge_one 1
      · rw [Polynomial.polyDivisorCount_prime_pow hPi i, Nat.cast_add, Nat.cast_one,
          Polynomial.natDegree_pow, Nat.cast_mul]
        by_cases hPM : P.natDegree < M
        · have hPS : P ∈ S.filter (· ∣ P ^ i) := Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr
              ⟨(mem_polyDegreeLtOf_iff_natDegree_lt hPi.ne_zero).mpr hPM, hPi⟩,
              dvd_pow_self P hi.ne'⟩
          have hKP_le : (K P : ℝ) ≤ partialC (P ^ i) := by
            dsimp only [partialC]; rw [← Nat.cast_prod]
            exact Nat.cast_le.mpr (Finset.single_le_prod (fun Q _ ↦ hK1 Q) hPS)
          calc (i : ℝ) + 1 ≤
                (K P : ℝ) * (Nat.card F : ℝ) ^ (ε * (P.natDegree : ℝ) * (i : ℝ)) := hK P hPi i
            _ ≤ partialC (P ^ i) *
                  (Nat.card F : ℝ) ^ (ε * ((i : ℝ) * (P.natDegree : ℝ))) := by
                rw [show ε * ((i : ℝ) * (P.natDegree : ℝ)) =
                  ε * (P.natDegree : ℝ) * (i : ℝ) by ring]
                exact mul_le_mul_of_nonneg_right hKP_le (Real.rpow_nonneg (by positivity) _)
        · have hexp : (i : ℝ) ≤ ε * ((i : ℝ) * (P.natDegree : ℝ)) := by
            have hMle : (M : ℝ) ≤ (P.natDegree : ℝ) := Nat.cast_le.mpr (not_lt.mp hPM)
            calc (i : ℝ) = (i : ℝ) * 1 := (mul_one _).symm
              _ ≤ (i : ℝ) * (ε * (M : ℝ)) := mul_le_mul_of_nonneg_left hεM (Nat.cast_nonneg i)
              _ ≤ (i : ℝ) * (ε * (P.natDegree : ℝ)) :=
                  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMle hε.le)
                    (Nat.cast_nonneg i)
              _ = ε * ((i : ℝ) * (P.natDegree : ℝ)) := by ring
          calc (i : ℝ) + 1 ≤ (2 : ℝ) ^ i := nat_add_one_le_two_pow i
            _ ≤ (Nat.card F : ℝ) ^ i := pow_le_pow_left₀ (by norm_num) hq2 i
            _ = 1 * (Nat.card F : ℝ) ^ (i : ℝ) := by rw [one_mul, Real.rpow_natCast]
            _ ≤ partialC (P ^ i) *
                  (Nat.card F : ℝ) ^ (ε * ((i : ℝ) * (P.natDegree : ℝ))) :=
                mul_le_mul (hpartial_ge_one _)
                  (Real.rpow_le_rpow_of_exponent_le hq1 hexp)
                  (Real.rpow_nonneg (by positivity) _) (zero_le_one.trans (hpartial_ge_one _))
    · intro a b hrel ha hb hab0
      have hcop : IsCoprime a b := isRelPrime_iff_isCoprime.mp hrel
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
      have hpart_mul : partialC (a * b) = partialC a * partialC b := by
        dsimp only [partialC]
        have hunion : S.filter (· ∣ a * b) = S.filter (· ∣ a) ∪ S.filter (· ∣ b) := by
          ext P; simp only [Finset.mem_filter, Finset.mem_union, S]
          refine ⟨fun ⟨⟨hPM, hPi⟩, hdvd⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases hPi.prime.dvd_or_dvd hdvd with hda | hdb
            · exact Or.inl ⟨⟨hPM, hPi⟩, hda⟩
            · exact Or.inr ⟨⟨hPM, hPi⟩, hdb⟩
          · rcases h with ⟨hPS, hda⟩ | ⟨hPS, hdb⟩
            · exact ⟨hPS, dvd_mul_of_dvd_left hda b⟩
            · exact ⟨hPS, dvd_mul_of_dvd_right hdb a⟩
        have hdisj : Disjoint (S.filter (· ∣ a)) (S.filter (· ∣ b)) := by
          rw [Finset.disjoint_left]; intro P hPa hPb
          have hPi : Irreducible P := (Finset.mem_filter.mp (Finset.mem_filter.mp hPa).1).2
          exact hPi.not_isUnit (hcop.isUnit_of_dvd' (Finset.mem_filter.mp hPa).2
            (Finset.mem_filter.mp hPb).2)
        rw [hunion, Finset.prod_union hdisj]
      rw [Polynomial.polyDivisorCount_mul_of_isCoprime hcop, Nat.cast_mul, hpart_mul,
        Polynomial.natDegree_mul ha0 hb0, Nat.cast_add, mul_add,
        Real.rpow_add (by positivity : (0 : ℝ) < (Nat.card F : ℝ))]
      calc (Polynomial.polyDivisorCount a : ℝ) * (Polynomial.polyDivisorCount b : ℝ)
          ≤ (partialC a * (Nat.card F : ℝ) ^ (ε * (a.natDegree : ℝ))) *
              (partialC b * (Nat.card F : ℝ) ^ (ε * (b.natDegree : ℝ))) :=
            mul_le_mul (ha ha0) (hb hb0) (Nat.cast_nonneg _)
              (mul_nonneg (zero_le_one.trans (hpartial_ge_one a))
                (Real.rpow_nonneg (by positivity) _))
        _ = (partialC a * partialC b) *
              ((Nat.card F : ℝ) ^ (ε * (a.natDegree : ℝ)) *
                (Nat.card F : ℝ) ^ (ε * (b.natDegree : ℝ))) := by ring
  exact (hmain hf).trans
    (mul_le_mul_of_nonneg_right (hpartial_le_C f) (Real.rpow_nonneg (by positivity) _))

end DivisorBound

/-! ### 3. Moment bound for $\tau(f)^B$ on $G_N(F)$ (`\label{original_A_1}`) -/

section DivisorMoments

/-- Submultiplicativity of the divisor count $\tau(a b) \le \tau(a) \tau(b)$ over any field $F$. -/
theorem polyDivisorCount_mul_le {F : Type*} [Field F] (a b : F[X]) :
    Polynomial.polyDivisorCount (a * b) ≤
      Polynomial.polyDivisorCount a * Polynomial.polyDivisorCount b := by
  classical
  rcases eq_or_ne a 0 with rfl | ha; · simp
  rcases eq_or_ne b 0 with rfl | hb; · simp
  have hsub : Polynomial.monicDivisors (a * b) ⊆
      (Polynomial.monicDivisors a ×ˢ Polynomial.monicDivisors b).image (fun p ↦ p.1 * p.2) := by
    intro g hg; obtain ⟨_, hgm, hgdvd⟩ := Polynomial.mem_monicDivisors_iff.mp hg
    set d₁₀ : F[X] := EuclideanDomain.gcd g a
    have hd₁₀ : d₁₀ ≠ 0 := fun h0 ↦ hgm.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    obtain ⟨hd₁m, hassoc⟩ := monicAssociate_spec hd₁₀
    set d₁ : F[X] := Polynomial.C d₁₀.leadingCoeff⁻¹ * d₁₀
    have hd₁g : d₁ ∣ g := hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left g a)
    have hd₁a : d₁ ∣ a := hassoc.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right g a)
    set d₂ : F[X] := g /ₘ d₁; have hg_eq : d₁ * d₂ = g := mul_divByMonic_self_of_monic hd₁m hd₁g
    have hd₂m : d₂.Monic := by
      have hlc := Polynomial.leadingCoeff_mul d₁ d₂
      rw [hg_eq, hgm.leadingCoeff, hd₁m.leadingCoeff, one_mul] at hlc; exact hlc.symm
    have ha_eq : d₁ * (a /ₘ d₁) = a := mul_divByMonic_self_of_monic hd₁m hd₁a
    have hd₂_b : d₂ ∣ b := (isCoprime_div_gcd_monic hd₁₀).dvd_of_dvd_mul_left <| by
      rw [← mul_dvd_mul_iff_left hd₁m.ne_zero, hg_eq, ← mul_assoc, ha_eq]; exact hgdvd
    exact Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr
      ⟨Polynomial.mem_monicDivisors_iff.mpr ⟨ha, hd₁m, hd₁a⟩,
       Polynomial.mem_monicDivisors_iff.mpr ⟨hb, hd₂m, hd₂_b⟩⟩, hg_eq⟩
  rw [Polynomial.polyDivisorCount_def, Polynomial.polyDivisorCount_def,
    Polynomial.polyDivisorCount_def, ← Finset.card_product]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Lemma `\label{original_A_1}`: for any finite field $F$ of cardinality $q$ and any
$B \in \mathbb{N}$, there exist $C > 0$ and $k \in \mathbb{N}$ such that
$\sum_{0 \neq f \in G_N(F)} \tau(f)^B \le C \cdot q^N \cdot N^k$ for all $N \ge 1$. -/
theorem exists_sum_polyDivisorCount_pow_le (F : Type*) [Field F] [Finite F] [DecidableEq F]
    (B : ℕ) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ∑ f ∈ (polyDegreeLtOf F N).filter (· ≠ 0),
        (Polynomial.polyDivisorCount f : ℝ) ^ B ≤
        C * (Nat.card F : ℝ) ^ N * (N : ℝ) ^ k := by
  classical
  induction B with
  | zero =>
    refine ⟨1, 0, zero_lt_one, fun {N} _ ↦ ?_⟩
    simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one, one_mul]
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (card_polyDegreeLtOf F N)
  | succ B ih =>
    obtain ⟨C, k, hC, hIH⟩ := ih
    refine ⟨(Nat.card F : ℝ) * C ^ 2, 2 * k + 1, by
      have hq : 0 < (Nat.card F : ℝ) := by exact_mod_cast (by have := two_le_natCard F; omega)
      positivity, fun {N} hN ↦ ?_⟩
    set S : ℕ → Finset F[X] := fun M ↦ (polyDegreeLtOf F M).filter (· ≠ 0)
    have hstep1 : ∑ f ∈ S N, (Polynomial.polyDivisorCount f : ℝ) ^ (B + 1) ≤
        ∑ f ∈ S N, ∑ d ∈ Polynomial.monicDivisors f,
          (Polynomial.polyDivisorCount d : ℝ) ^ B *
            (Polynomial.polyDivisorCount (f /ₘ d) : ℝ) ^ B := by
      refine Finset.sum_le_sum fun f _ ↦ ?_
      rw [pow_succ', show (Polynomial.polyDivisorCount f : ℝ) *
        (Polynomial.polyDivisorCount f : ℝ) ^ B =
        ∑ _d ∈ Polynomial.monicDivisors f, (Polynomial.polyDivisorCount f : ℝ) ^ B by
          rw [Finset.sum_const, nsmul_eq_mul, Polynomial.polyDivisorCount_def]]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      obtain ⟨_, hdm, hdf⟩ := Polynomial.mem_monicDivisors_iff.mp hd
      have hnat := polyDivisorCount_mul_le d (f /ₘ d)
      rw [mul_divByMonic_self_of_monic hdm hdf] at hnat; rw [← mul_pow]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hnat) B
    have hbij : ∑ f ∈ S N, ∑ d ∈ Polynomial.monicDivisors f,
          (Polynomial.polyDivisorCount d : ℝ) ^ B *
            (Polynomial.polyDivisorCount (f /ₘ d) : ℝ) ^ B =
        ∑ d ∈ (S N).filter Polynomial.Monic, ∑ m ∈ S (N - d.natDegree),
          (Polynomial.polyDivisorCount d : ℝ) ^ B * (Polynomial.polyDivisorCount m : ℝ) ^ B := by
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ ↦ (⟨p.2, p.1 /ₘ p.2⟩ : Σ _ : F[X], F[X])) ?_ ?_ ?_
        (fun _ _ ↦ rfl)
      · rintro ⟨f, d⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_filter, S, Polynomial.mem_monicDivisors_iff] at hp ⊢
        obtain ⟨⟨hfN, hf0⟩, _, hdm, hdf⟩ := hp; have hd0 : d ≠ 0 := hdm.ne_zero
        have hmul_eq : d * (f /ₘ d) = f := mul_divByMonic_self_of_monic hdm hdf
        have hm0 : f /ₘ d ≠ 0 := fun h0 ↦ hf0 (by rw [← hmul_eq, h0, mul_zero])
        have hdeg_add := Polynomial.natDegree_mul hd0 hm0; rw [hmul_eq] at hdeg_add
        have hfdeg := (mem_polyDegreeLtOf_iff_natDegree_lt hf0).mp hfN
        exact ⟨⟨⟨(mem_polyDegreeLtOf_iff_natDegree_lt hd0).mpr (by omega), hd0⟩, hdm⟩,
          ⟨(mem_polyDegreeLtOf_iff_natDegree_lt hm0).mpr (by omega), hm0⟩⟩
      · rintro ⟨f₁, d₁⟩ hp₁ ⟨f₂, d₂⟩ hp₂ heq
        obtain ⟨rfl, hm_eq⟩ := Sigma.mk.injEq _ _ _ _ ▸ heq
        simp only [Finset.mem_sigma, Polynomial.mem_monicDivisors_iff] at hp₁ hp₂
        have hd₁m : d₁.Monic := hp₁.2.2.1
        obtain rfl : f₁ = f₂ := by
          calc f₁ = d₁ * (f₁ /ₘ d₁) := (mul_divByMonic_self_of_monic hd₁m hp₁.2.2.2).symm
            _ = d₁ * (f₂ /ₘ d₁) := by rw [eq_of_heq hm_eq]
            _ = f₂ := mul_divByMonic_self_of_monic hd₁m hp₂.2.2.2
        rfl
      · rintro ⟨d, m⟩ hp; simp only [Finset.mem_sigma, Finset.mem_filter, S] at hp
        obtain ⟨⟨⟨hdN, hd0⟩, hdm⟩, ⟨hmN, hm0⟩⟩ := hp
        have hddeg := (mem_polyDegreeLtOf_iff_natDegree_lt hd0).mp hdN
        have hmdeg := (mem_polyDegreeLtOf_iff_natDegree_lt hm0).mp hmN
        have hdm0 := mul_ne_zero hd0 hm0
        have hdm_deg : (d * m).natDegree < N := by rw [Polynomial.natDegree_mul hd0 hm0]; omega
        refine ⟨⟨d * m, d⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
          ⟨(mem_polyDegreeLtOf_iff_natDegree_lt hdm0).mpr hdm_deg, hdm0⟩,
          Polynomial.mem_monicDivisors_iff.mpr ⟨hdm0, hdm, dvd_mul_right d m⟩⟩, ?_⟩
        ext <;> [rfl; exact heq_of_eq (Polynomial.mul_divByMonic_cancel_left m hdm)]
    have hdrop_monic :
        ∑ d ∈ (S N).filter Polynomial.Monic, ∑ m ∈ S (N - d.natDegree),
          (Polynomial.polyDivisorCount d : ℝ) ^ B * (Polynomial.polyDivisorCount m : ℝ) ^ B ≤
        ∑ d ∈ S N, ∑ m ∈ S (N - d.natDegree),
          (Polynomial.polyDivisorCount d : ℝ) ^ B * (Polynomial.polyDivisorCount m : ℝ) ^ B :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by positivity
    have hinner : ∀ d ∈ S N, ∑ m ∈ S (N - d.natDegree),
          (Polynomial.polyDivisorCount d : ℝ) ^ B * (Polynomial.polyDivisorCount m : ℝ) ^ B ≤
        (Polynomial.polyDivisorCount d : ℝ) ^ B *
          (C * (Nat.card F : ℝ) ^ (N - d.natDegree) * (N : ℝ) ^ k) := fun d hd ↦ by
      obtain ⟨hdN, hd0⟩ := Finset.mem_filter.mp hd
      have hddeg := (mem_polyDegreeLtOf_iff_natDegree_lt hd0).mp hdN
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((hIH (by omega : 1 ≤ N - d.natDegree)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
          (Nat.cast_le.mpr (by omega)) k) (by positivity))) (pow_nonneg (Nat.cast_nonneg _) B)
    have hslice : ∑ d ∈ S N, (Polynomial.polyDivisorCount d : ℝ) ^ B *
            (C * (Nat.card F : ℝ) ^ (N - d.natDegree) * (N : ℝ) ^ k) ≤
        ∑ ℓ ∈ Finset.range N, (C * (Nat.card F : ℝ) ^ (ℓ + 1) * (N : ℝ) ^ k) *
            (C * (Nat.card F : ℝ) ^ (N - ℓ) * (N : ℝ) ^ k) := by
      rw [← Finset.sum_fiberwise_of_maps_to fun x hx ↦ Finset.mem_range.mpr
        ((mem_polyDegreeLtOf_iff_natDegree_lt (Finset.mem_filter.mp hx).2).mp
          (Finset.mem_filter.mp hx).1)]
      refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_; have hℓN := Finset.mem_range.mp hℓ
      have hfib : ∑ d ∈ (S N).filter (fun x ↦ x.natDegree = ℓ),
            (Polynomial.polyDivisorCount d : ℝ) ^ B *
              (C * (Nat.card F : ℝ) ^ (N - d.natDegree) * (N : ℝ) ^ k) =
          (∑ d ∈ (S N).filter (fun x ↦ x.natDegree = ℓ), (Polynomial.polyDivisorCount d : ℝ) ^ B) *
            (C * (Nat.card F : ℝ) ^ (N - ℓ) * (N : ℝ) ^ k) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
      rw [hfib]; refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have hsub_ℓ : (S N).filter (fun x ↦ x.natDegree = ℓ) ⊆ S (ℓ + 1) := fun d hd ↦ by
        obtain ⟨hdSN, hdℓ⟩ := Finset.mem_filter.mp hd
        have hd0 := (Finset.mem_filter.mp hdSN).2
        exact Finset.mem_filter.mpr
          ⟨(mem_polyDegreeLtOf_iff_natDegree_lt hd0).mpr (by omega), hd0⟩
      calc ∑ d ∈ (S N).filter (fun x ↦ x.natDegree = ℓ), (Polynomial.polyDivisorCount d : ℝ) ^ B
          ≤ ∑ d ∈ S (ℓ + 1), (Polynomial.polyDivisorCount d : ℝ) ^ B :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_ℓ (fun _ _ _ ↦ by positivity)
        _ ≤ C * (Nat.card F : ℝ) ^ (ℓ + 1) * ((ℓ + 1 : ℕ) : ℝ) ^ k := hIH (by omega)
        _ ≤ C * (Nat.card F : ℝ) ^ (ℓ + 1) * (N : ℝ) ^ k := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) k) (by positivity)
    have hterm_eq : ∀ ℓ ∈ Finset.range N, (C * (Nat.card F : ℝ) ^ (ℓ + 1) * (N : ℝ) ^ k) *
          (C * (Nat.card F : ℝ) ^ (N - ℓ) * (N : ℝ) ^ k) =
          ((Nat.card F : ℝ) * C ^ 2) * (Nat.card F : ℝ) ^ N * (N : ℝ) ^ (2 * k) := fun ℓ hℓ ↦ by
      have hℓN := Finset.mem_range.mp hℓ
      have hpow : (Nat.card F : ℝ) ^ (ℓ + 1) * (Nat.card F : ℝ) ^ (N - ℓ) =
          (Nat.card F : ℝ) * (Nat.card F : ℝ) ^ N := by
        rw [← pow_add, show ℓ + 1 + (N - ℓ) = N + 1 by omega, pow_succ']
      calc (C * (Nat.card F : ℝ) ^ (ℓ + 1) * (N : ℝ) ^ k) *
              (C * (Nat.card F : ℝ) ^ (N - ℓ) * (N : ℝ) ^ k)
          = C ^ 2 * ((Nat.card F : ℝ) ^ (ℓ + 1) * (Nat.card F : ℝ) ^ (N - ℓ)) *
              ((N : ℝ) ^ k * (N : ℝ) ^ k) := by ring
        _ = ((Nat.card F : ℝ) * C ^ 2) * (Nat.card F : ℝ) ^ N * (N : ℝ) ^ (2 * k) := by
            rw [hpow, ← pow_add, show k + k = 2 * k by omega]; ring
    calc ∑ f ∈ S N, (Polynomial.polyDivisorCount f : ℝ) ^ (B + 1)
        ≤ ∑ d ∈ S N, ∑ m ∈ S (N - d.natDegree),
            (Polynomial.polyDivisorCount d : ℝ) ^ B * (Polynomial.polyDivisorCount m : ℝ) ^ B :=
          hstep1.trans (hbij.symm ▸ hdrop_monic)
      _ ≤ ∑ d ∈ S N, (Polynomial.polyDivisorCount d : ℝ) ^ B *
            (C * (Nat.card F : ℝ) ^ (N - d.natDegree) * (N : ℝ) ^ k) := Finset.sum_le_sum hinner
      _ ≤ ∑ ℓ ∈ Finset.range N, (C * (Nat.card F : ℝ) ^ (ℓ + 1) * (N : ℝ) ^ k) *
            (C * (Nat.card F : ℝ) ^ (N - ℓ) * (N : ℝ) ^ k) := hslice
      _ = ((Nat.card F : ℝ) * C ^ 2) * (Nat.card F : ℝ) ^ N * (N : ℝ) ^ (2 * k + 1) := by
          rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            pow_succ']; ring

end DivisorMoments

/-! ### 4. Polynomial Ramanujan sums (`\label{ramanujamsums}`) -/

section RamanujanSums

/-- The polynomial Ramanujan sum
$c_h(c) = \sum_{a \in (F[x]/(h))^\times} e_F(a c / h)$ over any finite field $F$. -/
noncomputable def ramanujanSum {F : Type*} [Field F] [Finite F] (h c : F[X]) : ℂ := by
  classical
  exact ∑ a ∈ (polyDegreeLtOf F h.natDegree).filter (IsCoprime h),
    addCharInfOf F (fracToLaurentInfOf F (a * c) h)

lemma ramanujanSum_def {F : Type*} [Field F] [Finite F] (h c : F[X])
    [DecidablePred (IsCoprime h)] :
    ramanujanSum h c =
      ∑ a ∈ (polyDegreeLtOf F h.natDegree).filter (IsCoprime h),
        addCharInfOf F (fracToLaurentInfOf F (a * c) h) := by
  unfold ramanujanSum; congr!

@[simp] theorem ramanujanSum_zero_left {F : Type*} [Field F] [Finite F] (c : F[X]) :
    ramanujanSum (0 : F[X]) c = 0 := by
  classical
  have hemp : (polyDegreeLtOf F (0 : F[X]).natDegree).filter (IsCoprime (0 : F[X])) = ∅ := by
    ext a
    simp only [Polynomial.natDegree_zero, Finset.mem_filter, mem_polyDegreeLtOf, Nat.cast_zero,
      Finset.notMem_empty, iff_false, not_and]
    intro ha hcop
    have hau : IsUnit a := isCoprime_zero_left.mp hcop
    have ha0 : a ≠ 0 := hau.ne_zero
    rw [Polynomial.degree_eq_natDegree ha0, Polynomial.natDegree_eq_zero_of_isUnit hau] at ha
    exact (lt_irrefl (0 : WithBot ℕ)) ha
  rw [ramanujanSum_def, hemp, Finset.sum_empty]

@[simp] theorem ramanujanSum_one_left {F : Type*} [Field F] [Finite F] (c : F[X]) :
    ramanujanSum (1 : F[X]) c = 1 := by
  classical
  have hsing : (polyDegreeLtOf F (1 : F[X]).natDegree).filter (IsCoprime (1 : F[X])) = {0} := by
    ext a
    simp only [Polynomial.natDegree_one, Finset.mem_filter, mem_polyDegreeLtOf, Nat.cast_zero,
      isCoprime_one_left, and_true, Finset.mem_singleton]
    refine ⟨fun ha ↦ ?_, fun h ↦ by rw [h, Polynomial.degree_zero]; exact WithBot.bot_lt_coe 0⟩
    by_contra ha0
    rw [Polynomial.degree_eq_natDegree ha0] at ha
    exact absurd ha (by simp)
  rw [ramanujanSum_def, hsing, Finset.sum_singleton, zero_mul, fracToLaurentInfOf_zero_left,
    addCharInfOf_zero]

/-- Congruence invariance of $c_h(c)$ modulo $h$. -/
theorem ramanujanSum_congr {F : Type*} [Field F] [Finite F] {h c₁ c₂ : F[X]}
    (hcongr : h ∣ c₁ - c₂) :
    ramanujanSum h c₁ = ramanujanSum h c₂ := by
  classical
  rw [ramanujanSum_def, ramanujanSum_def]
  refine Finset.sum_congr rfl fun a _ ↦ addCharInfOf_fracToLaurentInfOf_congr ?_
  rw [← mul_sub]; exact dvd_mul_of_dvd_right hcongr a

private noncomputable def polyDegreeLtOfEquivQuotient {F : Type*} [Field F] [Finite F]
    {h : F[X]} (hh : h ≠ 0) :
    polyDegreeLtOf F h.natDegree ≃ (F[X] ⧸ Ideal.span {h}) := by
  obtain ⟨hm, hassoc⟩ := monicAssociate_spec hh
  set m : F[X] := Polynomial.C h.leadingCoeff⁻¹ * h
  have hdeg : m.degree = h.degree := (Polynomial.degree_eq_degree_of_associated hassoc).symm
  have hspan : Ideal.span {h} = Ideal.span {m} := Ideal.span_singleton_eq_span_singleton.mpr hassoc
  refine Equiv.ofBijective (fun g ↦ Ideal.Quotient.mk (Ideal.span {h}) g.1) ⟨?_, ?_⟩
  · rintro ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ heq
    rw [hspan, Ideal.Quotient.eq, Ideal.mem_span_singleton] at heq
    apply Subtype.ext; by_contra hne
    have hlt : (g₁ - g₂).degree < m.degree := by
      rw [hdeg, Polynomial.degree_eq_natDegree hh]
      exact mem_polyDegreeLtOf.mp (sub_mem_polyDegreeLtOf hg₁ hg₂)
    exact not_lt_of_ge (Polynomial.degree_le_of_dvd heq (sub_ne_zero.mpr hne)) hlt
  · intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hdegf : (f %ₘ m).degree < (h.natDegree : WithBot ℕ) := by
      rw [← Polynomial.degree_eq_natDegree hh, ← hdeg]
      exact Polynomial.degree_modByMonic_lt f hm
    refine ⟨⟨f %ₘ m, mem_polyDegreeLtOf.mpr hdegf⟩, ?_⟩
    rw [hspan, Ideal.Quotient.eq, Ideal.mem_span_singleton]
    have hdiv := Polynomial.modByMonic_add_div f m
    exact ⟨-(f /ₘ m), by
      calc f %ₘ m - f = (f %ₘ m + m * (f /ₘ m)) - f - m * (f /ₘ m) := by ring
        _ = m * -(f /ₘ m) := by rw [hdiv]; ring⟩

/-- Additive character $x \mapsto e_F(x / h)$ descended to $F[x] / (h)$. -/
noncomputable def addCharModOf (F : Type*) [Field F] [Finite F]
    (h : F[X]) (x : F[X] ⧸ Ideal.span {h}) : ℂ :=
  Quotient.liftOn' x (fun f ↦ addCharInfOf F (fracToLaurentInfOf F f h)) fun _ _ hab ↦
    addCharInfOf_fracToLaurentInfOf_congr
      (Ideal.mem_span_singleton.mp ((Submodule.quotientRel_def _).mp hab))

@[simp] theorem addCharModOf_mk {F : Type*} [Field F] [Finite F] (h f : F[X]) :
    addCharModOf F h (Ideal.Quotient.mk (Ideal.span {h}) f) =
      addCharInfOf F (fracToLaurentInfOf F f h) := rfl

@[simp] theorem addCharModOf_zero {F : Type*} [Field F] [Finite F] (h : F[X]) :
    addCharModOf F h 0 = 1 := by
  change addCharModOf F h (Ideal.Quotient.mk (Ideal.span {h}) 0) = 1
  rw [addCharModOf_mk, fracToLaurentInfOf_zero_left, addCharInfOf_zero]

private theorem isUnit_quotient_mk_iff_isCoprime_of_field {F : Type*} [Field F] (h a : F[X]) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {h}) a) ↔ IsCoprime h a := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨x, y, hxy⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (F[X] ⧸ Ideal.span {h})ˣ).val
    have hmem : a * v - 1 ∈ Ideal.span {h} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_one, ← hu, hv,
        Units.mul_inv, sub_self]
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨-q, v, by calc -q * h + v * a = (a * v - 1) - h * q + 1 := by ring
      _ = 1 := by rw [hq]; ring⟩
  · refine isUnit_iff_exists_inv.mpr ⟨Ideal.Quotient.mk (Ideal.span {h}) y, ?_⟩
    have hz : Ideal.Quotient.mk (Ideal.span {h}) (x * h) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨x, mul_comm _ _⟩)
    rw [← map_mul, mul_comm, ← zero_add (Ideal.Quotient.mk _ (y * a)), ← hz, ← map_add, hxy,
      map_one]

/-- Expression of `ramanujanSum h c` as a sum over the unit group $(F[x]/(h))^\times$. -/
theorem ramanujanSum_eq_sum_units {F : Type*} [Field F] [Finite F] {h : F[X]} (hh : h ≠ 0)
    [Fintype (F[X] ⧸ Ideal.span {h})ˣ] (c : F[X]) :
    ramanujanSum h c =
      ∑ u : (F[X] ⧸ Ideal.span {h})ˣ,
        addCharModOf F h ((u : F[X] ⧸ Ideal.span {h}) * Ideal.Quotient.mk (Ideal.span {h}) c) := by
  classical
  rw [ramanujanSum_def]; symm
  refine Finset.sum_bij (fun u _ ↦ ((polyDegreeLtOfEquivQuotient hh).symm u.1).1) ?_ ?_ ?_ ?_
  · intro u _
    rw [Finset.mem_filter]
    refine ⟨((polyDegreeLtOfEquivQuotient hh).symm u.1).2, ?_⟩
    rw [← isUnit_quotient_mk_iff_isCoprime_of_field]
    have hmk : Ideal.Quotient.mk (Ideal.span {h})
        ((polyDegreeLtOfEquivQuotient hh).symm u.1).1 = u.1 :=
      (polyDegreeLtOfEquivQuotient hh).apply_symm_apply u.1
    rw [hmk]; exact u.isUnit
  · intro u₁ _ u₂ _ heq
    exact Units.ext ((polyDegreeLtOfEquivQuotient hh).symm.injective (Subtype.ext heq))
  · intro a ha
    obtain ⟨ha_lt, ha_cop⟩ := Finset.mem_filter.mp ha
    refine ⟨((isUnit_quotient_mk_iff_isCoprime_of_field h a).mpr ha_cop).unit,
      Finset.mem_univ _, ?_⟩
    change ((polyDegreeLtOfEquivQuotient hh).symm
      (polyDegreeLtOfEquivQuotient hh ⟨a, ha_lt⟩)).1 = a
    rw [(polyDegreeLtOfEquivQuotient hh).symm_apply_apply]
  · intro u _
    have hmk : Ideal.Quotient.mk (Ideal.span {h})
        ((polyDegreeLtOfEquivQuotient hh).symm u.1).1 = u.1 :=
      (polyDegreeLtOfEquivQuotient hh).apply_symm_apply u.1
    conv_lhs => rw [← hmk]
    rw [← map_mul, addCharModOf_mk]

/-- At $c = 0$, $c_h(0) = \phi(h)$ for nonzero $h \in F[x]$. -/
theorem ramanujanSum_zero_right {F : Type*} [Field F] [Finite F] {h : F[X]} (hh : h ≠ 0) :
    ramanujanSum h 0 = (Polynomial.polyTotient h : ℂ) := by
  classical
  have : Fintype (F[X] ⧸ Ideal.span {h}) := Fintype.ofEquiv _ (polyDegreeLtOfEquivQuotient hh)
  have : Fintype (F[X] ⧸ Ideal.span {h})ˣ := inferInstance
  rw [ramanujanSum_eq_sum_units hh 0]
  simp only [map_zero, mul_zero, addCharModOf_zero, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, Polynomial.polyTotient_of_ne_zero hh, Nat.card_eq_fintype_card]

private theorem coeff_one_fracToLaurentInfOf_monomial_mul {F : Type*} [Field F] {d h : F[X]}
    (hd : d ≠ 0) (hh : h ≠ 0) (hdlt : d.natDegree < h.natDegree) {c₀ : F} (hc₀ : c₀ ≠ 0) :
    (fracToLaurentInfOf F (Polynomial.C (c₀ * h.leadingCoeff) *
      Polynomial.X ^ ((h.natDegree - 1) - d.natDegree) *
      (Polynomial.C d.leadingCoeff⁻¹ * d)) h).coeff 1 = c₀ := by
  set m := (h.natDegree - 1) - d.natDegree; set d₀ : F[X] := Polynomial.C d.leadingCoeff⁻¹ * d
  obtain ⟨hd₀m, _⟩ := monicAssociate_spec hd
  have hlc_h : h.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hh
  have hcm_ne : Polynomial.C (c₀ * h.leadingCoeff) * (Polynomial.X : F[X]) ^ m ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr (mul_ne_zero hc₀ hlc_h))
      (pow_ne_zero m Polynomial.X_ne_zero)
  set p := Polynomial.C (c₀ * h.leadingCoeff) * Polynomial.X ^ m * d₀
  have hp0 : p ≠ 0 := mul_ne_zero hcm_ne hd₀m.ne_zero
  have hpdeg : p.natDegree = h.natDegree - 1 := by
    rw [Polynomial.natDegree_mul hcm_ne hd₀m.ne_zero,
      Polynomial.natDegree_C_mul (mul_ne_zero hc₀ hlc_h), Polynomial.natDegree_X_pow,
      Polynomial.natDegree_C_mul (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hd))]
    omega
  set A := polyToLaurentInfOf F p; set B := (polyToLaurentInfOf F h)⁻¹
  have hAord : A.order = -(h.natDegree - 1 : ℤ) := by
    have hA_eq : A = RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) p) := rfl
    have h1 := LaurentSeries.infDeg_toLaurentInf_poly (k := F) p
    rw [← hA_eq, LaurentSeries.infDeg_def, hpdeg] at h1; omega
  have hBord : B.order = (h.natDegree : ℤ) := by
    have hB_eq : B = (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) h))⁻¹ := rfl
    have h1 := LaurentSeries.infDeg_toLaurentInf_poly (k := F) h
    have h2 := LaurentSeries.infDeg_inv (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) h))
    rw [← hB_eq, LaurentSeries.infDeg_def, LaurentSeries.infDeg_def] at h2
    rw [LaurentSeries.infDeg_def] at h1
    omega
  have hAcoeff : A.coeff A.order = c₀ * h.leadingCoeff := by
    have hA_eq : A = RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) p) := rfl
    have hsgn := LaurentSeries.infSgn_toLaurentInf_poly (k := F) p
    rw [← hA_eq, LaurentSeries.infSgn_def] at hsgn
    have hplc : p.leadingCoeff = c₀ * h.leadingCoeff := by
      dsimp only [p]; rw [Polynomial.leadingCoeff_mul, hd₀m.leadingCoeff, mul_one,
        Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        (Polynomial.monic_X_pow m).leadingCoeff, mul_one]
    exact hsgn.trans hplc
  have hBcoeff : B.coeff B.order = h.leadingCoeff⁻¹ := by
    have hB_eq : B = (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) h))⁻¹ := rfl
    have hsgn := LaurentSeries.infSgn_inv (RatFunc.toLaurentInf F (algebraMap F[X] (RatFunc F) h))
    have hhsgn := LaurentSeries.infSgn_toLaurentInf_poly (k := F) h
    rw [LaurentSeries.infSgn_def] at hhsgn
    rw [← hB_eq, LaurentSeries.infSgn_def, LaurentSeries.infSgn_def] at hsgn
    exact hsgn.trans (congrArg Inv.inv hhsgn)
  have hsum_ord : A.order + B.order = 1 := by omega
  have hmul := HahnSeries.coeff_mul_order_add_order A B
  rw [hsum_ord, HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, hAcoeff, hBcoeff,
    mul_assoc, mul_inv_cancel₀ hlc_h, mul_one] at hmul; exact hmul

private theorem sum_addCharInfOf_polyDegreeLtOf_mul_inv_eq {F : Type*} [Field F] [Finite F]
    {h : F[X]} (hh : h ≠ 0) (f : F[X]) [Decidable (h ∣ f)] :
    ∑ g ∈ polyDegreeLtOf F h.natDegree, addCharInfOf F (fracToLaurentInfOf F (f * g) h) =
      if h ∣ f then (Nat.card F : ℂ) ^ h.natDegree else 0 := by
  classical
  have hcl : ∑ g ∈ polyDegreeLtOf F h.natDegree, addCharInfOf F (fracToLaurentInfOf F (f * g) h) =
      @ite ℂ (h ∣ f) (Classical.propDecidable _) ((Nat.card F : ℂ) ^ h.natDegree) 0 := by
    by_cases hdvd : h ∣ f
    · rw [ite_eq_left hdvd]
      have hterm : ∀ g ∈ polyDegreeLtOf F h.natDegree,
          addCharInfOf F (fracToLaurentInfOf F (f * g) h) = 1 := fun g _ ↦ by
        rw [addCharInfOf_fracToLaurentInfOf_congr
            (by rw [sub_zero]; exact dvd_mul_of_dvd_left hdvd g),
          fracToLaurentInfOf_zero_left, addCharInfOf_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_polyDegreeLtOf, nsmul_eq_mul, mul_one,
        Nat.cast_pow]
    · rw [ite_eq_right hdvd]; set d := EuclideanDomain.gcd f h
      have hd0 : d ≠ 0 := fun h0 ↦ hh (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
      have hdh := EuclideanDomain.gcd_dvd_right f h; have hdf := EuclideanDomain.gcd_dvd_left f h
      have hdlt : d.natDegree < h.natDegree := by
        refine lt_of_le_of_ne (Polynomial.natDegree_le_of_dvd hdh hh) fun heq ↦ hdvd ?_
        obtain ⟨q, hq⟩ := hdh; have hq0 : q ≠ 0 := fun hq0 ↦ hh (by rw [hq, hq0, mul_zero])
        have hqdeg : q.natDegree = 0 := by
          have := congrArg Polynomial.natDegree hq; rw [Polynomial.natDegree_mul hd0 hq0] at this
          omega
        have hqu : IsUnit q := by
          rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg, Polynomial.isUnit_C,
            ← show q.leadingCoeff = q.coeff 0 by rw [Polynomial.leadingCoeff, hqdeg]]
          exact Ne.isUnit (Polynomial.leadingCoeff_ne_zero.mpr hq0)
        obtain ⟨u, hu⟩ := hqu
        exact dvd_trans ⟨(u⁻¹ : F[X]ˣ).1, by
          calc d = d * ((u : F[X]) * (u⁻¹ : F[X]ˣ)) := by simp
            _ = h * (u⁻¹ : F[X]ˣ).1 := by rw [← mul_assoc, hu, ← hq]⟩ hdf
      obtain ⟨c₀, hc₀⟩ := AddChar.ne_one_iff.mp (AddChar.FiniteField.stdAddChar_ne_one F)
      have hc₀_ne : c₀ ≠ 0 := fun h0 ↦ hc₀ (by rw [h0, AddChar.map_zero_eq_one])
      obtain ⟨hh₀m, hassoc_h⟩ := monicAssociate_spec hh
      set h₀ : F[X] := Polynomial.C h.leadingCoeff⁻¹ * h; set m := (h.natDegree - 1) - d.natDegree
      set scale := c₀ * h.leadingCoeff * d.leadingCoeff⁻¹
      set g₀ := (Polynomial.C scale * Polynomial.X ^ m * EuclideanDomain.gcdA f h) %ₘ h₀
      have hg₀_mem : g₀ ∈ polyDegreeLtOf F h.natDegree := by
        rw [mem_polyDegreeLtOf, ← Polynomial.degree_eq_natDegree hh,
          Polynomial.degree_eq_degree_of_associated hassoc_h]
        exact Polynomial.degree_modByMonic_lt _ hh₀m
      have hcongr_g₀ : h ∣ f * g₀ - Polynomial.C (c₀ * h.leadingCoeff) * Polynomial.X ^ m *
          (Polynomial.C d.leadingCoeff⁻¹ * d) := by
        have hmod : h ∣ g₀ - Polynomial.C scale * Polynomial.X ^ m * EuclideanDomain.gcdA f h := by
          have hdiv := Polynomial.modByMonic_add_div
            (Polynomial.C scale * Polynomial.X ^ m * EuclideanDomain.gcdA f h) h₀
          refine dvd_trans hassoc_h.dvd ⟨-((Polynomial.C scale * Polynomial.X ^ m *
            EuclideanDomain.gcdA f h) /ₘ h₀), by linear_combination hdiv⟩
        obtain ⟨q₁, hq₁⟩ := hmod
        refine ⟨f * q₁ - Polynomial.C scale * Polynomial.X ^ m * EuclideanDomain.gcdB f h, ?_⟩
        have hbez : d = f * EuclideanDomain.gcdA f h + h * EuclideanDomain.gcdB f h :=
          EuclideanDomain.gcd_eq_gcd_ab f h
        have hC_mul : Polynomial.C scale =
            Polynomial.C (c₀ * h.leadingCoeff) * Polynomial.C d.leadingCoeff⁻¹ := by
          dsimp only [scale]; rw [map_mul]
        calc f * g₀ - Polynomial.C (c₀ * h.leadingCoeff) * Polynomial.X ^ m *
                (Polynomial.C d.leadingCoeff⁻¹ * d)
            = f * (g₀ - Polynomial.C scale * Polynomial.X ^ m * EuclideanDomain.gcdA f h) +
                Polynomial.C scale * Polynomial.X ^ m * (f * EuclideanDomain.gcdA f h - d) := by
                rw [hC_mul]; ring
          _ = h * (f * q₁ - Polynomial.C scale * Polynomial.X ^ m * EuclideanDomain.gcdB f h) := by
                rw [hq₁, hbez]; ring
      have he_g₀ : addCharInfOf F (fracToLaurentInfOf F (f * g₀) h) =
          AddChar.FiniteField.stdAddChar F c₀ := by
        rw [addCharInfOf_fracToLaurentInfOf_congr hcongr_g₀, addCharInfOf_def,
          coeff_one_fracToLaurentInfOf_monomial_mul hd0 hh hdlt hc₀_ne]
      have hbij : ∑ g ∈ polyDegreeLtOf F h.natDegree,
            addCharInfOf F (fracToLaurentInfOf F (f * (g + g₀)) h) =
          ∑ g ∈ polyDegreeLtOf F h.natDegree,
            addCharInfOf F (fracToLaurentInfOf F (f * g) h) :=
        Finset.sum_bij (fun g _ ↦ g + g₀) (fun _ hg ↦ add_mem_polyDegreeLtOf hg hg₀_mem)
          (fun _ _ _ _ ↦ add_right_cancel)
          (fun g hg ↦ ⟨g - g₀, sub_mem_polyDegreeLtOf hg hg₀_mem, sub_add_cancel g g₀⟩)
          (fun _ _ ↦ rfl)
      have hshift : ∑ g ∈ polyDegreeLtOf F h.natDegree,
            addCharInfOf F (fracToLaurentInfOf F (f * g) h) =
          AddChar.FiniteField.stdAddChar F c₀ *
            ∑ g ∈ polyDegreeLtOf F h.natDegree,
              addCharInfOf F (fracToLaurentInfOf F (f * g) h) := by
        calc ∑ g ∈ polyDegreeLtOf F h.natDegree, addCharInfOf F (fracToLaurentInfOf F (f * g) h)
            = ∑ g ∈ polyDegreeLtOf F h.natDegree,
                addCharInfOf F (fracToLaurentInfOf F (f * (g + g₀)) h) := hbij.symm
          _ = ∑ g ∈ polyDegreeLtOf F h.natDegree, AddChar.FiniteField.stdAddChar F c₀ *
                addCharInfOf F (fracToLaurentInfOf F (f * g) h) :=
              Finset.sum_congr rfl fun g _ ↦ by
                rw [mul_add, fracToLaurentInfOf_add_left, addCharInfOf_add, he_g₀, mul_comm]
          _ = _ := (Finset.mul_sum _ _ _).symm
      exact (mul_eq_zero.mp (show (1 - AddChar.FiniteField.stdAddChar F c₀) * _ = 0 by
        linear_combination hshift)).resolve_left (sub_ne_zero.mpr (Ne.symm hc₀))
  rw [hcl]; split_ifs <;> rfl

/-- Kluyver divisor-sum identity for polynomial Ramanujan sums over any finite field $F$:
for nonzero $h \in F[x]$,
$c_h(c) = \sum_{d \mid h,\, d \text{ monic},\, (h/d) \mid c} \mu(d) \, |F|^{\deg(h/d)}$. -/
theorem ramanujanSum_eq_sum_monicDivisors_moebius {F : Type*} [Field F] [Finite F]
    {h : F[X]} (hh : h ≠ 0) (c : F[X]) [∀ d, Decidable ((h /ₘ d) ∣ c)] :
    ramanujanSum h c =
      ∑ d ∈ Polynomial.monicDivisors h,
        if (h /ₘ d) ∣ c then
          (UniqueFactorizationMonoid.moebius d : ℂ) * (Nat.card F : ℂ) ^ (h /ₘ d).natDegree
        else 0 := by
  classical
  have hcop_ind : ∀ a : F[X], (if IsCoprime h a then (1 : ℂ) else 0) =
        ∑ d ∈ Polynomial.monicDivisors h,
          if d ∣ a then (UniqueFactorizationMonoid.moebius d : ℂ) else 0 := fun a ↦ by
    set g := EuclideanDomain.gcd h a
    have hg0 : g ≠ 0 := fun h0 ↦ hh (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
    have hsum_g : (∑ d ∈ Polynomial.monicDivisors g,
        (UniqueFactorizationMonoid.moebius d : ℂ)) = if IsCoprime h a then 1 else 0 := by
      have h1 := sum_moebius_dvd_of_field g; rw [isCoprime_iff_isUnit_gcd]
      by_cases hu : IsUnit g
      · rw [ite_eq_left hu] at h1; rw [ite_eq_left hu]
        have h2 := congrArg (Int.cast : ℤ → ℂ) h1; push_cast at h2; exact h2
      · rw [ite_eq_right hu] at h1; rw [ite_eq_right hu]
        have h2 := congrArg (Int.cast : ℤ → ℂ) h1; push_cast at h2; exact h2
    have hfilt : Polynomial.monicDivisors g = (Polynomial.monicDivisors h).filter (· ∣ a) := by
      ext d; simp only [Polynomial.mem_monicDivisors_iff, hg0, hh, ne_eq, not_false_eq_true,
        true_and, Finset.mem_filter]
      exact ⟨fun ⟨hdm, hdg⟩ ↦ ⟨⟨hdm, dvd_trans hdg (EuclideanDomain.gcd_dvd_left h a)⟩,
        dvd_trans hdg (EuclideanDomain.gcd_dvd_right h a)⟩,
        fun ⟨⟨hdm, hdh⟩, hda⟩ ↦ ⟨hdm, EuclideanDomain.dvd_gcd hdh hda⟩⟩
    rw [← hsum_g, hfilt, Finset.sum_filter]
  rw [ramanujanSum_def, Finset.sum_filter]
  have hexpand : ∀ a ∈ polyDegreeLtOf F h.natDegree,
      (if IsCoprime h a then addCharInfOf F (fracToLaurentInfOf F (a * c) h) else 0) =
        ∑ d ∈ Polynomial.monicDivisors h, if d ∣ a then
          (UniqueFactorizationMonoid.moebius d : ℂ) *
            addCharInfOf F (fracToLaurentInfOf F (a * c) h) else 0 := fun a _ ↦ by
    rw [show (if IsCoprime h a then addCharInfOf F (fracToLaurentInfOf F (a * c) h) else 0) =
        (if IsCoprime h a then (1 : ℂ) else 0) * addCharInfOf F (fracToLaurentInfOf F (a * c) h)
        by split_ifs <;> simp, hcop_ind a, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ ↦ by split_ifs <;> simp
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  obtain ⟨_, hdm, hdh⟩ := Polynomial.mem_monicDivisors_iff.mp hd; have hd0 := hdm.ne_zero
  set q : F[X] := h /ₘ d; have hhq := mul_divByMonic_self_of_monic hdm hdh
  have hq0 : q ≠ 0 := fun h0 ↦ hh (by change d * q = h at hhq; rw [← hhq, h0, mul_zero])
  have hdeg_add := Polynomial.natDegree_mul hd0 hq0; rw [hhq] at hdeg_add
  rw [← Finset.sum_filter, ← Finset.mul_sum]
  have hinner : ∑ a ∈ (polyDegreeLtOf F h.natDegree).filter (d ∣ ·),
        addCharInfOf F (fracToLaurentInfOf F (a * c) h) =
      ∑ b ∈ polyDegreeLtOf F q.natDegree, addCharInfOf F (fracToLaurentInfOf F (c * b) q) := by
    refine Finset.sum_bij (fun a _ ↦ a /ₘ d) ?_ ?_ ?_ ?_
    · intro a ha; obtain ⟨haN, hda⟩ := Finset.mem_filter.mp ha
      rcases eq_or_ne a 0 with rfl | ha0
      · simp
      · have hab := mul_divByMonic_self_of_monic hdm hda
        have hb0 : a /ₘ d ≠ 0 := fun h0 ↦ ha0 (by rw [← hab, h0, mul_zero])
        have hadeg := (mem_polyDegreeLtOf_iff_natDegree_lt ha0).mp haN
        have h1 := Polynomial.natDegree_mul hd0 hb0; rw [hab] at h1
        exact (mem_polyDegreeLtOf_iff_natDegree_lt hb0).mpr (by omega)
    · intro a₁ ha₁ a₂ ha₂ heq
      calc a₁ = d * (a₁ /ₘ d) :=
            (mul_divByMonic_self_of_monic hdm (Finset.mem_filter.mp ha₁).2).symm
        _ = d * (a₂ /ₘ d) := by rw [heq]
        _ = a₂ := mul_divByMonic_self_of_monic hdm (Finset.mem_filter.mp ha₂).2
    · intro b hb; refine ⟨d * b, Finset.mem_filter.mpr ⟨?_, dvd_mul_right d b⟩,
        Polynomial.mul_divByMonic_cancel_left b hdm⟩
      rcases eq_or_ne b 0 with rfl | hb0
      · simp
      · have hdb0 := mul_ne_zero hd0 hb0
        have hbdeg := (mem_polyDegreeLtOf_iff_natDegree_lt hb0).mp hb
        exact (mem_polyDegreeLtOf_iff_natDegree_lt hdb0).mpr
          (by rw [Polynomial.natDegree_mul hd0 hb0]; omega)
    · intro a ha
      have hab := mul_divByMonic_self_of_monic hdm (Finset.mem_filter.mp ha).2
      conv_lhs => rw [← hab, ← hhq, show d * (a /ₘ d) * c = d * (c * (a /ₘ d)) by ring]
      rw [fracToLaurentInfOf_mul_cancel hd0]
  rw [hinner, sum_addCharInfOf_polyDegreeLtOf_mul_inv_eq hq0 c]
  split_ifs <;> simp [q]

/-- For coprime $c, h \in F[x]$ with $h \neq 0$, $c_h(c) = \mu(h)$. -/
theorem ramanujanSum_eq_moebius_of_isCoprime {F : Type*} [Field F] [Finite F]
    {h c : F[X]} (hh : h ≠ 0) (hcop : IsCoprime c h) :
    ramanujanSum h c = (UniqueFactorizationMonoid.moebius h : ℂ) := by
  classical
  rw [ramanujanSum_eq_sum_monicDivisors_moebius hh c]
  obtain ⟨hh₀m, hassoc⟩ := monicAssociate_spec hh
  set h₀ : F[X] := Polynomial.C h.leadingCoeff⁻¹ * h
  have hh₀_mem : h₀ ∈ Polynomial.monicDivisors h :=
    Polynomial.mem_monicDivisors_iff.mpr ⟨hh, hh₀m, hassoc.symm.dvd⟩
  rw [Finset.sum_eq_single h₀]
  · have hdiv_c : h /ₘ h₀ = Polynomial.C h.leadingCoeff := by
      apply mul_left_cancel₀ hh₀m.ne_zero
      rw [mul_divByMonic_self_of_monic hh₀m hassoc.symm.dvd]; dsimp only [h₀]
      rw [mul_assoc, mul_comm h, ← mul_assoc, ← Polynomial.C_mul,
        inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hh), Polynomial.C_1, one_mul]
    have hdiv_dvd : (h /ₘ h₀) ∣ c := by
      rw [hdiv_c]
      exact (IsUnit.map Polynomial.C (Ne.isUnit (Polynomial.leadingCoeff_ne_zero.mpr hh))).dvd
    have hdeg0 : (h /ₘ h₀).natDegree = 0 := by rw [hdiv_c, Polynomial.natDegree_C]
    rw [ite_eq_left hdiv_dvd, hdeg0, pow_zero, mul_one, hassoc.moebius_eq]
  · intro d hd hdh; obtain ⟨_, hdm, hd_dvd⟩ := Polynomial.mem_monicDivisors_iff.mp hd
    rw [ite_eq_right_iff]; intro hqc
    have hqh : (h /ₘ d) ∣ h :=
      ⟨d, by rw [mul_comm]; exact (mul_divByMonic_self_of_monic hdm hd_dvd).symm⟩
    have hqu := hcop.isUnit_of_dvd' hqc hqh
    exfalso; apply hdh
    have h_assoc : Associated d h :=
      ⟨hqu.unit, by simpa using mul_divByMonic_self_of_monic hdm hd_dvd⟩
    exact Polynomial.eq_of_monic_of_associated hdm hh₀m (h_assoc.trans hassoc)
  · intro hnot; exact absurd hh₀_mem hnot

private theorem card_units_quotient_fiber_le {F : Type*} [Field F] [Finite F]
    {g₀ m h : F[X]} (hg₀m : g₀.Monic) (hh_eq : g₀ * m = h)
    [Fintype (F[X] ⧸ Ideal.span {h})ˣ] [DecidableEq (F[X] ⧸ Ideal.span {m})]
    (v : (F[X] ⧸ Ideal.span {m})ˣ) :
    (Finset.univ.filter (fun u : (F[X] ⧸ Ideal.span {h})ˣ ↦
      Units.map (Ideal.Quotient.factor
        (Ideal.span_singleton_le_span_singleton.mpr
          (hh_eq ▸ dvd_mul_left m g₀))).toMonoidHom u = v)).card ≤
      Nat.card F ^ g₀.natDegree := by
  classical
  let I : Ideal F[X] := Ideal.span {h}; let J : Ideal F[X] := Ideal.span {m}
  have hIJ : I ≤ J := Ideal.span_singleton_le_span_singleton.mpr (hh_eq ▸ dvd_mul_left m g₀)
  let π : (F[X] ⧸ I) →+* (F[X] ⧸ J) := Ideal.Quotient.factor hIJ
  let φ : (F[X] ⧸ I)ˣ →* (F[X] ⧸ J)ˣ := Units.map π.toMonoidHom
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective v.1
  have hmap_sub : Finset.univ.filter (fun u : (F[X] ⧸ I)ˣ ↦ φ u = v) ⊆
      (polyDegreeLtOf F g₀.natDegree).biUnion (fun r ↦
        Finset.univ.filter (fun u : (F[X] ⧸ I)ˣ ↦ u.1 = Ideal.Quotient.mk I (b + m * r))) := by
    intro u hu; have hφu : π u.1 = v.1 := congrArg Units.val (Finset.mem_filter.mp hu).2
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective u.1
    have hja : Ideal.Quotient.mk J a = Ideal.Quotient.mk J b := by
      calc Ideal.Quotient.mk J a = π (Ideal.Quotient.mk I a) := rfl
        _ = π u.1 := by rw [ha]
        _ = Ideal.Quotient.mk J b := hφu.trans hb.symm
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hja)
    set r : F[X] := q %ₘ g₀
    have hr_lt : r ∈ polyDegreeLtOf F g₀.natDegree := by
      rcases eq_or_ne r 0 with hr0 | hr0
      · simp [hr0]
      · have hg1 : g₀ ≠ 1 := fun hg1 ↦ hr0 (by dsimp only [r]; rw [hg1, Polynomial.modByMonic_one])
        exact (mem_polyDegreeLtOf_iff_natDegree_lt hr0).mpr
          (Polynomial.natDegree_modByMonic_lt q hg₀m hg1)
    refine Finset.mem_biUnion.mpr ⟨r, hr_lt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [← ha, Ideal.Quotient.eq, Ideal.mem_span_singleton]; refine ⟨q /ₘ g₀, ?_⟩
    have hq_div : g₀ * (q /ₘ g₀) + r = q := by
      have h1 := Polynomial.modByMonic_add_div q g₀; dsimp only [r]; linear_combination h1
    calc a - (b + m * r) = (a - b) - m * r := by ring
      _ = m * (q - r) := by rw [hq]; ring
      _ = h * (q /ₘ g₀) := by rw [sub_eq_of_eq_add hq_div.symm, ← hh_eq]; ring
  have hsingleton_le : ∀ r ∈ polyDegreeLtOf F g₀.natDegree,
      (Finset.univ.filter (fun u : (F[X] ⧸ I)ˣ ↦
        u.1 = Ideal.Quotient.mk I (b + m * r))).card ≤ 1 := fun r _ ↦
    Finset.card_le_one.mpr fun _ h₁ _ h₂ ↦
      Units.ext ((Finset.mem_filter.mp h₁).2.trans (Finset.mem_filter.mp h₂).2.symm)
  calc (Finset.univ.filter (fun u : (F[X] ⧸ I)ˣ ↦ φ u = v)).card
      ≤ ((polyDegreeLtOf F g₀.natDegree).biUnion (fun r ↦
          Finset.univ.filter (fun u : (F[X] ⧸ I)ˣ ↦
            u.1 = Ideal.Quotient.mk I (b + m * r)))).card := Finset.card_le_card hmap_sub
    _ ≤ ∑ r ∈ polyDegreeLtOf F g₀.natDegree, (Finset.univ.filter (fun u : (F[X] ⧸ I)ˣ ↦
          u.1 = Ideal.Quotient.mk I (b + m * r))).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ polyDegreeLtOf F g₀.natDegree, 1 := Finset.sum_le_sum hsingleton_le
    _ = Nat.card F ^ g₀.natDegree := by simp [card_polyDegreeLtOf]

/-- Lemma `\label{ramanujamsums}`: for any finite field $F$ of cardinality $q$ and any
nonzero $h, c \in F[x]$ with $h \neq 0$,
$\|c_h(c)\| \le q^{\deg \gcd(c, h)}$. -/
theorem norm_ramanujanSum_le {F : Type*} [Field F] [Finite F] [DecidableEq F]
    {h : F[X]} (hh : h ≠ 0) (c : F[X]) :
    ‖ramanujanSum h c‖ ≤ (Nat.card F : ℝ) ^ (EuclideanDomain.gcd c h).natDegree := by
  classical
  set g : F[X] := EuclideanDomain.gcd c h
  have hg : g ≠ 0 := fun h0 ↦ hh (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
  obtain ⟨hg₀m, hassoc_g⟩ := monicAssociate_spec hg
  set g₀ : F[X] := Polynomial.C g.leadingCoeff⁻¹ * g
  have hg₀_deg : g₀.natDegree = g.natDegree :=
    Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated hassoc_g).symm
  set c' : F[X] := c /ₘ g₀; set m : F[X] := h /ₘ g₀
  have hc_eq := mul_divByMonic_self_of_monic hg₀m
    (hassoc_g.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_left c h))
  have hh_eq := mul_divByMonic_self_of_monic hg₀m
    (hassoc_g.dvd_iff_dvd_left.mp (EuclideanDomain.gcd_dvd_right c h))
  have hm : m ≠ 0 := fun h0 ↦ hh (by change g₀ * m = h at hh_eq; rw [← hh_eq, h0, mul_zero])
  have hcop' : IsCoprime c' m := isCoprime_div_gcd_monic hg
  have : Fintype (F[X] ⧸ Ideal.span {h}) := Fintype.ofEquiv _ (polyDegreeLtOfEquivQuotient hh)
  have : Fintype (F[X] ⧸ Ideal.span {m}) := Fintype.ofEquiv _ (polyDegreeLtOfEquivQuotient hm)
  let I : Ideal F[X] := Ideal.span {h}; let J : Ideal F[X] := Ideal.span {m}
  have hIJ : I ≤ J := Ideal.span_singleton_le_span_singleton.mpr (hh_eq ▸ dvd_mul_left m g₀)
  let π : (F[X] ⧸ I) →+* (F[X] ⧸ J) := Ideal.Quotient.factor hIJ
  let φ : (F[X] ⧸ I)ˣ →* (F[X] ⧸ J)ˣ := Units.map π.toMonoidHom
  have hterm : ∀ u : (F[X] ⧸ I)ˣ,
      addCharModOf F h (u.1 * Ideal.Quotient.mk I c) =
        addCharModOf F m ((φ u).1 * Ideal.Quotient.mk J c') := fun u ↦ by
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective u.1
    have hπa : (φ u).1 = Ideal.Quotient.mk J a := by
      change π u.1 = Ideal.Quotient.mk J a; rw [← ha]; rfl
    rw [← ha, ← map_mul, addCharModOf_mk, hπa, ← map_mul, addCharModOf_mk, ← hc_eq, ← hh_eq,
      show a * (g₀ * c') = g₀ * (a * c') by ring, fracToLaurentInfOf_mul_cancel hg₀m.ne_zero]
  rw [ramanujanSum_eq_sum_units hh c, Finset.sum_congr rfl fun u _ ↦ hterm u]
  have hpart := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (F[X] ⧸ I)ˣ))
    (t := (Finset.univ : Finset (F[X] ⧸ J)ˣ)) (g := φ) (fun _ _ ↦ Finset.mem_univ _)
    (fun u : (F[X] ⧸ I)ˣ ↦ addCharModOf F m ((φ u).1 * Ideal.Quotient.mk J c'))
  have hfib_sum : ∀ v : (F[X] ⧸ J)ˣ,
      ∑ u ∈ Finset.univ.filter (fun u : (F[X] ⧸ I)ˣ ↦ φ u = v),
        addCharModOf F m ((φ u).1 * Ideal.Quotient.mk J c') =
      ((Finset.univ.filter (fun u : (F[X] ⧸ I)ˣ ↦ φ u = v)).card : ℂ) *
        addCharModOf F m (v.1 * Ideal.Quotient.mk J c') := fun v ↦ by
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [← hpart, Finset.sum_congr rfl fun v _ ↦ hfib_sum v]
  have hsurj : Function.Surjective φ := fun w ↦ by
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective w.1
    have hcop_mb : IsCoprime m b := by
      rw [← isUnit_quotient_mk_iff_isCoprime_of_field, hb]; exact w.isUnit
    set t : F[X] := ∏ P ∈ (Polynomial.monicDivisors g₀).filter
      (fun P ↦ Irreducible P ∧ ¬ P ∣ m), P
    have hcop_mt : IsCoprime m t := by
      refine Finset.prod_induction _ (fun q ↦ IsCoprime m q)
        (fun _ _ h₁ h₂ ↦ h₁.mul_right h₂) isCoprime_one_right fun P hP ↦ ?_
      obtain ⟨_, hPi, hndvd⟩ := Finset.mem_filter.mp hP
      rw [← isRelPrime_iff_isCoprime]; intro d hdm hdP; obtain ⟨q, rfl⟩ := hdP
      rcases hPi.isUnit_or_isUnit rfl with hu | ⟨u, hu⟩
      · exact hu
      · exfalso; apply hndvd
        exact dvd_trans ⟨(u⁻¹ : F[X]ˣ).1, by rw [← hu, mul_assoc, Units.mul_inv, mul_one]⟩ hdm
    obtain ⟨x, y, hxy⟩ := hcop_mt; set a : F[X] := b + (1 - b) * (x * m)
    have hja : Ideal.Quotient.mk J a = Ideal.Quotient.mk J b := by
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]; exact ⟨(1 - b) * x, by dsimp only [a]; ring⟩
    have hcop_ma : IsCoprime m a := by
      rw [← isUnit_quotient_mk_iff_isCoprime_of_field, hja, hb]; exact w.isUnit
    have hcop_ga : IsCoprime g₀ a := by
      rw [isCoprime_iff_isUnit_gcd]; by_contra hnu
      set d := EuclideanDomain.gcd g₀ a
      have hd0 : d ≠ 0 := fun h0 ↦ hg₀m.ne_zero (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      obtain ⟨P, hPi, hdP⟩ := WfDvdMonoid.exists_irreducible_factor hnu hd0
      obtain ⟨hP₀m, hassoc_P⟩ := monicAssociate_spec hPi.ne_zero
      set P₀ : F[X] := Polynomial.C P.leadingCoeff⁻¹ * P
      have hP₀i := hassoc_P.irreducible_iff.mp hPi
      have hPg := hassoc_P.dvd_iff_dvd_left.mp (dvd_trans hdP (EuclideanDomain.gcd_dvd_left g₀ a))
      have hPa := hassoc_P.dvd_iff_dvd_left.mp (dvd_trans hdP (EuclideanDomain.gcd_dvd_right g₀ a))
      by_cases hPm : P₀ ∣ m
      · exact hP₀i.not_isUnit (hcop_ma.isUnit_of_dvd' hPm hPa)
      · have hPt : P₀ ∣ t := Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
          ⟨Polynomial.mem_monicDivisors_iff.mpr ⟨hg₀m.ne_zero, hP₀m, hPg⟩, hP₀i, hPm⟩)
        have hPa1 : P₀ ∣ a - 1 := by
          have ha1 : a - 1 = (1 - b) * (x * m - 1) := by dsimp only [a]; ring
          have hxm1 : x * m - 1 = -(y * t) := by linear_combination hxy
          rw [ha1, hxm1]; exact dvd_mul_of_dvd_right (dvd_neg.mpr (dvd_mul_of_dvd_right hPt y)) _
        exact hP₀i.not_isUnit (isUnit_of_dvd_one
          (by rw [show (1 : F[X]) = a - (a - 1) by ring]; exact dvd_sub hPa hPa1))
    have hua := (isUnit_quotient_mk_iff_isCoprime_of_field h a).mpr
      (by rw [← hh_eq]; exact hcop_ga.mul_left hcop_ma)
    exact ⟨hua.unit, Units.ext (hja.trans hb)⟩
  set K : ℕ := (Finset.univ.filter (fun u : (F[X] ⧸ I)ˣ ↦ φ u = 1)).card
  have hfib_const : ∀ v : (F[X] ⧸ J)ˣ,
      (Finset.univ.filter (fun u : (F[X] ⧸ I)ˣ ↦ φ u = v)).card = K := fun v ↦ by
    obtain ⟨u₀, hu₀⟩ := hsurj v
    refine Finset.card_bij (fun u _ ↦ u₀⁻¹ * u) ?_ (fun _ _ _ _ heq ↦ mul_left_cancel heq) ?_
    · intro u hu; rw [Finset.mem_filter] at hu ⊢
      exact ⟨Finset.mem_univ _, by rw [map_mul, map_inv, hu₀, hu.2, inv_mul_cancel]⟩
    · intro k hk; rw [Finset.mem_filter] at hk
      exact ⟨u₀ * k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, hu₀, hk.2, mul_one]⟩,
        inv_mul_cancel_left u₀ k⟩
  have hK_le : (K : ℝ) ≤ (Nat.card F : ℝ) ^ g.natDegree := by
    have h1 : K ≤ Nat.card F ^ g₀.natDegree := card_units_quotient_fiber_le hg₀m hh_eq 1
    rw [hg₀_deg] at h1; exact_mod_cast h1
  have hsum_eq : ∑ v : (F[X] ⧸ J)ˣ,
      ((Finset.univ.filter (fun u : (F[X] ⧸ I)ˣ ↦ φ u = v)).card : ℂ) *
        addCharModOf F m (v.1 * Ideal.Quotient.mk J c') =
      (K : ℂ) * (UniqueFactorizationMonoid.moebius m : ℂ) := by
    rw [Finset.sum_congr rfl fun v _ ↦ by rw [hfib_const v],
      ← Finset.mul_sum, ← ramanujanSum_eq_sum_units hm c',
      ramanujanSum_eq_moebius_of_isCoprime hm hcop']
  rw [hsum_eq, norm_mul, Complex.norm_natCast, Complex.norm_intCast]
  calc (K : ℝ) * |(UniqueFactorizationMonoid.moebius m : ℝ)| ≤ (K : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast abs_moebius_le_one m) (Nat.cast_nonneg K)
    _ = (K : ℝ) := mul_one _
    _ ≤ (Nat.card F : ℝ) ^ g.natDegree := hK_le

private theorem ofReal_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : ℂ) = ∑ i ∈ s, (f i : ℂ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Real-valued Ramanujan sum on $\mathbf{F}_2[x]$:
$c_h(c) = \sum_{a \in (\mathbf{F}_2[x]/(h))^\times} e(a c / h) \in \mathbb{R}$. -/
noncomputable def ramanujanSumReal (h c : (ZMod 2)[X]) : ℝ := by
  classical
  exact ∑ a ∈ (polyDegreeLt h.natDegree).filter (IsCoprime h),
    addCharInf (fracToLaurentInf (a * c) h)

lemma ramanujanSumReal_def (h c : (ZMod 2)[X]) [DecidablePred (IsCoprime h)] :
    ramanujanSumReal h c =
      ∑ a ∈ (polyDegreeLt h.natDegree).filter (IsCoprime h),
        addCharInf (fracToLaurentInf (a * c) h) := by
  unfold ramanujanSumReal; congr!

theorem ramanujanSum_zmod2 (h c : (ZMod 2)[X]) :
    ramanujanSum h c = (ramanujanSumReal h c : ℂ) := by
  classical
  rw [ramanujanSum_def, ramanujanSumReal_def, polyDegreeLtOf_zmod2, ofReal_sum]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [fracToLaurentInfOf_zmod2, addCharInfOf_zmod2]

@[simp] theorem ramanujanSumReal_zero_left (c : (ZMod 2)[X]) : ramanujanSumReal 0 c = 0 := by
  have h := ramanujanSum_zero_left (F := ZMod 2) c
  rwa [ramanujanSum_zmod2, Complex.ofReal_eq_zero] at h

@[simp] theorem ramanujanSumReal_one_left (c : (ZMod 2)[X]) : ramanujanSumReal 1 c = 1 := by
  have h := ramanujanSum_one_left (F := ZMod 2) c
  rw [ramanujanSum_zmod2, ← Complex.ofReal_one] at h
  exact Complex.ofReal_injective h

theorem ramanujanSumReal_congr {h c₁ c₂ : (ZMod 2)[X]} (hcongr : h ∣ c₁ - c₂) :
    ramanujanSumReal h c₁ = ramanujanSumReal h c₂ :=
  Complex.ofReal_injective (by
    simpa [ramanujanSum_zmod2] using ramanujanSum_congr (F := ZMod 2) hcongr)

theorem ramanujanSumReal_eq_sum_units {h : (ZMod 2)[X]} (hh : h ≠ 0)
    [Fintype ((ZMod 2)[X] ⧸ Ideal.span {h})ˣ] (c : (ZMod 2)[X]) :
    ramanujanSumReal h c =
      ∑ u : ((ZMod 2)[X] ⧸ Ideal.span {h})ˣ,
        addCharMod h ((u : (ZMod 2)[X] ⧸ Ideal.span {h}) *
          Ideal.Quotient.mk (Ideal.span {h}) c) := by
  classical
  have h1 := ramanujanSum_eq_sum_units (F := ZMod 2) hh c
  rw [ramanujanSum_zmod2] at h1
  have hcoe : ((∑ u : ((ZMod 2)[X] ⧸ Ideal.span {h})ˣ,
      addCharMod h ((u : (ZMod 2)[X] ⧸ Ideal.span {h}) *
        Ideal.Quotient.mk (Ideal.span {h}) c) : ℝ) : ℂ) =
      ∑ u : ((ZMod 2)[X] ⧸ Ideal.span {h})ˣ,
        addCharModOf (ZMod 2) h ((u : (ZMod 2)[X] ⧸ Ideal.span {h}) *
          Ideal.Quotient.mk (Ideal.span {h}) c) := by
    rw [ofReal_sum]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective
      ((u : (ZMod 2)[X] ⧸ Ideal.span {h}) * Ideal.Quotient.mk (Ideal.span {h}) c)
    rw [← ha, addCharMod_mk, addCharModOf_mk, fracToLaurentInfOf_zmod2, addCharInfOf_zmod2]
  exact Complex.ofReal_injective (h1.trans hcoe.symm)

theorem ramanujanSumReal_zero_right {h : (ZMod 2)[X]} (hh : h ≠ 0) :
    ramanujanSumReal h 0 = (Polynomial.polyTotient h : ℝ) :=
  Complex.ofReal_injective (by
    simpa [ramanujanSum_zmod2] using ramanujanSum_zero_right (F := ZMod 2) hh)

theorem ramanujanSumReal_eq_moebius_of_isCoprime {h c : (ZMod 2)[X]} (hh : h ≠ 0)
    (hcop : IsCoprime c h) :
    ramanujanSumReal h c = (UniqueFactorizationMonoid.moebius h : ℝ) :=
  Complex.ofReal_injective (by
    simpa [ramanujanSum_zmod2] using ramanujanSum_eq_moebius_of_isCoprime (F := ZMod 2) hh hcop)

theorem abs_ramanujanSumReal_le (h c : (ZMod 2)[X]) :
    |ramanujanSumReal h c| ≤ (2 : ℝ) ^ (EuclideanDomain.gcd c h).natDegree := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · have h1 := norm_ramanujanSum_le (F := ZMod 2) hh c
    rwa [ramanujanSum_zmod2, Complex.norm_real, Real.norm_eq_abs, Nat.card_zmod,
      Nat.cast_ofNat] at h1

end RamanujanSums

/-! ### 5. Irreducible polynomial degree-slice count bound (`\label{original_4_2}`) -/

section IrreducibleCount

/-- Irreducible polynomial count bound $n \cdot I_n \le 2^n$ for $n \ge 1$ in $\mathbf{F}_2[x]$,
proved via the monic $L$-series Euler product identity. -/
theorem card_irreducible_natDegree_le {n : ℕ} (hn : 1 ≤ n)
    [DecidablePred (fun r : (ZMod 2)[X] ↦ Irreducible r ∧ r.natDegree = n)] :
    n * ((polyDegreeLt (n + 1)).filter
      (fun r : (ZMod 2)[X] ↦ Irreducible r ∧ r.natDegree = n)).card ≤ 2 ^ n := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have heuler : PowerSeries.seqZeta (ZMod.monicTraceSum (ZMod.trivWeight (p := 2) 0)) =
      PowerSeries.seqZeta (fun k ↦ (2 : ℂ) ^ k) := by
    have h1 := ZMod.monicLSeries_trivWeight_zero_mul (p := 2)
    have h2 := PowerSeries.seqZeta_geom_mul_one_sub (2 : ℂ)
    rw [ZMod.monicLSeries_eq_seqZeta (ZMod.trivWeight_one 0)
      (fun _ _ h₁ h₂ ↦ ZMod.trivWeight_mul 0 h₁ h₂)] at h1
    have hunit : IsUnit (1 - PowerSeries.C (2 : ℂ) * PowerSeries.X) := by
      rw [PowerSeries.isUnit_iff_constantCoeff]; simp
    exact hunit.mul_left_inj.mp (h1.trans h2.symm)
  have htrace_eq : ZMod.monicTraceSum (ZMod.trivWeight (p := 2) 0) n = (2 : ℂ) ^ n := by
    have hlog := congrArg (PowerSeries.coeff n ∘ PowerSeries.logOf) heuler
    dsimp only [Function.comp_apply] at hlog
    rw [PowerSeries.logOf_seqZeta, PowerSeries.logOf_seqZeta, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk] at hlog
    exact smul_right_injective ℂ (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega : n ≠ 0))) hlog
  rw [ZMod.monicTraceSum_def] at htrace_eq
  simp only [ZMod.trivWeight_zero_left, one_pow, mul_one] at htrace_eq
  have hnat_sum : ∑ q ∈ (ZMod.monicIrredsLe (p := 2) n : Finset (ZMod 2)[X]),
      (if q.natDegree ∣ n then q.natDegree else 0) = 2 ^ n := by
    have hcast : ((∑ q ∈ (ZMod.monicIrredsLe (p := 2) n : Finset (ZMod 2)[X]),
          if q.natDegree ∣ n then q.natDegree else 0 : ℕ) : ℂ) = ((2 ^ n : ℕ) : ℂ) := by
      push_cast at htrace_eq ⊢; exact htrace_eq
    exact Nat.cast_injective hcast
  set S_n := (polyDegreeLt (n + 1)).filter
    (fun r : (ZMod 2)[X] ↦ Irreducible r ∧ r.natDegree = n)
  have hsub : S_n ⊆ ZMod.monicIrredsLe (p := 2) n := by
    intro r hr
    obtain ⟨_, hirr, hdeg⟩ := Finset.mem_filter.mp hr
    exact ZMod.mem_monicIrredsLe.mpr ⟨monic_of_ne_zero hirr.ne_zero, hirr, hdeg.le⟩
  calc n * S_n.card = ∑ _r ∈ S_n, n := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ q ∈ S_n, (if q.natDegree ∣ n then q.natDegree else 0) := by
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hdeg := (Finset.mem_filter.mp hq).2.2
        simp [hdeg]
    _ ≤ ∑ q ∈ ZMod.monicIrredsLe (p := 2) n,
          (if q.natDegree ∣ n then q.natDegree else 0) := Finset.sum_le_sum_of_subset hsub
    _ = 2 ^ n := hnat_sum

/-- Real-valued irreducible polynomial degree-slice count bound $I_n \le 2^n / n$ for $n \ge 1$. -/
theorem card_irreducible_natDegree_le_div {n : ℕ} (hn : 1 ≤ n)
    [DecidablePred (fun r : (ZMod 2)[X] ↦ Irreducible r ∧ r.natDegree = n)] :
    (((polyDegreeLt (n + 1)).filter
      (fun r : (ZMod 2)[X] ↦ Irreducible r ∧ r.natDegree = n)).card : ℝ) ≤
      (2 : ℝ) ^ n / (n : ℝ) := by
  have hnat : ((n * ((polyDegreeLt (n + 1)).filter
      (fun r : (ZMod 2)[X] ↦ Irreducible r ∧ r.natDegree = n)).card : ℕ) : ℝ) ≤
        ((2 ^ n : ℕ) : ℝ) :=
    Nat.cast_le.mpr (card_irreducible_natDegree_le hn)
  push_cast at hnat
  exact (le_div_iff₀' (Nat.cast_pos.mpr (by omega))).mpr hnat

end IrreducibleCount

end Papers.arxiv_2510_27573
