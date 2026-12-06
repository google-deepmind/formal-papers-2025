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

public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldRay
public import PaperLib.NumberTheory.ExponentialSum.MonicLSeries
public import Papers.arxiv_2510_27573.FourierDefs

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.NumberTheory.MulChar.Basic
import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# Hayes Tail Sum, Ray-Class Fourier Analysis, and Ray L-Polynomials

This module formalizes the tail-sum geometry (`\label{equation_2}`), ray-class Fourier expansion,
and polynomiality of Dirichlet $L$-functions for Lemma `\label{grhlemma}` (Hayes 1966,
Theorem 5.3 & Lemma 7.1) in Aleksandra Kowalska, *"Sárközy's theorem in $\mathbf{F}_2[x]$"*
(`arXiv:2510.27573`), unconditionally under standard Lean axioms:

1. **Tail sign indicator `cTail` and geometric sum (`\label{equation_2}`)**:
   - `cTail`, `sum_two_pow_mul_cTail`, and `sum_two_pow_mul_cTail_of_notMem_torusInf`.
2. **Ray-class residue group, Fourier inversion, and Ramanujan sum**:
   - `ModFin`, `ModInf`, `RayGroup`, `rayClassOf`, `fourierCoeff`, `fourier_inversion_finGroup`,
     `sum_norm_fourierCoeff_ne_one_le`, and `sum_units_addCharMod_mul_eq_moebius`.
3. **Infinity-place unit sum and polynomiality of `rayLPoly`**:
   - `liftRev`, `sum_units_addCharInf_liftRev_eq_cTail`, `rayWeight`,
     `norm_monicTraceSum_sub_vonMangoldt_le`, and `coe_rayLPoly_eq`.
-/

@[expose] public section

open scoped BigOperators LaurentSeries Polynomial PowerSeries
open TauCeti

namespace Papers.arxiv_2510_27573

open Finset Polynomial FunctionField

/-- The finite field $\mathbf{F}_2 = \mathbb{Z}/2\mathbb{Z}$. -/
abbrev F2 := ZMod 2
/-- The univariate polynomial ring $\mathbf{F}_2[x]$. -/
abbrev F2X := F2[X]
/-- The rational function field $K = \mathbf{F}_2(x)$. -/
abbrev K2 := RatFunc F2
/-- A fixed algebraic closure $\overline{\mathbf{F}_2(x)}$. -/
abbrev Ω2 := AlgebraicClosure K2

/-! ### 1. Tail sign indicator `cTail` and geometric sum (`\label{equation_2}`) -/

section TailSum

/-- The tail sign indicator $c(k, \eta)$ from Lemma `\label{grhlemma}`:
$1$ if $|\eta|_\infty < 2^{-(k+1)}$, $-1$ if $|\eta|_\infty = 2^{-(k+1)}$, and $0$ otherwise. -/
noncomputable def cTail (k : ℕ) (η : LaurentSeries F2) : ℝ :=
  if LaurentSeries.infNorm 2 η < (2 : ℝ) ^ (-((k : ℤ) + 1)) then 1
  else if LaurentSeries.infNorm 2 η = (2 : ℝ) ^ (-((k : ℤ) + 1)) then -1 else 0

lemma cTail_def (k : ℕ) (η : LaurentSeries F2) :
    cTail k η = if LaurentSeries.infNorm 2 η < (2 : ℝ) ^ (-((k : ℤ) + 1)) then 1
      else if LaurentSeries.infNorm 2 η = (2 : ℝ) ^ (-((k : ℤ) + 1)) then -1 else 0 := rfl

@[simp] theorem cTail_zero (k : ℕ) : cTail k 0 = 1 := by
  rw [cTail_def, LaurentSeries.infNorm_zero, ite_eq_left (zpow_pos (by norm_num) _)]

theorem abs_cTail_le_one (k : ℕ) (η : LaurentSeries F2) : |cTail k η| ≤ 1 := by
  rw [cTail_def]; split_ifs <;> norm_num

private lemma sum_two_pow_range (m : ℕ) : ∑ n ∈ range m, (2 : ℝ) ^ n = (2 : ℝ) ^ m - 1 := by
  induction m with | zero => simp | succ m ih => rw [sum_range_succ, ih, pow_succ]; ring

/-- Identity `\label{equation_2}`: for $\eta \in \mathbf{T}$ and $N \in \mathbb{N}$,
$\sum_{n < N} 2^n c(n, \eta) = 2^N - 1$ if $|\eta|_\infty < 2^{-N}$ and $-1$ otherwise. -/
theorem sum_two_pow_mul_cTail {N : ℕ} {η : LaurentSeries F2}
    (hη : η ∈ torusInf) :
    ∑ n ∈ range N, (2 : ℝ) ^ n * cTail n η =
      if LaurentSeries.infNorm 2 η < (2 : ℝ) ^ (-(N : ℤ)) then (2 : ℝ) ^ N - 1 else -1 := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  rcases eq_or_ne η 0 with rfl | hη0
  · simp [sum_two_pow_range]
  · set d := LaurentSeries.infDeg η
    have hnorm : LaurentSeries.infNorm 2 η = (2 : ℝ) ^ d := LaurentSeries.infNorm_of_ne_zero 2 hη0
    have hd_neg : d ≤ -1 := by
      have hlt1 := mem_torusInf_iff_infNorm_lt_one.mp hη
      rw [hnorm, ← zpow_zero (2 : ℝ), zpow_lt_zpow_iff_right₀ h2] at hlt1; omega
    have hc_val (n : ℕ) :
        cTail n η = if (n : ℤ) < -d - 1 then 1 else if (n : ℤ) = -d - 1 then -1 else 0 := by
      rw [cTail_def, hnorm]
      by_cases h1 : (2 : ℝ) ^ d < (2 : ℝ) ^ (-((n : ℤ) + 1))
      · have h1' : (n : ℤ) < -d - 1 := by rw [zpow_lt_zpow_iff_right₀ h2] at h1; omega
        rw [ite_eq_left h1, ite_eq_left h1']
      · have h1' : ¬ ((n : ℤ) < -d - 1) := by rw [zpow_lt_zpow_iff_right₀ h2] at h1; omega
        rw [ite_eq_right h1, ite_eq_right h1']
        by_cases h2' : (2 : ℝ) ^ d = (2 : ℝ) ^ (-((n : ℤ) + 1))
        · have h2'' : (n : ℤ) = -d - 1 := by
            have := (zpow_right_inj₀ (by norm_num) (by norm_num)).mp h2'; omega
          rw [ite_eq_left h2', ite_eq_left h2'']
        · have h2'' : (n : ℤ) ≠ -d - 1 := fun heq ↦ h2' (by congr 1; omega)
          rw [ite_eq_right h2', ite_eq_right h2'']
    split_ifs with hltN
    · rw [hnorm, zpow_lt_zpow_iff_right₀ h2] at hltN
      rw [sum_congr rfl fun n hn ↦ by
        rw [hc_val, ite_eq_left (by have := mem_range.mp hn; omega), mul_one], sum_two_pow_range]
    · rw [hnorm, zpow_lt_zpow_iff_right₀ h2] at hltN
      set m : ℕ := (-d - 1).toNat
      have hm_eq : (m : ℤ) = -d - 1 := Int.toNat_of_nonneg (by omega)
      have hm_lt : m < N := by omega
      have hsplit : range N = range m ∪ ({m} ∪ Ico (m + 1) N) := by
        ext x; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega
      rw [hsplit, sum_union (disjoint_left.mpr fun x h1 h2 ↦ by
            simp only [mem_range, mem_union, mem_singleton, mem_Ico] at h1 h2; omega),
        sum_union (disjoint_left.mpr fun x h1 h2 ↦ by
            simp only [mem_singleton, mem_Ico] at h1 h2; omega), sum_singleton]
      have hs1 : ∑ n ∈ range m, (2 : ℝ) ^ n * cTail n η = (2 : ℝ) ^ m - 1 := by
        rw [sum_congr rfl fun n hn ↦ by
          rw [hc_val, ite_eq_left (by have := mem_range.mp hn; omega), mul_one], sum_two_pow_range]
      have hs2 : (2 : ℝ) ^ m * cTail m η = -((2 : ℝ) ^ m) := by
        rw [hc_val, ite_eq_right (by omega), ite_eq_left hm_eq, mul_neg_one]
      have hs3 : ∑ n ∈ Ico (m + 1) N, (2 : ℝ) ^ n * cTail n η = 0 := sum_eq_zero fun n hn ↦ by
        have hnm := (mem_Ico.mp hn).1
        rw [hc_val, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
      rw [hs1, hs2, hs3]; ring

/-- Outside the torus $\mathbf{T}$ ($|\eta|_\infty \ge 1$), every tail indicator $c(n, \eta)$
vanishes so the geometric tail sum equals $0$. -/
theorem sum_two_pow_mul_cTail_of_notMem_torusInf (N : ℕ) {η : LaurentSeries F2}
    (hη : η ∉ torusInf) : ∑ n ∈ range N, (2 : ℝ) ^ n * cTail n η = 0 := by
  have hge : 1 ≤ LaurentSeries.infNorm 2 η :=
    not_lt.mp fun h ↦ hη (mem_torusInf_iff_infNorm_lt_one.mpr h)
  refine sum_eq_zero fun n _ ↦ ?_
  have hlt : (2 : ℝ) ^ (-((n : ℤ) + 1)) < 1 := by
    rw [← zpow_zero (2 : ℝ), zpow_lt_zpow_iff_right₀ (by norm_num)]; omega
  rw [cTail_def, ite_eq_right (not_lt.mpr (hlt.le.trans hge)),
    ite_eq_right (ne_of_gt (hlt.trans_le hge)), mul_zero]

end TailSum

/-! ### 2. Ray-class residue group, Fourier inversion, and Ramanujan sum -/

section RayClassFourier

/-- The principal ideal $(s) \subset \mathbf{F}_2[x]$. -/
noncomputable abbrev modSpan (s : F2X) : Ideal F2X := Ideal.span {s}
/-- The principal ideal $(x^{\ell+1}) \subset \mathbf{F}_2[x]$ defining the infinity modulus. -/
noncomputable abbrev modInfSpan (ℓ : ℕ) : Ideal F2X := Ideal.span {(X : F2X) ^ (ℓ + 1)}
/-- The finite quotient ring $\mathbf{F}_2[x]/(s)$. -/
abbrev ModFin (s : F2X) := F2X ⧸ (Ideal.span {s} : Ideal F2X)
/-- The local quotient ring at infinity $\mathbf{F}_2[x]/(x^{\ell+1})$. -/
abbrev ModInf (ℓ : ℕ) := F2X ⧸ (Ideal.span {(X : F2X) ^ (ℓ + 1)} : Ideal F2X)
/-- The ray-class unit group $(\mathbf{F}_2[x]/(s))^\times \times
(\mathbf{F}_2[x]/(x^{\ell+1}))^\times$. -/
abbrev RayGroup (s : F2X) (ℓ : ℕ) := (ModFin s)ˣ × (ModInf ℓ)ˣ
/-- The canonical quotient homomorphism $\mathbf{F}_2[x] \to \mathbf{F}_2[x]/(s)$. -/
noncomputable abbrev mkMod (s : F2X) : F2X →+* ModFin s := Ideal.Quotient.mk (modSpan s)
/-- The canonical quotient homomorphism $\mathbf{F}_2[x] \to \mathbf{F}_2[x]/(x^{\ell+1})$. -/
noncomputable abbrev mkModInf (ℓ : ℕ) : F2X →+* ModInf ℓ := Ideal.Quotient.mk (modInfSpan ℓ)

/-- Explicit `Fintype` instance on $\mathbf{F}_2[x]/(s)$ for $s \ne 0$. -/
@[instance_reducible]
noncomputable def fintypeModFin {s : F2X} (hs : s ≠ 0) : Fintype (ModFin s) :=
  Fintype.ofEquiv _ (polyDegreeLtEquivQuotient hs)

lemma isUnit_mk_modFin_iff {s f : F2X} :
    IsUnit (Ideal.Quotient.mk (Ideal.span {s} : Ideal F2X) f) ↔ IsCoprime f s := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨a, b, hab⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (ModFin s)ˣ).val
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by
      rw [map_sub, map_mul, map_one, ← hu, hv, Units.mul_inv, sub_self] :
        mkMod s (f * v - 1) = 0))
    exact ⟨v, -a, by linear_combination ha⟩
  · refine isUnit_iff_exists_inv.mpr ⟨mkMod s a, ?_⟩
    have hz : mkMod s (b * s) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr ⟨b, mul_comm _ _⟩)
    rw [← map_mul, mul_comm, ← add_zero (mkMod s (a * f)), ← hz, ← map_add, hab, map_one]

lemma isUnit_mk_modInf_reverse {f : F2X} (hf : f ≠ 0) (ℓ : ℕ) :
    IsUnit (Ideal.Quotient.mk (Ideal.span {(X : F2X) ^ (ℓ + 1)} : Ideal F2X) f.reverse) := by
  rw [isUnit_mk_modFin_iff]
  refine (IsCoprime.pow_right_iff (Nat.succ_pos ℓ)).mpr
    ((irreducible_X (R := F2)).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
  have hc0 : f.reverse.coeff 0 = 0 := X_dvd_iff.mp hdvd
  rw [coeff_zero_reverse] at hc0; exact leadingCoeff_ne_zero.mpr hf hc0

/-- The ray class $(f \bmod s,\, f^{\mathrm{rev}} \bmod x^{\ell+1})$ of a polynomial $f \ne 0$
coprime to $s$. -/
noncomputable def rayClassOf (s : F2X) (ℓ : ℕ) (f : F2X)
    (hf : f ≠ 0) (hcop : IsCoprime f s) : RayGroup s ℓ :=
  ((isUnit_mk_modFin_iff.mpr hcop).unit, (isUnit_mk_modInf_reverse hf ℓ).unit)

lemma rayClassOf_def (s : F2X) (ℓ : ℕ) (f : F2X) (hf : f ≠ 0) (hcop : IsCoprime f s) :
    rayClassOf s ℓ f hf hcop =
      ((isUnit_mk_modFin_iff.mpr hcop).unit, (isUnit_mk_modInf_reverse hf ℓ).unit) := rfl

lemma rayClassOf_one (s : F2X) (ℓ : ℕ) :
    rayClassOf s ℓ 1 one_ne_zero isCoprime_one_left = 1 := by
  ext
  · simp [rayClassOf]
  · have hr1 : (1 : F2X).reverse = 1 := by ext (_ | k) <;> simp [reverse]
    simp [rayClassOf, hr1]

lemma rayClassOf_mul {s : F2X} {ℓ : ℕ} {f g : F2X}
    (hf : f ≠ 0) (hg : g ≠ 0) (hcf : IsCoprime f s) (hcg : IsCoprime g s) :
    rayClassOf s ℓ (f * g) (mul_ne_zero hf hg) (hcf.mul_left hcg) =
      rayClassOf s ℓ f hf hcf * rayClassOf s ℓ g hg hcg := by
  ext <;> simp [rayClassOf, reverse_mul_of_domain]

lemma natCard_modInf_units (ℓ : ℕ) : Nat.card (ModInf ℓ)ˣ = 2 ^ ℓ := by
  have hx : (X : F2X) ^ (ℓ + 1) ≠ 0 := pow_ne_zero _ X_ne_zero
  rw [← polyTotient_of_ne_zero hx, polyTotient_prime_pow irreducible_X (Nat.succ_pos ℓ),
    polyNorm_X, Nat.card_zmod]
  simp only [Nat.succ_sub_one, pow_succ]; omega

lemma natCard_rayGroup {s : F2X} (hs : s ≠ 0) (ℓ : ℕ) :
    Nat.card (RayGroup s ℓ) = polyTotient s * 2 ^ ℓ := by
  rw [Nat.card_prod, polyTotient_of_ne_zero hs, natCard_modInf_units]

/-- The infinity-place truncation level $\ell = \max(0, k + \mathrm{ord}_\infty(\eta) + 1)$. -/
noncomputable def truncDegInf (k : ℕ) (η : LaurentSeries F2) : ℕ := by
  classical exact if η = 0 then 0 else Int.toNat (max 0 ((k : ℤ) + LaurentSeries.infDeg η + 1))

lemma natDegree_add_truncDegInf_le {k : ℕ} {s : F2X} (hdeg : s.natDegree ≤ k / 2)
    {η : LaurentSeries F2}
    (hη : LaurentSeries.infNorm 2 η < (2 : ℝ) ^ (-((s.natDegree : ℤ) + (k / 2 : ℤ)))) :
    s.natDegree + truncDegInf k η ≤ (k + 1) / 2 := by
  classical
  unfold truncDegInf; split_ifs with h0
  · omega
  · rw [LaurentSeries.infNorm_of_ne_zero 2 h0, zpow_lt_zpow_iff_right₀ (by norm_num)] at hη; omega

lemma mk_modByMonic_eq (s p : F2X) :
    Ideal.Quotient.mk (Ideal.span {s} : Ideal F2X) (p %ₘ s) = Ideal.Quotient.mk _ p :=
  Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr
    ⟨-(p /ₘ s), by linear_combination modByMonic_add_div p s⟩)

lemma card_charGroup (G : Type*) [CommGroup G] [Finite G] :
    Nat.card (G →* ℂˣ) = Nat.card G := by
  have hexp : 0 < Monoid.exponent G := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have _ : NeZero (Monoid.exponent G) := ⟨hexp.ne'⟩
  have _ := complexHasEnoughRootsOfUnity (Monoid.exponent G)
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ

lemma sum_char_eval_eq_zero {G : Type*} [CommGroup G] [Finite G] {χ : G →* ℂˣ} (hχ : χ ≠ 1) :
    let _ : Fintype G := Fintype.ofFinite _
    ∑ g : G, ((χ g : ℂˣ) : ℂ) = 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite _; dsimp only
  obtain ⟨g₀, hg₀⟩ := not_forall.mp fun hall ↦ hχ (MonoidHom.ext hall)
  have hg₀' : ((χ g₀ : ℂˣ) : ℂ) ≠ 1 := fun h1 ↦ hg₀ (Units.ext h1)
  have hrot : ((χ g₀ : ℂˣ) : ℂ) * ∑ g : G, ((χ g : ℂˣ) : ℂ) = ∑ g : G, ((χ g : ℂˣ) : ℂ) := by
    rw [mul_sum]; refine Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ fun _ ↦ by simp
  exact (mul_eq_zero.mp (by linear_combination hrot)).resolve_left (sub_ne_zero.mpr hg₀')

lemma sum_dual_char_eval_eq_zero {G : Type*} [CommGroup G] [Finite G] {a : G} (ha : a ≠ 1) :
    let _ : Fintype (G →* ℂˣ) := Fintype.ofFinite _
    ∑ χ : G →* ℂˣ, ((χ a : ℂˣ) : ℂ) = 0 := by
  classical
  let _ : Fintype (G →* ℂˣ) := Fintype.ofFinite _; dsimp only
  have hexp : 0 < Monoid.exponent G := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have _ : NeZero (Monoid.exponent G) := ⟨hexp.ne'⟩
  have _ := complexHasEnoughRootsOfUnity (Monoid.exponent G)
  obtain ⟨χ₀, hχ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ ha
  have hχ₀' : ((χ₀ a : ℂˣ) : ℂ) ≠ 1 := fun h1 ↦ hχ₀ (Units.ext h1)
  have hrot : ((χ₀ a : ℂˣ) : ℂ) * ∑ χ : G →* ℂˣ, ((χ a : ℂˣ) : ℂ) =
      ∑ χ : G →* ℂˣ, ((χ a : ℂˣ) : ℂ) := by
    rw [mul_sum]; refine Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ fun _ ↦ by simp
  exact (mul_eq_zero.mp (by linear_combination hrot)).resolve_left (sub_ne_zero.mpr hχ₀')

private lemma char_unit_mul_star {G : Type*} [CommGroup G] [Finite G] (χ : G →* ℂˣ) (g : G) :
    ((χ g : ℂˣ) : ℂ) * star ((χ g : ℂˣ) : ℂ) = 1 := by
  change ((χ g : ℂˣ) : ℂ) * starRingEnd ℂ ((χ g : ℂˣ) : ℂ) = 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow, norm_char_eq_one]; norm_num

private lemma star_char_eq_inv {G : Type*} [CommGroup G] [Finite G] (χ : G →* ℂˣ) (g : G) :
    star ((χ g : ℂˣ) : ℂ) = ((χ g⁻¹ : ℂˣ) : ℂ) := by
  apply mul_left_cancel₀ (χ g).ne_zero
  rw [char_unit_mul_star, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]

/-- The unnormalized finite-group Fourier coefficient
$\widehat{\psi}(\chi) = \sum_{g \in G} \psi(g)\,\overline{\chi(g)}$. -/
noncomputable def fourierCoeff {G : Type*} [CommGroup G] [Finite G]
    (ψ : G → ℝ) (χ : G →* ℂˣ) : ℂ :=
  let _ : Fintype G := Fintype.ofFinite _
  ∑ g : G, (ψ g : ℂ) * star ((χ g : ℂˣ) : ℂ)

lemma fourierCoeff_one_eq_sum {G : Type*} [CommGroup G] [Fintype G] (ψ : G → ℝ) :
    fourierCoeff ψ 1 = ∑ g : G, (ψ g : ℂ) := by
  dsimp only [fourierCoeff]; convert rfl with g; simp

lemma fourier_inversion_finGroup {G : Type*} [CommGroup G] [Finite G] (ψ : G → ℝ) (g : G) :
    let _ : Fintype (G →* ℂˣ) := Fintype.ofFinite _
    (ψ g : ℂ) = (Nat.card G : ℂ)⁻¹ *
      ∑ χ : G →* ℂˣ, fourierCoeff ψ χ * ((χ g : ℂˣ) : ℂ) := by
  classical
  let _ : Fintype G := Fintype.ofFinite _; let _ : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  dsimp only; have hdual_card : Fintype.card (G →* ℂˣ) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, card_charGroup, Nat.card_eq_fintype_card]
  simp_rw [fourierCoeff, sum_mul, mul_assoc]; rw [sum_comm]
  have hinner (h : G) :
      ∑ χ : G →* ℂˣ, (ψ h : ℂ) * (star ((χ h : ℂˣ) : ℂ) * ((χ g : ℂˣ) : ℂ)) =
        if h = g then (Fintype.card G : ℂ) * (ψ g : ℂ) else 0 := by
    have hterm (χ : G →* ℂˣ) :
        star ((χ h : ℂˣ) : ℂ) * ((χ g : ℂˣ) : ℂ) = ((χ (g * h⁻¹) : ℂˣ) : ℂ) := by
      rw [star_char_eq_inv, ← Units.val_mul, ← map_mul, mul_comm]
    simp_rw [hterm, ← mul_sum]; by_cases hhg : h = g
    · subst hhg; rw [ite_eq_left rfl]
      simp only [mul_inv_cancel, map_one, Units.val_one, sum_const, card_univ, hdual_card,
        nsmul_eq_mul]; ring
    · rw [ite_eq_right hhg,
        sum_dual_char_eval_eq_zero (fun h1 ↦ hhg (mul_inv_eq_one.mp h1).symm), mul_zero]
  simp_rw [hinner]; rw [sum_ite_eq', ite_eq_left (mem_univ g), Nat.card_eq_fintype_card,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

lemma sum_norm_fourierCoeff_ne_one_le {G : Type*} [CommGroup G] [Finite G]
    (ψ : G → ℝ) (hψ : ∀ g : G, |ψ g| ≤ 1) :
    let _ : Fintype (G →* ℂˣ) := Fintype.ofFinite _
    let _ : DecidableEq (G →* ℂˣ) := Classical.decEq _
    ∑ χ ∈ univ.filter (fun χ : G →* ℂˣ ↦ χ ≠ 1), ‖fourierCoeff ψ χ‖ ≤
      (Nat.card G : ℝ) * Real.sqrt (Nat.card G - 1 : ℕ) := by
  classical
  let _ : Fintype G := Fintype.ofFinite _; let _ : Fintype (G →* ℂˣ) := Fintype.ofFinite _
  dsimp only; have hdual_card : Fintype.card (G →* ℂˣ) = Fintype.card G := by
    rw [← Nat.card_eq_fintype_card, card_charGroup, Nat.card_eq_fintype_card]
  let S := univ.filter (fun χ : G →* ℂˣ ↦ χ ≠ 1)
  have hS_card : S.card = Fintype.card G - 1 := by
    rw [show S = univ.erase (1 : G →* ℂˣ) by ext χ; simp [S],
      card_erase_of_mem (mem_univ _), card_univ, hdual_card]
  have hparseval : ∑ χ : G →* ℂˣ, ‖fourierCoeff ψ χ‖ ^ 2 ≤ (Fintype.card G : ℝ) ^ 2 := by
    have hre : ((∑ χ : G →* ℂˣ, ‖fourierCoeff ψ χ‖ ^ 2 : ℝ) : ℂ) =
        (((Fintype.card G : ℝ) * ∑ g : G, (ψ g) ^ 2 : ℝ) : ℂ) := by
      push_cast; have hsq (χ : G →* ℂˣ) : ((‖fourierCoeff ψ χ‖ : ℂ) ^ 2) =
          fourierCoeff ψ χ * starRingEnd ℂ (fourierCoeff ψ χ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      simp_rw [hsq, fourierCoeff, map_sum, map_mul, Complex.conj_ofReal]
      have hstar (χ : G →* ℂˣ) (g : G) :
          starRingEnd ℂ (star ((χ g : ℂˣ) : ℂ)) = ((χ g : ℂˣ) : ℂ) := star_star _
      simp_rw [hstar, sum_mul, mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun g _ ↦ ?_; rw [sum_comm]
      have hinner (h : G) :
          ∑ χ : G →* ℂˣ, (ψ g : ℂ) * star ((χ g : ℂˣ) : ℂ) * ((ψ h : ℂ) * ((χ h : ℂˣ) : ℂ)) =
            if g = h then (Fintype.card G : ℂ) * (ψ g : ℂ) ^ 2 else 0 := by
        have hterm (χ : G →* ℂˣ) :
            (ψ g : ℂ) * star ((χ g : ℂˣ) : ℂ) * ((ψ h : ℂ) * ((χ h : ℂˣ) : ℂ)) =
              (ψ g : ℂ) * (ψ h : ℂ) * (star ((χ g : ℂˣ) : ℂ) * ((χ h : ℂˣ) : ℂ)) := by ring
        simp_rw [hterm, ← mul_sum]; by_cases hgh : g = h
        · subst hgh; rw [ite_eq_left rfl]
          have h1 (χ : G →* ℂˣ) : star ((χ g : ℂˣ) : ℂ) * ((χ g : ℂˣ) : ℂ) = 1 := by
            rw [mul_comm, char_unit_mul_star]
          simp only [h1, sum_const, card_univ, hdual_card, nsmul_eq_mul, mul_one]; ring
        · rw [ite_eq_right hgh]
          have h1 (χ : G →* ℂˣ) :
              star ((χ g : ℂˣ) : ℂ) * ((χ h : ℂˣ) : ℂ) = ((χ (h * g⁻¹) : ℂˣ) : ℂ) := by
            rw [star_char_eq_inv, ← Units.val_mul, ← map_mul, mul_comm]
          simp_rw [h1]
          rw [sum_dual_char_eval_eq_zero (fun h1 ↦ hgh (mul_inv_eq_one.mp h1).symm), mul_zero]
      simp_rw [hinner]; rw [sum_ite_eq, ite_eq_left (mem_univ g)]
    have hid : ∑ χ : G →* ℂˣ, ‖fourierCoeff ψ χ‖ ^ 2 =
        (Fintype.card G : ℝ) * ∑ g : G, (ψ g) ^ 2 := Complex.ofReal_injective hre
    rw [hid]
    calc (Fintype.card G : ℝ) * ∑ g : G, (ψ g) ^ 2
        ≤ (Fintype.card G : ℝ) * ∑ _g : G, (1 : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun g _ ↦ by have h := hψ g; rw [abs_le] at h; nlinarith)
            (Nat.cast_nonneg _)
      _ = (Fintype.card G : ℝ) ^ 2 := by simp [sq]
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ ↦ (1 : ℝ)) (fun χ ↦ ‖fourierCoeff ψ χ‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hS_card] at hcs
  have hsqrt : Real.sqrt (∑ χ ∈ S, ‖fourierCoeff ψ χ‖ ^ 2) ≤ (Fintype.card G : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt ((sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans hparseval)
  rw [Nat.card_eq_fintype_card]
  calc ∑ χ ∈ S, ‖fourierCoeff ψ χ‖
      ≤ Real.sqrt (Fintype.card G - 1 : ℕ) * Real.sqrt (∑ χ ∈ S, ‖fourierCoeff ψ χ‖ ^ 2) := hcs
    _ ≤ Real.sqrt (Fintype.card G - 1 : ℕ) * (Fintype.card G : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)
    _ = (Fintype.card G : ℝ) * Real.sqrt (Fintype.card G - 1 : ℕ) := mul_comm _ _

private lemma mul_divByMonic_eq_of_dvd {a d : F2X} (hdm : d.Monic) (hdvd : d ∣ a) :
    d * (a /ₘ d) = a := by
  have h := modByMonic_add_div a d; rwa [(modByMonic_eq_zero_iff_dvd hdm).mpr hdvd, zero_add] at h

/-- Ramanujan sum over $(\mathbf{F}_2[x]/(s'))^\times$: for $s' \ne 0$ and $(u', s') = 1$,
$\sum_{u \in (\mathbf{F}_2[x]/(s'))^\times} e(u u' / s') = \mu(s')$. -/
lemma sum_units_addCharMod_mul_eq_moebius {s' u' : F2X} (hs' : s' ≠ 0)
    [Fintype (ModFin s')] [DecidableEq (ModFin s')] (hcop : IsCoprime u' s') :
    ∑ u : (ModFin s')ˣ, addCharMod s' ((u : ModFin s') * mkMod s' u') =
      (UniqueFactorizationMonoid.moebius s' : ℝ) := by
  classical
  let u₀ : (ModFin s')ˣ := (isUnit_mk_modFin_iff.mpr hcop).unit
  have hshift : ∑ u : (ModFin s')ˣ, addCharMod s' ((u : ModFin s') * (u₀ : ModFin s')) =
      ∑ u : (ModFin s')ˣ, addCharMod s' (u : ModFin s') :=
    Fintype.sum_equiv (Equiv.mulRight u₀) _ _ fun _ ↦ rfl
  change ∑ u : (ModFin s')ˣ, addCharMod s' ((u : ModFin s') * (u₀ : ModFin s')) = _
  rw [hshift]; have hquot : ∑ u : (ModFin s')ˣ, addCharMod s' (u : ModFin s') =
      ∑ x : ModFin s', (if IsUnit x then (1 : ℝ) else 0) * addCharMod s' x := by
    simp only [ite_mul, one_mul, zero_mul]; symm; rw [← sum_filter]; symm
    refine sum_bij (fun u _ ↦ (u : ModFin s')) (fun u _ ↦ mem_filter.mpr ⟨mem_univ _, u.isUnit⟩)
      (fun _ _ _ _ h ↦ Units.ext h)
      (fun x hx ↦ let ⟨u, hu⟩ := (mem_filter.mp hx).2; ⟨u, mem_univ _, hu⟩) (fun _ _ ↦ rfl)
  rw [hquot, ← Equiv.sum_comp (polyDegreeLtEquivQuotient hs')]
  have hterm (g : polyDegreeLt s'.natDegree) :
      (if IsUnit (polyDegreeLtEquivQuotient hs' g) then (1 : ℝ) else 0) *
        addCharMod s' (polyDegreeLtEquivQuotient hs' g) =
      (∑ d ∈ monicDivisors s',
          if d ∣ g.1 then (UniqueFactorizationMonoid.moebius d : ℝ) else 0) *
        addCharInf (fracToLaurentInf g.1 s') := by
    change (if IsUnit (mkMod s' g.1) then (1 : ℝ) else 0) * addCharMod s' (mkMod s' g.1) = _
    simp only [addCharMod_mk, isUnit_mk_modFin_iff]; congr 1
    set gcdG := EuclideanDomain.gcd g.1 s'
    have hgcd0 : gcdG ≠ 0 := fun h0 ↦ hs' (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
    have hsum_eq : ∑ d ∈ monicDivisors s',
          (if d ∣ g.1 then (UniqueFactorizationMonoid.moebius d : ℝ) else 0) =
        ((∑ d ∈ monicDivisors gcdG, UniqueFactorizationMonoid.moebius d : ℤ) : ℝ) := by
      rw [← sum_filter, Int.cast_sum]; refine sum_bij (fun d _ ↦ d)
        (fun d hd ↦ by
          obtain ⟨hd1, hdg⟩ := mem_filter.mp hd
          obtain ⟨_, hdm, hds⟩ := mem_monicDivisors_iff.mp hd1
          exact mem_monicDivisors_iff.mpr ⟨hgcd0, hdm, EuclideanDomain.dvd_gcd hdg hds⟩)
        (fun _ _ _ _ h ↦ h)
        (fun d hd ↦ let ⟨_, hdm, hdd⟩ := mem_monicDivisors_iff.mp hd; ⟨d, mem_filter.mpr
          ⟨mem_monicDivisors_iff.mpr ⟨hs', hdm, hdd.trans (EuclideanDomain.gcd_dvd_right _ _)⟩,
            hdd.trans (EuclideanDomain.gcd_dvd_left _ _)⟩, rfl⟩)
        (fun _ _ ↦ rfl)
    rw [hsum_eq, sum_moebius_dvd]
    have hcop_iff : IsCoprime g.1 s' ↔ gcdG = 1 := by
      refine ⟨fun hc ↦ eq_of_associated (associated_one_iff_isUnit.mpr
          (hc.isUnit_of_dvd' (EuclideanDomain.gcd_dvd_left g.1 s')
            (EuclideanDomain.gcd_dvd_right g.1 s'))), fun h1 ↦ ?_⟩
      have hbez := EuclideanDomain.gcd_eq_gcd_ab g.1 s'
      have h1' : EuclideanDomain.gcd g.1 s' = 1 := h1; rw [h1'] at hbez
      exact ⟨EuclideanDomain.gcdA g.1 s', EuclideanDomain.gcdB g.1 s',
        by linear_combination hbez.symm⟩
    by_cases hc : IsCoprime g.1 s'
    · rw [ite_eq_left hc, ite_eq_left (hcop_iff.mp hc)]; norm_num
    · rw [ite_eq_right hc, ite_eq_right (fun h1 ↦ hc (hcop_iff.mpr h1))]; norm_num
  simp_rw [hterm, sum_mul, ite_mul, zero_mul]; rw [sum_comm]
  have hd_sum (d : F2X) (hd : d ∈ monicDivisors s') :
      ∑ g : polyDegreeLt s'.natDegree,
        (if d ∣ g.1 then
          (UniqueFactorizationMonoid.moebius d : ℝ) * addCharInf (fracToLaurentInf g.1 s')
        else 0) =
      if d = s' then (UniqueFactorizationMonoid.moebius s' : ℝ) else 0 := by
    obtain ⟨_, hdm, q, hsq⟩ := mem_monicDivisors_iff.mp hd
    have hd0 : d ≠ 0 := hdm.ne_zero; have hq0 : q ≠ 0 := fun hq0 ↦ hs' (by rw [hsq, hq0, mul_zero])
    have hdeg_s : s'.natDegree = d.natDegree + q.natDegree := by rw [hsq, natDegree_mul hd0 hq0]
    rw [← sum_filter, ← mul_sum]
    have hfib : ∑ g ∈ univ.filter (fun g : polyDegreeLt s'.natDegree ↦ d ∣ g.1),
          addCharInf (fracToLaurentInf g.1 s') =
        ∑ r ∈ polyDegreeLt q.natDegree, addCharInf (fracToLaurentInf (1 * r) q) := by
      refine sum_bij (fun g _ ↦ g.1 /ₘ d)
        (fun g hg ↦ ?_) (fun g₁ hg₁ g₂ hg₂ heq ↦ ?_) (fun r hr ↦ ?_) (fun g hg ↦ ?_)
      · have hmul_eq := mul_divByMonic_eq_of_dvd hdm (mem_filter.mp hg).2
        rw [mem_polyDegreeLt]; rcases eq_or_ne (g.1 /ₘ d) 0 with h0 | hr0
        · rw [h0, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [degree_eq_natDegree hr0, Nat.cast_lt]
          have hdeg_g : g.1.natDegree < s'.natDegree := (mem_polyDegreeLt_iff_natDegree_lt
            (by rw [← hmul_eq]; exact mul_ne_zero hd0 hr0)).mp g.2
          rw [← hmul_eq, natDegree_mul hd0 hr0] at hdeg_g; omega
      · apply Subtype.ext; rw [← mul_divByMonic_eq_of_dvd hdm (mem_filter.mp hg₁).2,
          ← mul_divByMonic_eq_of_dvd hdm (mem_filter.mp hg₂).2, heq]
      · have hdr_mem : d * r ∈ polyDegreeLt s'.natDegree := by
          rw [mem_polyDegreeLt]; rcases eq_or_ne r 0 with rfl | hr0
          · rw [mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
          · rw [degree_eq_natDegree (mul_ne_zero hd0 hr0), Nat.cast_lt, natDegree_mul hd0 hr0,
              hdeg_s]; have := (mem_polyDegreeLt_iff_natDegree_lt hr0).mp hr; omega
        exact ⟨⟨d * r, hdr_mem⟩, mem_filter.mpr ⟨mem_univ _, dvd_mul_right d r⟩,
          mul_divByMonic_cancel_left r hdm⟩
      · have h1 := mul_divByMonic_eq_of_dvd hdm (mem_filter.mp hg).2
        calc addCharInf (fracToLaurentInf g.1 s')
            = addCharInf (fracToLaurentInf (d * (g.1 /ₘ d)) (d * q)) := by congr 2; exact h1.symm
          _ = addCharInf (fracToLaurentInf (g.1 /ₘ d) q) := by rw [fracToLaurentInf_mul_cancel hd0]
          _ = addCharInf (fracToLaurentInf (1 * (g.1 /ₘ d)) q) := by rw [one_mul]
    rw [hfib, sum_addCharInf_polyDegreeLt_mul_inv_eq hq0 1]; by_cases hds : d = s'
    · subst hds; have hq1 : q = 1 := mul_left_cancel₀ hd0 (by rw [← hsq, mul_one]); subst hq1; simp
    · have hndvd : ¬ q ∣ 1 := fun hq1 ↦ hds (by
        rw [hsq, isUnit_iff_eq_one.mp (isUnit_of_dvd_one hq1), mul_one])
      rw [ite_eq_right hndvd, ite_eq_right hds, mul_zero]
  rw [sum_congr rfl hd_sum, sum_ite_eq',
    ite_eq_left (mem_monicDivisors_iff.mpr ⟨hs', monic_of_ne_zero hs', dvd_rfl⟩)]

end RayClassFourier

/-! ### 3. Infinity-place unit sum and polynomiality of `rayLPoly` -/

section RayLSeries

lemma coeff_modByMonic_X_pow (p : F2X) (m j : ℕ) (hj : j < m) :
    (p %ₘ (X : F2X) ^ m).coeff j = p.coeff j := by
  have h := congrArg (fun q : F2X ↦ q.coeff j) (modByMonic_add_div p ((X : F2X) ^ m))
  rwa [coeff_add, coeff_X_pow_mul', ite_eq_right (by omega), add_zero] at h

lemma coeff_eq_of_mem_span_X_pow {a b : F2X} {m j : ℕ}
    (hab : a - b ∈ Ideal.span {(X : F2X) ^ m}) (hj : j < m) : a.coeff j = b.coeff j := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp hab
  have hc := congrArg (fun p : F2X ↦ p.coeff j) hq
  rw [coeff_sub, coeff_X_pow_mul', ite_eq_right (by omega), sub_eq_zero] at hc
  exact hc

/-- Canonical degree-`k` polynomial representative lifting the top $\ell + 1$ coefficients of a
residue class $v \in \mathbf{F}_2[x]/(x^{\ell+1})$. -/
noncomputable def liftRev (k ℓ : ℕ) (v : ModInf ℓ) : F2X :=
  ∑ i ∈ range (ℓ + 1), monomial (k - i) ((v.out %ₘ (X : F2X) ^ (ℓ + 1)).coeff i)

lemma liftRev_mem_polyDegreeLt (k ℓ : ℕ) (v : ModInf ℓ) :
    liftRev k ℓ v ∈ polyDegreeLt (k + 1) := by
  rw [liftRev]
  refine sum_induction _ (fun p ↦ p ∈ polyDegreeLt (k + 1))
    (fun _ _ ha hb ↦ add_mem_polyDegreeLt ha hb) (zero_mem_polyDegreeLt _) fun i _ ↦ ?_
  rw [mem_polyDegreeLt]; refine (degree_monomial_le _ _).trans_lt ?_
  have hlt : k - i < k + 1 := by omega
  exact_mod_cast hlt

lemma coeff_liftRev {k ℓ : ℕ} (hℓk : ℓ ≤ k) (v : ModInf ℓ) {j : ℕ} (hj : j ≤ k) :
    (liftRev k ℓ v).coeff j =
      if k - j ≤ ℓ then (v.out %ₘ (X : F2X) ^ (ℓ + 1)).coeff (k - j) else 0 := by
  rw [liftRev, finsetSum_coeff]; simp_rw [coeff_monomial, Finsupp.single_apply]
  by_cases hkj : k - j ≤ ℓ
  · rw [ite_eq_left hkj, sum_eq_single (k - j)
      (fun i hi hne ↦ ite_eq_right (by have := mem_range.mp hi; omega))
      (fun hnot ↦ absurd (mem_range.mpr (by omega)) hnot), ite_eq_left (by omega)]
  · rw [ite_eq_right hkj]; refine sum_eq_zero fun i hi ↦ ?_
    have hi' := mem_range.mp hi; exact ite_eq_right (by omega)

lemma addCharInf_polyToLaurentInf_mul_eq_liftRev {k ℓ : ℕ} (hℓk : ℓ ≤ k)
    {η' : LaurentSeries F2} (hℓη : truncDegInf k η' ≤ ℓ) {f : F2X} (hfdeg : f.natDegree = k)
    {v : ModInf ℓ} (hv : mkModInf ℓ f.reverse = v) :
    addCharInf (polyToLaurentInf f * η') = addCharInf (polyToLaurentInf (liftRev k ℓ v) * η') := by
  classical
  have hf_mem : f ∈ polyDegreeLt (k + 1) := by
    rw [mem_polyDegreeLt, degree_lt_iff_coeff_zero]; intro m hm
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [addCharInf_def, addCharInf_def, coeff_one_polyToLaurentInf_mul hf_mem η',
    coeff_one_polyToLaurentInf_mul (liftRev_mem_polyDegreeLt k ℓ v) η']
  congr 2; refine sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [coeff_liftRev hℓk v hjk]
  by_cases hkj : k - j ≤ ℓ
  · rw [ite_eq_left hkj]; congr 1
    have hmod_eq : mkModInf ℓ (v.out %ₘ (X : F2X) ^ (ℓ + 1)) = v :=
      (mk_modByMonic_eq _ _).trans (Quotient.out_eq' v)
    have hc := coeff_eq_of_mem_span_X_pow
      (Ideal.Quotient.eq.mp (hv.trans hmod_eq.symm)) (by omega : k - j < ℓ + 1)
    rw [← hc, coeff_reverse, revAt_le (by omega), hfdeg]; congr 1; omega
  · rw [ite_eq_right hkj]
    have hη_zero : η'.coeff ((j : ℤ) + 1) = 0 := by
      rcases eq_or_ne η' 0 with rfl | hη0
      · simp
      · unfold truncDegInf at hℓη; rw [ite_eq_right hη0, LaurentSeries.infDeg_def] at hℓη
        exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
    rw [hη_zero, mul_zero, zero_mul]

private noncomputable def modInfUnitOfTuple (ℓ : ℕ) (w : Fin ℓ → F2) : (ModInf ℓ)ˣ := by
  let p : F2X := 1 + ∑ i : Fin ℓ, C (w i) * X ^ (i.1 + 1)
  have hp_unit : IsUnit (mkModInf ℓ p) := by
    rw [isUnit_mk_modFin_iff]; refine (IsCoprime.pow_right_iff (Nat.succ_pos ℓ)).mpr
      ((irreducible_X (R := F2)).coprime_iff_not_dvd.mpr fun hdvd ↦ ?_).symm
    have hc0 : p.coeff 0 = 0 := X_dvd_iff.mp hdvd
    simp [p] at hc0
  exact hp_unit.unit

private lemma modInfUnitOfTuple_bijective (ℓ : ℕ) : Function.Bijective (modInfUnitOfTuple ℓ) := by
  classical
  let _ : Fintype (ModInf ℓ) := fintypeModFin (pow_ne_zero (ℓ + 1) X_ne_zero)
  have hinj : Function.Injective (modInfUnitOfTuple ℓ) := by
    intro w₁ w₂ h
    have hmk : (modInfUnitOfTuple ℓ w₁ : ModInf ℓ) = (modInfUnitOfTuple ℓ w₂ : ModInf ℓ) :=
      congrArg Units.val h
    dsimp only [modInfUnitOfTuple] at hmk; simp only [IsUnit.unit_spec] at hmk
    rw [Ideal.Quotient.eq] at hmk; funext ⟨i, hi_lt⟩
    have hi := coeff_eq_of_mem_span_X_pow hmk (by omega : i + 1 < ℓ + 1)
    simp only [coeff_add, coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add,
      finsetSum_coeff, coeff_C_mul_X_pow] at hi
    have hsum (w : Fin ℓ → F2) :
        ∑ j : Fin ℓ, (if i + 1 = j.1 + 1 then w j else 0) = w ⟨i, hi_lt⟩ := by
      rw [sum_eq_single ⟨i, hi_lt⟩
        (fun j _ hj ↦ ite_eq_right fun h' : i + 1 = j.1 + 1 ↦ hj (Fin.ext (Nat.succ.inj h').symm))
        (fun hnot ↦ absurd (mem_univ _) hnot), ite_eq_left rfl]
    rwa [hsum, hsum] at hi
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, ?_⟩
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← Nat.card_eq_fintype_card,
    natCard_modInf_units]

private lemma coeff_one_C_mul_X_pow_laurent (m : ℕ) (c : F2) (η' : LaurentSeries F2) :
    (polyToLaurentInf (C c * X ^ m) * η').coeff 1 = c * η'.coeff ((m : ℤ) + 1) := by
  have hmem : C c * X ^ m ∈ polyDegreeLt (m + 1) := by
    rw [mem_polyDegreeLt]
    exact (degree_C_mul_X_pow_le m c).trans_lt (by exact_mod_cast Nat.lt_succ_self m)
  rw [coeff_one_polyToLaurentInf_mul hmem η', sum_eq_single m
    (fun j _ hjm ↦ by simp [hjm])
    (fun hnot ↦ absurd (mem_range.mpr (Nat.lt_succ_self m)) hnot)]
  simp

private lemma out_modByMonic_modInfUnitOfTuple (ℓ : ℕ) (w : Fin ℓ → F2) :
    ((modInfUnitOfTuple ℓ w : ModInf ℓ).out %ₘ (X : F2X) ^ (ℓ + 1)) =
      1 + ∑ i : Fin ℓ, C (w i) * X ^ (i.1 + 1) := by
  let p : F2X := 1 + ∑ i : Fin ℓ, C (w i) * X ^ (i.1 + 1)
  have hm : ((X : F2X) ^ (ℓ + 1)).Monic := monic_X_pow _
  have hdvd : (X : F2X) ^ (ℓ + 1) ∣ (modInfUnitOfTuple ℓ w : ModInf ℓ).out - p := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]; exact Ideal.Quotient.mk_out _
  have hdeg : p.degree < ((X : F2X) ^ (ℓ + 1)).degree := by
    rw [degree_X_pow]; refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_one]; exact_mod_cast Nat.succ_pos ℓ
    · refine (degree_sum_le _ _).trans_lt (Finset.sup_lt_iff (WithBot.bot_lt_coe _) |>.mpr ?_)
      intro i _; refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
      have hi : i.1 + 1 < ℓ + 1 := by omega
      exact_mod_cast hi
  exact (modByMonic_eq_of_dvd_sub hm hdvd).trans ((modByMonic_eq_self_iff hm).mpr hdeg)

private lemma coeff_one_liftRev_modInfUnitOfTuple {k ℓ : ℕ} (hℓk : ℓ ≤ k)
    (w : Fin ℓ → F2) (η' : LaurentSeries F2) :
    (polyToLaurentInf (liftRev k ℓ (modInfUnitOfTuple ℓ w : ModInf ℓ)) * η').coeff 1 =
      η'.coeff ((k : ℤ) + 1) + ∑ i : Fin ℓ, w i * η'.coeff (((k - (i.1 + 1) : ℕ) : ℤ) + 1) := by
  have hout := out_modByMonic_modInfUnitOfTuple ℓ w
  have hlift_eq : liftRev k ℓ (modInfUnitOfTuple ℓ w : ModInf ℓ) =
      C 1 * X ^ k + ∑ i : Fin ℓ, C (w i) * X ^ (k - (i.1 + 1)) := by
    ext j; rw [map_one, one_mul, coeff_add, coeff_X_pow, finsetSum_coeff]
    simp_rw [coeff_C_mul_X_pow]
    by_cases hjk : j ≤ k
    · rw [coeff_liftRev hℓk _ hjk, hout]
      by_cases hkj : k - j ≤ ℓ
      · rw [ite_eq_left hkj]; rcases eq_or_ne j k with rfl | hne
        · simp only [Nat.sub_self, coeff_add, coeff_one, ↓reduceIte, finsetSum_coeff,
            coeff_C_mul_X_pow]
          congr 1; rw [sum_eq_zero fun x _ ↦ ite_eq_right (by omega),
            sum_eq_zero fun x _ ↦ ite_eq_right (by have := x.isLt; omega)]
        · rw [ite_eq_right hne, zero_add]
          let i₀ : Fin ℓ := ⟨k - j - 1, by omega⟩; have hi₀ : i₀.1 = k - j - 1 := rfl
          have hp_coeff : (1 + ∑ i : Fin ℓ, C (w i) * X ^ (i.1 + 1)).coeff (k - j) = w i₀ := by
            simp only [coeff_add, coeff_one, show k - j ≠ 0 by omega, ↓reduceIte, zero_add,
              finsetSum_coeff, coeff_C_mul_X_pow]
            rw [sum_eq_single i₀ (fun i _ hi ↦ ite_eq_right (fun h' ↦ by
                have := i.isLt; exact hi (Fin.ext (by omega))))
              (fun hnot ↦ absurd (mem_univ i₀) hnot), ite_eq_left (by omega)]
          rw [hp_coeff, sum_eq_single i₀ (fun i _ hi ↦ ite_eq_right (fun h' ↦ by
              have := i.isLt; exact hi (Fin.ext (by omega))))
            (fun hnot ↦ absurd (mem_univ i₀) hnot), ite_eq_left (by omega)]
      · rw [ite_eq_right hkj, ite_eq_right (by omega), zero_add]
        symm; exact sum_eq_zero fun i _ ↦ ite_eq_right (by omega)
    · have hlt_deg : (liftRev k ℓ (modInfUnitOfTuple ℓ w : ModInf ℓ)).degree < (j : WithBot ℕ) :=
        (mem_polyDegreeLt.mp (liftRev_mem_polyDegreeLt k ℓ _)).trans_le
          (by exact_mod_cast (by omega : k + 1 ≤ j))
      rw [coeff_eq_zero_of_degree_lt hlt_deg, ite_eq_right (by omega), zero_add]
      symm; exact sum_eq_zero fun i _ ↦ ite_eq_right (by omega)
  have hsum_coeff :
      (∑ i : Fin ℓ, polyToLaurentInf (C (w i) * X ^ (k - (i.1 + 1))) * η').coeff 1 =
        ∑ i : Fin ℓ, (polyToLaurentInf (C (w i) * X ^ (k - (i.1 + 1))) * η').coeff 1 := by
    induction (univ : Finset (Fin ℓ)) using Finset.induction with
    | empty => simp | insert a s ha ih => simp only [sum_insert ha, HahnSeries.coeff_add, ih]
  rw [hlift_eq, map_add, map_sum, add_mul, sum_mul, HahnSeries.coeff_add, hsum_coeff,
    coeff_one_C_mul_X_pow_laurent, one_mul]
  congr 1; exact sum_congr rfl fun i _ ↦ coeff_one_C_mul_X_pow_laurent _ _ _

lemma zmod2_cases (x : F2) : x = 0 ∨ x = 1 := by revert x; decide

private lemma zmod2_add_one_add_one (x : F2) : x + 1 + 1 = x := by revert x; decide

lemma sum_units_addCharInf_liftRev_eq_cTail {k ℓ : ℕ} (hℓk : ℓ ≤ k)
    [Fintype (ModInf ℓ)] [DecidableEq (ModInf ℓ)]
    {η' : LaurentSeries F2} (hη'_torus : η' ∈ torusInf) (hℓη : truncDegInf k η' ≤ ℓ) :
    ∑ v : (ModInf ℓ)ˣ, addCharInf (polyToLaurentInf (liftRev k ℓ (v : ModInf ℓ)) * η') =
      (2 : ℝ) ^ ℓ * cTail k η' := by
  classical
  rw [← Equiv.sum_comp (Equiv.ofBijective _ (modInfUnitOfTuple_bijective ℓ))]
  simp only [Equiv.ofBijective_apply, addCharInf_def, coeff_one_liftRev_modInfUnitOfTuple hℓk]
  set a₀ : F2 := η'.coeff ((k : ℤ) + 1)
  set b : Fin ℓ → F2 := fun i ↦ η'.coeff (((k - (i.1 + 1) : ℕ) : ℤ) + 1)
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hord_of_ne (hη0 : η' ≠ 0) :
      η'.coeff η'.order ≠ 0 ∧ ∀ m : ℤ, η'.coeff m ≠ 0 → η'.order ≤ m :=
    ⟨by rw [← HahnSeries.leadingCoeff_eq]; exact HahnSeries.leadingCoeff_ne_zero.mpr hη0,
      fun m hm ↦ HahnSeries.order_le_of_coeff_ne_zero hm⟩
  by_cases hb0 : ∀ i : Fin ℓ, b i = 0
  · rw [show ∑ w : Fin ℓ → F2, (if a₀ + ∑ i : Fin ℓ, w i * b i = 0 then (1 : ℝ) else -1) =
        (2 : ℝ) ^ ℓ * (if a₀ = 0 then 1 else -1) by
      simp [hb0, sum_const, ZMod.card, Fintype.card_fin]]
    congr 1; have hcoeff_lt : ∀ m : ℤ, m < (k : ℤ) + 1 → η'.coeff m = 0 := by
      intro m hm; rcases eq_or_ne η' 0 with rfl | hη0
      · simp
      · by_cases hm_low : m < η'.order
        · exact HahnSeries.coeff_eq_zero_of_lt_order hm_low
        · have hord_pos : 1 ≤ η'.order := by
            have hlt1 := mem_torusInf_iff_infNorm_lt_one.mp hη'_torus
            rw [LaurentSeries.infNorm_of_ne_zero 2 hη0, LaurentSeries.infDeg_def,
              ← zpow_zero (2 : ℝ), zpow_lt_zpow_iff_right₀ h2] at hlt1; omega
          unfold truncDegInf at hℓη; rw [ite_eq_right hη0, LaurentSeries.infDeg_def] at hℓη
          let i₀ : Fin ℓ := ⟨(k - m.toNat), by omega⟩
          have hi₀_eq : (((k - (i₀.1 + 1) : ℕ) : ℤ) + 1) = m := by
            have hm_nat : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
            dsimp [i₀]; omega
          have hbi := hb0 i₀; dsimp [b] at hbi; rwa [hi₀_eq] at hbi
    by_cases ha₀ : a₀ = 0
    · rw [ite_eq_left ha₀, cTail_def]
      have hlt : LaurentSeries.infNorm 2 η' < (2 : ℝ) ^ (-((k : ℤ) + 1)) := by
        rcases eq_or_ne η' 0 with rfl | hη0
        · rw [LaurentSeries.infNorm_zero]; exact zpow_pos (by norm_num) _
        · rw [LaurentSeries.infNorm_of_ne_zero 2 hη0, LaurentSeries.infDeg_def,
            zpow_lt_zpow_iff_right₀ h2]
          by_contra hle; obtain ⟨hord_ne, _⟩ := hord_of_ne hη0
          rcases lt_or_eq_of_le (by omega : η'.order ≤ (k : ℤ) + 1) with hlt' | heq'
          · exact hord_ne (hcoeff_lt _ hlt')
          · apply hord_ne; rw [heq']; exact ha₀
      rw [ite_eq_left hlt]
    · rw [ite_eq_right ha₀, cTail_def]
      have hη0 : η' ≠ 0 := fun h0 ↦ ha₀ (by simp [a₀, h0])
      have hord_eq : η'.order = (k : ℤ) + 1 := le_antisymm ((hord_of_ne hη0).2 _ ha₀) (by
        by_contra hlt'; exact (hord_of_ne hη0).1 (hcoeff_lt _ (not_le.mp hlt')))
      have heq_norm : LaurentSeries.infNorm 2 η' = (2 : ℝ) ^ (-((k : ℤ) + 1)) := by
        rw [LaurentSeries.infNorm_of_ne_zero 2 hη0, LaurentSeries.infDeg_def, hord_eq]
      rw [ite_eq_right (not_lt.mpr heq_norm.ge), ite_eq_left heq_norm]
  · push Not at hb0; obtain ⟨i₀, hbi₀⟩ := hb0
    have hbi₀_one : b i₀ = 1 := (zmod2_cases (b i₀)).resolve_left hbi₀
    let flip : (Fin ℓ → F2) ≃ (Fin ℓ → F2) :=
      { toFun := fun w ↦ Function.update w i₀ (w i₀ + 1)
        invFun := fun w ↦ Function.update w i₀ (w i₀ + 1)
        left_inv := fun w ↦ by
          ext j; by_cases hj : j = i₀ <;> simp [hj, zmod2_add_one_add_one]
        right_inv := fun w ↦ by
          ext j; by_cases hj : j = i₀ <;> simp [hj, zmod2_add_one_add_one] }
    have hflip_sum (w : Fin ℓ → F2) :
        (if a₀ + ∑ i : Fin ℓ, w i * b i = 0 then (1 : ℝ) else -1) +
          (if a₀ + ∑ i : Fin ℓ, flip w i * b i = 0 then (1 : ℝ) else -1) = 0 := by
      have hdiff : ∑ i : Fin ℓ, flip w i * b i = (∑ i : Fin ℓ, w i * b i) + 1 := by
        calc ∑ i : Fin ℓ, flip w i * b i
            = flip w i₀ * b i₀ + ∑ i ∈ univ.erase i₀, flip w i * b i :=
              (add_sum_erase _ _ (mem_univ i₀)).symm
          _ = (w i₀ + 1) * b i₀ + ∑ i ∈ univ.erase i₀, w i * b i := by
              congr 1; · dsimp only [flip]; simp
              · refine sum_congr rfl fun i hi ↦ ?_
                have hne : i ≠ i₀ := (mem_erase.mp hi).1; dsimp only [flip]; simp [hne]
          _ = (w i₀ * b i₀ + ∑ i ∈ univ.erase i₀, w i * b i) + 1 := by rw [hbi₀_one]; ring
          _ = (∑ i : Fin ℓ, w i * b i) + 1 := by
              congr 1; exact add_sum_erase univ (fun i : Fin ℓ ↦ w i * b i) (mem_univ i₀)
      rw [hdiff, ← add_assoc]; rcases zmod2_cases (a₀ + ∑ i : Fin ℓ, w i * b i) with h0 | h1
      · rw [h0, ite_eq_left rfl, ite_eq_right (by decide : (0 : F2) + 1 ≠ 0)]; norm_num
      · rw [h1, ite_eq_right (by decide : (1 : F2) ≠ 0), ite_eq_left (by decide : (1 : F2) + 1 = 0)]
        norm_num
    have hsum_zero :
        ∑ w : Fin ℓ → F2, (if a₀ + ∑ i : Fin ℓ, w i * b i = 0 then (1 : ℝ) else -1) = 0 := by
      have h2s : (2 : ℝ) *
          ∑ w : Fin ℓ → F2, (if a₀ + ∑ i : Fin ℓ, w i * b i = 0 then (1 : ℝ) else -1) = 0 := by
        rw [two_mul]; conv_lhs => arg 2; rw [← Equiv.sum_comp flip]
        rw [← sum_add_distrib]; exact sum_eq_zero fun w _ ↦ hflip_sum w
      exact (mul_eq_zero.mp h2s).resolve_left (by norm_num)
    rw [hsum_zero]; have hη0 : η' ≠ 0 := fun h0 ↦ hbi₀ (by simp [b, h0])
    have hord_le : η'.order ≤ ((k - (i₀.1 + 1) : ℕ) : ℤ) + 1 := (hord_of_ne hη0).2 _ hbi₀
    have hgt_norm : (2 : ℝ) ^ (-((k : ℤ) + 1)) < LaurentSeries.infNorm 2 η' := by
      rw [LaurentSeries.infNorm_of_ne_zero 2 hη0, LaurentSeries.infDeg_def,
        zpow_lt_zpow_iff_right₀ h2]; omega
    rw [cTail_def, ite_eq_right (not_lt.mpr hgt_norm.le),
      ite_eq_right (ne_of_gt hgt_norm), mul_zero]

/-- The ray-class Dirichlet character weight $w_\chi(f) = \chi([f])$ for $(f, s) = 1$, and $0$
otherwise. -/
noncomputable def rayWeight (s : F2X) (ℓ : ℕ) (χ : RayGroup s ℓ →* ℂˣ) (f : F2X) : ℂ := by
  classical exact if h : f ≠ 0 ∧ IsCoprime f s then ((χ (rayClassOf s ℓ f h.1 h.2) : ℂˣ) : ℂ) else 0

lemma rayWeight_of_coprime {s : F2X} {ℓ : ℕ} (χ : RayGroup s ℓ →* ℂˣ) {f : F2X}
    (hf : f ≠ 0) (hcop : IsCoprime f s) :
    rayWeight s ℓ χ f = ((χ (rayClassOf s ℓ f hf hcop) : ℂˣ) : ℂ) := by
  classical
  change (if h : f ≠ 0 ∧ IsCoprime f s then ((χ (rayClassOf s ℓ f h.1 h.2) : ℂˣ) : ℂ) else 0) = _
  rw [dite_eq_left ⟨hf, hcop⟩]

lemma rayWeight_of_not {s : F2X} {ℓ : ℕ} (χ : RayGroup s ℓ →* ℂˣ) {f : F2X}
    (hn : ¬ (f ≠ 0 ∧ IsCoprime f s)) : rayWeight s ℓ χ f = 0 := by
  classical
  change (if h : f ≠ 0 ∧ IsCoprime f s then ((χ (rayClassOf s ℓ f h.1 h.2) : ℂˣ) : ℂ) else 0) = _
  rw [dite_eq_right hn]

lemma rayWeight_one (s : F2X) (ℓ : ℕ) (χ : RayGroup s ℓ →* ℂˣ) : rayWeight s ℓ χ 1 = 1 := by
  rw [rayWeight_of_coprime χ one_ne_zero isCoprime_one_left, rayClassOf_one, map_one, Units.val_one]

lemma rayWeight_mul (s : F2X) (ℓ : ℕ) (χ : RayGroup s ℓ →* ℂˣ) (f g : F2X) :
    rayWeight s ℓ χ (f * g) = rayWeight s ℓ χ f * rayWeight s ℓ χ g := by
  by_cases hf : f ≠ 0 ∧ IsCoprime f s
  · by_cases hg : g ≠ 0 ∧ IsCoprime g s
    · rw [rayWeight_of_coprime χ (mul_ne_zero hf.1 hg.1) (hf.2.mul_left hg.2),
        rayWeight_of_coprime χ hf.1 hf.2, rayWeight_of_coprime χ hg.1 hg.2,
        rayClassOf_mul hf.1 hg.1 hf.2 hg.2, map_mul, Units.val_mul]
    · have hfg : ¬ (f * g ≠ 0 ∧ IsCoprime (f * g) s) := fun h ↦
        hg ⟨right_ne_zero_of_mul h.1, h.2.of_mul_left_right⟩
      rw [rayWeight_of_not χ hfg, rayWeight_of_not χ hg, mul_zero]
  · have hfg : ¬ (f * g ≠ 0 ∧ IsCoprime (f * g) s) := fun h ↦
      hf ⟨left_ne_zero_of_mul h.1, h.2.of_mul_left_left⟩
    rw [rayWeight_of_not χ hfg, rayWeight_of_not χ hf, zero_mul]

lemma traceSum_sub_deg_k (w : F2X → ℂ) (k : ℕ) :
    ZMod.monicTraceSum (p := 2) w k -
      ∑ f ∈ (polyDegreeLt (k + 1)).filter (fun f ↦ f.natDegree = k),
        (vonMangoldtDeg f : ℂ) * w f =
    ∑ q ∈ (ZMod.monicIrredsLe (p := 2) k).filter (fun q ↦ q.natDegree ∣ k ∧ q.natDegree ≤ k / 2),
      (q.natDegree : ℂ) * (w q) ^ (k / q.natDegree) := by
  classical
  have hdeg_sum :
      ∑ f ∈ (polyDegreeLt (k + 1)).filter (fun f ↦ f.natDegree = k), (vonMangoldtDeg f : ℂ) * w f =
      ∑ q ∈ (ZMod.monicIrredsLe (p := 2) k).filter (fun q ↦ q.natDegree = k),
        (q.natDegree : ℂ) * (w q) ^ (k / q.natDegree) := by
    symm; refine sum_bij_ne_zero (fun q _ _ ↦ q)
      (fun q hq _ ↦ by
        obtain ⟨hq1, hq2⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨(mem_polyDegreeLt_iff_natDegree_lt
          (ZMod.mem_monicIrredsLe.mp hq1).2.1.ne_zero).mpr (by omega), hq2⟩)
      (fun _ _ _ _ _ _ h ↦ h)
      (fun f hf hne ↦ by
        obtain ⟨_, hfd⟩ := mem_filter.mp hf
        have hfirr : Irreducible f := by
          by_contra hni; rw [vonMangoldtDeg_of_not_irreducible hni, Nat.cast_zero, zero_mul] at hne
          exact hne rfl
        have hk_pos : 0 < k := hfd ▸ hfirr.natDegree_pos
        have hwf0 : w f ≠ 0 := fun h0 ↦ hne (by simp [h0])
        exact ⟨f, mem_filter.mpr
          ⟨ZMod.mem_monicIrredsLe.mpr ⟨monic_of_ne_zero hfirr.ne_zero, hfirr, hfd.le⟩, hfd⟩,
          by simp [hfd, hk_pos.ne', hwf0], rfl⟩)
      (fun q hq _ ↦ by
        obtain ⟨hq1, hq2⟩ := mem_filter.mp hq; obtain ⟨_, hqi, _⟩ := ZMod.mem_monicIrredsLe.mp hq1
        have hk_pos : 0 < k := hq2 ▸ hqi.natDegree_pos
        rw [hq2, Nat.div_self hk_pos, pow_one, vonMangoldtDeg_of_irreducible hqi, hq2])
  rw [ZMod.monicTraceSum_def, hdeg_sum,
    sum_filter (s := ZMod.monicIrredsLe (p := 2) k) (p := fun q ↦ q.natDegree = k),
    ← sum_sub_distrib]
  have hterm_eq (q : F2X) (hq : q ∈ ZMod.monicIrredsLe (p := 2) k) :
      (if q.natDegree ∣ k then (q.natDegree : ℂ) * (w q) ^ (k / q.natDegree) else 0) -
        (if q.natDegree = k then (q.natDegree : ℂ) * (w q) ^ (k / q.natDegree) else 0) =
      if q.natDegree ∣ k ∧ q.natDegree ≤ k / 2 then
        (q.natDegree : ℂ) * (w q) ^ (k / q.natDegree) else 0 := by
    obtain ⟨_, hqi, hqle⟩ := ZMod.mem_monicIrredsLe.mp hq
    by_cases hqd : q.natDegree ∣ k
    · rcases eq_or_lt_of_le hqle with rfl | hqlt
      · have hnot_le : ¬ q.natDegree ≤ q.natDegree / 2 := by
          have := Nat.div_lt_self hqi.natDegree_pos (by norm_num : 1 < 2); omega
        rw [ite_eq_left dvd_rfl, ite_eq_left rfl, sub_self, ite_eq_right (fun h ↦ hnot_le h.2)]
      · obtain ⟨e, he⟩ := hqd
        have he2 : 2 ≤ e := by rcases e with _ | _ | e <;> simp_all
        have hhalf : q.natDegree ≤ k / 2 := by
          rw [he, mul_comm]; exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (by nlinarith)
        rw [ite_eq_left ⟨e, he⟩, ite_eq_right hqlt.ne, sub_zero, ite_eq_left ⟨⟨e, he⟩, hhalf⟩]
    · have hne : q.natDegree ≠ k := fun heq ↦ hqd (heq ▸ dvd_rfl)
      rw [ite_eq_right hqd, ite_eq_right hne, sub_zero, ite_eq_right (fun h ↦ hqd h.1)]
  rw [sum_congr rfl hterm_eq, ← sum_filter]

lemma norm_monicTraceSum_sub_vonMangoldt_le (w : F2X → ℂ) (hw : ∀ q : F2X, ‖w q‖ ≤ 1)
    (k : ℕ) :
    ‖ZMod.monicTraceSum (p := 2) w k -
      ∑ f ∈ (polyDegreeLt (k + 1)).filter (fun f ↦ f.natDegree = k),
        (vonMangoldtDeg f : ℂ) * w f‖ ≤ (k : ℝ) * (2 : ℝ) ^ (k / 2) := by
  classical
  rw [traceSum_sub_deg_k]
  calc ‖∑ q ∈ (ZMod.monicIrredsLe (p := 2) k).filter
          (fun q ↦ q.natDegree ∣ k ∧ q.natDegree ≤ k / 2),
        (q.natDegree : ℂ) * (w q) ^ (k / q.natDegree)‖
      ≤ ∑ q ∈ (ZMod.monicIrredsLe (p := 2) k).filter
            (fun q ↦ q.natDegree ∣ k ∧ q.natDegree ≤ k / 2),
          ‖(q.natDegree : ℂ) * (w q) ^ (k / q.natDegree)‖ := norm_sum_le _ _
    _ ≤ ∑ q ∈ ZMod.monicIrredsLe (p := 2) (k / 2), (q.natDegree : ℝ) := by
        refine (sum_le_sum_of_subset_of_nonneg (fun q hq ↦ by
            obtain ⟨hq1, _, hq2⟩ := mem_filter.mp hq
            obtain ⟨hqm, hqi, _⟩ := ZMod.mem_monicIrredsLe.mp hq1
            exact ZMod.mem_monicIrredsLe.mpr ⟨hqm, hqi, hq2⟩)
          (fun _ _ _ ↦ Nat.cast_nonneg _)).trans' (sum_le_sum fun q _ ↦ ?_)
        rw [norm_mul, Complex.norm_natCast, norm_pow]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _) (pow_le_one₀ (norm_nonneg _) (hw q))
    _ ≤ ∑ d ∈ Icc 1 (k / 2), (d : ℝ) * (2 : ℝ) ^ d := by
        have hpart : ZMod.monicIrredsLe (p := 2) (k / 2) ⊆
            (Icc 1 (k / 2)).biUnion (ZMod.monicPolys (p := 2)) := by
          intro q hq; obtain ⟨hqm, hqi, hqle⟩ := ZMod.mem_monicIrredsLe.mp hq
          exact mem_biUnion.mpr
            ⟨q.natDegree, mem_Icc.mpr ⟨hqi.natDegree_pos, hqle⟩, ZMod.mem_monicPolys.mpr ⟨hqm, rfl⟩⟩
        calc ∑ q ∈ ZMod.monicIrredsLe (p := 2) (k / 2), (q.natDegree : ℝ)
            ≤ ∑ q ∈ (Icc 1 (k / 2)).biUnion (ZMod.monicPolys (p := 2)), (q.natDegree : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hpart (fun _ _ _ ↦ Nat.cast_nonneg _)
          _ = ∑ d ∈ Icc 1 (k / 2), ∑ q ∈ ZMod.monicPolys (p := 2) d, (q.natDegree : ℝ) :=
              sum_biUnion fun d₁ _ d₂ _ hne ↦ disjoint_left.mpr fun q hq1 hq2 ↦
                hne ((ZMod.mem_monicPolys.mp hq1).2.symm.trans (ZMod.mem_monicPolys.mp hq2).2)
          _ = ∑ d ∈ Icc 1 (k / 2), (d : ℝ) * (2 : ℝ) ^ d := by
              refine sum_congr rfl fun d _ ↦ ?_
              have hterm : ∑ q ∈ ZMod.monicPolys (p := 2) d, (q.natDegree : ℝ) =
                  ∑ _q ∈ ZMod.monicPolys (p := 2) d, (d : ℝ) :=
                sum_congr rfl fun q hq ↦ by rw [(ZMod.mem_monicPolys.mp hq).2]
              rw [hterm, sum_const, ZMod.card_monicPolys, nsmul_eq_mul, mul_comm]; push_cast; rfl
    _ ≤ (k : ℝ) * (2 : ℝ) ^ (k / 2) := by
        set m := k / 2; rcases eq_or_ne m 0 with hm0 | hm0
        · simp [hm0]
        · calc ∑ d ∈ Icc 1 m, (d : ℝ) * (2 : ℝ) ^ d
              ≤ ∑ d ∈ Icc 1 m, (m : ℝ) * (2 : ℝ) ^ d := sum_le_sum fun d hd ↦
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Icc.mp hd).2) (by positivity)
            _ ≤ (m : ℝ) * ∑ d ∈ range (m + 1), (2 : ℝ) ^ d := by
                rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
                  (fun d hd ↦ mem_range.mpr (by have := (mem_Icc.mp hd).2; omega))
                  (fun _ _ _ ↦ by positivity)) (Nat.cast_nonneg _)
            _ = (m : ℝ) * ((2 : ℝ) ^ (m + 1) - 1) := by rw [sum_two_pow_range]
            _ ≤ (2 * m : ℕ) * (2 : ℝ) ^ m := by
                rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ]
                nlinarith [pow_nonneg (zero_le_two : (0 : ℝ) ≤ 2) m]
            _ ≤ (k : ℝ) * (2 : ℝ) ^ m :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (by positivity)

lemma reverse_add_of_degree_lt {a b : F2X} (hb : b.degree < a.degree) :
    (a + b).reverse = a.reverse + (X : F2X) ^ (a.natDegree - b.natDegree) * b.reverse := by
  have ha0 : a ≠ 0 := by rintro rfl; simp at hb
  have had : (a + b).natDegree = a.natDegree := natDegree_add_eq_left_of_degree_lt hb
  rcases eq_or_ne b 0 with rfl | hb0
  · simp
  · have hb' : b.degree < a.natDegree := by rwa [degree_eq_natDegree ha0] at hb
    have hba : b.natDegree < a.natDegree := (natDegree_lt_iff_degree_lt hb0).mpr hb'
    ext i; rw [coeff_add, coeff_X_pow_mul']; by_cases hi : i ≤ a.natDegree
    · rw [coeff_reverse, revAt_le (had ▸ hi), had, coeff_add, coeff_reverse, revAt_le hi]; congr 1
      by_cases hsub : a.natDegree - b.natDegree ≤ i
      · rw [ite_eq_left hsub, coeff_reverse, revAt_le (by omega)]; congr 1; omega
      · rw [ite_eq_right hsub, coeff_eq_zero_of_natDegree_lt (by omega)]
    · rw [coeff_eq_zero_of_natDegree_lt ((reverse_natDegree_le _).trans_lt (by omega)),
        coeff_eq_zero_of_natDegree_lt ((reverse_natDegree_le _).trans_lt (by omega)),
        ite_eq_left (by omega),
        coeff_eq_zero_of_natDegree_lt ((reverse_natDegree_le _).trans_lt (by omega)), add_zero]

private lemma coeff_monicLSeries_rayWeight_eq_zero {s : F2X} (hs : s ≠ 0) (ℓ : ℕ)
    {χ : RayGroup s ℓ →* ℂˣ} (hχ : χ ≠ 1) {n : ℕ} (hn : s.natDegree + ℓ ≤ n) :
    PowerSeries.coeff n (ZMod.monicLSeries (p := 2) (rayWeight s ℓ χ)) = 0 := by
  classical
  let _ : Fintype (ModFin s) := fintypeModFin hs
  let _ : Fintype (ModInf ℓ) := fintypeModFin (pow_ne_zero (ℓ + 1) X_ne_zero)
  rw [ZMod.coeff_monicLSeries]; have hsm : s.Monic := monic_of_ne_zero hs
  let u_s : (ModInf ℓ)ˣ := (isUnit_mk_modInf_reverse hs ℓ).unit
  let m := n - (s.natDegree + ℓ)
  let Φ : polyDegreeLt m × (ModFin s)ˣ × (ModInf ℓ)ˣ → F2X := fun ⟨q, a, v⟩ ↦
    s * (liftRev (n - s.natDegree) ℓ (u_s⁻¹ * v : (ModInf ℓ)ˣ) + q.1) + ((a : ModFin s).out %ₘ s)
  have hrem_lt_of {Q : F2X} (hQm : Q.Monic) (a : (ModFin s)ˣ) :
      ((a : ModFin s).out %ₘ s).degree < (s * Q).degree := by
    refine (degree_modByMonic_lt _ hsm).trans_le ?_
    rw [degree_mul, degree_eq_natDegree hs, degree_eq_natDegree hQm.ne_zero]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hmodInf_rem_zero (a : (ModFin s)ˣ) :
      mkModInf ℓ ((X : F2X) ^ (n - ((a : ModFin s).out %ₘ s).natDegree) *
        ((a : ModFin s).out %ₘ s).reverse) = 0 := by
    rcases eq_or_ne ((a : ModFin s).out %ₘ s) 0 with hr0 | hr0
    · simp [hr0]
    · rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine dvd_mul_of_dvd_left (pow_dvd_pow _ ?_) _
      have hrn : ((a : ModFin s).out %ₘ s).natDegree < s.natDegree :=
        (natDegree_lt_iff_degree_lt hr0).mpr
          ((degree_eq_natDegree hsm.ne_zero) ▸ degree_modByMonic_lt _ hsm)
      omega
  have hlift_monic (w : (ModInf ℓ)ˣ) :
      (liftRev (n - s.natDegree) ℓ (w : ModInf ℓ)).Monic ∧
        (liftRev (n - s.natDegree) ℓ (w : ModInf ℓ)).natDegree = n - s.natDegree := by
    have hc0 : ((w : ModInf ℓ).out %ₘ (X : F2X) ^ (ℓ + 1)).coeff 0 = 1 := by
      have hmk := (mk_modByMonic_eq ((X : F2X) ^ (ℓ + 1)) (w : ModInf ℓ).out).trans
        (Quotient.out_eq' _)
      have hcop := isUnit_mk_modFin_iff.mp (hmk ▸ w.isUnit)
      have hz0 : ((w : ModInf ℓ).out %ₘ (X : F2X) ^ (ℓ + 1)).coeff 0 ≠ 0 := fun hz ↦
        irreducible_X.not_isUnit
          (hcop.isUnit_of_dvd' (X_dvd_iff.mpr hz) (dvd_pow_self _ (Nat.succ_ne_zero ℓ)))
      exact (zmod2_cases _).resolve_left hz0
    have htop : (liftRev (n - s.natDegree) ℓ (w : ModInf ℓ)).coeff (n - s.natDegree) = 1 := by
      rw [coeff_liftRev (by omega) _ le_rfl, ite_eq_left (by omega), Nat.sub_self, hc0]
    have hdeg_eq : (liftRev (n - s.natDegree) ℓ (w : ModInf ℓ)).natDegree = n - s.natDegree :=
      le_antisymm (natDegree_le_iff_degree_le.mpr
          (Order.le_of_lt_succ (mem_polyDegreeLt.mp (liftRev_mem_polyDegreeLt _ ℓ _))))
        (le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))
    exact ⟨by rw [Monic, leadingCoeff, hdeg_eq, htop], hdeg_eq⟩
  have hQ_props (q : polyDegreeLt m) (w : (ModInf ℓ)ˣ) :
      (liftRev (n - s.natDegree) ℓ (w : ModInf ℓ) + q.1).Monic ∧
        (liftRev (n - s.natDegree) ℓ (w : ModInf ℓ) + q.1).natDegree = n - s.natDegree ∧
        mkModInf ℓ (liftRev (n - s.natDegree) ℓ (w : ModInf ℓ) + q.1).reverse = (w : ModInf ℓ) := by
    obtain ⟨hlm, hld⟩ := hlift_monic w
    set P := liftRev (n - s.natDegree) ℓ (w : ModInf ℓ) + q.1
    have hq_deg : q.1.degree < (liftRev (n - s.natDegree) ℓ (w : ModInf ℓ)).degree := by
      rw [degree_eq_natDegree hlm.ne_zero, hld]
      exact (mem_polyDegreeLt.mp q.2).trans_le (by exact_mod_cast (by omega : m ≤ n - s.natDegree))
    have hQd : P.natDegree = n - s.natDegree := by
      rw [natDegree_add_eq_left_of_degree_lt hq_deg, hld]
    refine ⟨hlm.add_of_left hq_deg, hQd, ?_⟩
    have hout_w : mkModInf ℓ (w : ModInf ℓ).out = (w : ModInf ℓ) := Quotient.out_eq' _
    rw [← hout_w, Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]; intro i hi
    have hci := coeff_eq_of_mem_span_X_pow (Ideal.Quotient.eq.mp
      (mk_modByMonic_eq ((X : F2X) ^ (ℓ + 1)) (w : ModInf ℓ).out)) hi
    rw [coeff_sub, coeff_reverse, revAt_le (by omega : i ≤ P.natDegree),
      hQd, coeff_add, coeff_liftRev (by omega) _ (by omega), ite_eq_left (by omega),
      Nat.sub_sub_self (by omega), hci]
    have hqi0 : q.1.coeff (n - s.natDegree - i) = 0 := by
      rcases eq_or_ne q.1 0 with hq0 | hq0
      · simp [hq0]
      · have hqn := (mem_polyDegreeLt_iff_natDegree_lt hq0).mp q.2
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hqi0, add_zero, sub_self]
  have hmk_s_fn (a : (ModFin s)ˣ) (Q : F2X) :
      mkMod s (s * Q + ((a : ModFin s).out %ₘ s)) = (a : ModFin s) := by
    rw [map_add, map_mul, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self s),
      zero_mul, zero_add, mk_modByMonic_eq]; exact Quotient.out_eq' _
  have hΦ_props (t : polyDegreeLt m × (ModFin s)ˣ × (ModInf ℓ)ˣ) :
      Φ t ∈ (ZMod.monicPolys (p := 2) n).filter (fun f ↦ IsCoprime f s) ∧
        rayWeight s ℓ χ (Φ t) = ((χ (t.2.1, t.2.2) : ℂˣ) : ℂ) := by
    rcases t with ⟨q, a, v⟩; obtain ⟨hQm, hQd, hQrev⟩ := hQ_props q (u_s⁻¹ * v)
    set Q := liftRev (n - s.natDegree) ℓ (u_s⁻¹ * v : (ModInf ℓ)ˣ) + q.1
    set r := (a : ModFin s).out %ₘ s; have hr_lt := hrem_lt_of hQm a
    have hΦm : (s * Q + r).Monic := (hsm.mul hQm).add_of_left hr_lt
    have hΦd : (s * Q + r).natDegree = n := by
      rw [natDegree_add_eq_left_of_degree_lt hr_lt, hsm.natDegree_mul hQm, hQd]; omega
    have hcop : IsCoprime (s * Q + r) s := isUnit_mk_modFin_iff.mp ((hmk_s_fn a Q).symm ▸ a.isUnit)
    have hmk_inf : mkModInf ℓ (s * Q + r).reverse = (v : ModInf ℓ) := by
      have hrev_eq := reverse_add_of_degree_lt hr_lt
      rw [hsm.natDegree_mul hQm, hQd, show s.natDegree + (n - s.natDegree) = n by omega,
        reverse_mul_of_domain] at hrev_eq
      rw [hrev_eq, map_add, map_mul, hQrev, hmodInf_rem_zero a, add_zero]
      have hu : mkModInf ℓ s.reverse = (u_s : ModInf ℓ) := rfl
      rw [hu, Units.val_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have hray : rayClassOf s ℓ (s * Q + r) hΦm.ne_zero hcop = (a, v) := by
      ext
      · exact hmk_s_fn a Q
      · exact hmk_inf
    refine ⟨mem_filter.mpr ⟨ZMod.mem_monicPolys.mpr ⟨hΦm, hΦd⟩, hcop⟩, ?_⟩
    classical dsimp only [Φ]; rw [rayWeight, dite_eq_left ⟨hΦm.ne_zero, hcop⟩, hray]
  have hsum_filt : ∑ f ∈ ZMod.monicPolys (p := 2) n, rayWeight s ℓ χ f =
      ∑ f ∈ (ZMod.monicPolys (p := 2) n).filter (fun f ↦ IsCoprime f s), rayWeight s ℓ χ f := by
    rw [sum_filter]; refine sum_congr rfl fun f _ ↦ ?_; by_cases hc : IsCoprime f s
    · rw [ite_eq_left hc]
    · rw [ite_eq_right hc]; classical simp [rayWeight, hc]
  rw [hsum_filt]
  have hbij : ∑ f ∈ (ZMod.monicPolys (p := 2) n).filter (fun f ↦ IsCoprime f s), rayWeight s ℓ χ f =
      ∑ t : polyDegreeLt m × (ModFin s)ˣ × (ModInf ℓ)ˣ, rayWeight s ℓ χ (Φ t) := by
    symm; refine sum_bij (fun t _ ↦ Φ t) (fun t _ ↦ (hΦ_props t).1)
      (fun ⟨q₁, a₁, v₁⟩ _ ⟨q₂, a₂, v₂⟩ _ heq ↦ ?_) (fun f hf ↦ ?_) (fun _ _ ↦ rfl)
    · have ha_eq : a₁ = a₂ := Units.ext (by
        have h1 := congrArg (mkMod s) heq; dsimp only [Φ] at h1; rwa [hmk_s_fn, hmk_s_fn] at h1)
      subst ha_eq; dsimp only [Φ] at heq
      have hQ_eq := mul_left_cancel₀ hs (add_right_cancel heq)
      have hv_eq : v₁ = v₂ := mul_left_cancel (a := u_s⁻¹) (Units.ext (by
        obtain ⟨_, _, hrev1⟩ := hQ_props q₁ (u_s⁻¹ * v₁)
        obtain ⟨_, _, hrev2⟩ := hQ_props q₂ (u_s⁻¹ * v₂)
        rw [← hrev1, ← hrev2, hQ_eq]))
      subst hv_eq; rw [Subtype.ext (add_left_cancel hQ_eq)]
    · obtain ⟨hf_mon, hcop⟩ := mem_filter.mp hf; obtain ⟨hfm, hfd⟩ := ZMod.mem_monicPolys.mp hf_mon
      let a : (ModFin s)ˣ := (isUnit_mk_modFin_iff.mpr hcop).unit
      let v : (ModInf ℓ)ˣ := (isUnit_mk_modInf_reverse hfm.ne_zero ℓ).unit
      have hrem_eq : f %ₘ s = (a : ModFin s).out %ₘ s := modByMonic_eq_of_dvd_sub hsm
        (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (Quotient.out_eq' (a : ModFin s)).symm))
      let Q := f /ₘ s; have hf_decomp : s * Q + ((a : ModFin s).out %ₘ s) = f := by
        rw [← hrem_eq, add_comm]; exact modByMonic_add_div f s
      let q_poly : F2X := Q - liftRev (n - s.natDegree) ℓ (u_s⁻¹ * v : (ModInf ℓ)ˣ)
      have hq_mem : q_poly ∈ polyDegreeLt m := by
        rw [mem_polyDegreeLt, degree_lt_iff_coeff_zero]; intro j hj
        rcases eq_or_ne Q 0 with hQ0 | hQ0
        · exfalso; rw [hQ0, mul_zero, zero_add] at hf_decomp
          have hlt := degree_modByMonic_lt (a : ModFin s).out hsm
          rw [hf_decomp, degree_eq_natDegree hfm.ne_zero, hfd] at hlt
          exact not_lt_of_ge (degree_le_natDegree.trans
            (by exact_mod_cast (by omega : s.natDegree ≤ n))) hlt
        · have hrem_lt : ((a : ModFin s).out %ₘ s).degree < (s * Q).degree := by
            refine (degree_modByMonic_lt _ hsm).trans_le ?_
            rw [degree_mul, degree_eq_natDegree hs, degree_eq_natDegree hQ0]
            exact le_add_of_nonneg_right (Nat.cast_nonneg _)
          have hQd : Q.natDegree = n - s.natDegree := by
            have hd := congrArg natDegree hf_decomp
            rw [natDegree_add_eq_left_of_degree_lt hrem_lt, hsm.natDegree_mul' hQ0, hfd] at hd
            omega
          have hQrev_eq : mkModInf ℓ Q.reverse = (u_s⁻¹ * v : (ModInf ℓ)ˣ) := by
            have hunit_eq : (u_s : ModInf ℓ) * (mkModInf ℓ Q.reverse) = (v : ModInf ℓ) := by
              have hrev := reverse_add_of_degree_lt hrem_lt
              rw [hf_decomp, hsm.natDegree_mul' hQ0, hQd,
                show s.natDegree + (n - s.natDegree) = n by omega, reverse_mul_of_domain] at hrev
              have hmk_rev := congrArg (mkModInf ℓ) hrev; rw [map_add, map_mul] at hmk_rev
              rw [hmodInf_rem_zero a, add_zero] at hmk_rev; exact hmk_rev.symm
            calc mkModInf ℓ Q.reverse
                = ((u_s⁻¹ : (ModInf ℓ)ˣ) : ModInf ℓ) *
                    ((u_s : ModInf ℓ) * mkModInf ℓ Q.reverse) := by
                  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
              _ = ((u_s⁻¹ * v : (ModInf ℓ)ˣ) : ModInf ℓ) := by rw [hunit_eq, Units.val_mul]
          by_cases hjn : n - s.natDegree < j
          · have hld := (hlift_monic (u_s⁻¹ * v)).2
            rw [coeff_sub, coeff_eq_zero_of_natDegree_lt (by omega),
              coeff_eq_zero_of_natDegree_lt (by omega), sub_zero]
          · have hj_le : j ≤ n - s.natDegree := by omega
            rw [coeff_sub, coeff_liftRev (by omega) _ hj_le, ite_eq_left (by omega)]
            have hc := coeff_eq_of_mem_span_X_pow
              (Ideal.Quotient.eq.mp (hQrev_eq.trans (Quotient.out_eq' _).symm))
              (by omega : (n - s.natDegree) - j < ℓ + 1)
            rw [coeff_reverse, revAt_le (by omega : (n - s.natDegree) - j ≤ Q.natDegree), hQd,
              show (n - s.natDegree) - ((n - s.natDegree) - j) = j by omega] at hc
            have hc' := coeff_eq_of_mem_span_X_pow (Ideal.Quotient.eq.mp
              (mk_modByMonic_eq ((X : F2X) ^ (ℓ + 1)) ((u_s⁻¹ * v : (ModInf ℓ)ˣ) : ModInf ℓ).out))
              (by omega : (n - s.natDegree) - j < ℓ + 1)
            rw [hc', hc, sub_self]
      exact ⟨⟨⟨q_poly, hq_mem⟩, a, v⟩, mem_univ _,
        by dsimp only [Φ, q_poly]; rw [add_sub_cancel, hf_decomp]⟩
  have hsum_all : ∑ x : (ModFin s)ˣ × (ModInf ℓ)ˣ, ((χ x : ℂˣ) : ℂ) = 0 := by
    convert sum_char_eval_eq_zero hχ
  rw [hbij]; simp_rw [(hΦ_props _).2]
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum, hsum_all, mul_zero]

/-- The truncated ray-class Dirichlet $L$-polynomial $L(T, \chi)$ of degree at most
$\deg s + \ell - 1$. -/
noncomputable def rayLPoly (s : F2X) (ℓ : ℕ) (χ : RayGroup s ℓ →* ℂˣ) : ℂ[X] :=
  ∑ i ∈ range (s.natDegree + ℓ),
    monomial i (PowerSeries.coeff i (ZMod.monicLSeries (p := 2) (rayWeight s ℓ χ)))

lemma coeff_zero_rayLPoly (s : F2X) (ℓ : ℕ) (χ : RayGroup s ℓ →* ℂˣ) (hpos : 1 ≤ s.natDegree + ℓ) :
    (rayLPoly s ℓ χ).coeff 0 = 1 := by
  rw [rayLPoly, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, sum_ite_eq', mem_range,
    ZMod.coeff_zero_monicLSeries, rayWeight_one]
  exact ite_eq_left (by omega)

lemma natDegree_rayLPoly_le (s : F2X) (ℓ : ℕ) (χ : RayGroup s ℓ →* ℂˣ) :
    (rayLPoly s ℓ χ).natDegree ≤ s.natDegree + ℓ - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
  rw [rayLPoly, finsetSum_coeff]; refine sum_eq_zero fun i hi ↦ ?_
  have hi' := mem_range.mp hi; rw [coeff_monomial, Finsupp.single_apply, ite_eq_right (by omega)]

lemma coe_rayLPoly_eq {s : F2X} (hs : s ≠ 0) (ℓ : ℕ) {χ : RayGroup s ℓ →* ℂˣ} (hχ : χ ≠ 1) :
    ((rayLPoly s ℓ χ : ℂ[X]) : PowerSeries ℂ) = ZMod.monicLSeries (p := 2) (rayWeight s ℓ χ) := by
  ext n; rw [coeff_coe, rayLPoly, finsetSum_coeff]
  simp only [coeff_monomial, Finsupp.single_apply, sum_ite_eq', mem_range]
  by_cases hn : n < s.natDegree + ℓ
  · rw [ite_eq_left hn]
  · rw [ite_eq_right hn]; exact (coeff_monicLSeries_rayWeight_eq_zero hs ℓ hχ (by omega)).symm

end RayLSeries

end Papers.arxiv_2510_27573
