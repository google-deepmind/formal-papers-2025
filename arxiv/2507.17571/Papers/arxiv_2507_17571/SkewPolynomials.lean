module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Ou-azzou, Anna-Lena Horlemann, Nuh
   Aydin, "Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields", arXiv:2507.17571
   (v2), https://arxiv.org/abs/2507.17571. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.Conjugacy
public import PaperLib.FieldTheory.Galois.CubicNormTrace

/-!
# Skew Polynomial Rings, Norm Powers, Center, PID Properties, and Ore UFD

This module formalizes skew polynomial rings, $q$-integers, norm powers, centers, principal ideal
domain properties, right coprimality, and Ore unique factorization from Section 2.2 of Hassan
Ou-azzou, Anna-Lena Horlemann, and Nuh Aydin, *Bounds and Equivalence of Skew Polycyclic Codes
over Finite Fields* (`arXiv:2507.17571v2`).

## Main declarations

1. **Skew polynomial ring, $q$-integers, and norm powers**:
   - `SkewPoly σ` (`TauCeti.OreExtension σ 0`), `qInt p r i`, and skew norm power `normPower σ 0`
     cocycle, multiplicative, inverse, and Frobenius identities.
2. **Center, PID properties, coprimality, and Ore UFD**:
   - `comm_iff_sigma_eq_id`, `mem_center_iff`, `mem_center_iff_mem_fixedSubfield`,
     `isPrincipalIdealRing_skewPoly`, `isPrincipalIdealRing_skewPoly_mulOpposite`,
     `IsInvariantPoly`, `IsRightCoprime`, and `ore_unique_factorization_skewPoly`.

## Source correspondence

- Definition 2.8 (`Version_2.tex:251-258`): `SkewPoly`.
- Proposition 2.9 (`\label{PPP.1}`, `Version_2.tex:269-276`): `comm_iff_sigma_eq_id`,
  `mem_center_iff`, `mem_center_iff_mem_fixedSubfield`, `isPrincipalIdealRing_skewPoly`,
  `isPrincipalIdealRing_skewPoly_mulOpposite`.
- Definitions 2.10–2.11 (`Version_2.tex:283-297`): `IsInvariantPoly`, `IsRightCoprime`,
  `IsRightCoprime.exists_mul_add_mul_eq_one`.
- Theorem 2.12 (`\label{Factorization}`, `Version_2.tex:299-301`):
  `ore_unique_factorization_skewPoly`.
- Definition 2.13, Equations `\ref{e1}`, `\ref{Eqsigma}`, `\ref{Eq_formulae}`,
  and invariant polynomials (`Version_2.tex:306-328, 347, 1379-1386`): `qInt`, `normPower_zero_add`,
  `normPower_zero_add_comm`, `normPower_mul`, `normPower_frobeniusPow_eq_pow_qInt`,
  `skewEval_frobeniusPow_eq_sum`, `normPower_inv`, `normPower_mul_inv_eq_sub`,
  `normPower_sigma_mul_inv`.

## Formalization Notes

None.
-/

public section

noncomputable section

open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

/-! ### §2.2 Skew polynomial rings, $q$-integers, and norm powers (Definition 2.8) -/

section SkewPolyBasic

variable {k F : Type*} [CommSemiring k] [Ring F] [Algebra k F]

/-- The $\sigma$-skew polynomial ring $F[x; \sigma]$ is the pure skew Ore extension
`TauCeti.OreExtension σ 0` (`X * C a = C (σ a) * X`). -/
abbrev SkewPoly (σ : F →ₐ[k] F) : Type _ := TauCeti.OreExtension σ 0

@[scoped simp]
theorem coeff_X_pow (σ : F →ₐ[k] F) (n j : ℕ) :
    coeff ((X : SkewPoly σ) ^ n) j = if n = j then 1 else 0 := by
  rw [← one_mul ((X : SkewPoly σ) ^ n), ← C_one, C_mul_X_pow_eq_monomial, coeff_monomial]

@[scoped grind =]
theorem normPower_zero_derivation_succ (σ : F →ₐ[k] F) (a : F) (n : ℕ) :
    normPower σ 0 a (n + 1) = σ (normPower σ 0 a n) * a := by
  simp [normPower_succ]

/-- The $q$-integer $[i]_r = \sum_{j = 0}^{i - 1} (p^r)^j$ satisfying
$(p^r - 1) [i]_r = p^{r i} - 1$. -/
@[expose] def qInt (p r i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, (p ^ r) ^ j

theorem qInt_def (p r i : ℕ) : qInt p r i = ∑ j ∈ Finset.range i, (p ^ r) ^ j := rfl

@[simp, grind =]
theorem qInt_zero (p r : ℕ) : qInt p r 0 = 0 := rfl

theorem qInt_succ (p r i : ℕ) : qInt p r (i + 1) = (p ^ r) ^ i + qInt p r i := by
  rw [qInt_def, Finset.sum_range_succ, add_comm, qInt_def]

@[simp, grind =]
theorem qInt_one (p r : ℕ) : qInt p r 1 = 1 := by simp [qInt_def]

/-- Addition law for $q$-integers: $[i + j]_r = [j]_r + (p^r)^j [i]_r$. -/
theorem qInt_add (p r i j : ℕ) :
    qInt p r (i + j) = (p ^ r) ^ j * qInt p r i + qInt p r j := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.succ_add, qInt_succ, qInt_succ, ih, pow_add]; ring

theorem qInt_succ' (p r i : ℕ) : qInt p r (i + 1) = p ^ r * qInt p r i + 1 := by
  simpa using qInt_add p r i 1

/-- Geometric series identity $(p^r - 1) [i]_r = p^{r i} - 1$. -/
theorem mul_qInt_eq_pow_sub_one (p r i : ℕ) :
    (p ^ r - 1) * qInt p r i = (p ^ r) ^ i - 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rcases Nat.eq_zero_or_pos (p ^ r) with h0 | hpos
    · rw [h0] at ih ⊢; simp
    · rw [qInt_succ, mul_add, ih]
      have hge : 1 ≤ (p ^ r) ^ i := Nat.one_le_pow i (p ^ r) hpos
      have hge1 : 1 ≤ (p ^ r) ^ (i + 1) := Nat.one_le_pow (i + 1) (p ^ r) hpos
      zify [hpos, hge, hge1]
      rw [pow_succ' ((p : ℤ) ^ r) i]
      ring

/-- At $r = 0$, $[i]_0 = i$. -/
@[simp, grind =]
theorem qInt_zero_right (p i : ℕ) : qInt p 0 i = i := by simp [qInt_def]

end SkewPolyBasic

section NormPowerIdentities

variable {k F : Type*} [CommSemiring k] [Ring F] [Algebra k F] (σ : F →ₐ[k] F)

/-- Addition cocycle law for skew norm powers (`normPower σ 0`):
$N_{i + j}^\sigma(\alpha) = \sigma^j(N_i^\sigma(\alpha)) N_j^\sigma(\alpha)$. -/
theorem normPower_zero_add (α : F) (i j : ℕ) :
    normPower σ 0 α (i + j) = (σ : F → F)^[j] (normPower σ 0 α i) * normPower σ 0 α j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [← add_assoc, normPower_zero_derivation_succ, normPower_zero_derivation_succ, ih,
      Function.iterate_succ_apply', map_mul, mul_assoc]

/-- Commuting $\sigma^k$ past `normPower σ 0`:
$N_i^\sigma(\sigma^k(\alpha)) = \sigma^k(N_i^\sigma(\alpha))$. -/
theorem normPower_iterate_map (α : F) (i k : ℕ) :
    normPower σ 0 ((σ : F → F)^[k] α) i = (σ : F → F)^[k] (normPower σ 0 α i) := by
  induction i with
  | zero => simp [iterate_map_one]
  | succ i ih =>
    rw [normPower_zero_derivation_succ, normPower_zero_derivation_succ, ih, iterate_map_mul,
      ← Function.iterate_succ_apply' (σ : F → F), ← Function.iterate_succ_apply (σ : F → F)]

/-- Over any fixed element $\sigma(\alpha) = \alpha$, $N_i^\sigma(\alpha) = \alpha^i$. -/
theorem normPower_of_fixed {α : F} (hα : σ α = α) (i : ℕ) :
    normPower σ 0 α i = α ^ i := by
  induction i with
  | zero => simp
  | succ i ih => rw [normPower_zero_derivation_succ, ih, map_pow, hα, pow_succ]

end NormPowerIdentities

section CommRingNormPower

variable {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R] (σ : R →ₐ[k] R)

/-- Over a commutative coefficient ring $R$,
$N_{i + j}^\sigma(\alpha) = N_i^\sigma(\alpha) \sigma^i(N_j^\sigma(\alpha))$. -/
theorem normPower_zero_add_comm (α : R) (i j : ℕ) :
    normPower σ 0 α (i + j) = normPower σ 0 α i * (σ : R → R)^[i] (normPower σ 0 α j) := by
  rw [add_comm i j, normPower_zero_add, mul_comm]

/-- Over a commutative coefficient ring $R$, `normPower σ 0 · i` is multiplicative:
$N_i^\sigma(\alpha \beta) = N_i^\sigma(\alpha) N_i^\sigma(\beta)$. -/
theorem normPower_mul (α β : R) (i : ℕ) :
    normPower σ 0 (α * β) i = normPower σ 0 α i * normPower σ 0 β i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [normPower_zero_derivation_succ, normPower_zero_derivation_succ,
      normPower_zero_derivation_succ, ih, map_mul]; ring

@[scoped simp, scoped grind =]
theorem normPower_one_arg (i : ℕ) : normPower σ 0 (1 : R) i = 1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [normPower_zero_derivation_succ, ih, map_one, one_mul]

/-- Over a commutative coefficient ring $R$, $N_i^\sigma(\alpha^m) = (N_i^\sigma(\alpha))^m$. -/
theorem normPower_pow (α : R) (m i : ℕ) :
    normPower σ 0 (α ^ m) i = (normPower σ 0 α i) ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, normPower_mul, ih, pow_succ]

/-- When $\sigma(a) = a^{p^r}$ for all $a \in R$, $N_i^\sigma(\alpha) = \alpha^{[i]_r}$. -/
theorem normPower_frobeniusPow_eq_pow_qInt {p r : ℕ} (hσ : ∀ a : R, σ a = a ^ (p ^ r))
    (α : R) (i : ℕ) :
    normPower σ 0 α i = α ^ qInt p r i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [normPower_zero_derivation_succ, ih, hσ, ← pow_mul, mul_comm (qInt p r i), ← pow_succ,
      qInt_succ']

/-- **Lam–Leroy evaluation formula**: When $\sigma(a) = a^{p^r}$ for all $a \in R$,
$f(\alpha) = \sum_{i = 0}^{\deg f} f_i \alpha^{[i]_r}$. -/
theorem skewEval_frobeniusPow_eq_sum {p r : ℕ} (hσ : ∀ a : R, σ a = a ^ (p ^ r))
    (α : R) (f : SkewPoly σ) :
    skewEval α f = ∑ i ∈ Finset.range (f.natDegree + 1), coeff f i * α ^ qInt p r i := by
  rw [skewEval_def]
  have hsub : f.toFinsupp.support ⊆ Finset.range (f.natDegree + 1) := fun i hi ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (le_natDegree_of_ne_zero
      (by rw [coeff_def]; exact Finsupp.mem_support_iff.mp hi)))
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [normPower_frobeniusPow_eq_pow_qInt σ hσ]
  · intro i _ hi
    have h0 : coeff f i = 0 := by rw [coeff_def]; exact Finsupp.notMem_support_iff.mp hi
    rw [h0, zero_mul]

end CommRingNormPower

section FieldNormPower

variable {k L : Type*} [CommSemiring k] [Field L] [Algebra k L] (σ : L →ₐ[k] L)

/-- Over a field $L$, $N_i^\sigma(\alpha^{-1}) = (N_i^\sigma(\alpha))^{-1}$. -/
@[scoped simp, scoped grind =]
theorem normPower_inv (α : L) (i : ℕ) :
    normPower σ 0 α⁻¹ i = (normPower σ 0 α i)⁻¹ := by
  by_cases hα : α = 0
  · subst hα; cases i <;> simp
  · refine eq_inv_of_mul_eq_one_right ?_
    rw [← normPower_mul, mul_inv_cancel₀ hα, normPower_one_arg]

/-- Over a field $L$, $N_i^\sigma(\alpha) \ne 0$ whenever $\alpha \ne 0$. -/
theorem normPower_ne_zero {α : L} (hα : α ≠ 0) (i : ℕ) :
    normPower σ 0 α i ≠ 0 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [normPower_zero_derivation_succ]
    exact mul_ne_zero (fun h ↦ ih (σ.toRingHom.injective (h.trans (map_zero σ).symm))) hα

/-- For $\ell \le n$ and $\alpha \ne 0$ in a field $L$,
$N_n^\sigma(\alpha) N_\ell^\sigma(\alpha^{-1}) = N_{n - \ell}^\sigma(\sigma^\ell(\alpha))$. -/
theorem normPower_mul_inv_eq_sub {α : L} (hα : α ≠ 0) {n ℓ : ℕ} (hℓ : ℓ ≤ n) :
    normPower σ 0 α n * normPower σ 0 α⁻¹ ℓ =
      normPower σ 0 ((σ : L → L)^[ℓ] α) (n - ℓ) := by
  have hn : n = (n - ℓ) + ℓ := (Nat.sub_add_cancel hℓ).symm
  conv_lhs => rw [hn, normPower_zero_add]
  rw [mul_assoc, ← normPower_mul, mul_inv_cancel₀ hα, normPower_one_arg, mul_one,
    normPower_iterate_map]

/-- Telescoping Hilbert-90 norm identity: for $\alpha \ne 0$ and
$\beta = \sigma(\alpha) \alpha^{-1}$, $N_i^\sigma(\beta) = \sigma^i(\alpha) \alpha^{-1}$. -/
theorem normPower_sigma_mul_inv {α : L} (hα : α ≠ 0) (i : ℕ) :
    normPower σ 0 (σ α * α⁻¹) i = (σ : L → L)^[i] α * α⁻¹ := by
  induction i with
  | zero => simp [mul_inv_cancel₀ hα]
  | succ i ih =>
    have hσ0 : σ α ≠ 0 := fun h ↦ hα (σ.toRingHom.injective (h.trans (map_zero σ).symm))
    rw [normPower_zero_derivation_succ, ih, map_mul, map_inv₀,
      ← Function.iterate_succ_apply' (σ : L → L)]
    calc
      ((σ : L → L)^[i + 1] α * (σ α)⁻¹) * (σ α * α⁻¹)
          = (σ : L → L)^[i + 1] α * ((σ α)⁻¹ * σ α) * α⁻¹ := by ring
      _ = (σ : L → L)^[i + 1] α * α⁻¹ := by rw [inv_mul_cancel₀ hσ0, mul_one]

end FieldNormPower

/-! ### §2.2 Center, invariant polynomials, coprimality, and Ore UFD (Prop. 2.9, Thm. 2.12) -/

section Proposition2_9AndOreUFD

variable {k L : Type*} [CommSemiring k] [Field L] [Algebra k L] (σ : L →ₐ[k] L)

/-- The skew polynomial ring $L[x; \sigma]$ over a field $L$ is commutative if and only if
$\sigma$ is the identity $k$-algebra endomorphism of $L$. -/
theorem comm_iff_sigma_eq_id :
    (∀ f g : SkewPoly σ, f * g = g * f) ↔ σ = AlgHom.id k L := by
  constructor
  · intro hcomm; ext a
    have h := congrArg (fun p : SkewPoly σ ↦ coeff p 1) (hcomm X (C a))
    simpa [X_mul_C_zero, ← C_mul_X_pow_eq_monomial] using h
  · rintro rfl f g; ext n
    rw [coeff_mul_zero_derivation, coeff_mul_zero_derivation, ← Finset.Nat.sum_antidiagonal_swap]
    exact Finset.sum_congr rfl fun p _ ↦ by simp [mul_comm]

/-- Assume $\sigma$ has order $\mu$ on $L$ in the sense that
$\sigma^i = \mathrm{id} \leftrightarrow \mu \mid i$. Then $f \in Z(L[x; \sigma])$ if and only if
every nonzero coefficient $f_i$ satisfies $\sigma(f_i) = f_i$ and $\mu \mid i$. -/
theorem mem_center_iff {μ : ℕ}
    (hord : ∀ i : ℕ, (∀ a : L, (σ : L → L)^[i] a = a) ↔ μ ∣ i) (f : SkewPoly σ) :
    f ∈ Subring.center (SkewPoly σ) ↔
      ∀ i : ℕ, coeff f i ≠ 0 → σ (coeff f i) = coeff f i ∧ μ ∣ i := by
  rw [Subring.mem_center_iff]
  constructor
  · intro hcent i hfi
    have hX : coeff (X * f) (i + 1) = coeff (f * X) (i + 1) := by rw [hcent X]
    have hX_lhs : coeff (X * f) (i + 1) = σ (coeff f i) := by
      rw [coeff_mul_zero_derivation,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun m n ↦
          coeff (X : SkewPoly σ) m * (σ : L → L)^[m] (coeff f n),
        Finset.sum_eq_single 1]
      · simp
      · intro b _ hb1
        have hXb : coeff (X : SkewPoly σ) b = 0 := by
          rw [coeff_X]; exact ite_eq_right_iff.mpr fun h ↦ (hb1 h).elim
        simp [hXb]
      · simp
    have hX_rhs : coeff (f * X) (i + 1) = coeff f i := by
      rw [coeff_mul_zero_derivation,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun m n ↦
          coeff f m * (σ : L → L)^[m] (coeff (X : SkewPoly σ) n),
        Finset.sum_eq_single i]
      · simp
      · intro b hb _
        rw [Finset.mem_range_succ_iff] at hb
        have hXb : coeff (X : SkewPoly σ) (i + 1 - b) = 0 := by
          rw [coeff_X]; split_ifs <;> [omega; rfl]
        simp [hXb]
      · simp
    refine ⟨(hX_lhs.symm.trans hX).trans hX_rhs, (hord i).mp fun a ↦ ?_⟩
    have hC : coeff (C a * f) i = coeff (f * C a) i := by rw [hcent (C a)]
    have hC_rhs : coeff (f * C a) i = coeff f i * (σ : L → L)^[i] a := by
      rw [coeff_mul_zero_derivation,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ fun m n ↦
          coeff f m * (σ : L → L)^[m] (coeff (C a : SkewPoly σ) n),
        Finset.sum_eq_single i]
      · simp
      · intro b hb _
        rw [Finset.mem_range_succ_iff] at hb
        have hCb : coeff (C a : SkewPoly σ) (i - b) = 0 := by
          rw [coeff_C]; split_ifs <;> [omega; rfl]
        simp [hCb]
      · simp
    have heq : coeff f i * (σ : L → L)^[i] a = coeff f i * a := by
      rw [← hC_rhs, ← hC, coeff_C_mul, mul_comm]
    exact mul_left_cancel₀ hfi heq
  · intro hf g; ext n
    rw [coeff_mul_zero_derivation, coeff_mul_zero_derivation, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    dsimp
    by_cases hfp : coeff f p.1 = 0
    · simp [hfp]
    · obtain ⟨hfix, hdvd⟩ := hf p.1 hfp
      have hiter_f : (σ : L → L)^[p.2] (coeff f p.1) = coeff f p.1 := by
        induction p.2 with
        | zero => rfl
        | succ m ih => rw [Function.iterate_succ_apply', ih, hfix]
      rw [hiter_f, (hord p.1).mpr hdvd (coeff g p.2), mul_comm]

/-- Fixed-subfield characterization of the center $Z(L[x; \sigma]) = L^\sigma[x^\mu]$ via
`RingHom.fixedSubfield σ.toRingHom`. -/
theorem mem_center_iff_mem_fixedSubfield {μ : ℕ}
    (hord : ∀ i : ℕ, (∀ a : L, (σ : L → L)^[i] a = a) ↔ μ ∣ i) (f : SkewPoly σ) :
    f ∈ Subring.center (SkewPoly σ) ↔
      ∀ i : ℕ, coeff f i ≠ 0 → coeff f i ∈ RingHom.fixedSubfield σ.toRingHom ∧ μ ∣ i := by
  simpa [RingHom.mem_fixedSubfield_iff] using mem_center_iff σ hord f

/-- Every left ideal of $L[x; \sigma]$ over a field $L$ is principal
(`IsPrincipalIdealRing (SkewPoly σ)`). -/
theorem isPrincipalIdealRing_skewPoly : IsPrincipalIdealRing (SkewPoly σ) :=
  instIsPrincipalIdealRing

/-- When $\sigma$ is surjective, every right ideal of $L[x; \sigma]$ is principal
(`IsPrincipalIdealRing (SkewPoly σ)ᵐᵒᵖ`). -/
theorem isPrincipalIdealRing_skewPoly_mulOpposite (hσ : Function.Surjective σ) :
    IsPrincipalIdealRing (SkewPoly σ)ᵐᵒᵖ :=
  isPrincipalIdealRing_mulOpposite_iff.mpr hσ

/-- A skew polynomial $f \in L[x; \sigma]$ is invariant if $f \cdot L[x; \sigma] = L[x; \sigma] f$.
-/
def IsInvariantPoly (f : SkewPoly σ) : Prop :=
  (∀ g : SkewPoly σ, ∃ g' : SkewPoly σ, f * g = g' * f) ∧
    (∀ g' : SkewPoly σ, ∃ g : SkewPoly σ, f * g = g' * f)

theorem isInvariantPoly_def (f : SkewPoly σ) :
    IsInvariantPoly σ f ↔
      (∀ g : SkewPoly σ, ∃ g' : SkewPoly σ, f * g = g' * f) ∧
        (∀ g' : SkewPoly σ, ∃ g : SkewPoly σ, f * g = g' * f) := by exact Iff.rfl

/-- Every central skew polynomial $f \in Z(L[x; \sigma])$ is invariant. -/
theorem isInvariantPoly_of_mem_center {f : SkewPoly σ} (hf : f ∈ Subring.center (SkewPoly σ)) :
    IsInvariantPoly σ f :=
  ⟨fun g ↦ ⟨g, (Subring.mem_center_iff.mp hf g).symm⟩,
   fun g' ↦ ⟨g', (Subring.mem_center_iff.mp hf g').symm⟩⟩

/-- Two skew polynomials $f, g \in L[x; \sigma]$ are right coprime if $\mathrm{gcrd}(f, g) = 1$. -/
def IsRightCoprime (f g : SkewPoly σ) : Prop := rgcd f g = 1

theorem isRightCoprime_def (f g : SkewPoly σ) : IsRightCoprime σ f g ↔ rgcd f g = 1 := by
  exact Iff.rfl

/-- Right coprimality is symmetric (`rgcd f g = 1 ↔ rgcd g f = 1`). -/
theorem IsRightCoprime.symm {f g : SkewPoly σ} (h : IsRightCoprime σ f g) :
    IsRightCoprime σ g f := by
  rw [isRightCoprime_def] at h ⊢
  have h1 := isRightGcd_rgcd (σ := σ) (δ := 0) f g
  have h2 := isRightGcd_rgcd (σ := σ) (δ := 0) g f
  rw [h] at h1
  have hne : g ≠ 0 ∨ f ≠ 0 := by
    by_contra h0
    push Not at h0
    have h0' : rgcd (σ := σ) (δ := 0) f g = 0 := rgcd_eq_zero_iff.mpr ⟨h0.2, h0.1⟩
    rw [h] at h0'
    exact one_ne_zero h0'
  have hspan : Ideal.span ({rgcd (σ := σ) (δ := 0) g f} : Set (SkewPoly σ)) = Ideal.span {1} := by
    rw [← h2, sup_comm, h1]
  exact eq_of_monic_span_singleton_eq (monic_rgcd (σ := σ) (δ := 0) hne) monic_one hspan

/-- **Bézout identity for right coprime skew polynomials**: If $f$ and $g$ are right coprime, there
exist $a, b \in L[x; \sigma]$ such that $a f + b g = 1$. -/
theorem IsRightCoprime.exists_mul_add_mul_eq_one {f g : SkewPoly σ}
    (h : IsRightCoprime σ f g) :
    ∃ a b : SkewPoly σ, a * f + b * g = 1 := by
  have hgcd := isRightGcd_rgcd (σ := σ) (δ := 0) f g
  rw [isRightCoprime_def] at h; rw [h] at hgcd; exact hgcd.exists_mul_add_mul

/-- **Ore unique factorization in $L[x; \sigma]$**: Every nonconstant skew polynomial admits a
factorization into irreducible skew polynomials, and any two irreducible factorizations have equal
length and pairwise similar (`IsSimilar`) factors of the same degree up to permutation. -/
theorem ore_unique_factorization_skewPoly :
    (∀ f : SkewPoly σ, 1 ≤ f.natDegree →
      ∃ L₁ : List (SkewPoly σ), (∀ p ∈ L₁, IsIrreducible p) ∧ L₁.prod = f) ∧
    (∀ L₁ L₂ : List (SkewPoly σ), (∀ p ∈ L₁, IsIrreducible p) →
      (∀ p ∈ L₂, IsIrreducible p) → L₁.prod = L₂.prod →
      L₁.length = L₂.length ∧
        ∃ e : Fin L₁.length ≃ Fin L₂.length,
          ∀ i : Fin L₁.length, IsSimilar (L₁[i]) (L₂[e i]) ∧
            (L₁[i]).natDegree = (L₂[e i]).natDegree) :=
  ⟨fun _ hf ↦ exists_prod_isIrreducible hf, fun L₁ L₂ h₁ h₂ hp ↦ by
    obtain ⟨hlen, e, he⟩ := ore_unique_factorization h₁ h₂ hp
    exact ⟨hlen, e, fun i ↦ ⟨he i, (he i).natDegree_eq⟩⟩⟩

end Proposition2_9AndOreUFD

end Papers.arxiv_2507_17571
