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

public import Papers.arxiv_2507_17571.SkewPolycyclicCodes
public import Papers.arxiv_2507_17571.RankSingleton

/-!
# Petit-Algebra Scaling Automorphisms and Isometric Code Transport

This module formalizes scaling automorphisms of skew polynomial rings, Petit quotient algebras,
metric-preserving Petit-algebra isomorphisms, and isometric transport of right skew polycyclic
codes from the opening of Section 4 and Appendix Section 6.1 of Hassan Ou-azzou, Anna-Lena
Horlemann, and Nuh Aydin, *Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields*
(`arXiv:2507.17571v2`).

## Main declarations

- `scaleSkewPoly`, `scaleSkewPolyEquiv`, `normPowerVec`: scaling endomorphism and automorphism
  $\tilde{\Psi}_\alpha(f(x)) = f(\alpha x)$ of $F[x; \sigma]$ and skew norm power vectors.
- `quotToMod`, `quotToVec`, `petitMul`, `scaleQuotLinearMap`, `scaleQuotEquiv`: Petit quotient
  multiplication and remainder-compatible scaling linear maps and equivalences.
- `IsPetitIsometry`, `IsPetitHammingIsometry`, `IsPetitRankIsometry`, `MonicSkewPolyOfDeg`,
  `IsPetitIsoEquiv`, `isEquivalence_isPetitIsoEquiv`: metric-preserving Petit-algebra isomorphisms
  and equivalence of monic degree-$n$ skew polynomials.
- `schurNormPowerEquiv`, `isRightSkewPolycyclicCode_map_schurNormPowerEquiv`,
  `isRightSkewPolycyclicCode_map_schurNormPowerEquiv_rank`: Schur norm-power code equivalences in
  the Hamming and rank metrics.

## Source correspondence

- Remark 2.23(1)–(2) & Section 4.0 scaling morphisms (`Version_2.tex:819-827, 1247-1256`):
  `scaleSkewPoly`, `scaleSkewPolyEquiv`, `scaleSkewPoly_modulusPoly_eq_C_mul_iff`, `scaleQuotEquiv`,
  `scaleQuotEquiv_petitMul`, `quotToVec_scaleQuotEquiv`, `scaleQuotLinearMap_petitMul_iff`,
  `isRightSkewPolycyclicCode_map_schurNormPowerEquiv`,
  `isRightSkewPolycyclicCode_map_schurNormPowerEquiv_rank`.
- Definition 4.1 (`\label{FqIso}`, `Version_2.tex:1192-1202`): `IsPetitIsometry`,
  `IsPetitHammingIsometry`, `IsPetitRankIsometry`, `IsPetitIsoEquiv`.
- Proposition 4.2 & Appendix §6.1 (`\label{ProofEquiv}`, `Version_2.tex:1206-1216, 2304-2339`):
  `MonicSkewPolyOfDeg`, `IsPetitIsometry.refl`, `IsPetitIsometry.symm`, `IsPetitIsometry.trans`,
  `isEquivalence_isPetitIsoEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

/-! ### Petit-algebra scaling automorphisms -/

section ScalingAutomorphism

variable {k F : Type*} [CommSemiring k] [CommRing F] [Algebra k F] (σ : F →ₐ[k] F)

theorem scaleSkewPoly_oreRel (α : F) (r : F) :
    (C (σ := σ) (δ := 0) α * X) * CRingHom r =
      CRingHom (σ r) * (C α * X) + CRingHom ((0 : TauCeti.SigmaDerivation σ) r) := by
  simp only [CRingHom_eq_C, TauCeti.SigmaDerivation.coe_zero, Pi.zero_apply, map_zero, add_zero]
  rw [mul_assoc, X_mul_C_zero, ← mul_assoc, ← C_mul, mul_comm α (σ r), C_mul, mul_assoc]

/-- The scaling ring endomorphism $\tilde{\Psi}_\alpha : F[x; \sigma] \to F[x; \sigma]$ sending
$C(c) \mapsto C(c)$ and $X \mapsto C(\alpha) X$ ($f(x) \mapsto f(\alpha x)$). -/
def scaleSkewPoly (α : F) : SkewPoly σ →+* SkewPoly σ :=
  lift CRingHom (C α * X) (scaleSkewPoly_oreRel σ α)

@[simp, grind =]
theorem scaleSkewPoly_C (α c : F) : scaleSkewPoly σ α (C c) = C c := by
  rw [scaleSkewPoly, lift_C, CRingHom_eq_C]

@[simp, grind =]
theorem scaleSkewPoly_X (α : F) : scaleSkewPoly σ α X = C α * X :=
  lift_X CRingHom (C α * X) (scaleSkewPoly_oreRel σ α)

theorem scaleSkewPoly_C_mul (α c : F) (p : SkewPoly σ) :
    scaleSkewPoly σ α (C c * p) = C c * scaleSkewPoly σ α p := by
  rw [map_mul, scaleSkewPoly_C]

theorem scaleSkewPoly_smul (α c : F) (p : SkewPoly σ) :
    scaleSkewPoly σ α (c • p) = c • scaleSkewPoly σ α p := by
  rw [smul_eq_C_mul, smul_eq_C_mul, scaleSkewPoly_C_mul]

/-- In $F[x; \sigma]$ over a commutative ring $F$, $(C(\alpha) X)^i = C(N_i^\sigma(\alpha)) X^i$. -/
theorem C_mul_X_pow_eq_C_normPower_mul_X_pow (α : F) (i : ℕ) :
    (C (σ := σ) (δ := 0) α * X) ^ i = C (normPower σ 0 α i) * X ^ i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ, ih, mul_assoc, ← mul_assoc (X ^ i), X_pow_mul_C_zero, mul_assoc (C _),
      ← mul_assoc (C _), ← C_mul]
    have hnorm : normPower σ 0 α i * (σ : F → F)^[i] α = normPower σ 0 α (i + 1) := by
      simpa using (normPower_zero_add_comm σ α i 1).symm
    rw [hnorm, pow_succ]

@[simp, grind =]
theorem scaleSkewPoly_X_pow (α : F) (i : ℕ) :
    scaleSkewPoly σ α ((X : SkewPoly σ) ^ i) = C (normPower σ 0 α i) * X ^ i := by
  rw [map_pow, scaleSkewPoly_X, C_mul_X_pow_eq_C_normPower_mul_X_pow]

@[simp, grind =]
theorem scaleSkewPoly_monomial (α : F) (i : ℕ) (c : F) :
    scaleSkewPoly σ α (monomial i c) = monomial i (c * normPower σ 0 α i) := by
  rw [← C_mul_X_pow_eq_monomial, map_mul, scaleSkewPoly_C, scaleSkewPoly_X_pow, ← mul_assoc,
    ← C_mul, C_mul_X_pow_eq_monomial]

@[simp, grind =]
theorem coeff_scaleSkewPoly (α : F) (p : SkewPoly σ) (i : ℕ) :
    coeff (scaleSkewPoly σ α p) i = coeff p i * normPower σ 0 α i := by
  induction p using induction_on with
  | zero => simp
  | add m c q _ _ ih =>
    rw [map_add, coeff_add, coeff_add, ih, scaleSkewPoly_monomial, coeff_monomial, coeff_monomial]
    split_ifs with h
    · subst h; rw [add_mul]
    · simp

@[simp, grind =]
theorem scaleSkewPoly_one : scaleSkewPoly σ (1 : F) = RingHom.id (SkewPoly σ) := by
  ext p i; rw [coeff_scaleSkewPoly, normPower_one_arg, mul_one, RingHom.id_apply]

theorem scaleSkewPoly_apply_one (p : SkewPoly σ) : scaleSkewPoly σ (1 : F) p = p := by
  rw [scaleSkewPoly_one, RingHom.id_apply]

theorem scaleSkewPoly_mul (α β : F) :
    scaleSkewPoly σ (α * β) = (scaleSkewPoly σ β).comp (scaleSkewPoly σ α) := by
  ext p i; simp [coeff_scaleSkewPoly, normPower_mul, mul_assoc]

theorem scaleSkewPoly_comp_apply (α β : F) (p : SkewPoly σ) :
    scaleSkewPoly σ β (scaleSkewPoly σ α p) = scaleSkewPoly σ (α * β) p := by
  rw [scaleSkewPoly_mul, RingHom.comp_apply]

/-- The skew norm vector $(1, N_1^\sigma(\alpha), \ldots, N_{n-1}^\sigma(\alpha)) \in F^n$. -/
def normPowerVec (n : ℕ) (α : F) : Fin n → F := fun i ↦ normPower σ 0 α (i : ℕ)

@[simp, grind =]
theorem normPowerVec_apply (n : ℕ) (α : F) (i : Fin n) :
    normPowerVec σ n α i = normPower σ 0 α (i : ℕ) := rfl

/-- For $\alpha \in F^\times$, `scaleSkewPolyEquiv σ α` is a ring automorphism of
$F[x; \sigma]$ with inverse `scaleSkewPolyEquiv σ α⁻¹`. -/
def scaleSkewPolyEquiv (α : Fˣ) : SkewPoly σ ≃+* SkewPoly σ :=
  RingEquiv.ofRingHom (scaleSkewPoly σ (α : F)) (scaleSkewPoly σ ((α⁻¹ : Fˣ) : F))
    (by rw [← scaleSkewPoly_mul, Units.inv_mul, scaleSkewPoly_one])
    (by rw [← scaleSkewPoly_mul, Units.mul_inv, scaleSkewPoly_one])

@[simp, grind =]
theorem scaleSkewPolyEquiv_apply (α : Fˣ) (p : SkewPoly σ) :
    scaleSkewPolyEquiv σ α p = scaleSkewPoly σ (α : F) p := rfl

@[simp, grind =]
theorem scaleSkewPolyEquiv_symm (α : Fˣ) :
    (scaleSkewPolyEquiv σ α).symm = scaleSkewPolyEquiv σ α⁻¹ := rfl

end ScalingAutomorphism

/-! ### Petit quotient algebras, remainder descent, and isometric code transport -/

section FieldScalingAndPetitAlgebra

variable {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] (σ : F →ₐ[k] F)

theorem scaleSkewPoly_eq_zero_iff {α : F} (hα : α ≠ 0) {p : SkewPoly σ} :
    scaleSkewPoly σ α p = 0 ↔ p = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, map_zero]⟩
  ext i
  have hi := congrArg (fun q ↦ coeff q i) h
  rw [coeff_scaleSkewPoly, coeff_zero] at hi
  rw [coeff_zero]; exact (mul_eq_zero.mp hi).resolve_right (normPower_ne_zero σ hα i)

@[simp, grind =]
theorem natDegree_scaleSkewPoly_of_ne_zero {α : F} (hα : α ≠ 0) (p : SkewPoly σ) :
    (scaleSkewPoly σ α p).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · subst hp; simp
  · refine le_antisymm (natDegree_le_iff.mpr fun i hi ↦ ?_) (le_natDegree_of_ne_zero ?_)
    · rw [coeff_scaleSkewPoly, coeff_eq_zero_of_natDegree_lt hi, zero_mul]
    · rw [coeff_scaleSkewPoly, ← leadingCoeff_def]
      exact mul_ne_zero (leadingCoeff_eq_zero.not.mpr hp) (normPower_ne_zero σ hα p.natDegree)

@[simp, grind =]
theorem scaleSkewPoly_vecToSkewPoly {n : ℕ} (α : F) (v : Fin n → F) :
    scaleSkewPoly σ α (vecToSkewPoly σ v) = vecToSkewPoly σ (schurMul v (normPowerVec σ n α)) := by
  ext j; rw [coeff_scaleSkewPoly, coeff_vecToSkewPoly, coeff_vecToSkewPoly]
  split_ifs with h
  · rfl
  · exact zero_mul _

theorem scaleSkewPoly_modulusPoly {n : ℕ} (α : F) (b : Fin n → F) :
    scaleSkewPoly σ α (modulusPoly σ b) =
      C (normPower σ 0 α n) * X ^ n - vecToSkewPoly σ (schurMul b (normPowerVec σ n α)) := by
  rw [modulusPoly_def, map_sub, scaleSkewPoly_X_pow, scaleSkewPoly_vecToSkewPoly]

theorem scaleSkewPoly_trinomialModulus (n ℓ : ℕ) (α b₀ bℓ : F) :
    scaleSkewPoly σ α (trinomialModulus σ n ℓ b₀ bℓ) =
      C (normPower σ 0 α n) * X ^ n - C (bℓ * normPower σ 0 α ℓ) * X ^ ℓ - C b₀ := by
  rw [trinomialModulus_def, map_sub, map_sub, scaleSkewPoly_X_pow, map_mul, scaleSkewPoly_C,
    scaleSkewPoly_X_pow, scaleSkewPoly_C, ← mul_assoc, ← C_mul]

/-- Characterization of when $\tilde{\Psi}_\alpha(x^n - \vec{b}(x)) = C(N_n^\sigma(\alpha))
(x^n - \vec{a}(x))$ holds for $a, b \in F^n$ and $\alpha \in F^\times$. -/
theorem scaleSkewPoly_modulusPoly_eq_C_mul_iff {n : ℕ} {α : F} (hα : α ≠ 0) (a b : Fin n → F) :
    scaleSkewPoly σ α (modulusPoly σ b) = C (normPower σ 0 α n) * modulusPoly σ a ↔
      ∀ i : Fin n, a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] α) (n - (i : ℕ)) = b i := by
  have hcoord : ∀ i : Fin n, a i * normPower σ 0 α n = b i * normPower σ 0 α (i : ℕ) ↔
      a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] α) (n - (i : ℕ)) = b i := fun i ↦ by
    rw [← normPower_mul_inv_eq_sub σ hα (le_of_lt i.2), ← mul_assoc, normPower_inv]
    have hni : normPower σ 0 α (i : ℕ) ≠ 0 := normPower_ne_zero σ hα (i : ℕ)
    exact ⟨fun h ↦ by rw [h, mul_assoc, mul_inv_cancel₀ hni, mul_one],
      fun h ↦ by rw [← h, mul_assoc, inv_mul_cancel₀ hni, mul_one]⟩
  constructor
  · intro h i; refine (hcoord i).mp ?_
    have hi := congrArg (fun p ↦ coeff p (i : ℕ)) h
    have hne : n ≠ (i : ℕ) := ne_of_gt i.2
    simpa [modulusPoly_def, coeff_scaleSkewPoly, coeff_vecToSkewPoly, i.2, hne, mul_comm] using
      hi.symm
  · intro h; ext j
    by_cases hjn : j = n
    · rw [hjn]; simp [modulusPoly_def, coeff_vecToSkewPoly]
    · by_cases hj : j < n
      · have hne : n ≠ j := Ne.symm hjn
        have hij := (hcoord ⟨j, hj⟩).mpr (h ⟨j, hj⟩)
        simpa [modulusPoly_def, coeff_scaleSkewPoly, coeff_vecToSkewPoly, hj, hne, mul_comm] using
          congrArg Neg.neg hij.symm
      · have hne : n ≠ j := Ne.symm hjn
        simp [modulusPoly_def, coeff_vecToSkewPoly, hj, hne]

/-- Trinomial specialization of `scaleSkewPoly_modulusPoly_eq_C_mul_iff`: for $0 < \ell < n$ and
$\alpha \ne 0$, $\tilde{\Psi}_\alpha(x^n - b_\ell x^\ell - b_0) =
C(N_n^\sigma(\alpha))(x^n - a_\ell x^\ell - a_0)$ holds iff $a_0 N_n^\sigma(\alpha) = b_0$ and
$a_\ell N_{n-\ell}^\sigma(\sigma^\ell(\alpha)) = b_\ell$. -/
theorem scaleSkewPoly_trinomialModulus_eq_C_mul_iff {n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < n)
    {α : F} (hα : α ≠ 0) (a₀ aℓ b₀ bℓ : F) :
    scaleSkewPoly σ α (trinomialModulus σ n ℓ b₀ bℓ) =
        C (normPower σ 0 α n) * trinomialModulus σ n ℓ a₀ aℓ ↔
      a₀ * normPower σ 0 α n = b₀ ∧
        aℓ * normPower σ 0 ((σ : F → F)^[ℓ] α) (n - ℓ) = bℓ := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
  rw [← modulusPoly_trinomialVec σ h0 hℓ b₀ bℓ, ← modulusPoly_trinomialVec σ h0 hℓ a₀ aℓ,
    scaleSkewPoly_modulusPoly_eq_C_mul_iff σ hα]
  constructor
  · intro h
    have h0'' := h ⟨0, lt_trans h0 hℓ⟩
    change (if (0 : ℕ) = 0 then a₀ else _) * normPower σ 0 ((σ : F → F)^[0] α) (n - 0) =
      (if (0 : ℕ) = 0 then b₀ else _) at h0''
    have hℓ'' := h ⟨ℓ, hℓ⟩
    change (if ℓ = 0 then a₀ else if ℓ = ℓ then aℓ else 0) * _ =
      (if ℓ = 0 then b₀ else if ℓ = ℓ then bℓ else 0) at hℓ''
    exact ⟨by simpa using h0'', by simpa [Ne.symm (ne_of_lt h0)] using hℓ''⟩
  · rintro ⟨ha0, haℓ⟩ ⟨i, hi⟩
    change (if (i : ℕ) = 0 then a₀ else if (i : ℕ) = ℓ then aℓ else 0) *
        normPower σ 0 ((σ : F → F)^[(i : ℕ)] α) (n - (i : ℕ)) =
      if (i : ℕ) = 0 then b₀ else if (i : ℕ) = ℓ then bℓ else 0
    split_ifs with hi0 hiℓ
    · subst hi0; simpa using ha0
    · subst hiℓ; exact haℓ
    · exact zero_mul _

/-- Compatibility of `scaleSkewPoly σ α` with right Euclidean division `modByUnit` and `divByUnit`
when `scaleSkewPoly σ α f₂ = C c * f₁` for degree-$n$ divisors $f_1, f_2$ and $\alpha \ne 0$. -/
theorem scaleSkewPoly_divByUnit_and_modByUnit {f₁ f₂ : SkewPoly σ}
    (hf₁ : IsUnit f₁.leadingCoeff) (hf₂ : IsUnit f₂.leadingCoeff)
    (hdeg : f₁.natDegree = f₂.natDegree) {α c : F} (hα : α ≠ 0)
    (hscale : scaleSkewPoly σ α f₂ = C c * f₁) (p : SkewPoly σ) :
    scaleSkewPoly σ α (divByUnit p hf₂) * C c = divByUnit (scaleSkewPoly σ α p) hf₁ ∧
      scaleSkewPoly σ α (modByUnit p hf₂) = modByUnit (scaleSkewPoly σ α p) hf₁ := by
  refine eq_divByUnit_and_modByUnit_of_eq hf₁ ?_ ?_
  · conv_lhs => rw [← divByUnit_mul_add_modByUnit p hf₂]
    rw [map_add, map_mul, hscale, ← mul_assoc]
  · rcases modByUnit_eq_zero_or_natDegree_lt p hf₂ with h0 | hlt
    · left; rw [h0, map_zero]
    · right; rw [natDegree_scaleSkewPoly_of_ne_zero σ hα, hdeg]; exact hlt

theorem scaleSkewPoly_modByUnit {f₁ f₂ : SkewPoly σ}
    (hf₁ : IsUnit f₁.leadingCoeff) (hf₂ : IsUnit f₂.leadingCoeff)
    (hdeg : f₁.natDegree = f₂.natDegree) {α c : F} (hα : α ≠ 0)
    (hscale : scaleSkewPoly σ α f₂ = C c * f₁) (p : SkewPoly σ) :
    scaleSkewPoly σ α (modByUnit p hf₂) = modByUnit (scaleSkewPoly σ α p) hf₁ :=
  (scaleSkewPoly_divByUnit_and_modByUnit σ hf₁ hf₂ hdeg hα hscale p).2

/-- Remainder stability under additions of left multiples of `f`. -/
theorem modByUnit_eq_of_sub_mem_span {f p q : SkewPoly σ} (hf : IsUnit f.leadingCoeff)
    (h : p - q ∈ Ideal.span ({f} : Set (SkewPoly σ))) :
    modByUnit p hf = modByUnit q hf := by
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp h
  have hp : p = (divByUnit q hf + s) * f + modByUnit q hf := by
    calc p = q + (p - q) := (add_sub_cancel q p).symm
      _ = (divByUnit q hf * f + modByUnit q hf) + s * f := by rw [divByUnit_mul_add_modByUnit, hs]
      _ = (divByUnit q hf + s) * f + modByUnit q hf := by rw [add_mul]; abel
  exact (eq_divByUnit_and_modByUnit_of_eq hf hp (modByUnit_eq_zero_or_natDegree_lt q hf)).2.symm

@[scoped simp, scoped grind =]
theorem modByUnit_of_natDegree_lt {f p : SkewPoly σ} (hf : IsUnit f.leadingCoeff)
    (hp : p = 0 ∨ p.natDegree < f.natDegree) :
    modByUnit p hf = p :=
  (eq_divByUnit_and_modByUnit_of_eq hf (s := 0) (by simp) hp).2.symm

@[scoped simp]
theorem modByUnit_modByUnit {f : SkewPoly σ} (hf : IsUnit f.leadingCoeff) (p : SkewPoly σ) :
    modByUnit (modByUnit p hf) hf = modByUnit p hf :=
  modByUnit_of_natDegree_lt σ hf (modByUnit_eq_zero_or_natDegree_lt p hf)

@[scoped simp]
theorem quotient_mk_modByUnit {f : SkewPoly σ} (hf : IsUnit f.leadingCoeff) (p : SkewPoly σ) :
    (Submodule.Quotient.mk (modByUnit p hf) : SkewPoly σ ⧸ Ideal.span ({f} : Set (SkewPoly σ))) =
      Submodule.Quotient.mk p := by
  rw [Submodule.Quotient.eq]
  have hsub : modByUnit p hf - p = -(divByUnit p hf * f) := sub_eq_of_eq_add <| by
    calc modByUnit p hf = -(divByUnit p hf * f) + (divByUnit p hf * f + modByUnit p hf) := by abel
      _ = -(divByUnit p hf * f) + p := by rw [divByUnit_mul_add_modByUnit]
  rw [hsub]; exact Submodule.neg_mem _ (Ideal.mem_span_singleton'.mpr ⟨_, rfl⟩)

/-- Canonical remainder representative $R_f \to_F F[x; \sigma]$ sending
$\bar{p} \mapsto p \bmod_r f$ for a unit-leading divisor $f \in F[x; \sigma]$. -/
def quotToMod {f : SkewPoly σ} (hf : IsUnit f.leadingCoeff) :
    (SkewPoly σ ⧸ Ideal.span ({f} : Set (SkewPoly σ))) →ₗ[F] SkewPoly σ where
  toFun := Quotient.lift (fun p ↦ modByUnit p hf) fun _ _ hpq ↦
    modByUnit_eq_of_sub_mem_span σ hf ((Submodule.quotientRel_def _).mp hpq)
  map_add' := by
    rintro ⟨p⟩ ⟨q⟩
    change modByUnit (p + q) hf = modByUnit p hf + modByUnit q hf
    have hsum : p + q = (divByUnit p hf + divByUnit q hf) * f +
        (modByUnit p hf + modByUnit q hf) := by
      conv_lhs => rw [← divByUnit_mul_add_modByUnit p hf, ← divByUnit_mul_add_modByUnit q hf]
      rw [add_mul]; abel
    have hdeg : modByUnit p hf + modByUnit q hf = 0 ∨
        (modByUnit p hf + modByUnit q hf).natDegree < f.natDegree := by
      by_cases h0 : modByUnit p hf + modByUnit q hf = 0
      · exact Or.inl h0
      · right
        rcases modByUnit_eq_zero_or_natDegree_lt p hf with hp0 | hplt
        · rw [hp0, zero_add] at h0 ⊢; exact (modByUnit_eq_zero_or_natDegree_lt q hf).resolve_left h0
        · rcases modByUnit_eq_zero_or_natDegree_lt q hf with hq0 | hqlt
          · rw [hq0, add_zero]; exact hplt
          · exact (natDegree_add_le _ _).trans_lt (max_lt hplt hqlt)
    exact (eq_divByUnit_and_modByUnit_of_eq hf hsum hdeg).2.symm
  map_smul' := by
    rintro c ⟨p⟩
    change modByUnit (c • p) hf = c • modByUnit p hf
    have hsmul : c • p = (c • divByUnit p hf) * f + c • modByUnit p hf := by
      conv_lhs => rw [← divByUnit_mul_add_modByUnit p hf]
      rw [smul_add, smul_mul_assoc]
    have hdeg : c • modByUnit p hf = 0 ∨ (c • modByUnit p hf).natDegree < f.natDegree := by
      by_cases hc : c = 0
      · left; simp [hc]
      · rcases modByUnit_eq_zero_or_natDegree_lt p hf with hp0 | hplt
        · left; simp [hp0]
        · right; refine (natDegree_le_iff.mpr fun j hj ↦ ?_).trans_lt hplt
          rw [coeff_smul, smul_eq_mul, coeff_eq_zero_of_natDegree_lt hj, mul_zero]
    exact (eq_divByUnit_and_modByUnit_of_eq hf hsmul hdeg).2.symm

@[simp, grind =]
theorem quotToMod_mk {f : SkewPoly σ} (hf : IsUnit f.leadingCoeff) (p : SkewPoly σ) :
    quotToMod σ hf (Submodule.Quotient.mk p) = modByUnit p hf := rfl

@[simp]
theorem mk_quotToMod {f : SkewPoly σ} (hf : IsUnit f.leadingCoeff)
    (x : SkewPoly σ ⧸ Ideal.span ({f} : Set (SkewPoly σ))) :
    Submodule.Quotient.mk (quotToMod σ hf x) = x := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x; exact quotient_mk_modByUnit σ hf p

/-- Vector coordinate extraction $R_f \to_F F^n$ sending $\bar{p} \mapsto \mathrm{skewPolyToVec}\ n\
(p \bmod_r f)$. -/
def quotToVec {f : SkewPoly σ} (hf : IsUnit f.leadingCoeff) (n : ℕ) :
    (SkewPoly σ ⧸ Ideal.span ({f} : Set (SkewPoly σ))) →ₗ[F] (Fin n → F) where
  toFun x := skewPolyToVec σ n (quotToMod σ hf x)
  map_add' x y := by
    ext i; change coeff (quotToMod σ hf (x + y)) i = coeff (quotToMod σ hf x) i +
      coeff (quotToMod σ hf y) i; rw [map_add, coeff_add]
  map_smul' c x := by
    ext i; change coeff (quotToMod σ hf (c • x)) i = c * coeff (quotToMod σ hf x) i
    rw [map_smul, coeff_smul, smul_eq_mul]

@[simp, grind =]
theorem quotToVec_mk {f : SkewPoly σ} (hf : IsUnit f.leadingCoeff) (n : ℕ) (p : SkewPoly σ) :
    quotToVec σ hf n (Submodule.Quotient.mk p) = skewPolyToVec σ n (modByUnit p hf) := rfl

theorem quotToVec_vecToQuotEquiv {n : ℕ} [NeZero n] (a v : Fin n → F) :
    quotToVec σ (monic_modulusPoly σ a).isUnit_leadingCoeff n (vecToQuotEquiv σ a v) = v := by
  rw [vecToQuotEquiv_apply, quotToVec_mk, modByUnit_of_natDegree_lt, skewPolyToVec_vecToSkewPoly]
  right; rw [natDegree_modulusPoly]; exact natDegree_vecToSkewPoly_lt σ v

@[simp, grind =]
theorem vecToQuotEquiv_symm_eq_quotToVec {n : ℕ} [NeZero n] (a : Fin n → F)
    (x : SkewPoly σ ⧸ Ideal.span ({modulusPoly σ a} : Set (SkewPoly σ))) :
    (vecToQuotEquiv σ a).symm x = quotToVec σ (monic_modulusPoly σ a).isUnit_leadingCoeff n x := by
  obtain ⟨v, rfl⟩ := (vecToQuotEquiv σ a).surjective x
  rw [LinearEquiv.symm_apply_apply, quotToVec_vecToQuotEquiv]

/-- Petit algebra multiplication on $R_f = F[x; \sigma] / \langle f \rangle$, defined via the
remainder product $\bar{p} \star_f \bar{q} = \overline{(p \bmod_r f)(q \bmod_r f)}$. -/
def petitMul {f : SkewPoly σ} (hf : IsUnit f.leadingCoeff)
    (x y : SkewPoly σ ⧸ Ideal.span ({f} : Set (SkewPoly σ))) :
    SkewPoly σ ⧸ Ideal.span ({f} : Set (SkewPoly σ)) :=
  Submodule.Quotient.mk (quotToMod σ hf x * quotToMod σ hf y)

@[simp, grind =]
theorem petitMul_mk {f : SkewPoly σ} (hf : IsUnit f.leadingCoeff) (p q : SkewPoly σ) :
    petitMul σ hf (Submodule.Quotient.mk p) (Submodule.Quotient.mk q) =
      Submodule.Quotient.mk (modByUnit p hf * modByUnit q hf) := rfl

/-- The $F$-linear map $R_{f_2} \to_F R_{f_1}$ sending $\bar{p} \mapsto
\overline{\tilde{\Psi}_\alpha(p \bmod_r f_2)}$. -/
def scaleQuotLinearMap (f₁ : SkewPoly σ) {f₂ : SkewPoly σ} (hf₂ : IsUnit f₂.leadingCoeff)
    (α : F) :
    (SkewPoly σ ⧸ Ideal.span ({f₂} : Set (SkewPoly σ))) →ₗ[F]
      (SkewPoly σ ⧸ Ideal.span ({f₁} : Set (SkewPoly σ))) where
  toFun x := Submodule.Quotient.mk (scaleSkewPoly σ α (quotToMod σ hf₂ x))
  map_add' x y := by rw [map_add, map_add, Submodule.Quotient.mk_add]
  map_smul' r x := by rw [map_smul, scaleSkewPoly_smul, RingHom.id_apply]; rfl

theorem scaleQuotLinearMap_mk {f₁ f₂ : SkewPoly σ}
    (hf₁ : IsUnit f₁.leadingCoeff) (hf₂ : IsUnit f₂.leadingCoeff)
    (hdeg : f₁.natDegree = f₂.natDegree) {α c : F} (hα : α ≠ 0)
    (hscale : scaleSkewPoly σ α f₂ = C c * f₁) (p : SkewPoly σ) :
    scaleQuotLinearMap σ f₁ hf₂ α (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (scaleSkewPoly σ α p) := by
  change Submodule.Quotient.mk (scaleSkewPoly σ α (modByUnit p hf₂)) =
    Submodule.Quotient.mk (scaleSkewPoly σ α p)
  rw [scaleSkewPoly_modByUnit σ hf₁ hf₂ hdeg hα hscale, quotient_mk_modByUnit]

/-- The $F$-linear equivalence $\varphi_\alpha : R_{f_2} \simeq_F R_{f_1}$ induced by
`scaleSkewPoly σ α` when `scaleSkewPoly σ α f₂ = C c * f₁`. -/
def scaleQuotEquiv {f₁ f₂ : SkewPoly σ}
    (hf₁ : IsUnit f₁.leadingCoeff) (hf₂ : IsUnit f₂.leadingCoeff)
    (hdeg : f₁.natDegree = f₂.natDegree) {α c : F} (hα : α ≠ 0) (hc : c ≠ 0)
    (hscale : scaleSkewPoly σ α f₂ = C c * f₁) :
    (SkewPoly σ ⧸ Ideal.span ({f₂} : Set (SkewPoly σ))) ≃ₗ[F]
      (SkewPoly σ ⧸ Ideal.span ({f₁} : Set (SkewPoly σ))) := by
  have hinv_scale : scaleSkewPoly σ α⁻¹ f₁ = C c⁻¹ * f₂ := by
    have h1 := congrArg (scaleSkewPoly σ α⁻¹) hscale
    rw [scaleSkewPoly_comp_apply, mul_inv_cancel₀ hα, scaleSkewPoly_apply_one, map_mul,
      scaleSkewPoly_C] at h1
    rw [h1, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hc, C_one, one_mul]
  exact LinearEquiv.ofLinearMap (scaleQuotLinearMap σ f₁ hf₂ α) (scaleQuotLinearMap σ f₂ hf₁ α⁻¹)
    (LinearMap.ext fun x ↦ by
      obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        scaleQuotLinearMap_mk σ hf₂ hf₁ hdeg.symm (inv_ne_zero hα) hinv_scale,
        scaleQuotLinearMap_mk σ hf₁ hf₂ hdeg hα hscale,
        scaleSkewPoly_comp_apply, inv_mul_cancel₀ hα, scaleSkewPoly_apply_one])
    (LinearMap.ext fun x ↦ by
      obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      rw [LinearMap.comp_apply, LinearMap.id_apply,
        scaleQuotLinearMap_mk σ hf₁ hf₂ hdeg hα hscale,
        scaleQuotLinearMap_mk σ hf₂ hf₁ hdeg.symm (inv_ne_zero hα) hinv_scale,
        scaleSkewPoly_comp_apply, mul_inv_cancel₀ hα, scaleSkewPoly_apply_one])

@[simp, grind =]
theorem scaleQuotEquiv_mk {f₁ f₂ : SkewPoly σ}
    (hf₁ : IsUnit f₁.leadingCoeff) (hf₂ : IsUnit f₂.leadingCoeff)
    (hdeg : f₁.natDegree = f₂.natDegree) {α c : F} (hα : α ≠ 0) (hc : c ≠ 0)
    (hscale : scaleSkewPoly σ α f₂ = C c * f₁) (p : SkewPoly σ) :
    scaleQuotEquiv σ hf₁ hf₂ hdeg hα hc hscale (Submodule.Quotient.mk p) =
      Submodule.Quotient.mk (scaleSkewPoly σ α p) :=
  scaleQuotLinearMap_mk σ hf₁ hf₂ hdeg hα hscale p

/-- `scaleQuotEquiv` is a Petit-algebra isomorphism:
$\varphi_\alpha(x \star_{f_2} y) = \varphi_\alpha(x) \star_{f_1} \varphi_\alpha(y)$. -/
theorem scaleQuotEquiv_petitMul {f₁ f₂ : SkewPoly σ}
    (hf₁ : IsUnit f₁.leadingCoeff) (hf₂ : IsUnit f₂.leadingCoeff)
    (hdeg : f₁.natDegree = f₂.natDegree) {α c : F} (hα : α ≠ 0) (hc : c ≠ 0)
    (hscale : scaleSkewPoly σ α f₂ = C c * f₁)
    (x y : SkewPoly σ ⧸ Ideal.span ({f₂} : Set (SkewPoly σ))) :
    scaleQuotEquiv σ hf₁ hf₂ hdeg hα hc hscale (petitMul σ hf₂ x y) =
      petitMul σ hf₁ (scaleQuotEquiv σ hf₁ hf₂ hdeg hα hc hscale x)
        (scaleQuotEquiv σ hf₁ hf₂ hdeg hα hc hscale y) := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  rw [petitMul_mk, scaleQuotEquiv_mk, scaleQuotEquiv_mk, scaleQuotEquiv_mk, petitMul_mk,
    map_mul, scaleSkewPoly_modByUnit σ hf₁ hf₂ hdeg hα hscale p,
    scaleSkewPoly_modByUnit σ hf₁ hf₂ hdeg hα hscale q]

/-- Under `quotToVec`, `scaleQuotEquiv` acts on coordinate vectors $v \in F^n$ by componentwise
Schur multiplication by `normPowerVec σ n α`. -/
theorem quotToVec_scaleQuotEquiv {f₁ f₂ : SkewPoly σ}
    (hf₁ : IsUnit f₁.leadingCoeff) (hf₂ : IsUnit f₂.leadingCoeff)
    (hdeg : f₁.natDegree = f₂.natDegree) {α c : F} (hα : α ≠ 0) (hc : c ≠ 0)
    (hscale : scaleSkewPoly σ α f₂ = C c * f₁) (n : ℕ)
    (x : SkewPoly σ ⧸ Ideal.span ({f₂} : Set (SkewPoly σ))) :
    quotToVec σ hf₁ n (scaleQuotEquiv σ hf₁ hf₂ hdeg hα hc hscale x) =
      schurMul (quotToVec σ hf₂ n x) (normPowerVec σ n α) := by
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  ext i
  rw [scaleQuotEquiv_mk]
  change coeff (modByUnit (scaleSkewPoly σ α p) hf₁) (i : ℕ) =
    coeff (modByUnit p hf₂) (i : ℕ) * normPower σ 0 α (i : ℕ)
  rw [← scaleSkewPoly_modByUnit σ hf₁ hf₂ hdeg hα hscale p, coeff_scaleSkewPoly]

/-- An $F$-linear isomorphism $\varphi : R_{f_2} \simeq_F R_{f_1}$ between the Petit quotient
algebras of degree-$n$ skew polynomials $f_1, f_2 \in F[x; \sigma]$ is an *$F$-morphism isometry*
with respect to a distance $d : F^n \to F^n \to \mathbb{N}$ if it preserves Petit multiplication
and preserves $d$ under `quotToVec`. -/
def IsPetitIsometry {n : ℕ} (d : (Fin n → F) → (Fin n → F) → ℕ)
    {f₁ f₂ : SkewPoly σ} (hf₁ : IsUnit f₁.leadingCoeff) (hf₂ : IsUnit f₂.leadingCoeff)
    (φ : (SkewPoly σ ⧸ Ideal.span ({f₂} : Set (SkewPoly σ))) ≃ₗ[F]
      (SkewPoly σ ⧸ Ideal.span ({f₁} : Set (SkewPoly σ)))) : Prop :=
  (∀ x y, φ (petitMul σ hf₂ x y) = petitMul σ hf₁ (φ x) (φ y)) ∧
    (∀ x y, d (quotToVec σ hf₁ n (φ x)) (quotToVec σ hf₁ n (φ y)) =
      d (quotToVec σ hf₂ n x) (quotToVec σ hf₂ n y))

/-- Hamming-metric Petit-algebra isometry between quotients of degree-$n$ skew polynomials. -/
def IsPetitHammingIsometry [DecidableEq F] {n : ℕ}
    {f₁ f₂ : SkewPoly σ} (hf₁ : IsUnit f₁.leadingCoeff) (hf₂ : IsUnit f₂.leadingCoeff)
    (φ : (SkewPoly σ ⧸ Ideal.span ({f₂} : Set (SkewPoly σ))) ≃ₗ[F]
      (SkewPoly σ ⧸ Ideal.span ({f₁} : Set (SkewPoly σ)))) : Prop :=
  IsPetitIsometry σ (n := n) hammingDistance hf₁ hf₂ φ

/-- Rank-metric Petit-algebra isometry over a subfield $F_0$ between quotients of degree-$n$ skew
polynomials. -/
def IsPetitRankIsometry (F₀ : Type*) [Field F₀] [Algebra F₀ F] {n : ℕ}
    {f₁ f₂ : SkewPoly σ} (hf₁ : IsUnit f₁.leadingCoeff) (hf₂ : IsUnit f₂.leadingCoeff)
    (φ : (SkewPoly σ ⧸ Ideal.span ({f₂} : Set (SkewPoly σ))) ≃ₗ[F]
      (SkewPoly σ ⧸ Ideal.span ({f₁} : Set (SkewPoly σ)))) : Prop :=
  IsPetitIsometry σ (n := n) (rankDist F₀) hf₁ hf₂ φ

/-- The identity linear equivalence on $R_f$ is an $F$-morphism isometry. -/
theorem IsPetitIsometry.refl {n : ℕ} (d : (Fin n → F) → (Fin n → F) → ℕ)
    {f : SkewPoly σ} (hf : IsUnit f.leadingCoeff) :
    IsPetitIsometry σ d hf hf (LinearEquiv.refl F _) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- The inverse of an $F$-morphism isometry $\varphi : R_{f_2} \simeq_F R_{f_1}$ is an $F$-morphism
isometry $\varphi^{-1} : R_{f_1} \simeq_F R_{f_2}$. -/
theorem IsPetitIsometry.symm {n : ℕ} {d : (Fin n → F) → (Fin n → F) → ℕ}
    {f₁ f₂ : SkewPoly σ} {hf₁ : IsUnit f₁.leadingCoeff} {hf₂ : IsUnit f₂.leadingCoeff}
    {φ : (SkewPoly σ ⧸ Ideal.span ({f₂} : Set (SkewPoly σ))) ≃ₗ[F]
      (SkewPoly σ ⧸ Ideal.span ({f₁} : Set (SkewPoly σ)))}
    (hφ : IsPetitIsometry σ d hf₁ hf₂ φ) :
    IsPetitIsometry σ d hf₂ hf₁ φ.symm := by
  refine ⟨fun x y ↦ φ.injective ?_, fun x y ↦ ?_⟩
  · rw [φ.apply_symm_apply, hφ.1, φ.apply_symm_apply, φ.apply_symm_apply]
  · have h := hφ.2 (φ.symm x) (φ.symm y)
    rwa [φ.apply_symm_apply, φ.apply_symm_apply, eq_comm] at h

/-- The composition of two $F$-morphism isometries is an $F$-morphism isometry. -/
theorem IsPetitIsometry.trans {n : ℕ} {d : (Fin n → F) → (Fin n → F) → ℕ}
    {f₁ f₂ f₃ : SkewPoly σ} {hf₁ : IsUnit f₁.leadingCoeff}
    {hf₂ : IsUnit f₂.leadingCoeff} {hf₃ : IsUnit f₃.leadingCoeff}
    {φ₁ : (SkewPoly σ ⧸ Ideal.span ({f₂} : Set (SkewPoly σ))) ≃ₗ[F]
      (SkewPoly σ ⧸ Ideal.span ({f₁} : Set (SkewPoly σ)))}
    {φ₂ : (SkewPoly σ ⧸ Ideal.span ({f₃} : Set (SkewPoly σ))) ≃ₗ[F]
      (SkewPoly σ ⧸ Ideal.span ({f₂} : Set (SkewPoly σ)))}
    (hφ₁ : IsPetitIsometry σ d hf₁ hf₂ φ₁) (hφ₂ : IsPetitIsometry σ d hf₂ hf₃ φ₂) :
    IsPetitIsometry σ d hf₁ hf₃ (φ₂.trans φ₁) :=
  ⟨fun x y ↦ by dsimp; rw [hφ₂.1, hφ₁.1], fun x y ↦ by dsimp; rw [hφ₁.2, hφ₂.2]⟩

/-- The subtype $R_n$ of monic skew polynomials of degree $n$ in $F[x; \sigma]$. -/
abbrev MonicSkewPolyOfDeg (n : ℕ) : Type _ :=
  {f : SkewPoly σ // f.Monic ∧ f.natDegree = n}

/-- Equivalence of monic degree-$n$ skew polynomials via a $d$-preserving Petit-algebra
isomorphism. -/
def IsPetitIsoEquiv {n : ℕ} (d : (Fin n → F) → (Fin n → F) → ℕ)
    (f₁ f₂ : MonicSkewPolyOfDeg σ n) : Prop :=
  ∃ φ : (SkewPoly σ ⧸ Ideal.span ({f₂.1} : Set (SkewPoly σ))) ≃ₗ[F]
      (SkewPoly σ ⧸ Ideal.span ({f₁.1} : Set (SkewPoly σ))),
    IsPetitIsometry σ d f₁.2.1.isUnit_leadingCoeff f₂.2.1.isUnit_leadingCoeff φ

/-- `IsPetitIsoEquiv` is an equivalence relation on the subtype $R_n$ of monic degree-$n$ skew
polynomials for any distance $d : F^n \to F^n \to \mathbb{N}$. -/
theorem isEquivalence_isPetitIsoEquiv {n : ℕ} (d : (Fin n → F) → (Fin n → F) → ℕ) :
    Equivalence (IsPetitIsoEquiv σ d) where
  refl f := ⟨LinearEquiv.refl F _, IsPetitIsometry.refl σ d f.2.1.isUnit_leadingCoeff⟩
  symm := fun ⟨φ, hφ⟩ ↦ ⟨φ.symm, IsPetitIsometry.symm σ hφ⟩
  trans := fun ⟨φ₁, hφ₁⟩ ⟨φ₂, hφ₂⟩ ↦ ⟨φ₂.trans φ₁, IsPetitIsometry.trans σ hφ₁ hφ₂⟩

/-- Componentwise Schur multiplication by `normPowerVec σ n α` ($\alpha \ne 0$) preserves Hamming
weight. -/
theorem hammingWeight_schurMul_normPowerVec [DecidableEq F] {n : ℕ} {α : F} (hα : α ≠ 0)
    (v : Fin n → F) :
    hammingWeight (schurMul v (normPowerVec σ n α)) = hammingWeight v := by
  simp only [hammingWeight_eq_hammingNorm, hammingNorm]
  congr 1; ext i; simp [normPowerVec, normPower_ne_zero σ hα (i : ℕ)]

/-- Componentwise Schur multiplication by `normPowerVec σ n α` ($\alpha \ne 0$) preserves Hamming
distance. -/
theorem hammingDistance_schurMul_normPowerVec [DecidableEq F] {n : ℕ} {α : F} (hα : α ≠ 0)
    (u v : Fin n → F) :
    hammingDistance (schurMul u (normPowerVec σ n α)) (schurMul v (normPowerVec σ n α)) =
      hammingDistance u v := by
  have hsub : schurMul u (normPowerVec σ n α) - schurMul v (normPowerVec σ n α) =
      schurMul (u - v) (normPowerVec σ n α) := by ext i; simp [sub_mul]
  rw [hammingDistance_def, hsub, hammingWeight_schurMul_normPowerVec σ hα, hammingDistance_def]

/-- When `scaleSkewPoly σ α f₂ = C c * f₁` with $\alpha \ne 0$ and $c \ne 0$, `scaleQuotEquiv` is a
Hamming-metric Petit-algebra isometry. -/
theorem isPetitHammingIsometry_scaleQuotEquiv [DecidableEq F] {n : ℕ} {f₁ f₂ : SkewPoly σ}
    (hf₁ : IsUnit f₁.leadingCoeff) (hf₂ : IsUnit f₂.leadingCoeff)
    (hdeg : f₁.natDegree = f₂.natDegree) {α c : F} (hα : α ≠ 0) (hc : c ≠ 0)
    (hscale : scaleSkewPoly σ α f₂ = C c * f₁) :
    IsPetitHammingIsometry σ (n := n) hf₁ hf₂ (scaleQuotEquiv σ hf₁ hf₂ hdeg hα hc hscale) := by
  refine ⟨scaleQuotEquiv_petitMul σ hf₁ hf₂ hdeg hα hc hscale, fun x y ↦ ?_⟩
  rw [quotToVec_scaleQuotEquiv, quotToVec_scaleQuotEquiv,
    hammingDistance_schurMul_normPowerVec σ hα]

/-- Conversely, for $n \ge 2$, if $\bar{p} \mapsto \overline{\tilde{\Psi}_\alpha(p \bmod_r f_2)}$
is multiplicative with respect to Petit multiplication from $R_{x^n - \vec{b}(x)}$ to
$R_{x^n - \vec{a}(x)}$ ($\alpha \ne 0$), then
$a_i N_{n-i}^\sigma(\sigma^i(\alpha)) = b_i$ for all $i : \mathrm{Fin}\ n$. -/
theorem eq_mul_normPower_of_petitMul_scale {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : F} (hα : α ≠ 0)
    (a b : Fin n → F)
    (hmul :
      let hf₁ := (monic_modulusPoly σ a).isUnit_leadingCoeff
      let hf₂ := (monic_modulusPoly σ b).isUnit_leadingCoeff
      ∀ x y, scaleQuotLinearMap σ (modulusPoly σ a) hf₂ α (petitMul σ hf₂ x y) =
        petitMul σ hf₁ (scaleQuotLinearMap σ (modulusPoly σ a) hf₂ α x)
          (scaleQuotLinearMap σ (modulusPoly σ a) hf₂ α y)) :
    ∀ i : Fin n, a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] α) (n - (i : ℕ)) = b i := by
  have hf₁ := (monic_modulusPoly σ a).isUnit_leadingCoeff
  have hf₂ := (monic_modulusPoly σ b).isUnit_leadingCoeff
  refine (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ hα a b).mp ?_
  have hdeg1 : (X : SkewPoly σ).natDegree < (modulusPoly σ b).natDegree := by
    rw [natDegree_X, natDegree_modulusPoly]; omega
  have hdegn1 : ((X : SkewPoly σ) ^ (n - 1)).natDegree < (modulusPoly σ b).natDegree := by
    rw [natDegree_X_pow, natDegree_modulusPoly]; omega
  have hdeg_s1 : (scaleSkewPoly σ α X).natDegree < (modulusPoly σ a).natDegree := by
    rw [natDegree_scaleSkewPoly_of_ne_zero σ hα, natDegree_X, natDegree_modulusPoly]; omega
  have hdeg_sn1 : (scaleSkewPoly σ α ((X : SkewPoly σ) ^ (n - 1))).natDegree <
      (modulusPoly σ a).natDegree := by
    rw [natDegree_scaleSkewPoly_of_ne_zero σ hα, natDegree_X_pow, natDegree_modulusPoly]; omega
  have hXmul : (X : SkewPoly σ) * X ^ (n - 1) = X ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hmod_Xn_b : modByUnit ((X : SkewPoly σ) ^ n) hf₂ = vecToSkewPoly σ b :=
    (eq_divByUnit_and_modByUnit_of_eq hf₂ (p := (X : SkewPoly σ) ^ n) (s := 1)
      (r := vecToSkewPoly σ b) (by rw [one_mul, modulusPoly_def, sub_add_cancel])
      (Or.inr (by rw [natDegree_modulusPoly]; exact natDegree_vecToSkewPoly_lt σ b))).2.symm
  have hstep := hmul (Submodule.Quotient.mk X) (Submodule.Quotient.mk (X ^ (n - 1)))
  change Submodule.Quotient.mk
      (scaleSkewPoly σ α (modByUnit (modByUnit X hf₂ * modByUnit (X ^ (n - 1)) hf₂) hf₂)) =
    Submodule.Quotient.mk
      (modByUnit (scaleSkewPoly σ α (modByUnit X hf₂)) hf₁ *
        modByUnit (scaleSkewPoly σ α (modByUnit (X ^ (n - 1)) hf₂)) hf₁) at hstep
  rw [modByUnit_of_natDegree_lt σ hf₂ (Or.inr hdeg1),
    modByUnit_of_natDegree_lt σ hf₂ (Or.inr hdegn1), hXmul, hmod_Xn_b,
    modByUnit_of_natDegree_lt σ hf₁ (Or.inr hdeg_s1),
    modByUnit_of_natDegree_lt σ hf₁ (Or.inr hdeg_sn1), ← map_mul, hXmul,
    scaleSkewPoly_X_pow, Submodule.Quotient.eq] at hstep
  have hdiff : scaleSkewPoly σ α (vecToSkewPoly σ b) -
      C (normPower σ 0 α n) * vecToSkewPoly σ a ∈
        Ideal.span ({modulusPoly σ a} : Set (SkewPoly σ)) := by
    have hadd := Submodule.add_mem _ hstep
      (Ideal.mem_span_singleton'.mpr ⟨C (normPower σ 0 α n), rfl⟩ :
        C (normPower σ 0 α n) * modulusPoly σ a ∈ _)
    have hXn_eq : C (normPower σ 0 α n) * (X : SkewPoly σ) ^ n =
        C (normPower σ 0 α n) * modulusPoly σ a + C (normPower σ 0 α n) * vecToSkewPoly σ a := by
      rw [modulusPoly_def, mul_sub, sub_add_cancel]
    have hcancel :
        scaleSkewPoly σ α (vecToSkewPoly σ b) -
            (C (normPower σ 0 α n) * modulusPoly σ a + C (normPower σ 0 α n) * vecToSkewPoly σ a) +
          C (normPower σ 0 α n) * modulusPoly σ a =
        scaleSkewPoly σ α (vecToSkewPoly σ b) - C (normPower σ 0 α n) * vecToSkewPoly σ a := by
      abel
    rwa [hXn_eq, hcancel] at hadd
  have hmod0 := (modByUnit_eq_zero_iff _ hf₁).mpr hdiff
  have hlt_diff :
      scaleSkewPoly σ α (vecToSkewPoly σ b) - C (normPower σ 0 α n) * vecToSkewPoly σ a = 0 ∨
        (scaleSkewPoly σ α (vecToSkewPoly σ b) -
          C (normPower σ 0 α n) * vecToSkewPoly σ a).natDegree < (modulusPoly σ a).natDegree := by
    by_cases h0 :
        scaleSkewPoly σ α (vecToSkewPoly σ b) - C (normPower σ 0 α n) * vecToSkewPoly σ a = 0
    · exact Or.inl h0
    · right; rw [natDegree_modulusPoly]
      refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
      · rw [natDegree_scaleSkewPoly_of_ne_zero σ hα]; exact natDegree_vecToSkewPoly_lt σ b
      · rw [← vecToSkewPoly_smul]; exact natDegree_vecToSkewPoly_lt σ _
  have heq_vec : scaleSkewPoly σ α (vecToSkewPoly σ b) =
      C (normPower σ 0 α n) * vecToSkewPoly σ a := by
    rw [modByUnit_of_natDegree_lt σ hf₁ hlt_diff] at hmod0; exact sub_eq_zero.mp hmod0
  rw [modulusPoly_def, modulusPoly_def, map_sub, scaleSkewPoly_X_pow, heq_vec, mul_sub]

/-- For $n \ge 2$ and $\alpha \ne 0$, the scaling map `scaleQuotLinearMap` preserves Petit
multiplication from $R_{x^n - \vec{b}(x)}$ to $R_{x^n - \vec{a}(x)}$ if and only if
$a_i N_{n-i}^\sigma(\sigma^i(\alpha)) = b_i$ for all $i : \mathrm{Fin}\ n$. -/
theorem scaleQuotLinearMap_petitMul_iff {n : ℕ} [NeZero n] (hn : 2 ≤ n) {α : F} (hα : α ≠ 0)
    (a b : Fin n → F) :
    let hf₁ := (monic_modulusPoly σ a).isUnit_leadingCoeff
    let hf₂ := (monic_modulusPoly σ b).isUnit_leadingCoeff
    (∀ x y, scaleQuotLinearMap σ (modulusPoly σ a) hf₂ α (petitMul σ hf₂ x y) =
        petitMul σ hf₁ (scaleQuotLinearMap σ (modulusPoly σ a) hf₂ α x)
          (scaleQuotLinearMap σ (modulusPoly σ a) hf₂ α y)) ↔
      ∀ i : Fin n, a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] α) (n - (i : ℕ)) = b i := by
  dsimp only
  refine ⟨fun hmul ↦ eq_mul_normPower_of_petitMul_scale σ hn hα a b hmul, fun hcoord ↦ ?_⟩
  have hdeg : (modulusPoly σ a).natDegree = (modulusPoly σ b).natDegree := by
    rw [natDegree_modulusPoly, natDegree_modulusPoly]
  exact scaleQuotEquiv_petitMul σ (monic_modulusPoly σ a).isUnit_leadingCoeff
    (monic_modulusPoly σ b).isUnit_leadingCoeff hdeg hα (normPower_ne_zero σ hα n)
    ((scaleSkewPoly_modulusPoly_eq_C_mul_iff σ hα a b).mpr hcoord)

/-- Diagonal Schur scaling by `normPowerVec σ n α` ($\alpha \in F^\times$) as an $F$-linear
equivalence on $F^n$. -/
def schurNormPowerEquiv (n : ℕ) (α : Fˣ) : (Fin n → F) ≃ₗ[F] (Fin n → F) where
  toFun v := schurMul v (normPowerVec σ n (α : F))
  invFun v := schurMul v (normPowerVec σ n ((α⁻¹ : Fˣ) : F))
  map_add' u v := by ext i; simp [add_mul]
  map_smul' c v := by ext i; simp [mul_assoc]
  left_inv v := by
    ext i
    change (v i * normPower σ 0 (α : F) (i : ℕ)) * normPower σ 0 ((α⁻¹ : Fˣ) : F) (i : ℕ) = v i
    rw [mul_assoc, ← normPower_mul, Units.mul_inv, normPower_one_arg, mul_one]
  right_inv v := by
    ext i
    change (v i * normPower σ 0 ((α⁻¹ : Fˣ) : F) (i : ℕ)) * normPower σ 0 (α : F) (i : ℕ) = v i
    rw [mul_assoc, ← normPower_mul, Units.inv_mul, normPower_one_arg, mul_one]

@[simp, grind =]
theorem schurNormPowerEquiv_apply (n : ℕ) (α : Fˣ) (v : Fin n → F) :
    schurNormPowerEquiv σ n α v = schurMul v (normPowerVec σ n (α : F)) := rfl

/-- When $\tilde{\Psi}_\alpha(x^n - \vec{b}(x)) = C(N_n^\sigma(\alpha))(x^n - \vec{a}(x))$,
Schur scaling by `normPowerVec σ n α` maps every right skew $(\sigma, \vec{b})$-polycyclic code
$C \subseteq F^n$ onto a Hamming-equivalent right skew $(\sigma, \vec{a})$-polycyclic code of the
same dimension and minimum Hamming distance. -/
theorem isRightSkewPolycyclicCode_map_schurNormPowerEquiv {n : ℕ} [NeZero n] (α : Fˣ)
    {a b : Fin n → F}
    (hscale : scaleSkewPoly σ (α : F) (modulusPoly σ b) =
      C (normPower σ 0 (α : F) n) * modulusPoly σ a)
    {C : Submodule F (Fin n → F)} (hC : IsRightSkewPolycyclicCode σ b C) :
    IsRightSkewPolycyclicCode σ a (C.map (schurNormPowerEquiv σ n α).toLinearMap) ∧
      IsHammingEquivalentCode (C.map (schurNormPowerEquiv σ n α).toLinearMap) C ∧
      Module.finrank F (C.map (schurNormPowerEquiv σ n α).toLinearMap) = Module.finrank F C := by
  obtain ⟨g, ⟨hg_monic, hg_dvd, rfl⟩, -⟩ :=
    existsUnique_monic_rightDvd_of_isRightSkewPolycyclicCode σ b hC
  have hα0 : (α : F) ≠ 0 := Units.ne_zero α
  let d := g.natDegree
  have hnd : normPower σ 0 (α : F) d ≠ 0 := normPower_ne_zero σ hα0 d
  let g' : SkewPoly σ := C (normPower σ 0 (α : F) d)⁻¹ * scaleSkewPoly σ (α : F) g
  have hg'_dvd : TauCeti.OreExtension.RightDvd g' (modulusPoly σ a) := by
    rcases hg_dvd with ⟨q, hq⟩
    have hq' := congrArg (scaleSkewPoly σ (α : F)) hq
    rw [hscale, map_mul] at hq'
    have hnn : normPower σ 0 (α : F) n ≠ 0 := normPower_ne_zero σ hα0 n
    refine ⟨C (normPower σ 0 (α : F) n)⁻¹ * scaleSkewPoly σ (α : F) q *
      C (normPower σ 0 (α : F) d), ?_⟩
    dsimp [g']
    rw [mul_assoc (C (normPower σ 0 (α : F) n)⁻¹ * _),
      ← mul_assoc (C (normPower σ 0 (α : F) d)), ← C_mul, mul_inv_cancel₀ hnd, C_one, one_mul,
      mul_assoc, ← hq', ← mul_assoc, ← C_mul, inv_mul_cancel₀ hnn, C_one, one_mul]
  have hmap_eq :
      (skewPolycyclicCodeOfGen σ (n := n) g).map (schurNormPowerEquiv σ n α).toLinearMap =
        skewPolycyclicCodeOfGen σ (n := n) g' := by
    ext c; rw [Submodule.mem_map, mem_skewPolycyclicCodeOfGen_iff]; constructor
    · rintro ⟨u, ⟨q, hq⟩, rfl⟩
      refine ⟨scaleSkewPoly σ (α : F) q * C (normPower σ 0 (α : F) d), ?_⟩
      change vecToSkewPoly σ (schurMul u (normPowerVec σ n (α : F))) =
        (scaleSkewPoly σ (α : F) q * C (normPower σ 0 (α : F) d)) * g'
      rw [← scaleSkewPoly_vecToSkewPoly, hq, map_mul]
      dsimp [g']
      rw [mul_assoc, ← mul_assoc (C (normPower σ 0 (α : F) d)), ← C_mul, mul_inv_cancel₀ hnd,
        C_one, one_mul]
    · rintro ⟨q, hq⟩
      refine ⟨(schurNormPowerEquiv σ n α).symm c, ?_, by simp⟩
      rw [mem_skewPolycyclicCodeOfGen_iff]
      refine ⟨scaleSkewPoly σ ((α⁻¹ : Fˣ) : F) (q * C (normPower σ 0 (α : F) d)⁻¹), ?_⟩
      change vecToSkewPoly σ (schurMul c (normPowerVec σ n ((α⁻¹ : Fˣ) : F))) = _
      rw [← scaleSkewPoly_vecToSkewPoly, hq]
      dsimp [g']
      rw [← mul_assoc, map_mul, scaleSkewPoly_comp_apply, Units.mul_inv, scaleSkewPoly_apply_one]
  refine ⟨hmap_eq ▸ isRightSkewPolycyclicCode_skewPolycyclicCodeOfGen σ hg'_dvd, ?_,
    LinearEquiv.finrank_map_eq (schurNormPowerEquiv σ n α) _⟩
  rw [isHammingEquivalentCode_iff, TauCeti.isMonomialEquivalent_iff]
  refine ⟨fun (i : Fin n) ↦ Units.mk0 (normPower σ 0 (α : F) (i : ℕ))
    (normPower_ne_zero σ hα0 (i : ℕ)), Equiv.refl (Fin n), ?_⟩
  refine congrArg (fun f : (Fin n → F) →ₗ[F] (Fin n → F) ↦
    Submodule.map f (skewPolycyclicCodeOfGen σ g)) (LinearMap.ext fun c ↦ funext fun i ↦ ?_)
  simp [TauCeti.monomialEquiv_apply, schurNormPowerEquiv, normPowerVec, mul_comm]

/-- If $F_0 \subseteq F$ is invariant under $\sigma$, then $N_i^\sigma(\alpha) \in F_0$ for every
$\alpha \in F_0$ and $i \in \mathbb{N}$. -/
theorem normPower_mem_subfield {F₀ : Subfield F} (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀)
    {α : F} (hα : α ∈ F₀) (i : ℕ) : normPower σ 0 α i ∈ F₀ := by
  induction i with
  | zero => rw [normPower_zero]; exact F₀.one_mem
  | succ i ih => rw [normPower_zero_derivation_succ]; exact F₀.mul_mem (hσF₀ _ ih) hα

/-- If $F_0 \subseteq F$ is invariant under $\sigma$, $\alpha \in F_0^\times$, and
$\tilde{\Psi}_\alpha(x^n - \vec{b}(x)) = C(N_n^\sigma(\alpha))(x^n - \vec{a}(x))$, then Schur
scaling by `normPowerVec σ n α` maps every right skew $(\sigma, \vec{b})$-polycyclic code
$C \subseteq F^n$ onto a rank-equivalent (`IsRankEquivalentCode F₀`) right skew
$(\sigma, \vec{a})$-polycyclic code of equal dimension and equal minimum rank distance over
$F_0$. -/
theorem isRightSkewPolycyclicCode_map_schurNormPowerEquiv_rank {F₀ : Subfield F}
    (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀) {n : ℕ} [NeZero n] (α : F₀ˣ) {a b : Fin n → F}
    (hscale : scaleSkewPoly σ ((α : F₀) : F) (modulusPoly σ b) =
      C (normPower σ 0 ((α : F₀) : F) n) * modulusPoly σ a)
    {C : Submodule F (Fin n → F)} (hC : IsRightSkewPolycyclicCode σ b C) :
    let α' : Fˣ := Units.map F₀.subtype.toMonoidHom α
    let C' := C.map (schurNormPowerEquiv σ n α').toLinearMap
    IsRightSkewPolycyclicCode σ a C' ∧ IsRankEquivalentCode F₀ C' C ∧
      minRankDist F₀ C' = minRankDist F₀ C ∧ Module.finrank F C' = Module.finrank F C := by
  dsimp only
  let α' : Fˣ := Units.map F₀.subtype.toMonoidHom α
  have hham := isRightSkewPolycyclicCode_map_schurNormPowerEquiv σ α' hscale hC
  have hα0 : ((α : F₀) : F) ≠ 0 := fun h ↦ Units.ne_zero α (Subtype.ext h)
  let d : Fin n → F₀ˣ := fun i ↦
    Units.mk0 ⟨normPower σ 0 ((α : F₀) : F) (i : ℕ),
        normPower_mem_subfield σ hσF₀ (α : F₀).2 (i : ℕ)⟩
      (fun h ↦ normPower_ne_zero σ hα0 (i : ℕ) (congrArg Subtype.val h))
  let P : Matrix.GeneralLinearGroup (Fin n) F₀ :=
    { val := Matrix.diagonal fun i ↦ (d i : F₀)
      inv := Matrix.diagonal fun i ↦ (d i : F₀)⁻¹
      val_inv := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        exact congrArg Matrix.diagonal (funext fun i ↦ mul_inv_cancel₀ (Units.ne_zero (d i)))
      inv_val := by
        rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
        exact congrArg Matrix.diagonal (funext fun i ↦ inv_mul_cancel₀ (Units.ne_zero (d i))) }
  have hrank : IsRankEquivalentCode F₀ (C.map (schurNormPowerEquiv σ n α').toLinearMap) C := by
    rw [isRankEquivalentCode_iff]
    refine ⟨P, 1, congrArg (fun f ↦ Submodule.map f C) (LinearMap.ext fun v ↦ funext fun i ↦ ?_)⟩
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      LinearEquiv.smulOfUnit_apply, Units.val_one, one_smul, vecMulGLEquiv_apply, vecMulGL_apply,
      schurNormPowerEquiv_apply, schurMul_apply, normPowerVec_apply, α']
    rw [Finset.sum_eq_single i]
    · change v i * normPower σ 0 ((α : F₀) : F) (i : ℕ) =
        v i * (algebraMap F₀ F) (Matrix.diagonal (fun j ↦ (d j : F₀)) i i)
      rw [Matrix.diagonal_apply_eq]
      rfl
    · intro j _ hji; simp [P, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  exact ⟨hham.1, hrank, hrank.finrank_and_minRankDist_eq.2, hham.2.2⟩

end FieldScalingAndPetitAlgebra

end Papers.arxiv_2507_17571
