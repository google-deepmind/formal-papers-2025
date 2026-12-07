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

public import Papers.arxiv_2507_17571.HammingTrinomialEquiv

import Mathlib.GroupTheory.Coset.Card

/-!
# Rank Equivalence of Skew Trinomial Codes

This module formalizes rank $(n, \ell, \sigma, F_0)$-equivalence of skew $(\ell, \sigma)$-trinomial
codes over subfields $F_0 \subseteq F$ (including the fixed subfield $F^\sigma$), orbit counting,
unique coset representatives, and reduction to skew constacyclic codes from Section 4.2 and
Appendix Sections 6.2–6.5 of Hassan Ou-azzou, Anna-Lena Horlemann, and Nuh Aydin, *Bounds and
Equivalence of Skew Polycyclic Codes over Finite Fields* (`arXiv:2507.17571v2`).

## Main declarations

- `subfieldUnitsHom`, `forall_mem_subfield_of_finite`, `IsRankTrinomialEquiv`,
  `isEquivalence_isRankTrinomialEquiv`, `isRightSkewTrinomialCode_map_of_isRankTrinomialEquiv`:
  rank $(n, \ell, \sigma, F_0)$-equivalence and rank-isometric trinomial code transport.
- `rankTrinomialSubgroup`, `rankTrinomialClassCount`, `isRankTrinomialEquiv_tfae`,
  `card_quotient_rankTrinomialSubgroup`: cyclic norm subgroup characterization and orbit counts.
- `fixedSubfield`, `fixedRankTrinomialClassCount`, `isRankTrinomialEquiv_fixedSubfield_tfae`,
  `card_quotient_rankTrinomialSubgroup_fixedSubfield`: fixed-subfield right-gcd characterizations
  and orbit counts.
- `isRankTrinomialEquiv_one_one_iff`, `rankClasses_of_n'_eq_one`,
  `existsUnique_rankTrinomialEquiv_rep`, `not_injective_paperRankClassFormula_q4_q'2`,
  `rankTrinomialEquiv_constacyclic_props`, `rankTrinomialEquiv_fixedSubfield_constacyclic_props`:
  equivalence to $(1, 1)$, unique coset representatives, and reduction to skew constacyclic codes.

## Source correspondence

- Definition 4.10 (`\label{DefFqSigma}`, `Version_2.tex:1677-1689`): `IsRankTrinomialEquiv`,
  `isEquivalence_isRankTrinomialEquiv`, `isRightSkewTrinomialCode_map_of_isRankTrinomialEquiv`.
- Theorem 4.11 (`\label{Th.RankEquiv}`, `Version_2.tex:1692-1714`): `rankTrinomialSubgroup`,
  `rankTrinomialClassCount`, `isRankTrinomialEquiv_tfae`, `card_quotient_rankTrinomialSubgroup`.
- Corollary 4.12 & Appendix §6.2 (`\label{Th.1FqSigma}`, `Version_2.tex:1722-1753, 2341-2400`):
  `fixedSubfield`, `fixedRankTrinomialClassCount`, `isRankTrinomialEquiv_fixedSubfield_tfae`,
  `card_quotient_rankTrinomialSubgroup_fixedSubfield`.
- Corollary 4.13 (`\label{Caract_(1,1)}`, `Version_2.tex:1759-1767`):
  `isRankTrinomialEquiv_one_one_iff`.
- Theorem 4.14 & Appendix §6.3 (`\label{RankClasses}`, `Version_2.tex:1772-1778, 2401-2417`):
  `rankClasses_of_n'_eq_one`, `existsUnique_rankTrinomialEquiv_rep`,
  `not_injective_paperRankClassFormula_q4_q'2`.
- Proposition 4.15 & Appendix §6.4 (`\label{RankEquiv_Consta}`,
  `Version_2.tex:1781-1798, 2419-2445`): `rankTrinomialEquiv_constacyclic_props`.
- Remark 4.16 & Appendix Proposition 6.1 (`\label{ConstacyclicFq_sigma}`,
  `Version_2.tex:1808-1810, 2448-2489`): `rankTrinomialEquiv_fixedSubfield_constacyclic_props`.

## Formalization Notes

- Theorem 4.14 & Appendix §6.3 (`\label{RankClasses}`, `Version_2.tex:1772-1778, 2401-2417`):
  for $n' = (q - 1) / (q' - 1) > 1$, the stated ranges $0 \le i < d_0'$, $0 \le j < d_\ell'$,
  $0 \le h < d' (n')^2$ with exponent $i + h n'$ collapse modulo $q - 1 = n' (q' - 1)$
  (`not_injective_paperRankClassFormula_q4_q'2`); the sharp coset parametrization uses
  $0 \le i < n' d_0'$, $0 \le j < n' d_\ell'$, $0 \le h < d'$ with $(\xi^{i + h n' [n]_r}, \xi^j)$
  (`existsUnique_rankTrinomialEquiv_rep`).
-/

@[expose] public section

noncomputable section

open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

section RankTrinomialEquivalence

variable {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] (σ : F →ₐ[k] F)

/-- Canonical embedding of $F_0^\times$ into $F^\times$ for a subfield $F_0 \subseteq F$. -/
def subfieldUnitsHom (F₀ : Subfield F) : F₀ˣ →* Fˣ :=
  Units.map F₀.subtype.toMonoidHom

@[simp, grind =]
theorem coe_subfieldUnitsHom (F₀ : Subfield F) (α : F₀ˣ) :
    ((subfieldUnitsHom F₀ α : Fˣ) : F) = ((α : F₀) : F) := rfl

theorem subfieldUnitsHom_injective (F₀ : Subfield F) :
    Function.Injective (subfieldUnitsHom F₀) := fun _ _ h ↦
  Units.ext (Subtype.ext (congrArg Units.val h))

/-- Over any finite field $F$, every subfield $F_0 \subseteq F$ is invariant under any field
endomorphism $\sigma : F \to F$. -/
theorem forall_mem_subfield_of_finite [Finite F] (F₀ : Subfield F) :
    ∀ x ∈ F₀, σ x ∈ F₀ := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let _ : Fintype F₀ := Fintype.ofFinite F₀
  let q' := Fintype.card F₀
  let P : Polynomial F := Polynomial.X ^ q' - Polynomial.X
  have hq'_gt : 1 < q' := Fintype.one_lt_card
  have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero hq'_gt
  have hP_deg : P.natDegree = q' := Polynomial.natDegree_X_pow_sub_X hq'_gt
  have hroot_mem : ∀ y ∈ F₀, y ∈ P.roots.toFinset := fun y hy ↦ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X]
    have hval : y ^ q' = y := congrArg Subtype.val (FiniteField.pow_card (⟨y, hy⟩ : F₀))
    rw [hval, sub_self]
  let f : F₀ → P.roots.toFinset := fun y ↦ ⟨y.1, hroot_mem y.1 y.2⟩
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (Subtype.val : P.roots.toFinset → F) h)
  have hle_card : q' ≤ P.roots.toFinset.card := by
    have hle := Fintype.card_le_of_injective f hf_inj; rwa [Fintype.card_coe] at hle
  have hroots_le : P.roots.toFinset.card ≤ q' :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg.le)
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, by rw [Fintype.card_coe]; exact le_antisymm hle_card hroots_le⟩
  intro x hx
  have hx_pow : x ^ q' = x := congrArg Subtype.val (FiniteField.pow_card (⟨x, hx⟩ : F₀))
  have hσ_root : σ x ∈ P.roots.toFinset := by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, ← map_pow, hx_pow, sub_self]
  obtain ⟨y, hy⟩ := hf_bij.2 ⟨σ x, hσ_root⟩
  have hy_val : (y : F) = σ x := congrArg Subtype.val hy
  exact hy_val ▸ y.2

/-- For $0 < \ell < n$ and a subfield $F_0 \subseteq F$, two pairs
$(a_0, a_\ell), (b_0, b_\ell) \in F^\times \times F^\times$ are *rank $(n, \ell, \sigma,
F_0)$-equivalent* if there exists $\alpha \in F_0^\times$ such that $f(x) \mapsto f(\alpha x)$
induces an $F$-morphism isometry between the trinomial Petit quotients with respect to
`rankDist F₀`. -/
def IsRankTrinomialEquiv {n ℓ : ℕ} (F₀ : Subfield F) (h0 : 0 < ℓ) (hℓ : ℓ < n)
    (a b : Fˣ × Fˣ) : Prop :=
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
  ∃ α : F₀ˣ, IsScalePetitIso σ (rankDist F₀)
    (trinomialVec n ℓ (a.1 : F) (a.2 : F)) (trinomialVec n ℓ (b.1 : F) (b.2 : F))
    (subfieldUnitsHom F₀ α)

/-- Forward norm condition extracted unconditionally from `IsRankTrinomialEquiv`. -/
theorem IsRankTrinomialEquiv.exists_norm {n ℓ : ℕ} {F₀ : Subfield F} {h0 : 0 < ℓ} {hℓ : ℓ < n}
    {a b : Fˣ × Fˣ} (h : IsRankTrinomialEquiv σ F₀ h0 hℓ a b) :
    ∃ α : F₀ˣ, (a.1 : F) * normPower σ 0 ((α : F₀) : F) n = (b.1 : F) ∧
      (a.2 : F) * normPower σ 0 ((σ : F → F)^[ℓ] ((α : F₀) : F)) (n - ℓ) = (b.2 : F) := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
  obtain ⟨α, hα⟩ := h
  have hc := hα.forall_coord
  have h0' := hc ⟨0, lt_trans h0 hℓ⟩
  have hℓ' := hc ⟨ℓ, hℓ⟩
  simp only [trinomialVec_apply, coe_subfieldUnitsHom, ↓reduceIte, Function.iterate_zero, id_eq,
    Nat.sub_zero, Ne.symm (ne_of_lt h0)] at h0' hℓ'
  exact ⟨α, h0', hℓ'⟩

/-- Characterization of `IsRankTrinomialEquiv` via skew norm powers for any $\sigma$-invariant
subfield $F_0 \subseteq F$. -/
theorem isRankTrinomialEquiv_iff_exists_norm {n ℓ : ℕ} {F₀ : Subfield F}
    (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀) (h0 : 0 < ℓ) (hℓ : ℓ < n) (a b : Fˣ × Fˣ) :
    IsRankTrinomialEquiv σ F₀ h0 hℓ a b ↔
      ∃ α : F₀ˣ, (a.1 : F) * normPower σ 0 ((α : F₀) : F) n = (b.1 : F) ∧
        (a.2 : F) * normPower σ 0 ((σ : F → F)^[ℓ] ((α : F₀) : F)) (n - ℓ) = (b.2 : F) := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
  refine ⟨fun h ↦ h.exists_norm, fun ⟨α, ha0, haℓ⟩ ↦
    ⟨α, (isScalePetitIso_rank_of_invariant σ hσF₀ _ _ α).mpr fun ⟨i, hi⟩ ↦ ?_⟩⟩
  simp only [trinomialVec_apply]
  split_ifs with hi0 hiℓ
  · subst hi0; simpa using ha0
  · subst hiℓ; exact haℓ
  · exact zero_mul _

theorem isRankTrinomialEquiv_iff_exists_mul {n ℓ : ℕ} {F₀ : Subfield F}
    (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀) (h0 : 0 < ℓ) (hℓ : ℓ < n) (a b : Fˣ × Fˣ) :
    IsRankTrinomialEquiv σ F₀ h0 hℓ a b ↔
      ∃ α : F₀ˣ, a * trinomialNormHom σ n ℓ (subfieldUnitsHom F₀ α) = b := by
  rw [isRankTrinomialEquiv_iff_exists_norm σ hσF₀ h0 hℓ a b]
  simp [Prod.ext_iff, Units.ext_iff]

/-- Every rank $(n, \ell, \sigma, F_0)$-equivalent pair is Hamming $(n, \ell, \sigma)$-equivalent.
-/
theorem IsRankTrinomialEquiv.isHammingTrinomialEquiv [DecidableEq F] {F₀ : Subfield F}
    {n ℓ : ℕ} {h0 : 0 < ℓ} {hℓ : ℓ < n} {a b : Fˣ × Fˣ}
    (h : IsRankTrinomialEquiv σ F₀ h0 hℓ a b) :
    IsHammingTrinomialEquiv σ h0 hℓ a b := by
  obtain ⟨α, h1, h2⟩ := h.exists_norm
  exact (isHammingTrinomialEquiv_iff_exists_norm σ h0 hℓ a b).mpr ⟨subfieldUnitsHom F₀ α, h1, h2⟩

/-- `IsRankTrinomialEquiv σ F₀ h0 hℓ` is an equivalence relation on $F^\times \times F^\times$. -/
theorem isEquivalence_isRankTrinomialEquiv (F₀ : Subfield F) {n ℓ : ℕ} (h0 : 0 < ℓ)
    (hℓ : ℓ < n) :
    Equivalence (IsRankTrinomialEquiv σ F₀ h0 hℓ) where
  refl a := by
    have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
    exact ⟨1, by
      simpa using isScalePetitIso_refl σ (rankDist F₀)
        (trinomialVec n ℓ (a.1 : F) (a.2 : F))⟩
  symm {a b} := fun ⟨α, hα⟩ ↦ by
    have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
    exact ⟨α⁻¹, by simpa using isScalePetitIso_symm σ hα⟩
  trans {a b c} := fun ⟨α, hα⟩ ⟨β, hβ⟩ ↦ by
    have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
    exact ⟨α * β, by simpa using isScalePetitIso_trans σ hα hβ⟩

/-- Every rank $(n, \ell, \sigma, F_0)$-equivalence between $(a_0, a_\ell)$ and $(b_0, b_\ell)$
over a $\sigma$-invariant subfield $F_0 \subseteq F$ maps every right skew
$(\ell, \sigma)$-trinomial code associated with $(b_0, b_\ell)$ onto a rank-equivalent right skew
$(\ell, \sigma)$-trinomial code associated with $(a_0, a_\ell)$ of equal dimension and minimum rank
distance over $F_0$. -/
theorem isRightSkewTrinomialCode_map_of_isRankTrinomialEquiv {F₀ : Subfield F}
    (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀) {n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < n) {a b : Fˣ × Fˣ}
    (hab : IsRankTrinomialEquiv σ F₀ h0 hℓ a b)
    {C : Submodule F (Fin n → F)}
    (hC : IsRightSkewTrinomialCode σ ℓ (b.1 : F) (b.2 : F) C) :
    ∃ α : F₀ˣ,
      let α' := subfieldUnitsHom F₀ α
      let C' := C.map (schurNormPowerEquiv σ n α').toLinearMap
      IsRightSkewTrinomialCode σ ℓ (a.1 : F) (a.2 : F) C' ∧
        IsRankEquivalentCode F₀ C' C ∧ minRankDist F₀ C' = minRankDist F₀ C ∧
        Module.finrank F C' = Module.finrank F C := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
  obtain ⟨α, hcoord⟩ := hab
  have hscale := (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ (Units.ne_zero (subfieldUnitsHom F₀ α))
    (trinomialVec n ℓ (a.1 : F) (a.2 : F)) (trinomialVec n ℓ (b.1 : F) (b.2 : F))).mpr
      hcoord.forall_coord
  have hmap := isRightSkewPolycyclicCode_map_schurNormPowerEquiv_rank σ hσF₀ α hscale hC.2.2.2.2
  exact ⟨α, ⟨h0, hℓ, Units.ne_zero a.1, Units.ne_zero a.2, hmap.1⟩, hmap.2⟩

/-- The cyclic subgroup $H_{\ell, F_0} \le F^\times \times F^\times$ generated by
$(N_n^\sigma(\zeta), N_{n-\ell}^\sigma(\sigma^\ell(\zeta)))$ for $\zeta \in F_0^\times$. -/
def rankTrinomialSubgroup (F₀ : Subfield F) (n ℓ : ℕ) (ζ : F₀ˣ) : Subgroup (Fˣ × Fˣ) :=
  Subgroup.zpowers (trinomialNormHom σ n ℓ (subfieldUnitsHom F₀ ζ))

/-- Closed-form count of rank $(n, \ell, \sigma, \mathbb{F}_{q'})$-equivalence classes of skew
$(\ell, \sigma)$-trinomial codes over $\mathbb{F}_q$ relative to a subfield $\mathbb{F}_{q'}$:
$$N_{(n, \ell, \sigma, \mathbb{F}_{q'})} =
  \frac{(q - 1)^2}{\mathrm{lcm}\!\left(\frac{q' - 1}{\gcd([n]_r, q' - 1)},
    \frac{q' - 1}{\gcd([n - \ell]_r, q' - 1)}\right)}.$$ -/
def rankTrinomialClassCount (q q' p r n ℓ : ℕ) : ℕ :=
  (q - 1) ^ 2 /
    Nat.lcm ((q' - 1) / Nat.gcd (qInt p r n) (q' - 1))
      ((q' - 1) / Nat.gcd (qInt p r (n - ℓ)) (q' - 1))

/-- Equivalent characterizations of `IsRankTrinomialEquiv σ F₀ h0 hℓ a b` for a $\sigma$-invariant
subfield $F_0 \subseteq F$ and generator $\zeta$ of $F_0^\times$: polynomial scaling of
`trinomialModulus`, orbit membership under `trinomialNormHom`, coset membership in
`rankTrinomialSubgroup`, and multiplicativity of `scaleQuotLinearMap` with respect to `petitMul`. -/
theorem isRankTrinomialEquiv_tfae {F₀ : Subfield F} (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀)
    {n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < n) {ζ : F₀ˣ} (hζ : Subgroup.zpowers ζ = ⊤)
    (a b : Fˣ × Fˣ) :
    (IsRankTrinomialEquiv σ F₀ h0 hℓ a b ↔
      ∃ α : F₀ˣ,
        scaleSkewPoly σ ((α : F₀) : F) (trinomialModulus σ n ℓ (b.1 : F) (b.2 : F)) =
          C (normPower σ 0 ((α : F₀) : F) n) * trinomialModulus σ n ℓ (a.1 : F) (a.2 : F)) ∧
    (IsRankTrinomialEquiv σ F₀ h0 hℓ a b ↔
      ∃ α : F₀ˣ, a * trinomialNormHom σ n ℓ (subfieldUnitsHom F₀ α) = b) ∧
    (IsRankTrinomialEquiv σ F₀ h0 hℓ a b ↔
      a⁻¹ * b ∈ rankTrinomialSubgroup σ F₀ n ℓ ζ) ∧
    (IsRankTrinomialEquiv σ F₀ h0 hℓ a b ↔
      ∃ α : F₀ˣ,
        have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
        let hf₁ := (monic_modulusPoly σ
          (trinomialVec n ℓ (a.1 : F) (a.2 : F))).isUnit_leadingCoeff
        let hf₂ := (monic_modulusPoly σ
          (trinomialVec n ℓ (b.1 : F) (b.2 : F))).isUnit_leadingCoeff
        ∀ x y,
          scaleQuotLinearMap σ (modulusPoly σ (trinomialVec n ℓ (a.1 : F) (a.2 : F))) hf₂
            ((α : F₀) : F) (petitMul σ hf₂ x y) =
          petitMul σ hf₁
            (scaleQuotLinearMap σ (modulusPoly σ (trinomialVec n ℓ (a.1 : F) (a.2 : F)))
              hf₂ ((α : F₀) : F) x)
            (scaleQuotLinearMap σ (modulusPoly σ (trinomialVec n ℓ (a.1 : F) (a.2 : F)))
              hf₂ ((α : F₀) : F) y)) := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
  refine ⟨?_, isRankTrinomialEquiv_iff_exists_mul σ hσF₀ h0 hℓ a b, ?_, ?_⟩
  · rw [isRankTrinomialEquiv_iff_exists_norm σ hσF₀]
    refine exists_congr fun α ↦ ?_
    have hα0 : ((α : F₀) : F) ≠ 0 := fun h ↦ Units.ne_zero α (Subtype.ext h)
    exact (scaleSkewPoly_trinomialModulus_eq_C_mul_iff σ h0 hℓ hα0
      (a.1 : F) (a.2 : F) (b.1 : F) (b.2 : F)).symm
  · rw [isRankTrinomialEquiv_iff_exists_mul σ hσF₀, rankTrinomialSubgroup]
    constructor
    · rintro ⟨α, hα⟩
      rcases Subgroup.mem_zpowers_iff.mp (hζ ▸ Subgroup.mem_top α) with ⟨m, rfl⟩
      exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [← map_zpow, ← map_zpow, ← hα,
        inv_mul_cancel_left]⟩
    · rintro hmem
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
      exact ⟨ζ ^ m, by rw [map_zpow, map_zpow, hm, mul_inv_cancel_left]⟩
  · rw [isRankTrinomialEquiv_iff_exists_norm σ hσF₀]
    refine exists_congr fun α ↦ ?_
    have hα0 : ((α : F₀) : F) ≠ 0 := fun h ↦ Units.ne_zero α (Subtype.ext h)
    have hmul := scaleQuotLinearMap_petitMul_iff σ (by omega : 2 ≤ n) hα0
      (trinomialVec n ℓ (a.1 : F) (a.2 : F)) (trinomialVec n ℓ (b.1 : F) (b.2 : F))
    dsimp only at hmul; rw [hmul]
    constructor
    · rintro ⟨ha0, haℓ⟩ ⟨i, hi⟩
      simp only [trinomialVec_apply]
      split_ifs with hi0 hiℓ
      · subst hi0; simpa using ha0
      · subst hiℓ; exact haℓ
      · exact zero_mul _
    · intro h
      have h0' := h ⟨0, lt_trans h0 hℓ⟩
      have hℓ' := h ⟨ℓ, hℓ⟩
      simp only [trinomialVec_apply, ↓reduceIte, Function.iterate_zero, id_eq,
        Nat.sub_zero, Ne.symm (ne_of_lt h0)] at h0' hℓ'
      exact ⟨h0', hℓ'⟩

/-- When $\sigma(a) = a^{p^r}$, $|F^\times| = q - 1$, $\zeta \in F_0^\times$ has order
$q' - 1 > 0$, and $\gcd(p, q' - 1) = 1$, the quotient group
$(F^\times \times F^\times) \⧸ H_{\ell, F_0}$ has cardinality
`rankTrinomialClassCount q q' p r n ℓ`. -/
theorem card_quotient_rankTrinomialSubgroup [Fintype Fˣ] {F₀ : Subfield F} {q q' p r n ℓ : ℕ}
    (hcard : Fintype.card Fˣ = q - 1) (hq' : 1 < q')
    (hσ : ∀ a : F, σ a = a ^ (p ^ r)) (hcop : Nat.Coprime p (q' - 1))
    {ζ : F₀ˣ} (horder : orderOf (subfieldUnitsHom F₀ ζ) = q' - 1) :
    Nat.card ((Fˣ × Fˣ) ⧸ rankTrinomialSubgroup σ F₀ n ℓ ζ) =
      rankTrinomialClassCount q q' p r n ℓ := by
  have hM : 0 < q' - 1 := by omega
  set ξ₀ := subfieldUnitsHom F₀ ζ
  have hgen : trinomialNormHom σ n ℓ ξ₀ =
      (ξ₀ ^ qInt p r n, ξ₀ ^ (p ^ (r * ℓ) * qInt p r (n - ℓ))) := by
    ext
    · simp [normPower_frobeniusPow_eq_pow_qInt σ hσ]
    · simp [normPower_frobeniusPow_eq_pow_qInt σ hσ, iterate_frobeniusPow σ hσ,
        ← pow_mul, mul_comm (p ^ (r * ℓ))]
  have hord_gen : orderOf (trinomialNormHom σ n ℓ ξ₀) =
      Nat.lcm ((q' - 1) / Nat.gcd (qInt p r n) (q' - 1))
        ((q' - 1) / Nat.gcd (qInt p r (n - ℓ)) (q' - 1)) := by
    rw [hgen, orderOf_prod, orderOf_pow_eq_div_gcd ξ₀ (horder ▸ hM),
      orderOf_pow_eq_div_gcd ξ₀ (horder ▸ hM), horder,
      (hcop.pow_left (r * ℓ)).gcd_mul_left_cancel (qInt p r (n - ℓ))]
  have hcard_H : Nat.card (rankTrinomialSubgroup σ F₀ n ℓ ζ) =
      orderOf (trinomialNormHom σ n ℓ ξ₀) := Nat.card_zpowers _
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (rankTrinomialSubgroup σ F₀ n ℓ ζ)
  rw [Nat.card_prod, Nat.card_eq_fintype_card, hcard, ← sq, hcard_H, hord_gen] at hlag
  dsimp [rankTrinomialClassCount]
  rw [hlag, Nat.mul_div_left _ (by rw [← hord_gen, ← hcard_H]; exact Nat.card_pos)]

/-- The fixed subfield $F^\sigma = \{x \in F \mid \sigma(x) = x\}$ of an algebra endomorphism
$\sigma : F \to_{\mathrm{Alg}} F$. -/
abbrev fixedSubfield : Subfield F := RingHom.fixedSubfield σ.toRingHom

theorem mem_fixedSubfield_iff {x : F} : x ∈ fixedSubfield σ ↔ σ x = x := Iff.rfl

theorem fixedSubfield_invariant : ∀ x ∈ fixedSubfield σ, σ x ∈ fixedSubfield σ :=
  fun _ hx ↦ congrArg σ hx

/-- For any $\alpha \in F^\sigma$ and $a, b \in F$, $m \in \mathbb{N}$,
`C a * X ^ m - C b` evaluated at $\alpha$ via `skewEval` equals $a \alpha^m - b$. -/
theorem skewEval_C_mul_X_pow_sub_C_of_fixed {α : F} (hα : σ α = α) (a b : F) (m : ℕ) :
    skewEval α (C (σ := σ) (δ := 0) a * X ^ m - C b) = a * α ^ m - b := by
  rw [map_sub, skewEval_C_mul, skewEval_X_pow, skewEval_C, normPower_of_fixed σ hα]

/-- Closed-form count of rank $(n, \ell, F^\sigma)$-equivalence classes over $\mathbb{F}_q$ with
fixed subfield $\mathbb{F}_{q_0} = F^\sigma$:
$$N_{(n, \ell, F^\sigma)} =
  \frac{(q - 1)^2}{\mathrm{lcm}\!\left(\frac{q_0 - 1}{\gcd(n, q_0 - 1)},
    \frac{q_0 - 1}{\gcd(n - \ell, q_0 - 1)}\right)}.$$ -/
def fixedRankTrinomialClassCount (q q₀ n ℓ : ℕ) : ℕ :=
  (q - 1) ^ 2 /
    Nat.lcm ((q₀ - 1) / Nat.gcd n (q₀ - 1)) ((q₀ - 1) / Nat.gcd (n - ℓ) (q₀ - 1))

/-- Over the fixed subfield `fixedSubfield σ`, for $0 < \ell < n$, $(a_0, a_\ell), (b_0, b_\ell)
\in F^\times \times F^\times$, and a generator $\zeta$ of $(F^\sigma)^\times$,
`IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a b` is equivalent to: existence of a common right
root $\alpha \in (F^\sigma)^\times$ of $a_0 x^n - b_0$ and $a_\ell x^{n-\ell} - b_\ell$, right-root
membership in `rgcd (a₀ x^n - b₀) (aℓ x^(n-ℓ) - bℓ)` or its monic normalization, ordinary power
equations $a_0 \alpha^n = b_0 \wedge a_\ell \alpha^{n-\ell} = b_\ell$, and coset membership in
`rankTrinomialSubgroup σ (fixedSubfield σ) n ℓ ζ`. -/
theorem isRankTrinomialEquiv_fixedSubfield_tfae {n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < n)
    {ζ : (fixedSubfield σ)ˣ} (hζ : Subgroup.zpowers ζ = ⊤) (a b : Fˣ × Fˣ) :
    (IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a b ↔
      ∃ α : (fixedSubfield σ)ˣ,
        skewEval ((α : fixedSubfield σ) : F)
          (C (σ := σ) (δ := 0) (a.1 : F) * X ^ n - C (b.1 : F)) = 0 ∧
        skewEval ((α : fixedSubfield σ) : F)
          (C (σ := σ) (δ := 0) (a.2 : F) * X ^ (n - ℓ) - C (b.2 : F)) = 0) ∧
    (IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a b ↔
      ∃ α : (fixedSubfield σ)ˣ,
        skewEval ((α : fixedSubfield σ) : F)
          (rgcd (C (σ := σ) (δ := 0) (a.1 : F) * X ^ n - C (b.1 : F))
            (C (σ := σ) (δ := 0) (a.2 : F) * X ^ (n - ℓ) - C (b.2 : F))) = 0) ∧
    (IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a b ↔
      ∃ α : (fixedSubfield σ)ˣ,
        skewEval ((α : fixedSubfield σ) : F)
          (rgcd ((X : SkewPoly σ) ^ n - C ((b.1 : F) * (a.1 : F)⁻¹))
            ((X : SkewPoly σ) ^ (n - ℓ) - C ((b.2 : F) * (a.2 : F)⁻¹))) = 0) ∧
    (IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a b ↔
      ∃ α : (fixedSubfield σ)ˣ,
        (a.1 : F) * ((α : fixedSubfield σ) : F) ^ n = (b.1 : F) ∧
        (a.2 : F) * ((α : fixedSubfield σ) : F) ^ (n - ℓ) = (b.2 : F)) ∧
    (IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a b ↔
      a⁻¹ * b ∈ rankTrinomialSubgroup σ (fixedSubfield σ) n ℓ ζ) := by
  have hpow_iff : IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a b ↔
      ∃ α : (fixedSubfield σ)ˣ,
        (a.1 : F) * ((α : fixedSubfield σ) : F) ^ n = (b.1 : F) ∧
        (a.2 : F) * ((α : fixedSubfield σ) : F) ^ (n - ℓ) = (b.2 : F) := by
    rw [isRankTrinomialEquiv_iff_exists_norm σ (fixedSubfield_invariant σ)]
    refine exists_congr fun α ↦ ?_
    have hfix : σ ((α : fixedSubfield σ) : F) = ((α : fixedSubfield σ) : F) :=
      (α : fixedSubfield σ).2
    rw [normPower_of_fixed σ hfix n, Function.iterate_fixed hfix ℓ,
      normPower_of_fixed σ hfix (n - ℓ)]
  have hroot_iff : IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a b ↔
      ∃ α : (fixedSubfield σ)ˣ,
        skewEval ((α : fixedSubfield σ) : F)
          (C (σ := σ) (δ := 0) (a.1 : F) * X ^ n - C (b.1 : F)) = 0 ∧
        skewEval ((α : fixedSubfield σ) : F)
          (C (σ := σ) (δ := 0) (a.2 : F) * X ^ (n - ℓ) - C (b.2 : F)) = 0 := by
    rw [hpow_iff]; refine exists_congr fun α ↦ ?_
    have hfix : σ ((α : fixedSubfield σ) : F) = ((α : fixedSubfield σ) : F) :=
      (α : fixedSubfield σ).2
    rw [skewEval_C_mul_X_pow_sub_C_of_fixed σ hfix, skewEval_C_mul_X_pow_sub_C_of_fixed σ hfix,
      sub_eq_zero, sub_eq_zero]
  have hrgcd1 : IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a b ↔
      ∃ α : (fixedSubfield σ)ˣ,
        skewEval ((α : fixedSubfield σ) : F)
          (rgcd (C (σ := σ) (δ := 0) (a.1 : F) * X ^ n - C (b.1 : F))
            (C (σ := σ) (δ := 0) (a.2 : F) * X ^ (n - ℓ) - C (b.2 : F))) = 0 := by
    rw [hroot_iff]; refine exists_congr fun α ↦ ?_
    rw [← rightDvd_X_sub_C_iff, ← rightDvd_X_sub_C_iff, ← rightDvd_X_sub_C_iff]
    have hgcd := isRightGcd_rgcd (C (σ := σ) (δ := 0) (a.1 : F) * X ^ n - C (b.1 : F))
      (C (σ := σ) (δ := 0) (a.2 : F) * X ^ (n - ℓ) - C (b.2 : F))
    exact ⟨fun ⟨h1, h2⟩ ↦ hgcd.rightDvd_of_rightDvd h1 h2,
      fun h ↦ ⟨h.trans hgcd.rightDvd_left, h.trans hgcd.rightDvd_right⟩⟩
  have hrgcd2 : IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a b ↔
      ∃ α : (fixedSubfield σ)ˣ,
        skewEval ((α : fixedSubfield σ) : F)
          (rgcd ((X : SkewPoly σ) ^ n - C ((b.1 : F) * (a.1 : F)⁻¹))
            ((X : SkewPoly σ) ^ (n - ℓ) - C ((b.2 : F) * (a.2 : F)⁻¹))) = 0 := by
    rw [hpow_iff]; refine exists_congr fun α ↦ ?_
    have hfix : σ ((α : fixedSubfield σ) : F) = ((α : fixedSubfield σ) : F) :=
      (α : fixedSubfield σ).2
    rw [← rightDvd_X_sub_C_iff]
    have hgcd := isRightGcd_rgcd ((X : SkewPoly σ) ^ n - C ((b.1 : F) * (a.1 : F)⁻¹))
      ((X : SkewPoly σ) ^ (n - ℓ) - C ((b.2 : F) * (a.2 : F)⁻¹))
    have hdvd_iff :
        TauCeti.OreExtension.RightDvd (X - C ((α : fixedSubfield σ) : F))
          (rgcd ((X : SkewPoly σ) ^ n - C ((b.1 : F) * (a.1 : F)⁻¹))
            ((X : SkewPoly σ) ^ (n - ℓ) - C ((b.2 : F) * (a.2 : F)⁻¹))) ↔
        skewEval ((α : fixedSubfield σ) : F)
          ((X : SkewPoly σ) ^ n - C ((b.1 : F) * (a.1 : F)⁻¹)) = 0 ∧
        skewEval ((α : fixedSubfield σ) : F)
          ((X : SkewPoly σ) ^ (n - ℓ) - C ((b.2 : F) * (a.2 : F)⁻¹)) = 0 := by
      rw [← rightDvd_X_sub_C_iff, ← rightDvd_X_sub_C_iff]
      exact ⟨fun h ↦ ⟨h.trans hgcd.rightDvd_left, h.trans hgcd.rightDvd_right⟩,
        fun ⟨h1, h2⟩ ↦ hgcd.rightDvd_of_rightDvd h1 h2⟩
    rw [hdvd_iff, map_sub, skewEval_X_pow, skewEval_C, normPower_of_fixed σ hfix n, sub_eq_zero,
      map_sub, skewEval_X_pow, skewEval_C, normPower_of_fixed σ hfix (n - ℓ), sub_eq_zero]
    have ha1 : (a.1 : F) ≠ 0 := Units.ne_zero a.1
    have ha2 : (a.2 : F) ≠ 0 := Units.ne_zero a.2
    exact and_congr
      ⟨fun h ↦ by rw [← h, mul_comm (a.1 : F), mul_assoc, mul_inv_cancel₀ ha1, mul_one],
       fun h ↦ by rw [h, mul_comm (a.1 : F), mul_assoc, inv_mul_cancel₀ ha1, mul_one]⟩
      ⟨fun h ↦ by rw [← h, mul_comm (a.2 : F), mul_assoc, mul_inv_cancel₀ ha2, mul_one],
       fun h ↦ by rw [h, mul_comm (a.2 : F), mul_assoc, inv_mul_cancel₀ ha2, mul_one]⟩
  exact ⟨hroot_iff, hrgcd1, hrgcd2, hpow_iff,
    (isRankTrinomialEquiv_tfae σ (fixedSubfield_invariant σ) h0 hℓ hζ a b).2.2.1⟩

/-- For any endomorphism $\sigma : F \to_{\mathrm{Alg}} F$ on a finite field $F$ with
$|F^\times| = q - 1$ and generator $\zeta \in (F^\sigma)^\times$ of order $q_0 - 1 > 0$,
$|(F^\times \times F^\times) \⧸ H_{\ell, F^\sigma}| =
\mathrm{fixedRankTrinomialClassCount}\ q\ q_0\ n\ \ell$. -/
theorem card_quotient_rankTrinomialSubgroup_fixedSubfield [Fintype Fˣ] {q q₀ n ℓ : ℕ}
    (hcard : Fintype.card Fˣ = q - 1) (hq₀ : 1 < q₀)
    {ζ : (fixedSubfield σ)ˣ} (horder : orderOf (subfieldUnitsHom (fixedSubfield σ) ζ) = q₀ - 1) :
    Nat.card ((Fˣ × Fˣ) ⧸ rankTrinomialSubgroup σ (fixedSubfield σ) n ℓ ζ) =
      fixedRankTrinomialClassCount q q₀ n ℓ := by
  have hM : 0 < q₀ - 1 := by omega
  set ξ₀ := subfieldUnitsHom (fixedSubfield σ) ζ
  have hfix : σ (ξ₀ : F) = (ξ₀ : F) := (ζ : fixedSubfield σ).2
  have hgen : trinomialNormHom σ n ℓ ξ₀ = (ξ₀ ^ n, ξ₀ ^ (n - ℓ)) := by
    ext
    · simp [normPower_of_fixed σ hfix n]
    · simp [Function.iterate_fixed hfix ℓ, normPower_of_fixed σ hfix (n - ℓ)]
  have hord_gen : orderOf (trinomialNormHom σ n ℓ ξ₀) =
      Nat.lcm ((q₀ - 1) / Nat.gcd n (q₀ - 1)) ((q₀ - 1) / Nat.gcd (n - ℓ) (q₀ - 1)) := by
    rw [hgen, orderOf_prod, orderOf_pow_eq_div_gcd ξ₀ (horder ▸ hM),
      orderOf_pow_eq_div_gcd ξ₀ (horder ▸ hM), horder]
  have hcard_H : Nat.card (rankTrinomialSubgroup σ (fixedSubfield σ) n ℓ ζ) =
      orderOf (trinomialNormHom σ n ℓ ξ₀) := Nat.card_zpowers _
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (rankTrinomialSubgroup σ (fixedSubfield σ) n ℓ ζ)
  rw [Nat.card_prod, Nat.card_eq_fintype_card, hcard, ← sq, hcard_H, hord_gen] at hlag
  dsimp [fixedRankTrinomialClassCount]
  rw [hlag, Nat.mul_div_left _ (by rw [← hord_gen, ← hcard_H]; exact Nat.card_pos)]

/-- Over a $\sigma$-invariant subfield $F_0 \subseteq F$, $(a_0, a_\ell)$ is rank
$(n, \ell, \sigma, F_0)$-equivalent to $(1, 1)$ iff there exists $\alpha \in F_0^\times$ such that
$a_0 N_n^\sigma(\alpha) = 1$ and $a_\ell N_{n-\ell}^\sigma(\sigma^\ell(\alpha)) = 1$, equivalently
$\exists \beta \in F_0^\times, N_n^\sigma(\beta) = a_0$ and $N_\ell^\sigma(\beta) a_\ell = a_0$. -/
theorem isRankTrinomialEquiv_one_one_iff {F₀ : Subfield F} (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀)
    {n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < n) (a : Fˣ × Fˣ) :
    (IsRankTrinomialEquiv σ F₀ h0 hℓ a (1, 1) ↔
      ∃ α : F₀ˣ, (a.1 : F) * normPower σ 0 ((α : F₀) : F) n = 1 ∧
        (a.2 : F) * normPower σ 0 ((σ : F → F)^[ℓ] ((α : F₀) : F)) (n - ℓ) = 1) ∧
    (IsRankTrinomialEquiv σ F₀ h0 hℓ a (1, 1) ↔
      ∃ β : F₀ˣ, normPower σ 0 ((β : F₀) : F) n = (a.1 : F) ∧
        normPower σ 0 ((β : F₀) : F) ℓ * (a.2 : F) = (a.1 : F)) := by
  rw [isRankTrinomialEquiv_iff_exists_norm σ hσF₀]
  refine ⟨by simp, ?_⟩
  simp only [Units.val_one]
  constructor
  · rintro ⟨α, ha0, haℓ⟩
    have hα0 : ((α : F₀) : F) ≠ 0 := fun h ↦ Units.ne_zero α (Subtype.ext h)
    have hn0 : normPower σ 0 ((α : F₀) : F) n ≠ 0 := normPower_ne_zero σ hα0 n
    refine ⟨α⁻¹, ?_, ?_⟩
    · rw [show normPower σ 0 (((α⁻¹ : F₀ˣ) : F₀) : F) n = (normPower σ 0 ((α : F₀) : F) n)⁻¹ by
        simp, ← mul_right_inj' hn0, mul_inv_cancel₀ hn0, mul_comm _ (a.1 : F), ha0]
    · rw [(normPower_mul_inv_eq_sub σ hα0 (le_of_lt hℓ)).symm, normPower_inv] at haℓ
      rw [show normPower σ 0 (((α⁻¹ : F₀ˣ) : F₀) : F) ℓ = (normPower σ 0 ((α : F₀) : F) ℓ)⁻¹ by
        simp, ← mul_left_inj' hn0]
      calc (normPower σ 0 ((α : F₀) : F) ℓ)⁻¹ * (a.2 : F) * normPower σ 0 ((α : F₀) : F) n =
          (a.2 : F) * (normPower σ 0 ((α : F₀) : F) n * (normPower σ 0 ((α : F₀) : F) ℓ)⁻¹) := by
            ring
        _ = (a.1 : F) * normPower σ 0 ((α : F₀) : F) n := haℓ.trans ha0.symm
  · rintro ⟨β, hβn, hβℓ⟩
    have hβinv0 : (((β⁻¹ : F₀ˣ) : F₀) : F) ≠ 0 := fun h ↦ Units.ne_zero β⁻¹ (Subtype.ext h)
    refine ⟨β⁻¹, ?_, ?_⟩
    · rw [show normPower σ 0 (((β⁻¹ : F₀ˣ) : F₀) : F) n = (normPower σ 0 ((β : F₀) : F) n)⁻¹ by
        simp, hβn, mul_inv_cancel₀ (Units.ne_zero a.1)]
    · rw [(normPower_mul_inv_eq_sub σ hβinv0 (le_of_lt hℓ)).symm, normPower_inv,
        show normPower σ 0 (((β⁻¹ : F₀ˣ) : F₀) : F) n = (normPower σ 0 ((β : F₀) : F) n)⁻¹ by simp,
        show normPower σ 0 (((β⁻¹ : F₀ˣ) : F₀) : F) ℓ = (normPower σ 0 ((β : F₀) : F) ℓ)⁻¹ by simp,
        inv_inv, hβn, ← hβℓ]
      have ha1 : normPower σ 0 ((β : F₀) : F) ℓ * (a.2 : F) ≠ 0 := hβℓ ▸ Units.ne_zero a.1
      calc (a.2 : F) * ((normPower σ 0 ((β : F₀) : F) ℓ * (a.2 : F))⁻¹ *
            normPower σ 0 ((β : F₀) : F) ℓ) =
          (normPower σ 0 ((β : F₀) : F) ℓ * (a.2 : F)) *
            (normPower σ 0 ((β : F₀) : F) ℓ * (a.2 : F))⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ ha1

/-- Over the full subfield $\top \le F$, rank equivalence coincides with Hamming
$(n, \ell, \sigma)$-equivalence and every $(a_0, a_\ell) \in F^\times \times F^\times$ is
rank-equivalent to a unique representative $(\xi^{i + h [n]_r}, \xi^j)$ with $0 \le i < d_0$,
$0 \le j < d_\ell$, and $0 \le h < d$. -/
theorem rankClasses_of_n'_eq_one [Fintype Fˣ] {q p r n ℓ : ℕ}
    (h0 : 0 < ℓ) (hℓ : ℓ < n) (hcard : Fintype.card Fˣ = q - 1) (hq : 1 < q)
    (hσ : ∀ a : F, σ a = a ^ (p ^ r)) (hcop : Nat.Coprime p (q - 1))
    {ξ : Fˣ} (hξ : Subgroup.zpowers ξ = ⊤) (horder : orderOf ξ = q - 1) (a : Fˣ × Fˣ) :
    let d₀ := Nat.gcd (qInt p r n) (q - 1)
    let dℓ := Nat.gcd (qInt p r (n - ℓ)) (q - 1)
    let d := Nat.gcd ((q - 1) / d₀) ((q - 1) / dℓ)
    ∃! ijh : Fin d₀ × Fin dℓ × Fin d,
      IsRankTrinomialEquiv σ ⊤ h0 hℓ
        (ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * qInt p r n), ξ ^ (ijh.2.1 : ℕ)) a := by
  intro d₀ dℓ d; classical
  have hham := existsUnique_hammingTrinomialEquiv_rep σ h0 hℓ hcard hq hσ hcop hξ horder a
  have hequiv : ∀ u : Fˣ × Fˣ,
      IsRankTrinomialEquiv σ ⊤ h0 hℓ u a ↔ IsHammingTrinomialEquiv σ h0 hℓ u a := fun u ↦ by
    rw [isRankTrinomialEquiv_iff_exists_norm σ (fun _ _ ↦ trivial),
      isHammingTrinomialEquiv_iff_exists_norm]
    exact ⟨fun ⟨α, h1, h2⟩ ↦ ⟨subfieldUnitsHom ⊤ α, h1, h2⟩, fun ⟨α, h1, h2⟩ ↦
      ⟨Units.mk0 ⟨(α : F), trivial⟩ (fun h ↦ Units.ne_zero α (congrArg Subtype.val h)), h1, h2⟩⟩
  simpa only [hequiv] using hham

/-- For a subfield $F_0 \subseteq F$ with $|F^\times| = q - 1$, $|F_0^\times| = q' - 1$
($q' - 1 \mid q - 1$), $n' = (q - 1) / (q' - 1)$, primitive element $\xi$ of $F^\times$, and
generator $\zeta \in F_0^\times$ with $\zeta = \xi^{n'}$ in $F^\times$, let
$d_0' = \gcd([n]_r, q' - 1)$, $d_\ell' = \gcd([n - \ell]_r, q' - 1)$, and
$d' = \gcd((q' - 1) / d_0', (q' - 1) / d_\ell')$. Every $(a_0, a_\ell) \in F^\times \times F^\times$
is rank $(n, \ell, \sigma, F_0)$-equivalent to a unique representative $(\xi^{i + h n' [n]_r},
\xi^j)$ with $0 \le i < n' d_0'$, $0 \le j < n' d_\ell'$, and $0 \le h < d'$. -/
theorem existsUnique_rankTrinomialEquiv_rep [Fintype Fˣ] {F₀ : Subfield F} {q q' p r n ℓ : ℕ}
    (h0 : 0 < ℓ) (hℓ : ℓ < n) (hcard : Fintype.card Fˣ = q - 1)
    (hdvd : (q' - 1) ∣ (q - 1)) (hσ : ∀ a : F, σ a = a ^ (p ^ r))
    (hcop : Nat.Coprime p (q' - 1)) {ξ : Fˣ} (horder : orderOf ξ = q - 1)
    {ζ : F₀ˣ} (hζ : Subgroup.zpowers ζ = ⊤)
    (hζ_pow : subfieldUnitsHom F₀ ζ = ξ ^ ((q - 1) / (q' - 1))) (a : Fˣ × Fˣ) :
    let n' := (q - 1) / (q' - 1)
    let d₀' := Nat.gcd (qInt p r n) (q' - 1)
    let dℓ' := Nat.gcd (qInt p r (n - ℓ)) (q' - 1)
    let d' := Nat.gcd ((q' - 1) / d₀') ((q' - 1) / dℓ')
    ∃! ijh : Fin (n' * d₀') × Fin (n' * dℓ') × Fin d',
      IsRankTrinomialEquiv σ F₀ h0 hℓ
        (ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * (n' * qInt p r n)), ξ ^ (ijh.2.1 : ℕ)) a := by
  intro n' d₀' dℓ' d'
  have hσF₀ := forall_mem_subfield_of_frobeniusPow σ hσ F₀
  have hn'_mul : n' * (q' - 1) = q - 1 := Nat.div_mul_cancel hdvd
  have hM : 0 < q - 1 := hcard ▸ Fintype.card_pos
  have hgcd0 : Nat.gcd (n' * qInt p r n) (q - 1) = n' * d₀' := by
    conv_lhs => rw [← hn'_mul, Nat.gcd_mul_left]
  have hgcdℓ : Nat.gcd (n' * (p ^ (r * ℓ) * qInt p r (n - ℓ))) (q - 1) = n' * dℓ' := by
    conv_lhs => rw [← hn'_mul, Nat.gcd_mul_left, (hcop.pow_left (r * ℓ)).gcd_mul_left_cancel]
  have hn'_pos : 0 < n' := Nat.pos_of_ne_zero fun h ↦ by rw [h, zero_mul] at hn'_mul; omega
  have hd'_eq : Nat.gcd ((q - 1) / (n' * d₀')) ((q - 1) / (n' * dℓ')) = d' := by
    conv_lhs => rw [← hn'_mul, Nat.mul_div_mul_left _ _ hn'_pos, Nat.mul_div_mul_left _ _ hn'_pos]
  have hζ_val : ((ζ : F₀) : F) = ((ξ ^ n' : Fˣ) : F) := by
    change ((ζ : F₀) : F) = ((ξ ^ ((q - 1) / (q' - 1)) : Fˣ) : F)
    rw [← coe_subfieldUnitsHom, hζ_pow]
  have hgen : trinomialNormHom σ n ℓ (subfieldUnitsHom F₀ ζ) =
      (ξ ^ (n' * qInt p r n), ξ ^ (n' * (p ^ (r * ℓ) * qInt p r (n - ℓ)))) := by
    ext
    · simp only [trinomialNormHom_fst, coe_subfieldUnitsHom, Units.val_pow_eq_pow_val]
      rw [hζ_val, normPower_frobeniusPow_eq_pow_qInt σ hσ]; simp [← pow_mul, mul_comm n']
    · simp only [trinomialNormHom_snd, coe_subfieldUnitsHom, Units.val_pow_eq_pow_val]
      rw [hζ_val, iterate_frobeniusPow σ hσ, normPower_frobeniusPow_eq_pow_qInt σ hσ]
      simp only [Units.val_pow_eq_pow_val, ← pow_mul]; congr 1; ring
  have hbij := cyclicProd_coset_bijective hcard hM horder (n' * qInt p r n)
    (n' * (p ^ (r * ℓ) * qInt p r (n - ℓ)))
  dsimp only at hbij; rw [hgcd0, hgcdℓ, hd'_eq, ← hgen] at hbij
  have hequiv_iff : ∀ ijh : Fin (n' * d₀') × Fin (n' * dℓ') × Fin d',
      IsRankTrinomialEquiv σ F₀ h0 hℓ
        (ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * (n' * qInt p r n)), ξ ^ (ijh.2.1 : ℕ)) a ↔
      (QuotientGroup.mk
        ((ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * (n' * qInt p r n)),
          ξ ^ (ijh.2.1 : ℕ)) : Fˣ × Fˣ) :
          (Fˣ × Fˣ) ⧸ rankTrinomialSubgroup σ F₀ n ℓ ζ) = QuotientGroup.mk a := fun ijh ↦ by
    rw [QuotientGroup.eq, isRankTrinomialEquiv_iff_exists_mul σ hσF₀, rankTrinomialSubgroup]
    exact ⟨fun ⟨α, hα⟩ ↦ by
        rcases Subgroup.mem_zpowers_iff.mp (hζ ▸ Subgroup.mem_top α) with ⟨m, rfl⟩
        exact Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [← map_zpow, ← map_zpow, ← hα,
          inv_mul_cancel_left]⟩,
      fun hmem ↦ by
        rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
        exact ⟨ζ ^ m, by rw [map_zpow, map_zpow, hm, mul_inv_cancel_left]⟩⟩
  simp_rw [hequiv_iff]
  exact hbij.existsUnique (QuotientGroup.mk a)

/-- If $\xi \in F^\times$ satisfies $\xi^3 = 1$, then $(\xi^{i + 3 h}, \xi^j) = (1, 1)$ for every
$(i, j, h) \in \mathrm{Fin}\ 1 \times \mathrm{Fin}\ 1 \times \mathrm{Fin}\ 9$, so the map is not
injective. -/
theorem not_injective_paperRankClassFormula_q4_q'2 {ξ : Fˣ} (hξ : ξ ^ 3 = 1) :
    (∀ ijh : Fin 1 × Fin 1 × Fin 9,
      ((ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * 3), ξ ^ (ijh.2.1 : ℕ)) : Fˣ × Fˣ) = (1, 1)) ∧
    ¬ Function.Injective (fun ijh : Fin 1 × Fin 1 × Fin 9 ↦
      ((ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * 3), ξ ^ (ijh.2.1 : ℕ)) : Fˣ × Fˣ)) := by
  have hall : ∀ ijh : Fin 1 × Fin 1 × Fin 9,
      ((ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * 3), ξ ^ (ijh.2.1 : ℕ)) : Fˣ × Fˣ) = (1, 1) := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, ⟨h, _⟩⟩
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    dsimp; rw [zero_add, pow_zero, mul_comm h 3, pow_mul, hξ, one_pow]
  refine ⟨hall, fun hinj ↦ ?_⟩
  have heq : ((0, 0, ⟨0, by decide⟩) : Fin 1 × Fin 1 × Fin 9) = (0, 0, ⟨1, by decide⟩) :=
    hinj ((hall _).trans (hall _).symm)
  injection heq with _ h2; injection h2 with _ h3
  exact Fin.ne_of_lt (by decide : (⟨0, by decide⟩ : Fin 9) < ⟨1, by decide⟩) h3

/-- If $(a_0, a_\ell)$ and $(b_0, b_\ell)$ are rank $(n, \ell, \sigma, F_0)$-equivalent ($0 < \ell
< n$, $F_0 \subseteq F$ $\sigma$-invariant, $\sigma(a) = a^{p^r}$, $\gcd(p, q' - 1) = 1$, and
generator $\zeta \in F_0^\times$ of order $q' - 1 > 0$), then $a_0^{-1} b_0$ and
$a_\ell^{-1} b_\ell$ lie in the cyclic norm subgroups of orders
$d_i' = (q' - 1) / \gcd([n - i]_r, q' - 1)$, and scaling by $\alpha \in F_0^\times$ and
$\sigma^\ell(\alpha)$ induces rank-metric Petit-algebra isometries and code equivalences over $F_0$
on skew constacyclic codes of lengths $n$ and $n - \ell$. -/
theorem rankTrinomialEquiv_constacyclic_props {F₀ : Subfield F} (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀)
    {q' p r n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < n) (hq' : 1 < q')
    (hσ : ∀ a : F, σ a = a ^ (p ^ r)) (hcop : Nat.Coprime p (q' - 1)) {ζ : F₀ˣ}
    (hζ : Subgroup.zpowers ζ = ⊤) (horder : orderOf (subfieldUnitsHom F₀ ζ) = q' - 1)
    {a b : Fˣ × Fˣ} (hab : IsRankTrinomialEquiv σ F₀ h0 hℓ a b) :
    let d₀' := (q' - 1) / Nat.gcd (qInt p r n) (q' - 1)
    let dℓ' := (q' - 1) / Nat.gcd (qInt p r (n - ℓ)) (q' - 1)
    (a.1⁻¹ * b.1 ∈ Subgroup.zpowers (normPowerUnitsHom σ n 0 (subfieldUnitsHom F₀ ζ)) ∧
      a.2⁻¹ * b.2 ∈ Subgroup.zpowers (normPowerUnitsHom σ (n - ℓ) ℓ (subfieldUnitsHom F₀ ζ))) ∧
    ((a.1⁻¹ * b.1) ^ d₀' = 1 ∧ (a.2⁻¹ * b.2) ^ dℓ' = 1) ∧
    ∃ α : F₀ˣ,
      have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
      have : NeZero (n - ℓ) := ⟨Nat.ne_of_gt (Nat.sub_pos_of_lt hℓ)⟩
      let α₀ := subfieldUnitsHom F₀ α
      let αℓ := iterateUnitsHom σ ℓ α₀
      IsScalePetitIso σ (rankDist F₀)
        (constacyclicVec n (a.1 : F)) (constacyclicVec n (b.1 : F)) α₀ ∧
      IsScalePetitIso σ (rankDist F₀)
        (constacyclicVec (n - ℓ) (a.2 : F)) (constacyclicVec (n - ℓ) (b.2 : F)) αℓ ∧
      (∀ C : Submodule F (Fin n → F), IsRightSkewConstacyclicCode σ (b.1 : F) C →
        IsRightSkewConstacyclicCode σ (a.1 : F)
          (C.map (schurNormPowerEquiv σ n α₀).toLinearMap) ∧
        IsRankEquivalentCode F₀ (C.map (schurNormPowerEquiv σ n α₀).toLinearMap) C) ∧
      (∀ C : Submodule F (Fin (n - ℓ) → F), IsRightSkewConstacyclicCode σ (b.2 : F) C →
        IsRightSkewConstacyclicCode σ (a.2 : F)
          (C.map (schurNormPowerEquiv σ (n - ℓ) αℓ).toLinearMap) ∧
        IsRankEquivalentCode F₀ (C.map (schurNormPowerEquiv σ (n - ℓ) αℓ).toLinearMap) C) := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
  have : NeZero (n - ℓ) := ⟨Nat.ne_of_gt (Nat.sub_pos_of_lt hℓ)⟩
  obtain ⟨α, ha0, haℓ⟩ := hab.exists_norm
  rcases Subgroup.mem_zpowers_iff.mp (hζ ▸ Subgroup.mem_top α) with ⟨m, hm⟩
  have hM : 0 < q' - 1 := by omega
  set ξ₀ := subfieldUnitsHom F₀ ζ
  have hz1 : a.1⁻¹ * b.1 ∈ Subgroup.zpowers (normPowerUnitsHom σ n 0 ξ₀) :=
    Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [← map_zpow, ← map_zpow, hm]; ext; simp [← ha0]⟩
  have hz2 : a.2⁻¹ * b.2 ∈ Subgroup.zpowers (normPowerUnitsHom σ (n - ℓ) ℓ ξ₀) :=
    Subgroup.mem_zpowers_iff.mpr ⟨m, by rw [← map_zpow, ← map_zpow, hm]; ext; simp [← haℓ]⟩
  have hord1 : orderOf (normPowerUnitsHom σ n 0 ξ₀) = (q' - 1) / Nat.gcd (qInt p r n) (q' - 1) := by
    have hgen : normPowerUnitsHom σ n 0 ξ₀ = ξ₀ ^ qInt p r n := by
      ext; simp [normPower_frobeniusPow_eq_pow_qInt σ hσ]
    rw [hgen, orderOf_pow_eq_div_gcd ξ₀ (horder ▸ hM), horder]
  have hord2 : orderOf (normPowerUnitsHom σ (n - ℓ) ℓ ξ₀) =
      (q' - 1) / Nat.gcd (qInt p r (n - ℓ)) (q' - 1) := by
    have hgen : normPowerUnitsHom σ (n - ℓ) ℓ ξ₀ = ξ₀ ^ (p ^ (r * ℓ) * qInt p r (n - ℓ)) := by
      ext; simp [normPower_frobeniusPow_eq_pow_qInt σ hσ, iterate_frobeniusPow σ hσ, ← pow_mul,
        mul_comm (p ^ (r * ℓ))]
    rw [hgen, orderOf_pow_eq_div_gcd ξ₀ (horder ▸ hM), horder,
      (hcop.pow_left (r * ℓ)).gcd_mul_left_cancel (qInt p r (n - ℓ))]
  have hpow1 : (a.1⁻¹ * b.1) ^ ((q' - 1) / Nat.gcd (qInt p r n) (q' - 1)) = 1 := by
    rcases Subgroup.mem_zpowers_iff.mp hz1 with ⟨t, ht⟩
    rw [← ht, ← zpow_natCast, ← zpow_mul, mul_comm t _, zpow_mul, zpow_natCast,
      ← hord1, pow_orderOf_eq_one, one_zpow]
  have hpow2 : (a.2⁻¹ * b.2) ^ ((q' - 1) / Nat.gcd (qInt p r (n - ℓ)) (q' - 1)) = 1 := by
    rcases Subgroup.mem_zpowers_iff.mp hz2 with ⟨t, ht⟩
    rw [← ht, ← zpow_natCast, ← zpow_mul, mul_comm t _, zpow_mul, zpow_natCast,
      ← hord2, pow_orderOf_eq_one, one_zpow]
  have hiter_mem_all : ∀ t : ℕ, (σ : F → F)^[t] ((α : F₀) : F) ∈ F₀ := fun t ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [Function.iterate_succ_apply']; exact hσF₀ _ ih
  have hiter_ne : (σ : F → F)^[ℓ] ((α : F₀) : F) ≠ 0 := by
    have hα_ne : ((α : F₀) : F) ≠ 0 := fun h0' ↦ Units.ne_zero α (Subtype.ext h0')
    have hiter_inj : ∀ t : ℕ, (σ : F → F)^[t] ((α : F₀) : F) ≠ 0 := fun t ↦ by
      induction t with
      | zero => simp [hα_ne]
      | succ t ih =>
        rw [Function.iterate_succ_apply']
        exact fun hz ↦ ih (σ.toRingHom.injective (hz.trans (map_zero σ).symm))
    exact hiter_inj ℓ
  let α_sub_ℓ : F₀ˣ := Units.mk0 ⟨(σ : F → F)^[ℓ] ((α : F₀) : F), hiter_mem_all ℓ⟩
    (fun h ↦ hiter_ne (congrArg Subtype.val h))
  have hsub_ℓ : subfieldUnitsHom F₀ α_sub_ℓ = iterateUnitsHom σ ℓ (subfieldUnitsHom F₀ α) := by
    ext; rfl
  have hc1 : ∀ i : Fin n, constacyclicVec n (a.1 : F) i *
      normPower σ 0 ((σ : F → F)^[(i : ℕ)] ((α : F₀) : F)) (n - (i : ℕ)) =
      constacyclicVec n (b.1 : F) i := fun i ↦ by
    simp only [constacyclicVec_apply]
    split_ifs with hi
    · rw [hi]; simpa using ha0
    · exact zero_mul _
  have hc2 : ∀ i : Fin (n - ℓ), constacyclicVec (n - ℓ) (a.2 : F) i *
      normPower σ 0 ((σ : F → F)^[(i : ℕ)] ((α_sub_ℓ : F₀) : F)) ((n - ℓ) - (i : ℕ)) =
      constacyclicVec (n - ℓ) (b.2 : F) i := fun i ↦ by
    simp only [constacyclicVec_apply]
    split_ifs with hi
    · rw [hi]; simpa [α_sub_ℓ] using haℓ
    · exact zero_mul _
  have hscale1 := (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ
    (Units.ne_zero (subfieldUnitsHom F₀ α))
    (constacyclicVec n (a.1 : F)) (constacyclicVec n (b.1 : F))).mpr hc1
  have hscale2 := (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ
    (Units.ne_zero (subfieldUnitsHom F₀ α_sub_ℓ))
    (constacyclicVec (n - ℓ) (a.2 : F)) (constacyclicVec (n - ℓ) (b.2 : F))).mpr hc2
  refine ⟨⟨hz1, hz2⟩, ⟨hpow1, hpow2⟩, α,
    (isScalePetitIso_rank_of_invariant σ hσF₀ _ _ α).mpr hc1,
    hsub_ℓ ▸ (isScalePetitIso_rank_of_invariant σ hσF₀ _ _ α_sub_ℓ).mpr hc2,
    fun C hC ↦ ?_, fun C hC ↦ ?_⟩
  · have hmap := isRightSkewPolycyclicCode_map_schurNormPowerEquiv_rank σ hσF₀ α hscale1 hC
    exact ⟨hmap.1, hmap.2.1⟩
  · have hmap := isRightSkewPolycyclicCode_map_schurNormPowerEquiv_rank σ hσF₀ α_sub_ℓ hscale2 hC
    dsimp only at hmap
    change IsRightSkewPolycyclicCode σ (constacyclicVec (n - ℓ) (a.2 : F))
        (C.map (schurNormPowerEquiv σ (n - ℓ) (subfieldUnitsHom F₀ α_sub_ℓ)).toLinearMap) ∧
      IsRankEquivalentCode F₀
        (C.map (schurNormPowerEquiv σ (n - ℓ) (subfieldUnitsHom F₀ α_sub_ℓ)).toLinearMap) C ∧
      _ at hmap
    rw [hsub_ℓ] at hmap; exact ⟨hmap.1, hmap.2.1⟩

/-- Over the fixed subfield `fixedSubfield σ` with generator $\zeta$ of order $q_0 - 1 > 0$, rank
$(n, \ell, \sigma, F^\sigma)$-equivalence between $(a_0, a_\ell)$ and $(b_0, b_\ell)$ implies
$(a_i^{-1} b_i)^{d_i} = 1$ for $d_i = (q_0 - 1) / \gcd(n - i, q_0 - 1)$ ($i \in \{0, \ell\}$),
$a_i^{-1} b_i \in \langle \alpha^{n - i} \rangle$ for a fixed unit $\alpha \in (F^\sigma)^\times$,
and rank-metric constacyclic Petit isometries and code equivalences at lengths $n$ and $n - \ell$.
-/
theorem rankTrinomialEquiv_fixedSubfield_constacyclic_props {q₀ n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < n)
    (hq₀ : 1 < q₀) {ζ : (fixedSubfield σ)ˣ} (hζ : Subgroup.zpowers ζ = ⊤)
    (horder : orderOf (subfieldUnitsHom (fixedSubfield σ) ζ) = q₀ - 1) {a b : Fˣ × Fˣ}
    (hab : IsRankTrinomialEquiv σ (fixedSubfield σ) h0 hℓ a b) :
    let d₀ := (q₀ - 1) / Nat.gcd n (q₀ - 1)
    let dℓ := (q₀ - 1) / Nat.gcd (n - ℓ) (q₀ - 1)
    ((a.1⁻¹ * b.1) ^ d₀ = 1 ∧ (a.2⁻¹ * b.2) ^ dℓ = 1) ∧
    ∃ α : (fixedSubfield σ)ˣ,
      let α₀ := subfieldUnitsHom (fixedSubfield σ) α
      a.1⁻¹ * b.1 ∈ Subgroup.zpowers (α₀ ^ n) ∧
      a.2⁻¹ * b.2 ∈ Subgroup.zpowers (α₀ ^ (n - ℓ)) ∧
      have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
      have : NeZero (n - ℓ) := ⟨Nat.ne_of_gt (Nat.sub_pos_of_lt hℓ)⟩
      IsScalePetitIso σ (rankDist (fixedSubfield σ))
        (constacyclicVec n (a.1 : F)) (constacyclicVec n (b.1 : F)) α₀ ∧
      IsScalePetitIso σ (rankDist (fixedSubfield σ))
        (constacyclicVec (n - ℓ) (a.2 : F)) (constacyclicVec (n - ℓ) (b.2 : F)) α₀ ∧
      (∀ C : Submodule F (Fin n → F), IsRightSkewConstacyclicCode σ (b.1 : F) C →
        IsRightSkewConstacyclicCode σ (a.1 : F)
          (C.map (schurNormPowerEquiv σ n α₀).toLinearMap) ∧
        IsRankEquivalentCode (fixedSubfield σ)
          (C.map (schurNormPowerEquiv σ n α₀).toLinearMap) C) ∧
      (∀ C : Submodule F (Fin (n - ℓ) → F), IsRightSkewConstacyclicCode σ (b.2 : F) C →
        IsRightSkewConstacyclicCode σ (a.2 : F)
          (C.map (schurNormPowerEquiv σ (n - ℓ) α₀).toLinearMap) ∧
        IsRankEquivalentCode (fixedSubfield σ)
          (C.map (schurNormPowerEquiv σ (n - ℓ) α₀).toLinearMap) C) := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
  have : NeZero (n - ℓ) := ⟨Nat.ne_of_gt (Nat.sub_pos_of_lt hℓ)⟩
  obtain ⟨α, ha0, haℓ⟩ := hab.exists_norm
  have hfix : σ ((α : fixedSubfield σ) : F) = ((α : fixedSubfield σ) : F) :=
    (α : fixedSubfield σ).2
  rw [normPower_of_fixed σ hfix n] at ha0
  rw [Function.iterate_fixed hfix ℓ, normPower_of_fixed σ hfix (n - ℓ)] at haℓ
  rcases Subgroup.mem_zpowers_iff.mp (hζ ▸ Subgroup.mem_top α) with ⟨m, rfl⟩
  have hM : 0 < q₀ - 1 := by omega
  set ξ₀ := subfieldUnitsHom (fixedSubfield σ) ζ
  have hval_m : (((ζ ^ m : (fixedSubfield σ)ˣ) : fixedSubfield σ) : F) = ((ξ₀ ^ m : Fˣ) : F) := by
    rw [← coe_subfieldUnitsHom, map_zpow]
  have ha1_eq : a.1⁻¹ * b.1 = (ξ₀ ^ m) ^ n := by
    have ha0' : (a.1 : F) * ((ξ₀ ^ m : Fˣ) : F) ^ n = (b.1 : F) := by rwa [← hval_m]
    ext; simp [← ha0']
  have ha2_eq : a.2⁻¹ * b.2 = (ξ₀ ^ m) ^ (n - ℓ) := by
    have haℓ' : (a.2 : F) * ((ξ₀ ^ m : Fˣ) : F) ^ (n - ℓ) = (b.2 : F) := by rwa [← hval_m]
    ext; simp [← haℓ']
  have hord1 : orderOf (ξ₀ ^ n) = (q₀ - 1) / Nat.gcd n (q₀ - 1) := by
    rw [orderOf_pow_eq_div_gcd ξ₀ (horder ▸ hM), horder]
  have hord2 : orderOf (ξ₀ ^ (n - ℓ)) = (q₀ - 1) / Nat.gcd (n - ℓ) (q₀ - 1) := by
    rw [orderOf_pow_eq_div_gcd ξ₀ (horder ▸ hM), horder]
  have hcomm : ∀ (x : Fˣ) (t : ℤ) (k : ℕ), (x ^ t) ^ k = (x ^ k) ^ t := fun _ _ _ ↦ by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have hpow1 : (a.1⁻¹ * b.1) ^ ((q₀ - 1) / Nat.gcd n (q₀ - 1)) = 1 := by
    rw [ha1_eq, hcomm, hcomm, ← hord1, pow_orderOf_eq_one, one_zpow]
  have hpow2 : (a.2⁻¹ * b.2) ^ ((q₀ - 1) / Nat.gcd (n - ℓ) (q₀ - 1)) = 1 := by
    rw [ha2_eq, hcomm, hcomm, ← hord2, pow_orderOf_eq_one, one_zpow]
  have hc1 : ∀ i : Fin n, constacyclicVec n (a.1 : F) i *
      normPower σ 0 ((σ : F → F)^[(i : ℕ)] (((ζ ^ m : (fixedSubfield σ)ˣ) : fixedSubfield σ) : F))
        (n - (i : ℕ)) = constacyclicVec n (b.1 : F) i := fun i ↦ by
    simp only [constacyclicVec_apply]; split_ifs with hi
    · rw [hi, Function.iterate_zero_apply, Nat.sub_zero, normPower_of_fixed σ hfix n]; exact ha0
    · exact zero_mul _
  have hc2 : ∀ i : Fin (n - ℓ), constacyclicVec (n - ℓ) (a.2 : F) i *
      normPower σ 0 ((σ : F → F)^[(i : ℕ)] (((ζ ^ m : (fixedSubfield σ)ˣ) : fixedSubfield σ) : F))
        ((n - ℓ) - (i : ℕ)) = constacyclicVec (n - ℓ) (b.2 : F) i := fun i ↦ by
    simp only [constacyclicVec_apply]; split_ifs with hi
    · rw [hi, Function.iterate_zero_apply, Nat.sub_zero, normPower_of_fixed σ hfix (n - ℓ)]
      exact haℓ
    · exact zero_mul _
  have hscale1 := (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ
    (Units.ne_zero (subfieldUnitsHom (fixedSubfield σ) (ζ ^ m)))
    (constacyclicVec n (a.1 : F)) (constacyclicVec n (b.1 : F))).mpr hc1
  have hscale2 := (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ
    (Units.ne_zero (subfieldUnitsHom (fixedSubfield σ) (ζ ^ m)))
    (constacyclicVec (n - ℓ) (a.2 : F)) (constacyclicVec (n - ℓ) (b.2 : F))).mpr hc2
  have hinv := fixedSubfield_invariant σ
  refine ⟨⟨hpow1, hpow2⟩, ζ ^ m,
    ⟨1, by dsimp only; rw [zpow_one, map_zpow]; exact ha1_eq.symm⟩,
    ⟨1, by dsimp only; rw [zpow_one, map_zpow]; exact ha2_eq.symm⟩,
    (isScalePetitIso_rank_of_invariant σ hinv _ _ (ζ ^ m)).mpr hc1,
    (isScalePetitIso_rank_of_invariant σ hinv _ _ (ζ ^ m)).mpr hc2,
    fun C hC ↦ ?_, fun C hC ↦ ?_⟩
  · exact ⟨(isRightSkewPolycyclicCode_map_schurNormPowerEquiv_rank σ hinv (ζ ^ m) hscale1 hC).1,
      (isRightSkewPolycyclicCode_map_schurNormPowerEquiv_rank σ hinv (ζ ^ m) hscale1 hC).2.1⟩
  · exact ⟨(isRightSkewPolycyclicCode_map_schurNormPowerEquiv_rank σ hinv (ζ ^ m) hscale2 hC).1,
      (isRightSkewPolycyclicCode_map_schurNormPowerEquiv_rank σ hinv (ζ ^ m) hscale2 hC).2.1⟩

end RankTrinomialEquivalence

end Papers.arxiv_2507_17571
