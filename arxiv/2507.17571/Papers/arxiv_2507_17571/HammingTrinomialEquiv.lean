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

public import Papers.arxiv_2507_17571.ScaleQuotientIso

import Mathlib.GroupTheory.Coset.Card

/-!
# Hamming Equivalence of Skew Trinomial Codes

This module formalizes Hamming $(n, \ell, \sigma)$-equivalence of skew $(\ell, \sigma)$-trinomial
codes, orbit counting, unique coset representatives, and reduction to skew constacyclic codes from
Section 4.1 of Hassan Ou-azzou, Anna-Lena Horlemann, and Nuh Aydin, *Bounds and Equivalence of Skew
Polycyclic Codes over Finite Fields* (`arXiv:2507.17571v2`).

## Main declarations

- `IsHammingTrinomialEquiv`, `isEquivalence_isHammingTrinomialEquiv`,
  `isHammingTrinomialEquiv_id_iff`, `isRightSkewTrinomialCode_map_of_isHammingTrinomialEquiv`:
  Hamming $(n, \ell, \sigma)$-equivalence and isometric trinomial code transport.
- `hammingTrinomialSubgroup`, `isHammingTrinomialEquiv_tfae`, `hammingTrinomialClassCount`,
  `hammingTrinomialClassCount_eq_forms`, `card_quotient_hammingTrinomialSubgroup`: cyclic norm
  subgroup characterization and exact orbit counts.
- `centralTrinomialClassCount`, `card_quotient_centralTrinomial_of_full_norm`,
  `remark_4_6_central_count_mismatch`: orbit counts on central trinomials under full $F^\times$
  scaling versus $(F^\sigma)^\times$ scaling.
- `isHammingTrinomialEquiv_one_one_iff`, `existsUnique_hammingTrinomialEquiv_rep`,
  `hammingTrinomialEquiv_constacyclic_props`,
  `isRightSkewTrinomial_and_constacyclic_of_common_rightDvd`: equivalence to $x^n - x^\ell - 1$,
  unique coset representatives, and reduction to skew constacyclic codes.

## Source correspondence

- Definition 4.3 (`\label{Def_Iso}`, `Version_2.tex:1300-1317`): `IsHammingTrinomialEquiv`,
  `isEquivalence_isHammingTrinomialEquiv`.
- Remark 4.4 (`\label{Remark.3}`, `Version_2.tex:1324-1330`): `isHammingTrinomialEquiv_id_iff`,
  `isRightSkewTrinomialCode_map_of_isHammingTrinomialEquiv`.
- Theorem 4.5 (`\label{Th.1}`, `Version_2.tex:1336-1546`): `hammingTrinomialSubgroup`,
  `isHammingTrinomialEquiv_tfae`, `hammingTrinomialClassCount`,
  `hammingTrinomialClassCount_eq_forms`, `card_quotient_hammingTrinomialSubgroup`.
- Remark 4.6 (`\label{Remark_TwoSided}`, `Version_2.tex:1549-1556`):
  `centralTrinomialClassCount`, `card_quotient_centralTrinomial_of_full_norm`,
  `remark_4_6_central_count_mismatch`.
- Corollary 4.7 (`\label{Equiv_1}`, `Version_2.tex:1560-1601`):
  `isHammingTrinomialEquiv_one_one_iff`.
- Theorem 4.8 (`\label{Equiv_2}`, `Version_2.tex:1609-1630`):
  `existsUnique_hammingTrinomialEquiv_rep`.
- Proposition 4.9 (`\label{Eq_Consta}`, `Version_2.tex:1638-1671`):
  `hammingTrinomialEquiv_constacyclic_props`,
  `isRightSkewTrinomial_and_constacyclic_of_common_rightDvd`.

## Formalization Notes

- Remark 4.6 (`\label{Remark_TwoSided}`, `Version_2.tex:1549-1556`): when $\sigma$ has order $\mu$
  dividing $n$ and $\ell$, scaling central trinomials over $F^\sigma$ by all $\alpha \in F^\times$
  uses $N_\mu^\sigma(\xi)$ of order $q_0 - 1$, giving index
  `centralTrinomialClassCount q₀ (n / μ) (ℓ / μ)` rather than `centralTrinomialClassCount q₀ n ℓ`
  (`card_quotient_centralTrinomial_of_full_norm`, `remark_4_6_central_count_mismatch`).
-/

@[expose] public section

noncomputable section

open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

section HammingTrinomialEquivalence

variable {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] (σ : F →ₐ[k] F)

/-- For $0 < \ell < n$, two pairs $(a_0, a_\ell), (b_0, b_\ell) \in F^\times \times F^\times$ are
*Hamming $(n, \ell, \sigma)$-equivalent* if there exists $\alpha \in F^\times$ such that
$f(x) \mapsto f(\alpha x)$ induces an $F$-morphism Hamming isometry between the Petit quotients
$F[x; \sigma] / \langle x^n - b_\ell x^\ell - b_0 \rangle$ and
$F[x; \sigma] / \langle x^n - a_\ell x^\ell - a_0 \rangle$. -/
def IsHammingTrinomialEquiv [DecidableEq F] {n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < n)
    (a b : Fˣ × Fˣ) : Prop :=
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
  ∃ α : Fˣ, IsScalePetitIso σ hammingDistance
    (trinomialVec n ℓ (a.1 : F) (a.2 : F)) (trinomialVec n ℓ (b.1 : F) (b.2 : F)) α

@[simp]
theorem isHammingTrinomialEquiv_iff_exists_norm [DecidableEq F] {n ℓ : ℕ}
    (h0 : 0 < ℓ) (hℓ : ℓ < n) (a b : Fˣ × Fˣ) :
    IsHammingTrinomialEquiv σ h0 hℓ a b ↔
      ∃ α : Fˣ, (a.1 : F) * normPower σ 0 (α : F) n = (b.1 : F) ∧
        (a.2 : F) * normPower σ 0 ((σ : F → F)^[ℓ] (α : F)) (n - ℓ) = (b.2 : F) := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
  dsimp [IsHammingTrinomialEquiv]
  refine exists_congr fun α ↦ ?_
  rw [isScalePetitIso_hamming_iff]
  constructor
  · intro h
    have h0' := h ⟨0, lt_trans h0 hℓ⟩
    have hℓ' := h ⟨ℓ, hℓ⟩
    simp only [trinomialVec_apply, ↓reduceIte, Function.iterate_zero, id_eq,
      Nat.sub_zero, Ne.symm (ne_of_lt h0)] at h0' hℓ'
    exact ⟨h0', hℓ'⟩
  · rintro ⟨ha0, haℓ⟩ ⟨i, hi⟩
    simp only [trinomialVec_apply]
    split_ifs with hi0 hiℓ
    · subst hi0; simpa using ha0
    · subst hiℓ; exact haℓ
    · exact zero_mul _

theorem isHammingTrinomialEquiv_iff_exists_mul [DecidableEq F] {n ℓ : ℕ}
    (h0 : 0 < ℓ) (hℓ : ℓ < n) (a b : Fˣ × Fˣ) :
    IsHammingTrinomialEquiv σ h0 hℓ a b ↔ ∃ α : Fˣ, a * trinomialNormHom σ n ℓ α = b := by
  rw [isHammingTrinomialEquiv_iff_exists_norm]
  simp [Prod.ext_iff, Units.ext_iff]

/-- `IsHammingTrinomialEquiv σ h0 hℓ` is an equivalence relation on $F^\times \times F^\times$. -/
theorem isEquivalence_isHammingTrinomialEquiv [DecidableEq F] {n ℓ : ℕ}
    (h0 : 0 < ℓ) (hℓ : ℓ < n) :
    Equivalence (IsHammingTrinomialEquiv σ h0 hℓ) where
  refl a := (isHammingTrinomialEquiv_iff_exists_mul σ h0 hℓ a a).mpr ⟨1, by simp⟩
  symm {a b} h := by
    obtain ⟨α, hα⟩ := (isHammingTrinomialEquiv_iff_exists_mul σ h0 hℓ a b).mp h
    refine (isHammingTrinomialEquiv_iff_exists_mul σ h0 hℓ b a).mpr ⟨α⁻¹, ?_⟩
    rw [← hα, map_inv, mul_inv_cancel_right]
  trans {a b c} hab hbc := by
    obtain ⟨α, hα⟩ := (isHammingTrinomialEquiv_iff_exists_mul σ h0 hℓ a b).mp hab
    obtain ⟨β, hβ⟩ := (isHammingTrinomialEquiv_iff_exists_mul σ h0 hℓ b c).mp hbc
    refine (isHammingTrinomialEquiv_iff_exists_mul σ h0 hℓ a c).mpr ⟨α * β, ?_⟩
    rw [map_mul, ← mul_assoc, hα, hβ]

/-- When $\sigma = \mathrm{id}$, $(a_0, a_\ell)$ and $(b_0, b_\ell)$ are Hamming
$(n, \ell, \mathrm{id})$-equivalent if and only if there exists $\alpha \in F^\times$ such that
$a_0 \alpha^n = b_0$ and $a_\ell \alpha^{n-\ell} = b_\ell$. -/
theorem isHammingTrinomialEquiv_id_iff [DecidableEq F] {n ℓ : ℕ}
    (h0 : 0 < ℓ) (hℓ : ℓ < n) (a b : Fˣ × Fˣ) :
    IsHammingTrinomialEquiv (AlgHom.id k F) h0 hℓ a b ↔
      ∃ α : Fˣ, (a.1 : F) * (α : F) ^ n = (b.1 : F) ∧
        (a.2 : F) * (α : F) ^ (n - ℓ) = (b.2 : F) := by
  rw [isHammingTrinomialEquiv_iff_exists_norm]
  refine exists_congr fun α ↦ ?_
  have h1 : normPower (AlgHom.id k F) 0 (α : F) n = (α : F) ^ n :=
    normPower_of_fixed (AlgHom.id k F) rfl n
  have h2 : normPower (AlgHom.id k F) 0 (((AlgHom.id k F : F → F)^[ℓ]) (α : F)) (n - ℓ) =
      (α : F) ^ (n - ℓ) := by
    have hiter : ((AlgHom.id k F : F → F)^[ℓ]) (α : F) = (α : F) :=
      congrFun (Function.iterate_id ℓ) (α : F)
    rw [hiter, normPower_of_fixed (AlgHom.id k F) rfl]
  rw [h1, h2]

/-- Every Hamming $(n, \ell, \sigma)$-equivalence between $(a_0, a_\ell)$ and $(b_0, b_\ell)$ maps
every right skew $(\ell, \sigma)$-trinomial code associated with $(b_0, b_\ell)$ onto a
Hamming-equivalent right skew $(\ell, \sigma)$-trinomial code associated with $(a_0, a_\ell)$ of
the same dimension. -/
theorem isRightSkewTrinomialCode_map_of_isHammingTrinomialEquiv [DecidableEq F] {n ℓ : ℕ}
    (h0 : 0 < ℓ) (hℓ : ℓ < n) {a b : Fˣ × Fˣ}
    (hab : IsHammingTrinomialEquiv σ h0 hℓ a b)
    {C : Submodule F (Fin n → F)}
    (hC : IsRightSkewTrinomialCode σ ℓ (b.1 : F) (b.2 : F) C) :
    ∃ α : Fˣ,
      IsRightSkewTrinomialCode σ ℓ (a.1 : F) (a.2 : F)
        (C.map (schurNormPowerEquiv σ n α).toLinearMap) ∧
      IsHammingEquivalentCode (C.map (schurNormPowerEquiv σ n α).toLinearMap) C ∧
      Module.finrank F (C.map (schurNormPowerEquiv σ n α).toLinearMap) = Module.finrank F C := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
  obtain ⟨α, hcoord⟩ := hab
  have hcoord' := hcoord.forall_coord
  have hscale := (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ (Units.ne_zero α)
    (trinomialVec n ℓ (a.1 : F) (a.2 : F)) (trinomialVec n ℓ (b.1 : F) (b.2 : F))).mpr hcoord'
  have hmap := isRightSkewPolycyclicCode_map_schurNormPowerEquiv σ α hscale hC.2.2.2.2
  exact ⟨α, ⟨h0, hℓ, Units.ne_zero a.1, Units.ne_zero a.2, hmap.1⟩, hmap.2⟩

/-- The cyclic subgroup $H_{\ell, \sigma} \le F^\times \times F^\times$ generated by
$(N_n^\sigma(\xi), N_{n-\ell}^\sigma(\sigma^\ell(\xi)))$. -/
def hammingTrinomialSubgroup (n ℓ : ℕ) (ξ : Fˣ) : Subgroup (Fˣ × Fˣ) :=
  Subgroup.zpowers (trinomialNormHom σ n ℓ ξ)

/-- Equivalent characterizations of `IsHammingTrinomialEquiv σ h0 hℓ a b` when $\xi$ generates
$F^\times$: polynomial scaling of `trinomialModulus`, skew norm-power equations
$a_0 N_n^\sigma(\alpha) = b_0$ and $a_\ell N_n^\sigma(\alpha) = N_\ell^\sigma(\alpha) b_\ell$,
orbit membership under `trinomialNormHom`, coset membership in `hammingTrinomialSubgroup`, and
multiplicativity of `scaleQuotLinearMap` with respect to `petitMul`. -/
theorem isHammingTrinomialEquiv_tfae [DecidableEq F] {n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < n)
    {ξ : Fˣ} (hξ : Subgroup.zpowers ξ = ⊤) (a b : Fˣ × Fˣ) :
    (IsHammingTrinomialEquiv σ h0 hℓ a b ↔
      ∃ α : Fˣ,
        scaleSkewPoly σ (α : F) (trinomialModulus σ n ℓ (b.1 : F) (b.2 : F)) =
          C (normPower σ 0 (α : F) n) * trinomialModulus σ n ℓ (a.1 : F) (a.2 : F)) ∧
    (IsHammingTrinomialEquiv σ h0 hℓ a b ↔
      ∃ α : Fˣ, (a.1 : F) * normPower σ 0 (α : F) n = (b.1 : F) ∧
        (a.2 : F) * normPower σ 0 (α : F) n = normPower σ 0 (α : F) ℓ * (b.2 : F)) ∧
    (IsHammingTrinomialEquiv σ h0 hℓ a b ↔
      ∃ α : Fˣ, a * trinomialNormHom σ n ℓ α = b) ∧
    (IsHammingTrinomialEquiv σ h0 hℓ a b ↔
      a⁻¹ * b ∈ hammingTrinomialSubgroup σ n ℓ ξ) ∧
    (IsHammingTrinomialEquiv σ h0 hℓ a b ↔
      ∃ α : Fˣ,
        have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
        let hf₁ := (monic_modulusPoly σ
          (trinomialVec n ℓ (a.1 : F) (a.2 : F))).isUnit_leadingCoeff
        let hf₂ := (monic_modulusPoly σ
          (trinomialVec n ℓ (b.1 : F) (b.2 : F))).isUnit_leadingCoeff
        ∀ x y,
          scaleQuotLinearMap σ (modulusPoly σ (trinomialVec n ℓ (a.1 : F) (a.2 : F))) hf₂ (α : F)
            (petitMul σ hf₂ x y) =
          petitMul σ hf₁
            (scaleQuotLinearMap σ (modulusPoly σ (trinomialVec n ℓ (a.1 : F) (a.2 : F)))
              hf₂ (α : F) x)
            (scaleQuotLinearMap σ (modulusPoly σ (trinomialVec n ℓ (a.1 : F) (a.2 : F)))
              hf₂ (α : F) y)) := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
  refine ⟨?_, ?_, isHammingTrinomialEquiv_iff_exists_mul σ h0 hℓ a b, ?_, ?_⟩
  · rw [isHammingTrinomialEquiv_iff_exists_norm]
    refine exists_congr fun α ↦ ?_
    exact (scaleSkewPoly_trinomialModulus_eq_C_mul_iff σ h0 hℓ (Units.ne_zero α)
      (a.1 : F) (a.2 : F) (b.1 : F) (b.2 : F)).symm
  · rw [isHammingTrinomialEquiv_iff_exists_norm]
    refine exists_congr fun α ↦ and_congr_right fun _ ↦ ?_
    have hα0 : (α : F) ≠ 0 := Units.ne_zero α
    have hsub := (normPower_mul_inv_eq_sub σ hα0 (le_of_lt hℓ)).symm
    rw [hsub, normPower_inv, ← mul_assoc]
    have hnl : normPower σ 0 (α : F) ℓ ≠ 0 := normPower_ne_zero σ hα0 ℓ
    exact ⟨fun h ↦ by rw [← h, mul_comm (normPower σ 0 (α : F) ℓ), mul_assoc,
      inv_mul_cancel₀ hnl, mul_one],
      fun h ↦ by rw [h, mul_comm (normPower σ 0 (α : F) ℓ), mul_assoc,
        mul_inv_cancel₀ hnl, mul_one]⟩
  · rw [isHammingTrinomialEquiv_iff_exists_mul, hammingTrinomialSubgroup]
    constructor
    · rintro ⟨α, hα⟩
      have hmem : α ∈ Subgroup.zpowers ξ := hξ ▸ Subgroup.mem_top α
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, rfl⟩
      refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
      rw [← map_zpow, ← hα, inv_mul_cancel_left]
    · intro hmem
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
      refine ⟨ξ ^ m, ?_⟩
      rw [map_zpow, hm, mul_inv_cancel_left]
  · rw [isHammingTrinomialEquiv_iff_exists_norm]
    refine exists_congr fun α ↦ ?_
    have hn2 : 2 ≤ n := by omega
    have hmul := scaleQuotLinearMap_petitMul_iff σ hn2 (Units.ne_zero α)
      (trinomialVec n ℓ (a.1 : F) (a.2 : F)) (trinomialVec n ℓ (b.1 : F) (b.2 : F))
    dsimp only at hmul
    rw [hmul]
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

/-- Closed-form count of Hamming $(n, \ell, \sigma)$-equivalence classes of skew
$(\ell, \sigma)$-trinomial codes over $\mathbb{F}_q$ with $\sigma(a) = a^{p^r}$:
$$N_{(n, \ell, \sigma)} =
  \frac{(q - 1)^2}{\mathrm{lcm}\!\left(\frac{q - 1}{\gcd([n]_r, q - 1)},
    \frac{q - 1}{\gcd([n - \ell]_r, q - 1)}\right)}.$$ -/
def hammingTrinomialClassCount (q p r n ℓ : ℕ) : ℕ :=
  (q - 1) ^ 2 /
    Nat.lcm ((q - 1) / Nat.gcd (qInt p r n) (q - 1))
      ((q - 1) / Nat.gcd (qInt p r (n - ℓ)) (q - 1))

/-- With $d_0 = \gcd([n]_r, q - 1)$ and $d_\ell = \gcd([n - \ell]_r, q - 1)$ for $q > 1$,
`hammingTrinomialClassCount q p r n ℓ` equals $(q - 1) \gcd(d_0, d_\ell)$ and
$((q - 1) / \mathrm{lcm}(d_0, d_\ell)) d_0 d_\ell$. -/
theorem hammingTrinomialClassCount_eq_forms {q : ℕ} (hq : 1 < q) (p r n ℓ : ℕ) :
    let d₀ := Nat.gcd (qInt p r n) (q - 1)
    let dℓ := Nat.gcd (qInt p r (n - ℓ)) (q - 1)
    hammingTrinomialClassCount q p r n ℓ = (q - 1) * Nat.gcd d₀ dℓ ∧
      hammingTrinomialClassCount q p r n ℓ =
        ((q - 1) / Nat.lcm d₀ dℓ) * d₀ * dℓ := by
  dsimp only
  set M := q - 1
  have hM : 0 < M := by omega
  set d₀ := Nat.gcd (qInt p r n) M
  set dℓ := Nat.gcd (qInt p r (n - ℓ)) M
  have hd0 : d₀ ∣ M := Nat.gcd_dvd_right _ _
  have hdℓ : dℓ ∣ M := Nat.gcd_dvd_right _ _
  have hlcm_dvd : Nat.lcm d₀ dℓ ∣ M := Nat.lcm_dvd hd0 hdℓ
  have hgcd_dvd : Nat.gcd d₀ dℓ ∣ M := dvd_trans (Nat.gcd_dvd_left d₀ dℓ) hd0
  have hlcm_eq := lcm_div_eq_div_gcd hd0 hdℓ
  have h1 : hammingTrinomialClassCount q p r n ℓ = M * Nat.gcd d₀ dℓ := by
    dsimp [hammingTrinomialClassCount]
    rw [hlcm_eq, sq]
    have hdiv_pos : 0 < M / Nat.gcd d₀ dℓ :=
      Nat.div_pos (Nat.le_of_dvd hM hgcd_dvd)
        (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_right _ hM))
    calc
      M * M / (M / Nat.gcd d₀ dℓ) =
          (M / Nat.gcd d₀ dℓ) * Nat.gcd d₀ dℓ * M / (M / Nat.gcd d₀ dℓ) := by
        rw [Nat.div_mul_cancel hgcd_dvd]
      _ = (M / Nat.gcd d₀ dℓ) * (M * Nat.gcd d₀ dℓ) / (M / Nat.gcd d₀ dℓ) := by ring_nf
      _ = M * Nat.gcd d₀ dℓ := Nat.mul_div_right _ hdiv_pos
  refine ⟨h1, ?_⟩
  rw [h1]
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_dvd_of_pos hlcm_dvd hM)
  calc
    M * Nat.gcd d₀ dℓ * Nat.lcm d₀ dℓ = M * (Nat.gcd d₀ dℓ * Nat.lcm d₀ dℓ) := by ring
    _ = M * (d₀ * dℓ) := by rw [Nat.gcd_mul_lcm]
    _ = (M / Nat.lcm d₀ dℓ * Nat.lcm d₀ dℓ) * (d₀ * dℓ) := by rw [Nat.div_mul_cancel hlcm_dvd]
    _ = M / Nat.lcm d₀ dℓ * d₀ * dℓ * Nat.lcm d₀ dℓ := by ring

/-- When $\sigma(a) = a^{p^r}$, $|F^\times| = q - 1 > 0$, $\xi$ has order $q - 1$, and
$\gcd(p, q - 1) = 1$, the quotient group $(F^\times \times F^\times) \⧸ H_{\ell, \sigma}$ of
Hamming $(n, \ell, \sigma)$-equivalence classes has cardinality
`hammingTrinomialClassCount q p r n ℓ`. -/
theorem card_quotient_hammingTrinomialSubgroup [Fintype Fˣ] {q p r n ℓ : ℕ}
    (hcard : Fintype.card Fˣ = q - 1) (hq : 1 < q)
    (hσ : ∀ a : F, σ a = a ^ (p ^ r)) (hcop : Nat.Coprime p (q - 1))
    {ξ : Fˣ} (horder : orderOf ξ = q - 1) :
    Nat.card ((Fˣ × Fˣ) ⧸ hammingTrinomialSubgroup σ n ℓ ξ) =
      hammingTrinomialClassCount q p r n ℓ := by
  have hM : 0 < q - 1 := by omega
  have hgen : trinomialNormHom σ n ℓ ξ =
      (ξ ^ qInt p r n, ξ ^ (p ^ (r * ℓ) * qInt p r (n - ℓ))) := by
    ext
    · simp [normPower_frobeniusPow_eq_pow_qInt σ hσ]
    · simp [normPower_frobeniusPow_eq_pow_qInt σ hσ, iterate_frobeniusPow σ hσ,
        ← pow_mul, mul_comm (p ^ (r * ℓ))]
  have hord_gen : orderOf (trinomialNormHom σ n ℓ ξ) =
      Nat.lcm ((q - 1) / Nat.gcd (qInt p r n) (q - 1))
        ((q - 1) / Nat.gcd (qInt p r (n - ℓ)) (q - 1)) := by
    rw [hgen, orderOf_prod, orderOf_pow_eq_div_gcd ξ (horder ▸ hM),
      orderOf_pow_eq_div_gcd ξ (horder ▸ hM), horder]
    have hcop_pow : Nat.Coprime (p ^ (r * ℓ)) (q - 1) := hcop.pow_left _
    rw [hcop_pow.gcd_mul_left_cancel (qInt p r (n - ℓ))]
  have hcard_H : Nat.card (hammingTrinomialSubgroup σ n ℓ ξ) =
      orderOf (trinomialNormHom σ n ℓ ξ) := Nat.card_zpowers _
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup (hammingTrinomialSubgroup σ n ℓ ξ)
  rw [Nat.card_prod, Nat.card_eq_fintype_card, hcard, ← sq, hcard_H, hord_gen] at hlag
  dsimp [hammingTrinomialClassCount]
  rw [hlag, Nat.mul_div_left]
  rw [← hord_gen, ← hcard_H]
  exact Nat.card_pos

/-- Closed-form orbit count $(q_0 - 1)^2 / \mathrm{lcm}((q_0 - 1)/\gcd(n, q_0 - 1),
(q_0 - 1)/\gcd(n - \ell, q_0 - 1))$ for cyclic scaling of pairs over a subfield of size $q_0$. -/
def centralTrinomialClassCount (q₀ n ℓ : ℕ) : ℕ :=
  (q₀ - 1) ^ 2 /
    Nat.lcm ((q₀ - 1) / Nat.gcd n (q₀ - 1))
      ((q₀ - 1) / Nat.gcd (n - ℓ) (q₀ - 1))

/-- When $\sigma$ has period $\mu$ on $F$ with $\mu \mid n$, $\mu \mid \ell$, and $\ell \le n$, if
$\zeta = N_\mu^\sigma(\xi)$ lies in $F_0$ and has order $q_0 - 1$, then under full
$\alpha \in F^\times$ scaling the induced cyclic subgroup of $F_0^\times \times F_0^\times$ is
generated by $(\zeta^{n/\mu}, \zeta^{(n-\ell)/\mu})$ and has index
`centralTrinomialClassCount q₀ (n / μ) (ℓ / μ)`. -/
theorem card_quotient_centralTrinomial_of_full_norm
    {F₀ : Subfield F} [Fintype F₀ˣ] {q₀ μ n ℓ : ℕ} (hcard : Fintype.card F₀ˣ = q₀ - 1)
    (hq₀ : 1 < q₀) (hℓ_le : ℓ ≤ n) (hμ_n : μ ∣ n) (hμ_ℓ : μ ∣ ℓ)
    (hσ : ∀ x : F, (σ : F → F)^[μ] x = x) {ξ : Fˣ} {ζ : F₀ˣ}
    (horder : orderOf ζ = q₀ - 1)
    (hnorm : normPower σ 0 (ξ : F) μ = (ζ : F₀)) :
    let k₀ := n / μ
    let k₁ := (n - ℓ) / μ
    let H := Subgroup.zpowers ((ζ ^ k₀, ζ ^ k₁) : F₀ˣ × F₀ˣ)
    ((trinomialNormHom σ n ℓ ξ).1 : F) = ((ζ ^ k₀ : F₀ˣ) : F₀) ∧
      ((trinomialNormHom σ n ℓ ξ).2 : F) = ((ζ ^ k₁ : F₀ˣ) : F₀) ∧
      Nat.card ((F₀ˣ × F₀ˣ) ⧸ H) = centralTrinomialClassCount q₀ (n / μ) (ℓ / μ) := by
  intro k₀ k₁ H
  have hM : 0 < q₀ - 1 := by omega
  have hμ_sub : μ ∣ n - ℓ := Nat.dvd_sub hμ_n hμ_ℓ
  have hσ_mul : ∀ t : ℕ, ∀ x : F, (σ : F → F)^[μ * t] x = x := fun t x ↦ by
    induction t with
    | zero => simp
    | succ t ih => rw [Nat.mul_succ, add_comm, Function.iterate_add_apply, ih, hσ]
  have hpow_mul : ∀ m : ℕ, normPower σ 0 (ξ : F) (μ * m) =
      (normPower σ 0 (ξ : F) μ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, normPower_zero_add_comm, hσ_mul, ih, pow_succ]
  have h1 : ((trinomialNormHom σ n ℓ ξ).1 : F) = ((ζ ^ k₀ : F₀ˣ) : F₀) := by
    rw [trinomialNormHom_fst, ← Nat.mul_div_cancel' hμ_n, hpow_mul, hnorm]
    norm_cast
  have h2 : ((trinomialNormHom σ n ℓ ξ).2 : F) = ((ζ ^ k₁ : F₀ˣ) : F₀) := by
    rw [trinomialNormHom_snd]
    obtain ⟨t, ht⟩ := hμ_ℓ
    have hiter : (σ : F → F)^[ℓ] (ξ : F) = (ξ : F) := ht ▸ hσ_mul t (ξ : F)
    rw [hiter, ← Nat.mul_div_cancel' hμ_sub, hpow_mul, hnorm]
    norm_cast
  have hk_sub : k₀ - ℓ / μ = k₁ := by
    rcases hμ_n with ⟨a, rfl⟩
    rcases hμ_ℓ with ⟨b, rfl⟩
    by_cases hμ0 : μ = 0
    · subst hμ0; simp [k₀, k₁]
    · have ha : b ≤ a := Nat.le_of_mul_le_mul_left hℓ_le (Nat.pos_of_ne_zero hμ0)
      dsimp [k₀, k₁]
      rw [← Nat.mul_sub, Nat.mul_div_right _ (Nat.pos_of_ne_zero hμ0),
        Nat.mul_div_right _ (Nat.pos_of_ne_zero hμ0),
        Nat.mul_div_right _ (Nat.pos_of_ne_zero hμ0)]
  have hord : orderOf ((ζ ^ k₀, ζ ^ k₁) : F₀ˣ × F₀ˣ) =
      Nat.lcm ((q₀ - 1) / Nat.gcd k₀ (q₀ - 1)) ((q₀ - 1) / Nat.gcd k₁ (q₀ - 1)) := by
    rw [orderOf_prod, orderOf_pow_eq_div_gcd ζ (horder ▸ hM),
      orderOf_pow_eq_div_gcd ζ (horder ▸ hM), horder]
  have hcard_H : Nat.card H = orderOf ((ζ ^ k₀, ζ ^ k₁) : F₀ˣ × F₀ˣ) := Nat.card_zpowers _
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  rw [Nat.card_prod, Nat.card_eq_fintype_card, hcard, ← sq, hcard_H, hord] at hlag
  refine ⟨h1, h2, ?_⟩
  dsimp [centralTrinomialClassCount]
  rw [hk_sub, hlag, Nat.mul_div_left _ (by rw [← hord, ← hcard_H]; exact Nat.card_pos)]

/-- At $q_0 = 3, \mu = 2, n = 4, \ell = 2$, `centralTrinomialClassCount 3 4 2` equals $4$, whereas
`centralTrinomialClassCount 3 (4 / 2) (2 / 2)` equals $2$. -/
theorem remark_4_6_central_count_mismatch :
    centralTrinomialClassCount 3 4 2 = 4 ∧
      centralTrinomialClassCount 3 (4 / 2) (2 / 2) = 2 := by
  decide

/-- For $0 < \ell < n$, $(a_0, a_\ell) \in F^\times \times F^\times$ is Hamming
$(n, \ell, \sigma)$-equivalent to $(1, 1)$ if and only if there exists $\alpha \in F^\times$ such
that $a_0 N_n^\sigma(\alpha) = 1$ and $a_\ell N_{n-\ell}^\sigma(\sigma^\ell(\alpha)) = 1$,
equivalently $\exists \beta \in F^\times, N_n^\sigma(\beta) = a_0$ and
$N_\ell^\sigma(\beta) a_\ell = a_0$. -/
theorem isHammingTrinomialEquiv_one_one_iff [DecidableEq F] {n ℓ : ℕ}
    (h0 : 0 < ℓ) (hℓ : ℓ < n) (a : Fˣ × Fˣ) :
    (IsHammingTrinomialEquiv σ h0 hℓ a (1, 1) ↔
      ∃ α : Fˣ, (a.1 : F) * normPower σ 0 (α : F) n = 1 ∧
        (a.2 : F) * normPower σ 0 ((σ : F → F)^[ℓ] (α : F)) (n - ℓ) = 1) ∧
    (IsHammingTrinomialEquiv σ h0 hℓ a (1, 1) ↔
      ∃ β : Fˣ, normPower σ 0 (β : F) n = (a.1 : F) ∧
        normPower σ 0 (β : F) ℓ * (a.2 : F) = (a.1 : F)) := by
  rw [isHammingTrinomialEquiv_iff_exists_norm]
  refine ⟨by simp, ?_⟩
  simp only [Units.val_one]
  constructor
  · rintro ⟨α, ha0, haℓ⟩
    refine ⟨α⁻¹, ?_, ?_⟩
    · have h1 : normPower σ 0 ((α⁻¹ : Fˣ) : F) n = (normPower σ 0 (α : F) n)⁻¹ := by simp
      have hn0 : normPower σ 0 (α : F) n ≠ 0 := normPower_ne_zero σ (Units.ne_zero α) n
      rw [h1, ← mul_right_inj' hn0, mul_inv_cancel₀ hn0, mul_comm _ (a.1 : F), ha0]
    · have hsub := (normPower_mul_inv_eq_sub σ (Units.ne_zero α) (le_of_lt hℓ)).symm
      rw [hsub, normPower_inv] at haℓ
      have h1 : normPower σ 0 ((α⁻¹ : Fˣ) : F) ℓ = (normPower σ 0 (α : F) ℓ)⁻¹ := by simp
      have hn0 : normPower σ 0 (α : F) n ≠ 0 := normPower_ne_zero σ (Units.ne_zero α) n
      rw [h1, ← mul_left_inj' hn0]
      calc
        (normPower σ 0 (α : F) ℓ)⁻¹ * (a.2 : F) * normPower σ 0 (α : F) n =
            (a.2 : F) * (normPower σ 0 (α : F) n * (normPower σ 0 (α : F) ℓ)⁻¹) := by ring
        _ = 1 := haℓ
        _ = (a.1 : F) * normPower σ 0 (α : F) n := ha0.symm
  · rintro ⟨β, hβn, hβℓ⟩
    refine ⟨β⁻¹, ?_, ?_⟩
    · have h1 : normPower σ 0 ((β⁻¹ : Fˣ) : F) n = (normPower σ 0 (β : F) n)⁻¹ := by simp
      rw [h1, hβn, mul_inv_cancel₀ (Units.ne_zero a.1)]
    · have hsub := (normPower_mul_inv_eq_sub σ (Units.ne_zero β⁻¹) (le_of_lt hℓ)).symm
      have h1 : normPower σ 0 ((β⁻¹ : Fˣ) : F) n = (normPower σ 0 (β : F) n)⁻¹ := by simp
      have h2 : normPower σ 0 ((β⁻¹ : Fˣ) : F) ℓ = (normPower σ 0 (β : F) ℓ)⁻¹ := by simp
      rw [hsub, normPower_inv, h1, h2, inv_inv, hβn, ← hβℓ]
      have ha1 : (a.1 : F) ≠ 0 := Units.ne_zero a.1
      rw [← hβℓ] at ha1
      calc
        (a.2 : F) * ((normPower σ 0 (β : F) ℓ * (a.2 : F))⁻¹ * normPower σ 0 (β : F) ℓ) =
            (normPower σ 0 (β : F) ℓ * (a.2 : F)) *
              (normPower σ 0 (β : F) ℓ * (a.2 : F))⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ ha1

/-- Under $\sigma(a) = a^{p^r}$ with $\gcd(p, q - 1) = 1$ and generator $\xi$ of $F^\times$ of
order $q - 1 > 0$, let $d_0 = \gcd([n]_r, q - 1)$, $d_\ell = \gcd([n - \ell]_r, q - 1)$, and
$d = \gcd((q - 1) / d_0, (q - 1) / d_\ell)$. Every $(a_0, a_\ell) \in F^\times \times F^\times$
is Hamming $(n, \ell, \sigma)$-equivalent to a unique representative
$(\xi^{i + h [n]_r}, \xi^j)$ with $0 \le i < d_0$, $0 \le j < d_\ell$, and $0 \le h < d$. -/
theorem existsUnique_hammingTrinomialEquiv_rep [DecidableEq F] [Fintype Fˣ] {q p r n ℓ : ℕ}
    (h0 : 0 < ℓ) (hℓ : ℓ < n) (hcard : Fintype.card Fˣ = q - 1) (hq : 1 < q)
    (hσ : ∀ a : F, σ a = a ^ (p ^ r)) (hcop : Nat.Coprime p (q - 1))
    {ξ : Fˣ} (hξ : Subgroup.zpowers ξ = ⊤) (horder : orderOf ξ = q - 1)
    (a : Fˣ × Fˣ) :
    let d₀ := Nat.gcd (qInt p r n) (q - 1)
    let dℓ := Nat.gcd (qInt p r (n - ℓ)) (q - 1)
    let d := Nat.gcd ((q - 1) / d₀) ((q - 1) / dℓ)
    ∃! ijh : Fin d₀ × Fin dℓ × Fin d,
      IsHammingTrinomialEquiv σ h0 hℓ
        (ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * qInt p r n), ξ ^ (ijh.2.1 : ℕ)) a := by
  intro d₀ dℓ d
  have hM : 0 < q - 1 := by omega
  have hcop_pow : Nat.Coprime (p ^ (r * ℓ)) (q - 1) := hcop.pow_left _
  have hdℓ_eq : Nat.gcd (p ^ (r * ℓ) * qInt p r (n - ℓ)) (q - 1) = dℓ :=
    hcop_pow.gcd_mul_left_cancel (qInt p r (n - ℓ))
  have hgen : trinomialNormHom σ n ℓ ξ =
      (ξ ^ qInt p r n, ξ ^ (p ^ (r * ℓ) * qInt p r (n - ℓ))) := by
    ext
    · simp [normPower_frobeniusPow_eq_pow_qInt σ hσ]
    · simp [normPower_frobeniusPow_eq_pow_qInt σ hσ, iterate_frobeniusPow σ hσ,
        ← pow_mul, mul_comm (p ^ (r * ℓ))]
  have hbij := cyclicProd_coset_bijective hcard hM horder (qInt p r n)
    (p ^ (r * ℓ) * qInt p r (n - ℓ))
  dsimp only at hbij
  rw [hdℓ_eq, ← hgen] at hbij
  have hequiv_iff : ∀ ijh : Fin d₀ × Fin dℓ × Fin d,
      IsHammingTrinomialEquiv σ h0 hℓ
        (ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * qInt p r n), ξ ^ (ijh.2.1 : ℕ)) a ↔
      (QuotientGroup.mk
        ((ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * qInt p r n), ξ ^ (ijh.2.1 : ℕ)) : Fˣ × Fˣ) :
          (Fˣ × Fˣ) ⧸ hammingTrinomialSubgroup σ n ℓ ξ) = QuotientGroup.mk a := by
    intro ijh
    rw [QuotientGroup.eq, isHammingTrinomialEquiv_iff_exists_mul, hammingTrinomialSubgroup]
    constructor
    · rintro ⟨α, hα⟩
      have hmem : α ∈ Subgroup.zpowers ξ := hξ ▸ Subgroup.mem_top α
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, rfl⟩
      refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
      rw [← map_zpow, ← hα, inv_mul_cancel_left]
    · intro hmem
      rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
      refine ⟨ξ ^ m, ?_⟩
      rw [map_zpow, hm, mul_inv_cancel_left]
  simp_rw [hequiv_iff]
  exact hbij.existsUnique (QuotientGroup.mk a)

/-- If $(a_0, a_\ell)$ and $(b_0, b_\ell)$ are Hamming $(n, \ell, \sigma)$-equivalent ($0 < \ell <
n$, $\sigma(a) = a^{p^r}$, $\gcd(p, q - 1) = 1$, and generator $\xi$ of order $q - 1 > 0$), then
$a_0^{-1} b_0$ and $a_\ell^{-1} b_\ell$ lie in the cyclic norm subgroups of orders
$d_i' = (q - 1) / \gcd([n - i]_r, q - 1)$ ($i \in \{0, \ell\}$), and scaling by $\alpha$ and
$\sigma^\ell(\alpha)$ induces Hamming Petit-algebra isometries and code equivalences on skew
constacyclic codes of lengths $n$ and $n - \ell$. -/
theorem hammingTrinomialEquiv_constacyclic_props [DecidableEq F] {q p r n ℓ : ℕ}
    (h0 : 0 < ℓ) (hℓ : ℓ < n) (hq : 1 < q) (hσ : ∀ a : F, σ a = a ^ (p ^ r))
    (hcop : Nat.Coprime p (q - 1)) {ξ : Fˣ} (hξ : Subgroup.zpowers ξ = ⊤)
    (horder : orderOf ξ = q - 1) {a b : Fˣ × Fˣ} (hab : IsHammingTrinomialEquiv σ h0 hℓ a b) :
    let d₀' := (q - 1) / Nat.gcd (qInt p r n) (q - 1)
    let dℓ' := (q - 1) / Nat.gcd (qInt p r (n - ℓ)) (q - 1)
    (a.1⁻¹ * b.1 ∈ Subgroup.zpowers (normPowerUnitsHom σ n 0 ξ) ∧
      a.2⁻¹ * b.2 ∈ Subgroup.zpowers (normPowerUnitsHom σ (n - ℓ) ℓ ξ)) ∧
    ((a.1⁻¹ * b.1) ^ d₀' = 1 ∧ (a.2⁻¹ * b.2) ^ dℓ' = 1) ∧
    ∃ α : Fˣ,
      have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
      have : NeZero (n - ℓ) := ⟨Nat.ne_of_gt (Nat.sub_pos_of_lt hℓ)⟩
      IsScalePetitIso σ hammingDistance
        (constacyclicVec n (a.1 : F)) (constacyclicVec n (b.1 : F)) α ∧
      IsScalePetitIso σ hammingDistance
        (constacyclicVec (n - ℓ) (a.2 : F)) (constacyclicVec (n - ℓ) (b.2 : F))
        (iterateUnitsHom σ ℓ α) ∧
      (∀ C : Submodule F (Fin n → F), IsRightSkewConstacyclicCode σ (b.1 : F) C →
        IsRightSkewConstacyclicCode σ (a.1 : F)
          (C.map (schurNormPowerEquiv σ n α).toLinearMap) ∧
        IsHammingEquivalentCode (C.map (schurNormPowerEquiv σ n α).toLinearMap) C) ∧
      (∀ C : Submodule F (Fin (n - ℓ) → F), IsRightSkewConstacyclicCode σ (b.2 : F) C →
        IsRightSkewConstacyclicCode σ (a.2 : F)
          (C.map (schurNormPowerEquiv σ (n - ℓ) (iterateUnitsHom σ ℓ α)).toLinearMap) ∧
        IsHammingEquivalentCode
          (C.map (schurNormPowerEquiv σ (n - ℓ) (iterateUnitsHom σ ℓ α)).toLinearMap) C) := by
  have : NeZero n := ⟨Nat.ne_of_gt (lt_trans h0 hℓ)⟩
  have : NeZero (n - ℓ) := ⟨Nat.ne_of_gt (Nat.sub_pos_of_lt hℓ)⟩
  obtain ⟨α, ha0, haℓ⟩ := (isHammingTrinomialEquiv_iff_exists_norm σ h0 hℓ a b).mp hab
  have hmem : α ∈ Subgroup.zpowers ξ := hξ ▸ Subgroup.mem_top α
  rcases Subgroup.mem_zpowers_iff.mp hmem with ⟨m, hm⟩
  have hM : 0 < q - 1 := by omega
  have hz1 : a.1⁻¹ * b.1 ∈ Subgroup.zpowers (normPowerUnitsHom σ n 0 ξ) := by
    refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
    rw [← map_zpow, hm]; ext; simp [← ha0]
  have hz2 : a.2⁻¹ * b.2 ∈ Subgroup.zpowers (normPowerUnitsHom σ (n - ℓ) ℓ ξ) := by
    refine Subgroup.mem_zpowers_iff.mpr ⟨m, ?_⟩
    rw [← map_zpow, hm]; ext; simp [← haℓ]
  have hord1 : orderOf (normPowerUnitsHom σ n 0 ξ) =
      (q - 1) / Nat.gcd (qInt p r n) (q - 1) := by
    have hgen : normPowerUnitsHom σ n 0 ξ = ξ ^ qInt p r n := by
      ext; simp [normPower_frobeniusPow_eq_pow_qInt σ hσ]
    rw [hgen, orderOf_pow_eq_div_gcd ξ (horder ▸ hM), horder]
  have hord2 : orderOf (normPowerUnitsHom σ (n - ℓ) ℓ ξ) =
      (q - 1) / Nat.gcd (qInt p r (n - ℓ)) (q - 1) := by
    have hgen : normPowerUnitsHom σ (n - ℓ) ℓ ξ = ξ ^ (p ^ (r * ℓ) * qInt p r (n - ℓ)) := by
      ext; simp [normPower_frobeniusPow_eq_pow_qInt σ hσ, iterate_frobeniusPow σ hσ, ← pow_mul,
        mul_comm (p ^ (r * ℓ))]
    rw [hgen, orderOf_pow_eq_div_gcd ξ (horder ▸ hM), horder]
    have hcop_pow : Nat.Coprime (p ^ (r * ℓ)) (q - 1) := hcop.pow_left _
    rw [hcop_pow.gcd_mul_left_cancel (qInt p r (n - ℓ))]
  have hpow1 : (a.1⁻¹ * b.1) ^ ((q - 1) / Nat.gcd (qInt p r n) (q - 1)) = 1 := by
    rcases Subgroup.mem_zpowers_iff.mp hz1 with ⟨t, ht⟩
    rw [← ht, ← zpow_natCast, ← zpow_mul, mul_comm t _, zpow_mul, zpow_natCast,
      ← hord1, pow_orderOf_eq_one, one_zpow]
  have hpow2 : (a.2⁻¹ * b.2) ^ ((q - 1) / Nat.gcd (qInt p r (n - ℓ)) (q - 1)) = 1 := by
    rcases Subgroup.mem_zpowers_iff.mp hz2 with ⟨t, ht⟩
    rw [← ht, ← zpow_natCast, ← zpow_mul, mul_comm t _, zpow_mul, zpow_natCast,
      ← hord2, pow_orderOf_eq_one, one_zpow]
  have hc1 : ∀ i : Fin n,
      constacyclicVec n (a.1 : F) i *
        normPower σ 0 ((σ : F → F)^[(i : ℕ)] (α : F)) (n - (i : ℕ)) =
      constacyclicVec n (b.1 : F) i := fun i ↦ by
    simp only [constacyclicVec_apply]
    split_ifs with hi
    · rw [hi]; simpa using ha0
    · exact zero_mul _
  have hc2 : ∀ i : Fin (n - ℓ),
      constacyclicVec (n - ℓ) (a.2 : F) i *
        normPower σ 0 ((σ : F → F)^[(i : ℕ)] (iterateUnitsHom σ ℓ α : F)) ((n - ℓ) - (i : ℕ)) =
      constacyclicVec (n - ℓ) (b.2 : F) i := fun i ↦ by
    simp only [constacyclicVec_apply]
    split_ifs with hi
    · rw [hi]; simpa using haℓ
    · exact zero_mul _
  have hscale1 := (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ (Units.ne_zero α)
    (constacyclicVec n (a.1 : F)) (constacyclicVec n (b.1 : F))).mpr hc1
  have hscale2 := (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ
    (Units.ne_zero (iterateUnitsHom σ ℓ α))
    (constacyclicVec (n - ℓ) (a.2 : F)) (constacyclicVec (n - ℓ) (b.2 : F))).mpr hc2
  refine ⟨⟨hz1, hz2⟩, ⟨hpow1, hpow2⟩, α,
    (isScalePetitIso_hamming_iff σ _ _ _).mpr hc1,
    (isScalePetitIso_hamming_iff σ _ _ _).mpr hc2, fun C hC ↦ ?_, fun C hC ↦ ?_⟩
  · have hmap := isRightSkewPolycyclicCode_map_schurNormPowerEquiv σ α hscale1 hC
    exact ⟨hmap.1, hmap.2.1⟩
  · have hmap := isRightSkewPolycyclicCode_map_schurNormPowerEquiv σ
      (iterateUnitsHom σ ℓ α) hscale2 hC
    exact ⟨hmap.1, hmap.2.1⟩

/-- Whenever a right divisor $g$ of $x^n - a_\ell x^\ell - a_0$ also right-divides $x^n - \lambda$
($0 < \ell < n$), the generated code `skewPolycyclicCodeOfGen σ g` is simultaneously a right skew
$(\ell, \sigma)$-trinomial code associated with $(a_0, a_\ell)$ and a right skew
$(\sigma, \lambda)$-constacyclic code. -/
theorem isRightSkewTrinomial_and_constacyclic_of_common_rightDvd {n ℓ : ℕ} [NeZero n]
    (h0 : 0 < ℓ) (hℓ : ℓ < n) {a₀ aℓ lam : Fˣ} {g : SkewPoly σ}
    (htri : TauCeti.OreExtension.RightDvd g (trinomialModulus σ n ℓ (a₀ : F) (aℓ : F)))
    (hcon : TauCeti.OreExtension.RightDvd g (constacyclicModulus σ n (lam : F))) :
    IsRightSkewTrinomialCode σ ℓ (a₀ : F) (aℓ : F) (skewPolycyclicCodeOfGen σ (n := n) g) ∧
      IsRightSkewConstacyclicCode σ (lam : F) (skewPolycyclicCodeOfGen σ (n := n) g) := by
  rw [isRightSkewTrinomialCode_def, isRightSkewConstacyclicCode_def]
  rw [← modulusPoly_trinomialVec σ h0 hℓ (a₀ : F) (aℓ : F)] at htri
  rw [← modulusPoly_constacyclicVec σ (lam : F)] at hcon
  exact ⟨⟨h0, hℓ, Units.ne_zero a₀, Units.ne_zero aℓ,
      isRightSkewPolycyclicCode_skewPolycyclicCodeOfGen σ htri⟩,
    isRightSkewPolycyclicCode_skewPolycyclicCodeOfGen σ hcon⟩

end HammingTrinomialEquivalence

end Papers.arxiv_2507_17571
