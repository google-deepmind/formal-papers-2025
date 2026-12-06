module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jana Hamza, Mohammad EL Hindi, Seifeddine
   Kadri, Therrar Kadri, Yahya Awad, "Extending the ElGamal Cryptosystem to the Third Group of
   Units of $\Z_{n}$", arXiv:2504.15202 (v1), https://arxiv.org/abs/2504.15202v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.IteratedUnits.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.IteratedUnits.ThirdUnits

/-!
# Construction and Structure of the Third Group of Units $U^3(\mathbb{Z}_n)$

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the
construction, group structure, generator characterization, and transported arithmetic operations on
the third group of units $U^3(\mathbb{Z}_n)$ (`ZMod.ThirdUnits hg₁ hg₂`), following Section 3 of
Hamza, EL Hindi, Kadri, Kadri, and Awad (`arXiv:2504.15202v1`).

## Main declarations

* Three-smooth totient tower cyclicity:
  `Papers.arxiv_2504_15202.lemma_one_three_pow`,
  `Papers.arxiv_2504_15202.lemma_two_two_mul_three_pow`.
* Iterated discrete logarithm isomorphism and membership:
  `Papers.arxiv_2504_15202.u3Isomorphism`, `Papers.arxiv_2504_15202.u3Isomorphism_def`,
  `Papers.arxiv_2504_15202.u3LogMap`, `Papers.arxiv_2504_15202.u3LogMap_def`,
  `Papers.arxiv_2504_15202.ofAdd_u3LogMap`,
  `Papers.arxiv_2504_15202.u3Isomorphism_symm_apply`,
  `Papers.arxiv_2504_15202.u3LogMap_mul`, `Papers.arxiv_2504_15202.u3LogMap_one`,
  `Papers.arxiv_2504_15202.u3LogMap_inv`, `Papers.arxiv_2504_15202.u3LogMap_div`,
  `Papers.arxiv_2504_15202.u3LogMap_pow`, `Papers.arxiv_2504_15202.u3LogMap_zpow`,
  `Papers.arxiv_2504_15202.u3LogMap_bijective`,
  `Papers.arxiv_2504_15202.u3LogMap_injective`,
  `Papers.arxiv_2504_15202.u3_isomorphism`,
  `Papers.arxiv_2504_15202.exists_u3_isomorphism_of_isCyclic`,
  `Papers.arxiv_2504_15202.u3_elements_eq_image_coprime`,
  `Papers.arxiv_2504_15202.u3_card_eq`.
* Concrete tower modulo `11`:
  `Papers.arxiv_2504_15202.ex1G1`, `Papers.arxiv_2504_15202.ex1G2`,
  `Papers.arxiv_2504_15202.ex1G3`, `Papers.arxiv_2504_15202.ex1HG1`,
  `Papers.arxiv_2504_15202.ex1HG2`, `Papers.arxiv_2504_15202.ex1HG3`,
  `Papers.arxiv_2504_15202.ex1Seven`, `Papers.arxiv_2504_15202.ex1Eight`,
  `Papers.arxiv_2504_15202.ex1Seven_coe`, `Papers.arxiv_2504_15202.ex1Eight_coe`,
  `Papers.arxiv_2504_15202.example_one_elements`,
  `Papers.arxiv_2504_15202.example_one_dlog`.
* Generators of $U^3(\mathbb{Z}_n)$:
  `Papers.arxiv_2504_15202.u3GeneratorFromBases`,
  `Papers.arxiv_2504_15202.u3GeneratorFromBases_val`,
  `Papers.arxiv_2504_15202.u3LogMap_u3GeneratorFromBases`,
  `Papers.arxiv_2504_15202.u3_generator_of_bases`,
  `Papers.arxiv_2504_15202.u3_generator_form`,
  `Papers.arxiv_2504_15202.u3_generator_fixed_bases_char`.
* Transported operations on $U^3(\mathbb{Z}_n)$:
  `Papers.arxiv_2504_15202.u3Oplus`, `Papers.arxiv_2504_15202.u3Oplus_def`,
  `Papers.arxiv_2504_15202.u3Otimes`, `Papers.arxiv_2504_15202.u3Otimes_def`,
  `Papers.arxiv_2504_15202.u3Pow`, `Papers.arxiv_2504_15202.u3Pow_def`,
  `Papers.arxiv_2504_15202.u3ZPow`, `Papers.arxiv_2504_15202.u3ZPow_def`,
  `Papers.arxiv_2504_15202.u3Otimes_eq_mul`, `Papers.arxiv_2504_15202.u3Pow_eq_pow`,
  `Papers.arxiv_2504_15202.u3ZPow_eq_zpow`,
  `Papers.arxiv_2504_15202.u3Oplus_eq_pow_unitDlog`.

## Source correspondence

* `final_bs_paper.tex` (`arXiv:2504.15202v1`, Section 3):
  - Three-smooth cyclicity lemmas (`n = 3 ^ α` and `n = 2 * 3 ^ α` for `0 < α`):
    `lemma_one_three_pow`, `lemma_two_two_mul_three_pow`.
  - `\label{isomorphism}` / `\label{U3 Isomorphism}` and construction algorithm:
    `u3Isomorphism`, `u3LogMap`, `u3_isomorphism`, `exists_u3_isomorphism_of_isCyclic`,
    `u3_elements_eq_image_coprime`, `u3_card_eq`.
  - Concrete tower at `n = 11`:
    `ex1G1`, `ex1G2`, `ex1G3`, `ex1HG1`, `ex1HG2`, `ex1HG3`, `ex1Seven`, `ex1Eight`,
    `ex1Seven_coe`, `ex1Eight_coe`, `example_one_elements`, `example_one_dlog`.
  - Generator characterization for $U^3(\mathbb{Z}_n)$:
    `u3GeneratorFromBases`, `u3GeneratorFromBases_val`, `u3_generator_of_bases`,
    `u3_generator_form`, `u3_generator_fixed_bases_char`.
  - Transported operations $\oplus$, $\otimes$, and exponentiation on $U^3(\mathbb{Z}_n)$:
    `u3Oplus`, `u3Otimes`, `u3Pow`, `u3ZPow`, `u3Otimes_eq_mul`, `u3Pow_eq_pow`,
    `u3ZPow_eq_zpow`, `u3Oplus_eq_pow_unitDlog`.

## Formalization Notes

See `README.md#formalization-notes` for two Section 3 notes (`arXiv:2504.15202v1`):
1. In the proof of the generator characterization, the claim `f(g) = 1` holds only when
   $\varphi(\varphi(\varphi(n))) \le 2$; in general `f(g)` is a unit modulo
   $\varphi(\varphi(\varphi(n)))$ (`u3_generator_fixed_bases_char`) and `g` takes the form
   `u3GeneratorFromBases hg₁ hg₂ hg₃'` for an updated third-level generator `g₃'`
   (`u3_generator_form`).
2. In Definition 1(1), $U^3(\mathbb{Z}_n)$ is not closed under $\oplus$ in general, so `u3Oplus`
   is typed with codomain `(ZMod n)ˣ` while `u3Otimes` (`⊗`) is the group operation on
   `ZMod.ThirdUnits hg₁ hg₂`.
-/

@[expose] public section

namespace Papers.arxiv_2504_15202

open PaperLib

/-! ### 1. Three-Smooth Totient Tower Cyclicity -/

/-- For every positive integer `α`, the unit groups `(ZMod (3 ^ α))ˣ`,
`(ZMod (3 ^ α).totient)ˣ`, and `(ZMod (3 ^ α).totient.totient)ˣ` are all cyclic. -/
theorem lemma_one_three_pow (α : ℕ) (hα : 0 < α) :
    IsCyclic (ZMod (3 ^ α))ˣ ∧ IsCyclic (ZMod (3 ^ α).totient)ˣ ∧
      IsCyclic (ZMod (3 ^ α).totient.totient)ˣ :=
  ⟨ZMod.isCyclic_units_three_pow α hα,
   ZMod.isCyclic_units_totient_three_pow α hα,
   ZMod.isCyclic_units_totient_totient_three_pow α hα⟩

/-- For every positive integer `α`, the unit groups `(ZMod (2 * 3 ^ α))ˣ`,
`(ZMod (2 * 3 ^ α).totient)ˣ`, and `(ZMod (2 * 3 ^ α).totient.totient)ˣ` are all cyclic. -/
theorem lemma_two_two_mul_three_pow (α : ℕ) (hα : 0 < α) :
    IsCyclic (ZMod (2 * 3 ^ α))ˣ ∧ IsCyclic (ZMod (2 * 3 ^ α).totient)ˣ ∧
      IsCyclic (ZMod (2 * 3 ^ α).totient.totient)ˣ :=
  ⟨ZMod.isCyclic_units_two_mul_three_pow α hα,
   ZMod.isCyclic_units_totient_two_mul_three_pow α hα,
   ZMod.isCyclic_units_totient_totient_two_mul_three_pow α hα⟩

/-! ### 2. Triple Discrete Logarithm Isomorphism and Membership -/

/-- The canonical group isomorphism
`ZMod.ThirdUnits hg₁ hg₂ ≃* Multiplicative (ZMod n.totient.totient.totient)` induced by
primitive root units `g₁`, `g₂`, and `g₃` along the iterated totient tower of `n`. -/
noncomputable def u3Isomorphism {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃) :
    ZMod.ThirdUnits hg₁ hg₂ ≃* Multiplicative (ZMod n.totient.totient.totient) :=
  ZMod.thirdUnitsEquivZMod hg₁ hg₂ hg₃

/-- Unfolding identity for `u3Isomorphism`. -/
theorem u3Isomorphism_def {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃) :
    u3Isomorphism hg₁ hg₂ hg₃ = ZMod.thirdUnitsEquivZMod hg₁ hg₂ hg₃ :=
  rfl

/-- The triply iterated discrete logarithm map from `ZMod.ThirdUnits hg₁ hg₂` to
`ZMod n.totient.totient.totient` relative to primitive root units `g₁`, `g₂`, and `g₃`. -/
noncomputable def u3LogMap {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (a : ZMod.ThirdUnits hg₁ hg₂) : ZMod n.totient.totient.totient :=
  ZMod.thirdDlog hg₁ hg₂ hg₃ a

/-- Unfolding identity for `u3LogMap`. -/
theorem u3LogMap_def {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (a : ZMod.ThirdUnits hg₁ hg₂) :
    u3LogMap hg₁ hg₂ hg₃ a = ZMod.thirdDlog hg₁ hg₂ hg₃ a :=
  rfl

/-- Applying `Multiplicative.ofAdd` to `u3LogMap hg₁ hg₂ hg₃ a` recovers
`u3Isomorphism hg₁ hg₂ hg₃ a`. -/
@[simp]
theorem ofAdd_u3LogMap {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (a : ZMod.ThirdUnits hg₁ hg₂) :
    Multiplicative.ofAdd (u3LogMap hg₁ hg₂ hg₃ a) = u3Isomorphism hg₁ hg₂ hg₃ a :=
  ZMod.ofAdd_thirdDlog hg₁ hg₂ hg₃ a

/-- Explicit nested-power formula for the underlying unit of
`(u3Isomorphism hg₁ hg₂ hg₃).symm (Multiplicative.ofAdd k)`. -/
@[simp]
theorem u3Isomorphism_symm_apply {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (k : ZMod n.totient.totient.totient) :
    ((u3Isomorphism hg₁ hg₂ hg₃).symm (Multiplicative.ofAdd k)).val =
      g₁ ^ ((g₂ ^ ((g₃ ^ k.val : (ZMod n.totient.totient)ˣ) :
        ZMod n.totient.totient).val : (ZMod n.totient)ˣ) : ZMod n.totient).val :=
  ZMod.thirdUnitsEquivZMod_symm_apply hg₁ hg₂ hg₃ k

/-- The iterated discrete logarithm `u3LogMap` sends multiplication in `ZMod.ThirdUnits hg₁ hg₂`
to addition in `ZMod n.totient.totient.totient`. -/
@[simp]
theorem u3LogMap_mul {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (x y : ZMod.ThirdUnits hg₁ hg₂) :
    u3LogMap hg₁ hg₂ hg₃ (x * y) = u3LogMap hg₁ hg₂ hg₃ x + u3LogMap hg₁ hg₂ hg₃ y :=
  ZMod.thirdDlog_mul hg₁ hg₂ hg₃ x y

/-- The iterated discrete logarithm `u3LogMap` maps `1` to `0`. -/
@[simp]
theorem u3LogMap_one {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃) :
    u3LogMap hg₁ hg₂ hg₃ 1 = 0 :=
  ZMod.thirdDlog_one hg₁ hg₂ hg₃

/-- The iterated discrete logarithm `u3LogMap` sends inversion to negation. -/
@[simp]
theorem u3LogMap_inv {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (x : ZMod.ThirdUnits hg₁ hg₂) :
    u3LogMap hg₁ hg₂ hg₃ x⁻¹ = -u3LogMap hg₁ hg₂ hg₃ x :=
  ZMod.thirdDlog_inv hg₁ hg₂ hg₃ x

/-- The iterated discrete logarithm `u3LogMap` sends division to subtraction. -/
@[simp]
theorem u3LogMap_div {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (x y : ZMod.ThirdUnits hg₁ hg₂) :
    u3LogMap hg₁ hg₂ hg₃ (x / y) = u3LogMap hg₁ hg₂ hg₃ x - u3LogMap hg₁ hg₂ hg₃ y :=
  ZMod.thirdDlog_div hg₁ hg₂ hg₃ x y

/-- The iterated discrete logarithm `u3LogMap` sends natural powers to scalar multiplication. -/
@[simp]
theorem u3LogMap_pow {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (x : ZMod.ThirdUnits hg₁ hg₂) (k : ℕ) :
    u3LogMap hg₁ hg₂ hg₃ (x ^ k) = k * u3LogMap hg₁ hg₂ hg₃ x :=
  ZMod.thirdDlog_pow hg₁ hg₂ hg₃ x k

/-- The iterated discrete logarithm `u3LogMap` sends integer powers to scalar multiplication. -/
@[simp]
theorem u3LogMap_zpow {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (x : ZMod.ThirdUnits hg₁ hg₂) (k : ℤ) :
    u3LogMap hg₁ hg₂ hg₃ (x ^ k) = k * u3LogMap hg₁ hg₂ hg₃ x :=
  ZMod.thirdDlog_zpow hg₁ hg₂ hg₃ x k

/-- The iterated discrete logarithm `u3LogMap hg₁ hg₂ hg₃` is bijective. -/
theorem u3LogMap_bijective {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃) :
    Function.Bijective (u3LogMap hg₁ hg₂ hg₃) :=
  ZMod.thirdDlog_bijective hg₁ hg₂ hg₃

/-- The iterated discrete logarithm `u3LogMap hg₁ hg₂ hg₃` is injective. -/
theorem u3LogMap_injective {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃) :
    Function.Injective (u3LogMap hg₁ hg₂ hg₃) :=
  ZMod.thirdDlog_injective hg₁ hg₂ hg₃

/-- The triply iterated discrete logarithm `u3LogMap hg₁ hg₂ hg₃` is a bijection from
`ZMod.ThirdUnits hg₁ hg₂` onto `ZMod n.totient.totient.totient` that sends group multiplication
to addition. -/
theorem u3_isomorphism {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃) :
    Function.Bijective (u3LogMap hg₁ hg₂ hg₃) ∧
      ∀ x y : ZMod.ThirdUnits hg₁ hg₂,
        u3LogMap hg₁ hg₂ hg₃ (x * y) = u3LogMap hg₁ hg₂ hg₃ x + u3LogMap hg₁ hg₂ hg₃ y :=
  ⟨u3LogMap_bijective hg₁ hg₂ hg₃, u3LogMap_mul hg₁ hg₂ hg₃⟩

/-- Whenever `(ZMod n)ˣ`, `(ZMod n.totient)ˣ`, and `(ZMod n.totient.totient)ˣ` are all cyclic,
there exist primitive root units `g₁`, `g₂`, and `g₃` at the three levels and a group
isomorphism `ZMod.ThirdUnits hg₁ hg₂ ≃* Multiplicative (ZMod n.totient.totient.totient)`. -/
theorem exists_u3_isomorphism_of_isCyclic {n : ℕ} [NeZero n]
    (h₁ : IsCyclic (ZMod n)ˣ) (h₂ : IsCyclic (ZMod n.totient)ˣ)
    (h₃ : IsCyclic (ZMod n.totient.totient)ˣ) :
    ∃ (g₁ : (ZMod n)ˣ) (hg₁ : ZMod.IsPrimitiveRootUnit n g₁)
      (g₂ : (ZMod n.totient)ˣ) (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂)
      (g₃ : (ZMod n.totient.totient)ˣ)
      (_ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃),
      Nonempty (ZMod.ThirdUnits hg₁ hg₂ ≃* Multiplicative (ZMod n.totient.totient.totient)) := by
  obtain ⟨g₁, hg₁⟩ := (ZMod.isCyclic_units_iff_exists_isPrimitiveRootUnit n).mp h₁
  obtain ⟨g₂, hg₂⟩ := (ZMod.isCyclic_units_iff_exists_isPrimitiveRootUnit n.totient).mp h₂
  obtain ⟨g₃, hg₃⟩ := (ZMod.isCyclic_units_iff_exists_isPrimitiveRootUnit n.totient.totient).mp h₃
  exact ⟨g₁, hg₁, g₂, hg₂, g₃, hg₃, ⟨u3Isomorphism hg₁ hg₂ hg₃⟩⟩

/-- A unit `a : (ZMod n)ˣ` arises as the underlying value of an element of
`ZMod.ThirdUnits hg₁ hg₂` if and only if
`a = g₁ ^ ((g₂ ^ i : (ZMod n.totient)ˣ) : ZMod n.totient).val` for some `i : ℕ` coprime to
`n.totient.totient`. -/
theorem u3_elements_eq_image_coprime {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) (a : (ZMod n)ˣ) :
    (∃ x : ZMod.ThirdUnits hg₁ hg₂, x.val = a) ↔
      ∃ i : ℕ, Nat.Coprime i n.totient.totient ∧
        a = g₁ ^ ((g₂ ^ i : (ZMod n.totient)ˣ) : ZMod n.totient).val :=
  ZMod.mem_thirdUnits_iff_exists_coprime hg₁ hg₂ a

/-- The cardinality of `ZMod.ThirdUnits hg₁ hg₂` equals `n.totient.totient.totient`. -/
theorem u3_card_eq {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) :
    Fintype.card (ZMod.ThirdUnits hg₁ hg₂) = n.totient.totient.totient :=
  ZMod.card_thirdUnits hg₁ hg₂

/-! ### 3. Concrete Tower Modulo `11` -/

private lemma isPrimitiveRootUnit_of_pow_eq_one {m : ℕ} [NeZero m] (g : (ZMod m)ˣ)
    (hpow : g ^ m.totient = 1)
    (hne : ∀ d : Fin m.totient, d.1 ∣ m.totient → g ^ d.1 ≠ 1) :
    ZMod.IsPrimitiveRootUnit m g := by
  rw [ZMod.isPrimitiveRootUnit_iff_orderOf_eq]
  have hdvd : orderOf g ∣ m.totient := orderOf_dvd_of_pow_eq_one hpow
  have hle : orderOf g ≤ m.totient :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (NeZero.pos m)) hdvd
  rcases eq_or_lt_of_le hle with h | h
  · exact h
  · exact False.elim (hne ⟨orderOf g, h⟩ hdvd (pow_orderOf_eq_one g))

/-- The unit `2` in `(ZMod 11)ˣ`. -/
def ex1G1 : (ZMod 11)ˣ :=
  ZMod.unitOfCoprime 2 (by decide)

/-- The unit `3` in `(ZMod (11).totient)ˣ`. -/
def ex1G2 : (ZMod (11).totient)ˣ :=
  ZMod.unitOfCoprime 3 (by decide)

/-- The unit `3` in `(ZMod (11).totient.totient)ˣ`. -/
def ex1G3 : (ZMod (11).totient.totient)ˣ :=
  ZMod.unitOfCoprime 3 (by decide)

/-- Proof that `ex1G1` (`2`) is a primitive root unit modulo `11`. -/
theorem ex1HG1 : ZMod.IsPrimitiveRootUnit 11 ex1G1 :=
  isPrimitiveRootUnit_of_pow_eq_one ex1G1 (by decide) (by decide)

/-- Proof that `ex1G2` (`3`) is a primitive root unit modulo `(11).totient = 10`. -/
theorem ex1HG2 : ZMod.IsPrimitiveRootUnit (11).totient ex1G2 :=
  isPrimitiveRootUnit_of_pow_eq_one ex1G2 (by decide) (by decide)

/-- Proof that `ex1G3` (`3`) is a primitive root unit modulo `(11).totient.totient = 4`. -/
theorem ex1HG3 : ZMod.IsPrimitiveRootUnit (11).totient.totient ex1G3 :=
  isPrimitiveRootUnit_of_pow_eq_one ex1G3 (by decide) (by decide)

/-- The element of `ZMod.ThirdUnits ex1HG1 ex1HG2` with residue `7` modulo `11`. -/
noncomputable def ex1Seven : ZMod.ThirdUnits ex1HG1 ex1HG2 :=
  ZMod.u3Generator ex1HG1 ex1HG2 ex1HG3

/-- The element of `ZMod.ThirdUnits ex1HG1 ex1HG2` with residue `8` modulo `11`. -/
noncomputable def ex1Eight : ZMod.ThirdUnits ex1HG1 ex1HG2 :=
  1

/-- The coercion of `ex1Seven` to `ZMod 11` equals `7`. -/
@[simp]
theorem ex1Seven_coe : (ex1Seven : ZMod 11) = 7 := by
  change ((ZMod.u3Generator ex1HG1 ex1HG2 ex1HG3).val : ZMod 11) = 7
  rw [ZMod.u3Generator_val]
  decide

/-- The coercion of `ex1Eight` to `ZMod 11` equals `8`. -/
@[simp]
theorem ex1Eight_coe : (ex1Eight : ZMod 11) = 8 := by
  change ((1 : ZMod.ThirdUnits ex1HG1 ex1HG2).val : ZMod 11) = 8
  rw [ZMod.thirdUnits_one_val]
  decide

/-- Every element of `ZMod.ThirdUnits ex1HG1 ex1HG2` equals either `ex1Seven` or `ex1Eight`. -/
theorem example_one_elements :
    ∀ x : ZMod.ThirdUnits ex1HG1 ex1HG2, x = ex1Seven ∨ x = ex1Eight := by
  intro x
  have hk : ∀ k : ZMod (11).totient.totient.totient, k = 1 ∨ k = 0 := by
    change ∀ k : ZMod 2, k = 1 ∨ k = 0
    decide
  rcases hk (u3LogMap ex1HG1 ex1HG2 ex1HG3 x) with h | h
  · left
    exact u3LogMap_injective ex1HG1 ex1HG2 ex1HG3
      (h.trans (ZMod.thirdDlog_u3Generator ex1HG1 ex1HG2 ex1HG3).symm)
  · right
    exact u3LogMap_injective ex1HG1 ex1HG2 ex1HG3
      (h.trans (u3LogMap_one ex1HG1 ex1HG2 ex1HG3).symm)

/-- Under `u3LogMap ex1HG1 ex1HG2 ex1HG3`, `ex1Seven` maps to `1` and `ex1Eight` maps to `0`. -/
theorem example_one_dlog :
    u3LogMap ex1HG1 ex1HG2 ex1HG3 ex1Seven = 1 ∧
      u3LogMap ex1HG1 ex1HG2 ex1HG3 ex1Eight = 0 :=
  ⟨ZMod.thirdDlog_u3Generator ex1HG1 ex1HG2 ex1HG3,
   u3LogMap_one ex1HG1 ex1HG2 ex1HG3⟩

/-! ### 4. Generators of the Third Group of Units -/

/-- The canonical generator of `ZMod.ThirdUnits hg₁ hg₂` built from primitive root units `g₁`,
`g₂`, and `g₃` across the three levels of the totient tower. -/
noncomputable def u3GeneratorFromBases {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃) :
    ZMod.ThirdUnits hg₁ hg₂ :=
  ZMod.u3Generator hg₁ hg₂ hg₃

/-- The underlying unit of `u3GeneratorFromBases hg₁ hg₂ hg₃` is
`g₁ ^ ((g₂ ^ (g₃ : ZMod n.totient.totient).val : (ZMod n.totient)ˣ) : ZMod n.totient).val`. -/
@[simp]
theorem u3GeneratorFromBases_val {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃) :
    (u3GeneratorFromBases hg₁ hg₂ hg₃).val =
      g₁ ^ ((g₂ ^ (g₃ : ZMod n.totient.totient).val : (ZMod n.totient)ˣ) :
        ZMod n.totient).val :=
  ZMod.u3Generator_val hg₁ hg₂ hg₃

/-- The iterated discrete logarithm of `u3GeneratorFromBases hg₁ hg₂ hg₃` is `1`. -/
@[simp]
theorem u3LogMap_u3GeneratorFromBases {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃) :
    u3LogMap hg₁ hg₂ hg₃ (u3GeneratorFromBases hg₁ hg₂ hg₃) = 1 :=
  ZMod.thirdDlog_u3Generator hg₁ hg₂ hg₃

/-- For any triple of primitive root units `g₁`, `g₂`, and `g₃`, the element
`u3GeneratorFromBases hg₁ hg₂ hg₃` generates the full group `ZMod.ThirdUnits hg₁ hg₂`. -/
theorem u3_generator_of_bases {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃) :
    Subgroup.zpowers (u3GeneratorFromBases hg₁ hg₂ hg₃) = ⊤ :=
  ZMod.isPrimitiveRoot_u3Generator hg₁ hg₂ hg₃

/-- When `(ZMod n.totient.totient)ˣ` is cyclic, every generator `g` of `ZMod.ThirdUnits hg₁ hg₂`
equals `u3GeneratorFromBases hg₁ hg₂ hg₃` for some primitive root unit
`g₃ : (ZMod n.totient.totient)ˣ`. -/
theorem u3_generator_form {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂)
    (h₃ : IsCyclic (ZMod n.totient.totient)ˣ) {g : ZMod.ThirdUnits hg₁ hg₂}
    (hg : Subgroup.zpowers g = ⊤) :
    ∃ (g₃ : (ZMod n.totient.totient)ˣ) (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃),
      g = u3GeneratorFromBases hg₁ hg₂ hg₃ := by
  let _ : NeZero n.totient := ⟨(Nat.totient_pos.mpr (NeZero.pos n)).ne'⟩
  let _ : NeZero n.totient.totient :=
    ⟨(Nat.totient_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n))).ne'⟩
  let _ : NeZero n.totient.totient.totient :=
    ⟨(Nat.totient_pos.mpr (Nat.totient_pos.mpr (Nat.totient_pos.mpr (NeZero.pos n)))).ne'⟩
  obtain ⟨g₃₀, hg₃₀⟩ := (ZMod.isCyclic_units_iff_exists_isPrimitiveRootUnit n.totient.totient).mp h₃
  obtain ⟨hunit, hg_pow⟩ := ZMod.isUnit_thirdDlog_of_zpowers_eq_top hg₁ hg₂ hg₃₀ hg
  set k := ZMod.thirdDlog hg₁ hg₂ hg₃₀ g
  have hcop : Nat.Coprime k.val n.totient.totient.totient := by
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]
    exact hunit
  refine ⟨g₃₀ ^ k.val, (ZMod.isPrimitiveRootUnit_pow_iff hg₃₀ k.val).mpr hcop, ?_⟩
  ext
  rw [u3GeneratorFromBases_val, hg_pow,
    ZMod.thirdUnits_pow_eq_symm_nsmul_thirdDlog hg₁ hg₂ hg₃₀ (ZMod.u3Generator hg₁ hg₂ hg₃₀) k.val,
    ZMod.thirdDlog_u3Generator, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val,
    ZMod.thirdUnitsEquivZMod_symm_apply]

/-- Relative to fixed primitive root units `g₁`, `g₂`, and `g₃`, any generator `g` of
`ZMod.ThirdUnits hg₁ hg₂` has unit discrete logarithm `u3LogMap hg₁ hg₂ hg₃ g` and satisfies
`g = u3GeneratorFromBases hg₁ hg₂ hg₃ ^ (u3LogMap hg₁ hg₂ hg₃ g).val`. -/
theorem u3_generator_fixed_bases_char {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃) {g : ZMod.ThirdUnits hg₁ hg₂}
    (hg : Subgroup.zpowers g = ⊤) :
    IsUnit (u3LogMap hg₁ hg₂ hg₃ g) ∧
      g = u3GeneratorFromBases hg₁ hg₂ hg₃ ^ (u3LogMap hg₁ hg₂ hg₃ g).val :=
  ZMod.isUnit_thirdDlog_of_zpowers_eq_top hg₁ hg₂ hg₃ hg

/-! ### 5. Transported Operations on the Third Group of Units -/

/-- The operation `x ⊕ y = x ^ (unitDlog hg₁ y.val).val` on `ZMod.ThirdUnits hg₁ hg₂`,
valued in `(ZMod n)ˣ`. -/
noncomputable def u3Oplus {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    {hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂} (x y : ZMod.ThirdUnits hg₁ hg₂) : (ZMod n)ˣ :=
  ZMod.secondMul hg₁ x.val y.val

/-- Unfolding identity for `u3Oplus`. -/
theorem u3Oplus_def {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    {hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂} (x y : ZMod.ThirdUnits hg₁ hg₂) :
    u3Oplus hg₁ x y = ZMod.secondMul hg₁ x.val y.val :=
  rfl

/-- The transported multiplication `x ⊗ y = f⁻¹(f(x) + f(y))` on `ZMod.ThirdUnits hg₁ hg₂`
induced by `u3Isomorphism hg₁ hg₂ hg₃` and `u3LogMap hg₁ hg₂ hg₃`. -/
noncomputable def u3Otimes {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (x y : ZMod.ThirdUnits hg₁ hg₂) : ZMod.ThirdUnits hg₁ hg₂ :=
  (u3Isomorphism hg₁ hg₂ hg₃).symm
    (Multiplicative.ofAdd (u3LogMap hg₁ hg₂ hg₃ x + u3LogMap hg₁ hg₂ hg₃ y))

/-- Unfolding identity for `u3Otimes`. -/
theorem u3Otimes_def {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (x y : ZMod.ThirdUnits hg₁ hg₂) :
    u3Otimes hg₁ hg₂ hg₃ x y =
      (u3Isomorphism hg₁ hg₂ hg₃).symm
        (Multiplicative.ofAdd (u3LogMap hg₁ hg₂ hg₃ x + u3LogMap hg₁ hg₂ hg₃ y)) :=
  rfl

/-- Natural-number exponentiation `x ^ k = f⁻¹(k * f(x))` on `ZMod.ThirdUnits hg₁ hg₂`
induced by `u3Isomorphism hg₁ hg₂ hg₃` and `u3LogMap hg₁ hg₂ hg₃`. -/
noncomputable def u3Pow {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (x : ZMod.ThirdUnits hg₁ hg₂) (k : ℕ) : ZMod.ThirdUnits hg₁ hg₂ :=
  (u3Isomorphism hg₁ hg₂ hg₃).symm
    (Multiplicative.ofAdd ((k : ZMod n.totient.totient.totient) * u3LogMap hg₁ hg₂ hg₃ x))

/-- Unfolding identity for `u3Pow`. -/
theorem u3Pow_def {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (x : ZMod.ThirdUnits hg₁ hg₂) (k : ℕ) :
    u3Pow hg₁ hg₂ hg₃ x k =
      (u3Isomorphism hg₁ hg₂ hg₃).symm
        (Multiplicative.ofAdd ((k : ZMod n.totient.totient.totient) * u3LogMap hg₁ hg₂ hg₃ x)) :=
  rfl

/-- Integer exponentiation `x ^ k = f⁻¹(k * f(x))` on `ZMod.ThirdUnits hg₁ hg₂` induced by
`u3Isomorphism hg₁ hg₂ hg₃` and `u3LogMap hg₁ hg₂ hg₃`. -/
noncomputable def u3ZPow {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (x : ZMod.ThirdUnits hg₁ hg₂) (k : ℤ) : ZMod.ThirdUnits hg₁ hg₂ :=
  (u3Isomorphism hg₁ hg₂ hg₃).symm
    (Multiplicative.ofAdd ((k : ZMod n.totient.totient.totient) * u3LogMap hg₁ hg₂ hg₃ x))

/-- Unfolding identity for `u3ZPow`. -/
theorem u3ZPow_def {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (x : ZMod.ThirdUnits hg₁ hg₂) (k : ℤ) :
    u3ZPow hg₁ hg₂ hg₃ x k =
      (u3Isomorphism hg₁ hg₂ hg₃).symm
        (Multiplicative.ofAdd ((k : ZMod n.totient.totient.totient) * u3LogMap hg₁ hg₂ hg₃ x)) :=
  rfl

/-- The transported multiplication `u3Otimes hg₁ hg₂ hg₃ x y` coincides with the group
multiplication `x * y` on `ZMod.ThirdUnits hg₁ hg₂`. -/
@[simp]
theorem u3Otimes_eq_mul {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (x y : ZMod.ThirdUnits hg₁ hg₂) :
    u3Otimes hg₁ hg₂ hg₃ x y = x * y :=
  (ZMod.thirdUnits_mul_eq_symm_thirdDlog_add hg₁ hg₂ hg₃ x y).symm

/-- Natural-number exponentiation `u3Pow hg₁ hg₂ hg₃ x k` coincides with `x ^ k` in
`ZMod.ThirdUnits hg₁ hg₂`. -/
@[simp]
theorem u3Pow_eq_pow {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (x : ZMod.ThirdUnits hg₁ hg₂) (k : ℕ) :
    u3Pow hg₁ hg₂ hg₃ x k = x ^ k := by
  have h := ZMod.thirdUnits_pow_eq_symm_nsmul_thirdDlog hg₁ hg₂ hg₃ x k
  rw [nsmul_eq_mul] at h
  exact h.symm

/-- Integer exponentiation `u3ZPow hg₁ hg₂ hg₃ x k` coincides with `x ^ k` in
`ZMod.ThirdUnits hg₁ hg₂`. -/
@[simp]
theorem u3ZPow_eq_zpow {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    (hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂) {g₃ : (ZMod n.totient.totient)ˣ}
    (hg₃ : ZMod.IsPrimitiveRootUnit n.totient.totient g₃)
    (x : ZMod.ThirdUnits hg₁ hg₂) (k : ℤ) :
    u3ZPow hg₁ hg₂ hg₃ x k = x ^ k := by
  have h := ZMod.thirdUnits_zpow_eq_symm_zsmul_thirdDlog hg₁ hg₂ hg₃ x k
  rw [zsmul_eq_mul] at h
  exact h.symm

/-- Expresses `u3Oplus hg₁ x y` explicitly as `x.val ^ (ZMod.unitDlog hg₁ y.val).val`. -/
theorem u3Oplus_eq_pow_unitDlog {n : ℕ} [NeZero n] {g₁ : (ZMod n)ˣ}
    (hg₁ : ZMod.IsPrimitiveRootUnit n g₁) {g₂ : (ZMod n.totient)ˣ}
    {hg₂ : ZMod.IsPrimitiveRootUnit n.totient g₂} (x y : ZMod.ThirdUnits hg₁ hg₂) :
    u3Oplus hg₁ x y = x.val ^ (ZMod.unitDlog hg₁ y.val).val :=
  ZMod.secondMul_def hg₁ x.val y.val

end Papers.arxiv_2504_15202

end
