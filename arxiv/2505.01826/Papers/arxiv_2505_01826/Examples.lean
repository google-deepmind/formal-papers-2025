module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Noah Lanier, "Anomalous Actions of Groups on Tensor Categories", arXiv:2505.01826v2 (2025),
https://arxiv.org/abs/2505.01826. Original paper copyright (c) 2025 Noah Lanier, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2505_01826.ActionTransportFull
public import Papers.arxiv_2505_01826.DelignePower
public import Papers.arxiv_2505_01826.FreeGroupCohomology
public import Papers.arxiv_2505_01826.VectorBundles

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Section 4 Examples of Anomalous Actions

Formalizes all examples and corollaries of Section 4 of Noah Lanier, "Anomalous Actions of Groups
on Tensor Categories" (`arXiv:2505.01826v2`):

* **Section 4.1 (Free groups)**:
  * `exists_anomalousAction_freeGroup` (Corollary 4.1): given a finite group $Q$, a surjection
    $\rho : F_n \to Q$ ($n \ge 1$), a monoidal $F_n$-action on $\mathcal{C}$, and
    $\pi \in Z^4(Q, k^\times)$, produces a $\pi$-anomalous $Q$-action on
    $\mathcal{C} \rtimes F_m$ where $m = |Q|(n - 1) + 1$.
  * `exists_anomalousAction_vectorBundles` (Example 4.1): specializes Corollary 4.1 to the
    canonical free-group action on `TauCeti.FiniteRankBundleCore 𝕜 X` induced by any family of
    homeomorphisms $f : \mathrm{Fin}\,n \to (X \simeq_t X)$.
  * `zmod2SignFourCocycle`, `zmod2SignFourCocycle_not_coboundary`,
    `example41_real_zmod2_witness`: concrete intended-domain non-vacuity witness on
    `TauCeti.FiniteRankBundleCore ℝ ℝ` with $Q = \mathbb{Z}/2$, $n = 2$, $m = 3$, nontrivial
    4-cocycle over $\mathbb{R}^\times$, and provably nontrivial non-abelian $F_2$-action.
* **Section 4.2 (Finite groups)**:
  * `exists_orderOf_eq_character`, `exists_zmod_character_embedding`: for any finite commutative
    group $H$ containing $\mathbb{Z}/d$, constructs a character of exact order $d$ and an
    injective embedding `Multiplicative (ZMod d) →* (H →* ℂˣ)`.
  * `s4PiFourNormalized`, `s4PiFourNormalized_not_coboundary`, `s4OmegaZMod2`: the explicit
    nontrivial normalized 4-cocycle $\tilde{\pi} \in Z^4(S_4, \mathbb{C}^\times)$ and the
    restricted 3-cocycle $\omega|_{\mathbb{Z}/2}$ of Section 4.2.
  * `s4TwistedPermAction`, `example42_s4_anomalousAction_of_trivialization`,
    `example42_s4_anomalousAction` (Example 4.2): for any finite semisimple $\mathbb{C}$-linear
    monoidal category $\mathcal{C}$ with a faithful finite abelian $H$-grading containing
    $\mathbb{Z}/2$, builds the $\sigma_2$-twisted permutation action of
    $\mathbb{Z}/2 \rtimes_{\sigma_2} S_4$ on $\mathcal{C}^{\boxtimes 4}$ and the resulting
    $\tilde{\pi}$-anomalous $S_4$-action on $\mathcal{C}^{\boxtimes 4} \rtimes_\omega \mathbb{Z}/2$.
  * `example42_pointedGradedVec_witness`: concrete intended-domain non-vacuity witness on
    `PointedGradedVec ℂ (Multiplicative (ZMod 2)) (NormalizedThreeCocycle.trivial _ ℂ)`.
  * `section42_general_anomalousAction`, `section42_general_exists_anomalousAction`: the general
    Section 4.2 construction for any central extension $G = \mathbb{Z}/d \rtimes_c Q$, cup-product
    4-cocycle $\pi = c' \cup c$, and grading-preserving $G$-action on a $\Gamma$-graded finite
    semisimple $\mathbb{C}$-linear monoidal category with $\mathbb{Z}/d \le \Gamma$.

## Source correspondence

* `Anomalous_Actions_of_Groups_on_Tensor_Categories.tex`
  (`arXiv:2505.01826v2`):
  - Section 4.1 (Corollary 4.1, Example 4.1): lines 1871–1882.
  - Section 4.2 (Kummer LES, cup-product trivialization, Example 4.2, generalization):
    lines 1884–1928.

## Formalization notes

* In the Section 4.2 generalization (lines 1921–1927), twisting an arbitrary $G$-action on a
  $\Gamma$-graded category $\mathcal{C}$ by a trivial-action 2-cocycle $c \in Z^2(Q, \mathbb{Z}/n)$
  embedded into $\mathrm{Aut}(1_{\mathcal{C}}) \cong \widehat{\Gamma}$ requires the $G$-action to
  fix the chosen character $\chi \in \widehat{\Gamma}$ (which holds automatically for
  grading-preserving $G$-actions and for the diagonal $S_4$-permutation action of Example 4.2).
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory
open scoped Papers.arxiv_2505_01826

universe w v u uQ uH

namespace Papers.arxiv_2505_01826

/-! ### Section 4.1: Free Groups (Corollary 4.1 and Example 4.1) -/

section FreeGroupExamples

/-- **Corollary 4.1**: Let `Q` be a finite group, `ρ : FreeGroup (Fin n) →* Q` a surjection with
`1 ≤ n` (in particular any `n > 1`), `A` a `k`-linear monoidal action of `FreeGroup (Fin n)` on
`C`, and `π : NormalizedFourCocycle Q k`. Then there exists a kernel isomorphism
`e : FreeGroup (Fin (Nat.card Q * (n - 1) + 1)) ≃* ρ.ker` and a `π`-anomalous `Q`-action on the
untwisted crossed product
`TwistedCrossedProduct (A.restrict (ρ.ker.subtype.comp e.toMonoidHom))
(NormalizedThreeCocycle.trivial _ k)`. -/
theorem exists_anomalousAction_freeGroup {k : Type w} [CommRing k]
    {Q : Type uQ} [Group Q] [Finite Q] {n : ℕ} (hn : 1 ≤ n)
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    (A : MonoidalGroupAction k (FreeGroup (Fin n)) C)
    (ρ : FreeGroup (Fin n) →* Q) (hρ : Function.Surjective ρ)
    (π : NormalizedFourCocycle Q k) :
    ∃ (e : FreeGroup (Fin (Nat.card Q * (n - 1) + 1)) ≃* ρ.ker),
      Nonempty (AnomalousAction k Q
        (TwistedCrossedProduct
          (A.restrict (ρ.ker.subtype.comp e.toMonoidHom))
          (NormalizedThreeCocycle.trivial (FreeGroup (Fin (Nat.card Q * (n - 1) + 1))) k))
        π) := by
  obtain ⟨e₀⟩ := freeGroup_kerMulEquivFreeGroupFin ρ hρ hn
  have hπ_norm : ∀ q₁ q₂ q₃ q₄ : Q,
      (q₁ = 1 ∨ q₂ = 1 ∨ q₃ = 1 ∨ q₄ = 1) → π.π q₁ q₂ q₃ q₄ = 1 := by
    rintro q₁ q₂ q₃ q₄ (rfl | rfl | rfl | rfl)
    · exact π.one_fst _ _ _
    · exact π.one_snd _ _ _
    · exact π.one_thd _ _ _
    · exact π.one_fth _ _ _
  obtain ⟨ωFun, hωNorm, hωCob, hωKer⟩ :=
    freeGroup_exists_normalized_coboundary_ker_eq_one ρ π.π hπ_norm π.cocycle
  let ω : NormalizedCochain₃ (FreeGroup (Fin n)) kˣ :=
    { toFun := ωFun
      one_fst := fun y z ↦ hωNorm 1 y z (Or.inl rfl)
      one_snd := fun x z ↦ hωNorm x 1 z (Or.inr (Or.inl rfl))
      one_thd := fun x y ↦ hωNorm x y 1 (Or.inr (Or.inr rfl)) }
  have hωCob' : ∀ x y z w : FreeGroup (Fin n),
      coboundary₃ (⇑ω) x y z w = π.π (ρ x) (ρ y) (ρ z) (ρ w) := fun x y z w ↦ by
    rw [coboundary₃_def]
    exact hωCob x y z w
  exact ⟨e₀.symm, ⟨anomalousActionOfKerEquivTrivial A π ρ hρ ω hωCob' hωKer e₀.symm⟩⟩

/-- **Example 4.1**: Given a topological space `X`, a family of homeomorphisms
`f : Fin n → (X ≃ₜ X)` with `1 ≤ n` (in particular any `n > 1`), a finite group `Q` with a
surjection `ρ : FreeGroup (Fin n) →* Q`, and a normalized 4-cocycle
`π : NormalizedFourCocycle Q 𝕜`, the free-group action `freeGroupVectorBundleAction f` on
`Vect(X) = TauCeti.FiniteRankBundleCore 𝕜 X` yields a `π`-anomalous `Q`-action on
`Vect(X) ⋊ F_m` with `m = |Q|(n - 1) + 1`. -/
theorem exists_anomalousAction_vectorBundles {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {X : Type*} [TopologicalSpace X] {Q : Type uQ} [Group Q] [Finite Q]
    {n : ℕ} (hn : 1 ≤ n) (f : Fin n → (X ≃ₜ X))
    (ρ : FreeGroup (Fin n) →* Q) (hρ : Function.Surjective ρ)
    (π : NormalizedFourCocycle Q 𝕜) :
    ∃ (e : FreeGroup (Fin (Nat.card Q * (n - 1) + 1)) ≃* ρ.ker),
      Nonempty (AnomalousAction 𝕜 Q
        (TwistedCrossedProduct
          ((freeGroupVectorBundleAction (𝕜 := 𝕜) f).restrict (ρ.ker.subtype.comp e.toMonoidHom))
          (NormalizedThreeCocycle.trivial (FreeGroup (Fin (Nat.card Q * (n - 1) + 1))) 𝕜))
        π) :=
  exists_anomalousAction_freeGroup hn (freeGroupVectorBundleAction (𝕜 := 𝕜) f) ρ hρ π

section Example41Witness

/-- Explicit nontrivial normalized 4-cocycle `π(a, b, c, d) = (-1)^(a * b * c * d)` on
`Multiplicative (ZMod 2)` with values in `ℝˣ`. -/
def zmod2SignFourCocycle : NormalizedFourCocycle (Multiplicative (ZMod 2)) ℝ where
  π a b c d := if a.toAdd * b.toAdd * c.toAdd * d.toAdd = 0 then 1 else -1
  cocycle a b c d e := by
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    have h2 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases hz2 a.toAdd with ha | ha <;> rcases hz2 b.toAdd with hb | hb <;>
      rcases hz2 c.toAdd with hc | hc <;> rcases hz2 d.toAdd with hd | hd <;>
      rcases hz2 e.toAdd with he | he <;>
      simp [toAdd_mul, ha, hb, hc, hd, he, h1, h2]
  one_fst _ _ _ := by simp
  one_snd _ _ _ := by simp
  one_thd _ _ _ := by simp
  one_fth _ _ _ := by simp

/-- `zmod2SignFourCocycle` is not a 3-coboundary over `ℝˣ` (even without normalization): the
alternating combination at `(1,1,1,1)`, `(0,1,1,1)`, `(1,1,0,1)`, `(0,0,1,0)` evaluates to a square
on any `coboundary₃ f`, whereas it evaluates to `-1` on `zmod2SignFourCocycle`. -/
theorem zmod2SignFourCocycle_not_coboundary :
    ¬ ∃ f : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → ℝˣ,
      ∀ a b c d, coboundary₃ f a b c d = zmod2SignFourCocycle.π a b c d := by
  rintro ⟨f, hf⟩
  let u : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hu2 : u * u = 1 :=
    Multiplicative.toAdd.injective (by change (1 : ZMod 2) + 1 = 0; decide)
  have hsq : coboundary₃ f u u u u * coboundary₃ f 1 u u u * (coboundary₃ f u u 1 u)⁻¹ *
      coboundary₃ f 1 1 u 1 = (f u u u * (f u u 1)⁻¹ * f 1 1 u) ^ 2 := by
    apply Additive.ofMul.injective
    simp only [coboundary₃_def, hu2, mul_one, one_mul, ofMul_mul, ofMul_inv, ofMul_pow]
    abel
  rw [hf, hf, hf, hf] at hsq
  have hlhs : zmod2SignFourCocycle.π u u u u * zmod2SignFourCocycle.π 1 u u u *
      (zmod2SignFourCocycle.π u u 1 u)⁻¹ * zmod2SignFourCocycle.π 1 1 u 1 = (-1 : ℝˣ) := by
    have h1 : (1 : ZMod 2) ≠ 0 := by decide
    simp [zmod2SignFourCocycle, u, h1]
  rw [hlhs] at hsq
  have hreal : (-1 : ℝ) = ((f u u u * (f u u 1)⁻¹ * f 1 1 u : ℝˣ) : ℝ) ^ 2 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val hsq
  have hnn : (0 : ℝ) ≤ ((f u u u * (f u u 1)⁻¹ * f 1 1 u : ℝˣ) : ℝ) ^ 2 := sq_nonneg _
  linarith

/-- Intended-domain non-vacuity witness for Corollary 4.1 and Example 4.1: on
`Vect(ℝ) = TauCeti.FiniteRankBundleCore ℝ ℝ` with the nontrivial non-abelian `FreeGroup (Fin 2)`
action generated by translation `x ↦ x + 1` and negation `x ↦ -x` and the parity surjection
`ρ : FreeGroup (Fin 2) →* Multiplicative (ZMod 2)`, the kernel has rank `3` (`F_3`), the 4-cocycle
`zmod2SignFourCocycle` is non-coboundary over `ℝˣ`, and `Vect(ℝ) ⋊ F_3` carries a
`zmod2SignFourCocycle`-anomalous `ℤ/2`-action. -/
theorem example41_real_zmod2_witness :
    let ρ : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
      FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
    (¬ ∃ f, ∀ a b c d, coboundary₃ f a b c d = zmod2SignFourCocycle.π a b c d) ∧
      Group.rank ρ.ker = 3 ∧
      IsEmpty ((freeGroupVectorBundleAction (𝕜 := ℝ) realFreeGroupGenerators).act
          (FreeGroup.of 0 * FreeGroup.of 1) ≅
        (freeGroupVectorBundleAction (𝕜 := ℝ) realFreeGroupGenerators).act
          (FreeGroup.of 1 * FreeGroup.of 0)) ∧
      ∃ e : FreeGroup (Fin 3) ≃* ρ.ker,
        Nonempty (AnomalousAction ℝ (Multiplicative (ZMod 2))
          (TwistedCrossedProduct
            ((freeGroupVectorBundleAction (𝕜 := ℝ) realFreeGroupGenerators).restrict
              (ρ.ker.subtype.comp e.toMonoidHom))
            (NormalizedThreeCocycle.trivial (FreeGroup (Fin 3)) ℝ))
          zmod2SignFourCocycle) := by
  let ρ : FreeGroup (Fin 2) →* Multiplicative (ZMod 2) :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd (1 : ZMod 2)
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hsurj : Function.Surjective ρ := by
    intro q
    rcases hz2 q.toAdd with h0 | h1
    · exact ⟨1, Multiplicative.toAdd.injective (by simpa using h0.symm)⟩
    · exact ⟨FreeGroup.of 0, Multiplicative.toAdd.injective (by simpa [ρ] using h1.symm)⟩
  have hcard : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have h3 : Nat.card (Multiplicative (ZMod 2)) * (2 - 1) + 1 = 3 := by rw [hcard]
  refine ⟨zmod2SignFourCocycle_not_coboundary,
    by simpa [hcard] using freeGroup_rank_ker_of_surjective_finite ρ hsurj (by decide),
    freeGroupVectorBundleAction_real_nontrivial.2.2.1, ?_⟩
  obtain ⟨e, ⟨α⟩⟩ := exists_anomalousAction_vectorBundles (𝕜 := ℝ) (by decide : 1 ≤ 2)
    realFreeGroupGenerators ρ hsurj zmod2SignFourCocycle
  exact h3 ▸ ⟨e, ⟨α⟩⟩

end Example41Witness

end FreeGroupExamples

/-! ### Section 4.2: Finite Groups, Character Embeddings, Example 4.2, and Generalization -/

section FiniteGroupExamples

section OrderCharacterEmbedding

/-- If a finite commutative group `H` admits an injective homomorphism
`ι : Multiplicative (ZMod d) →* H`, then its character group `H →* ℂˣ` contains a character `χ₀`
of exact order `d`. -/
theorem exists_orderOf_eq_character (d : ℕ) [NeZero d] {H : Type uH} [CommGroup H] [Finite H]
    (ι : Multiplicative (ZMod d) →* H) (hι : Function.Injective ι) :
    ∃ χ₀ : H →* ℂˣ, orderOf χ₀ = d := by
  obtain ⟨χ, hχ⟩ := exists_zmodPrimitiveChar_of_injective d ι hι
  have : Fintype H := Fintype.ofFinite H
  have hNpos : 0 < Nat.card H := Finite.card_pos
  have hpowN : χ ^ Nat.card H = 1 := by
    apply MonoidHom.ext; intro h
    simp only [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow, Nat.card_eq_fintype_card,
      pow_card_eq_one, map_one]
  have hfin : IsOfFinOrder χ := isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card H, hNpos, hpowN⟩
  set M : ℕ := orderOf χ
  have hMpos : 0 < M := hfin.orderOf_pos
  have hdM : d ∣ M := by
    let x : Multiplicative (ZMod d) := Multiplicative.ofAdd (1 : ZMod d)
    have hpowM : χ ^ M = 1 := pow_orderOf_eq_one χ
    have hxM : zmodPrimitiveChar d (x ^ M) = 1 := by
      have h1 : (χ ^ M) (ι x) = 1 := by simp [hpowM]
      rw [MonoidHom.pow_apply, ← map_pow, ← map_pow ι, ← MonoidHom.comp_apply, hχ] at h1
      exact h1
    have hx1 : x ^ M = 1 := zmodPrimitiveChar_injective d (hxM.trans (map_one _).symm)
    have hcast : (M : ZMod d) = 0 := by
      have h := congrArg Multiplicative.toAdd hx1
      simpa [x, toAdd_pow, toAdd_one] using h
    exact (ZMod.natCast_eq_zero_iff M d).mp hcast
  have hkpos : 0 < M / d := Nat.div_pos (Nat.le_of_dvd hMpos hdM) (NeZero.pos d)
  refine ⟨χ ^ (M / d), ?_⟩
  rw [orderOf_pow' χ hkpos.ne']
  have hkdvd : M / d ∣ M := ⟨d, (Nat.div_mul_cancel hdM).symm⟩
  rw [Nat.gcd_eq_right hkdvd]
  exact Nat.div_div_self hdM hMpos.ne'

/-- Construct the injective homomorphism `Multiplicative (ZMod d) →* G` determined by an element
`a : G` of exact order `d`. -/
@[expose]
def zmodHomOfOrderOf (d : ℕ) [NeZero d] {G : Type*} [Monoid G] (a : G) (ha : orderOf a = d) :
    Multiplicative (ZMod d) →* G where
  toFun x := a ^ (Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    have hpow : a ^ d = 1 := ha ▸ pow_orderOf_eq_one a
    set sx := (Multiplicative.toAdd x).val
    set sy := (Multiplicative.toAdd y).val
    have hdiv : (sx + sy) % d + d * ((sx + sy) / d) = sx + sy := Nat.mod_add_div _ _
    calc a ^ (Multiplicative.toAdd (x * y)).val
        = a ^ ((sx + sy) % d) := by rw [toAdd_mul, ZMod.val_add]
      _ = a ^ ((sx + sy) % d) * (a ^ d) ^ ((sx + sy) / d) := by rw [hpow, one_pow, mul_one]
      _ = a ^ ((sx + sy) % d + d * ((sx + sy) / d)) := by rw [← pow_mul, ← pow_add]
      _ = a ^ (sx + sy) := by rw [hdiv]
      _ = a ^ sx * a ^ sy := pow_add a sx sy

@[simp]
theorem zmodHomOfOrderOf_apply (d : ℕ) [NeZero d] {G : Type*} [Monoid G] (a : G)
    (ha : orderOf a = d) (x : Multiplicative (ZMod d)) :
    zmodHomOfOrderOf d a ha x = a ^ (Multiplicative.toAdd x).val := rfl

/-- `zmodHomOfOrderOf d a ha` is injective. -/
theorem zmodHomOfOrderOf_injective (d : ℕ) [NeZero d] {G : Type*} [Group G] (a : G)
    (ha : orderOf a = d) : Function.Injective (zmodHomOfOrderOf d a ha) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  set m : ℕ := (Multiplicative.toAdd x).val
  have hdvd : d ∣ m := by
    rw [← ha]
    exact orderOf_dvd_of_pow_eq_one hx
  have hlt : m < d := ZMod.val_lt (Multiplicative.toAdd x)
  have hv0 : m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
  exact Multiplicative.toAdd.injective (by simpa using (ZMod.val_eq_zero _).mp hv0)

/-- If `H` is a finite commutative group admitting an injection `ι : Multiplicative (ZMod d) →* H`,
then there is an injective homomorphism `Multiplicative (ZMod d) →* (H →* ℂˣ)`. -/
theorem exists_zmod_character_embedding (d : ℕ) [NeZero d] {H : Type uH} [CommGroup H] [Finite H]
    (ι : Multiplicative (ZMod d) →* H) (hι : Function.Injective ι) :
    ∃ φ : Multiplicative (ZMod d) →* (H →* ℂˣ), Function.Injective φ := by
  obtain ⟨χ₀, hχ₀⟩ := exists_orderOf_eq_character d ι hι
  exact ⟨zmodHomOfOrderOf d χ₀ hχ₀, zmodHomOfOrderOf_injective d χ₀ hχ₀⟩

/-- Pullback of a character embedding along a surjective group homomorphism `q : U →* H` remains
injective. -/
theorem comp_monoidHom_injective_of_surjective {U : Type*} {H : Type*} [Group U] [CommGroup H]
    {q : U →* H} (hq : Function.Surjective q) {K : Type*} [Group K]
    {φ : K →* (H →* ℂˣ)} (hφ : Function.Injective φ) :
    Function.Injective (MonoidHom.mk' (fun k ↦ (φ k).comp q) fun k₁ k₂ ↦ by
      ext u; simp [map_mul]) := by
  intro k₁ k₂ h
  apply hφ
  apply MonoidHom.ext
  intro y
  obtain ⟨u, rfl⟩ := hq y
  exact DFunLike.congr_fun h u

end OrderCharacterEmbedding

section Example42S4

/-- The explicit nontrivial normalized 4-cocycle `π₄ ∈ Z⁴(S₄, ℂˣ)` of Example 4.2, given by
`(-1)^(sgn(g₁) * sgn(g₂) * σ₂(g₃, g₄))`. -/
def s4PiFourNormalized : NormalizedFourCocycle (Equiv.Perm (Fin 4)) ℂ where
  π := s4PiFour
  cocycle g₁ g₂ g₃ g₄ g₅ := by
    have h := s4PiFour_isAddCocycle₄ g₁ g₂ g₃ g₄ g₅
    apply Additive.ofMul.injective
    have hadd := congrArg Additive.ofMul h
    simp only [ofMul_mul, ofMul_inv, ofMul_one] at hadd ⊢
    rw [← sub_eq_zero, ← hadd]
    abel
  one_fst := s4PiFour_normalized.1
  one_snd := s4PiFour_normalized.2.1
  one_thd := s4PiFour_normalized.2.2.1
  one_fth := s4PiFour_normalized.2.2.2

/-- `s4PiFourNormalized` is not a 3-coboundary over `ℂˣ`. -/
theorem s4PiFourNormalized_not_coboundary :
    ¬ ∃ f : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → ℂˣ,
      ∀ g₁ g₂ g₃ g₄, coboundary₃ f g₁ g₂ g₃ g₄ = s4PiFourNormalized.π g₁ g₂ g₃ g₄ :=
  s4PiFour_not_coboundary

/-- Restricted normalized 3-cocycle `ω|_{ℤ/2}` on `Multiplicative (ZMod 2)` obtained from the
explicit trivialization `s4Omega` on `s4DoubleCover` via `s4ProjKerEquiv`. -/
def s4OmegaZMod2 : NormalizedThreeCocycle (Multiplicative (ZMod 2)) ℂ :=
  let ωKer := s4Omega.restrictKerThreeCocycle s4Proj s4PiFour s4PiFour_normalized.1
    s4PiFour_normalized.2.1 s4PiFour_normalized.2.2.1 s4PiFour_normalized.2.2.2 coboundary₃_s4Omega
  { ω := fun a b c ↦ ωKer.ω (s4ProjKerEquiv.symm a) (s4ProjKerEquiv.symm b) (s4ProjKerEquiv.symm c)
    pentagon := fun a b c d ↦ by
      simpa only [map_mul] using
        ωKer.pentagon (s4ProjKerEquiv.symm a) (s4ProjKerEquiv.symm b)
          (s4ProjKerEquiv.symm c) (s4ProjKerEquiv.symm d)
    one_mid := fun a c ↦ by simpa only [map_one] using ωKer.one_mid _ _ }

/-- Given a finite semisimple `ℂ`-linear monoidal category `C` and a homomorphism
`φ : Multiplicative (ZMod 2) →* (TauCeti.universalGradingGroup C →* ℂˣ)`, constructs the
`σ₂`-twisted permutation action of `s4DoubleCover = ℤ/2 ⋊_{σ₂} S₄` on `DelignePower ℂ 4 C`. -/
def s4TwistedPermAction {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [Linear ℂ C] [MonoidalLinear ℂ C]
    [hfin : ∀ (X : C) [Simple X], FiniteDimensional ℂ (X ⟶ X)]
    [TauCeti.IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
    (φ : Multiplicative (ZMod 2) →* (TauCeti.universalGradingGroup C →* ℂˣ)) :
    MonoidalGroupAction ℂ s4DoubleCover (DelignePower ℂ 4 C) :=
  let ψ : Multiplicative (ZMod 2) →* Aut (LaxMonoidalFunctor.of (𝟭 (DelignePower ℂ 4 C))) :=
    (diagMonoidalAutHom ℂ 4 C).comp ((monoidalAutOfGradingChar (hfin := hfin)).comp φ)
  ((permMonoidalAction ℂ 4 C).restrict s4Proj).twist
    (fun g₁ g₂ ↦ ψ (Multiplicative.ofAdd (s4Sigma2 (s4Proj g₁, s4Proj g₂))))
    (fun g₁ g₂ g₃ ↦ by
      simp only [← map_mul, ← ofAdd_add]
      congr 2
      have h := (isAddCocycle₂_iff s4Sigma2).mp s4Sigma2_isAddCocycle₂
        (s4Proj g₁) (s4Proj g₂) (s4Proj g₃)
      simp only [map_mul]
      linear_combination -h)
    (by simp)
    (fun g h₁ h₂ M ↦ by
      simpa [ψ, MonoidalGroupAction.restrict_act] using
        permMonoidalAction_map_diagMonoidalAut ℂ 4 (s4Proj g)
          (monoidalAutOfGradingChar (hfin := hfin)
            (φ (Multiplicative.ofAdd (s4Sigma2 (s4Proj h₁, s4Proj h₂))))) M)

/-- **Example 4.2 (arbitrary trivialization)**: Given any normalized 3-cochain `ω` on
`s4DoubleCover` trivializing `s4Proj^* s4PiFourNormalized` and its restriction `ωZ2` to
`Multiplicative (ZMod 2)`, produces an `s4PiFourNormalized`-anomalous `S₄`-action on
`DelignePower ℂ 4 C ⋊_{ωZ2} ℤ/2` using the `σ₂`-twisted permutation action. -/
def example42_s4_anomalousAction_of_trivialization {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [Linear ℂ C] [MonoidalLinear ℂ C]
    [hfin : ∀ (X : C) [Simple X], FiniteDimensional ℂ (X ⟶ X)]
    [TauCeti.IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
    (φ : Multiplicative (ZMod 2) →* (TauCeti.universalGradingGroup C →* ℂˣ))
    (ω : NormalizedCochain₃ s4DoubleCover ℂˣ)
    (hω : ∀ g₁ g₂ g₃ g₄, coboundary₃ ω g₁ g₂ g₃ g₄ =
      s4PiFourNormalized.π (s4Proj g₁) (s4Proj g₂) (s4Proj g₃) (s4Proj g₄))
    (ωZ2 : NormalizedThreeCocycle (Multiplicative (ZMod 2)) ℂ)
    (hωZ2 : ∀ a b c : Multiplicative (ZMod 2),
      ωZ2.ω a b c = ω (s4ProjKerEquiv.symm a).1 (s4ProjKerEquiv.symm b).1
        (s4ProjKerEquiv.symm c).1) :
    AnomalousAction ℂ (Equiv.Perm (Fin 4))
      (TwistedCrossedProduct
        ((s4TwistedPermAction (hfin := hfin) φ).restrict
          (s4Proj.ker.subtype.comp s4ProjKerEquiv.symm.toMonoidHom))
        ωZ2)
      s4PiFourNormalized :=
  anomalousActionOfKerEquiv (s4TwistedPermAction (hfin := hfin) φ) s4PiFourNormalized
    s4Proj s4Proj_surjective ω hω s4ProjKerEquiv.symm ωZ2 hωZ2

/-- **Example 4.2**: Let `C` be a finite semisimple `ℂ`-linear monoidal category with simple unit
admitting a faithful finite abelian `H`-grading (`q : TauCeti.universalGradingGroup C →* H`
surjective) such that `ℤ/2 ≤ H` (`ι : Multiplicative (ZMod 2) →* H` injective). Then there exists
an injective twist homomorphism `φ : Multiplicative (ZMod 2) →* (universalGradingGroup C →* ℂˣ)`
(inducing an injective diagonal embedding into `Aut (LaxMonoidalFunctor.of (𝟭 (C^{⊠ 4})))`) and a
non-coboundary `s4PiFourNormalized`-anomalous `S₄`-action on `DelignePower ℂ 4 C ⋊_{ω|_{ℤ/2}} ℤ/2`
via the `σ₂`-twisted permutation action `s4TwistedPermAction φ`. -/
theorem example42_s4_anomalousAction {C : Type u} [Category.{v} C] [Abelian C]
    [MonoidalCategory C] [MonoidalPreadditive C] [Linear ℂ C] [MonoidalLinear ℂ C]
    [hfin : ∀ (X : C) [Simple X], FiniteDimensional ℂ (X ⟶ X)]
    [TauCeti.IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
    {H : Type uH} [CommGroup H] [Finite H]
    (q : TauCeti.universalGradingGroup C →* H) (hq : Function.Surjective q)
    (ι : Multiplicative (ZMod 2) →* H) (hι : Function.Injective ι) :
    ∃ φ : Multiplicative (ZMod 2) →* (TauCeti.universalGradingGroup C →* ℂˣ),
      Function.Injective
        ((diagMonoidalAutHom ℂ 4 C).comp ((monoidalAutOfGradingChar (hfin := hfin)).comp φ)) ∧
      Nonempty (AnomalousAction ℂ (Equiv.Perm (Fin 4))
        (TwistedCrossedProduct
          ((s4TwistedPermAction (hfin := hfin) φ).restrict
            (s4Proj.ker.subtype.comp s4ProjKerEquiv.symm.toMonoidHom))
          s4OmegaZMod2)
        s4PiFourNormalized) := by
  obtain ⟨φH, hφH⟩ := exists_zmod_character_embedding 2 ι hι
  let φ : Multiplicative (ZMod 2) →* (TauCeti.universalGradingGroup C →* ℂˣ) :=
    MonoidHom.mk' (fun a ↦ (φH a).comp q) fun a b ↦ by ext u; simp [map_mul]
  have hφ_inj : Function.Injective φ := comp_monoidHom_injective_of_surjective hq hφH
  have hψ_inj : Function.Injective
      ((diagMonoidalAutHom ℂ 4 C).comp ((monoidalAutOfGradingChar (hfin := hfin)).comp φ)) :=
    (diagMonoidalAutHom_injective (k := ℂ) (C := C) (hfin := hfin) 4).comp
      ((monoidalAutOfGradingChar_injective (C := C) (hfin := hfin)).comp hφ_inj)
  have hωZ2 : ∀ a b c : Multiplicative (ZMod 2),
      s4OmegaZMod2.ω a b c = s4Omega (s4ProjKerEquiv.symm a).1 (s4ProjKerEquiv.symm b).1
        (s4ProjKerEquiv.symm c).1 := fun a b c ↦
    NormalizedCochain₃.restrictKerThreeCocycle_ω s4Omega s4Proj s4PiFour s4PiFour_normalized.1
      s4PiFour_normalized.2.1 s4PiFour_normalized.2.2.1 s4PiFour_normalized.2.2.2
      coboundary₃_s4Omega (s4ProjKerEquiv.symm a) (s4ProjKerEquiv.symm b) (s4ProjKerEquiv.symm c)
  exact ⟨φ, hψ_inj, ⟨example42_s4_anomalousAction_of_trivialization (hfin := hfin) φ
    s4Omega coboundary₃_s4Omega s4OmegaZMod2 hωZ2⟩⟩

/-- Intended-domain non-vacuity witness for Example 4.2 on the concrete `ℤ/2`-graded fusion
category `C := PointedGradedVec ℂ (Multiplicative (ZMod 2)) (NormalizedThreeCocycle.trivial _ ℂ)`:
the anomaly `s4PiFourNormalized` is non-coboundary over `ℂˣ`, the diagonal `σ₂`-twist embedding
into `Aut (LaxMonoidalFunctor.of (𝟭 (C^{⊠ 4})))` is injective, and `C^{⊠ 4} ⋊_{ω|_{ℤ/2}} ℤ/2`
carries an `s4PiFourNormalized`-anomalous `S₄`-action. -/
theorem example42_pointedGradedVec_witness :
    let C := PointedGradedVec ℂ (Multiplicative (ZMod 2))
      (NormalizedThreeCocycle.trivial (Multiplicative (ZMod 2)) ℂ)
    (¬ ∃ f, ∀ g₁ g₂ g₃ g₄, coboundary₃ f g₁ g₂ g₃ g₄ = s4PiFourNormalized.π g₁ g₂ g₃ g₄) ∧
      ∃ φ : Multiplicative (ZMod 2) →* (TauCeti.universalGradingGroup C →* ℂˣ),
        Function.Injective
          ((diagMonoidalAutHom ℂ 4 C).comp ((monoidalAutOfGradingChar (C := C)).comp φ)) ∧
        Nonempty (AnomalousAction ℂ (Equiv.Perm (Fin 4))
          (TwistedCrossedProduct
            ((s4TwistedPermAction (C := C) φ).restrict
              (s4Proj.ker.subtype.comp s4ProjKerEquiv.symm.toMonoidHom))
            s4OmegaZMod2)
          s4PiFourNormalized) := by
  let C := PointedGradedVec ℂ (Multiplicative (ZMod 2))
    (NormalizedThreeCocycle.trivial (Multiplicative (ZMod 2)) ℂ)
  let q := (pointedGradedVecUniversalGradingEquiv
    (k := ℂ) (G := Multiplicative (ZMod 2))
    (NormalizedThreeCocycle.trivial (Multiplicative (ZMod 2)) ℂ)).toMonoidHom
  refine ⟨s4PiFourNormalized_not_coboundary,
    example42_s4_anomalousAction (C := C) q
      (pointedGradedVecUniversalGradingEquiv _).surjective (MonoidHom.id _) Function.injective_id⟩

end Example42S4

section GeneralSection42

attribute [local instance] TauCeti.trivialMulDistribMulAction

/-- If a `ℂ`-linear monoidal `G`-action `A` on a finite semisimple category `C` preserves a
character `χ : TauCeti.universalGradingGroup C →* ℂˣ` on simple objects, then the associated
monoidal natural automorphism `monoidalAutOfGradingChar χ` is `A`-invariant on every object `V`. -/
theorem act_map_monoidalAutOfGradingChar_eq {G : Type*} [Group G]
    {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [Linear ℂ C] [MonoidalLinear ℂ C]
    [hfin : ∀ (X : C) [Simple X], FiniteDimensional ℂ (X ⟶ X)]
    [TauCeti.IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
    (A : MonoidalGroupAction ℂ G C) (χ : TauCeti.universalGradingGroup C →* ℂˣ)
    (hχ_inv : ∀ (g : G) (S : C) [Simple S],
      χ (TauCeti.universalGradingGroup.degree
          (@TauCeti.SimpleClasses.classOf C _ _ ((A.act g).obj S)
            (CategoryTheory.simple_obj (A.act g) S))) =
        χ (TauCeti.universalGradingGroup.degree (TauCeti.SimpleClasses.classOf S)))
    (g : G) (V : C) :
    (A.act g).map ((LaxMonoidalFunctor.forgetAut (𝟭 C)
        (monoidalAutOfGradingChar (hfin := hfin) χ)).asIso.hom.app V) =
      (LaxMonoidalFunctor.forgetAut (𝟭 C)
        (monoidalAutOfGradingChar (hfin := hfin) χ)).asIso.hom.app ((A.act g).obj V) := by
  let _ : (A.act g).Additive := A.actAdditive g
  let _ : (A.act g).Linear ℂ := A.actLinear g
  refine (A.act g).hom_ext_of_simple fun S _ s ↦ ?_
  have : Simple ((A.act g).obj S) := CategoryTheory.simple_obj (A.act g) S
  have h1 : (monoidalAutOfGradingChar (hfin := hfin) χ) = TauCeti.characterMonoidalAut ℂ χ := by
    rw [monoidalAutOfGradingChar_apply (hfin := hfin),
      TauCeti.monoidalAutCharacterEquiv_symm_apply (hfin := hfin)]
  rw [h1, ← (A.act g).map_comp]
  dsimp only [Functor.id_obj] at s ⊢
  rw [TauCeti.comp_characterMonoidalAut_app, Functor.map_smul,
    TauCeti.comp_characterMonoidalAut_app]
  have hdeg := hχ_inv g S
  convert congrArg (fun u : ℂˣ ↦ (u : ℂ) • (A.act g).map s) hdeg.symm

/-- Pushforward of a normalized additive cup-product 4-cocycle `cup₂₂ c' c` on `Q` along
`zmodPrimitiveChar d` to a `NormalizedFourCocycle Q ℂ`. -/
def cupFourCocycleZMod {Q : Type uQ} [Group Q] (d : ℕ) [NeZero d]
    (c c' : Q × Q → ZMod d)
    (hc : IsAddCocycle₂ c) (hc_left : ∀ q : Q, c (1, q) = 0) (hc_right : ∀ q : Q, c (q, 1) = 0)
    (hc' : IsAddCocycle₂ c') (hc'_left : ∀ q : Q, c' (1, q) = 0)
    (hc'_right : ∀ q : Q, c' (q, 1) = 0) : NormalizedFourCocycle Q ℂ where
  π q₁ q₂ q₃ q₄ := zmodPrimitiveChar d (Multiplicative.ofAdd (cup₂₂ c' c q₁ q₂ q₃ q₄))
  cocycle q₁ q₂ q₃ q₄ q₅ := by
    have h4 := (isAddCocycle₄_iff (cup₂₂ c' c)).mp (isAddCocycle₄_cup₂₂ hc' hc) q₁ q₂ q₃ q₄ q₅
    have hmul :
        cup₂₂ c' c q₂ q₃ q₄ q₅ + cup₂₂ c' c q₁ (q₂ * q₃) q₄ q₅ + cup₂₂ c' c q₁ q₂ q₃ (q₄ * q₅) =
        cup₂₂ c' c (q₁ * q₂) q₃ q₄ q₅ + cup₂₂ c' c q₁ q₂ (q₃ * q₄) q₅ + cup₂₂ c' c q₁ q₂ q₃ q₄ := by
      linear_combination h4
    simpa only [ofAdd_add, map_mul] using
      congrArg (fun r : ZMod d ↦ zmodPrimitiveChar d (Multiplicative.ofAdd r)) hmul
  one_fst b c0 d0 := by
    simp [(cup₂₂_normalized hc'_left hc'_right hc_left hc_right).1 b c0 d0]
  one_snd a c0 d0 := by
    simp [(cup₂₂_normalized hc'_left hc'_right hc_left hc_right).2.1 a c0 d0]
  one_thd a b d0 := by
    simp [(cup₂₂_normalized hc'_left hc'_right hc_left hc_right).2.2.1 a b d0]
  one_fth a b c0 := by
    simp [(cup₂₂_normalized hc'_left hc'_right hc_left hc_right).2.2.2 a b c0]

/-- Kernel identification `(TauCeti.FactorSet.rightHom α).ker ≃* Multiplicative (ZMod d)` for the
central extension `α = addCocycle₂ToFactorSet c ...`. -/
def centralExtensionKerEquiv {Q : Type uQ} [Group Q] (d : ℕ)
    (c : Q × Q → ZMod d) (hc : IsAddCocycle₂ c) (hc₁ : c (1, 1) = 0) :
    (TauCeti.FactorSet.rightHom (addCocycle₂ToFactorSet c hc hc₁)).ker ≃*
      Multiplicative (ZMod d) :=
  let α := addCocycle₂ToFactorSet c hc hc₁
  let e := MulEquiv.ofBijective (TauCeti.FactorSet.inl α).rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr (TauCeti.FactorSet.inl_injective α),
     MonoidHom.rangeRestrict_surjective _⟩
  (MulEquiv.subgroupCongr (TauCeti.FactorSet.range_inl_eq_ker_rightHom α).symm).trans e.symm

/-- `A_tw` is the `c`-twisted `α.Extension`-action obtained from `A` via `ψ : ℤ/d →* Aut(1_C)`
along the quotient `ρ = TauCeti.FactorSet.rightHom α`. -/
@[expose] def EqCocycleTwist {Q : Type uQ} [Group Q] {d : ℕ}
    (c : Q × Q → ZMod d) (hc : IsAddCocycle₂ c) (hc₁ : c (1, 1) = 0)
    {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
    [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    (A A_tw : MonoidalGroupAction ℂ (addCocycle₂ToFactorSet c hc hc₁).Extension C)
    (ψ : Multiplicative (ZMod d) →* Aut (LaxMonoidalFunctor.of (𝟭 C))) : Prop :=
  let α := addCocycle₂ToFactorSet c hc hc₁
  let ρ := TauCeti.FactorSet.rightHom α
  ∃ (hc_cocycle : ∀ g₁ g₂ g₃ : α.Extension,
        ψ (Multiplicative.ofAdd (c (ρ (g₁ * g₂), ρ g₃))) *
          ψ (Multiplicative.ofAdd (c (ρ g₁, ρ g₂))) =
        ψ (Multiplicative.ofAdd (c (ρ g₂, ρ g₃))) *
          ψ (Multiplicative.ofAdd (c (ρ g₁, ρ (g₂ * g₃)))))
      (hc_one : ψ (Multiplicative.ofAdd (c (ρ 1, ρ 1))) = 1)
      (hc_inv : ∀ (g h₁ h₂ : α.Extension) (V : C),
        (A.act g).map ((LaxMonoidalFunctor.forgetAut (𝟭 C)
          (ψ (Multiplicative.ofAdd (c (ρ h₁, ρ h₂))))).asIso.hom.app V) =
          (LaxMonoidalFunctor.forgetAut (𝟭 C)
            (ψ (Multiplicative.ofAdd (c (ρ h₁, ρ h₂))))).asIso.hom.app ((A.act g).obj V)),
    A_tw = A.twist (fun g₁ g₂ ↦ ψ (Multiplicative.ofAdd (c (ρ g₁, ρ g₂))))
      hc_cocycle hc_one hc_inv

/-- **Section 4.2 Generalization**: Given a group `Q`, `d ≥ 1`, normalized additive 2-cocycles
`c, c' : Q × Q → ZMod d` with central extension `G = ℤ/d ⋊_c Q` and cup-product 4-cocycle
`π = zmodPrimitiveChar d ∘ (c' ∪ c)`, a finite semisimple `ℂ`-linear monoidal category `C` with a
faithful finite abelian `Γ`-grading (`q : universalGradingGroup C →* Γ` surjective) containing
`ℤ/d` (`ι : Multiplicative (ZMod d) →* Γ` injective), a `Γ`-grading-preserving `G`-action `A` on
`C`, and any normalized 3-cochain `ω` trivializing `ρ^* π` with restriction `ωZd` on `ℤ/d`,
constructs an injective embedding `ψ : ℤ/d ↪ Aut(1_C)`, the `c`-twisted `G`-action
`A_tw = A.twist (fun g₁ g₂ ↦ ψ (Multiplicative.ofAdd (c (ρ g₁, ρ g₂)))) ...`, and a
`π`-anomalous `Q`-action on `TwistedCrossedProduct (A_tw.restrict _) ωZd`. -/
theorem section42_general_anomalousAction {Q : Type uQ} [Group Q] (d : ℕ) [NeZero d]
    (c c' : Q × Q → ZMod d)
    (hc : IsAddCocycle₂ c) (hc_left : ∀ q : Q, c (1, q) = 0) (hc_right : ∀ q : Q, c (q, 1) = 0)
    (hc' : IsAddCocycle₂ c') (hc'_left : ∀ q : Q, c' (1, q) = 0)
    (hc'_right : ∀ q : Q, c' (q, 1) = 0)
    {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [Linear ℂ C] [MonoidalLinear ℂ C]
    [hfin : ∀ (X : C) [Simple X], FiniteDimensional ℂ (X ⟶ X)]
    [TauCeti.IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
    {Γ : Type uH} [CommGroup Γ] [Finite Γ]
    (q : TauCeti.universalGradingGroup C →* Γ) (hq : Function.Surjective q)
    (ι : Multiplicative (ZMod d) →* Γ) (hι : Function.Injective ι)
    (A : MonoidalGroupAction ℂ (addCocycle₂ToFactorSet c hc (hc_left 1)).Extension C)
    (hA_grad : ∀ (g : (addCocycle₂ToFactorSet c hc (hc_left 1)).Extension) (S : C) [Simple S],
      q (TauCeti.universalGradingGroup.degree
          (@TauCeti.SimpleClasses.classOf C _ _ ((A.act g).obj S)
            (CategoryTheory.simple_obj (A.act g) S))) =
        q (TauCeti.universalGradingGroup.degree (TauCeti.SimpleClasses.classOf S)))
    (ω : NormalizedCochain₃ (addCocycle₂ToFactorSet c hc (hc_left 1)).Extension ℂˣ)
    (hω : ∀ g₁ g₂ g₃ g₄, coboundary₃ ω g₁ g₂ g₃ g₄ =
      (cupFourCocycleZMod d c c' hc hc_left hc_right hc' hc'_left hc'_right).π
        (TauCeti.FactorSet.rightHom (addCocycle₂ToFactorSet c hc (hc_left 1)) g₁)
        (TauCeti.FactorSet.rightHom (addCocycle₂ToFactorSet c hc (hc_left 1)) g₂)
        (TauCeti.FactorSet.rightHom (addCocycle₂ToFactorSet c hc (hc_left 1)) g₃)
        (TauCeti.FactorSet.rightHom (addCocycle₂ToFactorSet c hc (hc_left 1)) g₄))
    (ωZd : NormalizedThreeCocycle (Multiplicative (ZMod d)) ℂ)
    (hωZd : ∀ a b e : Multiplicative (ZMod d),
      ωZd.ω a b e =
        ω ((centralExtensionKerEquiv d c hc (hc_left 1)).symm a).1
          ((centralExtensionKerEquiv d c hc (hc_left 1)).symm b).1
          ((centralExtensionKerEquiv d c hc (hc_left 1)).symm e).1) :
    let α := addCocycle₂ToFactorSet c hc (hc_left 1)
    let ρ := TauCeti.FactorSet.rightHom α
    let eKer := (centralExtensionKerEquiv d c hc (hc_left 1)).symm
    let π := cupFourCocycleZMod d c c' hc hc_left hc_right hc' hc'_left hc'_right
    ∃ (ψ : Multiplicative (ZMod d) →* Aut (LaxMonoidalFunctor.of (𝟭 C)))
      (A_tw : MonoidalGroupAction ℂ α.Extension C),
      Function.Injective ψ ∧
      EqCocycleTwist c hc (hc_left 1) A A_tw ψ ∧
      Nonempty (AnomalousAction ℂ Q
        (TwistedCrossedProduct (A_tw.restrict (ρ.ker.subtype.comp eKer.toMonoidHom)) ωZd) π) := by
  intro α ρ eKer π
  obtain ⟨φΓ, hφΓ⟩ := exists_zmod_character_embedding d ι hι
  let φ : Multiplicative (ZMod d) →* (TauCeti.universalGradingGroup C →* ℂˣ) :=
    MonoidHom.mk' (fun a ↦ (φΓ a).comp q) fun a b ↦ by ext u; simp [map_mul]
  have hφ_inj : Function.Injective φ := comp_monoidHom_injective_of_surjective hq hφΓ
  let ψ : Multiplicative (ZMod d) →* Aut (LaxMonoidalFunctor.of (𝟭 C)) :=
    (monoidalAutOfGradingChar (hfin := hfin)).comp φ
  have hψ_inj : Function.Injective ψ :=
    (monoidalAutOfGradingChar_injective (C := C) (hfin := hfin)).comp hφ_inj
  have hc_cocycle : ∀ g₁ g₂ g₃ : α.Extension,
      ψ (Multiplicative.ofAdd (c (ρ (g₁ * g₂), ρ g₃))) *
        ψ (Multiplicative.ofAdd (c (ρ g₁, ρ g₂))) =
      ψ (Multiplicative.ofAdd (c (ρ g₂, ρ g₃))) *
        ψ (Multiplicative.ofAdd (c (ρ g₁, ρ (g₂ * g₃)))) := fun g₁ g₂ g₃ ↦ by
    simp only [← map_mul, ← ofAdd_add]
    congr 2
    have h := (isAddCocycle₂_iff c).mp hc (ρ g₁) (ρ g₂) (ρ g₃)
    simp only [map_mul]
    linear_combination -h
  have hc_one : ψ (Multiplicative.ofAdd (c (ρ 1, ρ 1))) = 1 := by simp [hc_left 1]
  have hc_inv : ∀ (g h₁ h₂ : α.Extension) (V : C),
      (A.act g).map ((LaxMonoidalFunctor.forgetAut (𝟭 C)
        (ψ (Multiplicative.ofAdd (c (ρ h₁, ρ h₂))))).asIso.hom.app V) =
        (LaxMonoidalFunctor.forgetAut (𝟭 C)
          (ψ (Multiplicative.ofAdd (c (ρ h₁, ρ h₂))))).asIso.hom.app ((A.act g).obj V) :=
    fun g h₁ h₂ V ↦
      act_map_monoidalAutOfGradingChar_eq (hfin := hfin) A
        (φ (Multiplicative.ofAdd (c (ρ h₁, ρ h₂))))
        (fun g' S _ ↦ by
          change (φΓ (Multiplicative.ofAdd (c (ρ h₁, ρ h₂))))
              (q (TauCeti.universalGradingGroup.degree
                (@TauCeti.SimpleClasses.classOf C _ _ ((A.act g').obj S)
                  (CategoryTheory.simple_obj (A.act g') S)))) =
            (φΓ (Multiplicative.ofAdd (c (ρ h₁, ρ h₂))))
              (q (TauCeti.universalGradingGroup.degree (TauCeti.SimpleClasses.classOf S)))
          rw [hA_grad g' S])
        g V
  let A_tw : MonoidalGroupAction ℂ α.Extension C :=
    A.twist (fun g₁ g₂ ↦ ψ (Multiplicative.ofAdd (c (ρ g₁, ρ g₂)))) hc_cocycle hc_one hc_inv
  refine ⟨ψ, A_tw, hψ_inj, ⟨hc_cocycle, hc_one, hc_inv, rfl⟩, ?_⟩
  exact ⟨anomalousActionOfKerEquiv A_tw π ρ (TauCeti.FactorSet.rightHom_surjective α)
    ω hω eKer ωZd hωZd⟩

/-- **Section 4.2 Generalization (canonical cup-product trivialization)**: supplies the explicit
cup-product trivialization `ω(g₁, g₂, g₃) = zmodPrimitiveChar d (-(c'(ρ g₁, ρ g₂) * g₃.left))`
automatically, producing the `c`-twisted `G`-action `A_tw = A.twist ...` and a `π`-anomalous
`Q`-action on `C ⋊_{1} ℤ/d` for any `Γ`-grading-preserving `G`-action on `C`. -/
theorem section42_general_exists_anomalousAction {Q : Type uQ} [Group Q] (d : ℕ) [NeZero d]
    (c c' : Q × Q → ZMod d)
    (hc : IsAddCocycle₂ c) (hc_left : ∀ q : Q, c (1, q) = 0) (hc_right : ∀ q : Q, c (q, 1) = 0)
    (hc' : IsAddCocycle₂ c') (hc'_left : ∀ q : Q, c' (1, q) = 0)
    (hc'_right : ∀ q : Q, c' (q, 1) = 0)
    {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C]
    [MonoidalPreadditive C] [Linear ℂ C] [MonoidalLinear ℂ C]
    [hfin : ∀ (X : C) [Simple X], FiniteDimensional ℂ (X ⟶ X)]
    [TauCeti.IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)]
    {Γ : Type uH} [CommGroup Γ] [Finite Γ]
    (q : TauCeti.universalGradingGroup C →* Γ) (hq : Function.Surjective q)
    (ι : Multiplicative (ZMod d) →* Γ) (hι : Function.Injective ι)
    (A : MonoidalGroupAction ℂ (addCocycle₂ToFactorSet c hc (hc_left 1)).Extension C)
    (hA_grad : ∀ (g : (addCocycle₂ToFactorSet c hc (hc_left 1)).Extension) (S : C) [Simple S],
      q (TauCeti.universalGradingGroup.degree
          (@TauCeti.SimpleClasses.classOf C _ _ ((A.act g).obj S)
            (CategoryTheory.simple_obj (A.act g) S))) =
        q (TauCeti.universalGradingGroup.degree (TauCeti.SimpleClasses.classOf S))) :
    let α := addCocycle₂ToFactorSet c hc (hc_left 1)
    let ρ := TauCeti.FactorSet.rightHom α
    let eKer := (centralExtensionKerEquiv d c hc (hc_left 1)).symm
    let π := cupFourCocycleZMod d c c' hc hc_left hc_right hc' hc'_left hc'_right
    ∃ (ψ : Multiplicative (ZMod d) →* Aut (LaxMonoidalFunctor.of (𝟭 C)))
      (A_tw : MonoidalGroupAction ℂ α.Extension C),
      Function.Injective ψ ∧
      EqCocycleTwist c hc (hc_left 1) A A_tw ψ ∧
      Nonempty (AnomalousAction ℂ Q
        (TwistedCrossedProduct (A_tw.restrict (ρ.ker.subtype.comp eKer.toMonoidHom))
          (NormalizedThreeCocycle.trivial (Multiplicative (ZMod d)) ℂ)) π) := by
  intro α ρ eKer π
  let ωFun : α.Extension → α.Extension → α.Extension → ZMod d :=
    fun g₁ g₂ g₃ ↦ -(c' (ρ g₁, ρ g₂) * Multiplicative.toAdd g₃.left)
  have hω₁ : ∀ y z : α.Extension, ωFun 1 y z = 0 := fun y z ↦ by
    simp [ωFun, hc'_left]
  have hω₂ : ∀ x z : α.Extension, ωFun x 1 z = 0 := fun x z ↦ by
    simp [ωFun, hc'_right]
  have hω₃ : ∀ x y : α.Extension, ωFun x y 1 = 0 := fun x y ↦ by
    simp [ωFun]
  let ω : NormalizedCochain₃ α.Extension ℂˣ :=
    pushforwardCochain₃ (zmodPrimitiveChar d) ωFun hω₁ hω₂ hω₃
  have hω : ∀ g₁ g₂ g₃ g₄ : α.Extension,
      coboundary₃ ω g₁ g₂ g₃ g₄ = π.π (ρ g₁) (ρ g₂) (ρ g₃) (ρ g₄) :=
    coboundary₃_pushforwardCochain₃ (zmodPrimitiveChar d) ωFun hω₁ hω₂ hω₃ ρ (cup₂₂ c' c)
      (addCoboundary₃_cupExtension c c' hc (hc_left 1) hc')
  have hωZd : ∀ a b e : Multiplicative (ZMod d),
      (NormalizedThreeCocycle.trivial (Multiplicative (ZMod d)) ℂ).ω a b e =
        ω (eKer a).1 (eKer b).1 (eKer e).1 := fun a b e ↦ by
    have ha : ρ (eKer a).1 = 1 := (eKer a).2
    change (1 : ℂˣ) = ω (eKer a).1 (eKer b).1 (eKer e).1
    simp only [ω, pushforwardCochain₃_apply, ωFun, ha, hc'_left, zero_mul, neg_zero, ofAdd_zero,
      map_one]
  exact section42_general_anomalousAction (hfin := hfin) d c c' hc hc_left hc_right hc' hc'_left
    hc'_right q hq ι hι A hA_grad ω hω
    (NormalizedThreeCocycle.trivial (Multiplicative (ZMod d)) ℂ) hωZd

/-- Intended-domain non-vacuity witness for `section42_general_anomalousAction` and
`section42_general_exists_anomalousAction`: taking `Q = S₄`, `d = 2`, `c = s4Sigma2`,
`c'(g₁, g₂) = permSignZMod2 g₁ * permSignZMod2 g₂`,
`C = PointedGradedVec ℂ (Multiplicative (ZMod 2)) 1`,
and the trivial `α.Extension`-action `A`, the cup-product 4-cocycle `π = c' ∪ c` coincides with
the non-coboundary cocycle `s4PiFourNormalized`, the twisted action `A_tw` is genuinely distinct
from `A` (`A_tw ≠ A`), and `C ⋊_{1} ℤ/2` carries a `π`-anomalous `S₄`-action. -/
theorem section42_general_witness :
    let c : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) → ZMod 2 := s4Sigma2
    let c' : Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) → ZMod 2 :=
      fun p ↦ permSignZMod2 p.1 * permSignZMod2 p.2
    let hc : IsAddCocycle₂ c := s4Sigma2_isAddCocycle₂
    let hc_left : ∀ q : Equiv.Perm (Fin 4), c (1, q) = 0 := s4Sigma2_one_left
    let hc_right : ∀ q : Equiv.Perm (Fin 4), c (q, 1) = 0 := s4Sigma2_one_right
    let hc' : IsAddCocycle₂ c' :=
      (isAddCocycle₂_iff c').mpr fun x y z ↦ by simp only [c', permSignZMod2_mul]; ring
    let hc'_left : ∀ q : Equiv.Perm (Fin 4), c' (1, q) = 0 := fun q ↦ by simp [c']
    let hc'_right : ∀ q : Equiv.Perm (Fin 4), c' (q, 1) = 0 := fun q ↦ by simp [c']
    let C := PointedGradedVec ℂ (Multiplicative (ZMod 2))
      (NormalizedThreeCocycle.trivial (Multiplicative (ZMod 2)) ℂ)
    let α := addCocycle₂ToFactorSet c hc (hc_left 1)
    let ρ := TauCeti.FactorSet.rightHom α
    let eKer := (centralExtensionKerEquiv 2 c hc (hc_left 1)).symm
    let π := cupFourCocycleZMod 2 c c' hc hc_left hc_right hc' hc'_left hc'_right
    let A := MonoidalGroupAction.trivial ℂ α.Extension C
    (¬ ∃ f : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → ℂˣ,
        ∀ g₁ g₂ g₃ g₄, coboundary₃ f g₁ g₂ g₃ g₄ = π.π g₁ g₂ g₃ g₄) ∧
      ∃ (ψ : Multiplicative (ZMod 2) →* Aut (LaxMonoidalFunctor.of (𝟭 C)))
        (A_tw : MonoidalGroupAction ℂ α.Extension C),
        Function.Injective ψ ∧
        EqCocycleTwist c hc (hc_left 1) A A_tw ψ ∧
        A_tw ≠ A ∧
        Nonempty (AnomalousAction ℂ (Equiv.Perm (Fin 4))
          (TwistedCrossedProduct (A_tw.restrict (ρ.ker.subtype.comp eKer.toMonoidHom))
            (NormalizedThreeCocycle.trivial (Multiplicative (ZMod 2)) ℂ)) π) := by
  intro c c' hc hc_left hc_right hc' hc'_left hc'_right C α ρ eKer π A
  have hpi_eq : π.π = s4PiFourNormalized.π := by
    funext g₁ g₂ g₃ g₄
    change zmodPrimitiveChar 2 (Multiplicative.ofAdd (cup₂₂ c' c g₁ g₂ g₃ g₄)) =
      s4PiFour g₁ g₂ g₃ g₄
    rw [cup₂₂_def, s4PiFour_def]
    change zmodPrimitiveChar 2
      (Multiplicative.ofAdd (permSignZMod2 g₁ * permSignZMod2 g₂ * s4Sigma2 (g₃, g₄))) =
      if permSignZMod2 g₁ * permSignZMod2 g₂ * s4Sigma2 (g₃, g₄) = 0 then 1 else -1
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have h1val : (1 : ZMod 2).val = 1 := by decide
    rcases hz2 (permSignZMod2 g₁ * permSignZMod2 g₂ * s4Sigma2 (g₃, g₄)) with h0 | h1
    · simp [h0]
    · have hne : (1 : ZMod 2) ≠ 0 := by decide
      rw [h1]
      simp only [hne, ↓reduceIte]
      apply Units.ext
      change Complex.exp (2 * Real.pi * Complex.I *
        ((Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod 2))).val : ℂ) / 2) = (-1 : ℂ)
      rw [toAdd_ofAdd, h1val]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℕ) : ℂ) / 2 = Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
  have hpi_ncob : ¬ ∃ f : Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → Equiv.Perm (Fin 4) → ℂˣ,
      ∀ g₁ g₂ g₃ g₄, coboundary₃ f g₁ g₂ g₃ g₄ = π.π g₁ g₂ g₃ g₄ := by
    simpa [hpi_eq] using s4PiFourNormalized_not_coboundary
  let q := (pointedGradedVecUniversalGradingEquiv (k := ℂ) (G := Multiplicative (ZMod 2))
    (NormalizedThreeCocycle.trivial (Multiplicative (ZMod 2)) ℂ)).toMonoidHom
  have hq : Function.Surjective q := (pointedGradedVecUniversalGradingEquiv _).surjective
  have hA_grad : ∀ (g : α.Extension) (S : C) [Simple S],
      q (TauCeti.universalGradingGroup.degree
          (@TauCeti.SimpleClasses.classOf C _ _ ((A.act g).obj S)
            (CategoryTheory.simple_obj (A.act g) S))) =
        q (TauCeti.universalGradingGroup.degree (TauCeti.SimpleClasses.classOf S)) :=
    fun _ _ _ ↦ rfl
  obtain ⟨ψ, A_tw, hψ_inj, ⟨hc_cocycle, hc_one, hc_inv, hA_tw⟩, hAnom⟩ :=
    section42_general_exists_anomalousAction 2 c c' hc hc_left hc_right hc' hc'_left hc'_right
      q hq (MonoidHom.id _) Function.injective_id A hA_grad
  refine ⟨hpi_ncob, ψ, A_tw, hψ_inj, ⟨hc_cocycle, hc_one, hc_inv, hA_tw⟩, ?_, hAnom⟩
  intro hEq
  have hTwistEq :
      A.twist (fun g₁ g₂ ↦ ψ (Multiplicative.ofAdd (c (ρ g₁, ρ g₂)))) hc_cocycle hc_one hc_inv =
        A := hA_tw.symm.trans hEq
  have hc_zero : ∀ q₁ q₂ : Equiv.Perm (Fin 4), s4Sigma2 (q₁, q₂) = 0 := by
    intro q₁ q₂
    obtain ⟨g₁, rfl⟩ := TauCeti.FactorSet.rightHom_surjective α q₁
    obtain ⟨g₂, rfl⟩ := TauCeti.FactorSet.rightHom_surjective α q₂
    have hAut1 : ψ (Multiplicative.ofAdd (c (ρ g₁, ρ g₂))) = 1 := by
      apply LaxMonoidalFunctor.forgetAut_injective (𝟭 C)
      apply Aut.isoEquiv.injective
      apply Iso.ext
      apply NatTrans.ext
      funext V
      have hheq : HEq (((A.twist (fun g₁ g₂ ↦ ψ (Multiplicative.ofAdd (c (ρ g₁, ρ g₂))))
          hc_cocycle hc_one hc_inv).mulIso g₁ g₂).hom.app V) ((A.mulIso g₁ g₂).hom.app V) := by
        rw [hTwistEq]
      have hm := eq_of_heq hheq
      simp only [MonoidalGroupAction.twist_mulIso_hom_app, A, MonoidalGroupAction.trivial_mulIso,
        MonoidalGroupAction.trivial_act, Iso.refl_hom, NatTrans.id_app, Functor.id_obj] at hm
      simpa [Aut.isoEquiv_apply, Aut.one_asIso] using hm
    have hmul1 : Multiplicative.ofAdd (c (ρ g₁, ρ g₂)) = 1 :=
      hψ_inj (hAut1.trans (map_one ψ).symm)
    exact congrArg Multiplicative.toAdd hmul1
  apply s4PiFourNormalized_not_coboundary
  refine ⟨fun _ _ _ ↦ 1, fun g₁ g₂ g₃ g₄ ↦ ?_⟩
  simp [coboundary₃_def, s4PiFourNormalized, s4PiFour_def, hc_zero g₃ g₄]

/-- Counterexample witnessing why grading preservation (`hA_grad`, or equivalently fixing the
chosen character `χ`) is needed in the Section 4.2 generalization: for `Q = ℤ/2 × ℤ/3` acting on
`Γ = ℤ/3` via inversion on the `ℤ/2` factor (`(a, x) • γ = γ^((-1)^a)`), the normalized
trivial-action 2-cocycle `c((a, x), (b, y)) = (x.val + y.val) / 3 : ZMod 3` (pullback of the
`ℤ/9 → ℤ/3` extension) pushed forward along `zmodPrimitiveChar 3` fails the `Q`-twisted
2-cocycle associativity coherence `((g • u(h, l)) * u(g, h * l)) = u(g * h, l) * u(g, h)` at
`g = (1, 0), h = (0, 2), l = (0, 2)`. -/
theorem nonGradingPreserving_twist_fails_assoc_coherence :
    let Q := Multiplicative (ZMod 2) × Multiplicative (ZMod 3)
    let c : Q × Q → ZMod 3 :=
      fun p ↦ ((((Multiplicative.toAdd p.1.2).val + (Multiplicative.toAdd p.2.2).val) / 3 : ℕ) :
        ZMod 3)
    let act : Q → (Multiplicative (ZMod 3) →* ℂˣ) → (Multiplicative (ZMod 3) →* ℂˣ) :=
      fun g χ ↦ if g.1 = 1 then χ else χ⁻¹
    let u : Q → Q → (Multiplicative (ZMod 3) →* ℂˣ) :=
      fun g h ↦ zmodHomOfOrderOf 3 (zmodPrimitiveChar 3)
        (by
          have hord : orderOf (zmodPrimitiveChar 3) = 3 := by
            have hpow3 : zmodPrimitiveChar 3 ^ 3 = 1 := by
              apply MonoidHom.ext; intro x
              rw [MonoidHom.pow_apply, MonoidHom.one_apply, ← map_pow]
              have hx3 : x ^ 3 = 1 := by
                apply Multiplicative.toAdd.injective
                simp only [toAdd_pow, toAdd_one, nsmul_eq_mul]
                have h3 : ((3 : ℕ) : ZMod 3) = 0 := by decide
                rw [h3, zero_mul]
              rw [hx3, map_one]
            have hne1 : zmodPrimitiveChar 3 ≠ 1 := by
              intro h1
              have hval := congrArg (fun f : Multiplicative (ZMod 3) →* ℂˣ ↦
                f (Multiplicative.ofAdd (1 : ZMod 3))) h1
              have hinj := zmodPrimitiveChar_injective 3 (hval.trans (map_one _).symm)
              have h10 : (1 : ZMod 3) = 0 := congrArg Multiplicative.toAdd hinj
              exact (by decide : (1 : ZMod 3) ≠ 0) h10
            have hdvd : orderOf (zmodPrimitiveChar 3) ∣ 3 := orderOf_dvd_of_pow_eq_one hpow3
            have hgt1 : 1 < orderOf (zmodPrimitiveChar 3) := by
              have hne0 : orderOf (zmodPrimitiveChar 3) ≠ 0 := by
                intro h0; rw [h0] at hdvd; exact absurd hdvd (by decide)
              have hne1' : orderOf (zmodPrimitiveChar 3) ≠ 1 := by
                intro h1; exact hne1 (orderOf_eq_one_iff.mp h1)
              omega
            rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
            · omega
            · exact h3
          exact hord)
        (Multiplicative.ofAdd (c (g, h)))
    IsAddCocycle₂ c ∧
      (∀ q : Q, c (1, q) = 0) ∧
      (∀ q : Q, c (q, 1) = 0) ∧
      ∃ g h l : Q, act g (u h l) * u g (h * l) ≠ u (g * h) l * u g h := by
  intro Q c act u
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isAddCocycle₂_iff]
    intro x y z
    have hz3 : ∀ w : ZMod 3, w = 0 ∨ w = 1 ∨ w = 2 := by decide
    have hxy :
        Multiplicative.toAdd (x * y).2 = Multiplicative.toAdd x.2 + Multiplicative.toAdd y.2 := rfl
    have hyz :
        Multiplicative.toAdd (y * z).2 = Multiplicative.toAdd y.2 + Multiplicative.toAdd z.2 := rfl
    simp only [c, hxy, hyz]
    rcases hz3 (Multiplicative.toAdd x.2) with hx | hx | hx <;>
      rcases hz3 (Multiplicative.toAdd y.2) with hy | hy | hy <;>
      rcases hz3 (Multiplicative.toAdd z.2) with hz | hz | hz <;>
      simp only [hx, hy, hz] <;> decide
  · intro q
    simp only [c, Prod.snd_one, toAdd_one, ZMod.val_zero, zero_add]
    have hq := ZMod.val_lt (Multiplicative.toAdd q.2)
    have hd : (Multiplicative.toAdd q.2).val / 3 = 0 := Nat.div_eq_of_lt hq
    simp [hd]
  · intro q
    simp only [c, Prod.snd_one, toAdd_one, ZMod.val_zero, add_zero]
    have hq := ZMod.val_lt (Multiplicative.toAdd q.2)
    have hd : (Multiplicative.toAdd q.2).val / 3 = 0 := Nat.div_eq_of_lt hq
    simp [hd]
  · let g : Q := (Multiplicative.ofAdd (1 : ZMod 2), 1)
    let h : Q := (1, Multiplicative.ofAdd (2 : ZMod 3))
    refine ⟨g, h, h, ?_⟩
    have hg1 : g.1 ≠ 1 := by
      intro h1
      have h10 : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h1
      exact (by decide : (1 : ZMod 2) ≠ 0) h10
    have hchh : c (h, h) = 1 := by
      simp only [c, h, toAdd_ofAdd]
      decide
    have hcg_hh : c (g, h * h) = 0 := by
      simp only [c, g, h, toAdd_one, ZMod.val_zero, zero_add]
      decide
    have hcgh_h : c (g * h, h) = 1 := by
      simp only [c, g, h, toAdd_ofAdd]
      decide
    have hcg_h : c (g, h) = 0 := by
      simp only [c, g, h, toAdd_one, toAdd_ofAdd, ZMod.val_zero, zero_add]
      decide
    intro heq
    have hval := congrArg (fun f : Multiplicative (ZMod 3) →* ℂˣ ↦
      f (Multiplicative.ofAdd (1 : ZMod 3))) heq
    simp only [act, hg1, ↓reduceIte, u, hchh, hcg_hh, hcgh_h, hcg_h, zmodHomOfOrderOf_apply,
      toAdd_ofAdd, ZMod.val_zero, pow_zero, mul_one, ZMod.val_one, pow_one,
      MonoidHom.inv_apply] at hval
    have hsq : zmodPrimitiveChar 3 (Multiplicative.ofAdd (1 : ZMod 3) ^ 2) = 1 := by
      rw [map_pow, sq]
      exact (eq_inv_iff_mul_eq_one.mp hval.symm)
    have h2 : Multiplicative.ofAdd (1 : ZMod 3) ^ 2 = 1 :=
      zmodPrimitiveChar_injective 3 (hsq.trans (map_one _).symm)
    have h20 : (2 : ZMod 3) = 0 := by
      have h' := congrArg Multiplicative.toAdd h2
      simpa [toAdd_pow] using h'
    exact (by decide : (2 : ZMod 3) ≠ 0) h20

/-- Counterexample showing that Section 4.2 (Example 4.2 and its generalization, lines 1914–1927)
requires the grading group `H` (resp. `Γ`) to be abelian (or, more generally, that `ℤ/d` embeds
into the character group `H →* ℂˣ`): the concrete finite semisimple `ℂ`-linear monoidal category
`C := PointedGradedVec ℂ (alternatingGroup (Fin 5)) 1` has simple unit and faithful
`A₅`-grading (`universalGradingGroup C ≃* A₅`) with `ℤ/2 ↪ A₅`, yet `A₅` is simple and
non-abelian so every character `A₅ →* ℂˣ` is trivial and neither `A₅ →* ℂˣ` nor
`Aut (LaxMonoidalFunctor.of (𝟭 C))` admits an injective homomorphism from `ℤ/2`. -/
theorem nonAbelian_gradingGroup_no_monoidalAut_embedding :
    let H := alternatingGroup (Fin 5)
    let C := PointedGradedVec ℂ H (NormalizedThreeCocycle.trivial H ℂ)
    (∃ q : TauCeti.universalGradingGroup C →* H, Function.Surjective q) ∧
      (∃ ι : Multiplicative (ZMod 2) →* H, Function.Injective ι) ∧
      (∀ χ : H →* ℂˣ, χ = 1) ∧
      (¬ ∃ φ : Multiplicative (ZMod 2) →* (H →* ℂˣ), Function.Injective φ) ∧
      (¬ ∃ ψ : Multiplicative (ZMod 2) →* Aut (LaxMonoidalFunctor.of (𝟭 C)),
        Function.Injective ψ) := by
  intro H C
  let e := pointedGradedVecUniversalGradingEquiv
    (k := ℂ) (G := H) (NormalizedThreeCocycle.trivial H ℂ)
  have hs_mem : Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    norm_num
  have ht_mem : Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2 ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    norm_num
  let s : H := ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3, hs_mem⟩
  let t : H := ⟨Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2, ht_mem⟩
  have hs_ne : s ≠ 1 := fun h ↦
    (by decide : Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3 ≠ 1) (congrArg Subtype.val h)
  have hs_sq : s ^ 2 = 1 := Subtype.ext
    (show (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3) ^ 2 = 1 by decide)
  have hs_ord : orderOf s = 2 := by
    have hdvd : orderOf s ∣ 2 := orderOf_dvd_of_pow_eq_one hs_sq
    have hne0 : orderOf s ≠ 0 := by
      intro h0; rw [h0] at hdvd; exact absurd hdvd (by decide)
    have hne1 : orderOf s ≠ 1 := fun h1 ↦ hs_ne (orderOf_eq_one_iff.mp h1)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2
    · exact absurd h1 hne1
    · exact h2
  have hchar : ∀ χ : H →* ℂˣ, χ = 1 := by
    intro χ
    have hcard : 5 ≤ Nat.card (Fin 5) := by simp
    have : IsSimpleGroup H := alternatingGroup.isSimpleGroup hcard
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal χ.ker with hbot | htop
    · exfalso
      have hinj : Function.Injective χ := (MonoidHom.ker_eq_bot_iff χ).mp hbot
      have hcomm : s * t = t * s := hinj (by rw [map_mul, map_mul, mul_comm])
      have hcomm' : (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3) *
          (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2) =
          (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2) *
          (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3) := congrArg Subtype.val hcomm
      exact (by decide : (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3) *
          (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2) ≠
          (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 1 2) *
          (Equiv.swap (0 : Fin 5) 1 * Equiv.swap 2 3)) hcomm'
    · apply MonoidHom.ext
      intro g
      have hmem : g ∈ χ.ker := htop.symm ▸ Subgroup.mem_top g
      exact χ.mem_ker.mp hmem
  have h10 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by
    intro h
    have h' : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
    exact (by decide : (1 : ZMod 2) ≠ 0) h'
  refine ⟨⟨e.toMonoidHom, e.surjective⟩,
    ⟨zmodHomOfOrderOf 2 s hs_ord, zmodHomOfOrderOf_injective 2 s hs_ord⟩,
    hchar, ?_, ?_⟩
  · rintro ⟨φ, hφ⟩
    have h1 : φ (Multiplicative.ofAdd (1 : ZMod 2)) = φ 1 := by
      rw [hchar (φ (Multiplicative.ofAdd (1 : ZMod 2))), map_one]
    exact h10 (hφ h1)
  · rintro ⟨ψ, hψ⟩
    have hα : ∀ α : Aut (LaxMonoidalFunctor.of (𝟭 C)), α = 1 := by
      intro α
      let χ : TauCeti.universalGradingGroup C →* ℂˣ :=
        TauCeti.monoidalAutCharacterEquiv ℂ (C := C) α
      have hχH : χ.comp e.symm.toMonoidHom = 1 := hchar _
      have hχ1 : χ = 1 := by
        apply MonoidHom.ext
        intro u
        have hu := congrArg (fun f : H →* ℂˣ ↦ f (e u)) hχH
        simpa [MonoidHom.comp_apply] using hu
      exact (TauCeti.monoidalAutCharacterEquiv ℂ (C := C)).injective
        (hχ1.trans (map_one _).symm)
    have h1 : ψ (Multiplicative.ofAdd (1 : ZMod 2)) = ψ 1 := by
      rw [hα (ψ (Multiplicative.ofAdd (1 : ZMod 2))), map_one]
    exact h10 (hψ h1)

end GeneralSection42

end FiniteGroupExamples

end Papers.arxiv_2505_01826
