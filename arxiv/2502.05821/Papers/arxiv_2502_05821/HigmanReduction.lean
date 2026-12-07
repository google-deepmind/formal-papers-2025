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

public import PaperLib.LinearAlgebra.BilinearMap.Multilinear
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import Papers.arxiv_2502_05821.GroupTheoryDefs

import PaperLib.GroupTheory.PGroup.AgemoOhm
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Higman's Group Construction and Linear-Algebraic Reduction

This module formalizes Section 3 and the explicit order-$p^4$ extremal $d$-maximal example of
Section 2.2 from Eberhard and Sabatini's *"Probabilistic construction of some extremal $p$-groups"*
(`arXiv:2502.05821v2`).

## Main declarations

- **Associated quadratic maps and image spans**: `IsQuadraticAssocWith`, `altImageSpan`,
  `quadImageSpan`, `altImageSpan_le_quadImageSpan`, `IsHigmanPowerMap`.
- **Higman group construction $G_{B, F}$**: `HigmanGroup`, `higmanCocycleOdd`,
  `higmanCocycleTwo`, `higmanCocycle`, `HigmanGroup.instGroup`, `HigmanGroup.natCard_eq`,
  `HigmanGroup.isPGroup`, `HigmanGroup.centerW`, `HigmanGroup.commutator_mk`,
  `HigmanGroup.pow_prime_mk`.
- **Subgroup correspondence and Higman class $\mathcal{H}_p(n, m)$**:
  `HigmanGroup.subgroupOfSubspace`, `HigmanGroup.subspaceOfSubgroup`,
  `HigmanGroup.index_commutator_subgroupOfSubspace`,
  `HigmanGroup.index_frattini_subgroupOfSubspace`, `higmanClass_higmanGroup`.
- **Proposition 3.1 (Reduction to linear algebra)**: `prop_reduction_abMaximal`,
  `prop_reduction_dMaximal`.
- **Section 2.2 explicit order-$p^4$ extremal $d$-maximal $p$-group**: `exampleAltBilin`,
  `examplePowerMap`, `isExtremalDMaximal_exampleHigmanGroup`,
  `exists_isExtremalDMaximal_natCard_pow_four`.

## Source correspondence

- `main.tex` (`arXiv:2502.05821v2`):
  - Section 2.2 (ll. 324–330): `exampleAltBilin`, `examplePowerMap`,
    `isExtremalDMaximal_exampleHigmanGroup`, `exists_isExtremalDMaximal_natCard_pow_four`.
  - Section 3 (ll. 352–376): `IsQuadraticAssocWith`, `altImageSpan`, `quadImageSpan`,
    `altImageSpan_le_quadImageSpan`, `HigmanGroup`, `HigmanGroup.commutator_mk`,
    `HigmanGroup.pow_prime_mk`, `higmanClass_higmanGroup`.
  - Section 3 (`\label{prop:reduction}`, ll. 380–426): `prop_reduction_abMaximal`,
    `prop_reduction_dMaximal`.
-/

@[expose] public section

namespace Papers.arxiv_2502_05821

open scoped commutatorElement

/-! ### 1. Associated Quadratic Maps and Image Spans -/

section QuadraticAssociated

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W]

/-- A map $F : V \to W$ is a *quadratic map associated to* $B : V \times V \to W$ if
$F(x + y) = F(x) + F(y) + B(x, y)$ for all $x, y \in V$. -/
def IsQuadraticAssocWith (B : V →ₗ[R] V →ₗ[R] W) (F : V → W) : Prop :=
  ∀ x y : V, F (x + y) = F x + F y + B x y

@[simp, grind =]
lemma isQuadraticAssocWith_iff {B : V →ₗ[R] V →ₗ[R] W} {F : V → W} :
    IsQuadraticAssocWith B F ↔ ∀ x y : V, F (x + y) = F x + F y + B x y := Iff.rfl

theorem IsQuadraticAssocWith.map_zero {B : V →ₗ[R] V →ₗ[R] W} {F : V → W}
    (hF : IsQuadraticAssocWith B F) : F 0 = 0 := by
  have h0 := hF 0 0; have hB0 : B 0 0 = 0 := by simp
  rw [add_zero, hB0, add_zero] at h0
  calc F 0 = F 0 + F 0 - F 0 := (add_sub_cancel_right _ _).symm
    _ = F 0 - F 0 := by rw [← h0]
    _ = 0 := sub_self _

theorem IsQuadraticAssocWith.bilin_eq_sub {B : V →ₗ[R] V →ₗ[R] W} {F : V → W}
    (hF : IsQuadraticAssocWith B F) (x y : V) : B x y = F (x + y) - F x - F y := by
  rw [hF x y]; abel

variable (R) in
/-- For a subspace $U \le V$, `altImageSpan R B U` is the $R$-span $B(U, U) \le W$. -/
def altImageSpan (B : V →ₗ[R] V →ₗ[R] W) (U : Submodule R V) : Submodule R W :=
  Submodule.span R {w : W | ∃ x ∈ U, ∃ y ∈ U, B x y = w}

variable (R) in
/-- For a subspace $U \le V$, `quadImageSpan R F U` is the $R$-span $F(U) \le W$. -/
def quadImageSpan (F : V → W) (U : Submodule R V) : Submodule R W :=
  Submodule.span R (F '' (U : Set V))

theorem mem_altImageSpan {B : V →ₗ[R] V →ₗ[R] W} {U : Submodule R V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ U) : B x y ∈ altImageSpan R B U :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

theorem mem_quadImageSpan {F : V → W} {U : Submodule R V} {x : V} (hx : x ∈ U) :
    F x ∈ quadImageSpan R F U := Submodule.subset_span ⟨x, hx, rfl⟩

theorem altImageSpan_mono {B : V →ₗ[R] V →ₗ[R] W} {U₁ U₂ : Submodule R V} (hle : U₁ ≤ U₂) :
    altImageSpan R B U₁ ≤ altImageSpan R B U₂ :=
  Submodule.span_mono fun _ ⟨x, hx, y, hy, h⟩ ↦ ⟨x, hle hx, y, hle hy, h⟩

theorem quadImageSpan_mono {F : V → W} {U₁ U₂ : Submodule R V} (hle : U₁ ≤ U₂) :
    quadImageSpan R F U₁ ≤ quadImageSpan R F U₂ := Submodule.span_mono (Set.image_mono hle)

/-- If $F$ is quadratic associated to $B$, then $B(U, U) \le F(U)$ for every $U \le V$ (in
particular in characteristic $2$). -/
theorem altImageSpan_le_quadImageSpan {B : V →ₗ[R] V →ₗ[R] W} {F : V → W}
    (hF : IsQuadraticAssocWith B F) (U : Submodule R V) :
    altImageSpan R B U ≤ quadImageSpan R F U := by
  refine Submodule.span_le.mpr ?_
  rintro w ⟨x, hx, y, hy, rfl⟩; rw [hF.bilin_eq_sub]
  exact Submodule.sub_mem _ (Submodule.sub_mem _
    (mem_quadImageSpan (U.add_mem hx hy)) (mem_quadImageSpan hx)) (mem_quadImageSpan hy)

end QuadraticAssociated

section HigmanPowerMap

/-- A map $F : \mathbb{F}_p^n \to \mathbb{F}_p^m$ is a *Higman power map* associated to $B$ if
$F$ is quadratic associated to $B$ when $p = 2$, and $\mathbb{F}_p$-linear when $p \ne 2$. -/
def IsHigmanPowerMap (p : ℕ) {n m : ℕ}
    (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p))
    (F : (Fin n → ZMod p) → (Fin m → ZMod p)) : Prop :=
  if p = 2 then IsQuadraticAssocWith B F
  else ∃ f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p), ⇑f = F

@[simp, grind =]
lemma isHigmanPowerMap_iff {p n m : ℕ}
    {B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p)}
    {F : (Fin n → ZMod p) → (Fin m → ZMod p)} :
    IsHigmanPowerMap p B F ↔
      (if p = 2 then IsQuadraticAssocWith B F
       else ∃ f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p), ⇑f = F) := Iff.rfl

theorem isHigmanPowerMap_two_iff {n m : ℕ}
    {B : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)}
    {F : (Fin n → ZMod 2) → (Fin m → ZMod 2)} :
    IsHigmanPowerMap 2 B F ↔ IsQuadraticAssocWith B F := by simp [IsHigmanPowerMap]

theorem IsHigmanPowerMap.of_linearMap {p n m : ℕ} (hp2 : p ≠ 2)
    (B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p))
    (f : (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p)) : IsHigmanPowerMap p B f := by
  simp [IsHigmanPowerMap, hp2]

theorem IsHigmanPowerMap.map_zero {p n m : ℕ}
    {B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p)}
    {F : (Fin n → ZMod p) → (Fin m → ZMod p)} (hF : IsHigmanPowerMap p B F) : F 0 = 0 := by
  by_cases hp2 : p = 2
  · subst hp2; exact (isHigmanPowerMap_two_iff.mp hF).map_zero
  · obtain ⟨f, rfl⟩ := by simpa [IsHigmanPowerMap, hp2] using hF
    exact f.map_zero

theorem IsHigmanPowerMap.map_smul {p n m : ℕ}
    {B : (Fin n → ZMod p) →ₗ[ZMod p] (Fin n → ZMod p) →ₗ[ZMod p] (Fin m → ZMod p)}
    {F : (Fin n → ZMod p) → (Fin m → ZMod p)}
    (hF : IsHigmanPowerMap p B F) (c : ZMod p) (x : Fin n → ZMod p) : F (c • x) = c • F x := by
  by_cases hp2 : p = 2
  · subst hp2; have hc : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hc c with rfl | rfl <;> simp [hF.map_zero]
  · obtain ⟨f, rfl⟩ := by simpa [IsHigmanPowerMap, hp2] using hF
    exact f.map_smul c x

end HigmanPowerMap

/-! ### 2. Explicit Higman Group Construction $G_{B, F}$ -/

section HigmanGroupDef

/-- The explicit group $G_{B, F}$ on $\mathbb{F}_p^n \times \mathbb{F}_p^m$ associated to an
alternating $\mathbb{F}_p$-bilinear map $B \in \mathrm{Alt}(\mathbb{F}_p^n, \mathbb{F}_p^m)$
and a Higman power map $F$. -/
@[ext]
structure HigmanGroup (p : ℕ) {n m : ℕ}
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p))
    (F : (Fin n → ZMod p) → (Fin m → ZMod p)) where
  /-- First coordinate in $\mathbb{F}_p^n$. -/
  fst : Fin n → ZMod p
  /-- Second coordinate in $\mathbb{F}_p^m$. -/
  snd : Fin m → ZMod p

/-- The group cocycle for odd prime $p$. -/
def higmanCocycleOdd (p : ℕ) {n m : ℕ}
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p))
    (F : (Fin n → ZMod p) → (Fin m → ZMod p)) (u v : Fin n → ZMod p) : Fin m → ZMod p :=
  (2 : ZMod p)⁻¹ • B.1 u v +
    ∑ i : Fin n, ((((u i).val + (v i).val) / p : ℕ) : ZMod p) • F (Pi.single i 1)

/-- The bilinear cocycle $\beta(u, v)$ for $p = 2$. -/
def higmanCocycleTwo {n m : ℕ}
    (B : LinearMap.BilinMap.altSubmodule (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2))
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (u v : Fin n → ZMod 2) : Fin m → ZMod 2 :=
  (∑ i : Fin n, (u i * v i) • F (Pi.single i 1)) +
    ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      (u i * v j) • B.1 (Pi.single i 1) (Pi.single j 1)

/-- Unified cocycle defining multiplication on `HigmanGroup p B F`. -/
def higmanCocycle (p : ℕ) {n m : ℕ}
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p))
    (F : (Fin n → ZMod p) → (Fin m → ZMod p)) (u v : Fin n → ZMod p) : Fin m → ZMod p :=
  if hp2 : p = 2 then hp2 ▸ higmanCocycleTwo (hp2 ▸ B) (hp2 ▸ F) (hp2 ▸ u) (hp2 ▸ v)
  else higmanCocycleOdd p B F u v

end HigmanGroupDef

section CocycleLemmas

private lemma zmod_add_carry_assoc {p : ℕ} [NeZero p] (a b c : ZMod p) :
    ((a.val + b.val) / p : ℕ) + (((a + b).val + c.val) / p : ℕ) =
      ((b.val + c.val) / p : ℕ) + ((a.val + (b + c).val) / p : ℕ) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  rw [ZMod.val_add a b, ZMod.val_add b c]
  have q1 := Nat.div_add_mod (a.val + b.val) p
  have q2 := Nat.div_add_mod ((a.val + b.val) % p + c.val) p
  have q3 := Nat.div_add_mod (b.val + c.val) p
  have q4 := Nat.div_add_mod (a.val + (b.val + c.val) % p) p
  have hmod : ((a.val + b.val) % p + c.val) % p = (a.val + (b.val + c.val) % p) % p := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  exact Nat.eq_of_mul_eq_mul_left hp (by linarith [q1, q2, q3, q4, hmod])

private lemma higmanCocycleOdd_zero_left {p n m : ℕ} [Fact p.Prime]
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p))
    (F : (Fin n → ZMod p) → (Fin m → ZMod p)) (v : Fin n → ZMod p) :
    higmanCocycleOdd p B F 0 v = 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp [higmanCocycleOdd, Nat.div_eq_of_lt (ZMod.val_lt _)]

private lemma higmanCocycleOdd_zero_right {p n m : ℕ} [Fact p.Prime]
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p))
    (F : (Fin n → ZMod p) → (Fin m → ZMod p)) (u : Fin n → ZMod p) :
    higmanCocycleOdd p B F u 0 = 0 := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp [higmanCocycleOdd, Nat.div_eq_of_lt (ZMod.val_lt _)]

private lemma higmanCocycleOdd_assoc {p n m : ℕ} [Fact p.Prime]
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p))
    (F : (Fin n → ZMod p) → (Fin m → ZMod p)) (u v w : Fin n → ZMod p) :
    higmanCocycleOdd p B F u v + higmanCocycleOdd p B F (u + v) w =
      higmanCocycleOdd p B F v w + higmanCocycleOdd p B F u (v + w) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  simp only [higmanCocycleOdd, map_add, LinearMap.add_apply, smul_add]
  rw [add_add_add_comm, add_add_add_comm ((2 : ZMod p)⁻¹ • B.1 v w)]
  congr 1
  · abel
  · rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← add_smul, ← add_smul, ← Nat.cast_add, ← Nat.cast_add, Pi.add_apply, Pi.add_apply,
      zmod_add_carry_assoc]

private lemma higmanCocycleOdd_neg_self_eq {p n m : ℕ}
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p))
    (F : (Fin n → ZMod p) → (Fin m → ZMod p)) (v : Fin n → ZMod p) :
    higmanCocycleOdd p B F (-v) v = higmanCocycleOdd p B F v (-v) := by
  simp only [higmanCocycleOdd, map_neg, LinearMap.neg_apply, B.2.self_eq_zero, neg_zero, smul_zero,
    zero_add]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm]

private lemma higmanCocycleOdd_sub_swap {p n m : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p))
    (F : (Fin n → ZMod p) → (Fin m → ZMod p)) (u v : Fin n → ZMod p) :
    higmanCocycleOdd p B F u v - higmanCocycleOdd p B F v u = B.1 u v := by
  have hp : p.Prime := Fact.out
  have htwo_ne : (2 : ZMod p) ≠ 0 := fun h0 ↦ by
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h0)
    have h2le : 2 ≤ p := hp.two_le; omega
  have hsymm :
      (∑ i : Fin n, ((((u i).val + (v i).val) / p : ℕ) : ZMod p) • F (Pi.single i 1)) =
      (∑ i : Fin n, ((((v i).val + (u i).val) / p : ℕ) : ZMod p) • F (Pi.single i 1)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Nat.add_comm]
  simp only [higmanCocycleOdd]; rw [hsymm, ← B.2.neg u v, smul_neg]
  have hinv : (2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹ = 1 :=
    mul_left_cancel₀ htwo_ne (by rw [mul_add, mul_inv_cancel₀ htwo_ne, mul_one]; norm_num)
  calc (2 : ZMod p)⁻¹ • B.1 u v +
        (∑ i : Fin n, ((((v i).val + (u i).val) / p : ℕ) : ZMod p) • F (Pi.single i 1)) -
        (-((2 : ZMod p)⁻¹ • B.1 u v) +
          ∑ i : Fin n, ((((v i).val + (u i).val) / p : ℕ) : ZMod p) • F (Pi.single i 1))
      = ((2 : ZMod p)⁻¹ + (2 : ZMod p)⁻¹) • B.1 u v := by rw [add_smul]; abel
    _ = B.1 u v := by rw [hinv, one_smul]

private lemma zmod_two_neg_eq_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    -x = x := by
  have h2 : (2 : ZMod 2) • x = 0 := by
    have : (2 : ZMod 2) = 0 := rfl; rw [this, zero_smul]
  rw [two_smul] at h2; exact neg_eq_of_add_eq_zero_right h2

private lemma pi_single_zmod_eq {p n : ℕ} (x : Fin n → ZMod p) (i : Fin n) :
    x i • (Pi.single i 1 : Fin n → ZMod p) = Pi.single i (x i) := by
  ext k; by_cases hk : k = i <;> simp [hk]

private lemma higmanCocycleTwo_assoc {n m : ℕ}
    (B : LinearMap.BilinMap.altSubmodule (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2))
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (u v w : Fin n → ZMod 2) :
    higmanCocycleTwo B F u v + higmanCocycleTwo B F (u + v) w =
      higmanCocycleTwo B F v w + higmanCocycleTwo B F u (v + w) := by
  have hL : higmanCocycleTwo B F (u + v) w =
      higmanCocycleTwo B F u w + higmanCocycleTwo B F v w := by
    simp only [higmanCocycleTwo, Pi.add_apply, add_mul, add_smul, Finset.sum_add_distrib]; abel
  have hR : higmanCocycleTwo B F u (v + w) =
      higmanCocycleTwo B F u v + higmanCocycleTwo B F u w := by
    simp only [higmanCocycleTwo, Pi.add_apply, mul_add, add_smul, Finset.sum_add_distrib]; abel
  rw [hL, hR]; abel

private lemma higmanCocycleTwo_add_swap {n m : ℕ}
    (B : LinearMap.BilinMap.altSubmodule (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2))
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (u v : Fin n → ZMod 2) :
    higmanCocycleTwo B F u v + higmanCocycleTwo B F v u = B.1 u v := by
  have htwo : (2 : ZMod 2) = 0 := rfl
  have hdiag : (∑ i : Fin n, (u i * v i) • F (Pi.single i 1)) +
      (∑ i : Fin n, (v i * u i) • F (Pi.single i 1)) = 0 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun i _ ↦ by
      simp [mul_comm (v i) (u i), ← two_smul (ZMod 2), htwo]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        (v i * u j) • B.1 (Pi.single i 1) (Pi.single j 1)) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
        (u i * v j) • B.1 (Pi.single i 1) (Pi.single j 1) := by
    simp only [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hij
    · rw [mul_comm (v j) (u i), ← B.2.neg (Pi.single i 1) (Pi.single j 1), smul_neg,
        zmod_two_neg_eq_self]
    · rfl
  rw [higmanCocycleTwo, higmanCocycleTwo, add_add_add_comm, hdiag, zero_add, hswap,
    ← Finset.sum_add_distrib]
  conv_rhs => rw [← Finset.univ_sum_single u, ← Finset.univ_sum_single v]
  simp only [map_sum, LinearMap.sum_apply]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Finset.sum_filter]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← pi_single_zmod_eq u i, ← pi_single_zmod_eq v j, map_smul, map_smul, LinearMap.smul_apply,
    smul_smul, mul_comm (v j) (u i)]
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · have h1 : ¬ j < i := not_lt.mpr hlt.le; simp [hlt, h1]
  · simp [B.2.self_eq_zero]
  · have h1 : ¬ i < j := not_lt.mpr hgt.le; simp [hgt, h1]

private lemma higmanCocycleTwo_self {n m : ℕ}
    (B : LinearMap.BilinMap.altSubmodule (ZMod 2) (Fin n → ZMod 2) (Fin m → ZMod 2))
    (F : (Fin n → ZMod 2) → (Fin m → ZMod 2))
    (hF : IsQuadraticAssocWith B.1 F) (v : Fin n → ZMod 2) :
    higmanCocycleTwo B F v v = F v := by
  have hc2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hmain : ∀ s : Finset (Fin n),
      F (∑ i ∈ s, v i • Pi.single i 1) = (∑ i ∈ s, (v i * v i) • F (Pi.single i 1)) +
        ∑ i ∈ s, ∑ j ∈ s.filter (fun j : Fin n ↦ i < j),
          (v i * v j) • B.1 (Pi.single i 1) (Pi.single j 1) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [hF.map_zero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, hF (v a • Pi.single a 1) _, ih, Finset.sum_insert ha,
        Finset.sum_insert ha]
      have hFa : F (v a • Pi.single a 1) = (v a * v a) • F (Pi.single a 1) := by
        rcases hc2 (v a) with h0 | h1
        · simp [h0, hF.map_zero]
        · simp [h1]
      have hBa : B.1 (v a • Pi.single a 1) (∑ i ∈ s, v i • Pi.single i 1) =
          (∑ j ∈ (insert a s).filter (fun j : Fin n ↦ a < j),
            (v a * v j) • B.1 (Pi.single a 1) (Pi.single j 1)) +
          ∑ i ∈ s,
            ((∑ j ∈ (insert a s).filter (fun j : Fin n ↦ i < j),
              (v i * v j) • B.1 (Pi.single i 1) (Pi.single j 1)) -
            ∑ j ∈ s.filter (fun j : Fin n ↦ i < j),
              (v i * v j) • B.1 (Pi.single i 1) (Pi.single j 1)) := by
        simp only [Finset.filter_insert, lt_irrefl, ↓reduceIte, map_sum, map_smul,
          LinearMap.smul_apply, smul_smul, Finset.sum_filter]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
        rcases lt_trichotomy a i with hlt | rfl | hgt
        · have h1 : ¬ i < a := not_lt.mpr hlt.le; simp [hlt, h1, Finset.sum_filter, mul_comm]
        · exact (hne rfl).elim
        · have h1 : ¬ a < i := not_lt.mpr hgt.le
          simp only [h1, ↓reduceIte, hgt, zero_add]
          have hmem : a ∉ {j ∈ s | i < j} := by simp [ha]
          rw [Finset.sum_insert hmem, Finset.sum_filter, add_sub_cancel_right,
            ← B.2.neg (Pi.single i 1) (Pi.single a 1), smul_neg, zmod_two_neg_eq_self]
      rw [hFa, hBa, Finset.sum_sub_distrib]; abel
  have huniv := hmain Finset.univ
  simp_rw [pi_single_zmod_eq, Finset.univ_sum_single] at huniv
  exact huniv.symm

end CocycleLemmas

section HigmanGroupInstance

variable (p : ℕ) {n m : ℕ}
  {B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)}
  {F : (Fin n → ZMod p) → (Fin m → ZMod p)}

private lemma higmanCocycle_zero_left [Fact p.Prime] (v : Fin n → ZMod p) :
    higmanCocycle p B F 0 v = 0 := by
  unfold higmanCocycle; split_ifs with hp2
  · subst hp2; simp [higmanCocycleTwo]
  · exact higmanCocycleOdd_zero_left B F v

private lemma higmanCocycle_zero_right [Fact p.Prime] (u : Fin n → ZMod p) :
    higmanCocycle p B F u 0 = 0 := by
  unfold higmanCocycle; split_ifs with hp2
  · subst hp2; simp [higmanCocycleTwo]
  · exact higmanCocycleOdd_zero_right B F u

private lemma higmanCocycle_assoc [Fact p.Prime] (u v w : Fin n → ZMod p) :
    higmanCocycle p B F u v + higmanCocycle p B F (u + v) w =
      higmanCocycle p B F v w + higmanCocycle p B F u (v + w) := by
  unfold higmanCocycle; split_ifs with hp2
  · subst hp2; exact higmanCocycleTwo_assoc B F u v w
  · exact higmanCocycleOdd_assoc B F u v w

private lemma higmanCocycle_neg_self_eq [Fact p.Prime] (v : Fin n → ZMod p) :
    higmanCocycle p B F (-v) v = higmanCocycle p B F v (-v) := by
  unfold higmanCocycle; split_ifs with hp2
  · subst hp2; have hneg : (-v : Fin n → ZMod 2) = v := zmod_two_neg_eq_self v; simp [hneg]
  · exact higmanCocycleOdd_neg_self_eq B F v

private lemma higmanCocycle_sub_swap [Fact p.Prime] (u v : Fin n → ZMod p) :
    higmanCocycle p B F u v - higmanCocycle p B F v u = B.1 u v := by
  unfold higmanCocycle; split_ifs with hp2
  · subst hp2; simp only [sub_eq_add_neg, zmod_two_neg_eq_self]
    exact higmanCocycleTwo_add_swap B F u v
  · exact higmanCocycleOdd_sub_swap hp2 B F u v

/-- Group structure on `HigmanGroup p B F` for prime `p`, alternating `B`, and map `F`. -/
instance HigmanGroup.instGroup (p : ℕ) {n m : ℕ}
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p))
    (F : (Fin n → ZMod p) → (Fin m → ZMod p)) [Fact p.Prime] :
    Group (HigmanGroup p B F) where
  mul g h := ⟨g.fst + h.fst, g.snd + h.snd + higmanCocycle p B F g.fst h.fst⟩
  one := ⟨0, 0⟩
  inv g := ⟨-g.fst, -g.snd - higmanCocycle p B F g.fst (-g.fst)⟩
  mul_assoc a b c := HigmanGroup.ext (add_assoc _ _ _)
    (by change a.snd + b.snd + higmanCocycle p B F a.fst b.fst + c.snd +
          higmanCocycle p B F (a.fst + b.fst) c.fst =
          a.snd + (b.snd + c.snd + higmanCocycle p B F b.fst c.fst) +
          higmanCocycle p B F a.fst (b.fst + c.fst)
        rw [add_right_comm _ c.snd, add_assoc _ (higmanCocycle p B F a.fst b.fst),
          higmanCocycle_assoc]; abel)
  one_mul a := HigmanGroup.ext (zero_add _)
    (by change 0 + a.snd + higmanCocycle p B F 0 a.fst = a.snd
        rw [higmanCocycle_zero_left, zero_add, add_zero])
  mul_one a := HigmanGroup.ext (add_zero _)
    (by change a.snd + 0 + higmanCocycle p B F a.fst 0 = a.snd
        rw [higmanCocycle_zero_right, add_zero, add_zero])
  inv_mul_cancel a := HigmanGroup.ext (neg_add_cancel _)
    (by change -a.snd - higmanCocycle p B F a.fst (-a.fst) + a.snd +
          higmanCocycle p B F (-a.fst) a.fst = 0
        rw [higmanCocycle_neg_self_eq p a.fst]; abel)

@[simp] lemma HigmanGroup.mul_fst [Fact p.Prime]
    (g h : HigmanGroup p B F) :
    (g * h).fst = g.fst + h.fst := rfl

@[simp] lemma HigmanGroup.mul_snd [Fact p.Prime]
    (g h : HigmanGroup p B F) :
    (g * h).snd = g.snd + h.snd + higmanCocycle p B F g.fst h.fst := rfl

@[simp] lemma HigmanGroup.one_fst [Fact p.Prime] :
    (1 : HigmanGroup p B F).fst = 0 := rfl

@[simp] lemma HigmanGroup.one_snd [Fact p.Prime] :
    (1 : HigmanGroup p B F).snd = 0 := rfl

@[simp] lemma HigmanGroup.inv_fst [Fact p.Prime]
    (g : HigmanGroup p B F) : g⁻¹.fst = -g.fst := rfl

@[simp] lemma HigmanGroup.inv_snd [Fact p.Prime]
    (g : HigmanGroup p B F) :
    g⁻¹.snd = -g.snd - higmanCocycle p B F g.fst (-g.fst) := rfl

/-- Underlying product equivalence `HigmanGroup p B F ≃ (Fin n → ZMod p) × (Fin m → ZMod p)`. -/
def HigmanGroup.equivProd (p : ℕ) {n m : ℕ}
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p))
    (F : (Fin n → ZMod p) → (Fin m → ZMod p)) :
    HigmanGroup p B F ≃ (Fin n → ZMod p) × (Fin m → ZMod p) where
  toFun g := (g.fst, g.snd)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem HigmanGroup.finite [Fact p.Prime] : Finite (HigmanGroup p B F) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  exact Finite.of_equiv _ (HigmanGroup.equivProd p B F).symm

theorem HigmanGroup.natCard_eq [Fact p.Prime] :
    Nat.card (HigmanGroup p B F) = p ^ (n + m) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [Nat.card_congr (HigmanGroup.equivProd p B F), Nat.card_prod, Nat.card_fun, Nat.card_fun,
    Nat.card_zmod, Nat.card_fin, Nat.card_fin, ← pow_add]

theorem HigmanGroup.isPGroup [Fact p.Prime] :
    IsPGroup p (HigmanGroup p B F) :=
  IsPGroup.of_card (HigmanGroup.natCard_eq p)

end HigmanGroupInstance

section CentralAndQuotient

variable (p : ℕ) {n m : ℕ}
  {B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p)}
  {F : (Fin n → ZMod p) → (Fin m → ZMod p)} [hpPrime : Fact p.Prime]
include hpPrime

/-- Central embedding of $\mathrm{Multiplicative}(\mathbb{F}_p^m)$ into `HigmanGroup p B F`. -/
def HigmanGroup.inlWHom : Multiplicative (Fin m → ZMod p) →* HigmanGroup p B F where
  toFun w := ⟨0, Multiplicative.toAdd w⟩
  map_one' := rfl
  map_mul' _ _ := HigmanGroup.ext (by simp)
    (by simp only [HigmanGroup.mul_snd, higmanCocycle_zero_left, add_zero]; rfl)

/-- The central elementary abelian subgroup $\{0\} \times \mathbb{F}_p^m \le G_{B, F}$. -/
def HigmanGroup.centerW : Subgroup (HigmanGroup p B F) :=
  (HigmanGroup.inlWHom p).range

theorem HigmanGroup.mem_centerW_iff {g : HigmanGroup p B F} :
    g ∈ HigmanGroup.centerW p ↔ g.fst = 0 :=
  ⟨fun ⟨_, h⟩ ↦ h ▸ rfl, fun hfst ↦ ⟨Multiplicative.ofAdd g.snd,
    HigmanGroup.ext (by simp [HigmanGroup.inlWHom, hfst]) rfl⟩⟩

theorem HigmanGroup.centerW_le_center :
    HigmanGroup.centerW p ≤ Subgroup.center (HigmanGroup p B F) := by
  rintro _ ⟨w, rfl⟩
  refine Subgroup.mem_center_iff.mpr fun g ↦ HigmanGroup.ext (by simp [add_comm]) ?_
  simp only [HigmanGroup.inlWHom, MonoidHom.coe_mk, OneHom.coe_mk, HigmanGroup.mul_snd,
    higmanCocycle_zero_left, higmanCocycle_zero_right]
  abel

theorem HigmanGroup.isElemAbelian_centerW :
    (HigmanGroup.centerW p (B := B) (F := F)).IsElemAbelian p := by
  refine ⟨⟨⟨fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp
    (HigmanGroup.centerW_le_center p b.2) a.1)⟩⟩, fun g ⟨w, hw⟩ ↦ ?_⟩
  rw [← hw, ← map_pow]
  have hwp : w ^ p = 1 := by
    rw [← ofAdd_toAdd w, ← ofAdd_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod p) p (Multiplicative.toAdd w),
      ZMod.natCast_self, zero_smul, ofAdd_zero]
  rw [hwp, map_one]

theorem HigmanGroup.natCard_centerW :
    Nat.card ↥(HigmanGroup.centerW p (B := B) (F := F)) = p ^ m := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e : Multiplicative (Fin m → ZMod p) ≃
      ↥(HigmanGroup.centerW p (B := B) (F := F)) :=
    { toFun := fun w ↦ ⟨HigmanGroup.inlWHom p w, ⟨w, rfl⟩⟩
      invFun := fun g ↦ Multiplicative.ofAdd g.1.snd
      left_inv := fun _ ↦ rfl
      right_inv := fun g ↦ Subtype.ext
        (HigmanGroup.ext
          (by simp [HigmanGroup.inlWHom, (HigmanGroup.mem_centerW_iff p).mp g.2]) rfl) }
  rw [← Nat.card_congr e, Nat.card_congr Multiplicative.toAdd, Nat.card_fun,
    Nat.card_zmod, Nat.card_fin]

theorem HigmanGroup.index_centerW :
    (HigmanGroup.centerW p (B := B) (F := F)).index = p ^ n := by
  have hp : p.Prime := Fact.out
  have : Finite (HigmanGroup p B F) := HigmanGroup.finite p
  have hmul := (HigmanGroup.centerW p (B := B) (F := F)).card_mul_index
  rw [HigmanGroup.natCard_centerW, HigmanGroup.natCard_eq, pow_add, mul_comm] at hmul
  exact Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos m) hmul

/-- Quotient projection $G_{B, F} \twoheadrightarrow \mathrm{Multiplicative}(\mathbb{F}_p^n)$. -/
def HigmanGroup.fstHom : HigmanGroup p B F →* Multiplicative (Fin n → ZMod p) where
  toFun g := Multiplicative.ofAdd g.fst
  map_one' := rfl
  map_mul' _ _ := rfl

theorem HigmanGroup.fstHom_surjective :
    Function.Surjective (HigmanGroup.fstHom p (B := B) (F := F)) := fun v ↦
  ⟨⟨Multiplicative.toAdd v, 0⟩, rfl⟩

theorem HigmanGroup.ker_fstHom :
    (HigmanGroup.fstHom p (B := B) (F := F)).ker = HigmanGroup.centerW p := by
  ext g; rw [MonoidHom.mem_ker, HigmanGroup.mem_centerW_iff]
  exact ⟨fun h ↦ Multiplicative.ofAdd.injective h, fun h ↦ congrArg Multiplicative.ofAdd h⟩

/-- Commutator identity `⁅⟨v₁, w₁⟩, ⟨v₂, w₂⟩⁆ = ⟨0, B v₁ v₂⟩` in `HigmanGroup p B F`. -/
theorem HigmanGroup.commutator_mk (v₁ v₂ : Fin n → ZMod p) (w₁ w₂ : Fin m → ZMod p) :
    ⁅(⟨v₁, w₁⟩ : HigmanGroup p B F), (⟨v₂, w₂⟩ : HigmanGroup p B F)⁆ = ⟨0, B.1 v₁ v₂⟩ := by
  let g : HigmanGroup p B F := ⟨v₁, w₁⟩
  let h : HigmanGroup p B F := ⟨v₂, w₂⟩
  let z : HigmanGroup p B F := ⟨0, B.1 v₁ v₂⟩
  have hz_comm : ∀ x : HigmanGroup p B F, z * x = x * z := fun x ↦
    (Subgroup.mem_center_iff.mp (HigmanGroup.centerW_le_center p
      ((HigmanGroup.mem_centerW_iff p).mpr rfl)) x).symm
  have hgh : g * h = (h * g) * z := by
    refine HigmanGroup.ext (by simp [g, h, z, add_comm]) ?_
    simp only [g, h, z, HigmanGroup.mul_snd, higmanCocycle_zero_right, add_zero]
    rw [← higmanCocycle_sub_swap p v₁ v₂]; abel
  rw [commutatorElement_def, mul_assoc, hgh, mul_assoc, hz_comm (g⁻¹ * h⁻¹), ← mul_assoc (h * g),
    mul_assoc h g (g⁻¹ * h⁻¹), ← mul_assoc g g⁻¹ h⁻¹, mul_inv_cancel, one_mul, mul_inv_cancel,
    one_mul]

private lemma HigmanGroup.pow_odd_formula (hp2 : p ≠ 2) (v : Fin n → ZMod p)
    (w : Fin m → ZMod p) (k : ℕ) :
    ((⟨v, w⟩ : HigmanGroup p B F) ^ k) =
      ⟨k • v, k • w +
        ∑ i : Fin n, (((k * (v i).val) / p : ℕ) : ZMod p) • F (Pi.single i 1)⟩ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  induction k with
  | zero => ext <;> simp
  | succ k ih =>
    rw [pow_succ, ih]
    refine HigmanGroup.ext (succ_nsmul v k).symm ?_
    simp only [HigmanGroup.mul_snd]
    rw [higmanCocycle]; split_ifs with h
    · exact (hp2 h).elim
    rw [higmanCocycleOdd, map_nsmul]
    have hB0 : (k • B.1 v) v = 0 := by change k • B.1 v v = 0; rw [B.2.self_eq_zero, smul_zero]
    rw [hB0, smul_zero, zero_add, add_right_comm (k • w), ← succ_nsmul, add_assoc]
    congr 1; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← add_smul, ← Nat.cast_add]; congr 2
    have hval : ((k • v) j).val = (k * (v j).val) % p := by
      change (k • v j).val = _; rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    rw [hval]
    have q1 := Nat.div_add_mod (k * (v j).val) p
    have q2 := Nat.div_add_mod ((k * (v j).val) % p + (v j).val) p
    have q3 := Nat.div_add_mod ((k + 1) * (v j).val) p
    have hmul : (k + 1) * (v j).val = k * (v j).val + (v j).val := Nat.succ_mul k _
    have hmod : ((k * (v j).val) % p + (v j).val) % p = ((k + 1) * (v j).val) % p := by
      rw [hmul, Nat.mod_add_mod]
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by linarith [q1, q2, q3, hmul, hmod])

/-- $p$-th power identity `(⟨v, w⟩ : HigmanGroup p B F) ^ p = ⟨0, F v⟩`. -/
theorem HigmanGroup.pow_prime_mk (hF : IsHigmanPowerMap p B.1 F)
    (v : Fin n → ZMod p) (w : Fin m → ZMod p) :
    ((⟨v, w⟩ : HigmanGroup p B F) ^ p) = ⟨0, F v⟩ := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  by_cases hp2 : p = 2
  · subst hp2; rw [sq]
    have h2 : (2 : ZMod 2) = 0 := rfl
    refine HigmanGroup.ext
      (by simp only [HigmanGroup.mul_fst]; rw [← two_smul (ZMod 2) v, h2, zero_smul])
      (by simp only [HigmanGroup.mul_snd, higmanCocycle]
          rw [← two_smul (ZMod 2) w, h2, zero_smul, zero_add]
          exact higmanCocycleTwo_self B F (isHigmanPowerMap_two_iff.mp hF) v)
  · rw [HigmanGroup.pow_odd_formula p hp2 v w p]
    obtain ⟨f, hf⟩ := by simpa [IsHigmanPowerMap, hp2] using hF
    refine HigmanGroup.ext
      (by dsimp only; rw [← Nat.cast_smul_eq_nsmul (ZMod p) p v, ZMod.natCast_self, zero_smul]) ?_
    dsimp only
    rw [← Nat.cast_smul_eq_nsmul (ZMod p) p w, ZMod.natCast_self, zero_smul, zero_add, ← hf]
    simp only [Nat.mul_div_cancel_left _ hp.pos, ZMod.natCast_zmod_val, ← map_smul, ← map_sum]
    congr 1; simp_rw [pi_single_zmod_eq]; exact Finset.univ_sum_single v

/-! ### 3. Subgroup Correspondence, Indices, and Higman Class $\mathcal{H}_p(n, m)$ -/

omit hpPrime in
private lemma natCard_map_of_injective {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (f : G₁ →* G₂) (hf : Function.Injective f) (K : Subgroup G₁) :
    Nat.card ↥(K.map f) = Nat.card ↥K := by
  let e : ↥K ≃ ↥(K.map f) :=
    { toFun := fun x ↦ ⟨f x.1, Subgroup.mem_map_of_mem f x.2⟩
      invFun := fun y ↦ ⟨Classical.choose (Subgroup.mem_map.mp y.2),
        (Classical.choose_spec (Subgroup.mem_map.mp y.2)).1⟩
      left_inv := fun x ↦ Subtype.ext (hf (Classical.choose_spec (Subgroup.mem_map.mp
        (Subgroup.mem_map_of_mem f x.2))).2)
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (Subgroup.mem_map.mp y.2)).2 }
  exact (Nat.card_congr e).symm

/-- Subgroup $H_U = \{g \in G_{B, F} \mid g.\mathrm{fst} \in U\}$ associated to $U \le V$. -/
def HigmanGroup.subgroupOfSubspace (U : Submodule (ZMod p) (Fin n → ZMod p)) :
    Subgroup (HigmanGroup p B F) where
  carrier := {g : HigmanGroup p B F | g.fst ∈ U}
  mul_mem' ha hb := U.add_mem ha hb
  one_mem' := U.zero_mem
  inv_mem' ha := U.neg_mem ha

@[simp]
lemma HigmanGroup.mem_subgroupOfSubspace_iff {U : Submodule (ZMod p) (Fin n → ZMod p)}
    {g : HigmanGroup p B F} :
    g ∈ HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U ↔ g.fst ∈ U := Iff.rfl

theorem HigmanGroup.subgroupOfSubspace_lt_top_iff {U : Submodule (ZMod p) (Fin n → ZMod p)} :
    HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U < ⊤ ↔ U < ⊤ := by
  simp only [lt_top_iff_ne_top, ne_eq, Subgroup.eq_top_iff', Submodule.eq_top_iff',
    HigmanGroup.mem_subgroupOfSubspace_iff]
  exact ⟨fun h hU ↦ h fun g ↦ hU g.fst, fun h hG ↦ h fun v ↦ hG ⟨v, 0⟩⟩

/-- Subspace $U_H = \{v \in \mathbb{F}_p^n \mid \exists w, (v, w) \in H\}$ associated to
$H \le G_{B, F}$. -/
def HigmanGroup.subspaceOfSubgroup (H : Subgroup (HigmanGroup p B F)) :
    Submodule (ZMod p) (Fin n → ZMod p) where
  carrier := {v : Fin n → ZMod p | ∃ w : Fin m → ZMod p, (⟨v, w⟩ : HigmanGroup p B F) ∈ H}
  add_mem' := fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ ↦ ⟨w₁ + w₂ + higmanCocycle p B F _ _, H.mul_mem h₁ h₂⟩
  zero_mem' := ⟨0, H.one_mem⟩
  smul_mem' := by
    rintro c v ⟨w, hv⟩
    refine ⟨((⟨v, w⟩ : HigmanGroup p B F) ^ c.val).snd, ?_⟩
    have hmap := map_pow (HigmanGroup.fstHom p (B := B) (F := F)) ⟨v, w⟩ c.val
    dsimp only [HigmanGroup.fstHom, MonoidHom.coe_mk, OneHom.coe_mk] at hmap
    rw [← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p) c.val v, ZMod.natCast_zmod_val] at hmap
    rw [← Multiplicative.ofAdd.injective hmap]; exact H.pow_mem hv c.val

theorem HigmanGroup.subgroupOfSubspace_subspaceOfSubgroup {H : Subgroup (HigmanGroup p B F)}
    (hW : HigmanGroup.centerW p ≤ H) :
    HigmanGroup.subgroupOfSubspace p (HigmanGroup.subspaceOfSubgroup p H) = H := by
  ext g; rw [HigmanGroup.mem_subgroupOfSubspace_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun hg ↦ ⟨g.snd, hg⟩⟩
  have hmul : (⟨g.fst, w⟩ : HigmanGroup p B F) * ⟨0, g.snd - w⟩ = g := by
    ext <;> simp [higmanCocycle_zero_right]
  rw [← hmul]; exact H.mul_mem hw (hW ((HigmanGroup.mem_centerW_iff p).mpr rfl))

theorem HigmanGroup.natCard_subgroupOfSubspace (U : Submodule (ZMod p) (Fin n → ZMod p)) :
    Nat.card ↥(HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U) = Nat.card ↥U * p ^ m := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let e : ↥(HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U) ≃ ↥U × (Fin m → ZMod p) :=
    { toFun := fun g ↦ (⟨g.1.fst, g.2⟩, g.1.snd), invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, x.1.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_zmod, Nat.card_fin]

/-- Subgroup $\{0\} \times S \le G_{B, F}$ corresponding to a subspace $S \le W$. -/
def HigmanGroup.inlSubmodule (S : Submodule (ZMod p) (Fin m → ZMod p)) :
    Subgroup (HigmanGroup p B F) where
  carrier := {g : HigmanGroup p B F | g.fst = 0 ∧ g.snd ∈ S}
  mul_mem' ha hb := ⟨by simp [ha.1, hb.1],
    by simp [ha.1, higmanCocycle_zero_left, S.add_mem ha.2 hb.2]⟩
  one_mem' := ⟨rfl, S.zero_mem⟩
  inv_mem' ha := ⟨by simp [ha.1],
    by simp [ha.1, higmanCocycle_zero_left, S.neg_mem ha.2]⟩

private lemma HigmanGroup.natCard_inlSubmodule (S : Submodule (ZMod p) (Fin m → ZMod p)) :
    Nat.card ↥(HigmanGroup.inlSubmodule p (B := B) (F := F) S) = Nat.card ↥S := by
  let e : ↥S ≃ ↥(HigmanGroup.inlSubmodule p (B := B) (F := F) S) :=
    { toFun := fun w ↦ ⟨⟨0, w.1⟩, ⟨rfl, w.2⟩⟩, invFun := fun g ↦ ⟨g.1.snd, g.2.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun g ↦ Subtype.ext (HigmanGroup.ext g.2.1.symm rfl) }
  exact (Nat.card_congr e).symm

private lemma HigmanGroup.inlSubmodule_sup (S₁ S₂ : Submodule (ZMod p) (Fin m → ZMod p)) :
    HigmanGroup.inlSubmodule p (B := B) (F := F) (S₁ ⊔ S₂) =
      HigmanGroup.inlSubmodule p (B := B) (F := F) S₁ ⊔
        HigmanGroup.inlSubmodule p (B := B) (F := F) S₂ := by
  apply le_antisymm
  · rintro g ⟨hfst, hsnd⟩
    rcases Submodule.mem_sup.mp hsnd with ⟨w₁, hw₁, w₂, hw₂, hw12⟩
    have hmul : (⟨0, w₁⟩ : HigmanGroup p B F) * ⟨0, w₂⟩ = g := by
      ext <;> simp [hfst, higmanCocycle_zero_left, hw12]
    rw [← hmul]
    exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨rfl, hw₁⟩) (Subgroup.mem_sup_right ⟨rfl, hw₂⟩)
  · exact sup_le (fun _ ⟨hf, hs⟩ ↦ ⟨hf, Submodule.mem_sup_left hs⟩)
      (fun _ ⟨hf, hs⟩ ↦ ⟨hf, Submodule.mem_sup_right hs⟩)

private lemma HigmanGroup.inlSubmodule_span {T : Set (Fin m → ZMod p)} :
    HigmanGroup.inlSubmodule p (B := B) (F := F) (Submodule.span (ZMod p) T) =
      Subgroup.closure ((fun w ↦ (⟨0, w⟩ : HigmanGroup p B F)) '' T) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  apply le_antisymm
  · rintro g ⟨hfst, hsnd⟩
    have hmem : ∀ w ∈ Submodule.span (ZMod p) T,
        (⟨0, w⟩ : HigmanGroup p B F) ∈
          Subgroup.closure ((fun w ↦ (⟨0, w⟩ : HigmanGroup p B F)) '' T) := by
      intro w hw; induction hw using Submodule.span_induction with
      | mem x hx => exact Subgroup.subset_closure ⟨x, hx, rfl⟩
      | zero => exact Subgroup.one_mem _
      | add x y _ _ ihx ihy =>
        have hmul : (⟨0, x⟩ : HigmanGroup p B F) * ⟨0, y⟩ = ⟨0, x + y⟩ := by
          ext <;> simp [higmanCocycle_zero_left]
        rw [← hmul]; exact Subgroup.mul_mem _ ihx ihy
      | smul c x _ ihx =>
        have hmap := map_pow (HigmanGroup.inlWHom p (B := B) (F := F))
          (Multiplicative.ofAdd x) c.val
        dsimp only [HigmanGroup.inlWHom, MonoidHom.coe_mk, OneHom.coe_mk] at hmap
        rw [← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p) c.val x, ZMod.natCast_zmod_val] at hmap
        change (⟨0, c • x⟩ : HigmanGroup p B F) = (⟨0, x⟩ : HigmanGroup p B F) ^ c.val at hmap
        rw [hmap]; exact Subgroup.pow_mem _ ihx c.val
    have h0g : (⟨0, g.snd⟩ : HigmanGroup p B F) = g := HigmanGroup.ext hfst.symm rfl
    rw [← h0g]; exact hmem g.snd hsnd
  · rw [Subgroup.closure_le]; rintro _ ⟨w, hw, rfl⟩; exact ⟨rfl, Submodule.subset_span hw⟩

/-- Image of `commutator ↥(subgroupOfSubspace p U)` in `HigmanGroup p B F` equals
`inlSubmodule p (altImageSpan (ZMod p) B.1 U)`. -/
theorem HigmanGroup.map_commutator_subgroupOfSubspace
    (U : Submodule (ZMod p) (Fin n → ZMod p)) :
    (commutator ↥(HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U)).map
        (HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U).subtype =
      HigmanGroup.inlSubmodule p (B := B) (F := F) (altImageSpan (ZMod p) B.1 U) := by
  let H := HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, _root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _; rw [Subgroup.mem_comap]
    change ⁅(a : HigmanGroup p B F), (b : HigmanGroup p B F)⁆ ∈ _
    rw [HigmanGroup.commutator_mk]; exact ⟨rfl, mem_altImageSpan a.2 b.2⟩
  · unfold altImageSpan; rw [HigmanGroup.inlSubmodule_span, Subgroup.closure_le]
    rintro _ ⟨w, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    exact Subgroup.mem_map.mpr ⟨⁅(⟨⟨x, 0⟩, hx⟩ : ↥H), ⟨⟨y, 0⟩, hy⟩⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _),
      HigmanGroup.commutator_mk p x y 0 0⟩

/-- Image of `frattini ↥(subgroupOfSubspace p U)` in `HigmanGroup p B F` equals
`inlSubmodule p (altImageSpan (ZMod p) B.1 U ⊔ quadImageSpan (ZMod p) F U)`. -/
theorem HigmanGroup.map_frattini_subgroupOfSubspace
    (hF : IsHigmanPowerMap p B.1 F)
    (U : Submodule (ZMod p) (Fin n → ZMod p)) :
    (frattini ↥(HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U)).map
        (HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U).subtype =
      HigmanGroup.inlSubmodule p (B := B) (F := F)
        (altImageSpan (ZMod p) B.1 U ⊔ quadImageSpan (ZMod p) F U) := by
  let H := HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U
  have : Finite (HigmanGroup p B F) := HigmanGroup.finite p
  rw [((HigmanGroup.isPGroup p).to_subgroup H).frattini_eq_top_agemo_sup_commutator,
    Subgroup.map_sup, HigmanGroup.map_commutator_subgroupOfSubspace,
    HigmanGroup.inlSubmodule_sup, sup_comm]
  congr 1; apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.agemo_le_iff]
    intro a _; rw [pow_one, Subgroup.mem_comap]; change (↑(a ^ p) : HigmanGroup p B F) ∈ _
    rw [Subgroup.coe_pow, HigmanGroup.pow_prime_mk p hF]; exact ⟨rfl, mem_quadImageSpan a.2⟩
  · unfold quadImageSpan; rw [HigmanGroup.inlSubmodule_span, Subgroup.closure_le]
    rintro _ ⟨w, ⟨u, hu, rfl⟩, rfl⟩
    have hp1 := Subgroup.pow_mem_agemo (H := (⊤ : Subgroup ↥H)) (p := p) (k := 1)
      (x := ⟨⟨u, 0⟩, hu⟩) (Subgroup.mem_top _)
    rw [pow_one] at hp1
    refine Subgroup.mem_map.mpr ⟨(⟨⟨u, 0⟩, hu⟩ : ↥H) ^ p, hp1, ?_⟩
    change (↑((⟨⟨u, 0⟩, hu⟩ : ↥H) ^ p) : HigmanGroup p B F) = _
    rw [Subgroup.coe_pow]; exact HigmanGroup.pow_prime_mk p hF u 0

private lemma HigmanGroup.index_of_map_subgroupOfSubspace
    (U : Submodule (ZMod p) (Fin n → ZMod p))
    (K : Subgroup ↥(HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U))
    (S : Submodule (ZMod p) (Fin m → ZMod p))
    (hmap : K.map (HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U).subtype =
      HigmanGroup.inlSubmodule p (B := B) (F := F) S) :
    K.index = p ^ (Module.finrank (ZMod p) U +
      Module.finrank (ZMod p) ((Fin m → ZMod p) ⧸ S)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let H := HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U
  have : Finite (HigmanGroup p B F) := HigmanGroup.finite p
  have hmul := K.card_mul_index
  rw [← natCard_map_of_injective H.subtype H.subtype_injective K, hmap,
    HigmanGroup.natCard_inlSubmodule, HigmanGroup.natCard_subgroupOfSubspace] at hmul
  have hUcard : Nat.card ↥U = p ^ Module.finrank (ZMod p) U := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have hWcard : Nat.card (Fin m → ZMod p) = Nat.card ↥S * Nat.card ((Fin m → ZMod p) ⧸ S) := by
    have h1 := S.toAddSubgroup.index_mul_card; rw [AddSubgroup.index_eq_card] at h1
    exact h1.symm.trans (mul_comm _ _)
  have hWpow : Nat.card (Fin m → ZMod p) = p ^ m := by
    rw [Nat.card_fun, Nat.card_zmod, Nat.card_fin]
  have hQcard : Nat.card ((Fin m → ZMod p) ⧸ S) =
      p ^ Module.finrank (ZMod p) ((Fin m → ZMod p) ⧸ S) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
  have heq : Nat.card ↥S * K.index = Nat.card ↥S *
      p ^ (Module.finrank (ZMod p) U + Module.finrank (ZMod p) ((Fin m → ZMod p) ⧸ S)) := by
    rw [hmul, hUcard, ← hWpow, hWcard, hQcard, pow_add]; ring
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos heq

/-- Index $[H_U : H_U'] = p^{\dim U + \dim(W / B(U, U))}$. -/
theorem HigmanGroup.index_commutator_subgroupOfSubspace
    (U : Submodule (ZMod p) (Fin n → ZMod p)) :
    (commutator ↥(HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U)).index =
      p ^ (Module.finrank (ZMod p) U +
        Module.finrank (ZMod p) ((Fin m → ZMod p) ⧸ altImageSpan (ZMod p) B.1 U)) :=
  HigmanGroup.index_of_map_subgroupOfSubspace p U _ _
    (HigmanGroup.map_commutator_subgroupOfSubspace p U)

/-- Index $[H_U : \Phi(H_U)] = p^{\dim U + \dim(W / (B(U, U) + F(U)))}$. -/
theorem HigmanGroup.index_frattini_subgroupOfSubspace
    (hF : IsHigmanPowerMap p B.1 F)
    (U : Submodule (ZMod p) (Fin n → ZMod p)) :
    (frattini ↥(HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U)).index =
      p ^ (Module.finrank (ZMod p) U +
        Module.finrank (ZMod p)
          ((Fin m → ZMod p) ⧸ (altImageSpan (ZMod p) B.1 U ⊔ quadImageSpan (ZMod p) F U))) :=
  HigmanGroup.index_of_map_subgroupOfSubspace p U _ _
    (HigmanGroup.map_frattini_subgroupOfSubspace p hF U)

private def HigmanGroup.topSubspaceEquiv :
    ↥(HigmanGroup.subgroupOfSubspace p (B := B) (F := F) ⊤) ≃* HigmanGroup p B F :=
  (MulEquiv.subgroupCongr (by ext g; simp)).trans Subgroup.topEquiv

private lemma HigmanGroup.commutator_le_centerW :
    commutator (HigmanGroup p B F) ≤ HigmanGroup.centerW p := by
  rw [_root_.commutator_def, Subgroup.commutator_le]
  intro a _ b _; rw [HigmanGroup.commutator_mk]; exact (HigmanGroup.mem_centerW_iff p).mpr rfl

private lemma HigmanGroup.eq_centerW_iff_of_eq_inlSubmodule
    (K : Subgroup (HigmanGroup p B F)) (S : Submodule (ZMod p) (Fin m → ZMod p))
    (hle : K ≤ HigmanGroup.centerW p)
    (hK : K = HigmanGroup.inlSubmodule p (B := B) (F := F) S) :
    K = HigmanGroup.centerW p ↔ S = ⊤ := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (HigmanGroup p B F) := HigmanGroup.finite p
  have hcard : Nat.card ↥K = Nat.card ↥S := by rw [hK, HigmanGroup.natCard_inlSubmodule]
  refine ⟨fun heq ↦ ?_, fun hS ↦ ?_⟩
  · have hWcard : Nat.card ↥S = Nat.card (Fin m → ZMod p) := by
      rw [← hcard, heq, HigmanGroup.natCard_centerW, Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    have h1 : Nat.card ↥S = p ^ Module.finrank (ZMod p) ↥S := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    have h2 : Nat.card (Fin m → ZMod p) = p ^ Module.finrank (ZMod p) (Fin m → ZMod p) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod]
    rw [h1, h2] at hWcard
    exact Submodule.eq_top_of_finrank_eq (Nat.pow_right_injective hp.two_le hWcard)
  · have hWcard : Nat.card ↥K = Nat.card ↥(HigmanGroup.centerW p (B := B) (F := F)) := by
      rw [hcard, hS, HigmanGroup.natCard_centerW, Nat.card_congr Submodule.topEquiv.toEquiv,
        Nat.card_fun, Nat.card_zmod, Nat.card_fin]
    exact Subgroup.eq_of_le_of_card_ge hle hWcard.ge

theorem HigmanGroup.commutator_eq_centerW_iff :
    commutator (HigmanGroup p B F) = HigmanGroup.centerW p ↔
      altImageSpan (ZMod p) B.1 ⊤ = ⊤ := by
  have hK : commutator (HigmanGroup p B F) =
      HigmanGroup.inlSubmodule p (B := B) (F := F) (altImageSpan (ZMod p) B.1 ⊤) := by
    have hm := HigmanGroup.map_commutator_subgroupOfSubspace p (B := B) (F := F) ⊤
    let eTop := HigmanGroup.topSubspaceEquiv p (B := B) (F := F)
    rw [← map_commutator_of_surjective (f := eTop.toMonoidHom) eTop.surjective]
    ext g; simp only [Subgroup.mem_map] at hm ⊢; rw [← hm]; rfl
  exact HigmanGroup.eq_centerW_iff_of_eq_inlSubmodule p _ _ (HigmanGroup.commutator_le_centerW p) hK

theorem HigmanGroup.frattini_eq_centerW_iff (hF : IsHigmanPowerMap p B.1 F) :
    frattini (HigmanGroup p B F) = HigmanGroup.centerW p ↔
      altImageSpan (ZMod p) B.1 ⊤ ⊔ quadImageSpan (ZMod p) F ⊤ = ⊤ := by
  have : Finite (HigmanGroup p B F) := HigmanGroup.finite p
  have hK : frattini (HigmanGroup p B F) =
      HigmanGroup.inlSubmodule p (B := B) (F := F)
        (altImageSpan (ZMod p) B.1 ⊤ ⊔ quadImageSpan (ZMod p) F ⊤) := by
    have hm := HigmanGroup.map_frattini_subgroupOfSubspace p hF (B := B) (F := F) ⊤
    let eTop := HigmanGroup.topSubspaceEquiv p (B := B) (F := F)
    rw [← ((HigmanGroup.isPGroup p).to_subgroup _).map_frattini_eq_of_surjective
      (f := eTop.toMonoidHom) eTop.surjective]
    ext g; simp only [Subgroup.mem_map] at hm ⊢; rw [← hm]; rfl
  have hle : frattini (HigmanGroup p B F) ≤ HigmanGroup.centerW p := by
    rw [(HigmanGroup.isPGroup p).frattini_eq_top_agemo_sup_commutator, sup_le_iff,
      Subgroup.agemo_le_iff]
    refine ⟨fun g _ ↦ ?_, HigmanGroup.commutator_le_centerW p⟩
    rw [pow_one, HigmanGroup.pow_prime_mk p hF]; exact (HigmanGroup.mem_centerW_iff p).mpr rfl
  exact HigmanGroup.eq_centerW_iff_of_eq_inlSubmodule p _ _ hle hK

/-- When $B(V, V) + F(V) = W$, `HigmanGroup p B F` belongs to the Higman class
$\mathcal{H}_p(n, m)$. -/
theorem higmanClass_higmanGroup (hF : IsHigmanPowerMap p B.1 F)
    (hspan : altImageSpan (ZMod p) B.1 ⊤ ⊔ quadImageSpan (ZMod p) F ⊤ = ⊤) :
    HigmanClass p n m (HigmanGroup p B F) := by
  have hfrat := (HigmanGroup.frattini_eq_centerW_iff p hF).mpr hspan
  refine ⟨HigmanGroup.isPGroup p, HigmanGroup.finite p, ?_, ?_, ?_, ?_⟩
  all_goals rw [hfrat]
  · exact HigmanGroup.centerW_le_center p
  · exact HigmanGroup.isElemAbelian_centerW p
  · exact HigmanGroup.index_centerW p
  · exact HigmanGroup.natCard_centerW p

private lemma HigmanGroup.mem_sup_centerW_iff {H : Subgroup (HigmanGroup p B F)}
    {g : HigmanGroup p B F} :
    g ∈ H ⊔ HigmanGroup.centerW p ↔ ∃ h ∈ H, ∃ z ∈ HigmanGroup.centerW p, h * z = g := by
  refine ⟨fun hg ↦ ?_, fun ⟨h, hh, z, hz, hmul⟩ ↦
    hmul ▸ Subgroup.mul_mem _ (Subgroup.mem_sup_left hh) (Subgroup.mem_sup_right hz)⟩
  let M : Subgroup (HigmanGroup p B F) :=
    { carrier := {x | ∃ h ∈ H, ∃ z ∈ HigmanGroup.centerW p, h * z = x}
      mul_mem' := by
        rintro _ _ ⟨h₁, hh₁, z₁, hz₁, rfl⟩ ⟨h₂, hh₂, z₂, hz₂, rfl⟩
        have hzc := Subgroup.mem_center_iff.mp (HigmanGroup.centerW_le_center p hz₁) h₂
        refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, z₁ * z₂, (HigmanGroup.centerW p).mul_mem hz₁ hz₂, ?_⟩
        rw [mul_assoc, ← mul_assoc h₂, hzc, mul_assoc, mul_assoc]
      one_mem' := ⟨1, H.one_mem, 1, (HigmanGroup.centerW p).one_mem, mul_one 1⟩
      inv_mem' := by
        rintro _ ⟨h, hh, z, hz, rfl⟩
        have hzc := Subgroup.mem_center_iff.mp
          (HigmanGroup.centerW_le_center p ((HigmanGroup.centerW p).inv_mem hz)) h⁻¹
        exact ⟨h⁻¹, H.inv_mem hh, z⁻¹, (HigmanGroup.centerW p).inv_mem hz,
          by rw [mul_inv_rev, hzc]⟩ }
  exact (sup_le (fun h hh ↦ ⟨h, hh, 1, (HigmanGroup.centerW p).one_mem, mul_one h⟩)
    (fun z hz ↦ ⟨1, H.one_mem, z, hz, one_mul z⟩) : H ⊔ HigmanGroup.centerW p ≤ M) hg

private lemma HigmanGroup.map_commutator_sup_centerW (H : Subgroup (HigmanGroup p B F)) :
    (commutator ↥(H ⊔ HigmanGroup.centerW p)).map (H ⊔ HigmanGroup.centerW p).subtype =
      (commutator ↥H).map H.subtype := by
  let K := H ⊔ HigmanGroup.centerW p
  apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, _root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨ha, hha, za, hza, haeq⟩ := (HigmanGroup.mem_sup_centerW_iff p).mp a.2
    obtain ⟨hb, hhb, zb, hzb, hbeq⟩ := (HigmanGroup.mem_sup_centerW_iff p).mp b.2
    have hza_c := Subgroup.mem_center_iff.mp (HigmanGroup.centerW_le_center p hza)
    have hzb_c := Subgroup.mem_center_iff.mp (HigmanGroup.centerW_le_center p hzb)
    rw [Subgroup.mem_comap]; change ⁅(a : HigmanGroup p B F), (b : HigmanGroup p B F)⁆ ∈ _
    rw [commutatorElement_def, ← haeq, ← hbeq]
    have hcomm_eq : ha * za * (hb * zb) * (ha * za)⁻¹ * (hb * zb)⁻¹ = ha * hb * ha⁻¹ * hb⁻¹ := by
      have h1 : za * (hb * (zb * (za⁻¹ * (ha⁻¹ * (zb⁻¹ * hb⁻¹))))) = hb * (ha⁻¹ * hb⁻¹) := by
        rw [← mul_assoc zb za⁻¹, ← hzb_c za⁻¹, mul_assoc za⁻¹ zb, ← mul_assoc zb ha⁻¹,
          ← hzb_c ha⁻¹, mul_assoc ha⁻¹ zb, ← mul_assoc zb zb⁻¹, mul_inv_cancel, one_mul,
          ← mul_assoc za hb, ← hza_c hb, mul_assoc hb za, ← mul_assoc za za⁻¹,
          mul_inv_cancel, one_mul]
      calc ha * za * (hb * zb) * (ha * za)⁻¹ * (hb * zb)⁻¹
          = ha * (za * (hb * (zb * (za⁻¹ * (ha⁻¹ * (zb⁻¹ * hb⁻¹)))))) := by
              simp only [mul_inv_rev, mul_assoc]
        _ = ha * (hb * (ha⁻¹ * hb⁻¹)) := by rw [h1]
        _ = ha * hb * ha⁻¹ * hb⁻¹ := by simp only [mul_assoc]
    rw [hcomm_eq]
    exact Subgroup.mem_map.mpr ⟨⁅(⟨ha, hha⟩ : ↥H), ⟨hb, hhb⟩⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩
  · rw [Subgroup.map_le_iff_le_comap, _root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _; rw [Subgroup.mem_comap]
    exact Subgroup.mem_map.mpr ⟨⁅(⟨a.1, (le_sup_left : H ≤ K) a.2⟩ : ↥K),
      ⟨b.1, (le_sup_left : H ≤ K) b.2⟩⁆,
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _), rfl⟩

private lemma HigmanGroup.index_le_sup_centerW_of_map_eq
    (H : Subgroup (HigmanGroup p B F))
    (LH : Subgroup ↥H) (LK : Subgroup ↥(H ⊔ HigmanGroup.centerW p))
    (hmap : LK.map (H ⊔ HigmanGroup.centerW p).subtype = LH.map H.subtype) :
    LH.index ≤ LK.index := by
  have : Finite (HigmanGroup p B F) := HigmanGroup.finite p
  let K := H ⊔ HigmanGroup.centerW p
  have hcard_eq : Nat.card ↥LK = Nat.card ↥LH := by
    rw [← natCard_map_of_injective K.subtype K.subtype_injective LK, hmap,
      natCard_map_of_injective H.subtype H.subtype_injective LH]
  have hcard_le : Nat.card ↥H ≤ Nat.card ↥K :=
    Nat.card_le_card_of_injective (Subgroup.inclusion (le_sup_left : H ≤ K))
      (Subgroup.inclusion_injective _)
  have hm1 := LH.card_mul_index; have hm2 := LK.card_mul_index
  rw [hcard_eq] at hm2; have hpos : 0 < Nat.card ↥LH := Nat.card_pos; nlinarith

private lemma HigmanGroup.index_commutator_le_sup_centerW (H : Subgroup (HigmanGroup p B F)) :
    (commutator ↥H).index ≤ (commutator ↥(H ⊔ HigmanGroup.centerW p)).index :=
  HigmanGroup.index_le_sup_centerW_of_map_eq p H _ _ (HigmanGroup.map_commutator_sup_centerW p H)

private lemma HigmanGroup.index_frattini_le_sup_centerW (H : Subgroup (HigmanGroup p B F)) :
    (frattini ↥H).index ≤ (frattini ↥(H ⊔ HigmanGroup.centerW p)).index := by
  have hp : p.Prime := Fact.out; have : Finite (HigmanGroup p B F) := HigmanGroup.finite p
  let K := H ⊔ HigmanGroup.centerW p
  refine HigmanGroup.index_le_sup_centerW_of_map_eq p H _ _ ?_
  rw [((HigmanGroup.isPGroup p).to_subgroup K).frattini_eq_top_agemo_sup_commutator,
    ((HigmanGroup.isPGroup p).to_subgroup H).frattini_eq_top_agemo_sup_commutator,
    Subgroup.map_sup, Subgroup.map_sup, HigmanGroup.map_commutator_sup_centerW p H]
  congr 1; apply le_antisymm
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.agemo_le_iff]
    intro a _; rw [pow_one, Subgroup.mem_comap]
    obtain ⟨ha, hha, za, hza, haeq⟩ := (HigmanGroup.mem_sup_centerW_iff p).mp a.2
    have hza_c : Commute ha za :=
      Subgroup.mem_center_iff.mp (HigmanGroup.centerW_le_center p hza) ha
    change (↑(a ^ p) : HigmanGroup p B F) ∈ _
    rw [Subgroup.coe_pow, ← haeq, hza_c.mul_pow,
      (HigmanGroup.isElemAbelian_centerW p).pow_eq_one hza, mul_one]
    have hp1 := Subgroup.pow_mem_agemo (H := (⊤ : Subgroup ↥H)) (p := p) (k := 1)
      (x := ⟨ha, hha⟩) (Subgroup.mem_top _)
    rw [pow_one] at hp1; exact Subgroup.mem_map.mpr ⟨(⟨ha, hha⟩ : ↥H) ^ p, hp1, rfl⟩
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.agemo_le_iff]
    intro a _; rw [pow_one, Subgroup.mem_comap]; change (↑(a ^ p) : HigmanGroup p B F) ∈ _
    rw [Subgroup.coe_pow]
    have hp1 := Subgroup.pow_mem_agemo (H := (⊤ : Subgroup ↥K)) (p := p) (k := 1)
      (x := ⟨a.1, (le_sup_left : H ≤ K) a.2⟩) (Subgroup.mem_top _)
    rw [pow_one] at hp1
    exact Subgroup.mem_map.mpr ⟨(⟨a.1, (le_sup_left : H ≤ K) a.2⟩ : ↥K) ^ p, hp1, rfl⟩

private lemma HigmanGroup.exists_lt_top_subspace_sup_centerW
    (hfrat : frattini (HigmanGroup p B F) = HigmanGroup.centerW p)
    {H : Subgroup (HigmanGroup p B F)} (hH : H < ⊤) :
    ∃ U : Submodule (ZMod p) (Fin n → ZMod p), U < ⊤ ∧
      H ⊔ HigmanGroup.centerW p = HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U ∧
      Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ U) + Module.finrank (ZMod p) U = n := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : Finite (HigmanGroup p B F) := HigmanGroup.finite p
  have hHW_lt : H ⊔ HigmanGroup.centerW p < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦
    hH.ne (frattini_nongenerating (hfrat ▸ htop))
  let U := HigmanGroup.subspaceOfSubgroup p (H ⊔ HigmanGroup.centerW p)
  have hHW_eq : HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U =
      H ⊔ HigmanGroup.centerW p :=
    HigmanGroup.subgroupOfSubspace_subspaceOfSubgroup p le_sup_right
  refine ⟨U, (HigmanGroup.subgroupOfSubspace_lt_top_iff p).mp (hHW_eq.symm ▸ hHW_lt),
    hHW_eq.symm, ?_⟩
  rw [Submodule.finrank_quotient_add_finrank, Module.finrank_pi, Fintype.card_fin n]

end CentralAndQuotient

/-! ### 4. Proposition 3.1: Linear-Algebraic Reduction -/

section Proposition31

private lemma finrank_quotient_eq_zero_iff_eq_top {K W : Type*} [DivisionRing K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] (S : Submodule K W) :
    Module.finrank K (W ⧸ S) = 0 ↔ S = ⊤ := by
  have hadd := Submodule.finrank_quotient_add_finrank S
  refine ⟨fun h0 ↦ Submodule.eq_top_of_finrank_eq (by omega), fun htop ↦ ?_⟩
  subst htop; exact Module.finrank_zero_of_subsingleton

private lemma exists_hyperplane_of_finrank_pos {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (hpos : 0 < Module.finrank K V) :
    ∃ U : Submodule K V, U < ⊤ ∧ Module.finrank K (V ⧸ U) = 1 := by
  let b := Module.finBasis K V; obtain ⟨i₀⟩ := Fin.pos_iff_nonempty.mp hpos
  let f : {i : Fin (Module.finrank K V) // ¬ i = i₀} → V := fun j ↦ b j.1
  let U : Submodule K V := Submodule.span K (Set.range f)
  have hlin : LinearIndependent K f := b.linearIndependent.comp _ Subtype.val_injective
  have hfinU : Module.finrank K U = Module.finrank K V - 1 := by
    rw [finrank_span_eq_card hlin, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_fin]
  have hquot : Module.finrank K (V ⧸ U) = 1 := by
    have hadd := Submodule.finrank_quotient_add_finrank U; omega
  exact ⟨U, lt_top_iff_ne_top.mpr fun htop ↦ by
    rw [(finrank_quotient_eq_zero_iff_eq_top U).mpr htop] at hquot; omega, hquot⟩

private lemma exists_hyperplane_ge_of_lt_top {K W : Type*} [DivisionRing K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {S : Submodule K W} (hS : S < ⊤) :
    ∃ W₀ : Submodule K W, S ≤ W₀ ∧ W₀ < ⊤ ∧ Module.finrank K (W ⧸ W₀) = 1 := by
  obtain ⟨Q, _, hQfin⟩ := exists_hyperplane_of_finrank_pos
    (Nat.pos_of_ne_zero fun h0 ↦ hS.ne ((finrank_quotient_eq_zero_iff_eq_top S).mp h0))
  let W₀ : Submodule K W := Q.comap (Submodule.mkQ S)
  have hSW₀ : S ≤ W₀ := fun x hx ↦ by
    change S.mkQ x ∈ Q; rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero S).mpr hx]
    exact Q.zero_mem
  let π : W →ₗ[K] ((W ⧸ S) ⧸ Q) := (Submodule.mkQ Q).comp (Submodule.mkQ S)
  have hπ_surj : Function.Surjective π :=
    (Submodule.mkQ_surjective Q).comp (Submodule.mkQ_surjective S)
  have hπ_ker : LinearMap.ker π = W₀ := by
    ext x; change Q.mkQ (S.mkQ x) = 0 ↔ S.mkQ x ∈ Q; exact Submodule.Quotient.mk_eq_zero Q
  have hW₀fin : Module.finrank K (W ⧸ W₀) = 1 := by
    have hrk := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, hQfin, hπ_ker] at hrk
    have hadd := Submodule.finrank_quotient_add_finrank W₀; omega
  exact ⟨W₀, hSW₀, lt_top_iff_ne_top.mpr fun htop ↦ by
    rw [(finrank_quotient_eq_zero_iff_eq_top W₀).mpr htop] at hW₀fin; omega, hW₀fin⟩

private lemma submodule_eq_top_of_m_eq_zero {p : ℕ} [Fact p.Prime]
    (S : Submodule (ZMod p) (Fin 0 → ZMod p)) : S = ⊤ := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have h0 : Module.finrank (ZMod p) (Fin 0 → ZMod p) = 0 := Module.finrank_zero_of_subsingleton
  exact Submodule.eq_top_of_finrank_eq
    ((Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans_eq h0)).trans h0.symm)

/-- **Proposition 3.1 (1) ↔ (2)**: For a prime $p$ and $(n, m)$ with $n > 0$ or $m = 0$,
$B(V, V) = W$ and $G_{B, F}$ is ab-maximal if and only if every proper subspace $U < V$ satisfies
$\dim(W / B(U, U)) < \dim(V / U)$. -/
theorem prop_reduction_abMaximal (p : ℕ) {n m : ℕ} [Fact p.Prime]
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p))
    (F : (Fin n → ZMod p) → (Fin m → ZMod p))
    (hnm : 0 < n ∨ m = 0) (hF : IsHigmanPowerMap p B.1 F) :
    (altImageSpan (ZMod p) B.1 ⊤ = ⊤ ∧ IsAbMaximal (HigmanGroup p B F)) ↔
      ∀ U : Submodule (ZMod p) (Fin n → ZMod p), U < ⊤ →
        Module.finrank (ZMod p) ((Fin m → ZMod p) ⧸ altImageSpan (ZMod p) B.1 U) <
          Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ U) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩; have : Finite (HigmanGroup p B F) := HigmanGroup.finite p
  refine ⟨?_, ?_⟩
  · rintro ⟨hBtop, hAb⟩ U hU
    have hlt := hAb.index_commutator_lt ((HigmanGroup.subgroupOfSubspace_lt_top_iff p).mpr hU)
    rw [HigmanGroup.index_commutator_subgroupOfSubspace,
      (HigmanGroup.commutator_eq_centerW_iff p).mpr hBtop, HigmanGroup.index_centerW] at hlt
    have hexp := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    have hdimV := Submodule.finrank_quotient_add_finrank U
    rw [Module.finrank_pi, Fintype.card_fin n] at hdimV; omega
  · intro hcond
    have hBtop : altImageSpan (ZMod p) B.1 ⊤ = ⊤ := by
      rcases hnm with hn | rfl
      · have hpos : 0 < Module.finrank (ZMod p) (Fin n → ZMod p) := by
          rw [Module.finrank_pi, Fintype.card_fin n]; exact hn
        obtain ⟨U, hUlt, hUfin⟩ := exists_hyperplane_of_finrank_pos hpos
        have hlt := hcond U hUlt; rw [hUfin] at hlt
        have htopU : altImageSpan (ZMod p) B.1 U = ⊤ :=
          (finrank_quotient_eq_zero_iff_eq_top _).mp (by omega)
        exact top_le_iff.mp (htopU ▸ altImageSpan_mono (le_top : U ≤ ⊤))
      · exact submodule_eq_top_of_m_eq_zero _
    have hcommG : commutator (HigmanGroup p B F) = HigmanGroup.centerW p :=
      (HigmanGroup.commutator_eq_centerW_iff p).mpr hBtop
    have hfratG : frattini (HigmanGroup p B F) = HigmanGroup.centerW p :=
      (HigmanGroup.frattini_eq_centerW_iff p hF).mpr (by rw [hBtop, top_sup_eq])
    refine ⟨hBtop, ⟨HigmanGroup.finite p, fun H hH ↦ ?_⟩⟩
    obtain ⟨U, hUlt, hHW_eq, hdimV⟩ :=
      HigmanGroup.exists_lt_top_subspace_sup_centerW p hfratG hH
    have hlt := hcond U hUlt
    let e : ↥(H ⊔ HigmanGroup.centerW p) ≃*
        ↥(HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U) := MulEquiv.subgroupCongr hHW_eq
    calc (commutator ↥H).index
        ≤ (commutator ↥(H ⊔ HigmanGroup.centerW p)).index :=
          HigmanGroup.index_commutator_le_sup_centerW p H
      _ = (commutator ↥(HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U)).index := by
          rw [← map_commutator_of_surjective (f := e.toMonoidHom) e.surjective]
          exact (Subgroup.index_map_equiv _ e).symm
      _ = p ^ (Module.finrank (ZMod p) U +
            Module.finrank (ZMod p) ((Fin m → ZMod p) ⧸ altImageSpan (ZMod p) B.1 U)) :=
          HigmanGroup.index_commutator_subgroupOfSubspace p U
      _ < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
      _ = (commutator (HigmanGroup p B F)).index := by rw [hcommG, HigmanGroup.index_centerW]

/-- **Proposition 3.1 (3) ↔ (4)**: For a prime $p$ and $(n, m)$ with $n > 0$ or $m = 0$,
$B(V, V) = W$ and $G_{B, F}$ is $d$-maximal if and only if every proper subspace $U < V$ satisfies
$\dim(W / (B(U, U) + F(U))) < \dim(V / U)$. -/
theorem prop_reduction_dMaximal (p : ℕ) {n m : ℕ} [Fact p.Prime]
    (B : LinearMap.BilinMap.altSubmodule (ZMod p) (Fin n → ZMod p) (Fin m → ZMod p))
    (F : (Fin n → ZMod p) → (Fin m → ZMod p))
    (hnm : 0 < n ∨ m = 0) (hF : IsHigmanPowerMap p B.1 F) :
    (altImageSpan (ZMod p) B.1 ⊤ = ⊤ ∧ IsDMaximal (HigmanGroup p B F)) ↔
      ∀ U : Submodule (ZMod p) (Fin n → ZMod p), U < ⊤ →
        Module.finrank (ZMod p)
          ((Fin m → ZMod p) ⧸ (altImageSpan (ZMod p) B.1 U ⊔ quadImageSpan (ZMod p) F U)) <
          Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ U) := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩; have : Finite (HigmanGroup p B F) := HigmanGroup.finite p
  refine ⟨?_, ?_⟩
  · rintro ⟨hBtop, hD⟩ U hU
    have hlt := hD.lt_index_frattini_of_isPGroup hp (HigmanGroup.isPGroup p)
      ((HigmanGroup.subgroupOfSubspace_lt_top_iff p).mpr hU)
    rw [HigmanGroup.index_frattini_subgroupOfSubspace p hF,
      (HigmanGroup.frattini_eq_centerW_iff p hF).mpr (by rw [hBtop, top_sup_eq]),
      HigmanGroup.index_centerW] at hlt
    have hexp := (Nat.pow_lt_pow_iff_right hp.one_lt).mp hlt
    have hdimV := Submodule.finrank_quotient_add_finrank U
    rw [Module.finrank_pi, Fintype.card_fin n] at hdimV; omega
  · intro hcond
    have hBtop : altImageSpan (ZMod p) B.1 ⊤ = ⊤ := by
      rcases hnm with hn | rfl
      · by_contra hne
        obtain ⟨W₀, hBW₀, _, hW₀fin⟩ :=
          exists_hyperplane_ge_of_lt_top (lt_top_iff_ne_top.mpr hne)
        let U : Submodule (ZMod p) (Fin n → ZMod p) :=
          { carrier := {v : Fin n → ZMod p | F v ∈ W₀}
            add_mem' := fun {u v} hu hv ↦ by
              change F (u + v) ∈ W₀; by_cases hp2 : p = 2
              · subst hp2; rw [isHigmanPowerMap_two_iff.mp hF u v]
                exact W₀.add_mem (W₀.add_mem hu hv) (hBW₀ (mem_altImageSpan trivial trivial))
              · obtain ⟨f, rfl⟩ := by simpa [IsHigmanPowerMap, hp2] using hF
                rw [map_add]; exact W₀.add_mem hu hv
            zero_mem' := by change F 0 ∈ W₀; rw [hF.map_zero]; exact W₀.zero_mem
            smul_mem' := fun c {u} hu ↦ by
              change F (c • u) ∈ W₀; rw [hF.map_smul]; exact W₀.smul_mem c hu }
        let φ : (Fin n → ZMod p) →ₗ[ZMod p] ((Fin m → ZMod p) ⧸ W₀) :=
          { toFun := fun v ↦ Submodule.Quotient.mk (F v)
            map_add' := fun u v ↦ by
              by_cases hp2 : p = 2
              · subst hp2; rw [isHigmanPowerMap_two_iff.mp hF u v, Submodule.Quotient.mk_add,
                  Submodule.Quotient.mk_add,
                  (Submodule.Quotient.mk_eq_zero W₀).mpr (hBW₀ (mem_altImageSpan trivial trivial)),
                  add_zero]
              · obtain ⟨f, rfl⟩ := by simpa [IsHigmanPowerMap, hp2] using hF
                rw [map_add, Submodule.Quotient.mk_add]
            map_smul' := fun c v ↦ by
              rw [hF.map_smul, RingHom.id_apply, Submodule.Quotient.mk_smul] }
        have hker : LinearMap.ker φ = U := by ext v; exact Submodule.Quotient.mk_eq_zero W₀
        have hVU_le : Module.finrank (ZMod p) ((Fin n → ZMod p) ⧸ U) ≤ 1 := by
          have hrk := LinearMap.finrank_range_add_finrank_ker φ
          have hrg := (Submodule.finrank_le (LinearMap.range φ)).trans_eq hW₀fin
          have hadd := Submodule.finrank_quotient_add_finrank U; rw [hker] at hrk; omega
        have hge_of_le_W₀ : ∀ H : Submodule (ZMod p) (Fin n → ZMod p),
            quadImageSpan (ZMod p) F H ≤ W₀ → 1 ≤ Module.finrank (ZMod p)
              ((Fin m → ZMod p) ⧸ (altImageSpan (ZMod p) B.1 H ⊔ quadImageSpan (ZMod p) F H)) := by
          intro H hFW₀
          have hSW₀ : altImageSpan (ZMod p) B.1 H ⊔ quadImageSpan (ZMod p) F H ≤ W₀ :=
            sup_le ((altImageSpan_mono (le_top : H ≤ ⊤)).trans hBW₀) hFW₀
          have hrk := LinearMap.finrank_range_add_finrank_ker (Submodule.factor hSW₀)
          rw [LinearMap.range_eq_top.mpr (Submodule.factor_surjective hSW₀),
            finrank_top, hW₀fin] at hrk; omega
        by_cases hUlt : U < ⊤
        · have hlt := hcond U hUlt
          have hge := hge_of_le_W₀ U (Submodule.span_le.mpr fun _ ⟨_, hv, h⟩ ↦ h ▸ hv); omega
        · have hUtop : U = ⊤ := eq_top_iff.mpr fun v _ ↦ by
            by_contra hv; exact hUlt (lt_top_iff_ne_top.mpr fun htop ↦ hv (htop ▸ trivial))
          have hpos : 0 < Module.finrank (ZMod p) (Fin n → ZMod p) := by
            rw [Module.finrank_pi, Fintype.card_fin n]; exact hn
          obtain ⟨H, hHlt, hHfin⟩ := exists_hyperplane_of_finrank_pos hpos
          have hlt := hcond H hHlt
          have hge := hge_of_le_W₀ H
            (Submodule.span_le.mpr fun _ ⟨v, _, h⟩ ↦ h ▸ (show v ∈ U from hUtop.symm ▸ trivial))
          omega
      · exact submodule_eq_top_of_m_eq_zero _
    have hfratG : frattini (HigmanGroup p B F) = HigmanGroup.centerW p :=
      (HigmanGroup.frattini_eq_centerW_iff p hF).mpr (by rw [hBtop, top_sup_eq])
    refine ⟨hBtop, (isDMaximal_iff_index_frattini_lt hp (HigmanGroup.isPGroup p)).mpr fun H hH ↦ ?_⟩
    obtain ⟨U, hUlt, hHW_eq, hdimV⟩ :=
      HigmanGroup.exists_lt_top_subspace_sup_centerW p hfratG hH
    have hlt := hcond U hUlt
    let e : ↥(H ⊔ HigmanGroup.centerW p) ≃*
        ↥(HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U) := MulEquiv.subgroupCongr hHW_eq
    calc (frattini ↥H).index
        ≤ (frattini ↥(H ⊔ HigmanGroup.centerW p)).index :=
          HigmanGroup.index_frattini_le_sup_centerW p H
      _ = (frattini ↥(HigmanGroup.subgroupOfSubspace p (B := B) (F := F) U)).index := by
          rw [← ((HigmanGroup.isPGroup p).to_subgroup _).map_frattini_eq_of_surjective
            (f := e.toMonoidHom) e.surjective]
          exact (Subgroup.index_map_equiv _ e).symm
      _ = p ^ (Module.finrank (ZMod p) U +
            Module.finrank (ZMod p)
              ((Fin m → ZMod p) ⧸ (altImageSpan (ZMod p) B.1 U ⊔ quadImageSpan (ZMod p) F U))) :=
          HigmanGroup.index_frattini_subgroupOfSubspace p hF U
      _ < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
      _ = (frattini (HigmanGroup p B F)).index := by
          rw [hfratG, HigmanGroup.index_centerW p (B := B) (F := F)]

end Proposition31

/-! ### 5. Section 2.2 Explicit Extremal $d$-Maximal $p$-Group of Order $p^4$ -/

section ExtremalDMaximalOrderPowFour

/-- Alternating bilinear map $B : \mathbb{F}_p^3 \times \mathbb{F}_p^3 \to \mathbb{F}_p^1$
given by $B(u, v) = (u_0 v_1 - u_1 v_0)$. -/
def exampleAltBilin (p : ℕ) :
    LinearMap.BilinMap.altSubmodule (ZMod p) (Fin 3 → ZMod p) (Fin 1 → ZMod p) :=
  ⟨LinearMap.mk₂ (ZMod p)
      (fun u v _ ↦ u 0 * v 1 - u 1 * v 0)
      (fun _ _ _ ↦ by ext _; simp; ring)
      (fun _ _ _ ↦ by ext _; simp; ring)
      (fun _ _ _ ↦ by ext _; simp; ring)
      (fun _ _ _ ↦ by ext _; simp; ring),
    fun u ↦ by ext _; simp [mul_comm]⟩

/-- Linear $p$-th power map $F : \mathbb{F}_p^3 \to \mathbb{F}_p^1$ given by $F(u) = (u_2)$. -/
def examplePowerMap (p : ℕ) : (Fin 3 → ZMod p) →ₗ[ZMod p] (Fin 1 → ZMod p) where
  toFun u _ := u 2
  map_add' _ _ := by ext _; simp
  map_smul' _ _ := by ext _; simp

/-- For every odd prime $p$, the group $G_{B, F}$ with $n = 3, m = 1$, $B(e_0, e_1) = 1$, and
$F(e_2) = 1$ is an extremal $d$-maximal $p$-group of order $p^4$. -/
theorem isExtremalDMaximal_exampleHigmanGroup (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    IsExtremalDMaximal p (HigmanGroup p (exampleAltBilin p) (examplePowerMap p)) := by
  have hp : p.Prime := Fact.out; have : NeZero p := ⟨hp.ne_zero⟩
  have hFmap := IsHigmanPowerMap.of_linearMap hp2 (exampleAltBilin p).1 (examplePowerMap p)
  have hdimW : Module.finrank (ZMod p) (Fin 1 → ZMod p) = 1 := by
    rw [Module.finrank_pi, Fintype.card_fin 1]
  have hdimV : Module.finrank (ZMod p) (Fin 3 → ZMod p) = 3 := by
    rw [Module.finrank_pi, Fintype.card_fin 3]
  have hkerF : Module.finrank (ZMod p) (LinearMap.ker (examplePowerMap p)) = 2 := by
    have hsurj : Function.Surjective (examplePowerMap p) := fun w ↦
      ⟨fun i ↦ if i = 2 then w 0 else 0, by ext i; fin_cases i; simp [examplePowerMap]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker (examplePowerMap p)
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, hdimW, hdimV] at hrk; omega
  obtain ⟨hBtop, hD⟩ :=
    (prop_reduction_dMaximal p (exampleAltBilin p) (examplePowerMap p)
      (Or.inl (by decide : 0 < 3)) hFmap).mpr fun U hUlt ↦ by
      have hU_lt3 : Module.finrank (ZMod p) U < 3 := (Submodule.finrank_lt hUlt.ne).trans_eq hdimV
      have hdimVU : Module.finrank (ZMod p) ((Fin 3 → ZMod p) ⧸ U) =
          3 - Module.finrank (ZMod p) U := by
        have hadd := Submodule.finrank_quotient_add_finrank U; omega
      by_cases hU2 : Module.finrank (ZMod p) U = 2
      · suffices htop : altImageSpan (ZMod p) (exampleAltBilin p).1 U ⊔
            quadImageSpan (ZMod p) (examplePowerMap p) U = ⊤ by
          rw [(finrank_quotient_eq_zero_iff_eq_top _).mpr htop]; omega
        by_contra hnot_top
        have hle1 : Module.finrank (ZMod p)
            ↥(altImageSpan (ZMod p) (exampleAltBilin p).1 U ⊔
              quadImageSpan (ZMod p) (examplePowerMap p) U) ≤ 1 :=
          (Submodule.finrank_le _).trans_eq hdimW
        have hne1 : Module.finrank (ZMod p)
            ↥(altImageSpan (ZMod p) (exampleAltBilin p).1 U ⊔
              quadImageSpan (ZMod p) (examplePowerMap p) U) ≠ 1 := fun h1 ↦
          hnot_top (Submodule.eq_top_of_finrank_eq (h1.trans hdimW.symm))
        have hbot : altImageSpan (ZMod p) (exampleAltBilin p).1 U ⊔
            quadImageSpan (ZMod p) (examplePowerMap p) U = ⊥ :=
          Submodule.finrank_eq_zero.mp (by omega)
        have hU_le_ker : U ≤ LinearMap.ker (examplePowerMap p) := fun u hu ↦ by
          rw [LinearMap.mem_ker, ← Submodule.mem_bot (R := ZMod p) (M := Fin 1 → ZMod p),
            ← le_bot_iff.mp (le_sup_right.trans_eq hbot)]
          exact mem_quadImageSpan hu
        have hU_eq_ker : U = LinearMap.ker (examplePowerMap p) :=
          Submodule.eq_of_le_of_finrank_eq hU_le_ker (hU2.trans hkerF.symm)
        have he0 : Pi.single (0 : Fin 3) (1 : ZMod p) ∈ U := by
          rw [hU_eq_ker]; ext i; simp [examplePowerMap]
        have he1 : Pi.single (1 : Fin 3) (1 : ZMod p) ∈ U := by
          rw [hU_eq_ker]; ext i; simp [examplePowerMap]
        have hmem : (exampleAltBilin p).1 (Pi.single 0 1) (Pi.single 1 1) ∈
            (⊥ : Submodule (ZMod p) (Fin 1 → ZMod p)) := by
          rw [← le_bot_iff.mp (le_sup_left.trans_eq hbot)]; exact mem_altImageSpan he0 he1
        have h0 := congrFun ((Submodule.mem_bot (R := ZMod p) (M := Fin 1 → ZMod p)).mp hmem) 0
        simp [exampleAltBilin] at h0
      · have hleW : Module.finrank (ZMod p)
            ((Fin 1 → ZMod p) ⧸ (altImageSpan (ZMod p) (exampleAltBilin p).1 U ⊔
              quadImageSpan (ZMod p) (examplePowerMap p) U)) ≤ 1 :=
          (Submodule.finrank_quotient_le _).trans_eq hdimW
        omega
  have hcomm : commutator (HigmanGroup p (exampleAltBilin p) (examplePowerMap p)) =
      HigmanGroup.centerW p :=
    (HigmanGroup.commutator_eq_centerW_iff p).mpr hBtop
  have hnoncomm : ¬ IsMulCommutative (HigmanGroup p (exampleAltBilin p) (examplePowerMap p)) := by
    intro _
    have hbot := commutator_eq_bot (G := HigmanGroup p (exampleAltBilin p) (examplePowerMap p))
    rw [hcomm] at hbot
    have hcard := congrArg
      (fun K : Subgroup (HigmanGroup p (exampleAltBilin p) (examplePowerMap p)) ↦ Nat.card ↥K)
      hbot
    rw [HigmanGroup.natCard_centerW, Subgroup.card_bot, pow_one] at hcard; exact hp.ne_one hcard
  refine ⟨HigmanGroup.isPGroup p, hnoncomm, hD, ?_⟩
  rw [hcomm, HigmanGroup.index_centerW, HigmanGroup.natCard_centerW, pow_one]; ring

/-- **Section 2.2 explicit example**: for every odd prime $p$, there exists an extremal
$d$-maximal $p$-group of order $p^4$. -/
theorem exists_isExtremalDMaximal_natCard_pow_four {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ (G : Type) (_ : Group G), IsExtremalDMaximal p G ∧ Nat.card G = p ^ 4 := by
  have : Fact p.Prime := ⟨hp⟩
  refine ⟨HigmanGroup p (exampleAltBilin p) (examplePowerMap p), inferInstance,
    isExtremalDMaximal_exampleHigmanGroup p hp2, ?_⟩
  rw [HigmanGroup.natCard_eq p (B := exampleAltBilin p) (F := examplePowerMap p)]

end ExtremalDMaximalOrderPowFour

end Papers.arxiv_2502_05821
