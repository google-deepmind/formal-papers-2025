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

public import Mathlib.GroupTheory.OrderOfElement
public import Papers.arxiv_2507_17571.PetitIsometry

import Mathlib.GroupTheory.Coset.Card

/-!
# Petit-Quotient Scaling Isometries and Cyclic Norm-Power Group Utilities

This module develops the Petit-algebra scaling isometry interface and cyclic-group coset counting
lemmas supporting Sections 4.1, 4.2, and 4.3 of Hassan Ou-azzou, Anna-Lena Horlemann, and Nuh
Aydin, *Bounds and Equivalence of Skew Polycyclic Codes over Finite Fields* (`arXiv:2507.17571v2`).

## Main declarations

- `rankWeight_schurMul_normPowerVec`, `rankDist_schurMul_normPowerVec`,
  `isPetitRankIsometry_scaleQuotEquiv`: rank-metric Schur scaling isometries over
  $\sigma$-invariant subfields $F_0 \subseteq F$.
- `IsScalePetitIso`, `isScalePetitIso_refl`, `isScalePetitIso_symm`, `isScalePetitIso_trans`,
  `IsScalePetitIso.forall_coord`, `isScalePetitIso_hamming_iff`,
  `isScalePetitIso_rank_of_invariant`: scaling Petit-algebra $d$-isometries and coordinate norm
  characterizations.
- `iterateUnitsHom`, `normPowerUnitsHom`, `trinomialNormHom`, `orderOf_pow_eq_div_gcd`,
  `orderOf_prod`, `orderOf_pi_finset`, `lcm_div_eq_div_gcd`, `iterate_frobeniusPow`,
  `cyclicProd_coset_bijective`: cyclic group order formulas and coset representative bijections.

## Source correspondence

- Section 4.0 & Sections 4.1–4.3 scaling isometry reductions (`Version_2.tex:1247-1256,
  1336-1546, 1692-1714, 1863-1971`): `IsScalePetitIso`, `isScalePetitIso_hamming_iff`,
  `isScalePetitIso_rank_of_invariant`, `trinomialNormHom`, `cyclicProd_coset_bijective`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open TauCeti.OreExtension

namespace Papers.arxiv_2507_17571

/-! ### Rank-metric Schur scaling and Petit-quotient scaling isometries -/

section ScalePetitIso

variable {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] (σ : F →ₐ[k] F)

/-- For $\alpha \in F_0^\times$ in a $\sigma$-invariant subfield $F_0 \subseteq F$,
componentwise Schur multiplication by `normPowerVec σ n α` preserves `rankWeight F₀`. -/
theorem rankWeight_schurMul_normPowerVec {F₀ : Subfield F} (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀)
    {n : ℕ} (α : F₀ˣ) (v : Fin n → F) :
    rankWeight F₀ (schurMul v (normPowerVec σ n ((α : F₀) : F))) = rankWeight F₀ v := by
  have hα0 : ((α : F₀) : F) ≠ 0 := fun h ↦ Units.ne_zero α (Subtype.ext h)
  let u : Fin n → F₀ˣ := fun i ↦
    Units.mk0
      ⟨normPower σ 0 ((α : F₀) : F) (i : ℕ),
        normPower_mem_subfield σ hσF₀ (α : F₀).2 (i : ℕ)⟩
      (fun h ↦ normPower_ne_zero σ hα0 (i : ℕ) (congrArg Subtype.val h))
  have heq : schurMul v (normPowerVec σ n ((α : F₀) : F)) =
      fun i ↦ algebraMap F₀ F (u i : F₀) * v i := by
    ext i
    change v i * normPower σ 0 ((α : F₀) : F) (i : ℕ) =
      normPower σ 0 ((α : F₀) : F) (i : ℕ) * v i
    exact mul_comm _ _
  rw [heq, rankWeight_mul_base_units]

/-- For $\alpha \in F_0^\times$ in a $\sigma$-invariant subfield $F_0 \subseteq F$,
componentwise Schur multiplication by `normPowerVec σ n α` preserves `rankDist F₀`. -/
theorem rankDist_schurMul_normPowerVec {F₀ : Subfield F} (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀)
    {n : ℕ} (α : F₀ˣ) (u v : Fin n → F) :
    rankDist F₀ (schurMul u (normPowerVec σ n ((α : F₀) : F)))
        (schurMul v (normPowerVec σ n ((α : F₀) : F))) =
      rankDist F₀ u v := by
  have hsub : schurMul u (normPowerVec σ n ((α : F₀) : F)) -
      schurMul v (normPowerVec σ n ((α : F₀) : F)) =
        schurMul (u - v) (normPowerVec σ n ((α : F₀) : F)) :=
    schurMul_sub u v (normPowerVec σ n ((α : F₀) : F))
  rw [rankDist_def, hsub, rankWeight_schurMul_normPowerVec σ hσF₀ α, ← rankDist_def]

/-- When $\alpha \in F_0^\times$ in a $\sigma$-invariant subfield $F_0 \subseteq F$ and
$\tilde{\Psi}_\alpha(f_2) = C(c) f_1$, `scaleQuotEquiv` is a rank-metric Petit-algebra isometry
over $F_0$. -/
theorem isPetitRankIsometry_scaleQuotEquiv {F₀ : Subfield F} (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀)
    {n : ℕ} {f₁ f₂ : SkewPoly σ}
    (hf₁ : IsUnit f₁.leadingCoeff) (hf₂ : IsUnit f₂.leadingCoeff)
    (hdeg : f₁.natDegree = f₂.natDegree) (α : F₀ˣ) {c : F} (hc : c ≠ 0)
    (hscale : scaleSkewPoly σ ((α : F₀) : F) f₂ = C c * f₁) :
    have hα : ((α : F₀) : F) ≠ 0 := fun h ↦ Units.ne_zero α (Subtype.ext h)
    IsPetitRankIsometry σ F₀ (n := n) hf₁ hf₂
      (scaleQuotEquiv σ hf₁ hf₂ hdeg hα hc hscale) := by
  intro hα
  refine ⟨scaleQuotEquiv_petitMul σ hf₁ hf₂ hdeg hα hc hscale, fun x y ↦ ?_⟩
  rw [quotToVec_scaleQuotEquiv, quotToVec_scaleQuotEquiv,
    rankDist_schurMul_normPowerVec σ hσF₀ α]

/-- A Petit-algebra $d$-isometry $\varphi_\alpha : R_{x^n - \vec{b}(x)} \simeq_F
R_{x^n - \vec{a}(x)}$ induced by the scaling map $f(x) \mapsto f(\alpha x)$ for
$\alpha \in F^\times$. -/
def IsScalePetitIso {n : ℕ} [NeZero n] (d : (Fin n → F) → (Fin n → F) → ℕ)
    (a b : Fin n → F) (α : Fˣ) : Prop :=
  ∃ φ : (SkewPoly σ ⧸ Ideal.span ({modulusPoly σ b} : Set (SkewPoly σ))) ≃ₗ[F]
      (SkewPoly σ ⧸ Ideal.span ({modulusPoly σ a} : Set (SkewPoly σ))),
    (∀ p : SkewPoly σ,
      φ (Submodule.Quotient.mk p) = Submodule.Quotient.mk (scaleSkewPoly σ (α : F) p)) ∧
    IsPetitIsometry σ (n := n) d
      (monic_modulusPoly σ a).isUnit_leadingCoeff
      (monic_modulusPoly σ b).isUnit_leadingCoeff φ

theorem isScalePetitIso_refl {n : ℕ} [NeZero n] (d : (Fin n → F) → (Fin n → F) → ℕ)
    (a : Fin n → F) : IsScalePetitIso σ d a a 1 :=
  ⟨LinearEquiv.refl F _, fun p ↦ by simp,
    IsPetitIsometry.refl σ d (monic_modulusPoly σ a).isUnit_leadingCoeff⟩

theorem isScalePetitIso_symm {n : ℕ} [NeZero n] {d : (Fin n → F) → (Fin n → F) → ℕ}
    {a b : Fin n → F} {α : Fˣ} (h : IsScalePetitIso σ d a b α) :
    IsScalePetitIso σ d b a α⁻¹ := by
  rcases h with ⟨φ, hφ_mk, hφ_iso⟩
  refine ⟨φ.symm, fun p ↦ φ.injective ?_, IsPetitIsometry.symm σ hφ_iso⟩
  rw [φ.apply_symm_apply, hφ_mk, scaleSkewPoly_comp_apply, Units.inv_mul,
    scaleSkewPoly_apply_one]

theorem isScalePetitIso_trans {n : ℕ} [NeZero n] {d : (Fin n → F) → (Fin n → F) → ℕ}
    {a b c : Fin n → F} {α β : Fˣ}
    (hab : IsScalePetitIso σ d a b α) (hbc : IsScalePetitIso σ d b c β) :
    IsScalePetitIso σ d a c (α * β) := by
  rcases hab with ⟨φ₁, hφ₁_mk, hφ₁_iso⟩
  rcases hbc with ⟨φ₂, hφ₂_mk, hφ₂_iso⟩
  refine ⟨φ₂.trans φ₁, fun p ↦ ?_, IsPetitIsometry.trans σ hφ₁_iso hφ₂_iso⟩
  simp [hφ₂_mk, hφ₁_mk, scaleSkewPoly_comp_apply, mul_comm]

/-- Any scaling Petit-algebra morphism $R_{\vec{b}} \to_F R_{\vec{a}}$ induced by $f(x) \mapsto
f(\alpha x)$ forces $\tilde{\Psi}_\alpha(x^n - \vec{b}(x)) = C(N_n^\sigma(\alpha))(x^n -
\vec{a}(x))$, and hence $a_i N_{n-i}^\sigma(\sigma^i(\alpha)) = b_i$ for every $i < n$. -/
theorem IsScalePetitIso.forall_coord {n : ℕ} [NeZero n]
    {d : (Fin n → F) → (Fin n → F) → ℕ} {a b : Fin n → F} {α : Fˣ}
    (h : IsScalePetitIso σ d a b α) :
    ∀ i : Fin n, a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] (α : F)) (n - (i : ℕ)) = b i := by
  rcases h with ⟨φ, hφ_mk, -⟩
  have hzero : Submodule.Quotient.mk (modulusPoly σ b) =
      (0 : SkewPoly σ ⧸ Ideal.span ({modulusPoly σ b} : Set (SkewPoly σ))) :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Ideal.mem_span_singleton_self _)
  have hmk0 : (Submodule.Quotient.mk (scaleSkewPoly σ (α : F) (modulusPoly σ b)) :
      SkewPoly σ ⧸ Ideal.span ({modulusPoly σ a} : Set (SkewPoly σ))) = 0 := by
    rw [← hφ_mk, hzero, map_zero]
  have hmem : scaleSkewPoly σ (α : F) (modulusPoly σ b) ∈
      Ideal.span ({modulusPoly σ a} : Set (SkewPoly σ)) :=
    (Submodule.Quotient.mk_eq_zero _).mp hmk0
  obtain ⟨q, hq⟩ :=
    (rightDvd_iff_mem_span (σ := σ) (δ := 0) (d := modulusPoly σ a)).mpr hmem
  have hα0 : (α : F) ≠ 0 := Units.ne_zero α
  have hdeg_lhs : (scaleSkewPoly σ (α : F) (modulusPoly σ b)).natDegree = n := by
    rw [natDegree_scaleSkewPoly_of_ne_zero σ hα0, natDegree_modulusPoly]
  have hne0 : scaleSkewPoly σ (α : F) (modulusPoly σ b) ≠ 0 :=
    (scaleSkewPoly_eq_zero_iff σ hα0).not.mpr (modulusPoly_ne_zero σ b)
  have hq0 : q ≠ 0 := left_ne_zero_of_mul (hq ▸ hne0)
  have hq_deg : q.natDegree = 0 := by
    have hm := (monic_modulusPoly σ a).natDegree_mul hq0
    rw [← hq, hdeg_lhs, natDegree_modulusPoly] at hm
    omega
  have hlc_lhs : (scaleSkewPoly σ (α : F) (modulusPoly σ b)).leadingCoeff =
      normPower σ 0 (α : F) n := by
    rw [leadingCoeff_def, hdeg_lhs, coeff_scaleSkewPoly, coeff_modulusPoly_self, one_mul]
  have hq_lc : q.leadingCoeff = normPower σ 0 (α : F) n := by
    have hm := (monic_modulusPoly σ a).leadingCoeff_mul q
    rw [← hq, hlc_lhs] at hm
    exact hm.symm
  have hq_eq : q = C (normPower σ 0 (α : F) n) := by
    have hcoeff : q = C (coeff q 0) := eq_C_coeff_zero_of_natDegree_eq_zero hq_deg
    have hlc0 : coeff q 0 = q.leadingCoeff := by rw [leadingCoeff_def, hq_deg]
    rw [hcoeff, hlc0, hq_lc]
  rw [hq_eq] at hq
  exact (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ hα0 a b).mp hq

/-- Characterization of `IsScalePetitIso` for the Hamming distance (valid for all $n \ge 1$). -/
theorem isScalePetitIso_hamming_iff [DecidableEq F] {n : ℕ} [NeZero n]
    (a b : Fin n → F) (α : Fˣ) :
    IsScalePetitIso σ hammingDistance a b α ↔
      ∀ i : Fin n, a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] (α : F)) (n - (i : ℕ)) = b i := by
  refine ⟨fun h ↦ h.forall_coord, fun hcoord ↦ ?_⟩
  have hα0 : (α : F) ≠ 0 := Units.ne_zero α
  have hscale := (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ hα0 a b).mpr hcoord
  have hdeg : (modulusPoly σ a).natDegree = (modulusPoly σ b).natDegree := by
    rw [natDegree_modulusPoly, natDegree_modulusPoly]
  have hf₁ := (monic_modulusPoly σ a).isUnit_leadingCoeff
  have hf₂ := (monic_modulusPoly σ b).isUnit_leadingCoeff
  have hc0 : normPower σ 0 (α : F) n ≠ 0 := normPower_ne_zero σ hα0 n
  refine ⟨scaleQuotEquiv σ hf₁ hf₂ hdeg hα0 hc0 hscale,
    fun p ↦ scaleQuotEquiv_mk σ hf₁ hf₂ hdeg hα0 hc0 hscale p,
    isPetitHammingIsometry_scaleQuotEquiv σ hf₁ hf₂ hdeg hα0 hc0 hscale⟩

/-- Characterization of `IsScalePetitIso` for the rank distance over a $\sigma$-invariant
subfield $F_0 \subseteq F$. -/
theorem isScalePetitIso_rank_of_invariant {F₀ : Subfield F} (hσF₀ : ∀ x ∈ F₀, σ x ∈ F₀)
    {n : ℕ} [NeZero n] (a b : Fin n → F) (α : F₀ˣ) :
    IsScalePetitIso σ (rankDist F₀) a b (Units.map F₀.subtype.toMonoidHom α) ↔
      ∀ i : Fin n, a i * normPower σ 0 ((σ : F → F)^[(i : ℕ)] ((α : F₀) : F)) (n - (i : ℕ)) =
        b i := by
  refine ⟨fun h ↦ h.forall_coord, fun hcoord ↦ ?_⟩
  have hα0 : ((α : F₀) : F) ≠ 0 := fun h0 ↦ Units.ne_zero α (Subtype.ext h0)
  have hscale := (scaleSkewPoly_modulusPoly_eq_C_mul_iff σ hα0 a b).mpr hcoord
  have hdeg : (modulusPoly σ a).natDegree = (modulusPoly σ b).natDegree := by
    rw [natDegree_modulusPoly, natDegree_modulusPoly]
  have hf₁ := (monic_modulusPoly σ a).isUnit_leadingCoeff
  have hf₂ := (monic_modulusPoly σ b).isUnit_leadingCoeff
  have hc0 : normPower σ 0 ((α : F₀) : F) n ≠ 0 := normPower_ne_zero σ hα0 n
  refine ⟨scaleQuotEquiv σ hf₁ hf₂ hdeg hα0 hc0 hscale,
    fun p ↦ scaleQuotEquiv_mk σ hf₁ hf₂ hdeg hα0 hc0 hscale p,
    isPetitRankIsometry_scaleQuotEquiv σ hσF₀ hf₁ hf₂ hdeg α hc0 hscale⟩

end ScalePetitIso

/-! ### Group-order, norm-power homomorphisms, and cyclic coset bijection -/

section GroupOrderUtilities

variable {k F : Type*} [CommSemiring k] [Field F] [Algebra k F] (σ : F →ₐ[k] F)

/-- Over a finite-characteristic Frobenius-power endomorphism $\sigma(a) = a^{p^r}$, every subfield
$F_0 \subseteq F$ is automatically invariant under $\sigma$. -/
theorem forall_mem_subfield_of_frobeniusPow {p r : ℕ} (hσ : ∀ a : F, σ a = a ^ (p ^ r))
    (F₀ : Subfield F) : ∀ x ∈ F₀, σ x ∈ F₀ := fun x hx ↦ by
  rw [hσ x]; exact pow_mem hx _

/-- Action of $\sigma^j$ on the unit group $F^\times$. -/
def iterateUnitsHom (j : ℕ) : Fˣ →* Fˣ where
  toFun α :=
    { val := (σ : F → F)^[j] (α : F)
      inv := (σ : F → F)^[j] ((α⁻¹ : Fˣ) : F)
      val_inv := by rw [← iterate_map_mul, Units.mul_inv, iterate_map_one]
      inv_val := by rw [← iterate_map_mul, Units.inv_mul, iterate_map_one] }
  map_one' := Units.ext (iterate_map_one σ j)
  map_mul' α β := Units.ext (iterate_map_mul σ j (α : F) (β : F))

@[simp, grind =]
theorem coe_iterateUnitsHom (j : ℕ) (α : Fˣ) :
    (iterateUnitsHom σ j α : F) = (σ : F → F)^[j] (α : F) := rfl

/-- The unit $N_m^\sigma(\sigma^j(\alpha)) \in F^\times$ for $\alpha \in F^\times$, packaged as a
multiplicative group homomorphism $F^\times \to^* F^\times$. -/
def normPowerUnitsHom (m j : ℕ) : Fˣ →* Fˣ where
  toFun α :=
    { val := normPower σ 0 ((σ : F → F)^[j] (α : F)) m
      inv := normPower σ 0 ((σ : F → F)^[j] ((α⁻¹ : Fˣ) : F)) m
      val_inv := by
        rw [← normPower_mul, ← iterate_map_mul, Units.mul_inv, iterate_map_one, normPower_one_arg]
      inv_val := by
        rw [← normPower_mul, ← iterate_map_mul, Units.inv_mul, iterate_map_one, normPower_one_arg] }
  map_one' := Units.ext (by simp [iterate_map_one, normPower_one_arg])
  map_mul' α β := Units.ext (by simp [iterate_map_mul, normPower_mul])

@[simp, grind =]
theorem coe_normPowerUnitsHom (m j : ℕ) (α : Fˣ) :
    (normPowerUnitsHom σ m j α : F) = normPower σ 0 ((σ : F → F)^[j] (α : F)) m := rfl

/-- The group homomorphism
$\alpha \mapsto (N_n^\sigma(\alpha), N_{n-\ell}^\sigma(\sigma^\ell(\alpha)))$
from $F^\times$ to $F^\times \times F^\times$. -/
def trinomialNormHom (n ℓ : ℕ) : Fˣ →* Fˣ × Fˣ :=
  MonoidHom.prod (normPowerUnitsHom σ n 0) (normPowerUnitsHom σ (n - ℓ) ℓ)

@[simp, grind =]
theorem trinomialNormHom_fst (n ℓ : ℕ) (α : Fˣ) :
    ((trinomialNormHom σ n ℓ α).1 : F) = normPower σ 0 (α : F) n := rfl

@[simp, grind =]
theorem trinomialNormHom_snd (n ℓ : ℕ) (α : Fˣ) :
    ((trinomialNormHom σ n ℓ α).2 : F) =
      normPower σ 0 ((σ : F → F)^[ℓ] (α : F)) (n - ℓ) := rfl

/-- Order of a power $\xi^a$ in a group when $\mathrm{orderOf}(\xi) > 0$. -/
theorem orderOf_pow_eq_div_gcd {G : Type*} [Group G] (ξ : G) (hξ : 0 < orderOf ξ) (a : ℕ) :
    orderOf (ξ ^ a) = orderOf ξ / Nat.gcd a (orderOf ξ) := by
  by_cases ha : a = 0
  · subst ha; simp [Nat.div_self hξ]
  · rw [orderOf_pow' ξ ha]
    congr 1
    exact Nat.gcd_comm _ _

/-- Order of a pair $(g_1, g_2)$ in a product group $G_1 \times G_2$. -/
theorem orderOf_prod {G₁ G₂ : Type*} [Group G₁] [Group G₂] (g₁ : G₁) (g₂ : G₂) :
    orderOf (g₁, g₂) = Nat.lcm (orderOf g₁) (orderOf g₂) := by
  refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd ?_ ?_)
  · rw [orderOf_dvd_iff_pow_eq_one, Prod.ext_iff, Prod.pow_fst, Prod.pow_snd, Prod.fst_one,
      Prod.snd_one, ← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one]
    exact ⟨Nat.dvd_lcm_left _ _, Nat.dvd_lcm_right _ _⟩
  · rw [orderOf_dvd_iff_pow_eq_one]
    exact congrArg Prod.fst (pow_orderOf_eq_one (g₁, g₂))
  · rw [orderOf_dvd_iff_pow_eq_one]
    exact congrArg Prod.snd (pow_orderOf_eq_one (g₁, g₂))

/-- Order of a tuple `f : ι → G` in a finite product group equals the `Finset.lcm` of component
orders. -/
theorem orderOf_pi_finset {ι G : Type*} [Group G] [Fintype ι] (f : ι → G) :
    orderOf f = Finset.univ.lcm (fun i ↦ orderOf (f i)) := by
  refine Nat.dvd_antisymm ?_ (Finset.lcm_dvd fun i _ ↦ ?_)
  · rw [orderOf_dvd_iff_pow_eq_one]
    ext i
    rw [Pi.pow_apply, Pi.one_apply, ← orderOf_dvd_iff_pow_eq_one]
    exact Finset.dvd_lcm (Finset.mem_univ i)
  · rw [orderOf_dvd_iff_pow_eq_one]
    exact congrFun (pow_orderOf_eq_one f) i

/-- Dividing two natural numbers with positive greatest common divisor by their greatest common
divisor yields coprime quotients. -/
theorem coprime_div_gcd_div_gcd {a b : ℕ} (h : 0 < Nat.gcd a b) :
    Nat.Coprime (a / Nat.gcd a b) (b / Nat.gcd a b) := by
  rw [Nat.Coprime]
  apply Nat.eq_of_mul_eq_mul_right h
  rw [← Nat.gcd_mul_right, Nat.div_mul_cancel (Nat.gcd_dvd_left a b),
    Nat.div_mul_cancel (Nat.gcd_dvd_right a b), one_mul]

private theorem div_mul_div_cancel_of_dvd {M d g : ℕ} (hd : d ∣ M) (hg : g ∣ d) :
    (M / d) * (d / g) = M / g := by
  by_cases hg0 : g = 0
  · subst hg0; simp
  · apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hg0)
    rw [mul_assoc, Nat.div_mul_cancel hg, Nat.div_mul_cancel hd,
      Nat.div_mul_cancel (dvd_trans hg hd)]

/-- For any $M$ and divisors $d_1 \mid M$, $d_2 \mid M$,
$\mathrm{lcm}(M / d_1, M / d_2) = M / \gcd(d_1, d_2)$. -/
theorem lcm_div_eq_div_gcd {M d₁ d₂ : ℕ} (hd₁ : d₁ ∣ M) (hd₂ : d₂ ∣ M) :
    Nat.lcm (M / d₁) (M / d₂) = M / Nat.gcd d₁ d₂ := by
  by_cases hM : M = 0
  · subst hM; simp
  · have hd1_pos : 0 < d₁ := Nat.pos_of_ne_zero fun h ↦ hM (by simpa [h] using hd₁)
    have hgcd_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ hd1_pos
    refine Nat.dvd_antisymm ?_ ?_
    · refine Nat.lcm_dvd (Nat.div_dvd_div_left hd₁ (Nat.gcd_dvd_left d₁ d₂))
        (Nat.div_dvd_div_left hd₂ (Nat.gcd_dvd_right d₁ d₂))
    · have h1 : (M / Nat.gcd d₁ d₂) ∣ Nat.lcm (M / d₁) (M / d₂) * (d₁ / Nat.gcd d₁ d₂) := by
        have heq := div_mul_div_cancel_of_dvd hd₁ (Nat.gcd_dvd_left d₁ d₂)
        exact ⟨Nat.lcm (M / d₁) (M / d₂) / (M / d₁), by
          calc
            Nat.lcm (M / d₁) (M / d₂) * (d₁ / Nat.gcd d₁ d₂) =
                (M / d₁) * (Nat.lcm (M / d₁) (M / d₂) / (M / d₁)) * (d₁ / Nat.gcd d₁ d₂) := by
              rw [Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)]
            _ = (M / Nat.gcd d₁ d₂) * (Nat.lcm (M / d₁) (M / d₂) / (M / d₁)) := by
              rw [← heq]; ring⟩
      have h2 : (M / Nat.gcd d₁ d₂) ∣ Nat.lcm (M / d₁) (M / d₂) * (d₂ / Nat.gcd d₁ d₂) := by
        have heq := div_mul_div_cancel_of_dvd hd₂ (Nat.gcd_dvd_right d₁ d₂)
        exact ⟨Nat.lcm (M / d₁) (M / d₂) / (M / d₂), by
          calc
            Nat.lcm (M / d₁) (M / d₂) * (d₂ / Nat.gcd d₁ d₂) =
                (M / d₂) * (Nat.lcm (M / d₁) (M / d₂) / (M / d₂)) * (d₂ / Nat.gcd d₁ d₂) := by
              rw [Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)]
            _ = (M / Nat.gcd d₁ d₂) * (Nat.lcm (M / d₁) (M / d₂) / (M / d₂)) := by
              rw [← heq]; ring⟩
      have hcop : Nat.Coprime (d₁ / Nat.gcd d₁ d₂) (d₂ / Nat.gcd d₁ d₂) :=
        coprime_div_gcd_div_gcd hgcd_pos
      have hdvd_gcd := Nat.dvd_gcd h1 h2
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hdvd_gcd
      exact hdvd_gcd

/-- Iterated Frobenius-power endomorphism: if $\sigma(a) = a^{p^r}$ for all $a \in F$, then
$\sigma^j(a) = a^{p^{r j}}$. -/
theorem iterate_frobeniusPow {p r : ℕ} (hσ : ∀ a : F, σ a = a ^ (p ^ r)) (a : F) (j : ℕ) :
    (σ : F → F)^[j] a = a ^ (p ^ (r * j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, hσ, ← pow_mul, ← pow_add, Nat.mul_succ]

/-- General coset representative bijection for cyclic subgroups of $F^\times \times F^\times$
generated by $(\xi^{A_0}, \xi^{A_\ell})$ when $\mathrm{orderOf}(\xi) = M > 0$:
setting $d_0 = \gcd(A_0, M)$, $d_\ell = \gcd(A_\ell, M)$, and $d = \gcd(M / d_0, M / d_\ell)$,
the map $(i, j, h) \mapsto \mathrm{QuotientGroup.mk}\ (\xi^{i + h A_0}, \xi^j)$ from
$\mathrm{Fin}\ d_0 \times \mathrm{Fin}\ d_\ell \times \mathrm{Fin}\ d$ to
$(F^\times \times F^\times) \⧸ \langle (\xi^{A_0}, \xi^{A_\ell}) \rangle$ is a bijection. -/
theorem cyclicProd_coset_bijective [Fintype Fˣ] {M : ℕ} (hcard : Fintype.card Fˣ = M)
    (hM : 0 < M) {ξ : Fˣ} (horder : orderOf ξ = M) (A₀ Aℓ : ℕ) :
    let d₀ := Nat.gcd A₀ M
    let dℓ := Nat.gcd Aℓ M
    let d := Nat.gcd (M / d₀) (M / dℓ)
    let H := Subgroup.zpowers ((ξ ^ A₀, ξ ^ Aℓ) : Fˣ × Fˣ)
    Function.Bijective
      (fun ijh : Fin d₀ × Fin dℓ × Fin d ↦
        (QuotientGroup.mk ((ξ ^ ((ijh.1 : ℕ) + (ijh.2.2 : ℕ) * A₀),
          ξ ^ (ijh.2.1 : ℕ)) : Fˣ × Fˣ) : (Fˣ × Fˣ) ⧸ H)) := by
  intro d₀ dℓ d H
  classical
  let _ : Fintype ((Fˣ × Fˣ) ⧸ H) := Fintype.ofFinite _
  have hd0 : d₀ ∣ M := Nat.gcd_dvd_right A₀ M
  have hdℓ : dℓ ∣ M := Nat.gcd_dvd_right Aℓ M
  have hordH : Nat.card H = M / Nat.gcd d₀ dℓ := by
    rw [Nat.card_zpowers, orderOf_prod, orderOf_pow_eq_div_gcd ξ (horder ▸ hM),
      orderOf_pow_eq_div_gcd ξ (horder ▸ hM), horder, lcm_div_eq_div_gcd hd0 hdℓ]
  have hcard_dom : Fintype.card (Fin d₀ × Fin dℓ × Fin d) =
      Fintype.card ((Fˣ × Fˣ) ⧸ H) := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      ← Nat.card_eq_fintype_card]
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
    rw [Nat.card_prod, Nat.card_eq_fintype_card, hcard, hordH] at hlag
    have hgcd_dvd : Nat.gcd d₀ dℓ ∣ M := dvd_trans (Nat.gcd_dvd_left d₀ dℓ) hd0
    have hdiv_pos : 0 < M / Nat.gcd d₀ dℓ :=
      Nat.div_pos (Nat.le_of_dvd hM hgcd_dvd)
        (Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_right _ hM))
    have hd_mul : d * (M / Nat.gcd d₀ dℓ) = (M / d₀) * (M / dℓ) := by
      rw [← lcm_div_eq_div_gcd hd0 hdℓ, Nat.gcd_mul_lcm]
    apply Nat.eq_of_mul_eq_mul_right hdiv_pos
    rw [← hlag]
    calc
      d₀ * (dℓ * d) * (M / Nat.gcd d₀ dℓ) = d₀ * dℓ * (d * (M / Nat.gcd d₀ dℓ)) := by ring
      _ = d₀ * dℓ * ((M / d₀) * (M / dℓ)) := by rw [hd_mul]
      _ = (M / d₀ * d₀) * (M / dℓ * dℓ) := by ring
      _ = M * M := by rw [Nat.div_mul_cancel hd0, Nat.div_mul_cancel hdℓ]
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, hcard_dom⟩
  rintro ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩, ⟨h₁, hh₁⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩, ⟨h₂, hh₂⟩⟩ heq
  rw [QuotientGroup.eq] at heq
  rcases Subgroup.mem_zpowers_iff.mp heq with ⟨k, hk⟩
  have hk' : ((ξ ^ A₀, ξ ^ Aℓ) : Fˣ × Fˣ) ^ k =
      ((ξ ^ (i₁ + h₁ * A₀))⁻¹ * ξ ^ (i₂ + h₂ * A₀), (ξ ^ j₁)⁻¹ * ξ ^ j₂) := hk
  rw [Prod.pow_def] at hk'
  have hk1 : (ξ ^ A₀) ^ k = (ξ ^ (i₁ + h₁ * A₀))⁻¹ * ξ ^ (i₂ + h₂ * A₀) :=
    congrArg Prod.fst hk'
  have hk2 : (ξ ^ Aℓ) ^ k = (ξ ^ j₁)⁻¹ * ξ ^ j₂ := congrArg Prod.snd hk'
  have hj_eq : j₁ = j₂ := by
    have hz : ξ ^ ((Aℓ : ℤ) * k + (j₁ : ℤ)) = ξ ^ (j₂ : ℤ) := by
      rw [zpow_add, zpow_mul, zpow_natCast, hk2, zpow_natCast, zpow_natCast,
        mul_right_comm, inv_mul_cancel, one_mul]
    have hmod := zpow_eq_zpow_iff_modEq.mp hz
    rw [horder] at hmod
    have hdℓ_dvd : (dℓ : ℤ) ∣ (j₂ : ℤ) - (j₁ : ℤ) := by
      obtain ⟨t, ht⟩ := hmod.symm.dvd
      have h1 : (dℓ : ℤ) ∣ (M : ℤ) * t :=
        dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hdℓ) t
      have h2 : (dℓ : ℤ) ∣ (Aℓ : ℤ) * k :=
        dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left Aℓ M)) k
      have hsub : (j₂ : ℤ) - (j₁ : ℤ) = (Aℓ : ℤ) * k - (M : ℤ) * t := by omega
      rw [hsub]
      exact dvd_sub h2 h1
    rcases hdℓ_dvd with ⟨u, hu⟩
    have hu0 : u = 0 := by nlinarith
    subst hu0
    rw [mul_zero] at hu
    omega
  subst hj_eq
  rw [inv_mul_cancel] at hk2
  have hk_dvd : ((M / dℓ : ℕ) : ℤ) ∣ k := by
    have hz : ξ ^ (Aℓ * k.natAbs) = 1 := by
      have h2 : (ξ ^ Aℓ) ^ k.natAbs = 1 := by
        rw [← zpow_natCast]
        rcases Int.natAbs_eq k with h | h
        · rw [← h]; exact hk2
        · rw [h, zpow_neg, inv_eq_one] at hk2; exact hk2
      rwa [← pow_mul] at h2
    have hord_dvd := orderOf_dvd_of_pow_eq_one hz
    rw [horder] at hord_dvd
    have hdiv_dvd : (M / dℓ) ∣ (Aℓ / dℓ) * k.natAbs := by
      refine Nat.dvd_of_mul_dvd_mul_right (Nat.gcd_pos_of_pos_right Aℓ hM) ?_
      rw [Nat.div_mul_cancel hdℓ, mul_right_comm, Nat.div_mul_cancel (Nat.gcd_dvd_left Aℓ M)]
      exact hord_dvd
    have hcop : Nat.Coprime (M / dℓ) (Aℓ / dℓ) :=
      (coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right Aℓ hM)).symm
    exact Int.natCast_dvd.mpr (hcop.dvd_of_dvd_mul_left hdiv_dvd)
  have hi_mod : ((i₁ + h₁ * A₀ : ℕ) : ℤ) + (A₀ : ℤ) * k ≡
      ((i₂ + h₂ * A₀ : ℕ) : ℤ) [ZMOD (M : ℤ)] := by
    have hz : ξ ^ ((A₀ : ℤ) * k + ((i₁ + h₁ * A₀ : ℕ) : ℤ)) =
        ξ ^ ((i₂ + h₂ * A₀ : ℕ) : ℤ) := by
      rw [zpow_add, zpow_mul, zpow_natCast, hk1, zpow_natCast, zpow_natCast,
        mul_right_comm, inv_mul_cancel, one_mul]
    rw [← horder, ← zpow_eq_zpow_iff_modEq, add_comm]
    exact hz
  obtain ⟨t, ht⟩ := hi_mod.symm.dvd
  have hi_eq : i₁ = i₂ := by
    have hd0_dvd : (d₀ : ℤ) ∣ (i₂ : ℤ) - (i₁ : ℤ) := by
      have h1 : (d₀ : ℤ) ∣ (M : ℤ) * t :=
        dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd0) t
      have h2 : (d₀ : ℤ) ∣ (A₀ : ℤ) * (k + (h₁ : ℤ) - (h₂ : ℤ)) :=
        dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left A₀ M)) _
      have hsub : (i₂ : ℤ) - (i₁ : ℤ) =
          (A₀ : ℤ) * (k + (h₁ : ℤ) - (h₂ : ℤ)) - (M : ℤ) * t := by
        push_cast at ht; linarith
      rw [hsub]
      exact dvd_sub h2 h1
    rcases hd0_dvd with ⟨u, hu⟩
    have hu0 : u = 0 := by nlinarith
    subst hu0
    rw [mul_zero] at hu
    omega
  subst hi_eq
  have hh_eq : h₁ = h₂ := by
    have hA0_eq : (A₀ : ℤ) * ((h₁ : ℤ) - (h₂ : ℤ) + k) = (M : ℤ) * t := by
      push_cast at ht; linarith
    have hd0_pos : (0 : ℤ) < (d₀ : ℤ) := by
      exact_mod_cast Nat.gcd_pos_of_pos_right A₀ hM
    have hdiv_eq : ((A₀ / d₀ : ℕ) : ℤ) * ((h₁ : ℤ) - (h₂ : ℤ) + k) =
        ((M / d₀ : ℕ) : ℤ) * t := by
      apply mul_left_cancel₀ (ne_of_gt hd0_pos)
      have hL : (d₀ : ℤ) * (((A₀ / d₀ : ℕ) : ℤ) * ((h₁ : ℤ) - (h₂ : ℤ) + k)) =
          (A₀ : ℤ) * ((h₁ : ℤ) - (h₂ : ℤ) + k) := by
        rw [← mul_assoc]
        congr 1
        exact_mod_cast Nat.mul_div_cancel' (Nat.gcd_dvd_left A₀ M)
      have hR : (d₀ : ℤ) * (((M / d₀ : ℕ) : ℤ) * t) = (M : ℤ) * t := by
        rw [← mul_assoc]
        congr 1
        exact_mod_cast Nat.mul_div_cancel' hd0
      rw [hL, hR, hA0_eq]
    have hMd0_dvd_prod : ((M / d₀ : ℕ) : ℤ) ∣
        ((A₀ / d₀ : ℕ) : ℤ) * ((h₁ : ℤ) - (h₂ : ℤ) + k) := ⟨t, hdiv_eq⟩
    have hcop0 : Nat.Coprime (M / d₀) (A₀ / d₀) :=
      (coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right A₀ hM)).symm
    have hMd0_dvd : ((M / d₀ : ℕ) : ℤ) ∣ ((h₁ : ℤ) - (h₂ : ℤ) + k) :=
      hcop0.isCoprime.dvd_of_dvd_mul_left hMd0_dvd_prod
    have hd_dvd1 : (d : ℤ) ∣ ((h₁ : ℤ) - (h₂ : ℤ) + k) :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left (M / d₀) (M / dℓ))) hMd0_dvd
    have hd_dvd2 : (d : ℤ) ∣ k :=
      dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right (M / d₀) (M / dℓ))) hk_dvd
    have hd_dvd : (d : ℤ) ∣ (h₁ : ℤ) - (h₂ : ℤ) := by simpa using dvd_sub hd_dvd1 hd_dvd2
    rcases hd_dvd with ⟨u, hu⟩
    have hu0 : u = 0 := by nlinarith
    subst hu0
    rw [mul_zero] at hu
    omega
  subst hh_eq
  rfl

end GroupOrderUtilities

end Papers.arxiv_2507_17571
