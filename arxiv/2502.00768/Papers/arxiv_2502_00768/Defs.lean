module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Vargas-Montoya, "On the Algebraic
   Independence of $E$- and $G$-Functions, I: A $p$-adic Criterion", arXiv:2502.00768,
   https://arxiv.org/abs/2502.00768. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Basic
public import PaperLib.RingTheory.LaurentSeries.AnalyticElement
public import Papers.arxiv_2502_00768.FrobeniusField
public import Papers.arxiv_2502_00768.UniformPart

import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.Topology.Algebra.Algebra
import TauCeti.NumberTheory.Padics.Complex.Basic

/-!
# Analytic-Element Carriers, Continuous Descent, Strong Frobenius, and $\mathcal{M}\mathcal{F}(K)$

Shared $p$-adic analytic-element carriers, functorial embeddings, open-disc formal power-series
intertwining, continuous $K$-linear descent $E_p \to E_K$, matrix Gauss norms, differential
$E_p$-equivalence, strong Frobenius structures, and the class $\mathcal{M}\mathcal{F}(K)$ of
normalized formal power series annihilated by maximal-order-of-multiplicity (MOM) operators.

## Main declarations

- `AmiceK`, `AmiceP`, `EK`, `Ep`, `K0Subalgebra`, `E0K`, `E0p`: $p$-adic Amice rings, Krasner
  analytic-element fields, open-disc rational subalgebras, and open-disc analytic-element
  subalgebras over $K \subseteq \mathbb{C}_p$ and $\mathbb{C}_p$.
- `ekInclusion`, `ekToEp`, `ratFuncPadicToEK`, `ratFuncRatToEK`, `e0kToPS`,
  `mem_intSubring_coeff_of_mem_K0Subalgebra`, `exists_K0Subalgebra_norm_one_congr`: isometric
  embeddings, power-series intertwining with $\delta$, $\frac{d}{dz}$, monomial expansion, and
  Cartier operators, $\mathcal{O}_K$-integrality on $K_0(z)$, and rational approximation modulo
  $\pi^m \mathcal{O}_K⟦z⟧$.
- `amiceDescend`, `amiceDescend_mem_closure_ofRatFunc`, `analyticDescend`, `mem_range_ekToEp_iff`:
  continuous $K$-linear coefficientwise descent $\mathcal{A}_p \to \mathcal{A}_K$ and
  $E_p \to E_K$ preserving analyticity and commuting with multiplication by $E_K$ and $\delta$.
- `matNorm`, `IsDifferentialEquiv`, `IsEpEquivalent`, `IsEKEquivalent`, `bmSigma`,
  `HasStrongFrobeniusPeriod`, `HasStrongFrobeniusWith`, `HasStrongFrobeniusIdPeriod`,
  `HasStrongFrobeniusId`: entrywise matrix supremum norm, differential gauge equivalence, Frobenius
  lifts $\bm{\sigma}$ on $E_K$, and strong Frobenius structures.
- `InOneAddZ`, `InOneAddZInt`, `MemMF`, `MemMFWith`, `one_add_prime_mul_X_memMF`: normalized power
  series in $1 + z K⟦z⟧$ and $1 + z \mathcal{O}_K⟦z⟧$, the class $\mathcal{M}\mathcal{F}(K)$, and
  a non-constant rational MOM witness $1 + p z \in \mathcal{M}\mathcal{F}(K)$.

## Source correspondence

`arXiv:2502.00768v3`, Section 2.1 (`AmiceK`, `AmiceP`, `EK`, `Ep`, `K0Subalgebra`, `E0K`, `E0p`),
Remark 2.1 (`ekInclusion`, `ekToEp`, `ratFuncPadicToEK`, `ratFuncRatToEK`, `e0kToPS`),
Section 2.2 (`IsEpEquivalent`, `bmSigma`, `HasStrongFrobeniusPeriod`,
`HasStrongFrobeniusIdPeriod`), Definition 2.2 (`MemMF`, `MemMFWith`), Remark 6.6
(`mem_intSubring_coeff_of_mem_K0Subalgebra`), Remark 6.7 (`ekToEp_mem_E0p_iff`,
`mem_range_ekToEp_iff`, `mem_range_e0kToPS_iff_psToAmiceP_mem_Ep`), and Proposition 6.5
(`exists_K0Subalgebra_norm_one_congr`, `analyticDescend`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2502_00768

open Filter LaurentSeries
open scoped Topology IntermediateField Polynomial PowerSeries Matrix nonZeroDivisors

/-! ### 1. Analytic-element carriers, embeddings, and open-disc power series -/

/-- The Amice ring $\mathcal{A}_K$ over an intermediate field $K \subseteq \mathbb{C}_p$. -/
abbrev AmiceK (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p]) : Type := AmiceRing K

/-- The Amice ring $\mathcal{A}_p = \mathcal{A}_{\mathbb{C}_p}$ over $\mathbb{C}_p$. -/
abbrev AmiceP (p : ℕ) [Fact p.Prime] : Type := AmiceRing ℂ_[p]

/-- The field $E_K$ of Krasner analytic elements over a complete subextension
$K \subseteq \mathbb{C}_p$. -/
abbrev EK (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] : Type :=
  AnalyticElement K

/-- The field $E_p = E_{\mathbb{C}_p}$ of Krasner analytic elements over $\mathbb{C}_p$. -/
abbrev Ep (p : ℕ) [Fact p.Prime] : Type := AnalyticElement ℂ_[p]

/-- The $K$-subalgebra $K_0(z) \subseteq K(z)$ of rational functions regular on the open unit disc
$D_0 = \{x \in \mathbb{C}_p \mid \Vert x \Vert < 1\}$. -/
noncomputable abbrev K0Subalgebra (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p]) :
    Subalgebra K (RatFunc K) :=
  RatFunc.isRegularOnOpenUnitDiscSubalgebra K ℂ_[p]

/-- The $K$-subalgebra $E_{0, K} \subseteq E_K$ of analytic elements on the open unit disc $D_0$. -/
noncomputable abbrev E0K (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] : Subalgebra K (EK p K) :=
  DiscAnalyticElement K ℂ_[p]

/-- The $\mathbb{C}_p$-subalgebra $E_{0, p} \subseteq E_p$ of open-disc analytic elements over
$\mathbb{C}_p$. -/
noncomputable abbrev E0p (p : ℕ) [Fact p.Prime] : Subalgebra ℂ_[p] (Ep p) :=
  DiscAnalyticElement ℂ_[p] ℂ_[p]

section Embeddings

variable (p : ℕ) [Fact p.Prime]

private lemma norm_inclusion_eq {K K' : IntermediateField ℚ_[p] ℂ_[p]} (h : K ≤ K') (x : K) :
    ‖(IntermediateField.inclusion h).toRingHom x‖ = ‖x‖ := by
  change ‖IntermediateField.inclusion h x‖ = ‖x‖
  rw [← norm_coe_padicComplex p K', ← norm_coe_padicComplex p K]; rfl

private lemma norm_algebraMap_padicComplex (K : IntermediateField ℚ_[p] ℂ_[p]) (x : K) :
    ‖algebraMap K ℂ_[p] x‖ = ‖x‖ := norm_coe_padicComplex p K x

/-- Isometric ring embedding $E_K \hookrightarrow E_{K'}$ induced by $K \le K'$. -/
noncomputable def ekInclusion {K K' : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] [CompleteSpace K'] (h : K ≤ K') : EK p K →+* EK p K' :=
  AnalyticElement.map (IntermediateField.inclusion h).toRingHom (norm_inclusion_eq p h)

theorem toAmice_ekInclusion {K K' : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] [CompleteSpace K'] (h : K ≤ K') (f : EK p K) :
    AnalyticElement.toAmice (ekInclusion p h f) =
      AmiceRing.map (IntermediateField.inclusion h).toRingHom
        (fun x ↦ (norm_coe_padicComplex p K' (IntermediateField.inclusion h x)).symm.trans
          (norm_coe_padicComplex p K x))
        (AnalyticElement.toAmice f) := by rfl

@[simp] theorem coeff_val_ekInclusion {K K' : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] [CompleteSpace K'] (h : K ≤ K') (f : EK p K) (n : ℤ) :
    (ekInclusion p h f).val.coeff n = IntermediateField.inclusion h (f.val.coeff n) := by rfl
@[simp] theorem norm_ekInclusion {K K' : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] [CompleteSpace K'] (h : K ≤ K') (f : EK p K) :
    ‖ekInclusion p h f‖ = ‖f‖ := by
  exact AmiceRing.norm_map (IntermediateField.inclusion h).toRingHom (norm_inclusion_eq p h) f.val

/-- `ekInclusion p h` is an isometry with respect to the Gauss norm. -/
theorem isometry_ekInclusion {K K' : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] [CompleteSpace K'] (h : K ≤ K') : Isometry (ekInclusion p h) :=
  Isometry.of_dist_eq fun f g ↦ by rw [dist_eq_norm, dist_eq_norm, ← map_sub, norm_ekInclusion]

/-- `ekInclusion p h` is injective. -/
theorem ekInclusion_injective {K K' : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] [CompleteSpace K'] (h : K ≤ K') : Function.Injective (ekInclusion p h) :=
  (isometry_ekInclusion p h).injective
@[simp] theorem ekInclusion_refl (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (f : EK p K) : ekInclusion p (le_refl K) f = f :=
  AnalyticElement.ext <| AmiceRing.ext fun _ ↦ rfl

/-- Functoriality of `ekInclusion` under composition $K \le K' \le K''$. -/
theorem ekInclusion_trans {K K' K'' : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] [CompleteSpace K'] [CompleteSpace K''] (h₁ : K ≤ K') (h₂ : K' ≤ K'')
    (f : EK p K) :
    ekInclusion p h₂ (ekInclusion p h₁ f) = ekInclusion p (h₁.trans h₂) f :=
  AnalyticElement.ext <| AmiceRing.ext fun _ ↦ rfl

/-- Isometric canonical ring embedding $E_K \hookrightarrow E_p$ induced by $K \subseteq
\mathbb{C}_p$. -/
noncomputable def ekToEp (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] :
    EK p K →+* Ep p :=
  AnalyticElement.map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex p K)

theorem toAmice_ekToEp (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (f : EK p K) :
    AnalyticElement.toAmice (ekToEp p K f) =
      AmiceRing.map (algebraMap K ℂ_[p]) (fun x ↦ norm_coe_padicComplex p K x)
        (AnalyticElement.toAmice f) := by rfl
@[simp] theorem coeff_val_ekToEp (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (f : EK p K) (n : ℤ) :
    (ekToEp p K f).val.coeff n = (f.val.coeff n : ℂ_[p]) := by rfl
@[simp] theorem norm_ekToEp (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (f : EK p K) :
    ‖ekToEp p K f‖ = ‖f‖ :=
  AnalyticElement.norm_map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex p K) f

/-- `ekToEp p K` is an isometry for the Gauss norm. -/
theorem isometry_ekToEp (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] :
    Isometry (ekToEp p K) :=
  AnalyticElement.isometry_map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex p K)

/-- `ekToEp p K` is injective. -/
theorem ekToEp_injective (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] :
    Function.Injective (ekToEp p K) := (isometry_ekToEp p K).injective

@[simp] theorem ekToEp_algebraMap (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (c : K) :
    ekToEp p K (algebraMap K (EK p K) c) = algebraMap ℂ_[p] (Ep p) (c : ℂ_[p]) :=
  AnalyticElement.ext <| AmiceRing.ext fun n ↦ by
    rw [coeff_val_ekToEp]
    change algebraMap K ℂ_[p] ((algebraMap K (AmiceK p K) c).coeff n) =
      (algebraMap ℂ_[p] (AmiceP p) (c : ℂ_[p])).coeff n
    rw [AmiceRing.coeff_algebraMap, AmiceRing.coeff_algebraMap]; split_ifs <;> simp

@[simp] theorem ekToEp_ekInclusion {K K' : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] [CompleteSpace K'] (h : K ≤ K') (f : EK p K) :
    ekToEp p K' (ekInclusion p h f) = ekToEp p K f :=
  AnalyticElement.ext <| AmiceRing.ext fun _ ↦ rfl

@[simp] theorem ekToEp_eulerDeriv (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (f : EK p K) :
    ekToEp p K (AnalyticElement.eulerDeriv f) = AnalyticElement.eulerDeriv (ekToEp p K f) :=
  AnalyticElement.ext <| AmiceRing.ext fun n ↦ by
    rw [coeff_val_ekToEp]
    change (↑((AmiceRing.eulerDeriv f.val).coeff n) : ℂ_[p]) =
      (AmiceRing.eulerDeriv (ekToEp p K f).val).coeff n
    simp [AmiceRing.coeff_eulerDeriv]

@[simp] theorem ekToEp_deriv (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (f : EK p K) :
    ekToEp p K (AnalyticElement.deriv f) = AnalyticElement.deriv (ekToEp p K f) :=
  AnalyticElement.ext <| AmiceRing.ext fun n ↦ by
    rw [coeff_val_ekToEp]
    change (↑((AmiceRing.deriv f.val).coeff n) : ℂ_[p]) =
      (AmiceRing.deriv (ekToEp p K f).val).coeff n
    simp [AmiceRing.coeff_deriv]

@[simp] theorem ekToEp_expand (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (m : ℕ) (hm : m ≠ 0) (f : EK p K) :
    ekToEp p K (AnalyticElement.expand m hm f) = AnalyticElement.expand m hm (ekToEp p K f) :=
  AnalyticElement.ext <| AmiceRing.ext fun k ↦ by
    rw [coeff_val_ekToEp, ← AnalyticElement.toAmice_apply, ← AnalyticElement.toAmice_apply,
      AnalyticElement.coeff_toAmice_expand, AnalyticElement.coeff_toAmice_expand]
    split_ifs <;> simp

/-- `ekToEp p K` intertwines `AnalyticElement.ofRatFunc` with coefficient extension
$K(z) \to \mathbb{C}_p(z)$. -/
theorem ekToEp_ofRatFunc (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (r : RatFunc K) :
    ekToEp p K (AnalyticElement.ofRatFunc r) =
      AnalyticElement.ofRatFunc
        (RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap K ℂ_[p]))
          (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
            (Polynomial.map_injective _ (algebraMap K ℂ_[p]).injective)) r) :=
  AnalyticElement.map_ofRatFunc (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex p K) r

theorem ekToEp_ofRatFunc_div (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (P Q : K[X]) :
    ekToEp p K (AnalyticElement.ofRatFunc
        (algebraMap K[X] (RatFunc K) P / algebraMap K[X] (RatFunc K) Q)) =
      AnalyticElement.ofRatFunc
        (algebraMap ℂ_[p][X] (RatFunc ℂ_[p]) (P.map (algebraMap K ℂ_[p])) /
          algebraMap ℂ_[p][X] (RatFunc ℂ_[p]) (Q.map (algebraMap K ℂ_[p]))) := by
  by_cases hQ : Q = 0
  · simp [hQ]
  · rw [ekToEp_ofRatFunc, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]; rfl

/-- Canonical injective ring embedding $\mathbb{Q}_p(z) \hookrightarrow E_K$. -/
noncomputable def ratFuncPadicToEK (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] :
    RatFunc ℚ_[p] →+* EK p K :=
  (AnalyticElement.ofRatFunc (K := K)).toRingHom.comp
    (RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ_[p] K))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ (algebraMap ℚ_[p] K).injective)))

/-- `ratFuncPadicToEK p K` is injective. -/
theorem ratFuncPadicToEK_injective (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] :
    Function.Injective (ratFuncPadicToEK p K) := (ratFuncPadicToEK p K).injective

/-- Canonical injective ring embedding $\mathbb{Q}(z) \hookrightarrow E_K$. -/
noncomputable def ratFuncRatToEK (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] :
    RatFunc ℚ →+* EK p K :=
  (ratFuncPadicToEK p K).comp
    (RatFunc.mapRingHom (Polynomial.mapRingHom (algebraMap ℚ ℚ_[p]))
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (Polynomial.map_injective _ (algebraMap ℚ ℚ_[p]).injective)))

/-- `ratFuncRatToEK p K` is injective. -/
theorem ratFuncRatToEK_injective (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] :
    Function.Injective (ratFuncRatToEK p K) := (ratFuncRatToEK p K).injective

/-- Membership in $E_{0, K}$ is characterized by vanishing of negative-degree Laurent
coefficients. -/
theorem mem_E0K_iff (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (f : EK p K) :
    f ∈ E0K p K ↔ ∀ n : ℤ, n < 0 → (AnalyticElement.toAmice f).coeff n = 0 :=
  mem_discAnalyticElement_iff (norm_algebraMap_padicComplex p K) f

@[simp] theorem ekToEp_mem_E0p_iff (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (f : EK p K) : ekToEp p K f ∈ E0p p ↔ f ∈ E0K p K := by
  rw [mem_discAnalyticElement_iff (fun _ ↦ rfl), mem_E0K_iff]
  refine ⟨fun h n hn ↦ (algebraMap K ℂ_[p]).injective ?_, fun h n hn ↦ ?_⟩
  · rw [map_zero]; simpa using h n hn
  · simp only [AnalyticElement.toAmice_apply] at h ⊢; simp [h n hn]

/-- Every rational function in $K_0(z)$ embeds into $E_{0, K}$. -/
theorem ofRatFunc_mem_E0K {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] {P : RatFunc K}
    (hP : P ∈ K0Subalgebra p K) : AnalyticElement.ofRatFunc P ∈ E0K p K :=
  Subalgebra.le_topologicalClosure _ ⟨P, hP, rfl⟩

/-- Canonical injective $K$-algebra embedding $E_{0, K} \hookrightarrow K⟦X⟧$. -/
noncomputable def e0kToPS (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] :
    E0K p K →ₐ[K] K⟦X⟧ :=
  DiscAnalyticElement.toPowerSeries (norm_algebraMap_padicComplex p K)

@[simp] theorem coeff_e0kToPS (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (g : E0K p K) (n : ℕ) :
    (e0kToPS p K g).coeff n = g.1.val.coeff n :=
  DiscAnalyticElement.coeff_toPowerSeries (norm_algebraMap_padicComplex p K) g n

@[simp] theorem constantCoeff_e0kToPS (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (g : E0K p K) :
    PowerSeries.constantCoeff (e0kToPS p K g) = g.1.val.coeff 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_e0kToPS, Nat.cast_zero]

/-- `e0kToPS p K` is injective. -/
theorem e0kToPS_injective (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] :
    Function.Injective (e0kToPS p K) :=
  DiscAnalyticElement.toPowerSeries_injective (norm_algebraMap_padicComplex p K)

/-- An open-disc analytic element $g \in E_{0, K}$ has Gauss norm at most $1$ if and only if all of
its power-series coefficients have norm at most $1$. -/
theorem norm_e0k_le_one_iff (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] (g : E0K p K) :
    ‖(g : EK p K)‖ ≤ 1 ↔ ∀ m : ℕ, ‖(e0kToPS p K g).coeff m‖ ≤ 1 :=
  DiscAnalyticElement.norm_le_one_iff_forall_norm_coeff_toPowerSeries_le_one
    (norm_algebraMap_padicComplex p K) g

/-- $E_{0, K}$ is stable under `AnalyticElement.eulerDeriv`. -/
theorem eulerDeriv_mem_E0K {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] {f : EK p K}
    (hf : f ∈ E0K p K) : AnalyticElement.eulerDeriv f ∈ E0K p K :=
  DiscAnalyticElement.eulerDeriv_mem (norm_algebraMap_padicComplex p K) hf

/-- $E_{0, K}$ is stable under iterates of `AnalyticElement.eulerDeriv`. -/
theorem iterate_eulerDeriv_mem_E0K {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K]
    (k : ℕ) {f : EK p K} (hf : f ∈ E0K p K) :
    (AnalyticElement.eulerDeriv)^[k] f ∈ E0K p K := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact eulerDeriv_mem_E0K p ih

/-- $E_{0, K}$ is stable under `AnalyticElement.deriv`. -/
theorem deriv_mem_E0K {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] {f : EK p K}
    (hf : f ∈ E0K p K) : AnalyticElement.deriv f ∈ E0K p K :=
  DiscAnalyticElement.deriv_mem (norm_algebraMap_padicComplex p K) hf

/-- $E_{0, K}$ is stable under `AnalyticElement.expand`. -/
theorem expand_mem_E0K {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] (m : ℕ) (hm : m ≠ 0)
    {f : EK p K} (hf : f ∈ E0K p K) : AnalyticElement.expand m hm f ∈ E0K p K :=
  DiscAnalyticElement.expand_mem (norm_algebraMap_padicComplex p K) m hm hf

@[simp] theorem e0kToPS_eulerDeriv (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (g : E0K p K) :
    e0kToPS p K ⟨AnalyticElement.eulerDeriv g.1, eulerDeriv_mem_E0K p g.2⟩ =
      psEulerDeriv K (e0kToPS p K g) := by
  ext m; rw [coeff_e0kToPS, ← AnalyticElement.toAmice_apply, AnalyticElement.toAmice_eulerDeriv,
    AmiceRing.coeff_eulerDeriv, Int.cast_natCast, coeff_psEulerDeriv, coeff_e0kToPS]; rfl

@[simp] theorem e0kToPS_iterate_eulerDeriv (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (k : ℕ) (g : E0K p K) :
    e0kToPS p K ⟨(AnalyticElement.eulerDeriv)^[k] g.1, iterate_eulerDeriv_mem_E0K p k g.2⟩ =
      (psEulerDeriv K)^[k] (e0kToPS p K g) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp_rw [Function.iterate_succ_apply']
    exact (e0kToPS_eulerDeriv p K
      ⟨(AnalyticElement.eulerDeriv)^[k] g.1, iterate_eulerDeriv_mem_E0K p k g.2⟩).trans
        (congrArg (psEulerDeriv K) ih)

@[simp] theorem e0kToPS_deriv (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (g : E0K p K) :
    e0kToPS p K ⟨AnalyticElement.deriv g.1, deriv_mem_E0K p g.2⟩ =
      PowerSeries.derivative (e0kToPS p K g) := by
  ext m; rw [coeff_e0kToPS, ← AnalyticElement.toAmice_apply, AnalyticElement.toAmice_deriv,
    AmiceRing.coeff_deriv, PowerSeries.coeff_derivative,
    show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by omega, coeff_e0kToPS, AnalyticElement.toAmice_apply]
  push_cast; ring

@[simp] theorem e0kToPS_expand (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (m : ℕ) (hm : m ≠ 0) (g : E0K p K) :
    e0kToPS p K ⟨AnalyticElement.expand m hm g.1, expand_mem_E0K p m hm g.2⟩ =
      PowerSeries.expand m hm (e0kToPS p K g) := by
  ext k; rw [coeff_e0kToPS, ← AnalyticElement.toAmice_apply, AnalyticElement.coeff_toAmice_expand,
    PowerSeries.coeff_expand]
  by_cases hmk : m ∣ k
  · obtain ⟨q, rfl⟩ := hmk
    have hdZ : (m : ℤ) ∣ ((m * q : ℕ) : ℤ) := ⟨q, by push_cast; rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ (h hdZ).elim, ite_eq_left_iff.mpr fun h ↦ (h ⟨q, rfl⟩).elim,
      Nat.mul_div_cancel_left q (Nat.pos_of_ne_zero hm), Nat.cast_mul,
      Int.mul_ediv_cancel_left _ (Int.natCast_ne_zero.mpr hm), coeff_e0kToPS,
      AnalyticElement.toAmice_apply]
  · have hnd : ¬ (m : ℤ) ∣ (k : ℤ) := by exact_mod_cast hmk
    simp [hmk, hnd]

/-- Residue-zero Cartier operator $\Lambda_p$ on `E0K p K`. -/
noncomputable def e0kCartier {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K]
    (g : E0K p K) : E0K p K :=
  DiscAnalyticElement.cartier (norm_algebraMap_padicComplex p K) p g

@[simp] theorem e0kToPS_cartier (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    {hKL : ∀ x : K, ‖algebraMap K ℂ_[p] x‖ = ‖x‖} (g : E0K p K) :
    e0kToPS p K (DiscAnalyticElement.cartier hKL p g) =
      PowerSeries.cartier K p 0 (e0kToPS p K g) :=
  DiscAnalyticElement.toPowerSeries_cartier (norm_algebraMap_padicComplex p K) p g

@[simp] theorem e0kToPS_e0kCartier (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (g : E0K p K) :
    e0kToPS p K (e0kCartier p g) = PowerSeries.cartier K p 0 (e0kToPS p K g) :=
  e0kToPS_cartier p K g

/-- If $P \in K_0(z)$ satisfies $\Vert P \Vert_{\mathcal{G}} \le 1$, then every power-series
coefficient of $P$ belongs to $\mathcal{O}_K$ (`intSubring K`). -/
theorem mem_intSubring_coeff_of_mem_K0Subalgebra (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] {P : RatFunc K} (hP : P ∈ K0Subalgebra p K)
    (hnorm : ‖AnalyticElement.ofRatFunc P‖ ≤ 1) (n : ℕ) :
    PowerSeries.coeff n (e0kToPS p K ⟨AnalyticElement.ofRatFunc P, ofRatFunc_mem_E0K p hP⟩) ∈
      intSubring K :=
  mem_intSubring_iff.mpr ((norm_e0k_le_one_iff p K _).mp hnorm n)

/-- If $g \in E_{0, K}$ has $\Vert g \Vert \le 1$ and $\Vert g(0) \Vert = 1$, then $g \ne 0$,
$\Vert g \Vert = 1$, and $g^{-1} \in E_{0, K}$. -/
theorem inv_mem_E0K_of_norm_constantCoeff_eq_one {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {g : E0K p K} (hle : ‖(g : EK p K)‖ ≤ 1)
    (h0 : ‖PowerSeries.constantCoeff (e0kToPS p K g)‖ = 1) :
    (g : EK p K) ≠ 0 ∧ ‖(g : EK p K)‖ = 1 ∧ (g : EK p K)⁻¹ ∈ E0K p K := by
  have hc0 : ‖g.1.val.coeff 0‖ = 1 := by rwa [← constantCoeff_e0kToPS]
  have hnorm : ‖(g : EK p K)‖ = 1 :=
    le_antisymm hle (hc0 ▸ AmiceRing.norm_coeff_le_norm g.1.val 0)
  have hne : (g : EK p K) ≠ 0 := fun hz ↦ zero_ne_one (by rw [← hnorm, hz, norm_zero])
  have hrange : g.1.val ∈ (AmiceRing.ofBoundedPowerSeries (K := K)).range :=
    (AmiceRing.mem_range_ofBoundedPowerSeries_iff _).mpr ((mem_E0K_iff p K g.1).mp g.2)
  obtain ⟨h_inv, hh_range, hmul⟩ :=
    AmiceRing.isUnit_and_inv_mem_range_of_norm_coeff_zero_eq_norm hrange
      (fun hz ↦ hne (AnalyticElement.ext hz)) (hc0.trans hnorm.symm)
  have heq : (g.1⁻¹).val = h_inv := by
    apply mul_left_cancel₀ (a := g.1.val) (fun hz ↦ hne (AnalyticElement.ext hz))
    rw [hmul, ← AnalyticElement.val_mul, mul_inv_cancel₀ hne, AnalyticElement.val_one]
  refine ⟨hne, hnorm, (mem_E0K_iff p K _).mpr fun n hn ↦ ?_⟩
  rw [AnalyticElement.toAmice_apply, heq]
  exact (AmiceRing.mem_range_ofBoundedPowerSeries_iff _).mp hh_range n hn

/-- Rational approximation modulo $\pi^m \mathcal{O}_K⟦z⟧$: for any uniformizer $\pi$ of
$\mathcal{O}_K$, integer $m > 0$, and $g \in E_{0, K}$ of Gauss norm $1$, there exists
$D \in K_0(z)$ of Gauss norm $1$ congruent to $g$ modulo $\pi^m \mathcal{O}_K⟦z⟧$. -/
theorem exists_K0Subalgebra_norm_one_congr {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K]
    {π : K} (hπ : IsUniformizer π) {m : ℕ} (hm : 0 < m) {g : E0K p K}
    (hg : ‖(g : EK p K)‖ = 1) :
    ∃ (D : RatFunc K) (hD : D ∈ K0Subalgebra p K),
      ‖AnalyticElement.ofRatFunc D‖ = 1 ∧
      ∀ k : ℕ, ∃ c ∈ intSubring K,
        PowerSeries.coeff k
          (e0kToPS p K g - e0kToPS p K ⟨AnalyticElement.ofRatFunc D, ofRatFunc_mem_E0K p hD⟩) =
          π ^ m * c := by
  have hpow_pos : 0 < ‖π‖ ^ m := pow_pos hπ.norm_pos m
  have hpow_lt : ‖π‖ ^ m < 1 := pow_lt_one₀ hπ.norm_pos.le hπ.norm_lt_one hm.ne'
  have hmem : (g : EK p K) ∈
      closure (((K0Subalgebra p K).map AnalyticElement.ofRatFunc :
        Subalgebra K (EK p K)) : Set (EK p K)) := by
    rw [← Subalgebra.topologicalClosure_coe]; exact g.2
  obtain ⟨_, ⟨D, hD, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hmem (‖π‖ ^ m) hpow_pos
  rw [dist_eq_norm] at hdist
  have hlt_g : ‖(g : EK p K) - AnalyticElement.ofRatFunc D‖ < ‖(g : EK p K)‖ :=
    hdist.trans (hg ▸ hpow_lt)
  have hnorm_D : ‖AnalyticElement.ofRatFunc D‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [show AnalyticElement.ofRatFunc D =
          (g : EK p K) - ((g : EK p K) - AnalyticElement.ofRatFunc D) by abel, sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le hg.le (by rw [norm_neg]; exact hdist.le.trans hpow_lt.le))
    · have hm_le := IsUltrametricDist.norm_add_le_max (AnalyticElement.ofRatFunc D)
        ((g : EK p K) - AnalyticElement.ofRatFunc D)
      rw [add_sub_cancel, hg] at hm_le
      exact (le_max_iff.mp hm_le).resolve_right (hg ▸ hlt_g).not_ge
  refine ⟨D, hD, hnorm_D, fun k ↦ (hπ.exists_mem_intSubring_mul_iff m _).mpr ?_⟩
  rw [map_sub, coeff_e0kToPS, coeff_e0kToPS, ← AmiceRing.coeff_sub]
  exact (AmiceRing.norm_coeff_le_norm (g.1 - AnalyticElement.ofRatFunc D).val k).trans hdist.le

end Embeddings

/-! ### 2. Continuous $K$-linear descent $E_p \to E_K$ -/

section AnalyticDescend

variable (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])

/-- Continuous $K$-linear coefficientwise projection $\mathcal{A}_p \to \mathcal{A}_K$ induced by
a continuous $K$-linear functional $\varphi : \mathbb{C}_p \to_L K$. -/
noncomputable def amiceDescend (φ : ℂ_[p] →L[K] K) : AmiceP p →ₗ[K] AmiceK p K where
  toFun f :=
    { coeff := fun n ↦ φ (f.coeff n)
      tendsto_neg_coeff := by
        simpa [Function.comp_def] using (φ.continuous.tendsto 0).comp f.tendsto_neg_coeff
      bddAbove_norm_coeff :=
        ⟨‖φ.restrictScalars ℚ_[p]‖ * ‖f‖, Set.forall_mem_range.mpr fun n ↦
          ((φ.restrictScalars ℚ_[p]).le_opNorm (f.coeff n)).trans
            (mul_le_mul_of_nonneg_left (AmiceRing.norm_coeff_le_norm f n)
              (norm_nonneg (φ.restrictScalars ℚ_[p])))⟩ }
  map_add' f g := AmiceRing.ext fun n ↦ map_add φ (f.coeff n) (g.coeff n)
  map_smul' c f := AmiceRing.ext fun n ↦ by
    have hsmul : (c • f).coeff n = c • f.coeff n := rfl
    change φ ((c • f).coeff n) = c * φ (f.coeff n)
    rw [hsmul, map_smul, smul_eq_mul]

@[simp] theorem coeff_amiceDescend (φ : ℂ_[p] →L[K] K) (f : AmiceP p) (n : ℤ) :
    (amiceDescend p K φ f).coeff n = φ (f.coeff n) := by rfl

/-- Operator-norm bound $\Vert \mathrm{amiceDescend}(\varphi)(f) \Vert \le \Vert \varphi \Vert
\cdot \Vert f \Vert$. -/
theorem norm_amiceDescend_le (φ : ℂ_[p] →L[K] K) (f : AmiceP p) :
    ‖amiceDescend p K φ f‖ ≤ ‖φ.restrictScalars ℚ_[p]‖ * ‖f‖ :=
  AmiceRing.norm_le_iff.mpr fun n ↦ by
    rw [coeff_amiceDescend]
    exact ((φ.restrictScalars ℚ_[p]).le_opNorm (f.coeff n)).trans
      (mul_le_mul_of_nonneg_left (AmiceRing.norm_coeff_le_norm f n)
        (norm_nonneg (φ.restrictScalars ℚ_[p])))

/-- Explicit-constant bound on `amiceDescend p K φ`. -/
theorem norm_amiceDescend_le_of_bound (φ : ℂ_[p] →L[K] K) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ x : ℂ_[p], ‖φ x‖ ≤ M * ‖x‖) (f : AmiceP p) :
    ‖amiceDescend p K φ f‖ ≤ M * ‖f‖ :=
  AmiceRing.norm_le_iff.mpr fun n ↦ by
    rw [coeff_amiceDescend]
    exact (hM (f.coeff n)).trans (mul_le_mul_of_nonneg_left (AmiceRing.norm_coeff_le_norm f n) hM0)

/-- `amiceDescend p K φ` is continuous with respect to the Gauss norm. -/
theorem continuous_amiceDescend (φ : ℂ_[p] →L[K] K) : Continuous (amiceDescend p K φ) := by
  refine Metric.continuous_iff.mpr fun f ε hε ↦ ?_
  let C : ℝ := ‖φ.restrictScalars ℚ_[p]‖ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg (φ.restrictScalars ℚ_[p])) zero_lt_one
  refine ⟨ε / C, div_pos hε hC, fun g hg ↦ ?_⟩
  rw [dist_eq_norm, ← map_sub]
  rw [dist_eq_norm] at hg
  calc ‖amiceDescend p K φ (g - f)‖
      ≤ ‖φ.restrictScalars ℚ_[p]‖ * ‖g - f‖ := norm_amiceDescend_le p K φ (g - f)
    _ ≤ C * ‖g - f‖ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hg hC
    _ = ε := mul_div_cancel₀ ε hC.ne'

/-- If $\varphi|_K = \mathrm{id}_K$, then `amiceDescend p K φ` retracts $\mathcal{A}_K
\hookrightarrow \mathcal{A}_p$. -/
theorem amiceDescend_map_algebraMap [CompleteSpace K] (φ : ℂ_[p] →L[K] K)
    (hφ : ∀ x : K, φ (x : ℂ_[p]) = x) {hKL : ∀ x : K, ‖algebraMap K ℂ_[p] x‖ = ‖x‖}
    (g : AmiceK p K) :
    amiceDescend p K φ (AmiceRing.map (algebraMap K ℂ_[p]) hKL g) = g :=
  AmiceRing.ext fun n ↦ by rw [coeff_amiceDescend, AmiceRing.coeff_map]; exact hφ (g.coeff n)

/-- Left $\mathcal{A}_K$-linearity of `amiceDescend p K φ` with respect to Cauchy convolution. -/
theorem amiceDescend_map_mul [CompleteSpace K] (φ : ℂ_[p] →L[K] K)
    {hKL : ∀ x : K, ‖algebraMap K ℂ_[p] x‖ = ‖x‖} (g : AmiceK p K) (f : AmiceP p) :
    amiceDescend p K φ (AmiceRing.map (algebraMap K ℂ_[p]) hKL g * f) =
      g * amiceDescend p K φ f :=
  AmiceRing.ext fun n ↦ by
    let gP := AmiceRing.map (algebraMap K ℂ_[p]) hKL g
    rw [coeff_amiceDescend, AmiceRing.coeff_mul, AmiceRing.coeff_mul,
      ← ((AmiceRing.summable_coeff_mul_coeff gP f n).hasSum.map φ φ.continuous).tsum_eq]
    refine tsum_congr fun k ↦ ?_
    rw [coeff_amiceDescend]
    change φ (algebraMap K ℂ_[p] (g.coeff k) * f.coeff (n - k)) = _
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]

/-- Right $\mathcal{A}_K$-linearity of `amiceDescend p K φ` with respect to Cauchy convolution. -/
theorem amiceDescend_mul_map [CompleteSpace K] (φ : ℂ_[p] →L[K] K)
    {hKL : ∀ x : K, ‖algebraMap K ℂ_[p] x‖ = ‖x‖} (f : AmiceP p) (g : AmiceK p K) :
    amiceDescend p K φ (f * AmiceRing.map (algebraMap K ℂ_[p]) hKL g) =
      amiceDescend p K φ f * g := by
  rw [mul_comm, amiceDescend_map_mul, mul_comm]

/-- `amiceDescend p K φ` commutes with the Euler derivation $\delta = Z \frac{d}{dZ}$. -/
theorem amiceDescend_eulerDeriv [CompleteSpace K] (φ : ℂ_[p] →L[K] K) (f : AmiceP p) :
    amiceDescend p K φ (AmiceRing.eulerDeriv f) =
      AmiceRing.eulerDeriv (amiceDescend p K φ f) :=
  AmiceRing.ext fun n ↦ by
    rw [coeff_amiceDescend, AmiceRing.coeff_eulerDeriv, AmiceRing.coeff_eulerDeriv,
      coeff_amiceDescend, show (n : ℂ_[p]) * f.coeff n = (n : K) • f.coeff n by
        rw [Algebra.smul_def, map_intCast], map_smul, smul_eq_mul]

/-- `amiceDescend p K φ` commutes with the formal derivation $\frac{d}{dZ}$. -/
theorem amiceDescend_deriv [CompleteSpace K] (φ : ℂ_[p] →L[K] K) (f : AmiceP p) :
    amiceDescend p K φ (AmiceRing.deriv f) = AmiceRing.deriv (amiceDescend p K φ f) :=
  AmiceRing.ext fun n ↦ by
    rw [coeff_amiceDescend, AmiceRing.coeff_deriv, AmiceRing.coeff_deriv, coeff_amiceDescend,
      show ((n + 1 : ℤ) : ℂ_[p]) * f.coeff (n + 1) = ((n + 1 : ℤ) : K) • f.coeff (n + 1) by
        rw [Algebra.smul_def, map_intCast], map_smul, smul_eq_mul]

private noncomputable def mapPolyCLM (φ : ℂ_[p] →L[K] K) (R : ℂ_[p][X]) : K[X] :=
  ∑ m ∈ Finset.range (R.natDegree + 1), Polynomial.monomial m (φ (R.coeff m))

private lemma coeff_mapPolyCLM (φ : ℂ_[p] →L[K] K) (R : ℂ_[p][X]) (k : ℕ) :
    (mapPolyCLM p K φ R).coeff k = φ (R.coeff k) := by
  simp only [mapPolyCLM, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  by_cases hk : k < R.natDegree + 1
  · rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik])
      (fun h ↦ False.elim (h (Finset.mem_range.mpr hk)))]; simp
  · rw [Finset.sum_eq_zero fun i hi ↦ by simp [show i ≠ k by have := Finset.mem_range.mp hi; omega],
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero]

private lemma amiceDescend_ofPolynomial [CompleteSpace K] (φ : ℂ_[p] →L[K] K) (R : ℂ_[p][X]) :
    amiceDescend p K φ (AmiceRing.ofPolynomial R) =
      AmiceRing.ofPolynomial (mapPolyCLM p K φ R) :=
  AmiceRing.ext fun n ↦ by
    rw [coeff_amiceDescend, AmiceRing.coeff_ofPolynomial, AmiceRing.coeff_ofPolynomial]
    split_ifs <;> simp [coeff_mapPolyCLM]

private lemma dense_setOf_isAlgebraic_over_K : Dense {x : ℂ_[p] | IsAlgebraic K x} := by
  refine Dense.mono (fun x hx ↦ ?_) (PadicComplex.dense_setOf_isAlgebraic p)
  obtain ⟨q, hq_ne, hq_eval⟩ := hx
  refine ⟨q.map (algebraMap ℚ K),
    (Polynomial.map_ne_zero_iff (algebraMap ℚ K).injective).mpr hq_ne, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map,
    show (algebraMap K ℂ_[p]).comp (algebraMap ℚ K) = algebraMap ℚ ℂ_[p] from
      Subsingleton.elim _ _]
  exact hq_eval

private lemma multiset_prod_dvd_prod_map {R : Type*} [CommSemiring R] {α : Type*}
    (m : Multiset α) (f g : α → R) (h : ∀ a ∈ m, f a ∣ g a) :
    (m.map f).prod ∣ (m.map g).prod := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact mul_dvd_mul (h a (Multiset.mem_cons_self a s))
      (ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb))

private lemma exists_dvd_map_of_forall_coeff_isAlgebraic {Q : ℂ_[p][X]} (hQ : Q ≠ 0)
    (hQalg : ∀ i : ℕ, IsAlgebraic K (Q.coeff i)) :
    ∃ N : K[X], N ≠ 0 ∧ Q ∣ N.map (algebraMap K ℂ_[p]) := by
  classical
  let sFin : Finset ℂ_[p] := (Finset.range (Q.natDegree + 1)).image Q.coeff
  have hS_fin : Finite (sFin : Set ℂ_[p]) := Finset.finite_toSet sFin
  have hS_int : ∀ x ∈ (sFin : Set ℂ_[p]), IsIntegral K x := fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx; exact (hQalg i).isIntegral
  let F : IntermediateField K ℂ_[p] := IntermediateField.adjoin K (sFin : Set ℂ_[p])
  have _ : FiniteDimensional K F := IntermediateField.finiteDimensional_adjoin hS_int
  have _ : Algebra.IsIntegral K F := Algebra.IsIntegral.of_finite K F
  have hmemF : ∀ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i ∈ F := fun i hi ↦
    IntermediateField.subset_adjoin K (sFin : Set ℂ_[p])
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi))
  let QF : F[X] := (Finset.range (Q.natDegree + 1)).attach.sum fun idx ↦
    Polynomial.monomial idx.1 ⟨Q.coeff idx.1, hmemF idx.1 idx.2⟩
  have hQF_map : QF.map (algebraMap F ℂ_[p]) = Q := by
    ext k; rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial]
    by_cases hk : k < Q.natDegree + 1
    · have hk_mem : k ∈ Finset.range (Q.natDegree + 1) := Finset.mem_range.mpr hk
      rw [Finset.sum_eq_single ⟨k, hk_mem⟩
        (fun idx _ hne ↦ by simp [show idx.1 ≠ k from fun h ↦ hne (Subtype.ext h)])
        (fun h ↦ False.elim (h (Finset.mem_attach _ _)))]; simp
    · rw [Finset.sum_eq_zero fun idx _ ↦ by
        simp [show idx.1 ≠ k by have := Finset.mem_range.mp idx.2; omega],
        map_zero, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  have hQF_ne : QF ≠ 0 := fun h0 ↦ hQ (by rw [← hQF_map, h0, Polynomial.map_zero])
  have hroot_int : ∀ α ∈ Q.roots, IsIntegral K α := fun α hα ↦ by
    have heval : Q.eval α = 0 := (Polynomial.mem_roots hQ).mp hα
    let QM : F[X] := QF * Polynomial.C QF.leadingCoeff⁻¹
    have hQM_monic : QM.Monic := Polynomial.monic_mul_leadingCoeff_inv hQF_ne
    have haeval_QM : Polynomial.aeval α QM = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_mul, hQF_map,
        Polynomial.eval_mul, heval, zero_mul]
    exact isIntegral_trans (A := F) α ⟨QM, hQM_monic, haeval_QM⟩
  let N : K[X] := (Q.roots.map fun α ↦ minpoly K α).prod
  have hN_monic : N.Monic := Polynomial.monic_multiset_prod_of_monic _ _ fun α hα ↦
    minpoly.monic (hroot_int α hα)
  refine ⟨N, hN_monic.ne_zero, ?_⟩
  have hQ_split : Q = Polynomial.C Q.leadingCoeff *
      (Q.roots.map (Polynomial.X - Polynomial.C ·)).prod := (IsAlgClosed.splits Q).eq_prod_roots
  have hmap_prod : N.map (algebraMap K ℂ_[p]) =
      (Q.roots.map fun α ↦ (minpoly K α).map (algebraMap K ℂ_[p])).prod := by
    dsimp [N]; rw [← Polynomial.coe_mapRingHom, map_multiset_prod, Multiset.map_map]; rfl
  obtain ⟨R₀, hR₀⟩ : (Q.roots.map (Polynomial.X - Polynomial.C ·)).prod ∣
      N.map (algebraMap K ℂ_[p]) := by
    rw [hmap_prod]
    refine multiset_prod_dvd_prod_map Q.roots _ _ fun α _ ↦ Polynomial.dvd_iff_isRoot.mpr ?_
    rw [Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]; exact minpoly.aeval K α
  refine ⟨Polynomial.C Q.leadingCoeff⁻¹ * R₀, ?_⟩
  calc N.map (algebraMap K ℂ_[p])
      = (Polynomial.C Q.leadingCoeff * Polynomial.C Q.leadingCoeff⁻¹) *
          ((Q.roots.map (Polynomial.X - Polynomial.C ·)).prod * R₀) := by
          rw [← Polynomial.C_mul, mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hQ),
            Polynomial.C_1, one_mul, hR₀]
    _ = Q * (Polynomial.C Q.leadingCoeff⁻¹ * R₀) := by
          conv_rhs => lhs; rw [hQ_split]
          ring

private lemma amiceDescend_ofRatFunc_mem_range_of_alg [CompleteSpace K] (φ : ℂ_[p] →L[K] K)
    (P : ℂ_[p][X]) {Q : ℂ_[p][X]} (hQ : Q ≠ 0) (hQalg : ∀ i : ℕ, IsAlgebraic K (Q.coeff i)) :
    amiceDescend p K φ (AmiceRing.ofRatFunc
      (algebraMap ℂ_[p][X] (RatFunc ℂ_[p]) P / algebraMap ℂ_[p][X] (RatFunc ℂ_[p]) Q)) ∈
      Set.range (AmiceRing.ofRatFunc (K := K)) := by
  obtain ⟨N, hN_ne, R, hNR⟩ := exists_dvd_map_of_forall_coeff_isAlgebraic p K hQ hQalg
  let rC : RatFunc ℂ_[p] :=
    algebraMap ℂ_[p][X] (RatFunc ℂ_[p]) P / algebraMap ℂ_[p][X] (RatFunc ℂ_[p]) Q
  have hmulC : AmiceRing.map (algebraMap K ℂ_[p]) (norm_algebraMap_padicComplex p K)
        (AmiceRing.ofPolynomial N) * AmiceRing.ofRatFunc rC = AmiceRing.ofPolynomial (P * R) := by
    rw [AmiceRing.map_ofPolynomial, hNR, map_mul, mul_comm (AmiceRing.ofPolynomial Q), mul_assoc,
      AmiceRing.ofRatFunc_div_mul_ofPolynomial P hQ, ← map_mul, mul_comm R P]
  have hdesc := congrArg (amiceDescend p K φ) hmulC
  rw [amiceDescend_map_mul, amiceDescend_ofPolynomial] at hdesc
  let numK : K[X] := mapPolyCLM p K φ (P * R)
  refine ⟨algebraMap K[X] (RatFunc K) numK / algebraMap K[X] (RatFunc K) N, ?_⟩
  apply mul_left_cancel₀ (AmiceRing.isUnit_ofPolynomial hN_ne).ne_zero
  rw [AmiceRing.ofRatFunc_div_mul_ofPolynomial numK hN_ne, hdesc]

/-- For every analytic element $f \in E_p$, `amiceDescend p K φ f.val` belongs to the Gauss-norm
closure of $K(z)$ inside $\mathcal{A}_K$. -/
theorem amiceDescend_mem_closure_ofRatFunc [CompleteSpace K] (φ : ℂ_[p] →L[K] K) (f : Ep p) :
    amiceDescend p K φ f.val ∈ closure (Set.range (AmiceRing.ofRatFunc (K := K))) := by
  have hrat : ∀ r : RatFunc ℂ_[p], amiceDescend p K φ (AmiceRing.ofRatFunc r) ∈
      closure (Set.range (AmiceRing.ofRatFunc (K := K))) := fun r ↦ by
    let P : ℂ_[p][X] := r.num; let Q : ℂ_[p][X] := r.denom; have hQ : Q ≠ 0 := r.denom_ne_zero
    have hr_eq : r = algebraMap ℂ_[p][X] (RatFunc ℂ_[p]) P /
        algebraMap ℂ_[p][X] (RatFunc ℂ_[p]) Q := r.num_div_denom.symm
    have hex_coeff : ∀ (k i : ℕ), ∃ b : ℂ_[p], IsAlgebraic K b ∧
        ‖Q.coeff i - b‖ < 1 / ((k : ℝ) + 1) := fun k i ↦ by
      obtain ⟨b, hb_alg, hb_dist⟩ := Metric.mem_closure_iff.mp
        (dense_setOf_isAlgebraic_over_K p K (Q.coeff i)) (1 / ((k : ℝ) + 1)) (by positivity)
      exact ⟨b, hb_alg, by simpa [dist_eq_norm] using hb_dist⟩
    choose b hb_alg hb_dist using hex_coeff
    let Qk : ℕ → ℂ_[p][X] := fun k ↦
      ∑ i ∈ Finset.range (Q.natDegree + 1), Polynomial.monomial i (b k i)
    have hQk_coeff : ∀ k i, (Qk k).coeff i =
        if i < Q.natDegree + 1 then b k i else 0 := fun k i ↦ by
      simp only [Qk, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      by_cases hi : i < Q.natDegree + 1
      · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
          (fun h ↦ False.elim (h (Finset.mem_range.mpr hi)))]; simp [hi]
      · rw [Finset.sum_eq_zero fun j hj ↦ by
          simp [show j ≠ i by have := Finset.mem_range.mp hj; omega]]; simp [hi]
    have hQk_alg : ∀ k i, IsAlgebraic K ((Qk k).coeff i) := fun k i ↦ by
      rw [hQk_coeff]; split_ifs <;> [exact hb_alg k i; exact isAlgebraic_zero]
    have hQk_norm : ∀ k, ‖AmiceRing.ofPolynomial Q - AmiceRing.ofPolynomial (Qk k)‖ ≤
        1 / ((k : ℝ) + 1) := fun k ↦ by
      rw [← map_sub]; refine AmiceRing.norm_le_iff.mpr fun n ↦ ?_
      rw [AmiceRing.coeff_ofPolynomial]; split_ifs with hn
      · rw [Polynomial.coeff_sub, hQk_coeff]; split_ifs with hlt
        · exact (hb_dist k n.toNat).le
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_zero, norm_zero]; positivity
      · rw [norm_zero]; positivity
    let eP : Ep p := AnalyticElement.ofRatFunc (algebraMap ℂ_[p][X] (RatFunc ℂ_[p]) P)
    let eQ : Ep p := AnalyticElement.ofRatFunc (algebraMap ℂ_[p][X] (RatFunc ℂ_[p]) Q)
    let eQk : ℕ → Ep p := fun k ↦
      AnalyticElement.ofRatFunc (algebraMap ℂ_[p][X] (RatFunc ℂ_[p]) (Qk k))
    have heQ_ne : eQ ≠ 0 := fun h0 ↦ hQ <| RatFunc.algebraMap_injective ℂ_[p] <|
      (AnalyticElement.ofRatFunc (K := ℂ_[p])).toRingHom.injective (by simpa [eQ] using h0)
    have hlim_Q : Tendsto eQk atTop (𝓝 eQ) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε; refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_eq_norm, norm_sub_rev, ← AnalyticElement.norm_toAmice, map_sub]
      simp only [eQ, eQk, AnalyticElement.toAmice_ofRatFunc, AmiceRing.ofRatFunc_algebraMap]
      have hle : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (Nat.cast_add_one_pos N) (add_le_add_left (Nat.cast_le.mpr hk) 1)
      exact ((hQk_norm k).trans hle).trans_lt hN
    have hlim_div : Tendsto (fun k ↦ eP / eQk k) atTop (𝓝 (eP / eQ)) :=
      tendsto_const_nhds.div hlim_Q heQ_ne
    have hev_ne : ∀ᶠ k in atTop, Qk k ≠ 0 := by
      filter_upwards [hlim_Q.eventually_ne heQ_ne] with k hk h0; exact hk (by simp [eQk, h0])
    have hlim_desc : Tendsto (fun k ↦ amiceDescend p K φ (eP / eQk k).val) atTop
        (𝓝 (amiceDescend p K φ (AmiceRing.ofRatFunc r))) := by
      have heq_r : (eP / eQ).val = AmiceRing.ofRatFunc r := by
        dsimp only [eP, eQ]
        rw [hr_eq, ← map_div₀ (AnalyticElement.ofRatFunc (K := ℂ_[p]))]; rfl
      rw [← heq_r]
      exact ((continuous_amiceDescend p K φ).comp
        AnalyticElement.isometry_toAmice.continuous).tendsto _ |>.comp hlim_div
    refine isClosed_closure.mem_of_tendsto hlim_desc ?_
    filter_upwards [hev_ne] with k hk_ne
    have hval_k : (eP / eQk k).val = AmiceRing.ofRatFunc
        (algebraMap ℂ_[p][X] (RatFunc ℂ_[p]) P / algebraMap ℂ_[p][X] (RatFunc ℂ_[p]) (Qk k)) := by
      dsimp only [eP, eQk]
      rw [← map_div₀ (AnalyticElement.ofRatFunc (K := ℂ_[p]))]; rfl
    rw [hval_k]
    exact subset_closure (amiceDescend_ofRatFunc_mem_range_of_alg p K φ P hk_ne (hQk_alg k))
  exact closure_minimal (by rintro _ ⟨_, ⟨r, rfl⟩, rfl⟩; exact hrat r) isClosed_closure
    (image_closure_subset_closure_image (continuous_amiceDescend p K φ) ⟨f.val, f.2, rfl⟩)

/-- Continuous $K$-linear descent $E_p \to E_K$ induced by $\varphi : \mathbb{C}_p \to_L K$. -/
noncomputable def analyticDescend [CompleteSpace K] (φ : ℂ_[p] →L[K] K) : Ep p →ₗ[K] EK p K where
  toFun f := ⟨amiceDescend p K φ f.val, amiceDescend_mem_closure_ofRatFunc p K φ f⟩
  map_add' f g := AnalyticElement.ext (map_add (amiceDescend p K φ) f.val g.val)
  map_smul' c f := AnalyticElement.ext (map_smul (amiceDescend p K φ) c f.val)

theorem toAmice_analyticDescend [CompleteSpace K] (φ : ℂ_[p] →L[K] K) (f : Ep p) :
    AnalyticElement.toAmice (analyticDescend p K φ f) =
      amiceDescend p K φ (AnalyticElement.toAmice f) := by rfl

@[simp] theorem coeff_val_analyticDescend [CompleteSpace K] (φ : ℂ_[p] →L[K] K) (f : Ep p)
    (n : ℤ) : (analyticDescend p K φ f).val.coeff n = φ (f.val.coeff n) := by rfl

/-- Gauss-norm bound $\Vert \mathrm{analyticDescend}(\varphi)(f) \Vert \le \Vert \varphi \Vert
\cdot \Vert f \Vert$. -/
theorem norm_analyticDescend_le [CompleteSpace K] (φ : ℂ_[p] →L[K] K) (f : Ep p) :
    ‖analyticDescend p K φ f‖ ≤ ‖φ.restrictScalars ℚ_[p]‖ * ‖f‖ :=
  norm_amiceDescend_le p K φ f.val

/-- If $\varphi|_K = \mathrm{id}_K$, `analyticDescend p K φ` is a left inverse to `ekToEp p K`. -/
theorem analyticDescend_ekToEp [CompleteSpace K] (φ : ℂ_[p] →L[K] K)
    (hφ : ∀ x : K, φ (x : ℂ_[p]) = x) (g : EK p K) :
    analyticDescend p K φ (ekToEp p K g) = g :=
  AnalyticElement.ext (amiceDescend_map_algebraMap p K φ hφ g.val)

/-- Left $E_K$-linearity of `analyticDescend p K φ`. -/
theorem analyticDescend_ekToEp_mul [CompleteSpace K] (φ : ℂ_[p] →L[K] K) (g : EK p K) (f : Ep p) :
    analyticDescend p K φ (ekToEp p K g * f) = g * analyticDescend p K φ f :=
  AnalyticElement.ext (amiceDescend_map_mul p K φ g.val f.val)

/-- Right $E_K$-linearity of `analyticDescend p K φ`. -/
theorem analyticDescend_mul_ekToEp [CompleteSpace K] (φ : ℂ_[p] →L[K] K) (f : Ep p) (g : EK p K) :
    analyticDescend p K φ (f * ekToEp p K g) = analyticDescend p K φ f * g :=
  AnalyticElement.ext (amiceDescend_mul_map p K φ f.val g.val)

/-- `analyticDescend p K φ` commutes with `AnalyticElement.eulerDeriv`. -/
theorem analyticDescend_eulerDeriv [CompleteSpace K] (φ : ℂ_[p] →L[K] K) (f : Ep p) :
    analyticDescend p K φ (AnalyticElement.eulerDeriv f) =
      AnalyticElement.eulerDeriv (analyticDescend p K φ f) :=
  AnalyticElement.ext (amiceDescend_eulerDeriv p K φ f.val)

/-- `analyticDescend p K φ` commutes with `AnalyticElement.deriv`. -/
theorem analyticDescend_deriv [CompleteSpace K] (φ : ℂ_[p] →L[K] K) (f : Ep p) :
    analyticDescend p K φ (AnalyticElement.deriv f) =
      AnalyticElement.deriv (analyticDescend p K φ f) :=
  AnalyticElement.ext (amiceDescend_deriv p K φ f.val)

/-- `analyticDescend p K φ` commutes with monomial expansion $Z \mapsto Z^m$. -/
theorem analyticDescend_expand [CompleteSpace K] (φ : ℂ_[p] →L[K] K)
    (m : ℕ) (hm : m ≠ 0) (f : Ep p) :
    analyticDescend p K φ (AnalyticElement.expand m hm f) =
      AnalyticElement.expand m hm (analyticDescend p K φ f) :=
  AnalyticElement.ext <| AmiceRing.ext fun k ↦ by
    rw [coeff_val_analyticDescend, ← AnalyticElement.toAmice_apply, ← AnalyticElement.toAmice_apply,
      AnalyticElement.coeff_toAmice_expand, AnalyticElement.coeff_toAmice_expand]
    split_ifs <;> simp

/-- `analyticDescend p K φ` maps open-disc analytic elements $E_{0, p}$ into $E_{0, K}$. -/
theorem analyticDescend_mem_E0K [CompleteSpace K] (φ : ℂ_[p] →L[K] K) {f : Ep p}
    (hf : f ∈ E0p p) : analyticDescend p K φ f ∈ E0K p K := by
  rw [mem_E0K_iff]; intro n hn
  rw [AnalyticElement.toAmice_apply, coeff_val_analyticDescend,
    ← AnalyticElement.toAmice_apply,
    (mem_discAnalyticElement_iff (fun _ ↦ rfl) f).mp hf n hn, map_zero]

/-- Over a finite extension $K / \mathbb{Q}_p$ inside $\mathbb{C}_p$, an analytic element
$f \in E_p$ lies in the image of $E_K \hookrightarrow E_p$ if and only if all of its Laurent
coefficients belong to $K$ ($E_p \cap \mathcal{A}_K = E_K$). -/
theorem mem_range_ekToEp_iff [FiniteDimensional ℚ_[p] K] [CompleteSpace K] (f : Ep p) :
    f ∈ Set.range (ekToEp p K) ↔ ∀ n : ℤ, f.val.coeff n ∈ K := by
  refine ⟨by rintro ⟨g, rfl⟩ n; rw [coeff_val_ekToEp]; exact (g.val.coeff n).2, fun hcoeff ↦ ?_⟩
  obtain ⟨φ, hφ_id, -⟩ := exists_continuousLinearMap_isUnit_det_map p K
    (1 : Matrix (Fin 1) (Fin 1) ℂ_[p]) (by simp)
  refine ⟨analyticDescend p K φ f, AnalyticElement.ext <| AmiceRing.ext fun n ↦ ?_⟩
  rw [coeff_val_ekToEp, coeff_val_analyticDescend]
  let c : K := ⟨f.val.coeff n, hcoeff n⟩
  exact congrArg Subtype.val (hφ_id c)

end AnalyticDescend

/-! ### 3. Matrix Gauss norm, differential equivalence, and strong Frobenius structure -/

section MatrixNormAndFrobenius

/-- Entrywise supremum norm $\Vert M \Vert = \max_{i, j} \Vert M_{i, j} \Vert$ (with $0$ on empty
matrices) on $n \times n$ matrices over a normed carrier. -/
noncomputable def matNorm {S : Type*} [Norm S] {n : ℕ} (M : Matrix (Fin n) (Fin n) S) : ℝ :=
  (Finset.univ : Finset (Fin n × Fin n)).fold max 0 (fun ij ↦ ‖M ij.1 ij.2‖)

/-- Unfolded formula for `matNorm`. -/
theorem matNorm_def {S : Type*} [Norm S] {n : ℕ} (M : Matrix (Fin n) (Fin n) S) :
    matNorm M = (Finset.univ : Finset (Fin n × Fin n)).fold max 0 (fun ij ↦ ‖M ij.1 ij.2‖) := by
  rfl

/-- Characterization `matNorm M ≤ r ↔ ∀ i j, ‖M i j‖ ≤ r` for nonnegative bounds `0 ≤ r`. -/
theorem matNorm_le_iff {S : Type*} [Norm S] {n : ℕ} {M : Matrix (Fin n) (Fin n) S} {r : ℝ}
    (hr : 0 ≤ r) : matNorm M ≤ r ↔ ∀ i j : Fin n, ‖M i j‖ ≤ r := by
  rw [matNorm_def, Finset.fold_max_le]
  exact ⟨fun h i j ↦ h.2 (i, j) (Finset.mem_univ _), fun h ↦ ⟨hr, fun ij _ ↦ h ij.1 ij.2⟩⟩

/-- `matNorm M` is always nonnegative. -/
theorem matNorm_nonneg {S : Type*} [Norm S] {n : ℕ} (M : Matrix (Fin n) (Fin n) S) :
    0 ≤ matNorm M := by
  have h := (Finset.fold_max_le (f := fun ij : Fin n × Fin n ↦ ‖M ij.1 ij.2‖) (b := 0)
    (c := matNorm M)).mp (by rw [← matNorm_def])
  exact h.1

/-- Every matrix entry has norm bounded above by `matNorm M`. -/
theorem norm_entry_le_matNorm {S : Type*} [Norm S] {n : ℕ} (M : Matrix (Fin n) (Fin n) S)
    (i j : Fin n) : ‖M i j‖ ≤ matNorm M :=
  (matNorm_le_iff (matNorm_nonneg M)).mp le_rfl i j

@[simp] theorem matNorm_zero {S : Type*} [SeminormedAddGroup S] {n : ℕ} :
    matNorm (0 : Matrix (Fin n) (Fin n) S) = 0 :=
  le_antisymm ((matNorm_le_iff le_rfl).mpr fun _ _ ↦ by simp) (matNorm_nonneg _)

@[simp] theorem matNorm_neg {S : Type*} [SeminormedAddGroup S] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) S) : matNorm (-M) = matNorm M :=
  le_antisymm ((matNorm_le_iff (matNorm_nonneg M)).mpr fun i j ↦ by
      simpa using norm_entry_le_matNorm M i j)
    ((matNorm_le_iff (matNorm_nonneg (-M))).mpr fun i j ↦ by
      simpa using norm_entry_le_matNorm (-M) i j)

/-- Ultrametric subadditivity of `matNorm`. -/
theorem matNorm_add_le_max {S : Type*} [SeminormedAddCommGroup S] [IsUltrametricDist S] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) S) : matNorm (M + N) ≤ max (matNorm M) (matNorm N) :=
  (matNorm_le_iff (le_max_of_le_left (matNorm_nonneg M))).mpr fun i j ↦
    (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le_max (norm_entry_le_matNorm M i j) (norm_entry_le_matNorm N i j))

/-- Submultiplicativity of `matNorm` over an ultrametric normed ring. -/
theorem matNorm_mul_le {S : Type*} [NonUnitalSeminormedRing S] [IsUltrametricDist S] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) S) : matNorm (M * N) ≤ matNorm M * matNorm N :=
  (matNorm_le_iff (mul_nonneg (matNorm_nonneg M) (matNorm_nonneg N))).mpr fun i j ↦ by
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (matNorm_nonneg M) (matNorm_nonneg N)) fun k _ ↦ ?_
    exact (norm_mul_le _ _).trans (mul_le_mul (norm_entry_le_matNorm M i k)
      (norm_entry_le_matNorm N k j) (norm_nonneg _) (matNorm_nonneg M))

/-- Scalar homogeneity of `matNorm` over a normed field. -/
theorem matNorm_smul {L S : Type*} [NormedField L] [SeminormedAddCommGroup S] [NormedSpace L S]
    {n : ℕ} (c : L) (M : Matrix (Fin n) (Fin n) S) : matNorm (c • M) = ‖c‖ * matNorm M := by
  refine le_antisymm ((matNorm_le_iff (mul_nonneg (norm_nonneg c) (matNorm_nonneg M))).mpr
    (fun i j ↦ by
      rw [Matrix.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_entry_le_matNorm M i j) (norm_nonneg c))) ?_
  by_cases hc : c = 0
  · simp [hc]
  · calc ‖c‖ * matNorm M = ‖c‖ * matNorm (c⁻¹ • (c • M)) := by rw [inv_smul_smul₀ hc]
      _ ≤ ‖c‖ * (‖c⁻¹‖ * matNorm (c • M)) := mul_le_mul_of_nonneg_left
          ((matNorm_le_iff (mul_nonneg (norm_nonneg c⁻¹) (matNorm_nonneg (c • M)))).mpr
            (fun i j ↦ by
              rw [Matrix.smul_apply, norm_smul]
              exact mul_le_mul_of_nonneg_left (norm_entry_le_matNorm (c • M) i j)
                (norm_nonneg c⁻¹))) (norm_nonneg c)
      _ = matNorm (c • M) := by
          rw [norm_inv, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]

/-- Entrywise norm-preserving maps preserve `matNorm`. -/
@[simp] theorem matNorm_map_isometry {S₁ S₂ : Type*} [Norm S₁] [Norm S₂] {n : ℕ}
    (f : S₁ → S₂) (hf : ∀ x, ‖f x‖ = ‖x‖) (M : Matrix (Fin n) (Fin n) S₁) :
    matNorm (M.map f) = matNorm M := by simp only [matNorm_def, Matrix.map_apply, hf]

/-- For $n > 0$, `matNorm M` is attained by at least one entry of `M`. -/
theorem exists_entry_norm_eq_matNorm {S : Type*} [SeminormedAddGroup S] {n : ℕ} [NeZero n]
    (M : Matrix (Fin n) (Fin n) S) : ∃ i j : Fin n, ‖M i j‖ = matNorm M := by
  obtain ⟨ij, -, hij⟩ := (Finset.univ : Finset (Fin n × Fin n)).exists_max_image
    (fun ij ↦ ‖M ij.1 ij.2‖) ⟨(0, 0), Finset.mem_univ _⟩
  exact ⟨ij.1, ij.2, le_antisymm (norm_entry_le_matNorm M ij.1 ij.2)
    ((matNorm_le_iff (norm_nonneg _)).mpr fun i j ↦ hij (i, j) (Finset.mem_univ _))⟩

/-- The companion matrix `eulerCompanion a` has `matNorm ≤ 1` iff every `‖a j‖ ≤ 1`. -/
theorem matNorm_eulerCompanion_le_one_iff {S : Type*} [NormedRing S] [NormOneClass S] {n : ℕ}
    (a : Fin n → S) : matNorm (eulerCompanion a) ≤ 1 ↔ ∀ j : Fin n, ‖a j‖ ≤ 1 := by
  rw [matNorm_le_iff zero_le_one]
  refine ⟨fun h j ↦ ?_, fun h i j ↦ ?_⟩
  · let last : Fin n := ⟨n - 1, Nat.sub_lt j.pos zero_lt_one⟩
    have hlast := h last j
    rwa [eulerCompanion_apply, ite_eq_right_iff.mpr fun hlt ↦ (by dsimp [last] at hlt; omega :
      False).elim, norm_neg] at hlast
  · rw [eulerCompanion_apply]; split_ifs <;> [simp; simp; simpa using h j]

/-- Differential gauge equivalence between $B_1, B_2 \in M_n(S)$ under $D : S \to S$: existence of
$T \in \mathrm{GL}_n(S)$ with $D(T) = B_1 T - T B_2$. -/
def IsDifferentialEquiv {S : Type*} [CommRing S] (D : S → S) {n : ℕ}
    (B₁ B₂ : Matrix (Fin n) (Fin n) S) : Prop :=
  ∃ T : (Matrix (Fin n) (Fin n) S)ˣ,
    (T : Matrix (Fin n) (Fin n) S).map D =
      B₁ * (T : Matrix (Fin n) (Fin n) S) - (T : Matrix (Fin n) (Fin n) S) * B₂

@[simp, grind =] theorem isDifferentialEquiv_iff {S : Type*} [CommRing S] (D : S → S) {n : ℕ}
    (B₁ B₂ : Matrix (Fin n) (Fin n) S) :
    IsDifferentialEquiv D B₁ B₂ ↔
      ∃ T : (Matrix (Fin n) (Fin n) S)ˣ,
        (T : Matrix (Fin n) (Fin n) S).map D =
          B₁ * (T : Matrix (Fin n) (Fin n) S) - (T : Matrix (Fin n) (Fin n) S) * B₂ := Iff.rfl

private lemma map_derivation_one {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) {n : ℕ} : (1 : Matrix (Fin n) (Fin n) S).map D = 0 :=
  Matrix.ext fun i j ↦ by by_cases h : i = j <;> simp [h]

private lemma map_derivation_mul {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) {n : ℕ} (M N : Matrix (Fin n) (Fin n) S) :
    (M * N).map D = M.map D * N + M * N.map D :=
  Matrix.ext fun i j ↦ by
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]; exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) rfl

/-- Reflexivity of `IsDifferentialEquiv` for any derivation `D`. -/
theorem IsDifferentialEquiv.refl {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    (D : Derivation R S S) {n : ℕ} (B : Matrix (Fin n) (Fin n) S) :
    IsDifferentialEquiv D B B := ⟨1, by simp [map_derivation_one]⟩

/-- Symmetry of `IsDifferentialEquiv` for any derivation `D`. -/
theorem IsDifferentialEquiv.symm {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    {D : Derivation R S S} {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) S}
    (h : IsDifferentialEquiv D B₁ B₂) : IsDifferentialEquiv D B₂ B₁ := by
  obtain ⟨T, hT⟩ := h
  refine ⟨T⁻¹, ?_⟩
  let U : Matrix (Fin n) (Fin n) S := T
  let V : Matrix (Fin n) (Fin n) S := ↑T⁻¹
  have hUV : U * V = 1 := Units.mul_inv T
  have hVU : V * U = 1 := Units.inv_mul T
  have h1 : (U * V).map D = 0 := by rw [hUV, map_derivation_one]
  rw [map_derivation_mul, hT] at h1
  have h2 : U * V.map D = (U * B₂ - B₁ * U) * V := by
    rw [eq_neg_of_add_eq_zero_right h1, ← neg_mul, neg_sub]
  calc V.map D = V * (U * V.map D) := by rw [← mul_assoc, hVU, one_mul]
    _ = V * ((U * B₂ - B₁ * U) * V) := by rw [h2]
    _ = (V * U) * B₂ * V - V * B₁ * (U * V) := by simp only [mul_sub, sub_mul, mul_assoc]
    _ = B₂ * V - V * B₁ := by rw [hVU, one_mul, hUV, mul_one]

/-- Transitivity of `IsDifferentialEquiv` for any derivation `D`. -/
theorem IsDifferentialEquiv.trans {R S : Type*} [CommSemiring R] [CommRing S] [Algebra R S]
    {D : Derivation R S S} {n : ℕ} {B₁ B₂ B₃ : Matrix (Fin n) (Fin n) S}
    (h₁₂ : IsDifferentialEquiv D B₁ B₂) (h₂₃ : IsDifferentialEquiv D B₂ B₃) :
    IsDifferentialEquiv D B₁ B₃ := by
  obtain ⟨T₁, hT₁⟩ := h₁₂; obtain ⟨T₂, hT₂⟩ := h₂₃
  refine ⟨T₁ * T₂, ?_⟩
  rw [Units.val_mul, map_derivation_mul, hT₁, hT₂, sub_mul, mul_sub, mul_assoc, mul_assoc,
    mul_assoc, sub_add_sub_cancel]

/-- Two matrices $B_1, B_2 \in M_n(E_K)$ are $E_p$-equivalent if their images in $M_n(E_p)$ are
differentially equivalent under $\delta = Z \frac{d}{dZ}$. -/
def IsEpEquivalent (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K]
    {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) (EK p K)) : Prop :=
  IsDifferentialEquiv AnalyticElement.eulerDeriv (B₁.map (ekToEp p K)) (B₂.map (ekToEp p K))

@[simp, grind =] theorem isEpEquivalent_iff (p : ℕ) [Fact p.Prime]
    {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] {n : ℕ}
    (B₁ B₂ : Matrix (Fin n) (Fin n) (EK p K)) :
    IsEpEquivalent p B₁ B₂ ↔
      IsDifferentialEquiv AnalyticElement.eulerDeriv
        (B₁.map (ekToEp p K)) (B₂.map (ekToEp p K)) := Iff.rfl

/-- Two matrices $B_1, B_2 \in M_n(E_K)$ are $E_K$-equivalent if they are differentially equivalent
over $E_K$ under $\delta = Z \frac{d}{dZ}$. -/
def IsEKEquivalent (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K]
    {n : ℕ} (B₁ B₂ : Matrix (Fin n) (Fin n) (EK p K)) : Prop :=
  IsDifferentialEquiv AnalyticElement.eulerDeriv B₁ B₂

@[simp, grind =] theorem isEKEquivalent_iff (p : ℕ) [Fact p.Prime]
    {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] {n : ℕ}
    (B₁ B₂ : Matrix (Fin n) (Fin n) (EK p K)) :
    IsEKEquivalent p B₁ B₂ ↔ IsDifferentialEquiv AnalyticElement.eulerDeriv B₁ B₂ := Iff.rfl

theorem IsEpEquivalent.refl (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {n : ℕ} (B : Matrix (Fin n) (Fin n) (EK p K)) : IsEpEquivalent p B B :=
  IsDifferentialEquiv.refl (R := ℂ_[p]) AnalyticElement.eulerDeriv _

theorem IsEpEquivalent.symm (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) (EK p K)}
    (h : IsEpEquivalent p B₁ B₂) : IsEpEquivalent p B₂ B₁ :=
  IsDifferentialEquiv.symm (R := ℂ_[p]) h

theorem IsEpEquivalent.trans (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {n : ℕ} {B₁ B₂ B₃ : Matrix (Fin n) (Fin n) (EK p K)}
    (h₁₂ : IsEpEquivalent p B₁ B₂) (h₂₃ : IsEpEquivalent p B₂ B₃) : IsEpEquivalent p B₁ B₃ :=
  IsDifferentialEquiv.trans (R := ℂ_[p]) h₁₂ h₂₃

theorem IsEKEquivalent.refl (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {n : ℕ} (B : Matrix (Fin n) (Fin n) (EK p K)) : IsEKEquivalent p B B :=
  IsDifferentialEquiv.refl (R := K) AnalyticElement.eulerDeriv B

theorem IsEKEquivalent.symm (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) (EK p K)}
    (h : IsEKEquivalent p B₁ B₂) : IsEKEquivalent p B₂ B₁ :=
  IsDifferentialEquiv.symm (R := K) h

theorem IsEKEquivalent.trans (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {n : ℕ} {B₁ B₂ B₃ : Matrix (Fin n) (Fin n) (EK p K)}
    (h₁₂ : IsEKEquivalent p B₁ B₂) (h₂₃ : IsEKEquivalent p B₂ B₃) : IsEKEquivalent p B₁ B₃ :=
  IsDifferentialEquiv.trans (R := K) h₁₂ h₂₃

/-- Every $E_K$-equivalence induces an $E_p$-equivalence along `ekToEp p K`. -/
theorem IsEKEquivalent.isEpEquivalent (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {n : ℕ} {B₁ B₂ : Matrix (Fin n) (Fin n) (EK p K)}
    (h : IsEKEquivalent p B₁ B₂) : IsEpEquivalent p B₁ B₂ := by
  obtain ⟨T, hT⟩ := h
  refine ⟨Units.map (ekToEp p K).mapMatrix.toMonoidHom T, ?_⟩
  have hmap := congrArg (fun M : Matrix (Fin n) (Fin n) (EK p K) ↦ M.map (ekToEp p K)) hT
  have hcomm : ((T : Matrix (Fin n) (Fin n) (EK p K)).map AnalyticElement.eulerDeriv).map
      (ekToEp p K) = ((T : Matrix (Fin n) (Fin n) (EK p K)).map (ekToEp p K)).map
        AnalyticElement.eulerDeriv :=
    Matrix.ext fun i j ↦ ekToEp_eulerDeriv p K (T.val i j)
  rw [hcomm, show (B₁ * T.val - T.val * B₂).map (ekToEp p K) =
      (ekToEp p K).mapMatrix (B₁ * T.val - T.val * B₂) from rfl,
    map_sub, map_mul, map_mul] at hmap
  exact hmap

/-- Frobenius lift $\bm{\sigma} : E_K \to E_K$ induced by a $p$-Frobenius endomorphism
$\sigma : K \to K$. -/
noncomputable def bmSigma {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    (σ : K →+* K) (hσ : IsFrobeniusEnd p σ) [CompleteSpace K] : EK p K →+* EK p K :=
  AnalyticElement.frobeniusLift p (Fact.out : p.Prime).ne_zero σ hσ.norm_apply

@[simp] theorem coeff_val_bmSigma {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    (σ : K →+* K) (hσ : IsFrobeniusEnd p σ) [CompleteSpace K] (f : EK p K) (k : ℤ) :
    (bmSigma σ hσ f).val.coeff k = if (p : ℤ) ∣ k then σ (f.val.coeff (k / (p : ℤ))) else 0 := by
  rfl

@[simp] theorem norm_bmSigma {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    (σ : K →+* K) (hσ : IsFrobeniusEnd p σ) [CompleteSpace K] (f : EK p K) :
    ‖bmSigma σ hσ f‖ = ‖f‖ :=
  AnalyticElement.norm_frobeniusLift p (Fact.out : p.Prime).ne_zero σ hσ.norm_apply f

@[simp] theorem bmSigma_id_apply {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    (hσ : IsFrobeniusEnd p (RingHom.id K)) [CompleteSpace K] (f : EK p K) :
    bmSigma (RingHom.id K) hσ f = AnalyticElement.expand p (Fact.out : p.Prime).ne_zero f := by rfl

/-- Commutation of `AnalyticElement.eulerDeriv` with `AnalyticElement.expand m`. -/
theorem eulerDeriv_expand {L : Type*} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    (m : ℕ) (hm : m ≠ 0) (f : AnalyticElement L) :
    AnalyticElement.eulerDeriv (AnalyticElement.expand m hm f) =
      (m : AnalyticElement L) * AnalyticElement.expand m hm (AnalyticElement.eulerDeriv f) :=
  AnalyticElement.ext <| AmiceRing.ext fun k ↦ by
    have hmul : ((m : AnalyticElement L) *
        AnalyticElement.expand m hm (AnalyticElement.eulerDeriv f)).val.coeff k =
      (m : L) * (AnalyticElement.toAmice
        (AnalyticElement.expand m hm (AnalyticElement.eulerDeriv f))).coeff k := by
      rw [show (m : AnalyticElement L) = algebraMap L (AnalyticElement L) (m : L) by simp,
        ← Algebra.smul_def, AnalyticElement.val_smul, AmiceRing.coeff_smul]; rfl
    rw [← AnalyticElement.toAmice_apply, AnalyticElement.toAmice_eulerDeriv,
      AmiceRing.coeff_eulerDeriv, AnalyticElement.coeff_toAmice_expand, hmul,
      AnalyticElement.coeff_toAmice_expand, AnalyticElement.toAmice_eulerDeriv,
      AmiceRing.coeff_eulerDeriv]
    by_cases hd : (m : ℤ) ∣ k
    · obtain ⟨q, rfl⟩ := hd
      simp [show (m : ℤ) ∣ (m : ℤ) * q from ⟨q, rfl⟩,
        Int.mul_ediv_cancel_left q (Int.natCast_ne_zero.mpr hm), mul_assoc]
    · simp [hd]

private lemma analyticElement_expand_expand {L : Type*} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] (m₁ : ℕ) (hm₁ : m₁ ≠ 0) (m₂ : ℕ) (hm₂ : m₂ ≠ 0) (f : AnalyticElement L) :
    AnalyticElement.expand m₁ hm₁ (AnalyticElement.expand m₂ hm₂ f) =
      AnalyticElement.expand (m₂ * m₁) (mul_ne_zero hm₂ hm₁) f :=
  AnalyticElement.ext <| AmiceRing.ext fun k ↦ by
    rw [← AnalyticElement.toAmice_apply, ← AnalyticElement.toAmice_apply,
      AnalyticElement.coeff_toAmice_expand, AnalyticElement.coeff_toAmice_expand,
      AnalyticElement.coeff_toAmice_expand, Nat.cast_mul]
    have hm₁Z : (m₁ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm₁
    have hm₂Z : (m₂ : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm₂
    by_cases hd₁ : (m₁ : ℤ) ∣ k
    · obtain ⟨q₁, rfl⟩ := hd₁
      rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨q₁, rfl⟩).elim, Int.mul_ediv_cancel_left q₁ hm₁Z]
      by_cases hd₂ : (m₂ : ℤ) ∣ q₁
      · obtain ⟨q₂, rfl⟩ := hd₂
        have hd₁₂ : (m₂ : ℤ) * (m₁ : ℤ) ∣ (m₁ : ℤ) * ((m₂ : ℤ) * q₂) := ⟨q₂, by ring⟩
        rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨q₂, rfl⟩).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hd₁₂).elim, Int.mul_ediv_cancel_left q₂ hm₂Z,
          show (m₁ : ℤ) * ((m₂ : ℤ) * q₂) = ((m₂ : ℤ) * (m₁ : ℤ)) * q₂ by ring,
          Int.mul_ediv_cancel_left q₂ (mul_ne_zero hm₂Z hm₁Z)]
      · have hnd₁₂ : ¬ (m₂ : ℤ) * (m₁ : ℤ) ∣ (m₁ : ℤ) * q₁ := fun ⟨q₂, hq₂⟩ ↦ hd₂ ⟨q₂,
          mul_left_cancel₀ hm₁Z (hq₂.trans (by ring))⟩
        rw [ite_eq_right_iff.mpr fun h ↦ (hd₂ h).elim, ite_eq_right_iff.mpr fun h ↦ (hnd₁₂ h).elim]
    · have hnd₁₂ : ¬ (m₂ : ℤ) * (m₁ : ℤ) ∣ k := fun ⟨q, hq⟩ ↦
        hd₁ ⟨(m₂ : ℤ) * q, hq.trans (by ring)⟩
      rw [ite_eq_right_iff.mpr fun h ↦ (hd₁ h).elim, ite_eq_right_iff.mpr fun h ↦ (hnd₁₂ h).elim]

/-- When $\sigma = \mathrm{id}_K$, the $h$-th iterate of `bmSigma` equals monomial expansion
$z \mapsto z^{p^h}$. -/
theorem iterate_bmSigma_id {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    (hσ : IsFrobeniusEnd p (RingHom.id K)) (h : ℕ) [CompleteSpace K] :
    ((bmSigma (RingHom.id K) hσ)^[h] : EK p K → EK p K) =
      AnalyticElement.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero) := by
  funext f; induction h with
  | zero =>
    exact (AnalyticElement.ext <| AmiceRing.ext fun k ↦ by
      rw [← AnalyticElement.toAmice_apply, AnalyticElement.coeff_toAmice_expand]
      simp).symm
  | succ h ih =>
    rw [Function.iterate_succ_apply', ih, bmSigma_id_apply, analyticElement_expand_expand]
    congr 1

@[simp] theorem iterate_bmSigma_id_apply {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    (hσ : IsFrobeniusEnd p (RingHom.id K)) (h : ℕ) [CompleteSpace K] (f : EK p K) :
    (bmSigma (RingHom.id K) hσ)^[h] f =
      AnalyticElement.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero) f :=
  congrFun (iterate_bmSigma_id hσ h) f

/-- Strong Frobenius structure of period $h > 0$ with respect to $(\sigma, h_\sigma)$: the
companion matrix $A = \mathrm{eulerCompanion}(a)$ and $p^h \bm{\sigma}^h(A)$ are
$E_p$-equivalent. -/
def HasStrongFrobeniusPeriod (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {n : ℕ} (σ : K →+* K) (hσ : IsFrobeniusEnd p σ) (h : ℕ)
    (a : Fin n → EK p K) : Prop :=
  0 < h ∧ IsEpEquivalent p (eulerCompanion a)
    ((p ^ h : EK p K) • (eulerCompanion a).map ((bmSigma σ hσ)^[h]))

@[simp, grind =] theorem hasStrongFrobeniusPeriod_iff (p : ℕ) [Fact p.Prime]
    {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] {n : ℕ} (σ : K →+* K)
    (hσ : IsFrobeniusEnd p σ) (h : ℕ) (a : Fin n → EK p K) :
    HasStrongFrobeniusPeriod p σ hσ h a ↔
      0 < h ∧ IsEpEquivalent p (eulerCompanion a)
        ((p ^ h : EK p K) • (eulerCompanion a).map ((bmSigma σ hσ)^[h])) := Iff.rfl

/-- Existence of a strong Frobenius structure of some positive period $h$ with respect to
$(\sigma, h_\sigma)$. -/
def HasStrongFrobeniusWith (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {n : ℕ} (σ : K →+* K) (hσ : IsFrobeniusEnd p σ)
    (a : Fin n → EK p K) : Prop :=
  ∃ h : ℕ, HasStrongFrobeniusPeriod p σ hσ h a

@[simp, grind =] theorem hasStrongFrobeniusWith_iff (p : ℕ) [Fact p.Prime]
    {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] {n : ℕ} (σ : K →+* K)
    (hσ : IsFrobeniusEnd p σ) (a : Fin n → EK p K) :
    HasStrongFrobeniusWith p σ hσ a ↔ ∃ h : ℕ, HasStrongFrobeniusPeriod p σ hσ h a := Iff.rfl

/-- Strong Frobenius structure of period $h > 0$ under the identity Frobenius lift
($A$ and $p^h A(z^{p^h})$ are $E_p$-equivalent). -/
def HasStrongFrobeniusIdPeriod (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {n : ℕ} (h : ℕ) (a : Fin n → EK p K) : Prop :=
  0 < h ∧ IsEpEquivalent p (eulerCompanion a)
    ((p ^ h : EK p K) • (eulerCompanion a).map
      (AnalyticElement.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero)))

@[simp, grind =] theorem hasStrongFrobeniusIdPeriod_iff (p : ℕ) [Fact p.Prime]
    {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] {n : ℕ} (h : ℕ) (a : Fin n → EK p K) :
    HasStrongFrobeniusIdPeriod p h a ↔
      0 < h ∧ IsEpEquivalent p (eulerCompanion a)
        ((p ^ h : EK p K) • (eulerCompanion a).map
          (AnalyticElement.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero))) := Iff.rfl

/-- Existence of an identity-Frobenius strong Frobenius structure of some period $h > 0$. -/
def HasStrongFrobeniusId (p : ℕ) [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    [CompleteSpace K] {n : ℕ} (a : Fin n → EK p K) : Prop :=
  ∃ h : ℕ, HasStrongFrobeniusIdPeriod p h a

@[simp, grind =] theorem hasStrongFrobeniusId_iff (p : ℕ) [Fact p.Prime]
    {K : IntermediateField ℚ_[p] ℂ_[p]} [CompleteSpace K] {n : ℕ} (a : Fin n → EK p K) :
    HasStrongFrobeniusId p a ↔ ∃ h : ℕ, HasStrongFrobeniusIdPeriod p h a := Iff.rfl

/-- Equivalence of `HasStrongFrobeniusPeriod` and `HasStrongFrobeniusIdPeriod` when
$\sigma = \mathrm{id}_K$. -/
theorem hasStrongFrobeniusPeriod_id_iff {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    {n : ℕ} (hσ : IsFrobeniusEnd p (RingHom.id K)) (h : ℕ) [CompleteSpace K]
    (a : Fin n → EK p K) :
    HasStrongFrobeniusPeriod p (RingHom.id K) hσ h a ↔ HasStrongFrobeniusIdPeriod p h a := by
  rw [hasStrongFrobeniusPeriod_iff, hasStrongFrobeniusIdPeriod_iff, iterate_bmSigma_id hσ h]

/-- Existential counterpart of `hasStrongFrobeniusPeriod_id_iff`. -/
theorem hasStrongFrobeniusWith_id_iff {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] ℂ_[p]}
    {n : ℕ} (hσ : IsFrobeniusEnd p (RingHom.id K)) [CompleteSpace K] (a : Fin n → EK p K) :
    HasStrongFrobeniusWith p (RingHom.id K) hσ a ↔ HasStrongFrobeniusId p a :=
  exists_congr fun h ↦ hasStrongFrobeniusPeriod_id_iff hσ h a

end MatrixNormAndFrobenius

/-! ### 4. Normalized power series and the class $\mathcal{M}\mathcal{F}(K)$ -/

section NormalizedSeriesAndMF

/-- Formal power series in $1 + z R⟦z⟧$, i.e. series with constant term $1$. -/
def InOneAddZ (R : Type*) [Semiring R] (f : R⟦X⟧) : Prop := PowerSeries.constantCoeff f = 1

@[simp, grind =] theorem inOneAddZ_def (R : Type*) [Semiring R] (f : R⟦X⟧) :
    InOneAddZ R f ↔ PowerSeries.constantCoeff f = 1 := Iff.rfl

/-- Characterization $f \in 1 + z R⟦z⟧ \iff \exists g \in R⟦z⟧,\; f = 1 + X g$. -/
theorem inOneAddZ_iff {R : Type*} [Semiring R] {f : R⟦X⟧} :
    InOneAddZ R f ↔ ∃ g : R⟦X⟧, f = 1 + PowerSeries.X * g := by
  refine ⟨fun hf ↦ ⟨PowerSeries.mk fun m ↦ f.coeff (m + 1), ?_⟩, ?_⟩
  · ext k; rcases k with _ | k
    · simpa using hf
    · simp [PowerSeries.coeff_succ_X_mul]
  · rintro ⟨g, rfl⟩; simp [InOneAddZ]

/-- Any series $f \in 1 + z R⟦z⟧$ over a commutative ring is a unit in $R⟦z⟧$. -/
theorem InOneAddZ.isUnit {R : Type*} [CommRing R] {f : R⟦X⟧} (hf : InOneAddZ R f) : IsUnit f :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (hf.symm ▸ isUnit_one)

/-- Normalized integral formal power series in $1 + z \mathcal{O}_K⟦z⟧$, characterized by constant
term $1$ and coefficient norms at most $1$. -/
def InOneAddZInt (K : Type*) [NormedField K] (f : K⟦X⟧) : Prop :=
  PowerSeries.constantCoeff f = 1 ∧ ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1

@[simp, grind =] theorem inOneAddZInt_def (K : Type*) [NormedField K] (f : K⟦X⟧) :
    InOneAddZInt K f ↔ PowerSeries.constantCoeff f = 1 ∧ ∀ m : ℕ, ‖PowerSeries.coeff m f‖ ≤ 1 :=
  Iff.rfl

/-- Every series in $1 + z \mathcal{O}_K⟦z⟧$ lies in $1 + z K⟦z⟧$. -/
theorem InOneAddZInt.inOneAddZ {K : Type*} [NormedField K] {f : K⟦X⟧}
    (hf : InOneAddZInt K f) : InOneAddZ K f := hf.1

/-- Characterization $f \in 1 + z \mathcal{O}_K⟦z⟧ \iff \exists g \in \mathcal{O}_K⟦z⟧,\;
f = 1 + X g$. -/
theorem inOneAddZInt_iff {K : Type*} [NormedField K] [IsUltrametricDist K] {f : K⟦X⟧} :
    InOneAddZInt K f ↔
      ∃ g : (intSubring K)⟦X⟧,
        f = 1 + PowerSeries.X * PowerSeries.map (intSubring K).subtype g := by
  refine ⟨fun ⟨hf0, hbd⟩ ↦ ?_, ?_⟩
  · refine ⟨PowerSeries.mk fun m ↦ ⟨f.coeff (m + 1), mem_intSubring_iff.mpr (hbd (m + 1))⟩, ?_⟩
    ext k; rcases k with _ | k
    · simpa using hf0
    · simp [PowerSeries.coeff_succ_X_mul]
  · rintro ⟨g, rfl⟩
    refine ⟨by simp, fun m ↦ ?_⟩
    rcases m with _ | m
    · simp
    · simpa [PowerSeries.coeff_succ_X_mul] using mem_intSubring_iff.mp (g.coeff m).2

/-- Closure of `InOneAddZInt K` under multiplication. -/
theorem InOneAddZInt.mul {K : Type*} [NormedField K] [IsUltrametricDist K] {f g : K⟦X⟧}
    (hf : InOneAddZInt K f) (hg : InOneAddZInt K g) : InOneAddZInt K (f * g) := by
  refine ⟨by rw [map_mul, hf.1, hg.1, mul_one], fun m ↦ ?_⟩
  rw [PowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ij _ ↦ ?_
  rw [norm_mul, ← mul_one (1 : ℝ)]
  exact mul_le_mul (hf.2 ij.1) (hg.2 ij.2) (norm_nonneg _) zero_le_one

/-- Closure of `InOneAddZInt K` under monomial expansion $X \mapsto X^m$ ($m \ne 0$). -/
theorem InOneAddZInt.expand {K : Type*} [NormedField K] (m : ℕ) (hm : m ≠ 0)
    {f : K⟦X⟧} (hf : InOneAddZInt K f) : InOneAddZInt K (PowerSeries.expand m hm f) :=
  ⟨by simp [hf.1], fun k ↦ by rw [PowerSeries.coeff_expand]; split_ifs <;> [exact hf.2 _; simp]⟩

/-- Closure of `InOneAddZInt K` under the residue-zero Cartier operator $\Lambda_q$. -/
theorem InOneAddZInt.cartier {K : Type*} [NormedField K] (q : ℕ)
    {f : K⟦X⟧} (hf : InOneAddZInt K f) : InOneAddZInt K (PowerSeries.cartier K q 0 f) :=
  ⟨by rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_cartier, mul_zero,
      add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, hf.1],
    fun m ↦ by rw [PowerSeries.coeff_cartier]; exact hf.2 _⟩

/-- The class $\mathcal{M}\mathcal{F}(K)$ of formal power series $f \in 1 + z K⟦z⟧$ annihilated by
a monic MOM differential operator $L \in E_{0, K}[\delta]$ of positive order whose coefficients
have Gauss norm at most $1$ and which possesses an identity-Frobenius strong Frobenius structure. -/
def MemMF (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (f : K⟦X⟧) : Prop :=
  InOneAddZ K f ∧
    ∃ (n : ℕ) (_ : NeZero n) (a : Fin n → E0K p K) (h : ℕ),
      0 < h ∧
      IsMomAtZero (fun j ↦ e0kToPS p K (a j)) ∧
      IsEpEquivalent p (eulerCompanion (fun j ↦ (a j : EK p K)))
        ((p ^ h : EK p K) • (eulerCompanion (fun j ↦ (a j : EK p K))).map
          (AnalyticElement.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero))) ∧
      (∀ j : Fin n, ‖(a j : EK p K)‖ ≤ 1) ∧
      eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0

/-- Unfolding characterization of `MemMF p K f`. -/
theorem memMF_iff (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (f : K⟦X⟧) : MemMF p K f ↔ InOneAddZ K f ∧ ∃ (n : ℕ) (_ : NeZero n) (a : Fin n → E0K p K)
      (h : ℕ), 0 < h ∧ IsMomAtZero (fun j ↦ e0kToPS p K (a j)) ∧
      IsEpEquivalent p (eulerCompanion (fun j ↦ (a j : EK p K))) ((p ^ h : EK p K) •
        (eulerCompanion (fun j ↦ (a j : EK p K))).map
          (AnalyticElement.expand (p ^ h) (pow_ne_zero h (Fact.out : p.Prime).ne_zero))) ∧
      (∀ j : Fin n, ‖(a j : EK p K)‖ ≤ 1) ∧
      eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0 := Iff.rfl

/-- Generalization of $\mathcal{M}\mathcal{F}(K)$ relative to an arbitrary $p$-Frobenius
endomorphism $\sigma : K \to K$. -/
def MemMFWith (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K]
    (σ : K →+* K) (hσ : IsFrobeniusEnd p σ) (f : K⟦X⟧) : Prop :=
  InOneAddZ K f ∧
    ∃ (n : ℕ) (_ : NeZero n) (a : Fin n → E0K p K) (h : ℕ),
      0 < h ∧
      IsMomAtZero (fun j ↦ e0kToPS p K (a j)) ∧
      IsEpEquivalent p (eulerCompanion (fun j ↦ (a j : EK p K)))
        ((p ^ h : EK p K) • (eulerCompanion (fun j ↦ (a j : EK p K))).map ((bmSigma σ hσ)^[h])) ∧
      (∀ j : Fin n, ‖(a j : EK p K)‖ ≤ 1) ∧
      eulerDiffEval (psEulerDeriv K) (fun j ↦ e0kToPS p K (a j)) f = 0

/-- When $\sigma = \mathrm{id}_K$ is a Frobenius endomorphism (in particular on any Frobenius
field), `MemMFWith p K (RingHom.id K) hσ f` coincides with `MemMF p K f`. -/
theorem memMFWith_id_iff (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] (hσ : IsFrobeniusEnd p (RingHom.id K)) (f : K⟦X⟧) :
    MemMFWith p K (RingHom.id K) hσ f ↔ MemMF p K f := by
  simp only [MemMFWith, MemMF, iterate_bmSigma_id hσ]

/-- The constant series $1$ belongs to $\mathcal{M}\mathcal{F}(K)$ (annihilated by $\delta$). -/
theorem one_memMF (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p]) [CompleteSpace K] :
    MemMF p K 1 := by
  refine ⟨by simp [InOneAddZ], 1, inferInstance, fun _ ↦ 0, 1, zero_lt_one,
    isMomAtZero_iff.mpr fun _ ↦ by simp, ?_, fun _ ↦ by simp, ?_⟩
  · have hzero : eulerCompanion (fun _ : Fin 1 ↦ ((0 : E0K p K) : EK p K)) = 0 :=
      Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp
    have hmap : (0 : Matrix (Fin 1) (Fin 1) (EK p K)).map
        (AnalyticElement.expand (p ^ 1) (pow_ne_zero 1 (Fact.out : p.Prime).ne_zero)) = 0 :=
      Matrix.ext fun _ _ ↦ by simp only [Matrix.map_apply, Matrix.zero_apply, map_zero]
    rw [hzero, hmap, smul_zero]; exact IsEpEquivalent.refl p _
  · simp [eulerDiffEval_def]

/-- The non-constant series $1 + p X \in 1 + z \mathcal{O}_K⟦z⟧$ belongs to
$\mathcal{M}\mathcal{F}(K)$, annihilated by the first-order MOM operator
$\delta - \frac{p z}{1 + p z}$ with strong Frobenius gauge $T = \frac{1 + p z}{1 + p z^p}$. -/
theorem one_add_prime_mul_X_memMF (p : ℕ) [Fact p.Prime] (K : IntermediateField ℚ_[p] ℂ_[p])
    [CompleteSpace K] :
    MemMF p K (1 + PowerSeries.C (p : K) * PowerSeries.X) := by
  have hp : p.Prime := Fact.out
  have hp_lt_C : ‖(p : ℂ_[p])‖ < 1 := PadicComplex.norm_p_lt_one p
  have hp_le_K : ‖(p : K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K p
  let A_num : K[X] := -(Polynomial.C (p : K) * Polynomial.X)
  let B_den : K[X] := 1 + Polynomial.C (p : K) * Polynomial.X
  have hB_disc : ∀ x : ℂ_[p], ‖x‖ < 1 → Polynomial.aeval x B_den ≠ 0 := fun x hx h0 ↦ by
    have heq : (1 : ℂ_[p]) + (p : ℂ_[p]) * x = 0 := by simpa [B_den] using h0
    have hlt : ‖(p : ℂ_[p]) * x‖ < 1 := by
      rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hx.le).trans_lt hp_lt_C
    have h1 := congrArg norm (eq_neg_of_add_eq_zero_left heq)
    rw [norm_one, norm_neg] at h1; exact hlt.ne h1.symm
  have hB_ne : B_den ≠ 0 := fun h0 ↦ hB_disc 0 (by simp) (by simp [h0])
  let r₀ : RatFunc K := algebraMap K[X] (RatFunc K) A_num / algebraMap K[X] (RatFunc K) B_den
  let a₀ : E0K p K :=
    ⟨AnalyticElement.ofRatFunc r₀, ofRatFunc_mem_E0K p ⟨A_num, B_den, hB_disc, rfl⟩⟩
  let uP : E0K p K := ⟨AnalyticElement.ofRatFunc (algebraMap K[X] (RatFunc K) B_den),
    ofRatFunc_mem_E0K p ⟨B_den, 1, fun _ _ ↦ by simp, by simp⟩⟩
  let numP : E0K p K := ⟨AnalyticElement.ofRatFunc (algebraMap K[X] (RatFunc K) A_num),
    ofRatFunc_mem_E0K p ⟨A_num, 1, fun _ _ ↦ by simp, by simp⟩⟩
  have huP_mul_a₀ : uP * a₀ = numP := Subtype.ext <| AnalyticElement.ext <| by
    change AmiceRing.ofRatFunc (algebraMap K[X] (RatFunc K) B_den) * AmiceRing.ofRatFunc r₀ =
      AmiceRing.ofRatFunc (algebraMap K[X] (RatFunc K) A_num)
    rw [AmiceRing.ofRatFunc_algebraMap, AmiceRing.ofRatFunc_algebraMap]
    exact AmiceRing.ofRatFunc_div_mul_ofPolynomial A_num hB_ne
  let f : K⟦X⟧ := 1 + PowerSeries.C (p : K) * PowerSeries.X
  have huP_ps : e0kToPS p K uP = f := PowerSeries.ext fun k ↦ by
    rw [coeff_e0kToPS]
    change (AmiceRing.ofRatFunc (algebraMap K[X] (RatFunc K) B_den)).coeff k = f.coeff k
    rw [AmiceRing.ofRatFunc_algebraMap, AmiceRing.coeff_ofPolynomial]
    simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, B_den, f,
      Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs <;> first | rfl | (exfalso; omega)
  have hnumP_ps : e0kToPS p K numP = -(PowerSeries.C (p : K) * PowerSeries.X) :=
    PowerSeries.ext fun k ↦ by
      rw [coeff_e0kToPS]
      change (AmiceRing.ofRatFunc (algebraMap K[X] (RatFunc K) A_num)).coeff k = _
      rw [AmiceRing.ofRatFunc_algebraMap, AmiceRing.coeff_ofPolynomial]
      simp only [Int.natCast_nonneg, ↓reduceIte, Int.toNat_natCast, A_num,
        Polynomial.coeff_neg, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        map_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      split_ifs <;> first | rfl | (exfalso; omega)
  have hf_mul_a₀ : f * e0kToPS p K a₀ = -(PowerSeries.C (p : K) * PowerSeries.X) := by
    rw [← huP_ps, ← map_mul, huP_mul_a₀, hnumP_ps]
  have ha₀_mom : PowerSeries.constantCoeff (e0kToPS p K a₀) = 0 := by
    simpa [f] using congrArg PowerSeries.constantCoeff hf_mul_a₀
  have hdf : psEulerDeriv K f = PowerSeries.C (p : K) * PowerSeries.X := by
    simp [f, map_add, Derivation.leibniz]
  have huP_norm : ‖(uP : EK p K)‖ = 1 := by
    refine le_antisymm ((norm_e0k_le_one_iff p K uP).mpr fun m ↦ ?_) ?_
    · rw [huP_ps]
      simp only [f, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      split_ifs
      · exfalso; omega
      · simp
      · simpa using hp_le_K
      · simp
    · have hc0 : uP.1.val.coeff 0 = 1 := by rw [← constantCoeff_e0kToPS, huP_ps]; simp [f]
      have hle0 := AmiceRing.norm_coeff_le_norm uP.1.val 0
      rwa [hc0, norm_one] at hle0
  have hnumP_norm : ‖(numP : EK p K)‖ ≤ 1 := (norm_e0k_le_one_iff p K numP).mpr fun m ↦ by
    rw [hnumP_ps, map_neg, norm_neg, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs
    · simpa using hp_le_K
    · simp
  have ha₀_norm : ‖(a₀ : EK p K)‖ ≤ 1 := by
    have hm := congrArg (fun x : E0K p K ↦ ‖(x : EK p K)‖) huP_mul_a₀
    rw [Subalgebra.coe_mul, norm_mul, huP_norm, one_mul] at hm; exact hm ▸ hnumP_norm
  refine ⟨by simp [InOneAddZ], 1, inferInstance, fun _ ↦ a₀, 1, zero_lt_one,
    isMomAtZero_iff.mpr fun _ ↦ ha₀_mom, IsEKEquivalent.isEpEquivalent p ?_, fun _ ↦ ha₀_norm, ?_⟩
  · let u : EK p K := uP.1
    let v : EK p K := AnalyticElement.expand p hp.ne_zero u
    have hu_ne : u ≠ 0 := fun h0 ↦ by
      have h1 : ‖u‖ = 1 := huP_norm; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have hv_ne : v ≠ 0 := fun h0 ↦ by
      have h1 : ‖v‖ = 1 := (AnalyticElement.norm_expand p hp.ne_zero u).trans huP_norm
      rw [h0, norm_zero] at h1; exact zero_ne_one h1
    let tU : (EK p K)ˣ := Units.mk0 (u / v) (div_ne_zero hu_ne hv_ne)
    refine ⟨⟨Matrix.of fun _ _ ↦ (tU : EK p K), Matrix.of fun _ _ ↦ (↑tU⁻¹ : EK p K),
      Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp [Matrix.mul_apply],
      Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; simp [Matrix.mul_apply]⟩, ?_⟩
    have hdu : AnalyticElement.eulerDeriv u = -numP.1 := by
      change (⟨AnalyticElement.eulerDeriv uP.1, eulerDeriv_mem_E0K p uP.2⟩ : E0K p K).1 =
        (-numP : E0K p K).1
      refine congrArg Subtype.val (e0kToPS_injective p K ?_)
      rw [e0kToPS_eulerDeriv, huP_ps, hdf, map_neg, hnumP_ps, neg_neg]
    have hdv : AnalyticElement.eulerDeriv v =
        (p : EK p K) * AnalyticElement.expand p hp.ne_zero (-numP.1) := by
      dsimp [v]; rw [eulerDeriv_expand, hdu]
    have ha_u : u * a₀.1 = numP.1 := congrArg Subtype.val huP_mul_a₀
    have ha_v : v * AnalyticElement.expand p hp.ne_zero a₀.1 =
        AnalyticElement.expand p hp.ne_zero numP.1 := by dsimp [v]; rw [← map_mul, ha_u]
    refine Matrix.ext fun i j ↦ ?_; fin_cases i; fin_cases j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply,
      Fin.sum_univ_one, Fin.val_zero, eulerCompanion_apply, show ¬ (0 : ℕ) + 1 < 1 by omega,
      ↓reduceIte, pow_one, Matrix.smul_apply, smul_eq_mul, map_neg]
    change AnalyticElement.eulerDeriv (u / v) =
      -a₀.1 * (u / v) - (u / v) * ((p : EK p K) * -AnalyticElement.expand p hp.ne_zero a₀.1)
    have hquot : v ^ 2 * AnalyticElement.eulerDeriv (u / v) =
        v * AnalyticElement.eulerDeriv u - u * AnalyticElement.eulerDeriv v := by
      have h1 := congrArg AnalyticElement.eulerDeriv (mul_div_cancel₀ u hv_ne)
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
      calc v ^ 2 * AnalyticElement.eulerDeriv (u / v)
          = v * (v * AnalyticElement.eulerDeriv (u / v)) := by ring
        _ = v * (AnalyticElement.eulerDeriv u - u / v * AnalyticElement.eulerDeriv v) := by
              rw [eq_sub_of_add_eq h1]
        _ = _ := by rw [mul_sub, ← mul_assoc, mul_div_cancel₀ _ hv_ne]
    apply mul_left_cancel₀ (pow_ne_zero 2 hv_ne)
    rw [hquot, hdu, hdv, map_neg, ← ha_v, ← ha_u]
    have hdiv : v * (u / v) = u := mul_div_cancel₀ u hv_ne
    calc v * -(u * a₀.1) - u * ((p : EK p K) * -(v * AnalyticElement.expand p hp.ne_zero a₀.1))
        = v * (-(v * (u / v) * a₀.1) +
            (v * (u / v)) * (p : EK p K) * AnalyticElement.expand p hp.ne_zero a₀.1) := by
            rw [hdiv]; ring
      _ = _ := by ring
  · rw [eulerDiffEval_def, Fin.sum_univ_one, Function.iterate_one, Fin.val_zero,
      Function.iterate_zero_apply, mul_comm (e0kToPS p K a₀) f, hf_mul_a₀, hdf, add_neg_cancel]

end NormalizedSeriesAndMF

end Papers.arxiv_2502_00768
