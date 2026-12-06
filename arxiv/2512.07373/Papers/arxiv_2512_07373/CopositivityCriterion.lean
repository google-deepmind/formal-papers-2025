module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisenda Feliu, Joan Ferrer, Máté L.
   Telek, "Copositivity, discriminants and nonseparable signed supports", arXiv:2512.07373 (v3),
   https://arxiv.org/abs/2512.07373. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07373.ToricClosure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.Independent
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences

/-!
# Copositivity Criterion along Viro Paths and Simplex Barycentric Normalization

Unconditional formalization of the Viro-path copositivity criterion (Thm. 2.9, Cor. 2.10, Thm. A,
Rmk. 2.11), threshold characterization, and simplex normalization under standard Lean axioms.
Source: Feliu, Ferrer, Telek, *Copositivity, discriminants and nonseparable signed supports*,
`arXiv:2512.07373v3` (`main.tex`, updated 2026-07-07).

- Eqs. (2.16)–(2.17) (`main.tex:663-670`): `IsLiftingHeight`, `unitNegHeight`, `viroCoeff`,
  `viroSignomial`, `viroLaurent`.
- Theorem 2.9 (`main.tex:677-693`): `thm_criterion_copositivity`,
  `copositivity_criterion_signomial`, `thm_criterion_copositivity_of_signomial`,
  `thm_criterion_copositivity_laurent`, `allFaces_copositivity_criterion`,
  `posZeroSet_viroSignomial_nonempty_threshold`, `example_thm_criterion_open_interval_erratum`.
- Theorem A (`main.tex:249-254`): `thm_alphabetic_criterion`,
  `thm_alphabetic_criterion_laurent`.
- Corollary 2.10 (`main.tex:756-764`): `cor_copositivity_interior`,
  `cor_copositivity_interior_signomial`, `cor_copositivity_interior_int`,
  `posZeroSet_viroSignomial_nonempty_eq_Ici_of_relint`.
- Remark 2.11 (`main.tex:771-786`): `barycentricCoords`, `inv_hatMatrix_mul_critMatrix_pos`,
  `inv_hatMatrix_mul_critMatrix_neg`, `simplexNormalizeEquiv`.
- **Formalization notes**: Thm. 2.9(i) (`main.tex:690`) gives $(t_*, \infty) \subseteq N \subseteq
  [t_*, \infty)$ and $\inf N = t_*$; equality $[t_*, \infty) = N$ holds under $\mathcal{A}_-
  \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$, whereas
  `example_thm_criterion_open_interval_erratum` gives $(x_1 - 1)^2 + x_2$ ($t_* = 1$, $V_{>0}(f_1) =
  \varnothing$).
-/

public section

open Set Filter Topology Finset
open scoped BigOperators Pointwise Matrix

namespace Papers.arxiv_2512_07373

/-! ### 1. Height functions, Viro paths, and signomial/Laurent bridges -/

section ViroPaths

/-- A height function $h \colon I \to \mathbb{R}$ **lifts** $B \subseteq I$ if $h(a) > 0$ on $B$
and $h(a) = 0$ outside $B$ (`main.tex:663-666`). -/
def IsLiftingHeight {I : Type*} (B : Set I) (h : I → ℝ) : Prop :=
  (∀ a ∈ B, 0 < h a) ∧ ∀ a ∉ B, h a = 0

theorem isLiftingHeight_def {I : Type*} (B : Set I) (h : I → ℝ) :
    IsLiftingHeight B h = ((∀ a ∈ B, 0 < h a) ∧ ∀ a ∉ B, h a = 0) := by rfl

@[simp, grind =] theorem isLiftingHeight_iff {I : Type*} {B : Set I} {h : I → ℝ} :
    IsLiftingHeight B h ↔ (∀ a ∈ B, 0 < h a) ∧ ∀ a ∉ B, h a = 0 := Iff.rfl

theorem isLiftingHeight_intCast_iff {I : Type*} {B : Set I} {h : I → ℤ} :
    IsLiftingHeight B (fun a ↦ (h a : ℝ)) ↔ (∀ a ∈ B, 0 < h a) ∧ ∀ a ∉ B, h a = 0 := by
  simp only [isLiftingHeight_iff, Int.cast_pos, Int.cast_eq_zero]

theorem isLiftingHeight_intCast {I : Type*} {B : Set I} {h : I → ℤ}
    (hpos : ∀ a ∈ B, 0 < h a) (hzero : ∀ a ∉ B, h a = 0) :
    IsLiftingHeight B (fun a ↦ (h a : ℝ)) := isLiftingHeight_intCast_iff.mpr ⟨hpos, hzero⟩

/-- Canonical unit height function taking value $1$ on $\mathcal{A}_-$ and $0$ outside. -/
def unitNegHeight {α : Type*} [DecidableEq α] (Apos Aneg : Finset α) (a : ↑(Apos ∪ Aneg)) : ℝ :=
  if a.1 ∈ Aneg then 1 else 0

theorem unitNegHeight_def {α : Type*} [DecidableEq α] (Apos Aneg : Finset α)
    (a : ↑(Apos ∪ Aneg)) : unitNegHeight Apos Aneg a = if a.1 ∈ Aneg then 1 else 0 := by rfl

@[simp] theorem unitNegHeight_of_mem {α : Type*} [DecidableEq α] {Apos Aneg : Finset α}
    {a : ↑(Apos ∪ Aneg)} (ha : a.1 ∈ Aneg) : unitNegHeight Apos Aneg a = 1 :=
  unitNegHeight_def Apos Aneg a ▸ ite_eq_left_iff.mpr fun h ↦ absurd ha h

@[simp] theorem unitNegHeight_of_notMem {α : Type*} [DecidableEq α] {Apos Aneg : Finset α}
    {a : ↑(Apos ∪ Aneg)} (ha : a.1 ∉ Aneg) : unitNegHeight Apos Aneg a = 0 :=
  unitNegHeight_def Apos Aneg a ▸ ite_eq_right_iff.mpr fun h ↦ absurd h ha

theorem isLiftingHeight_unitNegHeight {α : Type*} [DecidableEq α] (Apos Aneg : Finset α) :
    IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} (unitNegHeight Apos Aneg) :=
  ⟨fun _ ha ↦ (unitNegHeight_of_mem ha).symm ▸ zero_lt_one, fun _ ha ↦ unitNegHeight_of_notMem ha⟩

/-- Viro coefficient path $(c \star t^h)_a = c_a t^{h(a)}$. -/
noncomputable def viroCoeff {I : Type*} (c h : I → ℝ) (t : ℝ) : I → ℝ := fun a ↦ c a * t ^ (h a)

theorem viroCoeff_def {I : Type*} (c h : I → ℝ) (t : ℝ) :
    viroCoeff c h t = fun a ↦ c a * t ^ (h a) := by rfl

@[simp, grind =] theorem viroCoeff_apply {I : Type*} (c h : I → ℝ) (t : ℝ) (a : I) :
    viroCoeff c h t a = c a * t ^ (h a) := by rfl

@[simp] theorem viroCoeff_one {I : Type*} (c h : I → ℝ) : viroCoeff c h 1 = c := by
  ext a; rw [viroCoeff_apply, Real.one_rpow, mul_one]

theorem viroCoeff_intCast {I : Type*} (c : I → ℝ) (h : I → ℤ) (t : ℝ) (a : I) :
    viroCoeff c (fun x ↦ (h x : ℝ)) t a = c a * t ^ (h a) := by
  rw [viroCoeff_apply, Real.rpow_intCast]

theorem viroCoeff_mem_posCoeffOrthant {I : Type*} {c : I → ℝ} (hc : c ∈ posCoeffOrthant I)
    (h : I → ℝ) {t : ℝ} (ht : 0 < t) : viroCoeff c h t ∈ posCoeffOrthant I :=
  mem_posCoeffOrthant_iff.mpr fun a ↦
    mul_pos (mem_posCoeffOrthant_iff.mp hc a) (Real.rpow_pos_of_pos ht (h a))

/-- Viro signomial $f_t$ along $c \star t^h$ on $\mathcal{A}_+, \mathcal{A}_-$. -/
noncomputable def viroSignomial {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ))
    (c h : ↑(Apos ∪ Aneg) → ℝ) (t : ℝ) : RealSignomial n :=
  signomialOfNonsigned Apos Aneg (viroCoeff c h t)

theorem viroSignomial_def {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ))
    (c h : ↑(Apos ∪ Aneg) → ℝ) (t : ℝ) :
    viroSignomial Apos Aneg c h t = signomialOfNonsigned Apos Aneg (viroCoeff c h t) := by rfl

@[simp] theorem viroSignomial_one {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ))
    (c h : ↑(Apos ∪ Aneg) → ℝ) : viroSignomial Apos Aneg c h 1 = signomialOfNonsigned Apos Aneg c :=
  by rw [viroSignomial_def, viroCoeff_one]

theorem hasSignedSupport_viroSignomial {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    (h : ↑(Apos ∪ Aneg) → ℝ) {t : ℝ} (ht : 0 < t) :
    HasSignedSupport (viroSignomial Apos Aneg c h t) Apos Aneg :=
  hasSignedSupport_signomialOfNonsigned hdisj (viroCoeff_mem_posCoeffOrthant hc h ht)

/-- Real Laurent polynomial on $\mathcal{A}_+, \mathcal{A}_- \subseteq \mathbb{Z}^n$. -/
noncomputable def laurentOfNonsigned {n : ℕ} [DecidableEq (Fin n → ℤ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (c : ↑(Apos ∪ Aneg) → ℝ) : LaurentPoly n ℝ :=
  ∑ a : ↑(Apos ∪ Aneg), AddMonoidAlgebra.single a.1 ((if a.1 ∈ Apos then (1 : ℝ) else -1) * c a)

theorem laurentOfNonsigned_def {n : ℕ} [DecidableEq (Fin n → ℤ)] (Apos Aneg : Finset (Fin n → ℤ))
    (c : ↑(Apos ∪ Aneg) → ℝ) : laurentOfNonsigned Apos Aneg c = ∑ a : ↑(Apos ∪ Aneg),
      AddMonoidAlgebra.single a.1 ((if a.1 ∈ Apos then (1 : ℝ) else -1) * c a) := by rfl

/-- Viro Laurent polynomial $f_t \in \mathbb{R}[x_1^{\pm 1}, \dots, x_n^{\pm 1}]$. -/
noncomputable def viroLaurent {n : ℕ} [DecidableEq (Fin n → ℤ)] (Apos Aneg : Finset (Fin n → ℤ))
    (c h : ↑(Apos ∪ Aneg) → ℝ) (t : ℝ) : LaurentPoly n ℝ :=
  laurentOfNonsigned Apos Aneg (viroCoeff c h t)

theorem viroLaurent_def {n : ℕ} [DecidableEq (Fin n → ℤ)] (Apos Aneg : Finset (Fin n → ℤ))
    (c h : ↑(Apos ∪ Aneg) → ℝ) (t : ℝ) :
    viroLaurent Apos Aneg c h t = laurentOfNonsigned Apos Aneg (viroCoeff c h t) := by rfl

@[simp] theorem viroLaurent_one {n : ℕ} [DecidableEq (Fin n → ℤ)] (Apos Aneg : Finset (Fin n → ℤ))
    (c h : ↑(Apos ∪ Aneg) → ℝ) : viroLaurent Apos Aneg c h 1 = laurentOfNonsigned Apos Aneg c := by
  rw [viroLaurent_def, viroCoeff_one]

private lemma mem_castSupport_union_iff {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {A B : Finset (Fin n → ℤ)} {y : Fin n → ℝ} :
    y ∈ castSupport A ∪ castSupport B ↔ ∃ a ∈ A ∪ B, castExp a = y := by
  simp only [Finset.mem_union, mem_castSupport_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨a, ha, e⟩ ↦ ⟨a, Or.inl ha, e⟩) (fun ⟨a, ha, e⟩ ↦ ⟨a, Or.inr ha, e⟩),
    fun ⟨a, ha, e⟩ ↦ ha.elim (fun h ↦ Or.inl ⟨a, h, e⟩) (fun h ↦ Or.inr ⟨a, h, e⟩)⟩

/-- Transfer of functions on $\mathcal{A}_+ \cup \mathcal{A}_-$ to cast exponents. -/
noncomputable def castSignedFun {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) {R : Type*} (f : ↑(Apos ∪ Aneg) → R)
    (x : ↑(castSupport Apos ∪ castSupport Aneg)) : R :=
  let hx := mem_castSupport_union_iff.mp x.2; f ⟨hx.choose, hx.choose_spec.1⟩

theorem castSignedFun_castExp {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) {R : Type*} (f : ↑(Apos ∪ Aneg) → R) (a : Fin n → ℤ)
    (ha : a ∈ Apos ∪ Aneg) (hx : castExp a ∈ castSupport Apos ∪ castSupport Aneg) :
    castSignedFun Apos Aneg f ⟨castExp a, hx⟩ = f ⟨a, ha⟩ := by
  dsimp [castSignedFun]; congr 1
  exact Subtype.ext (castExp_injective n (mem_castSupport_union_iff.mp hx).choose_spec.2)

theorem castSignedFun_mem_posCoeffOrthant {n : ℕ} [DecidableEq (Fin n → ℤ)]
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℤ)} {c : ↑(Apos ∪ Aneg) → ℝ}
    (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg)) :
    castSignedFun Apos Aneg c ∈ posCoeffOrthant ↑(castSupport Apos ∪ castSupport Aneg) :=
  mem_posCoeffOrthant_iff.mpr fun _ ↦ mem_posCoeffOrthant_iff.mp hc _

theorem isLiftingHeight_castSignedFun {n : ℕ} [DecidableEq (Fin n → ℤ)]
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℤ)} {h : ↑(Apos ∪ Aneg) → ℝ}
    (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    IsLiftingHeight {x : ↑(castSupport Apos ∪ castSupport Aneg) | x.1 ∈ castSupport Aneg}
      (castSignedFun Apos Aneg h) := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨b, hb, heq⟩ := mem_castSupport_iff.mp hx
    rw [show x = ⟨castExp b, heq.symm ▸ x.2⟩ from Subtype.ext heq.symm,
      castSignedFun_castExp _ _ _ _ (Finset.mem_union_right Apos hb)]
    exact hh.1 ⟨b, Finset.mem_union_right Apos hb⟩ hb
  · obtain ⟨a, ha, heq⟩ := mem_castSupport_union_iff.mp x.2
    rw [show x = ⟨castExp a, heq.symm ▸ x.2⟩ from Subtype.ext heq.symm,
      castSignedFun_castExp _ _ _ _ ha]
    exact hh.2 ⟨a, ha⟩ fun h' ↦
      hx (by rw [Set.mem_ofPred_eq, ← heq]; exact mem_castSupport_castExp_iff.mpr h')

theorem laurentToSignomial_single {n : ℕ} (a : Fin n → ℤ) (r : ℝ) :
    laurentToSignomial (AddMonoidAlgebra.single a r) = Finsupp.single (castExp a) r := by
  refine evalSignomial_eq_on_posOrthant_iff.mp fun x _ ↦ ?_
  rw [evalSignomial_laurentToSignomial, evalLaurent_def, evalSignomial_single]
  change (Finsupp.single a r).sum (fun b coeff ↦ coeff * zpowMonomial b x) =
    r * Signomial.monomialRpow (castExp a) x
  simp [castExp_def, monomialRpow_intCast]

theorem laurentToSignomial_laurentOfNonsigned {n : ℕ} [DecidableEq (Fin n → ℤ)]
    [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℤ)) (c : ↑(Apos ∪ Aneg) → ℝ) :
    laurentToSignomial (laurentOfNonsigned Apos Aneg c) = signomialOfNonsigned
      (castSupport Apos) (castSupport Aneg) (castSignedFun Apos Aneg c) := by
  rw [laurentOfNonsigned_def, map_sum, signomialOfNonsigned_def]
  simp_rw [laurentToSignomial_single]
  refine Finset.sum_bij (fun a _ ↦ ⟨castExp a.1, mem_castSupport_union_iff.mpr ⟨a.1, a.2, rfl⟩⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a b _ _ h ↦ Subtype.ext (castExp_injective n (Subtype.ext_iff.mp h)))
    (fun y _ ↦ let ⟨a, ha, e⟩ := mem_castSupport_union_iff.mp y.2
      ⟨⟨a, ha⟩, Finset.mem_univ _, Subtype.ext e⟩) fun a _ ↦ ?_
  rw [castSignedFun_castExp Apos Aneg c a.1 a.2, signVec_def]
  split_ifs with h1 h2 h3 <;> first
    | rfl | exact absurd (mem_castSupport_castExp_iff.mpr h1) h2
    | exact absurd (mem_castSupport_castExp_iff.mp h3) h1

theorem laurentToSignomial_viroLaurent {n : ℕ} [DecidableEq (Fin n → ℤ)]
    [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℤ)) (c h : ↑(Apos ∪ Aneg) → ℝ)
    (t : ℝ) : laurentToSignomial (viroLaurent Apos Aneg c h t) =
      viroSignomial (castSupport Apos) (castSupport Aneg)
        (castSignedFun Apos Aneg c) (castSignedFun Apos Aneg h) t := by
  rw [viroLaurent_def, laurentToSignomial_laurentOfNonsigned, viroSignomial_def]; rfl

end ViroPaths

/-! ### 2. Unconditional copositivity criterion along Viro paths -/

section CopositivityCriterion

private lemma supportHull_union_eq_left {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {A B : Finset (Fin n → ℝ)} (hsub : (B : Set (Fin n → ℝ)) ⊆ supportHull A) :
    supportHull (A ∪ B) = supportHull A :=
  Set.Subset.antisymm (supportHull_def (A ∪ B) ▸ convexHull_min
      (fun _ hx ↦ (Finset.mem_union.mp hx).elim (subset_supportHull A ·) (hsub ·))
      (isPolytope_supportHull A).convex)
    (by rw [supportHull_def, supportHull_def]
        exact convexHull_mono (Finset.coe_subset.mpr Finset.subset_union_left))

private lemma supportHull_truncSupport_eq_face {n : ℕ} {A : Finset (Fin n → ℝ)}
    {F : Set (Fin n → ℝ)} (hF : Convex.IsFace (supportHull A) F) :
    supportHull (truncSupport A F) = F := let hP := isPolytope_supportHull A
  Set.Subset.antisymm (supportHull_def (truncSupport A F) ▸ convexHull_min
      (fun _ hx ↦ (mem_truncSupport_iff.mp hx).2) (hF.convex hP.convex))
    (by rw [supportHull_def]
        exact (hF.eq_convexHull_extremePoints hP).le.trans (convexHull_mono (𝕜 := ℝ)
          fun _ ⟨hx, hF'⟩ ↦ mem_truncSupport_iff.mpr
            ⟨polytopeVertices_supportHull_subset A (mem_polytopeVertices_iff.mpr hx), hF'⟩))

private lemma truncation_truncation_of_subset {n : ℕ} (f : RealSignomial n)
    {Γ Γ' : Set (Fin n → ℝ)} (hsub : Γ' ⊆ Γ) :
    truncation (truncation f Γ) Γ' = truncation f Γ' := by
  ext a; by_cases ha : a ∈ Γ'
  · rw [truncation_apply_of_mem _ ha, truncation_apply_of_mem _ (hsub ha),
      truncation_apply_of_mem _ ha]
  · rw [truncation_apply_of_notMem _ ha, truncation_apply_of_notMem _ ha]

/-- Smallest face $\Gamma = \mathrm{carrier}(\mathcal{A}_-)$ of $\mathrm{conv}(\mathcal{A})$. -/
def negCarrierFace {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) :
    Set (Fin n → ℝ) := Convex.faceCarrier (supportHull (Apos ∪ Aneg)) (Aneg : Set (Fin n → ℝ))

theorem negCarrierFace_def {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) :
    negCarrierFace Apos Aneg =
      Convex.faceCarrier (supportHull (Apos ∪ Aneg)) (Aneg : Set (Fin n → ℝ)) := by rfl

theorem isFace_negCarrierFace {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) :
    Convex.IsFace (supportHull (Apos ∪ Aneg)) (negCarrierFace Apos Aneg) :=
  Convex.isFace_faceCarrier (isPolytope_supportHull (Apos ∪ Aneg))
    ((Finset.coe_subset.mpr Finset.subset_union_right).trans (subset_supportHull (Apos ∪ Aneg)))

theorem subset_negCarrierFace {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) :
    (Aneg : Set (Fin n → ℝ)) ⊆ negCarrierFace Apos Aneg := Convex.subset_faceCarrier _ _

/-- Faces $\Gamma'$ of $\mathrm{carrier}(\mathcal{A}_-)$ meeting $\mathcal{A}_-$. -/
def negActiveFaces {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) :
    Set (Set (Fin n → ℝ)) :=
  {Γ' | Convex.IsFace (negCarrierFace Apos Aneg) Γ' ∧ (Γ' ∩ (Aneg : Set (Fin n → ℝ))).Nonempty}

theorem negActiveFaces_def {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ)) :
    negActiveFaces Apos Aneg = {Γ' | Convex.IsFace (negCarrierFace Apos Aneg) Γ' ∧
      (Γ' ∩ (Aneg : Set (Fin n → ℝ))).Nonempty} := by rfl

@[simp, grind =] theorem mem_negActiveFaces_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {Γ' : Set (Fin n → ℝ)} :
    Γ' ∈ negActiveFaces Apos Aneg ↔ Convex.IsFace (negCarrierFace Apos Aneg) Γ' ∧
      (Γ' ∩ (Aneg : Set (Fin n → ℝ))).Nonempty := Iff.rfl

/-- Critical parameter set $S$ over active faces $\Gamma' \in J$. -/
def critParamSet {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ))
    (c h : ↑(Apos ∪ Aneg) → ℝ) : Set ℝ :=
  ⋃ Γ' ∈ negActiveFaces Apos Aneg, {t : ℝ | 0 < t ∧ ∃ x ∈ Signomial.posOrthant n,
    critSystem (truncSupport Apos Γ') (truncSupport Aneg Γ')
      (restrictSignedCoeff Γ' (viroCoeff c h t)) x = 0}

theorem critParamSet_def {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ))
    (c h : ↑(Apos ∪ Aneg) → ℝ) :
    critParamSet Apos Aneg c h = ⋃ Γ' ∈ negActiveFaces Apos Aneg,
      {t : ℝ | 0 < t ∧ ∃ x ∈ Signomial.posOrthant n,
        critSystem (truncSupport Apos Γ') (truncSupport Aneg Γ')
          (restrictSignedCoeff Γ' (viroCoeff c h t)) x = 0} := by rfl

theorem mem_critParamSet_iff_posSingSet {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {c h : ↑(Apos ∪ Aneg) → ℝ} {t : ℝ} :
    t ∈ critParamSet Apos Aneg c h ↔ 0 < t ∧ ∃ Γ' ∈ negActiveFaces Apos Aneg,
      (posSingSet (truncation (viroSignomial Apos Aneg c h t) Γ')).Nonempty := by
  simp only [critParamSet_def, Set.mem_iUnion, Set.mem_ofPred_eq]
  refine ⟨fun ⟨Γ', hΓ', ht, x, hx, hc⟩ ↦ ?_, fun ⟨ht, Γ', hΓ', x, hx_s⟩ ↦ ?_⟩
  · rw [critSystem_eq_zero_iff hx, signomialOfNonsigned_restrictSignedCoeff,
      ← viroSignomial_def] at hc; exact ⟨ht, Γ', hΓ', x, hc⟩
  · have hx := (mem_posSingSet_iff.mp hx_s).1
    rw [viroSignomial_def, ← signomialOfNonsigned_restrictSignedCoeff,
      ← critSystem_eq_zero_iff hx] at hx_s; exact ⟨Γ', hΓ', ht, x, hx, hx_s⟩

private lemma restrictSignedCoeff_viroCoeff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (Γ : Set (Fin n → ℝ)) (c h : ↑(Apos ∪ Aneg) → ℝ) (t : ℝ) :
    restrictSignedCoeff Γ (viroCoeff c h t) =
      viroCoeff (restrictSignedCoeff Γ c) (restrictSignedCoeff Γ h) t := by
  ext a; simp only [restrictSignedCoeff_apply, viroCoeff_apply]

/-- Strict decrease of $f_t^{\Gamma'}(x)$ in $t > 0$ for $\Gamma' \in J$. -/
theorem eval_truncation_viroSignomial_strictAnti {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h)
    {Γ' : Set (Fin n → ℝ)} (hΓ'_neg : (Γ' ∩ (Aneg : Set (Fin n → ℝ))).Nonempty)
    {t t' : ℝ} (ht : 0 < t) (htt' : t < t') {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
    evalSignomial (truncation (viroSignomial Apos Aneg c h t') Γ') x <
      evalSignomial (truncation (viroSignomial Apos Aneg c h t) Γ') x := by
  have hc' := mem_posCoeffOrthant_iff.mp hc
  have hdisj' : Disjoint (truncSupport Apos Γ') (truncSupport Aneg Γ') := Finset.disjoint_left.mpr
    fun _ h₁ h₂ ↦ Finset.disjoint_left.mp hdisj
      (mem_truncSupport_iff.mp h₁).1 (mem_truncSupport_iff.mp h₂).1
  have hpos_sum (s : ℝ) : (∑ a : ↑(truncSupport Apos Γ'), restrictSignedCoeff Γ' (viroCoeff c h s)
        ⟨a.1, Finset.mem_union_left _ a.2⟩ * Signomial.monomialRpow a.1 x) =
      ∑ a : ↑(truncSupport Apos Γ'), c ⟨a.1, Finset.mem_union_left _
        (mem_truncSupport_iff.mp a.2).1⟩ * Signomial.monomialRpow a.1 x :=
    Finset.sum_congr rfl fun a _ ↦ by
      have ha_p := (mem_truncSupport_iff.mp a.2).1
      rw [restrictSignedCoeff_apply, viroCoeff_apply, hh.2 ⟨a.1, Finset.mem_union_left _ ha_p⟩
        (Finset.disjoint_left.mp hdisj ha_p), Real.rpow_zero, mul_one]
  rw [viroSignomial_def, viroSignomial_def, ← signomialOfNonsigned_restrictSignedCoeff,
    ← signomialOfNonsigned_restrictSignedCoeff, evalSignomial_signomialOfNonsigned hdisj',
    evalSignomial_signomialOfNonsigned hdisj', hpos_sum t', hpos_sum t]
  obtain ⟨b₀, hb₀Γ', hb₀_neg⟩ := hΓ'_neg
  refine sub_lt_sub_left (Finset.sum_lt_sum (fun b _ ↦ ?_)
    ⟨⟨b₀, mem_truncSupport_iff.mpr ⟨hb₀_neg, hb₀Γ'⟩⟩, Finset.mem_univ _, ?_⟩) _
  · have hb_n := (mem_truncSupport_iff.mp b.2).1
    simp only [restrictSignedCoeff_apply, viroCoeff_apply]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ht.le htt'.le
      (hh.1 ⟨b.1, Finset.mem_union_right _ hb_n⟩ hb_n).le) (hc' _).le)
      (Signomial.monomialRpow_pos b.1 hx).le
  · simp only [restrictSignedCoeff_apply, viroCoeff_apply]
    exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow ht.le htt'
      (hh.1 ⟨b₀, Finset.mem_union_right _ hb₀_neg⟩ hb₀_neg)) (hc' _))
      (Signomial.monomialRpow_pos b₀ hx)

private lemma truncation_viroSignomial_supportHull {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c h : ↑(Apos ∪ Aneg) → ℝ) (t : ℝ) :
    truncation (viroSignomial Apos Aneg c h t) (supportHull (Apos ∪ Aneg)) =
      viroSignomial Apos Aneg c h t := by
  ext a; by_cases ha : a ∈ supportHull (Apos ∪ Aneg)
  · exact truncation_apply_of_mem _ ha
  · rw [truncation_apply_of_notMem _ ha, viroSignomial_def,
      signomialOfNonsigned_apply_of_notMem _ fun hm ↦ ha (subset_supportHull _ hm)]

/-- Strict decrease of $f_t(x)$ in $t > 0$ when $\mathcal{A}_- \neq \varnothing$. -/
theorem eval_viroSignomial_strictAnti {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hneg : Aneg.Nonempty)
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h)
    {t t' : ℝ} (ht : 0 < t) (htt' : t < t') {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
    evalSignomial (viroSignomial Apos Aneg c h t') x <
      evalSignomial (viroSignomial Apos Aneg c h t) x := by
  obtain ⟨b, hb⟩ := hneg
  rw [← truncation_viroSignomial_supportHull Apos Aneg c h t',
    ← truncation_viroSignomial_supportHull Apos Aneg c h t]
  exact eval_truncation_viroSignomial_strictAnti hdisj hc hh
    ⟨b, subset_supportHull _ (Finset.mem_union_right _ hb), hb⟩ ht htt' hx

/-- Negativity propagation from $f_t^{\Gamma'}(x) \le 0$ ($t < t'$) to $f_{t'}^\Gamma, f_{t'}$. -/
theorem exists_eval_truncation_viroSignomial_neg_of_lt {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h)
    {Γ' : Set (Fin n → ℝ)} (hΓ' : Γ' ∈ negActiveFaces Apos Aneg)
    {t t' : ℝ} (ht : 0 < t) (htt' : t < t') {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n)
    (hle : evalSignomial (truncation (viroSignomial Apos Aneg c h t) Γ') x ≤ 0) :
    (∃ y ∈ Signomial.posOrthant n, evalSignomial
        (truncation (viroSignomial Apos Aneg c h t') (negCarrierFace Apos Aneg)) y < 0) ∧
    (∃ z ∈ Signomial.posOrthant n, evalSignomial (viroSignomial Apos Aneg c h t') z < 0) := by
  have hlt := (eval_truncation_viroSignomial_strictAnti hdisj hc hh hΓ'.2 ht htt' hx).trans_le hle
  have hΓ := isFace_negCarrierFace Apos Aneg
  have hΓ'_ne : Γ'.Nonempty := hΓ'.2.mono Set.inter_subset_left
  have hf := hasSignedSupport_viroSignomial hdisj hc h (ht.trans htt')
  have htr := truncation_truncation_of_subset (viroSignomial Apos Aneg c h t') hΓ'.1.subset
  obtain ⟨y, hy, hsy⟩ := exists_posOrthant_sign_eq_truncation
    (hf.truncation (negCarrierFace Apos Aneg))
    (by rw [← truncSupport_union, supportHull_truncSupport_eq_face hΓ]; exact hΓ'.1) hΓ'_ne hx
    (htr ▸ hlt.ne)
  obtain ⟨z, hz, hsz⟩ := exists_posOrthant_sign_eq_truncation hf
    (hΓ.trans (isPolytope_supportHull (Apos ∪ Aneg)) hΓ'.1) hΓ'_ne hx hlt.ne
  rw [htr, Real.sign_of_neg hlt] at hsy; rw [Real.sign_of_neg hlt] at hsz
  have hneg_s {v : ℝ} (hs : (-1 : ℝ) = Real.sign v) : v < 0 := by_contra fun hnn ↦ by
    rcases lt_or_eq_of_le (not_lt.mp hnn) with hgt | heq <;>
      [rw [Real.sign_of_pos hgt] at hs; rw [← heq, Real.sign_zero] at hs] <;> norm_num at hs
  exact ⟨⟨y, hy, hneg_s hsy⟩, ⟨z, hz, hneg_s hsz⟩⟩

/-- Splitting a sum over `↑(Apos ∪ Aneg)` into sums over `↑Apos` and `↑Aneg` when disjoint. -/
theorem split_union_sum {α : Type*} [DecidableEq α] {Apos Aneg : Finset α}
    (hdisj : Disjoint Apos Aneg) (g : ↑(Apos ∪ Aneg) → ℝ) :
    ∑ u : ↑(Apos ∪ Aneg), g u = (∑ a : ↑Apos, g ⟨a.1, Finset.mem_union_left _ a.2⟩) +
      ∑ b : ↑Aneg, g ⟨b.1, Finset.mem_union_right _ b.2⟩ := by
  let fext : α → ℝ := fun z ↦ if hz : z ∈ Apos ∪ Aneg then g ⟨z, hz⟩ else 0
  have hsub (S : Finset α) (hS : S ⊆ Apos ∪ Aneg) :
      ∑ s : ↑S, g ⟨s.1, hS s.2⟩ = ∑ z ∈ S, fext z := by
    rw [← Finset.sum_attach S fext]
    exact Finset.sum_congr rfl fun s _ ↦ by
      dsimp [fext]; split_ifs with h; exacts [rfl, absurd (hS s.2) h]
  rw [show ∑ u : ↑(Apos ∪ Aneg), g u = ∑ u : ↑(Apos ∪ Aneg), g ⟨u.1, Finset.Subset.rfl u.2⟩
      from rfl, hsub _ Finset.Subset.rfl, hsub Apos Finset.subset_union_left,
    hsub Aneg Finset.subset_union_right, Finset.sum_union hdisj]

/-- Any nonempty face on which `viroSignomial` attains a nonpositive value on `posOrthant n`
meets `Aneg`, assuming all vertices of `supportHull (Apos ∪ Aneg)` lie in `Apos`. -/
theorem face_meets_neg_of_eval_le_zero {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)}
    (hvert : polytopeVertices (supportHull (Apos ∪ Aneg)) ⊆ (Apos : Set (Fin n → ℝ)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} {t : ℝ} (ht : 0 < t)
    {F : Set (Fin n → ℝ)} (hF : Convex.IsFace (supportHull (Apos ∪ Aneg)) F) (hF_ne : F.Nonempty)
    {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n)
    (hle : evalSignomial (truncation (viroSignomial Apos Aneg c h t) F) x ≤ 0) :
    (F ∩ (Aneg : Set (Fin n → ℝ))).Nonempty := by
  by_contra hemp
  have hext := hF.eq_convexHull_extremePoints (isPolytope_supportHull (Apos ∪ Aneg))
  obtain ⟨v, hv_ext, hv_F⟩ : ((supportHull (Apos ∪ Aneg)).extremePoints ℝ ∩ F).Nonempty := by
    by_contra h0; rw [Set.not_nonempty_iff_eq_empty.mp h0, convexHull_empty] at hext
    exact hF_ne.ne_empty hext
  have htr_emp : truncSupport Aneg F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun b hb ↦
    hemp ⟨b, (mem_truncSupport_iff.mp hb).2, (mem_truncSupport_iff.mp hb).1⟩
  refine not_lt_of_ge hle ?_
  rw [viroSignomial_def, ← signomialOfNonsigned_restrictSignedCoeff,
    evalSignomial_signomialOfNonsigned (by rw [htr_emp]; exact Finset.disjoint_empty_right _),
    Finset.sum_eq_zero (fun (b : ↑(truncSupport Aneg F)) _ ↦
      absurd ⟨b.1, (mem_truncSupport_iff.mp b.2).2, (mem_truncSupport_iff.mp b.2).1⟩ hemp),
    sub_zero]
  have : Nonempty ↑(truncSupport Apos F) :=
    ⟨⟨v, mem_truncSupport_iff.mpr ⟨hvert (mem_polytopeVertices_iff.mpr hv_ext), hv_F⟩⟩⟩
  exact Finset.sum_pos (fun a _ ↦ by
    rw [restrictSignedCoeff_apply, viroCoeff_apply]
    exact mul_pos (mul_pos (mem_posCoeffOrthant_iff.mp hc _) (Real.rpow_pos_of_pos ht _))
      (Signomial.monomialRpow_pos a.1 hx)) Finset.univ_nonempty

private lemma core_copositivity_criterion {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hneg : Aneg.Nonempty)
    (hsub_pos : (Aneg : Set (Fin n → ℝ)) ⊆ supportHull Apos)
    (hcarrier_self : negCarrierFace Apos Aneg = supportHull (Apos ∪ Aneg))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    ∃ t_star ∈ critParamSet Apos Aneg c h, 0 < t_star ∧
      IsLeast (critParamSet Apos Aneg c h) t_star ∧
      ∀ t > 0, IsCopositive (viroSignomial Apos Aneg c h t) ↔ t ≤ t_star := by
  have hc' := mem_posCoeffOrthant_iff.mp hc
  let inL (a : ↑Apos) : ↑(Apos ∪ Aneg) := ⟨a.1, Finset.mem_union_left _ a.2⟩
  let inR (b : ↑Aneg) : ↑(Apos ∪ Aneg) := ⟨b.1, Finset.mem_union_right _ b.2⟩
  have hpos_ne : Apos.Nonempty := by_contra fun hemp ↦ by
    rw [Finset.not_nonempty_iff_eq_empty] at hemp; obtain ⟨b₀, hb₀⟩ := hneg; have hm := hsub_pos hb₀
    rw [hemp, supportHull_def, Finset.coe_empty, convexHull_empty] at hm; exact hm
  let φ_map (x : Fin n → ℝ) (d : ↑(Apos ∪ Aneg)) : ℝ :=
    Signomial.monomialRpow d.1 x / ∑ e : ↑(Apos ∪ Aneg), Signomial.monomialRpow e.1 x
  let K : Set (↑(Apos ∪ Aneg) → ℝ) := closure (φ_map '' Signomial.posOrthant n)
  have hden_pos {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) :
      0 < ∑ e : ↑(Apos ∪ Aneg), Signomial.monomialRpow e.1 x :=
    have : Nonempty ↑(Apos ∪ Aneg) := (hpos_ne.mono Finset.subset_union_left).to_subtype
    Finset.sum_pos (fun e _ ↦ Signomial.monomialRpow_pos e.1 hx) Finset.univ_nonempty
  let box : Set (↑(Apos ∪ Aneg) → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc 0 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_sub : K ⊆ box := closure_minimal (fun _ ⟨x, hx, heq⟩ d _ ↦ heq ▸
    ⟨div_nonneg (Signomial.monomialRpow_pos d.1 hx).le (hden_pos hx).le,
     (div_le_one (hden_pos hx)).mpr (Finset.single_le_sum
       (fun e _ ↦ (Signomial.monomialRpow_pos e.1 hx).le) (Finset.mem_univ d))⟩) hbox.isClosed
  have hK_cpt : IsCompact K := hbox.of_isClosed_subset isClosed_closure hK_sub
  have h1_mem_K : φ_map 1 ∈ K := subset_closure ⟨1, Signomial.one_mem_posOrthant n, rfl⟩
  have hK_nn {y} (hy : y ∈ K) (d) : 0 ≤ y d := (hK_sub hy d (Set.mem_univ d)).1
  have hK_le1 {y} (hy : y ∈ K) (d) : y d ≤ 1 := (hK_sub hy d (Set.mem_univ d)).2
  have hK_sum1 {y} (hy : y ∈ K) : ∑ d : ↑(Apos ∪ Aneg), y d = 1 := closure_minimal
    (t := {z | ∑ d : ↑(Apos ∪ Aneg), z d = 1}) (by rintro _ ⟨x, hx, rfl⟩; simp only
      [Set.mem_ofPred_eq, φ_map, ← Finset.sum_div, div_self (hden_pos hx).ne'])
    (isClosed_eq (continuous_finsetSum _ fun d _ ↦ continuous_apply d) continuous_const) hy
  have hK_amgm {y} (hy : y ∈ K) (b : ↑Aneg) : y (inR b) ≤ ∑ a : ↑Apos, y (inL a) := by
    obtain ⟨w, hw_nn, hw_sum, hw_comb⟩ :=
      Finset.mem_convexHull'.mp (supportHull_def Apos ▸ hsub_pos b.2)
    refine closure_minimal (t := {z | z (inR b) ≤ ∑ a : ↑Apos, z (inL a)}) ?_
      (by refine isClosed_le ?_ ?_ <;> fun_prop) hy
    rintro _ ⟨x, hx, rfl⟩; simp only [Set.mem_ofPred_eq, φ_map, div_eq_inv_mul, inL, inR]
    set u := (∑ e : ↑(Apos ∪ Aneg), Signomial.monomialRpow e.1 x)⁻¹
    have hu : 0 < u := inv_pos.mpr (hden_pos hx)
    have hprod : ∏ a ∈ Apos, (u * Signomial.monomialRpow a x) ^ (w a) =
        u * Signomial.monomialRpow b.1 x := by
      have hterm (a : Fin n → ℝ) : (u * Signomial.monomialRpow a x) ^ (w a) =
          Real.exp (w a * Real.log u + ∑ i : Fin n, w a * a i * coordLog x i) := by
        rw [Real.rpow_def_of_pos (mul_pos hu (Signomial.monomialRpow_pos a hx)), Real.log_mul hu.ne'
          (Signomial.monomialRpow_pos a hx).ne', monomialRpow_eq_exp_coordLog a hx, Real.log_exp,
          add_mul, Finset.sum_mul, mul_comm (Real.log u)]
        exact congrArg Real.exp (congrArg (w a * Real.log u + ·)
          (Finset.sum_congr rfl fun _ _ ↦ by ring))
      simp_rw [hterm, ← Real.exp_sum]
      rw [show ∑ a ∈ Apos, (w a * Real.log u + ∑ i, w a * a i * coordLog x i) =
          Real.log u + ∑ i, b.1 i * coordLog x i by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul, Finset.sum_comm]
        exact congrArg (Real.log u + ·) (Finset.sum_congr rfl fun i _ ↦ by
          rw [← Finset.sum_mul]; congr 1
          simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hw_comb i),
        Real.exp_add, Real.exp_log hu, ← monomialRpow_eq_exp_coordLog b.1 hx]
    rw [← hprod]
    refine (Real.geom_mean_le_arith_mean_weighted Apos w (fun a ↦ u * Signomial.monomialRpow a x)
      hw_nn hw_sum (fun a _ ↦ (mul_pos hu (Signomial.monomialRpow_pos a hx)).le)).trans ?_
    rw [Finset.sum_coe_sort Apos (fun a ↦ u * Signomial.monomialRpow a x)]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    have hwa1 : w a ≤ 1 := hw_sum ▸ Finset.single_le_sum (fun e he ↦ hw_nn e he) ha
    simpa [one_mul] using mul_le_mul_of_nonneg_right hwa1
      (mul_pos hu (Signomial.monomialRpow_pos a hx)).le
  let G (t : ℝ) (y : ↑(Apos ∪ Aneg) → ℝ) : ℝ :=
    (∑ a : ↑Apos, c (inL a) * y (inL a)) - ∑ b : ↑Aneg, c (inR b) * t ^ (h (inR b)) * y (inR b)
  have hG_eval (t : ℝ) {x : Fin n → ℝ} (hx : x ∈ Signomial.posOrthant n) : G t (φ_map x) =
      evalSignomial (viroSignomial Apos Aneg c h t) x /
        ∑ e : ↑(Apos ∪ Aneg), Signomial.monomialRpow e.1 x := by
    rw [viroSignomial_def, evalSignomial_signomialOfNonsigned hdisj, sub_div, Finset.sum_div,
      Finset.sum_div]; dsimp only [G]; congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hh0 := hh.2 (inL a) (Finset.disjoint_left.mp hdisj a.2)
      dsimp only [φ_map, inL] at hh0 ⊢
      rw [viroCoeff_apply, hh0, Real.rpow_zero, mul_one, mul_div_assoc]
    · exact Finset.sum_congr rfl fun _ _ ↦ by
        dsimp only [φ_map, inR]; rw [viroCoeff_apply, mul_div_assoc]
  have hK_img (t : ℝ) : IsCompact (G t '' K) := hK_cpt.image (by dsimp only [G]; fun_prop)
  let m (t : ℝ) : ℝ := sInf (G t '' K); have hm_mem (t : ℝ) : ∃ y ∈ K, G t y = m t :=
    (hK_img t).isClosed.csInf_mem ⟨G t (φ_map 1), φ_map 1, h1_mem_K, rfl⟩ (hK_img t).bddBelow
  have hm_le (t : ℝ) {y} (hy : y ∈ K) : m t ≤ G t y := csInf_le (hK_img t).bddBelow ⟨y, hy, rfl⟩
  have hm_cont : Continuous m := continuous_iff_continuousAt.mpr fun t₁ ↦ by
    let E (t₂ : ℝ) := ∑ b : ↑Aneg, c (inR b) * |t₂ ^ (h (inR b)) - t₁ ^ (h (inR b))|
    have hE : Continuous E := continuous_finsetSum _ fun b _ ↦ continuous_const.mul
      ((Real.continuous_rpow_const (hh.1 (inR b) b.2).le).sub continuous_const).abs
    have hpt (t₂ : ℝ) {y} (hy : y ∈ K) : |G t₂ y - G t₁ y| ≤ E t₂ := by
      rw [show G t₂ y - G t₁ y = ∑ b : ↑Aneg, -(c (inR b) * (t₂ ^ (h (inR b)) -
          t₁ ^ (h (inR b))) * y (inR b)) from by
        dsimp [G]; rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
      rw [abs_neg, abs_mul, abs_mul, abs_of_pos (hc' _), abs_of_nonneg (hK_nn hy _)]
      exact mul_le_of_le_one_right (mul_nonneg (hc' (inR b)).le (abs_nonneg _)) (hK_le1 hy _)
    have hE0 : E t₁ = 0 := Finset.sum_eq_zero fun b _ ↦ by rw [sub_self, abs_zero, mul_zero]
    have hle (t₂ : ℝ) : dist (m t₂) (m t₁) ≤ E t₂ := by
      obtain ⟨y₁, hy₁, h1⟩ := hm_mem t₁; obtain ⟨y₂, hy₂, h2⟩ := hm_mem t₂
      rw [Real.dist_eq, abs_sub_le_iff]
      exact ⟨by linarith [h1, hm_le t₂ hy₁, (abs_le.mp (hpt t₂ hy₁)).2],
        by linarith [h2, hm_le t₁ hy₂, (abs_le.mp (hpt t₂ hy₂)).1]⟩
    exact tendsto_iff_dist_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ dist_nonneg) hle (by rw [← hE0]; exact hE.tendsto t₁)
  have hm0_pos : 0 < m 0 := by
    obtain ⟨y₀, hy₀, hGy₀⟩ := hm_mem 0; rw [← hGy₀]; dsimp only [G]
    have h0neg : (∑ b : ↑Aneg, c (inR b) * (0 : ℝ) ^ (h (inR b)) * y₀ (inR b)) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by rw [Real.zero_rpow (hh.1 (inR b) b.2).ne', mul_zero, zero_mul]
    rw [h0neg, sub_zero]
    refine lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (hc' _).le (hK_nn hy₀ _))
      fun h0 ↦ ?_
    have hsum0 : ∑ a : ↑Apos, y₀ (inL a) = 0 := Finset.sum_eq_zero fun a _ ↦
      (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_nonneg (hc' (inL a)).le
        (hK_nn hy₀ _)).mp h0.symm a (Finset.mem_univ a))).resolve_left (hc' _).ne'
    have h1 := hK_sum1 hy₀; rw [split_union_sum hdisj, hsum0, Finset.sum_eq_zero fun b _ ↦
      le_antisymm ((hK_amgm hy₀ b).trans_eq hsum0) (hK_nn hy₀ _)] at h1; norm_num at h1
  have hex_T : ∃ T ≥ 0, m T ≤ 0 := by
    obtain ⟨b₀_v, hb₀_n⟩ := hneg; let b₀ : ↑Aneg := ⟨b₀_v, hb₀_n⟩; let y₁ := φ_map 1
    let cb₀ := c (inR b₀) * y₁ (inR b₀); let P_v := ∑ a : ↑Apos, c (inL a) * y₁ (inL a)
    have hcb₀ : 0 < cb₀ := mul_pos (hc' _) (div_pos (Signomial.monomialRpow_pos b₀.1
      (Signomial.one_mem_posOrthant n)) (hden_pos (Signomial.one_mem_posOrthant n)))
    let M := max 1 ((P_v + 1) / cb₀); let T := M ^ (h (inR b₀))⁻¹
    have hM0 : 0 ≤ M := zero_le_one.trans (le_max_left _ _)
    have hT_nn : 0 ≤ T := Real.rpow_nonneg hM0 _
    have hT_pow : T ^ (h (inR b₀)) = M := by
      dsimp [T]; rw [← Real.rpow_mul hM0, inv_mul_cancel₀ (hh.1 (inR b₀) hb₀_n).ne', Real.rpow_one]
    refine ⟨T, hT_nn, (hm_le T h1_mem_K).trans ?_⟩
    have hsingle : M * cb₀ ≤ ∑ b : ↑Aneg, c (inR b) * T ^ (h (inR b)) * y₁ (inR b) := by
      calc M * cb₀ = c (inR b₀) * T ^ (h (inR b₀)) * y₁ (inR b₀) := by
            dsimp [cb₀]; rw [hT_pow]; ring
        _ ≤ ∑ b : ↑Aneg, c (inR b) * T ^ (h (inR b)) * y₁ (inR b) := by
            dsimp only [y₁]; exact Finset.single_le_sum (f := fun b : ↑Aneg ↦
              c (inR b) * T ^ (h (inR b)) * φ_map 1 (inR b)) (fun b _ ↦ mul_nonneg
                (mul_nonneg (hc' _).le (Real.rpow_nonneg hT_nn _)) (hK_nn h1_mem_K _))
              (Finset.mem_univ b₀)
    have hdiv : P_v + 1 ≤ M * cb₀ := (div_le_iff₀ hcb₀).mp (le_max_right 1 ((P_v + 1) / cb₀))
    change P_v - ∑ b : ↑Aneg, c (inR b) * T ^ (h (inR b)) * y₁ (inR b) ≤ 0; linarith
  let Z : Set ℝ := {t : ℝ | 0 ≤ t ∧ m t ≤ 0}; have hZ_bdd : BddBelow Z := ⟨0, fun _ ht ↦ ht.1⟩
  obtain ⟨T, hT_nn, hT_le⟩ := hex_T; let t_star := sInf Z; have ht_star_mem : t_star ∈ Z :=
    (isClosed_Ici.inter (isClosed_le hm_cont continuous_const)).csInf_mem ⟨T, hT_nn, hT_le⟩ hZ_bdd
  have ht_star_pos : 0 < t_star :=
    lt_of_le_of_ne ht_star_mem.1 fun h0 ↦ not_lt_of_ge (h0 ▸ ht_star_mem.2) hm0_pos
  have hm_pos_lt {t : ℝ} (ht_nn : 0 ≤ t) (hlt : t < t_star) : 0 < m t := by
    by_contra hle; push Not at hle; exact not_le_of_gt hlt (csInf_le hZ_bdd ⟨ht_nn, hle⟩)
  have hm_t_star : m t_star = 0 := by
    refine le_antisymm ht_star_mem.2 ?_; by_contra hlt; push Not at hlt
    obtain ⟨t', ⟨ht'_nn, ht'_le⟩, hmt'⟩ := intermediate_value_Icc' ht_star_pos.le
      hm_cont.continuousOn (Set.mem_Icc.mpr ⟨hlt.le, hm0_pos.le⟩)
    exact (hm_pos_lt ht'_nn (lt_of_le_of_ne ht'_le fun heq ↦ hlt.ne (heq ▸ hmt'))).ne' hmt'
  obtain ⟨y_star, hy_star_K, hGy_star⟩ := hm_mem t_star; rw [hm_t_star] at hGy_star
  obtain ⟨seq, hseq_mem, hseq_tend⟩ := mem_closure_iff_seq_limit.mp hy_star_K
  choose x_seq hx_seq hφ_seq using hseq_mem
  let u_seq (k : ℕ) := (∑ e : ↑(Apos ∪ Aneg), Signomial.monomialRpow e.1 (x_seq k))⁻¹
  have hy_star_cone : y_star ∈ nonnegToricCone (Apos ∪ Aneg) :=
    (isClosed_nonnegToricCone (Apos ∪ Aneg)).mem_of_tendsto (hseq_tend.congr' (Eventually.of_forall
        fun k ↦ by rw [← hφ_seq k]; ext d; dsimp [φ_map, u_seq]; rw [div_eq_inv_mul]))
      (Eventually.of_forall fun k ↦ subset_nonnegToricCone _ (mem_posToricCone_iff.mpr ⟨u_seq k,
        inv_pos.mpr (hden_pos (hx_seq k)), x_seq k, hx_seq k, (toricMonomialMap_def _ _ _).symm⟩))
  obtain ⟨Γ', hΓ'_face, hΓ'_ne, u_star, hu_star, x_star, hx_star, hy_on, hy_off⟩ :=
    exists_face_of_mem_nonnegToricCone_ne_zero hy_star_cone
      (fun h0 ↦ by have := hK_sum1 hy_star_K; simp [h0] at this)
  have hG_ystar_eq : G t_star y_star =
      u_star * evalSignomial (truncation (viroSignomial Apos Aneg c h t_star) Γ') x_star := by
    classical
    dsimp only [G]
    rw [viroSignomial_def, evalSignomial_truncation_signomialOfNonsigned_eq,
      Signomial.signomialTruncEval_eq_sum_ite, split_union_sum hdisj, mul_add, Finset.mul_sum,
      Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
    · refine Finset.sum_congr rfl fun a _ ↦ ?_; by_cases haΓ' : a.1 ∈ Γ'
      · have hh0 : h (inL a) = 0 := hh.2 (inL a) (Finset.disjoint_left.mp hdisj a.2)
        have hs : signVec Apos Aneg (inL a) = 1 := signVec_of_mem_left (a := inL a) a.2
        simp only [haΓ', ↓reduceIte, hy_on (inL a) haΓ', signedCoeffOfNonsigned_apply]
        rw [hs, viroCoeff_apply, hh0, Real.rpow_zero, mul_one, one_mul]; dsimp only [inL]; ring
      · simp only [haΓ', ↓reduceIte, hy_off (inL a) haΓ']; ring
    · refine Finset.sum_congr rfl fun b _ ↦ ?_; by_cases hbΓ' : b.1 ∈ Γ'
      · have hs : signVec Apos Aneg (inR b) = -1 := signVec_of_mem_right hdisj (a := inR b) b.2
        simp only [hbΓ', ↓reduceIte, hy_on (inR b) hbΓ', signedCoeffOfNonsigned_apply]
        rw [hs, viroCoeff_apply]; dsimp only [inR]; ring
      · simp only [hbΓ', ↓reduceIte, hy_off (inR b) hbΓ']; ring
  have hev0 : evalSignomial (truncation (viroSignomial Apos Aneg c h t_star) Γ') x_star = 0 :=
    (mul_eq_zero.mp (hG_ystar_eq ▸ hGy_star)).resolve_left hu_star.ne'
  have hΓ'_J : Γ' ∈ negActiveFaces Apos Aneg := ⟨hcarrier_self.symm ▸ hΓ'_face,
    face_meets_neg_of_eval_le_zero ((supportHull_union_eq_left hsub_pos) ▸
      polytopeVertices_supportHull_subset Apos) hc ht_star_pos hΓ'_face hΓ'_ne hx_star hev0.le⟩
  have hcopos_le {t : ℝ} (ht_pos : 0 < t) (hle : t ≤ t_star) :
      IsCopositive (viroSignomial Apos Aneg c h t) := by
    have hmt : 0 ≤ m t := (lt_or_eq_of_le hle).elim
      (fun hlt ↦ (hm_pos_lt ht_pos.le hlt).le) (fun heq ↦ heq ▸ hm_t_star.ge)
    refine isCopositive_iff.mpr fun x hx ↦ ?_
    have hGt := hmt.trans (hm_le t (subset_closure ⟨x, hx, rfl⟩))
    rw [hG_eval t hx, div_nonneg_iff] at hGt
    exact hGt.elim And.left fun ⟨_, h2⟩ ↦ absurd h2 (not_le_of_gt (hden_pos hx))
  have hx_star_sing : x_star ∈ posSingSet (truncation (viroSignomial Apos Aneg c h t_star) Γ') := by
    have hcopos_Γ' := isCopositive_truncation_of_isCopositive
      (hasSignedSupport_viroSignomial hdisj hc h ht_star_pos) (hcopos_le ht_star_pos le_rfl)
      hΓ'_face hΓ'_ne
    rw [mem_posSingSet_iff_fderiv_eq_zero]; refine ⟨hx_star, hev0, IsLocalMin.fderiv_eq_zero ?_⟩
    filter_upwards [(Signomial.isOpen_posOrthant n).mem_nhds hx_star] with x hx
    rw [hev0]; exact isCopositive_iff.mp hcopos_Γ' x hx
  have ht_star_S : t_star ∈ critParamSet Apos Aneg c h :=
    mem_critParamSet_iff_posSingSet.mpr ⟨ht_star_pos, Γ', hΓ'_J, x_star, hx_star_sing⟩
  have hisLeast : IsLeast (critParamSet Apos Aneg c h) t_star := by
    refine ⟨ht_star_S, fun t htS ↦ ?_⟩
    obtain ⟨ht_pos, _, hΓ₁_J, x₁, hx₁_sing⟩ := mem_critParamSet_iff_posSingSet.mp htS
    obtain ⟨hx₁, hx₁_eval, _⟩ := mem_posSingSet_iff.mp hx₁_sing; by_contra hlt; push Not at hlt
    obtain ⟨_, z, hz, hz_neg⟩ := exists_eval_truncation_viroSignomial_neg_of_lt hdisj hc hh hΓ₁_J
      ht_pos (by linarith : t < (t + t_star) / 2) hx₁ hx₁_eval.le
    exact not_lt_of_ge (isCopositive_iff.mp (hcopos_le (t := (t + t_star) / 2)
      (by linarith) (by linarith)) z hz) hz_neg
  refine ⟨t_star, ht_star_S, ht_star_pos, hisLeast, fun t ht_pos ↦ ⟨fun hcop ↦ ?_,
    hcopos_le ht_pos⟩⟩
  by_contra hlt; push Not at hlt; obtain ⟨_, z, hz, hz_neg⟩ :=
    exists_eval_truncation_viroSignomial_neg_of_lt hdisj hc hh hΓ'_J ht_star_pos hlt hx_star hev0.le
  exact not_lt_of_ge (isCopositive_iff.mp hcop z hz) hz_neg

/-- **Unconditional copositivity criterion (signomial form)** (`Theorem 2.9` base): `critParamSet`
has positive minimum $t_*$, $f_t$ is copositive iff $t \le t_*$, and $f_c$ iff $1 \le t_*$. -/
theorem copositivity_criterion_signomial {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hneg : Aneg.Nonempty)
    (hvert : polytopeVertices (supportHull (Apos ∪ Aneg)) ⊆ (Apos : Set (Fin n → ℝ)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    (∃ t_star ∈ critParamSet Apos Aneg c h,
      0 < t_star ∧ IsLeast (critParamSet Apos Aneg c h) t_star ∧
      ∀ t > 0, IsCopositive (viroSignomial Apos Aneg c h t) ↔ t ≤ t_star) ∧
    ∀ t_star, IsLeast (critParamSet Apos Aneg c h) t_star →
      (IsCopositive (signomialOfNonsigned Apos Aneg c) ↔ 1 ≤ t_star) := by
  let Γ := negCarrierFace Apos Aneg; have hΓ_face := isFace_negCarrierFace Apos Aneg
  have hAneg_sub := subset_negCarrierFace Apos Aneg
  have hΓ_ne : Γ.Nonempty := (Finset.coe_nonempty.mpr hneg).mono hAneg_sub
  let AposΓ := truncSupport Apos Γ; let AnegΓ := truncSupport Aneg Γ
  have hAnegΓ_eq : AnegΓ = Aneg := Finset.ext fun b ↦ by
    simp only [AnegΓ, mem_truncSupport_iff, and_iff_left_iff_imp]; exact fun hb ↦ hAneg_sub hb
  have hdisjΓ : Disjoint AposΓ AnegΓ := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
    Finset.disjoint_left.mp hdisj (mem_truncSupport_iff.mp h₁).1 (mem_truncSupport_iff.mp h₂).1
  have hHullΓ_eq : supportHull (AposΓ ∪ AnegΓ) = Γ := by
    rw [← truncSupport_union]; exact supportHull_truncSupport_eq_face hΓ_face
  have hΓ_eq_posHull : supportHull AposΓ = Γ := Set.Subset.antisymm
    (supportHull_def AposΓ ▸ convexHull_min (fun _ hx ↦ (mem_truncSupport_iff.mp hx).2)
      (hΓ_face.convex (isPolytope_supportHull _).convex))
    (by rw [supportHull_def]
        exact (hΓ_face.eq_convexHull_extremePoints (isPolytope_supportHull (Apos ∪ Aneg))).le.trans
          (convexHull_mono (𝕜 := ℝ) fun _ ⟨hx, hΓ'⟩ ↦
            mem_truncSupport_iff.mpr ⟨hvert (mem_polytopeVertices_iff.mpr hx), hΓ'⟩))
  have hcarrierΓ : negCarrierFace AposΓ AnegΓ = supportHull (AposΓ ∪ AnegΓ) := by
    rw [hHullΓ_eq]; have hface_in_Γ : Convex.IsFace Γ (negCarrierFace AposΓ AnegΓ) :=
      hHullΓ_eq ▸ isFace_negCarrierFace AposΓ AnegΓ
    exact Set.Subset.antisymm hface_in_Γ.subset (Convex.faceCarrier_minimal
      (hΓ_face.trans (isPolytope_supportHull _) hface_in_Γ) (hAnegΓ_eq ▸ subset_negCarrierFace _ _))
  have hcΓ : restrictSignedCoeff Γ c ∈ posCoeffOrthant ↑(AposΓ ∪ AnegΓ) :=
    mem_posCoeffOrthant_iff.mpr fun _ ↦ by
      rw [restrictSignedCoeff_apply]; exact mem_posCoeffOrthant_iff.mp hc _
  have hhΓ : IsLiftingHeight {a : ↑(AposΓ ∪ AnegΓ) | a.1 ∈ AnegΓ} (restrictSignedCoeff Γ h) :=
    ⟨fun a ha ↦ by rw [restrictSignedCoeff_apply]; exact hh.1 _ (mem_truncSupport_iff.mp ha).1,
     fun a ha ↦ by
       rw [restrictSignedCoeff_apply]
       exact hh.2 _ fun (h' : a.1 ∈ Aneg) ↦ ha (mem_truncSupport_iff.mpr ⟨h', hAneg_sub h'⟩)⟩
  have hJ_eq : negActiveFaces AposΓ AnegΓ = negActiveFaces Apos Aneg := by
    ext Γ'; rw [mem_negActiveFaces_iff, mem_negActiveFaces_iff, hcarrierΓ, hHullΓ_eq, hAnegΓ_eq]
  have hS_eq : critParamSet AposΓ AnegΓ (restrictSignedCoeff Γ c) (restrictSignedCoeff Γ h) =
      critParamSet Apos Aneg c h := by
    ext t; rw [mem_critParamSet_iff_posSingSet, mem_critParamSet_iff_posSingSet, hJ_eq]
    refine and_congr_right fun _ ↦ exists_congr fun Γ' ↦ and_congr_right fun hΓ' ↦ ?_
    rw [viroSignomial_def, ← restrictSignedCoeff_viroCoeff Γ c h t,
      signomialOfNonsigned_restrictSignedCoeff, ← viroSignomial_def,
      truncation_truncation_of_subset _ hΓ'.1.subset]
  obtain ⟨t_star, ht_mem, ht_pos, hisLeast, hcopos_iff⟩ := core_copositivity_criterion hdisjΓ
    (hAnegΓ_eq.symm ▸ hneg) (hAnegΓ_eq.symm ▸ hΓ_eq_posHull.symm ▸ hAneg_sub) hcarrierΓ hcΓ hhΓ
  rw [hS_eq] at ht_mem hisLeast
  have hcopos_full {t : ℝ} (ht : 0 < t) :
      IsCopositive (viroSignomial Apos Aneg c h t) ↔ t ≤ t_star := by
    rw [isCopositive_iff_truncation_of_negSupport_subset
        (hasSignedSupport_viroSignomial hdisj hc h ht) hΓ_face hΓ_ne hAneg_sub,
      viroSignomial_def, ← signomialOfNonsigned_restrictSignedCoeff,
      restrictSignedCoeff_viroCoeff, ← viroSignomial_def]
    exact hcopos_iff t ht
  exact ⟨⟨t_star, ht_mem, ht_pos, hisLeast, fun _ ht ↦ hcopos_full ht⟩, fun t₀ ht₀ ↦ by
    rw [ht₀.unique hisLeast, ← viroSignomial_one Apos Aneg c h]; exact hcopos_full zero_lt_one⟩

private lemma exists_posOrthant_eval_viroSignomial_pos {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hneg : Aneg.Nonempty)
    (hvert : polytopeVertices (supportHull (Apos ∪ Aneg)) ⊆ (Apos : Set (Fin n → ℝ)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    (h : ↑(Apos ∪ Aneg) → ℝ) {t : ℝ} (ht : 0 < t) :
    ∃ y ∈ Signomial.posOrthant n, 0 < evalSignomial (viroSignomial Apos Aneg c h t) y := by
  have hP := isPolytope_supportHull (Apos ∪ Aneg)
  obtain ⟨v, hv⟩ : (polytopeVertices (supportHull (Apos ∪ Aneg))).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hc0 := hP.convexHull_extremePoints
    rw [← polytopeVertices_def, hemp, convexHull_empty, supportHull_def] at hc0
    exact (Finset.coe_nonempty.mpr (hneg.mono Finset.subset_union_right)).convexHull.ne_empty hc0
  let ft := viroSignomial Apos Aneg c h t
  have htrunc : truncation ft {v} = Finsupp.single v (ft v) := by
    ext a; by_cases ha : a = v
    · subst ha; rw [truncation_apply_of_mem ft rfl, Finsupp.single_eq_same]
    · rw [truncation_apply_of_notMem ft ha, Finsupp.single_eq_of_ne ha]
  have hftv : 0 < ft v := by
    dsimp [ft]; rw [viroSignomial_def, signomialOfNonsigned_apply_of_mem_left _ (hvert hv),
      viroCoeff_apply]
    exact mul_pos (mem_posCoeffOrthant_iff.mp hc _) (Real.rpow_pos_of_pos ht _)
  have hev1 : evalSignomial (truncation ft {v}) 1 = ft v := by
    rw [htrunc, evalSignomial_single, Signomial.monomialRpow_one, mul_one]
  obtain ⟨y, hy, hsign⟩ := exists_posOrthant_sign_eq_truncation
    (hasSignedSupport_viroSignomial hdisj hc h ht)
    ((hP.isFace_iff_isExtreme (convex_singleton v)).mpr
      (isExtreme_singleton.mpr (mem_polytopeVertices_iff.mp hv))) ⟨v, rfl⟩
    (Signomial.one_mem_posOrthant n) (hev1 ▸ hftv.ne')
  rw [hev1, Real.sign_of_pos hftv] at hsign; refine ⟨y, hy, ?_⟩; by_contra hnp; push Not at hnp
  rcases lt_or_eq_of_le hnp with hlt | heq0 <;>
    [rw [Real.sign_of_neg hlt] at hsign; rw [heq0, Real.sign_zero] at hsign] <;> norm_num at hsign

/-- **Theorem 2.9(i) threshold interval**: for $N \coloneqq \{t > 0 \mid V_{>0}(f_t) \neq
\varnothing\}$, $(t_*, \infty) \subseteq N \subseteq [t_*, \infty)$ and $\inf N = t_*$. -/
theorem posZeroSet_viroSignomial_nonempty_threshold {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hneg : Aneg.Nonempty)
    (hvert : polytopeVertices (supportHull (Apos ∪ Aneg)) ⊆ (Apos : Set (Fin n → ℝ)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h)
    {t_star : ℝ} (ht_star : IsLeast (critParamSet Apos Aneg c h) t_star) :
    let N : Set ℝ := {t : ℝ | 0 < t ∧ (posZeroSet (viroSignomial Apos Aneg c h t)).Nonempty}
    Set.Ioi t_star ⊆ N ∧ N ⊆ Set.Ici t_star ∧ sInf N = t_star := by
  intro N
  obtain ⟨⟨t₀, ht₀_mem, ht₀_pos, ht₀_least, hcopos_iff⟩, _⟩ :=
    copositivity_criterion_signomial hdisj hneg hvert hc hh
  rw [ht₀_least.unique ht_star] at ht₀_mem ht₀_pos hcopos_iff
  have hIoi : Set.Ioi t_star ⊆ N := by
    intro t ht; have ht_pos : 0 < t := ht₀_pos.trans ht
    obtain ⟨_, _, hΓ', x, hx_sing⟩ := mem_critParamSet_iff_posSingSet.mp ht₀_mem
    obtain ⟨hx, hx_eval, _⟩ := mem_posSingSet_iff.mp hx_sing; obtain ⟨_, z, hz, hz_neg⟩ :=
      exists_eval_truncation_viroSignomial_neg_of_lt hdisj hc hh hΓ' ht₀_pos ht hx hx_eval.le
    obtain ⟨y, hy, hy_pos⟩ := exists_posOrthant_eval_viroSignomial_pos hdisj hneg hvert hc h ht_pos
    let γ : ℝ → Fin n → ℝ := fun s ↦ (1 - s) • z + s • y
    have hγ_orth {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : γ s ∈ Signomial.posOrthant n := by
      rcases eq_or_lt_of_le hs.1 with rfl | hs0
      · simpa [γ] using hz
      · exact Signomial.mem_posOrthant_iff.mpr fun i ↦ add_pos_of_nonneg_of_pos (mul_nonneg
          (sub_nonneg.mpr hs.2) (Signomial.mem_posOrthant_iff.mp hz i).le)
          (mul_pos hs0 (Signomial.mem_posOrthant_iff.mp hy i))
    have hγ_cont : Continuous γ := ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
    obtain ⟨s, hs, hs_zero⟩ := intermediate_value_Icc zero_le_one
      ((continuousOn_evalSignomial _).comp hγ_cont.continuousOn fun _ hs ↦ hγ_orth hs)
      (Set.mem_Icc.mpr ⟨by simpa [γ] using hz_neg.le, by simpa [γ] using hy_pos.le⟩)
    exact ⟨ht_pos, γ s, mem_posZeroSet_iff.mpr ⟨hγ_orth hs, hs_zero⟩⟩
  have hIci : N ⊆ Set.Ici t_star := by
    intro t ⟨ht_pos, x, hx_z⟩; obtain ⟨hx, hx_eval⟩ := mem_posZeroSet_iff.mp hx_z
    by_contra hlt; rw [Set.mem_Ici, not_le] at hlt
    have hmid_neg := (eval_viroSignomial_strictAnti hdisj hneg hc hh ht_pos
      (by linarith : t < (t + t_star) / 2) hx).trans_eq hx_eval
    exact not_lt_of_ge (isCopositive_iff.mp
      ((hcopos_iff ((t + t_star) / 2) (by linarith)).mpr (by linarith)) x hx) hmid_neg
  refine ⟨hIoi, hIci, le_antisymm ?_
    (le_csInf ⟨t_star + 1, hIoi (Set.mem_Ioi.mpr (by linarith))⟩ hIci)⟩
  by_contra hlt; push Not at hlt; exact not_lt_of_ge (csInf_le ⟨t_star, hIci⟩
    (hIoi (Set.mem_Ioi.mpr (by linarith : t_star < (t_star + sInf N) / 2)))) (by linarith)

/-- **Theorem 2.9** (`main.tex:677-693`): positive minimum
$t_* = \min S$, threshold bounds $(t_*, \infty) \subseteq N \subseteq [t_*, \infty)$,
$\inf N = t_*$, and $f_c$ copositive iff $1 \le t_*$. -/
theorem thm_criterion_copositivity {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hneg : Aneg.Nonempty)
    (hvert : polytopeVertices (supportHull (Apos ∪ Aneg)) ⊆ (Apos : Set (Fin n → ℝ)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    let N : Set ℝ := {t : ℝ | 0 < t ∧ (posZeroSet (viroSignomial Apos Aneg c h t)).Nonempty}
    (∃ t_star ∈ critParamSet Apos Aneg c h,
      0 < t_star ∧ IsLeast (critParamSet Apos Aneg c h) t_star ∧
      Set.Ioi t_star ⊆ N ∧ N ⊆ Set.Ici t_star ∧ sInf N = t_star) ∧
    ∀ t_star, IsLeast (critParamSet Apos Aneg c h) t_star →
      Set.Ioi t_star ⊆ N ∧ N ⊆ Set.Ici t_star ∧ sInf N = t_star ∧
      (IsCopositive (signomialOfNonsigned Apos Aneg c) ↔ 1 ≤ t_star) := by
  intro N
  obtain ⟨⟨t_star, ht_mem, ht_pos, hisLeast, _⟩, hiff⟩ :=
    copositivity_criterion_signomial hdisj hneg hvert hc hh
  have hthr (t₀ : ℝ) (ht₀ : IsLeast (critParamSet Apos Aneg c h) t₀) :=
    posZeroSet_viroSignomial_nonempty_threshold hdisj hneg hvert hc hh ht₀
  obtain ⟨hIoi, hIci, hsInf⟩ := hthr t_star hisLeast
  exact ⟨⟨t_star, ht_mem, ht_pos, hisLeast, hIoi, hIci, hsInf⟩,
    fun t₀ ht₀ ↦ ⟨(hthr t₀ ht₀).1, (hthr t₀ ht₀).2.1, (hthr t₀ ht₀).2.2, hiff t₀ ht₀⟩⟩

private lemma nonsignedCoeff_mem_posCoeffOrthant {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (f : RealSignomial n) : nonsignedCoeff (posSupport f) (negSupport f) f ∈
      posCoeffOrthant ↑(posSupport f ∪ negSupport f) :=
  mem_posCoeffOrthant_iff.mpr fun a ↦ by
    have hf : HasSignedSupport f (posSupport f) (negSupport f) := by
      rw [hasSignedSupport_def]; exact ⟨rfl, rfl⟩
    rw [nonsignedCoeff_apply, abs_pos]
    exact Finsupp.mem_support_iff.mp (by rw [hf.support_eq]; exact a.2)

/-- **Theorem 2.9 (bundled signomial form)** directly for $f \in \mathcal{S}_n$. -/
theorem thm_criterion_copositivity_of_signomial {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (f : RealSignomial n) (hneg : (negSupport f).Nonempty)
    (hvert : polytopeVertices (supportHull f.support) ⊆ (posSupport f : Set (Fin n → ℝ)))
    {h : ↑(posSupport f ∪ negSupport f) → ℝ}
    (hh : IsLiftingHeight {a : ↑(posSupport f ∪ negSupport f) | a.1 ∈ negSupport f} h) :
    let Apos := posSupport f; let Aneg := negSupport f; let c := nonsignedCoeff Apos Aneg f
    let N : Set ℝ := {t : ℝ | 0 < t ∧ (posZeroSet (viroSignomial Apos Aneg c h t)).Nonempty}
    (∃ t_star ∈ critParamSet Apos Aneg c h,
      0 < t_star ∧ IsLeast (critParamSet Apos Aneg c h) t_star ∧
      Set.Ioi t_star ⊆ N ∧ N ⊆ Set.Ici t_star ∧ sInf N = t_star) ∧
    ∀ t_star, IsLeast (critParamSet Apos Aneg c h) t_star →
      Set.Ioi t_star ⊆ N ∧ N ⊆ Set.Ici t_star ∧ sInf N = t_star ∧
      (IsCopositive f ↔ 1 ≤ t_star) := by
  intro Apos Aneg c N
  have hf : HasSignedSupport f Apos Aneg := by rw [hasSignedSupport_def]; exact ⟨rfl, rfl⟩
  have hmain := thm_criterion_copositivity (disjoint_posSupport_negSupport f) hneg
    (hf.support_eq ▸ hvert) (nonsignedCoeff_mem_posCoeffOrthant f) hh
  exact ⟨hmain.1, fun t_star ht_star ↦ by
    have hm := hmain.2 t_star ht_star; rwa [signomialOfNonsigned_nonsignedCoeff hf] at hm⟩

/-- Critical parameter set for integer exponent supports $\mathcal{A}_+, \mathcal{A}_-$. -/
noncomputable def laurentCritParamSet {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (c h : ↑(Apos ∪ Aneg) → ℝ) : Set ℝ :=
  critParamSet (castSupport Apos) (castSupport Aneg)
    (castSignedFun Apos Aneg c) (castSignedFun Apos Aneg h)

theorem laurentCritParamSet_def {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℤ)) (c h : ↑(Apos ∪ Aneg) → ℝ) :
    laurentCritParamSet Apos Aneg c h = critParamSet (castSupport Apos) (castSupport Aneg)
      (castSignedFun Apos Aneg c) (castSignedFun Apos Aneg h) := by rfl

/-- **Theorem 2.9 (Laurent specialization)** for integer exponent supports. -/
theorem thm_criterion_copositivity_laurent {n : ℕ} [DecidableEq (Fin n → ℤ)]
    [DecidableEq (Fin n → ℝ)] {Apos Aneg : Finset (Fin n → ℤ)} (hdisj : Disjoint Apos Aneg)
    (hneg : Aneg.Nonempty) (hvert : polytopeVertices (supportHull (castSupport (Apos ∪ Aneg))) ⊆
      (castSupport Apos : Set (Fin n → ℝ)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    (∃ t_star ∈ laurentCritParamSet Apos Aneg c h,
      0 < t_star ∧ IsLeast (laurentCritParamSet Apos Aneg c h) t_star) ∧
    ∀ t_star, IsLeast (laurentCritParamSet Apos Aneg c h) t_star →
      (IsCopositive (laurentToSignomial (laurentOfNonsigned Apos Aneg c)) ↔ 1 ≤ t_star) := by
  have hneg' : (castSupport Aneg).Nonempty :=
    let ⟨b, hb⟩ := hneg; ⟨castExp b, mem_castSupport_castExp_iff.mpr hb⟩
  have hunion_eq : castSupport Apos ∪ castSupport Aneg = castSupport (Apos ∪ Aneg) := by
    ext y; exact mem_castSupport_union_iff.trans mem_castSupport_iff.symm
  have hc' := castSignedFun_mem_posCoeffOrthant hc
  obtain ⟨⟨t_star, ht_mem, ht_pos, hisLeast, _⟩, hiff⟩ :=
    copositivity_criterion_signomial (disjoint_castSupport_iff.mpr hdisj) hneg'
      (hunion_eq.symm ▸ hvert) hc' (isLiftingHeight_castSignedFun hh)
  rw [laurentToSignomial_laurentOfNonsigned]; exact ⟨⟨t_star, ht_mem, ht_pos, hisLeast⟩, hiff⟩

/-- Critical parameter set over all nonempty faces of $\mathrm{conv}(\mathcal{A})$. -/
def allFacesCritParamSet {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ))
    (c h : ↑(Apos ∪ Aneg) → ℝ) : Set ℝ :=
  ⋃ (Γ : Set (Fin n → ℝ)) (_ : Convex.IsFace (supportHull (Apos ∪ Aneg)) Γ) (_ : Γ.Nonempty),
    {t : ℝ | 0 < t ∧ (posSingSet (truncation (viroSignomial Apos Aneg c h t) Γ)).Nonempty}

theorem mem_allFacesCritParamSet_iff {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {c h : ↑(Apos ∪ Aneg) → ℝ} {t : ℝ} :
    t ∈ allFacesCritParamSet Apos Aneg c h ↔
      ∃ Γ, Convex.IsFace (supportHull (Apos ∪ Aneg)) Γ ∧ Γ.Nonempty ∧
        0 < t ∧ (posSingSet (truncation (viroSignomial Apos Aneg c h t) Γ)).Nonempty := by
  simp only [allFacesCritParamSet, Set.mem_iUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨Γ, h1, h2, h3, h4⟩ ↦ ⟨Γ, h1, h2, h3, h4⟩,
    fun ⟨Γ, h1, h2, h3, h4⟩ ↦ ⟨Γ, h1, h2, h3, h4⟩⟩

theorem mem_allFacesCritParamSet_iff_positiveADiscriminantUnion {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {c : ↑(Apos ∪ Aneg) → ℝ}
    (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg)) {h : ↑(Apos ∪ Aneg) → ℝ} {t : ℝ} (ht : 0 < t) :
    t ∈ allFacesCritParamSet Apos Aneg c h ↔ signedCoeffOfNonsigned Apos Aneg (viroCoeff c h t) ∈
        Signomial.positiveADiscriminantUnion (Apos ∪ Aneg) := by
  simp only [mem_allFacesCritParamSet_iff, Signomial.mem_positiveADiscriminantUnion_iff,
    Signomial.mem_truncatedSingularDiscriminant_iff, Convex.isFace_iff, supportHull_def]
  refine ⟨fun ⟨Γ, hΓ, hΓne, _, x, hx⟩ ↦ ?_, fun ⟨Γ, hΓ, hΓne, _, x, hx⟩ ↦ ?_⟩
  · rw [mem_posSingSet_iff, ← isPosSingularZero_iff, viroSignomial_def,
      isPosSingularZero_truncation_signomialOfNonsigned_iff] at hx
    exact ⟨Γ, hΓ, hΓne,
      signedCoeffOfNonsigned_mem_nonzeroCoeffSpace (viroCoeff_mem_posCoeffOrthant hc h ht), x, hx⟩
  · rw [← isPosSingularZero_truncation_signomialOfNonsigned_iff, ← viroSignomial_def,
      isPosSingularZero_iff, ← mem_posSingSet_iff] at hx; exact ⟨Γ, hΓ, hΓne, ht, x, hx⟩

private lemma isLeast_allFaces_of_isLeast_crit {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg)
    (hvert : polytopeVertices (supportHull (Apos ∪ Aneg)) ⊆ (Apos : Set (Fin n → ℝ)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h)
    {t_star : ℝ} (ht_mem : t_star ∈ critParamSet Apos Aneg c h)
    (hcopos_t : ∀ t > 0, IsCopositive (viroSignomial Apos Aneg c h t) ↔ t ≤ t_star) :
    IsLeast (allFacesCritParamSet Apos Aneg c h) t_star := by
  obtain ⟨ht_pos, Γ', hΓ'_J, x, hx⟩ := mem_critParamSet_iff_posSingSet.mp ht_mem
  have ht_mem_all : t_star ∈ allFacesCritParamSet Apos Aneg c h := mem_allFacesCritParamSet_iff.mpr
    ⟨Γ', (isFace_negCarrierFace Apos Aneg).trans (isPolytope_supportHull _) hΓ'_J.1,
      hΓ'_J.2.mono Set.inter_subset_left, ht_pos, x, hx⟩
  refine ⟨ht_mem_all, fun t ht_all ↦ ?_⟩
  obtain ⟨F, hF_face, hF_ne, ht_pos_F, y, hy_sing⟩ := mem_allFacesCritParamSet_iff.mp ht_all
  obtain ⟨hy, hy_eval, _⟩ := mem_posSingSet_iff.mp hy_sing; obtain ⟨b, hbF, hb_neg⟩ :=
    face_meets_neg_of_eval_le_zero hvert hc ht_pos_F hF_face hF_ne hy hy_eval.le
  let Γ₀ := F ∩ negCarrierFace Apos Aneg
  have hΓ₀_J : Γ₀ ∈ negActiveFaces Apos Aneg := ⟨(hF_face.inter (isFace_negCarrierFace _ _)).mono
    (isFace_negCarrierFace Apos Aneg).subset Set.inter_subset_right,
    ⟨b, ⟨hbF, subset_negCarrierFace Apos Aneg hb_neg⟩, hb_neg⟩⟩
  have hev_le : evalSignomial (truncation (viroSignomial Apos Aneg c h t) Γ₀) y ≤ 0 := by
    have hdiff_nn : 0 ≤ evalSignomial (truncation (viroSignomial Apos Aneg c h t) F -
          truncation (viroSignomial Apos Aneg c h t) Γ₀) y := by
      refine isCopositive_iff.mp (isCopositive_of_negSupport_empty ?_) y hy
      ext a; simp only [mem_negSupport_iff, Finsupp.coe_sub, Pi.sub_apply, Finset.notMem_empty,
        iff_false, not_lt]; dsimp only [Γ₀]; by_cases haF : a ∈ F
      · rw [truncation_apply_of_mem _ haF]; by_cases haΓ : a ∈ negCarrierFace Apos Aneg
        · have ha₀ : a ∈ F ∩ negCarrierFace Apos Aneg := ⟨haF, haΓ⟩
          rw [truncation_apply_of_mem _ ha₀, sub_self]
        · have ha₀ : a ∉ F ∩ negCarrierFace Apos Aneg := fun h' ↦ haΓ h'.2
          rw [truncation_apply_of_notMem _ ha₀, sub_zero]; by_contra hlt; push Not at hlt
          have hf_supp := hasSignedSupport_viroSignomial hdisj hc h ht_pos_F
          rw [hasSignedSupport_def] at hf_supp
          exact haΓ (subset_negCarrierFace Apos Aneg (hf_supp.2 ▸ mem_negSupport_iff.mpr hlt))
      · have ha₀ : a ∉ F ∩ negCarrierFace Apos Aneg := fun h' ↦ haF h'.1
        rw [truncation_apply_of_notMem _ haF, truncation_apply_of_notMem _ ha₀, sub_self]
    rw [evalSignomial_sub, hy_eval] at hdiff_nn; linarith
  by_contra hlt; push Not at hlt
  obtain ⟨_, z, hz, hz_neg⟩ := exists_eval_truncation_viroSignomial_neg_of_lt hdisj hc hh hΓ₀_J
    ht_pos_F (by linarith : t < (t + t_star) / 2) hy hev_le
  exact not_lt_of_ge (isCopositive_iff.mp ((hcopos_t ((t + t_star) / 2) (by linarith)).mpr
    (by linarith)) z hz) hz_neg

/-- **All-faces copositivity criterion (signomial form)**: `allFacesCritParamSet` has positive
minimum $t_*$, and `signomialOfNonsigned Apos Aneg c` is copositive iff $1 \le t_*$. -/
theorem allFaces_copositivity_criterion {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hneg : Aneg.Nonempty)
    (hvert : polytopeVertices (supportHull (Apos ∪ Aneg)) ⊆ (Apos : Set (Fin n → ℝ)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    (∃ t_star ∈ allFacesCritParamSet Apos Aneg c h,
      0 < t_star ∧ IsLeast (allFacesCritParamSet Apos Aneg c h) t_star) ∧
    ∀ t_star, IsLeast (allFacesCritParamSet Apos Aneg c h) t_star →
      (IsCopositive (signomialOfNonsigned Apos Aneg c) ↔ 1 ≤ t_star) := by
  obtain ⟨⟨t_star, ht_mem, ht_pos, hisLeast, hcopos_t⟩, hiff⟩ :=
    copositivity_criterion_signomial hdisj hneg hvert hc hh
  have hisLeast_all := isLeast_allFaces_of_isLeast_crit hdisj hvert hc hh ht_mem hcopos_t
  refine ⟨⟨t_star, hisLeast_all.1, ht_pos, hisLeast_all⟩, fun t₀ ht₀ ↦ ?_⟩
  rw [ht₀.unique hisLeast_all]; exact hiff t_star hisLeast

/-- **Threshold-interval counterexample for Theorem 2.9(i)** (`main.tex:690`): for
$f(x) = (x_1 - 1)^2 + x_2$, $t_* = 1$ and $f_1$ is copositive, yet $V_{>0}(f_1) = \varnothing$. -/
theorem example_thm_criterion_open_interval_erratum [DecidableEq (Fin 2 → ℝ)] :
    let Apos : Finset (Fin 2 → ℝ) := {![0, 0], ![2, 0], ![0, 1]}
    let Aneg : Finset (Fin 2 → ℝ) := {![1, 0]}
    let c : ↑(Apos ∪ Aneg) → ℝ := fun a ↦ if a.1 = ![1, 0] then 2 else 1
    let h : ↑(Apos ∪ Aneg) → ℝ := unitNegHeight Apos Aneg
    let N : Set ℝ := {t : ℝ | 0 < t ∧ (posZeroSet (viroSignomial Apos Aneg c h t)).Nonempty}
    Disjoint Apos Aneg ∧ Aneg.Nonempty ∧
      polytopeVertices (supportHull (Apos ∪ Aneg)) ⊆ (Apos : Set (Fin 2 → ℝ)) ∧
      c ∈ posCoeffOrthant ↑(Apos ∪ Aneg) ∧ IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h ∧
      IsLeast (critParamSet Apos Aneg c h) 1 ∧ IsLeast (allFacesCritParamSet Apos Aneg c h) 1 ∧
      IsCopositive (signomialOfNonsigned Apos Aneg c) ∧
      posZeroSet (viroSignomial Apos Aneg c h 1) = ∅ ∧ N = Set.Ioi (1 : ℝ) ∧ N ≠ Set.Ici 1 := by
  intro Apos Aneg c h N
  have hne {u v : Fin 2 → ℝ} (i : Fin 2) (h : u i ≠ v i) : u ≠ v := fun e ↦ h (congrFun e i)
  have h01 : (![0, 0] : Fin 2 → ℝ) ≠ ![2, 0] := hne 0 (by norm_num)
  have h02 : (![0, 0] : Fin 2 → ℝ) ≠ ![0, 1] := hne 1 (by norm_num)
  have h12 : (![2, 0] : Fin 2 → ℝ) ≠ ![0, 1] := hne 0 (by norm_num)
  have h0n : (![0, 0] : Fin 2 → ℝ) ≠ ![1, 0] := hne 0 (by norm_num)
  have h2n : (![2, 0] : Fin 2 → ℝ) ≠ ![1, 0] := hne 0 (by norm_num)
  have h1n : (![0, 1] : Fin 2 → ℝ) ≠ ![1, 0] := hne 0 (by norm_num)
  have h00_A : (![0, 0] : Fin 2 → ℝ) ∈ Apos := Finset.mem_insert_self _ _
  have hdisj : Disjoint Apos Aneg := Finset.disjoint_left.mpr fun a ha hb ↦ by
    simp only [Apos, Aneg, Finset.mem_insert, Finset.mem_singleton] at ha hb; subst hb
    rcases ha with e | e | e <;> [exact h0n e.symm; exact h2n e.symm; exact h1n e.symm]
  have hneg : Aneg.Nonempty := ⟨![1, 0], Finset.mem_singleton_self _⟩
  have h10_mid : (![1, 0] : Fin 2 → ℝ) = (1 / 2 : ℝ) • ![0, 0] + (1 / 2 : ℝ) • ![2, 0] := by
    ext i; fin_cases i <;> norm_num
  have hsub_pos : (Aneg : Set (Fin 2 → ℝ)) ⊆ supportHull Apos := fun b hb ↦ by
    rw [Finset.mem_singleton.mp (Finset.mem_coe.mp hb), supportHull_def, h10_mid]
    exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Finset.mem_coe.mpr h00_A))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (by simp [Apos]))) (by norm_num)
      (by norm_num) (by norm_num)
  have hvert := (supportHull_union_eq_left hsub_pos) ▸ polytopeVertices_supportHull_subset Apos
  have hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg) :=
    mem_posCoeffOrthant_iff.mpr fun a ↦ by dsimp [c]; split_ifs <;> norm_num
  have hh := isLiftingHeight_unitNegHeight Apos Aneg
  have hft_eq (t : ℝ) : viroSignomial Apos Aneg c h t = Finsupp.single ![0, 0] 1 +
      Finsupp.single ![2, 0] 1 + Finsupp.single ![0, 1] 1 + Finsupp.single ![1, 0] (-(2 * t)) := by
    have hp {v : Fin 2 → ℝ} (hv : v ∈ Apos) : viroSignomial Apos Aneg c h t v = 1 := by
      have hn := Finset.disjoint_left.mp hdisj hv
      rw [viroSignomial_def, signomialOfNonsigned_apply_of_mem_left _ hv, viroCoeff_apply]
      dsimp only [c, h]; rw [unitNegHeight_of_notMem hn, Real.rpow_zero, mul_one]
      exact ite_eq_right_iff.mpr fun e ↦ absurd (e ▸ Finset.mem_singleton_self _) hn
    ext a; simp only [Finsupp.coe_add, Pi.add_apply]
    rcases eq_or_ne a ![0, 0] with rfl | ha0
    · rw [hp h00_A]; simp [h01, h02, h0n]
    rcases eq_or_ne a ![2, 0] with rfl | ha2
    · rw [hp (by simp [Apos])]; simp [h01.symm, h12, h2n]
    rcases eq_or_ne a ![0, 1] with rfl | ha01
    · rw [hp (by simp [Apos])]; simp [h02.symm, h12.symm, h1n]
    rcases eq_or_ne a ![1, 0] with rfl | ha10
    · rw [viroSignomial_def, signomialOfNonsigned_apply_of_mem_right hdisj _
        (Finset.mem_singleton_self _), viroCoeff_apply]; dsimp only [c, h]
      rw [unitNegHeight_of_mem (Finset.mem_singleton_self _), Real.rpow_one]
      simp [h0n.symm, h2n.symm, h1n.symm]
    have ha_not : a ∉ Apos ∪ Aneg := fun hA ↦ by
      simp only [Finset.mem_union, Apos, Aneg, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with (rfl | rfl | rfl) | rfl; exacts [ha0 rfl, ha2 rfl, ha01 rfl, ha10 rfl]
    simp [ha0, ha2, ha01, ha10, viroSignomial_def, signomialOfNonsigned_apply_of_notMem _ ha_not]
  have heval (t : ℝ) (x : Fin 2 → ℝ) :
      evalSignomial (viroSignomial Apos Aneg c h t) x = 1 + (x 0) ^ 2 + x 1 - 2 * t * x 0 := by
    rw [hft_eq]; simp only [evalSignomial_add, evalSignomial_single, Signomial.monomialRpow_def,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_zero, Real.rpow_one,
      Real.rpow_two]; ring
  have h1_pos (x : Fin 2 → ℝ) (hx : x ∈ Signomial.posOrthant 2) :
      0 < evalSignomial (viroSignomial Apos Aneg c h 1) x := by
    rw [heval 1 x]; nlinarith [sq_nonneg (x 0 - 1), Signomial.mem_posOrthant_iff.mp hx 1]
  have hcop : IsCopositive (signomialOfNonsigned Apos Aneg c) := by
    rw [← viroSignomial_one Apos Aneg c h, isCopositive_iff]; exact fun x hx ↦ (h1_pos x hx).le
  have hzero1 : posZeroSet (viroSignomial Apos Aneg c h 1) = ∅ := by
    ext x; simp only [mem_posZeroSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hx ↦ (h1_pos x hx).ne'
  have hN_eq : N = Set.Ioi (1 : ℝ) := by
    ext t; simp only [N, Set.mem_ofPred_eq, Set.mem_Ioi]
    refine ⟨fun ⟨_, x, hx_z⟩ ↦ ?_, fun ht ↦ ⟨zero_lt_one.trans ht, ![1, 2 * (t - 1)],
      mem_posZeroSet_iff.mpr ⟨Signomial.mem_posOrthant_iff.mpr
        (Fin.forall_fin_two.mpr ⟨by simp, by simp; linarith⟩),
      by simp only [heval t, Matrix.cons_val_zero, Matrix.cons_val_one]; ring⟩⟩⟩
    obtain ⟨hx, hevx⟩ := mem_posZeroSet_iff.mp hx_z; rw [heval t x] at hevx
    by_contra hle; push Not at hle; nlinarith [sq_nonneg (x 0 - 1),
      mul_nonneg (sub_nonneg.mpr hle) (Signomial.mem_posOrthant_iff.mp hx 0).le,
      Signomial.mem_posOrthant_iff.mp hx 1]
  have hN_ne : N ≠ Set.Ici (1 : ℝ) := fun heq ↦ lt_irrefl (1 : ℝ) <| Set.mem_Ioi.mp <| by
    rw [← hN_eq, heq]; exact Set.mem_Ici.mpr le_rfl
  obtain ⟨⟨t₁, ht₁_mem, _, ht₁_least, ht₁_cop⟩, _⟩ :=
    copositivity_criterion_signomial hdisj hneg hvert hc hh
  have hsInf : sInf N = t₁ :=
    (posZeroSet_viroSignomial_nonempty_threshold hdisj hneg hvert hc hh ht₁_least).2.2
  have ht₁_eq : t₁ = 1 := by rw [← hsInf, hN_eq, csInf_Ioi]
  have ht₂_least := ht₁_eq ▸ isLeast_allFaces_of_isLeast_crit hdisj hvert hc hh ht₁_mem ht₁_cop
  exact ⟨hdisj, hneg, hvert, hc, hh, ht₁_eq ▸ ht₁_least, ht₂_least, hcop, hzero1, hN_eq, hN_ne⟩

/-- **Theorem A (introductory copositivity criterion)** (`main.tex:249-254`) for real
signomials along `unitNegHeight`. -/
theorem thm_alphabetic_criterion {n : ℕ} [DecidableEq (Fin n → ℝ)] (f : RealSignomial n)
    (hneg : (negSupport f).Nonempty)
    (hvert : polytopeVertices (supportHull f.support) ⊆ (posSupport f : Set (Fin n → ℝ))) :
    let Apos := posSupport f; let Aneg := negSupport f
    let c := nonsignedCoeff Apos Aneg f; let h := unitNegHeight Apos Aneg
    (∃ t_star ∈ allFacesCritParamSet Apos Aneg c h,
      0 < t_star ∧ IsLeast (allFacesCritParamSet Apos Aneg c h) t_star) ∧
    ∀ t_star, IsLeast (allFacesCritParamSet Apos Aneg c h) t_star →
      (IsCopositive f ↔ 1 ≤ t_star) := by
  intro Apos Aneg c h
  have hf : HasSignedSupport f Apos Aneg := by rw [hasSignedSupport_def]; exact ⟨rfl, rfl⟩
  obtain ⟨hmin, hiff⟩ := allFaces_copositivity_criterion (disjoint_posSupport_negSupport f)
    hneg (hf.support_eq ▸ hvert) (nonsignedCoeff_mem_posCoeffOrthant f)
    (isLiftingHeight_unitNegHeight Apos Aneg)
  exact ⟨hmin, fun t_star ht_star ↦ by
    rw [← hiff t_star ht_star, signomialOfNonsigned_nonsignedCoeff hf]⟩

/-- **Theorem A (Laurent specialization)** for $p \in \mathbb{R}[x_1^{\pm 1},\dots,x_n^{\pm 1}]$. -/
theorem thm_alphabetic_criterion_laurent {n : ℕ} [DecidableEq (Fin n → ℝ)] (p : LaurentPoly n ℝ)
    (hneg : (negSupport (laurentToSignomial p)).Nonempty)
    (hvert : polytopeVertices (supportHull (laurentToSignomial p).support) ⊆
      (posSupport (laurentToSignomial p) : Set (Fin n → ℝ))) :
    let f := laurentToSignomial p; let Apos := posSupport f; let Aneg := negSupport f
    let c := nonsignedCoeff Apos Aneg f; let h := unitNegHeight Apos Aneg
    (∃ t_star ∈ allFacesCritParamSet Apos Aneg c h,
      0 < t_star ∧ IsLeast (allFacesCritParamSet Apos Aneg c h) t_star) ∧
    ∀ t_star, IsLeast (allFacesCritParamSet Apos Aneg c h) t_star →
      ((∀ x ∈ Signomial.posOrthant n, 0 ≤ evalLaurent p x) ↔ 1 ≤ t_star) := by
  obtain ⟨hmin, hiff⟩ := thm_alphabetic_criterion (laurentToSignomial p) hneg hvert
  exact ⟨hmin, fun t_star ht_star ↦ by
    rw [← hiff t_star ht_star, isCopositive_iff]
    exact forall₂_congr fun x _ ↦ by rw [evalSignomial_laurentToSignomial]⟩

end CopositivityCriterion

/-! ### 3. Relative-interior copositivity specialization (Corollary 2.10) -/

section InteriorSpecialization

/-- Single-system critical parameter set $\{t > 0 \mid \exists x > 0, F(c \star t^h, x) = 0\}$. -/
def interiorCritParamSet {n : ℕ} [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℝ))
    (c h : ↑(Apos ∪ Aneg) → ℝ) : Set ℝ :=
  {t : ℝ | 0 < t ∧ ∃ x ∈ Signomial.posOrthant n, critSystem Apos Aneg (viroCoeff c h t) x = 0}

theorem interiorCritParamSet_def {n : ℕ} [DecidableEq (Fin n → ℝ)]
    (Apos Aneg : Finset (Fin n → ℝ)) (c h : ↑(Apos ∪ Aneg) → ℝ) :
    interiorCritParamSet Apos Aneg c h = {t : ℝ | 0 < t ∧ ∃ x ∈ Signomial.posOrthant n,
      critSystem Apos Aneg (viroCoeff c h t) x = 0} := by rfl

theorem mem_interiorCritParamSet_iff_posSingSet {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} {c h : ↑(Apos ∪ Aneg) → ℝ} {t : ℝ} :
    t ∈ interiorCritParamSet Apos Aneg c h ↔
      0 < t ∧ (posSingSet (viroSignomial Apos Aneg c h t)).Nonempty := by
  simp only [interiorCritParamSet_def, Set.mem_ofPred_eq, viroSignomial_def]
  exact and_congr_right fun _ ↦ ⟨fun ⟨x, hx, hc⟩ ↦ ⟨x, (critSystem_eq_zero_iff hx).mp hc⟩,
    fun ⟨x, hx⟩ ↦ ⟨x, (mem_posSingSet_iff.mp hx).1,
      (critSystem_eq_zero_iff (mem_posSingSet_iff.mp hx).1).mpr hx⟩⟩

/-- Integer-support single-system critical parameter set along a Viro path. -/
noncomputable def laurentInteriorCritParamSet {n : ℕ} [DecidableEq (Fin n → ℤ)]
    [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℤ))
    (c h : ↑(Apos ∪ Aneg) → ℝ) : Set ℝ :=
  interiorCritParamSet (castSupport Apos) (castSupport Aneg)
    (castSignedFun Apos Aneg c) (castSignedFun Apos Aneg h)

theorem laurentInteriorCritParamSet_def {n : ℕ} [DecidableEq (Fin n → ℤ)]
    [DecidableEq (Fin n → ℝ)] (Apos Aneg : Finset (Fin n → ℤ)) (c h : ↑(Apos ∪ Aneg) → ℝ) :
    laurentInteriorCritParamSet Apos Aneg c h = interiorCritParamSet (castSupport Apos)
      (castSupport Aneg) (castSignedFun Apos Aneg c) (castSignedFun Apos Aneg h) := by rfl

theorem critParamSet_eq_interiorCritParamSet_of_relint {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hneg : Aneg.Nonempty)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    (c h : ↑(Apos ∪ Aneg) → ℝ) :
    critParamSet Apos Aneg c h = interiorCritParamSet Apos Aneg c h := by
  let P := supportHull (Apos ∪ Aneg)
  have hHull_eq := supportHull_union_eq_left (hrelint.trans intrinsicInterior_subset)
  have hface_eq_P {F : Set (Fin n → ℝ)} (hF : Convex.IsFace P F)
      (hFn : (F ∩ (Aneg : Set (Fin n → ℝ))).Nonempty) : F = P := by
    obtain ⟨b, hbF, hb_neg⟩ := hFn
    have hb_int : b ∈ intrinsicInterior ℝ P := by
      dsimp only [P]; rw [hHull_eq]; exact hrelint hb_neg
    have hP_min : P = Convex.minimalFace P b := (Convex.eq_minimalFace_iff_mem_intrinsicInterior
      (isPolytope_supportHull _) (Convex.isFace_self P) (intrinsicInterior_subset hb_int)).mpr
        hb_int
    exact Set.Subset.antisymm hF.subset (hP_min ▸ Convex.minimalFace_subset hF hbF)
  obtain ⟨b₀, hb₀⟩ := hneg; have hΓ_eq : negCarrierFace Apos Aneg = P :=
    hface_eq_P (isFace_negCarrierFace Apos Aneg) ⟨b₀, subset_negCarrierFace Apos Aneg hb₀, hb₀⟩
  ext t; rw [mem_critParamSet_iff_posSingSet, mem_interiorCritParamSet_iff_posSingSet]
  refine and_congr_right fun _ ↦ ⟨fun ⟨Γ', hΓ', hs⟩ ↦ ?_, fun hs ↦ ⟨P, ⟨hΓ_eq.symm ▸
    Convex.isFace_self P, ⟨b₀, subset_supportHull _ (Finset.mem_union_right _ hb₀), hb₀⟩⟩,
    by dsimp only [P]; rwa [truncation_viroSignomial_supportHull]⟩⟩
  rw [hface_eq_P (hΓ_eq ▸ hΓ'.1) hΓ'.2, truncation_viroSignomial_supportHull] at hs; exact hs

/-- Exact threshold equality $[t_*, \infty) = \{t > 0 \mid V_{>0}(f_t) \neq \varnothing\}$ under
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$. -/
theorem posZeroSet_viroSignomial_nonempty_eq_Ici_of_relint {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hneg : Aneg.Nonempty)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h)
    {t_star : ℝ} (ht_star : IsLeast (critParamSet Apos Aneg c h) t_star) :
    Set.Ici t_star = {t : ℝ | 0 < t ∧ (posZeroSet (viroSignomial Apos Aneg c h t)).Nonempty} := by
  have hvert := (supportHull_union_eq_left (hrelint.trans intrinsicInterior_subset)) ▸
    polytopeVertices_supportHull_subset Apos
  obtain ⟨hIoi, hIci, _⟩ :=
    posZeroSet_viroSignomial_nonempty_threshold hdisj hneg hvert hc hh ht_star
  refine Set.Subset.antisymm (fun t ht ↦ ?_) hIci
  rcases eq_or_lt_of_le ht with rfl | hgt
  · obtain ⟨ht_pos, x, hx_sing⟩ := mem_interiorCritParamSet_iff_posSingSet.mp
      ((critParamSet_eq_interiorCritParamSet_of_relint hneg hrelint c h) ▸ ht_star.1)
    exact ⟨ht_pos, x, posSingSet_subset_posZeroSet _ hx_sing⟩
  · exact hIoi hgt

/-- **Relative-interior copositivity criterion (signomial form)**. -/
theorem cor_copositivity_interior_signomial {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) (hneg : Aneg.Nonempty)
    (hrelint : (Aneg : Set (Fin n → ℝ)) ⊆ intrinsicInterior ℝ (supportHull Apos))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    (∃ t_star ∈ interiorCritParamSet Apos Aneg c h,
      0 < t_star ∧ IsLeast (interiorCritParamSet Apos Aneg c h) t_star ∧
      ∀ t > 0, IsCopositive (viroSignomial Apos Aneg c h t) ↔ t ≤ t_star) ∧
    ∀ t_star, IsLeast (interiorCritParamSet Apos Aneg c h) t_star →
      (IsCopositive (signomialOfNonsigned Apos Aneg c) ↔ 1 ≤ t_star) := by
  have hvert := (supportHull_union_eq_left (hrelint.trans intrinsicInterior_subset)) ▸
    polytopeVertices_supportHull_subset Apos
  rw [← critParamSet_eq_interiorCritParamSet_of_relint hneg hrelint c h]
  exact copositivity_criterion_signomial hdisj hneg hvert hc hh

/-- **Corollary 2.10** (`main.tex:756-764`) under
$\mathcal{A}_- \subseteq \mathrm{relint}(\mathrm{conv}(\mathcal{A}_+))$. -/
theorem cor_copositivity_interior {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)} (hdisj : Disjoint Apos Aneg) (hneg : Aneg.Nonempty)
    (hrelint : (castSupport Aneg : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (castSupport Apos)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℝ} (hh : IsLiftingHeight {a : ↑(Apos ∪ Aneg) | a.1 ∈ Aneg} h) :
    (∃ t_star ∈ laurentInteriorCritParamSet Apos Aneg c h,
      0 < t_star ∧ IsLeast (laurentInteriorCritParamSet Apos Aneg c h) t_star) ∧
    ∀ t_star, IsLeast (laurentInteriorCritParamSet Apos Aneg c h) t_star →
      (IsCopositive (laurentToSignomial (laurentOfNonsigned Apos Aneg c)) ↔ 1 ≤ t_star) := by
  have hneg' : (castSupport Aneg).Nonempty :=
    let ⟨b, hb⟩ := hneg; ⟨castExp b, mem_castSupport_castExp_iff.mpr hb⟩
  have hu : castSupport (Apos ∪ Aneg) = castSupport Apos ∪ castSupport Aneg := by
    ext y; exact mem_castSupport_iff.trans mem_castSupport_union_iff.symm
  have hvert := (hu ▸ supportHull_union_eq_left (hrelint.trans intrinsicInterior_subset)) ▸
    polytopeVertices_supportHull_subset (castSupport Apos)
  rw [laurentInteriorCritParamSet_def,
    ← critParamSet_eq_interiorCritParamSet_of_relint hneg' hrelint _ _, ← laurentCritParamSet_def]
  exact thm_criterion_copositivity_laurent hdisj hneg hvert hc hh

/-- Integer-height convenience wrapper for `cor_copositivity_interior`. -/
theorem cor_copositivity_interior_int {n : ℕ} [DecidableEq (Fin n → ℤ)] [DecidableEq (Fin n → ℝ)]
    {Apos Aneg : Finset (Fin n → ℤ)} (hdisj : Disjoint Apos Aneg) (hneg : Aneg.Nonempty)
    (hrelint : (castSupport Aneg : Set (Fin n → ℝ)) ⊆
      intrinsicInterior ℝ (supportHull (castSupport Apos)))
    {c : ↑(Apos ∪ Aneg) → ℝ} (hc : c ∈ posCoeffOrthant ↑(Apos ∪ Aneg))
    {h : ↑(Apos ∪ Aneg) → ℤ} (hpos : ∀ a, a.1 ∈ Aneg → 0 < h a)
    (hzero : ∀ a, a.1 ∉ Aneg → h a = 0) : let hR : ↑(Apos ∪ Aneg) → ℝ := fun a ↦ (h a : ℝ)
    (∃ t_star ∈ laurentInteriorCritParamSet Apos Aneg c hR,
      0 < t_star ∧ IsLeast (laurentInteriorCritParamSet Apos Aneg c hR) t_star) ∧
    ∀ t_star, IsLeast (laurentInteriorCritParamSet Apos Aneg c hR) t_star →
      (IsCopositive (laurentToSignomial (laurentOfNonsigned Apos Aneg c)) ↔ 1 ≤ t_star) :=
  cor_copositivity_interior hdisj hneg hrelint hc (isLiftingHeight_intCast hpos hzero)

end InteriorSpecialization

/-! ### 4. Simplex barycentric coordinates, RREF of the critical matrix, and normalization -/

section BarycentricAndNormalization

private lemma mulVec_inv_mulVec {m : Type*} [Fintype m] [DecidableEq m] {M : Matrix m m ℝ}
    (hM : IsUnit M.det) (v : m → ℝ) : M⁻¹ *ᵥ (M *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hM, Matrix.one_mulVec]

/-- Homogeneous lifting $\hat{v} = (1, v) \in \mathbb{R}^{n+1}$ of $v \in \mathbb{R}^n$. -/
def liftVec {n : ℕ} (v : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cons 1 v
@[simp] theorem liftVec_zero {n : ℕ} (v : Fin n → ℝ) : liftVec v 0 = 1 := by rfl
@[simp] theorem liftVec_succ {n : ℕ} (v : Fin n → ℝ) (i : Fin n) : liftVec v i.succ = v i := by rfl

/-- Homogeneous vertex matrix $\hat{A} = (\hat{a}_0 \;\cdots\; \hat{a}_n)$. -/
def hatMatrix {n : ℕ} (a : Fin (n + 1) → (Fin n → ℝ)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun k i ↦ liftVec (a i) k

theorem isUnit_hatMatrix {n : ℕ} {a : Fin (n + 1) → (Fin n → ℝ)} (ha : AffineIndependent ℝ a) :
    IsUnit (hatMatrix a) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro u v huv
  have hw0 : hatMatrix a *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  refine funext fun i ↦ sub_eq_zero.mp ((affineIndependent_iff.mp ha) Finset.univ (u - v)
    (by simpa [hatMatrix, Matrix.mulVec, dotProduct] using congrFun hw0 0) (by
      ext j; have hj := congrFun hw0 j.succ; simp only [hatMatrix, Matrix.of_apply, liftVec_succ,
        Matrix.mulVec, dotProduct, Pi.zero_apply] at hj
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj)
    i (Finset.mem_univ i))

private lemma isUnit_det_hatMatrix {n : ℕ} {a : Fin (n + 1) → (Fin n → ℝ)}
    (ha : AffineIndependent ℝ a) : IsUnit (hatMatrix a).det :=
  (Matrix.isUnit_iff_isUnit_det (hatMatrix a)).mp (isUnit_hatMatrix ha)

/-- Barycentric coordinates $\lambda^b = \hat{A}^{-1} \hat{b} \in \mathbb{R}^{n+1}$. -/
noncomputable def barycentricCoords {n : ℕ} (a : Fin (n + 1) → (Fin n → ℝ)) (b : Fin n → ℝ) :
    Fin (n + 1) → ℝ := (hatMatrix a)⁻¹ *ᵥ liftVec b

theorem hatMatrix_mulVec_barycentricCoords {n : ℕ} {a : Fin (n + 1) → (Fin n → ℝ)}
    (ha : AffineIndependent ℝ a) (b : Fin n → ℝ) :
    hatMatrix a *ᵥ barycentricCoords a b = liftVec b := by
  rw [barycentricCoords, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_det_hatMatrix ha),
    Matrix.one_mulVec]

@[simp] theorem barycentricCoords_self {n : ℕ} {a : Fin (n + 1) → (Fin n → ℝ)}
    (ha : AffineIndependent ℝ a) (i : Fin (n + 1)) : barycentricCoords a (a i) = Pi.single i 1 := by
  have hcol : hatMatrix a *ᵥ Pi.single i (1 : ℝ) = liftVec (a i) := by
    ext k; simp [hatMatrix, Matrix.mulVec_single]
  rw [barycentricCoords, ← hcol, mulVec_inv_mulVec (isUnit_det_hatMatrix ha)]

theorem sum_barycentricCoords {n : ℕ} {a : Fin (n + 1) → (Fin n → ℝ)}
    (ha : AffineIndependent ℝ a) (b : Fin n → ℝ) : ∑ i, barycentricCoords a b i = 1 := by
  simpa [hatMatrix, Matrix.mulVec,
    dotProduct] using congrFun (hatMatrix_mulVec_barycentricCoords ha b) 0

theorem sum_barycentricCoords_smul {n : ℕ} {a : Fin (n + 1) → (Fin n → ℝ)}
    (ha : AffineIndependent ℝ a) (b : Fin n → ℝ) : ∑ i, barycentricCoords a b i • a i = b := by
  ext j; have hj := congrFun (hatMatrix_mulVec_barycentricCoords ha b) j.succ
  simpa [hatMatrix, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    mul_comm] using hj

theorem eq_barycentricCoords_of_sum_eq_one {n : ℕ} {a : Fin (n + 1) → (Fin n → ℝ)}
    (ha : AffineIndependent ℝ a) {b : Fin n → ℝ} {w : Fin (n + 1) → ℝ}
    (hsum : ∑ i, w i = 1) (hcomb : ∑ i, w i • a i = b) : w = barycentricCoords a b := by
  have hmul : hatMatrix a *ᵥ w = liftVec b := by
    ext k; refine Fin.cases (by simpa [hatMatrix, Matrix.mulVec, dotProduct] using hsum) (fun j ↦ by
      have hj := congrFun hcomb j; simpa [hatMatrix, Matrix.mulVec, dotProduct, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm] using hj) k
  rw [barycentricCoords, ← hmul, mulVec_inv_mulVec (isUnit_det_hatMatrix ha)]

private lemma barycentricCoords_affine_comb {n : ℕ} (a : Fin (n + 1) → (Fin n → ℝ))
    (x y : Fin n → ℝ) (s t : ℝ) (hst : s + t = 1) : barycentricCoords a (s • x + t • y) =
      s • barycentricCoords a x + t • barycentricCoords a y := by
  have hlift : liftVec (s • x + t • y) = s • liftVec x + t • liftVec y := by
    ext k; refine Fin.cases (by simp [hst]) (fun _ ↦ by simp) k
  rw [barycentricCoords, hlift, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]; rfl

theorem mem_convexHull_range_iff_barycentricCoords_nonneg {n : ℕ}
    {a : Fin (n + 1) → (Fin n → ℝ)} (ha : AffineIndependent ℝ a) {b : Fin n → ℝ} :
    b ∈ convexHull ℝ (Set.range a) ↔ ∀ i, 0 ≤ barycentricCoords a b i := by
  constructor
  · refine fun hb ↦ convexHull_min (s := Set.range a)
      (t := {x | ∀ i, 0 ≤ barycentricCoords a x i}) ?_ ?_ hb
    · rintro _ ⟨j, rfl⟩ i; rw [barycentricCoords_self ha j]; by_cases hij : i = j <;> simp [hij]
    · intro x hx y hy s t hs ht hst i; rw [barycentricCoords_affine_comb a x y s t hst]
      exact add_nonneg (mul_nonneg hs (hx i)) (mul_nonneg ht (hy i))
  · intro hnn; rw [← sum_barycentricCoords_smul ha b]
    exact (convex_convexHull ℝ (Set.range a)).sum_mem (fun i _ ↦ hnn i)
      (sum_barycentricCoords ha b) fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩

theorem mem_interior_convexHull_range_iff_barycentricCoords_pos {n : ℕ}
    {a : Fin (n + 1) → (Fin n → ℝ)} (ha : AffineIndependent ℝ a) {b : Fin n → ℝ} :
    b ∈ interior (convexHull ℝ (Set.range a)) ↔ ∀ i, 0 < barycentricCoords a b i := by
  refine ⟨fun hb_int i₀ ↦ ?_, fun hpos ↦ ?_⟩
  · by_cases hn : n = 0
    · subst hn; have h1 := sum_barycentricCoords ha b; rw [Fin.sum_univ_one] at h1
      rw [show i₀ = 0 from Fin.ext (Nat.lt_one_iff.mp i₀.2)]; linarith
    · let j₀ : Fin (n + 1) := if i₀ = 0 then ⟨1, by omega⟩ else 0
      have hij : j₀ ≠ i₀ := by
        by_cases h0 : i₀ = 0 <;> [simp [j₀, h0, Fin.ext_iff]; simp [j₀, h0, Ne.symm h0]]
      let γ : ℝ → (Fin n → ℝ) := fun t ↦ b - t • (a i₀ - a j₀)
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp <|
        ((by dsimp only [γ]; fun_prop : Continuous γ).continuousAt (x := (0 : ℝ)))
          |>.preimage_mem_nhds (mem_interior_iff_mem_nhds.mp (by simpa [γ] using hb_int))
      have hmem := hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero,
        abs_of_pos (half_pos hδ_pos)]; exact half_lt_self hδ_pos)
      let w : Fin (n + 1) → ℝ :=
        barycentricCoords a b - (δ / 2) • Pi.single i₀ 1 + (δ / 2) • Pi.single j₀ 1
      have hw : w = barycentricCoords a (γ (δ / 2)) := eq_barycentricCoords_of_sum_eq_one ha
        (by simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
            Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Pi.single_apply,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sum_barycentricCoords ha b]; ring)
        (by simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, add_smul,
              sub_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
              sum_barycentricCoords_smul ha b, γ]
            have hsing (k₀ : Fin (n + 1)) : ∑ k,
                (δ / 2 * (Pi.single k₀ (1 : ℝ) : Fin (n + 1) → ℝ) k) • a k = (δ / 2) • a k₀ := by
              rw [Finset.sum_eq_single k₀ (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk]) (by simp)]
              simp
            rw [hsing i₀, hsing j₀, smul_sub]; abel)
      have hnn := (mem_convexHull_range_iff_barycentricCoords_nonneg ha).mp hmem i₀
      rw [← hw] at hnn; simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, mul_one, mul_zero, add_zero] at hnn
      linarith
  · have hopen : IsOpen {x : Fin n → ℝ | ∀ i, 0 < barycentricCoords a x i} := by
      rw [show {x : Fin n → ℝ | ∀ i, 0 < barycentricCoords a x i} =
          ⋂ i : Fin (n + 1), {x | 0 < barycentricCoords a x i} by ext; simp]
      refine isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const ?_
      change Continuous fun x : Fin n → ℝ ↦ ((hatMatrix a)⁻¹ *ᵥ Fin.cons 1 x) i
      simp only [Matrix.mulVec, dotProduct]; fun_prop
    have hsub : {x : Fin n → ℝ | ∀ i, 0 < barycentricCoords a x i} ⊆
        convexHull ℝ (Set.range a) := fun x hx ↦
      (mem_convexHull_range_iff_barycentricCoords_nonneg ha).mpr fun i ↦ (hx i).le
    exact interior_maximal hsub hopen hpos

/-- Left multiplication of `critMatrix` by $\hat{A}^{-1}$ on positive columns $a_i$. -/
theorem inv_hatMatrix_mul_critMatrix_pos {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {a : Fin (n + 1) → (Fin n → ℝ)} (ha : AffineIndependent ℝ a)
    {Apos Aneg : Finset (Fin n → ℝ)} (i : Fin (n + 1)) (hi : a i ∈ Apos) :
    let col : ↑(Apos ∪ Aneg) := ⟨a i, Finset.mem_union_left _ hi⟩
    (fun k ↦ ((hatMatrix a)⁻¹ * critMatrix Apos Aneg) k col) = Pi.single i 1 := by
  intro col; have hcol : (fun k ↦ critMatrix Apos Aneg k col) = liftVec (a i) := by
    ext k; rw [critMatrix_def, Matrix.of_apply, signVec_of_mem_left hi, mul_one]
    exact Fin.cases rfl (fun _ ↦ rfl) k
  exact show ((hatMatrix a)⁻¹ *ᵥ fun k ↦ critMatrix Apos Aneg k col) = Pi.single i 1 from
    hcol ▸ barycentricCoords_self ha i

/-- Left multiplication of `critMatrix` by $\hat{A}^{-1}$ on negative columns $b$. -/
theorem inv_hatMatrix_mul_critMatrix_neg {n : ℕ} [DecidableEq (Fin n → ℝ)]
    {a : Fin (n + 1) → (Fin n → ℝ)} (ha : AffineIndependent ℝ a)
    {Apos Aneg : Finset (Fin n → ℝ)} (hdisj : Disjoint Apos Aneg) {b : Fin n → ℝ} (hb : b ∈ Aneg) :
    let col : ↑(Apos ∪ Aneg) := ⟨b, Finset.mem_union_right _ hb⟩
    (fun k ↦ ((hatMatrix a)⁻¹ * critMatrix Apos Aneg) k col) = -barycentricCoords a b := by
  intro col; have hcol : (fun k ↦ critMatrix Apos Aneg k col) = -liftVec b := by
    ext k; rw [critMatrix_def, Matrix.of_apply, signVec_of_mem_right hdisj hb, mul_neg_one]
    exact Fin.cases rfl (fun _ ↦ rfl) k
  change ((hatMatrix a)⁻¹ *ᵥ fun k ↦ critMatrix Apos Aneg k col) = -barycentricCoords a b
  rw [hcol, Matrix.mulVec_neg, ← hatMatrix_mulVec_barycentricCoords ha b,
    mulVec_inv_mulVec (isUnit_det_hatMatrix ha)]

/-- Edge matrix $N \in \mathbb{R}^{n \times n}$ with $j$-th column $a_{j+1} - a_0$. -/
def simplexEdgeMatrix {n : ℕ} (a : Fin (n + 1) → (Fin n → ℝ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k j ↦ a j.succ k - a 0 k

theorem isUnit_simplexEdgeMatrix {n : ℕ} {a : Fin (n + 1) → (Fin n → ℝ)}
    (ha : AffineIndependent ℝ a) : IsUnit (simplexEdgeMatrix a) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]; intro u v huv
  have hw0 : simplexEdgeMatrix a *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  let w : Fin (n + 1) → ℝ := Fin.cons (-∑ j : Fin n, (u - v) j) (u - v)
  refine funext fun j ↦ sub_eq_zero.mp ((affineIndependent_iff.mp ha) Finset.univ w
    (by simp [w, Fin.sum_univ_succ]) (by
      ext k; have hk := congrFun hw0 k; simp only [simplexEdgeMatrix, Matrix.of_apply,
        Matrix.mulVec, dotProduct, Pi.zero_apply] at hk
      simp only [Fin.sum_univ_succ, w, Fin.cons_zero, Fin.cons_succ, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hlin : (-∑ j : Fin n, (u - v) j) * a 0 k + ∑ j : Fin n, (u - v) j * a j.succ k =
          ∑ j : Fin n, (a j.succ k - a 0 k) * (u - v) j := by
        rw [neg_mul, Finset.sum_mul, ← sub_eq_neg_add, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      linarith) j.succ (Finset.mem_univ _))

private lemma isUnit_det_simplexEdgeMatrix {n : ℕ} {a : Fin (n + 1) → (Fin n → ℝ)}
    (ha : AffineIndependent ℝ a) : IsUnit (simplexEdgeMatrix a).det :=
  (Matrix.isUnit_iff_isUnit_det (simplexEdgeMatrix a)).mp (isUnit_simplexEdgeMatrix ha)

/-- Simplex normalization $\psi(x) = N^{-1}(x - a_0)$ sending $a_0$ to $0$, $a_{j+1}$ to $e_j$. -/
noncomputable def simplexNormalizeEquiv {n : ℕ} (a : Fin (n + 1) → (Fin n → ℝ))
    (ha : AffineIndependent ℝ a) : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ) :=
  have hdet := isUnit_det_simplexEdgeMatrix ha
  AffineEquiv.mk' (fun x ↦ (simplexEdgeMatrix a)⁻¹ *ᵥ (x - a 0))
    (LinearEquiv.ofLinearMap (Matrix.toLin' (simplexEdgeMatrix a)⁻¹)
      (Matrix.toLin' (simplexEdgeMatrix a))
      (by rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.toLin'_one]))
    (a 0) (fun x ↦ by simp [vsub_eq_sub, vadd_eq_add, Matrix.mulVec_sub])

@[simp] theorem simplexNormalizeEquiv_zero {n : ℕ} (a : Fin (n + 1) → (Fin n → ℝ))
    (ha : AffineIndependent ℝ a) : simplexNormalizeEquiv a ha (a 0) = 0 := by
  change (simplexEdgeMatrix a)⁻¹ *ᵥ (a 0 - a 0) = 0; simp

@[simp] theorem simplexNormalizeEquiv_succ {n : ℕ} (a : Fin (n + 1) → (Fin n → ℝ))
    (ha : AffineIndependent ℝ a) (j : Fin n) : simplexNormalizeEquiv a ha (a j.succ) =
      Pi.single j 1 := by
  have hcol : simplexEdgeMatrix a *ᵥ Pi.single j (1 : ℝ) = a j.succ - a 0 := by
    ext k; simp [simplexEdgeMatrix, Matrix.mulVec_single]
  change (simplexEdgeMatrix a)⁻¹ *ᵥ (a j.succ - a 0) = Pi.single j 1
  rw [← hcol, mulVec_inv_mulVec (isUnit_det_simplexEdgeMatrix ha)]

theorem simplexNormalizeEquiv_apply_eq_barycentric {n : ℕ} (a : Fin (n + 1) → (Fin n → ℝ))
    (ha : AffineIndependent ℝ a) (b : Fin n → ℝ) :
    simplexNormalizeEquiv a ha b = fun j ↦ barycentricCoords a b j.succ := by
  have hb_diff : b - a 0 = simplexEdgeMatrix a *ᵥ fun j ↦ barycentricCoords a b j.succ := by
    have h1 := sum_barycentricCoords ha b; have h2 := sum_barycentricCoords_smul ha b
    ext k; have hk := congrFun h2 k
    simp only [Fin.sum_univ_succ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1 hk
    simp only [Pi.sub_apply, simplexEdgeMatrix, Matrix.of_apply, Matrix.mulVec, dotProduct]
    calc b k - a 0 k = (barycentricCoords a b 0 * a 0 k + ∑ i : Fin n, barycentricCoords a b
          i.succ * a i.succ k) - (barycentricCoords a b 0 + ∑ j : Fin n, barycentricCoords a b
          j.succ) * a 0 k := by rw [hk, h1, one_mul]
      _ = ∑ j : Fin n, (a j.succ k - a 0 k) * barycentricCoords a b j.succ := by
        rw [add_mul, add_sub_add_left_eq_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
  change (simplexEdgeMatrix a)⁻¹ *ᵥ (b - a 0) = fun j ↦ barycentricCoords a b j.succ
  rw [hb_diff, mulVec_inv_mulVec (isUnit_det_simplexEdgeMatrix ha)]

end BarycentricAndNormalization
end Papers.arxiv_2512_07373
