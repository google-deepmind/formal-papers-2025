module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiyoharu Kawana, "Landau theory for lattice
   higher gauge theory and Kramers-Wannier duality", arXiv:2507.06555 (v1),
   https://arxiv.org/abs/2507.06555. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_06555.GaugeTheory
public import Papers.arxiv_2507_06555.LatticeComplex
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2507_06555.LatticeSurface

/-!
# Hubbard–Stratonovich Transformation and Lattice Landau Theory

Formalizes the Hubbard–Stratonovich (HS) transformation for lattice higher abelian gauge theories,
$p$-form global symmetry invariance, the discrete area derivative (Section 3.1–3.2), and Appendix D
gauged HS theory ($q = D - p - 1$). Note on eq. (25): $\hat{H}$ is not $\ell^2(\Gamma_p)$
self-adjoint ($|C_p| \neq |C_p + \mathrm{P}_p|$ and disconnected link asymmetry); we formalize
`surfaceSymMatrix` and exact weighted self-adjointness of `symAdjSurfaceOperator`.
Source: `arXiv_ver1.tex` (`arXiv:2507.06555v1`), lines 522–771,
853–901, 2615–2671. Standard Lean axioms only.
-/

public section
namespace Papers.arxiv_2507_06555
open Finset MeasureTheory TauCeti.Probability
open scoped ComplexOrder Matrix
private abbrev Cell := HypercubicCell
private abbrev OPlaq := OrientedPlaquette

section Surfaces
instance instDecidableIsClosedChain {D L : ℕ} [NeZero L] :
    ∀ {p : ℕ} (C : HypercubicCell D L p → ℤ), Decidable (IsClosedChain C)
  | 0, C => decidable_of_iff True (isClosedChain_zero_iff C).symm
  | _ + 1, C => decidable_of_iff (bdry C = 0) (isClosedChain_succ_iff C).symm

noncomputable instance instDecidableIsNonBranching {D L : ℕ} [NeZero L]
    {p : ℕ} (C : HypercubicCell D L p → ℤ) : Decidable (IsNonBranching C) :=
  Classical.propDecidable _

noncomputable instance instDecidableIsSelfAvoidingSurface {D L p : ℕ} [NeZero L]
    (C : HypercubicCell D L p → ℤ) : Decidable (IsSelfAvoidingSurface C) :=
  Classical.propDecidable _

/-- Space $\Gamma_p$ of self-avoiding closed $p$-surfaces on $\Lambda_D(L)$. -/
abbrev SelfAvoidingSurface (D L p : ℕ) [NeZero L] :=
  { C : HypercubicCell D L p → ℤ // IsSelfAvoidingSurface C }
private abbrev SAS := SelfAvoidingSurface

noncomputable instance instFintypeSelfAvoidingSurface (D L p : ℕ) [NeZero L] :
    Fintype (SelfAvoidingSurface D L p) :=
  @Fintype.ofFinite _ <| Finite.of_injective (fun (C : SelfAvoidingSurface D L p) c ↦
      (⟨C.1 c, by rcases C.2.unit c with h | h | h <;> simp [h]⟩ : ({-1, 0, 1} : Finset ℤ)))
    fun _ _ h ↦ Subtype.ext (funext fun c ↦ congrArg Subtype.val (congrFun h c))

lemma chainWeight_pos_of_selfAvoidingSurface {D L p : ℕ} [NeZero L]
    (C : SelfAvoidingSurface D L p) : 0 < chainWeight C.1 :=
  chainWeight_pos_of_ne_zero C.2.ne_zero

/-- Nonemptiness of $\Gamma_p$ when $p + 1 \le D$ and $2 \le L$, witnessed by a plaquette. -/
theorem nonempty_selfAvoidingSurface {D L p : ℕ} [NeZero L] (hp : p + 1 ≤ D) (hL : 2 ≤ L) :
    Nonempty (SelfAvoidingSurface D L p) :=
  ⟨⟨plaquette ⟨0, univ.image (Fin.castLE hp), by
    rw [card_image_of_injective _ (Fin.castLE_injective hp), card_fin]⟩,
    isSelfAvoidingSurface_plaquette hL _⟩⟩
end Surfaces

section PlaquetteOperatorAndAction
/-- Plaquette translation operator $\Pi_{\mathrm{P}_p}$ (equation (20)). -/
noncomputable def plaquetteTrans {D L p : ℕ} [NeZero L] (P : OrientedPlaquette D L p)
    (ψ : SelfAvoidingSurface D L p → ℂ) (C : SelfAvoidingSurface D L p) : ℂ :=
  if h : IsSelfAvoidingSurface (C.1 + P.toChain) then ψ ⟨C.1 + P.toChain, h⟩ else 0
lemma plaquetteTrans_def {D L p : ℕ} [NeZero L] (P : OrientedPlaquette D L p) : plaquetteTrans P =
    fun ψ C ↦ if h : IsSelfAvoidingSurface (C.1 + P.toChain) then ψ ⟨C.1 + P.toChain, h⟩ else 0 :=
  by rfl
@[simp] lemma plaquetteTrans_apply {D L p : ℕ} [NeZero L] (P : OrientedPlaquette D L p)
    (ψ : SelfAvoidingSurface D L p → ℂ) (C : SelfAvoidingSurface D L p) : plaquetteTrans P ψ C =
    if h : IsSelfAvoidingSurface (C.1 + P.toChain) then ψ ⟨C.1 + P.toChain, h⟩ else 0 := by rfl

/-- Surface kinetic operator $\hat{H}$ acting on surface functionals (equation (22)). -/
noncomputable def surfaceOperator (D L p : ℕ) [NeZero L]
    (ψ : SelfAvoidingSurface D L p → ℂ) (C : SelfAvoidingSurface D L p) : ℂ :=
  ((2 * (D - p) * chainWeight C.1 : ℕ) : ℂ)⁻¹ *
    ∑ P : OrientedPlaquette D L p, if SharesLink C.1 P then plaquetteTrans P ψ C else 0
lemma surfaceOperator_def (D L p : ℕ) [NeZero L] : surfaceOperator D L p = fun ψ C ↦
    ((2 * (D - p) * chainWeight C.1 : ℕ) : ℂ)⁻¹ * ∑ P : OrientedPlaquette D L p,
      if SharesLink C.1 P then plaquetteTrans P ψ C else 0 := by rfl
@[simp] lemma surfaceOperator_apply (D L p : ℕ) [NeZero L] (ψ : SelfAvoidingSurface D L p → ℂ)
    (C : SelfAvoidingSurface D L p) : surfaceOperator D L p ψ C =
    ((2 * (D - p) * chainWeight C.1 : ℕ) : ℂ)⁻¹ * ∑ P : OrientedPlaquette D L p,
      if SharesLink C.1 P then plaquetteTrans P ψ C else 0 := by rfl

/-- Weight normalization condition (equation (23)) for a complex weight functional `w`. -/
def IsNormalizedWeight (D L p : ℕ) [NeZero L] (w : SelfAvoidingSurface D L p → ℂ) : Prop :=
  ∀ P : OrientedPlaquette D L p, ((2 * (D - p) : ℕ) : ℂ)⁻¹ * ∑ C : SelfAvoidingSurface D L p,
    (if h : SharesLink C.1 P ∧ IsSelfAvoidingSurface (C.1 + P.toChain) then
      ((chainWeight C.1 : ℕ) : ℂ)⁻¹ * w C * star (w ⟨C.1 + P.toChain, h.2⟩) else 0) = 1
lemma isNormalizedWeight_iff (D L p : ℕ) [NeZero L] (w : SelfAvoidingSurface D L p → ℂ) :
    IsNormalizedWeight D L p w ↔ ∀ P : OrientedPlaquette D L p, ((2 * (D - p) : ℕ) : ℂ)⁻¹ *
      ∑ C : SelfAvoidingSurface D L p, (if h : SharesLink C.1 P ∧
        IsSelfAvoidingSurface (C.1 + P.toChain) then ((chainWeight C.1 : ℕ) : ℂ)⁻¹ * w C *
          star (w ⟨C.1 + P.toChain, h.2⟩) else 0) = 1 := by rfl

private lemma weightedSurfaceQuad_eq {D L q : ℕ} [NeZero L] {w : SAS D L q → ℂ}
    (hw : IsNormalizedWeight D L q w) (fac : OPlaq D L q → ℂ) (U : Cell D L q → Circle) :
    ∑ C : SAS D L q, w C * star ((wilsonSurface U C.1 : Circle) : ℂ) *
        (((2 * (D - q) * chainWeight C.1 : ℕ) : ℂ)⁻¹ * ∑ P : OPlaq D L q,
          if SharesLink C.1 P then fac P * plaquetteTrans P
            (fun C' ↦ star (w C') * ((wilsonSurface U C'.1 : Circle) : ℂ)) C else 0) =
      ∑ P : OPlaq D L q, fac P * ((wilsonSurface U P.toChain : Circle) : ℂ) := by
  simp_rw [Finset.mul_sum]; rw [sum_comm]; refine sum_congr rfl fun P _ ↦ ?_
  conv_rhs => rw [← mul_one (fac P * ((wilsonSurface U P.toChain : Circle) : ℂ)),
    ← (isNormalizedWeight_iff D L q w).mp hw P]
  rw [Finset.mul_sum, Finset.mul_sum]; refine sum_congr rfl fun C _ ↦ ?_
  by_cases hsh : SharesLink C.1 P <;> by_cases hsa : IsSelfAvoidingSurface (C.1 + P.toChain)
  · simp only [hsh, hsa, and_self, ↓reduceDIte, ↓reduceIte, plaquetteTrans_apply]
    push_cast; rw [mul_inv, mul_inv, ← wilsonSurface_surfaceSum_circle U C.1 P]; ring
  all_goals simp [hsh, hsa]

/-- Quadratic surface identity for the lattice Wilson action (equation (24)). -/
theorem wilsonAction_eq_surfaceQuadratic {D L p : ℕ} [NeZero L]
    {w : SelfAvoidingSurface D L p → ℂ} (hw : IsNormalizedWeight D L p w)
    (U : HypercubicCell D L p → Circle) :
    ∑ C : SelfAvoidingSurface D L p, w C * star ((wilsonSurface U C.1 : Circle) : ℂ) *
        surfaceOperator D L p (fun C' ↦ star (w C') * ((wilsonSurface U C'.1 : Circle) : ℂ)) C =
      ∑ c₁ : HypercubicCell D L (p + 1), (((wilsonSurface U (plaquette c₁) : Circle) : ℂ) +
        ((wilsonSurface U (-plaquette c₁) : Circle) : ℂ)) := by
  have h := weightedSurfaceQuad_eq hw (fun _ ↦ (1 : ℂ)) U
  simp only [surfaceOperator_apply, one_mul, Fintype.sum_prod_type] at h ⊢
  exact h.trans (sum_congr rfl fun c₁ _ ↦ by rw [Fintype.sum_bool, add_comm]; simp)

/-- Wilson action expressed via the quadratic surface form (equations (21) and (24)). -/
theorem wilsonAction_eq_half_surfaceQuadratic {D L p : ℕ} [NeZero L]
    {w : SelfAvoidingSurface D L p → ℂ} (hw : IsNormalizedWeight D L p w)
    (β : ℝ) (U : HypercubicCell D L p → Circle) :
    (wilsonAction β U : ℂ) = (β : ℂ) * (Fintype.card (HypercubicCell D L (p + 1)) : ℂ) -
      ((β : ℂ) / 2) * ∑ C : SelfAvoidingSurface D L p,
        w C * star ((wilsonSurface U C.1 : Circle) : ℂ) * surfaceOperator D L p
          (fun C' ↦ star (w C') * ((wilsonSurface U C'.1 : Circle) : ℂ)) C := by
  rw [wilsonAction_eq_half_sum β U, wilsonAction_eq_surfaceQuadratic hw U]
  simp only [sub_eq_add_neg, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one,
    ← Finset.mul_sum, sum_neg_distrib]; ring
end PlaquetteOperatorAndAction

section WeightExistence
private def invSign {D : ℕ} (σ : Equiv.Perm (Fin D)) (I : Finset (Fin D)) : ℤ :=
  ∏ a ∈ I, ∏ b ∈ I, if a < b ∧ σ b < σ a then -1 else 1
private lemma invSign_unit {D : ℕ} (σ : Equiv.Perm (Fin D)) (I : Finset (Fin D)) :
    invSign σ I = 1 ∨ invSign σ I = -1 := by
  have hsq : invSign σ I * invSign σ I = 1 := by
    simp only [invSign, ← prod_mul_distrib]
    exact prod_eq_one fun _ _ ↦ prod_eq_one fun _ _ ↦ by split_ifs <;> norm_num
  rcases mul_eq_zero.mp (show (invSign σ I - 1) * (invSign σ I + 1) = 0 by
    rw [sub_mul, mul_add, hsq]; ring) with h | h <;> omega
private lemma neg_one_pow_dirRank {D : ℕ} (I : Finset (Fin D)) (μ : Fin D) :
    (-1 : ℤ) ^ dirRank I μ = ∏ i ∈ I.erase μ, if i < μ then (-1 : ℤ) else 1 := by
  rw [dirRank_def, ← prod_const (-1 : ℤ), show I.filter (· < μ) = (I.erase μ).filter (· < μ) from
    ext fun i ↦ by simp only [mem_filter, mem_erase]; exact ⟨fun h ↦ ⟨⟨h.2.ne, h.1⟩, h.2⟩,
      fun h ↦ ⟨h.1.2, h.2⟩⟩, prod_filter]
private lemma invSign_erase_parity {D : ℕ} (σ : Equiv.Perm (Fin D)) {I : Finset (Fin D)}
    {μ : Fin D} (hμ : μ ∈ I) : (-1 : ℤ) ^ dirRank (I.image σ) (σ μ) =
      invSign σ I * invSign σ (I.erase μ) * (-1 : ℤ) ^ dirRank I μ := by
  have h2 := neg_one_pow_dirRank (I.image σ) (σ μ)
  rw [← image_erase σ.injective, prod_image fun _ _ _ _ h ↦ σ.injective h] at h2
  have hsp : invSign σ I = invSign σ (I.erase μ) * ∏ i ∈ I.erase μ,
      (if i < μ ∧ σ μ < σ i then (-1 : ℤ) else 1) * (if μ < i ∧ σ i < σ μ then -1 else 1) := by
    rw [invSign, ← mul_prod_erase I _ hμ]; simp_rw [← mul_prod_erase I _ hμ]
    rw [prod_mul_distrib, prod_mul_distrib]; simp [invSign]; ring
  have hsq : invSign σ (I.erase μ) * invSign σ (I.erase μ) = 1 := by
    rcases invSign_unit σ (I.erase μ) with h | h <;> simp [h]
  rw [h2, show invSign σ I * invSign σ (I.erase μ) = _ from by
      rw [hsp, mul_comm (invSign σ _), mul_assoc, hsq, mul_one],
    neg_one_pow_dirRank I μ, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi ↦ ?_; have hne : i ≠ μ := (mem_erase.mp hi).1
  rcases lt_trichotomy i μ with h | h | h <;> rcases lt_trichotomy (σ i) (σ μ) with s | s | s <;>
    first | exact absurd (σ.injective s) hne | exact absurd h hne |
      simp [h, s, lt_asymm h, lt_asymm s]
private def permCell {D L p : ℕ} (σ : Equiv.Perm (Fin D)) (c : Cell D L p) : Cell D L p :=
  ⟨c.pos ∘ σ.symm, c.dirs.image σ, by rw [card_image_of_injective _ σ.injective, c.card_eq]⟩
private lemma inc_permCell {D L p : ℕ} (σ : Equiv.Perm (Fin D)) (c₁ : Cell D L (p + 1))
    (c₀ : Cell D L p) :
    inc (permCell σ c₁) (permCell σ c₀) = invSign σ c₁.dirs * invSign σ c₀.dirs * inc c₁ c₀ := by
  by_cases hex : ∃ μ ∈ c₁.dirs, c₀.dirs = c₁.dirs.erase μ
  · rcases hex with ⟨μ, hμ, hdirs⟩
    rw [inc_eq_of_mem_erase _ _ (mem_image_of_mem σ hμ)
        (by simp [permCell, hdirs, image_erase σ.injective]), inc_eq_of_mem_erase _ _ hμ hdirs]
    have hpos y : (permCell σ c₀).pos = y ∘ σ.symm ↔ c₀.pos = y :=
      ⟨fun h ↦ funext fun ν ↦ by simpa [permCell] using congrFun h (σ ν),
       fun h ↦ funext fun ν ↦ by simp [permCell, h]⟩
    have huv : unitVec D L μ ∘ σ.symm = unitVec D L (σ μ) :=
      funext fun ν ↦ by simp [unitVec_def, Pi.single_apply, σ.symm_apply_eq]
    have hp2 : (permCell σ c₀).pos = (permCell σ c₁).pos + unitVec D L (σ μ) ↔
        c₀.pos = c₁.pos + unitVec D L μ := by
      rw [show (permCell σ c₁).pos + unitVec D L (σ μ) = (c₁.pos + unitVec D L μ) ∘ σ.symm from
        funext fun ν ↦ by simp [permCell, ← huv]]; exact hpos _
    have hpar := invSign_erase_parity σ hμ; rw [← hdirs] at hpar
    change (-1 : ℤ) ^ dirRank (c₁.dirs.image σ) (σ μ) * _ = _
    simp only [show (permCell σ c₀).pos = (permCell σ c₁).pos ↔ c₀.pos = c₁.pos from
      hpos c₁.pos, hp2, hpar]; ring
  · push Not at hex
    have hex' : ∀ ν ∈ (permCell σ c₁).dirs,
        (permCell σ c₀).dirs ≠ (permCell σ c₁).dirs.erase ν := fun ν hν heq ↦ by
      rcases mem_image.mp hν with ⟨μ, hμ, rfl⟩; exact hex μ hμ (ext fun α ↦ by
        simpa [permCell, mem_image, mem_erase, σ.injective.eq_iff] using congrArg (σ α ∈ ·) heq)
    rw [inc_eq_zero_of_forall_erase_ne _ _ hex', inc_eq_zero_of_forall_erase_ne _ _ hex, mul_zero]
private noncomputable def weightDenom (D L p : ℕ) [NeZero L] (P : OPlaq D L p) : ℝ :=
  ((2 * (D - p) : ℕ) : ℝ)⁻¹ * ∑ C : SAS D L p,
    if SharesLink C.1 P ∧ IsSelfAvoidingSurface (C.1 + P.toChain) then
      ((chainWeight C.1 : ℕ) : ℝ)⁻¹ else 0
private lemma weightDenom_eq_of_cellIso {D L : ℕ} [NeZero L] (φ : ∀ {k}, Cell D L k ≃ Cell D L k)
    (s : ∀ {k}, Cell D L k → ℤ) (hs : ∀ {k} (c : Cell D L k), s c = 1 ∨ s c = -1)
    (hinc : ∀ {q} (c : Cell D L (q + 1)) (e : Cell D L q), inc (φ c) (φ e) = s c * s e * inc c e)
    {p : ℕ} {P P' : OPlaq D L p} (hP : ∀ c, P'.toChain (φ c) = s c * P.toChain c) :
    weightDenom D L p P' = weightDenom D L p P := by
  let act {m} (X : Cell D L m → ℤ) c := s (φ.symm c) * X (φ.symm c)
  have hsz {m} (c : Cell D L m) : s c ≠ 0 := by rcases hs c with h | h <;> simp [h]
  have hiff {m} (X : Cell D L m → ℤ) :
      IsSelfAvoidingSurface (act X) ↔ IsSelfAvoidingSurface X := by
    have hne : act X ≠ 0 ↔ X ≠ 0 := not_congr ⟨fun h0 ↦ funext fun c ↦
      (mul_eq_zero.mp (by simpa [act] using congrFun h0 (φ c))).resolve_left (hsz c),
      fun h0 ↦ funext fun c ↦ by simp [act, h0]⟩
    have hcl : IsClosedChain (act X) ↔ IsClosedChain X := by
      cases m with | zero => simp [isClosedChain_zero] | succ q =>
        simp only [isClosedChain_succ_iff, funext_iff, bdry_apply, Pi.zero_apply]
        refine (Equiv.forall_congr_left φ.symm).trans (forall_congr' fun e ↦ ?_)
        rw [Equiv.symm_symm, Fintype.sum_equiv φ.symm _ (fun c ↦ s e * (X c * inc c e)) fun c₁ ↦ by
          have := hinc (φ.symm c₁) e; rw [φ.apply_symm_apply] at this
          rcases hs (φ.symm c₁) with h | h <;> simp [act, this, h] <;> ring,
          ← Finset.mul_sum, mul_eq_zero, or_iff_right (hsz e)]
    have hunit : (∀ c, act X c = -1 ∨ act X c = 0 ∨ act X c = 1) ↔
        ∀ c, X c = -1 ∨ X c = 0 ∨ X c = 1 := (Equiv.forall_congr_left φ.symm).trans
      (forall_congr' fun c ↦ by simp only [act]; rcases hs c with h | h <;> simp [h]; omega)
    have hnb : IsNonBranching (act X) ↔ IsNonBranching X := by
      cases m with | zero => simp [isNonBranching_zero] | succ q =>
        have hinc_nz : ∀ {k} (c : Cell D L (k + 1)) (e : Cell D L k),
            inc (φ c) (φ e) ≠ 0 ↔ inc c e ≠ 0 := fun c e ↦ by
          rw [hinc]; simp [hsz c, hsz e]
        have hface : ∀ {r s} (v : Cell D L r) (c : Cell D L s),
            IsCellFace (φ v) (φ c) ↔ IsCellFace v c :=
          fun v c ↦ isCellFace_equiv_iff (fun {_} ↦ φ) hinc_nz v c
        have hact_nz : ∀ c : Cell D L (q + 1), act X (φ c) ≠ 0 ↔ X c ≠ 0 := fun c ↦ by
          simp [act, hsz c]
        have hadj : ∀ {r} (v : Cell D L r) (c₁ c₂ : Cell D L (q + 1)),
            LinkAdj (act X) (φ v) (φ c₁) (φ c₂) ↔ LinkAdj X v c₁ c₂ := by
          intro r v c₁ c₂
          simp only [linkAdj_iff, hact_nz, hface]
          refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
            and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
          exact ⟨fun ⟨e, h1, h2, h3⟩ ↦ ⟨φ.symm e, (hface v (φ.symm e)).mp (by simpa using h1),
            (hinc_nz c₁ (φ.symm e)).mp (by simpa using h2),
            (hinc_nz c₂ (φ.symm e)).mp (by simpa using h3)⟩,
            fun ⟨e, h1, h2, h3⟩ ↦ ⟨φ e, (hface v e).mpr h1, (hinc_nz c₁ e).mpr h2,
              (hinc_nz c₂ e).mpr h3⟩⟩
        have hrtg : ∀ {r} (v : Cell D L r) (c₁ c₂ : Cell D L (q + 1)),
            Relation.ReflTransGen (LinkAdj (act X) (φ v)) (φ c₁) (φ c₂) ↔
              Relation.ReflTransGen (LinkAdj X v) c₁ c₂ := by
          intro r v c₁ c₂
          constructor
          · intro h
            have hinj : ∀ {a b : Cell D L (q + 1)},
                Relation.ReflTransGen (LinkAdj (act X) (φ v)) a b →
                  Relation.ReflTransGen (LinkAdj X v) (φ.symm a) (φ.symm b) := by
              intro a b h
              induction h with
              | refl => exact Relation.ReflTransGen.refl
              | @tail y z _ hab ih =>
                refine Relation.ReflTransGen.tail ih ?_
                rw [← φ.apply_symm_apply y, ← φ.apply_symm_apply z] at hab
                exact (hadj v _ _).mp hab
            simpa [Equiv.symm_apply_apply] using hinj h
          · intro h
            induction h with
            | refl => exact Relation.ReflTransGen.refl
            | tail _ hab ih => exact Relation.ReflTransGen.tail ih ((hadj v _ _).mpr hab)
        simp only [isNonBranching_succ_iff]
        refine and_congr ?_ ?_
        · refine (Equiv.forall_congr_left φ.symm).trans (forall_congr' fun e ↦ ?_)
          rw [Equiv.symm_symm, show (univ.filter fun c ↦ act X c ≠ 0 ∧ inc c (φ e) ≠ 0) =
              (univ.filter fun c ↦ X c ≠ 0 ∧ inc c e ≠ 0).image φ from by
            ext c'; simp only [mem_filter, mem_univ, true_and, mem_image, act]
            refine ⟨fun ⟨h1, h2⟩ ↦ ⟨φ.symm c', ⟨fun h0 ↦ h1 (by simp [h0]), fun h0 ↦ h2 (by
              have := hinc (φ.symm c') e; rw [φ.apply_symm_apply] at this; simp [this, h0])⟩,
              φ.apply_symm_apply c'⟩, ?_⟩
            rintro ⟨c, ⟨h1, h2⟩, rfl⟩; simp [hsz c, h1, hinc c e, hsz e, h2],
            card_image_of_injective _ φ.injective]
        · refine forall_congr' fun r ↦ forall_congr' fun _ ↦ ?_
          refine (Equiv.forall_congr_left φ.symm).trans (forall_congr' fun v ↦ ?_)
          refine (Equiv.forall_congr_left φ.symm).trans (forall_congr' fun c₁ ↦ ?_)
          refine (Equiv.forall_congr_left φ.symm).trans (forall_congr' fun c₂ ↦ ?_)
          simp only [Equiv.symm_symm, hact_nz, hface, hrtg]
    simp only [isSelfAvoidingSurface_iff, hne, hcl, hunit, hnb]
  let f : SAS D L p → SAS D L p := fun C ↦ ⟨act C.1, (hiff C.1).mpr C.2⟩
  have hinj : Function.Injective f := fun _ _ heq ↦ Subtype.ext (funext fun c ↦
    mul_left_cancel₀ (hsz c) (by simpa [f, act] using congrFun (congrArg Subtype.val heq) (φ c)))
  rw [weightDenom, weightDenom]; congr 1
  refine (Fintype.sum_bijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
    _ _ fun C ↦ ?_).symm
  have hP_eq : P'.toChain = act P.toChain :=
    funext fun c ↦ by rw [← φ.apply_symm_apply c, hP]; simp [act]
  have hsh : SharesLink (act C.1) P' ↔ SharesLink C.1 P := by
    rw [sharesLink_iff, sharesLink_iff, hP_eq]
    exact ⟨fun ⟨c, h1, h2⟩ ↦ ⟨φ.symm c, fun h ↦ h1 (by simp [act, h]), fun h ↦ h2 (by
      simp [act, h])⟩, fun ⟨c, h1, h2⟩ ↦ ⟨φ c, by simp [act, hsz, h1], by simp [act, hsz, h2]⟩⟩
  have hsa : IsSelfAvoidingSurface (act C.1 + P'.toChain) ↔
      IsSelfAvoidingSurface (C.1 + P.toChain) := by
    rw [show act C.1 + P'.toChain = act (C.1 + P.toChain) from by
      rw [hP_eq]; ext c; simp [act, mul_add]]; exact hiff _
  have hcw : chainWeight (act C.1) = chainWeight C.1 := by
    rw [chainWeight_def, chainWeight_def]; exact (Fintype.sum_equiv φ _ _ fun c ↦ by
      simp only [act, Equiv.symm_apply_apply]; rcases hs c with h | h <;> simp [h]).symm
  simp only [f, hsh, hsa, hcw]
private lemma weightDenom_bool (D L p : ℕ) [NeZero L] (c₁ : Cell D L (p + 1)) (b : Bool) :
    weightDenom D L p (c₁, b) = weightDenom D L p (c₁, false) := by
  cases b
  · rfl
  · exact weightDenom_eq_of_cellIso (fun {_} ↦ Equiv.refl _) (fun {_} _ ↦ -1)
      (fun _ ↦ Or.inr rfl) (fun c e ↦ by simp) fun c ↦ by
        simp [OrientedPlaquette.toChain_true, OrientedPlaquette.toChain_false]
private lemma weightDenom_const (D L p : ℕ) [NeZero L] (P₁ P₂ : OPlaq D L p) :
    weightDenom D L p P₁ = weightDenom D L p P₂ := by
  rcases P₁ with ⟨c₁, b₁⟩; rcases P₂ with ⟨c₂, b₂⟩
  let e1 : c₁.dirs ≃ c₂.dirs := Fintype.equivOfCardEq (by simp [c₁.card_eq, c₂.card_eq])
  let e2 : ↥((c₁.dirs : Set (Fin D))ᶜ) ≃ ↥((c₂.dirs : Set (Fin D))ᶜ) :=
    Fintype.equivOfCardEq (by simp [← coe_compl, c₁.card_eq, c₂.card_eq])
  let σ : Equiv.Perm (Fin D) := (Equiv.Set.sumCompl (c₁.dirs : Set (Fin D))).symm.trans
    ((Equiv.sumCongr e1 e2).trans (Equiv.Set.sumCompl (c₂.dirs : Set (Fin D))))
  have hσ_mem {μ : Fin D} (hμ : μ ∈ c₁.dirs) : σ μ = (e1 ⟨μ, hμ⟩).1 := by
    change (Equiv.Set.sumCompl _) (Equiv.sumCongr e1 e2 ((Equiv.Set.sumCompl _).symm _)) = _
    rw [Equiv.Set.sumCompl_symm_apply_of_mem hμ]; rfl
  have hdirs : (permCell σ c₁).dirs = c₂.dirs := by
    ext ν; simp only [permCell, mem_image]
    exact ⟨fun ⟨μ, hμ, h⟩ ↦ h ▸ hσ_mem hμ ▸ (e1 ⟨μ, hμ⟩).2, fun hν ↦
      ⟨(e1.symm ⟨ν, hν⟩).1, (e1.symm ⟨ν, hν⟩).2, by rw [hσ_mem (e1.symm ⟨ν, hν⟩).2]; simp⟩⟩
  let tr {k} (a : Fin D → ZMod L) (c : Cell D L k) : Cell D L k := ⟨c.pos + a, c.dirs, c.card_eq⟩
  let a := c₂.pos - (permCell σ c₁).pos
  have hc2 : c₂ = tr a (permCell σ c₁) := by ext1 <;> [simp [tr, a]; exact hdirs.symm]
  have hinc_t {q} (c : Cell D L (q + 1)) e : inc (tr a c) (tr a e) = inc c e := by
    simp only [inc_def, tr, add_right_comm _ a, add_left_inj]
  have htrans c b : weightDenom D L p (tr a c, b) = weightDenom D L p (c, b) :=
    weightDenom_eq_of_cellIso (fun {k} ↦ ⟨tr a, tr (-a), fun c ↦ by ext1 <;> simp [tr],
      fun c ↦ by ext1 <;> simp [tr]⟩) (fun {_} _ ↦ 1) (fun _ ↦ Or.inl rfl)
      (fun c e ↦ by simp [hinc_t]) fun c₀ ↦ by cases b <;> simp [plaquette_apply, hinc_t]
  have hperm c b : weightDenom D L p (permCell σ c, if invSign σ c.dirs = 1 then b else !b) =
      weightDenom D L p (c, b) := weightDenom_eq_of_cellIso
    (fun {k} ↦ ⟨permCell σ, permCell σ.symm, fun c ↦ by ext1 <;> ext μ <;> simp [permCell],
      fun c ↦ by ext1 <;> ext μ <;> simp [permCell]⟩) (fun c₀ ↦ invSign σ c₀.dirs)
    (fun _ ↦ invSign_unit σ _) (fun c₁ c₀ ↦ inc_permCell σ c₁ c₀) fun c₀ ↦ by
      rcases invSign_unit σ c.dirs with hp | hp <;> cases b <;>
        simp [hp, plaquette_apply, inc_permCell]
  rw [hc2, htrans, weightDenom_bool D L p (permCell σ c₁) b₂, weightDenom_bool D L p c₁ b₁]
  rcases invSign_unit σ c₁.dirs with hp | hp
  · have h := hperm c₁ false; simp only [hp, ↓reduceIte] at h; exact h.symm
  · have h := hperm c₁ true
    simp only [show invSign σ c₁.dirs ≠ 1 by omega, ↓reduceIte, Bool.not_true] at h
    exact (h.trans (weightDenom_bool D L p c₁ true)).symm
private lemma weightDenom_pos {D L p : ℕ} [NeZero L] (hp : p + 1 ≤ D) (hL : 3 ≤ L)
    (P : OPlaq D L p) : 0 < weightDenom D L p P := by
  rw [weightDenom_bool D L p P.1 P.2]; let c₁ := P.1; have hL2 : 2 ≤ L := by omega
  rcases card_pos.mp (by rw [c₁.card_eq]; omega) with ⟨μ, hμ⟩
  let c₁' : Cell D L (p + 1) := ⟨c₁.pos + unitVec D L μ, c₁.dirs, c₁.card_eq⟩
  let C0 := plaquette c₁'; have hC0 := isSelfAvoidingSurface_plaquette hL2 c₁'
  let c_sh : Cell D L p :=
    ⟨c₁.pos + unitVec D L μ, c₁.dirs.erase μ, by rw [card_erase_of_mem hμ, c₁.card_eq]; omega⟩
  have hsh : SharesLink C0 (c₁, false) := (sharesLink_iff _ _).mpr ⟨c_sh,
    by dsimp only [C0]; rw [plaquette_apply, inc_eq_of_mem_erase c₁' c_sh hμ rfl]
       simp [c_sh, c₁', (add_unitVec_ne_self hL2 c₁'.pos μ).symm],
    by rw [OrientedPlaquette.toChain_false, plaquette_apply, inc_eq_of_mem_erase c₁ c_sh hμ rfl]
       simp [c_sh, add_unitVec_ne_self hL2 c₁.pos μ]⟩
  have hsum : IsSelfAvoidingSurface (C0 + OrientedPlaquette.toChain (c₁, false)) := by
    rw [OrientedPlaquette.toChain_false, isSelfAvoidingSurface_iff]
    refine ⟨fun h0 ↦ ?_, isClosedChain_add hC0.closed (isClosedChain_plaquette c₁), fun c ↦ ?_,
      plaquette_add_shift_nonBranching hL c₁ μ hμ⟩
    · let c00 : Cell D L p :=
        ⟨c₁.pos, c₁.dirs.erase μ, by rw [card_erase_of_mem hμ, c₁.card_eq]; omega⟩
      have hv := congrFun h0 c00; rw [Pi.add_apply, Pi.zero_apply] at hv
      have h1 : C0 c00 = 0 := by
        rw [show C0 = plaquette c₁' from rfl, plaquette_apply, inc_eq_of_mem_erase c₁' c00 hμ rfl]
        have hb : c00.pos ≠ c₁'.pos + unitVec D L μ := fun h ↦
          absurd (by simpa [c00, c₁'] using (congrFun h μ).symm) (zmod_add_two_ne hL (c₁.pos μ))
        simp [c00, c₁', (add_unitVec_ne_self hL2 c₁.pos μ).symm, hb]
      have h2 : plaquette c₁ c00 ≠ 0 := by
        rw [plaquette_apply, inc_eq_of_mem_erase c₁ c00 hμ rfl]
        simp [c00, (add_unitVec_ne_self hL2 c₁.pos μ).symm]
      omega
    · by_cases h1 : C0 c = 0
      · rw [Pi.add_apply, h1, zero_add, plaquette_apply]; exact inc_mem_neg_one_zero_one c₁ c
      · by_cases h2 : plaquette c₁ c = 0
        · rw [Pi.add_apply, h2, add_zero]; exact hC0.unit c
        · rcases plaquette_shift_overlap hL c₁ μ c h1 h2 with ⟨hp, hd⟩
          have h0 := plaquette_shift_cancel hL2 c₁ μ hμ hp hd
          change C0 c + plaquette c₁ c = 0 at h0; rw [Pi.add_apply, h0]; simp
  rw [weightDenom]; refine mul_pos (inv_pos.mpr (by norm_cast; omega)) (sum_pos'
    (fun C _ ↦ by split_ifs <;> [exact inv_nonneg.mpr (Nat.cast_nonneg _); exact le_rfl])
    ⟨⟨C0, hC0⟩, mem_univ _, ?_⟩)
  dsimp only; rw [ite_eq_left_iff.mpr fun hn ↦ absurd ⟨hsh, hsum⟩ hn]
  exact inv_pos.mpr (Nat.cast_pos.mpr (chainWeight_pos_of_selfAvoidingSurface ⟨C0, hC0⟩))

/-- Existence of a positive constant normalized weight `w` when `p + 1 ≤ D` and `3 ≤ L`. -/
theorem exists_pos_const_normalizedWeight {D L p : ℕ} [NeZero L] (hp : p + 1 ≤ D) (hL : 3 ≤ L) :
    ∃ b : ℝ, 0 < b ∧ IsNormalizedWeight D L p (fun _ ↦ (b : ℂ)) := by
  let P₀ : OPlaq D L p := (⟨0, univ.image (Fin.castLE hp),
    by rw [card_image_of_injective _ (Fin.castLE_injective hp), card_fin]⟩, false)
  have hpos := weightDenom_pos hp hL P₀; let b := Real.sqrt (weightDenom D L p P₀)⁻¹
  refine ⟨b, Real.sqrt_pos.mpr (inv_pos.mpr hpos), fun P ↦ ?_⟩
  have hb2 : (b : ℂ) * star (b : ℂ) = (((weightDenom D L p P)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (inv_nonneg.mpr hpos.le), weightDenom_const D L p P P₀]
  have h1 : (∑ C : SAS D L p, if h : SharesLink C.1 P ∧ IsSelfAvoidingSurface (C.1 + P.toChain)
        then ((chainWeight C.1 : ℕ) : ℂ)⁻¹ * (b : ℂ) * star (b : ℂ) else 0) =
      ((∑ C : SAS D L p, if SharesLink C.1 P ∧ IsSelfAvoidingSurface (C.1 + P.toChain) then
        ((chainWeight C.1 : ℕ) : ℝ)⁻¹ else 0 : ℝ) : ℂ) * (((weightDenom D L p P)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, sum_mul]; refine sum_congr rfl fun C _ ↦ ?_
    split_ifs <;> [rw [mul_assoc, hb2]; simp]; push_cast; rfl
  rw [h1, ← mul_assoc, show ((2 * (D - p) : ℕ) : ℂ)⁻¹ * ((∑ C : SAS D L p,
      if SharesLink C.1 P ∧ IsSelfAvoidingSurface (C.1 + P.toChain) then
        ((chainWeight C.1 : ℕ) : ℝ)⁻¹ else 0 : ℝ) : ℂ) = ((weightDenom D L p P : ℝ) : ℂ) from by
      rw [weightDenom, Complex.ofReal_mul]; push_cast; rfl,
    ← Complex.ofReal_mul, mul_inv_cancel₀ (weightDenom_pos hp hL P).ne', Complex.ofReal_one]
end WeightExistence

section SurfaceSelfAdjointness
/-- Matrix representation of the surface operator $\hat{H}$ on $\Gamma_p$. -/
noncomputable def surfaceOperatorMatrix (D L p : ℕ) [NeZero L] :
    Matrix (SelfAvoidingSurface D L p) (SelfAvoidingSurface D L p) ℂ := fun C C' ↦
  ((2 * (D - p) * chainWeight C.1 : ℕ) : ℂ)⁻¹ *
    ∑ P : OrientedPlaquette D L p, if SharesLink C.1 P ∧ C'.1 = C.1 + P.toChain then 1 else 0
lemma surfaceOperatorMatrix_apply (D L p : ℕ) [NeZero L] (C C' : SelfAvoidingSurface D L p) :
    surfaceOperatorMatrix D L p C C' = ((2 * (D - p) * chainWeight C.1 : ℕ) : ℂ)⁻¹ *
      ∑ P : OrientedPlaquette D L p,
        if SharesLink C.1 P ∧ C'.1 = C.1 + P.toChain then 1 else 0 := by rfl

/-- Action of `surfaceOperatorMatrix` coincides with `surfaceOperator`. -/
theorem surfaceOperatorMatrix_mulVec (D L p : ℕ) [NeZero L]
    (ψ : SelfAvoidingSurface D L p → ℂ) (C : SelfAvoidingSurface D L p) :
    (surfaceOperatorMatrix D L p *ᵥ ψ) C = surfaceOperator D L p ψ C := by
  rw [Matrix.mulVec, surfaceOperator_apply, dotProduct]
  simp_rw [surfaceOperatorMatrix_apply, mul_assoc, ← Finset.mul_sum, sum_mul]
  congr 1; rw [sum_comm]; refine sum_congr rfl fun P _ ↦ ?_
  by_cases hsh : SharesLink C.1 P <;> by_cases hsa : IsSelfAvoidingSurface (C.1 + P.toChain)
  · simp only [hsh, hsa, ↓reduceIte, ↓reduceDIte, plaquetteTrans_apply]
    rw [sum_eq_single ⟨C.1 + P.toChain, hsa⟩ (fun C' _ hne ↦ by
      simp [show C'.1 ≠ C.1 + P.toChain from fun h ↦ hne (Subtype.ext h)])
      (fun h ↦ absurd (mem_univ _) h)]; simp
  · simp only [hsh, hsa, ↓reduceIte, ↓reduceDIte, plaquetteTrans_apply]
    exact sum_eq_zero fun C' _ ↦ by simp [show C'.1 ≠ C.1 + P.toChain from fun h ↦ hsa (h ▸ C'.2)]
  all_goals simp [hsh]

/-- Hermitian part $\hat{H}_{\mathrm{sym}} = \frac{1}{2}(\hat{H} + \hat{H}^\dagger)$ on $\Gamma_p$,
correcting $|C_p| \neq |C'_p|$ and disconnected-surface asymmetry of equation (25). -/
noncomputable def surfaceSymMatrix (D L p : ℕ) [NeZero L] :
    Matrix (SelfAvoidingSurface D L p) (SelfAvoidingSurface D L p) ℂ :=
  (1 / 2 : ℂ) • (surfaceOperatorMatrix D L p + (surfaceOperatorMatrix D L p)ᴴ)
lemma surfaceSymMatrix_def (D L p : ℕ) [NeZero L] : surfaceSymMatrix D L p =
    (1 / 2 : ℂ) • (surfaceOperatorMatrix D L p + (surfaceOperatorMatrix D L p)ᴴ) := by rfl

/-- `surfaceSymMatrix` is strictly Hermitian on $\Gamma_p$. -/
theorem isHermitian_surfaceSymMatrix (D L p : ℕ) [NeZero L] :
    (surfaceSymMatrix D L p).IsHermitian := by
  rw [surfaceSymMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]; simp

/-- Wilson quadratic form on `surfaceSymMatrix` equals the exact plaquette sum of eq. (24). -/
theorem wilsonAction_eq_surfaceSymQuadratic {D L p : ℕ} [NeZero L]
    {w : SelfAvoidingSurface D L p → ℂ} (hw : IsNormalizedWeight D L p w)
    (U : HypercubicCell D L p → Circle) :
    let v : SelfAvoidingSurface D L p → ℂ :=
      fun C ↦ star (w C) * ((wilsonSurface U C.1 : Circle) : ℂ)
    star v ⬝ᵥ surfaceSymMatrix D L p *ᵥ v = ∑ c₁ : HypercubicCell D L (p + 1),
      (((wilsonSurface U (plaquette c₁) : Circle) : ℂ) +
        ((wilsonSurface U (-plaquette c₁) : Circle) : ℂ)) := by
  intro v
  have hquad : star v ⬝ᵥ surfaceOperatorMatrix D L p *ᵥ v = ∑ c₁ : Cell D L (p + 1),
      (((wilsonSurface U (plaquette c₁) : Circle) : ℂ) +
        ((wilsonSurface U (-plaquette c₁) : Circle) : ℂ)) := by
    rw [dotProduct, sum_congr rfl fun C _ ↦ by rw [surfaceOperatorMatrix_mulVec,
      show star v C = w C * star ((wilsonSurface U C.1 : Circle) : ℂ) by simp [v, mul_comm]]]
    exact wilsonAction_eq_surfaceQuadratic hw U
  have hreal : star (star v ⬝ᵥ surfaceOperatorMatrix D L p *ᵥ v) =
      star v ⬝ᵥ surfaceOperatorMatrix D L p *ᵥ v := by
    rw [hquad, star_sum]; refine sum_congr rfl fun c₁ _ ↦ ?_
    rw [star_add, ← wilsonSurface_neg_circle_coe, ← wilsonSurface_neg_circle_coe, neg_neg, add_comm]
  have hconj : star v ⬝ᵥ (surfaceOperatorMatrix D L p)ᴴ *ᵥ v =
      star (star v ⬝ᵥ surfaceOperatorMatrix D L p *ᵥ v) := by
    symm; rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  rw [surfaceSymMatrix_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul,
    dotProduct_add, hconj, hreal, hquad, smul_eq_mul]; ring

/-- $|C_p|$-weighted inner product on $\Gamma_p$ making `symAdjSurfaceOperator` self-adjoint. -/
noncomputable def surfaceWeightedInner (D L p : ℕ) [NeZero L]
    (φ₁ φ₂ : SelfAvoidingSurface D L p → ℂ) : ℂ :=
  ∑ C : SelfAvoidingSurface D L p, (chainWeight C.1 : ℂ) * star (φ₁ C) * φ₂ C
lemma surfaceWeightedInner_def (D L p : ℕ) [NeZero L] (φ₁ φ₂ : SelfAvoidingSurface D L p → ℂ) :
    surfaceWeightedInner D L p φ₁ φ₂ =
      ∑ C : SelfAvoidingSurface D L p, (chainWeight C.1 : ℂ) * star (φ₁ C) * φ₂ C := by rfl

/-- Symmetric plaquette adjacency on $\Gamma_p$ accounting for disconnected surfaces. -/
def IsSelfAvoidingAdj {D L p : ℕ} [NeZero L] (C C' : SelfAvoidingSurface D L p) : Prop :=
  ∃ P : OrientedPlaquette D L p, C'.1 = C.1 + P.toChain ∧ (SharesLink C.1 P ∨ SharesLink C'.1 P.rev)
lemma isSelfAvoidingAdj_iff {D L p : ℕ} [NeZero L] (C C' : SelfAvoidingSurface D L p) :
    IsSelfAvoidingAdj C C' ↔ ∃ P : OrientedPlaquette D L p,
      C'.1 = C.1 + P.toChain ∧ (SharesLink C.1 P ∨ SharesLink C'.1 P.rev) := by rfl

lemma isSelfAvoidingAdj_symm {D L p : ℕ} [NeZero L] {C C' : SelfAvoidingSurface D L p} :
    IsSelfAvoidingAdj C C' ↔ IsSelfAvoidingAdj C' C := by
  constructor <;> rintro ⟨P, h1, h2⟩ <;> refine ⟨P.rev, ?_, ?_⟩ <;>
    first
    | (rw [OrientedPlaquette.toChain_rev, h1]; abel)
    | rwa [OrientedPlaquette.rev_rev, or_comm]

/-- Symmetrized surface operator with symmetric plaquette adjacency. -/
noncomputable def symAdjSurfaceOperator (D L p : ℕ) [NeZero L]
    (ψ : SelfAvoidingSurface D L p → ℂ) (C : SelfAvoidingSurface D L p) : ℂ :=
  ((2 * (D - p) * chainWeight C.1 : ℕ) : ℂ)⁻¹ * ∑ P : OrientedPlaquette D L p,
    if h : IsSelfAvoidingSurface (C.1 + P.toChain) ∧
        (SharesLink C.1 P ∨ SharesLink (C.1 + P.toChain) P.rev) then ψ ⟨C.1 + P.toChain, h.1⟩
    else 0
lemma symAdjSurfaceOperator_def (D L p : ℕ) [NeZero L] : symAdjSurfaceOperator D L p = fun ψ C ↦
    ((2 * (D - p) * chainWeight C.1 : ℕ) : ℂ)⁻¹ * ∑ P : OrientedPlaquette D L p,
      if h : IsSelfAvoidingSurface (C.1 + P.toChain) ∧
          (SharesLink C.1 P ∨ SharesLink (C.1 + P.toChain) P.rev) then ψ ⟨C.1 + P.toChain, h.1⟩
      else 0 := by rfl
@[simp] lemma symAdjSurfaceOperator_apply (D L p : ℕ) [NeZero L]
    (ψ : SelfAvoidingSurface D L p → ℂ) (C : SelfAvoidingSurface D L p) :
    symAdjSurfaceOperator D L p ψ C = ((2 * (D - p) * chainWeight C.1 : ℕ) : ℂ)⁻¹ *
      ∑ P : OrientedPlaquette D L p, if h : IsSelfAvoidingSurface (C.1 + P.toChain) ∧
          (SharesLink C.1 P ∨ SharesLink (C.1 + P.toChain) P.rev) then ψ ⟨C.1 + P.toChain, h.1⟩
      else 0 := by rfl

/-- Exact self-adjointness of `symAdjSurfaceOperator` with respect to `surfaceWeightedInner`
(sharp resolution of equation (25) for both $|C_p| \neq |C'_p|$ and disconnected surfaces). -/
theorem surfaceWeightedInner_symAdjSurfaceOperator (D L p : ℕ) [NeZero L]
    (φ₁ φ₂ : SelfAvoidingSurface D L p → ℂ) :
    surfaceWeightedInner D L p φ₁ (symAdjSurfaceOperator D L p φ₂) =
      surfaceWeightedInner D L p (symAdjSurfaceOperator D L p φ₁) φ₂ := by
  classical
  let step (C C' : SAS D L p) (P : OPlaq D L p) : Prop :=
    C'.1 = C.1 + P.toChain ∧ (SharesLink C.1 P ∨ SharesLink C'.1 P.rev)
  have hsym C C' P : step C C' P ↔ step C' C P.rev := by
    simp only [step, OrientedPlaquette.toChain_rev, OrientedPlaquette.rev_rev, or_comm]
    exact and_congr_left' ⟨fun h ↦ by rw [h]; abel, fun h ↦ by rw [h]; abel⟩
  have hform (ψ₁ ψ₂ : SAS D L p → ℂ) :
      surfaceWeightedInner D L p ψ₁ (symAdjSurfaceOperator D L p ψ₂) =
        ((2 * (D - p) : ℕ) : ℂ)⁻¹ * ∑ C : SAS D L p, ∑ P : OPlaq D L p, ∑ C' : SAS D L p,
          if step C C' P then star (ψ₁ C) * ψ₂ C' else 0 := by
    rw [surfaceWeightedInner_def, Finset.mul_sum]; refine sum_congr rfl fun C _ ↦ ?_
    have hcw : (chainWeight C.1 : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (chainWeight_pos_of_selfAvoidingSurface C).ne'
    have hcan : (chainWeight C.1 : ℂ) * ((2 * (D - p) * chainWeight C.1 : ℕ) : ℂ)⁻¹ =
        ((2 * (D - p) : ℕ) : ℂ)⁻¹ := by push_cast; rw [mul_inv, mul_inv]; field_simp [hcw]
    simp_rw [symAdjSurfaceOperator_apply]
    rw [← mul_assoc _ (((2 * (D - p) * chainWeight C.1 : ℕ) : ℂ)⁻¹), Finset.mul_sum,
      Finset.mul_sum]
    refine sum_congr rfl fun P _ ↦ ?_; rw [Finset.mul_sum]
    split_ifs with h
    · rw [sum_eq_single ⟨C.1 + P.toChain, h.1⟩ (fun C' _ hne ↦ by
          simp only [mul_ite, mul_zero]; exact ite_eq_right_iff.mpr fun h' ↦
            absurd (Subtype.ext h'.1) hne) (fun hn ↦ absurd (mem_univ _) hn),
        ite_eq_left_iff.mpr fun hn ↦ absurd ⟨rfl, h.2⟩ hn]
      rw [show (chainWeight C.1 : ℂ) * star (ψ₁ C) *
        ((2 * (D - p) * chainWeight C.1 : ℕ) : ℂ)⁻¹ * ψ₂ ⟨C.1 + P.toChain, h.1⟩ =
        (chainWeight C.1 : ℂ) * ((2 * (D - p) * chainWeight C.1 : ℕ) : ℂ)⁻¹ *
          (star (ψ₁ C) * ψ₂ ⟨C.1 + P.toChain, h.1⟩) by ring, hcan]
    · symm; rw [mul_zero]; exact sum_eq_zero fun C' _ ↦ by
        simp only [mul_ite, mul_zero]; exact ite_eq_right_iff.mpr fun h' ↦
          absurd ⟨h'.1 ▸ C'.2, h'.1 ▸ h'.2⟩ h
  have hstar : surfaceWeightedInner D L p (symAdjSurfaceOperator D L p φ₁) φ₂ =
      star (surfaceWeightedInner D L p φ₂ (symAdjSurfaceOperator D L p φ₁)) := by
    simp only [surfaceWeightedInner_def, star_sum, star_mul, star_natCast, star_star]
    exact sum_congr rfl fun C _ ↦ by ring
  rw [hstar, hform φ₁ φ₂, hform φ₂ φ₁, star_mul, star_inv₀, star_natCast,
    mul_comm _ (((2 * (D - p) : ℕ) : ℂ)⁻¹)]
  refine congrArg (((2 * (D - p) : ℕ) : ℂ)⁻¹ * ·) ?_
  simp_rw [star_sum, apply_ite star, star_zero, star_mul, star_star]
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine Fintype.sum_equiv ⟨OrientedPlaquette.rev, OrientedPlaquette.rev,
    OrientedPlaquette.rev_rev, OrientedPlaquette.rev_rev⟩ _ _ fun P ↦ ?_
  rw [sum_comm]; exact sum_congr rfl fun C' _ ↦ sum_congr rfl fun C _ ↦ by simp [hsym C C' P]
end SurfaceSelfAdjointness

section HubbardStratonovichGaussian
/-- Diagonal dominance / Gershgorin positivity for Hermitian matrices `k₀ • 1 + H`. -/
theorem posDef_shiftAdd_of_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {k₀ : ℝ}
    (hk₀ : ∀ i : ι, ∑ j : ι, ‖H i j‖ < k₀) : ((k₀ : ℂ) • (1 : Matrix ι ι ℂ) + H).PosDef := by
  have hHerm : ((k₀ : ℂ) • (1 : Matrix ι ι ℂ) + H).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal, hH.eq]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have him : (star x ⬝ᵥ ((k₀ : ℂ) • (1 : Matrix ι ι ℂ) + H) *ᵥ x).im = 0 :=
    Complex.conj_eq_iff_im.mp
      (by simpa [Complex.star_def] using hHerm.star_dotProduct_mulVec_comm x x)
  rw [Complex.pos_iff]; refine ⟨?_, him.symm⟩
  have hsym (j : ι) : ∑ i : ι, ‖H i j‖ = ∑ i : ι, ‖H j i‖ := sum_congr rfl fun i _ ↦ by
    rw [← congrFun (congrFun hH.eq j) i, Matrix.conjTranspose_apply, norm_star]
  have hbound : ‖star x ⬝ᵥ H *ᵥ x‖ ≤ ∑ i : ι, ‖x i‖ ^ 2 * ∑ j : ι, ‖H i j‖ := by
    have h1 : (∑ i, ‖x i‖ ^ 2 * ∑ j, ‖H i j‖) = ∑ i, ∑ j, ‖H i j‖ * ‖x i‖ ^ 2 :=
      sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]; exact sum_congr rfl fun j _ ↦ mul_comm _ _
    have h2 : (∑ i, ∑ j, ‖H i j‖ * ‖x j‖ ^ 2) = ∑ i, ‖x i‖ ^ 2 * ∑ j, ‖H i j‖ := by
      rw [sum_comm]; exact sum_congr rfl fun j _ ↦ by
        rw [← hsym j, Finset.mul_sum]; exact sum_congr rfl fun i _ ↦ mul_comm _ _
    calc ‖star x ⬝ᵥ H *ᵥ x‖ = ‖∑ i, ∑ j, star (x i) * H i j * x j‖ := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
      _ ≤ ∑ i, ∑ j, ‖H i j‖ * ((‖x i‖ ^ 2 + ‖x j‖ ^ 2) / 2) := (norm_sum_le _ _).trans
          (sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ by
            simp only [norm_mul, norm_star]; rw [mul_comm ‖x i‖, mul_assoc]
            exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖x i‖ - ‖x j‖)])
              (norm_nonneg _)))
      _ = ((∑ i, ∑ j, ‖H i j‖ * ‖x i‖ ^ 2) + ∑ i, ∑ j, ‖H i j‖ * ‖x j‖ ^ 2) / 2 := by
          simp_rw [← sum_add_distrib, sum_div]; exact sum_congr rfl fun i _ ↦
            sum_congr rfl fun j _ ↦ by ring
      _ = _ := by rw [← h1, h2]; ring
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, x i₀ ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  have hstrict : ∑ i : ι, ‖x i‖ ^ 2 * ∑ j : ι, ‖H i j‖ < k₀ * ∑ i : ι, ‖x i‖ ^ 2 := by
    rw [Finset.mul_sum]; simp_rw [mul_comm k₀]
    refine sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hk₀ i).le (sq_nonneg _))
      ⟨i₀, mem_univ _, mul_lt_mul_of_pos_left (hk₀ i₀) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩
  have hre : (star x ⬝ᵥ ((k₀ : ℂ) • (1 : Matrix ι ι ℂ) + H) *ᵥ x).re =
      k₀ * (∑ i : ι, ‖x i‖ ^ 2) + (star x ⬝ᵥ H *ᵥ x).re := by
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul]
    congr 2; rw [dotProduct, Complex.re_sum]; exact sum_congr rfl fun i _ ↦ by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.ofReal_re]
  linarith [(neg_le_abs _).trans (Complex.abs_re_le_norm (star x ⬝ᵥ H *ᵥ x))]

private lemma sum_sum_ite_le_card {α β : Type*} [Fintype α] [Fintype β]
    (R : α → β → Prop) [∀ a b, Decidable (R a b)]
    (huniq : ∀ b, ∀ a₁ a₂, R a₁ b → R a₂ b → a₁ = a₂) :
    ∑ a : α, ∑ b : β, (if R a b then (1 : ℝ) else 0) ≤ (Fintype.card β : ℝ) := by
  rw [sum_comm]; refine (sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun b _ ↦ ?_).trans (by simp)
  by_cases hex : ∃ a : α, R a b
  · rcases hex with ⟨a₀, ha₀⟩
    rw [sum_eq_single a₀ (fun a _ hne ↦ ite_eq_right_iff.mpr
      fun h ↦ absurd (huniq b a a₀ h ha₀) hne) (fun h ↦ absurd (mem_univ _) h)]; simp [ha₀]
  · push Not at hex; rw [sum_eq_zero fun a _ ↦ by simp [hex a]]; norm_num

/-- Positive definiteness of `(k₀ : ℂ) • 1 + surfaceSymMatrix D L p` for
`k₀ > Fintype.card (OrientedPlaquette D L p)`. -/
theorem posDef_shiftAdd_surfaceMatrix (D L p : ℕ) [NeZero L] {k₀ : ℝ}
    (hk₀ : (Fintype.card (OrientedPlaquette D L p) : ℝ) < k₀) :
    ((k₀ : ℂ) • (1 : Matrix (SelfAvoidingSurface D L p) (SelfAvoidingSurface D L p) ℂ) +
      surfaceSymMatrix D L p).PosDef := by
  refine posDef_shiftAdd_of_isHermitian (isHermitian_surfaceSymMatrix D L p) fun C ↦ ?_
  have hc (C₀ : SAS D L p) : ‖((2 * (D - p) * chainWeight C₀.1 : ℕ) : ℂ)⁻¹‖ ≤ 1 := by
    by_cases h0 : 2 * (D - p) * chainWeight C₀.1 = 0
    · simp [h0]
    · rw [norm_inv, Complex.norm_natCast]
      exact inv_le_one_of_one_le₀ (by norm_cast; exact Nat.pos_of_ne_zero h0)
  let R1 (C' : SAS D L p) (P : OPlaq D L p) := SharesLink C.1 P ∧ C'.1 = C.1 + P.toChain
  let R2 (C' : SAS D L p) (P : OPlaq D L p) := SharesLink C'.1 P ∧ C.1 = C'.1 + P.toChain
  have hrow : ∑ C', ‖surfaceOperatorMatrix D L p C C'‖ ≤ Fintype.card (OPlaq D L p) :=
    (sum_le_sum fun C' _ ↦ by
      rw [surfaceOperatorMatrix_apply, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hc C) (norm_nonneg _)).trans ?_
      rw [one_mul]; exact (norm_sum_le _ _).trans
        (sum_le_sum fun P _ ↦ by dsimp only [R1]; split_ifs <;> simp)).trans
      (sum_sum_ite_le_card R1 fun P C₁ C₂ h1 h2 ↦ Subtype.ext (h1.2.trans h2.2.symm))
  have hcol : ∑ C', ‖(surfaceOperatorMatrix D L p)ᴴ C C'‖ ≤ Fintype.card (OPlaq D L p) :=
    (sum_le_sum fun C' _ ↦ by
      rw [Matrix.conjTranspose_apply, norm_star, surfaceOperatorMatrix_apply, norm_mul]
      refine (mul_le_mul_of_nonneg_right (hc C') (norm_nonneg _)).trans ?_
      rw [one_mul]; exact (norm_sum_le _ _).trans
        (sum_le_sum fun P _ ↦ by dsimp only [R2]; split_ifs <;> simp)).trans
      (sum_sum_ite_le_card R2 fun P C₁ C₂ h1 h2 ↦
        Subtype.ext (add_right_cancel (h1.2.symm.trans h2.2)))
  calc ∑ C', ‖surfaceSymMatrix D L p C C'‖
      ≤ (1 / 2 : ℝ) * (∑ C', ‖surfaceOperatorMatrix D L p C C'‖ +
          ∑ C', ‖(surfaceOperatorMatrix D L p)ᴴ C C'‖) := by
        rw [← sum_add_distrib, Finset.mul_sum]; refine sum_le_sum fun C' _ ↦ ?_
        rw [surfaceSymMatrix_def, Matrix.smul_apply, Matrix.add_apply, norm_smul,
          show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
        exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ < k₀ := by linarith

private lemma hs_gaussian_exponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {β : ℝ} (hβ : 0 < β) (v φ : ι → ℂ) :
    let C : Matrix ι ι ℂ := (β / 2 : ℝ) • A; let m : ι → ℂ := -((β / 2 : ℝ) • (A *ᵥ v));
    -(star (φ - m) ⬝ᵥ C⁻¹ *ᵥ (φ - m)).re = -(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re -
      2 * (star v ⬝ᵥ φ).re - (β / 2) * (star v ⬝ᵥ A *ᵥ v).re := by
  intro C m; have : Invertible A := hA.isUnit.invertible
  have hCinv : C⁻¹ = (2 / β : ℝ) • A⁻¹ := Matrix.inv_eq_left_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.inv_mul_of_invertible,
      show (2 / β : ℝ) * (β / 2 : ℝ) = 1 by field_simp [hβ.ne'], one_smul])
  have hAm : A⁻¹ *ᵥ m = -((β / 2 : ℝ) • v) := by simp only [m, Matrix.mulVec_neg,
    Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  have hre : (star φ ⬝ᵥ v).re = (star v ⬝ᵥ φ).re := by
    rw [← show star (star v ⬝ᵥ φ) = star φ ⬝ᵥ v from by rw [Matrix.star_dotProduct, star_star],
      Complex.star_def, Complex.conj_re]
  have hm_norm : (star m ⬝ᵥ A⁻¹ *ᵥ m).re = ((β / 2) ^ 2) * (star v ⬝ᵥ A *ᵥ v).re := by
    have h1 : star m ⬝ᵥ -((β / 2 : ℝ) • v) = ((β / 2 : ℝ) ^ 2 : ℝ) • (star (A *ᵥ v) ⬝ᵥ v) := by
      simp only [m, star_neg, star_smul, star_trivial, dotProduct_neg, neg_dotProduct,
        smul_dotProduct, dotProduct_smul, smul_neg, neg_neg, smul_smul, sq]
    rw [hAm, h1, Matrix.star_mulVec, hA.isHermitian.eq, Matrix.dotProduct_mulVec,
      Complex.real_smul, Complex.re_ofReal_mul]
  have hcomm : (star m ⬝ᵥ A⁻¹ *ᵥ φ).re = (star φ ⬝ᵥ A⁻¹ *ᵥ m).re := by
    rw [← hA.inv.isHermitian.star_dotProduct_mulVec_comm φ m, Complex.star_def, Complex.conj_re]
  have hcross : (star φ ⬝ᵥ A⁻¹ *ᵥ m).re = -(β / 2) * (star v ⬝ᵥ φ).re := by
    rw [hAm, dotProduct_neg, dotProduct_smul, Complex.neg_re, Complex.real_smul,
      Complex.re_ofReal_mul, hre]; ring
  rw [hCinv, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]
  simp only [star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re]
  rw [hcomm, hcross, hm_norm]; field_simp [hβ.ne']; ring

private lemma properComplexGaussianPDFReal_hs_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {β : ℝ} (hβ : 0 < β) (v φ : ι → ℂ) :
    properComplexGaussianPDFReal (-((β / 2 : ℝ) • (A *ᵥ v))) ((β / 2 : ℝ) • A) φ =
      ((Real.pi * β / 2) ^ Fintype.card ι * A.det.re)⁻¹ *
        Real.exp (-(β / 2) * (star v ⬝ᵥ A *ᵥ v).re) *
          Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re - 2 * (star v ⬝ᵥ φ).re) := by
  have hC : ((β / 2 : ℝ) • A).PosDef := hA.smul (show (0 : ℝ) < β / 2 by positivity)
  have hnorm : Real.pi ^ Fintype.card ι * ((β / 2 : ℝ) • A).det.re =
      (Real.pi * β / 2) ^ Fintype.card ι * A.det.re := by
    have hdet : ((β / 2 : ℝ) • A).det = (((β / 2) ^ Fintype.card ι : ℝ) : ℂ) * A.det := by
      simp [Complex.real_smul]
    rw [hdet, Complex.re_ofReal_mul, ← mul_assoc, ← mul_pow]; congr 2; ring
  rw [properComplexGaussianPDFReal_of_posDef _ φ hC, hnorm, hs_gaussian_exponent hA hβ v φ,
    div_eq_inv_mul (Real.exp _), mul_assoc (_⁻¹), ← Real.exp_add]; congr 2; ring

/-- Integrability of the complex Gaussian HS integrand for any positive definite matrix `A`. -/
lemma integrable_complexGaussian_hs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {β : ℝ} (hβ : 0 < β) (v : ι → ℂ) :
    Integrable (fun φ : ι → ℂ ↦
      Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re - 2 * (star v ⬝ᵥ φ).re)) := by
  let qv := (star v ⬝ᵥ A *ᵥ v).re; let den := (Real.pi * β / 2) ^ Fintype.card ι * A.det.re
  let K := den * Real.exp ((β / 2) * qv)
  have hdet : 0 < A.det.re := (Complex.pos_iff.mp hA.det_pos).1
  have hden : den ≠ 0 := by dsimp [den]; positivity
  rw [show (fun φ : ι → ℂ ↦ Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re -
        2 * (star v ⬝ᵥ φ).re)) = fun φ ↦
      K * properComplexGaussianPDFReal (-((β / 2 : ℝ) • (A *ᵥ v))) ((β / 2 : ℝ) • A) φ from
    funext fun φ ↦ by
      rw [properComplexGaussianPDFReal_hs_eq hA hβ v φ, ← mul_assoc]
      have hc : K * (den⁻¹ * Real.exp (-(β / 2) * qv)) = 1 := calc
        _ = (den * den⁻¹) * (Real.exp ((β / 2) * qv) * Real.exp (-(β / 2) * qv)) := by
            dsimp [K]; ring
        _ = 1 := by rw [mul_inv_cancel₀ hden, ← Real.exp_add,
            show (β / 2) * qv + -(β / 2) * qv = 0 by ring, Real.exp_zero, mul_one]
      rw [hc, one_mul]]
  exact (integrable_properComplexGaussianPDFReal _ _).const_mul K

/-- Complex Gaussian Hubbard–Stratonovich identity via
`TauCeti.Probability.properComplexGaussianPDFReal`. -/
theorem complexGaussian_hs_integral {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.PosDef) {β : ℝ} (hβ : 0 < β) (v : ι → ℂ) :
    Real.exp ((β / 2) * (star v ⬝ᵥ A *ᵥ v).re) =
      ((Real.pi * β / 2) ^ Fintype.card ι * A.det.re)⁻¹ *
        ∫ φ : ι → ℂ, Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re - 2 * (star v ⬝ᵥ φ).re) := by
  have hint : (1 : ℝ) = ((Real.pi * β / 2) ^ Fintype.card ι * A.det.re)⁻¹ *
      Real.exp (-(β / 2) * (star v ⬝ᵥ A *ᵥ v).re) *
      ∫ φ : ι → ℂ, Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re - 2 * (star v ⬝ᵥ φ).re) := by
    rw [← integral_properComplexGaussianPDFReal_eq_one (-((β / 2 : ℝ) • (A *ᵥ v)))
        (hA.smul (show (0 : ℝ) < β / 2 by positivity)),
      show (fun φ ↦ properComplexGaussianPDFReal _ _ φ) = _ from
        funext fun φ ↦ properComplexGaussianPDFReal_hs_eq hA hβ v φ, integral_const_mul]
  have hmul := congrArg (Real.exp ((β / 2) * (star v ⬝ᵥ A *ᵥ v).re) * ·) hint
  rw [mul_one, ← mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add,
    show (β / 2) * _ + -(β / 2) * _ = 0 by ring, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Dual Landau potential $V(\phi, \phi^*)$ for a finite abelian gauge group `G` (eq. (28)). -/
noncomputable def hsDualPotential (D L p : ℕ) [NeZero L] (G : Type*) [AddCommGroup G]
    [Fintype G] (χ : AddChar G Circle) (w : SelfAvoidingSurface D L p → ℂ)
    (φ : SelfAvoidingSurface D L p → ℂ) : ℝ :=
  -Real.log ((Fintype.card G : ℝ)⁻¹ ^ Fintype.card (HypercubicCell D L p) *
    ∑ θ : HypercubicCell D L p → G, Real.exp (-2 * (star (fun C : SelfAvoidingSurface D L p ↦
      star (w C) * ((wilsonSurface (fun c ↦ χ (θ c)) C.1 : Circle) : ℂ)) ⬝ᵥ φ).re))
lemma hsDualPotential_def (D L p : ℕ) [NeZero L] (G : Type*) [AddCommGroup G] [Fintype G]
    (χ : AddChar G Circle) (w : SelfAvoidingSurface D L p → ℂ) (φ : SelfAvoidingSurface D L p → ℂ) :
    hsDualPotential D L p G χ w φ = -Real.log ((Fintype.card G : ℝ)⁻¹ ^
      Fintype.card (HypercubicCell D L p) * ∑ θ : HypercubicCell D L p → G,
        Real.exp (-2 * (star (fun C : SelfAvoidingSurface D L p ↦
          star (w C) * ((wilsonSurface (fun c ↦ χ (θ c)) C.1 : Circle) : ℂ)) ⬝ᵥ φ).re)) := by rfl

/-- Dual Landau potential $V(\phi, \phi^*)$ for compact $\mathrm{U}(1)$ gauge theory (eq. (28)). -/
noncomputable def u1DualPotential (D L p : ℕ) [NeZero L]
    (w : SelfAvoidingSurface D L p → ℂ) (φ : SelfAvoidingSurface D L p → ℂ) : ℝ :=
  -Real.log (∫ θ : HypercubicCell D L p → AddCircle (2 * Real.pi),
    Real.exp (-2 * (star (fun C : SelfAvoidingSurface D L p ↦ star (w C) * ((wilsonSurface
      (fun c ↦ AddCircle.toCircle_addChar (T := 2 * Real.pi) (θ c)) C.1 : Circle) : ℂ)) ⬝ᵥ
      φ).re) ∂(u1LinkMeasure D L p))
lemma u1DualPotential_def (D L p : ℕ) [NeZero L] (w : SelfAvoidingSurface D L p → ℂ)
    (φ : SelfAvoidingSurface D L p → ℂ) : u1DualPotential D L p w φ =
    -Real.log (∫ θ : HypercubicCell D L p → AddCircle (2 * Real.pi),
      Real.exp (-2 * (star (fun C : SelfAvoidingSurface D L p ↦ star (w C) * ((wilsonSurface
        (fun c ↦ AddCircle.toCircle_addChar (T := 2 * Real.pi) (θ c)) C.1 : Circle) : ℂ)) ⬝ᵥ
        φ).re) ∂(u1LinkMeasure D L p)) := by rfl

/-- Exact Hubbard–Stratonovich partition function identity for finite abelian lattice higher
gauge theory (equations (27)–(28)). -/
theorem finitePartitionFun_eq_hsIntegral (D L p : ℕ) [NeZero L] (G : Type*) [AddCommGroup G]
    [Fintype G] (χ : AddChar G Circle) {β : ℝ} (hβ : 0 < β)
    {w : SelfAvoidingSurface D L p → ℂ} (hw : IsNormalizedWeight D L p w) {k₀ : ℝ}
    (hk₀ : (Fintype.card (OrientedPlaquette D L p) : ℝ) < k₀) :
    let A := (k₀ : ℂ) • (1 : Matrix (SelfAvoidingSurface D L p) (SelfAvoidingSurface D L p) ℂ) +
      surfaceSymMatrix D L p
    finitePartitionFun D L p G β (fun a ↦ 1 - ((χ a : Circle) : ℂ).re) =
      Real.exp (-β * (Fintype.card (HypercubicCell D L (p + 1)) : ℝ) -
          (β / 2) * k₀ * ∑ C : SelfAvoidingSurface D L p, ‖w C‖ ^ 2) *
        (((Real.pi * β / 2) ^ Fintype.card (SelfAvoidingSurface D L p) * A.det.re)⁻¹ *
          ∫ φ : SelfAvoidingSurface D L p → ℂ, Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re -
            hsDualPotential D L p G χ w φ)) := by
  intro A; have hA : A.PosDef := posDef_shiftAdd_surfaceMatrix D L p hk₀
  let v : (Cell D L p → G) → SAS D L p → ℂ :=
    fun θ C ↦ star (w C) * ((wilsonSurface (fun c ↦ χ (θ c)) C.1 : Circle) : ℂ)
  let c_shift : ℝ := -β * (Fintype.card (Cell D L (p + 1)) : ℝ) -
    (β / 2) * k₀ * ∑ C : SAS D L p, ‖w C‖ ^ 2
  have hact (θ : Cell D L p → G) :
      -finiteGaugeAction β (fun a ↦ 1 - ((χ a : Circle) : ℂ).re) θ =
        c_shift + (β / 2) * (star (v θ) ⬝ᵥ A *ᵥ v θ).re := by
    rw [finiteGaugeAction_eq_wilsonAction]
    have hre_quad : (star (v θ) ⬝ᵥ surfaceSymMatrix D L p *ᵥ v θ).re =
        ∑ c₁ : Cell D L (p + 1),
          (2 : ℝ) * ((wilsonSurface (fun c ↦ χ (θ c)) (plaquette c₁) : Circle) : ℂ).re := by
      have hq := wilsonAction_eq_surfaceSymQuadratic hw (fun c ↦ χ (θ c))
      change (star (v θ) ⬝ᵥ surfaceSymMatrix D L p *ᵥ v θ) = _ at hq
      rw [hq, Complex.re_sum]; refine sum_congr rfl fun c₁ _ ↦ ?_
      rw [Complex.add_re, wilsonSurface_neg_circle_coe, Complex.star_def, Complex.conj_re]; ring
    have hnorm_v : (star (v θ) ⬝ᵥ ((k₀ : ℂ) • (1 : Matrix _ _ ℂ)) *ᵥ v θ).re =
        k₀ * ∑ C : SAS D L p, ‖w C‖ ^ 2 := by
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
        Complex.re_ofReal_mul, dotProduct, Complex.re_sum]
      congr 1; refine sum_congr rfl fun C _ ↦ ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul',
        show ‖v θ C‖ = ‖w C‖ by simp [v, Circle.norm_coe], ← Complex.ofReal_pow,
        Complex.ofReal_re]
    rw [show (star (v θ) ⬝ᵥ A *ᵥ v θ).re = _ from by
      rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re, hnorm_v, hre_quad], wilsonAction_def]
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
    dsimp only [c_shift]; ring
  have hsum : (∑ θ : Cell D L p → G,
      Real.exp (-finiteGaugeAction β (fun a ↦ 1 - ((χ a : Circle) : ℂ).re) θ)) =
      Real.exp c_shift * (((Real.pi * β / 2) ^ Fintype.card (SAS D L p) *
        A.det.re)⁻¹ * ∑ θ : Cell D L p → G, ∫ φ : SAS D L p → ℂ,
          Real.exp (-(2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re - 2 * (star (v θ) ⬝ᵥ φ).re)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact sum_congr rfl fun θ _ ↦ by rw [hact θ, Real.exp_add, complexGaussian_hs_integral hA hβ _]
  rw [finitePartitionFun_def, hsum, ← integral_finsetSum _ (fun θ _ ↦
      integrable_complexGaussian_hs hA hβ (v θ)),
    mul_left_comm ((Fintype.card G : ℝ)⁻¹ ^ _)]
  congr 1; rw [mul_left_comm ((Fintype.card G : ℝ)⁻¹ ^ _)]; congr 1; rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun φ ↦ ?_); dsimp only
  have hpos_sum : 0 < (Fintype.card G : ℝ)⁻¹ ^ Fintype.card (Cell D L p) *
      ∑ θ : Cell D L p → G, Real.exp (-2 * (star (v θ) ⬝ᵥ φ).re) :=
    mul_pos (by positivity) (Finset.sum_pos (fun θ _ ↦ Real.exp_pos _) univ_nonempty)
  rw [hsDualPotential_def, sub_neg_eq_add, Real.exp_add, Real.exp_log hpos_sum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  exact sum_congr rfl fun θ _ ↦ by
    rw [← mul_assoc, mul_comm (Real.exp (-(2 / β) * _)), mul_assoc, ← Real.exp_add]; congr 2; ring
end HubbardStratonovichGaussian

section GlobalSymmetryAndPotential
/-- Scalar $p$-form global symmetry transformation
$\phi[C_p] \mapsto g(C_p)\phi[C_p]$ (equation (29)). -/
noncomputable def surfaceGlobalShift {D L p : ℕ} [NeZero L] (Λ : HypercubicCell D L p → Circle)
    (φ : SelfAvoidingSurface D L p → ℂ) (C : SelfAvoidingSurface D L p) : ℂ :=
  ((wilsonSurface Λ C.1 : Circle) : ℂ) * φ C
lemma surfaceGlobalShift_def {D L p : ℕ} [NeZero L] (Λ : HypercubicCell D L p → Circle)
    (φ : SelfAvoidingSurface D L p → ℂ) :
    surfaceGlobalShift Λ φ = fun C ↦ ((wilsonSurface Λ C.1 : Circle) : ℂ) * φ C := by rfl
@[simp] lemma surfaceGlobalShift_apply {D L p : ℕ} [NeZero L] (Λ : HypercubicCell D L p → Circle)
    (φ : SelfAvoidingSurface D L p → ℂ) (C : SelfAvoidingSurface D L p) :
    surfaceGlobalShift Λ φ C = ((wilsonSurface Λ C.1 : Circle) : ℂ) * φ C := by rfl

private noncomputable def shiftDiag {D L p : ℕ} [NeZero L] (Λ : Cell D L p → Circle) :
    Matrix (SAS D L p) (SAS D L p) ℂ :=
  Matrix.diagonal fun C ↦ ((wilsonSurface Λ C.1 : Circle) : ℂ)
private lemma shiftDiag_conjTranspose_mul {D L p : ℕ} [NeZero L] (Λ : Cell D L p → Circle) :
    (shiftDiag Λ)ᴴ * shiftDiag Λ = 1 := by
  ext C C'; simp only [shiftDiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.one_apply]; by_cases h : C = C' <;> simp [h, ← Circle.coe_inv_eq_conj]
private lemma shiftDiag_mul_conjTranspose {D L p : ℕ} [NeZero L] (Λ : Cell D L p → Circle) :
    shiftDiag Λ * (shiftDiag Λ)ᴴ = 1 := by
  ext C C'; simp only [shiftDiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.one_apply]; by_cases h : C = C' <;> simp [h, ← Circle.coe_inv_eq_conj]

/-- Unitary conjugation invariance of `surfaceSymMatrix` under flat shifts (eqs. (29)–(30)). -/
theorem surfaceSymMatrix_conj_globalShift {D L p : ℕ} [NeZero L]
    {Λ : HypercubicCell D L p → Circle} (hΛ : IsFlatCochain Λ) :
    let U := Matrix.diagonal fun C : SelfAvoidingSurface D L p ↦
      ((wilsonSurface Λ C.1 : Circle) : ℂ)
    Uᴴ * surfaceSymMatrix D L p * U = surfaceSymMatrix D L p := by
  change (shiftDiag Λ)ᴴ * surfaceSymMatrix D L p * shiftDiag Λ = surfaceSymMatrix D L p
  have hop : (shiftDiag Λ)ᴴ * surfaceOperatorMatrix D L p * shiftDiag Λ =
      surfaceOperatorMatrix D L p := by
    ext C C'; simp only [shiftDiag, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Pi.star_apply, surfaceOperatorMatrix_apply, Finset.mul_sum, sum_mul]
    refine sum_congr rfl fun P _ ↦ ?_
    by_cases h : SharesLink C.1 P ∧ C'.1 = C.1 + P.toChain
    · have hfl : wilsonSurface Λ P.toChain = 1 := by
        rcases P with ⟨c₁, b⟩; cases b <;> simp [OrientedPlaquette.toChain_false,
          OrientedPlaquette.toChain_true, (isFlatCochain_iff Λ).mp hΛ c₁]
      have hw := wilsonSurface_surfaceSum_circle Λ C.1 P; rw [hfl, Circle.coe_one] at hw
      simp only [h, and_self, ↓reduceIte, mul_one]
      rw [mul_assoc, mul_left_comm (star _), hw, mul_one]
    · simp [h]
  have hop_h : (shiftDiag Λ)ᴴ * (surfaceOperatorMatrix D L p)ᴴ * shiftDiag Λ =
      (surfaceOperatorMatrix D L p)ᴴ := by
    simpa [Matrix.conjTranspose_mul, mul_assoc] using congrArg Matrix.conjTranspose hop
  rw [surfaceSymMatrix_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    hop, hop_h]

private lemma shiftDiag_quad_eq {D L p : ℕ} [NeZero L] (Λ : Cell D L p → Circle)
    (M : Matrix (SAS D L p) (SAS D L p) ℂ) (hM : (shiftDiag Λ)ᴴ * M * shiftDiag Λ = M)
    (φ : SAS D L p → ℂ) :
    star (surfaceGlobalShift Λ φ) ⬝ᵥ M *ᵥ surfaceGlobalShift Λ φ = star φ ⬝ᵥ M *ᵥ φ := by
  rw [show surfaceGlobalShift Λ φ = shiftDiag Λ *ᵥ φ from
      funext fun C ↦ by simp [shiftDiag, Matrix.mulVec_diagonal],
    Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hM]
private lemma shiftDiag_conj_shiftAdd {D L p : ℕ} [NeZero L]
    {Λ : Cell D L p → Circle} (hΛ : IsFlatCochain Λ) (k₀ : ℝ) :
    let A := (k₀ : ℂ) • (1 : Matrix (SAS D L p) (SAS D L p) ℂ) + surfaceSymMatrix D L p
    (shiftDiag Λ)ᴴ * A * shiftDiag Λ = A := by
  intro A; dsimp only [A]
  have hsym : (shiftDiag Λ)ᴴ * surfaceSymMatrix D L p * shiftDiag Λ = surfaceSymMatrix D L p :=
    surfaceSymMatrix_conj_globalShift hΛ
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    shiftDiag_conjTranspose_mul, hsym]

/-- Invariance of the Landau quadratic form under locally flat $p$-form global shifts. -/
theorem hsQuadraticForm_globalShift {D L p : ℕ} [NeZero L]
    {Λ : HypercubicCell D L p → Circle} (hΛ : IsFlatCochain Λ) (k₀ : ℝ)
    (φ : SelfAvoidingSurface D L p → ℂ) :
    let A := (k₀ : ℂ) • (1 : Matrix (SelfAvoidingSurface D L p) (SelfAvoidingSurface D L p) ℂ) +
      surfaceSymMatrix D L p
    star (surfaceGlobalShift Λ φ) ⬝ᵥ A *ᵥ surfaceGlobalShift Λ φ = star φ ⬝ᵥ A *ᵥ φ :=
  shiftDiag_quad_eq Λ _ (shiftDiag_conj_shiftAdd hΛ k₀) φ

/-- Invariance of the inverse HS kinetic form under flat $p$-form global shifts (eq. (30)). -/
theorem hsQuadraticForm_inv_globalShift {D L p : ℕ} [NeZero L]
    {Λ : HypercubicCell D L p → Circle} (hΛ : IsFlatCochain Λ) {k₀ : ℝ}
    (hk₀ : (Fintype.card (OrientedPlaquette D L p) : ℝ) < k₀) (φ : SelfAvoidingSurface D L p → ℂ) :
    let A := (k₀ : ℂ) • (1 : Matrix (SelfAvoidingSurface D L p) (SelfAvoidingSurface D L p) ℂ) +
      surfaceSymMatrix D L p
    star (surfaceGlobalShift Λ φ) ⬝ᵥ A⁻¹ *ᵥ surfaceGlobalShift Λ φ = star φ ⬝ᵥ A⁻¹ *ᵥ φ := by
  intro A; have : Invertible A := (posDef_shiftAdd_surfaceMatrix D L p hk₀).isUnit.invertible
  have hconjA : (shiftDiag Λ)ᴴ * A * shiftDiag Λ = A := shiftDiag_conj_shiftAdd hΛ k₀
  have hcomm : shiftDiag Λ * A = A * shiftDiag Λ := by
    calc shiftDiag Λ * A = shiftDiag Λ * ((shiftDiag Λ)ᴴ * A * shiftDiag Λ) := by rw [hconjA]
      _ = (shiftDiag Λ * (shiftDiag Λ)ᴴ) * (A * shiftDiag Λ) := by simp only [Matrix.mul_assoc]
      _ = A * shiftDiag Λ := by rw [shiftDiag_mul_conjTranspose, Matrix.one_mul]
  exact shiftDiag_quad_eq Λ A⁻¹ (Matrix.inv_eq_left_inv (by
    calc ((shiftDiag Λ)ᴴ * A⁻¹ * shiftDiag Λ) * A
        = (shiftDiag Λ)ᴴ * (A⁻¹ * (shiftDiag Λ * A)) := by simp only [Matrix.mul_assoc]
      _ = (shiftDiag Λ)ᴴ * (A⁻¹ * A) * shiftDiag Λ := by rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.inv_mul_of_invertible, Matrix.mul_one,
          shiftDiag_conjTranspose_mul])).symm φ

private lemma wilsonSurface_addChar_sub_dot {D L p : ℕ} [NeZero L] {G : Type*} [AddCommGroup G]
    (χ : AddChar G Circle) (w : SAS D L p → ℂ) (θ Λ : Cell D L p → G) (φ : SAS D L p → ℂ) :
    (star (fun C : SAS D L p ↦
        star (w C) * ((wilsonSurface (fun c ↦ χ (θ c)) C.1 : Circle) : ℂ)) ⬝ᵥ
      surfaceGlobalShift (fun c ↦ χ (Λ c)) φ) =
    (star (fun C : SAS D L p ↦
        star (w C) * ((wilsonSurface (fun c ↦ χ ((θ - Λ) c)) C.1 : Circle) : ℂ)) ⬝ᵥ φ) := by
  rw [dotProduct, dotProduct]; refine sum_congr rfl fun C _ ↦ ?_
  have hsub : (fun c ↦ χ ((θ - Λ) c)) = fun c ↦ χ (θ c) * (χ (Λ c))⁻¹ := by
    ext c; rw [Pi.sub_apply, sub_eq_add_neg, χ.map_add_eq_mul, χ.map_neg_eq_inv]
  have hinv_ws : wilsonSurface (fun c ↦ (χ (Λ c))⁻¹) C.1 =
      (wilsonSurface (fun c ↦ χ (Λ c)) C.1)⁻¹ := by simp [wilsonSurface_def, prod_inv_distrib]
  have hws : star ((wilsonSurface (fun c ↦ χ (θ c)) C.1 : Circle) : ℂ) *
        ((wilsonSurface (fun c ↦ χ (Λ c)) C.1 : Circle) : ℂ) =
      star ((wilsonSurface (fun c ↦ χ ((θ - Λ) c)) C.1 : Circle) : ℂ) := by
    rw [← wilsonSurface_neg_circle_coe, ← wilsonSurface_neg_circle_coe]
    simp only [← Circle.coe_mul, hsub, wilsonSurface_mul, hinv_ws, wilsonSurface_neg,
      mul_inv_rev, inv_inv, mul_comm]
  simp only [Pi.star_apply, star_mul, star_star, surfaceGlobalShift_apply]
  rw [show star ((wilsonSurface (fun c ↦ χ (θ c)) C.1 : Circle) : ℂ) * w C *
      (((wilsonSurface (fun c ↦ χ (Λ c)) C.1 : Circle) : ℂ) * φ C) =
      (star ((wilsonSurface (fun c ↦ χ (θ c)) C.1 : Circle) : ℂ) *
        ((wilsonSurface (fun c ↦ χ (Λ c)) C.1 : Circle) : ℂ)) * w C * φ C by ring, hws, mul_assoc]

/-- Invariance of the finite-abelian HS dual potential under $p$-form shifts (eqs. (28)–(29)). -/
theorem hsDualPotential_globalShift {D L p : ℕ} [NeZero L] {G : Type*} [AddCommGroup G]
    [Fintype G] (χ : AddChar G Circle) (w : SelfAvoidingSurface D L p → ℂ)
    (Λ : HypercubicCell D L p → G) (φ : SelfAvoidingSurface D L p → ℂ) :
    hsDualPotential D L p G χ w (surfaceGlobalShift (fun c ↦ χ (Λ c)) φ) =
      hsDualPotential D L p G χ w φ := by
  rw [hsDualPotential_def, hsDualPotential_def]; congr 3
  exact Fintype.sum_equiv (Equiv.subRight Λ) _ _ fun θ ↦ by
    rw [wilsonSurface_addChar_sub_dot]; rfl

/-- Invariance of the $\mathrm{U}(1)$ HS dual potential under $p$-form shifts (eqs. (28)–(29)). -/
theorem u1DualPotential_globalShift {D L p : ℕ} [NeZero L] (w : SelfAvoidingSurface D L p → ℂ)
    (Λ : HypercubicCell D L p → AddCircle (2 * Real.pi)) (φ : SelfAvoidingSurface D L p → ℂ) :
    u1DualPotential D L p w (surfaceGlobalShift
      (fun c ↦ AddCircle.toCircle_addChar (T := 2 * Real.pi) (Λ c)) φ) =
      u1DualPotential D L p w φ := by
  let χ := AddCircle.toCircle_addChar (T := 2 * Real.pi)
  let v (θ : Cell D L p → AddCircle (2 * Real.pi)) (C : SAS D L p) : ℂ :=
    star (w C) * ((wilsonSurface (fun c ↦ χ (θ c)) C.1 : Circle) : ℂ)
  rw [u1DualPotential_def, u1DualPotential_def]; congr 2
  rw [show (fun θ ↦ Real.exp (-2 * (star (v θ) ⬝ᵥ surfaceGlobalShift (fun c ↦ χ (Λ c)) φ).re)) =
      fun θ ↦ Real.exp (-2 * (star (v (-Λ + θ)) ⬝ᵥ φ).re) from funext fun θ ↦ by
    dsimp only [v]; rw [wilsonSurface_addChar_sub_dot, add_comm (-Λ) θ, ← sub_eq_add_neg]]
  exact integral_add_left_eq_self (μ := u1LinkMeasure D L p)
    (fun θ ↦ Real.exp (-2 * (star (v θ) ⬝ᵥ φ).re)) (-Λ)

/-- Lattice delta function $\delta(C_p)$ on $p$-chains (equation (31)). -/
def surfaceDelta {D L p : ℕ} [NeZero L] (C : HypercubicCell D L p → ℤ) : ℂ := if C = 0 then 1 else 0
lemma surfaceDelta_def {D L p : ℕ} [NeZero L] (C : HypercubicCell D L p → ℤ) :
    surfaceDelta C = if C = 0 then 1 else 0 := by rfl
@[simp] lemma surfaceDelta_apply {D L p : ℕ} [NeZero L] (C : HypercubicCell D L p → ℤ) :
    surfaceDelta C = if C = 0 then 1 else 0 := by rfl

lemma sum_surfaceDelta_mul {D L p : ℕ} [NeZero L] (C : SelfAvoidingSurface D L p)
    (ψ : SelfAvoidingSurface D L p → ℂ) :
    ∑ C' : SelfAvoidingSurface D L p, surfaceDelta (C.1 - C'.1) * ψ C' = ψ C := by
  rw [sum_eq_single C (fun C' _ hne ↦ by
    simp [show C.1 - C'.1 ≠ 0 from fun h ↦ hne (Subtype.ext (sub_eq_zero.mp h).symm)])
    (fun h ↦ absurd (mem_univ _) h)]; simp

/-- Cubic interaction delta-function invariance (equations (32)–(33)). -/
theorem cubicDeltaInvariant {D L p : ℕ} [NeZero L] (Λ : HypercubicCell D L p → Circle)
    (C₁ C₂ C₃ : HypercubicCell D L p → ℤ) :
    surfaceDelta (C₁ - C₂ - C₃) * (star ((wilsonSurface Λ C₁ : Circle) : ℂ) *
        ((wilsonSurface Λ C₂ : Circle) : ℂ) * ((wilsonSurface Λ C₃ : Circle) : ℂ)) =
      surfaceDelta (C₁ - C₂ - C₃) := by
  by_cases h : C₁ - C₂ - C₃ = 0
  · have hC1 : C₁ = C₂ + C₃ := sub_eq_zero.mp (by rw [sub_sub] at h; exact h)
    rw [hC1, ← wilsonSurface_neg_circle_coe, ← Circle.coe_mul, ← Circle.coe_mul,
      ← wilsonSurface_add, ← wilsonSurface_add, show -(C₂ + C₃) + C₂ + C₃ = 0 by abel,
      wilsonSurface_zero, Circle.coe_one, mul_one]
  · simp [h]

/-- Explicit $\mathrm{U}(1)$-breaking $\mathbb{Z}_N$ determinant term invariance (equation (36)). -/
theorem zmodNPowerInvariant {D L p : ℕ} [NeZero L] (N : ℕ) (χ : AddChar (ZMod N) Circle)
    (Λ : HypercubicCell D L p → ZMod N) (φ : SelfAvoidingSurface D L p → ℂ)
    (C : SelfAvoidingSurface D L p) :
    (surfaceGlobalShift (fun c ↦ χ (Λ c)) φ C) ^ N = (φ C) ^ N := by
  rw [surfaceGlobalShift_apply, mul_pow, ← Circle.coe_pow, wilsonSurface_addChar,
    ← χ.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self, zero_mul, χ.map_zero_eq_one,
    Circle.coe_one, one_mul]

/-- Field rescaling $\phi \mapsto g^{-1}\phi$ normalizing the kinetic quadratic form by $g^{-2}$. -/
theorem couplingRescale_kinetic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (β g : ℝ) (φ : ι → ℂ) :
    (2 / β) * (star (((g⁻¹ : ℝ) : ℂ) • φ) ⬝ᵥ A⁻¹ *ᵥ (((g⁻¹ : ℝ) : ℂ) • φ)).re =
      g⁻¹ ^ 2 * ((2 / β) * (star φ ⬝ᵥ A⁻¹ *ᵥ φ).re) := by
  simp only [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
    Complex.star_def, Complex.conj_ofReal, smul_eq_mul, Complex.re_ofReal_mul]; ring

/-- Potential power rescaling under $\phi \mapsto g^{-1}\phi$ yielding $g^{-n}\phi[C_p]^n$. -/
theorem couplingRescale_pow {D L p : ℕ} [NeZero L] (g : ℝ) (n : ℕ)
    (φ : SelfAvoidingSurface D L p → ℂ) (C : SelfAvoidingSurface D L p) :
    ((((g⁻¹ : ℝ) : ℂ) • φ) C) ^ n = (g⁻¹ : ℂ) ^ n * (φ C) ^ n := by simp [mul_pow]
end GlobalSymmetryAndPotential

section AreaDerivativeAndAppendixD
private noncomputable def orderedPerm {D p : ℕ} (μ : Fin (p + 1) → Fin D)
    (hμ : Function.Injective μ) : Equiv.Perm (Fin (p + 1)) :=
  (Equiv.ofBijective (fun k ↦ ⟨μ k, mem_image_of_mem _ (mem_univ k)⟩)
    ⟨fun _ _ h ↦ hμ (congrArg Subtype.val h),
     fun ⟨_, hy⟩ ↦ by rcases mem_image.mp hy with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩⟩).trans
    ((univ.image μ).orderIsoOfFin (by rw [card_image_of_injective _ hμ, card_fin])).symm.toEquiv
private lemma orderedPerm_comp {D p : ℕ} (μ : Fin (p + 1) → Fin D) (hμ : Function.Injective μ)
    (σ : Equiv.Perm (Fin (p + 1))) :
    orderedPerm (μ ∘ σ) (hμ.comp σ.injective) = orderedPerm μ hμ * σ := by
  ext k; have him : univ.image (μ ∘ σ) = univ.image μ := ext fun α ↦ by
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨σ a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨σ.symm a, by simpa using ha⟩⟩
  have hc {s t : Finset (Fin D)} (h : s = t) {hs : s.card = p + 1} {ht : t.card = p + 1} (x : s) :
      (s.orderIsoOfFin hs).symm x = (t.orderIsoOfFin ht).symm ⟨x.1, h ▸ x.2⟩ := by subst h; rfl
  simp only [orderedPerm, Equiv.Perm.mul_apply, Equiv.trans_apply, RelIso.coe_fn_toEquiv]
  exact congrArg Fin.val (hc him _)
/-- Orientation sign of an ordered $(p+1)$-tuple of directions relative to canonical order. -/
noncomputable def orderedPlaquetteSign {D p : ℕ} (μ : Fin (p + 1) → Fin D)
    (hμ : Function.Injective μ) : Bool :=
  decide (((Equiv.Perm.sign (orderedPerm μ hμ) : ℤˣ) : ℤ) = -1)
/-- Ordered oriented $p$-plaquette $\mathrm{P}_{\mu_1\cdots\mu_{p+1}}(\hat{i})$ at `x`
(equation (44)). -/
noncomputable def orderedPlaquette {D L p : ℕ} (x : Fin D → ZMod L) (μ : Fin (p + 1) → Fin D)
    (hμ : Function.Injective μ) : OrientedPlaquette D L p :=
  (⟨x, univ.image μ, by rw [card_image_of_injective _ hμ, card_fin]⟩, orderedPlaquetteSign μ hμ)
lemma orderedPlaquette_def {D L p : ℕ} (x : Fin D → ZMod L) (μ : Fin (p + 1) → Fin D)
    (hμ : Function.Injective μ) : orderedPlaquette (L := L) x μ hμ = (⟨x, univ.image μ,
      by rw [card_image_of_injective _ hμ, card_fin]⟩, orderedPlaquetteSign μ hμ) := by rfl
/-- Permutation equivariance of `orderedPlaquette` under `Equiv.Perm (Fin (p + 1))` (eq. (45)). -/
theorem orderedPlaquette_perm {D L p : ℕ} (x : Fin D → ZMod L) (μ : Fin (p + 1) → Fin D)
    (hμ : Function.Injective μ) (σ : Equiv.Perm (Fin (p + 1))) :
    orderedPlaquette x (μ ∘ σ) (hμ.comp σ.injective) = if Equiv.Perm.sign σ = 1 then
      orderedPlaquette x μ hμ else (orderedPlaquette x μ hμ).rev := by
  have hcell : (orderedPlaquette (L := L) x (μ ∘ σ) (hμ.comp σ.injective)).1 =
      (orderedPlaquette x μ hμ).1 := HypercubicCell.ext rfl (ext fun α ↦ by
    simp only [orderedPlaquette_def, mem_image, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨σ a, ha⟩, fun ⟨a, ha⟩ ↦ ⟨σ.symm a, by simpa using ha⟩⟩)
  have hsgn : orderedPlaquetteSign (μ ∘ σ) (hμ.comp σ.injective) = if Equiv.Perm.sign σ = 1
      then orderedPlaquetteSign μ hμ else !orderedPlaquetteSign μ hμ := by
    rw [orderedPlaquetteSign, orderedPlaquetteSign, orderedPerm_comp μ hμ, map_mul, Units.val_mul]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (orderedPerm μ hμ)) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h2 | h2 <;> simp [h1, h2]
  split_ifs with hs <;> simp only [orderedPlaquette_def, OrientedPlaquette.rev_def] at hsgn ⊢ <;>
    exact Prod.ext hcell (by simpa [hs] using hsgn)
/-- Discrete area derivative
$\frac{\delta \psi[C_p]}{\delta \sigma^{\mu_1\cdots\mu_{p+1}}(\hat{i})}$ (equation (44)). -/
noncomputable def discreteAreaDeriv {D L p : ℕ} [NeZero L] (a : ℝ)
    (ψ : (HypercubicCell D L p → ℤ) → ℂ) (C : HypercubicCell D L p → ℤ)
    (x : Fin D → ZMod L) (μ : Fin (p + 1) → Fin D) (hμ : Function.Injective μ) : ℂ :=
  (ψ (C + (orderedPlaquette x μ hμ).toChain) - ψ C) / ((a : ℂ) ^ (p + 1))
lemma discreteAreaDeriv_def {D L p : ℕ} [NeZero L] (a : ℝ) (ψ : (HypercubicCell D L p → ℤ) → ℂ)
    (C : HypercubicCell D L p → ℤ) (x : Fin D → ZMod L) (μ : Fin (p + 1) → Fin D)
    (hμ : Function.Injective μ) : discreteAreaDeriv a ψ C x μ hμ =
      (ψ (C + (orderedPlaquette x μ hμ).toChain) - ψ C) / ((a : ℂ) ^ (p + 1)) := by rfl
/-- Antisymmetry of the discrete area derivative under coordinate permutations (equation (45)). -/
theorem discreteAreaDeriv_perm_linear {D L p : ℕ} [NeZero L] (a : ℝ)
    (ψ : (HypercubicCell D L p → ℤ) →+ ℂ) (C : HypercubicCell D L p → ℤ)
    (x : Fin D → ZMod L) (μ : Fin (p + 1) → Fin D) (hμ : Function.Injective μ)
    (σ : Equiv.Perm (Fin (p + 1))) : discreteAreaDeriv a ψ C x (μ ∘ σ) (hμ.comp σ.injective) =
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * discreteAreaDeriv a ψ C x μ hμ := by
  rw [discreteAreaDeriv_def a ψ C, discreteAreaDeriv_def a ψ C, orderedPlaquette_perm x μ hμ σ]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
  · simp [h]
  · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
    rw [ite_eq_right_iff.mpr (fun h1 : (-1 : ℤˣ) = 1 ↦ absurd h1 (by decide)),
      OrientedPlaquette.toChain_rev, map_add, map_add, map_neg, add_sub_cancel_left,
      add_sub_cancel_left, neg_div]
/-- Asymptotic discrete area derivative for an arbitrary differentiable nonlinear functional
`f (x₀ + a ^ (p + 1) * Φ C)` as lattice spacing `a → 0` (Section 3.2,
`arXiv_ver1.tex:887-891`). -/
theorem discreteAreaDeriv_nonlinear_tendsto {D L p : ℕ} [NeZero L]
    (Φ : (HypercubicCell D L p → ℤ) →+ ℝ) {f : ℝ → ℂ} {x₀ : ℝ} {f' : ℂ}
    (hf : HasDerivAt f f' x₀) (C : HypercubicCell D L p → ℤ) (x : Fin D → ZMod L)
    (μ : Fin (p + 1) → Fin D) (hμ : Function.Injective μ) :
    Filter.Tendsto (fun a : ℝ ↦
        discreteAreaDeriv a (fun C' ↦ f (x₀ + a ^ (p + 1) * Φ C')) C x μ hμ)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhds ((Φ (orderedPlaquette x μ hμ).toChain : ℂ) * f')) := by
  let P := orderedPlaquette x μ hμ
  have hslope : ∀ w : ℝ, Filter.Tendsto (fun t : ℝ ↦ (f (x₀ + t * w) - f x₀) / (t : ℂ))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((w : ℂ) * f')) := by
    intro w
    by_cases hw : w = 0
    · subst hw
      have hfn : (fun t : ℝ ↦ (f (x₀ + t * 0) - f x₀) / (t : ℂ)) = fun _ ↦ 0 :=
        funext fun _ ↦ by simp
      rw [hfn, Complex.ofReal_zero, zero_mul]
      exact tendsto_const_nhds
    · have ht : Filter.Tendsto (fun t : ℝ ↦ x₀ + t * w) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
          (nhdsWithin x₀ {x₀}ᶜ) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hlim : Filter.Tendsto (fun t : ℝ ↦ x₀ + t * w) (nhds (0 : ℝ)) (nhds x₀) := by
            have hcont : Continuous (fun t : ℝ ↦ x₀ + t * w) :=
              continuous_const.add (continuous_id.mul continuous_const)
            simpa using hcont.tendsto 0
          exact hlim.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with t ht
          simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
          intro heq
          have htw : t * w = 0 := by linarith
          exact (mul_ne_zero ht hw) htw
      have h0 := (hasDerivAt_iff_tendsto_slope.mp hf).comp ht
      have h1 : Filter.Tendsto
          (fun t : ℝ ↦ (w : ℂ) * slope f x₀ (x₀ + t * w))
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((w : ℂ) * f')) :=
        tendsto_const_nhds.mul h0
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [slope_def_module, add_sub_cancel_left]
      change (w : ℂ) * (((t * w)⁻¹ : ℝ) • (f (x₀ + t * w) - f x₀)) = _
      rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]
      field_simp [Complex.ofReal_ne_zero.mpr ht, Complex.ofReal_ne_zero.mpr hw]
  have hpow : Filter.Tendsto (fun a : ℝ ↦ a ^ (p + 1)) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hlim : Filter.Tendsto (fun a : ℝ ↦ a ^ (p + 1)) (nhds (0 : ℝ)) (nhds 0) := by
        simpa using (continuous_pow (p + 1)).tendsto (0 : ℝ)
      exact hlim.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact pow_ne_zero (p + 1) ha
  have hsum := ((hslope (Φ C + Φ P.toChain)).sub (hslope (Φ C))).comp hpow
  have hlim : (((Φ C + Φ P.toChain : ℝ) : ℂ) * f' - ((Φ C : ℝ) : ℂ) * f') =
      ((Φ P.toChain : ℂ) * f') := by push_cast; ring
  rw [hlim] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a _
  simp only [Function.comp_apply, discreteAreaDeriv_def, map_add, Complex.ofReal_pow]
  ring
/-- Asymptotic permutation antisymmetry of `discreteAreaDeriv` for arbitrary differentiable
nonlinear functionals `f (x₀ + a ^ (p + 1) * Φ C)` as `a → 0` (Section 3.2,
`arXiv_ver1.tex:874-891`). -/
theorem discreteAreaDeriv_perm_nonlinear_tendsto {D L p : ℕ} [NeZero L]
    (Φ : (HypercubicCell D L p → ℤ) →+ ℝ) {f : ℝ → ℂ} {x₀ : ℝ} {f' : ℂ}
    (hf : HasDerivAt f f' x₀) (C : HypercubicCell D L p → ℤ) (x : Fin D → ZMod L)
    (μ : Fin (p + 1) → Fin D) (hμ : Function.Injective μ) (σ : Equiv.Perm (Fin (p + 1))) :
    Filter.Tendsto (fun a : ℝ ↦
        discreteAreaDeriv a (fun C' ↦ f (x₀ + a ^ (p + 1) * Φ C')) C x (μ ∘ σ)
          (hμ.comp σ.injective) -
        (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
          discreteAreaDeriv a (fun C' ↦ f (x₀ + a ^ (p + 1) * Φ C')) C x μ hμ)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
  have h1 := discreteAreaDeriv_nonlinear_tendsto Φ hf C x (μ ∘ σ) (hμ.comp σ.injective)
  have h2 := (tendsto_const_nhds (x := ((((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)))).mul
    (discreteAreaDeriv_nonlinear_tendsto Φ hf C x μ hμ)
  have hdiff := h1.sub h2
  have hzero : (Φ (orderedPlaquette x (μ ∘ σ) (hμ.comp σ.injective)).toChain : ℂ) * f' -
      (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) *
        ((Φ (orderedPlaquette x μ hμ).toChain : ℂ) * f') = 0 := by
    rw [orderedPlaquette_perm x μ hμ σ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · simp [h]
    · simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul]
      rw [ite_eq_right_iff.mpr (fun h1 : (-1 : ℤˣ) = 1 ↦ absurd h1 (by decide)),
        OrientedPlaquette.toChain_rev, map_neg, Complex.ofReal_neg]
      ring
  rwa [hzero] at hdiff
/-- Open-surface Wilson operator $\tilde{W}[D_{q+1}]$ of a $(q+1)$-form gauge field `M`
(equation (159)). -/
def openWilsonSurface {D L q : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (M : HypercubicCell D L (q + 1) → H) (D_surf : HypercubicCell D L (q + 1) → ℤ) : H :=
  wilsonSurface M D_surf
lemma openWilsonSurface_def {D L q : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (M : HypercubicCell D L (q + 1) → H) (D_surf : HypercubicCell D L (q + 1) → ℤ) :
    openWilsonSurface M D_surf = wilsonSurface M D_surf := by rfl
/-- Gauge transformation $\tilde{W}[D_{q+1}] \mapsto \tilde{W}[D_{q+1}] W_g[\partial D_{q+1}]$. -/
theorem openWilsonSurface_gaugeTransform {D L q : ℕ} [NeZero L] {H : Type*} [CommGroup H]
    (g : HypercubicCell D L q → H) (M : HypercubicCell D L (q + 1) → H)
    (D_surf : HypercubicCell D L (q + 1) → ℤ) : openWilsonSurface (gaugeTransform g M) D_surf =
      openWilsonSurface M D_surf * wilsonSurface g (bdry D_surf) := by
  simp only [openWilsonSurface_def, wilsonSurface_def, gaugeTransform_def g M, mul_zpow,
    prod_mul_distrib]
  congr 1; simp_rw [← prod_zpow, ← zpow_mul]; rw [prod_comm]; refine prod_congr rfl fun c₀ _ ↦ ?_
  rw [bdry_apply]
  induction (univ : Finset (Cell D L (q + 1))) using Finset.induction_on with
  | empty => simp
  | @insert c₁ s hc₁ ih => rw [prod_insert hc₁, sum_insert hc₁, zpow_add, ih, mul_comm (D_surf c₁)]
/-- Gauge invariance of $\tilde{W}[D_{q+1}] W[C_q]$ when $\partial D_{q+1} = C_q$. -/
theorem openWilsonSurface_mul_wilsonSurface_gaugeTransform {D L q : ℕ} [NeZero L] {H : Type*}
    [CommGroup H] (g : HypercubicCell D L q → H) (M : HypercubicCell D L (q + 1) → H)
    (U : HypercubicCell D L q → H) {D_surf : HypercubicCell D L (q + 1) → ℤ}
    {C : HypercubicCell D L q → ℤ} (hbdry : bdry D_surf = C) :
    openWilsonSurface (gaugeTransform g M) D_surf *
        wilsonSurface (globalShift (fun c₀ ↦ (g c₀)⁻¹) U) C =
      openWilsonSurface M D_surf * wilsonSurface U C := by
  rw [openWilsonSurface_gaugeTransform g M, hbdry, wilsonSurface_globalShift _ U,
    show wilsonSurface (fun c₀ ↦ (g c₀)⁻¹) C = (wilsonSurface g C)⁻¹ from by
      simp [wilsonSurface_def, prod_inv_distrib]]; group
/-- The $(q+1)$-cell chain $\pm L_{q+1}$ whose boundary equals the oriented $q$-plaquette `P`. -/
def orientedPlaquetteCellChain {D L q : ℕ} (P : OrientedPlaquette D L q) :
    HypercubicCell D L (q + 1) → ℤ := if P.2 then -Pi.single P.1 1 else Pi.single P.1 1
lemma orientedPlaquetteCellChain_def {D L q : ℕ} (P : OrientedPlaquette D L q) :
    orientedPlaquetteCellChain P = if P.2 then -Pi.single P.1 1 else Pi.single P.1 1 := by rfl
@[simp] lemma bdry_orientedPlaquetteCellChain {D L q : ℕ} [NeZero L] (P : OrientedPlaquette D L q) :
    bdry (orientedPlaquetteCellChain P) = P.toChain := by
  rcases P with ⟨c₁, b⟩; cases b <;> simp [orientedPlaquetteCellChain_def,
    OrientedPlaquette.toChain_false, OrientedPlaquette.toChain_true, plaquette_def]
/-- Gauged plaquette translation operator $\Pi_{\mathrm{P}_q}^{\mathrm{gauged}}$
(Appendix D, eq. (160)). -/
noncomputable def gaugedPlaquetteTrans {D L q : ℕ} [NeZero L]
    (M : HypercubicCell D L (q + 1) → Circle) (P : OrientedPlaquette D L q)
    (ψ : SelfAvoidingSurface D L q → ℂ) (C : SelfAvoidingSurface D L q) : ℂ :=
  if h : IsSelfAvoidingSurface (C.1 + P.toChain) then
    ((openWilsonSurface M (orientedPlaquetteCellChain P) : Circle) : ℂ) * ψ ⟨C.1 + P.toChain, h⟩
  else 0
lemma gaugedPlaquetteTrans_def {D L q : ℕ} [NeZero L] (M : HypercubicCell D L (q + 1) → Circle)
    (P : OrientedPlaquette D L q) : gaugedPlaquetteTrans M P = fun ψ C ↦
    if h : IsSelfAvoidingSurface (C.1 + P.toChain) then ((openWilsonSurface M
      (orientedPlaquetteCellChain P) : Circle) : ℂ) * ψ ⟨C.1 + P.toChain, h⟩ else 0 := by rfl
@[simp] lemma gaugedPlaquetteTrans_apply {D L q : ℕ} [NeZero L]
    (M : HypercubicCell D L (q + 1) → Circle) (P : OrientedPlaquette D L q)
    (ψ : SelfAvoidingSurface D L q → ℂ) (C : SelfAvoidingSurface D L q) :
    gaugedPlaquetteTrans M P ψ C = if h : IsSelfAvoidingSurface (C.1 + P.toChain) then
      ((openWilsonSurface M (orientedPlaquetteCellChain P) : Circle) : ℂ) *
        ψ ⟨C.1 + P.toChain, h⟩ else 0 := by rfl
/-- Gauged surface operator $\hat{H}_M$ on $\Gamma_q$ (Appendix D, equation (161)). -/
noncomputable def gaugedSurfaceOperator (D L q : ℕ) [NeZero L]
    (M : HypercubicCell D L (q + 1) → Circle) (ψ : SelfAvoidingSurface D L q → ℂ)
    (C : SelfAvoidingSurface D L q) : ℂ := ((2 * (D - q) * chainWeight C.1 : ℕ) : ℂ)⁻¹ *
  ∑ P : OrientedPlaquette D L q, if SharesLink C.1 P then gaugedPlaquetteTrans M P ψ C else 0
lemma gaugedSurfaceOperator_def (D L q : ℕ) [NeZero L] (M : HypercubicCell D L (q + 1) → Circle) :
    gaugedSurfaceOperator D L q M = fun ψ C ↦ ((2 * (D - q) * chainWeight C.1 : ℕ) : ℂ)⁻¹ *
      ∑ P : OrientedPlaquette D L q,
        if SharesLink C.1 P then gaugedPlaquetteTrans M P ψ C else 0 := by rfl
@[simp] lemma gaugedSurfaceOperator_apply (D L q : ℕ) [NeZero L]
    (M : HypercubicCell D L (q + 1) → Circle) (ψ : SelfAvoidingSurface D L q → ℂ)
    (C : SelfAvoidingSurface D L q) : gaugedSurfaceOperator D L q M ψ C =
    ((2 * (D - q) * chainWeight C.1 : ℕ) : ℂ)⁻¹ * ∑ P : OrientedPlaquette D L q,
      if SharesLink C.1 P then gaugedPlaquetteTrans M P ψ C else 0 := by rfl
/-- Gauged lattice Wilson action for $(q+1)$-form `M` coupled to $q$-links `U` (Appendix D). -/
noncomputable def gaugedWilsonAction {D L q : ℕ} [NeZero L] (β : ℝ)
    (M : HypercubicCell D L (q + 1) → Circle) (U : HypercubicCell D L q → Circle) : ℝ :=
  β * ∑ c₁ : HypercubicCell D L (q + 1),
    (1 - ((M c₁ * wilsonSurface U (plaquette c₁) : Circle) : ℂ).re)
lemma gaugedWilsonAction_def {D L q : ℕ} [NeZero L] (β : ℝ)
    (M : HypercubicCell D L (q + 1) → Circle) (U : HypercubicCell D L q → Circle) :
    gaugedWilsonAction β M U = β * ∑ c₁ : HypercubicCell D L (q + 1),
      (1 - ((M c₁ * wilsonSurface U (plaquette c₁) : Circle) : ℂ).re) := by rfl
/-- Exact quadratic surface representation of the gauged Wilson action (Appendix D, eq. (161)). -/
theorem gaugedWilsonAction_eq_quadratic {D L q : ℕ} [NeZero L]
    {w : SelfAvoidingSurface D L q → ℂ} (hw : IsNormalizedWeight D L q w) (β : ℝ)
    (M : HypercubicCell D L (q + 1) → Circle) (U : HypercubicCell D L q → Circle) :
    (gaugedWilsonAction β M U : ℂ) = (β : ℂ) * (Fintype.card (HypercubicCell D L (q + 1)) : ℂ) -
      ((β : ℂ) / 2) * ∑ C : SelfAvoidingSurface D L q,
        w C * star ((wilsonSurface U C.1 : Circle) : ℂ) * gaugedSurfaceOperator D L q M
          (fun C' ↦ star (w C') * ((wilsonSurface U C'.1 : Circle) : ℂ)) C := by
  let fac P := ((openWilsonSurface M (orientedPlaquetteCellChain P) : Circle) : ℂ)
  have h := weightedSurfaceQuad_eq hw fac U
  have hq : (∑ C : SAS D L q, w C * star ((wilsonSurface U C.1 : Circle) : ℂ) *
      gaugedSurfaceOperator D L q M (fun C' ↦ star (w C') *
        ((wilsonSurface U C'.1 : Circle) : ℂ)) C) = ∑ c₁ : Cell D L (q + 1),
        (2 : ℂ) * (((M c₁ * wilsonSurface U (plaquette c₁) : Circle) : ℂ).re : ℂ) := by
    simp_rw [gaugedSurfaceOperator_apply]
    rw [← h.symm.trans (sum_congr rfl fun C _ ↦ congrArg _ (congrArg _ (sum_congr rfl fun P _ ↦ by
      by_cases hsh : SharesLink C.1 P
      · simp only [hsh, ↓reduceIte, gaugedPlaquetteTrans_apply, plaquetteTrans_apply]
        split_ifs <;> simp [fac]
      · simp [hsh]))), Fintype.sum_prod_type]
    refine sum_congr rfl fun c₁ _ ↦ ?_; rw [Fintype.sum_bool]
    have hf : openWilsonSurface M (Pi.single c₁ 1) = M c₁ := by
      rw [openWilsonSurface_def, wilsonSurface_def, prod_eq_single c₁
        (fun c _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (fun hn ↦ absurd (mem_univ _) hn)]
      simp
    have h0 : openWilsonSurface M (orientedPlaquetteCellChain (c₁, false)) = M c₁ := by
      simpa [orientedPlaquetteCellChain_def] using hf
    have h1 : openWilsonSurface M (orientedPlaquetteCellChain (c₁, true)) = (M c₁)⁻¹ := by
      simp only [orientedPlaquetteCellChain_def, ↓reduceIte, openWilsonSurface_def,
        wilsonSurface_neg]; exact congrArg Inv.inv hf
    simp only [fac, h0, h1, OrientedPlaquette.toChain_false, OrientedPlaquette.toChain_true,
      wilsonSurface_neg, ← Circle.coe_mul, Circle.coe_inv_eq_conj, add_comm]
    rw [← (starRingEnd ℂ).map_mul, ← Circle.coe_mul, Complex.add_conj]; push_cast; ring
  rw [gaugedWilsonAction_def, hq]; push_cast
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum]; ring
/-- Invariance of `gaugedWilsonAction` under $q$-form gauge transformations. -/
theorem gaugedWilsonAction_gaugeInvariant {D L q : ℕ} [NeZero L] (β : ℝ)
    (g : HypercubicCell D L q → Circle) (M : HypercubicCell D L (q + 1) → Circle)
    (U : HypercubicCell D L q → Circle) :
    gaugedWilsonAction β (gaugeTransform g M) (globalShift (fun c₀ ↦ (g c₀)⁻¹) U) =
      gaugedWilsonAction β M U := by
  rw [gaugedWilsonAction_def, gaugedWilsonAction_def]; congr 1; refine sum_congr rfl fun c₁ _ ↦ ?_
  rw [show gaugeTransform g M c₁ * wilsonSurface (globalShift (fun c₀ ↦ (g c₀)⁻¹) U) (plaquette c₁)
      = M c₁ * wilsonSurface U (plaquette c₁) from by
    rw [gaugeTransform_def, wilsonSurface_globalShift,
      show wilsonSurface (fun c₀ ↦ (g c₀)⁻¹) (plaquette c₁) = (∏ c₀ : Cell D L q,
        g c₀ ^ inc c₁ c₀)⁻¹ from by simp [wilsonSurface_def, plaquette_apply, prod_inv_distrib]]
    group]
/-- Gauge invariance of `gaugedWilsonAction` under `r`-form gauge transformations `U ↦ g₀·U`. -/
theorem gaugedWilsonAction_gaugeTransform_matter {D L r : ℕ} [NeZero L] (β : ℝ)
    (M : HypercubicCell D L (r + 2) → Circle) (g₀ : HypercubicCell D L r → Circle)
    (U : HypercubicCell D L (r + 1) → Circle) :
    gaugedWilsonAction β M (gaugeTransform g₀ U) = gaugedWilsonAction β M U := by
  simp only [gaugedWilsonAction_def β M, wilsonSurface_gaugeTransform_plaquette g₀ U]
/-- Covariant discrete area derivative with open-surface transporter (Appendix D, eq. (165)). -/
noncomputable def covariantDiscreteAreaDeriv {D L q : ℕ} [NeZero L] (a : ℝ)
    (M : HypercubicCell D L (q + 1) → Circle) (ψ : (HypercubicCell D L q → ℤ) → ℂ)
    (C : HypercubicCell D L q → ℤ) (x : Fin D → ZMod L) (μ : Fin (q + 1) → Fin D)
    (hμ : Function.Injective μ) : ℂ := (((openWilsonSurface M (orientedPlaquetteCellChain
  (orderedPlaquette x μ hμ)) : Circle) : ℂ) * ψ (C + (orderedPlaquette x μ hμ).toChain) -
  ψ C) / ((a : ℂ) ^ (q + 1))
lemma covariantDiscreteAreaDeriv_def {D L q : ℕ} [NeZero L] (a : ℝ)
    (M : HypercubicCell D L (q + 1) → Circle) (ψ : (HypercubicCell D L q → ℤ) → ℂ)
    (C : HypercubicCell D L q → ℤ) (x : Fin D → ZMod L) (μ : Fin (q + 1) → Fin D)
    (hμ : Function.Injective μ) : covariantDiscreteAreaDeriv a M ψ C x μ hμ =
    (((openWilsonSurface M (orientedPlaquetteCellChain (orderedPlaquette x μ hμ)) : Circle) : ℂ) *
      ψ (C + (orderedPlaquette x μ hμ).toChain) - ψ C) / ((a : ℂ) ^ (q + 1)) := by rfl
/-- Gauge covariance of `covariantDiscreteAreaDeriv` under $q$-form shifts
(Appendix D, eq. (165)). -/
theorem covariantDiscreteAreaDeriv_gaugeCovariant {D L q : ℕ} [NeZero L] (a : ℝ)
    (g : HypercubicCell D L q → Circle) (M : HypercubicCell D L (q + 1) → Circle)
    (ψ : (HypercubicCell D L q → ℤ) → ℂ) (C : HypercubicCell D L q → ℤ)
    (x : Fin D → ZMod L) (μ : Fin (q + 1) → Fin D) (hμ : Function.Injective μ) :
    covariantDiscreteAreaDeriv a (gaugeTransform (fun c₀ ↦ (g c₀)⁻¹) M) (fun C' ↦
        ((wilsonSurface g C' : Circle) : ℂ) * ψ C') C x μ hμ =
      ((wilsonSurface g C : Circle) : ℂ) * covariantDiscreteAreaDeriv a M ψ C x μ hμ := by
  set P := orderedPlaquette x μ hμ
  rw [covariantDiscreteAreaDeriv_def, covariantDiscreteAreaDeriv_def,
    openWilsonSurface_gaugeTransform, bdry_orientedPlaquetteCellChain,
    show wilsonSurface (fun c₀ ↦ (g c₀)⁻¹) P.toChain = (wilsonSurface g P.toChain)⁻¹ from by
      simp [wilsonSurface_def, prod_inv_distrib], wilsonSurface_add, Circle.coe_mul, Circle.coe_mul]
  have hcancel : (((wilsonSurface g P.toChain)⁻¹ : Circle) : ℂ) *
      ((wilsonSurface g P.toChain : Circle) : ℂ) = 1 := by
    rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  let wM := ((openWilsonSurface M (orientedPlaquetteCellChain P) : Circle) : ℂ)
  let gP := ((wilsonSurface g P.toChain : Circle) : ℂ)
  let gPi := (((wilsonSurface g P.toChain)⁻¹ : Circle) : ℂ)
  let gC := ((wilsonSurface g C : Circle) : ℂ)
  calc (wM * gPi * (gC * gP * ψ (C + P.toChain)) - gC * ψ C) / ((a : ℂ) ^ (q + 1))
      = gC * (wM * ψ (C + P.toChain) * (gPi * gP) - ψ C) / ((a : ℂ) ^ (q + 1)) := by ring
    _ = _ := by rw [hcancel, mul_one]; ring
end AreaDerivativeAndAppendixD

-- Suppress `defsWithUnderscore` triggered by the underscore in `Papers.arxiv_2507_06555`.
attribute [nolint defsWithUnderscore]
  instDecidableIsClosedChain instDecidableIsNonBranching
  instDecidableIsSelfAvoidingSurface SelfAvoidingSurface instFintypeSelfAvoidingSurface
  plaquetteTrans surfaceOperator IsNormalizedWeight surfaceOperatorMatrix
  surfaceSymMatrix surfaceWeightedInner IsSelfAvoidingAdj symAdjSurfaceOperator
  hsDualPotential u1DualPotential surfaceGlobalShift surfaceDelta orderedPlaquetteSign
  orderedPlaquette discreteAreaDeriv openWilsonSurface orientedPlaquetteCellChain
  gaugedPlaquetteTrans gaugedSurfaceOperator gaugedWilsonAction
  covariantDiscreteAreaDeriv

end Papers.arxiv_2507_06555
