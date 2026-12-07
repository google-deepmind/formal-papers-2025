module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guram Bezhanishvili and Mashiath Khan, "Finite axiomatization of GL x S5 and Grz x S5",
arXiv:2512.09381 (v4), https://arxiv.org/abs/2512.09381v4. Original paper copyright (c) 2025
Guram Bezhanishvili and Mashiath Khan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2512_09381.Syntax
public import Papers.arxiv_2512_09381.Frames
public import Papers.arxiv_2512_09381.Semantics
public import Papers.arxiv_2512_09381.LocalTabularity
public import Mathlib.Computability.RE

import Papers.arxiv_2512_09381.SelectiveFiltration
import Papers.arxiv_2512_09381.SelectiveFiltrationGL

/-!
# Finite Model Property and Computable Decidability (`arXiv:2512.09381`)

Finite model property (Theorems 5.1 `\label{MGrzB_fmp}` and 5.2 `\label{fmp}`), finite-depth
intersections, and genuine computable + primitive-recursive decidability (Theorem 5.4
`\label{decidable}`) for $\mathbf{MGrzB}$, $\mathbf{M}^+\mathbf{GrzB}$, and $\mathbf{MGLB}$.

## Main declarations

- `HasFMP`, `hasFMP_def`, `hasFMP_iff`, `hasFMP_of_zero`, `hasFMP_iff_zero`: universe-polymorphic
  finite model property predicate for normal monadic modal logics.
- `exists_finite_countermodel_mgrzb`, `exists_finite_countermodel_mplusgrzb`,
  `exists_finite_countermodel_mglb`: bounded-size finite countermodels via selective filtration and
  uniform finite p-morphic images.
- `hasFMP_mgrzb`, `hasFMP_mplusgrzb`, `hasFMP_mglb`,
  `derives_mgrzb_iff_forall_finite_isMGrzBFrame`,
  `derives_mplusgrzb_iff_forall_finite_isMPlusGrzBFrame`,
  `derives_mglb_iff_forall_finite_isMGLBFrame`: Theorems 5.1 and 5.2.
- `normalLogic_mgrzb_eq_iInter_depth`, `normalLogic_mplusgrzb_eq_iInter_depth`,
  `normalLogic_mglb_eq_iInter_depth`: intersection characterizations via finite-depth extensions.
- `isFinEquiv`, `mkFinTwoFrame`, `evalFin`, `evalFin_eq_true_iff`, `isFinLeftComm`,
  `isFinRightComm`, `isFinClean`, `isFinMGrzB`, `isFinMPlusGrzB`, `isFinMGLB`: computable finite
  frame predicates and Boolean satisfaction evaluator on `Fin m`.
- `decideMGrzB`, `decideMPlusGrzB`, `decideMGLB`, `decideMGrzB_eq_true_iff`,
  `decideMPlusGrzB_eq_true_iff`, `decideMGLB_eq_true_iff`, `decidablePred_mgrzb`,
  `decidablePred_mplusgrzb`, `decidablePred_mglb`: genuinely computable decision procedures and
  `DecidablePred` instances for Theorem 5.4.
- `encodeFormula`, `decodeFormula`, `instEncodableFormulaNat`, `instPrimcodableFormulaNat`,
  `primrec_decideMGrzB`, `primrec_decideMPlusGrzB`, `primrec_decideMGLB`,
  `computable_decideMGrzB`, `computable_decideMPlusGrzB`, `computable_decideMGLB`,
  `primrecPred_derives_mgrzb`, `primrecPred_derives_mplusgrzb`, `primrecPred_derives_mglb`,
  `computablePred_derives_mgrzb`, `computablePred_derives_mplusgrzb`,
  `computablePred_derives_mglb`: formal primitive recursiveness and computability of all three
  logics.

## Source correspondence

Corresponds to `Product_Logics/Product_Logics.tex`
(`arXiv:2512.09381v4`), Section 5 (`\label{sec5}`, lines 2049–2140):

- Theorem 5.1 (`\label{MGrzB_fmp}`, lines 2073–2090): `exists_finite_countermodel_mgrzb`,
  `hasFMP_mgrzb`, `normalLogic_mgrzb_eq_iInter_depth`.
- Theorem 5.2 (`\label{fmp}`, lines 2098–2104): `exists_finite_countermodel_mplusgrzb`,
  `exists_finite_countermodel_mglb`, `hasFMP_mplusgrzb`, `hasFMP_mglb`,
  `normalLogic_mplusgrzb_eq_iInter_depth`, `normalLogic_mglb_eq_iInter_depth`.
- Theorem 5.4 (`\label{decidable}`, lines 2131–2139): `decideMGrzB`, `decideMPlusGrzB`,
  `decideMGLB`, `decidablePred_mgrzb`, `decidablePred_mplusgrzb`, `decidablePred_mglb`,
  `computable_decideMGrzB`, `computable_decideMPlusGrzB`, `computable_decideMGLB`,
  `computablePred_derives_mgrzb`, `computablePred_derives_mplusgrzb`,
  `computablePred_derives_mglb`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2512_09381

universe u

/-! ### Part 1: Finite Model Property (Theorems 5.1 and 5.2) -/

section FiniteModelProperty

/-- A normal monadic modal logic `A` has the finite model property (fmp) in universe `u` if every
non-theorem of `A` is refuted on a finite 2-frame in `Type u` validating `A`. -/
@[expose] def HasFMP (A : Set (Formula ℕ)) : Prop :=
  ∀ φ : Formula ℕ, ¬ Derives A φ →
    ∃ G : TwoFrame.{u}, Finite G.World ∧ G.Validates A ∧ ¬ φ.ValidOnFrame G

/-- Definitional expansion of `HasFMP`. -/
lemma hasFMP_def (A : Set (Formula ℕ)) :
    HasFMP.{u} A =
      ∀ φ : Formula ℕ, ¬ Derives A φ →
        ∃ G : TwoFrame.{u}, Finite G.World ∧ G.Validates A ∧ ¬ φ.ValidOnFrame G := rfl

/-- Unfolding characterization of `HasFMP`. -/
theorem hasFMP_iff {A : Set (Formula ℕ)} :
    HasFMP.{u} A ↔
      ∀ φ : Formula ℕ, ¬ Derives A φ →
        ∃ G : TwoFrame.{u}, Finite G.World ∧ G.Validates A ∧ ¬ φ.ValidOnFrame G := Iff.rfl

/-- Lifting `HasFMP.{0}` to any universe `u` via `TwoFrame.ulift`. -/
theorem hasFMP_of_zero {A : Set (Formula ℕ)} (h : HasFMP.{0} A) : HasFMP.{u} A := by
  intro φ hφ
  obtain ⟨G, hfin, hval, href⟩ := h φ hφ
  refine ⟨G.ulift.{0, u}, Finite.of_equiv G.World Equiv.ulift.symm,
    (G.validates_ulift_iff A).mpr hval, fun hU ↦ href ((G.validOnFrame_ulift_iff φ).mp hU)⟩

/-- Universe invariance of `HasFMP`: `HasFMP.{u} A` holds iff `HasFMP.{0} A` holds. -/
theorem hasFMP_iff_zero {A : Set (Formula ℕ)} : HasFMP.{u} A ↔ HasFMP.{0} A := by
  refine ⟨fun h φ hφ ↦ ?_, hasFMP_of_zero⟩
  obtain ⟨G, hfin, hval, href⟩ := h φ hφ
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin G.World
  let G₀ : TwoFrame.{0} :=
    { World := Fin n
      R := fun a b ↦ G.R (e.symm a) (e.symm b)
      E := fun a b ↦ G.E (e.symm a) (e.symm b)
      equiv_E := ⟨fun a ↦ G.E_refl _, fun hab ↦ G.E_symm hab, fun hab hbc ↦ G.E_trans hab hbc⟩ }
  have hpm : G.IsPMorphism G₀ e := by
    rw [TwoFrame.isPMorphism_iff]
    refine ⟨fun _ _ hab ↦ by simpa [G₀] using hab,
      fun _ b' hb' ↦ ⟨e.symm b', by simpa [G₀] using hb', e.apply_symm_apply b'⟩,
      fun _ _ hab ↦ by simpa [G₀] using hab,
      fun _ b' hb' ↦ ⟨e.symm b', by simpa [G₀] using hb', e.apply_symm_apply b'⟩⟩
  have hpmInv : G₀.IsPMorphism G e.symm := by
    rw [TwoFrame.isPMorphism_iff]
    refine ⟨fun _ _ hab ↦ hab,
      fun _ b' hb' ↦ ⟨e b', by simpa [G₀] using hb', e.symm_apply_apply b'⟩,
      fun _ _ hab ↦ hab,
      fun _ b' hb' ↦ ⟨e b', by simpa [G₀] using hb', e.symm_apply_apply b'⟩⟩
  exact ⟨G₀, inferInstance, hpm.validates_of_surjective e.surjective hval,
    fun hvalid ↦ href (hpmInv.validOnFrame_of_surjective e.symm.surjective hvalid)⟩

private lemma not_validOnFrame_of_pMorphism_refute {F : TwoFrame.{u}} {G : TwoFrame.{0}}
    {v : ℕ → Set F.World} {vG : ℕ → Set G.World} {f : F.World → G.World}
    (hf : F.IsPMorphism G f) {φ : Formula ℕ}
    (hv : ∀ p ∈ φ.vars, ∀ x : F.World, x ∈ v p ↔ f x ∈ vG p)
    {x : F.World} (hx : ¬ φ.Satisfies F v x) : ¬ φ.ValidOnFrame G := fun hval ↦
  hx ((Formula.satisfies_congr_vars F (fun p hp ↦ Set.ext fun w ↦ hv p hp w) x).mpr
    ((hf.satisfies_iff vG x φ).mpr (hval vG (f x))))

/-- Bounded-size finite countermodel for any non-theorem of $\mathbf{MGrzB}$ via selective
filtration (`sfFrame`) and the uniform finite p-morphic image theorem. -/
theorem exists_finite_countermodel_mgrzb {φ : Formula ℕ} (hφ : ¬ Derives MGrzBAxioms φ) :
    ∃ (G : TwoFrame.{0}) (_ : Fintype G.World),
      Fintype.card G.World ≤ finiteDepthBound (2 ^ (2 * φ.subformulas.card + 1)) φ.vars.card ∧
      G.IsMGrzBFrame ∧ ¬ φ.ValidOnFrame G := by
  have hFD := sfFrame_isMGrzBFrame_depthLe MGrzBAxioms Set.Subset.rfl φ hφ
  have href := sfFrame_not_validOnFrame MGrzBAxioms Set.Subset.rfl φ hφ
  rw [Formula.validOnFrame_iff] at href; push Not at href
  obtain ⟨v, x, hx⟩ := href
  obtain ⟨G, hfin, vG, f, hcard, hpm, _, hval, hMGrzG, _, hRC, _⟩ :=
    exists_finite_pMorphism_mgrz_depthLe _ hFD.1.isMGrzFrame hFD.2 φ.vars v
  exact ⟨G, hfin, hcard, ⟨⟨hMGrzG.1, hRC hFD.1.1.2⟩, hMGrzG.2⟩,
    not_validOnFrame_of_pMorphism_refute hpm hval hx⟩

/-- Bounded-size finite countermodel for any non-theorem of $\mathbf{M}^+\mathbf{GrzB}$ via
selective filtration (`sfFrame`) and the uniform finite p-morphic image theorem. -/
theorem exists_finite_countermodel_mplusgrzb {φ : Formula ℕ}
    (hφ : ¬ Derives MPlusGrzBAxioms φ) :
    ∃ (G : TwoFrame.{0}) (_ : Fintype G.World),
      Fintype.card G.World ≤ finiteDepthBound (2 ^ (φ.subformulas.card + 1)) φ.vars.card ∧
      G.IsMPlusGrzBFrame ∧ ¬ φ.ValidOnFrame G := by
  have hFD := sfFrame_isMPlusGrzBFrame_depthLe MPlusGrzBAxioms mgrzbAxioms_subset_mplusgrzb
    Set.Subset.rfl φ hφ
  have href := sfFrame_not_validOnFrame MPlusGrzBAxioms mgrzbAxioms_subset_mplusgrzb φ hφ
  rw [Formula.validOnFrame_iff] at href; push Not at href
  obtain ⟨v, x, hx⟩ := href
  obtain ⟨G, hfin, vG, f, hcard, hpm, _, hval, hMGrzG, _, hRC, hClean⟩ :=
    exists_finite_pMorphism_mgrz_depthLe _ hFD.1.1.isMGrzFrame hFD.2 φ.vars v
  exact ⟨G, hfin, hcard, ⟨⟨⟨hMGrzG.1, hRC hFD.1.1.1.2⟩, hMGrzG.2⟩, hClean hFD.1.2⟩,
    not_validOnFrame_of_pMorphism_refute hpm hval hx⟩

/-- Bounded-size finite countermodel for any non-theorem of $\mathbf{MGLB}$ via irreflexive
selective filtration (`sfGLFrame`) and the uniform finite p-morphic image theorem. -/
theorem exists_finite_countermodel_mglb {φ : Formula ℕ} (hφ : ¬ Derives MGLBAxioms φ) :
    ∃ (G : TwoFrame.{0}) (_ : Fintype G.World),
      Fintype.card G.World ≤ finiteDepthBound (2 ^ (φ.subformulas.card + 1)) φ.vars.card ∧
      G.IsMGLBFrame ∧ ¬ φ.ValidOnFrame G := by
  have hFD := sfGLFrame_isMGLBFrame_depthLe MGLBAxioms Set.Subset.rfl φ hφ
  have href := sfGLFrame_not_validOnFrame MGLBAxioms Set.Subset.rfl φ hφ
  rw [Formula.validOnFrame_iff] at href; push Not at href
  obtain ⟨v, x, hx⟩ := href
  obtain ⟨G, hfin, vG, f, hcard, hpm, _, hval, hMGLG, _, hRC⟩ :=
    exists_finite_pMorphism_mgl_depthLe _ hFD.1.isMGLFrame hFD.2 φ.vars v
  exact ⟨G, hfin, hcard, ⟨⟨hMGLG.1, hRC hFD.1.1.2⟩, hMGLG.2⟩,
    not_validOnFrame_of_pMorphism_refute hpm hval hx⟩

/-- Theorem 5.1: $\mathbf{MGrzB}$ has the finite model property in every
universe `u`. -/
theorem hasFMP_mgrzb : HasFMP.{u} MGrzBAxioms :=
  hasFMP_of_zero fun _ hφ ↦ by
    obtain ⟨G, _, _, hG, href⟩ := exists_finite_countermodel_mgrzb hφ
    exact ⟨G, inferInstance,
      TwoFrame.validates_normalLogic_iff.mp ((validates_mgrzb_iff G).mpr hG), href⟩

/-- Theorem 5.2 (`\label{fmp}`, part 1): $\mathbf{M}^+\mathbf{GrzB}$ has the finite model property
in every universe `u`. -/
theorem hasFMP_mplusgrzb : HasFMP.{u} MPlusGrzBAxioms :=
  hasFMP_of_zero fun _ hφ ↦ by
    obtain ⟨G, _, _, hG, href⟩ := exists_finite_countermodel_mplusgrzb hφ
    exact ⟨G, inferInstance,
      TwoFrame.validates_normalLogic_iff.mp ((validates_mplusgrzb_iff G).mpr hG), href⟩

/-- Theorem 5.2 (`\label{fmp}`, part 2): $\mathbf{MGLB}$ has the finite model property in every
universe `u`. -/
theorem hasFMP_mglb : HasFMP.{u} MGLBAxioms :=
  hasFMP_of_zero fun _ hφ ↦ by
    obtain ⟨G, _, _, hG, href⟩ := exists_finite_countermodel_mglb hφ
    exact ⟨G, inferInstance,
      TwoFrame.validates_normalLogic_iff.mp ((validates_mglb_iff G).mpr hG), href⟩

/-- Frame-class characterization of Theorem 5.1: $\varphi \in \mathbf{MGrzB}$ iff $\varphi$ is
valid on all finite $\mathbf{MGrzB}$-frames in universe `u`. -/
theorem derives_mgrzb_iff_forall_finite_isMGrzBFrame (φ : Formula ℕ) :
    Derives MGrzBAxioms φ ↔
      ∀ G : TwoFrame.{u}, Finite G.World → G.IsMGrzBFrame → φ.ValidOnFrame G := by
  refine ⟨fun hd G _ hG ↦ hd.validOnFrame
      (TwoFrame.validates_normalLogic_iff.mp ((validates_mgrzb_iff G).mpr hG)), fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨G, hfin, hval, href⟩ := hasFMP_mgrzb.{u} φ hnot
  exact href (h G hfin ((validates_mgrzb_iff G).mp (TwoFrame.validates_normalLogic_iff.mpr hval)))

/-- Frame-class characterization of Theorem 5.2 (part 1): $\varphi \in \mathbf{M}^+\mathbf{GrzB}$
iff $\varphi$ is valid on all finite $\mathbf{M}^+\mathbf{GrzB}$-frames in universe `u`. -/
theorem derives_mplusgrzb_iff_forall_finite_isMPlusGrzBFrame (φ : Formula ℕ) :
    Derives MPlusGrzBAxioms φ ↔
      ∀ G : TwoFrame.{u}, Finite G.World → G.IsMPlusGrzBFrame → φ.ValidOnFrame G := by
  refine ⟨fun hd G _ hG ↦ hd.validOnFrame
      (TwoFrame.validates_normalLogic_iff.mp ((validates_mplusgrzb_iff G).mpr hG)), fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨G, hfin, hval, href⟩ := hasFMP_mplusgrzb.{u} φ hnot
  exact href
    (h G hfin ((validates_mplusgrzb_iff G).mp (TwoFrame.validates_normalLogic_iff.mpr hval)))

/-- Frame-class characterization of Theorem 5.2 (part 2): $\varphi \in \mathbf{MGLB}$ iff
$\varphi$ is valid on all finite $\mathbf{MGLB}$-frames in universe `u`. -/
theorem derives_mglb_iff_forall_finite_isMGLBFrame (φ : Formula ℕ) :
    Derives MGLBAxioms φ ↔
      ∀ G : TwoFrame.{u}, Finite G.World → G.IsMGLBFrame → φ.ValidOnFrame G := by
  refine ⟨fun hd G _ hG ↦ hd.validOnFrame
      (TwoFrame.validates_normalLogic_iff.mp ((validates_mglb_iff G).mpr hG)), fun h ↦ ?_⟩
  by_contra hnot
  obtain ⟨G, hfin, hval, href⟩ := hasFMP_mglb.{u} φ hnot
  exact href (h G hfin ((validates_mglb_iff G).mp (TwoFrame.validates_normalLogic_iff.mpr hval)))

private lemma normalLogic_eq_iInter_depth_of_bounded {A : Set (Formula ℕ)}
    (hbound : ∀ φ : Formula ℕ, ¬ Derives A φ →
      ∃ (F : TwoFrame.{0}) (n : ℕ), 1 ≤ n ∧ F.Validates A ∧ F.DepthLe n ∧ ¬ φ.ValidOnFrame F) :
    NormalLogic A = ⋂ n : {n : ℕ // 1 ≤ n}, NormalLogic (withDepth A n.1) := by
  ext φ
  simp only [Set.mem_iInter, mem_normalLogic_iff]
  refine ⟨fun hd n ↦ hd.mono (by rw [withDepth_def]; exact Set.subset_union_left), fun hall ↦ ?_⟩
  by_contra hnot
  obtain ⟨F, n, hn, hValA, hD, href⟩ := hbound φ hnot
  have hValDn : F.Validates (withDepth A n) := fun ψ hψ ↦ by
    rw [withDepth_def] at hψ
    exact hψ.elim (hValA ψ) fun hEq ↦ hEq ▸ (validOnFrame_bd_iff F n).mpr hD
  exact href ((hall ⟨n, hn⟩).validOnFrame hValDn)

/-- $\mathbf{MGrzB}$ equals the intersection of its finite-depth extensions $\mathbf{MGrzB}[n]$
for $n \ge 1$. -/
theorem normalLogic_mgrzb_eq_iInter_depth :
    NormalLogic MGrzBAxioms =
      ⋂ n : {n : ℕ // 1 ≤ n}, NormalLogic (withDepth MGrzBAxioms n.1) :=
  normalLogic_eq_iInter_depth_of_bounded fun φ hφ ↦ by
    have hFD := sfFrame_isMGrzBFrame_depthLe MGrzBAxioms Set.Subset.rfl φ hφ
    exact ⟨_, 2 ^ (2 * φ.subformulas.card + 1), Nat.one_le_two_pow,
      TwoFrame.validates_normalLogic_iff.mp ((validates_mgrzb_iff _).mpr hFD.1),
      hFD.2, sfFrame_not_validOnFrame MGrzBAxioms Set.Subset.rfl φ hφ⟩

/-- $\mathbf{M}^+\mathbf{GrzB}$ equals the intersection of its finite-depth extensions
$\mathbf{M}^+\mathbf{GrzB}[n]$ for $n \ge 1$. -/
theorem normalLogic_mplusgrzb_eq_iInter_depth :
    NormalLogic MPlusGrzBAxioms =
      ⋂ n : {n : ℕ // 1 ≤ n}, NormalLogic (withDepth MPlusGrzBAxioms n.1) :=
  normalLogic_eq_iInter_depth_of_bounded fun φ hφ ↦ by
    have hFD := sfFrame_isMPlusGrzBFrame_depthLe MPlusGrzBAxioms mgrzbAxioms_subset_mplusgrzb
      Set.Subset.rfl φ hφ
    exact ⟨_, 2 ^ (φ.subformulas.card + 1), Nat.one_le_two_pow,
      TwoFrame.validates_normalLogic_iff.mp ((validates_mplusgrzb_iff _).mpr hFD.1),
      hFD.2, sfFrame_not_validOnFrame MPlusGrzBAxioms mgrzbAxioms_subset_mplusgrzb φ hφ⟩

/-- $\mathbf{MGLB}$ equals the intersection of its finite-depth extensions $\mathbf{MGLB}[n]$
for $n \ge 1$. -/
theorem normalLogic_mglb_eq_iInter_depth :
    NormalLogic MGLBAxioms =
      ⋂ n : {n : ℕ // 1 ≤ n}, NormalLogic (withDepth MGLBAxioms n.1) :=
  normalLogic_eq_iInter_depth_of_bounded fun φ hφ ↦ by
    have hFD := sfGLFrame_isMGLBFrame_depthLe MGLBAxioms Set.Subset.rfl φ hφ
    exact ⟨_, 2 ^ (φ.subformulas.card + 1), Nat.one_le_two_pow,
      TwoFrame.validates_normalLogic_iff.mp ((validates_mglb_iff _).mpr hFD.1),
      hFD.2, sfGLFrame_not_validOnFrame MGLBAxioms Set.Subset.rfl φ hφ⟩

end FiniteModelProperty

/-! ### Part 2: Computable Finite-Frame Semantics and Predicates -/

section FiniteFrameSemantics

private lemma bool_not_or_iff (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp

private lemma bool_not_and_or_iff (a b c : Bool) :
    (!(a && b) || c) = true ↔ (a = true → b = true → c = true) := by
  cases a <;> cases b <;> cases c <;> simp

/-- Computable Boolean check that `E : Fin m → Fin m → Bool` is an equivalence relation. -/
def isFinEquiv {m : ℕ} (E : Fin m → Fin m → Bool) : Bool :=
  (List.finRange m).all (fun a ↦ E a a) &&
  (List.finRange m).all (fun a ↦ (List.finRange m).all fun b ↦ !E a b || E b a) &&
  (List.finRange m).all (fun a ↦ (List.finRange m).all fun b ↦
    (List.finRange m).all fun c ↦ !(E a b && E b c) || E a c)

/-- `isFinEquiv E = true` iff `fun a b ↦ E a b = true` is an equivalence relation. -/
theorem isFinEquiv_eq_true_iff {m : ℕ} (E : Fin m → Fin m → Bool) :
    isFinEquiv E = true ↔ Equivalence (fun a b : Fin m ↦ E a b = true) := by
  simp only [isFinEquiv, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    bool_not_or_iff]
  exact ⟨fun ⟨⟨hr, hs⟩, ht⟩ ↦ ⟨hr, fun h ↦ hs _ _ h, fun h1 h2 ↦ ht _ _ _ ⟨h1, h2⟩⟩,
    fun h ↦ ⟨⟨h.refl, fun _ _ hab ↦ h.symm hab⟩, fun _ _ _ ⟨hab, hbc⟩ ↦ h.trans hab hbc⟩⟩

/-- Construct a `TwoFrame.{0}` on `Fin m` from Boolean relations `R, E` with `isFinEquiv E = true`.
-/
@[expose] def mkFinTwoFrame {m : ℕ} (R E : Fin m → Fin m → Bool) (hE : isFinEquiv E = true) :
    TwoFrame.{0} where
  World := Fin m
  R a b := R a b = true
  E a b := E a b = true
  equiv_E := (isFinEquiv_eq_true_iff E).mp hE

/-- Computable Boolean satisfaction evaluator on a finite frame `(Fin m, R, E)` with valuation `v`.
-/
def evalFin {m : ℕ} (R E : Fin m → Fin m → Bool) (v : ℕ → Fin m → Bool) :
    Fin m → Formula ℕ → Bool
  | x, .var p => v p x
  | _, .bot => false
  | x, .imp φ ψ => !evalFin R E v x φ || evalFin R E v x ψ
  | x, .box φ => (List.finRange m).all fun y ↦ !R x y || evalFin R E v y φ
  | x, .all φ => (List.finRange m).all fun y ↦ !E x y || evalFin R E v y φ

/-- Exact correspondence between computable `evalFin` and Kripke satisfaction `Formula.Satisfies`.
-/
theorem evalFin_eq_true_iff {m : ℕ} (R E : Fin m → Fin m → Bool) (hE : isFinEquiv E = true)
    (v : ℕ → Fin m → Bool) (x : Fin m) (φ : Formula ℕ) :
    evalFin R E v x φ = true ↔
      φ.Satisfies (mkFinTwoFrame R E hE) (fun p ↦ {w | v p w = true}) x := by
  let F := mkFinTwoFrame R E hE
  let vf : ℕ → Set F.World := fun p ↦ {w : Fin m | v p w = true}
  suffices ∀ (ψ : Formula ℕ) (w : F.World), evalFin R E v w ψ = true ↔ ψ.Satisfies F vf w from
    this φ x
  intro ψ
  induction ψ with
  | var _ => intro w; rw [Formula.satisfies_var]; rfl
  | bot => intro w; simp only [evalFin, Formula.satisfies_bot, Bool.false_eq_true]
  | imp _ _ ih₁ ih₂ =>
    intro w; simp only [evalFin, Formula.satisfies_imp, bool_not_or_iff, ih₁ w, ih₂ w]
  | box _ ih =>
    intro w
    dsimp only [evalFin]
    rw [Formula.satisfies_box]
    simp only [List.all_eq_true, List.mem_finRange, true_implies, bool_not_or_iff]
    exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ ih y
  | all _ ih =>
    intro w
    dsimp only [evalFin]
    rw [Formula.satisfies_all]
    simp only [List.all_eq_true, List.mem_finRange, true_implies, bool_not_or_iff]
    exact forall_congr' fun y ↦ imp_congr_right fun _ ↦ ih y

/-- Computable Boolean check for left commutativity `(LC)` on `(Fin m, R, E)`. -/
def isFinLeftComm {m : ℕ} (R E : Fin m → Fin m → Bool) : Bool :=
  (List.finRange m).all fun a ↦ (List.finRange m).all fun b ↦ (List.finRange m).all fun c ↦
    !(E a b && R b c) || (List.finRange m).any fun d ↦ R a d && E d c

/-- Computable Boolean check for right commutativity `(RC)` on `(Fin m, R, E)`. -/
def isFinRightComm {m : ℕ} (R E : Fin m → Fin m → Bool) : Bool :=
  isFinLeftComm E R

/-- Computable Boolean check for clean `E`-clusters on `(Fin m, R, E)`. -/
def isFinClean {m : ℕ} (R E : Fin m → Fin m → Bool) : Bool :=
  (List.finRange m).all fun a ↦ (List.finRange m).all fun b ↦
    !(E a b && R a b) || (a == b)

/-- Computable Boolean check that `(Fin m, R, E)` is a finite $\mathbf{MGrzB}$-frame. -/
def isFinMGrzB {m : ℕ} (R E : Fin m → Fin m → Bool) : Bool :=
  isFinEquiv E && isFinLeftComm R E && isFinRightComm R E &&
  (List.finRange m).all (fun a ↦ R a a) &&
  (List.finRange m).all (fun a ↦ (List.finRange m).all fun b ↦
    (List.finRange m).all fun c ↦ !(R a b && R b c) || R a c) &&
  (List.finRange m).all (fun a ↦ (List.finRange m).all fun b ↦
    !(R a b && R b a) || (a == b))

/-- Computable Boolean check that `(Fin m, R, E)` is a finite $\mathbf{M}^+\mathbf{GrzB}$-frame.
-/
def isFinMPlusGrzB {m : ℕ} (R E : Fin m → Fin m → Bool) : Bool :=
  isFinMGrzB R E && isFinClean R E

/-- Computable Boolean check that `(Fin m, R, E)` is a finite $\mathbf{MGLB}$-frame. -/
def isFinMGLB {m : ℕ} (R E : Fin m → Fin m → Bool) : Bool :=
  isFinEquiv E && isFinLeftComm R E && isFinRightComm R E &&
  (List.finRange m).all (fun a ↦ !R a a) &&
  (List.finRange m).all (fun a ↦ (List.finRange m).all fun b ↦
    (List.finRange m).all fun c ↦ !(R a b && R b c) || R a c)

private lemma isFinLeftComm_eq_true_iff {m : ℕ} (R E : Fin m → Fin m → Bool)
    (hE : isFinEquiv E = true) :
    isFinLeftComm R E = true ↔ (mkFinTwoFrame R E hE).LeftComm := by
  simp only [isFinLeftComm, List.all_eq_true, List.mem_finRange, true_implies,
    bool_not_and_or_iff, List.any_eq_true, true_and, Bool.and_eq_true, TwoFrame.leftComm_iff]
  rfl

private lemma isFinRightComm_eq_true_iff {m : ℕ} (R E : Fin m → Fin m → Bool)
    (hE : isFinEquiv E = true) :
    isFinRightComm R E = true ↔ (mkFinTwoFrame R E hE).RightComm := by
  simp only [isFinRightComm, isFinLeftComm, List.all_eq_true, List.mem_finRange, true_implies,
    bool_not_and_or_iff, List.any_eq_true, true_and, Bool.and_eq_true, TwoFrame.rightComm_iff]
  rfl

private lemma isFinClean_eq_true_iff {m : ℕ} (R E : Fin m → Fin m → Bool)
    (hE : isFinEquiv E = true) :
    isFinClean R E = true ↔ (mkFinTwoFrame R E hE).HasCleanClusters := by
  simp only [isFinClean, List.all_eq_true, List.mem_finRange, true_implies, bool_not_and_or_iff,
    beq_iff_eq, TwoFrame.hasCleanClusters_iff]
  rfl

private lemma finTrans_eq_true_iff {m : ℕ} (R E : Fin m → Fin m → Bool)
    (hE : isFinEquiv E = true) :
    ((List.finRange m).all fun a ↦ (List.finRange m).all fun b ↦
      (List.finRange m).all fun c ↦ !(R a b && R b c) || R a c) = true ↔
      (mkFinTwoFrame R E hE).toKripkeFrame.IsTrans := by
  simp only [List.all_eq_true, List.mem_finRange, true_implies, bool_not_and_or_iff,
    KripkeFrame.isTrans_iff]
  rfl

private lemma finAntisymm_eq_true_iff {m : ℕ} (R E : Fin m → Fin m → Bool)
    (hE : isFinEquiv E = true) :
    ((List.finRange m).all fun a ↦ (List.finRange m).all fun b ↦
      !(R a b && R b a) || (a == b)) = true ↔
      (mkFinTwoFrame R E hE).toKripkeFrame.IsAntisymm := by
  simp only [List.all_eq_true, List.mem_finRange, true_implies, bool_not_and_or_iff, beq_iff_eq,
    KripkeFrame.isAntisymm_iff]
  rfl

/-- `isFinMGrzB R E = true` iff `E` is an equivalence and `mkFinTwoFrame R E hE` is an
$\mathbf{MGrzB}$-frame. -/
theorem isFinMGrzB_eq_true_iff {m : ℕ} (R E : Fin m → Fin m → Bool) :
    isFinMGrzB R E = true ↔
      ∃ hE : isFinEquiv E = true, (mkFinTwoFrame R E hE).IsMGrzBFrame := by
  simp only [isFinMGrzB, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨hE, hLC⟩, hRC⟩, hRefl⟩, hTrans⟩, hAnti⟩
    refine ⟨hE, ⟨(isFinLeftComm_eq_true_iff R E hE).mp hLC,
      (isFinRightComm_eq_true_iff R E hE).mp hRC⟩, ?_⟩
    have hT := (finTrans_eq_true_iff R E hE).mp hTrans
    have hRefl' : (mkFinTwoFrame R E hE).toKripkeFrame.IsRefl :=
      fun a ↦ List.all_eq_true.mp hRefl a (List.mem_finRange a)
    exact KripkeFrame.isGrzFrame_of_poset_depthLe
      ⟨hRefl', hT, (finAntisymm_eq_true_iff R E hE).mp hAnti,
        @TwoFrame.depthLe_of_finite_trans (mkFinTwoFrame R E hE)
          hT (inferInstanceAs (Finite (Fin m)))⟩
  · rintro ⟨hE, hMGrzB⟩
    refine ⟨⟨⟨⟨⟨hE, (isFinLeftComm_eq_true_iff R E hE).mpr hMGrzB.1.1⟩,
      (isFinRightComm_eq_true_iff R E hE).mpr hMGrzB.1.2⟩,
      List.all_eq_true.mpr fun a _ ↦ hMGrzB.2.1 a⟩,
      (finTrans_eq_true_iff R E hE).mpr hMGrzB.2.2.1⟩,
      (finAntisymm_eq_true_iff R E hE).mpr hMGrzB.2.2.2.1⟩

/-- `isFinMPlusGrzB R E = true` iff `E` is an equivalence and `mkFinTwoFrame R E hE` is an
$\mathbf{M}^+\mathbf{GrzB}$-frame. -/
theorem isFinMPlusGrzB_eq_true_iff {m : ℕ} (R E : Fin m → Fin m → Bool) :
    isFinMPlusGrzB R E = true ↔
      ∃ hE : isFinEquiv E = true, (mkFinTwoFrame R E hE).IsMPlusGrzBFrame := by
  simp only [isFinMPlusGrzB, Bool.and_eq_true, isFinMGrzB_eq_true_iff]
  exact ⟨fun ⟨⟨hE, hM⟩, hC⟩ ↦ ⟨hE, hM, (isFinClean_eq_true_iff R E hE).mp hC⟩,
    fun ⟨hE, hM, hC⟩ ↦ ⟨⟨hE, hM⟩, (isFinClean_eq_true_iff R E hE).mpr hC⟩⟩

/-- `isFinMGLB R E = true` iff `E` is an equivalence and `mkFinTwoFrame R E hE` is an
$\mathbf{MGLB}$-frame. -/
theorem isFinMGLB_eq_true_iff {m : ℕ} (R E : Fin m → Fin m → Bool) :
    isFinMGLB R E = true ↔
      ∃ hE : isFinEquiv E = true, (mkFinTwoFrame R E hE).IsMGLBFrame := by
  simp only [isFinMGLB, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨hE, hLC⟩, hRC⟩, hIrr⟩, hTrans⟩
    refine ⟨hE, ⟨(isFinLeftComm_eq_true_iff R E hE).mp hLC,
      (isFinRightComm_eq_true_iff R E hE).mp hRC⟩, ?_⟩
    have hT := (finTrans_eq_true_iff R E hE).mp hTrans
    have hIrr' : (mkFinTwoFrame R E hE).toKripkeFrame.IsIrrefl := fun a ha ↦ by
      have hf : R a a = false := by
        simpa [Bool.not_eq_true'] using List.all_eq_true.mp hIrr a (List.mem_finRange a)
      exact Bool.false_ne_true (hf.symm.trans ha)
    exact KripkeFrame.isGLFrame_of_trans_irrefl_depthLe
      ⟨hT, hIrr', @TwoFrame.depthLe_of_finite_trans (mkFinTwoFrame R E hE)
        hT (inferInstanceAs (Finite (Fin m)))⟩
  · rintro ⟨hE, hMGLB⟩
    refine ⟨⟨⟨⟨hE, (isFinLeftComm_eq_true_iff R E hE).mpr hMGLB.1.1⟩,
      (isFinRightComm_eq_true_iff R E hE).mpr hMGLB.1.2⟩,
      List.all_eq_true.mpr fun a _ ↦ ?_⟩, (finTrans_eq_true_iff R E hE).mpr hMGLB.2.1⟩
    cases h : R a a
    · rfl
    · exact False.elim (hMGLB.2.isIrrefl a h)

end FiniteFrameSemantics

/-! ### Part 3: Computable Bit-Encoded Decision Procedures (Theorem 5.4) -/

section ComputableDecision

/-- Strict upper bound `varBound φ` on all variable indices occurring in `φ : Formula ℕ`. -/
def varBound : Formula ℕ → ℕ
  | .var p => p + 1
  | .bot => 0
  | .imp φ ψ => max (varBound φ) (varBound ψ)
  | .box φ => varBound φ
  | .all φ => varBound φ

private lemma lt_varBound_of_mem_vars {φ : Formula ℕ} {p : ℕ} (hp : p ∈ φ.vars) :
    p < varBound φ := by
  induction φ with
  | var q => simp only [Formula.vars_var, Finset.mem_singleton] at hp; rw [hp]; simp [varBound]
  | bot => simp at hp
  | imp ψ χ ihψ ihχ =>
    simp only [Formula.vars_imp, Finset.mem_union] at hp
    exact hp.elim (fun h ↦ lt_of_lt_of_le (ihψ h) (le_max_left _ _))
      (fun h ↦ lt_of_lt_of_le (ihχ h) (le_max_right _ _))
  | box _ ih => exact ih (by simpa using hp)
  | all _ ih => exact ih (by simpa using hp)

private lemma subformulas_card_le_size (φ : Formula ℕ) : φ.subformulas.card ≤ φ.size := by
  induction φ with
  | var _ | bot => simp
  | imp ψ χ ihψ ihχ =>
    have h1 := Finset.card_insert_le (ψ.imp χ) (ψ.subformulas ∪ χ.subformulas)
    have h2 := Finset.card_union_le ψ.subformulas χ.subformulas
    simp only [Formula.subformulas_imp, Formula.size_imp]; omega
  | box ψ ih =>
    have h1 := Finset.card_insert_le ψ.box ψ.subformulas
    simp only [Formula.subformulas_box, Formula.size_box]; omega
  | all ψ ih =>
    have h1 := Finset.card_insert_le ψ.all ψ.subformulas
    simp only [Formula.subformulas_all, Formula.size_all]; omega

private lemma vars_card_le_size (φ : Formula ℕ) : φ.vars.card ≤ φ.size := by
  induction φ with
  | var _ | bot => simp
  | imp ψ χ ihψ ihχ =>
    have h1 := Finset.card_union_le ψ.vars χ.vars
    simp only [Formula.vars_imp, Formula.size_imp]; omega
  | box _ ih => simp only [Formula.vars_box, Formula.size_box]; omega
  | all _ ih => simp only [Formula.vars_all, Formula.size_all]; omega

private def innerBoundFn (k prev : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => 2 ^ k * (2 ^ prev * 2 ^ innerBoundFn k prev d)

private def outerBoundFn (n k : ℕ) : ℕ → ℕ
  | 0 => 1
  | c + 1 => innerBoundFn k (outerBoundFn n k c) n * 2 ^ innerBoundFn k (outerBoundFn n k c) n

private lemma finiteDepthBound_eq_outerBoundFn (n k : ℕ) :
    finiteDepthBound n k = outerBoundFn n k n := by
  have hi : ∀ prev d, Nat.rec 1 (fun _ s ↦ 2 ^ k * (2 ^ prev * 2 ^ s)) d =
      innerBoundFn k prev d := fun prev d ↦ by
    induction d with | zero => rfl | succ d ih => simp [innerBoundFn, ih]
  have ho : ∀ c, Nat.rec 1 (fun _ prev ↦
      let m := Nat.rec 1 (fun _ s ↦ 2 ^ k * (2 ^ prev * 2 ^ s)) n; m * 2 ^ m) c =
      outerBoundFn n k c := fun c ↦ by
    induction c with | zero => rfl | succ c ih => dsimp only; rw [ih, hi]; rfl
  rw [finiteDepthBound_def, ho]

private lemma one_le_innerBoundFn (k prev : ℕ) : ∀ d, 1 ≤ innerBoundFn k prev d
  | 0 => le_rfl
  | _ + 1 => Nat.mul_pos Nat.one_le_two_pow (Nat.mul_pos Nat.one_le_two_pow Nat.one_le_two_pow)

private lemma innerBoundFn_mono {k₁ k₂ p₁ p₂ d₁ d₂ : ℕ}
    (hk : k₁ ≤ k₂) (hp : p₁ ≤ p₂) (hd : d₁ ≤ d₂) :
    innerBoundFn k₁ p₁ d₁ ≤ innerBoundFn k₂ p₂ d₂ := by
  have hstep : ∀ k p d, innerBoundFn k p d ≤ innerBoundFn k p (d + 1) := fun k p d ↦
    calc innerBoundFn k p d
        ≤ 2 ^ innerBoundFn k p d := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ p * 2 ^ innerBoundFn k p d := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
      _ ≤ 2 ^ k * (2 ^ p * 2 ^ innerBoundFn k p d) := Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
  have hmonoD : ∀ k p {a b}, a ≤ b → innerBoundFn k p a ≤ innerBoundFn k p b := fun k p _ _ hab ↦ by
    induction hab with | refl => exact le_rfl | step _ ih => exact ih.trans (hstep k p _)
  have hmonoKP : ∀ d, innerBoundFn k₁ p₁ d ≤ innerBoundFn k₂ p₂ d := fun d ↦ by
    induction d with
    | zero => exact le_rfl
    | succ d ih =>
      exact Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two hk)
        (Nat.mul_le_mul (Nat.pow_le_pow_right Nat.zero_lt_two hp)
          (Nat.pow_le_pow_right Nat.zero_lt_two ih))
  exact (hmonoKP d₁).trans (hmonoD k₂ p₂ hd)

private lemma finiteDepthBound_mono {n₁ n₂ k₁ k₂ : ℕ} (hn : n₁ ≤ n₂) (hk : k₁ ≤ k₂) :
    finiteDepthBound n₁ k₁ ≤ finiteDepthBound n₂ k₂ := by
  rw [finiteDepthBound_eq_outerBoundFn, finiteDepthBound_eq_outerBoundFn]
  cases n₁ with
  | zero =>
    cases n₂ with
    | zero => exact le_rfl
    | succ m₂ => exact Nat.mul_pos (one_le_innerBoundFn k₂ _ (m₂ + 1)) Nat.one_le_two_pow
  | succ m₁ =>
    have hn2pos : 1 ≤ n₂ := by omega
    have hkp : ∀ c, outerBoundFn (m₁ + 1) k₁ c ≤ outerBoundFn n₂ k₂ c := fun c ↦ by
      induction c with
      | zero => exact le_rfl
      | succ c ih =>
        have hm := innerBoundFn_mono hk ih hn
        exact Nat.mul_le_mul hm (Nat.pow_le_pow_right Nat.zero_lt_two hm)
    have hstepC : ∀ c, outerBoundFn n₂ k₂ c ≤ outerBoundFn n₂ k₂ (c + 1) := fun c ↦ by
      have h1 : outerBoundFn n₂ k₂ c ≤ innerBoundFn k₂ (outerBoundFn n₂ k₂ c) 1 :=
        calc outerBoundFn n₂ k₂ c
            ≤ 2 ^ outerBoundFn n₂ k₂ c := Nat.lt_two_pow_self.le
          _ ≤ 2 ^ outerBoundFn n₂ k₂ c * 2 ^ 1 := Nat.le_mul_of_pos_right _ Nat.one_le_two_pow
          _ ≤ 2 ^ k₂ * (2 ^ outerBoundFn n₂ k₂ c * 2 ^ 1) :=
              Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
      exact (h1.trans (innerBoundFn_mono le_rfl le_rfl hn2pos)).trans
        (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow)
    have hmonoC : ∀ {a b}, a ≤ b → outerBoundFn n₂ k₂ a ≤ outerBoundFn n₂ k₂ b := fun {a b} hab ↦ by
      induction hab with | refl => exact le_rfl | step _ ih => exact ih.trans (hstepC _)
    exact (hkp (m₁ + 1)).trans (hmonoC hn)

private def allLt (n : ℕ) (p : ℕ → Bool) : Bool := (List.range n).all p
private def anyLt (n : ℕ) (p : ℕ → Bool) : Bool := (List.range n).any p
private def bitAt (code idx : ℕ) : Bool := (code / 2 ^ idx) % 2 == 1

private lemma allLt_eq_true_iff (n : ℕ) (p : ℕ → Bool) :
    allLt n p = true ↔ ∀ x < n, p x = true := by simp [allLt]

private def decodeRel (m code : ℕ) : Fin m → Fin m → Bool :=
  fun a b ↦ bitAt code (a.1 * m + b.1)

private def decodeVal (m code : ℕ) : ℕ → Fin m → Bool :=
  fun p a ↦ bitAt code (p * m + a.1)

private def encodeBits (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => (if f 0 then 1 else 0) + 2 * encodeBits (fun i ↦ f (i + 1)) n

private lemma encodeBits_lt (f : ℕ → Bool) : ∀ n : ℕ, encodeBits f n < 2 ^ n
  | 0 => by simp [encodeBits]
  | n + 1 => by
    have ih := encodeBits_lt (fun i ↦ f (i + 1)) n
    simp only [encodeBits, Nat.pow_succ]; cases f 0 <;> simp <;> omega

private lemma bitAt_encodeBits (f : ℕ → Bool) :
    ∀ (n i : ℕ), i < n → bitAt (encodeBits f n) i = f i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => by
    simp only [encodeBits, bitAt, Nat.pow_zero, Nat.div_one]; cases f 0 <;> simp
  | n + 1, i + 1, hi => by
    have ih := bitAt_encodeBits (fun j ↦ f (j + 1)) n i (Nat.lt_of_succ_lt_succ hi)
    have hdiv : ((if f 0 then 1 else 0) + 2 * encodeBits (fun j ↦ f (j + 1)) n) / 2 =
        encodeBits (fun j ↦ f (j + 1)) n := by cases f 0 <;> simp; omega
    simpa [encodeBits, bitAt, Nat.pow_succ', ← Nat.div_div_eq_div_mul, hdiv] using ih

private lemma exists_code_of_rel {m : ℕ} (R : Fin m → Fin m → Bool) :
    ∃ r < 2 ^ (m * m), decodeRel m r = R := by
  let f : ℕ → Bool := fun k ↦
    if h : k / m < m ∧ k % m < m then R ⟨k / m, h.1⟩ ⟨k % m, h.2⟩ else false
  refine ⟨encodeBits f (m * m), encodeBits_lt f (m * m), funext₂ fun a b ↦ ?_⟩
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.2
  have hidx : a.1 * m + b.1 < m * m := by
    have hle := Nat.mul_le_mul_right m a.2; rw [Nat.succ_mul] at hle; omega
  have hdiv : (a.1 * m + b.1) / m = a.1 := by
    rw [Nat.mul_comm a.1 m, Nat.mul_add_div hm, Nat.div_eq_of_lt b.2, Nat.add_zero]
  have hmod : (a.1 * m + b.1) % m = b.1 := by
    rw [Nat.mul_comm a.1 m, Nat.mul_add_mod, Nat.mod_eq_of_lt b.2]
  simp only [decodeRel, bitAt_encodeBits f (m * m) _ hidx, f, hdiv, hmod, a.2, b.2,
    and_self, ↓reduceDIte, Fin.eta]

private lemma exists_code_of_val {m K : ℕ} (V : ℕ → Fin m → Bool) :
    ∃ v < 2 ^ (K * m), ∀ p < K, ∀ a : Fin m, decodeVal m v p a = V p a := by
  let f : ℕ → Bool := fun k ↦ if h : k % m < m then V (k / m) ⟨k % m, h⟩ else false
  refine ⟨encodeBits f (K * m), encodeBits_lt f (K * m), fun p hp a ↦ ?_⟩
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.2
  have hidx : p * m + a.1 < K * m := by
    have hle := Nat.mul_le_mul_right m hp; rw [Nat.succ_mul] at hle; omega
  have hdiv : (p * m + a.1) / m = p := by
    rw [Nat.mul_comm p m, Nat.mul_add_div hm, Nat.div_eq_of_lt a.2, Nat.add_zero]
  have hmod : (p * m + a.1) % m = a.1 := by
    rw [Nat.mul_comm p m, Nat.mul_add_mod, Nat.mod_eq_of_lt a.2]
  simp only [decodeVal, bitAt_encodeBits f (K * m) _ hidx, f, hdiv, hmod, a.2, ↓reduceDIte, Fin.eta]

private def isCodeRefl (m r : ℕ) : Bool := allLt m fun a ↦ bitAt r (a * m + a)
private def isCodeIrrefl (m r : ℕ) : Bool := allLt m fun a ↦ !bitAt r (a * m + a)

private def isCodeSymm (m r : ℕ) : Bool :=
  allLt m fun a ↦ allLt m fun b ↦ !bitAt r (a * m + b) || bitAt r (b * m + a)

private def isCodeTrans (m r : ℕ) : Bool :=
  allLt m fun a ↦ allLt m fun b ↦ allLt m fun c ↦
    !(bitAt r (a * m + b) && bitAt r (b * m + c)) || bitAt r (a * m + c)

private def isCodeAntisymm (m r : ℕ) : Bool :=
  allLt m fun a ↦ allLt m fun b ↦ !(bitAt r (a * m + b) && bitAt r (b * m + a)) || (a == b)

private def isCodeEquiv (m e : ℕ) : Bool :=
  isCodeRefl m e && isCodeSymm m e && isCodeTrans m e

private def isCodeLeftComm (m r e : ℕ) : Bool :=
  allLt m fun a ↦ allLt m fun b ↦ allLt m fun c ↦
    !(bitAt e (a * m + b) && bitAt r (b * m + c)) ||
      anyLt m fun d ↦ bitAt r (a * m + d) && bitAt e (d * m + c)

private def isCodeClean (m r e : ℕ) : Bool :=
  allLt m fun a ↦ allLt m fun b ↦ !(bitAt e (a * m + b) && bitAt r (a * m + b)) || (a == b)

private def isCodeMGrzB (m r e : ℕ) : Bool :=
  isCodeEquiv m e && isCodeLeftComm m r e && isCodeLeftComm m e r &&
    isCodeRefl m r && isCodeTrans m r && isCodeAntisymm m r

private def isCodeMPlusGrzB (m r e : ℕ) : Bool := isCodeMGrzB m r e && isCodeClean m r e

private def isCodeMGLB (m r e : ℕ) : Bool :=
  isCodeEquiv m e && isCodeLeftComm m r e && isCodeLeftComm m e r &&
    isCodeIrrefl m r && isCodeTrans m r

private lemma isCodeEquiv_eq_isFinEquiv (m e : ℕ) :
    isCodeEquiv m e = isFinEquiv (decodeRel m e) :=
  Bool.eq_iff_iff.mpr <| by
    simp [isCodeEquiv, isCodeRefl, isCodeSymm, isCodeTrans, isFinEquiv, allLt, decodeRel,
      Fin.forall_iff]

private lemma isCodeLeftComm_eq_isFinLeftComm (m r e : ℕ) :
    isCodeLeftComm m r e = isFinLeftComm (decodeRel m r) (decodeRel m e) :=
  Bool.eq_iff_iff.mpr <| by
    simp only [isCodeLeftComm, isFinLeftComm, allLt, anyLt, List.all_eq_true, List.any_eq_true,
      List.mem_range, List.mem_finRange, true_implies, true_and, bool_not_and_or_iff,
      Bool.and_eq_true, decodeRel, Fin.forall_iff, Fin.exists_iff]
    exact forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦ forall₂_congr fun _ _ ↦
      imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ exists_congr fun _ ↦
        ⟨fun ⟨hd, h⟩ ↦ ⟨hd, h⟩, fun ⟨hd, h⟩ ↦ ⟨hd, h⟩⟩

private lemma isCodeMGrzB_eq_isFinMGrzB (m r e : ℕ) :
    isCodeMGrzB m r e = isFinMGrzB (decodeRel m r) (decodeRel m e) :=
  Bool.eq_iff_iff.mpr <| by
    simp [isCodeMGrzB, isFinMGrzB, isFinRightComm, isCodeEquiv_eq_isFinEquiv,
      isCodeLeftComm_eq_isFinLeftComm, isCodeRefl, isCodeTrans, isCodeAntisymm, allLt, decodeRel,
      Fin.forall_iff, Fin.ext_iff]

private lemma isCodeMPlusGrzB_eq_isFinMPlusGrzB (m r e : ℕ) :
    isCodeMPlusGrzB m r e = isFinMPlusGrzB (decodeRel m r) (decodeRel m e) :=
  Bool.eq_iff_iff.mpr <| by
    simp [isCodeMPlusGrzB, isFinMPlusGrzB, isCodeMGrzB_eq_isFinMGrzB, isCodeClean, isFinClean,
      allLt, decodeRel, Fin.forall_iff, Fin.ext_iff]

private lemma isCodeMGLB_eq_isFinMGLB (m r e : ℕ) :
    isCodeMGLB m r e = isFinMGLB (decodeRel m r) (decodeRel m e) :=
  Bool.eq_iff_iff.mpr <| by
    simp [isCodeMGLB, isFinMGLB, isFinRightComm, isCodeEquiv_eq_isFinEquiv,
      isCodeLeftComm_eq_isFinLeftComm, isCodeIrrefl, isCodeTrans, allLt, decodeRel, Fin.forall_iff]

private def evalTruthList (m r e v : ℕ) : Formula ℕ → List Bool
  | .var p => (List.range m).map fun x ↦ bitAt v (p * m + x)
  | .bot => (List.range m).map fun _ ↦ false
  | .imp φ ψ =>
    let a := evalTruthList m r e v φ
    let b := evalTruthList m r e v ψ
    (List.range m).map fun x ↦ !a.getD x false || b.getD x false
  | .box φ =>
    let a := evalTruthList m r e v φ
    (List.range m).map fun x ↦ allLt m fun y ↦ !bitAt r (x * m + y) || a.getD y false
  | .all φ =>
    let a := evalTruthList m r e v φ
    (List.range m).map fun x ↦ allLt m fun y ↦ !bitAt e (x * m + y) || a.getD y false

private lemma evalTruthList_getD (m r e v : ℕ) (φ : Formula ℕ) (x : Fin m) :
    (evalTruthList m r e v φ).getD x.1 false =
      evalFin (decodeRel m r) (decodeRel m e) (decodeVal m v) x φ := by
  induction φ generalizing x with
  | var p => simp [evalTruthList, evalFin, decodeVal, List.getD_eq_getElem?_getD, x.2]
  | bot => simp [evalTruthList, evalFin, List.getD_eq_getElem?_getD, x.2]
  | imp ψ χ ihψ ihχ =>
    rw [evalTruthList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range x.2]
    simp only [Option.map_some, Option.getD_some, evalFin, ihψ x, ihχ x]
  | box ψ ih =>
    rw [evalTruthList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range x.2]
    simp only [Option.map_some, Option.getD_some, evalFin]
    apply Bool.eq_iff_iff.mpr
    simp only [allLt_eq_true_iff, List.all_eq_true, List.mem_finRange, true_implies,
      Fin.forall_iff, decodeRel]
    exact forall₂_congr fun y hy ↦ by rw [ih ⟨y, hy⟩]
  | all ψ ih =>
    rw [evalTruthList, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range x.2]
    simp only [Option.map_some, Option.getD_some, evalFin]
    apply Bool.eq_iff_iff.mpr
    simp only [allLt_eq_true_iff, List.all_eq_true, List.mem_finRange, true_implies,
      Fin.forall_iff, decodeRel]
    exact forall₂_congr fun y hy ↦ by rw [ih ⟨y, hy⟩]

private def decideBounded (frameCheck : ℕ → ℕ → ℕ → Bool) (B : ℕ) (φ : Formula ℕ) : Bool :=
  let K := varBound φ
  allLt (B + 1) fun m ↦
    allLt (2 ^ (m * m)) fun r ↦
      allLt (2 ^ (m * m)) fun e ↦
        !frameCheck m r e ||
          allLt (2 ^ (K * m)) fun v ↦
            allLt m fun x ↦
              (evalTruthList m r e v φ).getD x false

private lemma decideBounded_eq_true_iff {A : Set (Formula ℕ)} {frameCheck : ℕ → ℕ → ℕ → Bool}
    {B : ℕ} {φ : Formula ℕ}
    (hCheck : ∀ m r e, frameCheck m r e = true ↔
      ∃ hE : isFinEquiv (decodeRel m e) = true,
        (mkFinTwoFrame (decodeRel m r) (decodeRel m e) hE).Validates A)
    (hFmp : ¬ Derives A φ →
      ∃ (G : TwoFrame.{0}) (_ : Fintype G.World),
        Fintype.card G.World ≤ B ∧ G.Validates A ∧ ¬ φ.ValidOnFrame G) :
    decideBounded frameCheck B φ = true ↔ Derives A φ := by
  simp only [decideBounded, allLt_eq_true_iff, bool_not_or_iff]
  constructor
  · intro hall
    by_contra hnot
    classical
    obtain ⟨G, hfin, hcard, hValA, href⟩ := hFmp hnot
    rw [Formula.validOnFrame_iff] at href; push Not at href
    obtain ⟨valG, x₀, hx₀⟩ := href
    let m : ℕ := @Fintype.card G.World hfin
    let eqv : G.World ≃ Fin m := @Fintype.equivFin G.World hfin
    let R : Fin m → Fin m → Bool := fun a b ↦ decide (G.R (eqv.symm a) (eqv.symm b))
    let E : Fin m → Fin m → Bool := fun a b ↦ decide (G.E (eqv.symm a) (eqv.symm b))
    let V : ℕ → Fin m → Bool := fun p a ↦ decide (eqv.symm a ∈ valG p)
    obtain ⟨r, hr, hR⟩ := exists_code_of_rel R
    obtain ⟨e, he, hEcode⟩ := exists_code_of_rel E
    obtain ⟨v, hv, hV⟩ := exists_code_of_val (K := varBound φ) V
    have hEeq : isFinEquiv (decodeRel m e) = true := by
      rw [hEcode, isFinEquiv_eq_true_iff]
      refine ⟨fun a ↦ by simp [E], fun {a b} h ↦ ?_, fun {a b c} h1 h2 ↦ ?_⟩
      · simp only [E, decide_eq_true_eq] at h ⊢; exact G.E_symm h
      · simp only [E, decide_eq_true_eq] at h1 h2 ⊢; exact G.E_trans h1 h2
    let F : TwoFrame.{0} := mkFinTwoFrame (decodeRel m r) (decodeRel m e) hEeq
    let eqvF : G.World ≃ F.World := eqv
    have hpm : G.IsPMorphism F eqvF := by
      rw [TwoFrame.isPMorphism_iff]
      refine ⟨fun x y hab ↦ ?_, fun x b' hb' ↦ ⟨eqvF.symm b', ?_, eqvF.apply_symm_apply b'⟩,
        fun x y hab ↦ ?_, fun x b' hb' ↦ ⟨eqvF.symm b', ?_, eqvF.apply_symm_apply b'⟩⟩
      · change decodeRel m r (eqv x) (eqv y) = true; rw [hR]; simp [R, hab]
      · change decodeRel m r (eqv x) b' = true at hb'
        rw [hR] at hb'; simp only [R, decide_eq_true_eq, eqv.symm_apply_apply] at hb'; exact hb'
      · change decodeRel m e (eqv x) (eqv y) = true; rw [hEcode]; simp [E, hab]
      · change decodeRel m e (eqv x) b' = true at hb'
        rw [hEcode] at hb'; simp only [E, decide_eq_true_eq, eqv.symm_apply_apply] at hb'; exact hb'
    have hFC := (hCheck m r e).mpr ⟨hEeq, hpm.validates_of_surjective eqvF.surjective hValA⟩
    have hEval := hall m (Nat.lt_succ_of_le hcard) r hr e he hFC v hv (eqv x₀).1 (eqv x₀).2
    rw [evalTruthList_getD m r e v φ (eqv x₀)] at hEval
    let vf : ℕ → Set F.World := fun p ↦ {w : Fin m | decodeVal m v p w = true}
    have hSatG := (hpm.satisfies_iff vf x₀ φ).mpr
      ((evalFin_eq_true_iff (decodeRel m r) (decodeRel m e) hEeq (decodeVal m v) (eqv x₀) φ).mp
        hEval)
    exact hx₀ ((Formula.satisfies_congr_vars G (fun p hp ↦ Set.ext fun w ↦ by
      change (decodeVal m v p (eqv w) = true) ↔ w ∈ valG p
      simp only [hV p (lt_varBound_of_mem_vars hp) (eqv w), V, decide_eq_true_eq,
        eqv.symm_apply_apply]) x₀).mp hSatG)
  · intro hd m _ r _ e _ hfc v _ x hx
    obtain ⟨hE, hValA⟩ := (hCheck m r e).mp hfc
    rw [evalTruthList_getD m r e v φ ⟨x, hx⟩,
      evalFin_eq_true_iff (decodeRel m r) (decodeRel m e) hE (decodeVal m v) ⟨x, hx⟩ φ]
    exact hd.validOnFrame hValA _ ⟨x, hx⟩

/-- Computable decision procedure for $\mathbf{MGrzB}$ (Theorem 5.4 `\label{decidable}`). -/
def decideMGrzB (φ : Formula ℕ) : Bool :=
  decideBounded isCodeMGrzB (finiteDepthBound (2 ^ (2 * φ.size + 1)) φ.size) φ

/-- Computable decision procedure for $\mathbf{M}^+\mathbf{GrzB}$ (Theorem 5.4
`\label{decidable}`). -/
def decideMPlusGrzB (φ : Formula ℕ) : Bool :=
  decideBounded isCodeMPlusGrzB (finiteDepthBound (2 ^ (φ.size + 1)) φ.size) φ

/-- Computable decision procedure for $\mathbf{MGLB}$ (Theorem 5.4 `\label{decidable}`). -/
def decideMGLB (φ : Formula ℕ) : Bool :=
  decideBounded isCodeMGLB (finiteDepthBound (2 ^ (φ.size + 1)) φ.size) φ

/-- Exact correctness of `decideMGrzB` (Theorem 5.4 `\label{decidable}`). -/
theorem decideMGrzB_eq_true_iff (φ : Formula ℕ) :
    decideMGrzB φ = true ↔ Derives MGrzBAxioms φ := by
  refine decideBounded_eq_true_iff (fun m r e ↦ ?_) (fun hnot ↦ ?_)
  · rw [isCodeMGrzB_eq_isFinMGrzB, isFinMGrzB_eq_true_iff]
    exact exists_congr fun _ ↦
      (validates_mgrzb_iff _).symm.trans TwoFrame.validates_normalLogic_iff
  · obtain ⟨G, hfin, hcard, hG, href⟩ := exists_finite_countermodel_mgrzb hnot
    have hle := finiteDepthBound_mono (Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (subformulas_card_le_size φ)) 1))
      (vars_card_le_size φ)
    exact ⟨G, hfin, hcard.trans hle,
      TwoFrame.validates_normalLogic_iff.mp ((validates_mgrzb_iff G).mpr hG), href⟩

/-- Exact correctness of `decideMPlusGrzB` (Theorem 5.4 `\label{decidable}`). -/
theorem decideMPlusGrzB_eq_true_iff (φ : Formula ℕ) :
    decideMPlusGrzB φ = true ↔ Derives MPlusGrzBAxioms φ := by
  refine decideBounded_eq_true_iff (fun m r e ↦ ?_) (fun hnot ↦ ?_)
  · rw [isCodeMPlusGrzB_eq_isFinMPlusGrzB, isFinMPlusGrzB_eq_true_iff]
    exact exists_congr fun _ ↦
      (validates_mplusgrzb_iff _).symm.trans TwoFrame.validates_normalLogic_iff
  · obtain ⟨G, hfin, hcard, hG, href⟩ := exists_finite_countermodel_mplusgrzb hnot
    have hle := finiteDepthBound_mono (Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.add_le_add_right (subformulas_card_le_size φ) 1)) (vars_card_le_size φ)
    exact ⟨G, hfin, hcard.trans hle,
      TwoFrame.validates_normalLogic_iff.mp ((validates_mplusgrzb_iff G).mpr hG), href⟩

/-- Exact correctness of `decideMGLB` (Theorem 5.4 `\label{decidable}`). -/
theorem decideMGLB_eq_true_iff (φ : Formula ℕ) :
    decideMGLB φ = true ↔ Derives MGLBAxioms φ := by
  refine decideBounded_eq_true_iff (fun m r e ↦ ?_) (fun hnot ↦ ?_)
  · rw [isCodeMGLB_eq_isFinMGLB, isFinMGLB_eq_true_iff]
    exact exists_congr fun _ ↦
      (validates_mglb_iff _).symm.trans TwoFrame.validates_normalLogic_iff
  · obtain ⟨G, hfin, hcard, hG, href⟩ := exists_finite_countermodel_mglb hnot
    have hle := finiteDepthBound_mono (Nat.pow_le_pow_right Nat.zero_lt_two
      (Nat.add_le_add_right (subformulas_card_le_size φ) 1)) (vars_card_le_size φ)
    exact ⟨G, hfin, hcard.trans hle,
      TwoFrame.validates_normalLogic_iff.mp ((validates_mglb_iff G).mpr hG), href⟩

/-- Computable `DecidablePred` for derivability in $\mathbf{MGrzB}$ (Theorem 5.4). -/
@[instance_reducible] def decidablePred_mgrzb : DecidablePred (Derives MGrzBAxioms) :=
  fun φ ↦ decidable_of_iff (decideMGrzB φ = true) (decideMGrzB_eq_true_iff φ)

/-- Computable `DecidablePred` for derivability in $\mathbf{M}^+\mathbf{GrzB}$ (Theorem 5.4). -/
@[instance_reducible] def decidablePred_mplusgrzb : DecidablePred (Derives MPlusGrzBAxioms) :=
  fun φ ↦ decidable_of_iff (decideMPlusGrzB φ = true) (decideMPlusGrzB_eq_true_iff φ)

/-- Computable `DecidablePred` for derivability in $\mathbf{MGLB}$ (Theorem 5.4). -/
@[instance_reducible] def decidablePred_mglb : DecidablePred (Derives MGLBAxioms) :=
  fun φ ↦ decidable_of_iff (decideMGLB φ = true) (decideMGLB_eq_true_iff φ)

end ComputableDecision

/-! ### Part 4: `Primcodable (Formula ℕ)`, Primitive Recursiveness, and `ComputablePred` -/

section FormalComputability

/-- Gödel encoding of `Formula ℕ` into `ℕ` with tag modulo `5`. -/
def encodeFormula : Formula ℕ → ℕ
  | .bot => 0
  | .var p => 5 * p + 1
  | .imp φ ψ => 5 * Nat.pair (encodeFormula φ) (encodeFormula ψ) + 2
  | .box φ => 5 * encodeFormula φ + 3
  | .all φ => 5 * encodeFormula φ + 4

/-- Partial inverse decoding of a natural number into `Option (Formula ℕ)`. -/
def decodeFormula (n : ℕ) : Option (Formula ℕ) :=
  if h0 : n = 0 then some .bot
  else if h5 : n % 5 = 0 then none
  else if h1 : n % 5 = 1 then some (.var (n / 5))
  else if h2 : n % 5 = 2 then
    have hlt1 : (n / 5).unpair.1 < n := by have := Nat.unpair_left_le (n / 5); omega
    have hlt2 : (n / 5).unpair.2 < n := by have := Nat.unpair_right_le (n / 5); omega
    match decodeFormula (n / 5).unpair.1, decodeFormula (n / 5).unpair.2 with
    | some φ, some ψ => some (.imp φ ψ)
    | _, _ => none
  else if h3 : n % 5 = 3 then
    have hlt3 : n / 5 < n := by omega
    (decodeFormula (n / 5)).map .box
  else
    have hlt4 : n / 5 < n := by omega
    (decodeFormula (n / 5)).map .all
termination_by n

private lemma mod_five_add (k r : ℕ) (hr : r < 5) : (5 * k + r) % 5 = r := by omega
private lemma div_five_add (k r : ℕ) (hr : r < 5) : (5 * k + r) / 5 = k := by omega

/-- Left-inverse law: `decodeFormula (encodeFormula φ) = some φ`. -/
theorem decodeFormula_encodeFormula (φ : Formula ℕ) :
    decodeFormula (encodeFormula φ) = some φ := by
  induction φ with
  | bot => rw [encodeFormula, decodeFormula]; simp
  | var p =>
    rw [encodeFormula, decodeFormula]
    simp [mod_five_add p 1 (by omega), div_five_add p 1 (by omega)]
  | imp φ ψ ihφ ihψ =>
    rw [encodeFormula, decodeFormula]
    simp [mod_five_add _ 2 (by omega), div_five_add _ 2 (by omega), ihφ, ihψ]
  | box φ ih =>
    rw [encodeFormula, decodeFormula]
    simp [mod_five_add _ 3 (by omega), div_five_add _ 3 (by omega), ih]
  | all φ ih =>
    rw [encodeFormula, decodeFormula]
    simp [mod_five_add _ 4 (by omega), div_five_add _ 4 (by omega), ih]

private lemma encodeFormula_of_decodeFormula_eq_some :
    ∀ (n : ℕ) (φ : Formula ℕ), decodeFormula n = some φ → encodeFormula φ = n := fun n ↦
  Nat.strong_induction_on n fun n ih φ hdec ↦ by
    rw [decodeFormula] at hdec
    split_ifs at hdec with h0 h5 h1 h2 h3
    · cases hdec; simp [encodeFormula, h0]
    · cases hdec; simp only [encodeFormula]; omega
    · have hlt1 : (n / 5).unpair.1 < n := by have := Nat.unpair_left_le (n / 5); omega
      have hlt2 : (n / 5).unpair.2 < n := by have := Nat.unpair_right_le (n / 5); omega
      cases hd1 : decodeFormula (n / 5).unpair.1 with
      | none => simp [hd1] at hdec
      | some ψ =>
        cases hd2 : decodeFormula (n / 5).unpair.2 with
        | none => simp [hd1, hd2] at hdec
        | some χ =>
          simp only [hd1, hd2, Option.some.injEq] at hdec; subst hdec
          rw [encodeFormula, ih _ hlt1 _ hd1, ih _ hlt2 _ hd2, Nat.pair_unpair]; omega
    · obtain ⟨ψ, hd, rfl⟩ := Option.map_eq_some_iff.mp hdec
      rw [encodeFormula, ih _ (by omega) _ hd]; omega
    · obtain ⟨ψ, hd, rfl⟩ := Option.map_eq_some_iff.mp hdec
      rw [encodeFormula, ih _ (by omega) _ hd]; omega

/-- Computable `Encodable` instance on `Formula ℕ` via `encodeFormula`/`decodeFormula`. -/
instance instEncodableFormulaNat : Encodable (Formula ℕ) where
  encode := encodeFormula
  decode := decodeFormula
  encodek := decodeFormula_encodeFormula

private def isValidCodeStep (L : List Bool) : Bool :=
  let n := L.length; let q := n / 5
  cond (n == 0) true <| cond (n % 5 == 0) false <| cond (n % 5 == 1) true <|
  cond (n % 5 == 2) (L.getD q.unpair.1 false && L.getD q.unpair.2 false) (L.getD q false)

private lemma primrec_isSome_decodeFormula : Primrec (fun n ↦ (decodeFormula n).isSome) := by
  have hstep : Primrec isValidCodeStep := by
    have hq : Primrec fun L : List Bool ↦ L.length / 5 :=
      Primrec.nat_div.comp Primrec.list_length (Primrec.const 5)
    have hm : Primrec fun L : List Bool ↦ L.length % 5 :=
      Primrec.nat_mod.comp Primrec.list_length (Primrec.const 5)
    exact Primrec.cond (Primrec.beq.comp Primrec.list_length (Primrec.const 0))
        (Primrec.const true) <|
      Primrec.cond (Primrec.beq.comp hm (Primrec.const 0)) (Primrec.const false) <|
      Primrec.cond (Primrec.beq.comp hm (Primrec.const 1)) (Primrec.const true) <|
      Primrec.cond (Primrec.beq.comp hm (Primrec.const 2))
        (Primrec.and.comp
          ((Primrec.list_getD false).comp Primrec.id (Primrec.fst.comp (Primrec.unpair.comp hq)))
          ((Primrec.list_getD false).comp Primrec.id (Primrec.snd.comp (Primrec.unpair.comp hq))))
        ((Primrec.list_getD false).comp Primrec.id hq)
  have hf : Primrec₂ fun (_ : Unit) (n : ℕ) ↦ (decodeFormula n).isSome :=
    Primrec.nat_strong_rec (fun _ n ↦ (decodeFormula n).isSome)
      (g := fun _ L ↦ some (isValidCodeStep L))
      (Primrec.option_some.comp (hstep.comp Primrec.snd)).to₂ fun _ n ↦ by
        congr 1
        let L := (List.range n).map fun k ↦ (decodeFormula k).isSome
        have hlen : L.length = n := by simp [L]
        have hget : ∀ k < n, L.getD k false = (decodeFormula k).isSome := fun k hk ↦ by
          simp [L, List.getD_eq_getElem?_getD, hk]
        change isValidCodeStep L = (decodeFormula n).isSome
        rw [isValidCodeStep, hlen, decodeFormula]
        split_ifs with h0 h5 h1 h2 h3
        · simp [h0]
        · simp [h0, h5]
        · simp [h0, h1]
        · have hlt1 : (n / 5).unpair.1 < n := by have := Nat.unpair_left_le (n / 5); omega
          have hlt2 : (n / 5).unpair.2 < n := by have := Nat.unpair_right_le (n / 5); omega
          have hne0 : (n == 0) = false := beq_false_of_ne h0
          simp only [hne0, h2, Nat.reduceBEq, Bool.cond_false, Bool.cond_true, beq_self_eq_true,
            hget _ hlt1, hget _ hlt2]
          cases decodeFormula (n / 5).unpair.1 <;> cases decodeFormula (n / 5).unpair.2 <;> rfl
        · have hne0 : (n == 0) = false := beq_false_of_ne h0
          simp only [hne0, h3, Nat.reduceBEq, Bool.cond_false, hget (n / 5) (by omega),
            Option.isSome_map]
        · have hne0 : (n == 0) = false := beq_false_of_ne h0
          have h4 : n % 5 = 4 := by omega
          simp only [hne0, h4, Nat.reduceBEq, Bool.cond_false, hget (n / 5) (by omega),
            Option.isSome_map]
  exact hf.comp (Primrec.const ()) Primrec.id

/-- `Primcodable` instance on `Formula ℕ` via `encodeFormula`/`decodeFormula`. -/
instance instPrimcodableFormulaNat : Primcodable (Formula ℕ) where
  prim := by
    have hp := Primrec.cond primrec_isSome_decodeFormula Primrec.succ (Primrec.const 0)
    refine Primrec.nat_iff.mp (hp.of_eq fun n ↦ ?_)
    change cond (decodeFormula n).isSome (n + 1) 0 = Encodable.encode (decodeFormula n)
    cases hd : decodeFormula n with
    | none => rfl
    | some φ =>
      simp only [Option.isSome_some, Bool.cond_true, Encodable.encode_some]
      exact congrArg (· + 1) (encodeFormula_of_decodeFormula_eq_some n φ hd).symm

private lemma primrec_nat_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  (Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂).of_eq fun a b ↦ by
    induction b with | zero => rfl | succ b ih => simp [Nat.pow_succ, ih]

private lemma primrec_bitAt : Primrec₂ bitAt :=
  Primrec.beq.comp
    (Primrec.nat_mod.comp
      (Primrec.nat_div.comp Primrec.fst (primrec_nat_pow.comp (Primrec.const 2) Primrec.snd))
      (Primrec.const 2))
    (Primrec.const 1)

private lemma primrec_relBit {α : Type*} [Primcodable α] {fm fr fa fb : α → ℕ}
    (hm : Primrec fm) (hr : Primrec fr) (ha : Primrec fa) (hb : Primrec fb) :
    Primrec fun x ↦ bitAt (fr x) (fa x * fm x + fb x) :=
  primrec_bitAt.comp hr (Primrec.nat_add.comp (Primrec.nat_mul.comp ha hm) hb)

private lemma primrec_allLt {α : Type*} [Primcodable α] {f : α → ℕ} {g : α × ℕ → Bool}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a ↦ allLt (f a) fun x ↦ g (a, x) := by
  have hrel : PrimrecRel fun (x : ℕ) (a : α) ↦ g (a, x) = true :=
    Primrec.eq.comp (hg.comp (Primrec.pair Primrec.snd Primrec.fst)) (Primrec.const true)
  have hall : PrimrecPred fun a ↦ ∀ x ∈ List.range (f a), g (a, x) = true :=
    (PrimrecRel.forall_mem_list hrel).comp (Primrec.list_range.comp hf) Primrec.id
  exact hall.decide.of_eq fun a ↦ Bool.eq_iff_iff.mpr <| by simp [allLt]

private lemma primrec_anyLt {α : Type*} [Primcodable α] {f : α → ℕ} {g : α × ℕ → Bool}
    (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a ↦ anyLt (f a) fun x ↦ g (a, x) := by
  have hrel : PrimrecRel fun (x : ℕ) (a : α) ↦ g (a, x) = true :=
    Primrec.eq.comp (hg.comp (Primrec.pair Primrec.snd Primrec.fst)) (Primrec.const true)
  have hany : PrimrecPred fun a ↦ ∃ x ∈ List.range (f a), g (a, x) = true :=
    (PrimrecRel.exists_mem_list hrel).comp (Primrec.list_range.comp hf) Primrec.id
  exact hany.decide.of_eq fun a ↦ Bool.eq_iff_iff.mpr <| by simp [anyLt]

private lemma primrec_mapRange {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → ℕ} {g : α × ℕ → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a ↦ (List.range (f a)).map fun x ↦ g (a, x) :=
  Primrec.list_map (Primrec.list_range.comp hf) (hg.of_eq fun _ ↦ rfl)

private def formulaRecNat {α σ : Type*} (fVar : α × ℕ → σ) (fBot : α → σ)
    (fImp : α × (σ × σ) → σ) (fBox : α × σ → σ) (fAll : α × σ → σ) (a : α) (n : ℕ) : σ :=
  if h0 : n % 5 = 0 then fBot a
  else if h1 : n % 5 = 1 then fVar (a, n / 5)
  else if h2 : n % 5 = 2 then
    have hlt1 : (n / 5).unpair.1 < n := by have := Nat.unpair_left_le (n / 5); omega
    have hlt2 : (n / 5).unpair.2 < n := by have := Nat.unpair_right_le (n / 5); omega
    fImp (a, (formulaRecNat fVar fBot fImp fBox fAll a (n / 5).unpair.1,
      formulaRecNat fVar fBot fImp fBox fAll a (n / 5).unpair.2))
  else if h3 : n % 5 = 3 then
    have hlt3 : n / 5 < n := by omega
    fBox (a, formulaRecNat fVar fBot fImp fBox fAll a (n / 5))
  else
    have hlt4 : n / 5 < n := by omega
    fAll (a, formulaRecNat fVar fBot fImp fBox fAll a (n / 5))
termination_by n

private lemma primrec_formula_rec {α σ : Type*} [Primcodable α] [Primcodable σ]
    (f : α × Formula ℕ → σ)
    (fVar : α × ℕ → σ) (fBot : α → σ) (fImp : α × (σ × σ) → σ)
    (fBox : α × σ → σ) (fAll : α × σ → σ)
    (hVar : Primrec fVar) (hBot : Primrec fBot) (hImp : Primrec fImp)
    (hBox : Primrec fBox) (hAll : Primrec fAll)
    (hEqVar : ∀ a p, f (a, .var p) = fVar (a, p))
    (hEqBot : ∀ a, f (a, .bot) = fBot a)
    (hEqImp : ∀ a φ ψ, f (a, .imp φ ψ) = fImp (a, (f (a, φ), f (a, ψ))))
    (hEqBox : ∀ a φ, f (a, .box φ) = fBox (a, f (a, φ)))
    (hEqAll : ∀ a φ, f (a, .all φ) = fAll (a, f (a, φ))) :
    Primrec f := by
  let F := formulaRecNat fVar fBot fImp fBox fAll
  let getAt : (α × List σ) × ℕ → σ := fun p ↦ (p.1.2[p.2]?).getD (fBot p.1.1)
  have hgetAt : Primrec getAt :=
    Primrec.option_getD.comp
      (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
      (hBot.comp (Primrec.fst.comp Primrec.fst))
  let step : α → List σ → Option σ := fun a L ↦
    let n := L.length; let q := n / 5
    some <|
      cond (n % 5 == 0) (fBot a) <| cond (n % 5 == 1) (fVar (a, q)) <|
      cond (n % 5 == 2) (fImp (a, (getAt ((a, L), q.unpair.1), getAt ((a, L), q.unpair.2)))) <|
      cond (n % 5 == 3) (fBox (a, getAt ((a, L), q))) (fAll (a, getAt ((a, L), q)))
  have hstep : Primrec₂ step := by
    have hq : Primrec fun p : α × List σ ↦ p.2.length / 5 :=
      Primrec.nat_div.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 5)
    have hm : Primrec fun p : α × List σ ↦ p.2.length % 5 :=
      Primrec.nat_mod.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 5)
    exact Primrec.option_some.comp <|
      Primrec.cond (Primrec.beq.comp hm (Primrec.const 0)) (hBot.comp Primrec.fst) <|
      Primrec.cond (Primrec.beq.comp hm (Primrec.const 1))
        (hVar.comp (Primrec.pair Primrec.fst hq)) <|
      Primrec.cond (Primrec.beq.comp hm (Primrec.const 2))
        (hImp.comp (Primrec.pair Primrec.fst (Primrec.pair
          (hgetAt.comp (Primrec.pair Primrec.id (Primrec.fst.comp (Primrec.unpair.comp hq))))
          (hgetAt.comp (Primrec.pair Primrec.id (Primrec.snd.comp (Primrec.unpair.comp hq))))))) <|
      Primrec.cond (Primrec.beq.comp hm (Primrec.const 3))
        (hBox.comp (Primrec.pair Primrec.fst (hgetAt.comp (Primrec.pair Primrec.id hq))))
        (hAll.comp (Primrec.pair Primrec.fst (hgetAt.comp (Primrec.pair Primrec.id hq))))
  have hF : Primrec₂ F := Primrec.nat_strong_rec F hstep fun a n ↦ by
    dsimp only [step, F]; congr 1
    have hlen : ((List.range n).map (formulaRecNat fVar fBot fImp fBox fAll a)).length = n := by
      simp
    have hget : ∀ k < n,
        getAt ((a, (List.range n).map (formulaRecNat fVar fBot fImp fBox fAll a)), k) =
          formulaRecNat fVar fBot fImp fBox fAll a k := fun k hk ↦ by simp [getAt, hk]
    rw [hlen]; conv_rhs => rw [formulaRecNat]
    split_ifs with h0 h1 h2 h3
    · simp [h0]
    · simp [h1]
    · have hlt1 : (n / 5).unpair.1 < n := by have := Nat.unpair_left_le (n / 5); omega
      have hlt2 : (n / 5).unpair.2 < n := by have := Nat.unpair_right_le (n / 5); omega
      simp [h2, hget _ hlt1, hget _ hlt2]
    · simp [h3, hget (n / 5) (by omega)]
    · have h4 : n % 5 = 4 := by omega
      simp [h4, hget (n / 5) (by omega)]
  have hF_enc : ∀ a φ, F a (Encodable.encode φ) = f (a, φ) := fun a φ ↦ by
    induction φ with
    | bot => dsimp only [F]; rw [formulaRecNat]; simp [Encodable.encode, encodeFormula, hEqBot]
    | var p =>
      dsimp only [F]; rw [formulaRecNat]
      simp [Encodable.encode, encodeFormula, mod_five_add p 1 (by omega),
        div_five_add p 1 (by omega), hEqVar]
    | imp ψ χ ihψ ihχ =>
      dsimp only [F]; rw [formulaRecNat]
      simp only [Encodable.encode, encodeFormula, mod_five_add _ 2 (by omega),
        div_five_add _ 2 (by omega), Nat.unpair_pair, OfNat.ofNat_ne_zero, ↓reduceDIte,
        Nat.reduceEqDiff, hEqImp]
      exact congrArg (fun p ↦ fImp (a, p)) (Prod.ext ihψ ihχ)
    | box ψ ih =>
      dsimp only [F]; rw [formulaRecNat]
      simp only [Encodable.encode, encodeFormula, mod_five_add _ 3 (by omega),
        div_five_add _ 3 (by omega), OfNat.ofNat_ne_zero, ↓reduceDIte, Nat.reduceEqDiff, hEqBox]
      exact congrArg (fun x ↦ fBox (a, x)) ih
    | all ψ ih =>
      dsimp only [F]; rw [formulaRecNat]
      simp only [Encodable.encode, encodeFormula, mod_five_add _ 4 (by omega),
        div_five_add _ 4 (by omega), OfNat.ofNat_ne_zero, ↓reduceDIte, Nat.reduceEqDiff, hEqAll]
      exact congrArg (fun x ↦ fAll (a, x)) ih
  exact (hF.comp Primrec.fst (Primrec.encode.comp Primrec.snd)).of_eq fun ⟨a, φ⟩ ↦ hF_enc a φ

private lemma primrec_size : Primrec (Formula.size : Formula ℕ → ℕ) :=
  (primrec_formula_rec (fun p : Unit × Formula ℕ ↦ p.2.size)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun p ↦ p.2.1 + p.2.2 + 1) (fun p ↦ p.2 + 1) (fun p ↦ p.2 + 1)
    (Primrec.const 1) (Primrec.const 1)
    (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd)))
    (Primrec.succ.comp Primrec.snd) (Primrec.succ.comp Primrec.snd)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).comp
    (Primrec.pair (Primrec.const ()) Primrec.id)

private lemma primrec_varBound : Primrec varBound :=
  (primrec_formula_rec (fun p : Unit × Formula ℕ ↦ varBound p.2)
    (fun p ↦ p.2 + 1) (fun _ ↦ 0) (fun p ↦ max p.2.1 p.2.2) (fun p ↦ p.2) (fun p ↦ p.2)
    (Primrec.succ.comp Primrec.snd) (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    Primrec.snd Primrec.snd
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)).comp
    (Primrec.pair (Primrec.const ()) Primrec.id)

private lemma primrec_finiteDepthBound : Primrec₂ finiteDepthBound := by
  have hInner : Primrec₂ fun (kp : ℕ × ℕ) (d : ℕ) ↦ innerBoundFn kp.1 kp.2 d :=
    (Primrec.nat_rec (Primrec.const 1)
      (Primrec.nat_mul.comp
        (primrec_nat_pow.comp (Primrec.const 2) (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_mul.comp
          (primrec_nat_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst))
          (primrec_nat_pow.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)))).to₂).of_eq
      fun _ d ↦ by induction d with | zero => rfl | succ d ih => simp [innerBoundFn, ih]
  have hOuter : Primrec₂ fun (nk : ℕ × ℕ) (c : ℕ) ↦ outerBoundFn nk.1 nk.2 c := by
    have hm : Primrec fun q : (ℕ × ℕ) × (ℕ × ℕ) ↦ innerBoundFn q.1.2 q.2.2 q.1.1 :=
      hInner.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)
    exact (Primrec.nat_rec (Primrec.const 1)
      (Primrec.nat_mul.comp hm (primrec_nat_pow.comp (Primrec.const 2) hm)).to₂).of_eq
      fun _ c ↦ by induction c with | zero => rfl | succ c ih => simp [outerBoundFn, ih]
  exact (hOuter.comp Primrec.id Primrec.fst).to₂.of_eq fun n k ↦
    (finiteDepthBound_eq_outerBoundFn n k).symm

private lemma primrec_evalTruthList :
    Primrec fun p : ((ℕ × ℕ) × (ℕ × ℕ)) × Formula ℕ ↦
      evalTruthList p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2 := by
  have hm : Primrec fun ctx : (ℕ × ℕ) × (ℕ × ℕ) ↦ ctx.1.1 := Primrec.fst.comp Primrec.fst
  have hr : Primrec fun ctx : (ℕ × ℕ) × (ℕ × ℕ) ↦ ctx.1.2 := Primrec.snd.comp Primrec.fst
  have he : Primrec fun ctx : (ℕ × ℕ) × (ℕ × ℕ) ↦ ctx.2.1 := Primrec.fst.comp Primrec.snd
  have hv : Primrec fun ctx : (ℕ × ℕ) × (ℕ × ℕ) ↦ ctx.2.2 := Primrec.snd.comp Primrec.snd
  let fVar : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ → List Bool := fun p ↦
    (List.range p.1.1.1).map fun x ↦ bitAt p.1.2.2 (p.2 * p.1.1.1 + x)
  let fBot : (ℕ × ℕ) × (ℕ × ℕ) → List Bool := fun ctx ↦ (List.range ctx.1.1).map fun _ ↦ false
  let fImp : ((ℕ × ℕ) × (ℕ × ℕ)) × (List Bool × List Bool) → List Bool := fun p ↦
    (List.range p.1.1.1).map fun x ↦ !p.2.1.getD x false || p.2.2.getD x false
  let fMod (sel : (ℕ × ℕ) × (ℕ × ℕ) → ℕ) : ((ℕ × ℕ) × (ℕ × ℕ)) × List Bool → List Bool := fun p ↦
    (List.range p.1.1.1).map fun x ↦
      allLt p.1.1.1 fun y ↦ !bitAt (sel p.1) (x * p.1.1.1 + y) || p.2.getD y false
  have hVar : Primrec fVar :=
    primrec_mapRange (hm.comp Primrec.fst) <|
      primrec_relBit (hm.comp (Primrec.fst.comp Primrec.fst))
        (hv.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hBot : Primrec fBot := primrec_mapRange hm (Primrec.const false)
  have hImp : Primrec fImp :=
    primrec_mapRange (hm.comp Primrec.fst) <| Primrec.or.comp
      (Primrec.not.comp ((Primrec.list_getD false).comp
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd))
      ((Primrec.list_getD false).comp
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
  have hMod : ∀ (sel : (ℕ × ℕ) × (ℕ × ℕ) → ℕ), Primrec sel → Primrec (fMod sel) := fun sel hs ↦
    primrec_mapRange (hm.comp Primrec.fst) <|
      primrec_allLt (hm.comp (Primrec.fst.comp Primrec.fst)) <| Primrec.or.comp
        (Primrec.not.comp (primrec_relBit
          (hm.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (hs.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.fst) Primrec.snd))
        ((Primrec.list_getD false).comp
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
  exact primrec_formula_rec _ fVar fBot fImp (fMod (·.1.2)) (fMod (·.2.1))
    hVar hBot hImp (hMod _ hr) (hMod _ he)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private lemma primrec_isCodeRefl : Primrec fun p : ℕ × ℕ ↦ isCodeRefl p.1 p.2 :=
  primrec_allLt Primrec.fst <|
    primrec_relBit (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
      Primrec.snd Primrec.snd

private lemma primrec_isCodeIrrefl : Primrec fun p : ℕ × ℕ ↦ isCodeIrrefl p.1 p.2 :=
  primrec_allLt Primrec.fst <| Primrec.not.comp <|
    primrec_relBit (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
      Primrec.snd Primrec.snd

private lemma primrec_isCodeSymm : Primrec fun p : ℕ × ℕ ↦ isCodeSymm p.1 p.2 := by
  have hm := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)))
  have hr := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)))
  have ha := Primrec.snd.comp (Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ))
  exact primrec_allLt Primrec.fst <| primrec_allLt (Primrec.fst.comp Primrec.fst) <|
    Primrec.or.comp (Primrec.not.comp (primrec_relBit hm hr ha Primrec.snd))
      (primrec_relBit hm hr Primrec.snd ha)

private lemma primrec_isCodeTrans : Primrec fun p : ℕ × ℕ ↦ isCodeTrans p.1 p.2 := by
  have hp := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst (α := ((ℕ × ℕ) × ℕ) × ℕ) (β := ℕ)))
  have hm := Primrec.fst.comp hp; have hr := Primrec.snd.comp hp
  have ha := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst (α := ((ℕ × ℕ) × ℕ) × ℕ) (β := ℕ)))
  have hb := Primrec.snd.comp (Primrec.fst (α := ((ℕ × ℕ) × ℕ) × ℕ) (β := ℕ))
  exact primrec_allLt Primrec.fst <| primrec_allLt (Primrec.fst.comp Primrec.fst) <|
    primrec_allLt (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) <|
      Primrec.or.comp (Primrec.not.comp (Primrec.and.comp
        (primrec_relBit hm hr ha hb) (primrec_relBit hm hr hb Primrec.snd)))
        (primrec_relBit hm hr ha Primrec.snd)

private lemma primrec_isCodeAntisymm : Primrec fun p : ℕ × ℕ ↦ isCodeAntisymm p.1 p.2 := by
  have hm := Primrec.fst.comp (Primrec.fst.comp (Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)))
  have hr := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ)))
  have ha := Primrec.snd.comp (Primrec.fst (α := (ℕ × ℕ) × ℕ) (β := ℕ))
  exact primrec_allLt Primrec.fst <| primrec_allLt (Primrec.fst.comp Primrec.fst) <|
    Primrec.or.comp (Primrec.not.comp (Primrec.and.comp
      (primrec_relBit hm hr ha Primrec.snd) (primrec_relBit hm hr Primrec.snd ha)))
      (Primrec.beq.comp ha Primrec.snd)

private lemma primrec_isCodeEquiv : Primrec fun p : ℕ × ℕ ↦ isCodeEquiv p.1 p.2 :=
  Primrec.and.comp (Primrec.and.comp primrec_isCodeRefl primrec_isCodeSymm) primrec_isCodeTrans

private lemma primrec_isCodeLeftComm :
    Primrec fun p : (ℕ × ℕ) × ℕ ↦ isCodeLeftComm p.1.1 p.1.2 p.2 := by
  have hp := Primrec.fst.comp (Primrec.fst.comp
    (Primrec.fst (α := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) (β := ℕ)))
  have hm := Primrec.fst.comp (Primrec.fst.comp hp)
  have hr := Primrec.snd.comp (Primrec.fst.comp hp)
  have he := Primrec.snd.comp hp
  have ha := Primrec.snd.comp (Primrec.fst.comp
    (Primrec.fst (α := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) (β := ℕ)))
  have hb := Primrec.snd.comp (Primrec.fst (α := (((ℕ × ℕ) × ℕ) × ℕ) × ℕ) (β := ℕ))
  have hany := primrec_anyLt hm <| Primrec.and.comp
    (primrec_relBit (hm.comp Primrec.fst) (hr.comp Primrec.fst) (ha.comp Primrec.fst) Primrec.snd)
    (primrec_relBit (hm.comp Primrec.fst) (he.comp Primrec.fst)
      Primrec.snd (Primrec.snd.comp Primrec.fst))
  exact primrec_allLt (Primrec.fst.comp Primrec.fst) <|
    primrec_allLt (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) <|
    primrec_allLt (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))) <|
      Primrec.or.comp (Primrec.not.comp (Primrec.and.comp
        (primrec_relBit hm he ha hb) (primrec_relBit hm hr hb Primrec.snd))) hany

private lemma primrec_isCodeClean :
    Primrec fun p : (ℕ × ℕ) × ℕ ↦ isCodeClean p.1.1 p.1.2 p.2 := by
  have hp := Primrec.fst.comp (Primrec.fst (α := ((ℕ × ℕ) × ℕ) × ℕ) (β := ℕ))
  have hm := Primrec.fst.comp (Primrec.fst.comp hp)
  have hr := Primrec.snd.comp (Primrec.fst.comp hp)
  have he := Primrec.snd.comp hp
  have ha := Primrec.snd.comp (Primrec.fst (α := ((ℕ × ℕ) × ℕ) × ℕ) (β := ℕ))
  exact primrec_allLt (Primrec.fst.comp Primrec.fst) <|
    primrec_allLt (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) <|
      Primrec.or.comp (Primrec.not.comp (Primrec.and.comp
        (primrec_relBit hm he ha Primrec.snd) (primrec_relBit hm hr ha Primrec.snd)))
        (Primrec.beq.comp ha Primrec.snd)

private lemma primrec_isCodeMGrzB :
    Primrec fun p : (ℕ × ℕ) × ℕ ↦ isCodeMGrzB p.1.1 p.1.2 p.2 := by
  have hm := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
  have hr := Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
  have hmr := Primrec.pair hm hr
  have hrc := primrec_isCodeLeftComm.comp (Primrec.pair (Primrec.pair hm Primrec.snd) hr)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (primrec_isCodeEquiv.comp (Primrec.pair hm Primrec.snd)) primrec_isCodeLeftComm) hrc)
    (primrec_isCodeRefl.comp hmr)) (primrec_isCodeTrans.comp hmr))
    (primrec_isCodeAntisymm.comp hmr)

private lemma primrec_isCodeMPlusGrzB :
    Primrec fun p : (ℕ × ℕ) × ℕ ↦ isCodeMPlusGrzB p.1.1 p.1.2 p.2 :=
  Primrec.and.comp primrec_isCodeMGrzB primrec_isCodeClean

private lemma primrec_isCodeMGLB :
    Primrec fun p : (ℕ × ℕ) × ℕ ↦ isCodeMGLB p.1.1 p.1.2 p.2 := by
  have hm := Primrec.fst.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
  have hr := Primrec.snd.comp (Primrec.fst (α := ℕ × ℕ) (β := ℕ))
  have hmr := Primrec.pair hm hr
  have hrc := primrec_isCodeLeftComm.comp (Primrec.pair (Primrec.pair hm Primrec.snd) hr)
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (primrec_isCodeEquiv.comp (Primrec.pair hm Primrec.snd)) primrec_isCodeLeftComm) hrc)
    (primrec_isCodeIrrefl.comp hmr)) (primrec_isCodeTrans.comp hmr)

private lemma primrec_decideBounded {frameCheck : ℕ → ℕ → ℕ → Bool} {B : Formula ℕ → ℕ}
    (hfc : Primrec fun p : (ℕ × ℕ) × ℕ ↦ frameCheck p.1.1 p.1.2 p.2) (hB : Primrec B) :
    Primrec fun φ ↦ decideBounded frameCheck (B φ) φ := by
  have hX := by
    have hφ := Primrec.fst.comp (Primrec.fst.comp
      (Primrec.fst.comp (Primrec.fst (α := (((Formula ℕ × ℕ) × ℕ) × ℕ)) (β := ℕ))))
    have hm := Primrec.snd.comp (Primrec.fst.comp
      (Primrec.fst.comp (Primrec.fst (α := (((Formula ℕ × ℕ) × ℕ) × ℕ)) (β := ℕ))))
    have hr := Primrec.snd.comp (Primrec.fst.comp
      (Primrec.fst (α := (((Formula ℕ × ℕ) × ℕ) × ℕ)) (β := ℕ)))
    have he := Primrec.snd.comp (Primrec.fst (α := (((Formula ℕ × ℕ) × ℕ) × ℕ)) (β := ℕ))
    have hL := primrec_evalTruthList.comp
      (Primrec.pair (Primrec.pair (Primrec.pair hm hr) (Primrec.pair he Primrec.snd)) hφ)
    exact primrec_allLt hm ((Primrec.list_getD false).comp (hL.comp Primrec.fst) Primrec.snd)
  have hV := Primrec.or.comp
    (Primrec.not.comp (hfc.comp (Primrec.pair
      (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.snd.comp Primrec.fst)) Primrec.snd)))
    (primrec_allLt (primrec_nat_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp
      (primrec_varBound.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))) hX)
  have hE := primrec_allLt (primrec_nat_pow.comp (Primrec.const 2)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))) hV
  have hR := primrec_allLt (primrec_nat_pow.comp (Primrec.const 2)
    (Primrec.nat_mul.comp Primrec.snd Primrec.snd)) hE
  exact primrec_allLt (Primrec.succ.comp hB) hR

/-- `decideMGrzB` is primitive recursive. -/
theorem primrec_decideMGrzB : Primrec decideMGrzB :=
  primrec_decideBounded primrec_isCodeMGrzB <|
    primrec_finiteDepthBound.comp
      (primrec_nat_pow.comp (Primrec.const 2)
        (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) primrec_size)))
      primrec_size

/-- `decideMPlusGrzB` is primitive recursive. -/
theorem primrec_decideMPlusGrzB : Primrec decideMPlusGrzB :=
  primrec_decideBounded primrec_isCodeMPlusGrzB <|
    primrec_finiteDepthBound.comp
      (primrec_nat_pow.comp (Primrec.const 2) (Primrec.succ.comp primrec_size))
      primrec_size

/-- `decideMGLB` is primitive recursive. -/
theorem primrec_decideMGLB : Primrec decideMGLB :=
  primrec_decideBounded primrec_isCodeMGLB <|
    primrec_finiteDepthBound.comp
      (primrec_nat_pow.comp (Primrec.const 2) (Primrec.succ.comp primrec_size))
      primrec_size

/-- `decideMGrzB` is computable (Theorem 5.4 `\label{decidable}`). -/
theorem computable_decideMGrzB : Computable decideMGrzB := primrec_decideMGrzB.to_comp

/-- `decideMPlusGrzB` is computable (Theorem 5.4 `\label{decidable}`). -/
theorem computable_decideMPlusGrzB : Computable decideMPlusGrzB := primrec_decideMPlusGrzB.to_comp

/-- `decideMGLB` is computable (Theorem 5.4 `\label{decidable}`). -/
theorem computable_decideMGLB : Computable decideMGLB := primrec_decideMGLB.to_comp

/-- Derivability in $\mathbf{MGrzB}$ is a primitive recursive predicate. -/
theorem primrecPred_derives_mgrzb : PrimrecPred (Derives MGrzBAxioms) :=
  ⟨decidablePred_mgrzb, primrec_decideMGrzB.of_eq fun φ ↦
    Bool.eq_iff_iff.mpr <| by
      rw [decideMGrzB_eq_true_iff, @decide_eq_true_eq _ (decidablePred_mgrzb φ)]⟩

/-- Derivability in $\mathbf{M}^+\mathbf{GrzB}$ is a primitive recursive predicate. -/
theorem primrecPred_derives_mplusgrzb : PrimrecPred (Derives MPlusGrzBAxioms) :=
  ⟨decidablePred_mplusgrzb, primrec_decideMPlusGrzB.of_eq fun φ ↦
    Bool.eq_iff_iff.mpr <| by
      rw [decideMPlusGrzB_eq_true_iff, @decide_eq_true_eq _ (decidablePred_mplusgrzb φ)]⟩

/-- Derivability in $\mathbf{MGLB}$ is a primitive recursive predicate. -/
theorem primrecPred_derives_mglb : PrimrecPred (Derives MGLBAxioms) :=
  ⟨decidablePred_mglb, primrec_decideMGLB.of_eq fun φ ↦
    Bool.eq_iff_iff.mpr <| by
      rw [decideMGLB_eq_true_iff, @decide_eq_true_eq _ (decidablePred_mglb φ)]⟩

/-- Theorem 5.4 (`\label{decidable}`, part 1): $\mathbf{MGrzB}$ is formally decidable
(`ComputablePred`). -/
theorem computablePred_derives_mgrzb : ComputablePred (Derives MGrzBAxioms) :=
  primrecPred_derives_mgrzb.computablePred

/-- Theorem 5.4 (`\label{decidable}`, part 2): $\mathbf{M}^+\mathbf{GrzB}$ is formally decidable
(`ComputablePred`). -/
theorem computablePred_derives_mplusgrzb : ComputablePred (Derives MPlusGrzBAxioms) :=
  primrecPred_derives_mplusgrzb.computablePred

/-- Theorem 5.4 (`\label{decidable}`, part 3): $\mathbf{MGLB}$ is formally decidable
(`ComputablePred`). -/
theorem computablePred_derives_mglb : ComputablePred (Derives MGLBAxioms) :=
  primrecPred_derives_mglb.computablePred

end FormalComputability

end Papers.arxiv_2512_09381
