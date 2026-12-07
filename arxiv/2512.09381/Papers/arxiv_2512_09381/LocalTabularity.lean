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
public import Papers.arxiv_2512_09381.CanonicalModel
public import Papers.arxiv_2512_09381.FiniteDepthCompleteness

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
# Local Tabularity, Finite p-Morphic Images, and Finite-Depth Translations (`arXiv:2512.09381`)

Uniform finite p-morphic images for finite-depth $\mathbf{MGrz}$- and $\mathbf{MGL}$-frames
(`exists_finite_pMorphism_mgrz_depthLe`, `exists_finite_pMorphism_mgl_depthLe`), the finite model
property and local tabularity of $\mathbf{MGrz}[n]$ and $\mathbf{MGL}[n]$ for every $n \ge 1$,
and the finite-depth splitting translations
$\mathbf{M}^+\mathbf{Grz}[n] \hookrightarrow \mathbf{MGL}[n]$ and
$\mathbf{M}^+\mathbf{GrzB}[n] \hookrightarrow \mathbf{MGLB}[n]$.

## Main declarations

- `finiteDepthBound`, `exists_finite_pMorphism_mgrz_depthLe`,
  `exists_finite_pMorphism_mgl_depthLe`, `fmp_mgrz_depthLe`, `fmp_mgrzb_depthLe`,
  `fmp_mplusgrz_depthLe`, `fmp_mplusgrzb_depthLe`, `fmp_mgl_depthLe`, `fmp_mglb_depthLe`: uniform
  finite p-morphic images and finite model properties.
- `FormulaK`, `provEquivSetoid`, `IsLocallyTabular`, `IsLocallyTabular.of_subset`,
  `isLocallyTabular_mgrz_withDepth`, `isLocallyTabular_mgl_withDepth`,
  `isLocallyTabular_mgrzb_withDepth`, `isLocallyTabular_mplusgrz_withDepth`,
  `isLocallyTabular_mplusgrzb_withDepth`, `isLocallyTabular_mglb_withDepth`: local tabularity of
  $\mathbf{MGrz}[n]$, $\mathbf{MGL}[n]$, and their extensions.
- `splitTrans_mem_mgl_withDepth_of_mem_mplusgrz_withDepth`,
  `splitTrans_mem_mglb_withDepth_of_mem_mplusgrzb_withDepth`,
  `mem_mplusgrz_withDepth_of_splitTrans_mem_mgl_withDepth`,
  `mem_mplusgrzb_withDepth_of_splitTrans_mem_mglb_withDepth`,
  `mem_mplusgrz_withDepth_iff_splitTrans`, `mem_mplusgrzb_withDepth_iff_splitTrans`: finite-depth
  splitting translations.

## Source correspondence

Corresponds to `Product_Logics/Product_Logics.tex`
(`arXiv:2512.09381v4`):

- Theorem 3.16 (`\label{locally_finite}`, lines 730–733): `isLocallyTabular_mgrz_withDepth`,
  `isLocallyTabular_mgl_withDepth`.
- Remark 3.17 (`\label{p-morphicimage}`, lines 735–740): `exists_finite_pMorphism_mgrz_depthLe`,
  `exists_finite_pMorphism_mgl_depthLe`.
- Theorem 3.18 (`\label{translation}`, lines 742–764):
  `splitTrans_mem_mgl_withDepth_of_mem_mplusgrz_withDepth`,
  `splitTrans_mem_mglb_withDepth_of_mem_mplusgrzb_withDepth`,
  `mem_mplusgrz_withDepth_of_splitTrans_mem_mgl_withDepth`,
  `mem_mplusgrzb_withDepth_of_splitTrans_mem_mglb_withDepth`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_09381

universe u

/-! ### Uniform Finite p-Morphic Images and Finite Model Property -/

section FinitePMorphicImage

private def InnerSpace (k : ℕ) (Prev : Type) : ℕ → Type
  | 0 => PUnit
  | d + 1 => (Fin k → Bool) × (Prev → Bool) × (InnerSpace k Prev d → Bool)

private instance instFiniteInnerSpace {k : ℕ} {Prev : Type} [Finite Prev] :
    ∀ d : ℕ, Finite (InnerSpace k Prev d)
  | 0 => inferInstanceAs (Finite PUnit)
  | d + 1 => by
    have : Finite (InnerSpace k Prev d) := instFiniteInnerSpace d
    exact inferInstanceAs (Finite ((Fin k → Bool) × (Prev → Bool) × (InnerSpace k Prev d → Bool)))

private def OuterSpace (n k : ℕ) : ℕ → Type
  | 0 => PUnit
  | c + 1 => InnerSpace k (OuterSpace n k c) n × (InnerSpace k (OuterSpace n k c) n → Bool)

private instance instFiniteOuterSpace (n k : ℕ) : ∀ c : ℕ, Finite (OuterSpace n k c)
  | 0 => inferInstanceAs (Finite PUnit)
  | c + 1 => by
    have : Finite (OuterSpace n k c) := instFiniteOuterSpace n k c
    exact inferInstanceAs
      (Finite (InnerSpace k (OuterSpace n k c) n × (InnerSpace k (OuterSpace n k c) n → Bool)))

private def innerBound (k prev : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => 2 ^ k * (2 ^ prev * 2 ^ innerBound k prev d)

private def outerBound (n k : ℕ) : ℕ → ℕ
  | 0 => 1
  | c + 1 => innerBound k (outerBound n k c) n * 2 ^ innerBound k (outerBound n k c) n

private lemma natCard_innerSpace {k : ℕ} {Prev : Type} [Finite Prev] :
    ∀ d : ℕ, Nat.card (InnerSpace k Prev d) = innerBound k (Nat.card Prev) d
  | 0 => by simp [InnerSpace, innerBound]
  | d + 1 => by
    have : Finite (InnerSpace k Prev d) := instFiniteInnerSpace d
    change Nat.card ((Fin k → Bool) × (Prev → Bool) × (InnerSpace k Prev d → Bool)) = _
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun,
      Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card, Fintype.card_fin,
      natCard_innerSpace d]
    rfl

private lemma natCard_outerSpace (n k : ℕ) :
    ∀ c : ℕ, Nat.card (OuterSpace n k c) = outerBound n k c
  | 0 => by simp [OuterSpace, outerBound]
  | c + 1 => by
    have : Finite (OuterSpace n k c) := instFiniteOuterSpace n k c
    change Nat.card
      (InnerSpace k (OuterSpace n k c) n × (InnerSpace k (OuterSpace n k c) n → Bool)) = _
    rw [Nat.card_prod, Nat.card_fun, natCard_innerSpace n, natCard_outerSpace n k c]
    simp [outerBound]

/-- Explicit uniform upper bound `finiteDepthBound n k` on the cardinality of the finite
p-morphic image of any depth-`≤ n` `MGrz`- or `MGL`-frame preserving `k` variables. -/
def finiteDepthBound (n k : ℕ) : ℕ :=
  Nat.rec 1 (fun _ prev ↦
    let m := Nat.rec 1 (fun _ s ↦ 2 ^ k * (2 ^ prev * 2 ^ s)) n
    m * 2 ^ m) n

/-- Definitional expansion of `finiteDepthBound`. -/
lemma finiteDepthBound_def (n k : ℕ) :
    finiteDepthBound n k = Nat.rec 1 (fun _ prev ↦
      let m := Nat.rec 1 (fun _ s ↦ 2 ^ k * (2 ^ prev * 2 ^ s)) n
      m * 2 ^ m) n := rfl

private lemma outerBound_eq_finiteDepthBound (n k : ℕ) :
    outerBound n k n = finiteDepthBound n k := by
  have h1 : ∀ (prev d : ℕ), innerBound k prev d =
      Nat.rec 1 (fun _ s ↦ 2 ^ k * (2 ^ prev * 2 ^ s)) d := by
    intro prev d; induction d with | zero => rfl | succ d ih => simp [innerBound, ih]
  have h2 : ∀ c : ℕ, outerBound n k c =
      Nat.rec 1 (fun _ prev ↦
        let m := Nat.rec 1 (fun _ s ↦ 2 ^ k * (2 ^ prev * 2 ^ s)) n
        m * 2 ^ m) c := by
    intro c; induction c with | zero => rfl | succ c ih => simp [outerBound, ih, h1]
  exact h2 n

private noncomputable def innerSig (F : TwoFrame.{u}) {k : ℕ} (val : F.World → Fin k → Bool)
    {Prev : Type} (prev : F.World → Prev) : ∀ d : ℕ, F.World → InnerSpace k Prev d
  | 0, _ => PUnit.unit
  | d + 1, x => by
    classical
    exact (val x,
      fun p ↦ decide (∃ y : F.World, F.R x y ∧ ¬ F.E x y ∧ prev y = p),
      fun q ↦ decide (∃ y : F.World, F.R x y ∧ F.E x y ∧ x ≠ y ∧ innerSig F val prev d y = q))

private noncomputable def outerSig (F : TwoFrame.{u}) (n : ℕ) {k : ℕ}
    (val : F.World → Fin k → Bool) : ∀ c : ℕ, F.World → OuterSpace n k c
  | 0, _ => PUnit.unit
  | c + 1, x => by
    classical
    let τ := innerSig F val (outerSig F n val c) n
    exact (τ x, fun q ↦ decide (∃ u : F.World, F.E x u ∧ τ u = q))

private lemma innerSig_succ_eq_iff (F : TwoFrame.{u}) {k : ℕ} (val : F.World → Fin k → Bool)
    {Prev : Type} (prev : F.World → Prev) (d : ℕ) (x x' : F.World) :
    innerSig F val prev (d + 1) x = innerSig F val prev (d + 1) x' ↔
      val x = val x' ∧
      (∀ p : Prev, (∃ y, F.R x y ∧ ¬ F.E x y ∧ prev y = p) ↔
        ∃ y', F.R x' y' ∧ ¬ F.E x' y' ∧ prev y' = p) ∧
      (∀ q : InnerSpace k Prev d,
        (∃ y, F.R x y ∧ F.E x y ∧ x ≠ y ∧ innerSig F val prev d y = q) ↔
        ∃ y', F.R x' y' ∧ F.E x' y' ∧ x' ≠ y' ∧ innerSig F val prev d y' = q) := by
  classical
  change (val x, _, _) = (val x', _, _) ↔ _
  rw [Prod.mk.injEq, Prod.mk.injEq]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · simp only [funext_iff, decide_eq_decide]
  · simp only [funext_iff, decide_eq_decide]

private lemma outerSig_succ_eq_iff (F : TwoFrame.{u}) (n : ℕ) {k : ℕ}
    (val : F.World → Fin k → Bool) (c : ℕ) (x x' : F.World) :
    outerSig F n val (c + 1) x = outerSig F n val (c + 1) x' ↔
      innerSig F val (outerSig F n val c) n x = innerSig F val (outerSig F n val c) n x' ∧
      (∀ q : InnerSpace k (OuterSpace n k c) n,
        (∃ u, F.E x u ∧ innerSig F val (outerSig F n val c) n u = q) ↔
        ∃ u', F.E x' u' ∧ innerSig F val (outerSig F n val c) n u' = q) := by
  classical
  change (innerSig F val (outerSig F n val c) n x, _) =
    (innerSig F val (outerSig F n val c) n x', _) ↔ _
  rw [Prod.mk.injEq]
  exact and_congr Iff.rfl (by simp only [funext_iff, decide_eq_decide])

private lemma innerSig_mono_prev {F : TwoFrame.{u}} {k : ℕ} {val : F.World → Fin k → Bool}
    {P₁ P₀ : Type} {p₁ : F.World → P₁} {p₀ : F.World → P₀}
    (hp : ∀ y y', p₁ y = p₁ y' → p₀ y = p₀ y') :
    ∀ (d : ℕ) (x x' : F.World),
      innerSig F val p₁ d x = innerSig F val p₁ d x' →
      innerSig F val p₀ d x = innerSig F val p₀ d x'
  | 0, _, _, _ => rfl
  | d + 1, x, x', h => by
    rw [innerSig_succ_eq_iff] at h ⊢
    refine ⟨h.1, fun p ↦ ⟨?_, ?_⟩, fun q ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨y, hxy, hnE, rfl⟩
      obtain ⟨y', hx'y', hnE', hy'⟩ := (h.2.1 (p₁ y)).mp ⟨y, hxy, hnE, rfl⟩
      exact ⟨y', hx'y', hnE', (hp y y' hy'.symm).symm⟩
    · rintro ⟨y', hx'y', hnE', rfl⟩
      obtain ⟨y, hxy, hnE, hy⟩ := (h.2.1 (p₁ y')).mpr ⟨y', hx'y', hnE', rfl⟩
      exact ⟨y, hxy, hnE, hp y y' hy⟩
    · rintro ⟨y, hxy, hE, hne, rfl⟩
      obtain ⟨y', hx'y', hE', hne', hy'⟩ :=
        (h.2.2 (innerSig F val p₁ d y)).mp ⟨y, hxy, hE, hne, rfl⟩
      exact ⟨y', hx'y', hE', hne', (innerSig_mono_prev hp d y y' hy'.symm).symm⟩
    · rintro ⟨y', hx'y', hE', hne', rfl⟩
      obtain ⟨y, hxy, hE, hne, hy⟩ :=
        (h.2.2 (innerSig F val p₁ d y')).mpr ⟨y', hx'y', hE', hne', rfl⟩
      exact ⟨y, hxy, hE, hne, innerSig_mono_prev hp d y y' hy⟩

private lemma outerSig_mono_c {F : TwoFrame.{u}} {n k : ℕ} {val : F.World → Fin k → Bool} :
    ∀ (c : ℕ) (x x' : F.World),
      outerSig F n val (c + 1) x = outerSig F n val (c + 1) x' →
      outerSig F n val c x = outerSig F n val c x'
  | 0, _, _, _ => rfl
  | c + 1, x, x', h => by
    have ih : ∀ y y', outerSig F n val (c + 1) y = outerSig F n val (c + 1) y' →
        outerSig F n val c y = outerSig F n val c y' := outerSig_mono_c c
    rw [outerSig_succ_eq_iff] at h ⊢
    refine ⟨innerSig_mono_prev ih n x x' h.1, fun q ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨u, hxu, rfl⟩
      obtain ⟨u', hx'u', hu'⟩ :=
        (h.2 (innerSig F val (outerSig F n val (c + 1)) n u)).mp ⟨u, hxu, rfl⟩
      exact ⟨u', hx'u', (innerSig_mono_prev ih n u u' hu'.symm).symm⟩
    · rintro ⟨u', hx'u', rfl⟩
      obtain ⟨u, hxu, hu⟩ :=
        (h.2 (innerSig F val (outerSig F n val (c + 1)) n u')).mpr ⟨u', hx'u', rfl⟩
      exact ⟨u, hxu, innerSig_mono_prev ih n u u' hu⟩

private lemma innerSig_stable {F : TwoFrame.{u}} (hA : F.toKripkeFrame.IsAntisymm)
    {n k : ℕ} (hD : F.DepthLe n) (val : F.World → Fin k → Bool)
    {Prev : Type} (prev : F.World → Prev) :
    ∀ (d : ℕ) (x x' : F.World), worldDepth hD x < d →
      innerSig F val prev d x = innerSig F val prev d x' →
      innerSig F val prev (d + 1) x = innerSig F val prev (d + 1) x'
  | 0, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | d + 1, x, x', hlt, h => by
    rw [innerSig_succ_eq_iff] at h ⊢
    refine ⟨h.1, h.2.1, fun q ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨y, hxy, hE, hne, rfl⟩
      have hyd : worldDepth hD y < d := by
        have := worldDepth_lt_of_strict hD hxy fun hyx ↦ hne (hA.antisymm hxy hyx)
        omega
      obtain ⟨y', hx'y', hE', hne', hy'⟩ :=
        (h.2.2 (innerSig F val prev d y)).mp ⟨y, hxy, hE, hne, rfl⟩
      exact ⟨y', hx'y', hE', hne', (innerSig_stable hA hD val prev d y y' hyd hy'.symm).symm⟩
    · rintro ⟨y', hx'y', hE', hne', rfl⟩
      obtain ⟨y, hxy, hE, hne, hy⟩ :=
        (h.2.2 (innerSig F val prev d y')).mpr ⟨y', hx'y', hE', hne', rfl⟩
      have hyd : worldDepth hD y < d := by
        have := worldDepth_lt_of_strict hD hxy fun hyx ↦ hne (hA.antisymm hxy hyx)
        omega
      exact ⟨y, hxy, hE, hne, innerSig_stable hA hD val prev d y y' hyd hy⟩

private lemma innerSig_lift_c {F : TwoFrame.{u}} (hMGrz : F.IsMGrzFrame)
    {n k : ℕ} (hD : F.DepthLe n) (val : F.World → Fin k → Bool) (c : ℕ)
    (hOuter : ∀ y y', clusterMinDepth hD y < c →
      outerSig F n val c y = outerSig F n val c y' →
      outerSig F n val (c + 1) y = outerSig F n val (c + 1) y') :
    ∀ (d : ℕ) (z z' : F.World), clusterMinDepth hD z ≤ c →
      innerSig F val (outerSig F n val c) d z = innerSig F val (outerSig F n val c) d z' →
      innerSig F val (outerSig F n val (c + 1)) d z =
        innerSig F val (outerSig F n val (c + 1)) d z'
  | 0, _, _, _, _ => rfl
  | d + 1, z, z', hzc, h => by
    rw [innerSig_succ_eq_iff] at h ⊢
    refine ⟨h.1, fun p ↦ ⟨?_, ?_⟩, fun q ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨y, hzy, hnE, rfl⟩
      have hyc : clusterMinDepth hD y < c := by
        have := clusterMinDepth_lt_of_Q_not_E hMGrz.1 hMGrz.2.2.2.1 hD (TwoFrame.Q_of_R hzy) hnE
        omega
      obtain ⟨y', hz'y', hnE', hy'⟩ :=
        (h.2.1 (outerSig F n val c y)).mp ⟨y, hzy, hnE, rfl⟩
      exact ⟨y', hz'y', hnE', (hOuter y y' hyc hy'.symm).symm⟩
    · rintro ⟨y', hz'y', hnE', rfl⟩
      obtain ⟨y, hzy, hnE, hy⟩ :=
        (h.2.1 (outerSig F n val c y')).mpr ⟨y', hz'y', hnE', rfl⟩
      have hyc : clusterMinDepth hD y < c := by
        have := clusterMinDepth_lt_of_Q_not_E hMGrz.1 hMGrz.2.2.2.1 hD (TwoFrame.Q_of_R hzy) hnE
        omega
      exact ⟨y, hzy, hnE, hOuter y y' hyc hy⟩
    · rintro ⟨y, hzy, hE, hne, rfl⟩
      have hyc : clusterMinDepth hD y ≤ c := (clusterMinDepth_eq_of_E hD hE) ▸ hzc
      obtain ⟨y', hz'y', hE', hne', hy'⟩ :=
        (h.2.2 (innerSig F val (outerSig F n val c) d y)).mp ⟨y, hzy, hE, hne, rfl⟩
      exact ⟨y', hz'y', hE', hne',
        (innerSig_lift_c hMGrz hD val c hOuter d y y' hyc hy'.symm).symm⟩
    · rintro ⟨y', hz'y', hE', hne', rfl⟩
      obtain ⟨y, hzy, hE, hne, hy⟩ :=
        (h.2.2 (innerSig F val (outerSig F n val c) d y')).mpr ⟨y', hz'y', hE', hne', rfl⟩
      have hyc : clusterMinDepth hD y ≤ c := (clusterMinDepth_eq_of_E hD hE) ▸ hzc
      exact ⟨y, hzy, hE, hne, innerSig_lift_c hMGrz hD val c hOuter d y y' hyc hy⟩

private lemma outerSig_stable {F : TwoFrame.{u}} (hMGrz : F.IsMGrzFrame)
    {n k : ℕ} (hD : F.DepthLe n) (val : F.World → Fin k → Bool) :
    ∀ (c : ℕ) (x x' : F.World), clusterMinDepth hD x < c →
      outerSig F n val c x = outerSig F n val c x' →
      outerSig F n val (c + 1) x = outerSig F n val (c + 1) x'
  | 0, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | c + 1, x, x', hlt, h => by
    have hxc : clusterMinDepth hD x ≤ c := Nat.lt_succ_iff.mp hlt
    have hlift := innerSig_lift_c hMGrz hD val c (outerSig_stable hMGrz hD val c) n
    rw [outerSig_succ_eq_iff] at h ⊢
    refine ⟨hlift x x' hxc h.1, fun q ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨u, hxu, rfl⟩
      have huc : clusterMinDepth hD u ≤ c := (clusterMinDepth_eq_of_E hD hxu) ▸ hxc
      obtain ⟨u', hx'u', hu'⟩ :=
        (h.2 (innerSig F val (outerSig F n val c) n u)).mp ⟨u, hxu, rfl⟩
      exact ⟨u', hx'u', (hlift u u' huc hu'.symm).symm⟩
    · rintro ⟨u', hx'u', rfl⟩
      obtain ⟨u, hxu, hu⟩ :=
        (h.2 (innerSig F val (outerSig F n val c) n u')).mpr ⟨u', hx'u', rfl⟩
      have huc : clusterMinDepth hD u ≤ c := (clusterMinDepth_eq_of_E hD hxu) ▸ hxc
      exact ⟨u, hxu, hlift u u' huc hu⟩

private lemma outerSig_eq_props {F : TwoFrame.{u}} (hMGrz : F.IsMGrzFrame)
    {n k : ℕ} (hD : F.DepthLe n) (val : F.World → Fin k → Bool) {x x' : F.World}
    (h : outerSig F n val n x = outerSig F n val n x') :
    val x = val x' ∧
    (∀ y, F.R x y → ¬ F.E x y → ∃ y', F.R x' y' ∧ ¬ F.E x' y' ∧
      outerSig F n val n y = outerSig F n val n y') ∧
    (∀ y, F.R x y → F.E x y → x ≠ y → ∃ y', F.R x' y' ∧ F.E x' y' ∧ x' ≠ y' ∧
      outerSig F n val n y = outerSig F n val n y') ∧
    (∀ u, F.E x u → ∃ u', F.E x' u' ∧ outerSig F n val n u = outerSig F n val n u') := by
  have h1 : outerSig F n val (n + 1) x = outerSig F n val (n + 1) x' :=
    outerSig_stable hMGrz hD val n x x' (clusterMinDepth_spec hD x).2.2 h
  rw [outerSig_succ_eq_iff] at h1
  have h2 : innerSig F val (outerSig F n val n) (n + 1) x =
      innerSig F val (outerSig F n val n) (n + 1) x' :=
    innerSig_stable hMGrz.2.2.2.1 hD val (outerSig F n val n) n x x'
      (worldDepth_spec hD x).2.2 h1.1
  rw [innerSig_succ_eq_iff] at h2
  have clus_eq : ∀ u u', F.E x u → F.E x' u' →
      innerSig F val (outerSig F n val n) n u = innerSig F val (outerSig F n val n) n u' →
      outerSig F n val n u = outerSig F n val n u' := by
    intro u u' hxu hx'u' hu
    apply outerSig_mono_c n
    rw [outerSig_succ_eq_iff]
    refine ⟨hu, fun q ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨w, huw, hwq⟩
      obtain ⟨w', hx'w', hw'q⟩ := (h1.2 q).mp ⟨w, F.E_trans hxu huw, hwq⟩
      exact ⟨w', F.E_trans (F.E_symm hx'u') hx'w', hw'q⟩
    · rintro ⟨w', hu'w', hw'q⟩
      obtain ⟨w, hxw, hwq⟩ := (h1.2 q).mpr ⟨w', F.E_trans hx'u' hu'w', hw'q⟩
      exact ⟨w, F.E_trans (F.E_symm hxu) hxw, hwq⟩
  refine ⟨h2.1, ?_, ?_, ?_⟩
  · intro y hxy hnE
    obtain ⟨y', hx'y', hnE', hy'⟩ := (h2.2.1 (outerSig F n val n y)).mp ⟨y, hxy, hnE, rfl⟩
    exact ⟨y', hx'y', hnE', hy'.symm⟩
  · intro y hxy hE hne
    obtain ⟨y', hx'y', hE', hne', hy'⟩ :=
      (h2.2.2 (innerSig F val (outerSig F n val n) n y)).mp ⟨y, hxy, hE, hne, rfl⟩
    exact ⟨y', hx'y', hE', hne', clus_eq y y' hE hE' hy'.symm⟩
  · intro u hxu
    obtain ⟨u', hx'u', hu'⟩ :=
      (h1.2 (innerSig F val (outerSig F n val n) n u)).mp ⟨u, hxu, rfl⟩
    exact ⟨u', hx'u', clus_eq u u' hxu hx'u' hu'.symm⟩

private lemma worldDepth_le_of_outerSig_eq {F : TwoFrame.{u}} (hMGrz : F.IsMGrzFrame)
    {n k : ℕ} (hD : F.DepthLe n) (val : F.World → Fin k → Bool) :
    ∀ (d : ℕ) (x y : F.World), worldDepth hD x ≤ d →
      outerSig F n val n x = outerSig F n val n y → worldDepth hD y ≤ d := by
  intro d
  induction d with
  | zero =>
    intro x y hx0 hxy
    by_contra hy0
    have hypos : 0 < worldDepth hD y := by omega
    obtain ⟨_, ⟨c, hc0, hc⟩, _⟩ := worldDepth_spec hD y
    let y₁ : F.World := c ⟨1, by omega⟩
    have hstep : F.R y y₁ ∧ ¬ F.R y₁ y := by
      have h0 := hc 0 (by omega)
      have h0eq : c ⟨0, by omega⟩ = y := hc0
      rw [h0eq] at h0
      exact h0
    have hne : y ≠ y₁ := fun heq ↦ hstep.2 (heq ▸ hstep.1)
    have hprops := outerSig_eq_props hMGrz hD val hxy.symm
    have hex : ∃ x₁ : F.World, F.R x x₁ ∧ x ≠ x₁ := by
      by_cases hE : F.E y y₁
      · obtain ⟨x₁, hxx₁, _, hxne, _⟩ := hprops.2.2.1 y₁ hstep.1 hE hne
        exact ⟨x₁, hxx₁, hxne⟩
      · obtain ⟨x₁, hxx₁, hxnE, _⟩ := hprops.2.1 y₁ hstep.1 hE
        exact ⟨x₁, hxx₁, fun heq ↦ hxnE (heq ▸ F.E_refl x)⟩
    obtain ⟨x₁, hxx₁, hxne⟩ := hex
    have := worldDepth_lt_of_strict hD hxx₁ fun hx₁x ↦ hxne (hMGrz.2.2.2.1.antisymm hxx₁ hx₁x)
    omega
  | succ d ih =>
    intro x y hxd hxy
    obtain ⟨_, ⟨c, hc0, hc⟩, _⟩ := worldDepth_spec hD y
    by_cases hy0 : worldDepth hD y = 0
    · omega
    · let y₁ : F.World := c ⟨1, by omega⟩
      have hstep : F.R y y₁ ∧ ¬ F.R y₁ y := by
        have h0 := hc 0 (by omega)
        have h0eq : c ⟨0, by omega⟩ = y := hc0
        rw [h0eq] at h0
        exact h0
      have hne : y ≠ y₁ := fun heq ↦ hstep.2 (heq ▸ hstep.1)
      have hprops := outerSig_eq_props hMGrz hD val hxy.symm
      have hex : ∃ x₁ : F.World, F.R x x₁ ∧ x ≠ x₁ ∧
          outerSig F n val n x₁ = outerSig F n val n y₁ := by
        by_cases hE : F.E y y₁
        · obtain ⟨x₁, hxx₁, _, hxne, heq⟩ := hprops.2.2.1 y₁ hstep.1 hE hne
          exact ⟨x₁, hxx₁, hxne, heq.symm⟩
        · obtain ⟨x₁, hxx₁, hxnE, heq⟩ := hprops.2.1 y₁ hstep.1 hE
          exact ⟨x₁, hxx₁, fun e ↦ hxnE (e ▸ F.E_refl x), heq.symm⟩
      obtain ⟨x₁, hxx₁, hxne, hx₁y1⟩ := hex
      have hx₁_lt : worldDepth hD x₁ < worldDepth hD x :=
        worldDepth_lt_of_strict hD hxx₁ fun hx₁x ↦ hxne (hMGrz.2.2.2.1.antisymm hxx₁ hx₁x)
      have hy1_le : worldDepth hD y₁ ≤ d := ih x₁ y₁ (by omega) hx₁y1
      let cTail : Fin (worldDepth hD y) → F.World := fun i ↦ c ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩
      have hcTail : F.IsStrictChain cTail := fun i hi ↦ hc (i + 1) (Nat.succ_lt_succ hi)
      have hle := (worldDepth_spec hD y₁).1 (worldDepth hD y) cTail (by omega) rfl hcTail
      omega

private lemma worldDepth_eq_of_outerSig_eq {F : TwoFrame.{u}} (hMGrz : F.IsMGrzFrame)
    {n k : ℕ} (hD : F.DepthLe n) (val : F.World → Fin k → Bool) {x y : F.World}
    (h : outerSig F n val n x = outerSig F n val n y) :
    worldDepth hD x = worldDepth hD y :=
  Nat.le_antisymm
    (worldDepth_le_of_outerSig_eq hMGrz hD val (worldDepth hD y) y x le_rfl h.symm)
    (worldDepth_le_of_outerSig_eq hMGrz hD val (worldDepth hD x) x y le_rfl h)

private theorem exists_finite_pMorphism_mgrz_depthLe_aux {n : ℕ} (F : TwoFrame.{u})
    (hMGrz : F.IsMGrzFrame) (hD : F.DepthLe n) (K : Finset ℕ) (v : ℕ → Set F.World) :
    ∃ (G : TwoFrame.{0}) (_ : Fintype G.World) (vG : ℕ → Set G.World) (f : F.World → G.World),
      Fintype.card G.World ≤ finiteDepthBound n K.card ∧
      F.IsPMorphism G f ∧ Function.Surjective f ∧
      (∀ x y : F.World, F.R x y → x ≠ y → f x ≠ f y) ∧
      (∀ p ∈ K, ∀ x : F.World, x ∈ v p ↔ f x ∈ vG p) ∧
      G.IsMGrzFrame ∧ G.DepthLe n ∧
      (F.RightComm → G.RightComm) ∧ (F.HasCleanClusters → G.HasCleanClusters) := by
  classical
  let e : Fin K.card ≃ K := (Fintype.equivFinOfCardEq (Fintype.card_coe K)).symm
  let val : F.World → Fin K.card → Bool := fun x i ↦ decide (x ∈ v (e i).1)
  let σ : F.World → OuterSpace n K.card n := outerSig F n val n
  let W : Type := Set.range σ
  let R' : W → W → Prop := fun a b ↦ ∃ x y : F.World, σ x = a.1 ∧ σ y = b.1 ∧ F.R x y
  let E' : W → W → Prop := fun a b ↦ ∃ x y : F.World, σ x = a.1 ∧ σ y = b.1 ∧ F.E x y
  have back_R : ∀ (x : F.World) (b : W), R' ⟨σ x, ⟨x, rfl⟩⟩ b →
      ∃ y : F.World, F.R x y ∧ σ y = b.1 := by
    rintro x b ⟨x', y', hx', hy', hx'y'⟩
    by_cases hEq : x' = y'
    · exact ⟨x, hMGrz.2.1 x, hx'.symm.trans ((congrArg σ hEq).trans hy')⟩
    · have hprops := outerSig_eq_props hMGrz hD val hx'
      by_cases hE : F.E x' y'
      · obtain ⟨y, hxy, _, _, hy⟩ := hprops.2.2.1 y' hx'y' hE hEq
        exact ⟨y, hxy, hy.symm.trans hy'⟩
      · obtain ⟨y, hxy, _, hy⟩ := hprops.2.1 y' hx'y' hE
        exact ⟨y, hxy, hy.symm.trans hy'⟩
  have back_E : ∀ (x : F.World) (b : W), E' ⟨σ x, ⟨x, rfl⟩⟩ b →
      ∃ y : F.World, F.E x y ∧ σ y = b.1 := by
    rintro x b ⟨x', y', hx', hy', hx'y'⟩
    obtain ⟨y, hxy, hy⟩ := (outerSig_eq_props hMGrz hD val hx').2.2.2 y' hx'y'
    exact ⟨y, hxy, hy.symm.trans hy'⟩
  have hE'_equiv : Equivalence E' := by
    refine ⟨fun ⟨_, x, hx⟩ ↦ ⟨x, x, hx, hx, F.E_refl x⟩,
      fun ⟨x, y, hx, hy, hxy⟩ ↦ ⟨y, x, hy, hx, F.E_symm hxy⟩, ?_⟩
    rintro ⟨_, x, rfl⟩ b c hab hbc
    obtain ⟨y, hxy, hyb⟩ := back_E x b hab
    have hbc' : E' ⟨σ y, ⟨y, rfl⟩⟩ c := by
      have : (⟨σ y, ⟨y, rfl⟩⟩ : W) = b := Subtype.ext hyb
      exact this ▸ hbc
    obtain ⟨z, hyz, hzc⟩ := back_E y c hbc'
    exact ⟨x, z, rfl, hzc, F.E_trans hxy hyz⟩
  let G : TwoFrame.{0} := ⟨W, R', E', hE'_equiv⟩
  let f : F.World → G.World := fun x ↦ ⟨σ x, ⟨x, rfl⟩⟩
  let vG : ℕ → Set G.World := fun p ↦
    if h : p ∈ K then {a : G.World | ∃ x : F.World, σ x = a.1 ∧ x ∈ v p} else ∅
  have hsurj : Function.Surjective f := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  have hpm : F.IsPMorphism G f := by
    rw [TwoFrame.isPMorphism_iff]
    refine ⟨fun x y hxy ↦ ⟨x, y, rfl, rfl, hxy⟩, fun x b hR ↦ ?_,
      fun x y hxy ↦ ⟨x, y, rfl, rfl, hxy⟩, fun x b hE ↦ ?_⟩
    · obtain ⟨y, hxy, hyb⟩ := back_R x b hR
      exact ⟨y, hxy, Subtype.ext hyb⟩
    · obtain ⟨y, hxy, hyb⟩ := back_E x b hE
      exact ⟨y, hxy, Subtype.ext hyb⟩
  have hstrict : ∀ x y : F.World, F.R x y → x ≠ y → f x ≠ f y := by
    intro x y hxy hne hfeq
    have hwd := worldDepth_eq_of_outerSig_eq hMGrz hD val (congrArg Subtype.val hfeq)
    have hlt := worldDepth_lt_of_strict hD hxy fun hyx ↦ hne (hMGrz.2.2.2.1.antisymm hxy hyx)
    omega
  have hval : ∀ p ∈ K, ∀ x : F.World, x ∈ v p ↔ f x ∈ vG p := by
    intro p hp x
    simp only [vG, hp, dite_true, Set.mem_ofPred_eq, f]
    refine ⟨fun hx ↦ ⟨x, rfl, hx⟩, fun ⟨y, hyx, hy⟩ ↦ ?_⟩
    have hi := congrFun (outerSig_eq_props hMGrz hD val hyx).1 (e.symm ⟨p, hp⟩)
    simp only [val, Equiv.apply_symm_apply, decide_eq_decide] at hi
    exact hi.mp hy
  have hReflG : G.toKripkeFrame.IsRefl := hpm.isRefl_of_surjective hsurj hMGrz.2.1
  have hTransG : G.toKripkeFrame.IsTrans := hpm.isTrans_of_surjective hsurj hMGrz.2.2.1
  have hAntiG : G.toKripkeFrame.IsAntisymm := by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ hxy hyx
    obtain ⟨y₁, hxy₁, hy₁y⟩ := back_R x ⟨σ y, ⟨y, rfl⟩⟩ hxy
    have hyx' : G.R (f y₁) (f x) := by
      have : f y₁ = ⟨σ y, ⟨y, rfl⟩⟩ := Subtype.ext hy₁y
      exact this ▸ hyx
    obtain ⟨x₁, hy₁x₁, hx₁x⟩ := back_R y₁ ⟨σ x, ⟨x, rfl⟩⟩ hyx'
    have hwd_eq := worldDepth_eq_of_outerSig_eq hMGrz hD val hx₁x
    have hwd_le := worldDepth_le_of_rel hMGrz.2.2.1 hD hy₁x₁
    have hxy₁_eq : x = y₁ := by
      by_contra hne
      have := worldDepth_lt_of_strict hD hxy₁ fun h ↦ hne (hMGrz.2.2.2.1.antisymm hxy₁ h)
      omega
    exact Subtype.ext ((congrArg σ hxy₁_eq).trans hy₁y)
  have hDepthG : G.DepthLe n :=
    (validOnFrame_bd_iff G n).mp (hpm.validOnFrame_of_surjective hsurj
      ((validOnFrame_bd_iff F n).mpr hD))
  have hMGrzG : G.IsMGrzFrame :=
    ⟨hpm.leftComm_of_surjective hsurj hMGrz.1,
      KripkeFrame.isGrzFrame_of_poset_depthLe ⟨hReflG, hTransG, hAntiG, hDepthG⟩⟩
  have hCleanG : F.HasCleanClusters → G.HasCleanClusters := fun hClean ↦
    (validOnFrame_casariFormula_iff hMGrzG 0).mp
      (hpm.validOnFrame_of_surjective hsurj ((validOnFrame_casariFormula_iff hMGrz 0).mpr hClean))
  have hfin : Fintype G.World := Fintype.ofFinite W
  have hcard : @Fintype.card G.World hfin ≤ finiteDepthBound n K.card := by
    rw [← outerBound_eq_finiteDepthBound n K.card, ← natCard_outerSpace n K.card n,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  exact ⟨G, hfin, vG, f, hcard, hpm, hsurj, hstrict, hval, hMGrzG, hDepthG,
    hpm.rightComm_of_surjective hsurj, hCleanG⟩

/-- Uniform Finite p-Morphic Image Theorem for finite-depth $\mathbf{MGrz}$-frames
(Remark 3.17 `\label{p-morphicimage}`): every depth-`≤ n` $\mathbf{MGrz}$-frame with valuation `v`
and finite variable set `K` admits a surjective 2-frame p-morphism onto a finite
$\mathbf{MGrz}$-frame of depth `≤ n` and cardinality `≤ finiteDepthBound n K.card` preserving `v`
on `K`, right commutativity, and clean clusters. -/
theorem exists_finite_pMorphism_mgrz_depthLe {n : ℕ} (F : TwoFrame.{u})
    (hMGrz : F.IsMGrzFrame) (hD : F.DepthLe n) (K : Finset ℕ) (v : ℕ → Set F.World) :
    ∃ (G : TwoFrame.{0}) (_ : Fintype G.World) (vG : ℕ → Set G.World) (f : F.World → G.World),
      Fintype.card G.World ≤ finiteDepthBound n K.card ∧
      F.IsPMorphism G f ∧ Function.Surjective f ∧
      (∀ p ∈ K, ∀ x : F.World, x ∈ v p ↔ f x ∈ vG p) ∧
      G.IsMGrzFrame ∧ G.DepthLe n ∧
      (F.RightComm → G.RightComm) ∧ (F.HasCleanClusters → G.HasCleanClusters) := by
  obtain ⟨G, hfin, vG, f, hcard, hpm, hsurj, _, hval, hMGrzG, hDG, hRC, hClean⟩ :=
    exists_finite_pMorphism_mgrz_depthLe_aux F hMGrz hD K v
  exact ⟨G, hfin, vG, f, hcard, hpm, hsurj, hval, hMGrzG, hDG, hRC, hClean⟩

/-- Uniform Finite p-Morphic Image Theorem for finite-depth $\mathbf{MGL}$-frames
(Remark 3.17 `\label{p-morphicimage}`): every depth-`≤ n` $\mathbf{MGL}$-frame with valuation `v`
and finite variable set `K` admits a surjective 2-frame p-morphism onto a finite
$\mathbf{MGL}$-frame of depth `≤ n` and cardinality `≤ finiteDepthBound n K.card` preserving `v`
on `K` and right commutativity. -/
theorem exists_finite_pMorphism_mgl_depthLe {n : ℕ} (F : TwoFrame.{u})
    (hMGL : F.IsMGLFrame) (hD : F.DepthLe n) (K : Finset ℕ) (v : ℕ → Set F.World) :
    ∃ (G : TwoFrame.{0}) (_ : Fintype G.World) (vG : ℕ → Set G.World) (f : F.World → G.World),
      Fintype.card G.World ≤ finiteDepthBound n K.card ∧
      F.IsPMorphism G f ∧ Function.Surjective f ∧
      (∀ p ∈ K, ∀ x : F.World, x ∈ v p ↔ f x ∈ vG p) ∧
      G.IsMGLFrame ∧ G.DepthLe n ∧ (F.RightComm → G.RightComm) := by
  have hReflPlus : F.refl.IsMPlusGrzFrame ∧ F.refl.DepthLe n :=
    TwoFrame.refl_isMPlusGrzFrame_depthLe hMGL hD
  obtain ⟨G, hfin, vG, f, hcard, hpmR, hsurj, hstrict, hval, hMGrzG, hDG, hRC, hClean⟩ :=
    exists_finite_pMorphism_mgrz_depthLe_aux F.refl hReflPlus.1.1 hReflPlus.2 K v
  have hCleanG : G.HasCleanClusters := hClean hReflPlus.1.2
  have hMGLG : G.irrefl.IsMGLFrame ∧ G.irrefl.DepthLe n :=
    TwoFrame.irrefl_isMGLFrame_depthLe ⟨hMGrzG, hCleanG⟩ hDG
  let f' : F.World → G.irrefl.World := f
  have hpmIr : F.IsPMorphism G.irrefl f' := by
    rw [TwoFrame.isPMorphism_iff]
    refine ⟨fun x y hxy ↦ ⟨hpmR.forth_R (Or.inl hxy),
        hstrict x y (Or.inl hxy) fun hEq ↦ hMGL.2.isIrrefl.irrefl x (hEq ▸ hxy)⟩,
      fun x y' ⟨hxy', hne⟩ ↦ ?_,
      fun x y hxy ↦ hpmR.forth_E hxy, fun x y' hxy' ↦ hpmR.back_E hxy'⟩
    obtain ⟨y, hxyR, hy'⟩ := hpmR.back_R hxy'
    refine ⟨y, hxyR.resolve_right fun hEq ↦ hne ?_, hy'⟩
    exact hEq ▸ hy'
  exact ⟨G.irrefl, hfin, vG, f', hcard, hpmIr, hsurj, hval, hMGLG.1, hMGLG.2,
    fun hFrc ↦ TwoFrame.irrefl_rightComm (hRC (TwoFrame.refl_rightComm hFrc)) hCleanG⟩

private lemma not_valid_of_pMorphism_refute {F : TwoFrame.{u}} {G : TwoFrame.{0}}
    {v : ℕ → Set F.World} {vG : ℕ → Set G.World} {f : F.World → G.World}
    (hf : F.IsPMorphism G f) {φ : Formula ℕ}
    (hv : ∀ p ∈ φ.vars, ∀ x : F.World, x ∈ v p ↔ f x ∈ vG p)
    {x : F.World} (hx : ¬ φ.Satisfies F v x) : ¬ φ.ValidOnFrame G := by
  intro hval
  have hcongr : φ.Satisfies F v x ↔ φ.Satisfies F (fun p ↦ f ⁻¹' vG p) x :=
    Formula.satisfies_congr_vars F (fun p hp ↦ Set.ext fun w ↦ hv p hp w) x
  exact hx (hcongr.mpr ((hf.satisfies_iff vG x φ).mpr (hval vG (f x))))

/-- Finite model property for $\mathbf{MGrz}[n]$ ($n \ge 1$) with uniform size bound. -/
theorem fmp_mgrz_depthLe {n : ℕ} (hn : 1 ≤ n) {φ : Formula ℕ}
    (h : ¬ Derives (withDepth MGrzAxioms n) φ) :
    ∃ (G : TwoFrame.{0}) (_ : Fintype G.World),
      Fintype.card G.World ≤ finiteDepthBound n φ.vars.card ∧
      G.IsMGrzFrame ∧ G.DepthLe n ∧ ¬ φ.ValidOnFrame G := by
  obtain ⟨F, hF, hD, href⟩ := complete_mgrz_depthLe hn h
  rw [Formula.validOnFrame_iff] at href; push Not at href
  obtain ⟨v, x, hx⟩ := href
  obtain ⟨G, hfin, vG, f, hcard, hpm, _, hval, hMGrzG, hDG, _, _⟩ :=
    exists_finite_pMorphism_mgrz_depthLe F hF hD φ.vars v
  exact ⟨G, hfin, hcard, hMGrzG, hDG, not_valid_of_pMorphism_refute hpm hval hx⟩

/-- Finite model property for $\mathbf{MGrzB}[n]$ ($n \ge 1$) with uniform size bound. -/
theorem fmp_mgrzb_depthLe {n : ℕ} (hn : 1 ≤ n) {φ : Formula ℕ}
    (h : ¬ Derives (withDepth MGrzBAxioms n) φ) :
    ∃ (G : TwoFrame.{0}) (_ : Fintype G.World),
      Fintype.card G.World ≤ finiteDepthBound n φ.vars.card ∧
      G.IsMGrzBFrame ∧ G.DepthLe n ∧ ¬ φ.ValidOnFrame G := by
  obtain ⟨F, hF, hD, href⟩ := complete_mgrzb_depthLe hn h
  rw [Formula.validOnFrame_iff] at href; push Not at href
  obtain ⟨v, x, hx⟩ := href
  obtain ⟨G, hfin, vG, f, hcard, hpm, _, hval, hMGrzG, hDG, hRC, _⟩ :=
    exists_finite_pMorphism_mgrz_depthLe F hF.isMGrzFrame hD φ.vars v
  exact ⟨G, hfin, hcard, ⟨⟨hMGrzG.1, hRC hF.1.2⟩, hMGrzG.2⟩, hDG,
    not_valid_of_pMorphism_refute hpm hval hx⟩

/-- Finite model property for $\mathbf{M}^+\mathbf{Grz}[n]$ ($n \ge 1$) with uniform size bound. -/
theorem fmp_mplusgrz_depthLe {n : ℕ} (hn : 1 ≤ n) {φ : Formula ℕ}
    (h : ¬ Derives (withDepth MPlusGrzAxioms n) φ) :
    ∃ (G : TwoFrame.{0}) (_ : Fintype G.World),
      Fintype.card G.World ≤ finiteDepthBound n φ.vars.card ∧
      G.IsMPlusGrzFrame ∧ G.DepthLe n ∧ ¬ φ.ValidOnFrame G := by
  obtain ⟨F, hF, hD, href⟩ := complete_mplusgrz_depthLe hn h
  rw [Formula.validOnFrame_iff] at href; push Not at href
  obtain ⟨v, x, hx⟩ := href
  obtain ⟨G, hfin, vG, f, hcard, hpm, _, hval, hMGrzG, hDG, _, hClean⟩ :=
    exists_finite_pMorphism_mgrz_depthLe F hF.1 hD φ.vars v
  exact ⟨G, hfin, hcard, ⟨hMGrzG, hClean hF.2⟩, hDG, not_valid_of_pMorphism_refute hpm hval hx⟩

/-- Finite model property for $\mathbf{M}^+\mathbf{GrzB}[n]$ ($n \ge 1$) with uniform size bound.
-/
theorem fmp_mplusgrzb_depthLe {n : ℕ} (hn : 1 ≤ n) {φ : Formula ℕ}
    (h : ¬ Derives (withDepth MPlusGrzBAxioms n) φ) :
    ∃ (G : TwoFrame.{0}) (_ : Fintype G.World),
      Fintype.card G.World ≤ finiteDepthBound n φ.vars.card ∧
      G.IsMPlusGrzBFrame ∧ G.DepthLe n ∧ ¬ φ.ValidOnFrame G := by
  obtain ⟨F, hF, hD, href⟩ := complete_mplusgrzb_depthLe hn h
  rw [Formula.validOnFrame_iff] at href; push Not at href
  obtain ⟨v, x, hx⟩ := href
  obtain ⟨G, hfin, vG, f, hcard, hpm, _, hval, hMGrzG, hDG, hRC, hClean⟩ :=
    exists_finite_pMorphism_mgrz_depthLe F hF.1.isMGrzFrame hD φ.vars v
  exact ⟨G, hfin, hcard, ⟨⟨⟨hMGrzG.1, hRC hF.1.1.2⟩, hMGrzG.2⟩, hClean hF.2⟩, hDG,
    not_valid_of_pMorphism_refute hpm hval hx⟩

/-- Finite model property for $\mathbf{MGL}[n]$ ($n \ge 1$) with uniform size bound. -/
theorem fmp_mgl_depthLe {n : ℕ} (hn : 1 ≤ n) {φ : Formula ℕ}
    (h : ¬ Derives (withDepth MGLAxioms n) φ) :
    ∃ (G : TwoFrame.{0}) (_ : Fintype G.World),
      Fintype.card G.World ≤ finiteDepthBound n φ.vars.card ∧
      G.IsMGLFrame ∧ G.DepthLe n ∧ ¬ φ.ValidOnFrame G := by
  obtain ⟨F, hF, hD, href⟩ := complete_mgl_depthLe hn h
  rw [Formula.validOnFrame_iff] at href; push Not at href
  obtain ⟨v, x, hx⟩ := href
  obtain ⟨G, hfin, vG, f, hcard, hpm, _, hval, hMGLG, hDG, _⟩ :=
    exists_finite_pMorphism_mgl_depthLe F hF hD φ.vars v
  exact ⟨G, hfin, hcard, hMGLG, hDG, not_valid_of_pMorphism_refute hpm hval hx⟩

/-- Finite model property for $\mathbf{MGLB}[n]$ ($n \ge 1$) with uniform size bound. -/
theorem fmp_mglb_depthLe {n : ℕ} (hn : 1 ≤ n) {φ : Formula ℕ}
    (h : ¬ Derives (withDepth MGLBAxioms n) φ) :
    ∃ (G : TwoFrame.{0}) (_ : Fintype G.World),
      Fintype.card G.World ≤ finiteDepthBound n φ.vars.card ∧
      G.IsMGLBFrame ∧ G.DepthLe n ∧ ¬ φ.ValidOnFrame G := by
  obtain ⟨F, hF, hD, href⟩ := complete_mglb_depthLe hn h
  rw [Formula.validOnFrame_iff] at href; push Not at href
  obtain ⟨v, x, hx⟩ := href
  obtain ⟨G, hfin, vG, f, hcard, hpm, _, hval, hMGLG, hDG, hRC⟩ :=
    exists_finite_pMorphism_mgl_depthLe F hF.isMGLFrame hD φ.vars v
  exact ⟨G, hfin, hcard, ⟨⟨hMGLG.1, hRC hF.1.2⟩, hMGLG.2⟩, hDG,
    not_valid_of_pMorphism_refute hpm hval hx⟩

end FinitePMorphicImage

/-! ### Local Tabularity of $\mathbf{MGrz}[n]$ and $\mathbf{MGL}[n]$ (Theorem 3.16) -/

section LocalTabularity

/-- Subtype of $\mathcal{L}_{\Diamond\exists}$-formulas whose occurring variables lie in
`{0, ..., k - 1}`. -/
def FormulaK (k : ℕ) : Type := {φ : Formula ℕ // ∀ p ∈ φ.vars, p < k}

/-- Definitional expansion of `FormulaK`. -/
lemma formulaK_def (k : ℕ) : FormulaK k = {φ : Formula ℕ // ∀ p ∈ φ.vars, p < k} := rfl

/-- Provable equivalence relation on `FormulaK k` relative to a monadic modal logic `L`:
`φ ≈ ψ` iff `(φ.1.iff ψ.1) ∈ L`. -/
def provEquiv (L : Set (Formula ℕ)) (k : ℕ) (φ ψ : FormulaK k) : Prop :=
  φ.1.iff ψ.1 ∈ L

/-- Definitional expansion of `provEquiv`. -/
lemma provEquiv_def (L : Set (Formula ℕ)) (k : ℕ) (φ ψ : FormulaK k) :
    provEquiv L k φ ψ = (φ.1.iff ψ.1 ∈ L) := rfl

/-- Provable-equivalence `Setoid` on `FormulaK k` for any normal monadic modal logic
`NormalLogic A`. -/
def provEquivSetoid (A : Set (Formula ℕ)) (k : ℕ) : Setoid (FormulaK k) where
  r := provEquiv (NormalLogic A) k
  iseqv :=
    ⟨fun φ ↦ Derives.iff_intro (Derives.id φ.1) (Derives.id φ.1),
     fun h ↦ Derives.iff_intro (Derives.iff_mpr h) (Derives.iff_mp h),
     fun h₁ h₂ ↦ Derives.iff_intro (Derives.imp_trans (Derives.iff_mp h₁) (Derives.iff_mp h₂))
       (Derives.imp_trans (Derives.iff_mpr h₂) (Derives.iff_mpr h₁))⟩

/-- Definitional expansion of `provEquivSetoid`. -/
lemma provEquivSetoid_def (A : Set (Formula ℕ)) (k : ℕ) :
    provEquivSetoid A k =
      ⟨provEquiv (NormalLogic A) k, (provEquivSetoid A k).iseqv⟩ := rfl

@[simp] theorem provEquivSetoid_r (A : Set (Formula ℕ)) (k : ℕ) (φ ψ : FormulaK k) :
    (provEquivSetoid A k).r φ ψ ↔ φ.1.iff ψ.1 ∈ NormalLogic A := Iff.rfl

/-- A normal monadic modal logic generated by `A` is locally tabular if for every `k : ℕ`, there
are only finitely many formulas in `k` propositional variables up to provable equivalence in
`NormalLogic A`. -/
def IsLocallyTabular (A : Set (Formula ℕ)) : Prop :=
  ∀ k : ℕ, Finite (Quotient (provEquivSetoid A k))

/-- Definitional expansion of `IsLocallyTabular`. -/
lemma isLocallyTabular_def (A : Set (Formula ℕ)) :
    IsLocallyTabular A = ∀ k : ℕ, Finite (Quotient (provEquivSetoid A k)) := rfl

theorem isLocallyTabular_iff {A : Set (Formula ℕ)} :
    IsLocallyTabular A ↔ ∀ k : ℕ, Finite (Quotient (provEquivSetoid A k)) := Iff.rfl

/-- Every normal extension of a locally tabular logic is locally tabular. -/
theorem IsLocallyTabular.of_subset {A B : Set (Formula ℕ)}
    (hAB : NormalLogic A ⊆ NormalLogic B) (hA : IsLocallyTabular A) : IsLocallyTabular B := by
  intro k
  have : Finite (Quotient (provEquivSetoid A k)) := hA k
  let g : Quotient (provEquivSetoid A k) → Quotient (provEquivSetoid B k) :=
    Quotient.lift (Quotient.mk (provEquivSetoid B k)) fun _ _ h ↦ Quotient.sound (hAB h)
  have hsurj : Function.Surjective g := fun q ↦ by
    obtain ⟨φ, rfl⟩ := Quotient.exists_rep q
    exact ⟨Quotient.mk (provEquivSetoid A k) φ, rfl⟩
  exact Finite.of_surjective g hsurj

private abbrev FinModelData (B k : ℕ) : Type :=
  Σ m : Fin (B + 1),
    (Fin m.1 → Fin m.1 → Bool) × (Fin m.1 → Fin m.1 → Bool) × (Fin k → Fin m.1 → Bool) × Fin m.1

private instance instFiniteFinModelData (B k : ℕ) : Finite (FinModelData B k) :=
  inferInstanceAs (Finite (Σ m : Fin (B + 1),
    (Fin m.1 → Fin m.1 → Bool) × (Fin m.1 → Fin m.1 → Bool) × (Fin k → Fin m.1 → Bool) × Fin m.1))

private def finModelFrame {B k : ℕ} (M : FinModelData B k)
    (hE : Equivalence (fun a b : Fin M.1.1 ↦ M.2.2.1 a b = true)) : TwoFrame.{0} where
  World := Fin M.1.1
  R a b := M.2.1 a b = true
  E a b := M.2.2.1 a b = true
  equiv_E := hE

private def finModelVal {B k : ℕ} (M : FinModelData B k) : ℕ → Set (Fin M.1.1) :=
  fun p ↦ if h : p < k then {w | M.2.2.2.1 ⟨p, h⟩ w = true} else ∅

private lemma isLocallyTabular_of_bounded_fmp {A : Set (Formula ℕ)} (B : ℕ → ℕ)
    (hfmp : ∀ (k : ℕ) (φ : Formula ℕ), (∀ p ∈ φ.vars, p < k) → ¬ Derives A φ →
      ∃ (G : TwoFrame.{0}) (_ : Fintype G.World),
        Fintype.card G.World ≤ B k ∧ G.Validates A ∧ ¬ φ.ValidOnFrame G) :
    IsLocallyTabular A := by
  classical
  intro k
  let ValidM : Set (FinModelData (B k) k) :=
    {M | ∃ hE : Equivalence (fun a b : Fin M.1.1 ↦ M.2.2.1 a b = true),
      (finModelFrame M hE).Validates A}
  have : Finite ValidM := inferInstance
  let eval : FormulaK k → ValidM → Bool := fun φ M ↦
    decide (φ.1.Satisfies (finModelFrame M.1 M.2.choose) (finModelVal M.1) M.1.2.2.2.2)
  have hresp : ∀ φ ψ : FormulaK k, (provEquivSetoid A k).r φ ψ → eval φ = eval ψ := by
    intro φ ψ hEq
    funext M
    simp only [eval, decide_eq_decide]
    have hval := (Derives.validOnFrame M.2.choose_spec hEq) (finModelVal M.1) M.1.2.2.2.2
    exact (Formula.satisfies_iff _ _ _ _ _).mp hval
  let qeval : Quotient (provEquivSetoid A k) → ValidM → Bool := Quotient.lift eval hresp
  have hinj : Function.Injective qeval := by
    intro q₁ q₂ hq
    obtain ⟨φ, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨ψ, rfl⟩ := Quotient.exists_rep q₂
    apply Quotient.sound
    change Derives A (φ.1.iff ψ.1)
    by_contra hnot
    have hvars : ∀ p ∈ (φ.1.iff ψ.1).vars, p < k := by
      intro p hp
      rw [Formula.vars_iff, Finset.mem_union] at hp
      exact hp.elim (φ.2 p) (ψ.2 p)
    obtain ⟨G, hfin, hcard, hValA, href⟩ := hfmp k (φ.1.iff ψ.1) hvars hnot
    rw [Formula.validOnFrame_iff] at href; push Not at href
    obtain ⟨v, x, hx⟩ := href
    let m : ℕ := @Fintype.card G.World hfin
    let e : G.World ≃ Fin m := @Fintype.equivFin G.World hfin
    let M : FinModelData (B k) k :=
      ⟨⟨m, Nat.lt_succ_of_le hcard⟩,
       fun a b ↦ decide (G.R (e.symm a) (e.symm b)),
       fun a b ↦ decide (G.E (e.symm a) (e.symm b)),
       fun p a ↦ decide (e.symm a ∈ v p.1),
       e x⟩
    have hE : Equivalence (fun a b : Fin M.1.1 ↦ M.2.2.1 a b = true) :=
      ⟨fun a ↦ by simp [M],
       fun {a b} h ↦ by simp only [M, decide_eq_true_eq] at h ⊢; exact G.E_symm h,
       fun {a b c} h1 h2 ↦ by
        simp only [M, decide_eq_true_eq] at h1 h2 ⊢; exact G.E_trans h1 h2⟩
    let ef : G.World → (finModelFrame M hE).World := fun w ↦ e w
    have hpm : G.IsPMorphism (finModelFrame M hE) ef := by
      rw [TwoFrame.isPMorphism_iff]
      refine ⟨fun a b hab ↦ by simp [finModelFrame, ef, M, hab],
        fun a b' hb' ↦
          ⟨e.symm b', by simpa [finModelFrame, ef, M] using hb', e.apply_symm_apply b'⟩,
        fun a b hab ↦ by simp [finModelFrame, ef, M, hab],
        fun a b' hb' ↦
          ⟨e.symm b', by simpa [finModelFrame, ef, M] using hb', e.apply_symm_apply b'⟩⟩
    have hMV : M ∈ ValidM := ⟨hE, hpm.validates_of_surjective e.surjective hValA⟩
    have hcongr : ∀ χ : FormulaK k,
        χ.1.Satisfies G v x ↔
          χ.1.Satisfies (finModelFrame M hMV.choose) (finModelVal M) M.2.2.2.2 := by
      intro χ
      let vM : ℕ → Set (finModelFrame M hE).World := finModelVal M
      have h1 : χ.1.Satisfies G v x ↔ χ.1.Satisfies G (fun p ↦ ef ⁻¹' vM p) x :=
        Formula.satisfies_congr_vars G (fun p hp ↦ Set.ext fun w ↦ by
          have hpk : p < k := χ.2 p hp
          change w ∈ v p ↔ ef w ∈ finModelVal M p
          simp only [finModelVal, hpk, dite_true]
          change w ∈ v p ↔ M.2.2.2.1 ⟨p, hpk⟩ (ef w) = true
          simp [M, ef]) x
      exact h1.trans (hpm.satisfies_iff vM x χ.1)
    have hEqM : decide (φ.1.Satisfies (finModelFrame M hMV.choose) (finModelVal M) M.2.2.2.2) =
        decide (ψ.1.Satisfies (finModelFrame M hMV.choose) (finModelVal M) M.2.2.2.2) :=
      congrFun hq ⟨M, hMV⟩
    rw [decide_eq_decide] at hEqM
    rw [Formula.satisfies_iff] at hx
    exact hx ((hcongr φ).trans (hEqM.trans (hcongr ψ).symm))
  exact Finite.of_injective qeval hinj

/-- Theorem 3.16: $\mathbf{MGrz}[n]$ is locally tabular for every
$n \ge 1$. -/
theorem isLocallyTabular_mgrz_withDepth {n : ℕ} (hn : 1 ≤ n) :
    IsLocallyTabular (withDepth MGrzAxioms n) := by
  refine isLocallyTabular_of_bounded_fmp (fun k ↦ finiteDepthBound n k) fun k φ hvars hnot ↦ ?_
  obtain ⟨F, hF, hD, href⟩ := complete_mgrz_depthLe hn hnot
  rw [Formula.validOnFrame_iff] at href; push Not at href
  obtain ⟨v, x, hx⟩ := href
  obtain ⟨G, hfin, vG, f, hcard, hpm, _, hval, hMGrzG, hDG, _, _⟩ :=
    exists_finite_pMorphism_mgrz_depthLe F hF hD (Finset.range k) v
  have hcard' : @Fintype.card G.World hfin ≤ finiteDepthBound n k := by
    simpa [Finset.card_range] using hcard
  have hVal : G.Validates (withDepth MGrzAxioms n) := by
    rintro ψ (hψ | rfl)
    · exact ((validates_mgrz_iff G).mpr hMGrzG) ψ (.ax hψ)
    · exact (validOnFrame_bd_iff G n).mpr hDG
  have hvφ : ∀ p ∈ φ.vars, ∀ w : F.World, w ∈ v p ↔ f w ∈ vG p :=
    fun p hp ↦ hval p (Finset.mem_range.mpr (hvars p hp))
  exact ⟨G, hfin, hcard', hVal, not_valid_of_pMorphism_refute hpm hvφ hx⟩

/-- Theorem 3.16: $\mathbf{MGL}[n]$ is locally tabular for every
$n \ge 1$. -/
theorem isLocallyTabular_mgl_withDepth {n : ℕ} (hn : 1 ≤ n) :
    IsLocallyTabular (withDepth MGLAxioms n) := by
  refine isLocallyTabular_of_bounded_fmp (fun k ↦ finiteDepthBound n k) fun k φ hvars hnot ↦ ?_
  obtain ⟨F, hF, hD, href⟩ := complete_mgl_depthLe hn hnot
  rw [Formula.validOnFrame_iff] at href; push Not at href
  obtain ⟨v, x, hx⟩ := href
  obtain ⟨G, hfin, vG, f, hcard, hpm, _, hval, hMGLG, hDG, _⟩ :=
    exists_finite_pMorphism_mgl_depthLe F hF hD (Finset.range k) v
  have hcard' : @Fintype.card G.World hfin ≤ finiteDepthBound n k := by
    simpa [Finset.card_range] using hcard
  have hVal : G.Validates (withDepth MGLAxioms n) := by
    rintro ψ (hψ | rfl)
    · exact ((validates_mgl_iff G).mpr hMGLG) ψ (.ax hψ)
    · exact (validOnFrame_bd_iff G n).mpr hDG
  have hvφ : ∀ p ∈ φ.vars, ∀ w : F.World, w ∈ v p ↔ f w ∈ vG p :=
    fun p hp ↦ hval p (Finset.mem_range.mpr (hvars p hp))
  exact ⟨G, hfin, hcard', hVal, not_valid_of_pMorphism_refute hpm hvφ hx⟩

/-- Corollary of Theorem 3.16: $\mathbf{MGrzB}[n]$ is locally tabular for every $n \ge 1$. -/
theorem isLocallyTabular_mgrzb_withDepth {n : ℕ} (hn : 1 ≤ n) :
    IsLocallyTabular (withDepth MGrzBAxioms n) :=
  (isLocallyTabular_mgrz_withDepth hn).of_subset fun _ hd ↦ hd.mono fun _ hψ ↦ by
    rw [withDepth_def, MGrzAxioms_def] at hψ
    rw [withDepth_def, MGrzBAxioms_def, MKBAxioms_def]
    rcases hψ with (h1 | h2) | h3
    exacts [Or.inl (Or.inl h1), Or.inl (Or.inr (Or.inl h2)), Or.inr h3]

/-- Corollary of Theorem 3.16: $\mathbf{M}^+\mathbf{Grz}[n]$ is locally tabular for every
$n \ge 1$. -/
theorem isLocallyTabular_mplusgrz_withDepth {n : ℕ} (hn : 1 ≤ n) :
    IsLocallyTabular (withDepth MPlusGrzAxioms n) :=
  (isLocallyTabular_mgrz_withDepth hn).of_subset fun _ hd ↦ hd.mono fun _ hψ ↦ by
    rw [withDepth_def] at hψ ⊢
    exact hψ.elim (fun h ↦ Or.inl (mgrzAxioms_subset_mplusgrz h)) Or.inr

/-- Corollary of Theorem 3.16: $\mathbf{M}^+\mathbf{GrzB}[n]$ is locally tabular for every
$n \ge 1$. -/
theorem isLocallyTabular_mplusgrzb_withDepth {n : ℕ} (hn : 1 ≤ n) :
    IsLocallyTabular (withDepth MPlusGrzBAxioms n) :=
  (isLocallyTabular_mgrzb_withDepth hn).of_subset fun _ hd ↦ hd.mono fun _ hψ ↦ by
    rw [withDepth_def] at hψ ⊢
    exact hψ.elim (fun h ↦ Or.inl (mgrzbAxioms_subset_mplusgrzb h)) Or.inr

/-- Corollary of Theorem 3.16: $\mathbf{MGLB}[n]$ is locally tabular for every $n \ge 1$. -/
theorem isLocallyTabular_mglb_withDepth {n : ℕ} (hn : 1 ≤ n) :
    IsLocallyTabular (withDepth MGLBAxioms n) :=
  (isLocallyTabular_mgl_withDepth hn).of_subset fun _ hd ↦ hd.mono fun _ hψ ↦ by
    rw [withDepth_def, MGLAxioms_def] at hψ
    rw [withDepth_def, MGLBAxioms_def, MKBAxioms_def]
    rcases hψ with (h1 | h2) | h3
    exacts [Or.inl (Or.inl h1), Or.inl (Or.inr (Or.inl h2)), Or.inr h3]

end LocalTabularity

/-! ### Finite-Depth Splitting Translations (Theorem 3.18) -/

section FiniteDepthTranslation

private lemma validates_mplusgrz_withDepth {F : TwoFrame.{0}} {n : ℕ} (hF : F.IsMPlusGrzFrame)
    (hD : F.DepthLe n) : F.Validates (withDepth MPlusGrzAxioms n) := by
  rintro ψ (hψ | rfl)
  · exact ((validates_mplusgrz_iff F).mpr hF) ψ (.ax hψ)
  · exact (validOnFrame_bd_iff F n).mpr hD

private lemma validates_mplusgrzb_withDepth {F : TwoFrame.{0}} {n : ℕ} (hF : F.IsMPlusGrzBFrame)
    (hD : F.DepthLe n) : F.Validates (withDepth MPlusGrzBAxioms n) := by
  rintro ψ (hψ | rfl)
  · exact ((validates_mplusgrzb_iff F).mpr hF) ψ (.ax hψ)
  · exact (validOnFrame_bd_iff F n).mpr hD

private lemma validates_mgl_withDepth {F : TwoFrame.{0}} {n : ℕ} (hF : F.IsMGLFrame)
    (hD : F.DepthLe n) : F.Validates (withDepth MGLAxioms n) := by
  rintro ψ (hψ | rfl)
  · exact ((validates_mgl_iff F).mpr hF) ψ (.ax hψ)
  · exact (validOnFrame_bd_iff F n).mpr hD

private lemma validates_mglb_withDepth {F : TwoFrame.{0}} {n : ℕ} (hF : F.IsMGLBFrame)
    (hD : F.DepthLe n) : F.Validates (withDepth MGLBAxioms n) := by
  rintro ψ (hψ | rfl)
  · exact ((validates_mglb_iff F).mpr hF) ψ (.ax hψ)
  · exact (validOnFrame_bd_iff F n).mpr hD

/-- Theorem 3.18(1): for every $n \ge 1$,
$\varphi \in \mathbf{M}^+\mathbf{Grz}[n] \implies \varphi^+ \in \mathbf{MGL}[n]$. -/
theorem splitTrans_mem_mgl_withDepth_of_mem_mplusgrz_withDepth {n : ℕ} (hn : 1 ≤ n)
    {φ : Formula ℕ} (h : φ ∈ NormalLogic (withDepth MPlusGrzAxioms n)) :
    φ.splitTrans ∈ NormalLogic (withDepth MGLAxioms n) := by
  by_contra hnot
  obtain ⟨F, _, _, hF, hD, href⟩ := fmp_mgl_depthLe hn hnot
  have hrefl := TwoFrame.refl_isMPlusGrzFrame_depthLe hF hD
  exact href ((Formula.validOnFrame_splitTrans_iff_refl F φ).mpr
    (h.validOnFrame (validates_mplusgrz_withDepth hrefl.1 hrefl.2)))

/-- Theorem 3.18(2): for every $n \ge 1$,
$\varphi \in \mathbf{M}^+\mathbf{GrzB}[n] \implies \varphi^+ \in \mathbf{MGLB}[n]$. -/
theorem splitTrans_mem_mglb_withDepth_of_mem_mplusgrzb_withDepth {n : ℕ} (hn : 1 ≤ n)
    {φ : Formula ℕ} (h : φ ∈ NormalLogic (withDepth MPlusGrzBAxioms n)) :
    φ.splitTrans ∈ NormalLogic (withDepth MGLBAxioms n) := by
  by_contra hnot
  obtain ⟨F, _, _, hF, hD, href⟩ := fmp_mglb_depthLe hn hnot
  have hrefl := TwoFrame.refl_isMPlusGrzBFrame_depthLe hF hD
  exact href ((Formula.validOnFrame_splitTrans_iff_refl F φ).mpr
    (h.validOnFrame (validates_mplusgrzb_withDepth hrefl.1 hrefl.2)))

/-- Theorem 3.18(3): for every $n \ge 1$,
$\varphi^+ \in \mathbf{MGL}[n] \implies \varphi \in \mathbf{M}^+\mathbf{Grz}[n]$. -/
theorem mem_mplusgrz_withDepth_of_splitTrans_mem_mgl_withDepth {n : ℕ} (hn : 1 ≤ n)
    {φ : Formula ℕ} (h : φ.splitTrans ∈ NormalLogic (withDepth MGLAxioms n)) :
    φ ∈ NormalLogic (withDepth MPlusGrzAxioms n) := by
  by_contra hnot
  obtain ⟨F, _, _, hF, hD, href⟩ := fmp_mplusgrz_depthLe hn hnot
  have hir := TwoFrame.irrefl_isMGLFrame_depthLe hF hD
  have hval := h.validOnFrame (validates_mgl_withDepth hir.1 hir.2)
  rw [Formula.validOnFrame_splitTrans_iff_refl, TwoFrame.irrefl_refl_eq hF.1.2.1] at hval
  exact href hval

/-- Theorem 3.18(4): for every $n \ge 1$,
$\varphi^+ \in \mathbf{MGLB}[n] \implies \varphi \in \mathbf{M}^+\mathbf{GrzB}[n]$. -/
theorem mem_mplusgrzb_withDepth_of_splitTrans_mem_mglb_withDepth {n : ℕ} (hn : 1 ≤ n)
    {φ : Formula ℕ} (h : φ.splitTrans ∈ NormalLogic (withDepth MGLBAxioms n)) :
    φ ∈ NormalLogic (withDepth MPlusGrzBAxioms n) := by
  by_contra hnot
  obtain ⟨F, _, _, hF, hD, href⟩ := fmp_mplusgrzb_depthLe hn hnot
  have hir := TwoFrame.irrefl_isMGLBFrame_depthLe hF hD
  have hval := h.validOnFrame (validates_mglb_withDepth hir.1 hir.2)
  rw [Formula.validOnFrame_splitTrans_iff_refl, TwoFrame.irrefl_refl_eq hF.1.2.1] at hval
  exact href hval

/-- Combined splitting equivalence (Theorem 3.18(1,3)): for every $n \ge 1$,
$\varphi \in \mathbf{M}^+\mathbf{Grz}[n] \iff \varphi^+ \in \mathbf{MGL}[n]$. -/
theorem mem_mplusgrz_withDepth_iff_splitTrans {n : ℕ} (hn : 1 ≤ n) (φ : Formula ℕ) :
    φ ∈ NormalLogic (withDepth MPlusGrzAxioms n) ↔
      φ.splitTrans ∈ NormalLogic (withDepth MGLAxioms n) :=
  ⟨splitTrans_mem_mgl_withDepth_of_mem_mplusgrz_withDepth hn,
   mem_mplusgrz_withDepth_of_splitTrans_mem_mgl_withDepth hn⟩

/-- Combined splitting equivalence (Theorem 3.18(2,4)): for every $n \ge 1$,
$\varphi \in \mathbf{M}^+\mathbf{GrzB}[n] \iff \varphi^+ \in \mathbf{MGLB}[n]$. -/
theorem mem_mplusgrzb_withDepth_iff_splitTrans {n : ℕ} (hn : 1 ≤ n) (φ : Formula ℕ) :
    φ ∈ NormalLogic (withDepth MPlusGrzBAxioms n) ↔
      φ.splitTrans ∈ NormalLogic (withDepth MGLBAxioms n) :=
  ⟨splitTrans_mem_mglb_withDepth_of_mem_mplusgrzb_withDepth hn,
   mem_mplusgrzb_withDepth_of_splitTrans_mem_mglb_withDepth hn⟩

end FiniteDepthTranslation

end Papers.arxiv_2512_09381
