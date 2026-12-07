module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Blaschke, T. Romańczukiewicz, K.
   Sławińska, A. Wereszczyński, "Oscillons from $Q$-balls", arXiv:2502.09136 (v2),
   https://arxiv.org/abs/2502.09136v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2502_09136.HigherOrderHierarchy

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Section 6 (Part 3): Minimal-Subtraction RG Flow and Higher-Order Dressing

Formalizes the minimal-subtraction renormalization group derivation and truncated higher-order
dressing map from Section 6 of *Oscillons from $Q$-balls* (`arXiv:2502.09136v2`,
Eqs. 1028–1080):
* Secular discrepancy `\mathcal{Y}` (`hoSecularY`, Eq. 1069) and minimal-subtraction identity
  `hoMinimalSubtraction_identity` (Eqs. 1059–1070).
* Fifth-order bare-to-dressed amplitude redefinition `hoBareAmp` (Eqs. 1028–1032),
  scale-independence RG flow `hoScaleIndependence_order4` (Eq. 1053), and uniform
  `O(|\varepsilon|^6)` field-expansion matching `hoBareFieldC_renorm_subst` (Eqs. 1040–1045),
  together with the counterexample `erratum_eq1041_renorm_sign_counterexample` on explicit
  solutions of Eqs. (1015)–(1016).
* Truncated cubic higher-order dressing map `hoDressedOscillon` (Eqs. 1040, 1080), its exact
  identification with `hoRenormFieldC` at orders `\varepsilon, \varepsilon^2, \varepsilon^3`,
  and its closed trigonometric evaluation `hoDressedOscillon_deformedQBall` on `deformedQBall`.

## Source correspondence

* `RG_oscillon_long_v9.tex` (`arXiv:2502.09136v2`), Section 6, Eqs. (1028)–(1080).

## Formalization Notes

* Eq. (1041): prints `(2\alpha_2 \mathcal{S}_1 - \mathcal{S}_2)` on `\varepsilon^4 A^2 |A|^2`
  `e^{2i\theta}`, with opposite sign to `\mathcal{S}_2 - 2\alpha_2 \mathcal{S}_1` produced by
  substituting Eq. (1028) into Eqs. (1000)–(1002); refuted on explicit solutions of
  Eqs. (1015)–(1016) in `erratum_eq1041_renorm_sign_counterexample`.
-/

@[expose] public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace Papers.arxiv_2502_09136

private lemma mul_star_eq_normSq'' (z : ℂ) : z * star z = (Complex.normSq z : ℂ) := by
  change z * starRingEnd ℂ z = _
  exact Complex.mul_conj z

/-! ### 2. Minimal-Subtraction RG Flow and Eq. (1041) Sign Erratum (Eqs. 1028–1070) -/

section MinimalSubtractionRG

/-- Minimal-subtraction secular discrepancy `\mathcal{Y}` (Eq. 1069):
`\mathcal{Y} = 2 i \partial_\theta Z + \partial^2 Z - a_3 (S_3 + \bar{S}_3 + 2 S_2) +`
`\frac{8}{3} a_3^2 S_1 + 4 a_3^2 \bar{S}_1`. -/
def hoSecularY (a₃ : ℝ) (S₁ S₂ S₃ Z : ℝ × ℝ → ℂ) (r : ℝ × ℝ) : ℂ :=
  rgSecularOp Z r - (a₃ : ℂ) * (S₃ r + star (S₃ r) + 2 * S₂ r) +
    (8 / 3 : ℂ) * (a₃ : ℂ) ^ 2 * S₁ r + 4 * (a₃ : ℂ) ^ 2 * star (S₁ r)

/-- When `S_3` is real (`star (S_3 r) = S_3 r`), `hoSecularY` agrees with the printed Eq. (1069)
expression containing `-2 a_3 (S_3 + S_2)`. -/
theorem hoSecularY_realS3 {a₃ : ℝ} {S₁ S₂ S₃ Z : ℝ × ℝ → ℂ} {r : ℝ × ℝ}
    (hS₃ : star (S₃ r) = S₃ r) :
    hoSecularY a₃ S₁ S₂ S₃ Z r =
      rgSecularOp Z r - 2 * (a₃ : ℂ) * (S₃ r + S₂ r) +
        (8 / 3 : ℂ) * (a₃ : ℂ) ^ 2 * S₁ r + 4 * (a₃ : ℂ) ^ 2 * star (S₁ r) := by
  simp only [hoSecularY, hS₃]; ring

/-- Exact minimal-subtraction identity (Eqs. 1059–1070): when `S_1` solves Eq. (1015) and `S_5`
solves Eq. (1020), the `O(\varepsilon^4)` RG operator combination
`rgSecularOp S_5 - (2 S_1 + \bar{S}_1) rgSecularOp S_1 - rgSecularOp Z` collapses identically to
`-\beta - \mathcal{Y}` (with `\alpha` and `\beta` from Eqs. 1064–1065). Setting `\mathcal{Y} = 0`
eliminates all secular dependence and produces the cubic-quintic RG PDE (Eq. 1075). -/
theorem hoMinimalSubtraction_identity {a₃ a₄ a₅ a₆ : ℝ} {S₁ S₂ S₃ S₅ Z : ℝ × ℝ → ℂ} {r : ℝ × ℝ}
    (hS₁ : rgSecularOp S₁ r = (higherOrderAlpha a₃ a₄ : ℂ))
    (hS₅ : rgSecularOp S₅ r =
      (a₃ : ℂ) * (S₃ r + star (S₃ r) + 2 * S₂ r) +
        (3 * (a₄ : ℂ) - (2 / 3 : ℂ) * (a₃ : ℂ) ^ 2) * star (S₁ r) +
        (4 * (a₃ : ℂ) ^ 2 + 6 * (a₄ : ℂ)) * S₁ r +
        10 * (a₆ : ℂ) + (56 / 3 : ℂ) * (a₃ : ℂ) * (a₅ : ℂ) -
        (3 / 8 : ℂ) * (a₄ : ℂ) ^ 2 + 9 * (a₃ : ℂ) ^ 2 * (a₄ : ℂ) -
        (1 / 18 : ℂ) * (a₃ : ℂ) ^ 4) :
    rgSecularOp S₅ r - (2 * S₁ r + star (S₁ r)) * rgSecularOp S₁ r - rgSecularOp Z r =
      -(higherOrderBeta a₃ a₄ a₅ a₆ : ℂ) - hoSecularY a₃ S₁ S₂ S₃ Z r := by
  rw [hS₅, hS₁, hoSecularY, higherOrderAlpha_def, higherOrderBeta_def]
  push_cast
  ring

/-- Fifth-order bare-to-dressed amplitude map (Eqs. 1028–1032):
`A_0 = A (1 - \varepsilon^2 |A|^2 S_1 + \varepsilon^4 |A|^4 X)` where
`X = -S_5 + 2 S_1^2 + |S_1|^2 + Z`. -/
def hoBareAmp (ε : ℝ) (A S₁ S₅ Z : ℝ × ℝ → ℂ) (r : ℝ × ℝ) : ℂ :=
  let X := -S₅ r + 2 * S₁ r ^ 2 + (Complex.normSq (S₁ r) : ℂ) + Z r
  A r * (1 - (ε : ℂ) ^ 2 * (Complex.normSq (A r) : ℂ) * S₁ r +
    (ε : ℂ) ^ 4 * (Complex.normSq (A r) : ℂ) ^ 2 * X)

private lemma partialX_mul_c {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (r : ℝ × ℝ) :
    partialX (fun q ↦ f q * g q) r = partialX f r * g r + f r * partialX g r := by
  have h1 : HasDerivAt (fun x ↦ f (x, r.2)) (partialX f r) r.1 :=
    ((hf.differentiable (by norm_num) (r.1, r.2)).comp r.1
      (differentiableAt_id.prodMk (differentiableAt_const r.2))).hasDerivAt
  have h2 : HasDerivAt (fun x ↦ g (x, r.2)) (partialX g r) r.1 :=
    ((hg.differentiable (by norm_num) (r.1, r.2)).comp r.1
      (differentiableAt_id.prodMk (differentiableAt_const r.2))).hasDerivAt
  exact (h1.mul h2).deriv

private lemma partialT_mul_c {f g : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (r : ℝ × ℝ) :
    partialT (fun q ↦ f q * g q) r = partialT f r * g r + f r * partialT g r := by
  have h1 : HasDerivAt (fun t ↦ f (r.1, t)) (partialT f r) r.2 :=
    ((hf.differentiable (by norm_num) (r.1, r.2)).comp r.2
      ((differentiableAt_const r.1).prodMk differentiableAt_id)).hasDerivAt
  have h2 : HasDerivAt (fun t ↦ g (r.1, t)) (partialT g r) r.2 :=
    ((hg.differentiable (by norm_num) (r.1, r.2)).comp r.2
      ((differentiableAt_const r.1).prodMk differentiableAt_id)).hasDerivAt
  exact (h1.mul h2).deriv

private lemma contDiff_normSq_c {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1 (fun q ↦ (Complex.normSq (f q) : ℂ)) := by
  have hstar : ContDiff ℝ 1 (fun q ↦ star (f q)) := by
    change ContDiff ℝ 1 (fun q ↦ Complex.conjCLE (f q))
    exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp hf
  have heq : (fun q ↦ (Complex.normSq (f q) : ℂ)) = fun q ↦ f q * star (f q) := by
    ext q; exact (mul_star_eq_normSq'' (f q)).symm
  rw [heq]; exact hf.mul hstar

private lemma partialX_star_c {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (r : ℝ × ℝ) :
    partialX (fun q ↦ star (f q)) r = star (partialX f r) := by
  have h1 : HasDerivAt (fun x ↦ f (x, r.2)) (partialX f r) r.1 :=
    ((hf.differentiable (by norm_num) (r.1, r.2)).comp r.1
      (differentiableAt_id.prodMk (differentiableAt_const r.2))).hasDerivAt
  exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r.1 h1).deriv

private lemma partialT_star_c {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ 1 f) (r : ℝ × ℝ) :
    partialT (fun q ↦ star (f q)) r = star (partialT f r) := by
  have h1 : HasDerivAt (fun t ↦ f (r.1, t)) (partialT f r) r.2 :=
    ((hf.differentiable (by norm_num) (r.1, r.2)).comp r.2
      ((differentiableAt_const r.1).prodMk differentiableAt_id)).hasDerivAt
  exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r.2 h1).deriv

/-- Scale-independence theorem for the 5th-order bare amplitude (Eq. 1028 → Eq. 1053): when
the dressed amplitude `A` satisfies the RG flow PDE Eq. (1053) along `∂_θ` (`partialX`),
differentiating `hoBareAmp \varepsilon A S_1 S_5 Z` cancels all `O(\varepsilon^2)` and
`O(\varepsilon^4)` terms identically, leaving an explicit `O(\varepsilon^6)` remainder
`(\varepsilon^6 R_6 + \varepsilon^8 R_8)` (and likewise along `∂_{\bar{\theta}}`). -/
theorem hoScaleIndependence_order4 (ε : ℝ) {A S₁ S₅ Z : ℝ × ℝ → ℂ}
    (hA : ContDiff ℝ 1 A) (hS₁ : ContDiff ℝ 1 S₁) (hS₅ : ContDiff ℝ 1 S₅) (hZ : ContDiff ℝ 1 Z)
    (r : ℝ × ℝ)
    (hxA : partialX A r = (ε : ℂ) ^ 2 * A r * (Complex.normSq (A r) : ℂ) * partialX S₁ r +
      (ε : ℂ) ^ 4 * A r * (Complex.normSq (A r) : ℂ) ^ 2 *
        (partialX S₅ r - (2 * S₁ r + star (S₁ r)) * partialX S₁ r - partialX Z r)) :
    let nA : ℂ := (Complex.normSq (A r) : ℂ)
    let X : ℂ := -S₅ r + 2 * S₁ r ^ 2 + (Complex.normSq (S₁ r) : ℂ) + Z r
    let G := partialX S₅ r - (2 * S₁ r + star (S₁ r)) * partialX S₁ r - partialX Z r
    let g₂ := partialX S₁ r + star (partialX S₁ r)
    let g₄ := G + star G
    let R₆ := A r * nA ^ 3 * (X * partialX S₁ r - S₁ r * G - g₄ * S₁ r + 2 * g₂ * X)
    let R₈ := A r * nA ^ 4 * (G * X + 2 * g₄ * X)
    partialX (hoBareAmp ε A S₁ S₅ Z) r = (ε : ℂ) ^ 6 * R₆ + (ε : ℂ) ^ 8 * R₈ := by
  intro nA X G g₂ g₄ R₆ R₈
  let dX : ℂ := -partialX S₅ r + 4 * S₁ r * partialX S₁ r +
    star (S₁ r) * partialX S₁ r + S₁ r * star (partialX S₁ r) + partialX Z r
  have hS₁s : ContDiff ℝ 1 (fun q ↦ star (S₁ q)) := by
    change ContDiff ℝ 1 (fun q ↦ Complex.conjCLE (S₁ q))
    exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp hS₁
  let Xf (q : ℝ × ℝ) : ℂ := -S₅ q + 2 * S₁ q ^ 2 + (Complex.normSq (S₁ q) : ℂ) + Z q
  have hXf : ContDiff ℝ 1 Xf :=
    ((hS₅.neg.add (contDiff_const.mul (hS₁.pow 2))).add (contDiff_normSq_c hS₁)).add hZ
  have hnA : ContDiff ℝ 1 (fun q ↦ (Complex.normSq (A q) : ℂ)) := contDiff_normSq_c hA
  let F (q : ℝ × ℝ) : ℂ := 1 - (ε : ℂ) ^ 2 * (Complex.normSq (A q) : ℂ) * S₁ q +
    (ε : ℂ) ^ 4 * (Complex.normSq (A q) : ℂ) ^ 2 * Xf q
  have hF : ContDiff ℝ 1 F :=
    (contDiff_const.sub ((contDiff_const.mul hnA).mul hS₁)).add
      ((contDiff_const.mul (hnA.pow 2)).mul hXf)
  have hbare : hoBareAmp ε A S₁ S₅ Z = fun q ↦ A q * F q := rfl
  have hdnA : partialX (fun q ↦ (Complex.normSq (A q) : ℂ)) r =
      (ε : ℂ) ^ 2 * nA ^ 2 * g₂ + (ε : ℂ) ^ 4 * nA ^ 3 * g₄ := by
    have heq : (fun q ↦ (Complex.normSq (A q) : ℂ)) = fun q ↦ A q * star (A q) := by
      ext q; exact (mul_star_eq_normSq'' (A q)).symm
    have hAs : ContDiff ℝ 1 (fun q ↦ star (A q)) := by
      change ContDiff ℝ 1 (fun q ↦ Complex.conjCLE (A q))
      exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp hA
    rw [heq, partialX_mul_c hA hAs r, partialX_star_c hA r, hxA]
    have hstar_xA : star ((ε : ℂ) ^ 2 * A r * nA * partialX S₁ r +
        (ε : ℂ) ^ 4 * A r * nA ^ 2 * G) =
        (ε : ℂ) ^ 2 * star (A r) * nA * star (partialX S₁ r) +
          (ε : ℂ) ^ 4 * star (A r) * nA ^ 2 * star G := by
      have hn : star nA = nA := by dsimp [nA]; exact Complex.conj_ofReal _
      have heps : star (ε : ℂ) = (ε : ℂ) := Complex.conj_ofReal _
      simp only [star_add, star_mul, star_pow, heps, hn]
      ring
    have hsr (z : ℂ) : (starRingEnd ℂ) z = star z := rfl
    have hAr : A r * star (A r) = nA := mul_star_eq_normSq'' (A r)
    change ((ε : ℂ) ^ 2 * A r * nA * partialX S₁ r + (ε : ℂ) ^ 4 * A r * nA ^ 2 * G) *
        star (A r) + A r * star ((ε : ℂ) ^ 2 * A r * nA * partialX S₁ r +
        (ε : ℂ) ^ 4 * A r * nA ^ 2 * G) =
      (ε : ℂ) ^ 2 * nA ^ 2 * g₂ + (ε : ℂ) ^ 4 * nA ^ 3 * g₄
    rw [hstar_xA]
    dsimp [g₂, g₄]
    simp only [hsr]
    linear_combination ((ε : ℂ) ^ 2 * nA * partialFst S₁ r + (ε : ℂ) ^ 4 * nA ^ 2 * G +
      (ε : ℂ) ^ 2 * nA * star (partialFst S₁ r) + (ε : ℂ) ^ 4 * nA ^ 2 * star G) * hAr
  have hdX : partialX Xf r = dX := by
    have h1 : partialX (fun q ↦ -S₅ q) r = -partialX S₅ r := by
      have hd := partialX_mul_c (contDiff_const (c := (-1 : ℂ))) hS₅ r
      rw [show (fun q ↦ -S₅ q) = fun q ↦ (-1 : ℂ) * S₅ q by ext q; ring, hd, partialX_const]
      ring
    have h2 : partialX (fun q ↦ 2 * S₁ q ^ 2) r = 4 * S₁ r * partialX S₁ r := by
      have hp : partialX (fun q ↦ S₁ q * S₁ q) r = 2 * S₁ r * partialX S₁ r := by
        rw [partialX_mul_c hS₁ hS₁ r]; ring
      have hd := partialX_mul_c (contDiff_const (c := (2 : ℂ))) (hS₁.mul hS₁) r
      have h2eq : (fun q ↦ 2 * S₁ q ^ 2) = fun q ↦ (2 : ℂ) * (S₁ q * S₁ q) := by
        ext q; ring
      rw [h2eq, hd, partialX_const, zero_mul, zero_add, hp]; ring
    have h3 : partialX (fun q ↦ (Complex.normSq (S₁ q) : ℂ)) r =
        star (S₁ r) * partialX S₁ r + S₁ r * star (partialX S₁ r) := by
      have heq : (fun q ↦ (Complex.normSq (S₁ q) : ℂ)) = fun q ↦ S₁ q * star (S₁ q) := by
        ext q; exact (mul_star_eq_normSq'' (S₁ q)).symm
      rw [heq, partialX_mul_c hS₁ hS₁s r, partialX_star_c hS₁ r]; ring
    have hs12 : ContDiff ℝ 1 (fun q ↦ -S₅ q + 2 * S₁ q ^ 2) :=
      hS₅.neg.add (contDiff_const.mul (hS₁.pow 2))
    have hs123 : ContDiff ℝ 1 (fun q ↦ -S₅ q + 2 * S₁ q ^ 2 + (Complex.normSq (S₁ q) : ℂ)) :=
      hs12.add (contDiff_normSq_c hS₁)
    change partialX (fun q ↦ (-S₅ q + 2 * S₁ q ^ 2 + (Complex.normSq (S₁ q) : ℂ)) + Z q) r = _
    rw [partialX_add (hs123.differentiable (by norm_num)) (hZ.differentiable (by norm_num)) r,
      partialX_add (u := fun q ↦ -S₅ q + 2 * S₁ q ^ 2)
        (v := fun q ↦ (Complex.normSq (S₁ q) : ℂ)) (hs12.differentiable (by norm_num))
        ((contDiff_normSq_c hS₁).differentiable (by norm_num)) r,
      partialX_add (u := fun q ↦ -S₅ q) (v := fun q ↦ 2 * S₁ q ^ 2)
        (hS₅.neg.differentiable (by norm_num))
        ((contDiff_const.mul (hS₁.pow 2)).differentiable (by norm_num)) r, h1, h2, h3]
    dsimp [dX]; ring
  have hdF : partialX F r =
      -(ε : ℂ) ^ 2 * (partialX (fun q ↦ (Complex.normSq (A q) : ℂ)) r * S₁ r + nA * partialX S₁ r) +
        (ε : ℂ) ^ 4 * ((2 * nA * partialX (fun q ↦ (Complex.normSq (A q) : ℂ)) r) * X +
          nA ^ 2 * dX) := by
    have ht1 : ContDiff ℝ 1 (fun q ↦ (ε : ℂ) ^ 2 * (Complex.normSq (A q) : ℂ) * S₁ q) :=
      (contDiff_const.mul hnA).mul hS₁
    have ht2 : ContDiff ℝ 1 (fun q ↦ (ε : ℂ) ^ 4 * (Complex.normSq (A q) : ℂ) ^ 2 * Xf q) :=
      (contDiff_const.mul (hnA.pow 2)).mul hXf
    have hFsub : ContDiff ℝ 1 (fun q ↦
        1 - (ε : ℂ) ^ 2 * (Complex.normSq (A q) : ℂ) * S₁ q) := contDiff_const.sub ht1
    change partialX (fun q ↦ (1 - (ε : ℂ) ^ 2 * (Complex.normSq (A q) : ℂ) * S₁ q) +
        (ε : ℂ) ^ 4 * (Complex.normSq (A q) : ℂ) ^ 2 * Xf q) r = _
    rw [partialX_add (hFsub.differentiable (by norm_num)) (ht2.differentiable (by norm_num)) r]
    have hp1 : partialX (fun q ↦ 1 - (ε : ℂ) ^ 2 * (Complex.normSq (A q) : ℂ) * S₁ q) r =
        -(ε : ℂ) ^ 2 * (partialX (fun q ↦ (Complex.normSq (A q) : ℂ)) r * S₁ r +
          nA * partialX S₁ r) := by
      have hs : (fun q ↦ 1 - (ε : ℂ) ^ 2 * (Complex.normSq (A q) : ℂ) * S₁ q) =
          fun q ↦ (1 : ℂ) + -((ε : ℂ) ^ 2 * (Complex.normSq (A q) : ℂ) * S₁ q) := by
        ext q; ring
      rw [hs, partialX_add (differentiable_const (1 : ℂ))
        (ht1.neg.differentiable (by norm_num)) r, partialX_const, zero_add]
      have hmu : (fun q ↦ -((ε : ℂ) ^ 2 * (Complex.normSq (A q) : ℂ) * S₁ q)) =
          fun q ↦ (-(ε : ℂ) ^ 2 * (Complex.normSq (A q) : ℂ)) * S₁ q := by
        ext q; ring
      have hc0 := partialX_mul_c (contDiff_const (c := -(ε : ℂ) ^ 2)) hnA r
      rw [partialX_const, zero_mul, zero_add] at hc0
      rw [hmu, partialX_mul_c (contDiff_const.mul hnA) hS₁ r, hc0]
      dsimp [nA]; ring
    have hp2 : partialX (fun q ↦ (ε : ℂ) ^ 4 * (Complex.normSq (A q) : ℂ) ^ 2 * Xf q) r =
        (ε : ℂ) ^ 4 * ((2 * nA * partialX (fun q ↦ (Complex.normSq (A q) : ℂ)) r) * X +
          nA ^ 2 * dX) := by
      have hsq : partialX (fun q ↦ (Complex.normSq (A q) : ℂ) * (Complex.normSq (A q) : ℂ)) r =
          2 * nA * partialX (fun q ↦ (Complex.normSq (A q) : ℂ)) r := by
        rw [partialX_mul_c hnA hnA r]; dsimp [nA]; ring
      have hc0 := partialX_mul_c (contDiff_const (c := (ε : ℂ) ^ 4)) (hnA.mul hnA) r
      rw [partialX_const, zero_mul, zero_add, hsq] at hc0
      have hmul := partialX_mul_c ((contDiff_const (c := (ε : ℂ) ^ 4)).mul (hnA.mul hnA)) hXf r
      have heq : (fun q ↦ (ε : ℂ) ^ 4 * (Complex.normSq (A q) : ℂ) ^ 2 * Xf q) =
          fun q ↦ ((ε : ℂ) ^ 4 * ((Complex.normSq (A q) : ℂ) *
            (Complex.normSq (A q) : ℂ))) * Xf q := by ext q; ring
      rw [heq, hmul, hc0, hdX]; dsimp [nA, X, Xf]; ring
    rw [hp1, hp2]
  rw [hbare, partialX_mul_c hA hF r, hxA, hdF, hdnA]
  change ((ε : ℂ) ^ 2 * A r * nA * partialX S₁ r + (ε : ℂ) ^ 4 * A r * nA ^ 2 * G) *
      (1 - (ε : ℂ) ^ 2 * nA * S₁ r + (ε : ℂ) ^ 4 * nA ^ 2 * X) + A r * _ = _
  dsimp [R₆, R₈, G, X, dX, g₂, g₄, nA]
  ring

/-- Fifth-order bare complex field `\phi_{B,C} = \sum_{k=1}^5 \varepsilon^k \phi_{k,C}`
(Eqs. 993–1005). -/
def hoBareFieldC (ε a₃ a₄ a₅ a₆ q : ℝ) (A₀ : ℂ) (S₁ S₂ S₃ S₄ S₅ : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) : ℂ :=
  (ε : ℂ) * genericPhi1C q A₀ p +
    (ε : ℂ) ^ 2 * genericPhi2C a₃ q A₀ p +
    (ε : ℂ) ^ 3 * hoPhi3C a₃ a₄ q A₀ S₁ p +
    (ε : ℂ) ^ 4 * hoPhi4C a₃ a₄ a₅ q A₀ S₂ S₃ p +
    (ε : ℂ) ^ 5 * hoPhi5C a₃ a₄ a₅ a₆ q A₀ S₄ S₅ p

/-- Fifth-order renormalized complex field `\phi_{R,C}` after bare-to-dressed substitution
Eq. (1028) (repaired Eq. 1041 with `S_2 - 2\alpha_2 S_1` on `\varepsilon^4 A^2 |A|^2 e^{2i\theta}`).
-/
def hoRenormFieldC (ε a₃ a₄ a₅ a₆ q : ℝ) (A : ℂ) (S₁ S₂ S₃ S₄ Z : ℝ × ℝ → ℂ)
    (p : ℝ × ℝ) : ℂ :=
  let r := (lorentzTheta q p, lorentzThetaBar q p)
  let e1 := Complex.exp (Complex.I * (lorentzTheta q p : ℂ))
  let e2 := Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ))
  let e3 := Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ))
  let e4 := Complex.exp (4 * Complex.I * (lorentzTheta q p : ℂ))
  let e5 := Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ))
  let nA : ℂ := (Complex.normSq A : ℂ)
  (ε : ℂ) * A * e1 +
    (ε : ℂ) ^ 2 * ((hoAlpha2 a₃ : ℂ) * A ^ 2 * e2 + ((hoBeta2 a₃ / 2 : ℝ) : ℂ) * nA) +
    (ε : ℂ) ^ 3 * ((hoAlpha3 a₃ a₄ : ℂ) * A ^ 3 * e3) +
    (ε : ℂ) ^ 4 * ((hoAlpha4 a₃ a₄ a₅ : ℂ) * A ^ 4 * e4 +
      A ^ 2 * nA * e2 * (S₂ r - 2 * (hoAlpha2 a₃ : ℂ) * S₁ r) +
      (1 / 2 : ℂ) * nA ^ 2 *
        (S₃ r - (hoBeta2 a₃ : ℂ) * S₁ r - (hoBeta2 a₃ : ℂ) * star (S₁ r))) +
    (ε : ℂ) ^ 5 * ((hoAlpha5 a₃ a₄ a₅ a₆ : ℂ) * A ^ 5 * e5 +
      A ^ 3 * nA * e3 * (S₄ r - 3 * (hoAlpha3 a₃ a₄ : ℂ) * S₁ r) +
      A * nA ^ 2 * e1 * Z r)

private lemma rem2_poly1_le {x1 x2 u : ℂ} {M : ℝ}
    (hM : 1 ≤ M) (hu : ‖u‖ ≤ 1) (hx1 : ‖x1‖ ≤ M) (hx2 : ‖x2‖ ≤ M) :
    ‖x1 ^ 2 + 2 * x2 + 2 * u * x1 * x2 + u ^ 2 * x2 ^ 2‖ ≤ 6 * M ^ 2 := by
  have c2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have htri : ‖x1 ^ 2 + 2 * x2 + 2 * u * x1 * x2 + u ^ 2 * x2 ^ 2‖ ≤
      ‖x1‖ ^ 2 + 2 * ‖x2‖ + 2 * ‖u‖ * ‖x1‖ * ‖x2‖ + ‖u‖ ^ 2 * ‖x2‖ ^ 2 := by
    calc ‖x1 ^ 2 + 2 * x2 + 2 * u * x1 * x2 + u ^ 2 * x2 ^ 2‖
        ≤ ‖x1 ^ 2 + 2 * x2 + 2 * u * x1 * x2‖ + ‖u ^ 2 * x2 ^ 2‖ := norm_add_le _ _
      _ ≤ (‖x1 ^ 2 + 2 * x2‖ + ‖2 * u * x1 * x2‖) + ‖u ^ 2 * x2 ^ 2‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖x1 ^ 2‖ + ‖2 * x2‖) + ‖2 * u * x1 * x2‖) + ‖u ^ 2 * x2 ^ 2‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ = ‖x1‖ ^ 2 + 2 * ‖x2‖ + 2 * ‖u‖ * ‖x1‖ * ‖x2‖ + ‖u‖ ^ 2 * ‖x2‖ ^ 2 := by
          simp only [norm_pow, norm_mul, c2]
  have h1 : ‖x1‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx1 2
  have h2 : 2 * ‖x2‖ ≤ 2 * M ^ 2 := by nlinarith [hM, hx2]
  have h3 : 2 * ‖u‖ * ‖x1‖ * ‖x2‖ ≤ 2 * M ^ 2 := by
    calc 2 * ‖u‖ * ‖x1‖ * ‖x2‖ ≤ 2 * 1 * M * M := by gcongr
      _ = 2 * M ^ 2 := by ring
  have h4 : ‖u‖ ^ 2 * ‖x2‖ ^ 2 ≤ M ^ 2 := by
    have hu2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
    have hx22 : ‖x2‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx2 2
    nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖x2‖]
  linarith

private lemma rem3_poly1_le {x1 x2 u : ℂ} {M : ℝ}
    (hM : 1 ≤ M) (hu : ‖u‖ ≤ 1) (hx1 : ‖x1‖ ≤ M) (hx2 : ‖x2‖ ≤ M) :
    ‖3 * x2 + 3 * x1 ^ 2 + u * (6 * x1 * x2 + x1 ^ 3) +
        u ^ 2 * (3 * x2 ^ 2 + 3 * x1 ^ 2 * x2) +
        u ^ 3 * (3 * x1 * x2 ^ 2) + u ^ 4 * x2 ^ 3‖ ≤ 23 * M ^ 3 := by
  have c3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  have c6 : ‖(6 : ℂ)‖ = 6 := by norm_num
  have htri : ‖3 * x2 + 3 * x1 ^ 2 + u * (6 * x1 * x2 + x1 ^ 3) +
      u ^ 2 * (3 * x2 ^ 2 + 3 * x1 ^ 2 * x2) +
      u ^ 3 * (3 * x1 * x2 ^ 2) + u ^ 4 * x2 ^ 3‖ ≤
      3 * ‖x2‖ + 3 * ‖x1‖ ^ 2 + ‖u‖ * (6 * ‖x1‖ * ‖x2‖ + ‖x1‖ ^ 3) +
        ‖u‖ ^ 2 * (3 * ‖x2‖ ^ 2 + 3 * ‖x1‖ ^ 2 * ‖x2‖) +
        ‖u‖ ^ 3 * (3 * ‖x1‖ * ‖x2‖ ^ 2) + ‖u‖ ^ 4 * ‖x2‖ ^ 3 := by
    have ha : ‖u * (6 * x1 * x2 + x1 ^ 3)‖ ≤ ‖u‖ * (6 * ‖x1‖ * ‖x2‖ + ‖x1‖ ^ 3) := by
      rw [norm_mul]
      gcongr
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_pow, c6, le_rfl]
    have hb : ‖u ^ 2 * (3 * x2 ^ 2 + 3 * x1 ^ 2 * x2)‖ ≤
        ‖u‖ ^ 2 * (3 * ‖x2‖ ^ 2 + 3 * ‖x1‖ ^ 2 * ‖x2‖) := by
      rw [norm_mul, norm_pow]
      gcongr
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, norm_pow, c3, le_rfl]
    calc _ ≤ ‖3 * x2 + 3 * x1 ^ 2 + u * (6 * x1 * x2 + x1 ^ 3) +
            u ^ 2 * (3 * x2 ^ 2 + 3 * x1 ^ 2 * x2) + u ^ 3 * (3 * x1 * x2 ^ 2)‖ +
            ‖u ^ 4 * x2 ^ 3‖ := norm_add_le _ _
      _ ≤ (‖3 * x2 + 3 * x1 ^ 2 + u * (6 * x1 * x2 + x1 ^ 3) +
            u ^ 2 * (3 * x2 ^ 2 + 3 * x1 ^ 2 * x2)‖ + ‖u ^ 3 * (3 * x1 * x2 ^ 2)‖) +
            ‖u ^ 4 * x2 ^ 3‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖3 * x2 + 3 * x1 ^ 2 + u * (6 * x1 * x2 + x1 ^ 3)‖ +
            ‖u ^ 2 * (3 * x2 ^ 2 + 3 * x1 ^ 2 * x2)‖) + ‖u ^ 3 * (3 * x1 * x2 ^ 2)‖) +
            ‖u ^ 4 * x2 ^ 3‖ := add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ (((‖3 * x2 + 3 * x1 ^ 2‖ + ‖u * (6 * x1 * x2 + x1 ^ 3)‖) +
            ‖u ^ 2 * (3 * x2 ^ 2 + 3 * x1 ^ 2 * x2)‖) + ‖u ^ 3 * (3 * x1 * x2 ^ 2)‖) +
            ‖u ^ 4 * x2 ^ 3‖ :=
          add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
      _ ≤ ‖3 * x2‖ + ‖3 * x1 ^ 2‖ + ‖u * (6 * x1 * x2 + x1 ^ 3)‖ +
            ‖u ^ 2 * (3 * x2 ^ 2 + 3 * x1 ^ 2 * x2)‖ + ‖u ^ 3 * (3 * x1 * x2 ^ 2)‖ +
            ‖u ^ 4 * x2 ^ 3‖ := by
          linarith [norm_add_le (3 * x2) (3 * x1 ^ 2)]
      _ ≤ _ := by
          have hc : ‖3 * x2‖ = 3 * ‖x2‖ := by rw [norm_mul, c3]
          have hd : ‖3 * x1 ^ 2‖ = 3 * ‖x1‖ ^ 2 := by rw [norm_mul, norm_pow, c3]
          have he : ‖u ^ 3 * (3 * x1 * x2 ^ 2)‖ = ‖u‖ ^ 3 * (3 * ‖x1‖ * ‖x2‖ ^ 2) := by
            simp only [norm_mul, norm_pow, c3]
          have hf : ‖u ^ 4 * x2 ^ 3‖ = ‖u‖ ^ 4 * ‖x2‖ ^ 3 := by rw [norm_mul, norm_pow, norm_pow]
          linarith
  have hM12 : M ≤ M ^ 2 := by nlinarith [hM]
  have hM23 : M ^ 2 ≤ M ^ 3 := by nlinarith [hM]
  have hM13 : M ≤ M ^ 3 := hM12.trans hM23
  have hu2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
  have hu3 : ‖u‖ ^ 3 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
  have hu4 : ‖u‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
  have hx12 : ‖x1‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx1 2
  have hx13 : ‖x1‖ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hx1 3
  have hx22 : ‖x2‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx2 2
  have hx23 : ‖x2‖ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hx2 3
  have h1 : ‖u‖ * (6 * ‖x1‖ * ‖x2‖ + ‖x1‖ ^ 3) ≤ 7 * M ^ 3 := by
    calc ‖u‖ * (6 * ‖x1‖ * ‖x2‖ + ‖x1‖ ^ 3) ≤ 1 * (6 * M * M + M ^ 3) := by gcongr
      _ ≤ 7 * M ^ 3 := by linarith
  have h2 : ‖u‖ ^ 2 * (3 * ‖x2‖ ^ 2 + 3 * ‖x1‖ ^ 2 * ‖x2‖) ≤ 6 * M ^ 3 := by
    calc ‖u‖ ^ 2 * (3 * ‖x2‖ ^ 2 + 3 * ‖x1‖ ^ 2 * ‖x2‖) ≤ 1 * (3 * M ^ 2 + 3 * M ^ 2 * M) := by
          gcongr
      _ ≤ 6 * M ^ 3 := by linarith
  have h3 : ‖u‖ ^ 3 * (3 * ‖x1‖ * ‖x2‖ ^ 2) ≤ 3 * M ^ 3 := by
    calc ‖u‖ ^ 3 * (3 * ‖x1‖ * ‖x2‖ ^ 2) ≤ 1 * (3 * M * M ^ 2) := by gcongr
      _ = 3 * M ^ 3 := by ring
  have h4 : ‖u‖ ^ 4 * ‖x2‖ ^ 3 ≤ M ^ 3 := by
    calc ‖u‖ ^ 4 * ‖x2‖ ^ 3 ≤ 1 * M ^ 3 := mul_le_mul hu4 hx23 (by positivity) zero_le_one
      _ = M ^ 3 := one_mul _
  linarith

private lemma rem3_poly2_le {x1 x2 y1 y2 u : ℂ} {M : ℝ}
    (hM : 1 ≤ M) (hu : ‖u‖ ≤ 1) (hx1 : ‖x1‖ ≤ M) (hx2 : ‖x2‖ ≤ M)
    (hy1 : ‖y1‖ ≤ M) (hy2 : ‖y2‖ ≤ M) :
    ‖x2 + y2 + x1 * y1 + u * (x1 * y2 + x2 * y1) + u ^ 2 * (x2 * y2)‖ ≤ 6 * M ^ 2 := by
  have htri : ‖x2 + y2 + x1 * y1 + u * (x1 * y2 + x2 * y1) + u ^ 2 * (x2 * y2)‖ ≤
      ‖x2‖ + ‖y2‖ + ‖x1‖ * ‖y1‖ + ‖u‖ * (‖x1‖ * ‖y2‖ + ‖x2‖ * ‖y1‖) +
        ‖u‖ ^ 2 * (‖x2‖ * ‖y2‖) := by
    have ha : ‖u * (x1 * y2 + x2 * y1)‖ ≤ ‖u‖ * (‖x1‖ * ‖y2‖ + ‖x2‖ * ‖y1‖) := by
      rw [norm_mul]
      gcongr
      exact (norm_add_le _ _).trans (by simp only [norm_mul, le_rfl])
    calc _ ≤ ‖x2 + y2 + x1 * y1 + u * (x1 * y2 + x2 * y1)‖ + ‖u ^ 2 * (x2 * y2)‖ := norm_add_le _ _
      _ ≤ (‖x2 + y2 + x1 * y1‖ + ‖u * (x1 * y2 + x2 * y1)‖) + ‖u ^ 2 * (x2 * y2)‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖x2 + y2‖ + ‖x1 * y1‖) + ‖u * (x1 * y2 + x2 * y1)‖) + ‖u ^ 2 * (x2 * y2)‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ ‖x2‖ + ‖y2‖ + ‖x1‖ * ‖y1‖ + ‖u * (x1 * y2 + x2 * y1)‖ + ‖u ^ 2 * (x2 * y2)‖ := by
          have := norm_add_le x2 y2
          have := norm_mul x1 y1
          linarith
      _ ≤ _ := by
          have : ‖u ^ 2 * (x2 * y2)‖ = ‖u‖ ^ 2 * (‖x2‖ * ‖y2‖) := by
            rw [norm_mul, norm_pow, norm_mul]
          linarith
  have hu2 : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
  have hM12 : M ≤ M ^ 2 := by nlinarith [hM]
  have h1 : ‖x1‖ * ‖y1‖ ≤ M ^ 2 :=
    (mul_le_mul hx1 hy1 (norm_nonneg _) (by positivity)).trans_eq (sq M).symm
  have h2 : ‖u‖ * (‖x1‖ * ‖y2‖ + ‖x2‖ * ‖y1‖) ≤ 2 * M ^ 2 := by
    calc ‖u‖ * (‖x1‖ * ‖y2‖ + ‖x2‖ * ‖y1‖) ≤ 1 * (M * M + M * M) := by gcongr
      _ = 2 * M ^ 2 := by ring
  have h3 : ‖u‖ ^ 2 * (‖x2‖ * ‖y2‖) ≤ M ^ 2 := by
    calc ‖u‖ ^ 2 * (‖x2‖ * ‖y2‖) ≤ 1 * (M * M) := by gcongr
      _ = M ^ 2 := by ring
  linarith

private lemma rem4_poly1_le {gx x1 x2 u : ℂ} {M : ℝ}
    (hM : 1 ≤ M) (hgx : ‖gx‖ ≤ M) (hx12 : ‖x1 + u * x2‖ ≤ 2 * M) :
    ‖(4 + 6 * gx + 4 * gx ^ 2 + gx ^ 3) * (x1 + u * x2)‖ ≤ 30 * M ^ 4 := by
  have c4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  have c6 : ‖(6 : ℂ)‖ = 6 := by norm_num
  rw [norm_mul]
  have htri : ‖4 + 6 * gx + 4 * gx ^ 2 + gx ^ 3‖ ≤
      4 + 6 * ‖gx‖ + 4 * ‖gx‖ ^ 2 + ‖gx‖ ^ 3 := by
    calc _ ≤ ‖4 + 6 * gx + 4 * gx ^ 2‖ + ‖gx ^ 3‖ := norm_add_le _ _
      _ ≤ (‖4 + 6 * gx‖ + ‖4 * gx ^ 2‖) + ‖gx ^ 3‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖(4 : ℂ)‖ + ‖6 * gx‖) + ‖4 * gx ^ 2‖) + ‖gx ^ 3‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ = 4 + 6 * ‖gx‖ + 4 * ‖gx‖ ^ 2 + ‖gx‖ ^ 3 := by simp only [norm_mul, norm_pow, c4, c6]
  have hM0 : 1 ≤ M ^ 3 := one_le_pow₀ hM
  have hM12 : M ≤ M ^ 2 := by nlinarith [hM]
  have hM2 : M ^ 2 ≤ M ^ 3 := by nlinarith [hM]
  have hM1 : M ≤ M ^ 3 := hM12.trans hM2
  have hgx2 : ‖gx‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgx 2
  have hgx3 : ‖gx‖ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hgx 3
  have h1 : ‖4 + 6 * gx + 4 * gx ^ 2 + gx ^ 3‖ ≤ 15 * M ^ 3 := by linarith
  calc ‖4 + 6 * gx + 4 * gx ^ 2 + gx ^ 3‖ * ‖x1 + u * x2‖
      ≤ (15 * M ^ 3) * (2 * M) := mul_le_mul h1 hx12 (norm_nonneg _) (by positivity)
    _ = 30 * M ^ 4 := by ring

private lemma rem4_poly2_le {x1 x2 y1 y2 u gy : ℂ} {M : ℝ}
    (hM : 1 ≤ M) (hu : ‖u‖ ≤ 1) (hx1 : ‖x1‖ ≤ M) (hx2 : ‖x2‖ ≤ M)
    (hx12 : ‖x1 + u * x2‖ ≤ 2 * M) (hy12 : ‖y1 + u * y2‖ ≤ 2 * M)
    (h1gy : ‖1 + gy‖ ≤ 2 * M) :
    ‖(2 * x1 + 2 * u * x2 + u * (x1 + u * x2) ^ 2) * (1 + gy) + (y1 + u * y2)‖ ≤ 18 * M ^ 3 := by
  have c2 : ‖(2 : ℂ)‖ = 2 := by norm_num
  have htri : ‖(2 * x1 + 2 * u * x2 + u * (x1 + u * x2) ^ 2) * (1 + gy) + (y1 + u * y2)‖ ≤
      ‖2 * x1 + 2 * u * x2 + u * (x1 + u * x2) ^ 2‖ * ‖1 + gy‖ + ‖y1 + u * y2‖ :=
    (norm_add_le _ _).trans (by rw [norm_mul])
  have ht : ‖2 * x1 + 2 * u * x2 + u * (x1 + u * x2) ^ 2‖ ≤
      2 * ‖x1‖ + 2 * ‖u‖ * ‖x2‖ + ‖u‖ * ‖x1 + u * x2‖ ^ 2 := by
    calc _ ≤ ‖2 * x1 + 2 * u * x2‖ + ‖u * (x1 + u * x2) ^ 2‖ := norm_add_le _ _
      _ ≤ (‖2 * x1‖ + ‖2 * u * x2‖) + ‖u * (x1 + u * x2) ^ 2‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ = 2 * ‖x1‖ + 2 * ‖u‖ * ‖x2‖ + ‖u‖ * ‖x1 + u * x2‖ ^ 2 := by
          simp only [norm_mul, norm_pow, c2]
  have hsq : ‖x1 + u * x2‖ ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx12 2
  have hux : 2 * ‖u‖ * ‖x2‖ ≤ 2 * M := by nlinarith [norm_nonneg u, hu, hx2]
  have hsq' : ‖u‖ * ‖x1 + u * x2‖ ^ 2 ≤ 4 * M ^ 2 := by
    calc ‖u‖ * ‖x1 + u * x2‖ ^ 2 ≤ 1 * (2 * M) ^ 2 := by gcongr
      _ = 4 * M ^ 2 := by ring
  have hM12 : M ≤ M ^ 2 := by nlinarith [hM]
  have h1 : ‖2 * x1 + 2 * u * x2 + u * (x1 + u * x2) ^ 2‖ ≤ 8 * M ^ 2 := by linarith
  have hM23 : M ^ 2 ≤ M ^ 3 := by nlinarith [hM]
  have hM13 : M ≤ M ^ 3 := hM12.trans hM23
  calc ‖(2 * x1 + 2 * u * x2 + u * (x1 + u * x2) ^ 2) * (1 + gy) + (y1 + u * y2)‖
      ≤ ‖2 * x1 + 2 * u * x2 + u * (x1 + u * x2) ^ 2‖ * ‖1 + gy‖ + ‖y1 + u * y2‖ := htri
    _ ≤ (8 * M ^ 2) * (2 * M) + 2 * M := by gcongr
    _ ≤ 18 * M ^ 3 := by linarith

private lemma rem5_poly1_le {gx x1 x2 u : ℂ} {M : ℝ}
    (hM : 1 ≤ M) (hgx : ‖gx‖ ≤ M) (hx12 : ‖x1 + u * x2‖ ≤ 2 * M) :
    ‖(5 + 10 * gx + 10 * gx ^ 2 + 5 * gx ^ 3 + gx ^ 4) * (x1 + u * x2)‖ ≤ 62 * M ^ 5 := by
  have c5 : ‖(5 : ℂ)‖ = 5 := by norm_num
  have c10 : ‖(10 : ℂ)‖ = 10 := by norm_num
  rw [norm_mul]
  have htri : ‖5 + 10 * gx + 10 * gx ^ 2 + 5 * gx ^ 3 + gx ^ 4‖ ≤
      5 + 10 * ‖gx‖ + 10 * ‖gx‖ ^ 2 + 5 * ‖gx‖ ^ 3 + ‖gx‖ ^ 4 := by
    calc _ ≤ ‖5 + 10 * gx + 10 * gx ^ 2 + 5 * gx ^ 3‖ + ‖gx ^ 4‖ := norm_add_le _ _
      _ ≤ (‖5 + 10 * gx + 10 * gx ^ 2‖ + ‖5 * gx ^ 3‖) + ‖gx ^ 4‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖5 + 10 * gx‖ + ‖10 * gx ^ 2‖) + ‖5 * gx ^ 3‖) + ‖gx ^ 4‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ (((‖(5 : ℂ)‖ + ‖10 * gx‖) + ‖10 * gx ^ 2‖) + ‖5 * gx ^ 3‖) + ‖gx ^ 4‖ :=
          add_le_add (add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl) le_rfl
      _ = 5 + 10 * ‖gx‖ + 10 * ‖gx‖ ^ 2 + 5 * ‖gx‖ ^ 3 + ‖gx‖ ^ 4 := by
          simp only [norm_mul, norm_pow, c5, c10]
  have hM0 : 1 ≤ M ^ 4 := one_le_pow₀ hM
  have hM12 : M ≤ M ^ 2 := by nlinarith [hM]
  have hM23 : M ^ 2 ≤ M ^ 3 := by nlinarith [hM]
  have hM3 : M ^ 3 ≤ M ^ 4 := by nlinarith [hM]
  have hM2 : M ^ 2 ≤ M ^ 4 := hM23.trans hM3
  have hM1 : M ≤ M ^ 4 := hM12.trans hM2
  have hgx2 : ‖gx‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgx 2
  have hgx3 : ‖gx‖ ^ 3 ≤ M ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hgx 3
  have hgx4 : ‖gx‖ ^ 4 ≤ M ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hgx 4
  have h1 : ‖5 + 10 * gx + 10 * gx ^ 2 + 5 * gx ^ 3 + gx ^ 4‖ ≤ 31 * M ^ 4 := by linarith
  calc ‖5 + 10 * gx + 10 * gx ^ 2 + 5 * gx ^ 3 + gx ^ 4‖ * ‖x1 + u * x2‖
      ≤ (31 * M ^ 4) * (2 * M) := mul_le_mul h1 hx12 (norm_nonneg _) (by positivity)
    _ = 62 * M ^ 5 := by ring

private lemma rem5_poly2_le {gx x1 x2 y1 y2 u gy : ℂ} {M : ℝ}
    (hM : 1 ≤ M) (hgx : ‖gx‖ ≤ M) (hx12 : ‖x1 + u * x2‖ ≤ 2 * M)
    (hy12 : ‖y1 + u * y2‖ ≤ 2 * M) (h1gy : ‖1 + gy‖ ≤ 2 * M) :
    ‖(3 + 3 * gx + gx ^ 2) * (x1 + u * x2) * (1 + gy) + (y1 + u * y2)‖ ≤ 30 * M ^ 4 := by
  have c3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  have htri : ‖(3 + 3 * gx + gx ^ 2) * (x1 + u * x2) * (1 + gy) + (y1 + u * y2)‖ ≤
      ‖3 + 3 * gx + gx ^ 2‖ * ‖x1 + u * x2‖ * ‖1 + gy‖ + ‖y1 + u * y2‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_mul, norm_mul]
  have ht : ‖3 + 3 * gx + gx ^ 2‖ ≤ 3 + 3 * ‖gx‖ + ‖gx‖ ^ 2 := by
    calc _ ≤ ‖3 + 3 * gx‖ + ‖gx ^ 2‖ := norm_add_le _ _
      _ ≤ (‖(3 : ℂ)‖ + ‖3 * gx‖) + ‖gx ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
      _ = 3 + 3 * ‖gx‖ + ‖gx‖ ^ 2 := by simp only [norm_mul, norm_pow, c3]
  have hM0 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  have hM1 : M ≤ M ^ 2 := by nlinarith [hM]
  have hgx2 : ‖gx‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgx 2
  have h1 : ‖3 + 3 * gx + gx ^ 2‖ ≤ 7 * M ^ 2 := by linarith
  have hM23 : M ^ 2 ≤ M ^ 3 := by nlinarith [hM]
  have hM34 : M ^ 3 ≤ M ^ 4 := by nlinarith [hM]
  have hM14 : M ≤ M ^ 4 := hM1.trans (hM23.trans hM34)
  calc ‖(3 + 3 * gx + gx ^ 2) * (x1 + u * x2) * (1 + gy) + (y1 + u * y2)‖
      ≤ ‖3 + 3 * gx + gx ^ 2‖ * ‖x1 + u * x2‖ * ‖1 + gy‖ + ‖y1 + u * y2‖ := htri
    _ ≤ (7 * M ^ 2) * (2 * M) * (2 * M) + 2 * M := by gcongr
    _ ≤ 30 * M ^ 4 := by linarith

private lemma rem5_poly3_le {x1 x2 y1 y2 u gy : ℂ} {M : ℝ}
    (hM : 1 ≤ M) (hx12 : ‖x1 + u * x2‖ ≤ 2 * M) (hy12 : ‖y1 + u * y2‖ ≤ 2 * M)
    (h1gy : ‖1 + gy‖ ≤ 2 * M) (h2gy : ‖2 + gy‖ ≤ 3 * M) :
    ‖(x1 + u * x2) * (1 + gy) ^ 2 + (2 + gy) * (y1 + u * y2)‖ ≤ 14 * M ^ 3 := by
  have htri : ‖(x1 + u * x2) * (1 + gy) ^ 2 + (2 + gy) * (y1 + u * y2)‖ ≤
      ‖x1 + u * x2‖ * ‖1 + gy‖ ^ 2 + ‖2 + gy‖ * ‖y1 + u * y2‖ :=
    (norm_add_le _ _).trans (add_le_add (by rw [norm_mul, norm_pow]) (by rw [norm_mul]))
  have h1gy2 : ‖1 + gy‖ ^ 2 ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1gy 2
  have h1 : ‖x1 + u * x2‖ * ‖1 + gy‖ ^ 2 ≤ 8 * M ^ 3 := by
    calc ‖x1 + u * x2‖ * ‖1 + gy‖ ^ 2 ≤ (2 * M) * (2 * M) ^ 2 := by gcongr
      _ = 8 * M ^ 3 := by ring
  have h2 : ‖2 + gy‖ * ‖y1 + u * y2‖ ≤ 6 * M ^ 2 := by
    calc ‖2 + gy‖ * ‖y1 + u * y2‖ ≤ (3 * M) * (2 * M) := by gcongr
      _ = 6 * M ^ 2 := by ring
  have hM23 : M ^ 2 ≤ M ^ 3 := by nlinarith [hM]
  linarith

private lemma hoDiff_hd4_alg (ε : ℝ)
    (al2 be2 al4 A nA e2 e4 s1 s1b s2 s3 gx gy u x₁ x₂ y₁ y₂' rem4 : ℂ)
    (hgx : gx = u * (x₁ + u * x₂)) (hgy : gy = u * (y₁ + u * y₂'))
    (he6 : (ε : ℂ) ^ 6 = (ε : ℂ) ^ 4 * u)
    (hrem4 : rem4 = al4 * A ^ 4 * e4 * ((4 + 6 * gx + 4 * gx ^ 2 + gx ^ 3) * (x₁ + u * x₂)) +
      A ^ 2 * nA * s2 * e2 *
        ((2 * x₁ + 2 * u * x₂ + u * (x₁ + u * x₂) ^ 2) * (1 + gy) + (y₁ + u * y₂')) +
      (1 / 2 : ℂ) * nA ^ 2 * s3 * ((2 + gy) * (y₁ + u * y₂'))) :
    (ε : ℂ) ^ 4 * (al4 * (A * (1 + gx)) ^ 4 * e4 +
        (A * (1 + gx)) ^ 2 * (nA * (1 + gy)) * s2 * e2 +
        (1 / 2 : ℂ) * (nA * (1 + gy)) ^ 2 * s3) -
      (ε : ℂ) ^ 4 * (al4 * A ^ 4 * e4 +
        A ^ 2 * nA * e2 * (s2 - 2 * al2 * s1) +
        (1 / 2 : ℂ) * nA ^ 2 * (s3 - be2 * s1 - be2 * s1b)) =
      (ε : ℂ) ^ 4 * (2 * al2 * A ^ 2 * nA * e2 * s1 +
        (be2 / 2) * nA ^ 2 * (s1 + s1b)) + (ε : ℂ) ^ 6 * rem4 := by
  have hgxf : gx = u * (x₁ + u * x₂) := hgx
  have hgyf : gy = u * (y₁ + u * y₂') := hgy
  have hg4 : (1 + gx) ^ 4 - 1 =
      u * ((4 + 6 * gx + 4 * gx ^ 2 + gx ^ 3) * (x₁ + u * x₂)) := by
    calc (1 + gx) ^ 4 - 1 = (4 + 6 * gx + 4 * gx ^ 2 + gx ^ 3) * gx := by ring
      _ = u * ((4 + 6 * gx + 4 * gx ^ 2 + gx ^ 3) * (x₁ + u * x₂)) := by rw [hgxf]; ring
  have hg2 : (1 + gx) ^ 2 * (1 + gy) - 1 =
      u * ((2 * x₁ + 2 * u * x₂ + u * (x₁ + u * x₂) ^ 2) * (1 + gy) + (y₁ + u * y₂')) := by
    calc (1 + gx) ^ 2 * (1 + gy) - 1 = (2 * gx + gx ^ 2) * (1 + gy) + gy := by ring
      _ = u * ((2 * x₁ + 2 * u * x₂ + u * (x₁ + u * x₂) ^ 2) * (1 + gy) +
            (y₁ + u * y₂')) := by rw [hgxf, hgyf]; ring
  have hgy2 : (1 + gy) ^ 2 - 1 = u * ((2 + gy) * (y₁ + u * y₂')) := by
    calc (1 + gy) ^ 2 - 1 = (2 + gy) * gy := by ring
      _ = u * ((2 + gy) * (y₁ + u * y₂')) := by rw [hgyf]; ring
  have ht1 : (ε : ℂ) ^ 4 * (al4 * (A * (1 + gx)) ^ 4 * e4) - (ε : ℂ) ^ 4 * (al4 * A ^ 4 * e4) =
      (ε : ℂ) ^ 6 * (al4 * A ^ 4 * e4 *
        ((4 + 6 * gx + 4 * gx ^ 2 + gx ^ 3) * (x₁ + u * x₂))) := by
    rw [he6]; linear_combination (ε : ℂ) ^ 4 * al4 * A ^ 4 * e4 * hg4
  have ht2 : (ε : ℂ) ^ 4 * ((A * (1 + gx)) ^ 2 * (nA * (1 + gy)) * s2 * e2) -
      (ε : ℂ) ^ 4 * (A ^ 2 * nA * e2 * (s2 - 2 * al2 * s1)) =
      (ε : ℂ) ^ 4 * (2 * al2 * A ^ 2 * nA * e2 * s1) +
        (ε : ℂ) ^ 6 * (A ^ 2 * nA * s2 * e2 *
          ((2 * x₁ + 2 * u * x₂ + u * (x₁ + u * x₂) ^ 2) * (1 + gy) + (y₁ + u * y₂'))) := by
    rw [he6]; linear_combination (ε : ℂ) ^ 4 * A ^ 2 * nA * s2 * e2 * hg2
  have ht3 : (ε : ℂ) ^ 4 * ((1 / 2 : ℂ) * (nA * (1 + gy)) ^ 2 * s3) -
      (ε : ℂ) ^ 4 * ((1 / 2 : ℂ) * nA ^ 2 * (s3 - be2 * s1 - be2 * s1b)) =
      (ε : ℂ) ^ 4 * ((be2 / 2) * nA ^ 2 * (s1 + s1b)) +
        (ε : ℂ) ^ 6 * ((1 / 2 : ℂ) * nA ^ 2 * s3 * ((2 + gy) * (y₁ + u * y₂'))) := by
    rw [he6]; linear_combination (ε : ℂ) ^ 4 * (1 / 2 : ℂ) * nA ^ 2 * s3 * hgy2
  rw [hrem4]
  linear_combination ht1 + ht2 + ht3

private lemma hoDiff_hd5_alg (ε : ℝ)
    (al3 al5 A nA e1 e3 e5 s1 s4 s5 z gx gy u x₁ x₂ y₁ y₂' rem5 : ℂ)
    (hgx : gx = u * (x₁ + u * x₂)) (hgy : gy = u * (y₁ + u * y₂'))
    (he7 : (ε : ℂ) ^ 7 = (ε : ℂ) ^ 5 * u)
    (hrem5 : rem5 = al5 * A ^ 5 * e5 *
        ((5 + 10 * gx + 10 * gx ^ 2 + 5 * gx ^ 3 + gx ^ 4) * (x₁ + u * x₂)) +
      A ^ 3 * nA * s4 * e3 *
        ((3 + 3 * gx + gx ^ 2) * (x₁ + u * x₂) * (1 + gy) + (y₁ + u * y₂')) +
      A * nA ^ 2 * s5 * e1 * ((x₁ + u * x₂) * (1 + gy) ^ 2 + (2 + gy) * (y₁ + u * y₂'))) :
    (ε : ℂ) ^ 5 * (al5 * (A * (1 + gx)) ^ 5 * e5 +
        (A * (1 + gx)) ^ 3 * (nA * (1 + gy)) * s4 * e3 +
        (A * (1 + gx)) * (nA * (1 + gy)) ^ 2 * s5 * e1) -
      (ε : ℂ) ^ 5 * (al5 * A ^ 5 * e5 +
        A ^ 3 * nA * e3 * (s4 - 3 * al3 * s1) + A * nA ^ 2 * e1 * z) =
      (ε : ℂ) ^ 5 * (3 * al3 * A ^ 3 * nA * e3 * s1 + A * nA ^ 2 * e1 * (s5 - z)) +
        (ε : ℂ) ^ 7 * rem5 := by
  have hg5 : (1 + gx) ^ 5 - 1 =
      u * ((5 + 10 * gx + 10 * gx ^ 2 + 5 * gx ^ 3 + gx ^ 4) * (x₁ + u * x₂)) := by
    calc (1 + gx) ^ 5 - 1 = (5 + 10 * gx + 10 * gx ^ 2 + 5 * gx ^ 3 + gx ^ 4) * gx := by ring
      _ = u * ((5 + 10 * gx + 10 * gx ^ 2 + 5 * gx ^ 3 + gx ^ 4) * (x₁ + u * x₂)) := by
          rw [hgx]; ring
  have hg31 : (1 + gx) ^ 3 * (1 + gy) - 1 =
      u * ((3 + 3 * gx + gx ^ 2) * (x₁ + u * x₂) * (1 + gy) + (y₁ + u * y₂')) := by
    calc (1 + gx) ^ 3 * (1 + gy) - 1 = (3 + 3 * gx + gx ^ 2) * gx * (1 + gy) + gy := by ring
      _ = u * ((3 + 3 * gx + gx ^ 2) * (x₁ + u * x₂) * (1 + gy) + (y₁ + u * y₂')) := by
          rw [hgx, hgy]; ring
  have hg12 : (1 + gx) * (1 + gy) ^ 2 - 1 =
      u * ((x₁ + u * x₂) * (1 + gy) ^ 2 + (2 + gy) * (y₁ + u * y₂')) := by
    calc (1 + gx) * (1 + gy) ^ 2 - 1 = gx * (1 + gy) ^ 2 + (2 + gy) * gy := by ring
      _ = u * ((x₁ + u * x₂) * (1 + gy) ^ 2 + (2 + gy) * (y₁ + u * y₂')) := by
          rw [hgx, hgy]; ring
  have ht1 : (ε : ℂ) ^ 5 * (al5 * (A * (1 + gx)) ^ 5 * e5) - (ε : ℂ) ^ 5 * (al5 * A ^ 5 * e5) =
      (ε : ℂ) ^ 7 * (al5 * A ^ 5 * e5 *
        ((5 + 10 * gx + 10 * gx ^ 2 + 5 * gx ^ 3 + gx ^ 4) * (x₁ + u * x₂))) := by
    rw [he7]; linear_combination (ε : ℂ) ^ 5 * al5 * A ^ 5 * e5 * hg5
  have ht2 : (ε : ℂ) ^ 5 * ((A * (1 + gx)) ^ 3 * (nA * (1 + gy)) * s4 * e3) -
      (ε : ℂ) ^ 5 * (A ^ 3 * nA * e3 * (s4 - 3 * al3 * s1)) =
      (ε : ℂ) ^ 5 * (3 * al3 * A ^ 3 * nA * e3 * s1) +
        (ε : ℂ) ^ 7 * (A ^ 3 * nA * s4 * e3 *
          ((3 + 3 * gx + gx ^ 2) * (x₁ + u * x₂) * (1 + gy) + (y₁ + u * y₂'))) := by
    rw [he7]; linear_combination (ε : ℂ) ^ 5 * A ^ 3 * nA * s4 * e3 * hg31
  have ht3 : (ε : ℂ) ^ 5 * ((A * (1 + gx)) * (nA * (1 + gy)) ^ 2 * s5 * e1) -
      (ε : ℂ) ^ 5 * (A * nA ^ 2 * e1 * z) =
      (ε : ℂ) ^ 5 * (A * nA ^ 2 * e1 * (s5 - z)) +
        (ε : ℂ) ^ 7 * (A * nA ^ 2 * s5 * e1 *
          ((x₁ + u * x₂) * (1 + gy) ^ 2 + (2 + gy) * (y₁ + u * y₂'))) := by
    rw [he7]; linear_combination (ε : ℂ) ^ 5 * A * nA ^ 2 * s5 * e1 * hg12
  rw [hrem5]
  linear_combination ht1 + ht2 + ht3

private lemma hoDiff_alg (ε : ℝ)
    (al2 be2 al3 al4 al5 A nA e1 e2 e3 e4 e5 s1 s1b s2 s3 s4 s5 z x₁ x₂ y₁ y₂' gx gy u : ℂ)
    (hx₁ : x₁ = -nA * s1) (hx₂ : x₂ = nA ^ 2 * (-s5 + 2 * s1 ^ 2 + s1 * s1b + z))
    (hy₁ : y₁ = -nA * (s1 + s1b)) (hu : u = (ε : ℂ) ^ 2)
    (hgx : gx = u * x₁ + u ^ 2 * x₂) (hgy : gy = u * y₁ + u ^ 2 * y₂') :
    let rem2 : ℂ := al2 * A ^ 2 * e2 * (x₁ ^ 2 + 2 * x₂ + 2 * u * x₁ * x₂ + u ^ 2 * x₂ ^ 2) +
      (be2 / 2) * nA * y₂'
    let rem3 : ℂ := al3 * A ^ 3 * e3 *
        (3 * x₂ + 3 * x₁ ^ 2 + u * (6 * x₁ * x₂ + x₁ ^ 3) +
          u ^ 2 * (3 * x₂ ^ 2 + 3 * x₁ ^ 2 * x₂) + u ^ 3 * (3 * x₁ * x₂ ^ 2) + u ^ 4 * x₂ ^ 3) +
      A * nA * e1 * s1 * (x₂ + y₂' + x₁ * y₁ + u * (x₁ * y₂' + x₂ * y₁) + u ^ 2 * (x₂ * y₂'))
    let rem4 : ℂ := al4 * A ^ 4 * e4 * ((4 + 6 * gx + 4 * gx ^ 2 + gx ^ 3) * (x₁ + u * x₂)) +
      A ^ 2 * nA * s2 * e2 *
        ((2 * x₁ + 2 * u * x₂ + u * (x₁ + u * x₂) ^ 2) * (1 + gy) + (y₁ + u * y₂')) +
      (1 / 2 : ℂ) * nA ^ 2 * s3 * ((2 + gy) * (y₁ + u * y₂'))
    let rem5 : ℂ := al5 * A ^ 5 * e5 *
        ((5 + 10 * gx + 10 * gx ^ 2 + 5 * gx ^ 3 + gx ^ 4) * (x₁ + u * x₂)) +
      A ^ 3 * nA * s4 * e3 *
        ((3 + 3 * gx + gx ^ 2) * (x₁ + u * x₂) * (1 + gy) + (y₁ + u * y₂')) +
      A * nA ^ 2 * s5 * e1 * ((x₁ + u * x₂) * (1 + gy) ^ 2 + (2 + gy) * (y₁ + u * y₂'))
    ((ε : ℂ) * (A * (1 + gx) * e1) +
        (ε : ℂ) ^ 2 * (al2 * (A * (1 + gx)) ^ 2 * e2 + (be2 / 2) * (nA * (1 + gy))) +
        (ε : ℂ) ^ 3 * (al3 * (A * (1 + gx)) ^ 3 * e3 +
          (A * (1 + gx)) * (nA * (1 + gy)) * s1 * e1) +
        (ε : ℂ) ^ 4 * (al4 * (A * (1 + gx)) ^ 4 * e4 +
          (A * (1 + gx)) ^ 2 * (nA * (1 + gy)) * s2 * e2 +
          (1 / 2 : ℂ) * (nA * (1 + gy)) ^ 2 * s3) +
        (ε : ℂ) ^ 5 * (al5 * (A * (1 + gx)) ^ 5 * e5 +
          (A * (1 + gx)) ^ 3 * (nA * (1 + gy)) * s4 * e3 +
          (A * (1 + gx)) * (nA * (1 + gy)) ^ 2 * s5 * e1) -
      ((ε : ℂ) * A * e1 +
        (ε : ℂ) ^ 2 * (al2 * A ^ 2 * e2 + (be2 / 2) * nA) +
        (ε : ℂ) ^ 3 * (al3 * A ^ 3 * e3) +
        (ε : ℂ) ^ 4 * (al4 * A ^ 4 * e4 +
          A ^ 2 * nA * e2 * (s2 - 2 * al2 * s1) +
          (1 / 2 : ℂ) * nA ^ 2 * (s3 - be2 * s1 - be2 * s1b)) +
        (ε : ℂ) ^ 5 * (al5 * A ^ 5 * e5 +
          A ^ 3 * nA * e3 * (s4 - 3 * al3 * s1) + A * nA ^ 2 * e1 * z))) =
      (ε : ℂ) ^ 6 * (rem2 + (ε : ℂ) * rem3 + rem4 + (ε : ℂ) * rem5) := by
  intro rem2 rem3 rem4 rem5
  have hgxf : gx = u * (x₁ + u * x₂) := by rw [hgx]; ring
  have hgyf : gy = u * (y₁ + u * y₂') := by rw [hgy]; ring
  have he6 : (ε : ℂ) ^ 6 = (ε : ℂ) ^ 4 * u := by rw [hu]; ring
  have he7 : (ε : ℂ) ^ 7 = (ε : ℂ) ^ 5 * u := by rw [hu]; ring
  have hd1 : (ε : ℂ) * (A * (1 + gx) * e1) - (ε : ℂ) * A * e1 =
      (ε : ℂ) ^ 3 * A * x₁ * e1 + (ε : ℂ) ^ 5 * A * x₂ * e1 := by
    rw [hgx, hu]; ring
  have hd2 : (ε : ℂ) ^ 2 * (al2 * (A * (1 + gx)) ^ 2 * e2 + (be2 / 2) * (nA * (1 + gy))) -
      (ε : ℂ) ^ 2 * (al2 * A ^ 2 * e2 + (be2 / 2) * nA) =
      (ε : ℂ) ^ 4 * (2 * al2 * A ^ 2 * e2 * x₁ + (be2 / 2) * nA * y₁) + (ε : ℂ) ^ 6 * rem2 := by
    dsimp only [rem2]; rw [hgx, hgy, hu]; ring
  have hd3 : (ε : ℂ) ^ 3 * (al3 * (A * (1 + gx)) ^ 3 * e3 +
        (A * (1 + gx)) * (nA * (1 + gy)) * s1 * e1) - (ε : ℂ) ^ 3 * (al3 * A ^ 3 * e3) =
      (ε : ℂ) ^ 3 * A * nA * s1 * e1 +
        (ε : ℂ) ^ 5 * (3 * al3 * A ^ 3 * e3 * x₁ + A * nA * s1 * e1 * (x₁ + y₁)) +
        (ε : ℂ) ^ 7 * rem3 := by
    dsimp only [rem3]; rw [hgx, hgy, hu]; ring
  have hd4 := hoDiff_hd4_alg ε al2 be2 al4 A nA e2 e4 s1 s1b s2 s3 gx gy u x₁ x₂ y₁ y₂' rem4
    hgxf hgyf he6 rfl
  have hd5 := hoDiff_hd5_alg ε al3 al5 A nA e1 e3 e5 s1 s4 s5 z gx gy u x₁ x₂ y₁ y₂' rem5
    hgxf hgyf he7 rfl
  have hlow : ((ε : ℂ) ^ 3 * A * x₁ * e1 + (ε : ℂ) ^ 5 * A * x₂ * e1) +
      ((ε : ℂ) ^ 4 * (2 * al2 * A ^ 2 * e2 * x₁ + (be2 / 2) * nA * y₁)) +
      ((ε : ℂ) ^ 3 * A * nA * s1 * e1 +
        (ε : ℂ) ^ 5 * (3 * al3 * A ^ 3 * e3 * x₁ + A * nA * s1 * e1 * (x₁ + y₁))) +
      ((ε : ℂ) ^ 4 * (2 * al2 * A ^ 2 * nA * e2 * s1 + (be2 / 2) * nA ^ 2 * (s1 + s1b))) +
      ((ε : ℂ) ^ 5 * (3 * al3 * A ^ 3 * nA * e3 * s1 + A * nA ^ 2 * e1 * (s5 - z))) = 0 := by
    rw [hx₁, hx₂, hy₁]; ring
  linear_combination hd1 + hd2 + hd3 + hd4 + hd5 + hlow

private lemma hoBareFieldC_renorm_subst_core
    (a₃ a₄ a₅ a₆ q ε : ℝ) (hε : |ε| ≤ 1) (A : ℂ) (S₁ S₂ S₃ S₄ S₅ Z : ℝ × ℝ → ℂ) (p : ℝ × ℝ)
    (M K AN C : ℝ) (hM : 1 ≤ M) (hM_pos : 0 ≤ M) (hM_le : ∀ k ≤ 5, M ^ k ≤ M ^ 5)
    (hK_pos : 0 ≤ K) (hKa2 : |hoAlpha2 a₃| ≤ K) (hKb2 : |hoBeta2 a₃| / 2 ≤ K)
    (hKa3 : |hoAlpha3 a₃ a₄| ≤ K) (hKa4 : |hoAlpha4 a₃ a₄ a₅| ≤ K)
    (hKa5 : |hoAlpha5 a₃ a₄ a₅ a₆| ≤ K)
    (hKS1 : ‖S₁ (lorentzTheta q p, lorentzThetaBar q p)‖ ≤ K)
    (hKS2 : ‖S₂ (lorentzTheta q p, lorentzThetaBar q p)‖ ≤ K)
    (hKS3 : ‖S₃ (lorentzTheta q p, lorentzThetaBar q p)‖ ≤ K)
    (hKS4 : ‖S₄ (lorentzTheta q p, lorentzThetaBar q p)‖ ≤ K)
    (hKS5 : ‖S₅ (lorentzTheta q p, lorentzThetaBar q p)‖ ≤ K)
    (hAN_pos : 0 ≤ AN) (hA_AN : ∀ k ≤ 5, ‖A‖ ^ k ≤ AN)
    (hnA_AN : ∀ k ≤ 2, ‖(Complex.normSq A : ℂ)‖ ^ k ≤ AN)
    (hAnA_AN : ∀ k m, k ≤ 5 → m ≤ 2 → ‖A‖ ^ k * ‖(Complex.normSq A : ℂ)‖ ^ m ≤ AN)
    (h206 : 206 * AN * M ^ 5 * K ≤ C)
    (hM_sum :
      let r := (lorentzTheta q p, lorentzThetaBar q p)
      let nA : ℂ := (Complex.normSq A : ℂ)
      let X : ℂ := -S₅ r + 2 * S₁ r ^ 2 + (Complex.normSq (S₁ r) : ℂ) + Z r
      let x₁ : ℂ := -nA * S₁ r
      let x₂ : ℂ := nA ^ 2 * X
      let y₁ : ℂ := -nA * (S₁ r + star (S₁ r))
      let y₂ : ℂ := nA ^ 2 * (X + star X + S₁ r * star (S₁ r))
      let y₃ : ℂ := x₁ * star x₂ + x₂ * star x₁
      let y₄ : ℂ := x₂ * star x₂
      1 + ‖x₁‖ + ‖x₂‖ + ‖y₁‖ + ‖y₂‖ + ‖y₃‖ + ‖y₄‖ ≤ M) :
    let r := (lorentzTheta q p, lorentzThetaBar q p)
    let nA : ℂ := (Complex.normSq A : ℂ)
    let X := -S₅ r + 2 * S₁ r ^ 2 + (Complex.normSq (S₁ r) : ℂ) + Z r
    let A₀ := A * (1 - (ε : ℂ) ^ 2 * nA * S₁ r + (ε : ℂ) ^ 4 * nA ^ 2 * X)
    ‖hoBareFieldC ε a₃ a₄ a₅ a₆ q A₀ S₁ S₂ S₃ S₄ S₅ p -
      hoRenormFieldC ε a₃ a₄ a₅ a₆ q A S₁ S₂ S₃ S₄ Z p‖ ≤ C * |ε| ^ 6 := by
  intro r nA X A₀
  let e1 := Complex.exp (Complex.I * (lorentzTheta q p : ℂ))
  let e2 := Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ))
  let e3 := Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ))
  let e4 := Complex.exp (4 * Complex.I * (lorentzTheta q p : ℂ))
  let e5 := Complex.exp (5 * Complex.I * (lorentzTheta q p : ℂ))
  let x₁ : ℂ := -nA * S₁ r
  let x₂ : ℂ := nA ^ 2 * X
  let y₁ : ℂ := -nA * (S₁ r + star (S₁ r))
  let y₂ : ℂ := nA ^ 2 * (X + star X + S₁ r * star (S₁ r))
  let y₃ : ℂ := x₁ * star x₂ + x₂ * star x₁
  let y₄ : ℂ := x₂ * star x₂
  have hM_sum' : 1 + ‖x₁‖ + ‖x₂‖ + ‖y₁‖ + ‖y₂‖ + ‖y₃‖ + ‖y₄‖ ≤ M := hM_sum
  have hx1nn : 0 ≤ ‖x₁‖ := norm_nonneg _
  have hx2nn : 0 ≤ ‖x₂‖ := norm_nonneg _
  have hy1nn : 0 ≤ ‖y₁‖ := norm_nonneg _
  have hy2nn : 0 ≤ ‖y₂‖ := norm_nonneg _
  have hy3nn : 0 ≤ ‖y₃‖ := norm_nonneg _
  have hy4nn : 0 ≤ ‖y₄‖ := norm_nonneg _
  have hx1M : ‖x₁‖ ≤ M := by linarith only [hM_sum', hx2nn, hy1nn, hy2nn, hy3nn, hy4nn]
  have hx2M : ‖x₂‖ ≤ M := by linarith only [hM_sum', hx1nn, hy1nn, hy2nn, hy3nn, hy4nn]
  have hy1M : ‖y₁‖ ≤ M := by linarith only [hM_sum', hx1nn, hx2nn, hy2nn, hy3nn, hy4nn]
  have hsum_x : ‖x₁‖ + ‖x₂‖ ≤ M := by linarith only [hM_sum', hy1nn, hy2nn, hy3nn, hy4nn]
  have hsum_y234 : ‖y₂‖ + ‖y₃‖ + ‖y₄‖ ≤ M := by linarith only [hM_sum', hx1nn, hx2nn, hy1nn]
  have hsum_y : ‖y₁‖ + (‖y₂‖ + ‖y₃‖ + ‖y₄‖) ≤ M := by linarith only [hM_sum', hx1nn, hx2nn]
  let u : ℂ := (ε : ℂ) ^ 2
  let y₂' : ℂ := y₂ + u * y₃ + u ^ 2 * y₄
  let gx : ℂ := u * x₁ + u ^ 2 * x₂
  let gy : ℂ := u * y₁ + u ^ 2 * y₂'
  have hA₀ : A₀ = A * (1 + gx) := by
    dsimp [A₀, gx, u, x₁, x₂]; ring
  have hns₀ : (Complex.normSq A₀ : ℂ) = nA * (1 + gy) := by
    have hmul : A₀ * star A₀ = (Complex.normSq A₀ : ℂ) := mul_star_eq_normSq'' A₀
    have hA : A * star A = nA := mul_star_eq_normSq'' A
    have hstar_eq (z : ℂ) : star z = starRingEnd ℂ z := rfl
    have hsg : starRingEnd ℂ gx = u * starRingEnd ℂ x₁ + u ^ 2 * starRingEnd ℂ x₂ := by
      dsimp [gx, u]
      simp only [map_add, map_mul, map_pow, Complex.conj_ofReal]
    have hgx_prod : (1 + gx) * (1 + star gx) = 1 + gy := by
      rw [hstar_eq gx, hsg]
      have h1 : starRingEnd ℂ x₁ = -nA * starRingEnd ℂ (S₁ r) := by
        dsimp [x₁, nA]; simp only [map_mul, map_neg, Complex.conj_ofReal]
      have h2 : starRingEnd ℂ x₂ = nA ^ 2 * starRingEnd ℂ X := by
        dsimp [x₂, nA]; simp only [map_mul, map_pow, Complex.conj_ofReal]
      dsimp [gx, gy, y₂', y₃, y₄]
      rw [h1, h2]
      dsimp [x₁, x₂, y₁, y₂, u]
      ring
    rw [← hmul, hA₀]
    change (A * (1 + gx)) * starRingEnd ℂ (A * (1 + gx)) = _
    rw [map_mul]
    change (A * (1 + gx)) * (star A * star (1 + gx)) = _
    have hs1 : star (1 + gx) = 1 + star gx := by
      change starRingEnd ℂ (1 + gx) = _
      rw [map_add, map_one]; rfl
    rw [hs1]
    calc (A * (1 + gx)) * (star A * (1 + star gx))
        = (A * star A) * ((1 + gx) * (1 + star gx)) := by ring
      _ = nA * (1 + gy) := by rw [hA, hgx_prod]
  have hu : ‖u‖ = |ε| ^ 2 := by
    dsimp [u]; rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hu1 : ‖u‖ ≤ 1 := by rw [hu]; exact pow_le_one₀ (abs_nonneg _) hε
  have hu2 : ‖u ^ 2‖ ≤ ‖u‖ := by
    rw [norm_pow, sq]; exact mul_le_of_le_one_right (norm_nonneg _) hu1
  have hy2'le : ‖y₂'‖ ≤ ‖y₂‖ + ‖y₃‖ + ‖y₄‖ := by
    have hu2' : ‖u‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hu1
    have htri : ‖y₂ + u * y₃ + u ^ 2 * y₄‖ ≤ ‖y₂‖ + ‖u‖ * ‖y₃‖ + ‖u‖ ^ 2 * ‖y₄‖ := by
      calc ‖y₂ + u * y₃ + u ^ 2 * y₄‖
          ≤ ‖y₂ + u * y₃‖ + ‖u ^ 2 * y₄‖ := norm_add_le _ _
        _ ≤ (‖y₂‖ + ‖u * y₃‖) + ‖u ^ 2 * y₄‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖y₂‖ + ‖u‖ * ‖y₃‖ + ‖u‖ ^ 2 * ‖y₄‖ := by
            rw [norm_mul u y₃, norm_mul (u ^ 2) y₄, norm_pow u 2]
    have h3 : ‖u‖ * ‖y₃‖ ≤ ‖y₃‖ := mul_le_of_le_one_left (norm_nonneg _) hu1
    have h4 : ‖u‖ ^ 2 * ‖y₄‖ ≤ ‖y₄‖ := mul_le_of_le_one_left (norm_nonneg _) hu2'
    change ‖y₂ + u * y₃ + u ^ 2 * y₄‖ ≤ ‖y₂‖ + ‖y₃‖ + ‖y₄‖
    linarith only [htri, h3, h4]
  have hgx_le : ‖gx‖ ≤ ‖u‖ * M := by
    have h1 : ‖gx‖ ≤ ‖u‖ * ‖x₁‖ + ‖u ^ 2‖ * ‖x₂‖ := by
      change ‖u * x₁ + u ^ 2 * x₂‖ ≤ ‖u‖ * ‖x₁‖ + ‖u ^ 2‖ * ‖x₂‖
      exact (norm_add_le _ _).trans (by rw [norm_mul u x₁, norm_mul (u ^ 2) x₂])
    have h2 : ‖u ^ 2‖ * ‖x₂‖ ≤ ‖u‖ * ‖x₂‖ := mul_le_mul_of_nonneg_right hu2 (norm_nonneg _)
    have h3 : ‖u‖ * ‖x₁‖ + ‖u‖ * ‖x₂‖ ≤ ‖u‖ * M := by
      calc ‖u‖ * ‖x₁‖ + ‖u‖ * ‖x₂‖ = ‖u‖ * (‖x₁‖ + ‖x₂‖) := by ring
        _ ≤ ‖u‖ * M := mul_le_mul_of_nonneg_left hsum_x (norm_nonneg _)
    linarith only [h1, h2, h3]
  have hgy_le : ‖gy‖ ≤ ‖u‖ * M := by
    have h1 : ‖gy‖ ≤ ‖u‖ * ‖y₁‖ + ‖u ^ 2‖ * ‖y₂'‖ := by
      change ‖u * y₁ + u ^ 2 * y₂'‖ ≤ ‖u‖ * ‖y₁‖ + ‖u ^ 2‖ * ‖y₂'‖
      exact (norm_add_le _ _).trans (by rw [norm_mul u y₁, norm_mul (u ^ 2) y₂'])
    have h2 : ‖u ^ 2‖ * ‖y₂'‖ ≤ ‖u‖ * (‖y₂‖ + ‖y₃‖ + ‖y₄‖) :=
      mul_le_mul hu2 hy2'le (norm_nonneg _) (norm_nonneg _)
    have h3 : ‖u‖ * ‖y₁‖ + ‖u‖ * (‖y₂‖ + ‖y₃‖ + ‖y₄‖) ≤ ‖u‖ * M := by
      calc ‖u‖ * ‖y₁‖ + ‖u‖ * (‖y₂‖ + ‖y₃‖ + ‖y₄‖)
          = ‖u‖ * (‖y₁‖ + (‖y₂‖ + ‖y₃‖ + ‖y₄‖)) := by ring
        _ ≤ ‖u‖ * M := mul_le_mul_of_nonneg_left hsum_y (norm_nonneg _)
    linarith only [h1, h2, h3]
  let rem2 : ℂ := (hoAlpha2 a₃ : ℂ) * A ^ 2 * e2 *
      (x₁ ^ 2 + 2 * x₂ + 2 * u * x₁ * x₂ + u ^ 2 * x₂ ^ 2) +
    ((hoBeta2 a₃ : ℂ) / 2) * nA * y₂'
  let rem3 : ℂ := (hoAlpha3 a₃ a₄ : ℂ) * A ^ 3 * e3 *
      (3 * x₂ + 3 * x₁ ^ 2 + u * (6 * x₁ * x₂ + x₁ ^ 3) +
        u ^ 2 * (3 * x₂ ^ 2 + 3 * x₁ ^ 2 * x₂) + u ^ 3 * (3 * x₁ * x₂ ^ 2) + u ^ 4 * x₂ ^ 3) +
    A * nA * e1 * S₁ r *
      (x₂ + y₂' + x₁ * y₁ + u * (x₁ * y₂' + x₂ * y₁) + u ^ 2 * (x₂ * y₂'))
  let rem4 : ℂ := (hoAlpha4 a₃ a₄ a₅ : ℂ) * A ^ 4 * e4 *
      ((4 + 6 * gx + 4 * gx ^ 2 + gx ^ 3) * (x₁ + u * x₂)) +
    A ^ 2 * nA * S₂ r * e2 *
      ((2 * x₁ + 2 * u * x₂ + u * (x₁ + u * x₂) ^ 2) * (1 + gy) + (y₁ + u * y₂')) +
    (1 / 2 : ℂ) * nA ^ 2 * S₃ r * ((2 + gy) * (y₁ + u * y₂'))
  let rem5 : ℂ := (hoAlpha5 a₃ a₄ a₅ a₆ : ℂ) * A ^ 5 * e5 *
      ((5 + 10 * gx + 10 * gx ^ 2 + 5 * gx ^ 3 + gx ^ 4) * (x₁ + u * x₂)) +
    A ^ 3 * nA * S₄ r * e3 *
      ((3 + 3 * gx + gx ^ 2) * (x₁ + u * x₂) * (1 + gy) + (y₁ + u * y₂')) +
    A * nA ^ 2 * S₅ r * e1 *
      ((x₁ + u * x₂) * (1 + gy) ^ 2 + (2 + gy) * (y₁ + u * y₂'))
  have hdiff : hoBareFieldC ε a₃ a₄ a₅ a₆ q A₀ S₁ S₂ S₃ S₄ S₅ p -
      hoRenormFieldC ε a₃ a₄ a₅ a₆ q A S₁ S₂ S₃ S₄ Z p =
      (ε : ℂ) ^ 6 * (rem2 + (ε : ℂ) * rem3 + rem4 + (ε : ℂ) * rem5) := by
    simp only [hoBareFieldC, hoRenormFieldC, genericPhi1C_apply, genericPhi2C_apply,
      hoPhi3C_apply, hoPhi4C_apply, hoPhi5C_apply]
    rw [hns₀, hA₀]
    have ha₂' : (a₃ : ℂ) = (hoBeta2 a₃ : ℂ) / 2 := by
      simp only [hoBeta2_def]; push_cast; ring
    have ha₂ : -((a₃ : ℂ) / 3) = (hoAlpha2 a₃ : ℂ) := by
      simp only [hoAlpha2_def]; push_cast; ring
    have hb₂ : ((hoBeta2 a₃ / 2 : ℝ) : ℂ) = (hoBeta2 a₃ : ℂ) / 2 := by
      push_cast; ring
    rw [ha₂, ha₂', hb₂]
    exact hoDiff_alg ε (hoAlpha2 a₃ : ℂ) (hoBeta2 a₃ : ℂ) (hoAlpha3 a₃ a₄ : ℂ)
      (hoAlpha4 a₃ a₄ a₅ : ℂ) (hoAlpha5 a₃ a₄ a₅ a₆ : ℂ) A nA e1 e2 e3 e4 e5
      (S₁ r) (star (S₁ r)) (S₂ r) (S₃ r) (S₄ r) (S₅ r) (Z r) x₁ x₂ y₁ y₂' gx gy u
      rfl (by dsimp [x₂, X]; rw [← Complex.mul_conj (S₁ r)]) rfl rfl rfl rfl
  rw [hdiff, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have he_norm (k : ℤ) : ‖Complex.exp ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ))‖ = 1 := by
    have hre : ((k : ℂ) * Complex.I * (lorentzTheta q p : ℂ)).re = 0 := by simp
    rw [Complex.norm_exp, hre, Real.exp_zero]
  have he1n : ‖e1‖ = 1 := by simpa [e1] using he_norm 1
  have he2n : ‖e2‖ = 1 := by simpa [e2] using he_norm 2
  have he3n : ‖e3‖ = 1 := by simpa [e3] using he_norm 3
  have he4n : ‖e4‖ = 1 := by simpa [e4] using he_norm 4
  have he5n : ‖e5‖ = 1 := by simpa [e5] using he_norm 5
  have hgxM : ‖gx‖ ≤ M := hgx_le.trans (mul_le_of_le_one_left hM_pos hu1)
  have hgyM : ‖gy‖ ≤ M := hgy_le.trans (mul_le_of_le_one_left hM_pos hu1)
  have hy2'M : ‖y₂'‖ ≤ M := hy2'le.trans hsum_y234
  have hx12M : ‖x₁ + u * x₂‖ ≤ 2 * M := by
    have h1 : ‖x₁ + u * x₂‖ ≤ ‖x₁‖ + ‖u‖ * ‖x₂‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul u x₂).le)
    have h2 : ‖u‖ * ‖x₂‖ ≤ 1 * M := mul_le_mul hu1 hx2M (norm_nonneg _) zero_le_one
    linarith only [h1, h2, hx1M]
  have hy12M : ‖y₁ + u * y₂'‖ ≤ 2 * M := by
    have h1 : ‖y₁ + u * y₂'‖ ≤ ‖y₁‖ + ‖u‖ * ‖y₂'‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_mul u y₂').le)
    have h2 : ‖u‖ * ‖y₂'‖ ≤ 1 * M := mul_le_mul hu1 hy2'M (norm_nonneg _) zero_le_one
    linarith only [h1, h2, hy1M]
  have h1gyM : ‖1 + gy‖ ≤ 2 * M := by
    have h1 : ‖1 + gy‖ ≤ 1 + ‖gy‖ := (norm_add_le _ _).trans_eq (by rw [norm_one])
    linarith only [h1, hM, hgyM]
  have h2gyM : ‖2 + gy‖ ≤ 3 * M := by
    have c2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have h1 : ‖2 + gy‖ ≤ 2 + ‖gy‖ := (norm_add_le _ _).trans_eq (by rw [c2])
    linarith only [h1, hM, hgyM]
  have hnn : 0 ≤ AN * M ^ 5 * K := by positivity
  have hb_rem2 : ‖rem2‖ ≤ 10 * AN * M ^ 5 * K := by
    have hpa : ‖x₁ ^ 2 + 2 * x₂ + 2 * u * x₁ * x₂ + u ^ 2 * x₂ ^ 2‖ ≤ 6 * M ^ 2 :=
      rem2_poly1_le hM hu1 hx1M hx2M
    have ht1 : ‖(hoAlpha2 a₃ : ℂ) * A ^ 2 * e2 *
        (x₁ ^ 2 + 2 * x₂ + 2 * u * x₁ * x₂ + u ^ 2 * x₂ ^ 2)‖ ≤ 6 * AN * M ^ 5 * K := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, he2n, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      have hm : ‖A‖ ^ 2 ≤ AN := hA_AN 2 (by norm_num)
      have hM2 : M ^ 2 ≤ M ^ 5 := hM_le 2 (by norm_num)
      calc |hoAlpha2 a₃| * ‖A‖ ^ 2 * ‖x₁ ^ 2 + 2 * x₂ + 2 * u * x₁ * x₂ + u ^ 2 * x₂ ^ 2‖
          ≤ K * AN * (6 * M ^ 2) := mul_le_mul (mul_le_mul hKa2 hm (by positivity) hK_pos)
              hpa (norm_nonneg _) (by positivity)
        _ = (6 * AN * K) * M ^ 2 := by ring
        _ ≤ (6 * AN * K) * M ^ 5 := mul_le_mul_of_nonneg_left hM2 (by positivity)
        _ = 6 * AN * M ^ 5 * K := by ring
    have ht2 : ‖((hoBeta2 a₃ : ℂ) / 2) * nA * y₂'‖ ≤ 1 * AN * M ^ 5 * K := by
      rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        show ‖(2 : ℂ)‖ = 2 by norm_num]
      have hn : ‖nA‖ ≤ AN := by simpa only [pow_one] using hnA_AN 1 (by norm_num)
      have hM1 : M ≤ M ^ 5 := by simpa using hM_le 1 (by norm_num)
      calc |hoBeta2 a₃| / 2 * ‖nA‖ * ‖y₂'‖ ≤ K * AN * M :=
            mul_le_mul (mul_le_mul hKb2 hn (norm_nonneg _) hK_pos) hy2'M (norm_nonneg _)
              (by positivity)
        _ = (AN * K) * M := by ring
        _ ≤ (AN * K) * M ^ 5 := mul_le_mul_of_nonneg_left hM1 (by positivity)
        _ = 1 * AN * M ^ 5 * K := by ring
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans (by linarith only [hnn]))
  have hb_rem3 : ‖rem3‖ ≤ 30 * AN * M ^ 5 * K := by
    have hp1 : ‖3 * x₂ + 3 * x₁ ^ 2 + u * (6 * x₁ * x₂ + x₁ ^ 3) +
        u ^ 2 * (3 * x₂ ^ 2 + 3 * x₁ ^ 2 * x₂) + u ^ 3 * (3 * x₁ * x₂ ^ 2) +
        u ^ 4 * x₂ ^ 3‖ ≤ 23 * M ^ 3 := rem3_poly1_le hM hu1 hx1M hx2M
    have hp2 : ‖x₂ + y₂' + x₁ * y₁ + u * (x₁ * y₂' + x₂ * y₁) + u ^ 2 * (x₂ * y₂')‖ ≤
        6 * M ^ 2 := rem3_poly2_le hM hu1 hx1M hx2M hy1M hy2'M
    have ht1 : ‖(hoAlpha3 a₃ a₄ : ℂ) * A ^ 3 * e3 *
        (3 * x₂ + 3 * x₁ ^ 2 + u * (6 * x₁ * x₂ + x₁ ^ 3) +
          u ^ 2 * (3 * x₂ ^ 2 + 3 * x₁ ^ 2 * x₂) + u ^ 3 * (3 * x₁ * x₂ ^ 2) +
          u ^ 4 * x₂ ^ 3)‖ ≤ 23 * AN * M ^ 5 * K := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, he3n, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      have hm : ‖A‖ ^ 3 ≤ AN := hA_AN 3 (by norm_num)
      have hM3 : M ^ 3 ≤ M ^ 5 := hM_le 3 (by norm_num)
      calc |hoAlpha3 a₃ a₄| * ‖A‖ ^ 3 * _ ≤ K * AN * (23 * M ^ 3) :=
            mul_le_mul (mul_le_mul hKa3 hm (by positivity) hK_pos) hp1 (norm_nonneg _)
              (by positivity)
        _ = (23 * AN * K) * M ^ 3 := by ring
        _ ≤ (23 * AN * K) * M ^ 5 := mul_le_mul_of_nonneg_left hM3 (by positivity)
        _ = 23 * AN * M ^ 5 * K := by ring
    have ht2 : ‖A * nA * e1 * S₁ r *
        (x₂ + y₂' + x₁ * y₁ + u * (x₁ * y₂' + x₂ * y₁) + u ^ 2 * (x₂ * y₂'))‖ ≤
        6 * AN * M ^ 5 * K := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, he1n, mul_one]
      have hAn : ‖A‖ * ‖nA‖ ≤ AN := by
        simpa only [pow_one] using hAnA_AN 1 1 (by norm_num) (by norm_num)
      have hM2 : M ^ 2 ≤ M ^ 5 := hM_le 2 (by norm_num)
      calc ‖A‖ * ‖nA‖ * ‖S₁ r‖ * _ ≤ AN * K * (6 * M ^ 2) :=
            mul_le_mul (mul_le_mul hAn hKS1 (norm_nonneg _) hAN_pos) hp2 (norm_nonneg _)
              (by positivity)
        _ = (6 * AN * K) * M ^ 2 := by ring
        _ ≤ (6 * AN * K) * M ^ 5 := mul_le_mul_of_nonneg_left hM2 (by positivity)
        _ = 6 * AN * M ^ 5 * K := by ring
    exact (norm_add_le _ _).trans ((add_le_add ht1 ht2).trans (by linarith only [hnn]))
  have hb_rem4 : ‖rem4‖ ≤ 60 * AN * M ^ 5 * K := by
    have hp1 : ‖(4 + 6 * gx + 4 * gx ^ 2 + gx ^ 3) * (x₁ + u * x₂)‖ ≤ 30 * M ^ 4 :=
      rem4_poly1_le hM hgxM hx12M
    have hp2 : ‖(2 * x₁ + 2 * u * x₂ + u * (x₁ + u * x₂) ^ 2) * (1 + gy) + (y₁ + u * y₂')‖ ≤
        18 * M ^ 3 := rem4_poly2_le hM hu1 hx1M hx2M hx12M hy12M h1gyM
    have hp3 : ‖(2 + gy) * (y₁ + u * y₂')‖ ≤ 6 * M ^ 2 := by
      rw [norm_mul]
      exact (mul_le_mul h2gyM hy12M (norm_nonneg _) (by positivity)).trans_eq (by ring)
    have ht1 : ‖(hoAlpha4 a₃ a₄ a₅ : ℂ) * A ^ 4 * e4 *
        ((4 + 6 * gx + 4 * gx ^ 2 + gx ^ 3) * (x₁ + u * x₂))‖ ≤ 30 * AN * M ^ 5 * K := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, he4n, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      have hm : ‖A‖ ^ 4 ≤ AN := hA_AN 4 (by norm_num)
      have hM4 : M ^ 4 ≤ M ^ 5 := hM_le 4 (by norm_num)
      calc _ ≤ K * AN * (30 * M ^ 4) :=
            mul_le_mul (mul_le_mul hKa4 hm (by positivity) hK_pos) hp1 (norm_nonneg _)
              (by positivity)
        _ = (30 * AN * K) * M ^ 4 := by ring
        _ ≤ (30 * AN * K) * M ^ 5 := mul_le_mul_of_nonneg_left hM4 (by positivity)
        _ = 30 * AN * M ^ 5 * K := by ring
    have ht2 : ‖A ^ 2 * nA * S₂ r * e2 *
        ((2 * x₁ + 2 * u * x₂ + u * (x₁ + u * x₂) ^ 2) * (1 + gy) + (y₁ + u * y₂'))‖ ≤
        18 * AN * M ^ 5 * K := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, he2n, mul_one, norm_pow]
      have hAn : ‖A‖ ^ 2 * ‖nA‖ ≤ AN := by
        simpa only [pow_one] using hAnA_AN 2 1 (by norm_num) (by norm_num)
      have hM3 : M ^ 3 ≤ M ^ 5 := hM_le 3 (by norm_num)
      calc _ ≤ AN * K * (18 * M ^ 3) :=
            mul_le_mul (mul_le_mul hAn hKS2 (norm_nonneg _) hAN_pos) hp2 (norm_nonneg _)
              (by positivity)
        _ = (18 * AN * K) * M ^ 3 := by ring
        _ ≤ (18 * AN * K) * M ^ 5 := mul_le_mul_of_nonneg_left hM3 (by positivity)
        _ = 18 * AN * M ^ 5 * K := by ring
    have ht3 : ‖(1 / 2 : ℂ) * nA ^ 2 * S₃ r * ((2 + gy) * (y₁ + u * y₂'))‖ ≤
        6 * AN * M ^ 5 * K := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      have hn : ‖nA‖ ^ 2 ≤ AN := hnA_AN 2 (by norm_num)
      have hM2 : M ^ 2 ≤ M ^ 5 := hM_le 2 (by norm_num)
      calc _ ≤ (1 / 2) * AN * K * (6 * M ^ 2) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num)) hKS3
              (norm_nonneg _) (by positivity)) hp3 (norm_nonneg _) (by positivity)
        _ = (3 * AN * K) * M ^ 2 := by ring
        _ ≤ (3 * AN * K) * M ^ 5 := mul_le_mul_of_nonneg_left hM2 (by positivity)
        _ ≤ 6 * AN * M ^ 5 * K := by linarith only [hnn]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add ht1 ht2) ht3).trans (by linarith only [hnn]))
  have hb_rem5 : ‖rem5‖ ≤ 106 * AN * M ^ 5 * K := by
    have hp1 : ‖(5 + 10 * gx + 10 * gx ^ 2 + 5 * gx ^ 3 + gx ^ 4) * (x₁ + u * x₂)‖ ≤
        62 * M ^ 5 := rem5_poly1_le hM hgxM hx12M
    have hp2 : ‖(3 + 3 * gx + gx ^ 2) * (x₁ + u * x₂) * (1 + gy) + (y₁ + u * y₂')‖ ≤
        30 * M ^ 4 := rem5_poly2_le hM hgxM hx12M hy12M h1gyM
    have hp3 : ‖(x₁ + u * x₂) * (1 + gy) ^ 2 + (2 + gy) * (y₁ + u * y₂')‖ ≤ 14 * M ^ 3 :=
      rem5_poly3_le hM hx12M hy12M h1gyM h2gyM
    have ht1 : ‖(hoAlpha5 a₃ a₄ a₅ a₆ : ℂ) * A ^ 5 * e5 *
        ((5 + 10 * gx + 10 * gx ^ 2 + 5 * gx ^ 3 + gx ^ 4) * (x₁ + u * x₂))‖ ≤
        62 * AN * M ^ 5 * K := by
      rw [norm_mul, norm_mul, norm_mul, norm_pow, he5n, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      have hm : ‖A‖ ^ 5 ≤ AN := hA_AN 5 le_rfl
      calc _ ≤ K * AN * (62 * M ^ 5) :=
            mul_le_mul (mul_le_mul hKa5 hm (by positivity) hK_pos) hp1 (norm_nonneg _)
              (by positivity)
        _ = 62 * AN * M ^ 5 * K := by ring
    have ht2 : ‖A ^ 3 * nA * S₄ r * e3 *
        ((3 + 3 * gx + gx ^ 2) * (x₁ + u * x₂) * (1 + gy) + (y₁ + u * y₂'))‖ ≤
        30 * AN * M ^ 5 * K := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, he3n, mul_one, norm_pow]
      have hAn : ‖A‖ ^ 3 * ‖nA‖ ≤ AN := by
        simpa only [pow_one] using hAnA_AN 3 1 (by norm_num) (by norm_num)
      have hM4 : M ^ 4 ≤ M ^ 5 := hM_le 4 (by norm_num)
      calc _ ≤ AN * K * (30 * M ^ 4) :=
            mul_le_mul (mul_le_mul hAn hKS4 (norm_nonneg _) hAN_pos) hp2 (norm_nonneg _)
              (by positivity)
        _ = (30 * AN * K) * M ^ 4 := by ring
        _ ≤ (30 * AN * K) * M ^ 5 := mul_le_mul_of_nonneg_left hM4 (by positivity)
        _ = 30 * AN * M ^ 5 * K := by ring
    have ht3 : ‖A * nA ^ 2 * S₅ r * e1 *
        ((x₁ + u * x₂) * (1 + gy) ^ 2 + (2 + gy) * (y₁ + u * y₂'))‖ ≤
        14 * AN * M ^ 5 * K := by
      rw [norm_mul, norm_mul, norm_mul, norm_mul, he1n, mul_one, norm_pow]
      have hAn : ‖A‖ * ‖nA‖ ^ 2 ≤ AN := by
        simpa only [pow_one] using hAnA_AN 1 2 (by norm_num) (by norm_num)
      have hM3 : M ^ 3 ≤ M ^ 5 := hM_le 3 (by norm_num)
      calc _ ≤ AN * K * (14 * M ^ 3) :=
            mul_le_mul (mul_le_mul hAn hKS5 (norm_nonneg _) hAN_pos) hp3 (norm_nonneg _)
              (by positivity)
        _ = (14 * AN * K) * M ^ 3 := by ring
        _ ≤ (14 * AN * K) * M ^ 5 := mul_le_mul_of_nonneg_left hM3 (by positivity)
        _ = 14 * AN * M ^ 5 * K := by ring
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
      ((add_le_add (add_le_add ht1 ht2) ht3).trans_eq (by ring))
  have hε_c : ‖(ε : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hε
  have hb_eps3 : ‖(ε : ℂ) * rem3‖ ≤ 30 * AN * M ^ 5 * K := by
    rw [norm_mul]
    calc ‖(ε : ℂ)‖ * ‖rem3‖ ≤ 1 * (30 * AN * M ^ 5 * K) :=
          mul_le_mul hε_c hb_rem3 (norm_nonneg _) zero_le_one
      _ = 30 * AN * M ^ 5 * K := one_mul _
  have hb_eps5 : ‖(ε : ℂ) * rem5‖ ≤ 106 * AN * M ^ 5 * K := by
    rw [norm_mul]
    calc ‖(ε : ℂ)‖ * ‖rem5‖ ≤ 1 * (106 * AN * M ^ 5 * K) :=
          mul_le_mul hε_c hb_rem5 (norm_nonneg _) zero_le_one
      _ = 106 * AN * M ^ 5 * K := one_mul _
  have hsum : ‖rem2 + (ε : ℂ) * rem3 + rem4 + (ε : ℂ) * rem5‖ ≤ C := by
    have h1 := norm_add_le (rem2 + (ε : ℂ) * rem3 + rem4) ((ε : ℂ) * rem5)
    have h2 := norm_add_le (rem2 + (ε : ℂ) * rem3) rem4
    have h3 := norm_add_le rem2 ((ε : ℂ) * rem3)
    linarith only [h1, h2, h3, hb_rem2, hb_eps3, hb_rem4, hb_eps5, h206]
  calc |ε| ^ 6 * ‖rem2 + (ε : ℂ) * rem3 + rem4 + (ε : ℂ) * rem5‖
      ≤ |ε| ^ 6 * C := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = C * |ε| ^ 6 := mul_comm _ _

/-- Uniform `O(\varepsilon^6)` renormalized field expansion (Eq. 1028 → Eqs. 1040–1045):
substituting `A_0 = A (1 - \varepsilon^2 |A|^2 S_1 + \varepsilon^4 |A|^4 X)` with
`X = -S_5 + 2 S_1^2 + |S_1|^2 + Z` into `hoBareFieldC` eliminates `S_1` at `O(\varepsilon^3)`
and `S_5` at `O(\varepsilon^5)` and matches `hoRenormFieldC` uniformly to `O(|\varepsilon|^6)` for
all `|\varepsilon| \le 1` (yielding `S_2 - 2\alpha_2 S_1` on `e^{2i\theta}`, the opposite sign to
Eq. 1041). -/
theorem hoBareFieldC_renorm_subst (a₃ a₄ a₅ a₆ q : ℝ) (A : ℂ)
    (S₁ S₂ S₃ S₄ S₅ Z : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ}, |ε| ≤ 1 →
      let r := (lorentzTheta q p, lorentzThetaBar q p)
      let nA : ℂ := (Complex.normSq A : ℂ)
      let X := -S₅ r + 2 * S₁ r ^ 2 + (Complex.normSq (S₁ r) : ℂ) + Z r
      let A₀ := A * (1 - (ε : ℂ) ^ 2 * nA * S₁ r + (ε : ℂ) ^ 4 * nA ^ 2 * X)
      ‖hoBareFieldC ε a₃ a₄ a₅ a₆ q A₀ S₁ S₂ S₃ S₄ S₅ p -
        hoRenormFieldC ε a₃ a₄ a₅ a₆ q A S₁ S₂ S₃ S₄ Z p‖ ≤ C * |ε| ^ 6 := by
  let r := (lorentzTheta q p, lorentzThetaBar q p)
  let nA : ℂ := (Complex.normSq A : ℂ)
  let X : ℂ := -S₅ r + 2 * S₁ r ^ 2 + (Complex.normSq (S₁ r) : ℂ) + Z r
  let x₁ : ℂ := -nA * S₁ r
  let x₂ : ℂ := nA ^ 2 * X
  let y₁ : ℂ := -nA * (S₁ r + star (S₁ r))
  let y₂ : ℂ := nA ^ 2 * (X + star X + S₁ r * star (S₁ r))
  let y₃ : ℂ := x₁ * star x₂ + x₂ * star x₁
  let y₄ : ℂ := x₂ * star x₂
  let M : ℝ := 1 + ‖x₁‖ + ‖x₂‖ + ‖y₁‖ + ‖y₂‖ + ‖y₃‖ + ‖y₄‖
  have hM : 1 ≤ M := by
    have := norm_nonneg x₁; have := norm_nonneg x₂
    have := norm_nonneg y₁; have := norm_nonneg y₂
    have := norm_nonneg y₃; have := norm_nonneg y₄
    dsimp [M]; linarith
  let K : ℝ := 1 + |hoAlpha2 a₃| + |hoBeta2 a₃| + |hoAlpha3 a₃ a₄| + |hoAlpha4 a₃ a₄ a₅| +
    |hoAlpha5 a₃ a₄ a₅ a₆| + ‖S₁ r‖ + ‖S₂ r‖ + ‖S₃ r‖ + ‖S₄ r‖ + ‖S₅ r‖ + ‖Z r‖
  have hn1 : 0 ≤ |hoAlpha2 a₃| := abs_nonneg _; have hn2 : 0 ≤ |hoBeta2 a₃| := abs_nonneg _
  have hn3 : 0 ≤ |hoAlpha3 a₃ a₄| := abs_nonneg _
  have hn4 : 0 ≤ |hoAlpha4 a₃ a₄ a₅| := abs_nonneg _
  have hn5 : 0 ≤ |hoAlpha5 a₃ a₄ a₅ a₆| := abs_nonneg _
  have hn6 : 0 ≤ ‖S₁ r‖ := norm_nonneg _; have hn7 : 0 ≤ ‖S₂ r‖ := norm_nonneg _
  have hn8 : 0 ≤ ‖S₃ r‖ := norm_nonneg _; have hn9 : 0 ≤ ‖S₄ r‖ := norm_nonneg _
  have hn10 : 0 ≤ ‖S₅ r‖ := norm_nonneg _; have hn11 : 0 ≤ ‖Z r‖ := norm_nonneg _
  have hK1 : 1 ≤ K := by dsimp [K]; linarith
  have hK_pos : 0 ≤ K := zero_le_one.trans hK1
  have hKa2 : |hoAlpha2 a₃| ≤ K := by dsimp [K]; linarith
  have hKb2 : |hoBeta2 a₃| / 2 ≤ K := by dsimp [K]; linarith
  have hKa3 : |hoAlpha3 a₃ a₄| ≤ K := by dsimp [K]; linarith
  have hKa4 : |hoAlpha4 a₃ a₄ a₅| ≤ K := by dsimp [K]; linarith
  have hKa5 : |hoAlpha5 a₃ a₄ a₅ a₆| ≤ K := by dsimp [K]; linarith
  have hKS1 : ‖S₁ r‖ ≤ K := by dsimp [K]; linarith
  have hKS2 : ‖S₂ r‖ ≤ K := by dsimp [K]; linarith
  have hKS3 : ‖S₃ r‖ ≤ K := by dsimp [K]; linarith
  have hKS4 : ‖S₄ r‖ ≤ K := by dsimp [K]; linarith
  have hKS5 : ‖S₅ r‖ ≤ K := by dsimp [K]; linarith
  let AN : ℝ := (1 + ‖A‖) ^ 5 * (1 + ‖nA‖) ^ 2
  have hAN1 : 1 ≤ AN := by
    dsimp [AN]
    have hA1 : 1 ≤ 1 + ‖A‖ := by linarith [norm_nonneg A]
    have hn1 : 1 ≤ 1 + ‖nA‖ := by linarith [norm_nonneg nA]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hA1) (one_le_pow₀ hn1)
  have hAN_pos : 0 ≤ AN := zero_le_one.trans hAN1
  have hA_le (k : ℕ) (hk : k ≤ 5) : ‖A‖ ^ k ≤ (1 + ‖A‖) ^ 5 :=
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg A]) k).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg A]) hk)
  have hnA_le (k : ℕ) (hk : k ≤ 2) : ‖nA‖ ^ k ≤ (1 + ‖nA‖) ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg nA]) k).trans
      (pow_le_pow_right₀ (by linarith [norm_nonneg nA]) hk)
  have hA_AN (k : ℕ) (hk : k ≤ 5) : ‖A‖ ^ k ≤ AN :=
    (hA_le k hk).trans (le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (by linarith [norm_nonneg nA])))
  have hnA_AN (k : ℕ) (hk : k ≤ 2) : ‖nA‖ ^ k ≤ AN :=
    (hnA_le k hk).trans (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by linarith [norm_nonneg A])))
  have hAnA_AN (k m : ℕ) (hk : k ≤ 5) (hm : m ≤ 2) : ‖A‖ ^ k * ‖nA‖ ^ m ≤ AN :=
    mul_le_mul (hA_le k hk) (hnA_le m hm) (by positivity) (by positivity)
  have hM_pos : 0 ≤ M := zero_le_one.trans hM
  have hM_le (k : ℕ) (hk : k ≤ 5) : M ^ k ≤ M ^ 5 := pow_le_pow_right₀ hM hk
  let C : ℝ := 250 * AN * M ^ 5 * K ^ 2
  have hM5_pos : 0 ≤ M ^ 5 := pow_nonneg hM_pos 5
  have hK2_pos : 0 ≤ K ^ 2 := sq_nonneg K
  have hC0 : 0 ≤ C :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hAN_pos) hM5_pos) hK2_pos
  have hK2 : K ≤ K ^ 2 := by
    calc K = K * 1 := (mul_one K).symm
      _ ≤ K * K := mul_le_mul_of_nonneg_left hK1 hK_pos
      _ = K ^ 2 := (sq K).symm
  have h206 : 206 * AN * M ^ 5 * K ≤ C := by
    have h1 : 206 * AN * M ^ 5 * K ≤ 206 * AN * M ^ 5 * K ^ 2 :=
      mul_le_mul_of_nonneg_left hK2 (mul_nonneg (mul_nonneg (by norm_num) hAN_pos) hM5_pos)
    have h2 : 206 * AN * M ^ 5 * K ^ 2 ≤ 250 * AN * M ^ 5 * K ^ 2 := by
      have hnn := mul_nonneg (mul_nonneg hAN_pos hM5_pos) hK2_pos
      have h2' : 206 * (AN * M ^ 5 * K ^ 2) ≤ 250 * (AN * M ^ 5 * K ^ 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnn
      simpa only [mul_assoc] using h2'
    exact h1.trans h2
  refine ⟨C, hC0, ?_⟩
  intro ε hε
  exact hoBareFieldC_renorm_subst_core a₃ a₄ a₅ a₆ q ε hε A S₁ S₂ S₃ S₄ S₅ Z p M K AN C
    hM hM_pos hM_le hK_pos hKa2 hKb2 hKa3 hKa4 hKa5 hKS1 hKS2 hKS3 hKS4 hKS5
    hAN_pos hA_AN hnA_AN hAnA_AN h206 le_rfl

/-- Counterexample to Eq. (1041) (`RG_oscillon_long_v9.tex`, line 1041) on explicit `C^2`
solutions `S_1, S_2` of the secular PDEs Eqs. (1015)–(1016) at `a_3 = 3, a_4 = a_5 = a_6 = 0`:
`S_1(\theta, \bar{\theta}) = -15\bar{\theta}^2` solves Eq. (1015) and
`S_2(\theta, \bar{\theta}) = -\frac{19}{2} + 30\bar{\theta}^2` solves Eq. (1016). Yet at `(0, 0)`
(`A = 1, q = 0`), the true `\varepsilon^4 A^2 |A|^2 e^{2i\theta}` coefficient
`S_2 - 2\alpha_2 S_1 = -19/2` differs from Eq. (1041)'s printed `2\alpha_2 S_1 - S_2 = 19/2`, and
replacing `S_2 - 2\alpha_2 S_1` by `2\alpha_2 S_1 - S_2` leaves an uncancelled `-19 \varepsilon^4`
error in `hoBareFieldC` for every `\varepsilon \in \mathbb{R}`. -/
theorem erratum_eq1041_renorm_sign_counterexample :
    let S₁ : ℝ × ℝ → ℂ := fun r ↦ -15 * ((r.2 : ℝ) : ℂ) ^ 2
    let S₂ : ℝ × ℝ → ℂ := fun r ↦ -((19 / 2 : ℝ) : ℂ) + 30 * ((r.2 : ℝ) : ℂ) ^ 2
    ContDiff ℝ 2 S₁ ∧
    ContDiff ℝ 2 S₂ ∧
    (∀ r, harmonicSecularOp 1 S₁ r = (higherOrderAlpha 3 0 : ℂ)) ∧
    (∀ r, harmonicSecularOp 2 S₂ r =
      2 * (3 : ℂ) * S₁ r + 4 * (0 : ℂ) + (15 / 4 : ℂ) * (3 : ℂ) * (0 : ℂ) -
        (7 / 6 : ℂ) * (3 : ℂ) ^ 3) ∧
    S₂ (0, 0) - 2 * (hoAlpha2 3 : ℂ) * S₁ (0, 0) ≠
      2 * (hoAlpha2 3 : ℂ) * S₁ (0, 0) - S₂ (0, 0) ∧
    (∀ ε : ℝ,
      let zf : ℝ × ℝ → ℂ := fun _ ↦ 0
      let r : ℝ × ℝ := (0, 0)
      let paperFieldC : ℂ :=
        (ε : ℂ) * 1 * 1 +
          (ε : ℂ) ^ 2 * ((hoAlpha2 3 : ℂ) * 1 ^ 2 * 1 + ((hoBeta2 3 / 2 : ℝ) : ℂ) * 1) +
          (ε : ℂ) ^ 3 * ((hoAlpha3 3 0 : ℂ) * 1 ^ 3 * 1) +
          (ε : ℂ) ^ 4 * ((hoAlpha4 3 0 0 : ℂ) * 1 ^ 4 * 1 +
            1 ^ 2 * 1 * 1 * (2 * (hoAlpha2 3 : ℂ) * S₁ r - S₂ r)) +
          (ε : ℂ) ^ 5 * ((hoAlpha5 3 0 0 0 : ℂ) * 1 ^ 5 * 1)
      hoBareFieldC ε 3 0 0 0 0 1 S₁ S₂ zf zf zf (0, 0) - paperFieldC = -19 * (ε : ℂ) ^ 4) := by
  intro S₁ S₂
  have hofReal : ContDiff ℝ 2 (fun r : ℝ × ℝ ↦ ((r.2 : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).of_le le_top
  have hS₁c : ContDiff ℝ 2 S₁ := contDiff_const.mul (hofReal.pow 2)
  have hS₂c : ContDiff ℝ 2 S₂ := contDiff_const.add (contDiff_const.mul (hofReal.pow 2))
  have hofReal_d (y : ℝ) : HasDerivAt (fun s : ℝ ↦ ((s : ℝ) : ℂ)) 1 y :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_id y)).congr_deriv (by simp)
  have hsq_d (y : ℝ) : HasDerivAt (fun s : ℝ ↦ ((s : ℝ) : ℂ) ^ 2) (2 * (y : ℂ)) y := by
    have hm := (hofReal_d y).mul (hofReal_d y)
    have heq : (fun s : ℝ ↦ ((s : ℝ) : ℂ) ^ 2) = fun s : ℝ ↦ ((s : ℝ) : ℂ) * ((s : ℝ) : ℂ) := by
      ext s; ring
    rw [heq]; exact hm.congr_deriv (by ring)
  have hS₁_eq : ∀ r, harmonicSecularOp 1 S₁ r = (higherOrderAlpha 3 0 : ℂ) := by
    intro r
    have hpx : partialX S₁ = fun _ ↦ 0 := by
      ext q; simp only [partialX_apply, partialFst_def, S₁]; exact deriv_const _ _
    have hpt : partialT S₁ = fun q ↦ -30 * (q.2 : ℂ) := by
      ext q; simp only [partialT_apply, partialSnd_def, S₁]
      exact ((hsq_d q.2).const_mul (-15 : ℂ)).deriv.trans (by ring)
    have hpxx : partialX (partialX S₁) r = 0 := by rw [hpx]; exact partialX_const 0 r
    have hptt : partialT (partialT S₁) r = -30 := by
      rw [hpt]; simp only [partialT_apply, partialSnd_def]
      exact ((hofReal_d r.2).const_mul (-30 : ℂ)).deriv.trans (by ring)
    rw [harmonicSecularOp_apply, hpxx, hptt, hpx, higherOrderAlpha_def]
    push_cast; ring
  have hS₂_eq : ∀ r, harmonicSecularOp 2 S₂ r =
      2 * (3 : ℂ) * S₁ r + 4 * (0 : ℂ) + (15 / 4 : ℂ) * (3 : ℂ) * (0 : ℂ) -
        (7 / 6 : ℂ) * (3 : ℂ) ^ 3 := by
    intro r
    have hpx : partialX S₂ = fun _ ↦ 0 := by
      ext q; simp only [partialX_apply, partialFst_def, S₂]; exact deriv_const _ _
    have hpt : partialT S₂ = fun q ↦ 60 * (q.2 : ℂ) := by
      ext q; simp only [partialT_apply, partialSnd_def, S₂]
      exact (((hsq_d q.2).const_mul (30 : ℂ)).const_add _).deriv.trans (by ring)
    have hpxx : partialX (partialX S₂) r = 0 := by rw [hpx]; exact partialX_const 0 r
    have hptt : partialT (partialT S₂) r = 60 := by
      rw [hpt]; simp only [partialT_apply, partialSnd_def]
      exact ((hofReal_d r.2).const_mul (60 : ℂ)).deriv.trans (by ring)
    rw [harmonicSecularOp_apply, hpxx, hptt, hpx]
    dsimp [S₁, S₂]
    push_cast
    ring
  have hcoeff : S₂ (0, 0) - 2 * (hoAlpha2 3 : ℂ) * S₁ (0, 0) ≠
      2 * (hoAlpha2 3 : ℂ) * S₁ (0, 0) - S₂ (0, 0) := by
    dsimp [S₁, S₂]
    norm_num [hoAlpha2_def]
  refine ⟨hS₁c, hS₂c, hS₁_eq, hS₂_eq, hcoeff, ?_⟩
  intro ε zf r paperFieldC
  simp only [hoBareFieldC, genericPhi1C_apply, genericPhi2C_apply, hoPhi3C_apply, hoPhi4C_apply,
    hoPhi5C_apply, paperFieldC, lorentzTheta_apply, lorentzThetaBar_apply, S₁, S₂, r, zf]
  norm_num [hoAlpha2_def, hoBeta2_def, hoAlpha3_def, hoAlpha4_def, hoAlpha5_def]
  ring

end MinimalSubtractionRG

/-! ### 3. Truncated Cubic Higher-Order Dressing Map (Eqs. 1040, 1080) -/

section TruncatedHigherOrderDressing

/-- Truncated complex higher-order dressing map `\phi_{R,C}^{(\le 3)}` expressed in terms of the
deformed `Q`-ball variable `\Psi = \varepsilon \tilde{\kappa} A e^{i\theta}` with
`\tilde{\kappa} = \sqrt{\frac{5}{6} a_3^2 + \frac{3}{4} a_4}` (`higherOrderQBallScale`,
Eqs. 1040, 1080). -/
def hoDressedOscillonC (a₃ a₄ : ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  let κ := higherOrderQBallScale a₃ a₄
  (κ⁻¹ : ℂ) * Ψ p +
    ((hoAlpha2 a₃ : ℂ) / (κ : ℂ) ^ 2) * (Ψ p) ^ 2 +
    (((hoBeta2 a₃ / 2 : ℝ) : ℂ) / (κ : ℂ) ^ 2) * (Complex.normSq (Ψ p) : ℂ) +
    ((hoAlpha3 a₃ a₄ : ℂ) / (κ : ℂ) ^ 3) * (Ψ p) ^ 3

/-- Real truncated higher-order dressed oscillon `\phi_R^{(\le 3)} = 2\,\mathrm{Re}(\phi_{R,C})`
(Eqs. 1040, 1080). -/
def hoDressedOscillon (a₃ a₄ : ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℝ :=
  (hoDressedOscillonC a₃ a₄ Ψ p + star (hoDressedOscillonC a₃ a₄ Ψ p)).re

theorem hoDressedOscillonC_apply (a₃ a₄ : ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    hoDressedOscillonC a₃ a₄ Ψ p =
      let κ := higherOrderQBallScale a₃ a₄
      (κ⁻¹ : ℂ) * Ψ p +
        ((hoAlpha2 a₃ : ℂ) / (κ : ℂ) ^ 2) * (Ψ p) ^ 2 +
        (((hoBeta2 a₃ / 2 : ℝ) : ℂ) / (κ : ℂ) ^ 2) * (Complex.normSq (Ψ p) : ℂ) +
        ((hoAlpha3 a₃ a₄ : ℂ) / (κ : ℂ) ^ 3) * (Ψ p) ^ 3 := rfl

theorem hoDressedOscillon_apply (a₃ a₄ : ℝ) (Ψ : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    hoDressedOscillon a₃ a₄ Ψ p =
      (hoDressedOscillonC a₃ a₄ Ψ p + star (hoDressedOscillonC a₃ a₄ Ψ p)).re := rfl

/-- Exact identification between `hoDressedOscillonC` applied to `higherOrderDressedPsi` (Eq. 1080)
and the `O(\varepsilon^3)` truncation of `hoRenormFieldC` (Eq. 1040) whenever
`0 < higherOrderAlpha a₃ a₄`. -/
theorem hoDressedOscillonC_eq_renormTrunc {ε a₃ a₄ q : ℝ} (hα : 0 < higherOrderAlpha a₃ a₄)
    (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    let e1 := Complex.exp (Complex.I * (lorentzTheta q p : ℂ))
    let e2 := Complex.exp (2 * Complex.I * (lorentzTheta q p : ℂ))
    let e3 := Complex.exp (3 * Complex.I * (lorentzTheta q p : ℂ))
    let Av := A (lorentzTheta q p, lorentzThetaBar q p)
    hoDressedOscillonC a₃ a₄ (higherOrderDressedPsi ε a₃ a₄ q A) p =
      (ε : ℂ) * Av * e1 +
        (ε : ℂ) ^ 2 * ((hoAlpha2 a₃ : ℂ) * Av ^ 2 * e2 +
          ((hoBeta2 a₃ / 2 : ℝ) : ℂ) * (Complex.normSq Av : ℂ)) +
        (ε : ℂ) ^ 3 * ((hoAlpha3 a₃ a₄ : ℂ) * Av ^ 3 * e3) := by
  intro e1 e2 e3 Av
  have hκ_pos : 0 < higherOrderQBallScale a₃ a₄ := by
    rw [higherOrderQBallScale_def]
    apply Real.sqrt_pos.mpr
    rw [higherOrderAlpha_def] at hα
    linarith
  have hκ_ne : (higherOrderQBallScale a₃ a₄ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hκ_pos.ne'
  have hnorm : (Complex.normSq (higherOrderDressedPsi ε a₃ a₄ q A p) : ℂ) =
      ((ε : ℂ) ^ 2 * (higherOrderQBallScale a₃ a₄ : ℂ) ^ 2) * (Complex.normSq Av : ℂ) := by
    simp only [higherOrderDressedPsi_apply, Complex.normSq_mul, Complex.normSq_ofReal]
    have hn : ‖e1‖ = 1 := by dsimp [e1]; rw [Complex.norm_exp]; simp
    have hce : Complex.normSq (Complex.exp (Complex.I * (lorentzTheta q p : ℂ))) = 1 := by
      change Complex.normSq e1 = 1
      rw [Complex.normSq_eq_norm_sq, hn, one_pow]
    rw [hce, mul_one]; push_cast; ring
  have he2 : e1 ^ 2 = e2 := by
    dsimp [e1, e2]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have he3 : e1 ^ 3 = e3 := by
    dsimp [e1, e3]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hoDressedOscillonC_apply, hnorm, higherOrderDressedPsi_apply]
  dsimp only [Av]
  change ((higherOrderQBallScale a₃ a₄ : ℝ)⁻¹ : ℂ) *
      (((ε * higherOrderQBallScale a₃ a₄ : ℝ) : ℂ) * Av * e1) +
      ((hoAlpha2 a₃ : ℂ) / (higherOrderQBallScale a₃ a₄ : ℂ) ^ 2) *
        (((ε * higherOrderQBallScale a₃ a₄ : ℝ) : ℂ) * Av * e1) ^ 2 +
      (((hoBeta2 a₃ / 2 : ℝ) : ℂ) / (higherOrderQBallScale a₃ a₄ : ℂ) ^ 2) *
        ((ε : ℂ) ^ 2 * (higherOrderQBallScale a₃ a₄ : ℂ) ^ 2 * (Complex.normSq Av : ℂ)) +
      ((hoAlpha3 a₃ a₄ : ℂ) / (higherOrderQBallScale a₃ a₄ : ℂ) ^ 3) *
        (((ε * higherOrderQBallScale a₃ a₄ : ℝ) : ℂ) * Av * e1) ^ 3 = _
  rw [← he2, ← he3]
  push_cast
  field_simp [hκ_ne]
  ring

private lemma ho_cexp_add_star_re (θ : ℝ) :
    (Complex.exp (Complex.I * (θ : ℂ)) + star (Complex.exp (Complex.I * (θ : ℂ)))).re =
      2 * Real.cos θ := by
  have he : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos θ, ← Complex.ofReal_sin θ]
  have hs : star (Complex.exp (Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    change (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) = _
    rw [he, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [hs, he]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
  ring

private lemma ho_real_mul_re_add_star (c r : ℝ) (w : ℂ) :
    ((c : ℂ) * ((r : ℂ) * w) + star ((c : ℂ) * ((r : ℂ) * w))).re =
      c * r * (w + star w).re := by
  have hc : (starRingEnd ℂ) (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  have hr : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  change ((c : ℂ) * ((r : ℂ) * w) + (starRingEnd ℂ) ((c : ℂ) * ((r : ℂ) * w))).re =
    c * r * (w + (starRingEnd ℂ) w).re
  rw [map_mul, map_mul, hc, hr]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

/-- Explicit trigonometric form of `hoDressedOscillon` evaluated on `deformedQBall \gamma \lambda`
(Eqs. 1040, 1080, 1090). -/
theorem hoDressedOscillon_deformedQBall (a₃ a₄ γ lam : ℝ) (p : ℝ × ℝ) :
    let κ := higherOrderQBallScale a₃ a₄
    let w := Real.sqrt (1 - lam ^ 2)
    let wtilde := Real.sqrt (1 - γ * lam ^ 2 / 3)
    let r := lam / Real.sqrt (wtilde * Real.cosh (2 * lam * p.1) + 1)
    hoDressedOscillon a₃ a₄ (deformedQBall γ lam) p =
      2 * κ⁻¹ * r * Real.cos (w * p.2) +
        (2 * hoAlpha2 a₃ / κ ^ 2) * r ^ 2 * Real.cos (2 * w * p.2) +
        (hoBeta2 a₃ / κ ^ 2) * r ^ 2 +
        (2 * hoAlpha3 a₃ a₄ / κ ^ 3) * r ^ 3 * Real.cos (3 * w * p.2) := by
  intro κ w wtilde r
  let z := Complex.exp (Complex.I * (w * p.2 : ℂ))
  have hPsi : deformedQBall γ lam p = (r : ℂ) * z := rfl
  have hnorm : Complex.normSq (deformedQBall γ lam p) = r ^ 2 := by
    rw [hPsi, Complex.normSq_mul, Complex.normSq_ofReal]
    have hnorm : ‖z‖ = 1 := by dsimp [z]; rw [Complex.norm_exp]; simp
    have hce : Complex.normSq z = 1 := by
      rw [Complex.normSq_eq_norm_sq, hnorm, one_pow]
    rw [hce, mul_one]; ring
  have hre_pow (k : ℕ) : (z ^ k + star (z ^ k)).re = 2 * Real.cos ((k : ℝ) * (w * p.2)) := by
    have hz : z ^ k = Complex.exp (Complex.I * (((k : ℝ) * (w * p.2) : ℝ) : ℂ)) := by
      dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hz]; exact ho_cexp_add_star_re ((k : ℝ) * (w * p.2))
  have h1 : ((κ⁻¹ : ℂ) * ((r : ℂ) * z) + star ((κ⁻¹ : ℂ) * ((r : ℂ) * z))).re =
      κ⁻¹ * r * (z + star z).re := by
    have hcast : (κ⁻¹ : ℂ) = ((κ⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast]
    exact ho_real_mul_re_add_star κ⁻¹ r z
  have h2 : (((hoAlpha2 a₃ : ℂ) / (κ : ℂ) ^ 2) * ((r : ℂ) * z) ^ 2 +
      star (((hoAlpha2 a₃ : ℂ) / (κ : ℂ) ^ 2) * ((r : ℂ) * z) ^ 2)).re =
      (hoAlpha2 a₃ / κ ^ 2) * r ^ 2 * (z ^ 2 + star (z ^ 2)).re := by
    have hcast : ((hoAlpha2 a₃ : ℂ) / (κ : ℂ) ^ 2) * ((r : ℂ) * z) ^ 2 =
        ((hoAlpha2 a₃ / κ ^ 2 : ℝ) : ℂ) * (((r ^ 2 : ℝ) : ℂ) * z ^ 2) := by
      push_cast; ring
    rw [hcast]
    exact ho_real_mul_re_add_star (hoAlpha2 a₃ / κ ^ 2) (r ^ 2) (z ^ 2)
  have h0 : ((((hoBeta2 a₃ / 2 : ℝ) : ℂ) / (κ : ℂ) ^ 2) * (r ^ 2 : ℝ) +
      star ((((hoBeta2 a₃ / 2 : ℝ) : ℂ) / (κ : ℂ) ^ 2) * (r ^ 2 : ℝ))).re =
      (hoBeta2 a₃ / κ ^ 2) * r ^ 2 := by
    have hcast : (((hoBeta2 a₃ / 2 : ℝ) : ℂ) / (κ : ℂ) ^ 2) * (r ^ 2 : ℝ) =
        (((hoBeta2 a₃ / 2 / κ ^ 2) * r ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast]
    have hconj : star ((((hoBeta2 a₃ / 2 / κ ^ 2) * r ^ 2 : ℝ) : ℂ)) =
        ((((hoBeta2 a₃ / 2 / κ ^ 2) * r ^ 2 : ℝ) : ℂ)) := Complex.conj_ofReal _
    rw [hconj, Complex.add_re, Complex.ofReal_re]
    ring
  have h3 : (((hoAlpha3 a₃ a₄ : ℂ) / (κ : ℂ) ^ 3) * ((r : ℂ) * z) ^ 3 +
      star (((hoAlpha3 a₃ a₄ : ℂ) / (κ : ℂ) ^ 3) * ((r : ℂ) * z) ^ 3)).re =
      (hoAlpha3 a₃ a₄ / κ ^ 3) * r ^ 3 * (z ^ 3 + star (z ^ 3)).re := by
    have hcast : ((hoAlpha3 a₃ a₄ : ℂ) / (κ : ℂ) ^ 3) * ((r : ℂ) * z) ^ 3 =
        ((hoAlpha3 a₃ a₄ / κ ^ 3 : ℝ) : ℂ) * (((r ^ 3 : ℝ) : ℂ) * z ^ 3) := by
      push_cast; ring
    rw [hcast]
    exact ho_real_mul_re_add_star (hoAlpha3 a₃ a₄ / κ ^ 3) (r ^ 3) (z ^ 3)
  have hC : hoDressedOscillonC a₃ a₄ (deformedQBall γ lam) p =
      (κ⁻¹ : ℂ) * ((r : ℂ) * z) +
        ((hoAlpha2 a₃ : ℂ) / (κ : ℂ) ^ 2) * ((r : ℂ) * z) ^ 2 +
        (((hoBeta2 a₃ / 2 : ℝ) : ℂ) / (κ : ℂ) ^ 2) * (r ^ 2 : ℝ) +
        ((hoAlpha3 a₃ a₄ : ℂ) / (κ : ℂ) ^ 3) * ((r : ℂ) * z) ^ 3 := by
    rw [hoDressedOscillonC_apply, hnorm, hPsi]
  rw [hoDressedOscillon_apply, hC]
  have hr1 := hre_pow 1
  have hr2 := hre_pow 2
  have hr3 := hre_pow 3
  simp only [pow_one, Nat.cast_one, one_mul, Nat.cast_ofNat] at hr1 hr2 hr3
  rw [← mul_assoc] at hr2 hr3
  rw [hr1] at h1
  rw [hr2] at h2
  rw [hr3] at h3
  simp only [star_add, Complex.add_re] at h1 h2 h0 h3 ⊢
  linear_combination h1 + h2 + h0 + h3

end TruncatedHigherOrderDressing

end Papers.arxiv_2502_09136
