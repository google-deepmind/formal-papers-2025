module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marzia Mazzotta, Paola Stefanelli,
   Magdalena Wiertel, "Quasi racks, quasi bijective and quasi non-degenerate set-theoretic
   solutions of the Yang-Baxter equation", arXiv:2512.04215 (v2),
   https://arxiv.org/abs/2512.04215, DOI: https://doi.org/10.1142/s0219498827501982. Original
   paper copyright (c) 2026 Marzia Mazzotta, Paola Stefanelli, Magdalena Wiertel, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04215.Defs

/-!
# Structural Identities and Derived-Magma Endomorphisms under Conditions (A), (B), and (C)

This module formalizes the first part of Section 3 (lines 1351–1878) of
Mazzotta, Stefanelli, and Wiertel, *Quasi racks, quasi bijective and quasi non-degenerate
set-theoretic solutions of the Yang--Baxter equation* (`arXiv:2512.04215v2`), developing the
operator identities implied by structural conditions (A), (B), and (C) on quasi left
non-degenerate solutions (and under `(Y1)` alone, following Remark 3.4) together with the
endomorphism properties of $\lambda_x$, $\lambda_x^0$, and $\lambda_x^-$ on the derived magma
$(X, \triangleright_r)$.

## Main declarations

- `Papers.arxiv_2512_04215.condA_iff_ybeLeft_eq_of_y1`,
  `Papers.arxiv_2512_04215.condA_iff_ybeLeft_eq`: equivalence of condition (A) with
  $\lambda_{\lambda_x(y)} = \lambda_x \circ \lambda_y \circ \lambda_{\rho_y(x)}^-$.
- `Papers.arxiv_2512_04215.ybeRight_eq_relIdem_of_y1`,
  `Papers.arxiv_2512_04215.ybeRight_eq_relIdem_of_condB`,
  `Papers.arxiv_2512_04215.ybeLeft_comp_eq_of_y1`,
  `Papers.arxiv_2512_04215.ybeLeft_comp_eq_of_condB`,
  `Papers.arxiv_2512_04215.relIdem_comp_ybeLeft_eq_of_y1`,
  `Papers.arxiv_2512_04215.relIdem_comp_ybeLeft_eq_of_condB`,
  `Papers.arxiv_2512_04215.relInv_comp_ybeLeft_eq_of_y1`,
  `Papers.arxiv_2512_04215.relInv_comp_ybeLeft_eq_of_condB`: consequences of condition (B).
- `Papers.arxiv_2512_04215.ybeLeft_relIdem_apply_of_y1`,
  `Papers.arxiv_2512_04215.ybeLeft_relIdem_apply_of_condAB`,
  `Papers.arxiv_2512_04215.relIdem_relIdem_apply_of_y1`,
  `Papers.arxiv_2512_04215.relIdem_relIdem_apply_of_condAB`,
  `Papers.arxiv_2512_04215.relInv_relIdem_apply_of_y1`,
  `Papers.arxiv_2512_04215.ybeLeft_ybeRight_of_y1`,
  `Papers.arxiv_2512_04215.ybeLeft_ybeRight_of_condAB`,
  `Papers.arxiv_2512_04215.relInv_ybeLeft_comp_ybeLeft_of_y1`,
  `Papers.arxiv_2512_04215.relInv_ybeLeft_comp_ybeLeft_of_condAB`,
  `Papers.arxiv_2512_04215.ybeLeft_ybeRight_relIdem_of_y1`,
  `Papers.arxiv_2512_04215.ybeLeft_ybeRight_relIdem_of_condAB`,
  `Papers.arxiv_2512_04215.ybeLeft_ybeRight_relIdem_apply_ybeRight_of_y1`,
  `Papers.arxiv_2512_04215.ybeLeft_ybeRight_relIdem_apply_ybeRight_of_condAB`,
  `Papers.arxiv_2512_04215.relIdem_relInv_comp_relInv_of_y1`,
  `Papers.arxiv_2512_04215.relIdem_relInv_comp_relInv_of_condAB`,
  `Papers.arxiv_2512_04215.relIdem_relInv_comp_relIdem_of_y1`,
  `Papers.arxiv_2512_04215.relInv_comp_relInv_of_y1`: joint consequences of (A) and (B).
- `Papers.arxiv_2512_04215.ybeRight_relIdem_relInv_of_condABC`,
  `Papers.arxiv_2512_04215.ybeLeft_ybeRight_relInv_comp_relIdem_of_condABC`,
  `Papers.arxiv_2512_04215.ybeLeft_comp_ybeLeft_ybeRight_relInv_of_condABC`: consequences of
  (A), (B), and (C).
- `Papers.arxiv_2512_04215.ybeRight_eq_relInv_derivedShelfOp_of_condB`,
  `Papers.arxiv_2512_04215.ybeLeft_derivedShelfOp_of_y1_y2`,
  `Papers.arxiv_2512_04215.ybeLeft_derivedShelfOp_of_condAB`,
  `Papers.arxiv_2512_04215.relIdem_derivedShelfOp_of_condAB`,
  `Papers.arxiv_2512_04215.relInv_derivedShelfOp_of_condAB`,
  `Papers.arxiv_2512_04215.exists_isQuasiLeftRegularY1_not_hom_derivedShelfOp`: endomorphisms
  of $(X, \triangleright_r)$ and 2-element counterexample to Remark 3.7 omitting `(Y2)`.

## Source correspondence

- `arXiv:2512.04215v2`, Section 3 (lines 1403–1878):
  - Proposition 3.1 (lines 1403–1426): `condA_iff_ybeLeft_eq_of_y1`,
    `condA_iff_ybeLeft_eq`.
  - Proposition 3.2 (lines 1430–1457): `ybeRight_eq_relIdem_of_y1`,
    `ybeRight_eq_relIdem_of_condB`, `ybeLeft_comp_eq_of_y1`, `ybeLeft_comp_eq_of_condB`,
    `relIdem_comp_ybeLeft_eq_of_y1`, `relIdem_comp_ybeLeft_eq_of_condB`,
    `relInv_comp_ybeLeft_eq_of_y1`, `relInv_comp_ybeLeft_eq_of_condB`.
  - Proposition 3.3 (lines 1461–1562) & Remark 3.4 (lines 1566–1570):
    `ybeLeft_relIdem_apply_of_y1`, `ybeLeft_relIdem_apply_of_condAB`,
    `relIdem_relIdem_apply_of_y1`, `relIdem_relIdem_apply_of_condAB`,
    `relInv_relIdem_apply_of_y1`, `ybeLeft_ybeRight_of_y1`, `ybeLeft_ybeRight_of_condAB`,
    `relInv_ybeLeft_comp_ybeLeft_of_y1`, `relInv_ybeLeft_comp_ybeLeft_of_condAB`,
    `ybeLeft_ybeRight_relIdem_of_y1`, `ybeLeft_ybeRight_relIdem_of_condAB`,
    `ybeLeft_ybeRight_relIdem_apply_ybeRight_of_y1`,
    `ybeLeft_ybeRight_relIdem_apply_ybeRight_of_condAB`,
    `relIdem_relInv_comp_relInv_of_y1`, `relIdem_relInv_comp_relInv_of_condAB`.
  - Proposition 3.5 (lines 1576–1665):
    `ybeRight_relIdem_relInv_of_condABC`, `ybeLeft_ybeRight_relInv_comp_relIdem_of_condABC`,
    `ybeLeft_comp_ybeLeft_ybeRight_relInv_of_condABC`.
  - Lemma 3.6 (lines 1833–1870) & Remark 3.7 (lines 1873–1876):
    `ybeRight_eq_relInv_derivedShelfOp_of_condB`, `ybeLeft_derivedShelfOp_of_y1_y2`,
    `ybeLeft_derivedShelfOp_of_condAB`, `relIdem_derivedShelfOp_of_condAB`,
    `relInv_derivedShelfOp_of_condAB`, `exists_isQuasiLeftRegularY1_not_hom_derivedShelfOp`.

## Formalization Notes

In Remark 3.7 (lines 1873–1876), the text notes that only equation `(Y1)` is used in the proof
of Lemma 3.6, whereas line 1845 explicitly invokes equation `(Y2)` (line 248).
`exists_isQuasiLeftRegularY1_not_hom_derivedShelfOp` exhibits a 2-element map satisfying `(Y1)`-
regularity together with conditions (A) and (B) for which $\lambda_x$ fails to preserve
`derivedShelfOp`, while `ybeLeft_derivedShelfOp_of_y1_y2` proves the sharp statement under `(Y1)`
and `(Y2)` (without `(Y3)`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_04215

open YangBaxter

section DerivedIdentities
variable {X : Type*}

namespace IsQuasiLeftRegularY1
variable {r : X × X → X × X}

/-- Pointwise `(Y1)` equation from `IsQuasiLeftRegularY1`. -/
theorem y1_eq (h : IsQuasiLeftRegularY1 r) (x y z : X) :
    ybeLeft r x (ybeLeft r y z) =
      ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z) :=
  (isQuasiLeftRegularY1_iff r).mp h |>.1 x y z

/-- Every $\lambda_x$ admits a commuting relative inverse under `IsQuasiLeftRegularY1`. -/
theorem hasRelInv_ybeLeft (h : IsQuasiLeftRegularY1 r) (x : X) :
    Function.HasRelInv (ybeLeft r x) :=
  (isQuasiLeftRegularY1_iff r).mp h |>.2.1 x

/-- Every $\lambda_x^0$ commutes with every $\lambda_y$ under `IsQuasiLeftRegularY1`. -/
theorem comm_ybeLeft (h : IsQuasiLeftRegularY1 r) (x y : X) :
    Function.relIdem (ybeLeft r x) ∘ ybeLeft r y =
      ybeLeft r y ∘ Function.relIdem (ybeLeft r x) :=
  (isQuasiLeftRegularY1_iff r).mp h |>.2.2 x y

end IsQuasiLeftRegularY1

/-! ### 1. Consequences of Conditions (A) and (B) under `(Y1)` -/

/-- Under `IsQuasiLeftRegularY1 r`, condition (A) holds if and only if
$\lambda_{\lambda_x(y)} = \lambda_x \circ \lambda_y \circ \lambda_{\rho_y(x)}^-$ for all
$x, y \in X$ (Proposition 3.1, Remark 3.4). -/
theorem condA_iff_ybeLeft_eq_of_y1 {r : X × X → X × X} (hr : IsQuasiLeftRegularY1 r) :
    CondA r ↔ ∀ x y : X,
      ybeLeft r (ybeLeft r x y) =
        ybeLeft r x ∘ ybeLeft r y ∘ Function.relInv (ybeLeft r (ybeRight r y x)) := by
  rw [condA_iff]
  refine ⟨fun hA x y ↦ ?_, fun hEq x y ↦ ?_⟩
  · have hA' : Function.relIdem (ybeLeft r (ybeLeft r x y)) =
        Function.relIdem (ybeLeft r (ybeLeft r x y)) ∘
          Function.relIdem (ybeLeft r (ybeRight r y x)) := by
      calc Function.relIdem (ybeLeft r (ybeLeft r x y))
          = Function.relIdem (ybeLeft r x ∘ ybeLeft r y) := by rw [hA x y, hr.relIdem_comp]
        _ = Function.relIdem (ybeLeft r (ybeLeft r x y)) ∘
              Function.relIdem (ybeLeft r (ybeRight r y x)) := by rw [hr.y1_comp, hr.relIdem_comp]
    calc ybeLeft r (ybeLeft r x y)
        = ybeLeft r (ybeLeft r x y) ∘ Function.relIdem (ybeLeft r (ybeLeft r x y)) :=
          ((hr.hasRelInv_ybeLeft _).comp_relIdem).symm
      _ = (ybeLeft r (ybeLeft r x y) ∘ Function.relIdem (ybeLeft r (ybeLeft r x y))) ∘
            Function.relIdem (ybeLeft r (ybeRight r y x)) :=
          congrArg (ybeLeft r (ybeLeft r x y) ∘ ·) hA'
      _ = (ybeLeft r (ybeLeft r x y) ∘ ybeLeft r (ybeRight r y x)) ∘
            Function.relInv (ybeLeft r (ybeRight r y x)) := by
          rw [(hr.hasRelInv_ybeLeft _).comp_relIdem, Function.relIdem_def, Function.comp_assoc]
      _ = ybeLeft r x ∘ ybeLeft r y ∘ Function.relInv (ybeLeft r (ybeRight r y x)) := by
          rw [← hr.y1_comp x y, Function.comp_assoc]
  · have h1 : Function.relIdem (ybeLeft r (ybeLeft r x y)) ∘
        Function.relIdem (ybeLeft r (ybeRight r y x)) =
        Function.relIdem (ybeLeft r x) ∘ Function.relIdem (ybeLeft r y) := by
      rw [← hr.relIdem_comp, ← hr.y1_comp x y, hr.relIdem_comp]
    have h2 : ybeLeft r (ybeLeft r x y) ∘ Function.relIdem (ybeLeft r (ybeRight r y x)) =
        ybeLeft r (ybeLeft r x y) := by
      rw [hEq x y, Function.comp_assoc (ybeLeft r x), Function.comp_assoc (ybeLeft r y),
        (hr.hasRelInv_ybeLeft _).relInv_comp_relIdem]
    calc Function.relIdem (ybeLeft r (ybeLeft r x y))
        = (Function.relInv (ybeLeft r (ybeLeft r x y)) ∘ ybeLeft r (ybeLeft r x y)) ∘
            Function.relIdem (ybeLeft r (ybeRight r y x)) := by
          rw [Function.comp_assoc, h2, ← (hr.hasRelInv_ybeLeft _).relIdem_eq_relInv_comp]
      _ = Function.relIdem (ybeLeft r x) ∘ Function.relIdem (ybeLeft r y) := by
          rw [← (hr.hasRelInv_ybeLeft _).relIdem_eq_relInv_comp, h1]

/-- For a quasi left non-degenerate solution $r$, condition (A) holds if and only if
$\lambda_{\lambda_x(y)} = \lambda_x \circ \lambda_y \circ \lambda_{\rho_y(x)}^-$ for all
$x, y \in X$. -/
theorem condA_iff_ybeLeft_eq {r : X × X → X × X} (hr : IsQuasiLeftNondegenerate r) :
    CondA r ↔ ∀ x y : X,
      ybeLeft r (ybeLeft r x y) =
        ybeLeft r x ∘ ybeLeft r y ∘ Function.relInv (ybeLeft r (ybeRight r y x)) :=
  condA_iff_ybeLeft_eq_of_y1 hr.isQuasiLeftRegularY1

/-- Under `IsQuasiLeftRegularY1 r` and `CondB r`, $\rho_y(x) = \rho_{\lambda_x^0(y)}(x)$ for all
$x, y \in X$ (Proposition 3.2(1), Remark 3.4). -/
theorem ybeRight_eq_relIdem_of_y1 {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r) (hB : CondB r) (x y : X) :
    ybeRight r y x = ybeRight r (Function.relIdem (ybeLeft r x) y) x := by
  have hB' := (condB_iff r).mp hB
  have h1 : ybeLeft r x (Function.relIdem (ybeLeft r x) y) = ybeLeft r x y :=
    congr_fun (hr.hasRelInv_ybeLeft x).comp_relIdem y
  have h2 : Function.relIdem (ybeLeft r x) (Function.relIdem (ybeLeft r x) y) =
      Function.relIdem (ybeLeft r x) y := congr_fun (hr.hasRelInv_ybeLeft x).relIdem_idem y
  calc ybeRight r y x
      = Function.relIdem (ybeLeft r (ybeLeft r x (Function.relIdem (ybeLeft r x) y)))
          (ybeRight r (Function.relIdem (ybeLeft r x) (Function.relIdem (ybeLeft r x) y)) x) := by
        rw [h1, h2]; exact hB' x y
    _ = ybeRight r (Function.relIdem (ybeLeft r x) y) x :=
        (hB' x (Function.relIdem (ybeLeft r x) y)).symm

/-- For a quasi left non-degenerate solution $r$ satisfying (B),
$\rho_y(x) = \rho_{\lambda_x^0(y)}(x)$ for all $x, y \in X$ (Proposition 3.2(1)). -/
theorem ybeRight_eq_relIdem_of_condB {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hB : CondB r) (x y : X) :
    ybeRight r y x = ybeRight r (Function.relIdem (ybeLeft r x) y) x :=
  ybeRight_eq_relIdem_of_y1 hr.isQuasiLeftRegularY1 hB x y

/-- Under `IsQuasiLeftRegularY1 r` and `CondB r`,
$\lambda_x \circ \lambda_y = \lambda_x \circ \lambda_{\lambda_x^0(y)}$ (Proposition 3.2(2),
Remark 3.4). -/
theorem ybeLeft_comp_eq_of_y1 {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r) (hB : CondB r) (x y : X) :
    ybeLeft r x ∘ ybeLeft r y = ybeLeft r x ∘ ybeLeft r (Function.relIdem (ybeLeft r x) y) := by
  have hx0y : ybeLeft r x (Function.relIdem (ybeLeft r x) y) = ybeLeft r x y :=
    congr_fun (hr.hasRelInv_ybeLeft x).comp_relIdem y
  rw [hr.y1_comp x y, ← hx0y, ybeRight_eq_relIdem_of_y1 hr hB x y, ← hr.y1_comp]

/-- For a quasi left non-degenerate solution $r$ satisfying (B),
$\lambda_x \circ \lambda_y = \lambda_x \circ \lambda_{\lambda_x^0(y)}$ (Proposition 3.2(2)). -/
theorem ybeLeft_comp_eq_of_condB {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hB : CondB r) (x y : X) :
    ybeLeft r x ∘ ybeLeft r y = ybeLeft r x ∘ ybeLeft r (Function.relIdem (ybeLeft r x) y) :=
  ybeLeft_comp_eq_of_y1 hr.isQuasiLeftRegularY1 hB x y

/-- Under `IsQuasiLeftRegularY1 r` and `CondB r`,
$\lambda_x^0 \circ \lambda_y = \lambda_x^0 \circ \lambda_{\lambda_x^0(y)}$ (Proposition 3.2(2),
Remark 3.4). -/
theorem relIdem_comp_ybeLeft_eq_of_y1 {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r) (hB : CondB r) (x y : X) :
    Function.relIdem (ybeLeft r x) ∘ ybeLeft r y =
      Function.relIdem (ybeLeft r x) ∘ ybeLeft r (Function.relIdem (ybeLeft r x) y) := by
  have h := congrArg (Function.relInv (ybeLeft r x) ∘ ·) (ybeLeft_comp_eq_of_y1 hr hB x y)
  simpa only [← Function.comp_assoc, ← (hr.hasRelInv_ybeLeft x).relIdem_eq_relInv_comp] using h

/-- For a quasi left non-degenerate solution $r$ satisfying (B),
$\lambda_x^0 \circ \lambda_y = \lambda_x^0 \circ \lambda_{\lambda_x^0(y)}$ (Proposition 3.2(2)). -/
theorem relIdem_comp_ybeLeft_eq_of_condB {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hB : CondB r) (x y : X) :
    Function.relIdem (ybeLeft r x) ∘ ybeLeft r y =
      Function.relIdem (ybeLeft r x) ∘ ybeLeft r (Function.relIdem (ybeLeft r x) y) :=
  relIdem_comp_ybeLeft_eq_of_y1 hr.isQuasiLeftRegularY1 hB x y

/-- Under `IsQuasiLeftRegularY1 r` and `CondB r`,
$\lambda_x^- \circ \lambda_y = \lambda_x^- \circ \lambda_{\lambda_x^0(y)}$ (Proposition 3.2(2),
Remark 3.4). -/
theorem relInv_comp_ybeLeft_eq_of_y1 {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r) (hB : CondB r) (x y : X) :
    Function.relInv (ybeLeft r x) ∘ ybeLeft r y =
      Function.relInv (ybeLeft r x) ∘ ybeLeft r (Function.relIdem (ybeLeft r x) y) := by
  have h := congrArg (Function.relInv (ybeLeft r x) ∘ ·) (relIdem_comp_ybeLeft_eq_of_y1 hr hB x y)
  simpa only [← Function.comp_assoc, (hr.hasRelInv_ybeLeft x).relInv_comp_relIdem] using h

/-- For a quasi left non-degenerate solution $r$ satisfying (B),
$\lambda_x^- \circ \lambda_y = \lambda_x^- \circ \lambda_{\lambda_x^0(y)}$ (Proposition 3.2(2)). -/
theorem relInv_comp_ybeLeft_eq_of_condB {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hB : CondB r) (x y : X) :
    Function.relInv (ybeLeft r x) ∘ ybeLeft r y =
      Function.relInv (ybeLeft r x) ∘ ybeLeft r (Function.relIdem (ybeLeft r x) y) :=
  relInv_comp_ybeLeft_eq_of_y1 hr.isQuasiLeftRegularY1 hB x y

/-- Under `IsQuasiLeftRegularY1 r`, `CondA r`, and `CondB r`,
$\lambda_{\lambda_x^0(y)} = \lambda_x^0 \circ \lambda_y$ (Proposition 3.3(1), Remark 3.4). -/
theorem ybeLeft_relIdem_apply_of_y1 {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r) (hA : CondA r) (hB : CondB r) (x y : X) :
    ybeLeft r (Function.relIdem (ybeLeft r x) y) =
      Function.relIdem (ybeLeft r x) ∘ ybeLeft r y := by
  have hpropA := (condA_iff_ybeLeft_eq_of_y1 hr).mp hA x (Function.relInv (ybeLeft r x) y)
  calc ybeLeft r (Function.relIdem (ybeLeft r x) y)
      = (Function.relIdem (ybeLeft r x) ∘ ybeLeft r x) ∘
          ybeLeft r (Function.relInv (ybeLeft r x) y) ∘
            Function.relInv (ybeLeft r (ybeRight r (Function.relInv (ybeLeft r x) y) x)) := by
        rw [(hr.hasRelInv_ybeLeft x).relIdem_comp, Function.relIdem_apply]; exact hpropA
    _ = Function.relIdem (ybeLeft r x) ∘ ybeLeft r (Function.relIdem (ybeLeft r x) y) := by
        rw [Function.comp_assoc, ← hpropA, Function.relIdem_apply]
    _ = Function.relIdem (ybeLeft r x) ∘ ybeLeft r y :=
        (relIdem_comp_ybeLeft_eq_of_y1 hr hB x y).symm

/-- For a quasi left non-degenerate solution $r$ satisfying (A) and (B),
$\lambda_{\lambda_x^0(y)} = \lambda_x^0 \circ \lambda_y$ (Proposition 3.3(1)). -/
theorem ybeLeft_relIdem_apply_of_condAB {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (x y : X) :
    ybeLeft r (Function.relIdem (ybeLeft r x) y) =
      Function.relIdem (ybeLeft r x) ∘ ybeLeft r y :=
  ybeLeft_relIdem_apply_of_y1 hr.isQuasiLeftRegularY1 hA hB x y

/-- Helper computing the relative inverse and idempotent of $\lambda_x^0 \circ \lambda_y$. -/
private lemma relInv_and_relIdem_comp_idem {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r) (x y : X) :
    Function.relInv (Function.relIdem (ybeLeft r x) ∘ ybeLeft r y) =
        Function.relInv (ybeLeft r y) ∘ Function.relIdem (ybeLeft r x) ∧
      Function.relIdem (Function.relIdem (ybeLeft r x) ∘ ybeLeft r y) =
        Function.relIdem (ybeLeft r x) ∘ Function.relIdem (ybeLeft r y) := by
  have he := hr.hasRelInv_ybeLeft x
  have hhas : Function.HasRelInv (Function.relIdem (ybeLeft r x)) :=
    ⟨_, Function.IsRelInv.of_idem he.relIdem_idem⟩
  have h := Function.HasRelInv.comp_of_comm_relIdem hhas (hr.hasRelInv_ybeLeft y)
    (by rw [he.relIdem_relIdem]; exact hr.comm_ybeLeft x y) (hr.comm_relIdem y x)
  exact ⟨by rw [h.2.1, he.relInv_relIdem], by rw [h.2.2, he.relIdem_relIdem]⟩

/-- Under `IsQuasiLeftRegularY1 r`, `CondA r`, and `CondB r`,
$\lambda_{\lambda_x^0(y)}^0 = \lambda_x^0 \circ \lambda_y^0$ (Proposition 3.3(1), Remark 3.4). -/
theorem relIdem_relIdem_apply_of_y1 {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r) (hA : CondA r) (hB : CondB r) (x y : X) :
    Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r x) y)) =
      Function.relIdem (ybeLeft r x) ∘ Function.relIdem (ybeLeft r y) := by
  rw [ybeLeft_relIdem_apply_of_y1 hr hA hB x y, (relInv_and_relIdem_comp_idem hr x y).2]

/-- For a quasi left non-degenerate solution $r$ satisfying (A) and (B),
$\lambda_{\lambda_x^0(y)}^0 = \lambda_x^0 \circ \lambda_y^0$ (Proposition 3.3(1)). -/
theorem relIdem_relIdem_apply_of_condAB {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (x y : X) :
    Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r x) y)) =
      Function.relIdem (ybeLeft r x) ∘ Function.relIdem (ybeLeft r y) :=
  relIdem_relIdem_apply_of_y1 hr.isQuasiLeftRegularY1 hA hB x y

/-- Under `IsQuasiLeftRegularY1 r`, `CondA r`, and `CondB r`,
$\lambda_{\lambda_x^0(y)}^- = \lambda_y^- \circ \lambda_x^0$. -/
theorem relInv_relIdem_apply_of_y1 {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r) (hA : CondA r) (hB : CondB r) (x y : X) :
    Function.relInv (ybeLeft r (Function.relIdem (ybeLeft r x) y)) =
      Function.relInv (ybeLeft r y) ∘ Function.relIdem (ybeLeft r x) := by
  rw [ybeLeft_relIdem_apply_of_y1 hr hA hB x y, (relInv_and_relIdem_comp_idem hr x y).1]

/-- Under `IsQuasiLeftRegularY1 r`, `CondA r`, and `CondB r`,
$\lambda_{\rho_y(x)} = \lambda_{\lambda_x(y)}^- \circ \lambda_x \circ \lambda_y$
(Proposition 3.3(2), Remark 3.4). -/
theorem ybeLeft_ybeRight_of_y1 {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r) (hA : CondA r) (hB : CondB r) (x y : X) :
    ybeLeft r (ybeRight r y x) =
      Function.relInv (ybeLeft r (ybeLeft r x y)) ∘ ybeLeft r x ∘ ybeLeft r y := by
  calc ybeLeft r (ybeRight r y x)
      = ybeLeft r (Function.relIdem (ybeLeft r (ybeLeft r x y))
          (ybeRight r (Function.relIdem (ybeLeft r x) y) x)) :=
        congrArg (ybeLeft r) ((condB_iff r).mp hB x y)
    _ = Function.relIdem (ybeLeft r (ybeLeft r x y)) ∘ ybeLeft r (ybeRight r y x) := by
        rw [ybeLeft_relIdem_apply_of_y1 hr hA hB, ← ybeRight_eq_relIdem_of_y1 hr hB x y]
    _ = Function.relInv (ybeLeft r (ybeLeft r x y)) ∘ ybeLeft r x ∘ ybeLeft r y := by
        rw [(hr.hasRelInv_ybeLeft _).relIdem_eq_relInv_comp, Function.comp_assoc, ← hr.y1_comp x y]

/-- For a quasi left non-degenerate solution $r$ satisfying (A) and (B),
$\lambda_{\rho_y(x)} = \lambda_{\lambda_x(y)}^- \circ \lambda_x \circ \lambda_y$
(Proposition 3.3(2)). -/
theorem ybeLeft_ybeRight_of_condAB {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (x y : X) :
    ybeLeft r (ybeRight r y x) =
      Function.relInv (ybeLeft r (ybeLeft r x y)) ∘ ybeLeft r x ∘ ybeLeft r y :=
  ybeLeft_ybeRight_of_y1 hr.isQuasiLeftRegularY1 hA hB x y

/-- Under `IsQuasiLeftRegularY1 r`, `CondA r`, and `CondB r`,
$\lambda_{\lambda_x(y)}^- \circ \lambda_x = \lambda_{\rho_y(x)} \circ \lambda_y^-$
(Proposition 3.3(3), Remark 3.4). -/
theorem relInv_ybeLeft_comp_ybeLeft_of_y1 {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r) (hA : CondA r) (hB : CondB r) (x y : X) :
    Function.relInv (ybeLeft r (ybeLeft r x y)) ∘ ybeLeft r x =
      ybeLeft r (ybeRight r y x) ∘ Function.relInv (ybeLeft r y) := by
  calc Function.relInv (ybeLeft r (ybeLeft r x y)) ∘ ybeLeft r x
      = Function.relInv (ybeLeft r (ybeLeft r x y)) ∘
          ((Function.relIdem (ybeLeft r x) ∘ Function.relIdem (ybeLeft r y)) ∘ ybeLeft r x) := by
        rw [← Function.comp_assoc, ← (condA_iff r).mp hA x y,
          (hr.hasRelInv_ybeLeft _).relInv_comp_relIdem]
    _ = (Function.relInv (ybeLeft r (ybeLeft r x y)) ∘ ybeLeft r x ∘ ybeLeft r y) ∘
          Function.relInv (ybeLeft r y) := by
        rw [Function.comp_assoc (Function.relIdem (ybeLeft r x)), hr.comm_ybeLeft y x,
          ← Function.comp_assoc (Function.relIdem (ybeLeft r x)),
          (hr.hasRelInv_ybeLeft x).relIdem_comp, Function.relIdem_def]
        simp only [Function.comp_assoc]
    _ = ybeLeft r (ybeRight r y x) ∘ Function.relInv (ybeLeft r y) := by
        rw [← ybeLeft_ybeRight_of_y1 hr hA hB x y]

/-- For a quasi left non-degenerate solution $r$ satisfying (A) and (B),
$\lambda_{\lambda_x(y)}^- \circ \lambda_x = \lambda_{\rho_y(x)} \circ \lambda_y^-$
(Proposition 3.3(3)). -/
theorem relInv_ybeLeft_comp_ybeLeft_of_condAB {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (x y : X) :
    Function.relInv (ybeLeft r (ybeLeft r x y)) ∘ ybeLeft r x =
      ybeLeft r (ybeRight r y x) ∘ Function.relInv (ybeLeft r y) :=
  relInv_ybeLeft_comp_ybeLeft_of_y1 hr.isQuasiLeftRegularY1 hA hB x y

/-- Under `IsQuasiLeftRegularY1 r`, `CondA r`, and `CondB r`,
$\lambda_{\rho_{\lambda_z^0(y)}(x)} = \lambda_{\rho_y(x)} \circ \lambda_{\lambda_z^0(y)}^0$
(Proposition 3.3(4), Remark 3.4). -/
theorem ybeLeft_ybeRight_relIdem_of_y1 {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r) (hA : CondA r) (hB : CondB r) (x y z : X) :
    ybeLeft r (ybeRight r (Function.relIdem (ybeLeft r z) y) x) =
      ybeLeft r (ybeRight r y x) ∘
        Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r z) y)) := by
  have hz_comm : ybeLeft r x (Function.relIdem (ybeLeft r z) y) =
      Function.relIdem (ybeLeft r z) (ybeLeft r x y) := (congr_fun (hr.comm_ybeLeft z x) y).symm
  calc ybeLeft r (ybeRight r (Function.relIdem (ybeLeft r z) y) x)
      = (Function.relInv (ybeLeft r (ybeLeft r x y)) ∘ Function.relIdem (ybeLeft r z)) ∘
          ybeLeft r x ∘ ybeLeft r (Function.relIdem (ybeLeft r z) y) := by
        rw [ybeLeft_ybeRight_of_y1 hr hA hB, hz_comm, relInv_relIdem_apply_of_y1 hr hA hB]
    _ = (ybeLeft r (ybeRight r y x) ∘ Function.relInv (ybeLeft r y)) ∘
          (Function.relIdem (ybeLeft r z) ∘ ybeLeft r y) := by
        rw [Function.comp_assoc (Function.relInv _), ← Function.comp_assoc (Function.relIdem _),
          hr.comm_ybeLeft z x, Function.comp_assoc (ybeLeft r x),
          ← Function.comp_assoc (Function.relInv _),
          relInv_ybeLeft_comp_ybeLeft_of_y1 hr hA hB x y, ybeLeft_relIdem_apply_of_y1 hr hA hB z y,
          ← Function.comp_assoc (Function.relIdem _), (hr.hasRelInv_ybeLeft z).relIdem_idem]
    _ = ybeLeft r (ybeRight r y x) ∘
          Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r z) y)) := by
        rw [Function.comp_assoc (ybeLeft r (ybeRight r y x)),
          ← Function.comp_assoc (Function.relInv (ybeLeft r y)), ← hr.comm_relInv z y,
          Function.comp_assoc (Function.relIdem (ybeLeft r z)),
          ← (hr.hasRelInv_ybeLeft y).relIdem_eq_relInv_comp,
          relIdem_relIdem_apply_of_y1 hr hA hB z y]

/-- For a quasi left non-degenerate solution $r$ satisfying (A) and (B),
$\lambda_{\rho_{\lambda_z^0(y)}(x)} = \lambda_{\rho_y(x)} \circ \lambda_{\lambda_z^0(y)}^0$
(Proposition 3.3(4)). -/
theorem ybeLeft_ybeRight_relIdem_of_condAB {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (x y z : X) :
    ybeLeft r (ybeRight r (Function.relIdem (ybeLeft r z) y) x) =
      ybeLeft r (ybeRight r y x) ∘
        Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r z) y)) :=
  ybeLeft_ybeRight_relIdem_of_y1 hr.isQuasiLeftRegularY1 hA hB x y z

/-- Under `IsQuasiLeftRegularY1 r`, `CondA r`, and `CondB r`,
$\lambda_{\rho_{\lambda_z^0(y)}(x)}(\rho_{\lambda_z^-(y)}(z)) =
\lambda_{\rho_y(x)}(\rho_{\lambda_z^-(y)}(z))$ (Proposition 3.3(5), Remark 3.4). -/
theorem ybeLeft_ybeRight_relIdem_apply_ybeRight_of_y1 {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r) (hA : CondA r) (hB : CondB r) (x y z : X) :
    ybeLeft r (ybeRight r (Function.relIdem (ybeLeft r z) y) x)
        (ybeRight r (Function.relInv (ybeLeft r z) y) z) =
      ybeLeft r (ybeRight r y x) (ybeRight r (Function.relInv (ybeLeft r z) y) z) := by
  rw [ybeLeft_ybeRight_relIdem_of_y1 hr hA hB x y z, Function.comp_apply]
  congr 1
  have h1 := (condB_iff r).mp hB z (Function.relInv (ybeLeft r z) y)
  have h2 : Function.relIdem (ybeLeft r z) (Function.relInv (ybeLeft r z) y) =
      Function.relInv (ybeLeft r z) y := congr_fun (hr.hasRelInv_ybeLeft z).relIdem_comp_relInv y
  have h3 : ybeLeft r z (Function.relInv (ybeLeft r z) y) = Function.relIdem (ybeLeft r z) y :=
    (Function.relIdem_apply (ybeLeft r z) y).symm
  rw [h2, h3] at h1
  exact h1.symm

/-- For a quasi left non-degenerate solution $r$ satisfying (A) and (B),
$\lambda_{\rho_{\lambda_z^0(y)}(x)}(\rho_{\lambda_z^-(y)}(z)) =
\lambda_{\rho_y(x)}(\rho_{\lambda_z^-(y)}(z))$ (Proposition 3.3(5)). -/
theorem ybeLeft_ybeRight_relIdem_apply_ybeRight_of_condAB {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (x y z : X) :
    ybeLeft r (ybeRight r (Function.relIdem (ybeLeft r z) y) x)
        (ybeRight r (Function.relInv (ybeLeft r z) y) z) =
      ybeLeft r (ybeRight r y x) (ybeRight r (Function.relInv (ybeLeft r z) y) z) :=
  ybeLeft_ybeRight_relIdem_apply_ybeRight_of_y1 hr.isQuasiLeftRegularY1 hA hB x y z

/-- Product-inverse identity $(f \circ \lambda_w^-)^- = \lambda_w \circ f^-$ and
$(\lambda_w^- \circ f)^- = f^- \circ \lambda_w$ under `IsQuasiLeftRegularY1 r`. -/
theorem relInv_comp_relInv_of_y1 {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r) {f : X → X} (hf : Function.HasRelInv f) (w : X)
    (h1 : Function.relIdem f ∘ Function.relInv (ybeLeft r w) =
      Function.relInv (ybeLeft r w) ∘ Function.relIdem f)
    (h2 : Function.relIdem (ybeLeft r w) ∘ f = f ∘ Function.relIdem (ybeLeft r w)) :
    Function.relInv (f ∘ Function.relInv (ybeLeft r w)) = ybeLeft r w ∘ Function.relInv f ∧
    Function.relInv (Function.relInv (ybeLeft r w) ∘ f) = Function.relInv f ∘ ybeLeft r w := by
  have hw : Function.HasRelInv (Function.relInv (ybeLeft r w)) :=
    ⟨_, (hr.hasRelInv_ybeLeft w).isRelInv_relInv.symm⟩
  have h2' : Function.relIdem (Function.relInv (ybeLeft r w)) ∘ f =
      f ∘ Function.relIdem (Function.relInv (ybeLeft r w)) := by
    rwa [(hr.hasRelInv_ybeLeft w).relIdem_relInv]
  refine ⟨?_, ?_⟩
  · have h := (Function.HasRelInv.comp_of_comm_relIdem hf hw h1 h2').2.1
    rwa [(hr.hasRelInv_ybeLeft w).relInv_relInv] at h
  · have h := (Function.HasRelInv.comp_of_comm_relIdem hw hf h2' h1).2.1
    rwa [(hr.hasRelInv_ybeLeft w).relInv_relInv] at h

/-- Under `IsQuasiLeftRegularY1 r`, `CondA r`, and `CondB r`,
$\lambda_{\lambda_x^-(y)}^0 \circ \lambda_x^- = \lambda_{\lambda_x^0(y)}^0 \circ \lambda_x^- =
\lambda_x^- \circ \lambda_{\lambda_x^0(y)}^0$ (Proposition 3.3(6), Remark 3.4). -/
theorem relIdem_relInv_comp_relInv_of_y1 {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r) (hA : CondA r) (hB : CondB r) (x y : X) :
    Function.relIdem (ybeLeft r (Function.relInv (ybeLeft r x) y)) ∘
        Function.relInv (ybeLeft r x) =
      Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r x) y)) ∘
        Function.relInv (ybeLeft r x) ∧
    Function.relIdem (ybeLeft r (Function.relInv (ybeLeft r x) y)) ∘
        Function.relInv (ybeLeft r x) =
      Function.relInv (ybeLeft r x) ∘
        Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r x) y)) := by
  have hcomm : Function.relInv (ybeLeft r x) ∘
      Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r x) y)) =
      Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r x) y)) ∘
        Function.relInv (ybeLeft r x) := by
    rw [relIdem_relIdem_apply_of_y1 hr hA hB x y, ← Function.comp_assoc,
      (hr.hasRelInv_ybeLeft x).relInv_comp_relIdem, ← hr.comm_relInv y x,
      Function.comp_assoc (Function.relIdem (ybeLeft r x)), hr.comm_relInv y x,
      ← Function.comp_assoc (Function.relIdem (ybeLeft r x)),
      (hr.hasRelInv_ybeLeft x).relIdem_comp_relInv]
  have hmain : Function.relIdem (ybeLeft r (Function.relInv (ybeLeft r x) y)) ∘
      Function.relInv (ybeLeft r x) =
      Function.relInv (ybeLeft r x) ∘
        Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r x) y)) := by
    set u := Function.relInv (ybeLeft r x) y
    have hxu : ybeLeft r x u = Function.relIdem (ybeLeft r x) y :=
      (Function.relIdem_apply (ybeLeft r x) y).symm
    have hinv3 := congrArg Function.relInv (relInv_ybeLeft_comp_ybeLeft_of_y1 hr hA hB x u).symm
    have hlhs := (relInv_comp_relInv_of_y1 hr (hr.hasRelInv_ybeLeft (ybeRight r u x)) u
      (hr.comm_relInv _ u) (hr.comm_ybeLeft u _)).1
    have hrhs := (relInv_comp_relInv_of_y1 hr (hr.hasRelInv_ybeLeft x) (ybeLeft r x u)
      (hr.comm_relInv x _) (hr.comm_ybeLeft _ x)).2
    calc Function.relIdem (ybeLeft r u) ∘ Function.relInv (ybeLeft r x)
        = ybeLeft r u ∘ Function.relInv (ybeLeft r (ybeLeft r x u) ∘
            ybeLeft r (ybeRight r u x)) := by
          rw [← hr.y1_comp x u, hr.relInv_comp x u, Function.relIdem_def, Function.comp_assoc]
      _ = (ybeLeft r u ∘ Function.relInv (ybeLeft r (ybeRight r u x))) ∘
            Function.relInv (ybeLeft r (ybeLeft r x u)) := by
          rw [hr.relInv_comp, ← Function.comp_assoc]
      _ = Function.relInv (ybeLeft r x) ∘
            Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r x) y)) := by
          rw [← hlhs, hinv3, hrhs, Function.comp_assoc,
            ← Function.relIdem_def (ybeLeft r (ybeLeft r x u)), hxu]
  exact ⟨hmain.trans hcomm, hmain⟩

/-- For a quasi left non-degenerate solution $r$ satisfying (A) and (B),
$\lambda_{\lambda_x^-(y)}^0 \circ \lambda_x^- = \lambda_{\lambda_x^0(y)}^0 \circ \lambda_x^- =
\lambda_x^- \circ \lambda_{\lambda_x^0(y)}^0$ (Proposition 3.3(6)). -/
theorem relIdem_relInv_comp_relInv_of_condAB {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (x y : X) :
    Function.relIdem (ybeLeft r (Function.relInv (ybeLeft r x) y)) ∘
        Function.relInv (ybeLeft r x) =
      Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r x) y)) ∘
        Function.relInv (ybeLeft r x) ∧
    Function.relIdem (ybeLeft r (Function.relInv (ybeLeft r x) y)) ∘
        Function.relInv (ybeLeft r x) =
      Function.relInv (ybeLeft r x) ∘
        Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r x) y)) :=
  relIdem_relInv_comp_relInv_of_y1 hr.isQuasiLeftRegularY1 hA hB x y

/-! ### 2. Consequences of Conditions (A), (B), and (C) -/

/-- For a quasi left non-degenerate solution $r$ satisfying (A), (B), and (C),
$\rho_{\lambda_y^0(\lambda_z^-(x))}(z) = \lambda_y^0(\rho_{\lambda_z^-(x)}(z))$ for all
$x, y, z \in X$ (Proposition 3.5(1)). -/
theorem ybeRight_relIdem_relInv_of_condABC {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (hC : CondC r) (x y z : X) :
    ybeRight r (Function.relIdem (ybeLeft r y) (Function.relInv (ybeLeft r z) x)) z =
      Function.relIdem (ybeLeft r y) (ybeRight r (Function.relInv (ybeLeft r z) x) z) := by
  have hy1 := hr.isQuasiLeftRegularY1
  have hB' := (condB_iff r).mp hB
  have hC' := (condC_iff r).mp hC
  set u := Function.relInv (ybeLeft r z) x
  have hzu : ybeLeft r z u = Function.relIdem (ybeLeft r z) x :=
    (Function.relIdem_apply (ybeLeft r z) x).symm
  have hz0u : Function.relIdem (ybeLeft r z) u = u :=
    congr_fun (hr.hasRelInv_ybeLeft z).relIdem_comp_relInv x
  have h1 : ybeLeft r z (Function.relIdem (ybeLeft r y) u) =
      Function.relIdem (ybeLeft r y) (Function.relIdem (ybeLeft r z) x) := by
    rw [← hzu]; exact (congr_fun (hr.comm_ybeLeft y z) u).symm
  have h2 : Function.relIdem (ybeLeft r z) (Function.relIdem (ybeLeft r y) u) =
      Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r y) z)) u := by
    calc Function.relIdem (ybeLeft r z) (Function.relIdem (ybeLeft r y) u)
        = Function.relIdem (ybeLeft r y) (Function.relIdem (ybeLeft r z) u) :=
          congr_fun (hr.comm_relIdem z y) u
      _ = Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r y) z)) u := by
          rw [← Function.comp_apply (f := Function.relIdem (ybeLeft r y)),
            ← relIdem_relIdem_apply_of_y1 hy1 hA hB y z]
  have hc1 :=
    congr_fun (hC' y (Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r y) z)) u)) z
  have hc2 := (congr_fun (hC' y u) z).symm
  simp only [Function.comp_apply] at hc1 hc2
  calc ybeRight r (Function.relIdem (ybeLeft r y) u) z
      = Function.relIdem (ybeLeft r y)
          (Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r z) x))
            (ybeRight r (Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r y) z)) u)
              z)) := by
        rw [hB' z (Function.relIdem (ybeLeft r y) u), h1, h2,
          relIdem_relIdem_apply_of_y1 hy1 hA hB y (Function.relIdem (ybeLeft r z) x)]; rfl
    _ = Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r z) x))
          (ybeRight r u (Function.relIdem (ybeLeft r y) z)) := by
        rw [← Function.comp_apply (f := Function.relIdem (ybeLeft r y)), hr.comm_relIdem y _,
          Function.comp_apply, hc1,
          ← ybeRight_eq_relIdem_of_y1 hy1 hB (Function.relIdem (ybeLeft r y) z) u]
    _ = Function.relIdem (ybeLeft r y) (ybeRight r u z) := by
        rw [hc2, ← Function.comp_apply (f := Function.relIdem (ybeLeft r _)), hr.comm_relIdem _ y,
          Function.comp_apply]
        congr 1; have hBu := hB' z u; rw [hzu, hz0u] at hBu; exact hBu.symm

/-- Absorption identity $\lambda_{\lambda_y^-(x)}^0 \circ \lambda_y^0 =
\lambda_{\lambda_y^-(x)}^0$ under `IsQuasiLeftRegularY1 r`, `CondA r`, and `CondB r`. -/
theorem relIdem_relInv_comp_relIdem_of_y1 {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r) (hA : CondA r) (hB : CondB r) (x y : X) :
    Function.relIdem (ybeLeft r (Function.relInv (ybeLeft r y) x)) ∘
        Function.relIdem (ybeLeft r y) =
      Function.relIdem (ybeLeft r (Function.relInv (ybeLeft r y) x)) := by
  have hy0 : Function.relIdem (ybeLeft r y) (Function.relInv (ybeLeft r y) x) =
      Function.relInv (ybeLeft r y) x := congr_fun (hr.hasRelInv_ybeLeft y).relIdem_comp_relInv x
  rw [hr.comm_relIdem _ y, ← relIdem_relIdem_apply_of_y1 hr hA hB y _, hy0]

/-- For a quasi left non-degenerate solution $r$ satisfying (A), (B), and (C),
$\lambda_{\rho_{\lambda_y^-(x)}(y)} \circ \lambda_y^0 = \lambda_{\rho_{\lambda_y^-(x)}(y)}$ for
all $x, y \in X$ (Proposition 3.5(2)). -/
theorem ybeLeft_ybeRight_relInv_comp_relIdem_of_condABC {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (hC : CondC r) (x y : X) :
    ybeLeft r (ybeRight r (Function.relInv (ybeLeft r y) x) y) ∘
        Function.relIdem (ybeLeft r y) =
      ybeLeft r (ybeRight r (Function.relInv (ybeLeft r y) x) y) := by
  have hy0 : Function.relIdem (ybeLeft r y) (Function.relInv (ybeLeft r y) x) =
      Function.relInv (ybeLeft r y) x := congr_fun (hr.hasRelInv_ybeLeft y).relIdem_comp_relInv x
  have h1 := ybeRight_relIdem_relInv_of_condABC hr hA hB hC x y y
  rw [hy0] at h1
  have hstep : ybeLeft r (ybeRight r (Function.relInv (ybeLeft r y) x) y) =
      Function.relIdem (ybeLeft r y) ∘
        ybeLeft r (ybeRight r (Function.relInv (ybeLeft r y) x) y) := by
    rw [← ybeLeft_relIdem_apply_of_condAB hr hA hB y _, ← h1]
  calc ybeLeft r (ybeRight r (Function.relInv (ybeLeft r y) x) y) ∘
        Function.relIdem (ybeLeft r y)
      = (Function.relIdem (ybeLeft r y) ∘
          ybeLeft r (ybeRight r (Function.relInv (ybeLeft r y) x) y)) ∘
          Function.relIdem (ybeLeft r y) := by rw [← hstep]
    _ = ybeLeft r (ybeRight r (Function.relInv (ybeLeft r y) x) y) ∘
          (Function.relIdem (ybeLeft r y) ∘ Function.relIdem (ybeLeft r y)) := by
        rw [hr.comm_ybeLeft y _, Function.comp_assoc]
    _ = Function.relIdem (ybeLeft r y) ∘
          ybeLeft r (ybeRight r (Function.relInv (ybeLeft r y) x) y) := by
        rw [(hr.hasRelInv_ybeLeft y).relIdem_idem, ← hr.comm_ybeLeft y _]
    _ = ybeLeft r (ybeRight r (Function.relInv (ybeLeft r y) x) y) := hstep.symm

/-- For a quasi left non-degenerate solution $r$ satisfying (A), (B), and (C),
$\lambda_y \circ \lambda_{\rho_{\lambda_x^-(y)}(x)} = \lambda_x \circ \lambda_{\lambda_x^-(y)}$
for all $x, y \in X$ (Proposition 3.5(3)). -/
theorem ybeLeft_comp_ybeLeft_ybeRight_relInv_of_condABC {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (hC : CondC r) (x y : X) :
    ybeLeft r y ∘ ybeLeft r (ybeRight r (Function.relInv (ybeLeft r x) y) x) =
      ybeLeft r x ∘ ybeLeft r (Function.relInv (ybeLeft r x) y) := by
  have hy1 := hr.isQuasiLeftRegularY1
  have h2 := ybeLeft_ybeRight_relInv_comp_relIdem_of_condABC hr hA hB hC y x
  calc ybeLeft r y ∘ ybeLeft r (ybeRight r (Function.relInv (ybeLeft r x) y) x)
      = ybeLeft r y ∘ (ybeLeft r (ybeRight r (Function.relInv (ybeLeft r x) y) x) ∘
          Function.relIdem (ybeLeft r x)) := by rw [h2]
    _ = (Function.relIdem (ybeLeft r x) ∘ ybeLeft r y) ∘
          ybeLeft r (ybeRight r (Function.relInv (ybeLeft r x) y) x) := by
        rw [← hr.comm_ybeLeft x _, ← Function.comp_assoc, ← hr.comm_ybeLeft x y]
    _ = ybeLeft r x ∘ ybeLeft r (Function.relInv (ybeLeft r x) y) := by
        rw [← ybeLeft_relIdem_apply_of_y1 hy1 hA hB x y, Function.relIdem_apply (ybeLeft r x) y]
        exact (hy1.y1_comp x (Function.relInv (ybeLeft r x) y)).symm

/-! ### 3. Endomorphisms of the Derived Magma -/

/-- For a quasi left non-degenerate solution $r$ satisfying (B),
$\rho_y(x) = \lambda_{\lambda_x(y)}^-(\lambda_x(y) \triangleright_r x)$ for all $x, y \in X$
(Lemma 3.6(1)). -/
theorem ybeRight_eq_relInv_derivedShelfOp_of_condB {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hB : CondB r) (x y : X) :
    ybeRight r y x =
      Function.relInv (ybeLeft r (ybeLeft r x y)) (derivedShelfOp r (ybeLeft r x y) x) := by
  have hx : Function.relInv (ybeLeft r x) (ybeLeft r x y) = Function.relIdem (ybeLeft r x) y :=
    congr_fun (hr.hasRelInv_ybeLeft x).relIdem_eq_relInv_comp.symm y
  rw [derivedShelfOp_def, hx,
    ← Function.comp_apply (f := Function.relInv _) (g := ybeLeft r _),
    ← (hr.hasRelInv_ybeLeft (ybeLeft r x y)).relIdem_eq_relInv_comp]
  exact (condB_iff r).mp hB x y

/-- Sharp `(Y1)` + `(Y2)` form: if $r$ satisfies `IsQuasiLeftRegularY1 r`, equation `(Y2)`,
`CondA r`, and `CondB r`, then every $\lambda_x$ preserves `derivedShelfOp r`
(Lemma 3.6(2), Remark 3.7). -/
theorem ybeLeft_derivedShelfOp_of_y1_y2 {r : X × X → X × X}
    (hr : IsQuasiLeftRegularY1 r)
    (hy2 : ∀ x y z : X,
      ybeLeft r (ybeRight r (ybeLeft r y z) x) (ybeRight r z y) =
        ybeRight r (ybeLeft r (ybeRight r y x) z) (ybeLeft r x y))
    (hA : CondA r) (hB : CondB r) (x a b : X) :
    ybeLeft r x (derivedShelfOp r a b) =
      derivedShelfOp r (ybeLeft r x a) (ybeLeft r x b) := by
  have hb_id : ybeLeft r b (Function.relInv (ybeLeft r b) a) =
      Function.relIdem (ybeLeft r b) a := (Function.relIdem_apply (ybeLeft r b) a).symm
  have hprop3 : ybeLeft r (ybeRight r b x) (Function.relInv (ybeLeft r b) a) =
      Function.relInv (ybeLeft r (ybeLeft r x b)) (ybeLeft r x a) :=
    congr_fun (relInv_ybeLeft_comp_ybeLeft_of_y1 hr hA hB x b).symm a
  calc ybeLeft r x (derivedShelfOp r a b)
      = ybeLeft r (ybeLeft r x a)
          (ybeLeft r (ybeRight r (Function.relIdem (ybeLeft r b) a) x)
            (ybeRight r (Function.relInv (ybeLeft r b) a) b)) := by
        rw [derivedShelfOp_def, hr.y1_eq x a _,
          ybeLeft_ybeRight_relIdem_apply_ybeRight_of_y1 hr hA hB x a b]
    _ = derivedShelfOp r (ybeLeft r x a) (ybeLeft r x b) := by
        rw [← hb_id, hy2 x b (Function.relInv (ybeLeft r b) a), hprop3, derivedShelfOp_def]

/-- For a quasi left non-degenerate solution $r$ satisfying (A) and (B), every $\lambda_x$ is an
endomorphism of $(X, \triangleright_r)$ (Lemma 3.6(2)). -/
theorem ybeLeft_derivedShelfOp_of_condAB {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (x a b : X) :
    ybeLeft r x (derivedShelfOp r a b) =
      derivedShelfOp r (ybeLeft r x a) (ybeLeft r x b) :=
  ybeLeft_derivedShelfOp_of_y1_y2 hr.isQuasiLeftRegularY1
    ((isYBESolution_iff_y1_y2_y3 r).mp hr.isYBESolution).2.1 hA hB x a b

/-- For a quasi left non-degenerate solution $r$ satisfying (A) and (B), every $\lambda_x^0$ is an
endomorphism of $(X, \triangleright_r)$ (Lemma 3.6(2)). -/
theorem relIdem_derivedShelfOp_of_condAB {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (x a b : X) :
    Function.relIdem (ybeLeft r x) (derivedShelfOp r a b) =
      derivedShelfOp r (Function.relIdem (ybeLeft r x) a) (Function.relIdem (ybeLeft r x) b) := by
  have hy1 := hr.isQuasiLeftRegularY1
  set a' := Function.relIdem (ybeLeft r x) a
  set b' := Function.relIdem (ybeLeft r x) b
  have hx_a : Function.relIdem (ybeLeft r x) a' = a' :=
    congr_fun (hr.hasRelInv_ybeLeft x).relIdem_idem a
  have hb_u : Function.relIdem (ybeLeft r b) (Function.relInv (ybeLeft r b) a) =
      Function.relInv (ybeLeft r b) a :=
    congr_fun (hr.hasRelInv_ybeLeft b).relIdem_comp_relInv a
  have h_inv_b' : Function.relInv (ybeLeft r b') a' =
      Function.relIdem (ybeLeft r b') (Function.relInv (ybeLeft r b) a) := by
    rw [relInv_relIdem_apply_of_y1 hy1 hA hB x b, relIdem_relIdem_apply_of_condAB hr hA hB x b,
      Function.comp_apply, Function.comp_apply, hx_a, hb_u]
    exact (congr_fun (hr.comm_relInv x b) a).symm
  have h_fixed : Function.relIdem (ybeLeft r x) (derivedShelfOp r a' b') =
      derivedShelfOp r a' b' := by
    rw [derivedShelfOp_def, h_inv_b', ← ybeRight_eq_relIdem_of_condB hr hB b' _,
      ybeLeft_relIdem_apply_of_condAB hr hA hB x a]
    exact congr_fun (hr.hasRelInv_ybeLeft x).relIdem_idem _
  have h_xa : ybeLeft r x a' = ybeLeft r x a := congr_fun (hr.hasRelInv_ybeLeft x).comp_relIdem a
  have h_xb : ybeLeft r x b' = ybeLeft r x b := congr_fun (hr.hasRelInv_ybeLeft x).comp_relIdem b
  calc Function.relIdem (ybeLeft r x) (derivedShelfOp r a b)
      = Function.relInv (ybeLeft r x) (derivedShelfOp r (ybeLeft r x a') (ybeLeft r x b')) := by
        rw [(hr.hasRelInv_ybeLeft x).relIdem_eq_relInv_comp, Function.comp_apply,
          ybeLeft_derivedShelfOp_of_condAB hr hA hB x a b, h_xa, h_xb]
    _ = (Function.relInv (ybeLeft r x) ∘ ybeLeft r x) (derivedShelfOp r a' b') := by
        rw [← ybeLeft_derivedShelfOp_of_condAB hr hA hB x a' b']; rfl
    _ = derivedShelfOp r a' b' := by
        rw [← (hr.hasRelInv_ybeLeft x).relIdem_eq_relInv_comp, h_fixed]

/-- For a quasi left non-degenerate solution $r$ satisfying (A) and (B), every $\lambda_x^-$ is an
endomorphism of $(X, \triangleright_r)$ (Lemma 3.6(2)). -/
theorem relInv_derivedShelfOp_of_condAB {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (x a b : X) :
    Function.relInv (ybeLeft r x) (derivedShelfOp r a b) =
      derivedShelfOp r (Function.relInv (ybeLeft r x) a) (Function.relInv (ybeLeft r x) b) := by
  set u := Function.relInv (ybeLeft r x) a
  set v := Function.relInv (ybeLeft r x) b
  have hux : Function.relIdem (ybeLeft r x) u = u :=
    congr_fun (hr.hasRelInv_ybeLeft x).relIdem_comp_relInv a
  have hvx : Function.relIdem (ybeLeft r x) v = v :=
    congr_fun (hr.hasRelInv_ybeLeft x).relIdem_comp_relInv b
  calc Function.relInv (ybeLeft r x) (derivedShelfOp r a b)
      = Function.relInv (ybeLeft r x) (derivedShelfOp r (ybeLeft r x u) (ybeLeft r x v)) := by
        rw [← congr_fun (hr.hasRelInv_ybeLeft x).relInv_comp_relIdem (derivedShelfOp r a b),
          Function.comp_apply, relIdem_derivedShelfOp_of_condAB hr hA hB x a b,
          Function.relIdem_apply, Function.relIdem_apply]
    _ = Function.relInv (ybeLeft r x) (ybeLeft r x (derivedShelfOp r u v)) := by
        rw [← ybeLeft_derivedShelfOp_of_condAB hr hA hB x u v]
    _ = derivedShelfOp r u v := by
        rw [← Function.comp_apply (f := Function.relInv (ybeLeft r x)),
          ← (hr.hasRelInv_ybeLeft x).relIdem_eq_relInv_comp,
          relIdem_derivedShelfOp_of_condAB hr hA hB x u v, hux, hvx]

end DerivedIdentities

/-- Sharpness counterexample to Remark 3.7: `(Y1)`-regularity
together with conditions (A) and (B) (omitting `(Y2)`) does not imply that $\lambda_x$ preserves
`derivedShelfOp r`. -/
theorem exists_isQuasiLeftRegularY1_not_hom_derivedShelfOp :
    ∃ r : Bool × Bool → Bool × Bool,
      IsQuasiLeftRegularY1 r ∧ CondA r ∧ CondB r ∧
        ∃ x a b : Bool,
          ybeLeft r x (derivedShelfOp r a b) ≠
            derivedShelfOp r (ybeLeft r x a) (ybeLeft r x b) := by
  let r : Bool × Bool → Bool × Bool := fun p ↦ (Bool.not p.2, false)
  have hinv : Function.IsRelInv Bool.not Bool.not :=
    ⟨funext fun b ↦ by cases b <;> rfl, funext fun b ↦ by cases b <;> rfl, rfl⟩
  have hidem : Function.relIdem Bool.not = id := by
    rw [← hinv.comp_eq_relIdem]; exact funext fun b ↦ by cases b <;> rfl
  refine ⟨r, (isQuasiLeftRegularY1_iff r).mpr
      ⟨fun _ _ z ↦ by cases z <;> rfl, fun _ ↦ ⟨Bool.not, hinv⟩, fun _ _ ↦ ?_⟩,
    (condA_iff r).mpr fun _ _ ↦ ?_, (condB_iff r).mpr fun _ _ ↦ ?_, false, false, false, ?_⟩
  · change Function.relIdem Bool.not ∘ Bool.not = Bool.not ∘ Function.relIdem Bool.not
    rw [hidem]; rfl
  · change Function.relIdem Bool.not = Function.relIdem Bool.not ∘ Function.relIdem Bool.not
    rw [hidem]; rfl
  · change false = Function.relIdem Bool.not false
    rw [hidem]; rfl
  · rw [derivedShelfOp_def, derivedShelfOp_def]
    change Bool.not (Bool.not false) ≠ Bool.not false
    decide

end Papers.arxiv_2512_04215
