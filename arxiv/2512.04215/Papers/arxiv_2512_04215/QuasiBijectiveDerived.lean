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

public import Papers.arxiv_2512_04215.QuasiRackDerived

/-!
# Quasi Bijectivity of Derived Maps, Dual Right Quasi Racks, Clifford Examples, and Enumeration

This module formalizes Section 2, Part 2b (lines 1125–1348) of Mazzotta, Stefanelli, and Wiertel,
*Quasi racks, quasi bijective and quasi non-degenerate set-theoretic solutions of the Yang--Baxter
equation* (`arXiv:2512.04215v2`).

## Main declarations

- `Papers.arxiv_2512_04215.QuasiRack.leftMulInv_comp_leftMulInv`: operator self-distributivity
  $L_x^- \circ L_y^- = L_{L_x^-(y)}^- \circ L_x^-$ in any quasi rack.
- `Papers.arxiv_2512_04215.InvQuasiRack`, `Papers.arxiv_2512_04215.RightInvQuasiRack`:
  dual left and right quasi racks with action $L_x^-(y)$ (generalizing Lemma 2.23).
- `Papers.arxiv_2512_04215.QuasiRack.derivedMapInv`,
  `Papers.arxiv_2512_04215.QuasiRack.isRelInv_derivedMap_of_condTripleStar`,
  `Papers.arxiv_2512_04215.QuasiRack.isYBESolution_derivedMapInv_of_condTripleStar`,
  `Papers.arxiv_2512_04215.QuasiRack.isQuasiNondegenerate_derivedMapInv_of_condTripleStar`,
  `Papers.arxiv_2512_04215.QuasiRack.isQuasiBijective_derivedMap_of_condTripleStar`,
  `Papers.arxiv_2512_04215.QuasiRack.derivedMapInv_eq_rightDerivedMap`: Theorem 2.22 and
  Remark 2.24 proved without invoking the false general Remark 2.2.
- `Papers.arxiv_2512_04215.QuasiQuandle.condTripleStar`,
  `Papers.arxiv_2512_04215.QuasiQuandle.isQuasiBijective_derivedMap`,
  `Papers.arxiv_2512_04215.QuasiQuandle.isQuasiNondegenerate_derivedMap`: Corollary 2.25.
- `Papers.arxiv_2512_04215.CliffordConjQuasiQuandle.derivedMap_eq_trivialDualWeakBrace`,
  `Papers.arxiv_2512_04215.CliffordDeformedQuasiRack.isQuasiBijective_derivedMap`,
  `Papers.arxiv_2512_04215.exists_quasiBijective_derivedMap_not_condTripleStar`,
  `Papers.arxiv_2512_04215.CliffordCoreQuasiQuandle.isQuasiBijective_derivedMap`:
  Examples 2.26(1)–(3).
- `Papers.arxiv_2512_04215.QuasiNondegenerateImpliesQuasiBijective`: Question 2.27.
- `Papers.arxiv_2512_04215.table1_size2_counts`: formal verification of the $n = 2$ row of
  Table 1 (`r(2) = 2, qr(2) = 5, ds(2) = 4, qr^{(*)}(2) = 4, qr^{(**)}(2) = 4, qr^{(***)}(2) = 3`).

## Source correspondence

- `arXiv:2512.04215v2`, Section 2 (lines 1125–1348):
  - Theorem 2.22 (lines 1126–1196): `QuasiRack.derivedMapInv`,
    `QuasiRack.isRelInv_derivedMap_of_condTripleStar`,
    `QuasiRack.isYBESolution_derivedMapInv_of_condTripleStar`,
    `QuasiRack.isQuasiNondegenerate_derivedMapInv_of_condTripleStar`,
    `QuasiRack.isQuasiBijective_derivedMap_of_condTripleStar`.
  - Lemma 2.23 (lines 1202–1210):
    `QuasiRack.leftMulInv_comp_leftMulInv`, `RightInvQuasiRack`,
    `RightInvQuasiRack.instRightQuasiRack`.
  - Remark 2.24 (lines 1212–1217): `QuasiRack.derivedMapInv_eq_rightDerivedMap`.
  - Corollary 2.25 (lines 1227–1232): `QuasiQuandle.condTripleStar`,
    `QuasiQuandle.isQuasiBijective_derivedMap`, `QuasiQuandle.isQuasiNondegenerate_derivedMap`.
  - Examples 2.26 (lines 1293–1306):
    `CliffordConjQuasiQuandle.isQuasiBijective_and_quasiNondegenerate_derivedMap`,
    `CliffordConjQuasiQuandle.derivedMap_eq_trivialDualWeakBrace`,
    `CliffordDeformedQuasiRack.isQuasiNondegenerate_derivedMap`,
    `CliffordDeformedQuasiRack.isQuasiBijective_derivedMap`,
    `exists_quasiBijective_derivedMap_not_condTripleStar`,
    `CliffordCoreQuasiQuandle.isQuasiBijective_and_quasiNondegenerate_derivedMap`.
  - Question 2.27 (lines 1313–1315): `QuasiNondegenerateImpliesQuasiBijective`.
  - Table 1 (lines 1328–1340, $n = 2$ row): `table1_size2_counts`.

## Formalization Notes

In the proof of Theorem 2.22 (line 1194), the source appeals to Remark
2.2 to conclude that $r_\triangleright^-$ satisfies the YBE. Because Remark 2.2 is false
in general (see `Papers/arxiv_2512_04215/QuasiRackExamples.lean` and
`README.md#formalization-notes`), we verify `IsYBESolution (derivedMapInv X)` directly via the
dual quasi rack `InvQuasiRack X` and swap conjugation, confirming that Theorem 2.22 itself holds.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2512_04215

open YangBaxter

/-! ### 1. Dual Left and Right Quasi Racks (Lemma 2.23) and Swap Conjugation -/

section SwapConj
variable {X : Type*}

/-- Swap conjugation of a map $r : X \times X \to X \times X$:
$(x, y) \mapsto (\rho_x(y), \lambda_y(x))$. -/
def swapConj (r : X × X → X × X) (p : X × X) : X × X := Prod.swap (r (Prod.swap p))

lemma swapConj_def (r : X × X → X × X) (p : X × X) :
    swapConj r p = Prod.swap (r (Prod.swap p)) := by rfl

@[simp, grind =] lemma swapConj_apply (r : X × X → X × X) (x y : X) :
    swapConj r (x, y) = (ybeRight r x y, ybeLeft r y x) := by rfl

@[simp, grind =] lemma ybeLeft_swapConj (r : X × X → X × X) (x : X) :
    ybeLeft (swapConj r) x = ybeRight r x := by rfl

@[simp, grind =] lemma ybeRight_swapConj (r : X × X → X × X) (y : X) :
    ybeRight (swapConj r) y = ybeLeft r y := by rfl

/-- Swap conjugation preserves set-theoretic YBE solutions. -/
theorem isYBESolution_swapConj {r : X × X → X × X} (hr : IsYBESolution r) :
    IsYBESolution (swapConj r) := by
  rw [isYBESolution_iff_y1_y2_y3] at hr ⊢
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simpa only [ybeLeft_swapConj, ybeRight_swapConj] using hr.2.2 z y x
  · simpa only [ybeLeft_swapConj, ybeRight_swapConj] using (hr.2.1 z y x).symm
  · simpa only [ybeLeft_swapConj, ybeRight_swapConj] using hr.1 z y x

/-- Swap conjugation preserves quasi non-degeneracy of set-theoretic YBE solutions. -/
theorem isQuasiNondegenerate_swapConj {r : X × X → X × X} (hr : IsQuasiNondegenerate r) :
    IsQuasiNondegenerate (swapConj r) := by
  rw [isQuasiNondegenerate_iff, isQuasiLeftNondegenerate_iff, isQuasiRightNondegenerate_iff] at hr ⊢
  have hybe := isYBESolution_swapConj hr.1.1
  exact ⟨⟨hybe, fun x ↦ by rw [ybeLeft_swapConj]; exact hr.2.2.1 x,
      fun x y ↦ by rw [ybeLeft_swapConj, ybeLeft_swapConj]; exact hr.2.2.2 x y⟩,
    ⟨hybe, fun x ↦ by rw [ybeRight_swapConj]; exact hr.1.2.1 x,
      fun x y ↦ by rw [ybeRight_swapConj, ybeRight_swapConj]; exact hr.1.2.2 x y⟩⟩

end SwapConj

namespace QuasiRack
section DualOps
variable {X : Type*} [QuasiRack X]

/-- In any quasi rack, $L_y \circ L_x^- = L_x^- \circ L_{x \triangleright y}$. -/
theorem leftMul_comp_leftMulInv (x y : X) :
    Shelf.leftMul y ∘ QuasiRack.leftMulInv x =
      QuasiRack.leftMulInv x ∘ Shelf.leftMul (x ◃ y) := by
  have h1 := congrArg (fun f ↦ QuasiRack.leftMulInv x ∘ f ∘ QuasiRack.leftMulInv x)
    (Shelf.leftMul_comp_leftMul x y)
  calc Shelf.leftMul y ∘ QuasiRack.leftMulInv x
      = Shelf.leftMul y ∘ (leftMulIdem x ∘ QuasiRack.leftMulInv x) := by rw [idem_comp_leftMulInv]
    _ = (leftMulIdem x ∘ Shelf.leftMul y) ∘ QuasiRack.leftMulInv x := by
        rw [← Function.comp_assoc, leftMulIdem_comm_leftMul]
    _ = QuasiRack.leftMulInv x ∘ (Shelf.leftMul x ∘ Shelf.leftMul y) ∘ QuasiRack.leftMulInv x := by
        rw [leftMulIdem_eq_inv_comp]; rfl
    _ = QuasiRack.leftMulInv x ∘ (Shelf.leftMul (x ◃ y) ∘ Shelf.leftMul x) ∘
          QuasiRack.leftMulInv x := h1
    _ = QuasiRack.leftMulInv x ∘ Shelf.leftMul (x ◃ y) ∘ leftMulIdem x := by
        rw [Function.comp_assoc, leftMulIdem_def x]
    _ = (QuasiRack.leftMulInv x ∘ leftMulIdem x) ∘ Shelf.leftMul (x ◃ y) := by
        rw [← leftMulIdem_comm_leftMul x (x ◃ y)]; rfl
    _ = QuasiRack.leftMulInv x ∘ Shelf.leftMul (x ◃ y) := by rw [leftMulInv_comp_idem]

/-- Operator self-distributivity for relative inverses in any quasi rack:
$L_x^- \circ L_y^- = L_{L_x^-(y)}^- \circ L_x^-$. -/
theorem leftMulInv_comp_leftMulInv (x y : X) :
    QuasiRack.leftMulInv x ∘ QuasiRack.leftMulInv y =
      QuasiRack.leftMulInv (QuasiRack.leftMulInv x y) ∘ QuasiRack.leftMulInv x := by
  have hL : Shelf.leftMul (QuasiRack.leftMulInv x y) ∘ QuasiRack.leftMulInv x =
      QuasiRack.leftMulInv x ∘ Shelf.leftMul y := by
    calc Shelf.leftMul (QuasiRack.leftMulInv x y) ∘ QuasiRack.leftMulInv x
        = QuasiRack.leftMulInv x ∘ Shelf.leftMul (x ◃ QuasiRack.leftMulInv x y) :=
          leftMul_comp_leftMulInv x (QuasiRack.leftMulInv x y)
      _ = (QuasiRack.leftMulInv x ∘ leftMulIdem x) ∘ Shelf.leftMul (leftMulIdem x y) := by
          rw [leftMulInv_comp_idem, leftMulIdem_apply]
      _ = QuasiRack.leftMulInv x ∘ (leftMulIdem x ∘ Shelf.leftMul y) := by
          rw [Function.comp_assoc, ← leftMulIdem_comp_leftMul_eq]
      _ = QuasiRack.leftMulInv x ∘ Shelf.leftMul y := by
          rw [← Function.comp_assoc, leftMulInv_comp_idem]
  have hconj := congrArg
    (fun f ↦ QuasiRack.leftMulInv (QuasiRack.leftMulInv x y) ∘ f ∘ QuasiRack.leftMulInv y) hL
  calc QuasiRack.leftMulInv x ∘ QuasiRack.leftMulInv y
      = (leftMulIdem x ∘ QuasiRack.leftMulInv x) ∘ (leftMulIdem y ∘ QuasiRack.leftMulInv y) := by
        rw [idem_comp_leftMulInv, idem_comp_leftMulInv]
    _ = (leftMulIdem x ∘ leftMulIdem y) ∘ (QuasiRack.leftMulInv x ∘ QuasiRack.leftMulInv y) := by
        simp only [Function.comp_assoc]
        rw [← Function.comp_assoc (QuasiRack.leftMulInv x) (leftMulIdem y),
          ← leftMulIdem_comm_inv y x, Function.comp_assoc]
    _ = (leftMulIdem x ∘ leftMulIdem (QuasiRack.leftMulInv x y)) ∘
          (QuasiRack.leftMulInv x ∘ QuasiRack.leftMulInv y) := by
        rw [leftMulIdem_comp_leftMulIdem_inv]
    _ = leftMulIdem (QuasiRack.leftMulInv x y) ∘
          ((leftMulIdem x ∘ QuasiRack.leftMulInv x) ∘ QuasiRack.leftMulInv y) := by
        rw [leftMulIdem_comm_idem x, Function.comp_assoc, Function.comp_assoc]
    _ = QuasiRack.leftMulInv (QuasiRack.leftMulInv x y) ∘
          (Shelf.leftMul (QuasiRack.leftMulInv x y) ∘ QuasiRack.leftMulInv x) ∘
          QuasiRack.leftMulInv y := by
        rw [idem_comp_leftMulInv, leftMulIdem_eq_inv_comp]; rfl
    _ = QuasiRack.leftMulInv (QuasiRack.leftMulInv x y) ∘
          (QuasiRack.leftMulInv x ∘ Shelf.leftMul y) ∘ QuasiRack.leftMulInv y := hconj
    _ = QuasiRack.leftMulInv (QuasiRack.leftMulInv x y) ∘
          QuasiRack.leftMulInv x ∘ leftMulIdem y := by
        rw [Function.comp_assoc (QuasiRack.leftMulInv x), leftMulIdem_def y]
    _ = QuasiRack.leftMulInv (QuasiRack.leftMulInv x y) ∘
          ((QuasiRack.leftMulInv x ∘ leftMulIdem x) ∘ leftMulIdem y) := by
        rw [leftMulInv_comp_idem]
    _ = QuasiRack.leftMulInv (QuasiRack.leftMulInv x y) ∘
          QuasiRack.leftMulInv x ∘ (leftMulIdem x ∘ leftMulIdem (QuasiRack.leftMulInv x y)) := by
        rw [Function.comp_assoc (QuasiRack.leftMulInv x), leftMulIdem_comp_leftMulIdem_inv]
    _ = (QuasiRack.leftMulInv (QuasiRack.leftMulInv x y) ∘
          leftMulIdem (QuasiRack.leftMulInv x y)) ∘
          (QuasiRack.leftMulInv x ∘ leftMulIdem x) := by
        rw [leftMulIdem_comm_idem x, ← Function.comp_assoc (QuasiRack.leftMulInv x),
          ← leftMulIdem_comm_inv (QuasiRack.leftMulInv x y) x]; rfl
    _ = QuasiRack.leftMulInv (QuasiRack.leftMulInv x y) ∘ QuasiRack.leftMulInv x := by
        rw [leftMulInv_comp_idem, leftMulInv_comp_idem]

end DualOps
end QuasiRack

/-- Wrapper equipping any `QuasiRack X` with the dual left quasi rack action
$x \triangleright^- y = L_x^-(y)$. -/
@[ext] structure InvQuasiRack (X : Type*) where
  /-- Underlying element of `X`. -/
  val : X

namespace InvQuasiRack
variable {X : Type*} [QuasiRack X]

/-- Canonical equivalence `InvQuasiRack X ≃ X`. -/
def equiv (X : Type*) : InvQuasiRack X ≃ X := ⟨val, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Dual left shelf instance $x \triangleright^- y = L_x^-(y)$ on `InvQuasiRack X`. -/
instance instShelf : Shelf (InvQuasiRack X) where
  act x y := ⟨QuasiRack.leftMulInv x.val y.val⟩
  self_distrib {x y z} :=
    InvQuasiRack.ext (congrFun (QuasiRack.leftMulInv_comp_leftMulInv x.val y.val) z.val)

@[simp, grind =] lemma act_val (x y : InvQuasiRack X) :
    (x ◃ y).val = QuasiRack.leftMulInv x.val y.val := by rfl

/-- Dual left quasi rack instance on `InvQuasiRack X` with relative inverse $L_x$. -/
instance instQuasiRack : QuasiRack (InvQuasiRack X) where
  leftMulInv x y := ⟨x.val ◃ y.val⟩
  isRelInv_leftMul x :=
    let h := (QuasiRack.isRelInv_leftMul x.val).symm
    ⟨funext fun y ↦ InvQuasiRack.ext (congrFun h.1 y.val),
      funext fun y ↦ InvQuasiRack.ext (congrFun h.2.1 y.val),
      funext fun y ↦ InvQuasiRack.ext (congrFun h.2.2 y.val)⟩
  leftMulIdem_comm x y := funext fun z ↦ InvQuasiRack.ext <| by
    change QuasiRack.leftMulInv x.val (x.val ◃ QuasiRack.leftMulInv y.val z.val) =
      QuasiRack.leftMulInv y.val (QuasiRack.leftMulInv x.val (x.val ◃ z.val))
    have hl : ∀ w : X, QuasiRack.leftMulInv x.val (x.val ◃ w) = QuasiRack.leftMulIdem x.val w :=
      fun w ↦ (congrFun (QuasiRack.leftMulIdem_eq_inv_comp x.val) w).symm
    rw [hl, hl]; exact congrFun (QuasiRack.leftMulIdem_comm_inv x.val y.val) z.val

@[simp, grind =] lemma leftMulInv_val (x y : InvQuasiRack X) :
    (QuasiRack.leftMulInv x y).val = x.val ◃ y.val := by rfl

lemma leftMulIdem_val (x y : InvQuasiRack X) :
    (QuasiRack.leftMulIdem x y).val = QuasiRack.leftMulIdem x.val y.val := by
  rw [QuasiRack.leftMulIdem_apply, act_val, leftMulInv_val]
  exact (congrFun (QuasiRack.leftMulIdem_eq_inv_comp x.val) y.val).symm

/-- `InvQuasiRack X` inherits ($\ast\ast\ast$) from `X`. -/
theorem condTripleStar (h : QuasiRack.CondTripleStar X) :
    QuasiRack.CondTripleStar (InvQuasiRack X) := by
  rw [QuasiRack.condTripleStar_iff]
  intro x
  exact InvQuasiRack.ext
    ((leftMulIdem_val x x).trans ((QuasiRack.condTripleStar_iff X).mp h x.val))

end InvQuasiRack

/-- Lemma 2.23: wrapper equipping any `QuasiRack X` with the right
quasi rack operation $y \triangleleft x = L_x^-(y)$ (valid without requiring ($\ast\ast\ast$)). -/
@[ext] structure RightInvQuasiRack (X : Type*) where
  /-- Underlying element of `X`. -/
  val : X

namespace RightInvQuasiRack
variable {X : Type*} [QuasiRack X]

/-- Right shelf structure $y \triangleleft x = L_x^-(y)$ on `RightInvQuasiRack X`. -/
instance instRightShelf : RightShelf (RightInvQuasiRack X) where
  ract y x := ⟨QuasiRack.leftMulInv x.val y.val⟩
  right_self_distrib x y z :=
    RightInvQuasiRack.ext (congrFun (QuasiRack.leftMulInv_comp_leftMulInv z.val y.val) x.val)

lemma rightMul_val (x y : RightInvQuasiRack X) :
    (RightShelf.rightMul x y).val = QuasiRack.leftMulInv x.val y.val := by
  rw [RightShelf.rightMul_apply]; rfl

/-- Lemma 2.23: `RightInvQuasiRack X` is a right quasi rack. -/
instance instRightQuasiRack : RightQuasiRack (RightInvQuasiRack X) where
  rightMulInv x y := ⟨x.val ◃ y.val⟩
  isRelInv_rightMul x :=
    let h := (QuasiRack.isRelInv_leftMul x.val).symm
    ⟨funext fun y ↦ RightInvQuasiRack.ext <| by
        simp only [Function.comp_apply, rightMul_val]
        exact congrFun h.1 y.val,
      funext fun y ↦ RightInvQuasiRack.ext <| by
        simp only [Function.comp_apply, rightMul_val]
        exact congrFun h.2.1 y.val,
      funext fun y ↦ RightInvQuasiRack.ext <| by
        simp only [Function.comp_apply, rightMul_val]
        exact congrFun h.2.2 y.val⟩
  rightMulIdem_comm x y := funext fun z ↦ RightInvQuasiRack.ext <| by
    simp only [Function.comp_apply, rightMul_val]
    have hl : ∀ w : X, QuasiRack.leftMulInv x.val (x.val ◃ w) = QuasiRack.leftMulIdem x.val w :=
      fun w ↦ (congrFun (QuasiRack.leftMulIdem_eq_inv_comp x.val) w).symm
    change QuasiRack.leftMulInv x.val (x.val ◃ QuasiRack.leftMulInv y.val z.val) =
      QuasiRack.leftMulInv y.val (QuasiRack.leftMulInv x.val (x.val ◃ z.val))
    rw [hl, hl]; exact congrFun (QuasiRack.leftMulIdem_comm_inv x.val y.val) z.val

lemma rightMulIdem_val (x y : RightInvQuasiRack X) :
    (RightQuasiRack.rightMulIdem x y).val = QuasiRack.leftMulIdem x.val y.val := by
  rw [RightQuasiRack.rightMulIdem_apply]
  exact (congrFun (QuasiRack.leftMulIdem_eq_inv_comp x.val) y.val).symm

end RightInvQuasiRack

/-! ### 2. Theorem 2.22, Remark 2.24, and Corollary 2.25 -/

namespace QuasiRack
/-- The candidate relative inverse $r_\triangleright^-(x, y) = (L_x^-(y), L_y^0(x))$ of
`derivedMap X` in Theorem 2.22. -/
def derivedMapInv (X : Type*) [QuasiRack X] (p : X × X) : X × X :=
  (QuasiRack.leftMulInv p.1 p.2, leftMulIdem p.2 p.1)

section QuasiBijective
variable {X : Type*} [QuasiRack X]

lemma derivedMapInv_def (p : X × X) :
    derivedMapInv X p = (QuasiRack.leftMulInv p.1 p.2, leftMulIdem p.2 p.1) := by rfl

@[simp, grind =] lemma derivedMapInv_apply (x y : X) :
    derivedMapInv X (x, y) = (QuasiRack.leftMulInv x y, leftMulIdem y x) := by rfl

/-- Remark 2.24: `derivedMapInv X` coincides (up to the wrapper `RightInvQuasiRack`) with the
derived map of the right quasi rack `RightInvQuasiRack X`. -/
theorem derivedMapInv_eq_rightDerivedMap (x y : X) :
    let p := RightQuasiRack.derivedMap (RightInvQuasiRack X) (⟨x⟩, ⟨y⟩)
    (p.1.val, p.2.val) = derivedMapInv X (x, y) := by
  simp only [RightQuasiRack.derivedMap_apply, RightInvQuasiRack.rightMul_val,
    RightInvQuasiRack.rightMulIdem_val, derivedMapInv_apply]

private lemma leftMulIdem_idem_apply (x y : X) :
    leftMulIdem x (leftMulIdem x y) = leftMulIdem x y :=
  congrFun (leftMulIdem_idem x) y

private lemma leftMulIdem_comm_apply (x y z : X) :
    leftMulIdem x (leftMulIdem y z) = leftMulIdem y (leftMulIdem x z) :=
  congrFun (leftMulIdem_comm_idem x y) z

private lemma leftMul_comp_idem_apply (x y : X) :
    x ◃ leftMulIdem x y = x ◃ y :=
  congrFun (leftMul_comp_idem x) y

private lemma leftMulInv_comp_idem_apply (x y : X) :
    QuasiRack.leftMulInv x (leftMulIdem x y) = QuasiRack.leftMulInv x y :=
  congrFun (leftMulInv_comp_idem x) y

private lemma leftMulIdem_comm_inv_apply (x y z : X) :
    leftMulIdem x (QuasiRack.leftMulInv y z) = QuasiRack.leftMulInv y (leftMulIdem x z) :=
  congrFun (leftMulIdem_comm_inv x y) z

private lemma leftMulIdem_comm_act_apply (x y z : X) :
    leftMulIdem x (y ◃ z) = y ◃ leftMulIdem x z :=
  congrFun (leftMulIdem_comm_leftMul x y) z

private lemma leftMulIdem_comp_idem_idem_apply (x y : X) :
    leftMulIdem (leftMulIdem x y) ∘ leftMulIdem x = leftMulIdem y ∘ leftMulIdem x := by
  have ha : leftMulIdem x ∘ leftMulIdem (leftMulIdem x y) = leftMulIdem x ∘ leftMulIdem y := by
    rw [leftMulIdem_apply x y, ← leftMulIdem_comp_leftMulIdem_inv x y]
    have hL := leftMulIdem_comp_leftMul_eq_act (QuasiRack.leftMulInv x y) x
    have hb : leftMulIdem (x ◃ QuasiRack.leftMulInv x y) ∘ leftMulIdem x =
        leftMulIdem (QuasiRack.leftMulInv x y) ∘ leftMulIdem x := by
      rw [leftMulIdem_def x, ← Function.comp_assoc, ← hL, Function.comp_assoc]
    rw [leftMulIdem_comm_idem x, hb, leftMulIdem_comm_idem _ x]
  rw [leftMulIdem_comm_idem _ x, ha, leftMulIdem_comm_idem x y]

/-- Proof of Theorem 2.22: under ($\ast\ast\ast$),
$r_\triangleright^- \circ r_\triangleright(x, y) = (L_y^0(x), L_x^0(y))$. -/
theorem derivedMapInv_comp_derivedMap_of_condTripleStar (h : CondTripleStar X) (x y : X) :
    derivedMapInv X (derivedMap X (x, y)) = (leftMulIdem y x, leftMulIdem x y) := by
  have h3 : ∀ a : X, leftMulIdem a a = a := (condTripleStar_iff X).mp h
  have h2 : ∀ a b : X, b ◃ a = leftMulIdem a b ◃ a :=
    (condDoubleStar_iff X).mp (condDoubleStar_of_condTripleStar h)
  simp only [derivedMap_apply, derivedMapInv_apply, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · calc QuasiRack.leftMulInv (leftMulIdem x y) (y ◃ x)
        = QuasiRack.leftMulInv (leftMulIdem x y) (leftMulIdem x y ◃ x) := by rw [h2 x y]
      _ = leftMulIdem (leftMulIdem x y) x :=
          (congrFun (leftMulIdem_eq_inv_comp (leftMulIdem x y)) x).symm
      _ = leftMulIdem (leftMulIdem x y) (leftMulIdem x x) := by rw [h3 x]
      _ = leftMulIdem y (leftMulIdem x x) :=
          congrFun (leftMulIdem_comp_idem_idem_apply x y) x
      _ = leftMulIdem y x := by rw [h3 x]
  · have hL := leftMulIdem_comp_leftMul_eq_act x y
    have h1 : leftMulIdem (y ◃ x) ∘ leftMulIdem y = leftMulIdem x ∘ leftMulIdem y := by
      rw [leftMulIdem_def y, ← Function.comp_assoc, ← hL, Function.comp_assoc]
    calc leftMulIdem (y ◃ x) (leftMulIdem x y)
        = leftMulIdem (y ◃ x) (leftMulIdem x (leftMulIdem y y)) := by rw [h3 y]
      _ = leftMulIdem (y ◃ x) (leftMulIdem y (leftMulIdem x y)) := by
          rw [leftMulIdem_comm_apply x y y]
      _ = leftMulIdem x (leftMulIdem y (leftMulIdem x y)) :=
          congrFun h1 (leftMulIdem x y)
      _ = leftMulIdem x (leftMulIdem x (leftMulIdem y y)) := by
          rw [leftMulIdem_comm_apply y x y, leftMulIdem_comm_apply x y]
      _ = leftMulIdem x (leftMulIdem y y) := leftMulIdem_idem_apply x _
      _ = leftMulIdem x y := by rw [h3 y]

/-- Proof of Theorem 2.22: under ($\ast\ast\ast$),
$r_\triangleright \circ r_\triangleright^-(x, y) = (L_y^0(x), L_x^0(y))$. -/
theorem derivedMap_comp_derivedMapInv_of_condTripleStar (h : CondTripleStar X) (x y : X) :
    derivedMap X (derivedMapInv X (x, y)) = (leftMulIdem y x, leftMulIdem x y) := by
  have h3 : ∀ a : X, leftMulIdem a a = a := (condTripleStar_iff X).mp h
  simp only [derivedMap_apply, derivedMapInv_apply, Prod.mk.injEq]
  refine ⟨?_, ?_⟩
  · have h4 := congrFun (leftMulIdem_comp_leftMulIdem_inv x y) (leftMulIdem y x)
    calc leftMulIdem (QuasiRack.leftMulInv x y) (leftMulIdem y x)
        = leftMulIdem (QuasiRack.leftMulInv x y) (leftMulIdem y (leftMulIdem x x)) := by
          rw [h3 x]
      _ = leftMulIdem (QuasiRack.leftMulInv x y) (leftMulIdem x (leftMulIdem y x)) := by
          rw [leftMulIdem_comm_apply y x x]
      _ = leftMulIdem x (leftMulIdem (QuasiRack.leftMulInv x y) (leftMulIdem y x)) :=
          leftMulIdem_comm_apply _ x _
      _ = leftMulIdem x (leftMulIdem y (leftMulIdem y x)) := h4
      _ = leftMulIdem x (leftMulIdem y x) := by rw [leftMulIdem_idem_apply]
      _ = leftMulIdem y (leftMulIdem x x) := leftMulIdem_comm_apply x y x
      _ = leftMulIdem y x := by rw [h3 x]
  · have h1 := congrFun (leftMulIdem_comp_leftMul_eq y x) (QuasiRack.leftMulInv x y)
    calc leftMulIdem y x ◃ QuasiRack.leftMulInv x y
        = leftMulIdem y x ◃ leftMulIdem y (QuasiRack.leftMulInv x y) := by
          rw [leftMulIdem_comm_inv_apply y x y, h3 y]
      _ = leftMulIdem y (leftMulIdem y x ◃ QuasiRack.leftMulInv x y) :=
          (leftMulIdem_comm_act_apply y (leftMulIdem y x) _).symm
      _ = leftMulIdem y (x ◃ QuasiRack.leftMulInv x y) := h1.symm
      _ = leftMulIdem y (leftMulIdem x y) := by rw [← leftMulIdem_apply x y]
      _ = leftMulIdem x (leftMulIdem y y) := leftMulIdem_comm_apply y x y
      _ = leftMulIdem x y := by rw [h3 y]

/-- Theorem 2.22: under ($\ast\ast\ast$), `derivedMapInv X` is the
commuting relative inverse of `derivedMap X`. -/
theorem isRelInv_derivedMap_of_condTripleStar (h : CondTripleStar X) :
    Function.IsRelInv (derivedMap X) (derivedMapInv X) := by
  have hcomm : derivedMap X ∘ derivedMapInv X = derivedMapInv X ∘ derivedMap X :=
    funext fun ⟨x, y⟩ ↦
      (derivedMap_comp_derivedMapInv_of_condTripleStar h x y).trans
        (derivedMapInv_comp_derivedMap_of_condTripleStar h x y).symm
  have h3 : ∀ a : X, leftMulIdem a a = a := (condTripleStar_iff X).mp h
  refine ⟨funext fun ⟨x, y⟩ ↦ ?_, funext fun ⟨x, y⟩ ↦ ?_, hcomm⟩
  · change derivedMap X (derivedMapInv X (derivedMap X (x, y))) = derivedMap X (x, y)
    rw [derivedMapInv_comp_derivedMap_of_condTripleStar h x y]
    simp only [derivedMap_apply, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · calc leftMulIdem (leftMulIdem y x) (leftMulIdem x y)
          = leftMulIdem (leftMulIdem y x) (leftMulIdem x (leftMulIdem y y)) := by rw [h3 y]
        _ = leftMulIdem (leftMulIdem y x) (leftMulIdem y (leftMulIdem x y)) := by
            rw [leftMulIdem_comm_apply x y y]
        _ = leftMulIdem x (leftMulIdem y (leftMulIdem x y)) :=
            congrFun (leftMulIdem_comp_idem_idem_apply y x) (leftMulIdem x y)
        _ = leftMulIdem x (leftMulIdem x (leftMulIdem y y)) := by
            rw [leftMulIdem_comm_apply y x y, leftMulIdem_comm_apply x y]
        _ = leftMulIdem x y := by rw [leftMulIdem_idem_apply, h3 y]
    · have h1 := congrFun (leftMulIdem_comp_leftMul_eq x y) (leftMulIdem y x)
      calc leftMulIdem x y ◃ leftMulIdem y x
          = leftMulIdem x y ◃ leftMulIdem x (leftMulIdem y x) := by
            rw [leftMulIdem_comm_apply x y x, h3 x]
        _ = leftMulIdem x (leftMulIdem x y ◃ leftMulIdem y x) :=
            (leftMulIdem_comm_act_apply x (leftMulIdem x y) (leftMulIdem y x)).symm
        _ = leftMulIdem x (y ◃ leftMulIdem y x) := h1.symm
        _ = leftMulIdem x (y ◃ x) := by rw [leftMul_comp_idem_apply y x]
        _ = y ◃ leftMulIdem x x := leftMulIdem_comm_act_apply x y x
        _ = y ◃ x := by rw [h3 x]
  · change derivedMapInv X (derivedMap X (derivedMapInv X (x, y))) = derivedMapInv X (x, y)
    rw [derivedMap_comp_derivedMapInv_of_condTripleStar h x y]
    simp only [derivedMapInv_apply, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · have hinv : leftMulIdem y ∘ QuasiRack.leftMulInv (leftMulIdem y x) =
          leftMulIdem y ∘ QuasiRack.leftMulInv x := by
        have hL := leftMulIdem_comp_leftMul_eq y x
        have heq : (leftMulIdem y ∘ Shelf.leftMul (leftMulIdem y x)) =
            (leftMulIdem y ∘ Shelf.leftMul x) := hL.symm
        have hidem : Function.relIdem (leftMulIdem y) = leftMulIdem y :=
          ((Function.IsRelInv.of_idem (leftMulIdem_idem y)).comp_eq_relIdem).symm.trans
            (leftMulIdem_idem y)
        have hhas_y : Function.HasRelInv (leftMulIdem y) := ⟨_, .of_idem (leftMulIdem_idem y)⟩
        have h1 := (hhas_y.comp_of_comm_relIdem (hasRelInv_leftMul (leftMulIdem y x))
          (by rw [hidem]; exact leftMulIdem_comm_leftMul y _)
          (by rw [← leftMulIdem_eq_relIdem]; exact leftMulIdem_comm_idem _ y)).2.1
        have h2 := (hhas_y.comp_of_comm_relIdem (hasRelInv_leftMul x)
          (by rw [hidem]; exact leftMulIdem_comm_leftMul y x)
          (by rw [← leftMulIdem_eq_relIdem]; exact leftMulIdem_comm_idem x y)).2.1
        rw [heq] at h1
        have h3' := h1.symm.trans h2
        rw [(Function.IsRelInv.of_idem (leftMulIdem_idem y)).eq_relInv.symm,
          ← leftMulInv_eq_relInv, ← leftMulInv_eq_relInv,
          ← leftMulIdem_comm_inv y (leftMulIdem y x), ← leftMulIdem_comm_inv y x] at h3'
        exact h3'
      calc QuasiRack.leftMulInv (leftMulIdem y x) (leftMulIdem x y)
          = QuasiRack.leftMulInv (leftMulIdem y x) (leftMulIdem x (leftMulIdem y y)) := by
            rw [h3 y]
        _ = QuasiRack.leftMulInv (leftMulIdem y x) (leftMulIdem y (leftMulIdem x y)) := by
            rw [leftMulIdem_comm_apply x y y]
        _ = leftMulIdem y (QuasiRack.leftMulInv (leftMulIdem y x) (leftMulIdem x y)) :=
            (leftMulIdem_comm_inv_apply y (leftMulIdem y x) (leftMulIdem x y)).symm
        _ = leftMulIdem y (QuasiRack.leftMulInv x (leftMulIdem x y)) :=
            congrFun hinv (leftMulIdem x y)
        _ = leftMulIdem y (QuasiRack.leftMulInv x y) := by
            rw [leftMulInv_comp_idem_apply x y]
        _ = QuasiRack.leftMulInv x (leftMulIdem y y) := leftMulIdem_comm_inv_apply y x y
        _ = QuasiRack.leftMulInv x y := by rw [h3 y]
    · calc leftMulIdem (leftMulIdem x y) (leftMulIdem y x)
          = leftMulIdem (leftMulIdem x y) (leftMulIdem y (leftMulIdem x x)) := by rw [h3 x]
        _ = leftMulIdem (leftMulIdem x y) (leftMulIdem x (leftMulIdem y x)) := by
            rw [leftMulIdem_comm_apply y x x]
        _ = leftMulIdem y (leftMulIdem x (leftMulIdem y x)) :=
            congrFun (leftMulIdem_comp_idem_idem_apply x y) (leftMulIdem y x)
        _ = leftMulIdem y (leftMulIdem y (leftMulIdem x x)) := by
            rw [leftMulIdem_comm_apply x y x, leftMulIdem_comm_apply y x]
        _ = leftMulIdem y x := by rw [leftMulIdem_idem_apply, h3 x]

/-- Under ($\ast\ast\ast$), `derivedMapInv X` satisfies the set-theoretic YBE (proved via
`InvQuasiRack X` and `swapConj`, independent of Remark 2.2). -/
theorem isYBESolution_derivedMapInv_of_condTripleStar (h : CondTripleStar X) :
    IsYBESolution (derivedMapInv X) := by
  have hinv := isYBESolution_swapConj
    (isYBESolution_derivedMap_of_condTripleStar (X := InvQuasiRack X)
      (InvQuasiRack.condTripleStar h))
  rw [isYBESolution_iff_forall] at hinv ⊢
  intro x y z
  have hxyz := hinv ⟨x⟩ ⟨y⟩ ⟨z⟩
  have h1 := congrArg (fun t : InvQuasiRack X × InvQuasiRack X × InvQuasiRack X ↦
    (t.1.val, t.2.1.val, t.2.2.val)) hxyz
  simpa only [map12_apply, map23_apply, swapConj_apply, ybeLeft_derivedMap, ybeRight_derivedMap,
    Shelf.leftMul_apply, InvQuasiRack.act_val, InvQuasiRack.leftMulIdem_val,
    derivedMapInv_apply] using h1

/-- Under ($\ast\ast\ast$), `derivedMapInv X` is a quasi non-degenerate YBE solution. -/
theorem isQuasiNondegenerate_derivedMapInv_of_condTripleStar (h : CondTripleStar X) :
    IsQuasiNondegenerate (derivedMapInv X) := by
  have hybe := isYBESolution_derivedMapInv_of_condTripleStar h
  rw [isQuasiNondegenerate_iff, isQuasiLeftNondegenerate_iff, isQuasiRightNondegenerate_iff]
  refine ⟨⟨hybe, fun x ↦ ?_, fun x y ↦ ?_⟩, ⟨hybe, fun x ↦ ?_, fun x y ↦ ?_⟩⟩
  · change Function.HasRelInv (QuasiRack.leftMulInv x)
    exact ⟨Shelf.leftMul x, (isRelInv_leftMul x).symm⟩
  · change Function.relIdem (QuasiRack.leftMulInv x) ∘ QuasiRack.leftMulInv y =
      QuasiRack.leftMulInv y ∘ Function.relIdem (QuasiRack.leftMulInv x)
    rw [leftMulInv_eq_relInv, (hasRelInv_leftMul x).relIdem_relInv, ← leftMulIdem_eq_relIdem]
    exact leftMulIdem_comm_inv x y
  · change Function.HasRelInv (leftMulIdem x)
    exact ⟨leftMulIdem x, .of_idem (leftMulIdem_idem x)⟩
  · change Function.relIdem (leftMulIdem x) ∘ leftMulIdem y =
      leftMulIdem y ∘ Function.relIdem (leftMulIdem x)
    rw [leftMulIdem_eq_relIdem, (hasRelInv_leftMul x).relIdem_relIdem, ← leftMulIdem_eq_relIdem]
    exact leftMulIdem_comm_idem x y

/-- Theorem 2.22: under ($\ast\ast\ast$), `derivedMap X` is a quasi
bijective set-theoretic YBE solution. -/
theorem isQuasiBijective_derivedMap_of_condTripleStar (h : CondTripleStar X) :
    IsQuasiBijective (derivedMap X) :=
  (isQuasiBijective_iff _).mpr
    ⟨isYBESolution_derivedMap_of_condTripleStar h, derivedMapInv X,
      isYBESolution_derivedMapInv_of_condTripleStar h,
      isRelInv_derivedMap_of_condTripleStar h⟩

end QuasiBijective
end QuasiRack

namespace QuasiQuandle
variable {X : Type*} [QuasiQuandle X]

/-- Every quasi quandle satisfies condition ($\ast\ast\ast$). -/
theorem condTripleStar : QuasiRack.CondTripleStar X := by
  rw [QuasiRack.condTripleStar_iff]
  intro x
  calc QuasiRack.leftMulIdem x x
      = QuasiRack.leftMulIdem x (x ◃ x) := by rw [QuasiQuandle.fix]
    _ = x ◃ x := congrFun (QuasiRack.idem_comp_leftMul x) x
    _ = x := QuasiQuandle.fix x

/-- Corollary 2.25: the derived map of a quasi quandle is a quasi bijective YBE solution. -/
theorem isQuasiBijective_derivedMap : IsQuasiBijective (QuasiRack.derivedMap X) :=
  QuasiRack.isQuasiBijective_derivedMap_of_condTripleStar condTripleStar

/-- Corollary 2.25: the derived map of a quasi quandle is a quasi non-degenerate YBE solution. -/
theorem isQuasiNondegenerate_derivedMap : IsQuasiNondegenerate (QuasiRack.derivedMap X) :=
  QuasiRack.isQuasiNondegenerate_derivedMap_of_condTripleStar condTripleStar

end QuasiQuandle

/-! ### 3. Examples 2.26: Clifford Semigroup Derived Solutions -/

namespace CliffordConjQuasiQuandle
variable {X : Type*} [InverseSemigroup X]

/-- Explicit derived map $r_\triangleright(x, y) = ((x x^*) y, y^* x y)$ for the conjugation quasi
quandle on a Clifford semigroup (Example 2.26(1)). -/
theorem derivedMap_val (hC : Semigroup.IsCliffordSemigroup X)
    (x y : CliffordConjQuasiQuandle X) :
    let p := @QuasiRack.derivedMap _ (quasiQuandle hC).toQuasiRack (x, y)
    (p.1.val, p.2.val) = ((x.val * star x.val) * y.val, star y.val * x.val * y.val) := by
  let _ := quasiQuandle hC
  rw [QuasiRack.derivedMap_apply]
  exact Prod.ext (leftMulIdem_val hC x y) (act_val hC y x)

/-- Example 2.26(1): the derived map of `CliffordConjQuasiQuandle X` is quasi bijective and quasi
non-degenerate. -/
theorem isQuasiBijective_and_quasiNondegenerate_derivedMap
    (hC : Semigroup.IsCliffordSemigroup X) :
    let _ := quasiQuandle hC
    IsQuasiBijective (QuasiRack.derivedMap (CliffordConjQuasiQuandle X)) ∧
      IsQuasiNondegenerate (QuasiRack.derivedMap (CliffordConjQuasiQuandle X)) := by
  let _ := quasiQuandle hC
  exact ⟨QuasiQuandle.isQuasiBijective_derivedMap, QuasiQuandle.isQuasiNondegenerate_derivedMap⟩

/-- Example 2.26(1): `derivedMap` of `CliffordConjQuasiQuandle X` coincides with the braid solution
of `TrivialDualWeakBrace X`. -/
theorem derivedMap_eq_trivialDualWeakBrace (hC : Semigroup.IsCliffordSemigroup X) (x y : X) :
    let p := @QuasiRack.derivedMap _ (quasiQuandle hC).toQuasiRack (⟨x⟩, ⟨y⟩)
    let q := @WeakBrace.toBraidSolution _
      (TrivialDualWeakBrace.dualWeakBrace hC).toWeakBrace (⟨x⟩, ⟨y⟩)
    (p.1.val, p.2.val) = (q.1.val, q.2.val) := by
  let _ := quasiQuandle hC
  let _ := TrivialDualWeakBrace.dualWeakBrace hC
  dsimp only
  rw [derivedMap_val hC]
  have h1 : (WeakBrace.lambdaFun (⟨x⟩ : TrivialDualWeakBrace X) ⟨y⟩).val = (x * star x) * y := by
    rw [WeakBrace.lambdaFun_apply, TrivialDualWeakBrace.val_add, TrivialDualWeakBrace.val_neg,
      TrivialDualWeakBrace.val_mul, ← mul_assoc, ← hC.mul_star_eq_star_mul x]
  have h2 : (WeakBrace.rhoFun (⟨y⟩ : TrivialDualWeakBrace X) ⟨x⟩).val = star y * x * y := by
    rw [WeakBrace.rhoFun_apply, TrivialDualWeakBrace.val_mul,
      TrivialDualWeakBrace.val_mul, TrivialDualWeakBrace.val_star, h1, star_mul,
      InverseSemigroup.star_eq_self_of_mem_idempotents
        (InverseSemigroup.mul_star_self_mem_idempotents x)]
    change star y * (x * star x) * x * y = star y * x * y
    rw [mul_assoc (star y) (x * star x) x, InverseSemigroup.mul_star_mul_self]
  change ((x * star x) * y, star y * x * y) =
    ((WeakBrace.lambdaFun (⟨x⟩ : TrivialDualWeakBrace X) ⟨y⟩).val,
      (WeakBrace.rhoFun (⟨y⟩ : TrivialDualWeakBrace X) ⟨x⟩).val)
  exact Prod.ext h1.symm h2.symm

end CliffordConjQuasiQuandle

namespace CliffordDeformedQuasiRack
variable {X : Type*} [InverseSemigroup X]

/-- Explicit derived map $r_\triangleright(x, y) = ((x x^*) y e, y^* x y e)$ of
`CliffordDeformedQuasiRack X e` (Example 2.26(2)). -/
theorem derivedMap_val (hC : Semigroup.IsCliffordSemigroup X) {e : X} (he : IsIdempotentElem e)
    (x y : CliffordDeformedQuasiRack X e) :
    let p := @QuasiRack.derivedMap _ (quasiRack hC he) (x, y)
    (p.1.val, p.2.val) = ((x.val * star x.val) * y.val * e, star y.val * x.val * y.val * e) := by
  let _ := quasiRack hC he
  rw [QuasiRack.derivedMap_apply]
  exact Prod.ext (leftMulIdem_val hC he x y) (act_val hC he y x)

/-- Example 2.26(2): `derivedMap` of `CliffordDeformedQuasiRack X e` is quasi non-degenerate. -/
theorem isQuasiNondegenerate_derivedMap (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) :
    let _ := quasiRack hC he
    IsQuasiNondegenerate (QuasiRack.derivedMap (CliffordDeformedQuasiRack X e)) := by
  let _ := quasiRack hC he
  exact QuasiRack.isQuasiNondegenerate_derivedMap_of_condDoubleStar (condDoubleStar hC he)

private lemma mul_idem_right_comm' (hC : Semigroup.IsCliffordSemigroup X) {u : X}
    (hu : IsIdempotentElem u) (a b : X) : a * u * b = a * b * u := by
  rw [mul_assoc, hC u hu b, ← mul_assoc]

private lemma collect_e3 (hC : Semigroup.IsCliffordSemigroup X) {e : X} (he : IsIdempotentElem e)
    (P Q : X) : P * e * (Q * e) * e = P * Q * e := by
  rw [← mul_assoc, mul_idem_right_comm' hC he P Q, mul_assoc _ e e, he.eq, mul_assoc _ e e, he.eq]

private lemma collect_e4 (hC : Semigroup.IsCliffordSemigroup X) {e : X} (he : IsIdempotentElem e)
    (P Q R : X) : P * e * (Q * e) * (e * R) * e = P * Q * R * e := by
  have h1 : P * e * (Q * e) = P * Q * e := by
    rw [← mul_assoc, mul_idem_right_comm' hC he P Q, mul_assoc, he.eq]
  have h2 : P * Q * e * (e * R) = P * Q * R * e := by
    rw [← mul_assoc, mul_assoc (P * Q) e e, he.eq, mul_idem_right_comm' hC he (P * Q) R]
  rw [h1, h2, mul_assoc, he.eq]

private lemma collect_e4_left (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) (P Q R : X) : e * P * (Q * e) * (R * e) * e = P * Q * R * e := by
  rw [hC e he P]
  have h1 : P * e * (Q * e) = P * Q * e := by
    rw [← mul_assoc, mul_idem_right_comm' hC he P Q, mul_assoc, he.eq]
  have h2 : P * Q * e * (R * e) = P * Q * R * e := by
    rw [← mul_assoc, mul_idem_right_comm' hC he (P * Q) R, mul_assoc, he.eq]
  rw [h1, h2, mul_assoc, he.eq]

private lemma idem_norm_four (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) (a b : X) :
    (a * star a) * b * e * (star b * a * b * e) *
      (e * (star b * (a * star a))) * e = (b * star b) * a * e := by
  have hea : IsIdempotentElem (a * star a) := InverseSemigroup.mul_star_self_mem_idempotents a
  have heb : IsIdempotentElem (b * star b) := InverseSemigroup.mul_star_self_mem_idempotents b
  rw [collect_e4 hC he]
  congr 1
  calc (a * star a * b) * (star b * a * b) * (star b * (a * star a))
      = (a * star a) * ((b * star b) * (a * (b * star b)) * (a * star a)) := by
        simp only [mul_assoc]
    _ = (a * star a) * (((b * star b) * (b * star b)) * a * (a * star a)) := by
        rw [← hC _ heb a]; simp only [mul_assoc]
    _ = (b * star b) * ((a * star a) * (a * star a) * a) := by
        rw [heb.eq, mul_assoc (b * star b) a (a * star a), ← hC _ hea a,
          ← mul_assoc (a * star a) (b * star b), hC _ hea (b * star b)]
        simp only [mul_assoc]
    _ = b * star b * a := by rw [hea.eq, InverseSemigroup.mul_star_mul_self]

private lemma idem_comp_idem_norm (hC : Semigroup.IsCliffordSemigroup X) (e a b : X) :
    (a * star a) * (b * star b) * ((a * star a) * b) * e = (a * star a) * b * e := by
  have hea : IsIdempotentElem (a * star a) := InverseSemigroup.mul_star_self_mem_idempotents a
  have heb : IsIdempotentElem (b * star b) := InverseSemigroup.mul_star_self_mem_idempotents b
  calc (a * star a) * (b * star b) * ((a * star a) * b) * e
      = (a * star a) * (a * star a) * ((b * star b) * b) * e := by
        rw [mul_assoc (a * star a) (b * star b) (a * star a * b),
          ← mul_assoc (b * star b) (a * star a) b, hC _ heb (a * star a)]
        simp only [mul_assoc]
    _ = (a * star a) * b * e := by rw [hea.eq, InverseSemigroup.mul_star_mul_self]

private lemma conj_back_norm (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) (a b : X) :
    star (a * star a * b * e) * (b * star b * a * e) * (a * star a * b * e) * e =
      star b * a * b * e := by
  have hea : IsIdempotentElem (a * star a) := InverseSemigroup.mul_star_self_mem_idempotents a
  have heb : IsIdempotentElem (b * star b) := InverseSemigroup.mul_star_self_mem_idempotents b
  have hse : star e = e := InverseSemigroup.star_eq_self_of_mem_idempotents he
  have hsx : star (a * star a) = a * star a := InverseSemigroup.star_eq_self_of_mem_idempotents hea
  rw [star_mul, star_mul, hse, hsx, collect_e4_left hC he]
  calc star b * (a * star a) * (b * star b * a) * (a * star a * b) * e
      = (star b * (a * star a) * (b * star b)) * (a * (a * star a)) * b * e := by
        simp only [mul_assoc]
    _ = (star b * (b * star b)) * ((a * star a) * ((a * star a) * a)) * b * e := by
        rw [mul_assoc (star b) (a * star a) (b * star b), hC _ hea (b * star b),
          ← hC _ hea a]; simp only [mul_assoc]
    _ = star b * a * b * e := by
        rw [← mul_assoc (star b) b (star b), InverseSemigroup.star_mul_self_mul_star,
          ← mul_assoc (a * star a) (a * star a) a, hea.eq, InverseSemigroup.mul_star_mul_self]

private lemma idem_norm_four_inv (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) (a b : X) :
    e * (star a * (b * star b)) * (a * b * star a * e) * (b * star b * a * e) * e =
      (a * star a) * b * e := by
  have hea : IsIdempotentElem (a * star a) := InverseSemigroup.mul_star_self_mem_idempotents a
  have heb : IsIdempotentElem (b * star b) := InverseSemigroup.mul_star_self_mem_idempotents b
  rw [collect_e4_left hC he]
  congr 1
  calc star a * (b * star b) * (a * b * star a) * (b * star b * a)
      = (b * star b) * (star a * a) * (b * (star a * ((b * star b) * a))) := by
        rw [← hC _ heb (star a)]; simp only [mul_assoc]
    _ = ((b * star b) * (a * star a)) * (b * (b * star b)) * (a * star a) := by
        rw [← mul_assoc (star a) (b * star b) a, ← hC _ heb (star a),
          mul_assoc (b * star b) (star a) a, ← hC.mul_star_eq_star_mul a]
        simp only [mul_assoc]
    _ = (a * star a) * ((b * star b) * b) * (a * star a) := by
        rw [← hC _ heb b, hC _ heb (a * star a),
          mul_assoc (a * star a) (b * star b) ((b * star b) * b),
          ← mul_assoc (b * star b) (b * star b) b, heb.eq]
    _ = a * star a * b := by
        rw [InverseSemigroup.mul_star_mul_self, mul_assoc (a * star a) b (a * star a),
          ← hC _ hea b, ← mul_assoc (a * star a) (a * star a) b, hea.eq]

/-- Example 2.26(2): `derivedMapInv` is the commuting relative inverse of `derivedMap` on
`CliffordDeformedQuasiRack X e`. -/
theorem isRelInv_derivedMap (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) :
    let _ := quasiRack hC he
    Function.IsRelInv (QuasiRack.derivedMap (CliffordDeformedQuasiRack X e))
      (QuasiRack.derivedMapInv (CliffordDeformedQuasiRack X e)) := by
  let _ := quasiRack hC he
  have hse : star e = e := InverseSemigroup.star_eq_self_of_mem_idempotents he
  have hcomp_eq : ∀ x y : CliffordDeformedQuasiRack X e,
      QuasiRack.derivedMapInv (CliffordDeformedQuasiRack X e)
        (QuasiRack.derivedMap (CliffordDeformedQuasiRack X e) (x, y)) =
        (⟨(y.val * star y.val) * x.val * e⟩, ⟨(x.val * star x.val) * y.val * e⟩) ∧
      QuasiRack.derivedMap (CliffordDeformedQuasiRack X e)
        (QuasiRack.derivedMapInv (CliffordDeformedQuasiRack X e) (x, y)) =
        (⟨(y.val * star y.val) * x.val * e⟩, ⟨(x.val * star x.val) * y.val * e⟩) := by
    intro x y
    have hex : IsIdempotentElem (x.val * star x.val) :=
      InverseSemigroup.mul_star_self_mem_idempotents x.val
    have hey : IsIdempotentElem (y.val * star y.val) :=
      InverseSemigroup.mul_star_self_mem_idempotents y.val
    have hsx : star (x.val * star x.val) = x.val * star x.val :=
      InverseSemigroup.star_eq_self_of_mem_idempotents hex
    have hsy : star (y.val * star y.val) = y.val * star y.val :=
      InverseSemigroup.star_eq_self_of_mem_idempotents hey
    refine ⟨Prod.ext (CliffordDeformedQuasiRack.ext ?_) (CliffordDeformedQuasiRack.ext ?_),
      Prod.ext (CliffordDeformedQuasiRack.ext ?_) (CliffordDeformedQuasiRack.ext ?_)⟩
    · simp only [QuasiRack.derivedMap_apply, QuasiRack.derivedMapInv_apply,
        leftMulInv_val hC he, leftMulIdem_val hC he, act_val hC he]
      rw [star_mul, star_mul, hse, hsx]
      exact idem_norm_four hC he x.val y.val
    · simp only [QuasiRack.derivedMap_apply, QuasiRack.derivedMapInv_apply,
        leftMulIdem_val hC he, act_val hC he]
      rw [hC.mul_star_mul, hC.mul_star_mul, hC.mul_star_mul, star_star, hse,
        ← hC.mul_star_eq_star_mul y.val, he.eq,
        mul_assoc (y.val * star y.val) (x.val * star x.val) (y.val * star y.val),
        hC _ hex (y.val * star y.val), ← mul_assoc (y.val * star y.val) (y.val * star y.val),
        hey.eq, collect_e3 hC he, hC _ hey (x.val * star x.val)]
      exact idem_comp_idem_norm hC e x.val y.val
    · simp only [QuasiRack.derivedMap_apply, QuasiRack.derivedMapInv_apply,
        leftMulInv_val hC he, leftMulIdem_val hC he]
      rw [hC.mul_star_mul, hC.mul_star_mul, hC.mul_star_mul, star_star, hse,
        ← hC.mul_star_eq_star_mul x.val, he.eq,
        mul_assoc (x.val * star x.val) (y.val * star y.val) (x.val * star x.val),
        hC _ hey (x.val * star x.val), ← mul_assoc (x.val * star x.val) (x.val * star x.val),
        hex.eq, collect_e3 hC he, hC _ hex (y.val * star y.val)]
      exact idem_comp_idem_norm hC e y.val x.val
    · simp only [QuasiRack.derivedMap_apply, QuasiRack.derivedMapInv_apply,
        leftMulInv_val hC he, leftMulIdem_val hC he, act_val hC he]
      rw [star_mul, star_mul, hse, hsy]
      exact idem_norm_four_inv hC he x.val y.val
  refine ⟨funext fun ⟨x, y⟩ ↦ ?_, funext fun ⟨x, y⟩ ↦ ?_,
    funext fun ⟨x, y⟩ ↦ (hcomp_eq x y).2.trans (hcomp_eq x y).1.symm⟩
  · change QuasiRack.derivedMap _ (QuasiRack.derivedMapInv _ (QuasiRack.derivedMap _ (x, y))) =
      QuasiRack.derivedMap _ (x, y)
    rw [(hcomp_eq x y).1]
    have hey : IsIdempotentElem (y.val * star y.val) :=
      InverseSemigroup.mul_star_self_mem_idempotents y.val
    have hsy : star (y.val * star y.val) = y.val * star y.val :=
      InverseSemigroup.star_eq_self_of_mem_idempotents hey
    refine Prod.ext (CliffordDeformedQuasiRack.ext ?_) (CliffordDeformedQuasiRack.ext ?_)
    · simp only [QuasiRack.derivedMap_apply, leftMulIdem_val hC he]
      rw [hC.mul_star_mul, hC.mul_star_mul, hse, hsy, hey.eq, he.eq, collect_e3 hC he,
        hC _ hey (x.val * star x.val)]
      exact idem_comp_idem_norm hC e x.val y.val
    · simp only [QuasiRack.derivedMap_apply, act_val hC he]
      exact conj_back_norm hC he x.val y.val
  · change QuasiRack.derivedMapInv _ (QuasiRack.derivedMap _ (QuasiRack.derivedMapInv _ (x, y))) =
      QuasiRack.derivedMapInv _ (x, y)
    rw [(hcomp_eq x y).2]
    have hex : IsIdempotentElem (x.val * star x.val) :=
      InverseSemigroup.mul_star_self_mem_idempotents x.val
    have hey : IsIdempotentElem (y.val * star y.val) :=
      InverseSemigroup.mul_star_self_mem_idempotents y.val
    have hsx : star (x.val * star x.val) = x.val * star x.val :=
      InverseSemigroup.star_eq_self_of_mem_idempotents hex
    have hsy : star (y.val * star y.val) = y.val * star y.val :=
      InverseSemigroup.star_eq_self_of_mem_idempotents hey
    refine Prod.ext (CliffordDeformedQuasiRack.ext ?_) (CliffordDeformedQuasiRack.ext ?_)
    · simp only [QuasiRack.derivedMapInv_apply, leftMulInv_val hC he]
      rw [star_mul, star_mul, hse, hsy, collect_e4 hC he]
      calc y.val * star y.val * x.val * (x.val * star x.val * y.val) *
              (star x.val * (y.val * star y.val)) * e
          = (y.val * star y.val) * (x.val * (x.val * star x.val)) *
              (y.val * (star x.val * (y.val * star y.val))) * e := by simp only [mul_assoc]
        _ = (y.val * star y.val) * (x.val * (y.val * (y.val * star y.val))) * star x.val * e := by
            rw [← hC _ hex x.val, InverseSemigroup.mul_star_mul_self, ← hC _ hey (star x.val)]
            simp only [mul_assoc]
        _ = x.val * y.val * star x.val * e := by
            rw [← hC _ hey y.val, ← mul_assoc x.val (y.val * star y.val) y.val,
              ← hC _ hey x.val, ← mul_assoc (y.val * star y.val) ((y.val * star y.val) * x.val),
              ← mul_assoc (y.val * star y.val) (y.val * star y.val) x.val, hey.eq,
              hC _ hey x.val, mul_assoc x.val (y.val * star y.val) y.val,
              InverseSemigroup.mul_star_mul_self]
    · simp only [QuasiRack.derivedMapInv_apply, leftMulIdem_val hC he]
      rw [hC.mul_star_mul, hC.mul_star_mul, hse, hsx, hex.eq, he.eq, collect_e3 hC he,
        hC _ hex (y.val * star y.val)]
      exact idem_comp_idem_norm hC e y.val x.val

/-- Example 2.26(2): `derivedMap` of `CliffordDeformedQuasiRack X e` is quasi bijective. -/
theorem isQuasiBijective_derivedMap (hC : Semigroup.IsCliffordSemigroup X) {e : X}
    (he : IsIdempotentElem e) :
    let _ := quasiRack hC he
    IsQuasiBijective (QuasiRack.derivedMap (CliffordDeformedQuasiRack X e)) := by
  let _ := quasiRack hC he
  have hinv_ds : QuasiRack.CondDoubleStar (InvQuasiRack (CliffordDeformedQuasiRack X e)) := by
    rw [QuasiRack.condDoubleStar_iff]
    intro x y; apply InvQuasiRack.ext; apply CliffordDeformedQuasiRack.ext
    rw [InvQuasiRack.act_val, InvQuasiRack.act_val, InvQuasiRack.leftMulIdem_val,
      leftMulInv_val hC he, leftMulInv_val hC he, leftMulIdem_val hC he]
    have hex : IsIdempotentElem (x.val.val * star x.val.val) :=
      InverseSemigroup.mul_star_self_mem_idempotents x.val.val
    have hse : star e = e := InverseSemigroup.star_eq_self_of_mem_idempotents he
    have hsx : star (x.val.val * star x.val.val) = x.val.val * star x.val.val :=
      InverseSemigroup.star_eq_self_of_mem_idempotents hex
    rw [star_mul, star_mul, hse, hsx, hC e he (star y.val.val * (x.val.val * star x.val.val)),
      mul_idem_right_comm' hC he (x.val.val * star x.val.val * y.val.val) x.val.val,
      collect_e3 hC he]
    symm
    calc x.val.val * star x.val.val * y.val.val * x.val.val *
            (star y.val.val * (x.val.val * star x.val.val)) * e
        = (x.val.val * star x.val.val * y.val.val) *
            ((x.val.val * (x.val.val * star x.val.val)) * star y.val.val) * e := by
          rw [← hC _ hex (star y.val.val)]; simp only [mul_assoc]
      _ = y.val.val * x.val.val * star y.val.val * e := by
          rw [← hC _ hex x.val.val, InverseSemigroup.mul_star_mul_self, hC _ hex y.val.val,
            mul_assoc y.val.val (x.val.val * star x.val.val) (x.val.val * star y.val.val),
            ← mul_assoc (x.val.val * star x.val.val) x.val.val (star y.val.val),
            InverseSemigroup.mul_star_mul_self]; simp only [mul_assoc]
  have hybe_inv : IsYBESolution (QuasiRack.derivedMapInv (CliffordDeformedQuasiRack X e)) := by
    have hinv := isYBESolution_swapConj
      (QuasiRack.isYBESolution_derivedMap_of_condDoubleStar hinv_ds)
    rw [isYBESolution_iff_forall] at hinv ⊢
    intro x y z
    have h1 := congrArg (fun t : InvQuasiRack (CliffordDeformedQuasiRack X e) ×
        InvQuasiRack (CliffordDeformedQuasiRack X e) ×
        InvQuasiRack (CliffordDeformedQuasiRack X e) ↦ (t.1.val, t.2.1.val, t.2.2.val))
      (hinv ⟨x⟩ ⟨y⟩ ⟨z⟩)
    simpa only [map12_apply, map23_apply, swapConj_apply, QuasiRack.ybeLeft_derivedMap,
      QuasiRack.ybeRight_derivedMap, Shelf.leftMul_apply, InvQuasiRack.act_val,
      InvQuasiRack.leftMulIdem_val, QuasiRack.derivedMapInv_apply] using h1
  exact (isQuasiBijective_iff _).mpr
    ⟨QuasiRack.isYBESolution_derivedMap_of_condDoubleStar (condDoubleStar hC he),
      QuasiRack.derivedMapInv (CliffordDeformedQuasiRack X e), hybe_inv,
      isRelInv_derivedMap hC he⟩

end CliffordDeformedQuasiRack

/-- Example 2.26(2): condition ($\ast\ast\ast$) is not necessary for `QuasiRack.derivedMap` to be
quasi bijective. -/
theorem exists_quasiBijective_derivedMap_not_condTripleStar :
    ∃ (X : Type) (_ : QuasiRack X),
      IsQuasiBijective (QuasiRack.derivedMap X) ∧
      IsQuasiNondegenerate (QuasiRack.derivedMap X) ∧
      ¬ QuasiRack.CondTripleStar X :=
  let hC := isCliffordSemigroup_infSemigroup Bool
  let he := Semigroup.InfSemigroup.isIdempotentElem (⟨false⟩ : Semigroup.InfSemigroup Bool)
  ⟨CliffordDeformedQuasiRack (Semigroup.InfSemigroup Bool) ⟨false⟩,
    CliffordDeformedQuasiRack.quasiRack hC he,
    CliffordDeformedQuasiRack.isQuasiBijective_derivedMap hC he,
    CliffordDeformedQuasiRack.isQuasiNondegenerate_derivedMap hC he,
    not_condTripleStar_deformed_infSemigroup_bool⟩

namespace CliffordCoreQuasiQuandle
variable {X : Type*} [InverseSemigroup X]

/-- Explicit derived map $r_\triangleright(x, y) = ((x x^*) y, y x^* y)$ of
`CliffordCoreQuasiQuandle X` (Example 2.26(3)). -/
theorem derivedMap_val (hC : Semigroup.IsCliffordSemigroup X)
    (x y : CliffordCoreQuasiQuandle X) :
    let p := @QuasiRack.derivedMap _ (quasiQuandle hC).toQuasiRack (x, y)
    (p.1.val, p.2.val) = ((x.val * star x.val) * y.val, y.val * star x.val * y.val) := by
  let _ := quasiQuandle hC
  rw [QuasiRack.derivedMap_apply]
  exact Prod.ext (leftMulIdem_val hC x y) (act_val hC y x)

/-- Example 2.26(3): the derived map of `CliffordCoreQuasiQuandle X` is quasi bijective and quasi
non-degenerate. -/
theorem isQuasiBijective_and_quasiNondegenerate_derivedMap
    (hC : Semigroup.IsCliffordSemigroup X) :
    let _ := quasiQuandle hC
    IsQuasiBijective (QuasiRack.derivedMap (CliffordCoreQuasiQuandle X)) ∧
      IsQuasiNondegenerate (QuasiRack.derivedMap (CliffordCoreQuasiQuandle X)) := by
  let _ := quasiQuandle hC
  exact ⟨QuasiQuandle.isQuasiBijective_derivedMap, QuasiQuandle.isQuasiNondegenerate_derivedMap⟩

end CliffordCoreQuasiQuandle

/-! ### 4. Question 2.27 and Table 1 ($n = 2$ Enumeration) -/

/-- Question 2.27: is every quasi non-degenerate set-theoretic YBE solution $(X, r)$ also quasi
bijective? -/
def QuasiNondegenerateImpliesQuasiBijective.{u} : Prop :=
  ∀ (X : Type u) (r : X × X → X × X), IsQuasiNondegenerate r → IsQuasiBijective r

lemma quasiNondegenerateImpliesQuasiBijective_def.{u} :
    QuasiNondegenerateImpliesQuasiBijective.{u} =
      ∀ (X : Type u) (r : X × X → X × X), IsQuasiNondegenerate r → IsQuasiBijective r := by rfl

@[simp, grind =] lemma quasiNondegenerateImpliesQuasiBijective_iff.{u} :
    QuasiNondegenerateImpliesQuasiBijective.{u} ↔
      ∀ (X : Type u) (r : X × X → X × X), IsQuasiNondegenerate r → IsQuasiBijective r := by rfl

section Table1Size2

/-- Binary operation on `Bool` encoded by a 4-bit table `code : Fin 16`. -/
def boolOp (code : Fin 16) (x y : Bool) : Bool :=
  (code.val >>> ((if x then 2 else 0) + (if y then 1 else 0))) % 2 == 1

/-- Conjugate of `boolOp code` under the unique nontrivial permutation `Bool.not` of `Bool`. -/
def boolFlipOp (code : Fin 16) : Fin 16 :=
  let b (x y : Bool) : Nat := if !boolOp code (!x) (!y) then 1 else 0
  ⟨(b false false + 2 * b false true + 4 * b true false + 8 * b true true) % 16,
    Nat.mod_lt _ (by decide)⟩

/-- Canonical isomorphism-class representative predicate on `Fin 16` (`code ≤ flip code`). -/
def isCanonCode (code : Fin 16) : Bool := code.val ≤ (boolFlipOp code).val

private def allBool (p : Bool → Bool) : Bool := p false && p true

/-- Boolean decision test for left self-distributivity of `boolOp code`. -/
def isShelfCode (code : Fin 16) : Bool :=
  let op := boolOp code
  allBool fun x ↦ allBool fun y ↦ allBool fun z ↦ op x (op y z) == op (op x y) (op x z)

/-- Boolean decision test for `Rack` on `boolOp code`. -/
def isRackCode (code : Fin 16) : Bool :=
  isShelfCode code && allBool fun x ↦ boolOp code x false != boolOp code x true

/-- Boolean decision test for `QuasiRack` on `boolOp code`. -/
def isQuasiRackCode (code : Fin 16) : Bool :=
  isShelfCode code &&
    allBool fun x ↦ allBool fun y ↦ allBool fun z ↦
      let op := boolOp code
      op x (op x (op y z)) == op y (op x (op x z))

/-- Boolean decision test for `IsYBESolution (QuasiRack.derivedMap)` on `boolOp code`. -/
def isDerivedSolCode (code : Fin 16) : Bool :=
  isQuasiRackCode code &&
    let op := boolOp code
    let r (p : Bool × Bool) : Bool × Bool := (op p.1 (op p.1 p.2), op p.2 p.1)
    let r12 (t : Bool × Bool × Bool) := let p := r (t.1, t.2.1); (p.1, p.2, t.2.2)
    let r23 (t : Bool × Bool × Bool) := let p := r (t.2.1, t.2.2); (t.1, p.1, p.2)
    allBool fun x ↦ allBool fun y ↦ allBool fun z ↦
      r12 (r23 (r12 (x, y, z))) == r23 (r12 (r23 (x, y, z)))

/-- Boolean decision test for `QuasiRack.CondStar` on `boolOp code`. -/
def isCondStarCode (code : Fin 16) : Bool :=
  isQuasiRackCode code &&
    let op := boolOp code
    allBool fun x ↦ allBool fun y ↦ allBool fun z ↦
      op (op x y) (op (op x y) z) == op x (op x (op y (op y z)))

/-- Boolean decision test for `QuasiRack.CondDoubleStar` on `boolOp code`. -/
def isCondDoubleStarCode (code : Fin 16) : Bool :=
  isQuasiRackCode code &&
    let op := boolOp code
    allBool fun x ↦ allBool fun y ↦ op y x == op (op x (op x y)) x

/-- Boolean decision test for `QuasiRack.CondTripleStar` on `boolOp code`. -/
def isCondTripleStarCode (code : Fin 16) : Bool :=
  isQuasiRackCode code &&
    let op := boolOp code
    allBool fun x ↦ op x (op x x) == x

private def countCanon (p : Fin 16 → Bool) : Nat :=
  (List.finRange 16).countP fun c ↦ isCanonCode c && p c

private lemma bool_isRelInv_self (f : Bool → Bool) : Function.IsRelInv f f := by
  have h : ∀ x : Bool, f (f (f x)) = f x := by
    cases h0 : f false <;> cases h1 : f true <;> intro x <;> cases x <;> simp [h0, h1]
  exact ⟨funext h, funext h, rfl⟩

/-- Every `Bool → Bool → Bool` operation equals `boolOp c` for a unique `c : Fin 16`. -/
theorem existsUnique_boolOp (op : Bool → Bool → Bool) :
    ∃! c : Fin 16, boolOp c = op := by
  let b (x y : Bool) : Nat := if op x y then 1 else 0
  refine ⟨⟨(b false false + 2 * b false true + 4 * b true false + 8 * b true true) % 16,
      Nat.mod_lt _ (by decide)⟩, ?_, ?_⟩
  · funext x y
    cases h00 : op false false <;> cases h01 : op false true <;>
      cases h10 : op true false <;> cases h11 : op true true <;>
      cases x <;> cases y <;> simp [boolOp, b, h00, h01, h10, h11]
  · intro c hc
    have h00 : op false false = boolOp c false false := (congrFun (congrFun hc false) false).symm
    have h01 : op false true = boolOp c false true := (congrFun (congrFun hc false) true).symm
    have h10 : op true false = boolOp c true false := (congrFun (congrFun hc true) false).symm
    have h11 : op true true = boolOp c true true := (congrFun (congrFun hc true) true).symm
    apply Fin.ext
    dsimp only [b]
    rw [h00, h01, h10, h11]
    clear b op hc h00 h01 h10 h11
    revert c; decide

/-- Two `Bool` operations `boolOp c₁` and `boolOp c₂` are isomorphic via a bijection `Bool ≃ Bool`
iff `c₁ = c₂` or `c₁ = boolFlipOp c₂`. -/
theorem boolOp_iso_iff (c₁ c₂ : Fin 16) :
    (∃ e : Bool ≃ Bool, ∀ x y : Bool, e (boolOp c₁ x y) = boolOp c₂ (e x) (e y)) ↔
      c₁ = c₂ ∨ c₁ = boolFlipOp c₂ := by
  constructor
  · rintro ⟨e, he⟩
    by_cases h0 : e false = false
    · have h1 : e true = true := by
        cases ht : e true
        · exact absurd (e.injective (ht.trans h0.symm)) (by decide)
        · rfl
      have hid : ∀ x : Bool, e x = x := fun x ↦ by cases x <;> assumption
      left
      have h : ∀ x y : Bool, boolOp c₁ x y = boolOp c₂ x y := fun x y ↦ by
        simpa only [hid] using he x y
      clear e he h0 h1 hid
      revert c₁ c₂ h; decide
    · have h0' : e false = true := by cases h : e false <;> simp_all
      have h1 : e true = false := by
        cases ht : e true
        · rfl
        · exact absurd (e.injective (ht.trans h0'.symm)) (by decide)
      have hnot : ∀ x : Bool, e x = !x := fun x ↦ by cases x <;> simp [h0', h1]
      right
      have h : ∀ x y : Bool, boolOp c₁ x y = !boolOp c₂ (!x) (!y) := fun x y ↦ by
        have hxy := he x y; rw [hnot, hnot, hnot] at hxy
        simpa using congrArg Bool.not hxy
      clear e he h0 h0' h1 hnot
      revert c₁ c₂ h; decide
  · rintro (rfl | rfl)
    · exact ⟨Equiv.refl Bool, fun _ _ ↦ rfl⟩
    · refine ⟨⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩, fun x y ↦ ?_⟩
      change (!(boolOp (boolFlipOp c₂) x y)) = boolOp c₂ (!x) (!y)
      revert c₂ x y; decide

/-- Soundness of the Table 1 ($n = 2$) Boolean classifiers against the actual `Rack`, `QuasiRack`,
`IsYBESolution`, `CondStar`, `CondDoubleStar`, and `CondTripleStar` predicates on `Bool`. -/
theorem table1_size2_classifiers_sound (c : Fin 16) :
    (isRackCode c = true ↔ ∃ inst : Rack Bool, inst.act = boolOp c) ∧
    (isQuasiRackCode c = true ↔ ∃ inst : QuasiRack Bool, inst.act = boolOp c) ∧
    (isDerivedSolCode c = true ↔
      ∃ inst : QuasiRack Bool, inst.act = boolOp c ∧
        IsYBESolution (@QuasiRack.derivedMap Bool inst)) ∧
    (isCondStarCode c = true ↔
      ∃ inst : QuasiRack Bool, inst.act = boolOp c ∧ @QuasiRack.CondStar Bool inst) ∧
    (isCondDoubleStarCode c = true ↔
      ∃ inst : QuasiRack Bool, inst.act = boolOp c ∧ @QuasiRack.CondDoubleStar Bool inst) ∧
    (isCondTripleStarCode c = true ↔
      ∃ inst : QuasiRack Bool, inst.act = boolOp c ∧ @QuasiRack.CondTripleStar Bool inst) := by
  have hQR : isQuasiRackCode c = true ↔ ∃ inst : QuasiRack Bool, inst.act = boolOp c := by
    constructor
    · intro h
      have hsd : ∀ x y z : Bool,
          boolOp c x (boolOp c y z) = boolOp c (boolOp c x y) (boolOp c x z) := by
        revert c h; decide
      have hcm : ∀ x y z : Bool,
          boolOp c x (boolOp c x (boolOp c y z)) = boolOp c y (boolOp c x (boolOp c x z)) := by
        revert c h; decide
      refine ⟨{ act := boolOp c
                self_distrib := fun {x y z} ↦ hsd x y z
                leftMulInv := boolOp c
                isRelInv_leftMul := fun x ↦ bool_isRelInv_self (boolOp c x)
                leftMulIdem_comm := fun x y ↦ funext fun z ↦ hcm x y z }, rfl⟩
    · rintro ⟨inst, hact⟩
      have hinv : ∀ x : Bool, inst.leftMulInv x = boolOp c x := fun x ↦
        (inst.isRelInv_leftMul x).unique (by
          change Function.IsRelInv (inst.act x) (boolOp c x)
          rw [hact]; exact bool_isRelInv_self _)
      have hsd : ∀ x y z : Bool,
          boolOp c x (boolOp c y z) = boolOp c (boolOp c x y) (boolOp c x z) := by
        intro x y z; rw [← hact]; exact inst.self_distrib
      have hcm : ∀ x y z : Bool,
          boolOp c x (boolOp c x (boolOp c y z)) = boolOp c y (boolOp c x (boolOp c x z)) := by
        intro x y z
        have h := congrFun (inst.leftMulIdem_comm x y) z
        simp only [Function.comp_apply, Shelf.leftMul_apply, hinv] at h
        change inst.act x (boolOp c x (inst.act y z)) = inst.act y (inst.act x (boolOp c x z)) at h
        rwa [hact] at h
      clear inst hact hinv
      revert c hsd hcm; decide
  have hQR_inv : ∀ (inst : QuasiRack Bool), inst.act = boolOp c →
      ∀ x y : Bool, @QuasiRack.leftMulIdem Bool inst x y = boolOp c x (boolOp c x y) := by
    intro inst hact x y
    have hinv : inst.leftMulInv x = boolOp c x := (inst.isRelInv_leftMul x).unique (by
      change Function.IsRelInv (inst.act x) (boolOp c x); rw [hact]; exact bool_isRelInv_self _)
    rw [QuasiRack.leftMulIdem_apply, hinv]; change inst.act x (boolOp c x y) = _; rw [hact]
  refine ⟨?_, hQR, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      have hsd : ∀ x y z : Bool,
          boolOp c x (boolOp c y z) = boolOp c (boolOp c x y) (boolOp c x z) := by
        clear hQR hQR_inv; revert c h; decide
      have hbi : ∀ x y : Bool, boolOp c x (boolOp c x y) = y := by
        clear hQR hQR_inv; revert c h; decide
      exact ⟨{ act := boolOp c
               self_distrib := fun {x y z} ↦ hsd x y z
               invAct := boolOp c
               left_inv := hbi
               right_inv := hbi }, rfl⟩
    · rintro ⟨inst, hact⟩
      have hsd : ∀ x y z : Bool,
          boolOp c x (boolOp c y z) = boolOp c (boolOp c x y) (boolOp c x z) := by
        intro x y z; rw [← hact]; exact inst.self_distrib
      have hne : ∀ x : Bool, boolOp c x false ≠ boolOp c x true := fun x heq ↦ by
        have h1 : inst.act x false = inst.act x true := by rwa [hact]
        have h2 := congrArg (inst.invAct x) h1
        rw [inst.left_inv, inst.left_inv] at h2; exact Bool.false_ne_true h2
      clear inst hact hQR hQR_inv
      revert c hsd hne; decide
  · constructor
    · intro h
      have hq : isQuasiRackCode c = true := by clear hQR hQR_inv; revert c h; decide
      obtain ⟨inst, hact⟩ := hQR.mp hq
      refine ⟨inst, hact, (isYBESolution_iff_forall _).mpr fun x y z ↦ ?_⟩
      simp only [map12_apply, map23_apply, QuasiRack.derivedMap_apply, hQR_inv inst hact]
      have hybe : ∀ a b d : Bool,
          let op := boolOp c
          let r (p : Bool × Bool) : Bool × Bool := (op p.1 (op p.1 p.2), op p.2 p.1)
          let r12 (t : Bool × Bool × Bool) := let p := r (t.1, t.2.1); (p.1, p.2, t.2.2)
          let r23 (t : Bool × Bool × Bool) := let p := r (t.2.1, t.2.2); (t.1, p.1, p.2)
          r12 (r23 (r12 (a, b, d))) = r23 (r12 (r23 (a, b, d))) := by
        clear inst hact hq hQR hQR_inv x y z; revert c h; decide
      have hval := hybe x y z
      have hact' : ∀ u v : Bool, @Shelf.act Bool inst.toShelf u v = boolOp c u v :=
        fun u v ↦ congrFun (congrFun hact u) v
      simpa only [hact'] using hval
    · rintro ⟨inst, hact, hybe⟩
      have hq : isQuasiRackCode c = true := hQR.mpr ⟨inst, hact⟩
      have hact' : ∀ u v : Bool, @Shelf.act Bool inst.toShelf u v = boolOp c u v :=
        fun u v ↦ congrFun (congrFun hact u) v
      have hy : ∀ x y z : Bool,
          let op := boolOp c
          let r (p : Bool × Bool) : Bool × Bool := (op p.1 (op p.1 p.2), op p.2 p.1)
          let r12 (t : Bool × Bool × Bool) := let p := r (t.1, t.2.1); (p.1, p.2, t.2.2)
          let r23 (t : Bool × Bool × Bool) := let p := r (t.2.1, t.2.2); (t.1, p.1, p.2)
          r12 (r23 (r12 (x, y, z))) = r23 (r12 (r23 (x, y, z))) := fun x y z ↦ by
        have h := (isYBESolution_iff_forall _).mp hybe x y z
        simp only [map12_apply, map23_apply, QuasiRack.derivedMap_apply, hQR_inv inst hact] at h
        simpa only [hact'] using h
      clear inst hact hact' hybe hQR hQR_inv
      revert c hq hy; decide
  · constructor
    · intro h
      have hq : isQuasiRackCode c = true := by clear hQR hQR_inv; revert c h; decide
      obtain ⟨inst, hact⟩ := hQR.mp hq
      refine ⟨inst, hact, (@QuasiRack.condStar_iff Bool inst).mpr fun x y ↦ funext fun z ↦ ?_⟩
      simp only [Function.comp_apply, hQR_inv inst hact]
      have hs : ∀ a b d : Bool, boolOp c (boolOp c a b) (boolOp c (boolOp c a b) d) =
          boolOp c a (boolOp c a (boolOp c b (boolOp c b d))) := by
        clear inst hact hq hQR hQR_inv x y z; revert c h; decide
      change boolOp c (inst.act x y) (boolOp c (inst.act x y) z) = _
      rw [hact]; exact hs x y z
    · rintro ⟨inst, hact, hs⟩
      have hq : isQuasiRackCode c = true := hQR.mpr ⟨inst, hact⟩
      have hs' : ∀ x y z : Bool, boolOp c (boolOp c x y) (boolOp c (boolOp c x y) z) =
          boolOp c x (boolOp c x (boolOp c y (boolOp c y z))) := fun x y z ↦ by
        have h := congrFun ((@QuasiRack.condStar_iff Bool inst).mp hs x y) z
        simp only [Function.comp_apply, hQR_inv inst hact] at h
        simpa only [hact] using h
      clear inst hact hs hQR hQR_inv
      revert c hq hs'; decide
  · constructor
    · intro h
      have hq : isQuasiRackCode c = true := by clear hQR hQR_inv; revert c h; decide
      obtain ⟨inst, hact⟩ := hQR.mp hq
      refine ⟨inst, hact, (@QuasiRack.condDoubleStar_iff Bool inst).mpr fun x y ↦ ?_⟩
      rw [hQR_inv inst hact]
      have hd : ∀ a b : Bool, boolOp c b a = boolOp c (boolOp c a (boolOp c a b)) a := by
        clear inst hact hq hQR hQR_inv x y; revert c h; decide
      change inst.act y x = inst.act (boolOp c x (boolOp c x y)) x
      rw [hact]; exact hd x y
    · rintro ⟨inst, hact, hd⟩
      have hq : isQuasiRackCode c = true := hQR.mpr ⟨inst, hact⟩
      have hd' : ∀ x y : Bool, boolOp c y x = boolOp c (boolOp c x (boolOp c x y)) x := fun x y ↦ by
        have h := (@QuasiRack.condDoubleStar_iff Bool inst).mp hd x y
        rw [hQR_inv inst hact] at h; simpa only [hact] using h
      clear inst hact hd hQR hQR_inv
      revert c hq hd'; decide
  · constructor
    · intro h
      have hq : isQuasiRackCode c = true := by clear hQR hQR_inv; revert c h; decide
      obtain ⟨inst, hact⟩ := hQR.mp hq
      refine ⟨inst, hact, (@QuasiRack.condTripleStar_iff Bool inst).mpr fun x ↦ ?_⟩
      rw [hQR_inv inst hact]
      have ht : ∀ a : Bool, boolOp c a (boolOp c a a) = a := by
        clear inst hact hq hQR hQR_inv x; revert c h; decide
      exact ht x
    · rintro ⟨inst, hact, ht⟩
      have hq : isQuasiRackCode c = true := hQR.mpr ⟨inst, hact⟩
      have ht' : ∀ x : Bool, boolOp c x (boolOp c x x) = x := fun x ↦ by
        have h := (@QuasiRack.condTripleStar_iff Bool inst).mp ht x
        rwa [hQR_inv inst hact] at h
      clear inst hact ht hQR hQR_inv
      revert c hq ht'; decide

/-- Tuple `(r(2), qr(2), ds(2), qr^{(*)}(2), qr^{(**)}(2), qr^{(***)}(2))` of isomorphism-class
counts on `Bool` for Table 1. -/
def size2Counts : Nat × Nat × Nat × Nat × Nat × Nat :=
  (countCanon isRackCode, countCanon isQuasiRackCode, countCanon isDerivedSolCode,
    countCanon isCondStarCode, countCanon isCondDoubleStarCode, countCanon isCondTripleStarCode)

/-- Table 1 (lines 1328–1340, $n = 2$ row): up to isomorphism on a 2-element set,
there are $r(2) = 2$ racks, $qr(2) = 5$ quasi racks, $ds(2) = 4$ quasi racks whose derived map is a
YBE solution, $qr^{(*)}(2) = 4$ satisfying ($\ast$), $qr^{(**)}(2) = 4$ satisfying ($\ast\ast$),
and $qr^{(***)}(2) = 3$ satisfying ($\ast\ast\ast$). -/
theorem table1_size2_counts : size2Counts = (2, 5, 4, 4, 4, 3) := by decide

end Table1Size2

end Papers.arxiv_2512_04215
