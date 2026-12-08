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

public import Papers.arxiv_2512_04215.DerivedShelfIdentities
public import Papers.arxiv_2512_04215.Prerequisites.Algebra.YangBaxter.DualWeakBrace
public import Mathlib.Data.Fin.VecNotation

/-!
# Derived Shelves, Dual Weak Brace Solutions, and Quasi Rack Questions

This module formalizes the second part of Section 3 (lines 1881–2050) of
Mazzotta, Stefanelli, and Wiertel, *Quasi racks, quasi bijective and quasi non-degenerate
set-theoretic solutions of the Yang--Baxter equation* (`arXiv:2512.04215v2`), establishing left
self-distributivity of the derived binary operation $\triangleright_r$ under conditions (A), (B),
and (C), the 3-element quasi-Lyubashenko counterexample showing (B) is not necessary, the
$x$-independent left-map corollary, the dual weak brace conjugation quasi quandle example, and the
open question on quasi rack structures for derived shelves of quasi bijective solutions.

## Main declarations

- `Papers.arxiv_2512_04215.derivedShelfOp_self_distrib`,
  `Papers.arxiv_2512_04215.DerivedShelf`,
  `Papers.arxiv_2512_04215.DerivedShelf.shelfOfCondABC`: left self-distributivity of
  `derivedShelfOp r` under `IsQuasiLeftNondegenerate r`, `CondA r`, `CondB r`, `CondC r`, and
  bundled `Shelf` wrapper.
- `Papers.arxiv_2512_04215.fin3NotCondBSol`,
  `Papers.arxiv_2512_04215.isQuasiLeftNondegenerate_fin3NotCondBSol`,
  `Papers.arxiv_2512_04215.not_condB_fin3NotCondBSol`,
  `Papers.arxiv_2512_04215.instQuasiRackDerivedShelfFin3NotCondBSol`: 3-element quasi left
  non-degenerate solution failing condition (B) whose derived magma is a quasi rack.
- `Papers.arxiv_2512_04215.constLeftTwistSol`,
  `Papers.arxiv_2512_04215.isQuasiLeftNondegenerate_constLeftTwistSol`: quasi left
  non-degenerate solution $s(x, y) = (\lambda^0(y), \lambda(\rho_{\lambda^-(y)}(x)))$ for
  $x$-independent left maps.
- `Papers.arxiv_2512_04215.dualWeakBrace_relIdem_lambdaFun_apply`,
  `Papers.arxiv_2512_04215.dualWeakBrace_isQuasiBijective_toBraidSolution`,
  `Papers.arxiv_2512_04215.dualWeakBrace_isQuasiLeftNondegenerate_toBraidSolution`,
  `Papers.arxiv_2512_04215.dualWeakBrace_condA_toBraidSolution`,
  `Papers.arxiv_2512_04215.dualWeakBrace_condB_toBraidSolution`,
  `Papers.arxiv_2512_04215.dualWeakBrace_condC_toBraidSolution`,
  `Papers.arxiv_2512_04215.dualWeakBrace_derivedShelfOp_toBraidSolution`,
  `Papers.arxiv_2512_04215.instQuasiQuandleDerivedShelfDualWeakBrace`,
  `Papers.arxiv_2512_04215.exists_nontrivial_non_skew_derivedShelf`: dual weak brace solutions
  satisfy (A), (B), and (C), induce the additive conjugation quasi quandle $-x + y + x$, and admit
  a non-abelian non-skew witness with $|E(S)| \ge 2$.
- `Papers.arxiv_2512_04215.DerivedShelfQuasiRackQuestion`,
  `Papers.arxiv_2512_04215.derivedShelfQuasiRackQuestion_iff_relInv`: Question 3.12 and its
  relative-inverse characterization.

## Source correspondence

- `arXiv:2512.04215v2`, Section 3 (lines 1881–2050):
  - Theorem 3.8 (lines 1881–1959):
    `derivedShelfOp_self_distrib`, `DerivedShelf`, `DerivedShelf.shelfOfCondABC`.
  - Example 3.9 (lines 1967–1969): `fin3IdemLeft`, `fin3IdemRight`, `fin3NotCondBSol`,
    `isQuasiLeftNondegenerate_fin3NotCondBSol`, `condA_fin3NotCondBSol`,
    `not_condB_fin3NotCondBSol`, `condC_fin3NotCondBSol`, `derivedShelfOp_fin3NotCondBSol`,
    `instShelfDerivedShelfFin3NotCondBSol`, `instQuasiRackDerivedShelfFin3NotCondBSol`.
  - Corollary 3.10 (lines 1977–1998): `constLeftTwistSol`,
    `isQuasiLeftNondegenerate_constLeftTwistSol`.
  - Example 3.11 (lines 2007–2038):
    `dualWeakBrace_relIdem_lambdaFun_apply`,
    `dualWeakBrace_isQuasiBijective_toBraidSolution`,
    `dualWeakBrace_isQuasiLeftNondegenerate_toBraidSolution`,
    `dualWeakBrace_condA_toBraidSolution`, `dualWeakBrace_condB_toBraidSolution`,
    `dualWeakBrace_condC_toBraidSolution`, `dualWeakBrace_derivedShelfOp_toBraidSolution`,
    `instShelfDerivedShelfDualWeakBrace`, `instQuasiQuandleDerivedShelfDualWeakBrace`,
    `exists_nontrivial_non_skew_derivedShelf`.
  - Question 3.12 (lines 2044–2046): `DerivedShelfQuasiRackQuestion`,
    `derivedShelfQuasiRackQuestion_iff_relInv`.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2512_04215

open YangBaxter AddSemigroup

/-! ### 1. Left Self-Distributivity and Bundled `DerivedShelf` -/

section SelfDistrib
variable {X : Type*}

/-- Commutation helper for products $\lambda_u \circ \lambda_v$ with $\lambda_w^-$ and
$\lambda_w^0$. -/
private lemma comp_comm_relIdem_relInv {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (u v w : X) :
    (Function.relIdem (ybeLeft r u ∘ ybeLeft r v) ∘ Function.relInv (ybeLeft r w) =
      Function.relInv (ybeLeft r w) ∘ Function.relIdem (ybeLeft r u ∘ ybeLeft r v)) ∧
    (Function.relIdem (ybeLeft r w) ∘ (ybeLeft r u ∘ ybeLeft r v) =
      (ybeLeft r u ∘ ybeLeft r v) ∘ Function.relIdem (ybeLeft r w)) := by
  refine ⟨?_, ?_⟩
  · rw [hr.relIdem_comp u v, Function.comp_assoc, hr.comm_relInv v w,
      ← Function.comp_assoc, hr.comm_relInv u w, Function.comp_assoc]
  · rw [← Function.comp_assoc, hr.comm_ybeLeft w u, Function.comp_assoc, hr.comm_ybeLeft w v,
      ← Function.comp_assoc]

/-- Helper: $\lambda_{\rho_{\lambda_z^-(x)}(z)}^0 = \lambda_{\lambda_z^-(x)}^0$ under
`IsQuasiLeftNondegenerate r`, `CondA r`, and `CondB r`. -/
private lemma relIdem_ybeRight_relInv_eq {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (x z : X) :
    Function.relIdem (ybeLeft r (ybeRight r (Function.relInv (ybeLeft r z) x) z)) =
      Function.relIdem (ybeLeft r (Function.relInv (ybeLeft r z) x)) := by
  have hy1 := hr.isQuasiLeftRegularY1
  set a := Function.relInv (ybeLeft r z) x
  set q := Function.relIdem (ybeLeft r z) x
  set uz := ybeRight r a z
  have hza : ybeLeft r z a = q := (Function.relIdem_apply (ybeLeft r z) x).symm
  have h_y1_idem : Function.relIdem (ybeLeft r a) =
      Function.relIdem (ybeLeft r q) ∘ Function.relIdem (ybeLeft r uz) := by
    rw [← relIdem_relInv_comp_relIdem_of_y1 hy1 hA hB x z, hr.comm_relIdem a z,
      ← hr.relIdem_comp z a, hy1.y1_comp z a, hza, hr.relIdem_comp q uz]
  have h_uz_idem : Function.relIdem (ybeLeft r uz) =
      Function.relIdem (ybeLeft r q) ∘ Function.relIdem (ybeLeft r a) := by
    have h_uz_eq : ybeLeft r uz = Function.relInv (ybeLeft r q) ∘ (ybeLeft r z ∘ ybeLeft r a) := by
      simpa only [hza] using ybeLeft_ybeRight_of_condAB hr hA hB z a
    have hhas_q : Function.HasRelInv (Function.relInv (ybeLeft r q)) :=
      ⟨_, (hr.hasRelInv_ybeLeft q).isRelInv_relInv.symm⟩
    obtain ⟨hc2, hc1⟩ := comp_comm_relIdem_relInv hr z a q
    have h := (Function.HasRelInv.comp_of_comm_relIdem hhas_q (hr.hasRelInv_comp z a)
      (by rwa [(hr.hasRelInv_ybeLeft q).relIdem_relInv]) hc2).2.2
    rw [(hr.hasRelInv_ybeLeft q).relIdem_relInv, hr.relIdem_comp z a, hr.comm_relIdem z a,
      relIdem_relInv_comp_relIdem_of_y1 hy1 hA hB x z] at h
    rw [h_uz_eq, h]
  rw [h_uz_idem, h_y1_idem, ← Function.comp_assoc, (hr.hasRelInv_ybeLeft q).relIdem_idem]

/-- For any quasi left non-degenerate solution $r : X \times X \to X \times X$ satisfying (A), (B),
and (C), `derivedShelfOp r` is left self-distributive:
$x \triangleright_r (y \triangleright_r z) = (x \triangleright_r y) \triangleright_r
(x \triangleright_r z)$. -/
theorem derivedShelfOp_self_distrib {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (hC : CondC r) (x y z : X) :
    derivedShelfOp r x (derivedShelfOp r y z) =
      derivedShelfOp r (derivedShelfOp r x y) (derivedShelfOp r x z) := by
  obtain ⟨hy1, hy2, hy3⟩ := (isYBESolution_iff_y1_y2_y3 r).mp hr.isYBESolution
  set uz := ybeRight r (Function.relInv (ybeLeft r z) x) z
  set uy := ybeRight r (Function.relInv (ybeLeft r y) x) y
  set vz := ybeRight r (Function.relInv (ybeLeft r z) y) z
  set a := Function.relInv (ybeLeft r z) x
  set b := Function.relInv (ybeLeft r z) y
  set w := ybeRight r (Function.relInv (ybeLeft r b) a) b
  have h_rhs : derivedShelfOp r (derivedShelfOp r x y) (derivedShelfOp r x z) =
      ybeLeft r x (ybeLeft r uy (ybeRight r (Function.relInv (ybeLeft r uz) uy) uz)) := by
    have h1 := congr_fun (relInv_ybeLeft_comp_ybeLeft_of_condAB hr hA hB x uz) uy
    simp only [Function.comp_apply] at h1
    have h2 : ybeLeft r uz (Function.relInv (ybeLeft r uz) uy) =
        Function.relIdem (ybeLeft r uz) uy := (Function.relIdem_apply (ybeLeft r uz) uy).symm
    calc derivedShelfOp r (derivedShelfOp r x y) (derivedShelfOp r x z)
        = ybeLeft r (ybeLeft r x uy)
            (ybeLeft r (ybeRight r (Function.relIdem (ybeLeft r uz) uy) x)
              (ybeRight r (Function.relInv (ybeLeft r uz) uy) uz)) := by
          rw [derivedShelfOp_def r, derivedShelfOp_def r x y, derivedShelfOp_def r x z, h1,
            ← hy2 x uz (Function.relInv (ybeLeft r uz) uy), h2]
      _ = ybeLeft r x (ybeLeft r uy (ybeRight r (Function.relInv (ybeLeft r uz) uy) uz)) := by
          rw [ybeLeft_ybeRight_relIdem_apply_ybeRight_of_condAB hr hA hB x uy uz, ← hy1 x uy _]
  have h_lhs : derivedShelfOp r x (derivedShelfOp r y z) =
      ybeLeft r x (ybeLeft r uy
        (ybeRight r (Function.relInv (ybeLeft r vz) (Function.relInv (ybeLeft r y) x)) vz)) := by
    obtain ⟨hc1, hc2⟩ := comp_comm_relIdem_relInv hr y vz (ybeRight r vz y)
    have h_inv_yvz : Function.relInv (ybeLeft r (ybeLeft r y vz)) =
        ybeLeft r (ybeRight r vz y) ∘ Function.relInv (ybeLeft r vz) ∘
          Function.relInv (ybeLeft r y) := by
      have h := (relInv_comp_relInv_of_y1 hr.isQuasiLeftRegularY1
        (hr.hasRelInv_comp y vz) (ybeRight r vz y) hc1 hc2).1
      rw [hr.relInv_comp y vz] at h
      rw [(condA_iff_ybeLeft_eq hr).mp hA y vz, ← Function.comp_assoc (ybeLeft r y), h]
    have h2 : ybeLeft r vz (Function.relInv (ybeLeft r vz) (Function.relInv (ybeLeft r y) x)) =
        Function.relIdem (ybeLeft r vz) (Function.relInv (ybeLeft r y) x) :=
      (Function.relIdem_apply (ybeLeft r vz) (Function.relInv (ybeLeft r y) x)).symm
    calc derivedShelfOp r x (derivedShelfOp r y z)
        = ybeLeft r x (ybeLeft r (ybeRight r (Function.relIdem (ybeLeft r vz)
              (Function.relInv (ybeLeft r y) x)) y)
            (ybeRight r (Function.relInv (ybeLeft r vz) (Function.relInv (ybeLeft r y) x))
              vz)) := by
          rw [derivedShelfOp_def, derivedShelfOp_def, h_inv_yvz, Function.comp_apply,
            Function.comp_apply,
            ← hy2 y vz (Function.relInv (ybeLeft r vz) (Function.relInv (ybeLeft r y) x)), h2]
      _ = ybeLeft r x (ybeLeft r uy
            (ybeRight r (Function.relInv (ybeLeft r vz) (Function.relInv (ybeLeft r y) x))
              vz)) := by
          rw [ybeLeft_ybeRight_relIdem_apply_ybeRight_of_condAB hr hA hB y
            (Function.relInv (ybeLeft r y) x) vz]
  have h_mid1 : ybeRight r (Function.relInv (ybeLeft r uz) uy) uz = ybeRight r w uz := by
    have hza : ybeLeft r z a = Function.relIdem (ybeLeft r z) x :=
      (Function.relIdem_apply (ybeLeft r z) x).symm
    obtain ⟨hc1, hc2⟩ := comp_comm_relIdem_relInv hr z a (Function.relIdem (ybeLeft r z) x)
    have h_inv_uz : Function.relInv (ybeLeft r uz) =
        Function.relInv (ybeLeft r a) ∘ Function.relInv (ybeLeft r z) ∘
          ybeLeft r (Function.relIdem (ybeLeft r z) x) := by
      have h := (relInv_comp_relInv_of_y1 hr.isQuasiLeftRegularY1
        (hr.hasRelInv_comp z a) (Function.relIdem (ybeLeft r z) x) hc1 hc2).2
      rw [hr.relInv_comp z a] at h
      have huz : ybeLeft r uz = Function.relInv (ybeLeft r (Function.relIdem (ybeLeft r z) x)) ∘
          (ybeLeft r z ∘ ybeLeft r a) := by
        simpa only [hza] using ybeLeft_ybeRight_of_condAB hr hA hB z a
      rw [huz, h]; rfl
    have h_idx : Function.relInv (ybeLeft r uz) uy = Function.relIdem (ybeLeft r a) w := by
      have hB2 := congr_fun (relInv_comp_ybeLeft_eq_of_condB hr hB z x).symm uy
      calc Function.relInv (ybeLeft r uz) uy
          = Function.relInv (ybeLeft r a)
              (Function.relInv (ybeLeft r z) (derivedShelfOp r x y)) := by
            rw [h_inv_uz, derivedShelfOp_def r x y]
            exact congrArg (Function.relInv (ybeLeft r a)) hB2
        _ = Function.relIdem (ybeLeft r a) w := by
            rw [relInv_derivedShelfOp_of_condAB hr hA hB z x y, derivedShelfOp_def,
              ← Function.comp_apply (f := Function.relInv _) (g := ybeLeft r a),
              ← (hr.hasRelInv_ybeLeft a).relIdem_eq_relInv_comp]
    rw [h_idx, ← relIdem_ybeRight_relInv_eq hr hA hB x z,
      ← ybeRight_eq_relIdem_of_condB hr hB uz w]
  have h_mid2 : ybeRight r (Function.relInv (ybeLeft r vz) (Function.relInv (ybeLeft r y) x)) vz =
      Function.relIdem (ybeLeft r y) (ybeRight r w uz) := by
    have h_inv_comp : Function.relInv (ybeLeft r vz) (Function.relInv (ybeLeft r y) x) =
        Function.relInv (ybeLeft r b) a := by
      have h := congrArg Function.relInv
        (ybeLeft_comp_ybeLeft_ybeRight_relInv_of_condABC hr hA hB hC z y)
      rw [hr.relInv_comp y vz, hr.relInv_comp z b] at h
      exact congr_fun h x
    have h6 : Function.relIdem (ybeLeft r b) a =
        Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r z) y)) a := by
      simpa only [Function.comp_apply] using
        congr_fun (relIdem_relInv_comp_relInv_of_condAB hr hA hB z y).1 x
    have hz0a : Function.relIdem (ybeLeft r z) a = a :=
      congr_fun (hr.hasRelInv_ybeLeft z).relIdem_comp_relInv x
    have h1 : Function.relIdem (ybeLeft r (Function.relIdem (ybeLeft r z) y)) a =
        Function.relIdem (ybeLeft r y) a := by
      rw [relIdem_relIdem_apply_of_condAB hr hA hB z y, hr.comm_relIdem z y, Function.comp_apply,
        hz0a]
    have hbu_id : ybeLeft r b (Function.relInv (ybeLeft r b) a) =
        Function.relIdem (ybeLeft r b) a :=
      (Function.relIdem_apply (ybeLeft r b) a).symm
    calc ybeRight r (Function.relInv (ybeLeft r vz) (Function.relInv (ybeLeft r y) x)) vz
        = ybeRight r w (ybeRight r (Function.relIdem (ybeLeft r y) a) z) := by
          rw [h_inv_comp, hy3 z b (Function.relInv (ybeLeft r b) a), hbu_id, h6, h1]
      _ = Function.relIdem (ybeLeft r y) (ybeRight r w uz) := by
          rw [ybeRight_relIdem_relInv_of_condABC hr hA hB hC x y z]
          exact (congr_fun ((condC_iff r).mp hC y w) uz).symm
  rw [h_lhs, h_rhs, h_mid1, h_mid2]
  exact congrArg (ybeLeft r x)
    (congr_fun (ybeLeft_ybeRight_relInv_comp_relIdem_of_condABC hr hA hB hC x y)
      (ybeRight r w uz))

end SelfDistrib

/-- Type wrapper equipping $X$ with the derived binary operation `derivedShelfOp r` of a map
$r : X \times X \to X \times X$. -/
@[ext] structure DerivedShelf {X : Type*} (r : X × X → X × X) where
  /-- Wraps an element of `X` into `DerivedShelf r`. -/
  ofVal ::
  /-- Extracts the underlying element of `X`. -/
  val : X

namespace DerivedShelf
variable {X : Type*} {r : X × X → X × X}

/-- Canonical bijection between `DerivedShelf r` and `X`. -/
def equiv (r : X × X → X × X) : DerivedShelf r ≃ X := ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩
lemma equiv_def (r : X × X → X × X) : equiv r = ⟨val, ofVal, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl
@[simp, grind =] lemma equiv_apply (x : DerivedShelf r) : equiv r x = x.val := by rfl
@[simp, grind =] lemma equiv_symm_apply (x : X) : (equiv r).symm x = ofVal x := by rfl

/-- `DerivedShelf r` is nontrivial whenever `X` is nontrivial. -/
instance instNontrivial [Nontrivial X] : Nontrivial (DerivedShelf r) :=
  (equiv r).symm.injective.nontrivial

/-- Bundled `Shelf` structure on `DerivedShelf r` whenever $r$ is quasi left non-degenerate and
satisfies conditions (A), (B), and (C). -/
@[instance_reducible]
noncomputable def shelfOfCondABC
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (hC : CondC r) :
    Shelf (DerivedShelf r) where
  act x y := ofVal (derivedShelfOp r x.val y.val)
  self_distrib {x y z} :=
    DerivedShelf.ext (derivedShelfOp_self_distrib hr hA hB hC x.val y.val z.val)

@[simp, grind =] lemma shelfOfCondABC_act
    (hr : IsQuasiLeftNondegenerate r) (hA : CondA r) (hB : CondB r) (hC : CondC r)
    (x y : DerivedShelf r) :
    (shelfOfCondABC hr hA hB hC).act x y = ofVal (derivedShelfOp r x.val y.val) := by rfl

end DerivedShelf

/-! ### 2. Counterexample Showing Condition (B) Is Not Necessary -/

/-- The idempotent map $f = ![0, 1, 1]$ on `Fin 3`. -/
def fin3IdemLeft : Fin 3 → Fin 3 := ![0, 1, 1]
lemma fin3IdemLeft_def : fin3IdemLeft = ![0, 1, 1] := by rfl
@[simp, grind =] lemma fin3IdemLeft_zero : fin3IdemLeft 0 = 0 := by rfl
@[simp, grind =] lemma fin3IdemLeft_one : fin3IdemLeft 1 = 1 := by rfl
@[simp, grind =] lemma fin3IdemLeft_two : fin3IdemLeft 2 = 1 := by rfl

/-- The idempotent map $g = ![1, 1, 2]$ on `Fin 3`. -/
def fin3IdemRight : Fin 3 → Fin 3 := ![1, 1, 2]
lemma fin3IdemRight_def : fin3IdemRight = ![1, 1, 2] := by rfl
@[simp, grind =] lemma fin3IdemRight_zero : fin3IdemRight 0 = 1 := by rfl
@[simp, grind =] lemma fin3IdemRight_one : fin3IdemRight 1 = 1 := by rfl
@[simp, grind =] lemma fin3IdemRight_two : fin3IdemRight 2 = 2 := by rfl

/-- The quasi-Lyubashenko map $r(x, y) = (f(y), g(x))$ on `Fin 3` built from `fin3IdemLeft` and
`fin3IdemRight`. -/
def fin3NotCondBSol (p : Fin 3 × Fin 3) : Fin 3 × Fin 3 := (fin3IdemLeft p.2, fin3IdemRight p.1)
lemma fin3NotCondBSol_def :
    fin3NotCondBSol = fun p ↦ (fin3IdemLeft p.2, fin3IdemRight p.1) := by rfl
@[simp, grind =] lemma fin3NotCondBSol_apply (x y : Fin 3) :
    fin3NotCondBSol (x, y) = (fin3IdemLeft y, fin3IdemRight x) := by rfl

private lemma fin3IdemLeft_idem : fin3IdemLeft ∘ fin3IdemLeft = fin3IdemLeft :=
  funext fun x ↦ by fin_cases x <;> rfl

/-- For `fin3NotCondBSol`, $\lambda_x^- = \mathrm{fin3IdemLeft}$ for all $x \in \mathrm{Fin}\ 3$. -/
theorem relInv_ybeLeft_fin3NotCondBSol (x : Fin 3) :
    Function.relInv (ybeLeft fin3NotCondBSol x) = fin3IdemLeft :=
  (Function.IsRelInv.of_idem fin3IdemLeft_idem).eq_relInv.symm

/-- For `fin3NotCondBSol`, $\lambda_x^0 = \mathrm{fin3IdemLeft}$ for all $x \in \mathrm{Fin}\ 3$. -/
theorem relIdem_ybeLeft_fin3NotCondBSol (x : Fin 3) :
    Function.relIdem (ybeLeft fin3NotCondBSol x) = fin3IdemLeft := by
  rw [Function.relIdem_def, relInv_ybeLeft_fin3NotCondBSol]; exact fin3IdemLeft_idem

/-- `fin3NotCondBSol` is a quasi left non-degenerate YBE solution on `Fin 3`. -/
theorem isQuasiLeftNondegenerate_fin3NotCondBSol : IsQuasiLeftNondegenerate fin3NotCondBSol := by
  refine (isQuasiLeftNondegenerate_iff fin3NotCondBSol).mpr
    ⟨(isYBESolution_iff_forall fin3NotCondBSol).mpr fun x y z ↦ ?_,
      fun _ ↦ ⟨fin3IdemLeft, Function.IsRelInv.of_idem fin3IdemLeft_idem⟩, fun x _ ↦ ?_⟩
  · fin_cases x <;> fin_cases y <;> fin_cases z <;> rfl
  · rw [relIdem_ybeLeft_fin3NotCondBSol]; rfl

/-- `fin3NotCondBSol` satisfies condition (A). -/
theorem condA_fin3NotCondBSol : CondA fin3NotCondBSol :=
  (condA_iff fin3NotCondBSol).mpr fun x y ↦ by
    rw [relIdem_ybeLeft_fin3NotCondBSol, relIdem_ybeLeft_fin3NotCondBSol,
      relIdem_ybeLeft_fin3NotCondBSol, fin3IdemLeft_idem]

/-- `fin3NotCondBSol` does not satisfy condition (B). -/
theorem not_condB_fin3NotCondBSol : ¬ CondB fin3NotCondBSol := by
  intro hB
  have h := (condB_iff fin3NotCondBSol).mp hB 2 0
  rw [relIdem_ybeLeft_fin3NotCondBSol, relIdem_ybeLeft_fin3NotCondBSol] at h
  simp only [ybeRight_apply, fin3NotCondBSol_apply, fin3IdemRight_two, fin3IdemLeft_two] at h
  revert h; decide

/-- `fin3NotCondBSol` satisfies condition (C). -/
theorem condC_fin3NotCondBSol : CondC fin3NotCondBSol :=
  (condC_iff fin3NotCondBSol).mpr fun x _ ↦ by
    rw [relIdem_ybeLeft_fin3NotCondBSol]
    exact funext fun z ↦ by fin_cases z <;> rfl

/-- The derived operation of `fin3NotCondBSol` is $x \triangleright_r y = f(g(y))$. -/
theorem derivedShelfOp_fin3NotCondBSol (x y : Fin 3) :
    derivedShelfOp fin3NotCondBSol x y = fin3IdemLeft (fin3IdemRight y) := by
  rw [derivedShelfOp_def]; rfl

/-- `DerivedShelf fin3NotCondBSol` carries a `Shelf` structure with action
$x \triangleright_r y = f(g(y))$. -/
instance instShelfDerivedShelfFin3NotCondBSol :
    Shelf (DerivedShelf fin3NotCondBSol) where
  act _ y := DerivedShelf.ofVal (fin3IdemLeft (fin3IdemRight y.val))
  self_distrib {_ _ _} := by rfl

@[simp, grind =] lemma fin3NotCondBSol_act_val (x y : DerivedShelf fin3NotCondBSol) :
    (x ◃ y).val = fin3IdemLeft (fin3IdemRight y.val) := by rfl

/-- The shelf action on `DerivedShelf fin3NotCondBSol` coincides with `derivedShelfOp`. -/
theorem fin3NotCondBSol_act_eq_derivedShelfOp (x y : DerivedShelf fin3NotCondBSol) :
    x ◃ y = DerivedShelf.ofVal (derivedShelfOp fin3NotCondBSol x.val y.val) := by
  exact DerivedShelf.ext (derivedShelfOp_fin3NotCondBSol x.val y.val).symm

/-- `DerivedShelf fin3NotCondBSol` carries a `QuasiRack` structure despite failing condition
(B). -/
instance instQuasiRackDerivedShelfFin3NotCondBSol :
    QuasiRack (DerivedShelf fin3NotCondBSol) where
  leftMulInv _ y := DerivedShelf.ofVal (fin3IdemLeft (fin3IdemRight y.val))
  isRelInv_leftMul _ := by
    have hcomp : ∀ y : Fin 3,
        fin3IdemLeft (fin3IdemRight (fin3IdemLeft (fin3IdemRight y))) =
          fin3IdemLeft (fin3IdemRight y) := fun y ↦ by fin_cases y <;> rfl
    refine ⟨funext fun ⟨y⟩ ↦ DerivedShelf.ext ?_, funext fun ⟨y⟩ ↦ DerivedShelf.ext ?_,
      funext fun ⟨y⟩ ↦ DerivedShelf.ext ?_⟩ <;>
      simp only [Function.comp_apply, Shelf.leftMul_apply, fin3NotCondBSol_act_val, hcomp]
  leftMulIdem_comm _ _ := by
    have hcomp : ∀ y : Fin 3,
        fin3IdemLeft (fin3IdemRight (fin3IdemLeft (fin3IdemRight y))) =
          fin3IdemLeft (fin3IdemRight y) := fun y ↦ by fin_cases y <;> rfl
    exact funext fun ⟨z⟩ ↦ DerivedShelf.ext <| by
      simp only [Function.comp_apply, Shelf.leftMul_apply, fin3NotCondBSol_act_val, hcomp]

/-! ### 3. Derived Solutions for $x$-Independent Left Maps -/

section ConstLeftTwist
variable {X : Type*}

/-- The map $s(x, y) = (\lambda^0(y), \lambda(\rho_{\lambda^-(y)}(x)))$ associated with an
endofunction $\lambda : X \to X$ and a family $\rho : X \to X \to X$. -/
noncomputable def constLeftTwistSol (lam : X → X) (rho : X → X → X) (p : X × X) : X × X :=
  (Function.relIdem lam p.2, lam (rho (Function.relInv lam p.2) p.1))

lemma constLeftTwistSol_def (lam : X → X) (rho : X → X → X) :
    constLeftTwistSol lam rho =
      fun p ↦ (Function.relIdem lam p.2, lam (rho (Function.relInv lam p.2) p.1)) := by rfl

@[simp, grind =] lemma constLeftTwistSol_apply (lam : X → X) (rho : X → X → X) (x y : X) :
    constLeftTwistSol lam rho (x, y) =
      (Function.relIdem lam y, lam (rho (Function.relInv lam y) x)) := by rfl

/-- If $(X, r)$ is a quasi left non-degenerate solution of the form
$r(x, y) = (\lambda(y), \rho_y(x))$ satisfying $\lambda^0 \circ \rho_x = \rho_x \circ \lambda^0$
and $\rho_x = \lambda^0 \circ \rho_{\lambda^0(x)}$ for all $x \in X$, then
$s(x, y) = (\lambda^0(y), \lambda(\rho_{\lambda^-(y)}(x)))$ is a quasi left non-degenerate YBE
solution. -/
theorem isQuasiLeftNondegenerate_constLeftTwistSol
    {r : X × X → X × X} {lam : X → X} {rho : X → X → X}
    (hr_eq : ∀ x y : X, r (x, y) = (lam y, rho y x))
    (hr : IsQuasiLeftNondegenerate r)
    (hcomm : ∀ x : X, Function.relIdem lam ∘ rho x = rho x ∘ Function.relIdem lam)
    (hrho : ∀ x : X, rho x = Function.relIdem lam ∘ rho (Function.relIdem lam x)) :
    IsQuasiLeftNondegenerate (constLeftTwistSol lam rho) := by
  have hleft : ∀ x : X, ybeLeft r x = lam := fun x ↦ funext fun y ↦ by rw [ybeLeft_apply, hr_eq]
  have hright : ∀ y : X, ybeRight r y = rho y :=
    fun y ↦ funext fun x ↦ by rw [ybeRight_apply, hr_eq]
  have hA : CondA r := (condA_iff r).mpr fun x _ ↦ by
    rw [hleft, hleft, hleft]; exact (hleft x ▸ hr.hasRelInv_ybeLeft x).relIdem_idem.symm
  have hB : CondB r := (condB_iff r).mpr fun x y ↦ by
    rw [hleft, hleft, hright, hright]; exact congr_fun (hrho y) x
  have hC : CondC r := (condC_iff r).mpr fun _ y ↦ by rw [hleft, hright]; exact hcomm y
  have h_op : ∀ a b : X, derivedShelfOp r a b = lam (rho (Function.relInv lam a) b) := fun a b ↦ by
    rw [derivedShelfOp_def, hleft, hleft, hright]
  have h_idem_left : ∀ a b : X,
      derivedShelfOp r (Function.relIdem lam a) b = derivedShelfOp r a b := fun a b ↦ by
    have hreg : Function.HasRelInv lam := hleft a ▸ hr.hasRelInv_ybeLeft a
    rw [h_op, h_op, ← Function.comp_apply (f := Function.relInv lam) (g := Function.relIdem lam),
      hreg.relInv_comp_relIdem]
  refine (isQuasiLeftNondegenerate_iff (constLeftTwistSol lam rho)).mpr
    ⟨(isYBESolution_iff_y1_y2_y3 (constLeftTwistSol lam rho)).mpr ⟨?_, ?_, ?_⟩,
      fun x ↦ ⟨Function.relIdem lam,
        Function.IsRelInv.of_idem (hleft x ▸ hr.hasRelInv_ybeLeft x).relIdem_idem⟩,
      fun x _ ↦ ?_⟩
  · intro _ _ _; rfl
  · intro x y z
    simp only [ybeLeft_apply, ybeRight_apply, constLeftTwistSol_apply, ← h_op]
    simpa only [hleft] using relIdem_derivedShelfOp_of_condAB hr hA hB x z y
  · intro x y z
    simp only [ybeLeft_apply, ybeRight_apply, constLeftTwistSol_apply, ← h_op]
    rw [h_idem_left z x]
    exact derivedShelfOp_self_distrib hr hA hB hC z y x
  · have hreg : Function.HasRelInv lam := hleft x ▸ hr.hasRelInv_ybeLeft x
    change Function.relIdem (Function.relIdem lam) ∘ Function.relIdem lam =
      Function.relIdem lam ∘ Function.relIdem (Function.relIdem lam)
    rw [hreg.relIdem_relIdem]

end ConstLeftTwist

/-! ### 4. Dual Weak Brace Solutions and Conjugation Quasi Quandles -/

section DualWeakBraceDerivedShelf
variable {S : Type*} [DualWeakBrace S]

/-- In any dual weak brace $S$, `Function.relInv (WeakBrace.lambdaFun x) =
WeakBrace.lambdaFun (star x)`. -/
theorem dualWeakBrace_relInv_lambdaFun (x : S) :
    Function.relInv (WeakBrace.lambdaFun x) = WeakBrace.lambdaFun (star x) :=
  (DualWeakBrace.isRelInv_lambdaFun x).eq_relInv.symm

/-- In any dual weak brace $S$, `Function.relIdem (WeakBrace.lambdaFun x) =
WeakBrace.lambdaFun (DualWeakBrace.idem x)`. -/
theorem dualWeakBrace_relIdem_lambdaFun (x : S) :
    Function.relIdem (WeakBrace.lambdaFun x) = WeakBrace.lambdaFun (DualWeakBrace.idem x) := by
  rw [Function.relIdem_def, dualWeakBrace_relInv_lambdaFun]
  exact funext fun y ↦ (WeakBrace.lambdaFun_mul x (star x) y).symm

/-- In any dual weak brace $S$, `Function.relIdem (WeakBrace.lambdaFun x) y =
DualWeakBrace.idem x + y`. -/
theorem dualWeakBrace_relIdem_lambdaFun_apply (x y : S) :
    Function.relIdem (WeakBrace.lambdaFun x) y = DualWeakBrace.idem x + y := by
  rw [dualWeakBrace_relIdem_lambdaFun, DualWeakBrace.lambdaFun_idem]

/-- For every dual weak brace $S$, `WeakBrace.toBraidSolution S` is quasi bijective with commuting
relative inverse `WeakBrace.toBraidSolutionOp S`. -/
theorem dualWeakBrace_isQuasiBijective_toBraidSolution :
    IsQuasiBijective (WeakBrace.toBraidSolution S) :=
  (isQuasiBijective_iff (WeakBrace.toBraidSolution S)).mpr
    ⟨WeakBrace.isYBESolution_toBraidSolution, WeakBrace.toBraidSolutionOp S,
      WeakBrace.isYBESolution_toBraidSolutionOp,
      WeakBrace.toBraidSolution_comp_op_comp_self,
      WeakBrace.op_comp_toBraidSolution_comp_op,
      WeakBrace.toBraidSolution_comp_op_eq⟩

/-- For every dual weak brace $S$, `WeakBrace.toBraidSolution S` is quasi left non-degenerate. -/
theorem dualWeakBrace_isQuasiLeftNondegenerate_toBraidSolution :
    IsQuasiLeftNondegenerate (WeakBrace.toBraidSolution S) := by
  refine (isQuasiLeftNondegenerate_iff (WeakBrace.toBraidSolution S)).mpr
    ⟨WeakBrace.isYBESolution_toBraidSolution,
      fun x ↦ DualWeakBrace.hasRelInv_lambdaFun x, fun x y ↦ ?_⟩
  rw [WeakBrace.ybeLeft_toBraidSolution, WeakBrace.ybeLeft_toBraidSolution,
    dualWeakBrace_relIdem_lambdaFun]
  exact DualWeakBrace.lambdaFun_idem_comm x y

/-- In any dual weak brace $S$, $\mathrm{idem}(\lambda_x(y)) = \mathrm{idem}(x) \cdot
\mathrm{idem}(y)$. -/
theorem dualWeakBrace_idem_lambdaFun (x y : S) :
    DualWeakBrace.idem (WeakBrace.lambdaFun x y) =
      DualWeakBrace.idem x * DualWeakBrace.idem y := by
  rw [DualWeakBrace.idem_def, WeakBrace.lambdaFun_mul_star_self, ← DualWeakBrace.idem_def,
    DualWeakBrace.idem_mul]

/-- For every dual weak brace $S$, `WeakBrace.toBraidSolution S` satisfies condition (A). -/
theorem dualWeakBrace_condA_toBraidSolution : CondA (WeakBrace.toBraidSolution S) := by
  rw [condA_iff]; intro x y; funext z
  simp only [WeakBrace.ybeLeft_toBraidSolution, Function.comp_apply,
    dualWeakBrace_relIdem_lambdaFun_apply, dualWeakBrace_idem_lambdaFun]
  rw [WeakBrace.mul_eq_add_of_mem_idempotents
      (DualWeakBrace.idem_mem_idempotents x) (DualWeakBrace.idem_mem_idempotents y),
    add_assoc]

/-- For every dual weak brace $S$, `WeakBrace.toBraidSolution S` satisfies condition (B). -/
theorem dualWeakBrace_condB_toBraidSolution : CondB (WeakBrace.toBraidSolution S) := by
  rw [condB_iff]; intro x y
  have hrho : WeakBrace.rhoFun (DualWeakBrace.idem x + y) x = WeakBrace.rhoFun y x := by
    rw [← DualWeakBrace.idem_mul_eq_add, WeakBrace.rhoFun_mul, DualWeakBrace.rhoFun_idem,
      DualWeakBrace.idem_mul_self]
  simp only [WeakBrace.ybeLeft_toBraidSolution, WeakBrace.ybeRight_toBraidSolution,
    dualWeakBrace_relIdem_lambdaFun_apply]
  rw [hrho, ← DualWeakBrace.idem_mul_eq_add, WeakBrace.rhoFun_apply, ← mul_assoc, ← mul_assoc,
    DualWeakBrace.idem_eq_star_mul, InverseSemigroup.star_mul_self_mul_star]

/-- For every dual weak brace $S$, `WeakBrace.toBraidSolution S` satisfies condition (C). -/
theorem dualWeakBrace_condC_toBraidSolution : CondC (WeakBrace.toBraidSolution S) := by
  rw [condC_iff]; intro x y; funext z
  simp only [WeakBrace.ybeLeft_toBraidSolution, WeakBrace.ybeRight_toBraidSolution,
    Function.comp_apply, dualWeakBrace_relIdem_lambdaFun_apply, ← DualWeakBrace.idem_mul_eq_add]
  have h2 : DualWeakBrace.idem x * (star z + y) = star (DualWeakBrace.idem x * z) + y := by
    rw [star_mul,
      InverseSemigroup.star_eq_self_of_mem_idempotents (DualWeakBrace.idem_mem_idempotents x),
      ← DualWeakBrace.idem_mul_comm, DualWeakBrace.idem_mul_eq_add, DualWeakBrace.idem_mul_eq_add,
      add_assoc]
  rw [WeakBrace.rhoFun_eq_star_add_mul, WeakBrace.rhoFun_eq_star_add_mul, ← h2, star_mul,
    InverseSemigroup.star_eq_self_of_mem_idempotents (DualWeakBrace.idem_mem_idempotents x),
    mul_assoc, DualWeakBrace.idem_mul_comm x y, ← mul_assoc, DualWeakBrace.idem_mul_comm, mul_assoc,
    DualWeakBrace.idem_mul_comm x y]

/-- For every dual weak brace $S$, the derived shelf operation of `WeakBrace.toBraidSolution S` is
additive conjugation $-x + y + x$. -/
theorem dualWeakBrace_derivedShelfOp_toBraidSolution (x y : S) :
    derivedShelfOp (WeakBrace.toBraidSolution S) x y = -x + y + x := by
  simp only [derivedShelfOp_def, WeakBrace.ybeLeft_toBraidSolution,
    WeakBrace.ybeRight_toBraidSolution, dualWeakBrace_relInv_lambdaFun]
  set u : S := WeakBrace.lambdaFun (star y) x
  have h_rho : WeakBrace.rhoFun u y = star (star y * x) * u := by
    rw [WeakBrace.rhoFun_eq_star_add_mul, WeakBrace.add_lambdaFun (star y) x]
  have h_prod : x * (star (star y * x) * u) = DualWeakBrace.idem x + (y + x) := by
    calc x * (star (star y * x) * u)
        = DualWeakBrace.idem x * (y * (star y * (y + x))) := by
          change x * (star (star y * x) * WeakBrace.lambdaFun (star y) x) = _
          rw [star_mul, star_star, WeakBrace.lambdaFun_eq_mul_star_add, star_star,
            DualWeakBrace.idem_def]
          simp only [mul_assoc]
      _ = DualWeakBrace.idem x * (DualWeakBrace.idem y + (y + x)) := by
          rw [← mul_assoc y (star y) (y + x), ← DualWeakBrace.idem_def,
            DualWeakBrace.idem_mul_eq_add y]
      _ = DualWeakBrace.idem x + (y + x) := by
          rw [← add_assoc, DualWeakBrace.idem_add_self, DualWeakBrace.idem_mul_eq_add]
  calc WeakBrace.lambdaFun x (WeakBrace.rhoFun u y)
      = (-x + DualWeakBrace.idem x) + (y + x) := by
        rw [WeakBrace.lambdaFun_apply, h_rho, h_prod, add_assoc]
    _ = -x + y + x := by
        rw [DualWeakBrace.idem_eq_add_neg, ← add_assoc (-x) x (-x),
          AddInverseSemigroup.neg_add_self_add_neg, add_assoc]

/-- Bundled `Shelf` instance on `DerivedShelf (WeakBrace.toBraidSolution S)` for any dual weak
brace $S$. -/
noncomputable instance instShelfDerivedShelfDualWeakBrace :
    Shelf (DerivedShelf (WeakBrace.toBraidSolution S)) :=
  DerivedShelf.shelfOfCondABC
    dualWeakBrace_isQuasiLeftNondegenerate_toBraidSolution
    dualWeakBrace_condA_toBraidSolution
    dualWeakBrace_condB_toBraidSolution
    dualWeakBrace_condC_toBraidSolution

/-- Evaluation of the shelf action on `DerivedShelf (WeakBrace.toBraidSolution S)` as additive
conjugation $-x + y + x$. -/
@[grind =] theorem dualWeakBrace_derivedShelf_act_val
    (x y : DerivedShelf (WeakBrace.toBraidSolution S)) :
    (x ◃ y).val = -x.val + y.val + x.val := by
  exact dualWeakBrace_derivedShelfOp_toBraidSolution x.val y.val

/-- Helper: in any dual weak brace $S$, $-x + (x + y + -x) + x = x + (-x + y + x) + -x =
\mathrm{idem}(x) + y$. -/
private lemma conj_inv_conj_eq (x y : S) :
    -x + (x + y + -x) + x = DualWeakBrace.idem x + y ∧
      x + (-x + y + x) + -x = DualWeakBrace.idem x + y := by
  have hsub : ∀ e : S, e = DualWeakBrace.idem x → e + y + e = DualWeakBrace.idem x + y :=
    fun e he ↦ by
      rw [he, DualWeakBrace.idem_add_comm x y, add_assoc,
        WeakBrace.add_self_of_mem_idempotents (DualWeakBrace.idem_mem_idempotents x),
        ← DualWeakBrace.idem_add_comm]
  refine ⟨?_, ?_⟩
  · simpa only [add_assoc] using hsub (-x + x) (DualWeakBrace.idem_eq_neg_add x).symm
  · simpa only [add_assoc] using hsub (x + -x) (DualWeakBrace.idem_eq_add_neg x).symm

/-- For every dual weak brace $S$, the derived shelf `DerivedShelf (WeakBrace.toBraidSolution S)`
is a `QuasiQuandle` coinciding with the additive conjugation quasi quandle
$x \triangleright y = -x + y + x$. -/
noncomputable instance instQuasiQuandleDerivedShelfDualWeakBrace :
    QuasiQuandle (DerivedShelf (WeakBrace.toBraidSolution S)) where
  leftMulInv x y := DerivedShelf.ofVal (x.val + y.val + -x.val)
  isRelInv_leftMul x := by
    refine ⟨funext fun y ↦ DerivedShelf.ext ?_, funext fun y ↦ DerivedShelf.ext ?_,
      funext fun y ↦ DerivedShelf.ext ?_⟩
    · simp only [Function.comp_apply, Shelf.leftMul_apply, dualWeakBrace_derivedShelf_act_val]
      rw [(conj_inv_conj_eq x.val y.val).2, ← add_assoc, ← DualWeakBrace.idem_add_comm,
        DualWeakBrace.idem_eq_neg_add, AddInverseSemigroup.neg_add_self_add_neg]
    · simp only [Function.comp_apply, Shelf.leftMul_apply, dualWeakBrace_derivedShelf_act_val]
      rw [(conj_inv_conj_eq x.val y.val).1, ← add_assoc, ← DualWeakBrace.idem_add_comm,
        DualWeakBrace.idem_add_self]
    · simp only [Function.comp_apply, Shelf.leftMul_apply, dualWeakBrace_derivedShelf_act_val]
      rw [(conj_inv_conj_eq x.val y.val).1, (conj_inv_conj_eq x.val y.val).2]
  leftMulIdem_comm x y := funext fun z ↦ DerivedShelf.ext <| by
    simp only [Function.comp_apply, Shelf.leftMul_apply, dualWeakBrace_derivedShelf_act_val]
    rw [(conj_inv_conj_eq x.val _).1, (conj_inv_conj_eq x.val _).1, ← add_assoc,
      ← add_assoc (DualWeakBrace.idem x.val), DualWeakBrace.idem_add_comm x.val (-y.val),
      add_assoc (-y.val)]
  fix x := DerivedShelf.ext <| by
    rw [dualWeakBrace_derivedShelf_act_val, ← DualWeakBrace.idem_eq_neg_add,
      DualWeakBrace.idem_add_self]

end DualWeakBraceDerivedShelf

/-- Intended-domain non-vacuity witness: there exists a non-abelian, non-skew dual weak brace $S$
with $|E(S)| \ge 2$ whose braid solution $r_S$ is quasi bijective and quasi left non-degenerate,
satisfies (A), (B), and (C), and yields a nontrivial, non-trivial-action, non-quandle
`QuasiQuandle` on `DerivedShelf r_S`. -/
theorem exists_nontrivial_non_skew_derivedShelf :
    ∃ (S : Type) (_ : DualWeakBrace S),
      Nontrivial S ∧
      (∃ e f : S, e ∈ InverseSemigroup.idempotents S ∧ f ∈ InverseSemigroup.idempotents S ∧
        e ≠ f) ∧
      IsQuasiBijective (WeakBrace.toBraidSolution S) ∧
      IsQuasiLeftNondegenerate (WeakBrace.toBraidSolution S) ∧
      CondA (WeakBrace.toBraidSolution S) ∧
      CondB (WeakBrace.toBraidSolution S) ∧
      CondC (WeakBrace.toBraidSolution S) ∧
      (∃ x y : DerivedShelf (WeakBrace.toBraidSolution S), x ◃ y ≠ y) ∧
      (∃ x : DerivedShelf (WeakBrace.toBraidSolution S),
        ¬ Function.Bijective (Shelf.leftMul x)) := by
  obtain ⟨S, inst, hnt, ⟨e, f, he, hf, hef⟩, ⟨a, b, hab⟩⟩ :=
    DualWeakBrace.exists_nonabelian_non_skew
  refine ⟨S, inst, hnt, ⟨e, f, he, hf, hef⟩,
    dualWeakBrace_isQuasiBijective_toBraidSolution,
    dualWeakBrace_isQuasiLeftNondegenerate_toBraidSolution,
    dualWeakBrace_condA_toBraidSolution,
    dualWeakBrace_condB_toBraidSolution,
    dualWeakBrace_condC_toBraidSolution, ?_, ?_⟩
  · refine ⟨DerivedShelf.ofVal a, DerivedShelf.ofVal b, fun h ↦ hab ?_⟩
    have hval := congrArg DerivedShelf.val h
    rw [dualWeakBrace_derivedShelf_act_val] at hval
    calc a + b = a + (-a + b + a) := by rw [hval]
      _ = DualWeakBrace.idem a + (b + a) := by
          rw [← add_assoc a (-a + b) a, ← add_assoc a (-a) b, ← DualWeakBrace.idem_eq_add_neg,
            add_assoc]
      _ = b + (DualWeakBrace.idem a + a) := by
          rw [← add_assoc, DualWeakBrace.idem_add_comm a b, add_assoc]
      _ = b + a := by rw [DualWeakBrace.idem_add_self]
  · by_cases hef_eq : e + f = f
    · refine ⟨DerivedShelf.ofVal f, fun hbij ↦ hef ?_⟩
      have hact : (DerivedShelf.ofVal f : DerivedShelf (WeakBrace.toBraidSolution S)) ◃
            DerivedShelf.ofVal e =
          DerivedShelf.ofVal f ◃ DerivedShelf.ofVal f := by
        refine DerivedShelf.ext ?_
        rw [dualWeakBrace_derivedShelf_act_val, dualWeakBrace_derivedShelf_act_val,
          WeakBrace.neg_eq_self_of_mem_idempotents hf, WeakBrace.idempotent_add_comm hf e, hef_eq,
          WeakBrace.add_self_of_mem_idempotents hf, WeakBrace.add_self_of_mem_idempotents hf]
      exact congrArg DerivedShelf.val (hbij.1 hact)
    · refine ⟨DerivedShelf.ofVal e, fun hbij ↦ hef_eq ?_⟩
      have hact : (DerivedShelf.ofVal e : DerivedShelf (WeakBrace.toBraidSolution S)) ◃
            DerivedShelf.ofVal (e + f) =
          DerivedShelf.ofVal e ◃ DerivedShelf.ofVal f := by
        refine DerivedShelf.ext ?_
        rw [dualWeakBrace_derivedShelf_act_val, dualWeakBrace_derivedShelf_act_val,
          WeakBrace.neg_eq_self_of_mem_idempotents he, ← add_assoc,
          WeakBrace.add_self_of_mem_idempotents he]
      exact congrArg DerivedShelf.val (hbij.1 hact)

/-! ### 5. Open Question on Quasi Rack Structure of Derived Shelves -/

/-- Question 3.12: does the derived shelf $(X, \triangleright_r)$ associated to every quasi left
non-degenerate and quasi bijective set-theoretic YBE solution $(X, r)$ satisfying conditions (A),
(B), and (C) admit a `QuasiRack` structure whose action is `derivedShelfOp r`? -/
def DerivedShelfQuasiRackQuestion.{u} : Prop :=
  ∀ (X : Type u) (r : X × X → X × X),
    IsQuasiLeftNondegenerate r → IsQuasiBijective r → CondA r → CondB r → CondC r →
      ∃ inst : QuasiRack (DerivedShelf r),
        ∀ x y : DerivedShelf r, inst.act x y = DerivedShelf.ofVal (derivedShelfOp r x.val y.val)

lemma derivedShelfQuasiRackQuestion_def.{u} :
    DerivedShelfQuasiRackQuestion.{u} =
      ∀ (X : Type u) (r : X × X → X × X),
        IsQuasiLeftNondegenerate r → IsQuasiBijective r → CondA r → CondB r → CondC r →
          ∃ inst : QuasiRack (DerivedShelf r),
            ∀ x y : DerivedShelf r,
              inst.act x y = DerivedShelf.ofVal (derivedShelfOp r x.val y.val) := by rfl

@[simp, grind =] lemma derivedShelfQuasiRackQuestion_iff.{u} :
    DerivedShelfQuasiRackQuestion.{u} ↔
      ∀ (X : Type u) (r : X × X → X × X),
        IsQuasiLeftNondegenerate r → IsQuasiBijective r → CondA r → CondB r → CondC r →
          ∃ inst : QuasiRack (DerivedShelf r),
            ∀ x y : DerivedShelf r,
              inst.act x y = DerivedShelf.ofVal (derivedShelfOp r x.val y.val) := by rfl

/-- Equivalent formulation of `DerivedShelfQuasiRackQuestion` directly in terms of commuting
relative inverses for the left translations $y \mapsto x \triangleright_r y$. -/
theorem derivedShelfQuasiRackQuestion_iff_relInv.{u} :
    DerivedShelfQuasiRackQuestion.{u} ↔
      ∀ (X : Type u) (r : X × X → X × X),
        IsQuasiLeftNondegenerate r → IsQuasiBijective r → CondA r → CondB r → CondC r →
          (∀ x : X, Function.HasRelInv (derivedShelfOp r x)) ∧
          (∀ x y : X,
            Function.relIdem (derivedShelfOp r x) ∘ derivedShelfOp r y =
              derivedShelfOp r y ∘ Function.relIdem (derivedShelfOp r x)) := by
  rw [derivedShelfQuasiRackQuestion_iff]
  refine ⟨fun hQ X r hr hbij hA hB hC ↦ ?_, fun hRel X r hr hbij hA hB hC ↦ ?_⟩
  · obtain ⟨inst, hact⟩ := hQ X r hr hbij hA hB hC
    have hmul : ∀ x y : DerivedShelf r,
        @Shelf.leftMul _ inst.toShelf x y = DerivedShelf.ofVal (derivedShelfOp r x.val y.val) :=
      hact
    have hrel : ∀ x : X, Function.IsRelInv (derivedShelfOp r x)
        (fun y ↦ (inst.leftMulInv (DerivedShelf.ofVal x) (DerivedShelf.ofVal y)).val) := by
      intro x
      obtain ⟨h1, h2, h3⟩ := inst.isRelInv_leftMul (DerivedShelf.ofVal x)
      refine ⟨funext fun y ↦ ?_, funext fun y ↦ ?_, funext fun y ↦ ?_⟩
      · simpa only [Function.comp_apply, hmul] using congrArg DerivedShelf.val
          (congr_fun h1 (DerivedShelf.ofVal y))
      · simpa only [Function.comp_apply, hmul] using congrArg DerivedShelf.val
          (congr_fun h2 (DerivedShelf.ofVal y))
      · simpa only [Function.comp_apply, hmul] using congrArg DerivedShelf.val
          (congr_fun h3 (DerivedShelf.ofVal y))
    refine ⟨fun x ↦ ⟨_, hrel x⟩, fun x y ↦ funext fun z ↦ ?_⟩
    rw [Function.comp_apply, Function.comp_apply, ← (hrel x).comp_eq_relIdem]
    simpa only [Function.comp_apply, hmul] using congrArg DerivedShelf.val
      (congr_fun (inst.leftMulIdem_comm (DerivedShelf.ofVal x) (DerivedShelf.ofVal y))
        (DerivedShelf.ofVal z))
  · obtain ⟨hinv, hcomm⟩ := hRel X r hr hbij hA hB hC
    let s := DerivedShelf.shelfOfCondABC hr hA hB hC
    refine ⟨{ toShelf := s
              leftMulInv := fun x y ↦
                DerivedShelf.ofVal (Function.relInv (derivedShelfOp r x.val) y.val)
              isRelInv_leftMul := fun x ↦ ?_
              leftMulIdem_comm := fun x y ↦ funext fun z ↦ DerivedShelf.ext ?_ },
      fun _ _ ↦ rfl⟩
    · obtain ⟨h1, h2, h3⟩ := (hinv x.val).isRelInv_relInv
      exact ⟨funext fun y ↦ DerivedShelf.ext (congr_fun h1 y.val),
        funext fun y ↦ DerivedShelf.ext (congr_fun h2 y.val),
        funext fun y ↦ DerivedShelf.ext (congr_fun h3 y.val)⟩
    · exact congr_fun (hcomm x.val y.val) z.val

end Papers.arxiv_2512_04215
