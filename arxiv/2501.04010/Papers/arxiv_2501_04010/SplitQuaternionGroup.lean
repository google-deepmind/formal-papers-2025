module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Naudts, Jun Zhang, "Pairs of Subspaces,
   Split Quaternions and the Modular Operator", arXiv:2501.04010 (v2),
   https://arxiv.org/abs/2501.04010. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_04010.ComplexifiedHilbert
public import TauCeti.GroupTheory.GroupExtension.UniversalCentralExtension

/-!
# The Order-16 Central Extension Group $\mathbb{G}$ and Table 2 Operator Correspondences

Formalization of Section 3.5 of Jan Naudts and Jun Zhang,
*Pairs of Subspaces, Split Quaternions and the Modular Operator* (`arXiv:2501.04010v2`),
under standard Lean axioms, building on `Papers.arxiv_2501_04010.ComplexifiedHilbert`.

## Main declarations

* `Papers.arxiv_2501_04010.opc`, `Papers.arxiv_2501_04010.opl`,
  `Papers.arxiv_2501_04010.opm`, `Papers.arxiv_2501_04010.opn`,
  `Papers.arxiv_2501_04010.commute_blockOp_zero_opi_opj_opk`.
* `Papers.arxiv_2501_04010.table2_correspondences`,
  `Papers.arxiv_2501_04010.even_ops_adjoint_props`,
  `Papers.arxiv_2501_04010.odd_ops_antilinearAdjoint_eq_self`.
* `Papers.arxiv_2501_04010.antilinearOp_zero_opJ_ne_opk_on_R3`,
  `Papers.arxiv_2501_04010.antilinearOp_zero_opJ_ne_opk_of_nontrivial`,
  `Papers.arxiv_2501_04010.not_isSelfAdjoint_opi_opl_on_R3`,
  `Papers.arxiv_2501_04010.not_isSelfAdjoint_opi_opl_of_nontrivial`.
* `Papers.arxiv_2501_04010.CentralExtGroup`, `Papers.arxiv_2501_04010.centralExtRep`,
  `Papers.arxiv_2501_04010.CentralExtGroup.mulEquivProdDihedral`,
  `Papers.arxiv_2501_04010.CentralExtGroup.dihedralProjHom`,
  `Papers.arxiv_2501_04010.CentralExtGroup.isCentralExtension_dihedralProjHom`,
  `Papers.arxiv_2501_04010.CentralExtGroup.mulEquivCentralTwoProdSplitQuat`,
  `Papers.arxiv_2501_04010.CentralExtGroup.splitQuatSubgroup`,
  `Papers.arxiv_2501_04010.CentralExtGroup.splitQuatProjHom`,
  `Papers.arxiv_2501_04010.CentralExtGroup.isCentralExtension_splitQuatProjHom`,
  `Papers.arxiv_2501_04010.CentralExtGroup.gradingHom`,
  `Papers.arxiv_2501_04010.centralExtRep_injective_iff`,
  `Papers.arxiv_2501_04010.exists_natCard_centralExtSubgroup_eq_sixteen`.

## Source correspondence

Section 3.5, `kms24v5.tex` lines 1486--1680.

## Formalization Notes

* In `kms24v5.tex` line 1499, $\hat k = \mathrm{diag}(1, -1)$ is written as $[0 \cdot\cdot J]$; in
  fact $[0 \cdot\cdot J] = \hat n$ (`opn`) while $\hat k = [1 \cdot\cdot 0]$ as in line 1524 and
  Table 2 (`antilinearOp_zero_opJ_ne_opk_on_R3`, `antilinearOp_zero_opJ_ne_opk_of_nontrivial`).
* In `kms24v5.tex` lines 1554--1556, $\pm[0 : 1] = \pm\hat i$ and $\pm[0 : J] = \pm\hat l$ are
  listed among self-adjoint operators; they satisfy $U^\star = -U$ (skew-adjoint) and are not
  self-adjoint when $V$ is nontrivial (`not_isSelfAdjoint_opi_opl_on_R3`,
  `not_isSelfAdjoint_opi_opl_of_nontrivial`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04010

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

/-! ### Section 3.5: Central Extension Group `𝔾` of Order 16 -/

section CentralExtension
section BlockOps8
/-- Skew-adjoint even generator $\hat l = [[0, 1], [-1, 0]]$ (`\dhat` in `kms24v5.tex`). -/
def opl (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) := blockOp 0 1 (-1) 0
/-- Odd swap generator $\hat n = [[0, 1], [1, 0]]$ (`\hhat` in `kms24v5.tex`). -/
def opn (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) := blockOp 0 1 1 0
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
/-- Central generator $\hat c = \mathrm{diag}(J, J)$ on `WithLp 2 (V × V)`. -/
def opc (J : V →L[ℝ] V) : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) := blockOp J 0 0 J
theorem opc_def (J : V →L[ℝ] V) : opc J = blockOp J 0 0 J := by rfl
@[simp] theorem opc_apply (J : V →L[ℝ] V) (w : WithLp 2 (V × V)) :
    opc J w = WithLp.toLp 2 (J w.fst, J w.snd) := by simp [opc_def]
theorem opl_def : opl V = blockOp 0 1 (-1) 0 := by rfl
@[simp] theorem opl_apply (w : WithLp 2 (V × V)) :
    opl V w = WithLp.toLp 2 (w.snd, -w.fst) := by simp [opl_def]
/-- Odd generator $\hat m = \mathrm{diag}(J, -J)$ on `WithLp 2 (V × V)`. -/
def opm (J : V →L[ℝ] V) : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) := blockOp J 0 0 (-J)
theorem opm_def (J : V →L[ℝ] V) : opm J = blockOp J 0 0 (-J) := by rfl
@[simp] theorem opm_apply (J : V →L[ℝ] V) (w : WithLp 2 (V × V)) :
    opm J w = WithLp.toLp 2 (J w.fst, -(J w.snd)) := by simp [opm_def]
theorem opn_def : opn V = blockOp 0 1 1 0 := by rfl
@[simp] theorem opn_apply (w : WithLp 2 (V × V)) :
    opn V w = WithLp.toLp 2 (w.snd, w.fst) := by simp [opn_def]
/-- Every operator $[A : 0] = \mathrm{diag}(A, J A J)$ commutes with $\hat i$, $\hat j$, and
$\hat k$ for arbitrary $A : V \to_L V$ (`kms24v5.tex`, line 1505). -/
theorem commute_blockOp_zero_opi_opj_opk {J : V →L[ℝ] V} (hJsq : J * J = 1) (A : V →L[ℝ] V) :
    Commute (blockOp A 0 0 (J * A * J)) (opi J) ∧
      Commute (blockOp A 0 0 (J * A * J)) (opj J) ∧
      Commute (blockOp A 0 0 (J * A * J)) (opk V) := by
  have hJv (v : V) : J (J v) = v := congr($(hJsq) v)
  exact ⟨by ext w; exact WithLp.ofLp_injective 2 (Prod.ext (by simp [hJv]) (by simp [hJv])),
    by ext w; exact WithLp.ofLp_injective 2 (Prod.ext (by simp [hJv]) (by simp [hJv])),
    by ext w; exact WithLp.ofLp_injective 2 (Prod.ext (by simp) (by simp))⟩
theorem opc_sq {J : V →L[ℝ] V} (hJsq : J * J = 1) : opc J ^ 2 = 1 := by
  have hJ : J ∘L J = 1 := hJsq; rw [sq, opc_def, blockOp_mul_blockOp]; simp [hJ]
theorem opc_mul_opi {J : V →L[ℝ] V} (hJsq : J * J = 1) : opc J * opi J = opl V := by
  have hJ : J ∘L J = 1 := hJsq; rw [opc_def, opi_def, opl_def, blockOp_mul_blockOp]; simp [hJ]
theorem opc_mul_opk (J : V →L[ℝ] V) : opc J * opk V = opm J := by
  rw [opc_def, opk_def, opm_def, blockOp_mul_blockOp]; simp [one_def]
theorem opc_mul_opj {J : V →L[ℝ] V} (hJsq : J * J = 1) : opc J * opj J = opn V := by
  have hJ : J ∘L J = 1 := hJsq; rw [opc_def, opj_def, opn_def, blockOp_mul_blockOp]; simp [hJ]
end BlockOps8

section Table2AndAdjoints

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (K L : Submodule ℝ V) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : IsCompl K L)

/-- Table 2 correspondences (`\label{table:centex}`, `kms24v5.tex`, lines 1622--1678). -/
theorem table2_correspondences (z : ComplexifiedHilbert K L hKL) :
    let J := opJ K.starProjection L.starProjection
    (complexOp K L hKL J 0 z).toProd = opc J z.toProd ∧
      (complexOp K L hKL 0 J z).toProd = opl V z.toProd ∧
      (antilinearOp K L hKL J 0 z).toProd = opm J z.toProd ∧
      (antilinearOp K L hKL 0 J z).toProd = opn V z.toProd :=
  ⟨WithLp.ofLp_injective 2 <| Prod.ext (by simp [toProd_complexOp_apply])
      (by simp [toProd_complexOp_apply, opJ_apply_opJ_apply K L hKL]),
    WithLp.ofLp_injective 2 <| Prod.ext
      (by simp [toProd_complexOp_apply, opJ_apply_opJ_apply K L hKL])
      (by simp [toProd_complexOp_apply, opJ_apply_opJ_apply K L hKL]),
    WithLp.ofLp_injective 2 <| Prod.ext (by simp [toProd_antilinearOp_apply])
      (by simp [toProd_antilinearOp_apply, opJ_apply_opJ_apply K L hKL]),
    WithLp.ofLp_injective 2 <| Prod.ext
      (by simp [toProd_antilinearOp_apply, opJ_apply_opJ_apply K L hKL])
      (by simp [toProd_antilinearOp_apply, opJ_apply_opJ_apply K L hKL])⟩

/-- Adjoint properties of the 8 even operators (`kms24v5.tex`, lines 1554--1556). -/
theorem even_ops_adjoint_props :
    let J := opJ K.starProjection L.starProjection
    _root_.IsSelfAdjoint (complexOp K L hKL 1 0) ∧
      _root_.IsSelfAdjoint (-complexOp K L hKL 1 0) ∧
      _root_.IsSelfAdjoint (complexOp K L hKL J 0) ∧
      _root_.IsSelfAdjoint (-complexOp K L hKL J 0) ∧
      (complexOp K L hKL 0 1)† = -complexOp K L hKL 0 1 ∧
      (complexOp K L hKL 0 J)† = -complexOp K L hKL 0 J := by
  have hJsa : (opJ K.starProjection L.starProjection)† =
      opJ K.starProjection L.starProjection :=
    adjoint_opJ (isStarProjection_starProjection (U := K)).isSelfAdjoint
      (isStarProjection_starProjection (U := L)).isSelfAdjoint
  have h1sa : (1 : V →L[ℝ] V)† = 1 := by rw [one_def, adjoint_id]
  have h1 : _root_.IsSelfAdjoint (complexOp K L hKL 1 0) := by
    rw [complexOp_one_zero]; exact IsSelfAdjoint.one _
  refine ⟨h1, h1.neg, ?_, ?_, ?_, ?_⟩
  · change (complexOp K L hKL _ 0)† = _; rw [adjoint_complexOp, hJsa]; simp
  · change (-complexOp K L hKL _ 0)† = _; rw [map_neg, adjoint_complexOp, hJsa]; simp
  · rw [adjoint_complexOp, map_zero, h1sa]; ext z <;> simp
  · rw [adjoint_complexOp, map_zero, hJsa]; ext z <;> simp

/-- All 8 odd elements satisfy `antilinearAdjoint T = T` (`kms24v5.tex`, lines 1558--1561). -/
theorem odd_ops_antilinearAdjoint_eq_self :
    let J := opJ K.starProjection L.starProjection
    antilinearAdjoint (antilinearOp K L hKL 1 0) = antilinearOp K L hKL 1 0 ∧
      antilinearAdjoint (antilinearOp K L hKL 0 1) = antilinearOp K L hKL 0 1 ∧
      antilinearAdjoint (antilinearOp K L hKL J 0) = antilinearOp K L hKL J 0 ∧
      antilinearAdjoint (antilinearOp K L hKL 0 J) = antilinearOp K L hKL 0 J := by
  have hJsa : (opJ K.starProjection L.starProjection)† =
      opJ K.starProjection L.starProjection :=
    adjoint_opJ (isStarProjection_starProjection (U := K)).isSelfAdjoint
      (isStarProjection_starProjection (U := L)).isSelfAdjoint
  have h1sa : (1 : V →L[ℝ] V)† = 1 := by rw [one_def, adjoint_id]
  simp [hJsa, h1sa]

end Table2AndAdjoints

section Counterexamples

/-- Concrete counterexample on $\mathbb R^3$ refuting line 1499's $\hat k = [0 \cdot\cdot J]$. -/
theorem antilinearOp_zero_opJ_ne_opk_on_R3 :
    ∃ (K L : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (_ : K.HasOrthogonalProjection)
      (_ : L.HasOrthogonalProjection) (hKL : IsCompl K L)
      (z : ComplexifiedHilbert K L hKL),
      (antilinearOp K L hKL 0 (opJ K.starProjection L.starProjection) z).toProd ≠
        opk (EuclideanSpace ℝ (Fin 3)) z.toProd := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ e₀
  refine ⟨K, Kᗮ, inferInstance, inferInstance, K.isCompl_orthogonal,
    mkComplexified K Kᗮ K.isCompl_orthogonal e₀ 0, fun h ↦ ?_⟩
  rw [(table2_correspondences K Kᗮ K.isCompl_orthogonal _).2.2.2] at h
  have hfst : (0 : EuclideanSpace ℝ (Fin 3)) = e₀ := by simpa using congrArg WithLp.fst h
  have h0 : (0 : ℝ) = 1 := by simpa [e₀] using congrFun (congrArg WithLp.ofLp hfst) 0
  norm_num at h0

/-- General refutation on any nontrivial real Hilbert space $V$ showing
$[0 \cdot\cdot J] = \hat n \ne \hat k$ (`kms24v5.tex`, line 1499). -/
theorem antilinearOp_zero_opJ_ne_opk_of_nontrivial {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V] (K L : Submodule ℝ V)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    ∃ z : ComplexifiedHilbert K L hKL,
      (antilinearOp K L hKL 0 (opJ K.starProjection L.starProjection) z).toProd ≠
        opk V z.toProd := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨mkComplexified K L hKL v 0, fun h ↦ ?_⟩
  rw [(table2_correspondences K L hKL _).2.2.2] at h
  have hfst : (0 : V) = v := by simpa using congrArg WithLp.fst h
  exact hv hfst.symm

/-- Concrete counterexample on $\mathbb R^3$ showing $[0 : 1] = \hat i$ and $[0 : J] = \hat l$ are
not self-adjoint (`kms24v5.tex`, lines 1554--1556). -/
theorem not_isSelfAdjoint_opi_opl_on_R3 :
    ∃ (K L : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) (_ : K.HasOrthogonalProjection)
      (_ : L.HasOrthogonalProjection) (hKL : IsCompl K L),
      ¬ _root_.IsSelfAdjoint (complexOp K L hKL 0 1) ∧
        ¬ _root_.IsSelfAdjoint (complexOp K L hKL 0 (opJ K.starProjection L.starProjection)) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ e₀
  let hKL : IsCompl K Kᗮ := K.isCompl_orthogonal
  refine ⟨K, Kᗮ, inferInstance, inferInstance, hKL, fun hsa ↦ ?_, fun hsa ↦ ?_⟩
  · have h1 : (complexOp K Kᗮ hKL 0 1)† = complexOp K Kᗮ hKL 0 1 := hsa
    rw [(even_ops_adjoint_props K Kᗮ hKL).2.2.2.2.1] at h1
    have hz := congrArg (fun M ↦ (M (mkComplexified K Kᗮ hKL 0
      (opJ K.starProjection Kᗮ.starProjection e₀))).fst) h1
    simp only [neg_apply, fst_neg, complexOp_zero_one_apply, I_smul_mkComplexified,
      opJ_apply_opJ_apply K Kᗮ hKL, fst_mkComplexified] at hz
    have h0 : (-1 : ℝ) = 1 := by simpa [e₀] using congrFun (congrArg WithLp.ofLp hz) 0
    norm_num at h0
  · have h1 : (complexOp K Kᗮ hKL 0 (opJ K.starProjection Kᗮ.starProjection))† =
        complexOp K Kᗮ hKL 0 (opJ K.starProjection Kᗮ.starProjection) := hsa
    rw [(even_ops_adjoint_props K Kᗮ hKL).2.2.2.2.2] at h1
    have hz := congrArg (fun M ↦ (M (mkComplexified K Kᗮ hKL 0 e₀)).fst) h1
    simp only [neg_apply, fst_neg, fst_complexOp_apply, fst_mkComplexified, snd_mkComplexified,
      map_zero, zero_add, opJ_apply_opJ_apply K Kᗮ hKL] at hz
    have h0 : (-1 : ℝ) = 1 := by simpa [e₀] using congrFun (congrArg WithLp.ofLp hz) 0
    norm_num at h0

/-- General refutation on any nontrivial real Hilbert space $V$ showing $[0 : 1] = \hat i$ and
$[0 : J] = \hat l$ are skew-adjoint rather than self-adjoint
(`kms24v5.tex`, lines 1554--1556). -/
theorem not_isSelfAdjoint_opi_opl_of_nontrivial {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V] (K L : Submodule ℝ V)
    [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    ¬ _root_.IsSelfAdjoint (complexOp K L hKL 0 1) ∧
      ¬ _root_.IsSelfAdjoint (complexOp K L hKL 0 (opJ K.starProjection L.starProjection)) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine ⟨fun hsa ↦ ?_, fun hsa ↦ ?_⟩
  · have h1 : (complexOp K L hKL 0 1)† = complexOp K L hKL 0 1 := hsa
    rw [(even_ops_adjoint_props K L hKL).2.2.2.2.1] at h1
    have hz := congrArg (fun M ↦ (M (mkComplexified K L hKL 0
      (opJ K.starProjection L.starProjection v))).fst) h1
    simp only [neg_apply, fst_neg, complexOp_zero_one_apply, I_smul_mkComplexified,
      opJ_apply_opJ_apply K L hKL, fst_mkComplexified] at hz
    have h2v : (2 : ℝ) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_neg_eq.2 hz
    exact hv ((smul_eq_zero.1 h2v).resolve_left two_ne_zero)
  · have h1 : (complexOp K L hKL 0 (opJ K.starProjection L.starProjection))† =
        complexOp K L hKL 0 (opJ K.starProjection L.starProjection) := hsa
    rw [(even_ops_adjoint_props K L hKL).2.2.2.2.2] at h1
    have hz := congrArg (fun M ↦ (M (mkComplexified K L hKL 0 v)).fst) h1
    simp only [neg_apply, fst_neg, fst_complexOp_apply, fst_mkComplexified, snd_mkComplexified,
      map_zero, zero_add, opJ_apply_opJ_apply K L hKL] at hz
    have h2v : (2 : ℝ) • v = 0 := by rw [two_smul]; exact add_eq_zero_iff_neg_eq.2 hz
    exact hv ((smul_eq_zero.1 h2v).resolve_left two_ne_zero)

end Counterexamples

section AbstractCentralExtGroup

/-- Unsigned generator labels $\{\hat{\mathbb I}, \hat i, \hat c, \hat l, \hat k, \hat j, \hat m,
\hat n\}$ for the 16-element group $\mathbb G$. -/
inductive CentralExtGen : Type
  | I | i | c | l | k | j | m | n
  deriving DecidableEq, Repr

/-- The 16-element central extension group $\mathbb G$ (`kms24v5.tex`, line 1562). -/
structure CentralExtGroup : Type where
  /-- Sign bit: `false` for `+`, `true` for `-`. -/
  neg : Bool
  /-- Unsigned generator in `CentralExtGen`. -/
  gen : CentralExtGen
  deriving DecidableEq, Repr

namespace CentralExtGroup

/-- Generator $\hat{\mathbb I} \in \mathbb G$. -/
def eI : CentralExtGroup := ⟨false, .I⟩
/-- Generator $\hat i \in \mathbb G$. -/
def ei : CentralExtGroup := ⟨false, .i⟩
/-- Central generator $\hat c \in \mathbb G$. -/
def ec : CentralExtGroup := ⟨false, .c⟩
/-- Generator $\hat l \in \mathbb G$ (`\dhat`). -/
def el : CentralExtGroup := ⟨false, .l⟩
/-- Generator $\hat k \in \mathbb G$. -/
def ek : CentralExtGroup := ⟨false, .k⟩
/-- Generator $\hat j \in \mathbb G$. -/
def ej : CentralExtGroup := ⟨false, .j⟩
/-- Generator $\hat m \in \mathbb G$. -/
def em : CentralExtGroup := ⟨false, .m⟩
/-- Generator $\hat n \in \mathbb G$ (`\hhat`). -/
def en : CentralExtGroup := ⟨false, .n⟩

instance instNeg : Neg CentralExtGroup := ⟨fun g ↦ ⟨!g.neg, g.gen⟩⟩
@[simp] theorem neg_neg_self (g : CentralExtGroup) : -(-g) = g := by cases g; simp [Neg.neg]

/-- Canonical coordinates in `Multiplicative (ZMod 2) × DihedralGroup 4` for $g \in \mathbb G$. -/
def toPair : CentralExtGroup → Multiplicative (ZMod 2) × DihedralGroup 4
  | ⟨false, .I⟩ => (1, .r 0) | ⟨false, .i⟩ => (1, .r 1)
  | ⟨true, .I⟩ => (1, .r 2) | ⟨true, .i⟩ => (1, .r 3)
  | ⟨false, .k⟩ => (1, .sr 0) | ⟨false, .j⟩ => (1, .sr 1)
  | ⟨true, .k⟩ => (1, .sr 2) | ⟨true, .j⟩ => (1, .sr 3)
  | ⟨false, .c⟩ => (Multiplicative.ofAdd 1, .r 0) | ⟨false, .l⟩ => (Multiplicative.ofAdd 1, .r 1)
  | ⟨true, .c⟩ => (Multiplicative.ofAdd 1, .r 2) | ⟨true, .l⟩ => (Multiplicative.ofAdd 1, .r 3)
  | ⟨false, .m⟩ => (Multiplicative.ofAdd 1, .sr 0) | ⟨false, .n⟩ => (Multiplicative.ofAdd 1, .sr 1)
  | ⟨true, .m⟩ => (Multiplicative.ofAdd 1, .sr 2) | ⟨true, .n⟩ => (Multiplicative.ofAdd 1, .sr 3)

/-- Inverse coordinate map `Multiplicative (ZMod 2) × DihedralGroup 4 → CentralExtGroup`. -/
def ofPair : Multiplicative (ZMod 2) × DihedralGroup 4 → CentralExtGroup
  | (u, .r a) =>
      if u = 1 then if a = 0 then eI else if a = 1 then ei else if a = 2 then -eI else -ei
      else if a = 0 then ec else if a = 1 then el else if a = 2 then -ec else -el
  | (u, .sr a) =>
      if u = 1 then if a = 0 then ek else if a = 1 then ej else if a = 2 then -ek else -ej
      else if a = 0 then em else if a = 1 then en else if a = 2 then -em else -en

/-- Canonical bijection $\mathbb G \simeq \mathbb Z_2 \times D_4$. -/
def equivProdDihedral : CentralExtGroup ≃ Multiplicative (ZMod 2) × DihedralGroup 4 where
  toFun := toPair
  invFun := ofPair
  left_inv g := by rcases g with ⟨b, gen⟩; cases b <;> cases gen <;> rfl
  right_inv := by decide

instance instFintype : Fintype CentralExtGroup := Fintype.ofEquiv _ equivProdDihedral.symm
theorem card_eq_sixteen : Fintype.card CentralExtGroup = 16 := by
  rw [Fintype.card_congr equivProdDihedral]; decide

instance instGroup : Group CentralExtGroup where
  one := eI
  mul x y := ofPair (toPair x * toPair y)
  inv x := ofPair (toPair x)⁻¹
  one_mul x := by revert x; decide
  mul_one x := by revert x; decide
  mul_assoc x y z := by
    change equivProdDihedral.symm
      (equivProdDihedral (equivProdDihedral.symm (equivProdDihedral x * equivProdDihedral y)) *
        equivProdDihedral z) =
      equivProdDihedral.symm (equivProdDihedral x *
        equivProdDihedral (equivProdDihedral.symm (equivProdDihedral y * equivProdDihedral z)))
    simp [mul_assoc]
  inv_mul_cancel x := by revert x; decide

theorem one_eq_eI : (1 : CentralExtGroup) = eI := by rfl

/-- Canonical group isomorphism $\mathbb G \simeq^* \mathbb Z_2 \times D_4$. -/
def mulEquivProdDihedral :
    CentralExtGroup ≃* Multiplicative (ZMod 2) × DihedralGroup 4 where
  toEquiv := equivProdDihedral
  map_mul' x y := equivProdDihedral.apply_symm_apply (toPair x * toPair y)

/-- Canonical projection $\mathbb G \to^* D_4$ onto the dihedral quotient. -/
def dihedralProjHom : CentralExtGroup →* DihedralGroup 4 where
  toFun g := (toPair g).2
  map_one' := rfl
  map_mul' x y := by
    change (mulEquivProdDihedral (x * y)).2 =
      (mulEquivProdDihedral x).2 * (mulEquivProdDihedral y).2
    rw [map_mul, Prod.snd_mul]

/-- The projection $\mathbb G \to^* D_4$ is a central extension (`kms24v5.tex`, Section 3.5). -/
theorem isCentralExtension_dihedralProjHom : dihedralProjHom.IsCentralExtension where
  surjective d := ⟨ofPair (1, d), congrArg Prod.snd (equivProdDihedral.apply_symm_apply (1, d))⟩
  ker_le_center g hg := by
    have hg2 : (toPair g).2 = 1 := hg
    refine Subgroup.mem_center_iff.2 fun x ↦ equivProdDihedral.injective ?_
    change toPair (x * g) = toPair (g * x)
    have hmul (u v : CentralExtGroup) : toPair (u * v) = toPair u * toPair v :=
      mulEquivProdDihedral.map_mul u v
    rw [hmul, hmul]
    exact Prod.ext (mul_comm _ _) (by rw [Prod.snd_mul, Prod.snd_mul, hg2, mul_one, one_mul])

/-- Complete $8 \times 8$ reduced group multiplication table for $\mathbb G$
(`kms24v5.tex`, Table 1). -/
theorem mul_table :
    let gens : Fin 8 → CentralExtGroup := ![eI, ei, ec, el, ek, ej, em, en]
    let tbl : Fin 8 → Fin 8 → CentralExtGroup :=
      ![![eI, ei, ec, el, ek, ej, em, en],
        ![ei, -eI, el, -ec, -ej, ek, -en, em],
        ![ec, el, eI, ei, em, en, ek, ej],
        ![el, -ec, ei, -eI, -en, em, -ej, ek],
        ![ek, ej, em, en, eI, ei, ec, el],
        ![ej, -ek, en, -em, -ei, eI, -el, ec],
        ![em, en, ek, ej, ec, el, eI, ei],
        ![en, -em, ej, -ek, -el, ec, -ei, eI]]
    ∀ a b : Fin 8, gens a * gens b = tbl a b := by decide
theorem neg_eq_neg_eI_mul (g : CentralExtGroup) : -g = (-eI) * g := by revert g; decide
private def isOddGen : CentralExtGen → Bool
  | .I | .i | .c | .l => false | .k | .j | .m | .n => true
/-- The $\mathbb Z_2$-grading homomorphism $\mathbb G \to \mathbb Z_2$ (`kms24v5.tex`,
lines 1600--1601). -/
def gradingHom : CentralExtGroup →* Multiplicative (ZMod 2) :=
  ⟨⟨fun g ↦ if isOddGen g.gen then Multiplicative.ofAdd 1 else 1, rfl⟩, by decide⟩
theorem even_elements_eq :
    {g : CentralExtGroup | gradingHom g = 1} = {eI, -eI, ei, -ei, ec, -ec, el, -el} := by
  ext g; revert g; decide
theorem odd_elements_eq :
    {g : CentralExtGroup | gradingHom g = Multiplicative.ofAdd 1} =
      {en, -en, ej, -ej, em, -em, ek, -ek} := by
  ext g; revert g; decide
/-- Central-factor projection $\mathbb G \to \mathbb Z_2$ with kernel $\mathbb N$. -/
def cProjHom : CentralExtGroup →* Multiplicative (ZMod 2) :=
  ⟨⟨fun g ↦ (toPair g).1, rfl⟩, by decide⟩
/-- Normal split-quaternion subgroup $\mathbb N \trianglelefteq \mathbb G$ (`kms24v5.tex`,
lines 1602--1606). -/
def splitQuatSubgroup : Subgroup CentralExtGroup := cProjHom.ker
scoped instance instNormalSplitQuatSubgroup : splitQuatSubgroup.Normal := cProjHom.normal_ker
theorem carrier_splitQuatSubgroup :
    (splitQuatSubgroup : Set CentralExtGroup) = {eI, -eI, ei, -ei, ej, -ej, ek, -ek} := by
  ext g; change cProjHom g = 1 ↔ _; revert g; decide
/-- Group isomorphism $\mathbb N \simeq^* D_4$. -/
def splitQuatSubgroupEquivDihedral : splitQuatSubgroup ≃* DihedralGroup 4 :=
  have hmul : ∀ x y : CentralExtGroup, (toPair (x * y)).2 = (toPair x).2 * (toPair y).2 := by decide
  MulEquiv.ofBijective
    ({ toFun x := (toPair x.1).2, map_one' := rfl, map_mul' := fun ⟨x, _⟩ ⟨y, _⟩ ↦ hmul x y } :
      splitQuatSubgroup →* DihedralGroup 4)
    ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ hxy ↦ Subtype.ext <| equivProdDihedral.injective <|
        Prod.ext (hx.trans hy.symm) hxy,
      fun d ↦ ⟨⟨ofPair (1, d), show cProjHom (ofPair (1, d)) = 1 by revert d; decide⟩,
        show (toPair (ofPair (1, d))).2 = d by revert d; decide⟩⟩
theorem ec_mem_center : ec ∈ Subgroup.center CentralExtGroup :=
  Subgroup.mem_center_iff.2 (by decide)
/-- Order-2 central subgroup $\{\hat{\mathbb I}, \hat c\} \le \mathbb G$. -/
def centralTwoSubgroup : Subgroup CentralExtGroup := Subgroup.zpowers ec
theorem carrier_centralTwoSubgroup : (centralTwoSubgroup : Set CentralExtGroup) = {eI, ec} := by
  ext g
  simp only [centralTwoSubgroup, SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨k, rfl⟩; rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [show m + m = 2 * m by ring, zpow_mul, (by decide : ec ^ (2 : ℤ) = 1), one_zpow]; rfl
    · right; rw [zpow_add, zpow_mul, (by decide : ec ^ (2 : ℤ) = 1), one_zpow, one_mul, zpow_one]
  · rcases h with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, zpow_one ec⟩

theorem centralTwoSubgroup_inf_and_sup_splitQuatSubgroup :
    centralTwoSubgroup ⊓ splitQuatSubgroup = ⊥ ∧
      centralTwoSubgroup ⊔ splitQuatSubgroup = ⊤ := by
  have hprod : ∀ x : CentralExtGroup, ec * (ec * x) = x := by decide
  have hcproj : ∀ x : CentralExtGroup, cProjHom x ≠ 1 → cProjHom (ec * x) = 1 := by decide
  refine ⟨eq_bot_iff.2 fun g ⟨hg1, hg2⟩ ↦ ?_, eq_top_iff.2 fun g _ ↦ ?_⟩
  · have h1 : g ∈ ({eI, ec} : Set CentralExtGroup) := carrier_centralTwoSubgroup ▸ hg1
    have h2 : g ∈ ({eI, -eI, ei, -ei, ej, -ej, ek, -ek} : Set CentralExtGroup) :=
      carrier_splitQuatSubgroup ▸ hg2
    rcases h1 with rfl | rfl; · exact Subgroup.mem_bot.2 rfl
    exfalso; revert h2; decide
  · by_cases hc : cProjHom g = 1
    · exact Subgroup.mem_sup_right hc
    · exact hprod g ▸ (centralTwoSubgroup ⊔ splitQuatSubgroup).mul_mem
        (Subgroup.mem_sup_left (Subgroup.mem_zpowers ec)) (Subgroup.mem_sup_right (hcproj g hc))

private def centralTwoProdSplitQuatMulEquiv :
    centralTwoSubgroup × splitQuatSubgroup ≃* CentralExtGroup where
  toFun p := (p.1 : CentralExtGroup) * (p.2 : CentralExtGroup)
  invFun g :=
    if hc : cProjHom g = 1 then
      (⟨1, centralTwoSubgroup.one_mem⟩, ⟨g, hc⟩)
    else
      (⟨ec, Subgroup.mem_zpowers ec⟩,
        ⟨ec * g, show cProjHom (ec * g) = 1 by revert g hc; decide⟩)
  left_inv := by
    rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have ha' : a ∈ ({eI, ec} : Set CentralExtGroup) := carrier_centralTwoSubgroup ▸ ha
    have hb1 : cProjHom b = 1 := hb
    rcases ha' with rfl | rfl
    · have h1b : cProjHom (eI * b) = 1 := by
        change cProjHom (1 * b) = 1; rw [one_mul]; exact hb1
      simp only [h1b, ↓reduceDIte]
      exact Prod.ext (Subtype.ext rfl) (Subtype.ext (one_mul b))
    · have hecb : cProjHom (ec * b) ≠ 1 := by
        rw [map_mul, hb1, mul_one]; decide
      have hprod : ∀ x : CentralExtGroup, ec * (ec * x) = x := by decide
      simp only [hecb, ↓reduceDIte]
      exact Prod.ext (Subtype.ext rfl) (Subtype.ext (hprod b))
  right_inv g := by
    by_cases hc : cProjHom g = 1
    · simp [hc]
    · simp only [hc, ↓reduceDIte]
      have hprod : ∀ x : CentralExtGroup, ec * (ec * x) = x := by decide
      exact hprod g
  map_mul' p q := by
    have hcomm : ∀ (a₂ : centralTwoSubgroup) (b₁ : splitQuatSubgroup),
        (b₁ : CentralExtGroup) * (a₂ : CentralExtGroup) =
          (a₂ : CentralExtGroup) * (b₁ : CentralExtGroup) := by
      rintro ⟨a₂, ha₂⟩ ⟨b₁, _⟩
      have ha₂' : a₂ ∈ ({eI, ec} : Set CentralExtGroup) := carrier_centralTwoSubgroup ▸ ha₂
      rcases ha₂' with rfl | rfl
      · change b₁ * 1 = 1 * b₁; rw [mul_one, one_mul]
      · change b₁ * ec = ec * b₁
        exact Subgroup.mem_center_iff.1 ec_mem_center b₁
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
    rw [← mul_assoc, mul_assoc (p.1 : CentralExtGroup), (hcomm q.1 p.2).symm, ← mul_assoc,
      mul_assoc]

/-- Direct-product decomposition $\mathbb G \simeq^* \{\hat{\mathbb I}, \hat c\} \times \mathbb N$
(`kms24v5.tex`, lines 1602--1606). -/
def mulEquivCentralTwoProdSplitQuat :
    CentralExtGroup ≃* centralTwoSubgroup × splitQuatSubgroup :=
  centralTwoProdSplitQuatMulEquiv.symm

/-- Quotient projection $\mathbb G \to^* \mathbb N$ realizing $\mathbb G$ as a central
extension of the split-quaternion group $\mathbb N$ (`kms24v5.tex`, lines 1607--1609). -/
def splitQuatProjHom : CentralExtGroup →* splitQuatSubgroup where
  toFun g :=
    ⟨ofPair (1, (toPair g).2),
      show cProjHom (ofPair (1, (toPair g).2)) = 1 by revert g; decide⟩
  map_one' := rfl
  map_mul' x y := Subtype.ext (by revert x y; decide)

/-- The kernel of `splitQuatProjHom` is the order-2 central subgroup
$\{\hat{\mathbb I}, \hat c\}$ (`kms24v5.tex`, lines 1607--1609). -/
theorem ker_splitQuatProjHom : splitQuatProjHom.ker = centralTwoSubgroup := by
  ext g
  have hmem : g ∈ centralTwoSubgroup ↔ g ∈ ({eI, ec} : Set CentralExtGroup) :=
    carrier_centralTwoSubgroup ▸ Iff.rfl
  rw [hmem, MonoidHom.mem_ker, Subtype.ext_iff]
  clear hmem
  change (splitQuatProjHom g).1 = eI ↔ g ∈ ({eI, ec} : Set CentralExtGroup)
  revert g; decide

/-- The quotient projection $\mathbb G \to^* \mathbb N$ is a central extension
(`kms24v5.tex`, lines 1607--1609). -/
theorem isCentralExtension_splitQuatProjHom : splitQuatProjHom.IsCentralExtension where
  surjective n := by
    refine ⟨n.1, Subtype.ext ?_⟩
    have hn : cProjHom n.1 = 1 := n.2
    change ofPair (1, (toPair n.1).2) = n.1
    have hp : (1, (toPair n.1).2) = toPair n.1 := Prod.ext hn.symm rfl
    rw [hp]
    exact equivProdDihedral.left_inv n.1
  ker_le_center := by
    rw [ker_splitQuatProjHom]
    intro g hg
    rw [← SetLike.mem_coe, carrier_centralTwoSubgroup] at hg
    rcases hg with rfl | rfl
    · exact (Subgroup.center CentralExtGroup).one_mem
    · exact ec_mem_center

/-- Exact element-order classification in $\mathbb G$ (`kms24v5.tex`, lines 1611--1612). -/
theorem orderOf_classification (g : CentralExtGroup) :
    (orderOf g = 4 ↔ g ∈ ({ei, -ei, el, -el} : Set CentralExtGroup)) ∧
      (orderOf g = 2 ↔ g ≠ 1 ∧ g ∉ ({ei, -ei, el, -el} : Set CentralExtGroup)) := by
  have hord (x : CentralExtGroup) :
      orderOf x = if x = 1 then 1
        else if decide (x = ei ∨ x = -ei ∨ x = el ∨ x = -el) then 4 else 2 := by
    by_cases hx1 : x = 1
    · subst hx1; simp
    · by_cases hx4 : x = ei ∨ x = -ei ∨ x = el ∨ x = -el
      · simp only [hx1, hx4, decide_true, ↓reduceIte]
        exact @orderOf_eq_prime_pow _ _ x 1 2 ⟨Nat.prime_two⟩
          (by revert x hx4; decide) (by revert x hx4; decide)
      · simp only [hx1, hx4, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact @orderOf_eq_prime _ _ x 2 ⟨Nat.prime_two⟩ (by revert x hx1 hx4; decide) hx1
  rw [hord g]; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; revert g; decide

private lemma carrier_zpowers_of_order_four {x : CentralExtGroup} (h4 : x ^ (4 : ℤ) = 1)
    (h2 : x ^ (2 : ℤ) = -eI) (h3 : x ^ (3 : ℤ) = -x) :
    ((Subgroup.zpowers x : Subgroup CentralExtGroup) : Set CentralExtGroup) =
      {eI, x, -eI, -x} := by
  ext g; simp only [SetLike.mem_coe, Subgroup.mem_zpowers_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨k, rfl⟩
    have hmod : x ^ k = x ^ (k % 4) := by
      conv_lhs => rw [← Int.emod_add_mul_ediv k 4]
      rw [zpow_add, zpow_mul, h4, one_zpow, mul_one]
    rw [hmod]
    have hk0 : 0 ≤ k % 4 := Int.emod_nonneg k (by decide)
    have hk4 : k % 4 < 4 := Int.emod_lt_of_pos k (by decide)
    interval_cases k % 4
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (zpow_one x))
    · exact Or.inr (Or.inr (Or.inl h2))
    · exact Or.inr (Or.inr (Or.inr h3))
  · rcases h with h | h | h | h
    · exact ⟨0, h.symm⟩
    · exact ⟨1, (zpow_one x).trans h.symm⟩
    · exact ⟨2, h2.trans h.symm⟩
    · exact ⟨3, h3.trans h.symm⟩

theorem cyclic_subgroups_ei_and_el :
    ((Subgroup.zpowers ei : Subgroup CentralExtGroup) : Set CentralExtGroup) =
        {eI, ei, -eI, -ei} ∧
      Nat.card (Subgroup.zpowers ei) = 4 ∧
      ((Subgroup.zpowers el : Subgroup CentralExtGroup) : Set CentralExtGroup) =
        {eI, el, -eI, -el} ∧
      Nat.card (Subgroup.zpowers el) = 4 :=
  ⟨carrier_zpowers_of_order_four (by decide) (by decide) (by decide),
    by rw [Nat.card_zpowers, (orderOf_classification ei).1.2 (Or.inl rfl)],
    carrier_zpowers_of_order_four (by decide) (by decide) (by decide),
    by rw [Nat.card_zpowers, (orderOf_classification el).1.2 (Or.inr (Or.inr (Or.inl rfl)))]⟩

private def mkDihedralMap (rGen sGen : CentralExtGroup) : DihedralGroup 4 → CentralExtGroup
  | .r a => if a = 0 then eI else if a = 1 then rGen else if a = 2 then -eI else -rGen
  | .sr a => if a = 0 then sGen else if a = 1 then sGen * rGen else if a = 2 then -sGen
      else -(sGen * rGen)

/-- Second split-quaternion embedding $D_4 \hookrightarrow \mathbb G$ (`kms24v5.tex`, line 1615). -/
def dihedralHom2 : DihedralGroup 4 →* CentralExtGroup := ⟨⟨mkDihedralMap ei em, rfl⟩, by decide⟩
/-- Third split-quaternion embedding $D_4 \hookrightarrow \mathbb G$ (`kms24v5.tex`, line 1616). -/
def dihedralHom3 : DihedralGroup 4 →* CentralExtGroup := ⟨⟨mkDihedralMap el em, rfl⟩, by decide⟩
/-- Fourth split-quaternion embedding $D_4 \hookrightarrow \mathbb G$ (`kms24v5.tex`, line 1617). -/
def dihedralHom4 : DihedralGroup 4 →* CentralExtGroup := ⟨⟨mkDihedralMap el ek, rfl⟩, by decide⟩

/-- The four order-8 split-quaternion ($D_4$) subgroups of $\mathbb G$ (`kms24v5.tex`,
lines 1613--1618). -/
theorem four_splitQuat_subgroups :
    ((splitQuatSubgroup : Set CentralExtGroup) = {eI, -eI, ei, -ei, ej, -ej, ek, -ek} ∧
        Nonempty (splitQuatSubgroup ≃* DihedralGroup 4)) ∧
      ((dihedralHom2.range : Set CentralExtGroup) = {eI, -eI, ei, -ei, em, -em, en, -en} ∧
        Nonempty (dihedralHom2.range ≃* DihedralGroup 4)) ∧
      ((dihedralHom3.range : Set CentralExtGroup) = {eI, -eI, el, -el, ej, -ej, em, -em} ∧
        Nonempty (dihedralHom3.range ≃* DihedralGroup 4)) ∧
      ((dihedralHom4.range : Set CentralExtGroup) = {eI, -eI, el, -el, ek, -ek, en, -en} ∧
        Nonempty (dihedralHom4.range ≃* DihedralGroup 4)) :=
  ⟨⟨carrier_splitQuatSubgroup, ⟨splitQuatSubgroupEquivDihedral⟩⟩,
    ⟨by ext g; change (∃ d, dihedralHom2 d = g) ↔ _; revert g; decide,
      ⟨(MulEquiv.ofBijective dihedralHom2.rangeRestrict
        ⟨fun x y h ↦ (by decide : Function.Injective dihedralHom2) (congrArg Subtype.val h),
          dihedralHom2.rangeRestrict_surjective⟩).symm⟩⟩,
    ⟨by ext g; change (∃ d, dihedralHom3 d = g) ↔ _; revert g; decide,
      ⟨(MulEquiv.ofBijective dihedralHom3.rangeRestrict
        ⟨fun x y h ↦ (by decide : Function.Injective dihedralHom3) (congrArg Subtype.val h),
          dihedralHom3.rangeRestrict_surjective⟩).symm⟩⟩,
    ⟨by ext g; change (∃ d, dihedralHom4 d = g) ↔ _; revert g; decide,
      ⟨(MulEquiv.ofBijective dihedralHom4.rangeRestrict
        ⟨fun x y h ↦ (by decide : Function.Injective dihedralHom4) (congrArg Subtype.val h),
          dihedralHom4.rangeRestrict_surjective⟩).symm⟩⟩⟩

end CentralExtGroup

end AbstractCentralExtGroup

section CentralExtRepresentation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (K L : Submodule ℝ V) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : IsCompl K L)

private def opcZModHom :
    Multiplicative (ZMod 2) →* (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V))ˣ where
  toFun u :=
    let J := opJ K.starProjection L.starProjection
    if u = 1 then 1
    else ⟨opc J, opc J, by rw [← sq]; exact opc_sq (opJ_mul_opJ_eq_one K L hKL),
      by rw [← sq]; exact opc_sq (opJ_mul_opJ_eq_one K L hKL)⟩
  map_one' := rfl
  map_mul' u v := by
    fin_cases u <;> fin_cases v <;> ext1
    · rfl
    · exact (one_mul _).symm
    · exact (mul_one _).symm
    · change (1 : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V)) = opc _ * opc _
      rw [← sq]; exact (opc_sq (opJ_mul_opJ_eq_one K L hKL)).symm

@[simp] private lemma val_opcZModHom_one : (opcZModHom K L hKL 1).val = 1 := rfl
@[simp] private lemma val_opcZModHom_ofAdd_one :
    (opcZModHom K L hKL (Multiplicative.ofAdd 1)).val =
      opc (opJ K.starProjection L.starProjection) := rfl

/-- Canonical operator representation $\mathbb G \to \mathrm{GL}_{\mathbb R}(V \times V)$ of the
16-element central extension group (`kms24v5.tex`, lines 1554--1562 & Table 2). -/
def centralExtRep : CentralExtGroup →* (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V))ˣ where
  toFun g :=
    opcZModHom K L hKL (CentralExtGroup.toPair g).1 *
      dihedralSplitQuatRep (opJ K.starProjection L.starProjection)
        (opJ_mul_opJ_eq_one K L hKL) (CentralExtGroup.toPair g).2
  map_one' := by ext1; simp [CentralExtGroup.one_eq_eI, CentralExtGroup.eI, CentralExtGroup.toPair]
  map_mul' x y := by
    let J := opJ K.starProjection L.starProjection
    have hJsq := opJ_mul_opJ_eq_one K L hKL
    have hcomm (u : Multiplicative (ZMod 2)) (d : DihedralGroup 4) :
        dihedralSplitQuatRep J hJsq d * opcZModHom K L hKL u =
          opcZModHom K L hKL u * dihedralSplitQuatRep J hJsq d := by
      apply Units.ext; fin_cases u
      · exact (Commute.one_right _).eq
      · have h3 := commute_blockOp_zero_opi_opj_opk hJsq J
        have hJJJ : J * J * J = J := by rw [hJsq, one_mul]
        rw [hJJJ, ← opc_def] at h3
        have hcd (w : DihedralGroup 4) :
            Commute (opc J) (dihedralSplitQuatRep J hJsq w).val := by
          rcases w with a | a <;> fin_cases a
          · exact (val_dihedralSplitQuatRep_r_zero J hJsq).symm ▸ Commute.one_right _
          · exact (val_dihedralSplitQuatRep_r_one J hJsq).symm ▸ h3.1
          · exact (val_dihedralSplitQuatRep_r_two J hJsq).symm ▸ (Commute.one_right _).neg_right
          · exact (val_dihedralSplitQuatRep_r_three J hJsq).symm ▸ h3.1.neg_right
          · exact (val_dihedralSplitQuatRep_sr_zero J hJsq).symm ▸ h3.2.2
          · exact (val_dihedralSplitQuatRep_sr_one J hJsq).symm ▸ h3.2.1
          · exact (val_dihedralSplitQuatRep_sr_two J hJsq).symm ▸ h3.2.2.neg_right
          · exact (val_dihedralSplitQuatRep_sr_three J hJsq).symm ▸ h3.2.1.neg_right
        have hu : (opcZModHom K L hKL (Multiplicative.ofAdd (1 : ZMod 2))).val = opc J := rfl
        change (dihedralSplitQuatRep J hJsq d).val *
            (opcZModHom K L hKL (Multiplicative.ofAdd (1 : ZMod 2))).val =
          (opcZModHom K L hKL (Multiplicative.ofAdd (1 : ZMod 2))).val *
            (dihedralSplitQuatRep J hJsq d).val
        rw [hu]; exact (hcd d).symm.eq
    have hp : CentralExtGroup.toPair (x * y) =
        CentralExtGroup.toPair x * CentralExtGroup.toPair y := by revert x y; decide
    have mul4 (a b c d : (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V))ˣ) (h : b * c = c * b) :
        (a * c) * (b * d) = (a * b) * (c * d) := by
      rw [mul_assoc, ← mul_assoc c, ← h, mul_assoc b, ← mul_assoc]
    rw [hp, Prod.fst_mul, Prod.snd_mul, map_mul, map_mul]; exact mul4 _ _ _ _ (hcomm _ _)

/-- Subgroup $\mathbb G \le \mathrm{GL}_{\mathbb R}(V \times V)$ generated by the 16 operators. -/
def centralExtSubgroup : Subgroup (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V))ˣ :=
  (centralExtRep K L hKL).range

theorem val_centralExtRep_generators :
    let J := opJ K.starProjection L.starProjection
    let ρ := fun g ↦ (centralExtRep K L hKL g).val
    ρ .eI = opIhat V ∧ ρ .ei = opi J ∧ ρ .ec = opc J ∧ ρ .el = opl V ∧
      ρ .ek = opk V ∧ ρ .ej = opj J ∧ ρ .em = opm J ∧ ρ .en = opn V ∧
      ∀ g : CentralExtGroup, ρ (-g) = -ρ g := by
  have hJsq := opJ_mul_opJ_eq_one K L hKL
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [centralExtRep, CentralExtGroup.eI, CentralExtGroup.toPair]
  · simp [centralExtRep, CentralExtGroup.ei, CentralExtGroup.toPair]
  · simp [centralExtRep, CentralExtGroup.ec, CentralExtGroup.toPair]
  · simp [centralExtRep, CentralExtGroup.el, CentralExtGroup.toPair, opc_mul_opi hJsq]
  · simp [centralExtRep, CentralExtGroup.ek, CentralExtGroup.toPair]
  · simp [centralExtRep, CentralExtGroup.ej, CentralExtGroup.toPair]
  · simp [centralExtRep, CentralExtGroup.em, CentralExtGroup.toPair, opc_mul_opk]
  · simp [centralExtRep, CentralExtGroup.en, CentralExtGroup.toPair, opc_mul_opj hJsq]
  · intro g; change (centralExtRep K L hKL (-g)).val = -(centralExtRep K L hKL g).val
    rw [CentralExtGroup.neg_eq_neg_eI_mul, map_mul, Units.val_mul]
    have hneg1 : (centralExtRep K L hKL (-CentralExtGroup.eI)).val = -1 := by
      have hp : CentralExtGroup.toPair (-CentralExtGroup.eI) = (1, .r 2) := rfl
      simp only [centralExtRep, MonoidHom.coe_mk, OneHom.coe_mk, hp, Units.val_mul,
        val_opcZModHom_one, one_mul, val_dihedralSplitQuatRep_r_two]
    rw [hneg1, neg_one_mul]

/-- Sharp faithfulness criterion: `centralExtRep K L hKL` is injective iff $K \ne \bot$ and
$L \ne \bot$. -/
theorem centralExtRep_injective_iff :
    Function.Injective (centralExtRep K L hKL) ↔ K ≠ ⊥ ∧ L ≠ ⊥ := by
  obtain ⟨hI, hi, hc, hl, hk, hj, hm, hn, hneg⟩ := val_centralExtRep_generators K L hKL
  dsimp only [CentralExtGroup.eI, CentralExtGroup.ei, CentralExtGroup.ec, CentralExtGroup.el,
    CentralExtGroup.ek, CentralExtGroup.ej, CentralExtGroup.em,
    CentralExtGroup.en] at hI hi hc hl hk hj hm hn hneg
  constructor
  · intro hinj; refine ⟨fun hKb ↦ ?_, fun hLb ↦ ?_⟩
    · have hLt : L = ⊤ := by have := hKL.codisjoint.eq_top; rwa [hKb, bot_sup_eq] at this
      have hJneg1 : opJ K.starProjection L.starProjection = -1 := by
        ext v
        have hle := inner_opJ_self_nonpos_of_mem_right K L hKL (hLt.ge Submodule.mem_top :
          v + opJ K.starProjection L.starProjection v ∈ L)
        have hJu : opJ K.starProjection L.starProjection
            (v + opJ K.starProjection L.starProjection v) =
            v + opJ K.starProjection L.starProjection v := by
          rw [map_add, opJ_apply_opJ_apply K L hKL, add_comm]
        rw [hJu] at hle
        exact eq_neg_of_add_eq_zero_right
          (inner_self_eq_zero.1 (le_antisymm hle real_inner_self_nonneg))
      have heq : centralExtRep K L hKL (-CentralExtGroup.ec) =
          centralExtRep K L hKL CentralExtGroup.eI := by
        apply Units.ext; dsimp only [CentralExtGroup.ec, CentralExtGroup.eI]
        rw [hneg, hc, hI, opIhat_eq_one, opc_def, hJneg1, ← blockOp_neg, neg_neg, neg_zero,
          blockOp_one]
      exact absurd (hinj heq) (by decide)
    · have hKt : K = ⊤ := by have := hKL.codisjoint.eq_top; rwa [hLb, sup_bot_eq] at this
      have hJ1 : opJ K.starProjection L.starProjection = 1 := by
        ext v
        have hge := inner_opJ_self_nonneg_of_mem_left K L hKL (hKt.ge Submodule.mem_top :
          v - opJ K.starProjection L.starProjection v ∈ K)
        have hJw : opJ K.starProjection L.starProjection
            (v - opJ K.starProjection L.starProjection v) =
            -(v - opJ K.starProjection L.starProjection v) := by
          rw [map_sub, opJ_apply_opJ_apply K L hKL, neg_sub]
        rw [hJw, inner_neg_left, neg_nonneg] at hge
        exact (sub_eq_zero.1 (inner_self_eq_zero.1 (le_antisymm hge real_inner_self_nonneg))).symm
      have heq : centralExtRep K L hKL CentralExtGroup.ec =
          centralExtRep K L hKL CentralExtGroup.eI := by
        apply Units.ext; dsimp only [CentralExtGroup.ec, CentralExtGroup.eI]
        rw [hc, hI, opIhat_eq_one, opc_def, hJ1, blockOp_one]
      exact absurd (hinj heq) (by decide)
  · rintro ⟨hKne, hLne⟩
    obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
    obtain ⟨z, hzL, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hLne
    have h01 : (0 : V →L[ℝ] V) ≠ 1 := fun h ↦ hy0 (by simpa using congr($h.symm y))
    have hneg11 : (-1 : V →L[ℝ] V) ≠ 1 := fun h ↦ by
      have h2y : (2 : ℝ) • y = 0 := by rw [two_smul]; exact add_eq_zero_iff_neg_eq.2 congr($h y)
      exact hy0 ((smul_eq_zero.1 h2y).resolve_left two_ne_zero)
    have hJne1 : opJ K.starProjection L.starProjection ≠ 1 := fun h ↦ by
      have hle := inner_opJ_self_nonpos_of_mem_right K L hKL hzL
      have hpos : 0 < ⟪z, z⟫_ℝ := real_inner_self_pos.2 hz0
      rw [h, one_apply_eq_self] at hle; linarith
    have hJneneg1 : -opJ K.starProjection L.starProjection ≠ 1 := fun h ↦ by
      have hge := inner_opJ_self_nonneg_of_mem_left K L hKL hyK
      have hpos : 0 < ⟪y, y⟫_ℝ := real_inner_self_pos.2 hy0
      have hJy : opJ K.starProjection L.starProjection y = -y := neg_eq_iff_eq_neg.1 congr($h y)
      rw [hJy, inner_neg_left] at hge; linarith
    rw [injective_iff_map_eq_one]; intro g hg
    have blk1 (A B C D : V →L[ℝ] V) (hM : blockOp A B C D = blockOp 1 0 0 1) : A = 1 :=
      (blockOp_eq_iff.1 hM).1
    have blk4 (A B C D : V →L[ℝ] V) (hM : blockOp A B C D = blockOp 1 0 0 1) : D = 1 :=
      (blockOp_eq_iff.1 hM).2.2.2
    have blk1n (A B C D : V →L[ℝ] V) (hM : -blockOp A B C D = blockOp 1 0 0 1) : -A = 1 := by
      rw [← blockOp_neg] at hM; exact (blockOp_eq_iff.1 hM).1
    have blk0n (B C D : V →L[ℝ] V) (hM : -blockOp 0 B C D = blockOp 1 0 0 1) :
        (0 : V →L[ℝ] V) = 1 := by
      have h := blk1n 0 B C D hM; rwa [neg_zero] at h
    rcases g with ⟨b, gen⟩; cases b
    · have hv : (centralExtRep K L hKL ⟨false, gen⟩).val = blockOp 1 0 0 1 := by
        rw [hg, Units.val_one, ← blockOp_one]
      cases gen
      · rfl
      · exact False.elim (h01 (blk1 _ _ _ _ (by rwa [hi, opi_def] at hv)))
      · exact False.elim (hJne1 (blk1 _ _ _ _ (by rwa [hc, opc_def] at hv)))
      · exact False.elim (h01 (blk1 _ _ _ _ (by rwa [hl, opl_def] at hv)))
      · exact False.elim (hneg11 (blk4 _ _ _ _ (by rwa [hk, opk_def] at hv)))
      · exact False.elim (h01 (blk1 _ _ _ _ (by rwa [hj, opj_def] at hv)))
      · exact False.elim (hJne1 (blk1 _ _ _ _ (by rwa [hm, opm_def] at hv)))
      · exact False.elim (h01 (blk1 _ _ _ _ (by rwa [hn, opn_def] at hv)))
    · have hv : -(centralExtRep K L hKL ⟨false, gen⟩).val = blockOp 1 0 0 1 := by
        rw [← hneg ⟨false, gen⟩]; exact (congrArg Units.val hg).trans blockOp_one.symm
      cases gen
      · exact False.elim (hneg11 (blk1n _ _ _ _ (by rwa [hI, opIhat_def] at hv)))
      · exact False.elim (h01 (blk0n _ _ _ (by rwa [hi, opi_def] at hv)))
      · exact False.elim (hJneneg1 (blk1n _ _ _ _ (by rwa [hc, opc_def] at hv)))
      · exact False.elim (h01 (blk0n _ _ _ (by rwa [hl, opl_def] at hv)))
      · exact False.elim (hneg11 (blk1n _ _ _ _ (by rwa [hk, opk_def] at hv)))
      · exact False.elim (h01 (blk0n _ _ _ (by rwa [hj, opj_def] at hv)))
      · exact False.elim (hJneneg1 (blk1n _ _ _ _ (by rwa [hm, opm_def] at hv)))
      · exact False.elim (h01 (blk0n _ _ _ (by rwa [hn, opn_def] at hv)))

theorem natCard_centralExtSubgroup (hKne : K ≠ ⊥) (hLne : L ≠ ⊥) :
    Nat.card (centralExtSubgroup K L hKL) = 16 := by
  have hinj := (centralExtRep_injective_iff K L hKL).2 ⟨hKne, hLne⟩
  have heq : centralExtSubgroup K L hKL ≃* CentralExtGroup :=
    (MulEquiv.ofBijective (centralExtRep K L hKL).rangeRestrict
      ⟨fun x y h ↦ hinj (congrArg Subtype.val h),
        (centralExtRep K L hKL).rangeRestrict_surjective⟩).symm
  rw [Nat.card_congr heq.toEquiv, Nat.card_eq_fintype_card, CentralExtGroup.card_eq_sixteen]

/-- Standing-hypothesis non-vacuity witness: there exists a complete real inner product space $V$
with nontrivial closed complementary subspaces $K, L$ such that `centralExtSubgroup K L hKL` has
order 16. -/
theorem exists_natCard_centralExtSubgroup_eq_sixteen :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V) (_ : CompleteSpace V)
      (K L : Submodule ℝ V) (_ : K.HasOrthogonalProjection) (_ : L.HasOrthogonalProjection)
      (hKL : IsCompl K L), Nat.card (centralExtSubgroup K L hKL) = 16 := by
  obtain ⟨V, h1, h2, h3, K, L, h4, h5, hKL, hKne, hLne⟩ := exists_isCompl_nondegenerate
  exact ⟨V, h1, h2, h3, K, L, h4, h5, hKL, natCard_centralExtSubgroup K L hKL hKne hLne⟩

end CentralExtRepresentation
end CentralExtension
end Papers.arxiv_2501_04010
