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

public import PaperLib.Algebra.Quaternion.SplitQuaternion
public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2501_04010.SubspacePair
public import TauCeti.Analysis.InnerProductSpace.Complexification

/-!
# Split Quaternions, Complexified Hilbert Space, and Bounded Complex/Antilinear Operators

Formalization of Sections 3.1--3.4 of Jan Naudts and Jun Zhang,
*Pairs of Subspaces, Split Quaternions and the Modular Operator* (`arXiv:2501.04010v2`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_04010.opIhat`, `Papers.arxiv_2501_04010.opj`,
  `Papers.arxiv_2501_04010.opk`, `Papers.arxiv_2501_04010.opi`.
* `Papers.arxiv_2501_04010.splitQuatRep`, `Papers.arxiv_2501_04010.dihedralSplitQuatHom`,
  `Papers.arxiv_2501_04010.dihedralSplitQuatRep`,
  `Papers.arxiv_2501_04010.dihedralSplitQuatRep_injective`.
* `Papers.arxiv_2501_04010.ComplexifiedHilbert`, `Papers.arxiv_2501_04010.mkComplexified`,
  `Papers.arxiv_2501_04010.complexifiedEquivComplexification`,
  `Papers.arxiv_2501_04010.complexifiedEquivComplexification_mkComplexified`,
  `Papers.arxiv_2501_04010.complexifiedEquivProd`.
* `Papers.arxiv_2501_04010.sesqForm`,
  `Papers.arxiv_2501_04010.sesqForm_eq_complexification_inner`,
  `Papers.arxiv_2501_04010.not_exists_sesq_leftLinear_eq_sub_add`,
  `Papers.arxiv_2501_04010.not_exists_sesq_rightLinear_eq_sub_add`,
  `Papers.arxiv_2501_04010.not_sesqForm_eq_complexification_sub_add_on_R3`,
  `Papers.arxiv_2501_04010.symplecticForm`,
  `Papers.arxiv_2501_04010.sesqForm_mem_left_mem_right`,
  `Papers.arxiv_2501_04010.sesqForm_mem_prod`,
  `Papers.arxiv_2501_04010.lagrangian_prod_subspace`.
* `Papers.arxiv_2501_04010.complexOp`, `Papers.arxiv_2501_04010.complexOpZeroStarAlgHom`,
  `Papers.arxiv_2501_04010.continuous_complexOpZeroStarAlgHom`,
  `Papers.arxiv_2501_04010.antilinearOp`, `Papers.arxiv_2501_04010.antilinearAdjoint`,
  `Papers.arxiv_2501_04010.antilinearAdjoint_antilinearOp`.

## Source correspondence

Sections 3.1--3.4, `kms24v5.tex` lines 1233--1485 (`\label{sect:complex}`, lines 1296--1306 for the
sesquilinear form comparison).

## Formalization Notes

In `kms24v5.tex` (line 1298), the sesquilinear inner product on $[x, y], [u, v] \in \mathscr{H}$
is written as $([x, y], [u, v])_s = \tilde{s}(x - i J y, u + i J v)$ before expanding to
$s(x, u) + s(y, v) + i s(x, J v) - i s(J y, u)$ on line 1305. Under the unitary isomorphism
$[x, y] \mapsto x - i J y$ into the complexification `WithLp 2 (TauCeti.Complexification V)`,
sesquilinearity with respect to the complex structure $i[x, y] = [J y, -J x]$ matches
$([x, y], [u, v])_s = \langle u - i J v, x - i J y \rangle_{\mathbb{C}}$ (i.e.
$\tilde{s}(x - i J y, u - i J v)$ in the physics convention; see
`sesqForm_eq_complexification_inner`), whereas the printed $u + i J v$ sign flips the sign of
the second component and fails for any sesquilinear extension of $s$ on a nontrivial real Hilbert
space under standard Lean axioms (see `not_exists_sesq_leftLinear_eq_sub_add`,
`not_exists_sesq_rightLinear_eq_sub_add`, and `not_sesqForm_eq_complexification_sub_add_on_R3`).
-/

public section

noncomputable section

namespace Papers.arxiv_2501_04010

open ContinuousLinearMap
open scoped InnerProduct InnerProductSpace

/-! ### Section 3.1: Split Quaternions on `WithLp 2 (V × V)` -/

section SplitQuaternions
/-- Identity block operator $\hat{\mathbb I}[x, y] = [x, y]$ on `WithLp 2 (V × V)`. -/
def opIhat (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) := blockOp 1 0 0 1
/-- Split-quaternion generator $\hat k[x, y] = [x, -y]$ on `WithLp 2 (V × V)`. -/
def opk (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) := blockOp 1 0 0 (-1)
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
theorem opIhat_def : opIhat V = blockOp 1 0 0 1 := by rfl
@[simp] theorem opIhat_eq_one : opIhat V = 1 := blockOp_one
theorem opIhat_apply (w : WithLp 2 (V × V)) : opIhat V w = w := by simp
/-- Split-quaternion generator $\hat j[x, y] = [J y, J x]$ on `WithLp 2 (V × V)`. -/
def opj (J : V →L[ℝ] V) : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) := blockOp 0 J J 0
theorem opj_def (J : V →L[ℝ] V) : opj J = blockOp 0 J J 0 := by rfl
@[simp] theorem opj_apply (J : V →L[ℝ] V) (w : WithLp 2 (V × V)) :
    opj J w = WithLp.toLp 2 (J w.snd, J w.fst) := by simp [opj_def]
theorem fst_opj_apply (J : V →L[ℝ] V) (w : WithLp 2 (V × V)) : (opj J w).fst = J w.snd :=
  by simp
theorem snd_opj_apply (J : V →L[ℝ] V) (w : WithLp 2 (V × V)) : (opj J w).snd = J w.fst :=
  by simp
theorem opk_def : opk V = blockOp 1 0 0 (-1) := by rfl
@[simp] theorem opk_apply (w : WithLp 2 (V × V)) : opk V w = WithLp.toLp 2 (w.fst, -w.snd) := by
  simp [opk_def]
theorem fst_opk_apply (w : WithLp 2 (V × V)) : (opk V w).fst = w.fst := by simp
theorem snd_opk_apply (w : WithLp 2 (V × V)) : (opk V w).snd = -w.snd := by simp
/-- Complexification generator $\hat i[x, y] = [J y, -J x]$ on `WithLp 2 (V × V)`. -/
def opi (J : V →L[ℝ] V) : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V) := blockOp 0 J (-J) 0
theorem opi_def (J : V →L[ℝ] V) : opi J = blockOp 0 J (-J) 0 := by rfl
@[simp] theorem opi_apply (J : V →L[ℝ] V) (w : WithLp 2 (V × V)) :
    opi J w = WithLp.toLp 2 (J w.snd, -(J w.fst)) := by simp [opi_def]
theorem fst_opi_apply (J : V →L[ℝ] V) (w : WithLp 2 (V × V)) : (opi J w).fst = J w.snd :=
  by simp
theorem snd_opi_apply (J : V →L[ℝ] V) (w : WithLp 2 (V × V)) :
    (opi J w).snd = -(J w.fst) := by simp
@[simp] theorem opk_sq : opk V ^ 2 = 1 := by rw [sq, opk_def, blockOp_mul_blockOp]; simp [one_def]
theorem opj_sq {J : V →L[ℝ] V} (hJsq : J * J = 1) : opj J ^ 2 = 1 := by
  have hJ : J ∘L J = 1 := hJsq; rw [sq, opj_def, blockOp_mul_blockOp]; simp [hJ]
theorem opi_eq_opk_mul_opj (J : V →L[ℝ] V) : opi J = opk V * opj J := by
  rw [opi_def, opk_def, opj_def, blockOp_mul_blockOp]; simp [one_def]
theorem opi_eq_neg_opj_mul_opk (J : V →L[ℝ] V) : opi J = -(opj J * opk V) := by
  rw [opi_def, opj_def, opk_def, blockOp_mul_blockOp, ← blockOp_neg]; simp [one_def]
theorem opj_mul_opk_add_opk_mul_opj (J : V →L[ℝ] V) : opj J * opk V + opk V * opj J = 0 := by
  rw [opj_def, opk_def, blockOp_mul_blockOp, blockOp_mul_blockOp, ← blockOp_add]; simp [one_def]
theorem opi_sq {J : V →L[ℝ] V} (hJsq : J * J = 1) : opi J ^ 2 = -1 := by
  have hJ : J ∘L J = 1 := hJsq
  rw [sq, opi_def, blockOp_mul_blockOp, ← blockOp_one, ← blockOp_neg]; simp [hJ]
theorem opi_mul_opj {J : V →L[ℝ] V} (hJsq : J * J = 1) : opi J * opj J = opk V := by
  have hJ : J ∘L J = 1 := hJsq; rw [opi_def, opj_def, opk_def, blockOp_mul_blockOp]; simp [hJ]
theorem opk_mul_opi (J : V →L[ℝ] V) : opk V * opi J = opj J := by
  rw [opk_def, opi_def, opj_def, blockOp_mul_blockOp]; simp [one_def]
theorem opi_mul_opk (J : V →L[ℝ] V) : opi J * opk V = -opj J := by
  rw [opi_def, opk_def, opj_def, blockOp_mul_blockOp, ← blockOp_neg]; simp [one_def]
theorem opi_mul_opj_add_opj_mul_opi (J : V →L[ℝ] V) : opi J * opj J + opj J * opi J = 0 := by
  rw [opi_def, opj_def, blockOp_mul_blockOp, blockOp_mul_blockOp, ← blockOp_add]; simp
theorem opi_mul_opk_add_opk_mul_opi (J : V →L[ℝ] V) : opi J * opk V + opk V * opi J = 0 := by
  rw [opi_mul_opk, opk_mul_opi, neg_add_cancel]

/-- $\hat j$ maps $K \oplus L$ onto $K^\perp \oplus L^\perp$ (`kms24v5.tex`, line 1252). -/
theorem image_opj_prod [CompleteSpace V] (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) :
    opj (opJ K.starProjection L.starProjection) ''
        {w : WithLp 2 (V × V) | w.fst ∈ K ∧ w.snd ∈ L} =
      {w : WithLp 2 (V × V) | w.fst ∈ Kᗮ ∧ w.snd ∈ Lᗮ} := by
  let J := opJ K.starProjection L.starProjection
  ext w; refine ⟨?_, fun ⟨hwK, hwL⟩ ↦ ?_⟩
  · rintro ⟨u, ⟨huK, huL⟩, rfl⟩
    exact ⟨by rw [fst_opj_apply, ← map_opJ_right K L hKL]; exact Submodule.mem_map_of_mem huL,
      by rw [snd_opj_apply, ← map_opJ_left K L hKL]; exact Submodule.mem_map_of_mem huK⟩
  · refine ⟨opj J w, ⟨?_, ?_⟩, WithLp.ofLp_injective 2 <| Prod.ext
      (by simpa [J] using opJ_apply_opJ_apply K L hKL w.fst)
      (by simpa [J] using opJ_apply_opJ_apply K L hKL w.snd)⟩
    · rcases Submodule.mem_map.1 ((map_opJ_left K L hKL).symm ▸ hwL) with ⟨y, hyK, hy⟩
      simpa [J, ← hy, opJ_apply_opJ_apply K L hKL] using hyK
    · rcases Submodule.mem_map.1 ((map_opJ_right K L hKL).symm ▸ hwK) with ⟨z, hzL, hz⟩
      simpa [J, ← hz, opJ_apply_opJ_apply K L hKL] using hzL

/-- Canonical `ℝ`-algebra representation of `SplitQuaternion ℝ` on `WithLp 2 (V × V)`. -/
def splitQuatRep (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    SplitQuaternion ℝ →ₐ[ℝ] (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V)) where
  toFun q := q.re • 1 + q.imI • opi J + q.imJ • opj J + q.imK • opk V
  map_one' := by simp
  map_zero' := by simp
  map_add' p q := by
    simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add, add_smul]; abel
  map_mul' p q := by
    have hblk (r : SplitQuaternion ℝ) :
        r.re • (1 : WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V)) +
            r.imI • opi J + r.imJ • opj J + r.imK • opk V =
          blockOp ((r.re + r.imK) • 1) ((r.imI + r.imJ) • J)
            ((-r.imI + r.imJ) • J) ((r.re - r.imK) • 1) := by
      ext w; refine WithLp.ofLp_injective 2 <| Prod.ext ?_ ?_ <;>
        simp [add_smul, sub_smul] <;> module
    have hJ : J ∘L J = 1 := hJsq
    rw [hblk (p * q), hblk p, hblk q, blockOp_mul_blockOp, blockOp_eq_iff,
      SplitQuaternion.re_mul, SplitQuaternion.imI_mul, SplitQuaternion.imJ_mul,
      SplitQuaternion.imK_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [smul_comp, comp_smul, smul_smul, id_comp, comp_id, one_def, hJ, ← add_smul] <;>
      congr 1 <;> ring
  commutes' r := by simp [Algebra.algebraMap_eq_smul_one]

theorem splitQuatRep_apply (J : V →L[ℝ] V) (hJsq : J * J = 1) (q : SplitQuaternion ℝ) :
    splitQuatRep J hJsq q = q.re • 1 + q.imI • opi J + q.imJ • opj J + q.imK • opk V := by rfl

@[simp] theorem splitQuatRep_i (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    splitQuatRep J hJsq SplitQuaternion.i = opi J := by simp [splitQuatRep_apply]
@[simp] theorem splitQuatRep_j (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    splitQuatRep J hJsq SplitQuaternion.j = opj J := by simp [splitQuatRep_apply]
@[simp] theorem splitQuatRep_k (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    splitQuatRep J hJsq SplitQuaternion.k = opk V := by simp [splitQuatRep_apply]

theorem splitQuatRep_injective [Nontrivial V] (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    Function.Injective (splitQuatRep J hJsq) := by
  rw [injective_iff_map_eq_zero]; intro q hq
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hJv : J (J v) = v := congr($(hJsq) v)
  have h1 : (q.re + q.imK) • v = 0 := by
    rw [add_smul]; simpa [splitQuatRep_apply] using congrArg (fun M ↦ M.blockEntry11 v) hq
  have h2 : (q.re - q.imK) • v = 0 := by
    rw [sub_smul, sub_eq_add_neg]
    simpa [splitQuatRep_apply] using congrArg (fun M ↦ M.blockEntry22 v) hq
  have h3 : (q.imI + q.imJ) • v = 0 := by
    rw [add_smul]; simpa [splitQuatRep_apply, hJv] using congrArg (fun M ↦ M.blockEntry12 (J v)) hq
  have h4 : (-q.imI + q.imJ) • v = 0 := by
    rw [add_smul, neg_smul]
    simpa [splitQuatRep_apply, hJv] using congrArg (fun M ↦ M.blockEntry21 (J v)) hq
  have e1 := (smul_eq_zero.1 h1).resolve_right hv; have e2 := (smul_eq_zero.1 h2).resolve_right hv
  have e3 := (smul_eq_zero.1 h3).resolve_right hv; have e4 := (smul_eq_zero.1 h4).resolve_right hv
  ext <;> simp <;> linarith

private def dihedralCoord : DihedralGroup 4 → ℤ × ℤ × ℤ × ℤ
  | .r a => match a.val with
      | 0 => (1, 0, 0, 0) | 1 => (0, 1, 0, 0) | 2 => (-1, 0, 0, 0) | _ => (0, -1, 0, 0)
  | .sr a => match a.val with
      | 0 => (0, 0, 0, 1) | 1 => (0, 0, 1, 0) | 2 => (0, 0, 0, -1) | _ => (0, 0, -1, 0)

private def dihedralToSplitQuatVal (g : DihedralGroup 4) : SplitQuaternion ℝ :=
  ⟨(dihedralCoord g).1, (dihedralCoord g).2.1, (dihedralCoord g).2.2.1, (dihedralCoord g).2.2.2⟩

private lemma dihedralToSplitQuatVal_r0 : dihedralToSplitQuatVal (.r 0) = 1 := by
  ext <;> simp [dihedralToSplitQuatVal, dihedralCoord]
@[simp] private lemma dihedralToSplitQuatVal_r1 : dihedralToSplitQuatVal (.r 1) = .i := by
  have h : dihedralCoord (.r 1) = (0, 1, 0, 0) := by decide
  ext <;> simp [dihedralToSplitQuatVal, h]
@[simp] private lemma dihedralToSplitQuatVal_r2 : dihedralToSplitQuatVal (.r 2) = -1 := by
  have h : dihedralCoord (.r 2) = (-1, 0, 0, 0) := by decide
  ext <;> simp [dihedralToSplitQuatVal, h]
@[simp] private lemma dihedralToSplitQuatVal_r3 : dihedralToSplitQuatVal (.r 3) = -.i := by
  have h : dihedralCoord (.r 3) = (0, -1, 0, 0) := by decide
  ext <;> simp [dihedralToSplitQuatVal, h]
@[simp] private lemma dihedralToSplitQuatVal_sr0 : dihedralToSplitQuatVal (.sr 0) = .k := by
  ext <;> simp [dihedralToSplitQuatVal, dihedralCoord]
@[simp] private lemma dihedralToSplitQuatVal_sr1 : dihedralToSplitQuatVal (.sr 1) = .j := by
  have h : dihedralCoord (.sr 1) = (0, 0, 1, 0) := by decide
  ext <;> simp [dihedralToSplitQuatVal, h]
@[simp] private lemma dihedralToSplitQuatVal_sr2 : dihedralToSplitQuatVal (.sr 2) = -.k := by
  have h : dihedralCoord (.sr 2) = (0, 0, 0, -1) := by decide
  ext <;> simp [dihedralToSplitQuatVal, h]
@[simp] private lemma dihedralToSplitQuatVal_sr3 : dihedralToSplitQuatVal (.sr 3) = -.j := by
  have h : dihedralCoord (.sr 3) = (0, 0, -1, 0) := by decide
  ext <;> simp [dihedralToSplitQuatVal, h]

private def dihedralToSplitQuatHom : DihedralGroup 4 →* SplitQuaternion ℝ where
  toFun := dihedralToSplitQuatVal
  map_one' := by rw [DihedralGroup.one_def]; exact dihedralToSplitQuatVal_r0
  map_mul' x y := by
    have hm : ∀ u v : DihedralGroup 4,
        let a := dihedralCoord u; let b := dihedralCoord v; let c := dihedralCoord (u * v)
        c.1 = a.1 * b.1 - a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2 ∧
        c.2.1 = a.1 * b.2.1 + a.2.1 * b.1 - a.2.2.1 * b.2.2.2 + a.2.2.2 * b.2.2.1 ∧
        c.2.2.1 = a.1 * b.2.2.1 - a.2.1 * b.2.2.2 + a.2.2.1 * b.1 + a.2.2.2 * b.2.1 ∧
        c.2.2.2 = a.1 * b.2.2.2 + a.2.1 * b.2.2.1 - a.2.2.1 * b.2.1 + a.2.2.2 * b.1 := by decide
    obtain ⟨h1, h2, h3, h4⟩ := hm x y
    ext
    · simpa [SplitQuaternion.re_mul, dihedralToSplitQuatVal, sub_eq_add_neg] using
        congrArg (Int.cast : ℤ → ℝ) h1
    · simpa [SplitQuaternion.imI_mul, dihedralToSplitQuatVal, sub_eq_add_neg] using
        congrArg (Int.cast : ℤ → ℝ) h2
    · simpa [SplitQuaternion.imJ_mul, dihedralToSplitQuatVal, sub_eq_add_neg] using
        congrArg (Int.cast : ℤ → ℝ) h3
    · simpa [SplitQuaternion.imK_mul, dihedralToSplitQuatVal, sub_eq_add_neg] using
        congrArg (Int.cast : ℤ → ℝ) h4

/-- Canonical embedding `DihedralGroup 4 →* (SplitQuaternion ℝ)ˣ` (`r 1 ↦ i`, `sr 0 ↦ k`). -/
def dihedralSplitQuatHom : DihedralGroup 4 →* (SplitQuaternion ℝ)ˣ where
  toFun g := ⟨dihedralToSplitQuatHom g, dihedralToSplitQuatHom g⁻¹,
    by rw [← map_mul, mul_inv_cancel, map_one], by rw [← map_mul, inv_mul_cancel, map_one]⟩
  map_one' := Units.ext dihedralToSplitQuatHom.map_one
  map_mul' x y := Units.ext (dihedralToSplitQuatHom.map_mul x y)

@[simp] private lemma val_dihedralSplitQuatHom (g : DihedralGroup 4) :
    (dihedralSplitQuatHom g).val = dihedralToSplitQuatVal g := rfl

/-- Canonical representation of `DihedralGroup 4` on `WithLp 2 (V × V)` (`kms24v5.tex`,
line 1281). -/
def dihedralSplitQuatRep (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    DihedralGroup 4 →* (WithLp 2 (V × V) →L[ℝ] WithLp 2 (V × V))ˣ :=
  (Units.map (splitQuatRep J hJsq).toMonoidHom).comp dihedralSplitQuatHom

theorem dihedralSplitQuatRep_def (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    dihedralSplitQuatRep J hJsq =
      (Units.map (splitQuatRep J hJsq).toMonoidHom).comp dihedralSplitQuatHom := by rfl

theorem val_dihedralSplitQuatRep_r_zero (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    (dihedralSplitQuatRep J hJsq (.r 0)).val = 1 := by simp [dihedralSplitQuatRep_def]
@[simp] theorem val_dihedralSplitQuatRep_r_one (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    (dihedralSplitQuatRep J hJsq (.r 1)).val = opi J := by simp [dihedralSplitQuatRep_def]
@[simp] theorem val_dihedralSplitQuatRep_r_two (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    (dihedralSplitQuatRep J hJsq (.r 2)).val = -1 := by
  simp [dihedralSplitQuatRep_def, map_neg (splitQuatRep J hJsq)]
@[simp] theorem val_dihedralSplitQuatRep_r_three (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    (dihedralSplitQuatRep J hJsq (.r 3)).val = -opi J := by
  simp [dihedralSplitQuatRep_def, map_neg (splitQuatRep J hJsq)]
@[simp] theorem val_dihedralSplitQuatRep_sr_zero (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    (dihedralSplitQuatRep J hJsq (.sr 0)).val = opk V := by simp [dihedralSplitQuatRep_def]
@[simp] theorem val_dihedralSplitQuatRep_sr_one (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    (dihedralSplitQuatRep J hJsq (.sr 1)).val = opj J := by simp [dihedralSplitQuatRep_def]
@[simp] theorem val_dihedralSplitQuatRep_sr_two (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    (dihedralSplitQuatRep J hJsq (.sr 2)).val = -opk V := by
  simp [dihedralSplitQuatRep_def, map_neg (splitQuatRep J hJsq)]
@[simp] theorem val_dihedralSplitQuatRep_sr_three (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    (dihedralSplitQuatRep J hJsq (.sr 3)).val = -opj J := by
  simp [dihedralSplitQuatRep_def, map_neg (splitQuatRep J hJsq)]

theorem range_val_dihedralSplitQuatRep (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    Set.range (fun g ↦ (dihedralSplitQuatRep J hJsq g).val) =
      {1, -1, opi J, -opi J, opj J, -opj J, opk V, -opk V} := by
  ext M; constructor
  · rintro ⟨g, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases g with a | a <;> fin_cases a
    · exact Or.inl (val_dihedralSplitQuatRep_r_zero J hJsq)
    · exact Or.inr (Or.inr (Or.inl (val_dihedralSplitQuatRep_r_one J hJsq)))
    · exact Or.inr (Or.inl (val_dihedralSplitQuatRep_r_two J hJsq))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (val_dihedralSplitQuatRep_r_three J hJsq))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (val_dihedralSplitQuatRep_sr_zero J hJsq)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (val_dihedralSplitQuatRep_sr_one J hJsq)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (val_dihedralSplitQuatRep_sr_two J hJsq)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (val_dihedralSplitQuatRep_sr_three J hJsq))))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨.r 0, val_dihedralSplitQuatRep_r_zero J hJsq⟩
    · exact ⟨.r 2, val_dihedralSplitQuatRep_r_two J hJsq⟩
    · exact ⟨.r 1, val_dihedralSplitQuatRep_r_one J hJsq⟩
    · exact ⟨.r 3, val_dihedralSplitQuatRep_r_three J hJsq⟩
    · exact ⟨.sr 1, val_dihedralSplitQuatRep_sr_one J hJsq⟩
    · exact ⟨.sr 3, val_dihedralSplitQuatRep_sr_three J hJsq⟩
    · exact ⟨.sr 0, val_dihedralSplitQuatRep_sr_zero J hJsq⟩
    · exact ⟨.sr 2, val_dihedralSplitQuatRep_sr_two J hJsq⟩

theorem dihedralSplitQuatRep_injective [Nontrivial V] (J : V →L[ℝ] V) (hJsq : J * J = 1) :
    Function.Injective (dihedralSplitQuatRep J hJsq) := by
  rw [injective_iff_map_eq_one]; intro g hg
  have hval : splitQuatRep J hJsq (dihedralToSplitQuatVal g) = splitQuatRep J hJsq 1 := by
    simpa [dihedralSplitQuatRep_def] using congrArg Units.val hg
  have hq := splitQuatRep_injective J hJsq hval
  have ne_one {q : SplitQuaternion ℝ} (hr : q.re ≠ 1) (he : q = 1) : False :=
    hr (by simpa using congrArg QuaternionAlgebra.re he)
  rcases g with a | a <;> fin_cases a
  · rfl
  · exact False.elim (ne_one (by simp) (dihedralToSplitQuatVal_r1.symm.trans hq))
  · exact False.elim (ne_one (by norm_num) (dihedralToSplitQuatVal_r2.symm.trans hq))
  · exact False.elim (ne_one (by simp) (dihedralToSplitQuatVal_r3.symm.trans hq))
  · exact False.elim (ne_one (by simp) (dihedralToSplitQuatVal_sr0.symm.trans hq))
  · exact False.elim (ne_one (by simp) (dihedralToSplitQuatVal_sr1.symm.trans hq))
  · exact False.elim (ne_one (by simp) (dihedralToSplitQuatVal_sr2.symm.trans hq))
  · exact False.elim (ne_one (by simp) (dihedralToSplitQuatVal_sr3.symm.trans hq))
end SplitQuaternions

/-! ### Section 3.2: Complexification `ComplexifiedHilbert` and Proposition 3.1 -/

section Complexification

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The complexified Hilbert space $\mathscr H$ built on $V \times V$ with complex structure
$i \cdot [x, y] = \hat i [x, y] = [J y, -J x]$ induced by closed complementary subspaces. -/
structure ComplexifiedHilbert (K L : Submodule ℝ V) [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] (hKL : IsCompl K L) where
  /-- Construct an element of $\mathscr H$ from its underlying `L²` pair. -/
  ofProd ::
  /-- Underlying vector in `WithLp 2 (V × V)`. -/
  toProd : WithLp 2 (V × V)

section ComplexifiedNorm

variable (K L : Submodule ℝ V) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]
  (hKL : IsCompl K L)

/-- First coordinate $x \in V$ of $z = [x, y] \in \mathscr H$. -/
def ComplexifiedHilbert.fst (z : ComplexifiedHilbert K L hKL) : V := z.toProd.fst
/-- Second coordinate $y \in V$ of $z = [x, y] \in \mathscr H$. -/
def ComplexifiedHilbert.snd (z : ComplexifiedHilbert K L hKL) : V := z.toProd.snd
theorem ComplexifiedHilbert.fst_def (z : ComplexifiedHilbert K L hKL) :
    z.fst = z.toProd.fst := by rfl
theorem ComplexifiedHilbert.snd_def (z : ComplexifiedHilbert K L hKL) :
    z.snd = z.toProd.snd := by rfl
@[ext] theorem ComplexifiedHilbert.ext {K L : Submodule ℝ V} [K.HasOrthogonalProjection]
    [L.HasOrthogonalProjection] {hKL : IsCompl K L} {z w : ComplexifiedHilbert K L hKL}
    (h1 : z.fst = w.fst) (h2 : z.snd = w.snd) : z = w := by
  cases z; cases w; exact congrArg ofProd (WithLp.ofLp_injective 2 (Prod.ext h1 h2))
/-- Pair constructor $[x, y] \in \mathscr H$ from $x, y \in V$. -/
def mkComplexified (x y : V) : ComplexifiedHilbert K L hKL := ⟨WithLp.toLp 2 (x, y)⟩
theorem mkComplexified_def (x y : V) :
    mkComplexified K L hKL x y = ⟨WithLp.toLp 2 (x, y)⟩ := by rfl
@[simp] theorem toProd_mkComplexified (x y : V) :
    (mkComplexified K L hKL x y).toProd = WithLp.toLp 2 (x, y) := by rfl
@[simp] theorem fst_mkComplexified (x y : V) : (mkComplexified K L hKL x y).fst = x := by rfl
@[simp] theorem snd_mkComplexified (x y : V) : (mkComplexified K L hKL x y).snd = y := by rfl
@[simp] theorem mkComplexified_fst_snd (z : ComplexifiedHilbert K L hKL) :
    mkComplexified K L hKL z.fst z.snd = z := by ext <;> rfl
instance instZeroComplexifiedHilbert : Zero (ComplexifiedHilbert K L hKL) := ⟨⟨0⟩⟩
instance instAddComplexifiedHilbert : Add (ComplexifiedHilbert K L hKL) :=
  ⟨fun z w ↦ ⟨z.toProd + w.toProd⟩⟩
instance instNegComplexifiedHilbert : Neg (ComplexifiedHilbert K L hKL) := ⟨fun z ↦ ⟨-z.toProd⟩⟩
instance instSubComplexifiedHilbert : Sub (ComplexifiedHilbert K L hKL) :=
  ⟨fun z w ↦ ⟨z.toProd - w.toProd⟩⟩
instance instSMulNatComplexifiedHilbert : SMul ℕ (ComplexifiedHilbert K L hKL) :=
  ⟨fun n z ↦ ⟨n • z.toProd⟩⟩
instance instSMulIntComplexifiedHilbert : SMul ℤ (ComplexifiedHilbert K L hKL) :=
  ⟨fun n z ↦ ⟨n • z.toProd⟩⟩
instance instAddCommGroupComplexifiedHilbert : AddCommGroup (ComplexifiedHilbert K L hKL) :=
  Function.Injective.addCommGroup ComplexifiedHilbert.toProd
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg ComplexifiedHilbert.ofProd h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instNormedAddCommGroupComplexifiedHilbert :
    NormedAddCommGroup (ComplexifiedHilbert K L hKL) :=
  NormedAddCommGroup.induced _ _
    ({ toFun := ComplexifiedHilbert.toProd, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } :
      ComplexifiedHilbert K L hKL →+ WithLp 2 (V × V))
    (fun ⟨_⟩ ⟨_⟩ h ↦ congrArg ComplexifiedHilbert.ofProd h)
@[simp] theorem toProd_zero : (0 : ComplexifiedHilbert K L hKL).toProd = 0 := by rfl
@[simp] theorem toProd_add (z w : ComplexifiedHilbert K L hKL) :
    (z + w).toProd = z.toProd + w.toProd := by rfl
@[simp] theorem toProd_neg (z : ComplexifiedHilbert K L hKL) : (-z).toProd = -z.toProd := by rfl
@[simp] theorem toProd_sub (z w : ComplexifiedHilbert K L hKL) :
    (z - w).toProd = z.toProd - w.toProd := by rfl
@[simp] theorem fst_zero : (0 : ComplexifiedHilbert K L hKL).fst = 0 := by rfl
@[simp] theorem snd_zero : (0 : ComplexifiedHilbert K L hKL).snd = 0 := by rfl
@[simp] theorem fst_add (z w : ComplexifiedHilbert K L hKL) : (z + w).fst = z.fst + w.fst := by rfl
@[simp] theorem snd_add (z w : ComplexifiedHilbert K L hKL) : (z + w).snd = z.snd + w.snd := by rfl
@[simp] theorem fst_neg (z : ComplexifiedHilbert K L hKL) : (-z).fst = -z.fst := by rfl
@[simp] theorem snd_neg (z : ComplexifiedHilbert K L hKL) : (-z).snd = -z.snd := by rfl
@[simp] theorem fst_sub (z w : ComplexifiedHilbert K L hKL) : (z - w).fst = z.fst - w.fst := by rfl
@[simp] theorem snd_sub (z w : ComplexifiedHilbert K L hKL) : (z - w).snd = z.snd - w.snd := by rfl
theorem norm_toProd (z : ComplexifiedHilbert K L hKL) : ‖z.toProd‖ = ‖z‖ := by rfl
variable [CompleteSpace V]
instance instSMulComplexComplexifiedHilbert : SMul ℂ (ComplexifiedHilbert K L hKL) where
  smul c z := ⟨c.re • z.toProd + c.im • opi (opJ K.starProjection L.starProjection) z.toProd⟩
theorem toProd_smul (c : ℂ) (z : ComplexifiedHilbert K L hKL) :
    (c • z).toProd =
      c.re • z.toProd + c.im • opi (opJ K.starProjection L.starProjection) z.toProd := by rfl
@[simp] theorem fst_smul (c : ℂ) (z : ComplexifiedHilbert K L hKL) :
    (c • z).fst = c.re • z.fst + c.im • opJ K.starProjection L.starProjection z.snd := by
  simp [ComplexifiedHilbert.fst_def, ComplexifiedHilbert.snd_def, toProd_smul]
@[simp] theorem snd_smul (c : ℂ) (z : ComplexifiedHilbert K L hKL) :
    (c • z).snd = c.re • z.snd + c.im • -(opJ K.starProjection L.starProjection z.fst) := by
  simp [ComplexifiedHilbert.fst_def, ComplexifiedHilbert.snd_def, toProd_smul]
@[simp] theorem I_smul_toProd (z : ComplexifiedHilbert K L hKL) :
    ((Complex.I : ℂ) • z).toProd = opi (opJ K.starProjection L.starProjection) z.toProd := by
  simp [toProd_smul]
@[simp] theorem I_smul_mkComplexified (x y : V) :
    (Complex.I : ℂ) • mkComplexified K L hKL x y =
      mkComplexified K L hKL (opJ K.starProjection L.starProjection y)
        (-(opJ K.starProjection L.starProjection x)) := by ext <;> simp
instance instModuleComplexComplexifiedHilbert : Module ℂ (ComplexifiedHilbert K L hKL) where
  one_smul z := by ext <;> simp
  mul_smul c d z := by
    ext <;> simp [Complex.mul_re, Complex.mul_im, map_add, map_smul, map_neg,
      opJ_apply_opJ_apply K L hKL] <;> module
  smul_zero _ := by ext <;> simp
  smul_add c z w := by ext <;> simp [map_add] <;> module
  add_smul c d z := by ext <;> simp <;> module
  zero_smul _ := by ext <;> simp
private def psiFun (z : ComplexifiedHilbert K L hKL) : WithLp 2 (TauCeti.Complexification V) :=
  WithLp.toLp 2 ⟨z.fst, -(opJ K.starProjection L.starProjection z.snd)⟩
private lemma psiFun_add (z w : ComplexifiedHilbert K L hKL) :
    psiFun K L hKL (z + w) = psiFun K L hKL z + psiFun K L hKL w :=
  WithLp.ofLp_injective 2 (TauCeti.Complexification.ext rfl (by simp [psiFun, map_add]; abel))
private lemma psiFun_smul (c : ℂ) (z : ComplexifiedHilbert K L hKL) :
    psiFun K L hKL (c • z) = c • psiFun K L hKL z :=
  WithLp.ofLp_injective 2 (TauCeti.Complexification.ext (by simp [psiFun, sub_eq_add_neg])
    (by simp [psiFun, map_add, map_smul, map_neg, opJ_apply_opJ_apply K L hKL, add_comm]))
private lemma inner_opJ_opJ (hKL : IsCompl K L) (x y : V) :
    ⟪opJ K.starProjection L.starProjection x, opJ K.starProjection L.starProjection y⟫_ℝ =
      ⟪x, y⟫_ℝ := by
  rw [← adjoint_inner_right, adjoint_opJ (isStarProjection_starProjection (U := K)).isSelfAdjoint
    (isStarProjection_starProjection (U := L)).isSelfAdjoint, opJ_apply_opJ_apply K L hKL]
private lemma norm_psiFun (z : ComplexifiedHilbert K L hKL) : ‖psiFun K L hKL z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.complexification_norm_sq_eq]
  change ‖z.fst‖ ^ 2 + ‖-(opJ K.starProjection L.starProjection z.snd)‖ ^ 2 = ‖z.toProd‖ ^ 2
  rw [norm_neg, WithLp.prod_norm_sq_eq_of_L2, ← real_inner_self_eq_norm_sq (opJ _ _ _),
    inner_opJ_opJ K L hKL, real_inner_self_eq_norm_sq]; rfl
private lemma inner_psiFun (z w : ComplexifiedHilbert K L hKL) :
    ⟪psiFun K L hKL z, psiFun K L hKL w⟫_ℂ =
      (⟨⟪z.fst, w.fst⟫_ℝ + ⟪z.snd, w.snd⟫_ℝ,
        ⟪opJ K.starProjection L.starProjection z.snd, w.fst⟫_ℝ -
          ⟪z.fst, opJ K.starProjection L.starProjection w.snd⟫_ℝ⟩ : ℂ) := by
  apply Complex.ext
  · simp [psiFun, inner_opJ_opJ K L hKL]
  · simp only [WithLp.complexification_im_inner, psiFun, inner_neg_left, inner_neg_right]; ring
instance instInnerProductSpaceComplexifiedHilbert :
    InnerProductSpace ℂ (ComplexifiedHilbert K L hKL) where
  norm_smul_le c z := by
    rw [← norm_psiFun K L hKL, ← norm_psiFun K L hKL, psiFun_smul]
    exact (WithLp.complexification_norm_smul c _).le
  inner z w := ⟨⟪z.fst, w.fst⟫_ℝ + ⟪z.snd, w.snd⟫_ℝ,
    ⟪opJ K.starProjection L.starProjection z.snd, w.fst⟫_ℝ -
      ⟪z.fst, opJ K.starProjection L.starProjection w.snd⟫_ℝ⟩
  norm_sq_eq_re_inner z := by
    rw [← norm_psiFun K L hKL, norm_sq_eq_re_inner (𝕜 := ℂ), inner_psiFun]
  conj_inner_symm z w := by
    change starRingEnd ℂ _ = _; rw [← inner_psiFun, ← inner_psiFun, inner_conj_symm]
  add_left z w u := by
    rw [← inner_psiFun K L hKL (z + w), ← inner_psiFun K L hKL z, ← inner_psiFun K L hKL w,
      psiFun_add, inner_add_left]
  smul_left z w c := by
    change _ = starRingEnd ℂ c * _; rw [← inner_psiFun, ← inner_psiFun, psiFun_smul,
      inner_smul_left]
theorem inner_complexified_re (z w : ComplexifiedHilbert K L hKL) :
    (⟪z, w⟫_ℂ).re = ⟪z.fst, w.fst⟫_ℝ + ⟪z.snd, w.snd⟫_ℝ := by rfl
theorem inner_complexified_im (z w : ComplexifiedHilbert K L hKL) :
    (⟪z, w⟫_ℂ).im = ⟪opJ K.starProjection L.starProjection z.snd, w.fst⟫_ℝ -
      ⟪z.fst, opJ K.starProjection L.starProjection w.snd⟫_ℝ := by rfl
@[simp] theorem toProd_real_smul (r : ℝ) (z : ComplexifiedHilbert K L hKL) :
    (r • z).toProd = r • z.toProd := by rw [← Complex.coe_smul, toProd_smul]; simp
@[simp] theorem fst_real_smul (c : ℝ) (z : ComplexifiedHilbert K L hKL) :
    (c • z).fst = c • z.fst := by
  simp [ComplexifiedHilbert.fst_def, toProd_real_smul]
@[simp] theorem snd_real_smul (c : ℝ) (z : ComplexifiedHilbert K L hKL) :
    (c • z).snd = c • z.snd := by
  simp [ComplexifiedHilbert.snd_def, toProd_real_smul]
/-- Unitary `ℂ`-linear isometric equivalence $\mathscr H \simeq_{\ell_i}^{\mathbb C} V_{\mathbb C}$
given by $[x, y] \mapsto x - i J y$. -/
def complexifiedEquivComplexification :
    ComplexifiedHilbert K L hKL ≃ₗᵢ[ℂ] WithLp 2 (TauCeti.Complexification V) where
  toFun z := WithLp.toLp 2 ⟨z.fst, -(opJ K.starProjection L.starProjection z.snd)⟩
  invFun u := mkComplexified K L hKL u.ofLp.re
    (-(opJ K.starProjection L.starProjection u.ofLp.im))
  map_add' z w := by exact psiFun_add K L hKL z w
  map_smul' c z := by exact psiFun_smul K L hKL c z
  left_inv z := by ext <;> simp [opJ_apply_opJ_apply K L hKL]
  right_inv u := by
    exact WithLp.ofLp_injective 2
      (TauCeti.Complexification.ext rfl (by simp [opJ_apply_opJ_apply K L hKL]))
  norm_map' z := by exact norm_psiFun K L hKL z
/-- Real-linear isometric equivalence $\mathscr H \simeq_{\ell_i}^{\mathbb R}$
`WithLp 2 (V × V)`. -/
def complexifiedEquivProd : ComplexifiedHilbert K L hKL ≃ₗᵢ[ℝ] WithLp 2 (V × V) where
  toFun := ComplexifiedHilbert.toProd
  invFun := ComplexifiedHilbert.ofProd
  map_add' _ _ := rfl
  map_smul' := toProd_real_smul K L hKL
  left_inv := fun ⟨_⟩ ↦ rfl
  right_inv _ := rfl
  norm_map' _ := rfl
instance instCompleteSpaceComplexifiedHilbert : CompleteSpace (ComplexifiedHilbert K L hKL) :=
  (complexifiedEquivProd K L hKL).toIsometryEquiv.completeSpace

/-- The paper's first-slot-linear sesquilinear inner product
$(z, w)_s := \langle w, z \rangle_{\mathbb C}$ on $\mathscr H$ (`kms24v5.tex`, lines 1294--1306). -/
def sesqForm (z w : ComplexifiedHilbert K L hKL) : ℂ := ⟪w, z⟫_ℂ

theorem sesqForm_def (z w : ComplexifiedHilbert K L hKL) :
    sesqForm K L hKL z w = ⟪w, z⟫_ℂ := by rfl

/-- Explicit four-term expansion of $([x, y], [u, v])_s$ (`kms24v5.tex`, line 1305). -/
theorem sesqForm_eq (z w : ComplexifiedHilbert K L hKL) :
    sesqForm K L hKL z w =
      (⟪z.fst, w.fst⟫_ℝ : ℂ) + (⟪z.snd, w.snd⟫_ℝ : ℂ) +
        Complex.I * (⟪z.fst, opJ K.starProjection L.starProjection w.snd⟫_ℝ : ℂ) -
        Complex.I * (⟪opJ K.starProjection L.starProjection z.snd, w.fst⟫_ℝ : ℂ) := by
  apply Complex.ext <;>
    simp [sesqForm_def, inner_complexified_re, inner_complexified_im, real_inner_comm]

@[simp] theorem sesqForm_inl_inl (x y : V) :
    sesqForm K L hKL (mkComplexified K L hKL x 0) (mkComplexified K L hKL y 0) =
      (⟪x, y⟫_ℝ : ℂ) := by rw [sesqForm_eq]; simp
@[simp] theorem sesqForm_smul_left (c : ℂ) (z w : ComplexifiedHilbert K L hKL) :
    sesqForm K L hKL (c • z) w = c * sesqForm K L hKL z w := inner_smul_right w z c
@[simp] theorem sesqForm_smul_right (c : ℂ) (z w : ComplexifiedHilbert K L hKL) :
    sesqForm K L hKL z (c • w) = starRingEnd ℂ c * sesqForm K L hKL z w := inner_smul_left w z c
theorem sesqForm_I_smul_left (z w : ComplexifiedHilbert K L hKL) :
    sesqForm K L hKL ((Complex.I : ℂ) • z) w = Complex.I * sesqForm K L hKL z w :=
  sesqForm_smul_left K L hKL Complex.I z w

/-- Image of $[x, y] \in \mathscr H$ under the unitary equivalence
`complexifiedEquivComplexification` is $x - i J y$ in `WithLp 2 (TauCeti.Complexification V)`
(`kms24v5.tex`, line 1297). -/
theorem complexifiedEquivComplexification_mkComplexified (x y : V) :
    complexifiedEquivComplexification K L hKL (mkComplexified K L hKL x y) =
      WithLp.toLp 2 (TauCeti.Complexification.ofReal x) -
        (Complex.I : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal
          (opJ K.starProjection L.starProjection y)) := by
  apply WithLp.ofLp_injective 2
  apply TauCeti.Complexification.ext
  · change (mkComplexified K L hKL x y).fst = _
    simp [sub_eq_add_neg]
  · change -(opJ K.starProjection L.starProjection (mkComplexified K L hKL x y).snd) = _
    simp [sub_eq_add_neg]

/-- Comparison of `sesqForm` with the canonical complexified inner product on
`WithLp 2 (TauCeti.Complexification V)`: under $[x, y] \mapsto x - i J y$ and
$[u, v] \mapsto u - i J v$, $([x, y], [u, v])_s = \langle u - i J v, x - i J y \rangle_{\mathbb C}$
(which corresponds to $\tilde{s}(x - i J y, u - i J v)$ in the physics convention of
`kms24v5.tex`, lines 1296--1306). -/
theorem sesqForm_eq_complexification_inner (x y u v : V) :
    sesqForm K L hKL (mkComplexified K L hKL x y) (mkComplexified K L hKL u v) =
      ⟪WithLp.toLp 2 (TauCeti.Complexification.ofReal u) -
          (Complex.I : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal
            (opJ K.starProjection L.starProjection v)),
        WithLp.toLp 2 (TauCeti.Complexification.ofReal x) -
          (Complex.I : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal
            (opJ K.starProjection L.starProjection y))⟫_ℂ := by
  rw [sesqForm_def, ← (complexifiedEquivComplexification K L hKL).inner_map_map,
    complexifiedEquivComplexification_mkComplexified,
    complexifiedEquivComplexification_mkComplexified]

/-- Refutation of the sign typo $([x, y], [u, v])_s = \tilde{s}(x - i J y, u + i J v)$ in
`kms24v5.tex`, line 1298 (first-slot $\mathbb C$-linear convention): for any nontrivial real
Hilbert space $V$, no first-slot $\mathbb C$-linear, second-slot conjugate-linear form $B$ on
`WithLp 2 (TauCeti.Complexification V)` extending the real inner product on real vectors can
satisfy $([x, y], [u, v])_s = B(x - i J y, u + i J v)$ for all $x, y, u, v \in V$. -/
theorem not_exists_sesq_leftLinear_eq_sub_add [Nontrivial V] :
    ¬ ∃ B : WithLp 2 (TauCeti.Complexification V) →ₗ[ℂ]
        (WithLp 2 (TauCeti.Complexification V) →ₗ⋆[ℂ] ℂ),
      (∀ x y : V,
        B (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))
          (WithLp.toLp 2 (TauCeti.Complexification.ofReal y)) = (⟪x, y⟫_ℝ : ℂ)) ∧
      (∀ x y u v : V,
        sesqForm K L hKL (mkComplexified K L hKL x y) (mkComplexified K L hKL u v) =
          B (WithLp.toLp 2 (TauCeti.Complexification.ofReal x) -
              (Complex.I : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal
                (opJ K.starProjection L.starProjection y)))
            (WithLp.toLp 2 (TauCeti.Complexification.ofReal u) +
              (Complex.I : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal
                (opJ K.starProjection L.starProjection v)))) := by
  rintro ⟨B, hB_real, hB_eq⟩
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  let J := opJ K.starProjection L.starProjection
  have hJJ : J (J e) = e := opJ_apply_opJ_apply K L hKL e
  have h1 := hB_eq 0 (J e) 0 (J e)
  have hlhs : sesqForm K L hKL (mkComplexified K L hKL 0 (J e))
      (mkComplexified K L hKL 0 (J e)) = (⟪e, e⟫_ℝ : ℂ) := by
    rw [sesqForm_eq, fst_mkComplexified, snd_mkComplexified]
    change (⟪(0 : V), (0 : V)⟫_ℝ : ℂ) + (⟪J e, J e⟫_ℝ : ℂ) +
      Complex.I * (⟪(0 : V), J (J e)⟫_ℝ : ℂ) -
      Complex.I * (⟪J (J e), (0 : V)⟫_ℝ : ℂ) = (⟪e, e⟫_ℝ : ℂ)
    rw [inner_opJ_opJ K L hKL]
    simp
  have hrhs : B (WithLp.toLp 2 (TauCeti.Complexification.ofReal (0 : V)) -
        (Complex.I : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal (J (J e))))
      (WithLp.toLp 2 (TauCeti.Complexification.ofReal (0 : V)) +
        (Complex.I : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal (J (J e)))) =
      -(⟪e, e⟫_ℝ : ℂ) := by
    have h0 : WithLp.toLp 2 (TauCeti.Complexification.ofReal (0 : V)) = 0 := by simp
    rw [hJJ, h0, zero_sub, zero_add, map_neg, LinearMap.neg_apply]
    rw [LinearMap.map_smulₛₗ B Complex.I, LinearMap.smul_apply, LinearMap.map_smulₛₗ]
    simp [hB_real, ← mul_assoc]
  rw [hlhs, hrhs] at h1
  have hnorm : (⟪e, e⟫_ℝ : ℂ) = 0 := by
    have h2 : (2 : ℂ) * (⟪e, e⟫_ℝ : ℂ) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact he (inner_self_eq_zero.mp (Complex.ofReal_eq_zero.mp hnorm))

/-- Refutation of the sign typo $([x, y], [u, v])_s = \tilde{s}(x - i J y, u + i J v)$ in
`kms24v5.tex`, line 1298 (mathlib first-slot conjugate-linear, second-slot $\mathbb C$-linear
convention): for any nontrivial real Hilbert space $V$, no such sesquilinear form $B$ on
`WithLp 2 (TauCeti.Complexification V)` extending the real inner product on real vectors can
satisfy $([x, y], [u, v])_s = B(x - i J y, u + i J v)$ for all $x, y, u, v \in V$. -/
theorem not_exists_sesq_rightLinear_eq_sub_add [Nontrivial V] :
    ¬ ∃ B : WithLp 2 (TauCeti.Complexification V) →ₗ⋆[ℂ]
        (WithLp 2 (TauCeti.Complexification V) →ₗ[ℂ] ℂ),
      (∀ x y : V,
        B (WithLp.toLp 2 (TauCeti.Complexification.ofReal x))
          (WithLp.toLp 2 (TauCeti.Complexification.ofReal y)) = (⟪x, y⟫_ℝ : ℂ)) ∧
      (∀ x y u v : V,
        sesqForm K L hKL (mkComplexified K L hKL x y) (mkComplexified K L hKL u v) =
          B (WithLp.toLp 2 (TauCeti.Complexification.ofReal x) -
              (Complex.I : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal
                (opJ K.starProjection L.starProjection y)))
            (WithLp.toLp 2 (TauCeti.Complexification.ofReal u) +
              (Complex.I : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal
                (opJ K.starProjection L.starProjection v)))) := by
  rintro ⟨B, hB_real, hB_eq⟩
  obtain ⟨e, he⟩ := exists_ne (0 : V)
  let J := opJ K.starProjection L.starProjection
  have hJJ : J (J e) = e := opJ_apply_opJ_apply K L hKL e
  have h1 := hB_eq 0 (J e) 0 (J e)
  have hlhs : sesqForm K L hKL (mkComplexified K L hKL 0 (J e))
      (mkComplexified K L hKL 0 (J e)) = (⟪e, e⟫_ℝ : ℂ) := by
    rw [sesqForm_eq, fst_mkComplexified, snd_mkComplexified]
    change (⟪(0 : V), (0 : V)⟫_ℝ : ℂ) + (⟪J e, J e⟫_ℝ : ℂ) +
      Complex.I * (⟪(0 : V), J (J e)⟫_ℝ : ℂ) -
      Complex.I * (⟪J (J e), (0 : V)⟫_ℝ : ℂ) = (⟪e, e⟫_ℝ : ℂ)
    rw [inner_opJ_opJ K L hKL]
    simp
  have hrhs : B (WithLp.toLp 2 (TauCeti.Complexification.ofReal (0 : V)) -
        (Complex.I : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal (J (J e))))
      (WithLp.toLp 2 (TauCeti.Complexification.ofReal (0 : V)) +
        (Complex.I : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal (J (J e)))) =
      -(⟪e, e⟫_ℝ : ℂ) := by
    have h0 : WithLp.toLp 2 (TauCeti.Complexification.ofReal (0 : V)) = 0 := by simp
    rw [hJJ, h0, zero_sub, zero_add, map_neg, LinearMap.neg_apply]
    rw [LinearMap.map_smulₛₗ B Complex.I, LinearMap.smul_apply, LinearMap.map_smulₛₗ]
    simp [hB_real, ← mul_assoc]
  rw [hlhs, hrhs] at h1
  have hnorm : (⟪e, e⟫_ℝ : ℂ) = 0 := by
    have h2 : (2 : ℂ) * (⟪e, e⟫_ℝ : ℂ) = 0 := by linear_combination h1
    exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
  exact he (inner_self_eq_zero.mp (Complex.ofReal_eq_zero.mp hnorm))

/-- Concrete witness refuting $([x, y], [u, v])_s = \langle u + i J v, x - i J y \rangle$
(`kms24v5.tex`, line 1298) on $\mathbb R^3$ (`EuclideanSpace ℝ (Fin 3)`) with $K = \mathbb R e_0$
and $L = K^\perp$. -/
theorem not_sesqForm_eq_complexification_sub_add_on_R3 :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := ℝ ∙ e₀
    let hKL : IsCompl K Kᗮ := K.isCompl_orthogonal
    ¬ ∀ x y u v : EuclideanSpace ℝ (Fin 3),
        sesqForm K Kᗮ hKL (mkComplexified K Kᗮ hKL x y) (mkComplexified K Kᗮ hKL u v) =
          ⟪WithLp.toLp 2 (TauCeti.Complexification.ofReal u) +
              (Complex.I : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal
                (opJ K.starProjection Kᗮ.starProjection v)),
            WithLp.toLp 2 (TauCeti.Complexification.ofReal x) -
              (Complex.I : ℂ) • WithLp.toLp 2 (TauCeti.Complexification.ofReal
                (opJ K.starProjection Kᗮ.starProjection y))⟫_ℂ := by
  intro e₀ K hKL h
  apply not_exists_sesq_leftLinear_eq_sub_add K Kᗮ hKL
  refine ⟨(innerₛₗ ℂ (E := WithLp 2 (TauCeti.Complexification (EuclideanSpace ℝ (Fin 3))))).flip,
    fun x y ↦ ?_, fun x y u v ↦ (h x y u v).trans ?_⟩
  · rw [LinearMap.flip_apply, innerₛₗ_apply_apply]
    apply Complex.ext <;> simp [real_inner_comm]
  · rw [LinearMap.flip_apply, innerₛₗ_apply_apply]
/-- The symplectic form $\omega_s(z, w) = \langle z_1, J w_2 \rangle - \langle J z_2, w_1 \rangle$
arising as the imaginary part of $(z, w)_s$ (`kms24v5.tex`, line 1342). -/
def symplecticForm (z w : ComplexifiedHilbert K L hKL) : ℝ :=
  ⟪z.fst, opJ K.starProjection L.starProjection w.snd⟫_ℝ -
    ⟪opJ K.starProjection L.starProjection z.snd, w.fst⟫_ℝ
theorem symplecticForm_def (z w : ComplexifiedHilbert K L hKL) :
    symplecticForm K L hKL z w =
      ⟪z.fst, opJ K.starProjection L.starProjection w.snd⟫_ℝ -
        ⟪opJ K.starProjection L.starProjection z.snd, w.fst⟫_ℝ := by rfl
@[simp] theorem symplecticForm_eq_im_sesqForm (z w : ComplexifiedHilbert K L hKL) :
    (sesqForm K L hKL z w).im = symplecticForm K L hKL z w := by
  simp [sesqForm_def, inner_complexified_im, symplecticForm_def, real_inner_comm]
theorem symplecticForm_swap (z w : ComplexifiedHilbert K L hKL) :
    symplecticForm K L hKL z w = -symplecticForm K L hKL w z := by
  simp only [symplecticForm_def, real_inner_comm]; ring
/-- **Proposition 3.1 (first identity)** (`kms24v5.tex`, lines 1326--1331). -/
theorem sesqForm_mem_left_mem_right {x y u v : V} (hx : x ∈ K) (hy : y ∈ K) (hu : u ∈ L)
    (hv : v ∈ L) :
    sesqForm K L hKL (mkComplexified K L hKL x y) (mkComplexified K L hKL u v) =
      (⟪x, u⟫_ℝ + ⟪y, v⟫_ℝ : ℂ) := by
  rw [sesqForm_eq, fst_mkComplexified, snd_mkComplexified, fst_mkComplexified, snd_mkComplexified,
    real_inner_comm (opJ K.starProjection L.starProjection v) x,
    (inner_opJ_eq_zero_of_mem K L hKL hx hv).2,
    (inner_opJ_eq_zero_of_mem K L hKL hy hu).1]; simp
theorem inner_mem_right_mem_left {x y u v : V} (hx : x ∈ K) (hy : y ∈ K) (hu : u ∈ L)
    (hv : v ∈ L) :
    ⟪mkComplexified K L hKL u v, mkComplexified K L hKL x y⟫_ℂ = (⟪x, u⟫_ℝ + ⟪y, v⟫_ℝ : ℂ) :=
  sesqForm_mem_left_mem_right K L hKL hx hy hu hv
/-- **Proposition 3.1 (second identity)** (`kms24v5.tex`, lines 1332--1335). -/
theorem sesqForm_mem_prod {x y u v : V} (hx : x ∈ K) (hy : y ∈ K) (hu : u ∈ L) (hv : v ∈ L) :
    sesqForm K L hKL (mkComplexified K L hKL x u) (mkComplexified K L hKL y v) =
      (⟪x, y⟫_ℝ + ⟪u, v⟫_ℝ : ℂ) := by
  rw [sesqForm_eq, fst_mkComplexified, snd_mkComplexified, fst_mkComplexified, snd_mkComplexified,
    real_inner_comm (opJ K.starProjection L.starProjection v) x,
    (inner_opJ_eq_zero_of_mem K L hKL hx hv).2,
    (inner_opJ_eq_zero_of_mem K L hKL hy hu).2]; simp
theorem inner_mem_prod {x y u v : V} (hx : x ∈ K) (hy : y ∈ K) (hu : u ∈ L) (hv : v ∈ L) :
    ⟪mkComplexified K L hKL y v, mkComplexified K L hKL x u⟫_ℂ = (⟪x, y⟫_ℝ + ⟪u, v⟫_ℝ : ℂ) :=
  sesqForm_mem_prod K L hKL hx hy hu hv
/-- Isotropy $\omega_s([x, u], [y, v]) = 0$ on $K \oplus L$ (`kms24v5.tex`, lines 1344--1345). -/
theorem symplecticForm_mem_prod_eq_zero {x y u v : V} (hx : x ∈ K) (hy : y ∈ K) (hu : u ∈ L)
    (hv : v ∈ L) :
    symplecticForm K L hKL (mkComplexified K L hKL x u) (mkComplexified K L hKL y v) = 0 := by
  rw [← symplecticForm_eq_im_sesqForm, sesqForm_mem_prod K L hKL hx hy hu hv]; norm_cast

/-- Maximal isotropy (Lagrangian property) of $K \oplus L$ with respect to $\omega_s$
(`kms24v5.tex`, lines 1345--1347). -/
theorem lagrangian_prod_subspace :
    {z : ComplexifiedHilbert K L hKL |
        ∀ y ∈ K, ∀ v ∈ L, symplecticForm K L hKL z (mkComplexified K L hKL y v) = 0} =
      {z : ComplexifiedHilbert K L hKL | z.fst ∈ K ∧ z.snd ∈ L} := by
  let J := opJ K.starProjection L.starProjection
  ext z; refine ⟨fun hz ↦ ⟨?_, ?_⟩, fun ⟨hx, hu⟩ y hy v hv ↦ ?_⟩
  · have hKorth : z.fst ∈ Kᗮᗮ := (Kᗮ.mem_orthogonal z.fst).2 fun w hw ↦ by
      rcases Submodule.mem_map.1 ((map_opJ_right K L hKL).symm ▸ hw) with ⟨v, hvL, rfl⟩
      simpa [symplecticForm_def, real_inner_comm] using hz 0 K.zero_mem v hvL
    have hproj : Kᗮ.starProjection z.fst = 0 :=
      LinearMap.mem_ker.1 (Submodule.ker_starProjection Kᗮ ▸ hKorth)
    have hd := Submodule.starProjection_add_starProjection_orthogonal (K := K) z.fst
    rw [hproj, add_zero] at hd
    exact hd ▸ Submodule.starProjection_apply_mem K z.fst
  · have hJz : J z.snd ∈ Kᗮ := (K.mem_orthogonal (J z.snd)).2 fun y hyK ↦ by
      simpa [symplecticForm_def, real_inner_comm] using hz y hyK 0 L.zero_mem
    rcases Submodule.mem_map.1 ((map_opJ_right K L hKL).symm ▸ hJz) with ⟨v, hvL, hv⟩
    have hzv : z.snd = v := by simpa [J, opJ_apply_opJ_apply K L hKL] using congrArg J hv.symm
    exact hzv ▸ hvL
  · rw [← mkComplexified_fst_snd K L hKL z]
    exact symplecticForm_mem_prod_eq_zero K L hKL hx hy hu hv

end ComplexifiedNorm

end Complexification

/-! ### Sections 3.3 & 3.4: Complex-Linear `[A : B]` and Antilinear `[A .. B]` Operators -/

section ComplexAndAntilinearOps

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (K L : Submodule ℝ V) [K.HasOrthogonalProjection] [L.HasOrthogonalProjection] (hKL : IsCompl K L)

/-- Complex-linear operator $[A : B]$ on $\mathscr H$ with real block matrix
`[[A, B J], [-J B, J A J]]` (`kms24v5.tex`, lines 1353--1378). -/
def complexOp (A B : V →L[ℝ] V) :
    ComplexifiedHilbert K L hKL →L[ℂ] ComplexifiedHilbert K L hKL :=
  let J := opJ K.starProjection L.starProjection
  let M := blockOp A (B * J) (-J * B) (J * A * J)
  { toFun z := ⟨M z.toProd⟩
    map_add' z w := congrArg ComplexifiedHilbert.ofProd (M.map_add z.toProd w.toProd)
    map_smul' c z := by
      have hw : M (opi J z.toProd) = opi J (M z.toProd) :=
        WithLp.ofLp_injective 2 <| Prod.ext
          (by change (M (opi J z.toProd)).fst = (opi J (M z.toProd)).fst
              simp [M, J, map_add, map_neg, opJ_apply_opJ_apply K L hKL]; abel)
          (by change (M (opi J z.toProd)).snd = (opi J (M z.toProd)).snd
              simp [M, J, map_add, map_neg, opJ_apply_opJ_apply K L hKL])
      refine congrArg ComplexifiedHilbert.ofProd ?_
      rw [RingHom.id_apply, toProd_smul, map_add, map_smul, map_smul, hw]
    cont := (complexifiedEquivProd K L hKL).symm.continuous.comp
      (M.continuous.comp (complexifiedEquivProd K L hKL).continuous) }

theorem toProd_complexOp_apply (A B : V →L[ℝ] V) (z : ComplexifiedHilbert K L hKL) :
    (complexOp K L hKL A B z).toProd =
      let J := opJ K.starProjection L.starProjection
      blockOp A (B * J) (-J * B) (J * A * J) z.toProd := by rfl
@[simp] theorem fst_complexOp_apply (A B : V →L[ℝ] V) (z : ComplexifiedHilbert K L hKL) :
    (complexOp K L hKL A B z).fst =
      A z.fst + B (opJ K.starProjection L.starProjection z.snd) := by rfl
@[simp] theorem snd_complexOp_apply (A B : V →L[ℝ] V) (z : ComplexifiedHilbert K L hKL) :
    (complexOp K L hKL A B z).snd =
      -(opJ K.starProjection L.starProjection (B z.fst)) +
        opJ K.starProjection L.starProjection
          (A (opJ K.starProjection L.starProjection z.snd)) := by
  simp [ComplexifiedHilbert.snd_def, ComplexifiedHilbert.fst_def, toProd_complexOp_apply]
@[simp] theorem complexOp_zero_zero : complexOp K L hKL 0 0 = 0 := by ext z <;> simp
@[simp] theorem complexOp_one_zero : complexOp K L hKL 1 0 = 1 := by
  ext z <;> simp [opJ_apply_opJ_apply K L hKL]
@[simp] theorem complexOp_zero_one_apply (z : ComplexifiedHilbert K L hKL) :
    complexOp K L hKL 0 1 z = (Complex.I : ℂ) • z := by ext <;> simp
theorem toProd_complexOp_zero_one (z : ComplexifiedHilbert K L hKL) :
    (complexOp K L hKL 0 1 z).toProd =
      opi (opJ K.starProjection L.starProjection) z.toProd := by
  rw [complexOp_zero_one_apply, I_smul_toProd]
theorem sesqForm_complexOp_left (A B : V →L[ℝ] V) (z w : ComplexifiedHilbert K L hKL) :
    sesqForm K L hKL (complexOp K L hKL A B z) w =
      sesqForm K L hKL z (complexOp K L hKL (A†) (-B†) w) := by
  have hJsa : (opJ K.starProjection L.starProjection)† =
      opJ K.starProjection L.starProjection :=
    adjoint_opJ (isStarProjection_starProjection (U := K)).isSelfAdjoint
      (isStarProjection_starProjection (U := L)).isSelfAdjoint
  have hJadj (x y : V) :
      ⟪opJ K.starProjection L.starProjection x, y⟫_ℝ =
        ⟪x, opJ K.starProjection L.starProjection y⟫_ℝ := by rw [← adjoint_inner_right, hJsa]
  apply Complex.ext <;>
    (simp only [sesqForm_def, inner_complexified_re, inner_complexified_im, fst_complexOp_apply,
      snd_complexOp_apply, neg_apply, inner_add_left, inner_add_right, inner_neg_left,
      inner_neg_right, map_add, map_neg, opJ_apply_opJ_apply K L hKL, hJadj,
      adjoint_inner_left]; ring)
/-- Adjoint formula $[A : B]^\star = [A^\dagger : -B^\dagger]$ (`kms24v5.tex`, line 1398). -/
@[simp] theorem adjoint_complexOp (A B : V →L[ℝ] V) :
    (complexOp K L hKL A B)† = complexOp K L hKL (A†) (-B†) :=
  ((eq_adjoint_iff _ _).2 fun w z ↦ (sesqForm_complexOp_left K L hKL A B z w).symm).symm
/-- Product formula $[A : B][C : D] = [A C - B D : A D + B C]$ (`kms24v5.tex`, line 1417). -/
theorem complexOp_mul_complexOp (A B C D : V →L[ℝ] V) :
    complexOp K L hKL A B * complexOp K L hKL C D =
      complexOp K L hKL (A * C - B * D) (A * D + B * C) := by
  ext z <;> (simp [map_add, map_neg, opJ_apply_opJ_apply K L hKL, sub_eq_add_neg]; abel)
/-- Positive-operator product $[A : B]^\star [A : B] = [A^\dagger A + B^\dagger B :
A^\dagger B - B^\dagger A]$ (`kms24v5.tex`, line 1433). -/
theorem adjoint_complexOp_mul_self (A B : V →L[ℝ] V) :
    (complexOp K L hKL A B)† * complexOp K L hKL A B =
      complexOp K L hKL (A† * A + B† * B) (A† * B - B† * A) := by
  rw [adjoint_complexOp, complexOp_mul_complexOp]; simp [sub_eq_add_neg]
theorem toProd_complexOp_zero_right_of_commute {T : V →L[ℝ] V}
    (hTJ : Commute T (opJ K.starProjection L.starProjection)) (z : ComplexifiedHilbert K L hKL) :
    (complexOp K L hKL T 0 z).toProd = blockOp T 0 0 T z.toProd := by
  have hJTJ : opJ K.starProjection L.starProjection * T *
      opJ K.starProjection L.starProjection = T := by
    rw [mul_assoc, hTJ.eq, ← mul_assoc, opJ_mul_opJ_eq_one K L hKL, one_mul]
  simp [toProd_complexOp_apply, hJTJ]
theorem complexOp_nonneg_of_nonneg {T : V →L[ℝ] V} (hT : 0 ≤ T) :
    0 ≤ complexOp K L hKL T 0 := by
  have hsq : (CFC.sqrt T)† * CFC.sqrt T = T := by
    change star (CFC.sqrt T) * CFC.sqrt T = T
    rw [(nonneg_iff_isPositive.1 (CFC.sqrt_nonneg T)).isSelfAdjoint.star_eq,
      CFC.sqrt_mul_sqrt_self T hT]
  have heq : (complexOp K L hKL (CFC.sqrt T) 0)† * complexOp K L hKL (CFC.sqrt T) 0 =
      complexOp K L hKL T 0 := by rw [adjoint_complexOp_mul_self]; simp [hsq]
  exact heq ▸ star_mul_self_nonneg (complexOp K L hKL (CFC.sqrt T) 0)
theorem isStrictlyPositive_complexOp_of_isStrictlyPositive {T : V →L[ℝ] V}
    (hT : IsStrictlyPositive T) : IsStrictlyPositive (complexOp K L hKL T 0) := by
  obtain ⟨u, hu⟩ := hT.isUnit
  have hunit : IsUnit (complexOp K L hKL T 0) :=
    ⟨⟨complexOp K L hKL T 0, complexOp K L hKL (↑u⁻¹) 0,
      by rw [complexOp_mul_complexOp, ← hu]; simp [Units.mul_inv],
      by rw [complexOp_mul_complexOp, ← hu]; simp [Units.inv_mul]⟩, rfl⟩
  exact hunit.isStrictlyPositive (complexOp_nonneg_of_nonneg K L hKL hT.nonneg)

/-- The canonical unital `ℝ`-star-algebra homomorphism $A \mapsto [A : 0]$ from
`V →L[ℝ] V` into `ComplexifiedHilbert K L hKL →L[ℂ] ComplexifiedHilbert K L hKL`. -/
def complexOpZeroStarAlgHom :
    (V →L[ℝ] V) →⋆ₐ[ℝ] (ComplexifiedHilbert K L hKL →L[ℂ] ComplexifiedHilbert K L hKL) where
  toFun A := complexOp K L hKL A 0
  map_one' := complexOp_one_zero K L hKL
  map_mul' A B := by rw [complexOp_mul_complexOp]; simp
  map_zero' := complexOp_zero_zero K L hKL
  map_add' A B := by ext z <;> simp [map_add]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext z <;> simp [opJ_apply_opJ_apply K L hKL]
  map_star' A := by change complexOp K L hKL (A†) 0 = (complexOp K L hKL A 0)†; simp

theorem complexOpZeroStarAlgHom_def :
    complexOpZeroStarAlgHom K L hKL =
      { toFun := fun A ↦ complexOp K L hKL A 0
        map_one' := complexOp_one_zero K L hKL
        map_mul' := fun A B ↦ by rw [complexOp_mul_complexOp]; simp
        map_zero' := complexOp_zero_zero K L hKL
        map_add' := fun A B ↦ by ext z <;> simp [map_add]
        commutes' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
          ext z <;> simp [opJ_apply_opJ_apply K L hKL]
        map_star' := fun A ↦ by
          change complexOp K L hKL (A†) 0 = (complexOp K L hKL A 0)†; simp } := by rfl

@[simp] theorem complexOpZeroStarAlgHom_apply (A : V →L[ℝ] V) :
    complexOpZeroStarAlgHom K L hKL A = complexOp K L hKL A 0 := by rfl

/-- Norm-continuity of $A \mapsto [A : 0]$ (`complexOpZeroStarAlgHom`), enabling functional
calculus transport (`StarAlgHom.map_cfc`). -/
theorem continuous_complexOpZeroStarAlgHom :
    Continuous (complexOpZeroStarAlgHom K L hKL) := by
  let J := opJ K.starProjection L.starProjection
  refine AddMonoidHomClass.continuous_of_bound (complexOpZeroStarAlgHom K L hKL)
    (1 + ‖J‖ ^ 2) fun A ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  have hle := opNorm_blockOp_le A (0 : V →L[ℝ] V) 0 (J * A * J)
  simp only [norm_zero, add_zero] at hle
  have hJ : ‖J * A * J‖ ≤ ‖J‖ ^ 2 * ‖A‖ :=
    (opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right (opNorm_comp_le _ _)
      (norm_nonneg _)).trans (le_of_eq (by ring)))
  calc ‖complexOpZeroStarAlgHom K L hKL A z‖
      = ‖(complexOp K L hKL A 0 z).toProd‖ := (norm_toProd K L hKL _).symm
    _ = ‖blockOp A 0 0 (J * A * J) z.toProd‖ := by
        dsimp only [J]; rw [toProd_complexOp_apply]; simp only [zero_mul, mul_zero]
    _ ≤ ‖blockOp A 0 0 (J * A * J)‖ * ‖z.toProd‖ := le_opNorm _ _
    _ ≤ (‖A‖ + ‖J * A * J‖) * ‖z‖ := by
        rw [norm_toProd]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    _ ≤ (1 + ‖J‖ ^ 2) * ‖A‖ * ‖z‖ := by nlinarith [norm_nonneg z]

/-- Conjugate-linear operator $[A \cdot\cdot B]$ on $\mathscr H$ with real block matrix
`[[A, B J], [J B, -J A J]]` (`kms24v5.tex`, lines 1440--1464). -/
def antilinearOp (A B : V →L[ℝ] V) :
    ComplexifiedHilbert K L hKL →SL[starRingEnd ℂ] ComplexifiedHilbert K L hKL :=
  let J := opJ K.starProjection L.starProjection
  let N := blockOp A (B * J) (J * B) (-J * A * J)
  { toFun z := ⟨N z.toProd⟩
    map_add' z w := congrArg ComplexifiedHilbert.ofProd (N.map_add z.toProd w.toProd)
    map_smul' c z := by
      have hw : N (opi J z.toProd) = -(opi J (N z.toProd)) :=
        WithLp.ofLp_injective 2 <| Prod.ext
          (by change (N (opi J z.toProd)).fst = (-(opi J (N z.toProd))).fst
              simp [N, J, map_add, map_neg, opJ_apply_opJ_apply K L hKL])
          (by change (N (opi J z.toProd)).snd = (-(opi J (N z.toProd))).snd
              simp [N, J, map_add, map_neg, opJ_apply_opJ_apply K L hKL]; abel)
      refine congrArg ComplexifiedHilbert.ofProd ?_
      change N ((c • z).toProd) =
        ((starRingEnd ℂ c) • (⟨N z.toProd⟩ : ComplexifiedHilbert K L hKL)).toProd
      rw [toProd_smul, toProd_smul, map_add, map_smul, map_smul, hw, smul_neg,
        Complex.conj_re, Complex.conj_im, neg_smul]
    cont := (complexifiedEquivProd K L hKL).symm.continuous.comp
      (N.continuous.comp (complexifiedEquivProd K L hKL).continuous) }

theorem toProd_antilinearOp_apply (A B : V →L[ℝ] V) (z : ComplexifiedHilbert K L hKL) :
    (antilinearOp K L hKL A B z).toProd =
      let J := opJ K.starProjection L.starProjection
      blockOp A (B * J) (J * B) (-J * A * J) z.toProd := by rfl
@[simp] theorem fst_antilinearOp_apply (A B : V →L[ℝ] V) (z : ComplexifiedHilbert K L hKL) :
    (antilinearOp K L hKL A B z).fst =
      A z.fst + B (opJ K.starProjection L.starProjection z.snd) := by rfl
@[simp] theorem snd_antilinearOp_apply (A B : V →L[ℝ] V) (z : ComplexifiedHilbert K L hKL) :
    (antilinearOp K L hKL A B z).snd =
      opJ K.starProjection L.starProjection (B z.fst) -
        opJ K.starProjection L.starProjection
          (A (opJ K.starProjection L.starProjection z.snd)) := by
  simp [ComplexifiedHilbert.snd_def, ComplexifiedHilbert.fst_def, toProd_antilinearOp_apply,
    sub_eq_add_neg]
theorem antilinearOp_I_smul (A B : V →L[ℝ] V) (z : ComplexifiedHilbert K L hKL) :
    antilinearOp K L hKL A B ((Complex.I : ℂ) • z) =
      -((Complex.I : ℂ) • antilinearOp K L hKL A B z) := by
  rw [(antilinearOp K L hKL A B).map_smulₛₗ, Complex.conj_I, neg_smul]

/-- Riesz adjoint $T^\star : H \to_{\overline{\mathbb C}} H$ of a bounded conjugate-linear operator,
uniquely characterized by $\langle w, T z \rangle = \langle z, T^\star w \rangle$. -/
def antilinearAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →SL[starRingEnd ℂ] H) : H →SL[starRingEnd ℂ] H :=
  let Φ : H →L[ℂ] StrongDual ℂ H := LinearMap.mkContinuous
    { toFun w :=
        { toFun z := ⟪T z, w⟫_ℂ
          map_add' z₁ z₂ := by rw [map_add, inner_add_left]
          map_smul' c z := by
            rw [T.map_smulₛₗ, inner_smul_left, RingHom.id_apply, starRingEnd_self_apply,
              smul_eq_mul]
          cont := continuous_inner.comp (T.continuous.prodMk continuous_const) }
      map_add' w₁ w₂ := by ext z; exact inner_add_right _ _ _
      map_smul' c w := by ext z; exact inner_smul_right _ _ _ }
    ‖T‖ fun w ↦ opNorm_le_bound _ (mul_nonneg (norm_nonneg T) (norm_nonneg w)) fun z ↦ by
      calc ‖⟪T z, w⟫_ℂ‖ ≤ ‖T z‖ * ‖w‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖z‖) * ‖w‖ := mul_le_mul_of_nonneg_right (T.le_opNorm z) (norm_nonneg w)
        _ = (‖T‖ * ‖w‖) * ‖z‖ := by ring
  (InnerProductSpace.toDual ℂ H).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp Φ

theorem inner_antilinearAdjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →SL[starRingEnd ℂ] H) (z w : H) :
    ⟪w, T z⟫_ℂ = ⟪z, antilinearAdjoint T w⟫_ℂ := by
  have h : ⟪(InnerProductSpace.toDual ℂ H).symm
      { toFun u := ⟪T u, w⟫_ℂ
        map_add' u₁ u₂ := by rw [map_add, inner_add_left]
        map_smul' c u := by
          rw [T.map_smulₛₗ, inner_smul_left, RingHom.id_apply, starRingEnd_self_apply, smul_eq_mul]
        cont := continuous_inner.comp (T.continuous.prodMk continuous_const) }, z⟫_ℂ =
      ⟪T z, w⟫_ℂ := InnerProductSpace.toDual_symm_apply
  rw [← inner_conj_symm w (T z), ← h, inner_conj_symm]; rfl

theorem eq_antilinearAdjoint_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {T S : H →SL[starRingEnd ℂ] H} :
    S = antilinearAdjoint T ↔ ∀ z w : H, ⟪w, T z⟫_ℂ = ⟪z, S w⟫_ℂ :=
  ⟨fun h ↦ h ▸ inner_antilinearAdjoint T,
    fun h ↦ by ext w; exact ext_inner_left ℂ fun z ↦ by rw [← h z w, inner_antilinearAdjoint]⟩
@[simp] theorem antilinearAdjoint_antilinearAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →SL[starRingEnd ℂ] H) :
    antilinearAdjoint (antilinearAdjoint T) = T :=
  (eq_antilinearAdjoint_iff.2 fun z w ↦ (inner_antilinearAdjoint T w z).symm).symm
@[simp] theorem antilinearAdjoint_neg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (T : H →SL[starRingEnd ℂ] H) :
    antilinearAdjoint (-T) = -antilinearAdjoint T :=
  (eq_antilinearAdjoint_iff.2 fun z w ↦ by
    rw [neg_apply, neg_apply, inner_neg_right, inner_neg_right, inner_antilinearAdjoint]).symm
theorem antilinearAdjoint_comp_continuousLinearMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (T : H →SL[starRingEnd ℂ] H) (M : H →L[ℂ] H) :
    antilinearAdjoint (T.comp M) = (M†).comp (antilinearAdjoint T) :=
  (eq_antilinearAdjoint_iff.2 fun z w ↦ by
    rw [comp_apply, inner_antilinearAdjoint, comp_apply, adjoint_inner_right]).symm
theorem sesqForm_antilinearAdjoint (T : ComplexifiedHilbert K L hKL →SL[starRingEnd ℂ]
    ComplexifiedHilbert K L hKL) (z w : ComplexifiedHilbert K L hKL) :
    sesqForm K L hKL (T z) w = sesqForm K L hKL (antilinearAdjoint T w) z :=
  inner_antilinearAdjoint T z w
theorem eq_antilinearAdjoint_iff_sesqForm {T S : ComplexifiedHilbert K L hKL →SL[starRingEnd ℂ]
    ComplexifiedHilbert K L hKL} :
    S = antilinearAdjoint T ↔
      ∀ z w : ComplexifiedHilbert K L hKL, sesqForm K L hKL (T z) w = sesqForm K L hKL (S w) z :=
  eq_antilinearAdjoint_iff
/-- Composition $[A \cdot\cdot B][C \cdot\cdot D] = [A C + B D : A D - B C]$. -/
theorem antilinearOp_comp_antilinearOp (A B C D : V →L[ℝ] V) :
    (antilinearOp K L hKL A B).comp (antilinearOp K L hKL C D) =
      complexOp K L hKL (A * C + B * D) (A * D - B * C) := by
  ext z <;> (simp [comp_apply, map_add, map_neg, opJ_apply_opJ_apply K L hKL, sub_eq_add_neg]; abel)
/-- Composition $[A \cdot\cdot B][C : D] = [A C - B D \cdot\cdot A D + B C]$. -/
theorem antilinearOp_comp_complexOp (A B C D : V →L[ℝ] V) :
    (antilinearOp K L hKL A B).comp (complexOp K L hKL C D) =
      antilinearOp K L hKL (A * C - B * D) (A * D + B * C) := by
  ext z <;> (simp [comp_apply, map_add, map_neg, opJ_apply_opJ_apply K L hKL, sub_eq_add_neg]; abel)
/-- Composition $[A : B][C \cdot\cdot D] = [A C + B D \cdot\cdot A D - B C]$. -/
theorem complexOp_comp_antilinearOp (A B C D : V →L[ℝ] V) :
    (complexOp K L hKL A B).comp (antilinearOp K L hKL C D) =
      antilinearOp K L hKL (A * C + B * D) (A * D - B * C) := by
  ext z <;> (simp [comp_apply, map_add, map_neg, opJ_apply_opJ_apply K L hKL, sub_eq_add_neg]; abel)

/-- Antilinear adjoint formula $[A \cdot\cdot B]^\star = [A^\dagger \cdot\cdot B^\dagger]$
(`kms24v5.tex`, lines 1466--1483). -/
@[simp] theorem antilinearAdjoint_antilinearOp (A B : V →L[ℝ] V) :
    antilinearAdjoint (antilinearOp K L hKL A B) = antilinearOp K L hKL (A†) (B†) := by
  have hk_sa : antilinearAdjoint (antilinearOp K L hKL 1 0) = antilinearOp K L hKL 1 0 := by
    symm; rw [eq_antilinearAdjoint_iff_sesqForm]; intro z w
    apply Complex.ext
    · simp only [sesqForm_def, inner_complexified_re, fst_antilinearOp_apply,
        snd_antilinearOp_apply, one_apply_eq_self, zero_apply, add_zero, zero_sub, map_zero,
        inner_neg_right, opJ_apply_opJ_apply K L hKL]
      rw [real_inner_comm z.fst, real_inner_comm z.snd]
    · simp only [sesqForm_def, inner_complexified_im, fst_antilinearOp_apply,
        snd_antilinearOp_apply, one_apply_eq_self, zero_apply, add_zero, zero_sub, map_zero,
        map_neg, inner_neg_right, opJ_apply_opJ_apply K L hKL]
      rw [real_inner_comm (opJ _ _ w.snd), real_inner_comm w.fst]; ring
  have hfac : antilinearOp K L hKL A B =
      (antilinearOp K L hKL 1 0).comp (complexOp K L hKL A B) := by
    rw [antilinearOp_comp_complexOp]; simp
  rw [hfac, antilinearAdjoint_comp_continuousLinearMap, hk_sa, adjoint_complexOp,
    complexOp_comp_antilinearOp]; simp

theorem toProd_antilinearOp_zero_one (z : ComplexifiedHilbert K L hKL) :
    (antilinearOp K L hKL 0 1 z).toProd =
      opj (opJ K.starProjection L.starProjection) z.toProd :=
  WithLp.ofLp_injective 2 <| Prod.ext
    (by simp [toProd_antilinearOp_apply]) (by simp [toProd_antilinearOp_apply])

theorem toProd_antilinearOp_one_zero (z : ComplexifiedHilbert K L hKL) :
    (antilinearOp K L hKL 1 0 z).toProd = opk V z.toProd :=
  WithLp.ofLp_injective 2 <| Prod.ext
    (by simp [toProd_antilinearOp_apply])
    (by simp [toProd_antilinearOp_apply, opJ_apply_opJ_apply K L hKL])

end ComplexAndAntilinearOps

end Papers.arxiv_2501_04010
