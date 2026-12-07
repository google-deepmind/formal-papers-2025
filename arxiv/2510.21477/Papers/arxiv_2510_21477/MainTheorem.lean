module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junseo Ko, "Odd nilpotent element and
   \mathfrak{osp}(1|2)-subalgebra in \mathfrak{gl}(m|n)", arXiv:2510.21477 (v2),
   https://arxiv.org/abs/2510.21477v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2510_21477.OspRepOddBlocks
public import Papers.arxiv_2510_21477.OspConstruction
public import Papers.arxiv_2510_21477.SuperJordanForm
public import Papers.arxiv_2510_21477.Lemma8

/-!
# Main Theorem (Theorem 1) and Orbit Classification in $\mathfrak{gl}(m|n)$

Formalization of Section 4 (Theorem 1) and Section 4.2 (proof of Theorem 1, orbit bijections, and
$e = 0$ counterexamples) of Junseo Ko, *Odd nilpotent element and
$\mathfrak{osp}(1|2)$-subalgebra in $\mathfrak{gl}(m|n)$*, `arXiv:2510.21477v2`, under standard
Lean axioms. Super Jordan blocks/matrices and Example 4.1 live in
`Papers.arxiv_2510_21477.SuperJordanForm`, and Lemma 8 lives in
`Papers.arxiv_2510_21477.Lemma8`.

## Main declarations

- `Papers.arxiv_2510_21477.ContainedInOspOneTwoSubalgebra`,
  `Papers.arxiv_2510_21477.containedInOspOneTwoSubalgebra_conjByEvenGL_iff`,
  `Papers.arxiv_2510_21477.theorem1_mp`,
  `Papers.arxiv_2510_21477.theorem1_nonzero_iff`,
  `Papers.arxiv_2510_21477.theorem1_nonzero_iff_complex`,
  `Papers.arxiv_2510_21477.theorem1_iff_of_nondegenerate_dim`,
  `Papers.arxiv_2510_21477.theorem1_iff_of_nondegenerate_dim_complex`,
  `Papers.arxiv_2510_21477.theorem1_odd_iff_of_nondegenerate_dim`,
  `Papers.arxiv_2510_21477.theorem1_odd_iff_of_nondegenerate_dim_complex`: Main Theorem
  (Theorem 1).
- `Papers.arxiv_2510_21477.ospNonzeroOddNilpotentSetoid`,
  `Papers.arxiv_2510_21477.ospNonzeroOddNilpotentOrbitEquiv`,
  `Papers.arxiv_2510_21477.ospOddNilpotentSetoid`,
  `Papers.arxiv_2510_21477.ospOddNilpotentOrbitEquiv`:
  $(\mathrm{GL}_m \times \mathrm{GL}_n)$-orbit bijections with canonical odd-block
  Jenkins–Nakano parameter tuples.
- `Papers.arxiv_2510_21477.theorem1_gl11_zero_counterexample`,
  `Papers.arxiv_2510_21477.containedInOspOneTwoSubalgebra_zero_iff`: counterexample at $e = 0$
  in $\mathfrak{gl}(1|1)$ and exact dimension criterion `1 ≤ m ∧ 1 ≤ n ∧ 3 ≤ m + n` for $e = 0$.
- `Papers.arxiv_2510_21477.example41_witness`: non-vacuity witness in $\mathfrak{gl}(4|2)$
  combining Example 4.1 with Theorem 1.

## Source correspondence

- `main.tex` (Abstract lines 64–66, Section 4 lines 864–871, and
  Section 4.2 lines 1522–1574).

## Formalization notes

- Theorem 1 states $G_{\bar{0}}$ is semisimple and simply connected with
  $\mathrm{Lie}(G_{\bar{0}}) = \mathfrak{gl}(m|n)_{\bar{0}}$, whereas $\mathfrak{gl}(m|n)_{\bar{0}}$
  has nontrivial center (`glEven_center_ne_bot_complex`) and the required group is the reductive
  group $\mathrm{GL}_m \times \mathrm{GL}_n$ (`sl_one_one_not_orbit_representative`).
- At $e = 0$, $0$ lies in the $(\mathrm{GL}_m \times \mathrm{GL}_n)$-orbit of the all-$1\times 1$
  super Jordan matrix (all blocks of odd size $1$), whereas $\mathfrak{gl}(m|n)$ contains an
  $\mathfrak{osp}(1|2)$-subalgebra if and only if $1 \le m \land 1 \le n \land 3 \le m + n$
  (`containedInOspOneTwoSubalgebra_zero_iff`, `theorem1_gl11_zero_counterexample`). For $e \neq 0$
  (all $m, n$) and for all odd nilpotent $e$ when $1 \le m \land 1 \le n \land 3 \le m + n$,
  Theorem 1 holds unconditionally (`theorem1_nonzero_iff`, `theorem1_iff_of_nondegenerate_dim`,
  `theorem1_odd_iff_of_nondegenerate_dim`).
-/

public section

namespace Papers.arxiv_2510_21477

open Superalgebra LieSuperalgebra Matrix
open scoped Finset

section SubalgebraTransport

private def subalgebraComap {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (Ψ : ℒ ≃ₗₛ[R] ℒ) (S₀ : LieSuperalgebra.Subalgebra R ℒ) :
    LieSuperalgebra.Subalgebra R ℒ where
  toSubmodule := S₀.toSubmodule.comap Ψ.toLinearEquiv.toLinearMap
  isGraded' i x hx := by
    change Ψ (proj ℒ i x) ∈ S₀.toSubmodule
    rw [Ψ.map_proj i x]
    exact S₀.proj_mem i hx
  bracket_mem' x y hx hy := by
    change Ψ (LieSuperalgebra.bracket ℒ x y) ∈ S₀.toSubmodule
    rw [Ψ.map_bracket]
    exact S₀.bracket_mem hx hy

private def subalgebraComapEquiv {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    {ℒ : ZMod 2 → Submodule R L} [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]
    (Ψ : ℒ ≃ₗₛ[R] ℒ) (S₀ : LieSuperalgebra.Subalgebra R ℒ) :
    let S := subalgebraComap Ψ S₀
    let _ := S.instDecomposition
    let _ := S.toLieSuperalgebra
    let _ := S₀.instDecomposition
    let _ := S₀.toLieSuperalgebra
    subGrading ℒ S.toSubmodule ≃ₗₛ[R] subGrading ℒ S₀.toSubmodule :=
  let S := subalgebraComap Ψ S₀
  let _ := S.instDecomposition
  let _ := S.toLieSuperalgebra
  let _ := S₀.instDecomposition
  let _ := S₀.toLieSuperalgebra
  { toFun := fun x ↦ ⟨Ψ x.1, x.2⟩
    invFun := fun y ↦ ⟨Ψ.symm y.1, by
      change Ψ (Ψ.symm y.1) ∈ S₀.toSubmodule
      rw [Ψ.apply_symm_apply]; exact y.2⟩
    left_inv := fun x ↦ Subtype.ext (Ψ.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (Ψ.apply_symm_apply y.1)
    map_add' := fun x y ↦ Subtype.ext (map_add Ψ x.1 y.1)
    map_smul' := fun c x ↦ Subtype.ext (map_smul Ψ c x.1)
    map_mem' := fun i x hx ↦
      (Superalgebra.mem_subGrading_iff).mpr
        (Ψ.map_mem ((Superalgebra.mem_subGrading_iff).mp hx))
    map_bracket' := fun x y ↦ Subtype.ext (Ψ.map_bracket x.1 y.1) }

/-- Predicate that `e ∈ \mathfrak{gl}(m|n)` is contained in a Lie subsuperalgebra of
$\mathfrak{gl}(m|n)$ isomorphic to $\mathfrak{osp}(1|2)_K$ (`main.tex` line 869). -/
@[expose] def ContainedInOspOneTwoSubalgebra (K : Type*) [CommRing K] {m n : ℕ}
    (e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K) : Prop :=
  let 𝒜 := blockMatrixGrading K (Fin m) (Fin n)
  let _ := ofGradedAlgebra 𝒜
  let _ := (ospOneTwoSubalgebra K).instDecomposition
  let _ := (ospOneTwoSubalgebra K).toLieSuperalgebra
  ∃ S : LieSuperalgebra.Subalgebra K 𝒜, e ∈ S ∧
    Nonempty (
      let _ := S.instDecomposition
      let _ := S.toLieSuperalgebra
      subGrading 𝒜 S.toSubmodule ≃ₗₛ[K]
        subGrading (TauCeti.LinearMap.homogeneousSubmodule (R := K) (S := K)
          (ospOneTwoVecGrading K) (ospOneTwoVecGrading K))
          (ospOneTwoSubalgebra K).toSubmodule)

private lemma containedInOspOneTwoSubalgebra_conjByEvenGL {R : Type*} [CommRing R] {m n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin m) R × Matrix.GeneralLinearGroup (Fin n) R)
    {e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R}
    (h : ContainedInOspOneTwoSubalgebra R (conjByEvenGL R (Fin m) (Fin n) g e)) :
    ContainedInOspOneTwoSubalgebra R e := by
  let 𝒜 := blockMatrixGrading R (Fin m) (Fin n)
  let _ := ofGradedAlgebra 𝒜
  let _ := (ospOneTwoSubalgebra R).instDecomposition
  let _ := (ospOneTwoSubalgebra R).toLieSuperalgebra
  obtain ⟨S₀, he₀, ⟨φ⟩⟩ := h
  let _ := S₀.instDecomposition
  let _ := S₀.toLieSuperalgebra
  let Ψ := conjByEvenGL R (Fin m) (Fin n) g
  let S := subalgebraComap Ψ S₀
  let _ := S.instDecomposition
  let _ := S.toLieSuperalgebra
  exact ⟨S, he₀, ⟨(subalgebraComapEquiv Ψ S₀).trans φ⟩⟩

/-- Even-group invariance: `conjByEvenGL R (Fin m) (Fin n) g e` lies in an
$\mathfrak{osp}(1|2)$-subalgebra if and only if `e` does. -/
theorem containedInOspOneTwoSubalgebra_conjByEvenGL_iff {R : Type*} [CommRing R] {m n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin m) R × Matrix.GeneralLinearGroup (Fin n) R)
    (e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) :
    ContainedInOspOneTwoSubalgebra R (conjByEvenGL R (Fin m) (Fin n) g e) ↔
      ContainedInOspOneTwoSubalgebra R e := by
  refine ⟨containedInOspOneTwoSubalgebra_conjByEvenGL g, fun h ↦ ?_⟩
  have he : conjByEvenGL R (Fin m) (Fin n) g⁻¹ (conjByEvenGL R (Fin m) (Fin n) g e) = e := by
    rw [← LieSuperalgebra.Equiv.trans_apply, ← conjByEvenGL_mul, inv_mul_cancel,
      conjByEvenGL_one, LieSuperalgebra.Equiv.refl_apply]
  rw [← he] at h
  exact containedInOspOneTwoSubalgebra_conjByEvenGL g⁻¹ h

private lemma not_containedInOspOneTwoSubalgebra_of_odd_subsingleton {R : Type*} [CommRing R]
    [Nontrivial R] [Invertible (2 : R)] {m n : ℕ}
    (hodd_zero : ∀ M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R,
      M ∈ blockMatrixGrading R (Fin m) (Fin n) 1 → M = 0)
    (e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) :
    ¬ ContainedInOspOneTwoSubalgebra R e := by
  let 𝒜 := blockMatrixGrading R (Fin m) (Fin n)
  let _ := ofGradedAlgebra 𝒜
  let _ := (ospOneTwoSubalgebra R).instDecomposition
  let _ := (ospOneTwoSubalgebra R).toLieSuperalgebra
  rintro ⟨S, _, ⟨φ⟩⟩
  let _ := S.instDecomposition
  let _ := S.toLieSuperalgebra
  have hm := ospOneTwo_generators_mem R
  let u : (ospOneTwoSubalgebra R).toSubmodule := ⟨ospOneTwoOddE R, hm.2.2.2.2.2.2.2.2.1⟩
  have hu_mem1 : u ∈
      subGrading (TauCeti.LinearMap.homogeneousSubmodule (R := R) (S := R)
        (ospOneTwoVecGrading R) (ospOneTwoVecGrading R))
        (ospOneTwoSubalgebra R).toSubmodule 1 :=
    (Superalgebra.mem_subGrading_iff).mpr hm.2.2.2.1
  let x := φ.symm u
  have hx1 : (x : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) R) ∈ 𝒜 1 :=
    (Superalgebra.mem_subGrading_iff).mp (φ.symm.map_mem hu_mem1)
  have hx0 : x = 0 := Subtype.ext (hodd_zero x.1 hx1)
  have hu0 : u = 0 := by simpa [x] using congrArg φ hx0
  have hu0' : ospOneTwoOddE R = 0 := congrArg Subtype.val hu0
  have hli := Fintype.linearIndependent_iff.mp (ospOneTwo_linearIndependent R)
    ![0, 0, 0, 1, 0] (by simpa [Fin.sum_univ_five] using hu0') 3
  exact one_ne_zero hli

private lemma not_containedInOspOneTwoSubalgebra_gl11_commRing {R : Type*} [CommRing R]
    [Invertible (2 : R)]
    (hlin : ∀ v : Fin 5 → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R, ¬ LinearIndependent R v)
    (e : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) :
    ¬ ContainedInOspOneTwoSubalgebra R e := by
  let 𝒜 := blockMatrixGrading R (Fin 1) (Fin 1)
  let _ := ofGradedAlgebra 𝒜
  let _ := (ospOneTwoSubalgebra R).instDecomposition
  let _ := (ospOneTwoSubalgebra R).toLieSuperalgebra
  rintro ⟨S, _, ⟨φ⟩⟩
  let _ := S.instDecomposition
  let _ := S.toLieSuperalgebra
  have hm := ospOneTwo_generators_mem R
  let gSub : Fin 5 → (ospOneTwoSubalgebra R).toSubmodule :=
    ![⟨ospOneTwoH R, hm.2.2.2.2.2.1⟩,
      ⟨ospOneTwoE R, hm.2.2.2.2.2.2.1⟩,
      ⟨ospOneTwoF R, hm.2.2.2.2.2.2.2.1⟩,
      ⟨ospOneTwoOddE R, hm.2.2.2.2.2.2.2.2.1⟩,
      ⟨ospOneTwoOddF R, hm.2.2.2.2.2.2.2.2.2⟩]
  have hli_sub : LinearIndependent R gSub := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hval : (∑ i : Fin 5, c i • (gSub i).1) = 0 := by
      simpa using congrArg Subtype.val hc
    exact Fintype.linearIndependent_iff.mp (ospOneTwo_linearIndependent R) c
      (by simpa [gSub, Fin.sum_univ_five] using hval)
  let emb : (ospOneTwoSubalgebra R).toSubmodule →ₗ[R] Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R :=
    S.toSubmodule.subtype.comp φ.symm.toLinearEquiv.toLinearMap
  have hemb_inj : Function.Injective emb :=
    Subtype.val_injective.comp φ.symm.toLinearEquiv.injective
  exact hlin (emb ∘ gSub) (hli_sub.map' emb (LinearMap.ker_eq_bot.mpr hemb_inj))

end SubalgebraTransport

section Theorem1

/-- **Main Theorem — Forward Direction** (`main.tex`,
lines 868–870): over any characteristic-zero field `K`, for all `m, n : ℕ`, every odd element
`e ∈ \mathfrak{gl}(m|n)_{\bar{1}}` contained in an $\mathfrak{osp}(1|2)$-subalgebra of
$\mathfrak{gl}(m|n)$ is nilpotent and lies in the $(\mathrm{GL}_m(K) \times
\mathrm{GL}_n(K))$-orbit of a super Jordan matrix composed entirely of super Jordan blocks of odd
size. -/
theorem theorem1_mp (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    {e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (he_odd : e ∈ blockMatrixGrading K (Fin m) (Fin n) 1)
    (he_osp : ContainedInOspOneTwoSubalgebra K e) :
    IsNilpotent e ∧ InEvenGLOrbitOfAllOddSuperJordanMatrix K e := by
  let 𝒜 := blockMatrixGrading K (Fin m) (Fin n)
  let _ := ofGradedAlgebra 𝒜
  let _ := (ospOneTwoSubalgebra K).instDecomposition
  let _ := (ospOneTwoSubalgebra K).toLieSuperalgebra
  obtain ⟨S, heS, ⟨φ⟩⟩ := he_osp
  let _ := S.instDecomposition
  let _ := S.toLieSuperalgebra
  have he_end_nil : IsNilpotent (glMatrixEquivEnd K (Fin m) (Fin n) e) :=
    mem_ospOneTwo_subalgebra_isNilpotent S φ.symm heS he_odd
  have he_nil : IsNilpotent e := by
    obtain ⟨k, hk⟩ := he_end_nil
    refine ⟨k, (glMatrixEquivEnd K (Fin m) (Fin n)).injective ?_⟩
    rw [map_zero]
    change glMatrixEquivEnd K (Fin m) (Fin n) (e ^ k) = 0
    rw [glMatrixEquivEnd_pow, hk]
  have hall_odd := mem_ospOneTwo_subalgebra_odd_jordanDegreeType S φ.symm heS he_odd
    (glMatrixEquivEnd_isHomogeneous_one K he_odd) he_end_nil
  obtain ⟨d, g, hg⟩ := exists_jenkinsNakano_orbit K he_odd he_nil
  have hdt_eq : jnJordanDegreeType d =
      _root_.Module.End.jordanDegreeType (prodGrading K (Fin m → K) (Fin n → K))
        (glMatrixEquivEnd K (Fin m) (Fin n) e)
        (glMatrixEquivEnd_isHomogeneous_one K he_odd) he_end_nil := by
    rw [← jnMatrix_jordanDegreeType K d
      (h_hom := glMatrixEquivEnd_isHomogeneous_one K (jnMatrix_mem_odd d))
      (h_nil := glMatrixEquivEnd_isNilpotent K (jnMatrix_isNilpotent K d))]
    exact ((odd_nilpotent_same_evenGL_orbit_iff_jordanDegreeType K he_odd (jnMatrix_mem_odd d)
      he_nil (jnMatrix_isNilpotent K d)).mp ⟨g, hg⟩).symm
  have hd_odd : d.IsOddBlockType :=
    (jnJordanDegreeType_all_odd_iff d).mp (hdt_eq ▸ hall_odd)
  exact ⟨he_nil, (lemma8_iff K hg).mpr hd_odd⟩

/-- **Main Theorem (Theorem 1 — Sharp Nonzero Form)**
(`main.tex`, lines 64–66 and 868–870):
over any characteristic-zero field `K`, for all `m, n : ℕ`, a nonzero odd nilpotent element
`e ∈ \mathfrak{gl}(m|n)` is contained in an $\mathfrak{osp}(1|2)$-subalgebra of
$\mathfrak{gl}(m|n)$ if and only if `e` lies in the $(\mathrm{GL}_m(K) \times
\mathrm{GL}_n(K))$-orbit of a super Jordan matrix consisting entirely of super Jordan blocks of odd
size. -/
theorem theorem1_nonzero_iff (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    {e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (he_odd : e ∈ blockMatrixGrading K (Fin m) (Fin n) 1)
    (he_nil : IsNilpotent e) (he_ne : e ≠ 0) :
    ContainedInOspOneTwoSubalgebra K e ↔ InEvenGLOrbitOfAllOddSuperJordanMatrix K e := by
  refine ⟨fun h ↦ (theorem1_mp K he_odd h).2, fun horb ↦ ?_⟩
  obtain ⟨d, g, hg⟩ := exists_jenkinsNakano_orbit K he_odd he_nil
  have hd_odd : d.IsOddBlockType := (lemma8_iff K hg).mp horb
  have hjn_ne : jnMatrix K d ≠ 0 := fun h0 ↦ he_ne <|
    (conjByEvenGL K (Fin m) (Fin n) g).toLinearEquiv.injective (by rw [map_zero]; exact hg.trans h0)
  obtain ⟨φ⟩ := (lemma5_iff_of_jnMatrix_ne_zero K d hjn_ne).mpr hd_odd
  let 𝒜 := blockMatrixGrading K (Fin m) (Fin n)
  let _ := ofGradedAlgebra 𝒜
  let S₀ := LieSuperalgebra.lieSpan K 𝒜
    {jnH K d, jnE K d, jnF K d, jnMatrix K d, jnOddF K d}
  have hmem₀ : jnMatrix K d ∈ S₀ :=
    LieSuperalgebra.subset_lieSpan (by simp)
  have hosp_jn : ContainedInOspOneTwoSubalgebra K (jnMatrix K d) :=
    ⟨S₀, hmem₀, ⟨φ⟩⟩
  rw [← hg] at hosp_jn
  exact containedInOspOneTwoSubalgebra_conjByEvenGL g hosp_jn

/-- Specialization of `theorem1_nonzero_iff` over `ℂ`. -/
theorem theorem1_nonzero_iff_complex {m n : ℕ}
    {e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ}
    (he_odd : e ∈ blockMatrixGrading ℂ (Fin m) (Fin n) 1)
    (he_nil : IsNilpotent e) (he_ne : e ≠ 0) :
    ContainedInOspOneTwoSubalgebra ℂ e ↔ InEvenGLOrbitOfAllOddSuperJordanMatrix ℂ e :=
  theorem1_nonzero_iff ℂ he_odd he_nil he_ne

private def singleColOddBlockData {m n : ℕ} (hm : 2 ≤ m) (hn : 1 ≤ n) :
    JenkinsNakanoData m n where
  t := 1
  k := ![1]
  hk_pos i := by fin_cases i; decide
  hk_anti i j _ := by fin_cases i; fin_cases j; decide
  r₁ := 1
  r₂ := 0
  s := 0
  colBlock := ⟨![0], fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩
  rowBlock := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  hm := by simp; omega
  hn := by simp; omega

private def singleRowOddBlockData {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    JenkinsNakanoData m n where
  t := 1
  k := ![1]
  hk_pos i := by fin_cases i; decide
  hk_anti i j _ := by fin_cases i; fin_cases j; decide
  r₁ := 0
  r₂ := 1
  s := 0
  colBlock := ⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩
  rowBlock := ⟨![0], fun i j _ ↦ by fin_cases i; fin_cases j; rfl⟩
  hm := by simp; omega
  hn := by simp; omega

private lemma jnMatrix_ne_zero_of_pos_t (K : Type*) [Semiring K] [Nontrivial K] {m n : ℕ}
    (d : JenkinsNakanoData m n) (ht : 0 < d.t) : jnMatrix K d ≠ 0 := by
  have hr_pos : 0 < d.r := by
    rw [JenkinsNakanoData.r_def]
    exact lt_of_lt_of_le (d.hk_pos ⟨0, ht⟩)
      (Finset.single_le_sum (fun i _ ↦ Nat.zero_le (d.k i)) (Finset.mem_univ (⟨0, ht⟩ : Fin d.t)))
  intro h0
  have hv := congrArg (fun M : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K ↦
    M (.inl ⟨0, lt_of_lt_of_le hr_pos d.r_le_m⟩) (.inr ⟨0, lt_of_lt_of_le hr_pos d.r_le_n⟩)) h0
  have h00 : (0 : ℕ) < d.r ∧ (0 : ℕ) = 0 := ⟨hr_pos, rfl⟩
  simp [jnMatrix_def, jnUpper_apply, h00] at hv

/-- Exact dimension criterion for $\mathfrak{gl}(m|n)$ to contain an $\mathfrak{osp}(1|2)$
subsuperalgebra (equivalently, for `0` to be contained in an $\mathfrak{osp}(1|2)$-subalgebra):
`1 ≤ m ∧ 1 ≤ n ∧ 3 ≤ m + n`. -/
theorem containedInOspOneTwoSubalgebra_zero_iff (K : Type*) [Field K] [CharZero K] (m n : ℕ) :
    ContainedInOspOneTwoSubalgebra K (0 : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K) ↔
      (1 ≤ m ∧ 1 ≤ n ∧ 3 ≤ m + n) := by
  let _ : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  constructor
  · intro hosp
    by_cases hm0 : m = 0
    · subst hm0; exfalso
      refine not_containedInOspOneTwoSubalgebra_of_odd_subsingleton (fun M hM ↦ ?_) 0 hosp
      rw [← Matrix.fromBlocks_toBlocks M, mem_blockMatrixGrading_fromBlocks_one_iff] at hM
      ext (a | a) (b | b) <;>
        first | exact Fin.elim0 a | exact Fin.elim0 b | exact congrArg (fun D ↦ D a b) hM.2
    · by_cases hn0 : n = 0
      · subst hn0; exfalso
        refine not_containedInOspOneTwoSubalgebra_of_odd_subsingleton (fun M hM ↦ ?_) 0 hosp
        rw [← Matrix.fromBlocks_toBlocks M, mem_blockMatrixGrading_fromBlocks_one_iff] at hM
        ext (a | a) (b | b) <;>
          first | exact Fin.elim0 a | exact Fin.elim0 b | exact congrArg (fun A ↦ A a b) hM.1
      · by_cases hmn3 : 3 ≤ m + n
        · exact ⟨by omega, by omega, hmn3⟩
        · obtain rfl : m = 1 := by omega
          obtain rfl : n = 1 := by omega
          exfalso
          refine not_containedInOspOneTwoSubalgebra_gl11_commRing (fun v hli ↦ ?_) 0 hosp
          have hcard := hli.fintype_card_le_finrank
          have hfr : _root_.Module.finrank K (Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K) = 4 := by
            simp [_root_.Module.finrank_matrix, Fintype.card_sum]
          rw [Fintype.card_fin, hfr] at hcard; omega
  · rintro ⟨hm1, hn1, hmn3⟩
    have hex_d : ∃ d : JenkinsNakanoData m n, d.IsOddBlockType ∧ jnMatrix K d ≠ 0 := by
      by_cases hm2 : 2 ≤ m
      · let d := singleColOddBlockData hm2 hn1
        refine ⟨d, (d.isOddBlockType_iff).mpr ⟨fun i ↦ ?_, rfl⟩,
          jnMatrix_ne_zero_of_pos_t K d Nat.zero_lt_one⟩
        fin_cases i; exact Or.inl ⟨⟨⟨0, Nat.zero_lt_one⟩, rfl⟩, fun ⟨q, _⟩ ↦ Fin.elim0 q⟩
      · let d := singleRowOddBlockData hm1 (show 2 ≤ n by omega)
        refine ⟨d, (d.isOddBlockType_iff).mpr ⟨fun i ↦ ?_, rfl⟩,
          jnMatrix_ne_zero_of_pos_t K d Nat.zero_lt_one⟩
        fin_cases i; exact Or.inr ⟨fun ⟨p, _⟩ ↦ Fin.elim0 p, ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩⟩
    obtain ⟨d, hd_odd, hjn_ne⟩ := hex_d
    obtain ⟨φ⟩ := (lemma5_iff_of_jnMatrix_ne_zero K d hjn_ne).mpr hd_odd
    let 𝒜 := blockMatrixGrading K (Fin m) (Fin n)
    let _ := ofGradedAlgebra 𝒜
    let S := LieSuperalgebra.lieSpan K 𝒜
      {jnH K d, jnE K d, jnF K d, jnMatrix K d, jnOddF K d}
    exact ⟨S, S.zero_mem, ⟨φ⟩⟩

/-- **Counterexample to Theorem 1 at $e = 0$ in $\mathfrak{gl}(1|1)$**:
in $\mathfrak{gl}(1|1)$ over any characteristic-zero field `K`, `0` is an odd nilpotent matrix
lying in the $(\mathrm{GL}_1(K) \times \mathrm{GL}_1(K))$-orbit of an all-odd-block super Jordan
matrix (`![1, 1]`), yet `0` is not contained in any $\mathfrak{osp}(1|2)$-subalgebra of
$\mathfrak{gl}(1|1)$. -/
theorem theorem1_gl11_zero_counterexample (K : Type*) [Field K] [CharZero K] :
    let z : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K := 0
    z ∈ blockMatrixGrading K (Fin 1) (Fin 1) 1 ∧
      IsNilpotent z ∧
      InEvenGLOrbitOfAllOddSuperJordanMatrix K z ∧
      ¬ ContainedInOspOneTwoSubalgebra K z := by
  intro z
  have hz_odd : z ∈ blockMatrixGrading K (Fin 1) (Fin 1) 1 := Submodule.zero_mem _
  have hz_nil : IsNilpotent z := IsNilpotent.zero
  have hz_eq : z = jnMatrix K (jnZeroData 1 1) :=
    (jnMatrix_eq_zero_of_t_zero_of_s_zero K (jnZeroData 1 1) rfl rfl).symm
  have hz_orb : InEvenGLOrbitOfAllOddSuperJordanMatrix K z := by
    rw [hz_eq, lemma8_jnMatrix_iff]
    exact ⟨fun i ↦ Fin.elim0 i, rfl⟩
  have hz_not : ¬ ContainedInOspOneTwoSubalgebra K z := by
    rw [show z = 0 from rfl, containedInOspOneTwoSubalgebra_zero_iff]
    omega
  exact ⟨hz_odd, hz_nil, hz_orb, hz_not⟩

/-- **Main Theorem (Theorem 1 — Full Form Including $e = 0$)**
(`main.tex`, lines 64–66 and 868–870):
whenever `1 ≤ m ∧ 1 ≤ n ∧ 3 ≤ m + n`, over any characteristic-zero field `K`, *every* odd nilpotent
element `e ∈ \mathfrak{gl}(m|n)` (including `e = 0`) is contained in an $\mathfrak{osp}(1|2)$
subsuperalgebra of $\mathfrak{gl}(m|n)$ if and only if `e` lies in the $(\mathrm{GL}_m(K) \times
\mathrm{GL}_n(K))$-orbit of a super Jordan matrix consisting entirely of super Jordan blocks of odd
size. -/
theorem theorem1_iff_of_nondegenerate_dim (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : 3 ≤ m + n)
    {e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (he_odd : e ∈ blockMatrixGrading K (Fin m) (Fin n) 1)
    (he_nil : IsNilpotent e) :
    ContainedInOspOneTwoSubalgebra K e ↔ InEvenGLOrbitOfAllOddSuperJordanMatrix K e := by
  by_cases he0 : e = 0
  · subst he0
    exact ⟨fun h ↦ (theorem1_mp K he_odd h).2,
      fun _ ↦ (containedInOspOneTwoSubalgebra_zero_iff K m n).mpr ⟨hm, hn, hmn⟩⟩
  · exact theorem1_nonzero_iff K he_odd he_nil he0

/-- Specialization of `theorem1_iff_of_nondegenerate_dim` over `ℂ`. -/
theorem theorem1_iff_of_nondegenerate_dim_complex {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : 3 ≤ m + n)
    {e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ}
    (he_odd : e ∈ blockMatrixGrading ℂ (Fin m) (Fin n) 1)
    (he_nil : IsNilpotent e) :
    ContainedInOspOneTwoSubalgebra ℂ e ↔ InEvenGLOrbitOfAllOddSuperJordanMatrix ℂ e :=
  theorem1_iff_of_nondegenerate_dim ℂ hm hn hmn he_odd he_nil

private lemma isNilpotent_of_odd_inEvenGLOrbitOfAllOddSuperJordanMatrix
    {K : Type*} [CommRing K] {m n : ℕ}
    {e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (he_odd : e ∈ blockMatrixGrading K (Fin m) (Fin n) 1)
    (horb : InEvenGLOrbitOfAllOddSuperJordanMatrix K e) :
    IsNilpotent e := by
  obtain ⟨b, lam, r, M, g, hSJ, _, hg⟩ := horb
  have hM_odd : M ∈ blockMatrixGrading K (Fin m) (Fin n) 1 := by
    rw [← hg]; exact (conjByEvenGL K (Fin m) (Fin n) g).map_mem he_odd
  have hlam : lam = fun _ ↦ 0 := funext (eq_zero_of_odd_isSuperJordanMatrix hM_odd hSJ)
  subst hlam
  obtain ⟨_, ⟨k, hk⟩⟩ := isSuperJordanMatrix_zero_mem_odd_and_nilpotent hSJ
  let P : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K := Matrix.fromBlocks g.1.val 0 0 g.2.val
  let Q : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K :=
    Matrix.fromBlocks (g.1⁻¹ : GL (Fin m) K).val 0 0 (g.2⁻¹ : GL (Fin n) K).val
  have hPQ : P * Q = 1 := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have hQP : Q * P = 1 := by rw [Matrix.fromBlocks_multiply]; simp [Matrix.fromBlocks_one]
  have he_eq : e = Q * M * P := by
    have hM_eq : M = P * e * Q := by
      have h1 := hg.symm
      rw [conjByEvenGL_apply] at h1
      simpa [P, Q, Matrix.inv_eq_right_inv hPQ] using h1
    calc e = (Q * P) * e * (Q * P) := by rw [hQP, Matrix.one_mul, Matrix.mul_one]
      _ = Q * (P * e * Q) * P := by simp only [Matrix.mul_assoc]
      _ = Q * M * P := by rw [hM_eq]
  refine ⟨k, ?_⟩
  have hpow : ∀ t : ℕ, e ^ t = Q * M ^ t * P := fun t ↦ by
    induction t with
    | zero => simpa [Matrix.mul_one] using hQP.symm
    | succ t ih =>
      rw [pow_succ, ih, he_eq]
      calc (Q * M ^ t * P) * (Q * M * P)
          = Q * M ^ t * (P * Q) * M * P := by simp only [Matrix.mul_assoc]
        _ = Q * (M ^ t * M) * P := by rw [hPQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Q * M ^ (t + 1) * P := by rw [← pow_succ]
  rw [hpow k, hk, Matrix.mul_zero, Matrix.zero_mul]

/-- **Main Theorem (Theorem 1 — Odd-Element Form Including $e = 0$)**
(`main.tex`, lines 64–66 and 868–870):
whenever `1 ≤ m ∧ 1 ≤ n ∧ 3 ≤ m + n`, over any characteristic-zero field `K`, *every* odd element
`e ∈ \mathfrak{gl}(m|n)_{\bar{1}}` (deriving nilpotency from either side) is contained in an
$\mathfrak{osp}(1|2)$-subalgebra of $\mathfrak{gl}(m|n)$ if and only if `e` lies in the
$(\mathrm{GL}_m(K) \times \mathrm{GL}_n(K))$-orbit of a super Jordan matrix consisting entirely
of super Jordan blocks of odd size. -/
theorem theorem1_odd_iff_of_nondegenerate_dim (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : 3 ≤ m + n)
    {e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (he_odd : e ∈ blockMatrixGrading K (Fin m) (Fin n) 1) :
    ContainedInOspOneTwoSubalgebra K e ↔ InEvenGLOrbitOfAllOddSuperJordanMatrix K e := by
  constructor
  · intro hosp
    exact (theorem1_mp K he_odd hosp).2
  · intro horb
    have he_nil : IsNilpotent e :=
      isNilpotent_of_odd_inEvenGLOrbitOfAllOddSuperJordanMatrix he_odd horb
    exact (theorem1_iff_of_nondegenerate_dim K hm hn hmn he_odd he_nil).mpr horb

/-- Specialization of `theorem1_odd_iff_of_nondegenerate_dim` over `ℂ`. -/
theorem theorem1_odd_iff_of_nondegenerate_dim_complex {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : 3 ≤ m + n)
    {e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℂ}
    (he_odd : e ∈ blockMatrixGrading ℂ (Fin m) (Fin n) 1) :
    ContainedInOspOneTwoSubalgebra ℂ e ↔ InEvenGLOrbitOfAllOddSuperJordanMatrix ℂ e :=
  theorem1_odd_iff_of_nondegenerate_dim ℂ hm hn hmn he_odd

end Theorem1

section OrbitClassificationAndWitness

private noncomputable def canonJNRep (K : Type*) [Field K] {m n : ℕ}
    {x : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (hx_odd : x ∈ blockMatrixGrading K (Fin m) (Fin n) 1)
    (hx_nil : IsNilpotent x) : {d : JenkinsNakanoData m n // d.IsCanonical} :=
  (existsUnique_canonical_jenkinsNakano_orbit K hx_odd hx_nil).choose

private lemma canonJNRep_spec (K : Type*) [Field K] {m n : ℕ}
    {x : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (hx_odd : x ∈ blockMatrixGrading K (Fin m) (Fin n) 1)
    (hx_nil : IsNilpotent x) :
    ∃ g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K,
      conjByEvenGL K (Fin m) (Fin n) g x = jnMatrix K (canonJNRep K hx_odd hx_nil).1 :=
  (existsUnique_canonical_jenkinsNakano_orbit K hx_odd hx_nil).choose_spec.1

private lemma canonJNRep_eq_of_orbit (K : Type*) [Field K] {m n : ℕ}
    {x y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (hx_odd : x ∈ blockMatrixGrading K (Fin m) (Fin n) 1) (hx_nil : IsNilpotent x)
    (hy_odd : y ∈ blockMatrixGrading K (Fin m) (Fin n) 1) (hy_nil : IsNilpotent y)
    (horb : ∃ g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K,
      conjByEvenGL K (Fin m) (Fin n) g x = y) :
    (canonJNRep K hx_odd hx_nil).1 = (canonJNRep K hy_odd hy_nil).1 := by
  obtain ⟨g', rfl⟩ := horb
  obtain ⟨g₁, hg₁⟩ := canonJNRep_spec K hx_odd hx_nil
  have heq := (existsUnique_canonical_jenkinsNakano_orbit K hy_odd hy_nil).choose_spec.2
    (canonJNRep K hx_odd hx_nil) ⟨g₁ * g'⁻¹, by
      rw [← LieSuperalgebra.Equiv.trans_apply, ← conjByEvenGL_mul, mul_assoc, inv_mul_cancel,
        mul_one, hg₁]⟩
  exact congrArg Subtype.val heq

private lemma canonJNRep_jnMatrix (K : Type*) [Field K] {m n : ℕ}
    {d : JenkinsNakanoData m n} (hd : d.IsCanonical) :
    (canonJNRep K (jnMatrix_mem_odd d) (jnMatrix_isNilpotent K d)).1 = d :=
  congrArg Subtype.val ((existsUnique_canonical_jenkinsNakano_orbit K (jnMatrix_mem_odd d)
    (jnMatrix_isNilpotent K d)).choose_spec.2 ⟨d, hd⟩ ⟨1, by simp [conjByEvenGL_one]⟩).symm

private abbrev evenGLSubSetoid (K : Type*) [CommRing K] (m n : ℕ)
    (P : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K → Prop) :
    Setoid { e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K // P e } where
  r e₁ e₂ := ∃ g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K,
    conjByEvenGL K (Fin m) (Fin n) g e₁.1 = e₂.1
  iseqv :=
    { refl := fun _ ↦ ⟨1, by simp [conjByEvenGL_one]⟩
      symm := fun ⟨g, hg⟩ ↦ ⟨g⁻¹, by
        rw [← hg, ← LieSuperalgebra.Equiv.trans_apply, ← conjByEvenGL_mul, inv_mul_cancel,
          conjByEvenGL_one, LieSuperalgebra.Equiv.refl_apply]⟩
      trans := fun ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ ↦ ⟨g₂ * g₁, by
        rw [conjByEvenGL_mul, LieSuperalgebra.Equiv.trans_apply, hg₁, hg₂]⟩ }

/-- $(\mathrm{GL}_m(K) \times \mathrm{GL}_n(K))$-orbit equivalence relation on nonzero odd
nilpotent elements of $\mathfrak{gl}(m|n)$ contained in an $\mathfrak{osp}(1|2)$-subalgebra
(`main.tex` lines 59–61). -/
def ospNonzeroOddNilpotentSetoid (K : Type*) [CommRing K] (m n : ℕ) :
    Setoid { e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K //
      e ∈ blockMatrixGrading K (Fin m) (Fin n) 1 ∧ IsNilpotent e ∧ e ≠ 0 ∧
        ContainedInOspOneTwoSubalgebra K e } :=
  evenGLSubSetoid K m n _

/-- Bijection between $(\mathrm{GL}_m(K) \times \mathrm{GL}_n(K))$-orbits of nonzero odd
nilpotent elements in $\mathfrak{gl}(m|n)$ contained in an $\mathfrak{osp}(1|2)$-subalgebra
and canonical odd-block Jenkins–Nakano parameter tuples with `0 < d.t` (`main.tex` lines 59–61). -/
noncomputable def ospNonzeroOddNilpotentOrbitEquiv (K : Type*) [Field K] [CharZero K]
    (m n : ℕ) :
    Quotient (ospNonzeroOddNilpotentSetoid K m n) ≃
      {d : JenkinsNakanoData m n // d.IsCanonical ∧ d.IsOddBlockType ∧ 0 < d.t} where
  toFun := Quotient.lift
    (fun e ↦
      let d := canonJNRep K e.2.1 e.2.2.1
      have hjn_ne : jnMatrix K d.1 ≠ 0 := by
        obtain ⟨g, hg⟩ := canonJNRep_spec K e.2.1 e.2.2.1
        intro h0
        exact e.2.2.2.1 ((conjByEvenGL K (Fin m) (Fin n) g).toLinearEquiv.injective
          (by rw [map_zero]; exact hg.trans h0))
      have hjn_osp : ContainedInOspOneTwoSubalgebra K (jnMatrix K d.1) := by
        obtain ⟨g, hg⟩ := canonJNRep_spec K e.2.1 e.2.2.1
        rw [← hg]
        exact (containedInOspOneTwoSubalgebra_conjByEvenGL_iff g e.1).mpr e.2.2.2.2
      have hd_odd : d.1.IsOddBlockType := (lemma8_jnMatrix_iff K d.1).mp
        ((theorem1_nonzero_iff K (jnMatrix_mem_odd d.1) (jnMatrix_isNilpotent K d.1) hjn_ne).mp
          hjn_osp)
      have hd_t : 0 < d.1.t := (jnE_ne_zero_of_isOddBlockType_of_ne_zero K d.1 hd_odd hjn_ne).1
      ⟨d.1, d.2, hd_odd, hd_t⟩)
    (fun e₁ e₂ h ↦ Subtype.ext (canonJNRep_eq_of_orbit K e₁.2.1 e₁.2.2.1 e₂.2.1 e₂.2.2.1 h))
  invFun d := Quotient.mk (ospNonzeroOddNilpotentSetoid K m n)
    ⟨jnMatrix K d.1, jnMatrix_mem_odd d.1, jnMatrix_isNilpotent K d.1,
      jnMatrix_ne_zero_of_pos_t K d.1 d.2.2.2,
      (theorem1_nonzero_iff K (jnMatrix_mem_odd d.1) (jnMatrix_isNilpotent K d.1)
        (jnMatrix_ne_zero_of_pos_t K d.1 d.2.2.2)).mpr
        ((lemma8_jnMatrix_iff K d.1).mpr d.2.2.1)⟩
  left_inv q := q.inductionOn fun e ↦ Quotient.sound <| by
    obtain ⟨g, hg⟩ := canonJNRep_spec K e.2.1 e.2.2.1
    change ∃ g', conjByEvenGL K (Fin m) (Fin n) g'
      (jnMatrix K (canonJNRep K e.2.1 e.2.2.1).1) = e.1
    exact ⟨g⁻¹, by
      rw [← hg, ← LieSuperalgebra.Equiv.trans_apply, ← conjByEvenGL_mul, inv_mul_cancel,
        conjByEvenGL_one, LieSuperalgebra.Equiv.refl_apply]⟩
  right_inv d := Subtype.ext (canonJNRep_jnMatrix K d.2.1)

/-- $(\mathrm{GL}_m(K) \times \mathrm{GL}_n(K))$-orbit equivalence relation on odd nilpotent
elements of $\mathfrak{gl}(m|n)$ contained in an $\mathfrak{osp}(1|2)$-subalgebra
(`main.tex` lines 59–61). -/
def ospOddNilpotentSetoid (K : Type*) [CommRing K] (m n : ℕ) :
    Setoid { e : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K //
      e ∈ blockMatrixGrading K (Fin m) (Fin n) 1 ∧ IsNilpotent e ∧
        ContainedInOspOneTwoSubalgebra K e } :=
  evenGLSubSetoid K m n _

/-- Bijection between $(\mathrm{GL}_m(K) \times \mathrm{GL}_n(K))$-orbits of odd nilpotent
elements in $\mathfrak{gl}(m|n)$ contained in an $\mathfrak{osp}(1|2)$-subalgebra (including
`e = 0`) and canonical odd-block Jenkins–Nakano parameter tuples whenever
`1 ≤ m ∧ 1 ≤ n ∧ 3 ≤ m + n` (`main.tex` lines 59–61). -/
noncomputable def ospOddNilpotentOrbitEquiv (K : Type*) [Field K] [CharZero K] {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hmn : 3 ≤ m + n) :
    Quotient (ospOddNilpotentSetoid K m n) ≃
      {d : JenkinsNakanoData m n // d.IsCanonical ∧ d.IsOddBlockType} where
  toFun := Quotient.lift
    (fun e ↦
      let d := canonJNRep K e.2.1 e.2.2.1
      have hjn_osp : ContainedInOspOneTwoSubalgebra K (jnMatrix K d.1) := by
        obtain ⟨g, hg⟩ := canonJNRep_spec K e.2.1 e.2.2.1
        rw [← hg]
        exact (containedInOspOneTwoSubalgebra_conjByEvenGL_iff g e.1).mpr e.2.2.2
      have hd_odd : d.1.IsOddBlockType := (lemma8_jnMatrix_iff K d.1).mp
        ((theorem1_iff_of_nondegenerate_dim K hm hn hmn (jnMatrix_mem_odd d.1)
          (jnMatrix_isNilpotent K d.1)).mp hjn_osp)
      ⟨d.1, d.2, hd_odd⟩)
    (fun e₁ e₂ h ↦ Subtype.ext (canonJNRep_eq_of_orbit K e₁.2.1 e₁.2.2.1 e₂.2.1 e₂.2.2.1 h))
  invFun d := Quotient.mk (ospOddNilpotentSetoid K m n)
    ⟨jnMatrix K d.1, jnMatrix_mem_odd d.1, jnMatrix_isNilpotent K d.1,
      (theorem1_iff_of_nondegenerate_dim K hm hn hmn (jnMatrix_mem_odd d.1)
        (jnMatrix_isNilpotent K d.1)).mpr ((lemma8_jnMatrix_iff K d.1).mpr d.2.2)⟩
  left_inv q := q.inductionOn fun e ↦ Quotient.sound <| by
    obtain ⟨g, hg⟩ := canonJNRep_spec K e.2.1 e.2.2.1
    change ∃ g', conjByEvenGL K (Fin m) (Fin n) g'
      (jnMatrix K (canonJNRep K e.2.1 e.2.2.1).1) = e.1
    exact ⟨g⁻¹, by
      rw [← hg, ← LieSuperalgebra.Equiv.trans_apply, ← conjByEvenGL_mul, inv_mul_cancel,
        conjByEvenGL_one, LieSuperalgebra.Equiv.refl_apply]⟩
  right_inv d := Subtype.ext (canonJNRep_jnMatrix K d.2.1)

/-- **Non-vacuity witness in $\mathfrak{gl}(4|2)$**: over any characteristic-zero field `K`,
`example41Matrix K` is a nonzero odd nilpotent matrix lying in the
$(\mathrm{GL}_4(K) \times \mathrm{GL}_2(K))$-orbit of an all-odd-block super Jordan matrix and
contained in an $\mathfrak{osp}(1|2)$-subalgebra of $\mathfrak{gl}(4|2)$. -/
theorem example41_witness (K : Type*) [Field K] [CharZero K] :
    example41Matrix K ∈ blockMatrixGrading K (Fin 4) (Fin 2) 1 ∧
      IsNilpotent (example41Matrix K) ∧
      example41Matrix K ≠ 0 ∧
      InEvenGLOrbitOfAllOddSuperJordanMatrix K (example41Matrix K) ∧
      ContainedInOspOneTwoSubalgebra K (example41Matrix K) := by
  have hSJ := example41_isSuperJordanMatrix K
  have h0 : (![0, 0] : Fin 2 → K) = fun _ ↦ 0 := funext fun i ↦ by fin_cases i <;> rfl
  have hSJ0 : IsSuperJordanMatrix K (example41Matrix K) 2 (fun _ ↦ 0) ![3, 3] := h0 ▸ hSJ
  obtain ⟨hodd, hnil⟩ := isSuperJordanMatrix_zero_mem_odd_and_nilpotent hSJ0
  have hne : example41Matrix K ≠ 0 := fun h0' ↦ by
    have h1 := congrArg (fun M : Matrix (Fin 4 ⊕ Fin 2) (Fin 4 ⊕ Fin 2) K ↦
      M (.inl 0) (.inr 0)) h0'
    simp at h1
  have horb : InEvenGLOrbitOfAllOddSuperJordanMatrix K (example41Matrix K) :=
    ⟨2, ![0, 0], ![3, 3], example41Matrix K, 1, hSJ, fun i ↦ by fin_cases i <;> decide,
      by simp [conjByEvenGL_one]⟩
  exact ⟨hodd, hnil, hne, horb, (theorem1_nonzero_iff K hodd hnil hne).mpr horb⟩

end OrbitClassificationAndWitness

end Papers.arxiv_2510_21477
