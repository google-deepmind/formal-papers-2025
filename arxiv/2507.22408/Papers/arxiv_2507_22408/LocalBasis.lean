/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Chernov, "On the generators of
   coordinate algebras of affine ind-varieties", arXiv:2507.22408 (v3),
   https://arxiv.org/abs/2507.22408. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Papers.arxiv_2507_22408.Generators

/-!
# Local Bases in Affine Ind-Algebras (Section 3)

This file formalizes Section 3 of `arXiv:2507.22408v3`:

- **Definition 4**: A subset $B \subseteq \mathcal{O}(X)$ is a *local basis* of the
  topological algebra $\mathcal{O}(X)$ if every nonempty open subset $U \subseteq \mathcal{O}(X)$
  contains an element of the $\mathbb{K}$-linear span of $B$.
- **Remark 1**: Existence of a countable local basis of $\mathcal{O}(X)$ is equivalent to
  existence of an everywhere dense $\mathbb{K}$-subspace of countable dimension.
- **Lemma 2 (`\cite[Lemma 1.5.2]{FK}\label{immersions}`)**: Given closed immersions
  $\iota : X_1 \hookrightarrow X_2$ and $j_1 : X_1 \hookrightarrow \mathbb{A}^{n_1}$, there exist
  $n_2 > n_1$ and a closed immersion $j_2 : X_2 \hookrightarrow \mathbb{A}^{n_2}$ commuting with
  the standard coordinate embedding $\mathbb{A}^{n_1} \hookrightarrow \mathbb{A}^{n_2}$ and
  satisfying $i^*(\mathcal{I}(X_2)) = \mathcal{I}(X_1)$.
- **Lemma 3**: For every affine ind-variety $X$, there exists a continuous
  surjective $\mathbb{K}$-algebra homomorphism $\mathcal{O}(\mathbb{A}^{\infty}) \twoheadrightarrow
  \mathcal{O}(X)$.
- **Proposition 2**: The coordinate algebra $\mathcal{O}(\mathbb{A}^{\infty})$
  of $\mathbb{A}^{\infty} = \bigcup_{n \in \mathbb{N}} \mathbb{A}^n$ has a countable local basis.
- **Theorem 2**: For every affine ind-variety $X$, the topological algebra
  $\mathcal{O}(X)$ has a countable local basis (equivalently, an everywhere dense
  $\mathbb{K}$-subspace of countable dimension).

## Main declarations

- `Papers.arxiv_2507_22408.AffineIndVariety.IsLocalBasis`: Definition 4.
- `Papers.arxiv_2507_22408.exists_countable_isLocalBasis_iff_exists_dense_countable_span`,
  `Papers.arxiv_2507_22408.exists_countable_isLocalBasis_iff_exists_dense_countable_rank`, and
  `Papers.arxiv_2507_22408.exists_dense_countable_rank_submodule`: Remark 1.
- `Papers.arxiv_2507_22408.affineSpaceInf`: the affine ind-variety $\mathbb{A}^{\infty}$.
- `Papers.arxiv_2507_22408.isStrict_affineSpaceInf`: strictness of $\mathbb{A}^{\infty}$.
- `Papers.arxiv_2507_22408.exists_closedImmersion_affineSpace_comm`: Lemma 2
  (`\cite[Lemma 1.5.2]{FK}\label{immersions}`).
- `Papers.arxiv_2507_22408.restrictToSubseqAlgEquiv` and
  `Papers.arxiv_2507_22408.restrictToSubseqHomeomorph`: topological `K`-algebra equivalence
  $\mathcal{O}(X) \simeq \varprojlim_k \mathcal{O}(X_{m_k})$ along a strictly increasing cofinal
  subsequence.
- `Papers.arxiv_2507_22408.exists_continuous_surjective_from_affineSpaceInf`: Lemma 3.
- `Papers.arxiv_2507_22408.secAffineSpaceInf`: canonical section $i_n : \mathbb{K}[x_1, \dots,
  x_n] \toₐ[K] \mathcal{O}(\mathbb{A}^{\infty})$.
- `Papers.arxiv_2507_22408.exists_countable_isLocalBasis_affineSpaceInf`: Proposition 2.
- `Papers.arxiv_2507_22408.exists_countable_isLocalBasis` and
  `Papers.arxiv_2507_22408.exists_dense_countable_rank_coordinateRing`: Theorem 2.
- `Papers.arxiv_2507_22408.affineSpaceInf_witness`,
  `Papers.arxiv_2507_22408.affineSpaceInf_dense_subspace_witness`, and
  `Papers.arxiv_2507_22408.affineSpaceInf_algebraicClosure_rat_witness`: joint intended-domain
  non-vacuity witnesses for Theorems 1 and 2.

## Source correspondence

- Definition 4 (`main.tex`, lines 236-238).
- Remark 1 (`main.tex`, lines 240-242).
- Theorem 2 (`main.tex`, lines 246-248, 308-311).
- Lemma 2 (`main.tex`, lines 250-252).
- Lemma 3 (`main.tex`, lines 256-284).
- Proposition 2 (`main.tex`, lines 286-304).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_22408

open scoped Papers.arxiv_2507_22408

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

section LocalBasisDef

variable {K : Type u} [Field K]

/-- **Definition 4**: a subset `B : Set X.CoordinateRing` is a *local basis* of
the topological algebra $\mathcal{O}(X)$ if every nonempty open subset `U : Set X.CoordinateRing`
meets the `K`-linear span of `B`. -/
def AffineIndVariety.IsLocalBasis (X : AffineIndVariety K) (B : Set X.CoordinateRing) : Prop :=
  ∀ U : Set X.CoordinateRing, IsOpen U → U.Nonempty → ∃ f ∈ U, f ∈ Submodule.span K B

@[simp]
lemma AffineIndVariety.isLocalBasis_def (X : AffineIndVariety K) (B : Set X.CoordinateRing) :
    X.IsLocalBasis B ↔ ∀ U : Set X.CoordinateRing,
      IsOpen U → U.Nonempty → ∃ f ∈ U, f ∈ Submodule.span K B := Iff.rfl

/-- A subset `B` is a local basis of $\mathcal{O}(X)$ if and only if its `K`-linear span is
dense in $\mathcal{O}(X)$. -/
lemma AffineIndVariety.isLocalBasis_iff_dense_span (X : AffineIndVariety K)
    (B : Set X.CoordinateRing) :
    X.IsLocalBasis B ↔ Dense (Submodule.span K B : Set X.CoordinateRing) := by
  rw [dense_iff_inter_open]
  exact ⟨fun h U hU hUne ↦ h U hU hUne, fun h U hU hUne ↦ h U hU hUne⟩

/-- Enlarging a local basis preserves the local-basis property. -/
lemma AffineIndVariety.IsLocalBasis.mono {X : AffineIndVariety K} {B₁ B₂ : Set X.CoordinateRing}
    (h : B₁ ⊆ B₂) (hB₁ : X.IsLocalBasis B₁) : X.IsLocalBasis B₂ :=
  fun U hU hUne ↦
    let ⟨f, hfU, hfB₁⟩ := hB₁ U hU hUne
    ⟨f, hfU, Submodule.span_mono h hfB₁⟩

/-- Continuous surjective `K`-algebra homomorphisms push forward local bases. -/
lemma AffineIndVariety.IsLocalBasis.image_of_continuous_surjective
    {X Y : AffineIndVariety K} {φ : X.CoordinateRing →ₐ[K] Y.CoordinateRing}
    (hcont : Continuous φ) (hsurj : Function.Surjective φ)
    {B : Set X.CoordinateRing} (hB : X.IsLocalBasis B) :
    Y.IsLocalBasis (φ '' B) := by
  intro U hU ⟨y, hyU⟩
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨f, hfU, hfB⟩ := hB (φ ⁻¹' U) (hU.preimage hcont) ⟨x, hyU⟩
  refine ⟨φ f, hfU, ?_⟩
  rw [show (φ '' B) = (φ.toLinearMap '' B) from rfl, Submodule.span_image]
  exact Submodule.mem_map_of_mem hfB

/-- **Remark 1**: Existence of a countable local basis of $\mathcal{O}(X)$ is equivalent to
existence of an everywhere dense `K`-subspace spanned by a countable set. -/
theorem exists_countable_isLocalBasis_iff_exists_dense_countable_span (X : AffineIndVariety K) :
    (∃ B : Set X.CoordinateRing, B.Countable ∧ X.IsLocalBasis B) ↔
      ∃ W : Submodule K X.CoordinateRing,
        Dense (W : Set X.CoordinateRing) ∧
          ∃ S : Set X.CoordinateRing, S.Countable ∧ Submodule.span K S = W := by
  refine ⟨fun ⟨B, hBc, hB⟩ ↦
    ⟨Submodule.span K B, (X.isLocalBasis_iff_dense_span B).mp hB, B, hBc, rfl⟩, ?_⟩
  rintro ⟨W, hWd, S, hSc, rfl⟩
  exact ⟨S, hSc, (X.isLocalBasis_iff_dense_span S).mpr hWd⟩

/-- **Remark 1 (countable dimension)**: Existence of a countable local basis of
$\mathcal{O}(X)$ is equivalent to existence of an everywhere dense `K`-subspace of countable
dimension (`Module.rank K W ≤ Cardinal.aleph0`). -/
theorem exists_countable_isLocalBasis_iff_exists_dense_countable_rank (X : AffineIndVariety K) :
    (∃ B : Set X.CoordinateRing, B.Countable ∧ X.IsLocalBasis B) ↔
      ∃ W : Submodule K X.CoordinateRing,
        Dense (W : Set X.CoordinateRing) ∧ Module.rank K W ≤ Cardinal.aleph0 := by
  rw [exists_countable_isLocalBasis_iff_exists_dense_countable_span]
  refine exists_congr fun W ↦ and_congr_right fun _ ↦ ⟨?_, fun hrank ↦ ?_⟩
  · rintro ⟨S, hS, rfl⟩
    exact (rank_span_le S).trans (Cardinal.le_aleph0_iff_set_countable.mpr hS)
  · have hidx : (Module.Basis.ofVectorSpaceIndex K W).Countable :=
      Cardinal.le_aleph0_iff_set_countable.mp
        ((Module.Basis.ofVectorSpace K W).mk_eq_rank'' ▸ hrank)
    exact ⟨W.subtype '' Module.Basis.ofVectorSpaceIndex K W, hidx.image _, by
      rw [Submodule.span_image, ← Module.Basis.range_ofVectorSpace,
        (Module.Basis.ofVectorSpace K W).span_eq, Submodule.map_subtype_top]⟩

/-- Given a countable local basis `B` of $\mathcal{O}(X)$, its `K`-linear span is an everywhere
dense `K`-subspace of countable dimension. -/
theorem exists_dense_countable_rank_submodule {X : AffineIndVariety K}
    {B : Set X.CoordinateRing} (hB_count : B.Countable) (hB : X.IsLocalBasis B) :
    ∃ W : Submodule K X.CoordinateRing,
      Dense (W : Set X.CoordinateRing) ∧ Module.rank K W ≤ Cardinal.aleph0 :=
  (exists_countable_isLocalBasis_iff_exists_dense_countable_rank X).mp ⟨B, hB_count, hB⟩

/-- In the inverse-limit topology on $\mathcal{O}(X)$, a set `U` is a neighborhood of `f` if and
only if it contains $f + \ker \pi_N$ for some stage $N \in \mathbb{N}$. -/
lemma AffineIndVariety.mem_nhds_iff_ker_proj (X : AffineIndVariety K)
    {f : X.CoordinateRing} {U : Set X.CoordinateRing} :
    U ∈ nhds f ↔
      ∃ N : ℕ,
        {g : X.CoordinateRing |
          g - f ∈ RingHom.ker (ProjLimit.proj X.coordProjSystem N).toRingHom} ⊆ U := by
  rw [ProjLimit.mem_nhds_iff]
  refine exists_congr fun N ↦ ?_
  have hset : {g : X.CoordinateRing | g.val N = f.val N} = {g : X.CoordinateRing |
      g - f ∈ RingHom.ker (ProjLimit.proj X.coordProjSystem N).toRingHom} := by
    ext g; change g.val N = f.val N ↔ g.val N - f.val N = 0; exact sub_eq_zero.symm
  rw [hset]

end LocalBasisDef

/-! ### Infinite Affine Space $\mathbb{A}^{\infty} = \bigcup_{n \in \mathbb{N}} \mathbb{A}^n$ -/

section AffineSpaceInf

variable (K : Type u) [Field K]

/-- Standard coordinate hyperplane embedding $\mathbb{A}^n \hookrightarrow \mathbb{A}^{n+1}$
dual to $f(x_1, \dots, x_{n+1}) \mapsto f(x_1, \dots, x_n, 0)$. -/
noncomputable def affineSpaceStep (n : ℕ) :
    AffineVarietyHom (affineSpaceVar K n) (affineSpaceVar K (n + 1)) :=
  AffineVarietyHom.ofAlgHom
    ((affineSpaceCoordinateEquiv K n).symm.toAlgHom.comp
      ((MvPolynomial.aeval (Fin.snoc MvPolynomial.X 0)).comp
        (affineSpaceCoordinateEquiv K (n + 1)).toAlgHom))

@[simp]
lemma pullbackAlgHom_affineSpaceStep (n : ℕ) : (affineSpaceStep K n).pullbackAlgHom =
    (affineSpaceCoordinateEquiv K n).symm.toAlgHom.comp
      ((MvPolynomial.aeval (Fin.snoc MvPolynomial.X 0)).comp
        (affineSpaceCoordinateEquiv K (n + 1)).toAlgHom) :=
  AffineVarietyHom.pullbackAlgHom_ofAlgHom _

instance isClosedImmersion_affineSpaceStep (n : ℕ) :
    IsClosedImmersion (affineSpaceStep K n).toHom := by
  refine AffineVarietyHom.isClosedImmersion_ofAlgHom _ fun f ↦
    ⟨(affineSpaceCoordinateEquiv K (n + 1)).symm
      (MvPolynomial.rename Fin.castSucc (affineSpaceCoordinateEquiv K n f)), ?_⟩
  simp only [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, AlgEquiv.apply_symm_apply,
    MvPolynomial.aeval_rename]
  have hcomp : ((Fin.snoc MvPolynomial.X (0 : MvPolynomial (Fin n) K)) ∘ Fin.castSucc) =
      MvPolynomial.X := funext fun i ↦ by simp
  rw [hcomp, MvPolynomial.aeval_X_left, AlgHom.id_apply, AlgEquiv.symm_apply_apply]

/-- The infinite-dimensional affine space $\mathbb{A}^{\infty} = \bigcup_{n \in \mathbb{N}}
\mathbb{A}^n_{\mathbb{K}}$ as an affine ind-variety. -/
noncomputable def affineSpaceInf : AffineIndVariety K where
  level := affineSpaceVar K
  step := affineSpaceStep K

/-- $\mathbb{A}^{\infty}$ is a strict affine ind-variety over any algebraically closed field
`K`. -/
theorem isStrict_affineSpaceInf [IsAlgClosed K] : (affineSpaceInf K).IsStrict := by
  rw [AffineIndVariety.isStrict_iff_not_eventually_iso]
  rintro ⟨N, hN⟩
  have _ : IsIso (affineSpaceStep K N).toHom := hN N (le_refl N)
  have hinj : Function.Injective (affineSpaceStep K N).pullbackAlgHom := by
    intro a b hab
    have hinv := congrArg (fun x ↦ (inv (affineSpaceStep K N).toHom).appTop x) hab
    change ((affineSpaceStep K N).toHom.appTop ≫ (inv (affineSpaceStep K N).toHom).appTop) a =
      ((affineSpaceStep K N).toHom.appTop ≫ (inv (affineSpaceStep K N).toHom).appTop) b at hinv
    rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop] at hinv
    exact hinv
  let xLast : (affineSpaceVar K (N + 1)).coordinateRing :=
    (affineSpaceCoordinateEquiv K (N + 1)).symm (MvPolynomial.X (Fin.last N))
  have hzero : (affineSpaceStep K N).pullbackAlgHom xLast = 0 := by simp [xLast]
  have hne : xLast ≠ 0 := by
    intro h0
    have h1 := congrArg (affineSpaceCoordinateEquiv K (N + 1)) h0
    simp only [xLast, AlgEquiv.apply_symm_apply, map_zero] at h1
    exact MvPolynomial.X_ne_zero (Fin.last N) h1
  exact hne (hinj (hzero.trans (map_zero _).symm))

/-- Explicit coordinate formula for iterated transitions $\mathbb{A}^n \hookrightarrow
\mathbb{A}^m$ (`n ≤ m`) in $\mathbb{A}^{\infty}$. -/
private lemma pullback_affineSpaceInf_transition {n m : ℕ} (h : n ≤ m)
    (p : MvPolynomial (Fin m) K) :
    (affineSpaceCoordinateEquiv K n)
      (((affineSpaceInf K).transition h).pullbackAlgHom
        ((affineSpaceCoordinateEquiv K m).symm p)) =
      MvPolynomial.aeval
        (fun i : Fin m ↦ if hi : i.1 < n then MvPolynomial.X ⟨i.1, hi⟩ else 0) p := by
  induction m with
  | zero =>
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h
    rw [(affineSpaceInf K).transition_self]
    change (affineSpaceCoordinateEquiv K 0)
      ((AffineVarietyHom.id (affineSpaceVar K 0)).pullbackAlgHom
        ((affineSpaceCoordinateEquiv K 0).symm p)) = _
    simp only [AffineVarietyHom.pullbackAlgHom_id, AlgHom.id_apply, AlgEquiv.apply_symm_apply]
    rw [show (fun i : Fin 0 ↦ if hi : i.1 < 0 then MvPolynomial.X ⟨i.1, hi⟩
        else (0 : MvPolynomial (Fin 0) K)) = MvPolynomial.X from funext fun i ↦ Fin.elim0 i,
      MvPolynomial.aeval_X_left, AlgHom.id_apply]
  | succ m ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [(affineSpaceInf K).transition_self]
      change (affineSpaceCoordinateEquiv K (m + 1))
        ((AffineVarietyHom.id (affineSpaceVar K (m + 1))).pullbackAlgHom
          ((affineSpaceCoordinateEquiv K (m + 1)).symm p)) = _
      simp only [AffineVarietyHom.pullbackAlgHom_id, AlgHom.id_apply, AlgEquiv.apply_symm_apply]
      rw [show (fun i : Fin (m + 1) ↦ if hi : i.1 < m + 1 then MvPolynomial.X ⟨i.1, hi⟩
          else (0 : MvPolynomial (Fin (m + 1)) K)) = MvPolynomial.X from
        funext fun i ↦ dite_eq_left i.2, MvPolynomial.aeval_X_left, AlgHom.id_apply]
    · have hnm : n ≤ m := Nat.lt_succ_iff.mp hlt
      rw [(affineSpaceInf K).transition_succ_right hnm]
      let q : ((affineSpaceInf K).level (m + 1)).coordinateRing :=
        (affineSpaceCoordinateEquiv K (m + 1)).symm p
      change (affineSpaceCoordinateEquiv K n)
        ((((affineSpaceInf K).transition hnm).comp
          ((affineSpaceInf K).step m)).pullbackAlgHom q) = _
      rw [AffineVarietyHom.pullbackAlgHom_comp, AlgHom.comp_apply]
      change (affineSpaceCoordinateEquiv K n)
        (((affineSpaceInf K).transition hnm).pullbackAlgHom
          ((affineSpaceStep K m).pullbackAlgHom
            ((affineSpaceCoordinateEquiv K (m + 1)).symm p))) = _
      simp only [pullbackAlgHom_affineSpaceStep, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply,
        AlgEquiv.apply_symm_apply]
      rw [ih hnm]
      have hcomp_alg :
          (MvPolynomial.aeval (fun i : Fin m ↦ if hi : i.1 < n then
            (MvPolynomial.X (⟨i.1, hi⟩ : Fin n) : MvPolynomial (Fin n) K) else 0)).comp
            (MvPolynomial.aeval (Fin.snoc MvPolynomial.X (0 : MvPolynomial (Fin m) K))) =
          MvPolynomial.aeval (fun i : Fin (m + 1) ↦ if hi : i.1 < n then
            (MvPolynomial.X (⟨i.1, hi⟩ : Fin n) : MvPolynomial (Fin n) K) else 0) := by
        apply MvPolynomial.algHom_ext
        refine Fin.lastCases ?_ fun i ↦ by
          simp only [AlgHom.comp_apply, Fin.snoc_castSucc, MvPolynomial.aeval_X, Fin.val_castSucc]
        simp only [AlgHom.comp_apply, Fin.snoc_last, map_zero, MvPolynomial.aeval_X, Fin.val_last]
        rw [dite_eq_right (by omega)]
      exact congrArg (fun φ ↦ φ p) hcomp_alg

end AffineSpaceInf

/-! ### Lemma 2 (`\cite[Lemma 1.5.2]{FK}\label{immersions}`) and Lemma 3 -/

section Lemma2And3

variable {K : Type u} [Field K]

/-- **Lemma 2 (`\cite[Lemma 1.5.2]{FK}\label{immersions}`)**: Let $\iota : X_1 \to X_2$ and
$j_1 : X_1 \to \mathbb{A}^{n_1}$ be closed immersions of affine algebraic varieties. Then
there exist $n_2 > n_1$ (hence $n_2 \geq n_1$) and a closed immersion
$j_2 : X_2 \to \mathbb{A}^{n_2}$ such that for the standard coordinate embedding
$i : \mathbb{A}^{n_1} \hookrightarrow \mathbb{A}^{n_2}$, $i \circ j_1 = j_2 \circ \iota$ and
$i^*(\mathcal{I}(X_2)) = \mathcal{I}(X_1)$. -/
theorem exists_closedImmersion_affineSpace_comm {X₁ X₂ : AffineVariety K}
    (ι : AffineVarietyHom X₁ X₂) [IsClosedImmersion ι.toHom]
    {n₁ : ℕ} (j₁ : AffineVarietyHom X₁ (affineSpaceVar K n₁)) [IsClosedImmersion j₁.toHom] :
    ∃ (n₂ : ℕ) (hn : n₁ < n₂) (j₂ : AffineVarietyHom X₂ (affineSpaceVar K n₂)),
      IsClosedImmersion j₂.toHom ∧
      AffineVarietyHom.comp j₁ ((affineSpaceInf K).transition (le_of_lt hn)) =
        AffineVarietyHom.comp ι j₂ ∧
      Ideal.map ((affineSpaceInf K).transition (le_of_lt hn)).pullbackAlgHom.toRingHom
        (RingHom.ker j₂.pullbackAlgHom.toRingHom) =
        RingHom.ker j₁.pullbackAlgHom.toRingHom := by
  have hι_surj : Function.Surjective ι.pullbackAlgHom :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine ι.toHom).2
  let ψ₁ : MvPolynomial (Fin n₁) K →ₐ[K] X₁.coordinateRing :=
    j₁.pullbackAlgHom.comp (affineSpaceCoordinateEquiv K n₁).symm.toAlgHom
  have hψ₁_surj : Function.Surjective ψ₁ :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine j₁.toHom).2.comp
      (affineSpaceCoordinateEquiv K n₁).symm.surjective
  choose g hg using fun k : Fin n₁ ↦ hι_surj (ψ₁ (MvPolynomial.X k))
  obtain ⟨s, hs⟩ := X₂.finiteType_coordinateRing.out
  let m : ℕ := s.card
  let y : Fin m → X₂.coordinateRing := fun a ↦ (s.equivFin.symm a).1
  choose p hp using fun a : Fin m ↦ hψ₁_surj (ι.pullbackAlgHom (y a))
  let I₁ : Ideal (MvPolynomial (Fin n₁) K) := RingHom.ker ψ₁.toRingHom
  have _ := Algebra.FiniteType.isNoetherianRing K (MvPolynomial (Fin n₁) K)
  obtain ⟨t, ht⟩ := IsNoetherian.noetherian I₁
  let r : ℕ := t.card
  let h : Fin r → MvPolynomial (Fin n₁) K := fun b ↦ (t.equivFin.symm b).1
  let n₂ : ℕ := n₁ + m + r + 1
  have hn : n₁ < n₂ := by omega
  let tr : AffineVarietyHom (affineSpaceVar K n₁) (affineSpaceVar K n₂) :=
    (affineSpaceInf K).transition (le_of_lt hn)
  let v₁ : Fin (n₁ + m) → X₂.coordinateRing :=
    Fin.addCases g (fun a ↦ y a - MvPolynomial.aeval g (p a))
  let v₂ : Fin (n₁ + m + r) → X₂.coordinateRing :=
    Fin.addCases v₁ (fun b ↦ MvPolynomial.aeval g (h b))
  let v : Fin n₂ → X₂.coordinateRing := Fin.snoc v₂ 0
  let emb₁ : Fin n₁ → Fin n₂ := fun k ↦ Fin.castSucc (Fin.castAdd r (Fin.castAdd m k))
  let emb₂ : Fin m → Fin n₂ := fun a ↦ Fin.castSucc (Fin.castAdd r (Fin.natAdd n₁ a))
  let emb₃ : Fin r → Fin n₂ := fun b ↦ Fin.castSucc (Fin.natAdd (n₁ + m) b)
  have hv₁ : ∀ k : Fin n₁, v (emb₁ k) = g k := fun k ↦ by simp [v, v₂, v₁, emb₁]
  have hv₂ : ∀ a : Fin m, v (emb₂ a) = y a - MvPolynomial.aeval g (p a) := fun a ↦ by
    simp [v, v₂, v₁, emb₂]
  have hv₃ : ∀ b : Fin r, v (emb₃ b) = MvPolynomial.aeval g (h b) := fun b ↦ by
    dsimp only [v, v₂, emb₃]
    rw [Fin.snoc_castSucc, Fin.addCases_right]
  let φ₂ : MvPolynomial (Fin n₂) K →ₐ[K] X₂.coordinateRing := MvPolynomial.aeval v
  have hφ₂_surj : Function.Surjective φ₂ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hs]
    refine Algebra.adjoin_le fun z hz ↦ ?_
    have haeval_g : ∀ q : MvPolynomial (Fin n₁) K, MvPolynomial.aeval g q ∈ φ₂.range := fun q ↦
      ⟨MvPolynomial.rename emb₁ q, by
        dsimp [φ₂]; rw [MvPolynomial.aeval_rename, show v ∘ emb₁ = g from funext hv₁]⟩
    let a : Fin m := s.equivFin ⟨z, hz⟩
    have hya : y a = z := by simp [y, a]
    rw [← hya]
    have hdiff : y a - MvPolynomial.aeval g (p a) ∈ φ₂.range :=
      ⟨MvPolynomial.X (emb₂ a), by simp [φ₂, hv₂]⟩
    simpa using φ₂.range.add_mem hdiff (haeval_g (p a))
  let j₂ : AffineVarietyHom X₂ (affineSpaceVar K n₂) :=
    AffineVarietyHom.ofAlgHom (φ₂.comp (affineSpaceCoordinateEquiv K n₂).toAlgHom)
  have hj₂_imm : IsClosedImmersion j₂.toHom :=
    AffineVarietyHom.isClosedImmersion_ofAlgHom _
      (hφ₂_surj.comp (affineSpaceCoordinateEquiv K n₂).surjective)
  have hj₂_pull : j₂.pullbackAlgHom = φ₂.comp (affineSpaceCoordinateEquiv K n₂).toAlgHom :=
    AffineVarietyHom.pullbackAlgHom_ofAlgHom _
  have hι_aeval_g : ∀ q : MvPolynomial (Fin n₁) K,
      ι.pullbackAlgHom (MvPolynomial.aeval g q) = ψ₁ q := fun q ↦
    congrArg (fun f ↦ f q) (MvPolynomial.algHom_ext fun k ↦ by simp [hg k] :
      ι.pullbackAlgHom.comp (MvPolynomial.aeval g) = ψ₁)
  have hcomm_alg :
      j₁.pullbackAlgHom.comp tr.pullbackAlgHom = ι.pullbackAlgHom.comp j₂.pullbackAlgHom := by
    have h1 : ψ₁.comp ((affineSpaceCoordinateEquiv K n₁).toAlgHom.comp
          (tr.pullbackAlgHom.comp (affineSpaceCoordinateEquiv K n₂).symm.toAlgHom)) =
        ι.pullbackAlgHom.comp φ₂ := by
      apply MvPolynomial.algHom_ext
      intro idx
      change ψ₁ ((affineSpaceCoordinateEquiv K n₁)
        (((affineSpaceInf K).transition (le_of_lt hn)).pullbackAlgHom
          ((affineSpaceCoordinateEquiv K n₂).symm (MvPolynomial.X idx)))) =
        ι.pullbackAlgHom (φ₂ (MvPolynomial.X idx))
      rw [pullback_affineSpaceInf_transition K (le_of_lt hn)]
      refine Fin.lastCases ?_ (fun idx' ↦ ?_) idx
      · simp only [MvPolynomial.aeval_X, Fin.val_last]
        rw [dite_eq_right (by omega)]
        simp [φ₂, v]
      · refine Fin.addCases (fun idx'' ↦ ?_) (fun b ↦ ?_) idx'
        · refine Fin.addCases (fun k ↦ ?_) (fun a ↦ ?_) idx''
          · have hlt : (emb₁ k).1 < n₁ := k.2
            rw [show Fin.castSucc (Fin.castAdd r (Fin.castAdd m k)) = emb₁ k from rfl,
              MvPolynomial.aeval_X, dite_eq_left hlt]
            have hfin : (⟨(emb₁ k).1, hlt⟩ : Fin n₁) = k := Fin.ext rfl
            rw [hfin]
            simp [φ₂, hv₁, hg]
          · have hge : ¬ (emb₂ a).1 < n₁ := by
              simp only [emb₂, Fin.val_castSucc, Fin.val_castAdd, Fin.val_natAdd]; omega
            rw [show Fin.castSucc (Fin.castAdd r (Fin.natAdd n₁ a)) = emb₂ a from rfl,
              MvPolynomial.aeval_X, dite_eq_right hge]
            simp only [MvPolynomial.aeval_X, map_zero, φ₂, hv₂, map_sub, hι_aeval_g, hp, sub_self]
        · have hge : ¬ (emb₃ b).1 < n₁ := by
            simp only [emb₃, Fin.val_castSucc, Fin.val_natAdd]; omega
          rw [show Fin.castSucc (Fin.natAdd (n₁ + m) b) = emb₃ b from rfl,
            MvPolynomial.aeval_X, dite_eq_right hge]
          simp only [MvPolynomial.aeval_X, map_zero, φ₂, hv₃, hι_aeval_g]
          exact (ht ▸ Ideal.subset_span (t.equivFin.symm b).2 : h b ∈ I₁).symm
    ext f
    simpa [ψ₁, hj₂_pull] using congrArg (fun f' ↦ f' (affineSpaceCoordinateEquiv K n₂ f)) h1
  have hcomm : AffineVarietyHom.comp j₁ tr = AffineVarietyHom.comp ι j₂ := by
    apply AffineVarietyHom.ext_of_pullbackAlgHom
    rw [AffineVarietyHom.pullbackAlgHom_comp, AffineVarietyHom.pullbackAlgHom_comp, hcomm_alg]
  refine ⟨n₂, hn, j₂, hj₂_imm, hcomm, ?_⟩
  change Ideal.map tr.pullbackAlgHom.toRingHom (RingHom.ker j₂.pullbackAlgHom.toRingHom) =
    RingHom.ker j₁.pullbackAlgHom.toRingHom
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro f hf
    rw [Ideal.mem_comap]
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf ⊢
    have happ := congrArg (fun φ ↦ φ f) hcomm_alg
    simp only [AlgHom.comp_apply] at happ
    exact happ.trans (by rw [hf, map_zero])
  · intro f hf
    let q : MvPolynomial (Fin n₁) K := affineSpaceCoordinateEquiv K n₁ f
    have hq_mem : q ∈ Submodule.span (MvPolynomial (Fin n₁) K)
        (t : Set (MvPolynomial (Fin n₁) K)) := by
      rw [ht, RingHom.mem_ker]
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hf
      simp [ψ₁, q, hf]
    have hspan_mem : ∀ q' ∈ Submodule.span (MvPolynomial (Fin n₁) K)
          (t : Set (MvPolynomial (Fin n₁) K)),
        (affineSpaceCoordinateEquiv K n₁).symm q' ∈
          Ideal.map tr.pullbackAlgHom.toRingHom (RingHom.ker j₂.pullbackAlgHom.toRingHom) := by
      intro q' hq'
      induction hq' using Submodule.span_induction with
      | mem x hx =>
        let b : Fin r := t.equivFin ⟨x, hx⟩
        rw [show x = h b from (by simp [h, b] : h b = x).symm]
        let Q : MvPolynomial (Fin n₂) K :=
          MvPolynomial.rename emb₁ (h b) - MvPolynomial.X (emb₃ b)
        let F : (affineSpaceVar K n₂).coordinateRing := (affineSpaceCoordinateEquiv K n₂).symm Q
        have hF_ker : F ∈ RingHom.ker j₂.pullbackAlgHom.toRingHom := by
          rw [RingHom.mem_ker]
          simp only [hj₂_pull, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
            AlgEquiv.toAlgHom_apply, F, AlgEquiv.apply_symm_apply, Q, map_sub, φ₂,
            MvPolynomial.aeval_rename]
          rw [show v ∘ emb₁ = g from funext hv₁, MvPolynomial.aeval_X, hv₃, sub_self]
        have hF_map :
            tr.pullbackAlgHom F = (affineSpaceCoordinateEquiv K n₁).symm (h b) := by
          apply (affineSpaceCoordinateEquiv K n₁).injective
          change (affineSpaceCoordinateEquiv K n₁)
            (((affineSpaceInf K).transition (le_of_lt hn)).pullbackAlgHom
              ((affineSpaceCoordinateEquiv K n₂).symm Q)) =
            (affineSpaceCoordinateEquiv K n₁) ((affineSpaceCoordinateEquiv K n₁).symm (h b))
          rw [pullback_affineSpaceInf_transition K (le_of_lt hn)]
          simp only [AlgEquiv.apply_symm_apply, Q, map_sub, MvPolynomial.aeval_rename,
            MvPolynomial.aeval_X]
          have haeq : MvPolynomial.aeval (((fun i : Fin n₂ ↦
              if hi : i.1 < n₁ then MvPolynomial.X ⟨i.1, hi⟩
              else (0 : MvPolynomial (Fin n₁) K)) ∘ emb₁)) =
              MvPolynomial.aeval (R := K) MvPolynomial.X :=
            MvPolynomial.algHom_ext fun k ↦ by
              simp only [Function.comp_apply, MvPolynomial.aeval_X]
              split_ifs with hlt
              · rfl
              · exact absurd k.2 hlt
          rw [haeq, MvPolynomial.aeval_X_left, AlgHom.id_apply,
            dite_eq_right (by simp only [emb₃, Fin.val_castSucc, Fin.val_natAdd]; omega :
              ¬ (emb₃ b).1 < n₁), sub_zero]
        rw [← hF_map]
        exact Ideal.mem_map_of_mem _ hF_ker
      | zero => simp
      | add _ _ _ _ ihu ihw => rw [map_add]; exact Ideal.add_mem _ ihu ihw
      | smul _ _ _ ihu => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ ihu
    rw [show f = (affineSpaceCoordinateEquiv K n₁).symm q from
      ((affineSpaceCoordinateEquiv K n₁).symm_apply_apply f).symm]
    exact hspan_mem q hq_mem

/-- Cofinal subsequence equivalence $\mathcal{O}(X) \simeqₐ[K] \varprojlim_n \mathcal{O}(X_{m_n})$
for any strictly increasing index sequence `idx : ℕ → ℕ` (used in Lemma 3 to identify
$\varprojlim_k \mathcal{O}(\mathbb{A}^{n_k}) \simeq \mathcal{O}(\mathbb{A}^{\infty})$). -/
noncomputable def restrictToSubseqAlgEquiv (X : AffineIndVariety K)
    {idx : ℕ → ℕ} (hstrict : ∀ n, idx n < idx (n + 1)) :
    X.CoordinateRing ≃ₐ[K] ProjLimit (subseqCoordSystem X (fun n ↦ le_of_lt (hstrict n))) :=
  AlgEquiv.ofBijective (restrictToSubseq X (fun n ↦ le_of_lt (hstrict n)))
    ⟨by
      have hid_ge : ∀ n, n ≤ idx n := fun n ↦ by
        induction n with
        | zero => exact Nat.zero_le _
        | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstrict n))
      intro x y hxy
      apply ProjLimit.ext
      ext n
      have hval : x.val (idx n) = y.val (idx n) := congrArg (fun z ↦ z.val n) hxy
      rw [← X.pullback_val_transition x (hid_ge n), ← X.pullback_val_transition y (hid_ge n),
        hval],
      restrictToSubseq_surjective X hstrict⟩

/-- Homeomorphism $\mathcal{O}(X) \simeqₜ \varprojlim_n \mathcal{O}(X_{m_n})$ induced by
restriction along a strictly increasing cofinal subsequence `idx : ℕ → ℕ`. -/
noncomputable def restrictToSubseqHomeomorph (X : AffineIndVariety K)
    {idx : ℕ → ℕ} (hstrict : ∀ n, idx n < idx (n + 1)) :
    X.CoordinateRing ≃ₜ ProjLimit (subseqCoordSystem X (fun n ↦ le_of_lt (hstrict n))) where
  toEquiv := (restrictToSubseqAlgEquiv X hstrict).toEquiv
  continuous_toFun := continuous_restrictToSubseq X (fun n ↦ le_of_lt (hstrict n))
  continuous_invFun := by
    let hmono : ∀ n, idx n ≤ idx (n + 1) := fun n ↦ le_of_lt (hstrict n)
    have hid_ge : ∀ n, n ≤ idx n := fun n ↦ by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstrict n))
    let _ : ∀ n, TopologicalSpace (X.coordProjSystem.obj n) := fun _ ↦ ⊥
    refine continuous_induced_rng.mpr (continuous_pi fun m ↦ ?_)
    let _ : TopologicalSpace ((subseqCoordSystem X hmono).obj m) := ⊥
    have _ : DiscreteTopology ((subseqCoordSystem X hmono).obj m) := ⟨rfl⟩
    have hproj : Continuous (ProjLimit.proj (subseqCoordSystem X hmono) m) :=
      ProjLimit.continuous_proj m
    have hmap : Continuous (fun a : (subseqCoordSystem X hmono).obj m ↦
        (X.transition (hid_ge m)).pullbackAlgHom a) :=
      continuous_of_discreteTopology
    have hcomp : Continuous (fun y : ProjLimit (subseqCoordSystem X hmono) ↦
        (X.transition (hid_ge m)).pullbackAlgHom (y.val m)) := hmap.comp hproj
    refine hcomp.congr fun y ↦ ?_
    have happly : ((restrictToSubseqAlgEquiv X hstrict).symm y).val (idx m) = y.val m :=
      congrArg (fun z ↦ z.val m) ((restrictToSubseqAlgEquiv X hstrict).apply_symm_apply y)
    rw [← happly,
      X.pullback_val_transition ((restrictToSubseqAlgEquiv X hstrict).symm y) (hid_ge m)]
    rfl

/-- **Lemma 3**: For every affine ind-variety `X`, there exists a
continuous surjective `K`-algebra homomorphism $\mathcal{O}(\mathbb{A}^{\infty}) \twoheadrightarrow
\mathcal{O}(X)$. -/
theorem exists_continuous_surjective_from_affineSpaceInf (X : AffineIndVariety K) :
    ∃ π : (affineSpaceInf K).CoordinateRing →ₐ[K] X.CoordinateRing,
      Continuous π ∧ Function.Surjective π := by
  obtain ⟨s₀, hs₀⟩ := (X.level 0).finiteType_coordinateRing.out
  let n₀ : ℕ := s₀.card
  let φ₀ : MvPolynomial (Fin n₀) K →ₐ[K] (X.level 0).coordinateRing :=
    MvPolynomial.aeval (fun i : Fin n₀ ↦ (s₀.equivFin.symm i).1)
  have hφ₀_surj : Function.Surjective φ₀ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← hs₀]
    exact Algebra.adjoin_le fun z hz ↦ ⟨MvPolynomial.X (s₀.equivFin ⟨z, hz⟩), by simp [φ₀]⟩
  let j₀ : AffineVarietyHom (X.level 0) (affineSpaceVar K n₀) :=
    AffineVarietyHom.ofAlgHom (φ₀.comp (affineSpaceCoordinateEquiv K n₀).toAlgHom)
  have hj₀_imm : IsClosedImmersion j₀.toHom :=
    AffineVarietyHom.isClosedImmersion_ofAlgHom _
      (hφ₀_surj.comp (affineSpaceCoordinateEquiv K n₀).surjective)
  let StepData : ∀ k : ℕ, Type u := fun k ↦
    Σ (nk : ℕ) (jk : AffineVarietyHom (X.level k) (affineSpaceVar K nk)),
      PLift (IsClosedImmersion jk.toHom)
  have hnext : ∀ (k : ℕ) (d : StepData k),
      ∃ (d' : StepData (k + 1)) (hn : d.1 < d'.1),
        AffineVarietyHom.comp d.2.1 ((affineSpaceInf K).transition (le_of_lt hn)) =
          AffineVarietyHom.comp (X.step k) d'.2.1 ∧
        Ideal.map ((affineSpaceInf K).transition (le_of_lt hn)).pullbackAlgHom.toRingHom
          (RingHom.ker d'.2.1.pullbackAlgHom.toRingHom) =
          RingHom.ker d.2.1.pullbackAlgHom.toRingHom := by
    rintro k ⟨nk, jk, ⟨hjk⟩⟩
    obtain ⟨nk1, hn, jk1, hjk1, hcomm, hker⟩ :=
      exists_closedImmersion_affineSpace_comm (X.step k) jk
    exact ⟨⟨nk1, jk1, ⟨hjk1⟩⟩, hn, hcomm, hker⟩
  choose nextData hdim_strict hcomm_step hker_step using hnext
  let seqData : ∀ k : ℕ, StepData k :=
    Nat.rec ⟨n₀, j₀, ⟨hj₀_imm⟩⟩ (fun k prev ↦ nextData k prev)
  let dim : ℕ → ℕ := fun k ↦ (seqData k).1
  let j : ∀ k : ℕ, AffineVarietyHom (X.level k) (affineSpaceVar K (dim k)) :=
    fun k ↦ (seqData k).2.1
  have hj_imm : ∀ k : ℕ, IsClosedImmersion (j k).toHom := fun k ↦ (seqData k).2.2.down
  have hdim_lt : ∀ k : ℕ, dim k < dim (k + 1) := fun k ↦ hdim_strict k (seqData k)
  have hdim_le : ∀ k : ℕ, dim k ≤ dim (k + 1) := fun k ↦ le_of_lt (hdim_lt k)
  let sysHom : ProjSystemHom (subseqCoordSystem (affineSpaceInf K) hdim_le) X.coordProjSystem :=
    { app := fun k ↦ (j k).pullbackAlgHom
      comm := fun k f ↦ by
        let f' : (affineSpaceVar K (dim (k + 1))).coordinateRing := f
        let tr_k : AffineVarietyHom (affineSpaceVar K (dim k))
            (affineSpaceVar K (dim (k + 1))) := (affineSpaceInf K).transition (hdim_le k)
        have hc : (AffineVarietyHom.comp (j k) tr_k).pullbackAlgHom f' =
            (AffineVarietyHom.comp (X.step k) (j (k + 1))).pullbackAlgHom f' :=
          congrArg (fun φ ↦ φ.pullbackAlgHom f') (hcomm_step k (seqData k))
        rw [AffineVarietyHom.pullbackAlgHom_comp, AffineVarietyHom.pullbackAlgHom_comp,
          AlgHom.comp_apply, AlgHom.comp_apply] at hc
        exact hc.symm }
  have hlevel_surj : ∀ k : ℕ, Function.Surjective (sysHom.app k) := fun k ↦
    (IsClosedImmersion.isAffine_surjective_of_isAffine (j k).toHom).2
  have hker_surj : ∀ k (y : (subseqCoordSystem (affineSpaceInf K) hdim_le).obj k),
      sysHom.app k y = 0 →
      ∃ x : (subseqCoordSystem (affineSpaceInf K) hdim_le).obj (k + 1),
        sysHom.app (k + 1) x = 0 ∧ (subseqCoordSystem (affineSpaceInf K) hdim_le).map k x = y := by
    intro k y hy
    let tr_k := (affineSpaceInf K).transition (hdim_le k)
    have hy_ker : (y : (affineSpaceVar K (dim k)).coordinateRing) ∈
        RingHom.ker (j k).pullbackAlgHom.toRingHom := hy
    rw [← hker_step k (seqData k)] at hy_ker
    exact (Ideal.mem_map_iff_of_surjective _
      (IsClosedImmersion.isAffine_surjective_of_isAffine tr_k.toHom).2).mp hy_ker
  refine ⟨sysHom.limit.comp (restrictToSubseqAlgEquiv (affineSpaceInf K) hdim_lt).toAlgHom,
    (ProjSystemHom.continuous_limit sysHom).comp
      (restrictToSubseqHomeomorph (affineSpaceInf K) hdim_lt).continuous,
    (ProjSystemHom.surjective_limit_of_ker_surjective sysHom hlevel_surj hker_surj).comp
      (restrictToSubseqAlgEquiv (affineSpaceInf K) hdim_lt).surjective⟩

end Lemma2And3

/-! ### Proposition 2, Theorem 2, and Non-Vacuity -/

section Proposition2AndTheorem2

variable {K : Type u} [Field K]

/-- Transition morphism $\mathbb{A}^m \hookrightarrow \mathbb{A}^n$ typed directly on
`affineSpaceVar`. -/
noncomputable def affineSpaceTransition {m n : ℕ} (hmn : m ≤ n) :
    AffineVarietyHom (affineSpaceVar K m) (affineSpaceVar K n) :=
  (affineSpaceInf K).transition hmn

lemma affineSpaceTransition_succ (m : ℕ) :
    affineSpaceTransition (K := K) (Nat.le_succ m) = affineSpaceStep K m := by
  dsimp only [affineSpaceTransition]
  rw [(affineSpaceInf K).transition_succ_right (le_refl m),
    (affineSpaceInf K).transition_self, AffineVarietyHom.id_comp]
  rfl

lemma affineSpaceTransition_comp {m n k : ℕ} (hmn : m ≤ n) (hnk : n ≤ k) :
    affineSpaceTransition (K := K) (le_trans hmn hnk) =
      AffineVarietyHom.comp (affineSpaceTransition hmn) (affineSpaceTransition hnk) :=
  ((affineSpaceInf K).transition_comp hmn hnk).symm

/-- Coordinate-wise formula for the canonical section $i_n : \mathbb{K}[x_1, \dots, x_n] \toₐ[K]
\mathcal{O}(\mathbb{A}^{\infty})$. -/
noncomputable def secAffineSpaceInfCoeff (n m : ℕ) (p : MvPolynomial (Fin n) K) :
    (affineSpaceVar K m).coordinateRing :=
  if hnm : n ≤ m then
    (affineSpaceCoordinateEquiv K m).symm
      (MvPolynomial.rename (fun i : Fin n ↦ ⟨i.1, lt_of_lt_of_le i.2 hnm⟩) p)
  else
    (affineSpaceTransition (le_of_not_ge hnm)).pullbackAlgHom
      ((affineSpaceCoordinateEquiv K n).symm p)

lemma secAffineSpaceInfCoeff_of_le {n m : ℕ} (hnm : n ≤ m) (p : MvPolynomial (Fin n) K) :
    secAffineSpaceInfCoeff n m p = (affineSpaceCoordinateEquiv K m).symm
      (MvPolynomial.rename (fun i : Fin n ↦ ⟨i.1, lt_of_lt_of_le i.2 hnm⟩) p) := dite_eq_left hnm

lemma secAffineSpaceInfCoeff_of_not_le {n m : ℕ} (hnm : ¬ n ≤ m) (p : MvPolynomial (Fin n) K) :
    secAffineSpaceInfCoeff n m p = (affineSpaceTransition (le_of_not_ge hnm)).pullbackAlgHom
      ((affineSpaceCoordinateEquiv K n).symm p) := dite_eq_right hnm

/-- Canonical `K`-algebra section $i_n : \mathbb{K}[x_1, \dots, x_n] \toₐ[K]
\mathcal{O}(\mathbb{A}^{\infty})$ satisfying $\pi_n \circ i_n = \mathrm{id}$. -/
noncomputable def secAffineSpaceInf (n : ℕ) :
    MvPolynomial (Fin n) K →ₐ[K] (affineSpaceInf K).CoordinateRing where
  toFun p :=
    { val := fun m ↦ secAffineSpaceInfCoeff n m p
      compatible := fun m ↦ by
        change (affineSpaceStep K m).pullbackAlgHom (secAffineSpaceInfCoeff n (m + 1) p) =
          secAffineSpaceInfCoeff n m p
        by_cases hnm1 : n ≤ m + 1
        · by_cases hnm : n ≤ m
          · rw [secAffineSpaceInfCoeff_of_le hnm1, secAffineSpaceInfCoeff_of_le hnm]
            apply (affineSpaceCoordinateEquiv K m).injective
            simp only [pullbackAlgHom_affineSpaceStep, AlgHom.comp_apply,
              AlgEquiv.toAlgHom_apply, AlgEquiv.apply_symm_apply]
            have hcomp_alg :
                (MvPolynomial.aeval (Fin.snoc MvPolynomial.X (0 : MvPolynomial (Fin m) K))).comp
                  (MvPolynomial.rename
                    (fun i : Fin n ↦ (⟨i.1, lt_of_lt_of_le i.2 hnm1⟩ : Fin (m + 1)))) =
                MvPolynomial.rename
                  (fun i : Fin n ↦ (⟨i.1, lt_of_lt_of_le i.2 hnm⟩ : Fin m)) :=
              MvPolynomial.algHom_ext fun i ↦ by
                have hi : (⟨i.1, lt_of_lt_of_le i.2 hnm1⟩ : Fin (m + 1)) =
                    (⟨i.1, lt_of_lt_of_le i.2 hnm⟩ : Fin m).castSucc := Fin.ext rfl
                simp only [AlgHom.comp_apply, MvPolynomial.rename_X, hi,
                  Fin.snoc_castSucc, MvPolynomial.aeval_X]
            exact congrArg (fun φ ↦ φ p) hcomp_alg
          · rw [secAffineSpaceInfCoeff_of_le hnm1, secAffineSpaceInfCoeff_of_not_le hnm]
            have hmn1 : m + 1 = n := le_antisymm (Nat.not_le.mp hnm) hnm1
            subst hmn1
            rw [affineSpaceTransition_succ]
            have hfun : (fun i : Fin (m + 1) ↦
                (⟨i.1, lt_of_lt_of_le i.2 hnm1⟩ : Fin (m + 1))) = id := funext fun _ ↦ rfl
            rw [hfun, MvPolynomial.rename_id]
            rfl
        · have hnm : ¬ n ≤ m := fun h ↦ hnm1 (Nat.le_succ_of_le h)
          rw [secAffineSpaceInfCoeff_of_not_le hnm1, secAffineSpaceInfCoeff_of_not_le hnm]
          have hc := congrArg
            (fun φ ↦ φ.pullbackAlgHom ((affineSpaceCoordinateEquiv K n).symm p))
            (affineSpaceTransition_comp (K := K) (Nat.le_succ m) (le_of_not_ge hnm1))
          rw [affineSpaceTransition_succ, AffineVarietyHom.pullbackAlgHom_comp,
            AlgHom.comp_apply] at hc
          exact hc.symm }
  map_one' := by
    ext m; change secAffineSpaceInfCoeff n m 1 = 1
    by_cases hnm : n ≤ m <;> simp [secAffineSpaceInfCoeff, hnm]
  map_mul' p q := by
    ext m; change secAffineSpaceInfCoeff n m (p * q) =
      secAffineSpaceInfCoeff n m p * secAffineSpaceInfCoeff n m q
    by_cases hnm : n ≤ m <;> simp [secAffineSpaceInfCoeff, hnm]
  map_zero' := by
    ext m; change secAffineSpaceInfCoeff n m 0 = 0
    by_cases hnm : n ≤ m <;> simp [secAffineSpaceInfCoeff, hnm]
  map_add' p q := by
    ext m; change secAffineSpaceInfCoeff n m (p + q) =
      secAffineSpaceInfCoeff n m p + secAffineSpaceInfCoeff n m q
    by_cases hnm : n ≤ m <;> simp [secAffineSpaceInfCoeff, hnm]
  commutes' c := by
    ext m
    change secAffineSpaceInfCoeff n m (MvPolynomial.C c) =
      algebraMap K (affineSpaceVar K m).coordinateRing c
    by_cases hnm : n ≤ m
    · rw [secAffineSpaceInfCoeff_of_le hnm, MvPolynomial.rename_C, ← MvPolynomial.algebraMap_eq,
        AlgEquiv.commutes]
    · rw [secAffineSpaceInfCoeff_of_not_le hnm, ← MvPolynomial.algebraMap_eq,
        AlgEquiv.commutes, AlgHom.commutes]

/-- Evaluating the `n`-th coordinate of `secAffineSpaceInf n p` recovers `p`. -/
@[simp]
lemma secAffineSpaceInf_val_self (n : ℕ) (p : MvPolynomial (Fin n) K) :
    (secAffineSpaceInf n p).val n = (affineSpaceCoordinateEquiv K n).symm p := by
  change secAffineSpaceInfCoeff n n p = _
  rw [secAffineSpaceInfCoeff_of_le (le_refl n),
    show (fun i : Fin n ↦ (⟨i.1, lt_of_lt_of_le i.2 (le_refl n)⟩ : Fin n)) = id from
      funext fun _ ↦ rfl, MvPolynomial.rename_id]
  rfl

/-- Composing the canonical projection $\pi_n : \mathcal{O}(\mathbb{A}^{\infty}) \toₐ[K]
\mathcal{O}(\mathbb{A}^n)$ with `secAffineSpaceInf n` gives $\pi_n \circ i_n = \mathrm{id}$. -/
@[simp]
lemma proj_comp_secAffineSpaceInf (n : ℕ) :
    (ProjLimit.proj (affineSpaceInf K).coordProjSystem n).comp (secAffineSpaceInf (K := K) n) =
      (affineSpaceCoordinateEquiv K n).symm.toAlgHom :=
  AlgHom.ext fun p ↦ secAffineSpaceInf_val_self (K := K) n p

/-- **Proposition 2**: The coordinate algebra $\mathcal{O}(\mathbb{A}^{\infty})$
has a countable local basis. -/
theorem exists_countable_isLocalBasis_affineSpaceInf :
    ∃ B : Set (affineSpaceInf K).CoordinateRing,
      B.Countable ∧ (affineSpaceInf K).IsLocalBasis B := by
  let B_n : ℕ → Set (affineSpaceInf K).CoordinateRing := fun n ↦
    Set.range (fun α : Fin n →₀ ℕ ↦ secAffineSpaceInf n (MvPolynomial.monomial α 1))
  refine ⟨⋃ n : ℕ, B_n n, Set.countable_iUnion fun n ↦ Set.countable_range _,
    fun U hU ⟨f, hfU⟩ ↦ ?_⟩
  obtain ⟨n, hn_sub⟩ := ProjLimit.mem_nhds_iff.mp (hU.mem_nhds hfU)
  let p : MvPolynomial (Fin n) K := affineSpaceCoordinateEquiv K n (f.val n)
  refine ⟨secAffineSpaceInf n p, hn_sub (by
    change (secAffineSpaceInf n p).val n = f.val n
    rw [secAffineSpaceInf_val_self]
    exact (affineSpaceCoordinateEquiv K n).symm_apply_apply (f.val n)), ?_⟩
  have hp_span : p ∈ Submodule.span K
      (Set.range (fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : K))) := by
    rw [← MvPolynomial.support_sum_monomial_coeff p]
    refine Submodule.sum_mem _ fun α _ ↦ ?_
    rw [show MvPolynomial.monomial α (p.coeff α) = p.coeff α • MvPolynomial.monomial α (1 : K) by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)
  have himg : B_n n = (secAffineSpaceInf n).toLinearMap ''
      Set.range (fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : K)) := by
    ext x; simp [B_n]
  exact Submodule.span_mono (Set.subset_iUnion B_n n)
    (by rw [himg, Submodule.span_image]; exact Submodule.mem_map_of_mem hp_span)

/-- **Theorem 2**: For every affine ind-variety `X`, the topological
algebra $\mathcal{O}(X)$ has a countable local basis. -/
theorem exists_countable_isLocalBasis (X : AffineIndVariety K) :
    ∃ B : Set X.CoordinateRing, B.Countable ∧ X.IsLocalBasis B := by
  obtain ⟨B, hB_count, hB⟩ := exists_countable_isLocalBasis_affineSpaceInf (K := K)
  obtain ⟨π, hπ_cont, hπ_surj⟩ := exists_continuous_surjective_from_affineSpaceInf X
  exact ⟨π '' B, hB_count.image π, hB.image_of_continuous_surjective hπ_cont hπ_surj⟩

/-- **Theorem 2 (dense countable-dimension subspace form, matching the abstract and Remark 1)**:
For every affine ind-variety `X`, the coordinate ring $\mathcal{O}(X)$ contains an everywhere
dense `K`-subspace of countable dimension (`Module.rank K W ≤ Cardinal.aleph0`). -/
theorem exists_dense_countable_rank_coordinateRing (X : AffineIndVariety K) :
    ∃ W : Submodule K X.CoordinateRing,
      Dense (W : Set X.CoordinateRing) ∧ Module.rank K W ≤ Cardinal.aleph0 :=
  (exists_countable_isLocalBasis_iff_exists_dense_countable_rank X).mp
    (exists_countable_isLocalBasis X)

/-- Joint intended-domain non-vacuity witness for Theorems 1 and 2: over any algebraically
closed field `K`, $\mathbb{A}^{\infty}_K$ is a strict affine ind-variety whose coordinate algebra
is non-Noetherian, has no countable set of `K`-algebra generators, and possesses a countable
local basis. -/
theorem affineSpaceInf_witness [IsAlgClosed K] :
    (affineSpaceInf K).IsStrict ∧
      ¬ IsNoetherianRing (affineSpaceInf K).CoordinateRing ∧
      (∀ S : Set (affineSpaceInf K).CoordinateRing, S.Countable → Algebra.adjoin K S ≠ ⊤) ∧
      (∃ B : Set (affineSpaceInf K).CoordinateRing,
        B.Countable ∧ (affineSpaceInf K).IsLocalBasis B) :=
  let hstrict : (affineSpaceInf K).IsStrict := isStrict_affineSpaceInf K
  ⟨hstrict, not_isNoetherianRing_of_isStrict hstrict,
    fun _ hS ↦ not_countable_algebra_generators_of_isStrict hstrict hS,
    exists_countable_isLocalBasis (affineSpaceInf K)⟩

/-- Intended-domain witness for the dense countable-dimension subspace formulation of Theorem 2
on $\mathbb{A}^{\infty}_K$. -/
theorem affineSpaceInf_dense_subspace_witness :
    ∃ W : Submodule K (affineSpaceInf K).CoordinateRing,
      Dense (W : Set (affineSpaceInf K).CoordinateRing) ∧ Module.rank K W ≤ Cardinal.aleph0 :=
  exists_dense_countable_rank_coordinateRing (affineSpaceInf K)

/-- Concrete characteristic-zero algebraically closed witness for Theorems 1 and 2 instantiated
at $\overline{\mathbb{Q}} = \mathrm{AlgebraicClosure}\,\mathbb{Q}$. -/
theorem affineSpaceInf_algebraicClosure_rat_witness :
    CharZero (AlgebraicClosure ℚ) ∧
      (affineSpaceInf (AlgebraicClosure ℚ)).IsStrict ∧
      ¬ IsNoetherianRing (affineSpaceInf (AlgebraicClosure ℚ)).CoordinateRing ∧
      (∀ S : Set (affineSpaceInf (AlgebraicClosure ℚ)).CoordinateRing,
        S.Countable → Algebra.adjoin (AlgebraicClosure ℚ) S ≠ ⊤) ∧
      (∃ B : Set (affineSpaceInf (AlgebraicClosure ℚ)).CoordinateRing,
        B.Countable ∧ (affineSpaceInf (AlgebraicClosure ℚ)).IsLocalBasis B) :=
  ⟨inferInstance, affineSpaceInf_witness (K := AlgebraicClosure ℚ)⟩

end Proposition2AndTheorem2

end Papers.arxiv_2507_22408
