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

public import Papers.arxiv_2507_22408.Basic

/-!
# Cardinality of the Set of Generators of an Affine Ind-Algebra (Section 2)

This file formalizes Section 2 of `arXiv:2507.22408v3`:

- **Lemma 1**: If $\varphi : X \to Y$ is a closed immersion of affine varieties
  over $\mathbb{K}$ and $p \in Y \setminus \varphi(X)$ is a closed point, then
  $\varphi^*(\mathfrak{m}_p) = \mathcal{O}(X)$.
- **Multi-point evaluation & product of maximal ideals**: For distinct closed points
  $p_1, \dots, p_n \in V$, evaluation $\mathcal{O}(V) \to \mathbb{K}^n$ is surjective with
  kernel $\prod_{i=1}^n \mathfrak{m}_{p_i}$, and under a closed immersion $X_k \hookrightarrow
  X_{k+1}$ with $p_{k+1} \in X_{k+1} \setminus X_k$, restriction maps
  $\prod_{i=1}^{k+1} \mathfrak{m}_{p_i}$ surjectively onto $\prod_{i=1}^k \mathfrak{m}_{p_i}$.
- **Proposition 1**: An affine ind-variety $X$ over $\mathbb{K}$ is strict if
  and only if there exists a surjective $\mathbb{K}$-algebra homomorphism
  $\mathcal{O}(X) \twoheadrightarrow \mathbb{K}^{\infty}$.
- **Theorem 1**: If $X$ is a strict affine ind-variety over $\mathbb{K}$,
  then $\mathcal{O}(X)$ is non-Noetherian and does not have a countable set of generators over
  $\mathbb{K}$.

## Main declarations

- `Papers.arxiv_2507_22408.idealMap_maxIdealOfClosedPoint_eq_top`: Lemma 1.
- `Papers.arxiv_2507_22408.image_maxIdealOfClosedPoint_eq_univ`: set-image form of Lemma 1.
- `Papers.arxiv_2507_22408.isStrict_iff_exists_surjective_kInfty`: Proposition 1.
- `Papers.arxiv_2507_22408.isStrict_iff_exists_continuous_surjective_kInfty`: continuous
  `K`-algebra homomorphism form of Proposition 1.
- `Papers.arxiv_2507_22408.isStrict_iff_exists_surjective_ringHom_kInfty`: ring-homomorphism
  form of Proposition 1.
- `Papers.arxiv_2507_22408.exists_continuous_surjective_kInfty_of_isStrict`: continuous
  surjective homomorphism $\mathcal{O}(X) \twoheadrightarrow \mathbb{K}^{\infty}$ for strict `X`.
- `Papers.arxiv_2507_22408.not_isNoetherianRing_and_not_countable_algebra_generators_of_isStrict`:
  Theorem 1.
- `Papers.arxiv_2507_22408.not_isNoetherianRing_of_isStrict`: first conclusion of Theorem 1.
- `Papers.arxiv_2507_22408.not_countable_algebra_generators_of_isStrict`: second conclusion of
  Theorem 1.

## Source correspondence

- Lemma 1 (`main.tex`, lines 162-168).
- Proposition 1 (`main.tex`, lines 174-219).
- Theorem 1 (`main.tex`, lines 223-229).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2507_22408

open scoped Papers.arxiv_2507_22408

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

section Lemma1

variable {K : Type u} [Field K] [IsAlgClosed K]

private lemma closedPoint_inj_of_evalClosedPoint {V : AffineVariety K}
    {p q : closedPoints V.carrier}
    (hev : ∀ f : V.coordinateRing, evalClosedPoint V p f = evalClosedPoint V q f) :
    p = q := by
  have h1 : pointOfClosedPoint V.struct p.1 (closedPoint_isClosed p) ≫ V.carrier.isoSpec.hom =
      pointOfClosedPoint V.struct q.1 (closedPoint_isClosed q) ≫ V.carrier.isoSpec.hom := by
    apply (ΓSpec.adjunction.homEquiv (Spec ↧K) (Opposite.op Γ(V.carrier, ⊤))).symm.injective
    apply Quiver.Hom.unop_inj
    rw [Adjunction.homEquiv_symm_apply, Adjunction.homEquiv_symm_apply]
    ext f
    change ((Scheme.ΓSpecIso Γ(V.carrier, ⊤)).inv ≫
        (pointOfClosedPoint V.struct p.1 (closedPoint_isClosed p) ≫
          V.carrier.isoSpec.hom).appTop) f =
      ((Scheme.ΓSpecIso Γ(V.carrier, ⊤)).inv ≫
        (pointOfClosedPoint V.struct q.1 (closedPoint_isClosed q) ≫
          V.carrier.isoSpec.hom).appTop) f
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply]
    apply (Scheme.ΓSpecIso ↧K).commRingCatIsoToRingEquiv.injective
    exact hev _
  have hpt : pointOfClosedPoint V.struct p.1 (closedPoint_isClosed p) =
      pointOfClosedPoint V.struct q.1 (closedPoint_isClosed q) :=
    (cancel_mono V.carrier.isoSpec.hom).mp h1
  apply Subtype.ext
  rw [← pointOfClosedPoint_apply V.struct p.1 (closedPoint_isClosed p) (IsLocalRing.closedPoint _),
    ← pointOfClosedPoint_apply V.struct q.1 (closedPoint_isClosed q) (IsLocalRing.closedPoint _),
    hpt]

/-- Auxiliary existence of a regular function $g \in \mathcal{O}(Y)$ vanishing on $X$
($\varphi^*(g) = 0$) with $g(p) \neq 0$ for a closed point $p \in Y \setminus \varphi(X)$. -/
private lemma exists_vanishing_notMem_maxIdeal {X Y : AffineVariety K}
    (φ : AffineVarietyHom X Y) [IsClosedImmersion φ.toHom]
    {p : closedPoints Y.carrier} (hp : p.1 ∉ Set.range φ.toHom) :
    ∃ g : Y.coordinateRing, φ.pullbackAlgHom g = 0 ∧ g ∉ maxIdealOfClosedPoint Y p := by
  by_contra! hall
  have hker_le : RingHom.ker φ.pullbackAlgHom.toRingHom ≤ maxIdealOfClosedPoint Y p :=
    fun g hg ↦ hall g hg
  have hsurj : Function.Surjective φ.pullbackAlgHom :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine φ.toHom).2
  classical
  let evX : X.coordinateRing →ₐ[K] K :=
    { toFun := fun x ↦ evalClosedPoint Y p (Function.surjInv hsurj x)
      map_one' := by
        have hdiff : Function.surjInv hsurj 1 - 1 ∈ RingHom.ker φ.pullbackAlgHom.toRingHom := by
          rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
            Function.surjInv_eq hsurj, map_one, sub_self]
        have hmem := hker_le hdiff
        rw [mem_maxIdealOfClosedPoint_iff, map_sub, map_one, sub_eq_zero] at hmem
        exact hmem
      map_mul' := fun x y ↦ by
        have hdiff : Function.surjInv hsurj (x * y) -
            Function.surjInv hsurj x * Function.surjInv hsurj y ∈
              RingHom.ker φ.pullbackAlgHom.toRingHom := by
          rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_mul,
            Function.surjInv_eq hsurj, Function.surjInv_eq hsurj,
            Function.surjInv_eq hsurj, sub_self]
        have hmem := hker_le hdiff
        rw [mem_maxIdealOfClosedPoint_iff, map_sub, map_mul, sub_eq_zero] at hmem
        exact hmem
      map_zero' := by
        have hdiff : Function.surjInv hsurj 0 ∈ RingHom.ker φ.pullbackAlgHom.toRingHom := by
          rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            Function.surjInv_eq hsurj]
        have hmem := hker_le hdiff
        rw [mem_maxIdealOfClosedPoint_iff] at hmem
        exact hmem
      map_add' := fun x y ↦ by
        have hdiff : Function.surjInv hsurj (x + y) -
            (Function.surjInv hsurj x + Function.surjInv hsurj y) ∈
              RingHom.ker φ.pullbackAlgHom.toRingHom := by
          rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub, map_add,
            Function.surjInv_eq hsurj, Function.surjInv_eq hsurj,
            Function.surjInv_eq hsurj, sub_self]
        have hmem := hker_le hdiff
        rw [mem_maxIdealOfClosedPoint_iff, map_sub, map_add, sub_eq_zero] at hmem
        exact hmem
      commutes' := fun c ↦ by
        have hdiff : Function.surjInv hsurj (algebraMap K X.coordinateRing c) -
            algebraMap K Y.coordinateRing c ∈ RingHom.ker φ.pullbackAlgHom.toRingHom := by
          rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
            Function.surjInv_eq hsurj, AlgHom.commutes, sub_self]
        have hmem := hker_le hdiff
        rw [mem_maxIdealOfClosedPoint_iff, map_sub, AlgHom.commutes, sub_eq_zero] at hmem
        exact hmem }
  have hevX_comp : ∀ f : Y.coordinateRing, evX (φ.pullbackAlgHom f) = evalClosedPoint Y p f := by
    intro f
    have hdiff : Function.surjInv hsurj (φ.pullbackAlgHom f) - f ∈
        RingHom.ker φ.pullbackAlgHom.toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_sub,
        Function.surjInv_eq hsurj, sub_self]
    have hmem := hker_le hdiff
    rw [mem_maxIdealOfClosedPoint_iff, map_sub, sub_eq_zero] at hmem
    exact hmem
  let pX : closedPoints X.carrier := mkClosedPoint X evX
  have hmap_eq : mapClosedPoint φ pX = p := by
    refine closedPoint_inj_of_evalClosedPoint fun f ↦ ?_
    rw [evalClosedPoint_mapClosedPoint, evalClosedPoint_mkClosedPoint, hevX_comp]
  apply hp
  refine ⟨pX.1, ?_⟩
  rw [← mapClosedPoint_val, hmap_eq]

/-- **Lemma 1**: Let $\varphi : X \to Y$ be a closed immersion of affine
varieties over $\mathbb{K}$ and $p \in Y \setminus \varphi(X)$ a closed point. Then
$\varphi^*(\mathfrak{m}_p) = \mathcal{O}(X)$. -/
theorem idealMap_maxIdealOfClosedPoint_eq_top {X Y : AffineVariety K}
    (φ : AffineVarietyHom X Y) [IsClosedImmersion φ.toHom]
    {p : closedPoints Y.carrier} (hp : p.1 ∉ Set.range φ.toHom) :
    Ideal.map φ.pullbackAlgHom.toRingHom (maxIdealOfClosedPoint Y p) = ⊤ := by
  obtain ⟨g, hg_ker, hg_notmem⟩ := exists_vanishing_notMem_maxIdeal φ hp
  have hg_ne : evalClosedPoint Y p g ≠ 0 := by
    rwa [mem_maxIdealOfClosedPoint_iff] at hg_notmem
  have hsurj : Function.Surjective φ.pullbackAlgHom :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine φ.toHom).2
  rw [Ideal.eq_top_iff_one]
  obtain ⟨f, hf⟩ := hsurj 1
  let c : K := evalClosedPoint Y p f / evalClosedPoint Y p g
  let f' : Y.coordinateRing := f - c • g
  have hf'_mem : f' ∈ maxIdealOfClosedPoint Y p := by
    rw [mem_maxIdealOfClosedPoint_iff]
    simp only [f', map_sub, map_smul, smul_eq_mul, c]
    rw [div_mul_cancel₀ _ hg_ne, sub_self]
  have hf'_map : φ.pullbackAlgHom f' = 1 := by
    simp only [f', map_sub, map_smul, hg_ker, smul_zero, sub_zero, hf]
  rw [← hf'_map]
  exact Ideal.mem_map_of_mem _ hf'_mem

/-- Set-image form of **Lemma 1**: for a closed immersion
$\varphi : X \to Y$ and a closed point $p \in Y \setminus \varphi(X)$, the image of
$\mathfrak{m}_p$ under $\varphi^*$ is all of $\mathcal{O}(X)$. -/
theorem image_maxIdealOfClosedPoint_eq_univ {X Y : AffineVariety K}
    (φ : AffineVarietyHom X Y) [IsClosedImmersion φ.toHom]
    {p : closedPoints Y.carrier} (hp : p.1 ∉ Set.range φ.toHom) :
    φ.pullbackAlgHom '' (maxIdealOfClosedPoint Y p : Set Y.coordinateRing) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ ?_
  have hx : x ∈ Ideal.map φ.pullbackAlgHom.toRingHom (maxIdealOfClosedPoint Y p) := by
    rw [idealMap_maxIdealOfClosedPoint_eq_top φ hp]
    trivial
  exact (Ideal.mem_map_iff_of_surjective φ.pullbackAlgHom.toRingHom
    φ.surjective_pullbackAlgHom_of_isClosedImmersion).mp hx

end Lemma1

/-! ### Multi-Point Evaluation and Products of Maximal Ideals -/

section MultiPoint

variable {K : Type u} [Field K] [IsAlgClosed K]

/-- Multi-point evaluation $\mathcal{O}(V) \toₐ[K] (\mathrm{Fin}\,n \to K)$ at `n` closed points
of an affine variety `V`. -/
noncomputable def multiEval (V : AffineVariety K) {n : ℕ} (p : Fin n → closedPoints V.carrier) :
    V.coordinateRing →ₐ[K] (Fin n → K) where
  toFun f i := evalClosedPoint V (p i) f
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  commutes' c := funext fun i ↦ (evalClosedPoint V (p i)).commutes c

private lemma maxIdealOfClosedPoint_ne_of_ne (V : AffineVariety K)
    {p q : closedPoints V.carrier} (hpq : p ≠ q) :
    maxIdealOfClosedPoint V p ≠ maxIdealOfClosedPoint V q := by
  intro hM
  have hev : ∀ f : V.coordinateRing, evalClosedPoint V p f = evalClosedPoint V q f := by
    intro f
    have hmem : f - algebraMap K V.coordinateRing (evalClosedPoint V p f) ∈
        maxIdealOfClosedPoint V p := by
      rw [mem_maxIdealOfClosedPoint_iff, map_sub, AlgHom.commutes]
      exact sub_self _
    rw [hM, mem_maxIdealOfClosedPoint_iff, map_sub, AlgHom.commutes, sub_eq_zero] at hmem
    exact hmem.symm
  exact hpq (closedPoint_inj_of_evalClosedPoint hev)

private lemma isCoprime_of_isMaximal_ne {R : Type*} [CommRing R] {I J : Ideal R}
    (hI : I.IsMaximal) (hJ : J.IsMaximal) (hne : I ≠ J) : IsCoprime I J := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra htop
  exact hne ((hI.eq_of_le htop le_sup_left).trans (hJ.eq_of_le htop le_sup_right).symm)

private lemma ideal_mul_eq_inf_of_isCoprime {R : Type*} [CommRing R] {I J : Ideal R}
    (hcop : IsCoprime I J) : I * J = I ⊓ J := by
  apply le_antisymm Ideal.mul_le_inf
  intro x ⟨hxI, hxJ⟩
  have h1 : (1 : R) ∈ I + J := by
    rw [Ideal.isCoprime_iff_add.mp hcop, Ideal.one_eq_top]
    trivial
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  have h1' : x = a * x + x * b := by
    calc x = x * 1 := (mul_one x).symm
      _ = x * (a + b) := by rw [hab]
      _ = a * x + x * b := by ring
  rw [h1']
  exact Ideal.add_mem _ (Ideal.mul_mem_mul ha hxJ) (Ideal.mul_mem_mul hxI hb)

private lemma finset_prod_eq_inf_of_pairwise_isCoprime {R ι : Type*} [CommRing R]
    (s : Finset ι) (M : ι → Ideal R)
    (h : (s : Set ι).Pairwise fun i j ↦ IsCoprime (M i) (M j)) :
    ∏ i ∈ s, M i = s.inf M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : (s : Set ι).Pairwise fun i j ↦ IsCoprime (M i) (M j) :=
      h.mono (Finset.coe_subset.mpr (Finset.subset_insert a s))
    rw [Finset.prod_insert ha, Finset.inf_insert, ih hs]
    have hcop : IsCoprime (M a) (∏ i ∈ s, M i) :=
      IsCoprime.prod_right fun i hi ↦
        h (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
          (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (ne_of_mem_of_not_mem hi ha).symm
    rw [ih hs] at hcop
    exact ideal_mul_eq_inf_of_isCoprime hcop

private lemma mem_finset_inf_iff {R ι : Type*} [CommRing R]
    (s : Finset ι) (M : ι → Ideal R) (f : R) :
    f ∈ s.inf M ↔ ∀ i ∈ s, f ∈ M i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.inf_insert, Ideal.mem_inf, Finset.forall_mem_insert, ih]

private lemma ideal_map_finset_prod {R S ι : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : Finset ι) (I : ι → Ideal R) :
    Ideal.map f (∏ i ∈ s, I i) = ∏ i ∈ s, Ideal.map f (I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Ideal.map_top]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Ideal.map_mul, ih, Finset.prod_insert ha]

/-- Multi-point evaluation at `n` distinct closed points of an affine variety is surjective
(via Lagrange interpolation from pairwise comaximal maximal ideals). -/
lemma multiEval_surjective (V : AffineVariety K) {n : ℕ} {p : Fin n → closedPoints V.carrier}
    (hinj : Function.Injective p) : Function.Surjective (multiEval V p) := by
  classical
  have hlagrange : ∀ i : Fin n, ∃ e : V.coordinateRing,
      evalClosedPoint V (p i) e = 1 ∧ ∀ j : Fin n, j ≠ i → evalClosedPoint V (p j) e = 0 := by
    intro i
    let M : Fin n → Ideal V.coordinateRing := fun j ↦ maxIdealOfClosedPoint V (p j)
    have hcop : IsCoprime (M i) (∏ j ∈ Finset.univ.erase i, M j) := by
      refine IsCoprime.prod_right fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hne : M i ≠ M j := maxIdealOfClosedPoint_ne_of_ne V (fun h ↦ hji (hinj h.symm))
      exact isCoprime_of_isMaximal_ne inferInstance inferInstance hne
    have h1 : (1 : V.coordinateRing) ∈ M i + ∏ j ∈ Finset.univ.erase i, M j := by
      rw [Ideal.isCoprime_iff_add.mp hcop, Ideal.one_eq_top]
      trivial
    obtain ⟨a, ha, e, he, hae⟩ := Submodule.mem_sup.mp h1
    refine ⟨e, ?_, fun j hji ↦ ?_⟩
    · have ha0 : evalClosedPoint V (p i) a = 0 := by
        dsimp [M] at ha
        rwa [mem_maxIdealOfClosedPoint_iff] at ha
      have hsum := congrArg (evalClosedPoint V (p i)) hae
      rw [map_add, ha0, zero_add, map_one] at hsum
      exact hsum
    · have hle : (∏ l ∈ Finset.univ.erase i, M l) ≤ M j :=
        Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩))
      have hej : e ∈ M j := hle he
      dsimp [M] at hej
      rwa [mem_maxIdealOfClosedPoint_iff] at hej
  choose e he1 he0 using hlagrange
  intro v
  refine ⟨∑ i : Fin n, v i • e i, funext fun j ↦ ?_⟩
  simp only [multiEval, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single j]
  · rw [he1 j, mul_one]
  · intro i _ hij
    rw [he0 i j hij.symm, mul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- The kernel of multi-point evaluation at distinct closed points equals the product ideal
$\prod_{i : \mathrm{Fin}\,n} \mathfrak{m}_{p_i}$. -/
lemma ker_multiEval_eq_prod (V : AffineVariety K) {n : ℕ} {p : Fin n → closedPoints V.carrier}
    (hinj : Function.Injective p) :
    RingHom.ker (multiEval V p).toRingHom =
      ∏ i : Fin n, maxIdealOfClosedPoint V (p i) := by
  classical
  let M : Fin n → Ideal V.coordinateRing := fun i ↦ maxIdealOfClosedPoint V (p i)
  have hpairwise : ((Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      fun i j ↦ IsCoprime (M i) (M j) := by
    intro i _ j _ hij
    have hne : M i ≠ M j := maxIdealOfClosedPoint_ne_of_ne V (fun h ↦ hij (hinj h))
    exact isCoprime_of_isMaximal_ne inferInstance inferInstance hne
  have hprod_inf : (∏ i : Fin n, M i) = Finset.univ.inf M :=
    finset_prod_eq_inf_of_pairwise_isCoprime Finset.univ M hpairwise
  rw [hprod_inf]
  ext f
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, funext_iff]
  simp only [Pi.zero_apply, mem_finset_inf_iff, Finset.mem_univ, forall_true_left, M,
    mem_maxIdealOfClosedPoint_iff]
  rfl

/-- Under a closed immersion $\varphi : W \hookrightarrow V$ and a closed point
$q \in V \setminus \varphi(W)$, pullback maps $\prod_{i=0}^k \mathfrak{m}_{p'_i}$ surjectively
onto $\prod_{i=0}^{k-1} \mathfrak{m}_{p_i}$. -/
lemma idealMap_prod_maxIdeal_snoc {W V : AffineVariety K}
    (φ : AffineVarietyHom W V) (hφ : IsClosedImmersion φ.toHom)
    {k : ℕ} (p : Fin k → closedPoints W.carrier)
    {q : closedPoints V.carrier} (hq : q.1 ∉ Set.range φ.toHom) :
    Ideal.map φ.pullbackAlgHom.toRingHom
      (∏ i : Fin (k + 1), maxIdealOfClosedPoint V
        ((Fin.snoc (fun j ↦ mapClosedPoint φ (p j)) q :
          Fin (k + 1) → closedPoints V.carrier) i)) =
      ∏ j : Fin k, maxIdealOfClosedPoint W (p j) := by
  rw [Fin.prod_univ_castSucc, Fin.snoc_last, Ideal.map_mul,
    idealMap_maxIdealOfClosedPoint_eq_top φ hq, Ideal.mul_top, ideal_map_finset_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Fin.snoc_castSucc]
  have hsurj : Function.Surjective φ.pullbackAlgHom.toRingHom :=
    (IsClosedImmersion.isAffine_surjective_of_isAffine φ.toHom).2
  have hcomap : maxIdealOfClosedPoint V (mapClosedPoint φ (p j)) =
      Ideal.comap φ.pullbackAlgHom.toRingHom (maxIdealOfClosedPoint W (p j)) := by
    ext f
    simp only [mem_maxIdealOfClosedPoint_iff, Ideal.mem_comap, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, evalClosedPoint_mapClosedPoint]
  rw [hcomap]
  exact Ideal.map_comap_of_surjective φ.pullbackAlgHom.toRingHom hsurj _

end MultiPoint

/-! ### Restriction to Cofinal Subsequences -/

section Subseq

variable {K : Type u} [Field K]

/-- Subsequence projective system of coordinate rings $\mathcal{O}(X_{m_n})$ along a monotone
index sequence `idx : ℕ → ℕ`. -/
noncomputable def subseqCoordSystem (X : AffineIndVariety K)
    {idx : ℕ → ℕ} (hmono : ∀ n, idx n ≤ idx (n + 1)) : ProjSystem.{u, u} K where
  obj n := (X.level (idx n)).coordinateRing
  map n := (X.transition (hmono n)).pullbackAlgHom

/-- Canonical restriction homomorphism $\mathcal{O}(X) \toₐ[K] \varprojlim_n \mathcal{O}(X_{m_n})$
onto a strictly increasing cofinal subsequence `idx : ℕ → ℕ` (`n ≤ idx n`). -/
noncomputable def restrictToSubseq (X : AffineIndVariety K)
    {idx : ℕ → ℕ} (hmono : ∀ n, idx n ≤ idx (n + 1)) :
    X.CoordinateRing →ₐ[K] ProjLimit (subseqCoordSystem X hmono) where
  toFun x :=
    { val := fun n ↦ x.val (idx n)
      compatible := fun n ↦ by
        dsimp [subseqCoordSystem]
        exact X.pullback_val_transition x (hmono n) }
  map_one' := by ext n; simp [subseqCoordSystem]; rfl
  map_mul' _ _ := by ext n; simp [subseqCoordSystem]; rfl
  map_zero' := by ext n; simp [subseqCoordSystem]; rfl
  map_add' _ _ := by ext n; simp [subseqCoordSystem]; rfl
  commutes' _ := by ext n; simp [subseqCoordSystem]; rfl

lemma restrictToSubseq_surjective (X : AffineIndVariety K)
    {idx : ℕ → ℕ} (hstrict : ∀ n, idx n < idx (n + 1)) :
    Function.Surjective (restrictToSubseq X (fun n ↦ le_of_lt (hstrict n))) := by
  have hmono : ∀ n, idx n ≤ idx (n + 1) := fun n ↦ le_of_lt (hstrict n)
  have hidx_le : ∀ {a b : ℕ}, a ≤ b → idx a ≤ idx b := by
    intro a b hab
    induction b with
    | zero =>
      obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
      exact le_refl _
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_refl _
      · exact le_trans (ih (Nat.lt_succ_iff.mp hlt)) (hmono b)
  have hid_ge : ∀ n, n ≤ idx n := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hstrict n))
  intro y
  let y' : ∀ n, (X.level (idx n)).coordinateRing := fun n ↦ y.val n
  have hy'_compat : ∀ n, (X.transition (hmono n)).pullbackAlgHom (y' (n + 1)) = y' n :=
    fun n ↦ y.compatible n
  have hcompat_y : ∀ {a b : ℕ} (hab : a ≤ b),
      (X.transition (hidx_le hab)).pullbackAlgHom (y' b) = y' a := by
    intro a b hab
    induction b with
    | zero =>
      obtain rfl : a = 0 := Nat.eq_zero_of_le_zero hab
      rw [X.transition_self]
      rfl
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · rw [X.transition_self]
        rfl
      · have hab' : a ≤ b := Nat.lt_succ_iff.mp hlt
        rw [← ih hab', ← hy'_compat b, ← AlgHom.comp_apply,
          ← AffineVarietyHom.pullbackAlgHom_comp, X.transition_comp]
  refine ⟨⟨fun m ↦ (X.transition (hid_ge m)).pullbackAlgHom (y' m), fun m ↦ ?_⟩, ?_⟩
  · have htr1 : (X.step m).pullbackAlgHom
        ((X.transition (hid_ge (m + 1))).pullbackAlgHom (y' (m + 1))) =
        (X.transition (le_trans (Nat.le_succ m) (hid_ge (m + 1)))).pullbackAlgHom
          (y' (m + 1)) := by
      rw [← AlgHom.comp_apply, ← AffineVarietyHom.pullbackAlgHom_comp]
      have h1 : X.transition (Nat.le_succ m) = X.step m := by
        rw [X.transition_succ_right (le_refl m), X.transition_self, AffineVarietyHom.id_comp]
      have hc := X.transition_comp (Nat.le_succ m) (hid_ge (m + 1))
      rw [h1] at hc
      rw [hc]
    have htr2 : (X.transition (hid_ge m)).pullbackAlgHom
        ((X.transition (hmono m)).pullbackAlgHom (y' (m + 1))) =
        (X.transition (le_trans (hid_ge m) (hmono m))).pullbackAlgHom (y' (m + 1)) := by
      rw [← AlgHom.comp_apply, ← AffineVarietyHom.pullbackAlgHom_comp, X.transition_comp]
    rw [AffineIndVariety.coordProjSystem_map, htr1, ← hy'_compat m, htr2]
  · apply ProjLimit.ext
    ext n
    have hle : n ≤ idx n := hid_ge n
    have htr : (X.transition (hidx_le hle)).pullbackAlgHom (y' (idx n)) = y' n :=
      hcompat_y hle
    change (X.transition (hid_ge (idx n))).pullbackAlgHom (y' (idx n)) = y' n
    rw [← htr]

/-- Restriction to a monotone subsequence is continuous for the inverse-limit topologies. -/
lemma continuous_restrictToSubseq (X : AffineIndVariety K)
    {idx : ℕ → ℕ} (hmono : ∀ n, idx n ≤ idx (n + 1)) :
    Continuous (restrictToSubseq X hmono) := by
  let _ : ∀ n, TopologicalSpace ((subseqCoordSystem X hmono).obj n) := fun _ ↦ ⊥
  rw [continuous_induced_rng]
  refine continuous_pi fun n ↦ ?_
  exact ProjLimit.continuous_proj (idx n)

end Subseq

/-! ### Proposition 1 and Theorem 1 -/

section MainSection2

variable {K : Type u} [Field K] [IsAlgClosed K]

omit [IsAlgClosed K] in
private lemma continuous_finProdLimitAlgEquiv :
    let _ : TopologicalSpace K := ⊥
    Continuous (finProdLimitAlgEquiv K) := by
  let _ : TopologicalSpace K := ⊥
  refine continuous_pi fun n ↦ ?_
  let _ : TopologicalSpace ((finProdProjSystem K).obj (n + 1)) := ⊥
  have _ : DiscreteTopology ((finProdProjSystem K).obj (n + 1)) := ⟨rfl⟩
  have h1 : Continuous (ProjLimit.proj (finProdProjSystem K) (n + 1)) :=
    ProjLimit.continuous_proj (n + 1)
  have h2 : Continuous (fun v : (finProdProjSystem K).obj (n + 1) ↦
      v ⟨n, Nat.lt_succ_self n⟩) :=
    continuous_of_discreteTopology
  exact (h2.comp h1 : Continuous fun x : ProjLimit (finProdProjSystem K) ↦
    x.val (n + 1) ⟨n, Nat.lt_succ_self n⟩)

private lemma exists_surjective_kInfty_of_isStrict (X : AffineIndVariety K)
    (hstrict : X.IsStrict) :
    let _ : TopologicalSpace K := ⊥
    ∃ ψ : X.CoordinateRing →ₐ[K] (ℕ → K), Continuous ψ ∧ Function.Surjective ψ := by
  rw [X.isStrict_iff_not_eventually_iso] at hstrict
  push Not at hstrict
  choose stepIdx hstepIdx_ge hstepIdx_notIso using hstrict
  let idx : ℕ → ℕ := Nat.rec 0 (fun _ prev ↦ stepIdx prev + 1)
  have hidx_strict : ∀ n, idx n < idx (n + 1) := fun n ↦
    Nat.lt_succ_of_le (hstepIdx_ge (idx n))
  have hidx_mono : ∀ n, idx n ≤ idx (n + 1) := fun n ↦ le_of_lt (hidx_strict n)
  have htr_notIso : ∀ n, ¬ IsIso (X.transition (hidx_mono n)).toHom := by
    intro n hiso
    have hge : idx n ≤ stepIdx (idx n) := hstepIdx_ge (idx n)
    have heq : (X.transition (hidx_mono n)).toHom =
        (X.transition hge).toHom ≫ (X.step (stepIdx (idx n))).toHom := by
      have h1 : X.transition (Nat.le_succ (stepIdx (idx n))) = X.step (stepIdx (idx n)) := by
        rw [X.transition_succ_right (le_refl _), X.transition_self, AffineVarietyHom.id_comp]
      have hc := congrArg AffineVarietyHom.toHom
        (X.transition_comp hge (Nat.le_succ (stepIdx (idx n))))
      rw [h1] at hc
      exact hc.symm
    rw [heq] at hiso
    have _ := hiso
    have _ := X.isClosedImmersion_step (stepIdx (idx n))
    apply hstepIdx_notIso (idx n)
    let f := (X.transition hge).toHom
    let g := (X.step (stepIdx (idx n))).toHom
    have hfg : (inv (f ≫ g) ≫ f) ≫ g = 𝟙 _ := by
      rw [Category.assoc, IsIso.inv_hom_id]
    have hgf : g ≫ (inv (f ≫ g) ≫ f) = 𝟙 _ :=
      (cancel_mono g).mp (by rw [Category.assoc, hfg, Category.comp_id, Category.id_comp])
    exact ⟨inv (f ≫ g) ≫ f, hgf, hfg⟩
  have hex_q : ∀ n, ∃ q : closedPoints (X.level (idx (n + 1))).carrier,
      q.1 ∉ Set.range (X.transition (hidx_mono n)).toHom := fun n ↦ by
    let _ : IsClosedImmersion (X.transition (hidx_mono n)).toHom :=
      X.isClosedImmersion_transition (hidx_mono n)
    exact exists_closedPoint_notMem_range_of_not_isIso
      (X.transition (hidx_mono n)) (htr_notIso n)
  choose q hq using hex_q
  let pts : ∀ n, Fin n → closedPoints (X.level (idx n)).carrier :=
    Nat.rec Fin.elim0 fun n prev ↦
      Fin.snoc (fun j ↦ mapClosedPoint (X.transition (hidx_mono n)) (prev j)) (q n)
  have hpts_inj : ∀ n, Function.Injective (pts n) := by
    intro n
    induction n with
    | zero => intro i; exact Fin.elim0 i
    | succ n ih =>
      intro i j hij
      have hemb := @Scheme.Hom.isClosedEmbedding _ _
        (X.transition (hidx_mono n)).toHom (X.isClosedImmersion_transition (hidx_mono n))
      change (Fin.snoc (fun l ↦ mapClosedPoint (X.transition (hidx_mono n)) (pts n l)) (q n) :
          Fin (n + 1) → closedPoints (X.level (idx (n + 1))).carrier) i =
        (Fin.snoc (fun l ↦ mapClosedPoint (X.transition (hidx_mono n)) (pts n l)) (q n) :
          Fin (n + 1) → closedPoints (X.level (idx (n + 1))).carrier) j at hij
      revert hij
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · intro _; rfl
      · intro hij
        exfalso
        apply hq n
        have hval := congrArg Subtype.val hij
        rw [Fin.snoc_last, Fin.snoc_castSucc, mapClosedPoint_val] at hval
        exact ⟨(pts n j').1, hval.symm⟩
      · intro hij
        exfalso
        apply hq n
        have hval := congrArg Subtype.val hij
        rw [Fin.snoc_castSucc, Fin.snoc_last, mapClosedPoint_val] at hval
        exact ⟨(pts n i').1, hval⟩
      · intro hij
        congr 1
        apply ih
        apply Subtype.ext
        apply hemb.injective
        have hval := congrArg Subtype.val hij
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, mapClosedPoint_val, mapClosedPoint_val] at hval
        exact hval
  let evHom : ProjSystemHom (subseqCoordSystem X hidx_mono) (finProdProjSystem K) :=
    { app := fun n ↦ multiEval (X.level (idx n)) (pts n)
      comm := fun n x ↦ funext fun j ↦ by
        let x' : (X.level (idx (n + 1))).coordinateRing := x
        change evalClosedPoint (X.level (idx (n + 1))) (pts (n + 1) j.castSucc) x' =
          evalClosedPoint (X.level (idx n)) (pts n j)
            ((X.transition (hidx_mono n)).pullbackAlgHom x')
        dsimp only [pts]
        rw [Fin.snoc_castSucc, evalClosedPoint_mapClosedPoint] }
  have hlevel_surj : ∀ n, Function.Surjective (evHom.app n) := fun n ↦
    multiEval_surjective (X.level (idx n)) (hpts_inj n)
  have hker_surj : ∀ n (y : (subseqCoordSystem X hidx_mono).obj n),
      evHom.app n y = 0 →
      ∃ x : (subseqCoordSystem X hidx_mono).obj (n + 1),
        evHom.app (n + 1) x = 0 ∧ (subseqCoordSystem X hidx_mono).map n x = y := by
    intro n y hy
    let y' : (X.level (idx n)).coordinateRing := y
    let f_tr : AffineVarietyHom (X.level (idx n)) (X.level (idx (n + 1))) :=
      X.transition (hidx_mono n)
    have _ : IsClosedImmersion f_tr.toHom := X.isClosedImmersion_transition (hidx_mono n)
    have hy_ker : y' ∈ RingHom.ker (multiEval (X.level (idx n)) (pts n)).toRingHom := by
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact hy
    have hid := idealMap_prod_maxIdeal_snoc f_tr
      (X.isClosedImmersion_transition (hidx_mono n)) (pts n) (hq n)
    rw [ker_multiEval_eq_prod (X.level (idx n)) (hpts_inj n), ← hid] at hy_ker
    have hsurj_fn : ∀ {W V : AffineVariety K} (ψ : AffineVarietyHom W V),
        IsClosedImmersion ψ.toHom → Function.Surjective ψ.pullbackAlgHom.toRingHom :=
      fun ψ _ ↦ (IsClosedImmersion.isAffine_surjective_of_isAffine ψ.toHom).2
    have hsurj_tr : Function.Surjective f_tr.pullbackAlgHom.toRingHom :=
      hsurj_fn f_tr (X.isClosedImmersion_transition (hidx_mono n))
    rw [Ideal.mem_map_iff_of_surjective _ hsurj_tr] at hy_ker
    obtain ⟨x, hx, hxy⟩ := hy_ker
    rw [← ker_multiEval_eq_prod (X.level (idx (n + 1))) (hpts_inj (n + 1)),
      RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hx
    exact ⟨x, hx, hxy⟩
  have hlim_surj : Function.Surjective evHom.limit :=
    ProjSystemHom.surjective_limit_of_ker_surjective evHom hlevel_surj hker_surj
  let _ : TopologicalSpace K := ⊥
  refine ⟨(finProdLimitAlgEquiv K).toAlgHom.comp
    (evHom.limit.comp (restrictToSubseq X hidx_mono)), ?_, ?_⟩
  · exact (continuous_finProdLimitAlgEquiv (K := K)).comp
      ((ProjSystemHom.continuous_limit evHom).comp (continuous_restrictToSubseq X hidx_mono))
  · exact (finProdLimitAlgEquiv K).surjective.comp
      (hlim_surj.comp (restrictToSubseq_surjective X hidx_strict))

/-- **Proposition 1**: An affine ind-variety $X$ over an algebraically closed
field $\mathbb{K}$ is strict if and only if there exists a surjective $\mathbb{K}$-algebra
homomorphism $\mathcal{O}(X) \twoheadrightarrow \mathbb{K}^{\infty}$. -/
theorem isStrict_iff_exists_surjective_kInfty (X : AffineIndVariety K) :
    X.IsStrict ↔ ∃ ψ : X.CoordinateRing →ₐ[K] (ℕ → K), Function.Surjective ψ := by
  constructor
  · intro hstrict
    obtain ⟨ψ, _, hψ⟩ := exists_surjective_kInfty_of_isStrict X hstrict
    exact ⟨ψ, hψ⟩
  · rintro ⟨ψ, hψ⟩ hnotstrict
    obtain ⟨V, ⟨e⟩⟩ := hnotstrict
    have hnoeth_V : IsNoetherianRing V.coordinateRing := V.isNoetherianRing_coordinateRing
    let equiv : X.CoordinateRing ≃ₐ[K] V.coordinateRing :=
      e.pullbackAlgEquiv.symm.trans (AffineIndVariety.coordinateRingOfAffineVarietyEquiv V)
    have hnoeth_X : IsNoetherianRing X.CoordinateRing :=
      isNoetherianRing_of_ringEquiv V.coordinateRing equiv.symm.toRingEquiv
    have hnoeth_kInf : IsNoetherianRing (ℕ → K) :=
      isNoetherianRing_of_surjective X.CoordinateRing (ℕ → K) ψ.toRingHom hψ
    exact not_isNoetherianRing_kInfty hnoeth_kInf

/-- Companion to Proposition 1: when $X$ is a strict affine ind-variety
over $\mathbb{K}$, there exists a surjective $\mathbb{K}$-algebra homomorphism
$\mathcal{O}(X) \twoheadrightarrow \mathbb{K}^{\infty}$ that is also continuous for the
inverse-limit topology on $\mathcal{O}(X)$ and the product of discrete topologies on
$\mathbb{K}^{\infty}$. -/
theorem exists_continuous_surjective_kInfty_of_isStrict (X : AffineIndVariety K)
    (hstrict : X.IsStrict) :
    let _ : TopologicalSpace K := ⊥
    ∃ ψ : X.CoordinateRing →ₐ[K] (ℕ → K), Continuous ψ ∧ Function.Surjective ψ :=
  exists_surjective_kInfty_of_isStrict X hstrict

/-- Continuous $\mathbb{K}$-algebra homomorphism form of **Proposition 1**:
an affine ind-variety $X$ over $\mathbb{K}$ is strict if and only if there exists a continuous
surjective $\mathbb{K}$-algebra homomorphism
$\mathcal{O}(X) \twoheadrightarrow \mathbb{K}^{\infty}$ for the inverse-limit topology on
$\mathcal{O}(X)$ and the product of discrete topologies on $\mathbb{K}^{\infty}$. -/
theorem isStrict_iff_exists_continuous_surjective_kInfty (X : AffineIndVariety K) :
    let _ : TopologicalSpace K := ⊥
    X.IsStrict ↔ ∃ ψ : X.CoordinateRing →ₐ[K] (ℕ → K), Continuous ψ ∧ Function.Surjective ψ :=
  ⟨exists_surjective_kInfty_of_isStrict X,
    fun ⟨ψ, _, hψ⟩ ↦ (isStrict_iff_exists_surjective_kInfty X).mpr ⟨ψ, hψ⟩⟩

/-- Ring-homomorphism form of **Proposition 1**: an affine ind-variety $X$ over
an algebraically closed field $\mathbb{K}$ is strict if and only if there exists a surjective
ring homomorphism $\mathcal{O}(X) \twoheadrightarrow \mathbb{K}^{\infty}$. -/
theorem isStrict_iff_exists_surjective_ringHom_kInfty (X : AffineIndVariety K) :
    X.IsStrict ↔ ∃ ψ : X.CoordinateRing →+* (ℕ → K), Function.Surjective ψ := by
  constructor
  · intro hstrict
    obtain ⟨ψ, hψ⟩ := (isStrict_iff_exists_surjective_kInfty X).mp hstrict
    exact ⟨ψ.toRingHom, hψ⟩
  · rintro ⟨ψ, hψ⟩ hnotstrict
    obtain ⟨V, ⟨e⟩⟩ := hnotstrict
    have hnoeth_V : IsNoetherianRing V.coordinateRing := V.isNoetherianRing_coordinateRing
    let equiv : X.CoordinateRing ≃ₐ[K] V.coordinateRing :=
      e.pullbackAlgEquiv.symm.trans (AffineIndVariety.coordinateRingOfAffineVarietyEquiv V)
    have hnoeth_X : IsNoetherianRing X.CoordinateRing :=
      isNoetherianRing_of_ringEquiv V.coordinateRing equiv.symm.toRingEquiv
    exact not_isNoetherianRing_kInfty
      (isNoetherianRing_of_surjective X.CoordinateRing (ℕ → K) ψ hψ)

/-- **Theorem 1 (`\label{notcount}`, part 1)**: The coordinate algebra $\mathcal{O}(X)$ of a
strict affine ind-variety over $\mathbb{K}$ is non-Noetherian. -/
theorem not_isNoetherianRing_of_isStrict {X : AffineIndVariety K} (hstrict : X.IsStrict) :
    ¬ IsNoetherianRing X.CoordinateRing := by
  obtain ⟨ψ, hψ⟩ := (isStrict_iff_exists_surjective_kInfty X).mp hstrict
  intro hnoeth
  exact not_isNoetherianRing_kInfty
    (isNoetherianRing_of_surjective X.CoordinateRing (ℕ → K) ψ.toRingHom hψ)

/-- **Theorem 1 (`\label{notcount}`, part 2)**: The coordinate algebra $\mathcal{O}(X)$ of a
strict affine ind-variety over $\mathbb{K}$ does not have a countable set of generators over
$\mathbb{K}$. -/
theorem not_countable_algebra_generators_of_isStrict {X : AffineIndVariety K}
    (hstrict : X.IsStrict) {S : Set X.CoordinateRing} (hS : S.Countable) :
    Algebra.adjoin K S ≠ ⊤ := by
  obtain ⟨ψ, hψ⟩ := (isStrict_iff_exists_surjective_kInfty X).mp hstrict
  intro htop
  have himg_count : (ψ '' S).Countable := hS.image ψ
  have himg_top : Algebra.adjoin K (ψ '' S) = ⊤ := by
    have hrange : ψ.range = ⊤ :=
      Subalgebra.ext fun x ↦ ⟨fun _ ↦ trivial, fun _ ↦ let ⟨a, ha⟩ := hψ x; ⟨a, ha⟩⟩
    rw [← AlgHom.map_adjoin, htop, Algebra.map_top, hrange]
  exact not_countable_algebra_generators_kInfty himg_count himg_top

/-- **Theorem 1**: If $X$ is a strict affine ind-variety over
$\mathbb{K}$, then $\mathcal{O}(X)$ is non-Noetherian and does not have a countable set of
generators over $\mathbb{K}$. -/
theorem not_isNoetherianRing_and_not_countable_algebra_generators_of_isStrict
    {X : AffineIndVariety K} (hstrict : X.IsStrict) :
    ¬ IsNoetherianRing X.CoordinateRing ∧
      ∀ S : Set X.CoordinateRing, S.Countable → Algebra.adjoin K S ≠ ⊤ :=
  ⟨not_isNoetherianRing_of_isStrict hstrict,
    fun _ hS ↦ not_countable_algebra_generators_of_isStrict hstrict hS⟩

end MainSection2

end Papers.arxiv_2507_22408
