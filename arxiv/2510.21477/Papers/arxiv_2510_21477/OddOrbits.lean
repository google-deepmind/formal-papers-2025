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

public import Papers.arxiv_2510_21477.JenkinsNakanoJordan

/-!
# Odd Nilpotent Orbits in $\mathfrak{gl}(m|n)$ and the Jenkins–Nakano Theorem

Formalization of Section 3.1 ("Matrix realization of odd nilpotent orbit representatives in
$\mathfrak{gl}(m|n)$", Jenkins–Nakano Theorem) of Junseo Ko, *Odd nilpotent element and
$\mathfrak{osp}(1|2)$-subalgebra in $\mathfrak{gl}(m|n)$*, `arXiv:2510.21477v2`.

## Main declarations

- `Papers.arxiv_2510_21477.odd_nilpotent_same_evenGL_orbit_iff_jordanDegreeType`: two odd
  nilpotent matrices in $\mathfrak{gl}(m|n)$ lie in the same $\mathrm{GL}_m \times
  \mathrm{GL}_n$-orbit iff they have the same graded Jordan degree type.
- `Papers.arxiv_2510_21477.JenkinsNakanoData.blockCode`,
  `Papers.arxiv_2510_21477.JenkinsNakanoData.IsCanonical`: canonical normal-form ordering on
  `JenkinsNakanoData m n` making the representative unique in each orbit.
- `Papers.arxiv_2510_21477.exists_canonical_jenkinsNakano_orbit`,
  `Papers.arxiv_2510_21477.exists_jenkinsNakano_orbit`,
  `Papers.arxiv_2510_21477.existsUnique_canonical_jenkinsNakano_orbit`: full Jenkins–Nakano
  orbit classification theorem (existence and canonical cross-section uniqueness).
- `Papers.arxiv_2510_21477.jenkinsNakano_same_orbit_iff`,
  `Papers.arxiv_2510_21477.jnJordanDegreeType_eq_iff`,
  `Papers.arxiv_2510_21477.jnJordanDegreeType_all_odd_iff`: orbit equivalence and
  characterization of all-odd Jordan chains via `JenkinsNakanoData.IsOddBlockType`.
- `Papers.arxiv_2510_21477.sl_one_one_not_orbit_representative`: counterexample showing that
  the semisimple subgroup $\mathrm{SL}_1(K) \times \mathrm{SL}_1(K)$ does not suffice to put
  every odd nilpotent matrix in $\mathfrak{gl}(1|1)$ into Jenkins–Nakano normal form.

## Source correspondence

- `main.tex` (Section 3.1, lines 346–393, Jenkins–Nakano Theorem).

## Formalization Notes

- Section 3.1 describes $G_{\bar{0}}$ as semisimple simply connected; for $\mathfrak{gl}(m|n)$,
  the even group realizing the Jenkins–Nakano orbit classification is the reductive group
  $\mathrm{GL}_m \times \mathrm{GL}_n$, and $\mathrm{SL}_1 \times \mathrm{SL}_1$ fails to
  conjugate `Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 2) 0 0` to any `jnMatrix K d` in
  $\mathfrak{gl}(1|1)$ (`sl_one_one_not_orbit_representative`).
-/

public section

namespace Papers.arxiv_2510_21477

open Superalgebra LieSuperalgebra Matrix
open scoped Finset

attribute [local instance 2000] Superalgebra.instDecompositionHomogeneousSubmodule
  Superalgebra.instGradedAlgebraHomogeneousSubmodule

section EvenGLOrbitClassification

private def glToLinearEquiv (K : Type*) [CommRing K] {k : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin k) K) : (Fin k → K) ≃ₗ[K] (Fin k → K) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' g.val) (Matrix.toLin' (g⁻¹ : GL (Fin k) K).val)
    (by rw [← Matrix.toLin'_mul, show g.val * (g⁻¹ : GL (Fin k) K).val = 1 from g.mul_inv,
      Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, show (g⁻¹ : GL (Fin k) K).val * g.val = 1 from g.inv_mul,
      Matrix.toLin'_one])

private def evenGLToEquiv (K : Type*) [CommRing K] {m n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K) :
    ((Fin m → K) × (Fin n → K)) ≃ₗ[K] ((Fin m → K) × (Fin n → K)) :=
  (glToLinearEquiv K g.1).prodCongr (glToLinearEquiv K g.2)

private lemma evenGLToEquiv_symm (K : Type*) [CommRing K] {m n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K) :
    (evenGLToEquiv K g).symm = evenGLToEquiv K g⁻¹ := rfl

private lemma evenGLToEquiv_isHomogeneous (K : Type*) [CommRing K] {m n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K) :
    TauCeti.LinearMap.IsHomogeneous (evenGLToEquiv K g).toLinearMap
      (prodGrading K (Fin m → K) (Fin n → K))
      (prodGrading K (Fin m → K) (Fin n → K)) 0 := by
  rw [TauCeti.LinearMap.isHomogeneous_def]
  intro i v hv
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [add_zero]; rw [mem_prodGrading_zero_iff] at hv ⊢
    change (glToLinearEquiv K g.2) v.2 = 0
    rw [hv, map_zero]
  · rw [add_zero]; rw [mem_prodGrading_one_iff] at hv ⊢
    change (glToLinearEquiv K g.1) v.1 = 0
    rw [hv, map_zero]

private lemma evenGLToEquiv_map_prodGrading (K : Type*) [CommRing K] {m n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K) (d : ZMod 2) :
    (prodGrading K (Fin m → K) (Fin n → K) d).map (evenGLToEquiv K g).toLinearMap =
      prodGrading K (Fin m → K) (Fin n → K) d := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap]
    intro v hv
    simpa [add_zero] using (evenGLToEquiv_isHomogeneous K g).map_mem hv
  · intro v hv
    refine ⟨(evenGLToEquiv K g).symm v, ?_, (evenGLToEquiv K g).apply_symm_apply v⟩
    rw [evenGLToEquiv_symm]
    simpa [add_zero] using (evenGLToEquiv_isHomogeneous K g⁻¹).map_mem hv

private lemma glMatrixEquivEnd_conjByEvenGL (K : Type*) [CommRing K] {m n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K)
    (x : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K) :
    glMatrixEquivEnd K (Fin m) (Fin n) (conjByEvenGL K (Fin m) (Fin n) g x) =
      (evenGLToEquiv K g).conj (glMatrixEquivEnd K (Fin m) (Fin n) x) := by
  let P : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K := Matrix.fromBlocks g.1.val 0 0 g.2.val
  let Q : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K :=
    Matrix.fromBlocks (g.1⁻¹ : GL (Fin m) K).val 0 0 (g.2⁻¹ : GL (Fin n) K).val
  have hPQ : P * Q = 1 := by
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.fromBlocks_one]
  have hPinv : P⁻¹ = Q := Matrix.inv_eq_right_inv hPQ
  have hPe : ∀ v : (Fin m → K) × (Fin n → K),
      (sumFunProdEquiv K (Fin m) (Fin n)).symm (P *ᵥ sumFunProdEquiv K (Fin m) (Fin n) v) =
        evenGLToEquiv K g v := fun ⟨u, w⟩ ↦ by
    ext a
    · simp [P, evenGLToEquiv, glToLinearEquiv, Matrix.fromBlocks_mulVec]
    · simp [P, evenGLToEquiv, glToLinearEquiv, Matrix.fromBlocks_mulVec]
  have hQe : ∀ v : (Fin m → K) × (Fin n → K),
      (sumFunProdEquiv K (Fin m) (Fin n)).symm (Q *ᵥ sumFunProdEquiv K (Fin m) (Fin n) v) =
        (evenGLToEquiv K g).symm v := fun ⟨u, w⟩ ↦ by
    ext a
    · simp [Q, evenGLToEquiv, glToLinearEquiv, Matrix.fromBlocks_mulVec]
    · simp [Q, evenGLToEquiv, glToLinearEquiv, Matrix.fromBlocks_mulVec]
  refine LinearMap.ext fun v ↦ ?_
  rw [conjByEvenGL_apply, glMatrixEquivEnd_apply_apply, LinearEquiv.conj_apply_apply,
    glMatrixEquivEnd_apply_apply]
  change (sumFunProdEquiv K (Fin m) (Fin n)).symm
    ((P * x * P⁻¹) *ᵥ sumFunProdEquiv K (Fin m) (Fin n) v) = _
  rw [hPinv, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← hPe, ← hQe, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

private lemma exists_evenGL_of_isHomogeneous_zero (K : Type*) [CommRing K] {m n : ℕ}
    (e : ((Fin m → K) × (Fin n → K)) ≃ₗ[K] ((Fin m → K) × (Fin n → K)))
    (he : TauCeti.LinearMap.IsHomogeneous e.toLinearMap
      (prodGrading K (Fin m → K) (Fin n → K))
      (prodGrading K (Fin m → K) (Fin n → K)) 0) :
    ∃ g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K,
      evenGLToEquiv K g = e := by
  have he0 : ∀ u : Fin m → K, (e (u, 0)).2 = 0 := fun u ↦ by
    have hmem : e (u, 0) ∈ prodGrading K (Fin m → K) (Fin n → K) 0 := by
      simpa using he.map_mem (show (u, (0 : Fin n → K)) ∈ prodGrading K (Fin m → K) (Fin n → K) 0
        by simp)
    exact (mem_prodGrading_zero_iff K _ _).mp hmem
  have he1 : ∀ v : Fin n → K, (e (0, v)).1 = 0 := fun v ↦ by
    have hmem : e (0, v) ∈ prodGrading K (Fin m → K) (Fin n → K) 1 := by
      simpa using he.map_mem (show ((0 : Fin m → K), v) ∈ prodGrading K (Fin m → K) (Fin n → K) 1
        by simp)
    exact (mem_prodGrading_one_iff K _ _).mp hmem
  have hs0 : ∀ u : Fin m → K, (e.symm (u, 0)).2 = 0 := fun u ↦ by
    set w := e.symm (u, 0)
    have hsplit : e (w.1, 0) + e (0, w.2) = (u, 0) := by
      rw [← map_add, show (w.1, (0 : Fin n → K)) + ((0 : Fin m → K), w.2) = w by ext <;> simp,
        e.apply_symm_apply]
    have h2 : (e (0, w.2)).2 = 0 := by
      have := congrArg Prod.snd hsplit; simpa [he0 w.1] using this
    have hzero : e (0, w.2) = 0 := Prod.ext (he1 w.2) h2
    have hw : ((0 : Fin m → K), w.2) = 0 := e.injective (by simpa using hzero)
    exact congrArg Prod.snd hw
  have hs1 : ∀ v : Fin n → K, (e.symm (0, v)).1 = 0 := fun v ↦ by
    set w := e.symm (0, v)
    have hsplit : e (w.1, 0) + e (0, w.2) = (0, v) := by
      rw [← map_add, show (w.1, (0 : Fin n → K)) + ((0 : Fin m → K), w.2) = w by ext <;> simp,
        e.apply_symm_apply]
    have h1 : (e (w.1, 0)).1 = 0 := by
      have := congrArg Prod.fst hsplit; simpa [he1 w.2] using this
    have hzero : e (w.1, 0) = 0 := Prod.ext h1 (he0 w.1)
    have hw : (w.1, (0 : Fin n → K)) = 0 := e.injective (by simpa using hzero)
    exact congrArg Prod.fst hw
  let e₁ : (Fin m → K) ≃ₗ[K] (Fin m → K) :=
    { toFun := fun u ↦ (e (u, 0)).1
      invFun := fun u ↦ (e.symm (u, 0)).1
      map_add' := fun u₁ u₂ ↦ by
        rw [show (u₁ + u₂, (0 : Fin n → K)) = (u₁, 0) + (u₂, 0) by ext <;> simp, map_add]; rfl
      map_smul' := fun c u ↦ by
        rw [show (c • u, (0 : Fin n → K)) = c • (u, 0) by ext <;> simp, map_smul]; rfl
      left_inv := fun u ↦ by
        dsimp only
        have h : ((e (u, 0)).1, (0 : Fin n → K)) = e (u, 0) := Prod.ext rfl (he0 u).symm
        rw [h, e.symm_apply_apply]
      right_inv := fun u ↦ by
        dsimp only
        have h : ((e.symm (u, 0)).1, (0 : Fin n → K)) = e.symm (u, 0) := Prod.ext rfl (hs0 u).symm
        rw [h, e.apply_symm_apply] }
  let e₂ : (Fin n → K) ≃ₗ[K] (Fin n → K) :=
    { toFun := fun v ↦ (e (0, v)).2
      invFun := fun v ↦ (e.symm (0, v)).2
      map_add' := fun v₁ v₂ ↦ by
        rw [show ((0 : Fin m → K), v₁ + v₂) = (0, v₁) + (0, v₂) by ext <;> simp, map_add]; rfl
      map_smul' := fun c v ↦ by
        rw [show ((0 : Fin m → K), c • v) = c • (0, v) by ext <;> simp, map_smul]; rfl
      left_inv := fun v ↦ by
        dsimp only
        have h : ((0 : Fin m → K), (e (0, v)).2) = e (0, v) := Prod.ext (he1 v).symm rfl
        rw [h, e.symm_apply_apply]
      right_inv := fun v ↦ by
        dsimp only
        have h : ((0 : Fin m → K), (e.symm (0, v)).2) = e.symm (0, v) := Prod.ext (hs1 v).symm rfl
        rw [h, e.apply_symm_apply] }
  let g₁ : Matrix.GeneralLinearGroup (Fin m) K :=
    ⟨LinearMap.toMatrix' e₁.toLinearMap, LinearMap.toMatrix' e₁.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, e₁.symm_trans_self]; simp,
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, e₁.self_trans_symm]; simp⟩
  let g₂ : Matrix.GeneralLinearGroup (Fin n) K :=
    ⟨LinearMap.toMatrix' e₂.toLinearMap, LinearMap.toMatrix' e₂.symm.toLinearMap,
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, e₂.symm_trans_self]; simp,
      by rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_coe, e₂.self_trans_symm]; simp⟩
  refine ⟨(g₁, g₂), LinearEquiv.ext fun ⟨u, v⟩ ↦ ?_⟩
  have hsplit : e (u, v) = e (u, 0) + e (0, v) := by
    rw [← map_add]; congr 1; ext <;> simp
  rw [hsplit]
  apply Prod.ext
  · change (Matrix.toLin' (LinearMap.toMatrix' e₁.toLinearMap)) u = (e (u, 0)).1 + (e (0, v)).1
    rw [Matrix.toLin'_toMatrix', he1 v, add_zero]; rfl
  · change (Matrix.toLin' (LinearMap.toMatrix' e₂.toLinearMap)) v = (e (u, 0)).2 + (e (0, v)).2
    rw [Matrix.toLin'_toMatrix', he0 u, zero_add]; rfl

private lemma equiv_of_map_val_eq {ι₁ ι₂ α : Type*} [Fintype ι₁] [Fintype ι₂]
    {f₁ : ι₁ → α} {f₂ : ι₂ → α} (h : Finset.univ.val.map f₁ = Finset.univ.val.map f₂) :
    ∃ σ : ι₁ ≃ ι₂, ∀ i, f₂ (σ i) = f₁ i := by
  classical
  have hcard : ∀ a : α, Fintype.card {i : ι₁ // f₁ i = a} = Fintype.card {j : ι₂ // f₂ j = a} := by
    intro a
    have hc := congrArg (Multiset.count a) h
    simp only [Multiset.count_map, ← Finset.filter_val, Finset.card_val,
      ← Fintype.card_subtype] at hc
    exact (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ eq_comm)).trans
      (hc.trans (Fintype.card_congr (Equiv.subtypeEquivRight fun _ ↦ eq_comm)))
  let φ : ∀ a : α, {i : ι₁ // f₁ i = a} ≃ {j : ι₂ // f₂ j = a} :=
    fun a ↦ Fintype.equivOfCardEq (hcard a)
  let σ : ι₁ ≃ ι₂ :=
    (Equiv.sigmaFiberEquiv f₁).symm.trans
      ((Equiv.sigmaCongrRight φ).trans (Equiv.sigmaFiberEquiv f₂))
  refine ⟨σ, fun i ↦ ?_⟩
  exact (φ (f₁ i) ⟨i, rfl⟩).2

/-- Two odd nilpotent matrices in $\mathfrak{gl}(m|n)$ lie in the same
$\mathrm{GL}_m \times \mathrm{GL}_n$-orbit if and only if their associated odd nilpotent
endomorphisms on $K^m \times K^n$ have the same graded Jordan degree type. -/
theorem odd_nilpotent_same_evenGL_orbit_iff_jordanDegreeType (K : Type*) [Field K] {m n : ℕ}
    {x y : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (hx_odd : x ∈ blockMatrixGrading K (Fin m) (Fin n) 1)
    (hy_odd : y ∈ blockMatrixGrading K (Fin m) (Fin n) 1)
    (hx_nil : IsNilpotent x) (hy_nil : IsNilpotent y) :
    (∃ g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K,
      conjByEvenGL K (Fin m) (Fin n) g x = y) ↔
      _root_.Module.End.jordanDegreeType (prodGrading K (Fin m → K) (Fin n → K))
        (glMatrixEquivEnd K (Fin m) (Fin n) x)
        (glMatrixEquivEnd_isHomogeneous_one K hx_odd)
        (glMatrixEquivEnd_isNilpotent K hx_nil) =
      _root_.Module.End.jordanDegreeType (prodGrading K (Fin m → K) (Fin n → K))
        (glMatrixEquivEnd K (Fin m) (Fin n) y)
        (glMatrixEquivEnd_isHomogeneous_one K hy_odd)
        (glMatrixEquivEnd_isNilpotent K hy_nil) := by
  let 𝒜 := prodGrading K (Fin m → K) (Fin n → K)
  let Tx := glMatrixEquivEnd K (Fin m) (Fin n) x
  let Ty := glMatrixEquivEnd K (Fin m) (Fin n) y
  have hx_hom := glMatrixEquivEnd_isHomogeneous_one K hx_odd
  have hy_hom := glMatrixEquivEnd_isHomogeneous_one K hy_odd
  have hx_nil' := glMatrixEquivEnd_isNilpotent K hx_nil
  have hy_nil' := glMatrixEquivEnd_isNilpotent K hy_nil
  constructor
  · rintro ⟨g, rfl⟩
    have hconj := glMatrixEquivEnd_conjByEvenGL K g x
    exact (_root_.Module.End.jordanDegreeType_eq_of_graded_equiv (evenGLToEquiv K g)
      (evenGLToEquiv_map_prodGrading K g) hx_hom hx_nil' hy_hom hy_nil' fun v ↦ by
        change evenGLToEquiv K g (Tx v) = Ty (evenGLToEquiv K g v)
        dsimp only [Ty]; rw [hconj, LinearEquiv.conj_apply_apply,
          LinearEquiv.symm_apply_apply]).symm
  · intro heq
    obtain ⟨ι₁, _, c₁, deg₁, hc₁⟩ :=
      _root_.Module.End.exists_homogeneous_jordanChainBasis (𝒜 := 𝒜) hx_hom hx_nil'
    obtain ⟨ι₂, _, c₂, deg₂, hc₂⟩ :=
      _root_.Module.End.exists_homogeneous_jordanChainBasis (𝒜 := 𝒜) hy_hom hy_nil'
    rw [c₁.jordanDegreeType_eq hc₁ hx_hom hx_nil',
      c₂.jordanDegreeType_eq hc₂ hy_hom hy_nil',
      _root_.Module.End.JordanChainBasis.degreeType_def,
      _root_.Module.End.JordanChainBasis.degreeType_def] at heq
    obtain ⟨σ, hσ⟩ := equiv_of_map_val_eq heq
    have hlen : ∀ i, c₂.len (σ i) = c₁.len i := fun i ↦ congrArg Prod.fst (hσ i)
    have hdeg : ∀ i, deg₂ (σ i) = deg₁ i := fun i ↦ congrArg Prod.snd (hσ i)
    let τ : (Σ i : ι₁, Fin (c₁.len i)) ≃ (Σ j : ι₂, Fin (c₂.len j)) :=
      Equiv.sigmaCongr σ fun i ↦ finCongr (hlen i).symm
    have hτ1 : ∀ q : Σ i : ι₁, Fin (c₁.len i), (τ q).1 = σ q.1 := fun ⟨_, _⟩ ↦ rfl
    have hτ2 : ∀ q : Σ i : ι₁, Fin (c₁.len i), ((τ q).2 : ℕ) = (q.2 : ℕ) := fun ⟨_, _⟩ ↦ rfl
    let e : ((Fin m → K) × (Fin n → K)) ≃ₗ[K] ((Fin m → K) × (Fin n → K)) :=
      c₁.basis.equiv c₂.basis τ
    have he_hom : TauCeti.LinearMap.IsHomogeneous e.toLinearMap 𝒜 𝒜 0 := by
      rw [TauCeti.LinearMap.isHomogeneous_def]
      intro d v hv
      rw [add_zero]
      let pb := c₁.pieceBasis hx_hom hc₁ d
      have hv_eq : v = ∑ p, pb.repr ⟨v, hv⟩ p • (pb p : (Fin m → K) × (Fin n → K)) := by
        have h := congrArg Subtype.val (pb.sum_repr ⟨v, hv⟩)
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h.symm
      rw [hv_eq, map_sum]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      rw [map_smul]
      refine Submodule.smul_mem _ _ ?_
      change e (pb p : (Fin m → K) × (Fin n → K)) ∈ 𝒜 d
      rw [_root_.Module.End.JordanChainBasis.pieceBasis_apply]
      change e (c₁.basis p.1) ∈ 𝒜 d
      rw [_root_.Module.Basis.equiv_apply, _root_.Module.End.JordanChainBasis.basis_apply]
      have hmem := c₂.pow_apply_head_mem hy_hom hc₂ (τ p.1).1 (τ p.1).2.1
      have hdeg_eq : deg₂ (τ p.1).1 + ((τ p.1).2 : ℕ) • (1 : ZMod 2) = d := by
        rw [hτ2, hτ1, hdeg p.1.1]
        exact p.2
      rwa [hdeg_eq] at hmem
    have hcomp : e.toLinearMap.comp Tx = Ty.comp e.toLinearMap := by
      refine c₁.basis.ext fun ⟨i, j⟩ ↦ ?_
      change e (Tx (c₁.basis ⟨i, j⟩)) = Ty (e (c₁.basis ⟨i, j⟩))
      rw [_root_.Module.Basis.equiv_apply, _root_.Module.End.JordanChainBasis.basis_apply,
        _root_.Module.End.JordanChainBasis.basis_apply]
      have hL : Tx ((Tx ^ (j : ℕ)) (c₁.head i)) = (Tx ^ ((j : ℕ) + 1)) (c₁.head i) := by
        rw [← mul_apply_eq_comp, ← pow_succ' Tx]
      have hR : Ty ((Ty ^ (τ ⟨i, j⟩).2.1) (c₂.head (τ ⟨i, j⟩).1)) =
          (Ty ^ ((τ ⟨i, j⟩).2.1 + 1)) (c₂.head (τ ⟨i, j⟩).1) := by
        rw [← mul_apply_eq_comp, ← pow_succ' Ty]
      rw [hL, hR]
      by_cases hj : (j : ℕ) + 1 < c₁.len i
      · have h1 : (Tx ^ ((j : ℕ) + 1)) (c₁.head i) = c₁.basis ⟨i, ⟨(j : ℕ) + 1, hj⟩⟩ :=
          (c₁.basis_apply ⟨i, ⟨(j : ℕ) + 1, hj⟩⟩).symm
        rw [h1, _root_.Module.Basis.equiv_apply, _root_.Module.End.JordanChainBasis.basis_apply,
          hτ2, hτ2, hτ1, hτ1]
      · have hjeq : (j : ℕ) + 1 = c₁.len i := by have := j.isLt; omega
        rw [hjeq, c₁.pow_len_apply_head i, map_zero, hτ2, hτ1, hjeq, ← hlen i,
          c₂.pow_len_apply_head (σ i)]
    have hinter : e.conj Tx = Ty := by
      rw [LinearEquiv.conj_apply]
      refine LinearMap.ext fun w ↦ ?_
      have hw := LinearMap.congr_fun hcomp (e.symm w)
      simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using hw
    obtain ⟨g, hg⟩ := exists_evenGL_of_isHomogeneous_zero K e he_hom
    refine ⟨g, (glMatrixEquivEnd K (Fin m) (Fin n)).injective ?_⟩
    change glMatrixEquivEnd K (Fin m) (Fin n) (conjByEvenGL K (Fin m) (Fin n) g x) =
      glMatrixEquivEnd K (Fin m) (Fin n) y
    rw [glMatrixEquivEnd_conjByEvenGL K g x, hg]
    exact hinter

end EvenGLOrbitClassification

section JenkinsNakanoExistence

/-- Integer code `4 * d.k i + 2 * isCol + isRow` ordering tagged Jordan blocks lexicographically
in descending `(size, isCol, isRow)` order. -/
def JenkinsNakanoData.blockCode {m n : ℕ} (d : JenkinsNakanoData m n) (i : Fin d.t) : ℕ :=
  4 * d.k i + 2 * (if ∃ p : Fin d.r₁, d.colBlock p = i then 1 else 0) +
    (if ∃ q : Fin d.r₂, d.rowBlock q = i then 1 else 0)

/-- Canonical normal-form predicate on `JenkinsNakanoData m n`: block codes are antitone
(breaking ties among equal-sized Jordan blocks by `(isCol, isRow)`) and `colBlock`, `rowBlock` are
strictly monotone. Under `IsCanonical`, each $(\mathrm{GL}_m \times \mathrm{GL}_n)$-orbit of odd
nilpotent matrices in $\mathfrak{gl}(m|n)$ has a unique representative. -/
def JenkinsNakanoData.IsCanonical {m n : ℕ} (d : JenkinsNakanoData m n) : Prop :=
  Antitone d.blockCode ∧ StrictMono d.colBlock ∧ StrictMono d.rowBlock

private def isJNBlock (q : ℕ × ZMod 2) : Bool :=
  decide (3 ≤ q.1 ∨ (q.1 = 2 ∧ q.2 = 1))

private def jnBlockK (q : ℕ × ZMod 2) : ℕ :=
  if q.2 = 0 then (q.1 - 1) / 2 else q.1 / 2

private def jnBlockIsCol (q : ℕ × ZMod 2) : Bool :=
  decide (q.2 = 0)

private def jnBlockIsRow (q : ℕ × ZMod 2) : Bool :=
  decide (q.2 + (q.1 : ZMod 2) = 0)

private def qBlockCode (q : ℕ × ZMod 2) : ℕ :=
  4 * jnBlockK q + 2 * (if jnBlockIsCol q then 1 else 0) + (if jnBlockIsRow q then 1 else 0)

private lemma jnBlock_roundtrip {q : ℕ × ZMod 2} (hq : isJNBlock q = true) :
    0 < jnBlockK q ∧
    (if jnBlockIsCol q then
      if jnBlockIsRow q then (2 * jnBlockK q + 2, (0 : ZMod 2))
      else (2 * jnBlockK q + 1, 0)
    else
      if jnBlockIsRow q then (2 * jnBlockK q + 1, 1)
      else (2 * jnBlockK q, 1)) = q := by
  rcases q with ⟨L, p⟩
  simp only [isJNBlock, decide_eq_true_eq] at hq
  rcases eq_zero_or_eq_one p with rfl | rfl
  · have hL : 3 ≤ L := by
      rcases hq with h | ⟨_, h⟩
      · exact h
      · exact absurd h (by decide)
    have hpar : ((0 : ZMod 2) + (L : ZMod 2) = 0) ↔ L % 2 = 0 := by
      rw [zero_add, ZMod.natCast_eq_zero_iff]; omega
    simp only [jnBlockK, jnBlockIsCol, jnBlockIsRow, ↓reduceIte, decide_true,
      decide_eq_true_eq, hpar]
    split_ifs with hmod <;> refine ⟨by omega, Prod.ext (by omega) rfl⟩
  · have hL : 2 ≤ L := by omega
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hpar : ((1 : ZMod 2) + (L : ZMod 2) = 0) ↔ L % 2 = 1 := by
      rw [show (1 : ZMod 2) + (L : ZMod 2) = ((L + 1 : ℕ) : ZMod 2) by push_cast; ring,
        ZMod.natCast_eq_zero_iff]; omega
    simp only [jnBlockK, jnBlockIsCol, jnBlockIsRow, h10, ↓reduceIte, decide_false,
      Bool.false_eq_true, decide_eq_true_eq, hpar]
    split_ifs with hmod <;> refine ⟨by omega, Prod.ext (by omega) rfl⟩

private lemma finrank_prodGrading_zero (K : Type*) [Field K] (m n : ℕ) :
    _root_.Module.finrank K (prodGrading K (Fin m → K) (Fin n → K) 0) = m := by
  let e : (Fin m → K) ≃ₗ[K] prodGrading K (Fin m → K) (Fin n → K) 0 :=
    { toFun := fun u ↦ ⟨(u, 0), by simp⟩
      invFun := fun x ↦ x.1.1
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (smul_zero _).symm)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨u, v⟩, hv⟩ ↦ by
        have hv0 : v = 0 := (mem_prodGrading_zero_iff K _ _).mp hv
        exact Subtype.ext (Prod.ext rfl hv0.symm) }
  rw [← e.finrank_eq, _root_.Module.finrank_fin_fun]

private lemma finrank_prodGrading_one (K : Type*) [Field K] (m n : ℕ) :
    _root_.Module.finrank K (prodGrading K (Fin m → K) (Fin n → K) 1) = n := by
  let e : (Fin n → K) ≃ₗ[K] prodGrading K (Fin m → K) (Fin n → K) 1 :=
    { toFun := fun v ↦ ⟨(0, v), by simp⟩
      invFun := fun x ↦ x.1.2
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext (add_zero 0).symm rfl)
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext (smul_zero _).symm rfl)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨u, v⟩, hv⟩ ↦ by
        have hv0 : u = 0 := (mem_prodGrading_one_iff K _ _).mp hv
        exact Subtype.ext (Prod.ext hv0.symm rfl) }
  rw [← e.finrank_eq, _root_.Module.finrank_fin_fun]

private lemma card_parity_steps (L : ℕ) (p g : ZMod 2) :
    (Finset.univ.filter fun j : Fin L ↦ p + (j : ℕ) • (1 : ZMod 2) = g).card =
      if p = g then (L + 1) / 2 else L / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hsum : ∀ N : ℕ,
        (Finset.univ.filter fun j : Fin N ↦ p + (j : ℕ) • (1 : ZMod 2) = g).card =
          ∑ j : Fin N, if p + (j : ℕ) • (1 : ZMod 2) = g then 1 else 0 :=
      fun N ↦ Finset.card_filter _ _
    rw [hsum (L + 1), Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← hsum L, ih]
    simp only [nsmul_eq_mul, mul_one]
    rcases eq_zero_or_eq_one p with rfl | rfl <;> rcases eq_zero_or_eq_one g with rfl | rfl
    · have hiff : ((0 : ZMod 2) + (L : ZMod 2) = 0) ↔ L % 2 = 0 := by
        rw [zero_add, ZMod.natCast_eq_zero_iff]; omega
      simp only [↓reduceIte, hiff]; split_ifs <;> omega
    · have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have hiff : ((0 : ZMod 2) + (L : ZMod 2) = 1) ↔ L % 2 = 1 := by
        rw [zero_add, show ((L : ZMod 2) = 1) ↔ ((L + 1 : ℕ) : ZMod 2) = 0 from by
          constructor
          · intro h; push_cast; rw [h]; decide
          · intro h; push_cast at h
            rcases eq_zero_or_eq_one (L : ZMod 2) with h0 | h1
            · rw [h0, zero_add] at h; exact absurd h (by decide)
            · exact h1,
          ZMod.natCast_eq_zero_iff]; omega
      simp only [h01, ↓reduceIte, hiff]; split_ifs <;> omega
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hiff : ((1 : ZMod 2) + (L : ZMod 2) = 0) ↔ L % 2 = 1 := by
        rw [show (1 : ZMod 2) + (L : ZMod 2) = ((L + 1 : ℕ) : ZMod 2) by push_cast; ring,
          ZMod.natCast_eq_zero_iff]; omega
      simp only [h10, ↓reduceIte, hiff]; split_ifs <;> omega
    · have hiff : ((1 : ZMod 2) + (L : ZMod 2) = 1) ↔ L % 2 = 0 := by
        have hcancel : ((1 : ZMod 2) + (L : ZMod 2) = 1) ↔ (L : ZMod 2) = 0 :=
          ⟨fun h ↦ by linear_combination h, fun h ↦ by rw [h, add_zero]⟩
        rw [hcancel, ZMod.natCast_eq_zero_iff]; omega
      simp only [↓reduceIte, hiff]; split_ifs <;> omega

private lemma even_contrib_eq {q : ℕ × ZMod 2} (hq : 0 < q.1) :
    (if q.2 = 0 then (q.1 + 1) / 2 else q.1 / 2) =
      (if isJNBlock q then jnBlockK q + (if jnBlockIsCol q then 1 else 0) else 0) +
      (if q = (2, 0) then 1 else 0) +
      (if q = (1, 0) then 1 else 0) := by
  rcases q with ⟨L, p⟩
  rcases eq_zero_or_eq_one p with rfl | rfl
  · simp only [↓reduceIte, isJNBlock, jnBlockK, jnBlockIsCol, Prod.mk.injEq, and_true,
      decide_true]
    have h01 : (0 : ZMod 2) ≠ 1 := by decide
    simp only [h01, and_false, or_false]
    by_cases h3 : 3 ≤ L
    · simp only [h3, decide_true, ↓reduceIte]; split_ifs <;> omega
    · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [h10, ↓reduceIte, isJNBlock, jnBlockK, jnBlockIsCol, Prod.mk.injEq, and_false,
      decide_false, Bool.false_eq_true, and_true]
    by_cases h2 : 2 ≤ L
    · have hb : 3 ≤ L ∨ L = 2 := by omega
      simp only [hb, decide_true, ↓reduceIte]; omega
    · have hb : ¬ (3 ≤ L ∨ L = 2) := by omega
      simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private lemma odd_contrib_eq {q : ℕ × ZMod 2} (hq : 0 < q.1) :
    (if q.2 = 1 then (q.1 + 1) / 2 else q.1 / 2) =
      (if isJNBlock q then jnBlockK q + (if jnBlockIsRow q then 1 else 0) else 0) +
      (if q = (2, 0) then 1 else 0) +
      (if q = (1, 1) then 1 else 0) := by
  rcases q with ⟨L, p⟩
  rcases eq_zero_or_eq_one p with rfl | rfl
  · have h01 : (0 : ZMod 2) ≠ 1 := by decide
    have hpar : ((0 : ZMod 2) + (L : ZMod 2) = 0) ↔ L % 2 = 0 := by
      rw [zero_add, ZMod.natCast_eq_zero_iff]; omega
    simp only [h01, ↓reduceIte, isJNBlock, jnBlockK, jnBlockIsRow, Prod.mk.injEq, and_true,
      and_false, or_false, hpar]
    by_cases h3 : 3 ≤ L
    · simp only [h3, decide_true, ↓reduceIte, decide_eq_true_eq]; split_ifs <;> omega
    · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
  · have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hpar : ((1 : ZMod 2) + (L : ZMod 2) = 0) ↔ L % 2 = 1 := by
      rw [show (1 : ZMod 2) + (L : ZMod 2) = ((L + 1 : ℕ) : ZMod 2) by push_cast; ring,
        ZMod.natCast_eq_zero_iff]; omega
    simp only [↓reduceIte, h10, isJNBlock, jnBlockK, jnBlockIsRow, Prod.mk.injEq, and_false,
      and_true, hpar]
    by_cases h2 : 2 ≤ L
    · have hb : 3 ≤ L ∨ L = 2 := by omega
      simp only [hb, decide_true, ↓reduceIte, decide_eq_true_eq]; split_ifs <;> omega
    · have hb : ¬ (3 ≤ L ∨ L = 2) := by omega
      simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega

private lemma multiset_sum_ite_eq_count {α : Type*} [DecidableEq α] (M : Multiset α) (a : α) :
    (M.map fun q ↦ if q = a then 1 else 0).sum = M.count a := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons, ih]
    by_cases h : x = a
    · subst h; simp [Nat.add_comm]
    · simp [h, Ne.symm h]

private lemma multiset_sum_filter_add_card {α : Type*} (M : Multiset α) (P Q : α → Bool)
    (f : α → ℕ) :
    (M.map fun q ↦ if P q then f q + (if Q q then 1 else 0) else 0).sum =
      ((M.filter fun q ↦ P q = true).map f).sum +
        ((M.filter fun q ↦ P q = true).filter fun q ↦ Q q = true).card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih]
    cases hP : P x
    · simp only [hP, Bool.false_eq_true, ↓reduceIte, Multiset.filter_cons, zero_add]
    · cases hQ : Q x
      · simp only [hP, hQ, Bool.false_eq_true, ↓reduceIte, Multiset.filter_cons,
          Multiset.singleton_add, zero_add, Multiset.map_cons, Multiset.sum_cons]
        omega
      · simp only [hP, hQ, ↓reduceIte, Multiset.filter_cons, Multiset.singleton_add,
          Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        omega

/-- **Jenkins–Nakano Theorem (Canonical Existence)**: over any field `K`, every odd nilpotent matrix
in $\mathfrak{gl}(m|n)$ is $\mathrm{GL}_m(K) \times \mathrm{GL}_n(K)$-conjugate to `jnMatrix K d`
for a canonical parameter tuple `d` (`d.IsCanonical`). -/
theorem exists_canonical_jenkinsNakano_orbit (K : Type*) [Field K] {m n : ℕ}
    {x : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (hx_odd : x ∈ blockMatrixGrading K (Fin m) (Fin n) 1)
    (hx_nil : IsNilpotent x) :
    ∃ d : JenkinsNakanoData m n, d.IsCanonical ∧
      ∃ g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K,
        conjByEvenGL K (Fin m) (Fin n) g x = jnMatrix K d := by
  classical
  let 𝒜 := prodGrading K (Fin m → K) (Fin n → K)
  let Tx := glMatrixEquivEnd K (Fin m) (Fin n) x
  have hx_hom := glMatrixEquivEnd_isHomogeneous_one K hx_odd
  have hx_nil' := glMatrixEquivEnd_isNilpotent K hx_nil
  let M : Multiset (ℕ × ZMod 2) := _root_.Module.End.jordanDegreeType 𝒜 Tx hx_hom hx_nil'
  have hM_pos : ∀ q ∈ M, 0 < q.1 := by
    intro ⟨L, p⟩ hmem
    by_contra h0
    have hL0 : L = 0 := by omega
    subst hL0
    have hcnt := _root_.Module.End.count_jordanDegreeType_zero_fst 𝒜 Tx hx_hom hx_nil' p
    exact (Multiset.count_pos.mpr hmem).ne' hcnt
  let B : Multiset (ℕ × ZMod 2) := M.filter fun q ↦ isJNBlock q = true
  obtain ⟨L₀, hL₀⟩ := Quotient.exists_rep B
  let cmp : (ℕ × ZMod 2) → (ℕ × ZMod 2) → Bool := fun a b ↦ decide (qBlockCode b ≤ qBlockCode a)
  let L : List (ℕ × ZMod 2) := L₀.mergeSort cmp
  have hLB : (L : Multiset (ℕ × ZMod 2)) = B := by
    rw [← hL₀]; exact Multiset.coe_eq_coe.mpr (List.mergeSort_perm L₀ cmp)
  have hL_pair : L.Pairwise (fun a b ↦ cmp a b = true) :=
    List.pairwise_mergeSort (le := cmp)
      (fun a b c hab hbc ↦ by
        simp only [cmp, decide_eq_true_eq] at hab hbc ⊢; exact le_trans hbc hab)
      (fun a b ↦ by simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) L₀
  have hL_mem : ∀ i : Fin L.length, isJNBlock (L.get i) = true := fun i ↦ by
    have hmem : L.get i ∈ B := hLB ▸ Multiset.mem_coe.mpr (List.get_mem L i)
    exact (Multiset.mem_filter.mp hmem).2
  have hcode_anti : Antitone fun i : Fin L.length ↦ qBlockCode (L.get i) := fun i j hij ↦ by
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hpair := (List.pairwise_iff_get.mp hL_pair) i j hlt
      simpa only [cmp, decide_eq_true_eq] using hpair
  let k : Fin L.length → ℕ := fun i ↦ jnBlockK (L.get i)
  have hk_pos : ∀ i : Fin L.length, 0 < k i := fun i ↦ (jnBlock_roundtrip (hL_mem i)).1
  have hk_anti : Antitone k := fun i j hij ↦ by
    have hc := hcode_anti hij
    dsimp only [qBlockCode, k] at hc ⊢
    split_ifs at hc <;> omega
  let sCol : Finset (Fin L.length) := Finset.univ.filter fun i ↦ jnBlockIsCol (L.get i) = true
  let sRow : Finset (Fin L.length) := Finset.univ.filter fun i ↦ jnBlockIsRow (L.get i) = true
  let oCol : Fin sCol.card ↪o Fin L.length := sCol.orderEmbOfFin rfl
  let oRow : Fin sRow.card ↪o Fin L.length := sRow.orderEmbOfFin rfl
  have hsum_L : ∀ f : ℕ × ZMod 2 → ℕ, (B.map f).sum = ∑ i : Fin L.length, f (L.get i) := by
    intro f
    rw [← hLB, Multiset.map_coe, Multiset.sum_coe, ← List.sum_ofFn (f := fun i ↦ f (L.get i)),
      List.ofFn_comp', List.ofFn_get]
  have hcard_L : ∀ P : ℕ × ZMod 2 → Bool,
      (B.filter fun q ↦ P q = true).card =
        (Finset.univ.filter fun i : Fin L.length ↦ P (L.get i) = true).card := by
    intro P
    have h1 : ∀ S : Multiset (ℕ × ZMod 2),
        (S.filter fun q ↦ P q = true).card =
          (S.map fun q ↦ if P q = true then 1 else 0).sum := fun S ↦ by
      induction S using Multiset.induction_on with
      | empty => simp
      | cons x s ih =>
        cases hPx : P x
        · simp [hPx, ih]
        · simp [hPx, ih, Nat.add_comm]
    rw [h1 B, hsum_L, ← Finset.card_filter]
  have hm_eq : m = (∑ i, k i) + sCol.card + M.count (2, 0) + M.count (1, 0) := by
    have h0 := _root_.Module.End.finrank_piece_eq_sum_jordanDegreeType 𝒜 Tx hx_hom hx_nil' 0
    rw [finrank_prodGrading_zero] at h0
    have hmap : M.map (fun p ↦ #{j : Fin p.1 | p.2 + (j : ℕ) • (1 : ZMod 2) = 0}) =
        M.map (fun q ↦ (if isJNBlock q then jnBlockK q + (if jnBlockIsCol q then 1 else 0) else 0) +
          (if q = (2, 0) then 1 else 0) + (if q = (1, 0) then 1 else 0)) := by
      refine Multiset.map_congr rfl fun q hq ↦ ?_
      rw [card_parity_steps, even_contrib_eq (hM_pos q hq)]
    rw [hmap] at h0
    have hsplit : ∀ (f g h : ℕ × ZMod 2 → ℕ),
        (M.map fun q ↦ f q + g q + h q).sum =
          (M.map f).sum + (M.map g).sum + (M.map h).sum := fun f g h ↦ by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons x s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; omega
    rw [hsplit, multiset_sum_filter_add_card, multiset_sum_ite_eq_count,
      multiset_sum_ite_eq_count, hsum_L, hcard_L] at h0
    exact h0
  have hn_eq : n = (∑ i, k i) + sRow.card + M.count (2, 0) + M.count (1, 1) := by
    have h1 := _root_.Module.End.finrank_piece_eq_sum_jordanDegreeType 𝒜 Tx hx_hom hx_nil' 1
    rw [finrank_prodGrading_one] at h1
    have hmap : M.map (fun p ↦ #{j : Fin p.1 | p.2 + (j : ℕ) • (1 : ZMod 2) = 1}) =
        M.map (fun q ↦ (if isJNBlock q then jnBlockK q + (if jnBlockIsRow q then 1 else 0) else 0) +
          (if q = (2, 0) then 1 else 0) + (if q = (1, 1) then 1 else 0)) := by
      refine Multiset.map_congr rfl fun q hq ↦ ?_
      rw [card_parity_steps, odd_contrib_eq (hM_pos q hq)]
    rw [hmap] at h1
    have hsplit : ∀ (f g h : ℕ × ZMod 2 → ℕ),
        (M.map fun q ↦ f q + g q + h q).sum =
          (M.map f).sum + (M.map g).sum + (M.map h).sum := fun f g h ↦ by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons x s ih => simp only [Multiset.map_cons, Multiset.sum_cons, ih]; omega
    rw [hsplit, multiset_sum_filter_add_card, multiset_sum_ite_eq_count,
      multiset_sum_ite_eq_count, hsum_L, hcard_L] at h1
    exact h1
  let d : JenkinsNakanoData m n :=
    { t := L.length
      k := k
      hk_pos := hk_pos
      hk_anti := hk_anti
      r₁ := sCol.card
      r₂ := sRow.card
      s := M.count (2, 0)
      colBlock := oCol.toEmbedding
      rowBlock := oRow.toEmbedding
      hm := by omega
      hn := by omega }
  have hcol_iff : ∀ i : Fin L.length,
      (∃ p : Fin d.r₁, d.colBlock p = i) ↔ jnBlockIsCol (L.get i) = true := fun i ↦ by
    change i ∈ Set.range (sCol.orderEmbOfFin rfl) ↔ _
    rw [Finset.range_orderEmbOfFin, Finset.mem_coe, Finset.mem_filter]
    simp
  have hrow_iff : ∀ i : Fin L.length,
      (∃ q : Fin d.r₂, d.rowBlock q = i) ↔ jnBlockIsRow (L.get i) = true := fun i ↦ by
    change i ∈ Set.range (sRow.orderEmbOfFin rfl) ↔ _
    rw [Finset.range_orderEmbOfFin, Finset.mem_coe, Finset.mem_filter]
    simp
  have hd_canon : d.IsCanonical := by
    refine ⟨fun i j hij ↦ ?_, oCol.strictMono, oRow.strictMono⟩
    have hce : ∀ u : Fin L.length, d.blockCode u = qBlockCode (L.get u) := fun u ↦ by
      dsimp only [JenkinsNakanoData.blockCode, qBlockCode]
      simp only [hcol_iff u, hrow_iff u]
      rfl
    rw [hce i, hce j]
    exact hcode_anti hij
  have hblocks : (Finset.univ.val.map fun i : Fin d.t ↦ jnBlockPair d i) = B := by
    have hpair_eq : ∀ i : Fin L.length, jnBlockPair d i = L.get i := fun i ↦ by
      rw [jnBlockPair_def]
      simp only [hcol_iff i, hrow_iff i]
      have hrt := (jnBlock_roundtrip (hL_mem i)).2
      simpa [d, k] using hrt
    rw [← hLB]
    change (Finset.univ.val.map fun i : Fin L.length ↦ jnBlockPair d i) = (L : Multiset _)
    have hfun : (fun i : Fin L.length ↦ jnBlockPair d i) = fun i ↦ L.get i := funext hpair_eq
    rw [hfun, Fin.univ_val_map, List.ofFn_get]
  have hd_type : jnJordanDegreeType d = M := by
    rw [jnJordanDegreeType_def, hblocks]
    have hr : d.r = ∑ i, k i := jnData_r_eq_sum d
    have hm_sub : m - (d.r + d.r₁ + d.s) = M.count (1, 0) := by
      dsimp only [d] at hr ⊢; omega
    have hn_sub : n - (d.r + d.r₂ + d.s) = M.count (1, 1) := by
      dsimp only [d] at hr ⊢; omega
    rw [hm_sub, hn_sub]
    apply Multiset.ext.mpr
    intro ⟨a, b⟩
    dsimp only [B]
    simp only [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    rcases eq_zero_or_eq_one b with rfl | rfl
    · by_cases ha0 : a = 0
      · subst ha0
        have hcnt := _root_.Module.End.count_jordanDegreeType_zero_fst 𝒜 Tx hx_hom hx_nil' 0
        have hb : isJNBlock (0, 0) = false := by decide
        simp [M, hcnt, hb]
      · by_cases ha1 : a = 1
        · subst ha1
          have hb : isJNBlock (1, 0) = false := by decide
          simp [hb]
        · by_cases ha2 : a = 2
          · subst ha2
            have hb : isJNBlock (2, 0) = false := by decide
            simp [d, hb]
          · have hb : isJNBlock (a, 0) = true := by
              simp only [isJNBlock, decide_eq_true_eq]; left; omega
            simp [hb, Ne.symm ha1, Ne.symm ha2]
    · by_cases ha0 : a = 0
      · subst ha0
        have hcnt := _root_.Module.End.count_jordanDegreeType_zero_fst 𝒜 Tx hx_hom hx_nil' 1
        have hb : isJNBlock (0, 1) = false := by decide
        simp [M, hcnt, hb]
      · by_cases ha1 : a = 1
        · subst ha1
          have hb : isJNBlock (1, 1) = false := by decide
          simp [hb]
        · have hb : isJNBlock (a, 1) = true := by
            simp only [isJNBlock, decide_eq_true_eq]
            rcases eq_or_lt_of_le (by omega : 2 ≤ a) with rfl | ha3
            · simp
            · exact Or.inl ha3
          simp [hb, Ne.symm ha1]
  refine ⟨d, hd_canon, ?_⟩
  rw [odd_nilpotent_same_evenGL_orbit_iff_jordanDegreeType K hx_odd (jnMatrix_mem_odd d)
    hx_nil (jnMatrix_isNilpotent K d), jnMatrix_jordanDegreeType K d]
  exact hd_type.symm

/-- **Jenkins–Nakano Theorem (Existence)**: over any field `K`, every odd nilpotent matrix in
$\mathfrak{gl}(m|n)$ is $\mathrm{GL}_m(K) \times \mathrm{GL}_n(K)$-conjugate to a
Jenkins–Nakano representative `jnMatrix K d`. -/
theorem exists_jenkinsNakano_orbit (K : Type*) [Field K] {m n : ℕ}
    {x : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (hx_odd : x ∈ blockMatrixGrading K (Fin m) (Fin n) 1)
    (hx_nil : IsNilpotent x) :
    ∃ (d : JenkinsNakanoData m n)
      (g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K),
      conjByEvenGL K (Fin m) (Fin n) g x = jnMatrix K d := by
  obtain ⟨d, _, g, hg⟩ := exists_canonical_jenkinsNakano_orbit K hx_odd hx_nil
  exact ⟨d, g, hg⟩

end JenkinsNakanoExistence

section UniquenessAndOddBlockType

/-- Two Jenkins–Nakano representatives lie in the same $\mathrm{GL}_m \times \mathrm{GL}_n$-orbit
iff their Jordan degree types coincide. -/
theorem jenkinsNakano_same_orbit_iff (K : Type*) [Field K] {m n : ℕ}
    (d₁ d₂ : JenkinsNakanoData m n) :
    (∃ g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K,
      conjByEvenGL K (Fin m) (Fin n) g (jnMatrix K d₁) = jnMatrix K d₂) ↔
      jnJordanDegreeType d₁ = jnJordanDegreeType d₂ := by
  rw [odd_nilpotent_same_evenGL_orbit_iff_jordanDegreeType K (jnMatrix_mem_odd d₁)
    (jnMatrix_mem_odd d₂) (jnMatrix_isNilpotent K d₁) (jnMatrix_isNilpotent K d₂),
    jnMatrix_jordanDegreeType K d₁, jnMatrix_jordanDegreeType K d₂]

private lemma jnBlockPair_isJNBlock {m n : ℕ} (d : JenkinsNakanoData m n) (i : Fin d.t) :
    isJNBlock (jnBlockPair d i) = true := by
  have hk := d.hk_pos i
  rw [jnBlockPair_def]
  dsimp only [isJNBlock]
  by_cases hc : ∃ p : Fin d.r₁, d.colBlock p = i <;>
    by_cases hr : ∃ q : Fin d.r₂, d.rowBlock q = i <;>
    simp only [hc, hr, ↓reduceIte, decide_eq_true_eq, and_true] <;> omega

private lemma jnBlockPair_decode {m n : ℕ} (d : JenkinsNakanoData m n) (i : Fin d.t) :
    (jnBlockK (jnBlockPair d i), jnBlockIsCol (jnBlockPair d i), jnBlockIsRow (jnBlockPair d i)) =
      (d.k i, decide (∃ p : Fin d.r₁, d.colBlock p = i),
        decide (∃ q : Fin d.r₂, d.rowBlock q = i)) := by
  rw [jnBlockPair_def]
  dsimp only [jnBlockK, jnBlockIsCol, jnBlockIsRow]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have heven : ∀ a : ℕ, ((2 * a : ℕ) : ZMod 2) = 0 := fun a ↦ by
    rw [ZMod.natCast_eq_zero_iff]; exact ⟨a, rfl⟩
  by_cases hc : ∃ p : Fin d.r₁, d.colBlock p = i <;>
    by_cases hr : ∃ q : Fin d.r₂, d.rowBlock q = i <;>
    simp only [hc, hr, ↓reduceIte, h10, decide_true, decide_false, Prod.mk.injEq]
  · refine ⟨by omega, trivial, ?_⟩
    rw [zero_add, Nat.cast_add, heven, zero_add]; decide
  · refine ⟨by omega, trivial, ?_⟩
    rw [zero_add, Nat.cast_add, heven, zero_add]; decide
  · refine ⟨by omega, trivial, ?_⟩
    rw [Nat.cast_add, heven, zero_add]; decide
  · refine ⟨by omega, trivial, ?_⟩
    rw [heven, add_zero]; decide

private lemma jnBlockPair_encode {m n : ℕ} (d : JenkinsNakanoData m n) (i : Fin d.t) :
    (fun x : ℕ × Bool × Bool ↦
      if x.2.1 then (if x.2.2 then (2 * x.1 + 2, (0 : ZMod 2)) else (2 * x.1 + 1, 0))
      else (if x.2.2 then (2 * x.1 + 1, 1) else (2 * x.1, 1)))
      (d.k i, decide (∃ p : Fin d.r₁, d.colBlock p = i),
        decide (∃ q : Fin d.r₂, d.rowBlock q = i)) = jnBlockPair d i := by
  rw [jnBlockPair_def]
  by_cases hc : ∃ p : Fin d.r₁, d.colBlock p = i <;>
    by_cases hr : ∃ q : Fin d.r₂, d.rowBlock q = i <;>
    simp [hc, hr]

private lemma card_colBlock {m n : ℕ} (d : JenkinsNakanoData m n) :
    (Finset.univ.filter fun i : Fin d.t ↦ ∃ p : Fin d.r₁, d.colBlock p = i).card = d.r₁ := by
  have heq : (Finset.univ.filter fun i : Fin d.t ↦ ∃ p : Fin d.r₁, d.colBlock p = i) =
      Finset.univ.image d.colBlock := by
    ext i; simp
  rw [heq, Finset.card_image_of_injective _ d.colBlock.injective, Finset.card_fin]

private lemma card_rowBlock {m n : ℕ} (d : JenkinsNakanoData m n) :
    (Finset.univ.filter fun i : Fin d.t ↦ ∃ q : Fin d.r₂, d.rowBlock q = i).card = d.r₂ := by
  have heq : (Finset.univ.filter fun i : Fin d.t ↦ ∃ q : Fin d.r₂, d.rowBlock q = i) =
      Finset.univ.image d.rowBlock := by
    ext i; simp
  rw [heq, Finset.card_image_of_injective _ d.rowBlock.injective, Finset.card_fin]

/-- Two Jenkins–Nakano data tuples produce the same Jordan degree type iff they have the same
`s` parameter and the same multiset of tagged Jordan blocks `(k i, isColBlock i, isRowBlock i)`. -/
theorem jnJordanDegreeType_eq_iff {m n : ℕ} (d₁ d₂ : JenkinsNakanoData m n) :
    jnJordanDegreeType d₁ = jnJordanDegreeType d₂ ↔
      d₁.s = d₂.s ∧
        (Finset.univ.val.map fun i : Fin d₁.t ↦
          (d₁.k i, decide (∃ p : Fin d₁.r₁, d₁.colBlock p = i),
            decide (∃ q : Fin d₁.r₂, d₁.rowBlock q = i))) =
        (Finset.univ.val.map fun i : Fin d₂.t ↦
          (d₂.k i, decide (∃ p : Fin d₂.r₁, d₂.colBlock p = i),
            decide (∃ q : Fin d₂.r₂, d₂.rowBlock q = i))) := by
  constructor
  · intro heq
    have hs : d₁.s = d₂.s := by
      have hc := congrArg (Multiset.count (2, (0 : ZMod 2))) heq
      have hnb : ∀ {d : JenkinsNakanoData m n},
          ((Finset.univ.val.map fun i : Fin d.t ↦ jnBlockPair d i).count (2, (0 : ZMod 2))) = 0 :=
        fun {d} ↦ Multiset.count_eq_zero.mpr fun hmem ↦ by
          obtain ⟨i, _, hi⟩ := Multiset.mem_map.mp hmem
          have hb := jnBlockPair_isJNBlock d i
          rw [hi] at hb; exact absurd hb (by decide)
      simp only [jnJordanDegreeType_def, Multiset.count_add, hnb, Multiset.count_replicate] at hc
      have h10 : ((2 : ℕ), (0 : ZMod 2)) ≠ (1, 0) := by decide
      have h11 : ((2 : ℕ), (0 : ZMod 2)) ≠ (1, 1) := by decide
      simpa [h10, h11] using hc
    have hfilt : (Finset.univ.val.map fun i : Fin d₁.t ↦ jnBlockPair d₁ i) =
        (Finset.univ.val.map fun i : Fin d₂.t ↦ jnBlockPair d₂ i) := by
      have hf := congrArg (Multiset.filter fun q ↦ isJNBlock q = true) heq
      have hkeep : ∀ {d : JenkinsNakanoData m n},
          (Finset.univ.val.map fun i : Fin d.t ↦ jnBlockPair d i).filter
            (fun q ↦ isJNBlock q = true) =
          Finset.univ.val.map fun i : Fin d.t ↦ jnBlockPair d i := fun {d} ↦
        Multiset.filter_eq_self.mpr fun q hq ↦ by
          obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hq; exact jnBlockPair_isJNBlock d i
      have hdrop : ∀ (k : ℕ) (p : ℕ × ZMod 2), isJNBlock p = false →
          (Multiset.replicate k p).filter (fun q ↦ isJNBlock q = true) = 0 := fun k p hp ↦
        Multiset.filter_eq_nil.mpr fun q hq ↦ by
          rw [Multiset.eq_of_mem_replicate hq, hp]; exact Bool.false_ne_true
      simp only [jnJordanDegreeType_def, Multiset.filter_add, hkeep,
        hdrop _ (2, 0) (by decide), hdrop _ (1, 0) (by decide),
        hdrop _ (1, 1) (by decide), add_zero] at hf
      exact hf
    refine ⟨hs, ?_⟩
    have hmap := congrArg (Multiset.map fun q ↦ (jnBlockK q, jnBlockIsCol q, jnBlockIsRow q)) hfilt
    simp only [Multiset.map_map, Function.comp_def, jnBlockPair_decode] at hmap
    exact hmap
  · rintro ⟨hs, htag⟩
    have hblocks : (Finset.univ.val.map fun i : Fin d₁.t ↦ jnBlockPair d₁ i) =
        (Finset.univ.val.map fun i : Fin d₂.t ↦ jnBlockPair d₂ i) := by
      have hmap := congrArg (Multiset.map fun x : ℕ × Bool × Bool ↦
        if x.2.1 then (if x.2.2 then (2 * x.1 + 2, (0 : ZMod 2)) else (2 * x.1 + 1, 0))
        else (if x.2.2 then (2 * x.1 + 1, 1) else (2 * x.1, 1))) htag
      simp only [Multiset.map_map, Function.comp_def] at hmap
      have he₁ : (Finset.univ.val.map fun x : Fin d₁.t ↦
          if decide (∃ p, d₁.colBlock p = x) = true then
            if decide (∃ q, d₁.rowBlock q = x) = true then (2 * d₁.k x + 2, (0 : ZMod 2))
            else (2 * d₁.k x + 1, 0)
          else if decide (∃ q, d₁.rowBlock q = x) = true then (2 * d₁.k x + 1, 1)
          else (2 * d₁.k x, 1)) =
          Finset.univ.val.map fun i : Fin d₁.t ↦ jnBlockPair d₁ i :=
        Multiset.map_congr rfl fun i _ ↦ jnBlockPair_encode d₁ i
      have he₂ : (Finset.univ.val.map fun x : Fin d₂.t ↦
          if decide (∃ p, d₂.colBlock p = x) = true then
            if decide (∃ q, d₂.rowBlock q = x) = true then (2 * d₂.k x + 2, (0 : ZMod 2))
            else (2 * d₂.k x + 1, 0)
          else if decide (∃ q, d₂.rowBlock q = x) = true then (2 * d₂.k x + 1, 1)
          else (2 * d₂.k x, 1)) =
          Finset.univ.val.map fun i : Fin d₂.t ↦ jnBlockPair d₂ i :=
        Multiset.map_congr rfl fun i _ ↦ jnBlockPair_encode d₂ i
      rwa [he₁, he₂] at hmap
    have hr : d₁.r = d₂.r := by
      have hsum := congrArg (fun M : Multiset (ℕ × Bool × Bool) ↦ (M.map Prod.fst).sum) htag
      simp only [Multiset.map_map, Function.comp_def, Finset.sum_map_val] at hsum
      rw [jnData_r_eq_sum d₁, jnData_r_eq_sum d₂]; exact hsum
    have hr₁ : d₁.r₁ = d₂.r₁ := by
      have hc := congrArg (fun M : Multiset (ℕ × Bool × Bool) ↦
        (M.filter fun x ↦ x.2.1 = true).card) htag
      simp only [Multiset.filter_map, Multiset.card_map, Function.comp_def, decide_eq_true_eq,
        ← Finset.filter_val, Finset.card_val, card_colBlock] at hc
      exact hc
    have hr₂ : d₁.r₂ = d₂.r₂ := by
      have hc := congrArg (fun M : Multiset (ℕ × Bool × Bool) ↦
        (M.filter fun x ↦ x.2.2 = true).card) htag
      simp only [Multiset.filter_map, Multiset.card_map, Function.comp_def, decide_eq_true_eq,
        ← Finset.filter_val, Finset.card_val, card_rowBlock] at hc
      exact hc
    rw [jnJordanDegreeType_def, jnJordanDegreeType_def, hblocks, hs, hr, hr₁, hr₂]

private lemma strictMono_embedding_eq_of_range {r t : ℕ} {f g : Fin r ↪ Fin t}
    (hf : StrictMono f) (hg : StrictMono g)
    (hrange : ∀ i : Fin t, (∃ p : Fin r, f p = i) ↔ (∃ p : Fin r, g p = i)) :
    f = g := by
  suffices h : ∀ (u : ℕ) (hu : u < r), f ⟨u, hu⟩ = g ⟨u, hu⟩ by
    apply Function.Embedding.ext
    intro p
    exact h p.1 p.isLt
  intro u
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu
    rcases lt_trichotomy (f ⟨u, hu⟩) (g ⟨u, hu⟩) with hlt | heq | hgt
    · obtain ⟨q, hq⟩ := (hrange (f ⟨u, hu⟩)).mp ⟨⟨u, hu⟩, rfl⟩
      have hql : q < ⟨u, hu⟩ := by
        by_contra hle; exact absurd (hq ▸ hg.monotone (not_lt.mp hle)) (not_le_of_gt hlt)
      have heq_q := ih q.1 hql q.isLt
      exact absurd (hf.injective (heq_q.trans hq)) (ne_of_lt hql)
    · exact heq
    · obtain ⟨q, hq⟩ := (hrange (g ⟨u, hu⟩)).mpr ⟨⟨u, hu⟩, rfl⟩
      have hql : q < ⟨u, hu⟩ := by
        by_contra hle; exact absurd (hq ▸ hf.monotone (not_lt.mp hle)) (not_le_of_gt hgt)
      have heq_q := ih q.1 hql q.isLt
      exact absurd (hg.injective (heq_q.symm.trans hq)) (ne_of_lt hql)

/-- Canonical Jenkins–Nakano data tuples with the same Jordan degree type are equal. -/
theorem canonical_jenkinsNakano_eq_of_jnJordanDegreeType_eq {m n : ℕ}
    {d₁ d₂ : JenkinsNakanoData m n} (hd₁ : d₁.IsCanonical) (hd₂ : d₂.IsCanonical)
    (heq : jnJordanDegreeType d₁ = jnJordanDegreeType d₂) :
    d₁ = d₂ := by
  obtain ⟨hs, htag⟩ := (jnJordanDegreeType_eq_iff d₁ d₂).mp heq
  have hr₁ : d₁.r₁ = d₂.r₁ := by
    have hc := congrArg (fun M : Multiset (ℕ × Bool × Bool) ↦
      (M.filter fun x ↦ x.2.1 = true).card) htag
    simp only [Multiset.filter_map, Multiset.card_map, Function.comp_def, decide_eq_true_eq,
      ← Finset.filter_val, Finset.card_val, card_colBlock] at hc
    exact hc
  have hr₂ : d₁.r₂ = d₂.r₂ := by
    have hc := congrArg (fun M : Multiset (ℕ × Bool × Bool) ↦
      (M.filter fun x ↦ x.2.2 = true).card) htag
    simp only [Multiset.filter_map, Multiset.card_map, Function.comp_def, decide_eq_true_eq,
      ← Finset.filter_val, Finset.card_val, card_rowBlock] at hc
    exact hc
  have hcode_mset :
      (List.ofFn d₁.blockCode : Multiset ℕ) = (List.ofFn d₂.blockCode : Multiset ℕ) := by
    rw [← Fin.univ_val_map, ← Fin.univ_val_map]
    have hm := congrArg (Multiset.map fun x : ℕ × Bool × Bool ↦
      4 * x.1 + 2 * (if x.2.1 then 1 else 0) + (if x.2.2 then 1 else 0)) htag
    simp only [Multiset.map_map, Function.comp_def, decide_eq_true_eq] at hm
    exact hm
  have hp₁ : (List.ofFn d₁.blockCode).Pairwise (· ≥ ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      simp only [List.getElem_ofFn]
      exact hd₁.1 (Fin.mk_le_mk.mpr (Nat.le_of_lt hij))
  have hp₂ : (List.ofFn d₂.blockCode).Pairwise (· ≥ ·) :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
      simp only [List.getElem_ofFn]
      exact hd₂.1 (Fin.mk_le_mk.mpr (Nat.le_of_lt hij))
  have hlist : List.ofFn d₁.blockCode = List.ofFn d₂.blockCode :=
    (Multiset.coe_eq_coe.mp hcode_mset).eq_of_pairwise
      (fun a b _ _ hab hba ↦ Nat.le_antisymm hba hab) hp₁ hp₂
  have ht : d₁.t = d₂.t := by simpa using congrArg List.length hlist
  have hcode_pt : ∀ (i : ℕ) (hi₁ : i < d₁.t) (hi₂ : i < d₂.t),
      d₁.blockCode ⟨i, hi₁⟩ = d₂.blockCode ⟨i, hi₂⟩ := fun i hi₁ hi₂ ↦ by
    have hget := congrArg (fun l : List ℕ ↦ l[i]?) hlist
    simpa [hi₁, hi₂] using hget
  rcases d₁ with ⟨t₁, k₁, hk_pos₁, hk_anti₁, r₁₁, r₂₁, s₁, col₁, row₁, hm₁, hn₁⟩
  rcases d₂ with ⟨t₂, k₂, hk_pos₂, hk_anti₂, r₁₂, r₂₂, s₂, col₂, row₂, hm₂, hn₂⟩
  dsimp only at ht hr₁ hr₂ hs hcode_pt
  subst ht hr₁ hr₂ hs
  have hpt : ∀ i : Fin t₁,
      4 * k₁ i + 2 * (if ∃ p, col₁ p = i then 1 else 0) + (if ∃ q, row₁ q = i then 1 else 0) =
      4 * k₂ i + 2 * (if ∃ p, col₂ p = i then 1 else 0) + (if ∃ q, row₂ q = i then 1 else 0) :=
    fun i ↦ hcode_pt i.1 i.isLt i.isLt
  have hk_eq : k₁ = k₂ := funext fun i ↦ by
    have h := hpt i; split_ifs at h <;> omega
  have hcol_rng : ∀ i : Fin t₁, (∃ p, col₁ p = i) ↔ (∃ p, col₂ p = i) := fun i ↦ by
    have h := hpt i
    by_cases hc₁ : ∃ p, col₁ p = i <;> by_cases hc₂ : ∃ p, col₂ p = i <;>
      by_cases hr₁' : ∃ q, row₁ q = i <;> by_cases hr₂' : ∃ q, row₂ q = i <;>
      simp only [hc₁, hc₂, hr₁', hr₂', ↓reduceIte] at h ⊢ <;> omega
  have hrow_rng : ∀ i : Fin t₁, (∃ q, row₁ q = i) ↔ (∃ q, row₂ q = i) := fun i ↦ by
    have h := hpt i
    by_cases hc₁ : ∃ p, col₁ p = i <;> by_cases hc₂ : ∃ p, col₂ p = i <;>
      by_cases hr₁' : ∃ q, row₁ q = i <;> by_cases hr₂' : ∃ q, row₂ q = i <;>
      simp only [hc₁, hc₂, hr₁', hr₂', ↓reduceIte] at h ⊢ <;> omega
  have hcol_eq : col₁ = col₂ := strictMono_embedding_eq_of_range hd₁.2.1 hd₂.2.1 hcol_rng
  have hrow_eq : row₁ = row₂ := strictMono_embedding_eq_of_range hd₁.2.2 hd₂.2.2 hrow_rng
  subst hk_eq hcol_eq hrow_eq
  rfl

/-- **Jenkins–Nakano Theorem (Complete Orbit Classification)**: every odd nilpotent matrix in
$\mathfrak{gl}(m|n)$ is $\mathrm{GL}_m(K) \times \mathrm{GL}_n(K)$-conjugate to `jnMatrix K d.1`
for a unique canonical parameter tuple `d : {d : JenkinsNakanoData m n // d.IsCanonical}`. -/
theorem existsUnique_canonical_jenkinsNakano_orbit (K : Type*) [Field K] {m n : ℕ}
    {x : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) K}
    (hx_odd : x ∈ blockMatrixGrading K (Fin m) (Fin n) 1)
    (hx_nil : IsNilpotent x) :
    ∃! d : {d : JenkinsNakanoData m n // d.IsCanonical},
      ∃ g : Matrix.GeneralLinearGroup (Fin m) K × Matrix.GeneralLinearGroup (Fin n) K,
        conjByEvenGL K (Fin m) (Fin n) g x = jnMatrix K d.1 := by
  obtain ⟨d, hd, g, hg⟩ := exists_canonical_jenkinsNakano_orbit K hx_odd hx_nil
  refine ⟨⟨d, hd⟩, ⟨g, hg⟩, ?_⟩
  rintro ⟨d', hd'⟩ ⟨g', hg'⟩
  apply Subtype.ext
  have htype₁ : _root_.Module.End.jordanDegreeType (prodGrading K (Fin m → K) (Fin n → K))
      (glMatrixEquivEnd K (Fin m) (Fin n) x)
      (glMatrixEquivEnd_isHomogeneous_one K hx_odd)
      (glMatrixEquivEnd_isNilpotent K hx_nil) = jnJordanDegreeType d := by
    rw [← jnMatrix_jordanDegreeType K d
      (h_hom := glMatrixEquivEnd_isHomogeneous_one K (jnMatrix_mem_odd d))
      (h_nil := glMatrixEquivEnd_isNilpotent K (jnMatrix_isNilpotent K d))]
    exact (odd_nilpotent_same_evenGL_orbit_iff_jordanDegreeType K hx_odd (jnMatrix_mem_odd d)
      hx_nil (jnMatrix_isNilpotent K d)).mp ⟨g, hg⟩
  have htype₂ : _root_.Module.End.jordanDegreeType (prodGrading K (Fin m → K) (Fin n → K))
      (glMatrixEquivEnd K (Fin m) (Fin n) x)
      (glMatrixEquivEnd_isHomogeneous_one K hx_odd)
      (glMatrixEquivEnd_isNilpotent K hx_nil) = jnJordanDegreeType d' := by
    rw [← jnMatrix_jordanDegreeType K d'
      (h_hom := glMatrixEquivEnd_isHomogeneous_one K (jnMatrix_mem_odd d'))
      (h_nil := glMatrixEquivEnd_isNilpotent K (jnMatrix_isNilpotent K d'))]
    exact (odd_nilpotent_same_evenGL_orbit_iff_jordanDegreeType K hx_odd (jnMatrix_mem_odd d')
      hx_nil (jnMatrix_isNilpotent K d')).mp ⟨g', hg'⟩
  exact (canonical_jenkinsNakano_eq_of_jnJordanDegreeType_eq hd' hd
    (htype₂.symm.trans htype₁))

/-- All Jordan chains of `jnMatrix K d` have odd length iff `d.IsOddBlockType` holds. -/
theorem jnJordanDegreeType_all_odd_iff {m n : ℕ} (d : JenkinsNakanoData m n) :
    (∀ p ∈ jnJordanDegreeType d, Odd p.1) ↔ d.IsOddBlockType := by
  rw [d.isOddBlockType_iff]
  simp only [jnJordanDegreeType_def, Multiset.mem_add, Multiset.mem_map, Finset.mem_val,
    Finset.mem_univ, true_and, Multiset.mem_replicate]
  constructor
  · intro hall
    refine ⟨fun i ↦ ?_, ?_⟩
    · have hi := hall (jnBlockPair d i) (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩)))
      rw [jnBlockPair_def] at hi
      by_cases hc : ∃ p : Fin d.r₁, d.colBlock p = i <;>
        by_cases hr : ∃ q : Fin d.r₂, d.rowBlock q = i
      · simp only [hc, hr, ↓reduceIte] at hi
        rcases hi with ⟨w, hw⟩; omega
      · exact Or.inl ⟨hc, hr⟩
      · exact Or.inr ⟨hc, hr⟩
      · simp only [hc, hr, ↓reduceIte] at hi
        rcases hi with ⟨w, hw⟩; omega
    · by_contra hs
      have h2 := hall (2, 0) (Or.inl (Or.inl (Or.inr ⟨hs, rfl⟩)))
      rcases h2 with ⟨w, hw⟩; omega
  · rintro ⟨hdisj, hs⟩ p hp
    rcases hp with ((⟨i, rfl⟩ | ⟨hns, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩
    · rw [jnBlockPair_def]
      rcases hdisj i with ⟨hc, hr⟩ | ⟨hc, hr⟩
      · simp only [Set.mem_range] at hc hr
        simp only [hc, hr, ↓reduceIte]; exact ⟨d.k i, rfl⟩
      · simp only [Set.mem_range] at hc hr
        simp only [hc, hr, ↓reduceIte]; exact ⟨d.k i, rfl⟩
    · exact absurd hs hns
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩

end UniquenessAndOddBlockType

section ErratumCounterexample

/-- Over any field `K` with `(2 : K) ≠ 0`, `SL₁(K) × SL₁(K)` acts trivially by conjugation on
$\mathfrak{gl}(1|1)$, so the odd nilpotent matrix `Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ 2) 0 0`
is not `SL₁(K) × SL₁(K)`-conjugate to any Jenkins–Nakano representative `jnMatrix K d`, whereas it
is `GL₁(K) × GL₁(K)`-conjugate to a `jnMatrix K d`. -/
theorem sl_one_one_not_orbit_representative (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    let x : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K :=
      Matrix.fromBlocks 0 (Matrix.of fun _ _ ↦ (2 : K)) 0 0
    x ∈ blockMatrixGrading K (Fin 1) (Fin 1) 1 ∧
      IsNilpotent x ∧
      (∀ (d : JenkinsNakanoData 1 1)
          (g : Matrix.SpecialLinearGroup (Fin 1) K × Matrix.SpecialLinearGroup (Fin 1) K),
        conjByEvenGL K (Fin 1) (Fin 1) (g.1.toGL, g.2.toGL) x ≠ jnMatrix K d) ∧
      (∃ (d : JenkinsNakanoData 1 1)
          (g : Matrix.GeneralLinearGroup (Fin 1) K × Matrix.GeneralLinearGroup (Fin 1) K),
        conjByEvenGL K (Fin 1) (Fin 1) g x = jnMatrix K d) := by
  intro x
  have hx_odd : x ∈ blockMatrixGrading K (Fin 1) (Fin 1) 1 := by
    rw [mem_blockMatrixGrading_fromBlocks_one_iff]; exact ⟨rfl, rfl⟩
  have hx_nil : IsNilpotent x := ⟨2, by simp [x, sq, Matrix.fromBlocks_multiply]⟩
  have hsl_one : ∀ g : Matrix.SpecialLinearGroup (Fin 1) K, g.toGL = 1 := fun g ↦ by
    apply Units.ext
    ext i j
    fin_cases i; fin_cases j
    have hdet := g.2
    rw [Matrix.det_unique] at hdet
    simpa [Matrix.SpecialLinearGroup.toGL] using hdet
  refine ⟨hx_odd, hx_nil, fun d g heq ↦ ?_, exists_jenkinsNakano_orbit K hx_odd hx_nil⟩
  have h1 : (g.1.toGL, g.2.toGL) = (1 : GL (Fin 1) K × GL (Fin 1) K) :=
    Prod.ext (hsl_one g.1) (hsl_one g.2)
  rw [h1, conjByEvenGL_one, LieSuperalgebra.Equiv.refl_apply] at heq
  have hent := congrArg (fun M : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) K ↦
    M (.inl 0) (.inr 0)) heq
  simp only [x, jnMatrix_def, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, jnUpper_apply] at hent
  split_ifs at hent
  · have : (1 : K) = 0 := by
      have hsub := congrArg (fun a : K ↦ a - 1) hent
      ring_nf at hsub
      exact hsub
    exact one_ne_zero this
  · exact h2 hent

end ErratumCounterexample

end Papers.arxiv_2510_21477
