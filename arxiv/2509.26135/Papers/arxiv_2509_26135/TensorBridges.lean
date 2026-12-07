module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Demianowicz, "Progress in the study
   of the (non)existence of genuinely unextendible product bases", arXiv:2509.26135 (v3),
   https://arxiv.org/abs/2509.26135, DOI: https://doi.org/10.1007/s11128-026-05072-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import PaperLib.Combinatorics.SpectralGraph.SpectralSDP
public import Papers.arxiv_2509_26135.Defs

/-!
# Tensor-Product Bridges, 19-Vector UPB, and Qubit Impossibility

Formalization of Section II.A, binary/multipartite tensor-product equivalences, the equivalence
between `HasOR` and `PaperLib`'s `SimpleGraph.HasOrthogonalRep`, and qubit UPB/GUPB
impossibility from `arXiv:2509.26135v3` under standard Lean axioms.

## Source correspondence

* Section II, Section II.A, Eq. (1), CES orthocomplement non-converse,
  `SimpleGraph.HasOrthogonalRep` bridge (`hasOR_iff_hasOrthogonalRep`), and qubit UPB/GUPB
  impossibility in `GUPB-forbidden-induced-arXiv-v2.tex` (`arXiv:2509.26135v3`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open scoped InnerProductSpace TensorProduct
open Finset Module

/-! ### 1. Tensor-Product Bridges -/

/-- Canonical linear isometry `ℂ^d ⊗ ℂ^d ⊗ ℂ^d ≃ₗᵢ[ℂ] MultipartiteSpace 3 d`. -/
noncomputable def threeQuditEquiv (d : ℕ) : ThreeQuditTensor d ≃ₗᵢ[ℂ] MultipartiteSpace 3 d :=
  let b := EuclideanSpace.basisFun (Fin d) ℂ
  (((b.tensorProduct b).tensorProduct b).repr).trans <| LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    { toFun := fun p ↦ ![p.1.1, p.1.2, p.2], invFun := fun σ ↦ ((σ 0, σ 1), σ 2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl, right_inv := fun σ ↦ by ext m; fin_cases m <;> rfl }

@[simp]
theorem threeQuditEquiv_tmul (d : ℕ) (u v w : QuditSpace d) :
    threeQuditEquiv d (u ⊗ₜ[ℂ] v ⊗ₜ[ℂ] w) = productVec ![u, v, w] := by
  ext σ
  have h1 : (threeQuditEquiv d (u ⊗ₜ[ℂ] v ⊗ₜ[ℂ] w)).ofLp σ =
      ((((EuclideanSpace.basisFun (Fin d) ℂ).tensorProduct
        (EuclideanSpace.basisFun (Fin d) ℂ)).tensorProduct
          (EuclideanSpace.basisFun (Fin d) ℂ)).repr (u ⊗ₜ[ℂ] v ⊗ₜ[ℂ] w)).ofLp
            ((σ 0, σ 1), σ 2) := rfl
  rw [h1, OrthonormalBasis.tensorProduct_repr_tmul_apply,
    OrthonormalBasis.tensorProduct_repr_tmul_apply]
  simp only [EuclideanSpace.basisFun_repr, productVec_apply, Fin.prod_univ_three]; dsimp; ring

/-- Canonical linear equivalence `(⨂[ℂ] _ : Fin N, ℂ^d) ≃ₗ[ℂ] MultipartiteSpace N d`. -/
noncomputable def piQuditEquiv (N d : ℕ) : PiQuditTensor N d ≃ₗ[ℂ] MultipartiteSpace N d :=
  (_root_.Basis.piTensorProduct fun _ : Fin N ↦
    (EuclideanSpace.basisFun (Fin d) ℂ).toBasis).repr.trans
      (EuclideanSpace.basisFun (Fin N → Fin d) ℂ).toBasis.repr.symm

@[simp]
theorem piQuditEquiv_tprod (N d : ℕ) (φ : Fin N → QuditSpace d) :
    piQuditEquiv N d (PiTensorProduct.tprod ℂ φ) = productVec φ := by
  apply (EuclideanSpace.basisFun (Fin N → Fin d) ℂ).toBasis.repr.injective; ext σ
  rw [piQuditEquiv]; simp only [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    _root_.Basis.piTensorProduct_repr_tprod_apply]
  simp [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]

/-- Equivalence between `IsProductVec₃` and `IsProductVec` under `threeQuditEquiv d`. -/
theorem isProductVec₃_iff {d : ℕ} (ψ : ThreeQuditTensor d) :
    IsProductVec₃ ψ ↔ IsProductVec (threeQuditEquiv d ψ) := by
  refine ⟨fun ⟨u, v, w, h⟩ ↦ ⟨![u, v, w], h ▸ threeQuditEquiv_tmul d u v w⟩, fun ⟨φ, hφ⟩ ↦ ?_⟩
  refine ⟨φ 0, φ 1, φ 2, (threeQuditEquiv d).injective ?_⟩
  rw [hφ, threeQuditEquiv_tmul]; congr 1; ext m; fin_cases m <;> rfl

/-- Symmetry of `IsBiproductAcross` under subsystem complementation. -/
theorem isBiproductAcross_compl {N d : ℕ} (S : Finset (Fin N)) (ψ : MultipartiteSpace N d) :
    IsBiproductAcross (Sᶜ : Finset (Fin N)) ψ ↔ IsBiproductAcross S ψ := by
  suffices ∀ T : Finset (Fin N),
      IsBiproductAcross T ψ → IsBiproductAcross (Tᶜ : Finset (Fin N)) ψ from
    ⟨fun h ↦ compl_compl S ▸ this (Sᶜ : Finset (Fin N)) h, this S⟩
  rintro T ⟨u, w, rfl⟩
  exact ⟨w, WithLp.toLp 2 fun τ ↦ u.ofLp fun m ↦ τ ⟨m.1, by simp [m.2]⟩,
    by ext σ; simp [biproductVec_apply, mul_comm]⟩

/-- Linear isometry identifying a single-party space with `SubpartySpace {m} d`. -/
noncomputable def subpartySingleEquiv {N : ℕ} (m : Fin N) (d : ℕ) :
    QuditSpace d ≃ₗᵢ[ℂ] SubpartySpace ({m} : Finset (Fin N)) d :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    { toFun := fun s _ ↦ s, invFun := fun τ ↦ τ ⟨m, mem_singleton_self m⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun τ ↦ by ext ⟨x, hx⟩; cases mem_singleton.mp hx; rfl }

/-- Image of a local vector under `subpartySingleEquiv` is `subpartyProductVec {m}`. -/
theorem subpartySingleEquiv_ket {N : ℕ} (m : Fin N) (d : ℕ) (φ : Fin N → QuditSpace d) :
    subpartySingleEquiv m d (φ m) = subpartyProductVec ({m} : Finset (Fin N)) φ := by
  ext τ; change (φ m).ofLp (τ ⟨m, mem_singleton_self m⟩) = ∏ x ∈ univ, (φ x.1).ofLp (τ x)
  rw [show (univ : Finset ↥({m} : Finset (Fin N))) = {⟨m, mem_singleton_self m⟩} from by
    ext ⟨x, hx⟩; simp [Subtype.ext_iff, mem_singleton.mp hx], prod_singleton]

private theorem exists_singleSubpartyEquiv {N : ℕ} (m : Fin N) {T : Finset (Fin N)}
    (hT : ({m} : Finset (Fin N)) = T) (d : ℕ) :
    ∃ s : QuditSpace d ≃ₗ[ℂ] SubpartySpace T d,
      ∀ (u : QuditSpace d) (τ : ↥T → Fin d), (s u).ofLp τ = u.ofLp (τ ⟨m, hT ▸ by simp⟩) := by
  subst hT; exact ⟨(subpartySingleEquiv m d).toLinearEquiv, fun _ _ ↦ rfl⟩

private theorem exists_twoQuditSubpartyEquiv {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    {T : Finset (Fin N)} (hT : ({i, j} : Finset (Fin N)) = T) (d : ℕ) :
    ∃ e : (QuditSpace d ⊗[ℂ] QuditSpace d) ≃ₗ[ℂ] SubpartySpace T d,
      ∀ (u v : QuditSpace d) (τ : ↥T → Fin d),
        (e (u ⊗ₜ[ℂ] v)).ofLp τ = u.ofLp (τ ⟨i, hT ▸ by simp⟩) * v.ofLp (τ ⟨j, hT ▸ by simp⟩) := by
  subst hT; let b := EuclideanSpace.basisFun (Fin d) ℂ
  let e0 : (QuditSpace d ⊗[ℂ] QuditSpace d) ≃ₗᵢ[ℂ] SubpartySpace ({i, j} : Finset (Fin N)) d :=
    ((b.tensorProduct b).repr).trans <| LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
      { toFun := fun p m ↦ if m.1 = i then p.1 else p.2
        invFun := fun τ ↦ (τ ⟨i, by simp⟩, τ ⟨j, by simp⟩)
        left_inv := fun ⟨_, _⟩ ↦ by simp [hij.symm]
        right_inv := fun τ ↦ by
          ext ⟨x, hx⟩; rcases mem_insert.mp hx with rfl | hx'
          · simp
          · cases mem_singleton.mp hx'; simp [hij.symm] }
  refine ⟨e0.toLinearEquiv, fun u v τ ↦ ?_⟩
  have h1 : (e0.toLinearEquiv (u ⊗ₜ[ℂ] v)).ofLp τ =
      ((b.tensorProduct b).repr (u ⊗ₜ[ℂ] v)).ofLp (τ ⟨i, by simp⟩, τ ⟨j, by simp⟩) := rfl
  rw [h1, OrthonormalBasis.tensorProduct_repr_tmul_apply,
    EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_repr, mul_comm]

/-- Equivalence between `IsBiproductVec₃` and `IsBiproductVec` under `threeQuditEquiv d`. -/
theorem isBiproductVec₃_iff {d : ℕ} (ψ : ThreeQuditTensor d) :
    IsBiproductVec₃ ψ ↔ IsBiproductVec (threeQuditEquiv d ψ) := by
  have haddL : ∀ (S : Finset (Fin 3)) (u₁ u₂ : SubpartySpace S d) w,
      biproductVec S (u₁ + u₂) w = biproductVec S u₁ w + biproductVec S u₂ w :=
    fun _ _ _ _ ↦ by ext; simp [biproductVec_apply, add_mul]
  have haddR : ∀ (S : Finset (Fin 3)) u (w₁ w₂ : SubpartySpace (Sᶜ : Finset (Fin 3)) d),
      biproductVec S u (w₁ + w₂) = biproductVec S u w₁ + biproductVec S u w₂ :=
    fun _ _ _ _ ↦ by ext; simp [biproductVec_apply, mul_add]
  obtain ⟨e₁₂, he₁₂⟩ := exists_twoQuditSubpartyEquiv (by decide : (0 : Fin 3) ≠ 1) rfl d
  obtain ⟨e₂₃, he₂₃⟩ := exists_twoQuditSubpartyEquiv (by decide : (1 : Fin 3) ≠ 2)
    (by decide : ({1, 2} : Finset (Fin 3)) = ({0} : Finset (Fin 3))ᶜ) d
  obtain ⟨e₁₃, he₁₃⟩ := exists_twoQuditSubpartyEquiv (by decide : (0 : Fin 3) ≠ 2)
    (by decide : ({0, 2} : Finset (Fin 3)) = ({1} : Finset (Fin 3))ᶜ) d
  obtain ⟨s₀, hs₀⟩ := exists_singleSubpartyEquiv (0 : Fin 3) rfl d
  obtain ⟨s₁, hs₁⟩ := exists_singleSubpartyEquiv (1 : Fin 3) rfl d
  obtain ⟨s₂, hs₂⟩ := exists_singleSubpartyEquiv (2 : Fin 3)
    (by decide : ({2} : Finset (Fin 3)) = ({0, 1} : Finset (Fin 3))ᶜ) d
  have eq01 : ∀ φ₁₂ w, threeQuditEquiv d (φ₁₂ ⊗ₜ[ℂ] w) = biproductVec {0, 1} (e₁₂ φ₁₂) (s₂ w) :=
    fun φ₁₂ w ↦ by induction φ₁₂ using TensorProduct.inductionOn with
    | tmul u v => ext σ; rw [threeQuditEquiv_tmul, productVec_apply, Fin.prod_univ_three,
        biproductVec_apply, he₁₂, hs₂]; dsimp
    | add _ _ hx hy => rw [TensorProduct.add_tmul, map_add, map_add, haddL, hx, hy]
  have eq0 : ∀ u φ₂₃, threeQuditEquiv d ((TensorProduct.assocIsometry ℂ _ _ _).symm
      (u ⊗ₜ[ℂ] φ₂₃)) = biproductVec {0} (s₀ u) (e₂₃ φ₂₃) := fun u φ₂₃ ↦ by
    induction φ₂₃ using TensorProduct.inductionOn with
    | tmul _ _ => ext σ; rw [TensorProduct.assocIsometry_symm_apply, TensorProduct.assoc_symm_tmul,
        threeQuditEquiv_tmul, productVec_apply, Fin.prod_univ_three, biproductVec_apply,
        hs₀, he₂₃]; dsimp; ring
    | add _ _ hx hy => rw [TensorProduct.tmul_add, map_add, map_add, map_add, haddR, hx, hy]
  have eq1 : ∀ v φ₁₃, threeQuditEquiv d (swap12ThreeQudit d
      ((TensorProduct.assocIsometry ℂ _ _ _).symm (v ⊗ₜ[ℂ] φ₁₃))) =
      biproductVec {1} (s₁ v) (e₁₃ φ₁₃) := fun v φ₁₃ ↦ by
    induction φ₁₃ using TensorProduct.inductionOn with
    | tmul _ _ => ext σ; rw [TensorProduct.assocIsometry_symm_apply, TensorProduct.assoc_symm_tmul,
        swap12ThreeQudit_tmul, threeQuditEquiv_tmul, productVec_apply, Fin.prod_univ_three,
        biproductVec_apply, hs₁, he₁₃]; dsimp; ring
    | add _ _ hx hy =>
      rw [TensorProduct.tmul_add, map_add, map_add, map_add, map_add, haddR, hx, hy]
  have hbij : ∀ {A B : Type} (S : Finset (Fin 3)) (f : A ≃ SubpartySpace S d)
      (g : B ≃ SubpartySpace (Sᶜ : Finset (Fin 3)) d) (op : A → B → ThreeQuditTensor d),
      (∀ a b, threeQuditEquiv d (op a b) = biproductVec S (f a) (g b)) →
      ((∃ a b, ψ = op a b) ↔ IsBiproductAcross S (threeQuditEquiv d ψ)) :=
    fun _ f g _ heq ↦ ⟨fun ⟨a, b, h⟩ ↦ ⟨f a, g b, h ▸ heq a b⟩, fun ⟨u, w, h⟩ ↦
      ⟨f.symm u, g.symm w, (threeQuditEquiv d).injective
        (by rw [h, heq, f.apply_symm_apply, g.apply_symm_apply])⟩⟩
  have h01 := hbij {0, 1} e₁₂.toEquiv s₂.toEquiv (· ⊗ₜ[ℂ] ·) eq01
  have h0 := hbij {0} s₀.toEquiv e₂₃.toEquiv
    (fun u φ₂₃ ↦ (TensorProduct.assocIsometry ℂ _ _ _).symm (u ⊗ₜ[ℂ] φ₂₃)) eq0
  have h1 := hbij {1} s₁.toEquiv e₁₃.toEquiv
    (fun v φ₁₃ ↦ swap12ThreeQudit d ((TensorProduct.assocIsometry ℂ _ _ _).symm (v ⊗ₜ[ℂ] φ₁₃))) eq1
  refine ⟨fun h ↦ h.elim (fun hA ↦ ⟨⟨{0, 1}, by decide, by decide⟩, h01.mp hA⟩) fun hBC ↦
    hBC.elim (fun hB ↦ ⟨⟨{0}, by decide, by decide⟩, h0.mp hB⟩)
      fun hC ↦ ⟨⟨{1}, by decide, by decide⟩, h1.mp hC⟩, fun ⟨P, hP⟩ ↦ ?_⟩
  have dir : ∀ {S : Finset (Fin 3)}, IsBiproductAcross S (threeQuditEquiv d ψ) →
      S = {0} ∨ S = {1} ∨ S = {0, 1} → IsBiproductVec₃ ψ := by
    rintro S hS (rfl | rfl | rfl)
    exacts [Or.inr (Or.inl (h0.mpr hS)), Or.inr (Or.inr (h1.mpr hS)), Or.inl (h01.mpr hS)]
  have hc : ∀ S : Finset (Fin 3), S.Nonempty → (Sᶜ : Finset (Fin 3)).Nonempty →
      (S = {0} ∨ S = {1} ∨ S = {0, 1}) ∨ ((Sᶜ : Finset (Fin 3)) = {0} ∨
        (Sᶜ : Finset (Fin 3)) = {1} ∨ (Sᶜ : Finset (Fin 3)) = {0, 1}) := by decide
  exact (hc P.left P.left_nonempty P.compl_nonempty).elim (dir hP)
    (dir ((isBiproductAcross_compl P.left (threeQuditEquiv d ψ)).mpr hP))

/-- Cardinality preservation under `threeQuditEquiv d`. -/
@[simp]
theorem ncard_threeQuditEquiv_image (d : ℕ) (B : Set (ThreeQuditTensor d)) :
    (threeQuditEquiv d '' B).ncard = B.ncard :=
  Set.ncard_image_of_injective B (threeQuditEquiv d).injective

private theorem transfer_upb_equiv {d : ℕ} (B : Set (ThreeQuditTensor d))
    (Q₃ : ThreeQuditTensor d → Prop) (Q : MultipartiteSpace 3 d → Prop)
    (hQ : ∀ ψ, Q₃ ψ ↔ Q (threeQuditEquiv d ψ)) :
    ((∀ ψ ∈ B, ψ ≠ 0 ∧ IsProductVec₃ ψ) ∧ B.Pairwise (fun ψ₁ ψ₂ ↦ ⟪ψ₁, ψ₂⟫_ℂ = 0) ∧
      Submodule.span ℂ B ≠ ⊤ ∧ ¬ ∃ ψ, ψ ≠ 0 ∧ Q₃ ψ ∧ ∀ b ∈ B, ⟪b, ψ⟫_ℂ = 0) ↔
    ((∀ ψ ∈ threeQuditEquiv d '' B, ψ ≠ 0 ∧ IsProductVec ψ) ∧
      (threeQuditEquiv d '' B).Pairwise (fun ψ₁ ψ₂ ↦ ⟪ψ₁, ψ₂⟫_ℂ = 0) ∧
      Submodule.span ℂ (threeQuditEquiv d '' B) ≠ ⊤ ∧
      ¬ ∃ ψ, ψ ≠ 0 ∧ Q ψ ∧ ∀ b ∈ threeQuditEquiv d '' B, ⟪b, ψ⟫_ℂ = 0) := by
  let e := threeQuditEquiv d
  have hsp : Submodule.span ℂ (e '' B) = ⊤ ↔ Submodule.span ℂ B = ⊤ := by
    change Submodule.span ℂ (e.toLinearEquiv.toLinearMap '' B) = ⊤ ↔ _; rw [← Submodule.map_span]
    exact ⟨fun h ↦ Submodule.map_injective_of_injective e.injective
      (by rw [h, Submodule.map_top, LinearEquiv.range]),
      fun h ↦ by rw [h, Submodule.map_top, LinearEquiv.range]⟩
  refine ⟨fun ⟨hp, ho, hpr, hu⟩ ↦ ⟨?_, ?_, mt hsp.mp hpr, ?_⟩,
    fun ⟨hp, ho, hpr, hu⟩ ↦ ⟨?_, ?_, mt hsp.mpr hpr, ?_⟩⟩
  · exact fun _ ⟨ψ, hψ, hEq⟩ ↦
      ⟨hEq ▸ by simpa [e] using (hp ψ hψ).1, hEq ▸ (isProductVec₃_iff ψ).mp (hp ψ hψ).2⟩
  · rintro _ ⟨ψ₁, h₁, rfl⟩ _ ⟨ψ₂, h₂, rfl⟩ hne; change ⟪e ψ₁, e ψ₂⟫_ℂ = 0
    rw [LinearIsometryEquiv.inner_map_map]; exact ho h₁ h₂ fun h ↦ hne (congrArg e h)
  · rintro ⟨ψ, hne, hq, horth⟩
    refine hu ⟨e.symm ψ, by simpa [e] using hne, (hQ _).mpr (by simpa [e] using hq), fun b hb ↦ ?_⟩
    have h := horth (e b) ⟨b, hb, rfl⟩
    rwa [← e.apply_symm_apply ψ, LinearIsometryEquiv.inner_map_map] at h
  · exact fun ψ hψ ↦ ⟨fun h0 ↦ (hp (e ψ) ⟨ψ, hψ, rfl⟩).1 (by simp [h0]),
      (isProductVec₃_iff ψ).mpr (hp (e ψ) ⟨ψ, hψ, rfl⟩).2⟩
  · intro ψ₁ h₁ ψ₂ h₂ hne; rw [← LinearIsometryEquiv.inner_map_map e]
    exact ho ⟨ψ₁, h₁, rfl⟩ ⟨ψ₂, h₂, rfl⟩ (e.injective.ne hne)
  · rintro ⟨ψ, hne, hq, horth⟩
    refine hu ⟨e ψ, by simpa [e] using hne, (hQ ψ).mp hq, ?_⟩
    rintro _ ⟨b, hb, rfl⟩; rw [LinearIsometryEquiv.inner_map_map]; exact horth b hb

/-- Equivalence between `IsUPB₃` and `IsUPB` on the image under `threeQuditEquiv d`. -/
theorem isUPB₃_iff_isUPB_image {d : ℕ} (B : Set (ThreeQuditTensor d)) :
    IsUPB₃ B ↔ IsUPB (threeQuditEquiv d '' B) :=
  transfer_upb_equiv B IsProductVec₃ IsProductVec fun _ ↦ isProductVec₃_iff _

/-- Equivalence between `IsGUPB₃` and `IsGUPB` on the image under `threeQuditEquiv d`. -/
theorem isGUPB₃_iff_isGUPB_image {d : ℕ} (B : Set (ThreeQuditTensor d)) :
    IsGUPB₃ B ↔ IsGUPB (threeQuditEquiv d '' B) :=
  transfer_upb_equiv B IsBiproductVec₃ IsBiproductVec fun _ ↦ isBiproductVec₃_iff _

/-! ### 2. The 19-Vector Three-Qutrit UPB, Qubit Impossibility, and CES Non-Converse -/

/-- The 19 local qutrit triples defining the exemplary three-qutrit UPB with stopper state. -/
noncomputable def exampleUPB19Tuple (j : Fin 19) : Fin 3 → QuditSpace 3 :=
  let p := (![(false, true), (true, false), (true, true)] : Fin 3 → Bool × Bool)
    ⟨j.1 % 3, Nat.mod_lt _ (by decide)⟩
  let φ := if p.1 then ket3 0 1 (-1) else ket3 0 1 1
  let ψ := if p.2 then ket3 1 (-1) 0 else ket3 1 1 0
  match j.1 / 3 with
  | 0 => ![φ, ket3 1 0 0, ψ] | 1 => ![φ, ψ, ket3 0 0 1] | 2 => ![ket3 0 0 1, φ, ψ]
  | 3 => ![ψ, ket3 0 0 1, φ] | 4 => ![ψ, φ, ket3 1 0 0] | 5 => ![ket3 1 0 0, ψ, φ]
  | _ => ![ket3 1 1 1, ket3 1 1 1, ket3 1 1 1]

/-- The 19-element exemplary UPB in `MultipartiteSpace 3 3`. -/
noncomputable def exampleUPB19 : Set (MultipartiteSpace 3 3) :=
  Set.range fun j ↦ productVec (exampleUPB19Tuple j)

private theorem exampleUPB19Tuple_ne_zero (j : Fin 19) (m : Fin 3) :
    exampleUPB19Tuple j m ≠ 0 := by
  fin_cases j <;> fin_cases m <;> simp [exampleUPB19Tuple, ket3_eq_zero_iff]

private theorem exampleUPB19Tuple_orth {j₁ j₂ : Fin 19} (h : j₁ ≠ j₂) :
    ⟪productVec (exampleUPB19Tuple j₁), productVec (exampleUPB19Tuple j₂)⟫_ℂ = 0 := by
  suffices ∀ a b : Fin 19, a < b →
      ⟪productVec (exampleUPB19Tuple a), productVec (exampleUPB19Tuple b)⟫_ℂ = 0 by
    rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
    · exact this j₁ j₂ hlt
    · exact (h rfl).elim
    · rw [← inner_conj_symm, this j₂ j₁ hgt, map_zero]
  intro a b hab; rw [inner_productVec, Fin.prod_univ_three]
  fin_cases a <;> fin_cases b <;> first | omega | simp [exampleUPB19Tuple, inner_ket3]

private theorem inner_ket3_vec (a b c : ℂ) (v : QuditSpace 3) :
    ⟪ket3 a b c, v⟫_ℂ = star a * v.ofLp 0 + star b * v.ofLp 1 + star c * v.ofLp 2 := by
  have hv : v = ket3 (v.ofLp 0) (v.ofLp 1) (v.ofLp 2) := by ext i; fin_cases i <;> rfl
  conv_lhs => rw [hv]; exact inner_ket3 a b c (v.ofLp 0) (v.ofLp 1) (v.ofLp 2)

private def BlockProp (p₁ p₂ q₁ q₂ : ℂ) : Prop :=
  (p₁ = 0 ∧ p₂ = 0) ∨ (q₁ = 0 ∧ q₂ = 0) ∨ (p₁ = p₂ ∧ q₁ = q₂)

private theorem symm_block {p₁ p₂ q₁ q₂ : ℂ} (h : BlockProp p₁ p₂ q₁ q₂) :
    BlockProp q₂ q₁ p₂ p₁ :=
  h.elim (fun ⟨h1, h2⟩ ↦ Or.inr (Or.inl ⟨h2, h1⟩)) fun hr ↦
    hr.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩) fun ⟨h1, h2⟩ ↦ Or.inr (Or.inr ⟨h2.symm, h1.symm⟩)

private theorem block_phi_psi_cases {z x₁ x₂ y₀ y₁ : ℂ} (hz : z ≠ 0)
    (h1 : z * ((x₁ + x₂) * (y₀ - y₁)) = 0) (h2 : z * ((x₁ - x₂) * (y₀ + y₁)) = 0)
    (h3 : z * ((x₁ - x₂) * (y₀ - y₁)) = 0) : BlockProp x₁ x₂ y₀ y₁ := by
  have h01 := (mul_eq_zero.mp h1).resolve_left hz
  by_cases hx : x₁ = x₂
  · subst hx; exact (mul_eq_zero.mp h01).elim
      (fun hx0 ↦ Or.inl ⟨by linear_combination hx0 / 2, by linear_combination hx0 / 2⟩)
      (fun hy ↦ Or.inr (Or.inr ⟨rfl, sub_eq_zero.mp hy⟩))
  · have ha :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hz)).resolve_left (sub_ne_zero.mpr hx)
    have hs :=
      (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left hz)).resolve_left (sub_ne_zero.mpr hx)
    exact Or.inr (Or.inl ⟨by linear_combination (ha + hs) / 2, by linear_combination (ha - hs) / 2⟩)

private theorem no_upb19_branch {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : ℂ}
    (hb : ¬ (b₀ = 0 ∧ b₁ = 0 ∧ b₂ = 0)) (hc : ¬ (c₀ = 0 ∧ c₁ = 0 ∧ c₂ = 0))
    (hsum : a₀ + a₁ + a₂ = 0) (ha12 : a₁ ≠ a₂) (ha2 : a₂ ≠ 0)
    (hf1 : b₀ ≠ 0 → BlockProp a₁ a₂ c₀ c₁) (hf2 : c₂ ≠ 0 → BlockProp a₁ a₂ b₀ b₁)
    (hf3 : a₂ ≠ 0 → BlockProp b₁ b₂ c₀ c₁) (hf4 : b₂ ≠ 0 → BlockProp c₁ c₂ a₀ a₁) : False := by
  have hna01 : ¬ (a₀ = 0 ∧ a₁ = 0) := fun ⟨h0, h1⟩ ↦ ha2 (by linear_combination hsum - h0 - h1)
  have hbp : ∀ {x₁ x₂ y₁ y₂ : ℂ}, ¬ (x₁ = 0 ∧ x₂ = 0) → x₁ ≠ x₂ →
      BlockProp x₁ x₂ y₁ y₂ → y₁ = 0 ∧ y₂ = 0 := fun hnz hne h ↦
    h.elim (fun h' ↦ (hnz h').elim) (fun h' ↦ h'.elim id fun h'' ↦ (hne h''.1).elim)
  have hna12 : ¬ (a₁ = 0 ∧ a₂ = 0) := fun ⟨_, h2⟩ ↦ ha2 h2
  have hb0 : b₀ = 0 := by_contra fun hb0 ↦
    let hc0 := hbp hna12 ha12 (hf1 hb0)
    hb0 (hbp hna12 ha12 (hf2 fun hc2 ↦ hc ⟨hc0.1, hc0.2, hc2⟩)).1
  have hc2 : c₂ = 0 := by_contra fun hc2 ↦
    let hb01 := hbp hna12 ha12 (hf2 hc2)
    have hb2 : b₂ ≠ 0 := fun h ↦ hb ⟨hb01.1, hb01.2, h⟩
    let hc01 := hbp (fun ⟨_, h⟩ ↦ hb2 h) (fun h ↦ hb2 (h.symm.trans hb01.2)) (hf3 ha2)
    hna01 (hbp (fun ⟨_, h⟩ ↦ hc2 h) (fun h ↦ hc2 (h.symm.trans hc01.2)) (hf4 hb2))
  rcases hf3 ha2 with h | h | ⟨hb12, hc01⟩
  · exact hb ⟨hb0, h.1, h.2⟩
  · exact hc ⟨h.1, h.2, hc2⟩
  · have hb2 : b₂ ≠ 0 := fun h ↦ hb ⟨hb0, hb12.trans h, h⟩
    have hc1 : c₁ ≠ 0 := fun h ↦ hc ⟨hc01.trans h, h, hc2⟩
    exact hna01 (hbp (fun ⟨h, _⟩ ↦ hc1 h) (fun h ↦ hc1 (h.trans hc2)) (hf4 hb2))

private theorem no_upb19_full {a b c : Fin 3 → ℂ}
    (ha : ¬ (a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0)) (hb : ¬ (b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 0))
    (hc : ¬ (c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0)) (hsum : a 0 + a 1 + a 2 = 0)
    (f1a : b 0 ≠ 0 → BlockProp (a 1) (a 2) (c 0) (c 1))
    (f1b : c 0 ≠ 0 → BlockProp (b 1) (b 2) (a 0) (a 1))
    (f1c : a 0 ≠ 0 → BlockProp (c 1) (c 2) (b 0) (b 1))
    (f2a : c 2 ≠ 0 → BlockProp (a 1) (a 2) (b 0) (b 1))
    (f2b : a 2 ≠ 0 → BlockProp (b 1) (b 2) (c 0) (c 1))
    (f2c : b 2 ≠ 0 → BlockProp (c 1) (c 2) (a 0) (a 1)) : False := by
  by_cases h : a 1 ≠ a 2 ∧ a 2 ≠ 0
  · exact no_upb19_branch hb hc hsum h.1 h.2 f1a f2a f2b f2c
  · have ha0 : a 1 ≠ a 0 ∧ a 0 ≠ 0 := by
      by_cases h2 : a 2 = 0
      · have h0 : a 0 ≠ 0 := fun h0 ↦ ha ⟨h0, by linear_combination hsum - h0 - h2, h2⟩
        exact ⟨fun h10 ↦ h0 (by linear_combination (hsum - h10 - h2) / 2), h0⟩
      · have h12 : a 1 = a 2 := not_not.mp fun hne ↦ h ⟨hne, h2⟩
        exact ⟨fun h10 ↦ h2 (by linear_combination (hsum + h10 - 2 * h12) / 3),
          fun h0 ↦ h2 (by linear_combination (hsum - h0 - h12) / 2)⟩
    exact no_upb19_branch (a₀ := a 2) (a₁ := a 1) (a₂ := a 0) (b₀ := b 2) (b₁ := b 1) (b₂ := b 0)
      (c₀ := c 2) (c₁ := c 1) (c₂ := c 0) (fun ⟨h2, h1, h0⟩ ↦ hb ⟨h0, h1, h2⟩)
      (fun ⟨h2, h1, h0⟩ ↦ hc ⟨h0, h1, h2⟩) (by linear_combination hsum) ha0.1 ha0.2
      (symm_block ∘ f2c) (symm_block ∘ f1b) (symm_block ∘ f1c) (symm_block ∘ f1a)

private theorem span_range_ne_top_of_lt {E : Type*} [AddCommGroup E] [Module ℂ E]
    {k : ℕ} (v : Fin k → E) (hlt : k < Module.finrank ℂ E) :
    Submodule.span ℂ (Set.range v) ≠ ⊤ := fun htop ↦ by
  classical
  have hle := finrank_span_le_card (R := ℂ) (Set.range v)
  have hc : (Set.range v).toFinset.card ≤ k := by simpa using card_image_le (s := univ) (f := v)
  rw [htop, finrank_top] at hle; omega

/-- Tuple-indexed UPB property of the 19-vector three-qutrit UPB. -/
theorem isIndexedUPB_exampleUPB19Tuple : IsIndexedUPB exampleUPB19Tuple := by
  refine ⟨exampleUPB19Tuple_ne_zero, fun _ _ h ↦ exampleUPB19Tuple_orth h,
    span_range_ne_top_of_lt _ (by simp [finrank_euclideanSpace]), ?_⟩
  rintro ⟨ψ, hne, horth⟩
  let x : Fin 3 → Fin 3 → ℂ := fun m i ↦ (ψ m).ofLp i
  have hx : ∀ m : Fin 3, ¬ (x m 0 = 0 ∧ x m 1 = 0 ∧ x m 2 = 0) :=
    fun m ⟨h0, h1, h2⟩ ↦ hne m (by ext i; fin_cases i; exacts [h0, h1, h2])
  let ev : ∀ (k : Fin 19) (r : ℂ), (⟪exampleUPB19Tuple k 0, ψ 0⟫_ℂ *
      ⟪exampleUPB19Tuple k 1, ψ 1⟫_ℂ * ⟪exampleUPB19Tuple k 2, ψ 2⟫_ℂ = r) → r = 0 :=
    fun k _ hr ↦ by have h := horth k; rw [inner_productVec, Fin.prod_univ_three] at h; exact hr ▸ h
  have hF1 : ∀ m : Fin 3, x (m + 1) 0 ≠ 0 →
      BlockProp (x m 1) (x m 2) (x (m + 2) 0) (x (m + 2) 1) := fun m hz ↦ by
    refine block_phi_psi_cases hz (ev (![0, 12, 15] m) _ ?_) (ev (![1, 13, 16] m) _ ?_)
      (ev (![2, 14, 17] m) _ ?_) <;>
      (fin_cases m <;> · simp [exampleUPB19Tuple, inner_ket3_vec, x]; ring)
  have hF2 : ∀ m : Fin 3, x (m + 2) 2 ≠ 0 →
      BlockProp (x m 1) (x m 2) (x (m + 1) 0) (x (m + 1) 1) := fun m hz ↦ by
    refine block_phi_psi_cases hz (ev (![3, 6, 9] m) _ ?_) (ev (![4, 7, 10] m) _ ?_)
      (ev (![5, 8, 11] m) _ ?_) <;>
      (fin_cases m <;> · simp [exampleUPB19Tuple, inner_ket3_vec, x]; ring)
  have hstop : (x 0 0 + x 0 1 + x 0 2) * (x 1 0 + x 1 1 + x 1 2) *
      (x 2 0 + x 2 1 + x 2 2) = 0 := ev 18 _ (by simp [exampleUPB19Tuple, inner_ket3_vec, x])
  exact (mul_eq_zero.mp hstop).elim
    (fun h01 ↦ (mul_eq_zero.mp h01).elim
      (fun hm ↦ no_upb19_full (hx 0) (hx 1) (hx 2) hm
        (hF1 0) (hF1 1) (hF1 2) (hF2 0) (hF2 1) (hF2 2))
      (fun hm ↦ no_upb19_full (hx 1) (hx 2) (hx 0) hm
        (hF1 1) (hF1 2) (hF1 0) (hF2 1) (hF2 2) (hF2 0)))
    (fun hm ↦ no_upb19_full (hx 2) (hx 0) (hx 1) hm
      (hF1 2) (hF1 0) (hF1 1) (hF2 2) (hF2 0) (hF2 1))

/-- The exemplary three-qutrit UPB `exampleUPB19` has cardinality `19`. -/
theorem exampleUPB19_ncard : exampleUPB19.ncard = 19 := by
  have hinj : Function.Injective (fun j ↦ productVec (exampleUPB19Tuple j)) := fun j₁ j₂ hEq ↦ by
    by_contra hne; have h0 := exampleUPB19Tuple_orth hne; dsimp at hEq
    rw [hEq, inner_self_eq_zero] at h0
    rcases (productVec_eq_zero_iff _).mp h0 with ⟨m, hm⟩; exact exampleUPB19Tuple_ne_zero j₂ m hm
  rw [show exampleUPB19 = (fun j ↦ productVec (exampleUPB19Tuple j)) '' Set.univ by
      simp [exampleUPB19], Set.ncard_image_of_injective Set.univ hinj, Set.ncard_univ,
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- Verification that `exampleUPB19` is an unextendible product basis in `MultipartiteSpace 3 3`. -/
theorem isUPB_exampleUPB19 : IsUPB exampleUPB19 := by
  obtain ⟨hne, horth, hproper, hunext⟩ := isIndexedUPB_exampleUPB19Tuple
  refine ⟨fun _ ⟨j, hj⟩ ↦ hj ▸ ⟨by rw [ne_eq, productVec_eq_zero_iff, not_exists]; exact hne j,
      ⟨exampleUPB19Tuple j, rfl⟩⟩,
    fun _ ⟨j₁, h₁⟩ _ ⟨j₂, h₂⟩ hneVec ↦ h₁ ▸ h₂ ▸
      horth j₁ j₂ fun h ↦ hneVec (h₁ ▸ h₂ ▸ congrArg (fun i ↦ productVec (exampleUPB19Tuple i)) h),
    hproper, fun ⟨ψ, hψne, ⟨φ, hφ⟩, hψorth⟩ ↦ ?_⟩
  subst hφ; rw [ne_eq, productVec_eq_zero_iff, not_exists] at hψne
  exact hunext ⟨φ, hψne, fun j ↦ hψorth _ ⟨j, rfl⟩⟩

/-- Verification that `threeQuditEquiv 3 ⁻¹' exampleUPB19` is a 19-element `IsUPB₃`. -/
theorem isUPB₃_preimage_exampleUPB19 :
    IsUPB₃ (threeQuditEquiv 3 ⁻¹' exampleUPB19) ∧
      (threeQuditEquiv 3 ⁻¹' exampleUPB19).ncard = 19 := by
  have himg := Set.image_preimage_eq exampleUPB19 (threeQuditEquiv 3).surjective
  exact ⟨(isUPB₃_iff_isUPB_image _).mpr (by rw [himg]; exact isUPB_exampleUPB19),
    by rw [← ncard_threeQuditEquiv_image 3, himg, exampleUPB19_ncard]⟩

private theorem mem_orth_span_image {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} (S : Finset ι) (f : ι → E) (x : E) :
    x ∈ (Submodule.span ℂ (f '' (S : Set ι)))ᗮ ↔ ∀ i ∈ S, ⟪f i, x⟫_ℂ = 0 := by
  rw [Submodule.mem_orthogonal]
  refine ⟨fun h i hi ↦ h _ (Submodule.subset_span ⟨i, mem_coe.mpr hi, rfl⟩), fun h _ hy ↦
    Submodule.span_induction (fun _ ⟨i, hi, he⟩ ↦ he ▸ h i (mem_coe.mp hi)) (by simp)
      (fun _ _ _ _ h1 h2 ↦ by rw [inner_add_left, h1, h2, add_zero])
      (fun _ _ _ h1 ↦ by rw [inner_smul_left, h1, mul_zero]) hy⟩

private def SameOrOrthRay (u v : QuditSpace 2) : Prop := ProjEq u v ∨ ⟪u, v⟫_ℂ = 0

private theorem sameOrOrthRay_trans {u v w : QuditSpace 2} (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (huv : SameOrOrthRay u v) (hvw : SameOrOrthRay v w) : SameOrOrthRay u w := by
  rcases huv with hp1 | ho1
  · exact hvw.elim (Or.inl ∘ hp1.trans) (Or.inr ∘ hp1.inner_left_eq_zero_iff.mpr)
  · rcases hvw with hp2 | ho2
    · exact Or.inr (hp2.inner_right_eq_zero_iff.mp ho1)
    · refine Or.inl (projEq_of_finrank_le_one (W := (Submodule.span ℂ {v})ᗮ) ?_ ?_ ?_ hu hw)
      · have htot := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ {v})
        have hsp : Module.finrank ℂ (Submodule.span ℂ {v}) = 1 := finrank_span_singleton hv
        have h2 : Module.finrank ℂ (QuditSpace 2) = 2 := by simp [finrank_euclideanSpace]
        omega
      · rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact inner_eq_zero_symm.mp ho1
      · rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact ho2

private theorem exists_orth_of_card_lt_finrank {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {ι : Type*} (S : Finset ι) (w : ι → H)
    (hcard : S.card < Module.finrank ℂ H) : ∃ w₀ : H, w₀ ≠ 0 ∧ ∀ i ∈ S, ⟪w i, w₀⟫_ℂ = 0 := by
  classical
  have h1 := finrank_span_le_card (R := ℂ) (w '' (S : Set ι))
  have h2 : (w '' (S : Set ι)).toFinset.card ≤ S.card := by simpa using card_image_le
  have hne : Submodule.span ℂ (w '' (S : Set ι)) ≠ ⊤ := fun ht ↦ by
    rw [ht, finrank_top] at h1; omega
  obtain ⟨w₀, hw₀, hw₀_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot ((Submodule.orthogonal_eq_bot_iff).not.mpr hne)
  exact ⟨w₀, hw₀_ne, (mem_orth_span_image S w w₀).mp hw₀⟩

private theorem exists_bipartite_qubit_orth_aux :
    ∀ n : ℕ, ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H],
      Module.finrank ℂ H = n → ∀ {k : ℕ} (u : Fin k → QuditSpace 2) (w : Fin k → H),
        (∀ j, u j ≠ 0 ∧ w j ≠ 0) → (∀ i j, i ≠ j → ⟪u i, u j⟫_ℂ * ⟪w i, w j⟫_ℂ = 0) →
        k < 2 * n →
        ∃ (u₀ : QuditSpace 2) (w₀ : H), u₀ ≠ 0 ∧ w₀ ≠ 0 ∧ ∀ j, ⟪u j, u₀⟫_ℂ * ⟪w j, w₀⟫_ℂ = 0 := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro H _ _ _ hn k u w huw horth hk
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · have _ : Nontrivial H := Module.finrank_pos_iff (R := ℂ) |>.mp (by omega)
      obtain ⟨w₀, hw₀⟩ := exists_ne (0 : H)
      exact ⟨stdKet 0, w₀, stdKet_ne_zero 0, hw₀, fun j ↦ Fin.elim0 j⟩
    · classical
      let j₀ : Fin k := ⟨0, hk_pos⟩
      let C : Finset (Fin k) := univ.filter fun j ↦ SameOrOrthRay (u j) (u j₀)
      let R : Finset (Fin k) := Cᶜ
      have hCR : C.card + R.card = k := by simp [R]
      let WC : Submodule ℂ H := Submodule.span ℂ (w '' (C : Set (Fin k)))
      have hwC : ∀ j ∈ C, w j ∈ WC := fun j hj ↦ Submodule.subset_span ⟨j, mem_coe.mpr hj, rfl⟩
      have hWC_pos : 1 ≤ Module.finrank ℂ WC := by
        have hm := hwC j₀ (mem_filter.mpr ⟨mem_univ j₀, Or.inl (ProjEq.refl _)⟩)
        have _ : Nontrivial WC := ⟨⟨0, ⟨w j₀, hm⟩, Subtype.coe_ne_coe.mp (huw j₀).2 |>.symm⟩⟩
        exact Nat.succ_le_of_lt Module.finrank_pos
      have hwR : ∀ j ∈ R, w j ∈ WCᗮ := fun j hj ↦ (mem_orth_span_image C w (w j)).mpr fun i hi ↦
        have hjC : ¬ SameOrOrthRay (u j) (u j₀) := fun h ↦
          mem_compl.mp hj (mem_filter.mpr ⟨mem_univ j, h⟩)
        have hiC := (mem_filter.mp hi).2
        (mul_eq_zero.mp (horth i j fun e ↦ hjC (e ▸ hiC))).resolve_left fun h0 ↦
          hjC (sameOrOrthRay_trans (huw j).1 (huw i).1 (huw j₀).1
            (Or.inr (inner_eq_zero_symm.mp h0)) hiC)
      have hsum_dim := (Submodule.finrank_add_finrank_orthogonal WC).trans hn
      by_cases hR : R.card < 2 * Module.finrank ℂ WCᗮ
      · let eR : Fin R.card ≃ R :=
          (finCongr (Fintype.card_coe R).symm).trans (Fintype.equivFin R).symm
        obtain ⟨u₀, w₀, hu₀, hw₀, hExt⟩ := ih (Module.finrank ℂ WCᗮ) (by omega) rfl
          (fun r ↦ u (eR r).1) (fun r ↦ ⟨w (eR r).1, hwR (eR r).1 (eR r).2⟩)
          (fun r ↦ ⟨(huw (eR r).1).1, Subtype.coe_ne_coe.mp (huw (eR r).1).2⟩)
          (fun r₁ r₂ hr ↦
            horth (eR r₁).1 (eR r₂).1 (Subtype.coe_ne_coe.mpr (eR.injective.ne hr))) hR
        refine ⟨u₀, w₀.1, hu₀, Subtype.coe_ne_coe.mpr hw₀, fun j ↦ ?_⟩
        by_cases hj : j ∈ C
        · rw [(mem_orth_span_image C w w₀.1).mp w₀.2 j hj, mul_zero]
        · simpa using hExt (eR.symm ⟨j, mem_compl.mpr hj⟩)
      · have hbranch : ∀ (u₀ : QuditSpace 2) (S : Finset (Fin k)),
            (∀ j ∈ C, j ∉ S → ⟪u j, u₀⟫_ℂ = 0) → S.card < Module.finrank ℂ WC →
            ∃ w₀ : H, w₀ ≠ 0 ∧ ∀ j, ⟪u j, u₀⟫_ℂ * ⟪w j, w₀⟫_ℂ = 0 := fun u₀ S huP hcardS ↦ by
          obtain ⟨w₀, hw₀, hw₀_o⟩ := exists_orth_of_card_lt_finrank S
            (fun j : Fin k ↦ if hj : j ∈ C then (⟨w j, hwC j hj⟩ : WC) else 0) hcardS
          refine ⟨w₀.1, Subtype.coe_ne_coe.mpr hw₀, fun j ↦ ?_⟩
          by_cases hjC : j ∈ C
          · by_cases hjS : j ∈ S
            · rw [show ⟪w j, w₀.1⟫_ℂ = 0 by simpa [hjC] using hw₀_o j hjS, mul_zero]
            · rw [huP j hjC hjS, zero_mul]
          · rw [inner_eq_zero_symm.mp ((Submodule.mem_orthogonal WC (w j)).mp
              (hwR j (mem_compl.mpr hjC)) w₀.1 w₀.2), mul_zero]
        let Cpos : Finset (Fin k) := C.filter fun j ↦ ProjEq (u j) (u j₀)
        let Cneg : Finset (Fin k) := C.filter fun j ↦ ¬ ProjEq (u j) (u j₀)
        have hC_split : Cpos.card + Cneg.card = C.card := card_filter_add_card_filter_not _
        by_cases hpos : Cpos.card < Module.finrank ℂ WC
        · obtain ⟨w₀, hw₀, ho⟩ := hbranch (u j₀) Cpos
            (fun j hjC hjS ↦ ((mem_filter.mp hjC).2).resolve_left
              fun hp ↦ hjS (mem_filter.mpr ⟨hjC, hp⟩)) hpos
          exact ⟨u j₀, w₀, (huw j₀).1, hw₀, ho⟩
        · obtain ⟨u₀, hu₀, hu₀_o⟩ := exists_orth_of_card_lt_finrank ({j₀} : Finset (Fin k)) u
            (by simp [finrank_euclideanSpace])
          obtain ⟨w₀, hw₀, ho⟩ := hbranch u₀ Cneg (fun j hjC hjS ↦
            (not_not.mp fun hnp ↦ hjS (mem_filter.mpr ⟨hjC, hnp⟩)).inner_left_eq_zero_iff.mpr
              (hu₀_o j₀ (mem_singleton_self j₀))) (by omega)
          exact ⟨u₀, w₀, hu₀, hw₀, ho⟩

/-- Non-existence of a bipartite UPB with a qubit left subsystem (`ℂ^2 × H`). -/
theorem not_exists_bipartite_qubit_upb {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (k : ℕ) (u : Fin k → QuditSpace 2) (w : Fin k → H)
    (huw : ∀ j, u j ≠ 0 ∧ w j ≠ 0) (horth : ∀ i j, i ≠ j → ⟪u i, u j⟫_ℂ * ⟪w i, w j⟫_ℂ = 0)
    (hk : k < 2 * Module.finrank ℂ H)
    (hunext : ¬ ∃ (u₀ : QuditSpace 2) (w₀ : H),
      u₀ ≠ 0 ∧ w₀ ≠ 0 ∧ ∀ j, ⟪u j, u₀⟫_ℂ * ⟪w j, w₀⟫_ℂ = 0) : False :=
  hunext (exists_bipartite_qubit_orth_aux (Module.finrank ℂ H) rfl u w huw horth hk)

/-- A product vector in a binary Hilbert tensor product `ℂ^{d₁} ⊗ ℂ^{d₂}`. -/
def IsProductVec₂ {d₁ d₂ : ℕ} (ψ : QuditSpace d₁ ⊗[ℂ] QuditSpace d₂) : Prop :=
  ∃ (u : QuditSpace d₁) (v : QuditSpace d₂), ψ = u ⊗ₜ[ℂ] v

/-- An unextendible product basis in a binary Hilbert tensor product `ℂ^{d₁} ⊗ ℂ^{d₂}`. -/
def IsUPB₂ {d₁ d₂ : ℕ} (B : Set (QuditSpace d₁ ⊗[ℂ] QuditSpace d₂)) : Prop :=
  (∀ ψ ∈ B, ψ ≠ 0 ∧ IsProductVec₂ ψ) ∧ B.Pairwise (fun ψ₁ ψ₂ ↦ ⟪ψ₁, ψ₂⟫_ℂ = 0) ∧
    Submodule.span ℂ B ≠ ⊤ ∧
    ¬ ∃ ψ : QuditSpace d₁ ⊗[ℂ] QuditSpace d₂, ψ ≠ 0 ∧ IsProductVec₂ ψ ∧ ∀ b ∈ B, ⟪b, ψ⟫_ℂ = 0

private theorem finrank_lt_of_orth_proper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] {k : ℕ} {v : Fin k → E} (hne : ∀ j, v j ≠ 0)
    (horth : Pairwise fun i j ↦ ⟪v i, v j⟫_ℂ = 0) (hpr : Submodule.span ℂ (Set.range v) ≠ ⊤) :
    k < Module.finrank ℂ E := by
  have hsp : Module.finrank ℂ (Submodule.span ℂ (Set.range v)) = k := by
    rw [finrank_span_eq_card (linearIndependent_of_ne_zero_of_inner_eq_zero hne horth),
      Fintype.card_fin]
  exact lt_of_le_of_ne (hsp ▸ Submodule.finrank_le _)
    fun heq ↦ hpr (Submodule.eq_top_of_finrank_eq (hsp.trans heq))

/-- Bipartite UPBs do not exist in `ℂ^2 ⊗ ℂ^n` for any `n`. -/
theorem not_exists_bipartite_isUPB_qubit_left (n : ℕ) :
    ¬ ∃ B : Set (QuditSpace 2 ⊗[ℂ] QuditSpace n), IsUPB₂ B := by
  rintro ⟨B, hprod, hpair, hproper, hunext⟩
  have hfin : B.Finite := by
    by_contra hinf
    obtain ⟨T, hTB, hTc⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Module.finrank ℂ (QuditSpace 2 ⊗[ℂ] QuditSpace n) + 1)
    have hli := linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ) (v := fun x : T ↦ x.1)
      (fun x ↦ (hprod x.1 (hTB x.2)).1)
      fun x y hxy ↦ hpair (hTB x.2) (hTB y.2) (Subtype.coe_ne_coe.mpr hxy)
    have hle := hli.fintype_card_le_finrank; rw [Fintype.card_coe, hTc] at hle; omega
  let _ : Fintype B := hfin.fintype
  let e : Fin (Fintype.card B) ≃ B := (Fintype.equivFin B).symm
  have hr : Set.range (fun j ↦ (e j : QuditSpace 2 ⊗[ℂ] QuditSpace n)) = B :=
    Set.ext fun x ↦ ⟨fun ⟨j, hj⟩ ↦ hj ▸ (e j).2, fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩⟩
  have hlt := finrank_lt_of_orth_proper (fun j ↦ (hprod (e j).1 (e j).2).1)
    (fun i j hij ↦ hpair (e i).2 (e j).2 (Subtype.coe_ne_coe.mpr (e.injective.ne hij)))
    (hr.symm ▸ hproper)
  let eqv := (((EuclideanSpace.basisFun (Fin 2) ℂ).tensorProduct
    (EuclideanSpace.basisFun (Fin n) ℂ)).repr).toLinearEquiv
  rw [LinearEquiv.finrank_eq eqv, finrank_euclideanSpace, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin] at hlt
  choose u v huv using fun j ↦ (hprod (e j).1 (e j).2).2
  refine not_exists_bipartite_qubit_upb _ u v
    (fun j ↦ ⟨fun h0 ↦ (huv j ▸ (hprod (e j).1 (e j).2).1) (by simp [h0]),
      fun h0 ↦ (huv j ▸ (hprod (e j).1 (e j).2).1) (by simp [h0])⟩)
    (fun i j hij ↦ by
      have h0 := hpair (e i).2 (e j).2 (Subtype.coe_ne_coe.mpr (e.injective.ne hij))
      rwa [huv i, huv j, TensorProduct.inner_tmul] at h0)
    (by simpa [finrank_euclideanSpace, Fintype.card_fin] using hlt) fun ⟨u₀, w₀, hu₀, hw₀, h0⟩ ↦ ?_
  have hnz : u₀ ⊗ₜ[ℂ] w₀ ≠ (0 : QuditSpace 2 ⊗[ℂ] QuditSpace n) := fun hz ↦ by
    have hn : ‖u₀ ⊗ₜ[ℂ] w₀‖ = 0 := by simp [hz]
    rw [TensorProduct.norm_tmul, mul_eq_zero, norm_eq_zero, norm_eq_zero] at hn
    exact hn.elim hu₀ hw₀
  refine hunext ⟨u₀ ⊗ₜ[ℂ] w₀, hnz, ⟨u₀, w₀, rfl⟩, fun b hb ↦ ?_⟩
  have hb_eq : (e (e.symm ⟨b, hb⟩)).1 = b := by simp
  rw [← hb_eq, huv, TensorProduct.inner_tmul]; exact h0 (e.symm ⟨b, hb⟩)

private theorem card_compl_fin {N : ℕ} (S : Finset (Fin N)) :
    (Sᶜ : Finset (Fin N)).card = N - S.card := by rw [card_compl, Fintype.card_fin]

/-- Complex dimension of `SubpartySpace S d` is `d ^ S.card`. -/
theorem finrank_subparty {N : ℕ} (S : Finset (Fin N)) (d : ℕ) :
    Module.finrank ℂ (SubpartySpace S d) = d ^ S.card := by
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]

/-- Multipartite qubit GUPBs do not exist in `(ℂ^2)^{⊗ N}` for any `N ≥ 2`. -/
theorem not_exists_isGUPB_qubits {N : ℕ} (hN : 2 ≤ N) :
    ¬ ∃ B : Set (MultipartiteSpace N 2), IsGUPB B := by
  rintro ⟨B, hB⟩
  obtain ⟨φ, hne, horth, hproper, hunext⟩ :=
    exists_set_isGUPB_ncard_iff_exists_isIndexedGUPB.mp ⟨B, rfl, hB⟩
  let i₀ : Fin N := ⟨0, by omega⟩
  let P : Bipartition N := ⟨{i₀}, singleton_nonempty i₀, ⟨⟨1, by omega⟩, by simp [i₀, Fin.ext_iff]⟩⟩
  have hlt := finrank_lt_of_orth_proper
    (fun j ↦ by rw [ne_eq, productVec_eq_zero_iff, not_exists]; exact hne j) horth hproper
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    show 2 ^ N = 2 * 2 ^ (N - 1) by
      conv_lhs => rw [show N = 1 + (N - 1) by omega, pow_add, pow_one]] at hlt
  refine not_exists_bipartite_qubit_upb B.ncard (fun j ↦ φ j i₀)
    (fun j ↦ subpartyProductVec (P.leftᶜ : Finset (Fin N)) (φ j))
    (fun j ↦ ⟨hne j i₀, fun hw0 ↦ by
      have hp0 : productVec (φ j) = 0 := by
        rw [← biproductVec_subpartyProductVec P.left (φ j), hw0]
        exact (biproductVec_eq_zero_iff _ _ _).mpr (Or.inr rfl)
      rcases (productVec_eq_zero_iff (φ j)).mp hp0 with ⟨m, hm⟩; exact hne j m hm⟩)
    (fun i j hij ↦ by
      have h0 := horth i j hij
      rw [← biproductVec_subpartyProductVec P.left (φ i),
        ← biproductVec_subpartyProductVec P.left (φ j), inner_biproductVec] at h0
      simpa only [P, ← subpartySingleEquiv_ket i₀ 2, LinearIsometryEquiv.inner_map_map] using h0)
    (by rwa [finrank_subparty, card_compl_fin, show P.left.card = 1 from card_singleton i₀])
    fun ⟨u₀, w₀, hu₀, hw₀, h0⟩ ↦ hunext ⟨P, subpartySingleEquiv i₀ 2 u₀, w₀,
      by simpa using hu₀, hw₀, fun j ↦ by
        rw [inner_productVec_biproductVec]
        simpa only [P, ← subpartySingleEquiv_ket i₀ 2,
          LinearIsometryEquiv.inner_map_map] using h0 j⟩

/-- In a bipartite system (`N = 2`), biproduct vectors coincide with product vectors. -/
theorem isBiproductVec_iff_isProductVec_two {d : ℕ} (ψ : MultipartiteSpace 2 d) :
    IsBiproductVec ψ ↔ IsProductVec ψ := by
  refine ⟨fun ⟨P, hP⟩ ↦ ?_, fun h ↦ h.isBiproductVec (by omega)⟩
  have hc : ∀ S : Finset (Fin 2), S.Nonempty → (Sᶜ : Finset (Fin 2)).Nonempty →
      S = {0} ∨ (Sᶜ : Finset (Fin 2)) = {0} := by decide
  rcases (hc P.left P.left_nonempty P.compl_nonempty).elim (fun h ↦ h ▸ hP)
      fun h ↦ h ▸ (isBiproductAcross_compl P.left ψ).mpr hP with ⟨u, w, rfl⟩
  obtain ⟨e₀, he₀⟩ := exists_singleSubpartyEquiv (0 : Fin 2) rfl d
  obtain ⟨e₁, he₁⟩ := exists_singleSubpartyEquiv (1 : Fin 2)
    (by decide : ({1} : Finset (Fin 2)) = ({0} : Finset (Fin 2))ᶜ) d
  refine ⟨![e₀.symm u, e₁.symm w], ?_⟩
  ext σ; rw [biproductVec_apply, productVec_apply, Fin.prod_univ_two]
  have hu := he₀ (e₀.symm u) (fun m ↦ σ m.1); rw [e₀.apply_symm_apply] at hu
  have hw := he₁ (e₁.symm w) (fun m ↦ σ m.1); rw [e₁.apply_symm_apply] at hw
  rw [hu, hw]; rfl

/-- In a bipartite system (`N = 2`), UPBs and GUPBs coincide. -/
theorem isUPB_iff_isGUPB_two {d : ℕ} (B : Set (MultipartiteSpace 2 d)) : IsUPB B ↔ IsGUPB B :=
  ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, fun ⟨ψ, hne, hbi, ho⟩ ↦
    h4 ⟨ψ, hne, (isBiproductVec_iff_isProductVec_two ψ).mp hbi, ho⟩⟩, fun hB ↦ hB.isUPB (by omega)⟩

/-- Two-qubit UPBs do not exist in `MultipartiteSpace 2 2`. -/
theorem not_exists_isUPB_two_qubits : ¬ ∃ B : Set (MultipartiteSpace 2 2), IsUPB B :=
  fun ⟨B, hB⟩ ↦ not_exists_isGUPB_qubits (by omega) ⟨B, (isUPB_iff_isGUPB_two B).mp hB⟩

/-- Converse failure for CES: a nontrivial proper CES in `MultipartiteSpace 2 2` is not the
orthogonal complement of any UPB. -/
theorem exists_isCES_not_eq_orthogonal_isUPB :
    ∃ W : Submodule ℂ (MultipartiteSpace 2 2),
      W ≠ ⊥ ∧ W ≠ ⊤ ∧ IsCES W ∧
        ∀ B : Set (MultipartiteSpace 2 2), IsUPB B → (Submodule.span ℂ B)ᗮ ≠ W := by
  let ψ₀ : MultipartiteSpace 2 2 := productVec (fun _ ↦ stdKet 0) + productVec (fun _ ↦ stdKet 1)
  have h00 : ψ₀.ofLp ![0, 0] = 1 := by simp [ψ₀, productVec_apply, Fin.prod_univ_two]
  have h11 : ψ₀.ofLp ![1, 1] = 1 := by simp [ψ₀, productVec_apply, Fin.prod_univ_two]
  have h01 : ψ₀.ofLp ![0, 1] = 0 := by simp [ψ₀, productVec_apply, Fin.prod_univ_two]
  refine ⟨Submodule.span ℂ {ψ₀}, fun hbot ↦ ?_, fun htop ↦ ?_, fun ψ hψ hne ⟨φ, hφ⟩ ↦ ?_,
    fun B hB _ ↦ not_exists_isUPB_two_qubits ⟨B, hB⟩⟩
  · have hm : ψ₀ ∈ (⊥ : Submodule ℂ _) := hbot ▸ Submodule.subset_span (Set.mem_singleton ψ₀)
    rw [Submodule.mem_bot] at hm; exact one_ne_zero (by rw [← h00, hm]; rfl)
  · rcases Submodule.mem_span_singleton.mp
        (htop ▸ Submodule.mem_top : productVec (fun _ : Fin 2 ↦ stdKet 0) ∈ _) with ⟨c, hc⟩
    have hc0 := congrArg (fun v : MultipartiteSpace 2 2 ↦ v.ofLp ![0, 0]) hc
    have hc1 := congrArg (fun v : MultipartiteSpace 2 2 ↦ v.ofLp ![1, 1]) hc
    simp only [PiLp.smul_apply, smul_eq_mul, h00, h11, mul_one, productVec_apply,
      Fin.prod_univ_two, stdKet_apply, Fin.isValue] at hc0 hc1
    norm_num [hc0] at hc1
  · rcases Submodule.mem_span_singleton.mp hψ with ⟨c, rfl⟩
    have hc : c ≠ 0 := fun h0 ↦ hne (by simp [h0])
    have e00 := congrArg (fun v : MultipartiteSpace 2 2 ↦ v.ofLp ![0, 0]) hφ
    have e11 := congrArg (fun v : MultipartiteSpace 2 2 ↦ v.ofLp ![1, 1]) hφ
    have e01 := congrArg (fun v : MultipartiteSpace 2 2 ↦ v.ofLp ![0, 1]) hφ
    simp only [PiLp.smul_apply, smul_eq_mul, h00, h11, h01, mul_one, mul_zero, productVec_apply,
      Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      at e00 e11 e01
    refine mul_ne_zero hc hc ?_
    calc c * c = ((φ 0).ofLp 0 * (φ 1).ofLp 0) * ((φ 0).ofLp 1 * (φ 1).ofLp 1) := by
          rw [← e00, ← e11]
      _ = ((φ 0).ofLp 0 * (φ 1).ofLp 1) * ((φ 0).ofLp 1 * (φ 1).ofLp 0) := by ring
      _ = 0 := by rw [← e01, zero_mul]

/-- Orthogonal representability in `QuditSpace d` (`HasOR`) is equivalent to `PaperLib`'s
`SimpleGraph.HasOrthogonalRep` on `V → Fin d → ℂ`. -/
theorem hasOR_iff_hasOrthogonalRep {V : Type*} (G : SimpleGraph V) (d : ℕ) :
    HasOR G d ↔ G.HasOrthogonalRep d := by
  rw [SimpleGraph.hasOrthogonalRep_def]
  refine ⟨fun ⟨f, hne, horth⟩ ↦ ⟨fun v k ↦ (f v).ofLp k, fun u hu ↦
      hne u (by ext k; exact congr_fun hu k), fun u v huv ↦ ?_⟩,
    fun ⟨f, hne, horth⟩ ↦ ⟨fun v ↦ WithLp.toLp 2 (f v), fun u hu ↦
      hne u (funext fun k ↦ congrArg (fun x : QuditSpace d ↦ x.ofLp k) hu), ?_⟩⟩
  · have h0 := horth huv
    rw [PiLp.inner_apply] at h0
    simpa [RCLike.inner_apply, mul_comm] using h0
  · intro u v huv
    rw [PiLp.inner_apply]
    simpa [RCLike.inner_apply, mul_comm] using horth u v huv

end Papers.arxiv_2509_26135
