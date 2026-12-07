module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil M. Athanasakos, Nicholas
   Kalouptsidis, Hariprasad Manjunath, "Local Information-Theoretic Security via Euclidean
   Geometry", arXiv:2510.13661 (v2), https://arxiv.org/abs/2510.13661. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13661.CapacityRegimes

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Commuting Channel Matrices, Eigenmode Active Conditions, and Energy-Allocation LP

Formalization of simultaneous orthonormal diagonalization on $\mathcal{S}^{\perp}$ for commuting
symmetric channel Gram matrices $V$ and $\Lambda$, exact reduction of the dual SDP to the diagonal
multiplier LP, active-eigenmode KKT conditions, regime-capacity specializations (including the
$\eta_{\mathrm{loc}}^{\mathrm{sec}} \Theta$ leakage-regime connection), and the decoupled primal
energy-allocation LP for Emmanouil M. Athanasakos, Nicholas Kalouptsidis, and Hariprasad Manjunath,
*Local Information-Theoretic Security via Euclidean Geometry* (`arXiv:2510.13661v2`), under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2510_13661.exists_common_orthonormalBasis_on_perturb`:
  simultaneous orthonormal eigenbasis of $\mathcal{S}^{\perp}$ for commuting symmetric `V` and `Λ`
  fixing `sqrtVec pX`.
- `Papers.arxiv_2510_13661.isSDPDualFeasible_iff_diagLP_of_commute`,
  `Papers.arxiv_2510_13661.sdpDualOpt_eq_lpMinOpt_of_commute`,
  `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity_eq_lpMinOpt_of_commute`:
  exact equivalence between the dual LMI and the diagonal LP constraints
  $\rho + \nu (d_\Lambda)_j \ge (d_V)_j$ when $V$ and $\Lambda$ commute.
- `Papers.arxiv_2510_13661.lpRateCap_eq_maxEigOnPerturb_mul_of_commute`,
  `Papers.arxiv_2510_13661.lpLeakageCap_eq_maxGenEigOnPerturb_mul_of_commute`,
  `Papers.arxiv_2510_13661.lpLeakageCap_eq_secretLocalContractionCoeff_mul_of_commute`,
  `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity_eq_min_regimes_of_commute`,
  `Papers.arxiv_2510_13661.approxLocalSecrecyCapacity_eq_min_of_inter_empty_of_commute`:
  identifications $C_R = \lambda_{\max}^{\perp}(V) R$,
  $C_\Theta = d_{\max}^{\perp}(V, \Lambda) \Theta = \eta_{\mathrm{loc}}^{\mathrm{sec}} \Theta$, and
  repaired piecewise capacity formulas in the commuting case.
- `Papers.arxiv_2510_13661.commuting_kkt_active_mode_eq`:
  KKT active-eigenmode equation $(d_V)_j = \rho^* + \nu^* (d_\Lambda)_j$ whenever
  $\mathbf{L}^* \cdot \mathbf{e}_j \neq 0$.
- `Papers.arxiv_2510_13661.eitOptValue_eq_energyAllocationLP_of_commute`:
  decoupled primal modal energy-allocation LP equivalence.

## Source correspondence

- Section V-E Theorem 11 (`thm:commuting_matrices_unified`, `eq:lp_commuting_constr`,
  `eq:commuting_eigenvalue_condition`) and Appendix H (`ath_SIC_EIT_v12.tex:903-928`,
  `1657-1734`).
- Section VII-B Remark 3 (`rem:clic_eta_connection`, `eq:clic_with_eta_loc_sec`,
  `ath_SIC_EIT_v12.tex:1081-1086`).

## Formalization notes

See `Papers/arxiv_2510_13661/README.md` (`## Formalization Notes` and `## Refuted Key Results`):
when $V$ and $\Lambda$ commute on $\mathcal{S}^{\perp}$ (Section V-E Theorem 11), the dual LMI
reduces to the diagonal LP (`isSDPDualFeasible_iff_diagLP_of_commute`), with optimal value given
by the minimum (not maximum) over candidate vertices.
-/

public section

noncomputable section

open scoped BigOperators Matrix RealInnerProductSpace
open Matrix Set

namespace Papers.arxiv_2510_13661

/-! ### Private Helpers -/

section Helpers

variable {X : Type*} [Fintype X]

private lemma dotProduct_self_nonneg' (v : X → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_eq_zero_iff' (v : X → ℝ) : v ⬝ᵥ v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext x
    have hx : v x * v x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)).mp h x (Finset.mem_univ x)
    exact mul_self_eq_zero.mp hx
  · rintro rfl
    simp

private lemma dotProduct_self_pos_of_ne_zero {v : X → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (dotProduct_self_nonneg' v) (Ne.symm (mt (dotProduct_self_eq_zero_iff' v).mp hv))

private lemma dotProduct_mulVec_comm_herm {A : Matrix X X ℝ} (hA : A.IsHermitian)
    (v w : X → ℝ) : v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := by
  have hT : Aᵀ = A := by
    have := hA.eq
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at this
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hT]

private lemma sum_smul_dotProduct_mulVec {ι : Type*} [Fintype ι] (A : Matrix X X ℝ)
    (v : ι → X → ℝ) (c d : ι → ℝ) :
    (∑ i, c i • v i) ⬝ᵥ (A *ᵥ ∑ j, d j • v j) =
      ∑ i, ∑ j, c i * d j * (v i ⬝ᵥ (A *ᵥ v j)) := by
  rw [Matrix.mulVec_sum, sum_dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_dotProduct, smul_eq_mul, dotProduct_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  ring

end Helpers

/-! ### Commuting Channel Matrices and Energy-Allocation LP -/

section CommutingCase

/-- Simultaneous orthonormal eigenbasis for two commuting symmetric endomorphisms of a
finite-dimensional real inner product space, proved by strong induction on dimension. -/
private theorem exists_common_orthonormalBasis_of_commute.{u} :
    ∀ (n : ℕ) {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E], Module.finrank ℝ E = n →
      ∀ (S T : E →ₗ[ℝ] E), S.IsSymmetric → T.IsSymmetric → S ∘ₗ T = T ∘ₗ S →
      ∃ (b : OrthonormalBasis (Fin n) ℝ E) (dS dT : Fin n → ℝ),
        (∀ i, S (b i) = dS i • b i) ∧ (∀ i, T (b i) = dT i • b i) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro E _ _ _ hdim S T hS hT hcomm
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · refine ⟨(stdOrthonormalBasis ℝ E).reindex (finCongr hdim), Fin.elim0, Fin.elim0,
        fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    · let bT : OrthonormalBasis (Fin n) ℝ E := hT.eigenvectorBasis hdim
      let i₀ : Fin n := ⟨0, hn_pos⟩
      let μ : ℝ := hT.eigenvalues hdim i₀
      let W : Submodule ℝ E := Module.End.eigenspace T μ
      have hbi₀_mem : bT i₀ ∈ W := by
        rw [Module.End.mem_eigenspace_iff]
        exact hT.apply_eigenvectorBasis hdim i₀
      have hbi₀_ne : bT i₀ ≠ 0 := by
        intro h0
        have h1 : ‖bT i₀‖ = 1 := bT.orthonormal.1 i₀
        rw [h0, norm_zero] at h1
        norm_num at h1
      have hW_pos : 0 < Module.finrank ℝ W :=
        Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨bT i₀, hbi₀_mem⟩, by
          intro h0
          exact hbi₀_ne (congr_arg Subtype.val h0)⟩
      set k := Module.finrank ℝ W
      set m := Module.finrank ℝ Wᗮ
      have hkm : k + m = n := by
        rw [← hdim]
        exact Submodule.finrank_add_finrank_orthogonal W
      have hm_lt : m < n := by omega
      have hSW : ∀ x ∈ W, S x ∈ W := fun x hx ↦ by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        calc T (S x) = (T ∘ₗ S) x := rfl
          _ = (S ∘ₗ T) x := by rw [hcomm]
          _ = S (μ • x) := by change S (T x) = _; rw [hx]
          _ = μ • S x := map_smul S μ x
      have hTW : ∀ x ∈ W, T x ∈ W := fun x hx ↦ by
        rw [Module.End.mem_eigenspace_iff] at hx ⊢
        rw [hx, map_smul, hx]
      have hSO : ∀ x ∈ Wᗮ, S x ∈ Wᗮ := fun x hx ↦ by
        rw [Submodule.mem_orthogonal] at hx ⊢
        intro w hw
        rw [← hS w x]
        exact hx (S w) (hSW w hw)
      have hTO : ∀ x ∈ Wᗮ, T x ∈ Wᗮ := fun x hx ↦ by
        rw [Submodule.mem_orthogonal] at hx ⊢
        intro w hw
        rw [← hT w x]
        exact hx (T w) (hTW w hw)
      let SW : W →ₗ[ℝ] W := S.restrict hSW
      have hSW_symm : SW.IsSymmetric := fun x y ↦ hS x.1 y.1
      let bW : OrthonormalBasis (Fin k) ℝ W := hSW_symm.eigenvectorBasis rfl
      let dSW : Fin k → ℝ := hSW_symm.eigenvalues rfl
      have hbW_S : ∀ a : Fin k, S (bW a : E) = dSW a • (bW a : E) := fun a ↦
        congr_arg Subtype.val (hSW_symm.apply_eigenvectorBasis rfl a)
      have hbW_T : ∀ a : Fin k, T (bW a : E) = μ • (bW a : E) := fun a ↦
        Module.End.mem_eigenspace_iff.mp (bW a).2
      let SO : Wᗮ →ₗ[ℝ] Wᗮ := S.restrict hSO
      let TO : Wᗮ →ₗ[ℝ] Wᗮ := T.restrict hTO
      have hSO_symm : SO.IsSymmetric := fun x y ↦ hS x.1 y.1
      have hTO_symm : TO.IsSymmetric := fun x y ↦ hT x.1 y.1
      have hcommO : SO ∘ₗ TO = TO ∘ₗ SO := by
        ext x
        exact congr_arg (fun f : E →ₗ[ℝ] E ↦ f x.1) hcomm
      obtain ⟨bO, dSO, dTO, hbO_S, hbO_T⟩ :=
        ih m hm_lt rfl SO TO hSO_symm hTO_symm hcommO
      have hbO_S' : ∀ c : Fin m, S (bO c : E) = dSO c • (bO c : E) := fun c ↦
        congr_arg Subtype.val (hbO_S c)
      have hbO_T' : ∀ c : Fin m, T (bO c : E) = dTO c • (bO c : E) := fun c ↦
        congr_arg Subtype.val (hbO_T c)
      let e : Fin k ⊕ Fin m ≃ Fin n := finSumFinEquiv.trans (finCongr hkm)
      let v : Fin n → E := fun i ↦
        Sum.elim (fun a ↦ (bW a : E)) (fun c ↦ (bO c : E)) (e.symm i)
      have hv_on : Orthonormal ℝ v := by
        rw [orthonormal_iff_ite]
        intro i j
        have hinj : (if i = j then (1 : ℝ) else 0) = if e.symm i = e.symm j then 1 else 0 := by
          by_cases h : i = j <;> simp [h, e.symm.injective.eq_iff]
        rw [hinj]
        cases hi : e.symm i with
        | inl a₁ =>
          cases hj : e.symm j with
          | inl a₂ =>
            have h1 := orthonormal_iff_ite.mp bW.orthonormal a₁ a₂
            simpa [v, hi, hj] using h1
          | inr c₂ =>
            have hbO_orth := (bO c₂).2
            rw [Submodule.mem_orthogonal] at hbO_orth
            have hor : inner ℝ (bW a₁ : E) (bO c₂ : E) = 0 := hbO_orth (bW a₁ : E) (bW a₁).2
            simpa [v, hi, hj] using hor
        | inr c₁ =>
          cases hj : e.symm j with
          | inl a₂ =>
            have hbO_orth := (bO c₁).2
            rw [Submodule.mem_orthogonal] at hbO_orth
            have hor : inner ℝ (bO c₁ : E) (bW a₂ : E) = 0 := by
              rw [real_inner_comm]
              exact hbO_orth (bW a₂ : E) (bW a₂).2
            simpa [v, hi, hj] using hor
          | inr c₂ =>
            have h1 := orthonormal_iff_ite.mp bO.orthonormal c₁ c₂
            simpa [v, hi, hj] using h1
      have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
        intro x _
        have hdecomp : x ∈ W ⊔ Wᗮ := by
          rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
          trivial
        obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hdecomp
        have hw_mem : w ∈ Submodule.span ℝ (Set.range v) := by
          have hrep : ∑ a, inner ℝ (bW a) ⟨w, hw⟩ • (bW a : E) = w := by
            simpa using congr_arg (W.subtype : W →ₗ[ℝ] E) (bW.sum_repr' ⟨w, hw⟩)
          rw [← hrep]
          refine Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          exact ⟨e (Sum.inl a), by simp [v]⟩
        have hy_mem : y ∈ Submodule.span ℝ (Set.range v) := by
          have hrep : ∑ c, inner ℝ (bO c) ⟨y, hy⟩ • (bO c : E) = y := by
            simpa using congr_arg (Wᗮ.subtype : Wᗮ →ₗ[ℝ] E) (bO.sum_repr' ⟨y, hy⟩)
          rw [← hrep]
          refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
          exact ⟨e (Sum.inr c), by simp [v]⟩
        exact Submodule.add_mem _ hw_mem hy_mem
      let b : OrthonormalBasis (Fin n) ℝ E := OrthonormalBasis.mk hv_on hv_span
      let dS : Fin n → ℝ := fun i ↦ Sum.elim dSW dSO (e.symm i)
      let dT : Fin n → ℝ := fun i ↦ Sum.elim (fun _ ↦ μ) dTO (e.symm i)
      refine ⟨b, dS, dT, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hbi : b i = v i := congr_fun (OrthonormalBasis.coe_mk hv_on hv_span) i
        rw [hbi]
        cases hi : e.symm i with
        | inl a => simpa [v, dS, hi] using hbW_S a
        | inr c => simpa [v, dS, hi] using hbO_S' c
      · have hbi : b i = v i := congr_fun (OrthonormalBasis.coe_mk hv_on hv_span) i
        rw [hbi]
        cases hi : e.symm i with
        | inl a => simpa [v, dT, hi] using hbW_T a
        | inr c => simpa [v, dT, hi] using hbO_T' c

variable {U X : Type*}

/-- Simultaneous orthonormal eigenbasis on $\mathcal{S}^{\perp}$ for commuting symmetric channel
Gram matrices `V` and `Λ` fixing `sqrtVec pX`. -/
theorem exists_common_orthonormalBasis_on_perturb [Fintype X] (pX : PMF X) {V Λ : Matrix X X ℝ}
    (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hV_eig : V *ᵥ sqrtVec pX = sqrtVec pX) (hΛ_eig : Λ *ᵥ sqrtVec pX = sqrtVec pX)
    (hcomm : V * Λ = Λ * V) :
    ∃ (e : Fin (Fintype.card X - 1) → X → ℝ) (dV dΛ : Fin (Fintype.card X - 1) → ℝ),
      (∀ j, e j ⬝ᵥ sqrtVec pX = 0) ∧
      (∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0) ∧
      (∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L = ∑ j, (L ⬝ᵥ e j) • e j) ∧
      (∀ j, V *ᵥ e j = dV j • e j) ∧
      (∀ j, Λ *ᵥ e j = dΛ j • e j) := by
  let matLin : Matrix X X ℝ → (EuclideanSpace ℝ X →ₗ[ℝ] EuclideanSpace ℝ X) := fun A ↦
    { toFun := fun u ↦ WithLp.toLp 2 (A *ᵥ u.ofLp)
      map_add' := fun u v ↦ by
        apply WithLp.ofLp_injective 2
        exact Matrix.mulVec_add A u.ofLp v.ofLp
      map_smul' := fun c u ↦ by
        apply WithLp.ofLp_injective 2
        exact Matrix.mulVec_smul A c u.ofLp }
  have hsymm : ∀ {A : Matrix X X ℝ}, A.IsHermitian → (matLin A).IsSymmetric :=
    fun {A} hA u v ↦ by
      simp only [matLin, LinearMap.coe_mk, AddHom.coe_mk, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial]
      exact (dotProduct_mulVec_comm_herm hA v.ofLp u.ofLp).trans (dotProduct_comm _ _)
  have hpres : ∀ {A : Matrix X X ℝ}, A.IsHermitian → A *ᵥ sqrtVec pX = sqrtVec pX →
      ∀ u ∈ perturbationSubspace pX, matLin A u ∈ perturbationSubspace pX :=
    fun {A} hA hAeig u hu ↦ by
      rw [mem_perturbationSubspace_iff] at hu ⊢
      change (A *ᵥ u.ofLp) ⬝ᵥ sqrtVec pX = 0
      rw [dotProduct_comm, dotProduct_mulVec_comm_herm hA, hAeig, hu]
  let SV : perturbationSubspace pX →ₗ[ℝ] perturbationSubspace pX :=
    (matLin V).restrict (hpres hV hV_eig)
  let SΛ : perturbationSubspace pX →ₗ[ℝ] perturbationSubspace pX :=
    (matLin Λ).restrict (hpres hΛ hΛ_eig)
  have hSV_symm : SV.IsSymmetric := fun u v ↦ hsymm hV u.1 v.1
  have hSΛ_symm : SΛ.IsSymmetric := fun u v ↦ hsymm hΛ u.1 v.1
  have hcomm_sub : SV ∘ₗ SΛ = SΛ ∘ₗ SV := by
    ext u x
    change (V *ᵥ (Λ *ᵥ u.1.ofLp)) x = (Λ *ᵥ (V *ᵥ u.1.ofLp)) x
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hcomm]
  obtain ⟨b, dV, dΛ, hbV, hbΛ⟩ :=
    exists_common_orthonormalBasis_of_commute (Fintype.card X - 1)
      (finrank_perturbationSubspace pX) SV SΛ hSV_symm hSΛ_symm hcomm_sub
  let e : Fin (Fintype.card X - 1) → X → ℝ := fun j ↦ (b j : EuclideanSpace ℝ X).ofLp
  refine ⟨e, dV, dΛ, fun j ↦ ?_, fun i j ↦ ?_, fun L hL ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · exact (mem_perturbationSubspace_iff pX _).mp (b j).2
  · have hor := orthonormal_iff_ite.mp b.orthonormal i j
    change inner ℝ (b i : EuclideanSpace ℝ X) (b j : EuclideanSpace ℝ X) = _ at hor
    simpa [e, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using hor
  · let x : perturbationSubspace pX := ⟨WithLp.toLp 2 L, (mem_perturbationSubspace_iff pX _).mpr hL⟩
    have hx := b.sum_repr' x
    have hval := congr_arg (fun y : perturbationSubspace pX ↦ (y : EuclideanSpace ℝ X).ofLp) hx
    have hcoeff : ∀ j, inner ℝ (b j) x = L ⬝ᵥ e j := fun j ↦ by
      change inner ℝ (b j : EuclideanSpace ℝ X) (WithLp.toLp 2 L) = L ⬝ᵥ e j
      simp [e, EuclideanSpace.inner_eq_star_dotProduct]
    simpa [x, e, hcoeff] using hval.symm
  · exact congr_arg (fun y : perturbationSubspace pX ↦ (y : EuclideanSpace ℝ X).ofLp) (hbV j)
  · exact congr_arg (fun y : perturbationSubspace pX ↦ (y : EuclideanSpace ℝ X).ofLp) (hbΛ j)

private lemma parseval_quad_of_eigenbasis [Fintype X] {M : ℕ} {pX : PMF X} {A : Matrix X X ℝ}
    {e : Fin M → X → ℝ} {dA : Fin M → ℝ}
    (he_onb : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (he_span : ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L = ∑ j, (L ⬝ᵥ e j) • e j)
    (he_A : ∀ j, A *ᵥ e j = dA j • e j) {L : X → ℝ} (hL : L ⬝ᵥ sqrtVec pX = 0) :
    L ⬝ᵥ (A *ᵥ L) = ∑ j, dA j * (L ⬝ᵥ e j) ^ 2 := by
  conv_lhs => rw [he_span L hL]
  rw [sum_smul_dotProduct_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : ∀ j, (L ⬝ᵥ e i) * (L ⬝ᵥ e j) * (e i ⬝ᵥ (A *ᵥ e j)) =
      if i = j then dA i * (L ⬝ᵥ e i) ^ 2 else 0 := fun j ↦ by
    rw [he_A j, dotProduct_smul, smul_eq_mul, he_onb i j]
    by_cases hij : i = j
    · subst hij; simp [sq]; ring
    · simp [hij]
  simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma parseval_self_of_eigenbasis [Fintype X] {M : ℕ} {pX : PMF X}
    {e : Fin M → X → ℝ}
    (he_onb : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (he_span : ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L = ∑ j, (L ⬝ᵥ e j) • e j)
    {L : X → ℝ} (hL : L ⬝ᵥ sqrtVec pX = 0) :
    L ⬝ᵥ L = ∑ j, (L ⬝ᵥ e j) ^ 2 := by
  classical
  simpa only [Matrix.one_mulVec, one_mul] using
    parseval_quad_of_eigenbasis (A := (1 : Matrix X X ℝ)) (dA := fun _ ↦ 1)
      he_onb he_span (fun j ↦ by simp) hL

/-- In a common orthonormal eigenbasis `(e, dV, dΛ)` of $\mathcal{S}^{\perp}$, SDP-dual feasibility
is equivalent to diagonal LP feasibility `IsDiagLPFeasible dΛ dV ρ ν`. -/
theorem isSDPDualFeasible_iff_diagLP_of_commute [Fintype X] {M : ℕ} {pX : PMF X}
    {V Λ : Matrix X X ℝ} {e : Fin M → X → ℝ} {dV dΛ : Fin M → ℝ} {ρ ν : ℝ}
    (he_orth : ∀ j, e j ⬝ᵥ sqrtVec pX = 0)
    (he_onb : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (he_span : ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L = ∑ j, (L ⬝ᵥ e j) • e j)
    (he_V : ∀ j, V *ᵥ e j = dV j • e j)
    (he_Λ : ∀ j, Λ *ᵥ e j = dΛ j • e j) :
    IsSDPDualFeasible pX V Λ ρ ν ↔ IsDiagLPFeasible dΛ dV ρ ν := by
  rw [isSDPDualFeasible_iff, isDiagLPFeasible_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun hpsd j ↦ ?_, fun hlin L hL ↦ ?_⟩
  · have hj := hpsd (e j) (he_orth j)
    have he1 : e j ⬝ᵥ e j = 1 := by simpa using he_onb j j
    rw [he_V j, he_Λ j, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      he1, mul_one, mul_one, mul_one] at hj
    exact hj
  · rw [parseval_quad_of_eigenbasis he_onb he_span he_V hL,
      parseval_self_of_eigenbasis he_onb he_span hL,
      parseval_quad_of_eigenbasis he_onb he_span he_Λ hL,
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hj := hlin j
    nlinarith [sq_nonneg (L ⬝ᵥ e j)]

/-- In a common orthonormal eigenbasis `(e, dV, dΛ)` of $\mathcal{S}^{\perp}$,
`sdpDualOpt pX V Λ R Θ` equals `lpMinOpt dΛ dV R Θ`. -/
theorem sdpDualOpt_eq_lpMinOpt_of_commute [Fintype X] {M : ℕ} {pX : PMF X}
    {V Λ : Matrix X X ℝ} {e : Fin M → X → ℝ} {dV dΛ : Fin M → ℝ} (R Θ : ℝ)
    (he_orth : ∀ j, e j ⬝ᵥ sqrtVec pX = 0)
    (he_onb : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (he_span : ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L = ∑ j, (L ⬝ᵥ e j) • e j)
    (he_V : ∀ j, V *ᵥ e j = dV j • e j)
    (he_Λ : ∀ j, Λ *ᵥ e j = dΛ j • e j) :
    sdpDualOpt pX V Λ R Θ = lpMinOpt dΛ dV R Θ := by
  rw [sdpDualOpt_def, lpMinOpt_def]
  congr 1
  ext v
  simp only [Set.mem_ofPred_eq,
    isSDPDualFeasible_iff_diagLP_of_commute he_orth he_onb he_span he_V he_Λ]

/-- For symmetric `V, Λ` with common orthonormal eigenbasis `(e, dV, dΛ)` on
$\mathcal{S}^{\perp}$, `approxLocalSecrecyCapacity U pX V Λ ε R Θ` equals `lpMinOpt dΛ dV R Θ`. -/
theorem approxLocalSecrecyCapacity_eq_lpMinOpt_of_commute (U : Type*) [Fintype U] [Fintype X]
    {M : ℕ} {pX : PMF X} {V Λ : Matrix X X ℝ} {e : Fin M → X → ℝ} {dV dΛ : Fin M → ℝ}
    {ε R Θ : ℝ} (hU : 2 ≤ Fintype.card U) (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hε : ε ≠ 0) (hR : 0 < R) (hΘ : 0 < Θ)
    (he_orth : ∀ j, e j ⬝ᵥ sqrtVec pX = 0)
    (he_onb : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (he_span : ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L = ∑ j, (L ⬝ᵥ e j) • e j)
    (he_V : ∀ j, V *ᵥ e j = dV j • e j)
    (he_Λ : ∀ j, Λ *ᵥ e j = dΛ j • e j) :
    approxLocalSecrecyCapacity U pX V Λ ε R Θ = lpMinOpt dΛ dV R Θ := by
  obtain ⟨_, _, _, hcap, hsdp⟩ :=
    approxLocalSecrecyCapacity_eq_sdpDualOpt U hU hV hΛ hε hR hΘ
  rw [hcap, hsdp, sdpDualOpt_eq_lpMinOpt_of_commute R Θ he_orth he_onb he_span he_V he_Λ]

/-- In a common orthonormal eigenbasis of $\mathcal{S}^{\perp}$ (with `M ≠ 0`), the diagonal LP
rate cap `lpRateCap dV R` equals `maxEigOnPerturb pX V * R`. -/
theorem lpRateCap_eq_maxEigOnPerturb_mul_of_commute [Fintype X] {M : ℕ} [NeZero M]
    {pX : PMF X} {V : Matrix X X ℝ} {e : Fin M → X → ℝ} {dV : Fin M → ℝ} (R : ℝ)
    (he_orth : ∀ j, e j ⬝ᵥ sqrtVec pX = 0)
    (he_onb : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (he_span : ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L = ∑ j, (L ⬝ᵥ e j) • e j)
    (he_V : ∀ j, V *ᵥ e j = dV j • e j) :
    lpRateCap dV R = maxEigOnPerturb pX V * R := by
  rw [lpRateCap_def]
  congr 1
  rw [maxEigOnPerturb_def]
  set S := {d : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ L ≠ 0 ∧
    ∀ w : X → ℝ, w ⬝ᵥ sqrtVec pX = 0 → w ⬝ᵥ (V *ᵥ L) = d * (w ⬝ᵥ L)}
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty dV
  have he1 : ∀ j, e j ⬝ᵥ e j = 1 := fun j ↦ by simpa using he_onb j j
  have hej_ne : ∀ j, e j ≠ 0 := fun j h0 ↦ by
    have h1 := he1 j
    simp [h0] at h1
  have hmem : Finset.univ.sup' Finset.univ_nonempty dV ∈ S := by
    refine ⟨e j₀, he_orth j₀, hej_ne j₀, fun w _ ↦ ?_⟩
    rw [hj₀, he_V j₀, dotProduct_smul, smul_eq_mul]
  have hbd : ∀ d ∈ S, d ≤ Finset.univ.sup' Finset.univ_nonempty dV := by
    rintro d ⟨L, hL, hLne, heig⟩
    have hpos : 0 < L ⬝ᵥ L := dotProduct_self_pos_of_ne_zero hLne
    have hquad : L ⬝ᵥ (V *ᵥ L) ≤ Finset.univ.sup' Finset.univ_nonempty dV * (L ⬝ᵥ L) := by
      rw [parseval_quad_of_eigenbasis he_onb he_span he_V hL,
        parseval_self_of_eigenbasis he_onb he_span hL, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hle := Finset.le_sup' dV (Finset.mem_univ j)
      nlinarith [sq_nonneg (L ⬝ᵥ e j)]
    rw [heig L hL] at hquad
    exact le_of_mul_le_mul_right hquad hpos
  exact le_antisymm (le_csSup ⟨_, hbd⟩ hmem) (csSup_le ⟨_, hmem⟩ hbd)

private lemma eig_pos_of_posDefOnPerturb [Fintype X] {M : ℕ} {pX : PMF X} {Λ : Matrix X X ℝ}
    {e : Fin M → X → ℝ} {dΛ : Fin M → ℝ} (hΛpos : IsPosDefOnPerturb pX Λ)
    (he_orth : ∀ j, e j ⬝ᵥ sqrtVec pX = 0)
    (he_onb : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (he_Λ : ∀ j, Λ *ᵥ e j = dΛ j • e j) (j : Fin M) : 0 < dΛ j := by
  have he1 : e j ⬝ᵥ e j = 1 := by simpa using he_onb j j
  have hej_ne : e j ≠ 0 := fun h0 ↦ by simp [h0] at he1
  have h1 := hΛpos (e j) (he_orth j) hej_ne
  rwa [he_Λ j, dotProduct_smul, smul_eq_mul, he1, mul_one] at h1

private lemma eig_nonneg_of_posSemidef [Fintype X] {M : ℕ} {V : Matrix X X ℝ}
    {e : Fin M → X → ℝ} {dV : Fin M → ℝ} (hV : V.PosSemidef)
    (he_onb : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (he_V : ∀ j, V *ᵥ e j = dV j • e j) (j : Fin M) : 0 ≤ dV j := by
  have he1 : e j ⬝ᵥ e j = 1 := by simpa using he_onb j j
  have h1 : 0 ≤ e j ⬝ᵥ (V *ᵥ e j) := by
    simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hV).2 (e j)
  rwa [he_V j, dotProduct_smul, smul_eq_mul, he1, mul_one] at h1

/-- In a common orthonormal eigenbasis of $\mathcal{S}^{\perp}$ (with `M ≠ 0` and
`IsPosDefOnPerturb pX Λ`), the diagonal LP leakage cap `lpLeakageCap dΛ dV Θ` equals
`maxGenEigOnPerturb pX V Λ * Θ`. -/
theorem lpLeakageCap_eq_maxGenEigOnPerturb_mul_of_commute [Fintype X] {M : ℕ} [NeZero M]
    {pX : PMF X} {V Λ : Matrix X X ℝ} {e : Fin M → X → ℝ} {dV dΛ : Fin M → ℝ} (Θ : ℝ)
    (hV : V.IsHermitian) (hΛ : Λ.IsHermitian) (hΛpos : IsPosDefOnPerturb pX Λ)
    (he_orth : ∀ j, e j ⬝ᵥ sqrtVec pX = 0)
    (he_onb : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (he_span : ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L = ∑ j, (L ⬝ᵥ e j) • e j)
    (he_V : ∀ j, V *ᵥ e j = dV j • e j)
    (he_Λ : ∀ j, Λ *ᵥ e j = dΛ j • e j) :
    lpLeakageCap dΛ dV Θ = maxGenEigOnPerturb pX V Λ * Θ := by
  rw [lpLeakageCap_def]
  congr 1
  rw [← secretLocalContractionCoeff_eq_maxGenEigOnPerturb hV hΛ hΛpos,
    secretLocalContractionCoeff_def]
  set S := {r : ℝ | ∃ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 ∧ 0 < L ⬝ᵥ (Λ *ᵥ L) ∧
    r = (L ⬝ᵥ (V *ᵥ L)) / (L ⬝ᵥ (Λ *ᵥ L))}
  have he1 : ∀ j, e j ⬝ᵥ e j = 1 := fun j ↦ by simpa using he_onb j j
  have hdΛ_pos : ∀ j, 0 < dΛ j := eig_pos_of_posDefOnPerturb hΛpos he_orth he_onb he_Λ
  obtain ⟨j₀, _, hj₀⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ dV j / dΛ j)
  have hmem : Finset.univ.sup' Finset.univ_nonempty (fun j ↦ dV j / dΛ j) ∈ S := by
    refine ⟨e j₀, he_orth j₀, ?_, ?_⟩
    · rw [he_Λ j₀, dotProduct_smul, smul_eq_mul, he1 j₀, mul_one]
      exact hdΛ_pos j₀
    · rw [hj₀, he_V j₀, he_Λ j₀, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        he1 j₀, mul_one, mul_one]
  have hbd : ∀ r ∈ S, r ≤ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ dV j / dΛ j) := by
    rintro _ ⟨L, hL, hLΛ, rfl⟩
    rw [div_le_iff₀ hLΛ, parseval_quad_of_eigenbasis he_onb he_span he_V hL,
      parseval_quad_of_eigenbasis he_onb he_span he_Λ hL, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hle : dV j / dΛ j ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ dV k / dΛ k) :=
      Finset.le_sup' (fun k ↦ dV k / dΛ k) (Finset.mem_univ j)
    have hmul : dV j ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ dV k / dΛ k) * dΛ j :=
      (div_le_iff₀ (hdΛ_pos j)).mp hle
    nlinarith [sq_nonneg (L ⬝ᵥ e j)]
  exact le_antisymm (le_csSup ⟨_, hbd⟩ hmem) (csSup_le ⟨_, hmem⟩ hbd)

/-- In a common orthonormal eigenbasis of $\mathcal{S}^{\perp}$ (with `M ≠ 0` and
`IsPosDefOnPerturb pX Λ`), the leakage-dominant capacity `lpLeakageCap dΛ dV Θ` equals
`secretLocalContractionCoeff pX V Λ * Θ`. -/
theorem lpLeakageCap_eq_secretLocalContractionCoeff_mul_of_commute [Fintype X] {M : ℕ} [NeZero M]
    {pX : PMF X} {V Λ : Matrix X X ℝ} {e : Fin M → X → ℝ} {dV dΛ : Fin M → ℝ} (Θ : ℝ)
    (hV : V.IsHermitian) (hΛ : Λ.IsHermitian) (hΛpos : IsPosDefOnPerturb pX Λ)
    (he_orth : ∀ j, e j ⬝ᵥ sqrtVec pX = 0)
    (he_onb : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (he_span : ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L = ∑ j, (L ⬝ᵥ e j) • e j)
    (he_V : ∀ j, V *ᵥ e j = dV j • e j)
    (he_Λ : ∀ j, Λ *ᵥ e j = dΛ j • e j) :
    lpLeakageCap dΛ dV Θ = secretLocalContractionCoeff pX V Λ * Θ := by
  rw [lpLeakageCap_eq_maxGenEigOnPerturb_mul_of_commute Θ hV hΛ hΛpos he_orth he_onb he_span
      he_V he_Λ,
    secretLocalContractionCoeff_eq_maxGenEigOnPerturb hV hΛ hΛpos]

/-- Piecewise approximate local secrecy capacity across the rate-dominant, leakage-dominant
($\eta_{\mathrm{loc}}^{\mathrm{sec}} \Theta$), and interior regimes for commuting symmetric
channel matrices `V, Λ` when `lpInterVertices dΛ dV` is nonempty. -/
theorem approxLocalSecrecyCapacity_eq_min_regimes_of_commute (U : Type*) [Fintype U] [Fintype X]
    {M : ℕ} [NeZero M] {pX : PMF X} {V Λ : Matrix X X ℝ} {e : Fin M → X → ℝ}
    {dV dΛ : Fin M → ℝ} {ε R Θ : ℝ}
    (hU : 2 ≤ Fintype.card U) (hV : V.PosSemidef) (hΛ : Λ.IsHermitian)
    (hΛpos : IsPosDefOnPerturb pX Λ) (hε : ε ≠ 0) (hR : 0 < R) (hΘ : 0 < Θ)
    (he_orth : ∀ j, e j ⬝ᵥ sqrtVec pX = 0)
    (he_onb : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (he_span : ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L = ∑ j, (L ⬝ᵥ e j) • e j)
    (he_V : ∀ j, V *ᵥ e j = dV j • e j)
    (he_Λ : ∀ j, Λ *ᵥ e j = dΛ j • e j)
    (hinter : (lpInterVertices dΛ dV).Nonempty) :
    approxLocalSecrecyCapacity U pX V Λ ε R Θ =
      min (min (maxEigOnPerturb pX V * R) (secretLocalContractionCoeff pX V Λ * Θ))
        (sInf ((fun p : ℝ × ℝ ↦ p.1 * R + p.2 * Θ) '' lpInterVertices dΛ dV)) := by
  have hdΛ_pos : ∀ j, 0 < dΛ j := eig_pos_of_posDefOnPerturb hΛpos he_orth he_onb he_Λ
  have hdV_nn : ∀ j, 0 ≤ dV j := eig_nonneg_of_posSemidef hV he_onb he_V
  rw [approxLocalSecrecyCapacity_eq_lpMinOpt_of_commute U hU hV.isHermitian hΛ hε hR hΘ
      he_orth he_onb he_span he_V he_Λ,
    lpMinOpt_eq_min_regimes hdΛ_pos hdV_nn hR hΘ hinter,
    lpRateCap_eq_maxEigOnPerturb_mul_of_commute R he_orth he_onb he_span he_V,
    lpLeakageCap_eq_secretLocalContractionCoeff_mul_of_commute Θ hV.isHermitian hΛ hΛpos
      he_orth he_onb he_span he_V he_Λ]

/-- Piecewise approximate local secrecy capacity `min (λ_max^⊥(V) R) (η_loc^sec Θ)` for commuting
symmetric channel matrices `V, Λ` when `lpInterVertices dΛ dV = ∅`. -/
theorem approxLocalSecrecyCapacity_eq_min_of_inter_empty_of_commute (U : Type*) [Fintype U]
    [Fintype X] {M : ℕ} [NeZero M] {pX : PMF X} {V Λ : Matrix X X ℝ} {e : Fin M → X → ℝ}
    {dV dΛ : Fin M → ℝ} {ε R Θ : ℝ}
    (hU : 2 ≤ Fintype.card U) (hV : V.PosSemidef) (hΛ : Λ.IsHermitian)
    (hΛpos : IsPosDefOnPerturb pX Λ) (hε : ε ≠ 0) (hR : 0 < R) (hΘ : 0 < Θ)
    (he_orth : ∀ j, e j ⬝ᵥ sqrtVec pX = 0)
    (he_onb : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (he_span : ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L = ∑ j, (L ⬝ᵥ e j) • e j)
    (he_V : ∀ j, V *ᵥ e j = dV j • e j)
    (he_Λ : ∀ j, Λ *ᵥ e j = dΛ j • e j)
    (hemp : lpInterVertices dΛ dV = ∅) :
    approxLocalSecrecyCapacity U pX V Λ ε R Θ =
      min (maxEigOnPerturb pX V * R) (secretLocalContractionCoeff pX V Λ * Θ) := by
  have hdΛ_pos : ∀ j, 0 < dΛ j := eig_pos_of_posDefOnPerturb hΛpos he_orth he_onb he_Λ
  have hdV_nn : ∀ j, 0 ≤ dV j := eig_nonneg_of_posSemidef hV he_onb he_V
  rw [approxLocalSecrecyCapacity_eq_lpMinOpt_of_commute U hU hV.isHermitian hΛ hε hR hΘ
      he_orth he_onb he_span he_V he_Λ,
    lpMinOpt_eq_min_of_inter_empty hdΛ_pos hdV_nn hR hΘ hemp,
    lpRateCap_eq_maxEigOnPerturb_mul_of_commute R he_orth he_onb he_span he_V,
    lpLeakageCap_eq_secretLocalContractionCoeff_mul_of_commute Θ hV.isHermitian hΛ hΛpos
      he_orth he_onb he_span he_V he_Λ]

/-- Active-eigenmode KKT condition for commuting matrices: for any valid perturbation `L ∈ S^⊥`
satisfying stationarity `(-V + ρ • 1 + ν • Λ) *ᵥ L = 0`, every active common eigenmode
(`L ⬝ᵥ e j ≠ 0`) satisfies `dV j = ρ + ν * dΛ j`. -/
theorem commuting_kkt_active_mode_eq [Fintype X] [DecidableEq X] {M : ℕ} {pX : PMF X}
    {V Λ : Matrix X X ℝ} {e : Fin M → X → ℝ} {dV dΛ : Fin M → ℝ} {ρ ν : ℝ} {L : X → ℝ}
    (he_onb : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (he_span : ∀ v : X → ℝ, v ⬝ᵥ sqrtVec pX = 0 → v = ∑ j, (v ⬝ᵥ e j) • e j)
    (he_V : ∀ j, V *ᵥ e j = dV j • e j)
    (he_Λ : ∀ j, Λ *ᵥ e j = dΛ j • e j)
    (hL : L ⬝ᵥ sqrtVec pX = 0)
    (hstat : (-V + ρ • (1 : Matrix X X ℝ) + ν • Λ) *ᵥ L = 0)
    {j : Fin M} (hact : L ⬝ᵥ e j ≠ 0) :
    dV j = ρ + ν * dΛ j := by
  have hexp : (-V + ρ • (1 : Matrix X X ℝ) + ν • Λ) *ᵥ L =
      ∑ k : Fin M, ((L ⬝ᵥ e k) * (-dV k + ρ + ν * dΛ k)) • e k := by
    conv_lhs => rw [he_span L hL]
    rw [Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.neg_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, he_V k, he_Λ k]
    funext x
    simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hdot : e j ⬝ᵥ ((-V + ρ • (1 : Matrix X X ℝ) + ν • Λ) *ᵥ L) = 0 := by
    rw [hstat, dotProduct_zero]
  rw [hexp, dotProduct_sum] at hdot
  have hterm : ∀ k : Fin M, e j ⬝ᵥ (((L ⬝ᵥ e k) * (-dV k + ρ + ν * dΛ k)) • e k) =
      if j = k then (L ⬝ᵥ e j) * (-dV j + ρ + ν * dΛ j) else 0 := fun k ↦ by
    rw [dotProduct_smul, smul_eq_mul, he_onb j k]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hdot
  have h0 : -dV j + ρ + ν * dΛ j = 0 := (mul_eq_zero.mp hdot).resolve_left hact
  linarith

/-- Decoupled energy-allocation primal LP: in a common orthonormal eigenbasis `(e, dV, dΛ)` of
$\mathcal{S}^{\perp}$, the optimal value `eitOptValue U pX V Λ R' Θ'` equals the supremum of
$\sum_j (d_V)_j E_j$ over nonnegative modal energies $E_j \ge 0$ subject to $\sum_j E_j \le R'$
and $\sum_j (d_\Lambda)_j E_j \le \Theta'$. -/
theorem eitOptValue_eq_energyAllocationLP_of_commute (U : Type*) [Fintype U] [Fintype X]
    {M : ℕ} {pX : PMF X} {V Λ : Matrix X X ℝ} {e : Fin M → X → ℝ} {dV dΛ : Fin M → ℝ}
    {R' Θ' : ℝ} (hU : 2 ≤ Fintype.card U) (hV : V.IsHermitian) (hΛ : Λ.IsHermitian)
    (hR' : 0 < R') (hΘ' : 0 < Θ')
    (he_orth : ∀ j, e j ⬝ᵥ sqrtVec pX = 0)
    (he_onb : ∀ i j, e i ⬝ᵥ e j = if i = j then 1 else 0)
    (he_span : ∀ L : X → ℝ, L ⬝ᵥ sqrtVec pX = 0 → L = ∑ j, (L ⬝ᵥ e j) • e j)
    (he_V : ∀ j, V *ᵥ e j = dV j • e j)
    (he_Λ : ∀ j, Λ *ᵥ e j = dΛ j • e j) :
    eitOptValue U pX V Λ R' Θ' =
      sSup {v : ℝ | ∃ E : Fin M → ℝ, (∀ j, 0 ≤ E j) ∧ (∑ j, E j ≤ R') ∧
        (∑ j, dΛ j * E j ≤ Θ') ∧ v = ∑ j, dV j * E j} := by
  set S_E : Set ℝ := {v : ℝ | ∃ E : Fin M → ℝ, (∀ j, 0 ≤ E j) ∧ (∑ j, E j ≤ R') ∧
    (∑ j, dΛ j * E j ≤ Θ') ∧ v = ∑ j, dV j * E j}
  have hSE_ne : S_E.Nonempty := ⟨0, 0, fun _ ↦ le_rfl, by simp [hR'.le], by simp [hΘ'.le], by simp⟩
  have hD_ne : {v : ℝ | ∃ ρ ν : ℝ, IsDiagLPFeasible dΛ dV ρ ν ∧ v = ρ * R' + ν * Θ'}.Nonempty := by
    refine ⟨(∑ j : Fin M, |dV j|) * R' + 0 * Θ', ∑ j : Fin M, |dV j|, 0,
      ⟨Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, le_rfl, fun j ↦ ?_⟩, rfl⟩
    rw [zero_mul, add_zero]
    exact (le_abs_self (dV j)).trans
      (Finset.single_le_sum (fun k _ ↦ abs_nonneg (dV k)) (Finset.mem_univ j))
  have hE_le_lp : ∀ v ∈ S_E, v ≤ lpMinOpt dΛ dV R' Θ' := by
    rintro _ ⟨E, hE_nn, hER, hEΘ, rfl⟩
    rw [lpMinOpt_def]
    refine le_csInf hD_ne ?_
    rintro _ ⟨ρ, ν, ⟨hρ, hν, hlin⟩, rfl⟩
    calc ∑ j, dV j * E j
        ≤ ∑ j, (ρ + ν * dΛ j) * E j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hlin j) (hE_nn j)
      _ = ρ * (∑ j, E j) + ν * (∑ j, dΛ j * E j) := by
          simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ρ * R' + ν * Θ' :=
          add_le_add (mul_le_mul_of_nonneg_left hER hρ) (mul_le_mul_of_nonneg_left hEΘ hν)
  have hSE_le : sSup S_E ≤ eitOptValue U pX V Λ R' Θ' := by
    rw [eitOptValue_eq_sdpDualOpt U hU hV hΛ hR' hΘ',
      sdpDualOpt_eq_lpMinOpt_of_commute R' Θ' he_orth he_onb he_span he_V he_Λ]
    exact csSup_le hSE_ne hE_le_lp
  -- Every primal feasible `(pU, L)` maps to modal energies `E j = ∑ u, P_U(u) (L_u · e_j)²`
  obtain ⟨u₀, _, _⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card U)
  have hP_ne : {v : ℝ | ∃ (pU : PMF U) (L : U → X → ℝ),
      IsEITSICFeasible pX Λ R' Θ' pU L ∧ v = eitObjective V pU L}.Nonempty :=
    ⟨0, PMF.pure u₀, fun _ _ ↦ 0, by simp [hR'.le, hΘ'.le], by simp [eitObjective_def]⟩
  have hP_le : eitOptValue U pX V Λ R' Θ' ≤ sSup S_E := by
    rw [eitOptValue_def]
    refine csSup_le hP_ne ?_
    rintro _ ⟨pU, L, ⟨hLR, hLΘ, hLo, _⟩, rfl⟩
    let E : Fin M → ℝ := fun j ↦ ∑ u : U, (pU u).toReal * (L u ⬝ᵥ e j) ^ 2
    have hE_mem : eitObjective V pU L ∈ S_E := by
      refine ⟨E, fun j ↦ Finset.sum_nonneg fun u _ ↦
        mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _), ?_, ?_, ?_⟩
      · calc ∑ j, E j
            = ∑ u : U, ∑ j : Fin M, (pU u).toReal * (L u ⬝ᵥ e j) ^ 2 := Finset.sum_comm
          _ = ∑ u : U, (pU u).toReal * (L u ⬝ᵥ L u) :=
              Finset.sum_congr rfl fun u _ ↦ by
                rw [← Finset.mul_sum, parseval_self_of_eigenbasis he_onb he_span (hLo u)]
          _ ≤ R' := hLR
      · calc ∑ j, dΛ j * E j
            = ∑ j, ∑ u : U, (pU u).toReal * (dΛ j * (L u ⬝ᵥ e j) ^ 2) :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun u _ ↦ by ring
          _ = ∑ u : U, ∑ j : Fin M, (pU u).toReal * (dΛ j * (L u ⬝ᵥ e j) ^ 2) := Finset.sum_comm
          _ = ∑ u : U, (pU u).toReal * (L u ⬝ᵥ (Λ *ᵥ L u)) :=
              Finset.sum_congr rfl fun u _ ↦ by
                rw [← Finset.mul_sum, parseval_quad_of_eigenbasis he_onb he_span he_Λ (hLo u)]
          _ ≤ Θ' := hLΘ
      · rw [eitObjective_def]
        calc ∑ u : U, (pU u).toReal * (L u ⬝ᵥ (V *ᵥ L u))
            = ∑ u : U, ∑ j : Fin M, (pU u).toReal * (dV j * (L u ⬝ᵥ e j) ^ 2) :=
              Finset.sum_congr rfl fun u _ ↦ by
                rw [parseval_quad_of_eigenbasis he_onb he_span he_V (hLo u), Finset.mul_sum]
          _ = ∑ j : Fin M, ∑ u : U, (pU u).toReal * (dV j * (L u ⬝ᵥ e j) ^ 2) := Finset.sum_comm
          _ = ∑ j : Fin M, dV j * E j :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [Finset.mul_sum]
                exact Finset.sum_congr rfl fun u _ ↦ by ring
    exact le_csSup ⟨lpMinOpt dΛ dV R' Θ', hE_le_lp⟩ hE_mem
  exact le_antisymm hP_le hSE_le

end CommutingCase

end Papers.arxiv_2510_13661

end
