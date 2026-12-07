module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Tselishchev, "Rescaling of
   unconditional Schauder frames in Hilbert spaces and completely bounded maps",
   arXiv:2508.02802v1, https://arxiv.org/abs/2508.02802. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CStarModelTheory.LpProduct
public import PaperLib.Analysis.OperatorSpace.CStarAlgebra
public import PaperLib.Analysis.OperatorSpace.CompletelyBounded
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Papers.arxiv_2508_02802.FrameRescaling
public import Papers.arxiv_2508_02802.RankOneCompletelyBounded
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import PaperLib.Analysis.OperatorSpace.CompletelyPositive
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Infinite-Dimensional Complete Boundedness Repairs and Witnesses

This module formalizes the infinite-dimensional complete boundedness repairs for Section 2.6
Remark 4 and the Abstract of Anton Tselishchev, *Rescaling of unconditional Schauder frames in
Hilbert spaces and completely bounded maps* (`arXiv:2508.02802v1`), together with non-degenerate
intended-domain witnesses for `thm_main` and `thm_main_cb_two` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2508_02802.LInftySeq`, `Papers.arxiv_2508_02802.lInftyUnit`,
  `Papers.arxiv_2508_02802.c0Unit`: canonical $\ell^\infty(\mathbb{N}, \mathbb{C})$ and
  $C_0(\mathbb{N}, \mathbb{C})$ sequence algebras and standard coordinate unit vectors.
- `Papers.arxiv_2508_02802.thm_main_cb_linfty_weak_series`: complete boundedness with
  $\|\Phi\|_{\mathrm{cb}} \le 2\|\Phi\|$ for rank-one-basis maps on
  $\ell^\infty(\mathbb{N}, \mathbb{C})$ satisfying the weak-operator series identity.
- `Papers.arxiv_2508_02802.thm_main_cb_c0`: complete boundedness with
  $\|\Phi\|_{\mathrm{cb}} \le 2\|\Phi\|$ for rank-one-basis maps on $C_0(\mathbb{N}, \mathbb{C})$.
- `Papers.arxiv_2508_02802.thm_main_witness`,
  `Papers.arxiv_2508_02802.thm_main_cb_witness`: non-degenerate witnesses on
  $\ell^2(\mathbb{N}, \mathbb{C})$ and $\mathbb{C}^2$.
-/

public section

noncomputable section

namespace Papers.arxiv_2508_02802

open Filter Finset Topology
open scoped BigOperators CStarAlgebra ENNReal InnerProductSpace Matrix ZeroAtInfty

section SequenceAlgebras

/-- The commutative unital C⋆-algebra $\ell^\infty(\mathbb{N}, \mathbb{C})$ of bounded complex
sequences. -/
abbrev LInftySeq : Type :=
  CStarAlgebra.CStarLpProduct (fun _ : ℕ ↦ ℂ)

/-- The $k$-th standard coordinate unit vector $e_k \in \ell^\infty(\mathbb{N}, \mathbb{C})$. -/
@[expose] def lInftyUnit (k : ℕ) : LInftySeq :=
  CStarAlgebra.CStarLpProduct.ofFun (Pi.single k (1 : ℂ))
    ⟨1, fun j ↦ by by_cases h : j = k <;> simp [h]⟩

/-- Definitional formula for `lInftyUnit`. -/
theorem lInftyUnit_def (k : ℕ) :
    lInftyUnit k =
      CStarAlgebra.CStarLpProduct.ofFun (Pi.single k (1 : ℂ))
        ⟨1, fun j ↦ by by_cases h : j = k <;> simp [h]⟩ := rfl

/-- Coordinate evaluation of `lInftyUnit`. -/
@[simp] theorem lInftyUnit_apply (k j : ℕ) :
    lInftyUnit k j = if j = k then 1 else 0 := by
  rw [lInftyUnit_def, CStarAlgebra.CStarLpProduct.ofFun_apply, Pi.single_apply]

/-- The $k$-th standard coordinate unit vector $e_k \in C_0(\mathbb{N}, \mathbb{C})$. -/
@[expose] def c0Unit (k : ℕ) : C₀(ℕ, ℂ) :=
  ZeroAtInftyContinuousMap.single k (1 : ℂ)

/-- Definitional formula for `c0Unit`. -/
theorem c0Unit_def (k : ℕ) :
    c0Unit k = ZeroAtInftyContinuousMap.single k (1 : ℂ) := rfl

/-- Coordinate evaluation of `c0Unit`. -/
@[simp] theorem c0Unit_apply (k j : ℕ) :
    c0Unit k j = if j = k then 1 else 0 := by
  rw [c0Unit_def, ZeroAtInftyContinuousMap.single_apply]

end SequenceAlgebras

section CompleteBoundednessRepairs

private lemma tendsto_finset_sum' {ι α E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] {l : Filter α} (s : Finset ι) {f : ι → α → E} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma matrixNorm_coord_le {A : Type*} [NonUnitalCStarAlgebra A]
    (coordHom : ℕ → A →⋆ₙₐ[ℂ] ℂ) (m N : ℕ) (M : Matrix (Fin m) (Fin m) A) :
    OperatorSpace.matrixNorm ℂ m m
        (M.map fun a (k : Fin N) ↦ (coordHom k.1).toContinuousLinearMap a) ≤
      OperatorSpace.matrixNorm ℂ m m M := by
  refine (Pi.matrixNorm_le_iff _ (OperatorSpace.matrixNorm_nonneg M)).mpr fun k ↦ ?_
  have hcc := NonUnitalStarAlgHom.isCompleteContraction_toContinuousLinearMap (coordHom k.1)
  have hle := (ContinuousLinearMap.isCompleteContraction_iff_forall_matrixNorm_le
    (coordHom k.1).toContinuousLinearMap).mp hcc m m M
  have heq_mat : ((M.map fun a (j : Fin N) ↦ (coordHom j.1).toContinuousLinearMap a).map
      fun f ↦ f k) = M.map (coordHom k.1).toContinuousLinearMap := by
    ext i j; rfl
  rw [heq_mat]
  convert hle using 1

private lemma isCompletelyBounded_of_approx
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℂ A] [OperatorSpace ℂ A]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : ℕ → A) (coord : ℕ → A →L[ℂ] ℂ) (embed : ∀ N : ℕ, (Fin N → ℂ) →L[ℂ] A)
    (hembed_norm : ∀ N : ℕ, ‖embed N‖ ≤ 1)
    (hembed_single : ∀ (N : ℕ) (k : Fin N), embed N (Pi.single k 1) = e k.1)
    (hcoord_matrix : ∀ (m N : ℕ) (M : Matrix (Fin m) (Fin m) A),
      OperatorSpace.matrixNorm ℂ m m (M.map fun a (k : Fin N) ↦ coord k.1 a) ≤
        OperatorSpace.matrixNorm ℂ m m M)
    (Φ : A →L[ℂ] (H →L[ℂ] H))
    (hRank : ∀ k : ℕ, Module.finrank ℂ (LinearMap.range (Φ (e k)).toLinearMap) = 1)
    (hWeak : ∀ (a : A) (u v : H),
      HasSum (fun k : ℕ ↦ coord k a * ⟪v, Φ (e k) u⟫_ℂ) ⟪v, Φ a u⟫_ℂ) :
    Φ.IsCompletelyBounded ℂ ∧
      ∃ Ψ : CompletelyBoundedMap ℂ A (H →L[ℂ] H),
        Ψ.toContinuousLinearMap = Φ ∧ ‖Ψ‖ ≤ 2 * ‖Φ‖ := by
  have hmat : ∀ (m : ℕ) (M : Matrix (Fin m) (Fin m) A),
      OperatorSpace.matrixNorm ℂ m m (M.map Φ) ≤
        2 * ‖Φ‖ * OperatorSpace.matrixNorm ℂ m m M := by
    intro m M
    rw [ContinuousLinearMap.matrixNorm_apply m m (M.map Φ)]
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg (by positivity) (OperatorSpace.matrixNorm_nonneg M)) fun u ↦ ?_
    let w : PiLp 2 (fun _ : Fin m ↦ H) := ContinuousLinearMap.blockCLM (M.map Φ) u
    have hinner_bound : ∀ v : PiLp 2 (fun _ : Fin m ↦ H),
        ‖⟪v, w⟫_ℂ‖ ≤ (2 * ‖Φ‖ * OperatorSpace.matrixNorm ℂ m m M * ‖u‖) * ‖v‖ := by
      intro v
      let ΦN : ∀ N : ℕ, (Fin N → ℂ) →L[ℂ] (H →L[ℂ] H) := fun N ↦ Φ.comp (embed N)
      let MN : ∀ N : ℕ, Matrix (Fin m) (Fin m) (Fin N → ℂ) := fun N ↦
        M.map fun a (k : Fin N) ↦ coord k.1 a
      let wN : ∀ N : ℕ, PiLp 2 (fun _ : Fin m ↦ H) := fun N ↦
        ContinuousLinearMap.blockCLM ((MN N).map (ΦN N)) u
      have hwN_bound : ∀ N : ℕ,
          ‖⟪v, wN N⟫_ℂ‖ ≤ (2 * ‖Φ‖ * OperatorSpace.matrixNorm ℂ m m M * ‖u‖) * ‖v‖ := by
        intro N
        have hRankN : ∀ k : Fin N,
            Module.finrank ℂ (LinearMap.range (ΦN N (Pi.single k 1)).toLinearMap) = 1 := by
          intro k
          have hrange : LinearMap.range (ΦN N (Pi.single k 1)).toLinearMap =
              LinearMap.range (Φ (e k.1)).toLinearMap :=
            congrArg (fun T : H →L[ℂ] H ↦ LinearMap.range T.toLinearMap)
              (congrArg Φ (hembed_single N k))
          rw [hrange]
          exact hRank k.1
        obtain ⟨xN, yN, _, _, hΦN⟩ := exists_rankOne_basis_rep (ΦN N) hRankN
        have hmatN := matrixNorm_map_rankOneSum_le xN yN (ΦN N) hΦN m (MN N)
        have hnormΦN : ‖ΦN N‖ ≤ ‖Φ‖ :=
          (Φ.opNorm_comp_le (embed N)).trans
            (mul_le_of_le_one_right (norm_nonneg Φ) (hembed_norm N))
        have hnormMN := hcoord_matrix m N M
        have hMN_nn : 0 ≤ OperatorSpace.matrixNorm ℂ m m (MN N) :=
          OperatorSpace.matrixNorm_nonneg (MN N)
        have hblockN : ‖ContinuousLinearMap.blockCLM ((MN N).map (ΦN N))‖ ≤
            2 * ‖Φ‖ * OperatorSpace.matrixNorm ℂ m m M := by
          rw [← ContinuousLinearMap.matrixNorm_apply m m ((MN N).map (ΦN N))]
          exact hmatN.trans (by gcongr)
        calc ‖⟪v, wN N⟫_ℂ‖
            ≤ ‖v‖ * ‖wN N‖ := norm_inner_le_norm v (wN N)
          _ ≤ ‖v‖ * (‖ContinuousLinearMap.blockCLM ((MN N).map (ΦN N))‖ * ‖u‖) :=
              mul_le_mul_of_nonneg_left
                ((ContinuousLinearMap.blockCLM ((MN N).map (ΦN N))).le_opNorm u)
                (norm_nonneg v)
          _ ≤ ‖v‖ * ((2 * ‖Φ‖ * OperatorSpace.matrixNorm ℂ m m M) * ‖u‖) := by gcongr
          _ = (2 * ‖Φ‖ * OperatorSpace.matrixNorm ℂ m m M * ‖u‖) * ‖v‖ := by ring
      have hinner_wN : ∀ N : ℕ, ⟪v, wN N⟫_ℂ =
          ∑ i : Fin m, ∑ j : Fin m,
            ∑ k ∈ Finset.range N, coord k (M i j) * ⟪v i, Φ (e k) (u j)⟫_ℂ := by
        intro N
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hwi : wN N i = ∑ j : Fin m, ΦN N (MN N i j) (u j) := by
          simp [wN, ContinuousLinearMap.blockCLM_apply]
        rw [hwi, inner_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hdecomp : MN N i j =
            ∑ k : Fin N, coord k.1 (M i j) • (Pi.single k 1 : Fin N → ℂ) := by
          ext l; simp [MN, Finset.sum_apply, Pi.single_apply]
        have hPhi_entry : ΦN N (MN N i j) =
            ∑ k : Fin N, coord k.1 (M i j) • Φ (e k.1) := by
          conv_lhs => rw [hdecomp]
          simp only [ΦN, ContinuousLinearMap.comp_apply, map_sum, map_smul, hembed_single N]
        rw [hPhi_entry]
        simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, inner_sum, inner_smul_right,
          ← Fin.sum_univ_eq_sum_range]
      have hinner_w : ⟪v, w⟫_ℂ =
          ∑ i : Fin m, ∑ j : Fin m, ⟪v i, Φ (M i j) (u j)⟫_ℂ := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hwi : w i = ∑ j : Fin m, Φ (M i j) (u j) := by
          simp [w, ContinuousLinearMap.blockCLM_apply]
        rw [hwi, inner_sum]
      have htend : Tendsto (fun N : ℕ ↦ ⟪v, wN N⟫_ℂ) atTop (𝓝 ⟪v, w⟫_ℂ) := by
        simp_rw [hinner_wN]
        rw [hinner_w]
        exact tendsto_finset_sum' _ fun i _ ↦ tendsto_finset_sum' _ fun j _ ↦
          (hWeak (M i j) (u j) (v i)).tendsto_sum_nat
      exact le_of_tendsto' htend.norm hwN_bound
    by_cases hw0 : w = 0
    · change ‖w‖ ≤ 2 * ‖Φ‖ * OperatorSpace.matrixNorm ℂ m m M * ‖u‖
      rw [hw0, norm_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (OperatorSpace.matrixNorm_nonneg M))
        (norm_nonneg u)
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hself := hinner_bound w
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
        abs_of_nonneg (norm_nonneg _), sq] at hself
      exact le_of_mul_le_mul_right hself hw_pos
  have hcb : Φ.IsCompletelyBounded ℂ :=
    (ContinuousLinearMap.isCompletelyBounded_iff_exists_bound Φ).mpr
      ⟨2 * ‖Φ‖, by positivity, hmat⟩
  let Ψ : CompletelyBoundedMap ℂ A (H →L[ℂ] H) :=
    CompletelyBoundedMap.mkOfBound Φ (2 * ‖Φ‖) (by positivity) hmat
  exact ⟨hcb, Ψ, rfl, CompletelyBoundedMap.norm_mkOfBound_le Φ (2 * ‖Φ‖) (by positivity) _⟩

private def embedFinLInftyFun (N : ℕ) (b : Fin N → ℂ) : LInftySeq :=
  CStarAlgebra.CStarLpProduct.ofFun
    (fun k : ℕ ↦ if hk : k < N then b ⟨k, hk⟩ else 0)
    ⟨‖b‖, fun k ↦ by
      split_ifs with hk
      · exact norm_le_pi_norm b ⟨k, hk⟩
      · simp⟩

private def embedFinLInfty (N : ℕ) : (Fin N → ℂ) →L[ℂ] LInftySeq :=
  LinearMap.mkContinuous
    { toFun := embedFinLInftyFun N
      map_add' := fun a b ↦ by
        ext k
        simp only [embedFinLInftyFun, CStarAlgebra.CStarLpProduct.ofFun_apply,
          CStarAlgebra.CStarLpProduct.add_apply, Pi.add_apply]
        split_ifs <;> simp
      map_smul' := fun c a ↦ by
        ext k
        simp only [embedFinLInftyFun, CStarAlgebra.CStarLpProduct.ofFun_apply,
          CStarAlgebra.CStarLpProduct.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp }
    1
    (fun b ↦ by
      rw [one_mul]
      refine CStarAlgebra.CStarLpProduct.norm_le_of_forall_le (norm_nonneg b) fun k ↦ ?_
      change ‖embedFinLInftyFun N b k‖ ≤ ‖b‖
      rw [embedFinLInftyFun, CStarAlgebra.CStarLpProduct.ofFun_apply]
      split_ifs with hk
      · exact norm_le_pi_norm b ⟨k, hk⟩
      · simp)

private lemma norm_embedFinLInfty_le (N : ℕ) : ‖embedFinLInfty N‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma embedFinLInfty_single (N : ℕ) (k : Fin N) :
    embedFinLInfty N (Pi.single k 1) = lInftyUnit k.1 := by
  ext j
  change embedFinLInftyFun N (Pi.single k 1) j = lInftyUnit k.1 j
  rw [embedFinLInftyFun, CStarAlgebra.CStarLpProduct.ofFun_apply, lInftyUnit_apply]
  by_cases hj : j < N
  · simp [hj, Pi.single_apply, Fin.ext_iff]
  · have hne : j ≠ k.1 := fun h ↦ hj (h ▸ k.2)
    simp [hj, hne]

/-- **Sharp Repair 1 of Section 2.6 Remark 4 & Abstract**: if $H$ is a complex Hilbert space and
$\Phi : \ell^\infty(\mathbb{N}, \mathbb{C}) \to B(H)$ is a bounded linear map such that
$\Phi(e_k)$ has rank one for every $k \in \mathbb{N}$ and $\Phi$ satisfies the weak-operator
series identity $\langle v, \Phi(a)u\rangle = \sum_{k=0}^\infty a(k)\langle v, \Phi(e_k)u\rangle$
for all $a \in \ell^\infty(\mathbb{N}, \mathbb{C})$ and $u, v \in H$, then $\Phi$ is completely
bounded with $\|\Phi\|_{\mathrm{cb}} \le 2\|\Phi\|$. -/
theorem thm_main_cb_linfty_weak_series {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : LInftySeq →L[ℂ] (H →L[ℂ] H))
    (hRank : ∀ k : ℕ,
      Module.finrank ℂ (LinearMap.range (Φ (lInftyUnit k)).toLinearMap) = 1)
    (hWeak : ∀ (a : LInftySeq) (u v : H),
      HasSum (fun k : ℕ ↦ a k * ⟪v, Φ (lInftyUnit k) u⟫_ℂ) ⟪v, Φ a u⟫_ℂ) :
    Φ.IsCompletelyBounded ℂ ∧
      ∃ Ψ : CompletelyBoundedMap ℂ LInftySeq (H →L[ℂ] H),
        Ψ.toContinuousLinearMap = Φ ∧ ‖Ψ‖ ≤ 2 * ‖Φ‖ := by
  let coordHom : ℕ → LInftySeq →⋆ₙₐ[ℂ] ℂ := fun k ↦
    (CStarAlgebra.CStarLpProduct.projStarAlgHom (A := fun _ : ℕ ↦ ℂ) k).toNonUnitalStarAlgHom
  let coord : ℕ → LInftySeq →L[ℂ] ℂ := fun k ↦ (coordHom k).toContinuousLinearMap
  have hcoord_apply : ∀ (k : ℕ) (a : LInftySeq), coord k a = a k := fun k a ↦
    NonUnitalStarAlgHom.toContinuousLinearMap_apply (coordHom k) a
  exact isCompletelyBounded_of_approx lInftyUnit coord embedFinLInfty
    norm_embedFinLInfty_le embedFinLInfty_single (matrixNorm_coord_le coordHom) Φ hRank
    (fun a u v ↦ by simpa only [hcoord_apply] using hWeak a u v)

private def embedFinC0 (N : ℕ) : (Fin N → ℂ) →L[ℂ] C₀(ℕ, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun b ↦ ∑ k : Fin N, b k • c0Unit k.1
      map_add' := fun a b ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
    1
    (fun b ↦ by
      rw [one_mul, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg b)).mpr fun j ↦ ?_
      change ‖(∑ k : Fin N, b k • c0Unit k.1) j‖ ≤ ‖b‖
      have hsum_j : (∑ k : Fin N, b k • c0Unit k.1) j =
          ∑ k : Fin N, b k * c0Unit k.1 j := by
        simp only [ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
      rw [hsum_j]
      by_cases hj : j < N
      · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin N)
          (fun k _ hk ↦ by
            have hne : j ≠ k.1 := fun h ↦ hk (Fin.ext h.symm)
            simp [hne])
          (fun hk ↦ absurd (Finset.mem_univ _) hk)]
        simp only [c0Unit_apply, ↓reduceIte, mul_one]
        exact norm_le_pi_norm b ⟨j, hj⟩
      · have hzero : ∑ k : Fin N, b k * c0Unit k.1 j = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            have hne : j ≠ k.1 := fun h ↦ hj (h ▸ k.2)
            simp [hne]
        rw [hzero, norm_zero]
        exact norm_nonneg b)

private lemma norm_embedFinC0_le (N : ℕ) : ‖embedFinC0 N‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

private lemma embedFinC0_single (N : ℕ) (k : Fin N) :
    embedFinC0 N (Pi.single k 1) = c0Unit k.1 := by
  ext j
  simp only [embedFinC0, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    ZeroAtInftyContinuousMap.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k
    (fun l _ hlk ↦ by simp [Pi.single_eq_of_ne hlk])
    (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  simp

private def c0EvalStarHom (k : ℕ) : C₀(ℕ, ℂ) →⋆ₙₐ[ℂ] ℂ where
  toFun f := f k
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

/-- **Sharp Repair 2 of Section 2.6 Remark 4**: if $H$ is a complex Hilbert space and
$\Phi : C_0(\mathbb{N}, \mathbb{C}) \to B(H)$ is a bounded linear map such that $\Phi(e_k)$ has
rank one for every $k \in \mathbb{N}$, then $\Phi$ is completely bounded with
$\|\Phi\|_{\mathrm{cb}} \le 2\|\Phi\|$. -/
theorem thm_main_cb_c0 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (Φ : C₀(ℕ, ℂ) →L[ℂ] (H →L[ℂ] H))
    (hRank : ∀ k : ℕ,
      Module.finrank ℂ (LinearMap.range (Φ (c0Unit k)).toLinearMap) = 1) :
    Φ.IsCompletelyBounded ℂ ∧
      ∃ Ψ : CompletelyBoundedMap ℂ C₀(ℕ, ℂ) (H →L[ℂ] H),
        Ψ.toContinuousLinearMap = Φ ∧ ‖Ψ‖ ≤ 2 * ‖Φ‖ := by
  let coord : ℕ → C₀(ℕ, ℂ) →L[ℂ] ℂ := fun k ↦
    (c0EvalStarHom k).toContinuousLinearMap
  have hcoord_apply : ∀ (k : ℕ) (a : C₀(ℕ, ℂ)), coord k a = a k := fun k a ↦
    NonUnitalStarAlgHom.toContinuousLinearMap_apply (c0EvalStarHom k) a
  have hWeak : ∀ (a : C₀(ℕ, ℂ)) (u v : H),
      HasSum (fun k : ℕ ↦ coord k a * ⟪v, Φ (c0Unit k) u⟫_ℂ) ⟪v, Φ a u⟫_ℂ := by
    intro a u v
    let Λ : C₀(ℕ, ℂ) →L[ℂ] ℂ :=
      ((InnerProductSpace.toDual ℂ H v).comp (ContinuousLinearMap.apply ℂ H u)).comp Φ
    have hsum := Λ.hasSum (ZeroAtInftyContinuousMap.hasSum_smul_single_one a)
    have hterm : (fun k : ℕ ↦ Λ (a k • ZeroAtInftyContinuousMap.single k (1 : ℂ))) =
        (fun k : ℕ ↦ coord k a * ⟪v, Φ (c0Unit k) u⟫_ℂ) := by
      ext k
      simp only [Λ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
        InnerProductSpace.toDual_apply_apply, map_smul, smul_eq_mul, hcoord_apply, c0Unit_def]
    rw [hterm] at hsum
    exact hsum
  exact isCompletelyBounded_of_approx c0Unit coord embedFinC0
    norm_embedFinC0_le embedFinC0_single (matrixNorm_coord_le c0EvalStarHom) Φ hRank hWeak

end CompleteBoundednessRepairs

section Witnesses

/-- **Non-degenerate infinite-dimensional witness for `thm_main`**: on
$H = \ell^2(\mathbb{N}, \mathbb{C})$, the biorthogonal system
$x_k = (k+1)e_k$ and $y_k = (k+1)^{-1} e_k$ forms an unconditional Schauder frame
$u = \sum_{k=0}^\infty \langle y_k, u\rangle x_k$ such that $\{x_k\}$ is not a Bessel sequence
for any bound $B$, while `thm_main` produces nonzero rescaling scalars $\alpha_k$ making both
$\{\alpha_k x_k\}$ and $\{\overline{\alpha}_k^{-1} y_k\}$ Hilbert frames. -/
theorem thm_main_witness :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let x : ℕ → H := fun k ↦ ((k + 1 : ℕ) : ℂ) • lp.single 2 k (1 : ℂ)
    let y : ℕ → H := fun k ↦ (((k + 1 : ℕ) : ℂ)⁻¹) • lp.single 2 k (1 : ℂ)
    (∀ u : H, HasSum (fun k : ℕ ↦ ⟪y k, u⟫_ℂ • x k) u) ∧
      (∀ B : ℝ, ¬ InnerProductSpace.IsBesselFamily ℂ x B) ∧
      (∃ (α : ℕ → ℂ) (A B : ℝ), (∀ k : ℕ, α k ≠ 0) ∧
        InnerProductSpace.IsHilbertFrame ℂ (fun k ↦ α k • x k) A B ∧
        InnerProductSpace.IsHilbertFrame ℂ (fun k ↦ (star (α k))⁻¹ • y k) A B) := by
  intro H x y
  have hFrame : ∀ u : H, HasSum (fun k : ℕ ↦ ⟪y k, u⟫_ℂ • x k) u := by
    intro u
    have hterm : (fun k : ℕ ↦ ⟪y k, u⟫_ℂ • x k) = (fun k : ℕ ↦ u k • lp.single 2 k (1 : ℂ)) := by
      funext k
      have hk_ne : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hconj : (starRingEnd ℂ) (((k + 1 : ℕ) : ℂ)⁻¹) = (((k + 1 : ℕ) : ℂ)⁻¹) := by
        rw [map_inv₀, Complex.conj_natCast]
      dsimp [x, y]
      rw [inner_smul_left, hconj, lp.inner_single_left, smul_smul]
      simp only [RCLike.inner_apply, map_one, mul_one]
      congr 1
      field_simp [hk_ne]
    rw [hterm]
    let b : HilbertBasis ℕ ℂ H := default
    have hbk : ∀ k : ℕ, b k = lp.single 2 k (1 : ℂ) := fun k ↦ by
      rw [← HilbertBasis.repr_symm_single b k]; rfl
    have hb_repr : ∀ k : ℕ, b.repr u k = u k := fun k ↦ by
      rw [HilbertBasis.repr_apply_apply, hbk k, lp.inner_single_left]; simp
    simpa only [hb_repr, hbk] using b.hasSum_repr u
  have hNotBessel : ∀ B : ℝ, ¬ InnerProductSpace.IsBesselFamily ℂ x B := by
    intro B hB
    obtain ⟨N, hN⟩ := exists_nat_gt B
    let u : H := lp.single 2 N (1 : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
    have hle := hB.tsum_le u
    have hsingle : ‖⟪x N, u⟫_ℂ‖ ^ 2 ≤ ∑' k : ℕ, ‖⟪x k, u⟫_ℂ‖ ^ 2 :=
      (hB.summable u).le_tsum N (fun _ _ ↦ sq_nonneg _)
    have hinnerN : ‖⟪x N, u⟫_ℂ‖ ^ 2 = (N + 1 : ℝ) ^ 2 := by
      dsimp [x, u]; rw [inner_smul_left, lp.inner_single_left]; simp; norm_cast
    rw [hu_norm, one_pow, mul_one] at hle
    have hle' : (N + 1 : ℝ) ^ 2 ≤ B := hinnerN ▸ hsingle.trans hle
    nlinarith
  exact ⟨hFrame, hNotBessel, thm_main x y hFrame⟩

/-- **Non-degenerate finite-dimensional witness for `thm_main_cb_two`**: on
$H = \mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`), the coordinate-multiplier map
$\Phi(a)u = \sum_{k=0}^1 a(k)\langle e_k, u\rangle e_k$ satisfies $\|\Phi\| = 1$,
$\mathrm{rank}\,\Phi(e_k) = 1$ for each $k \in \mathrm{Fin}\, 2$, and is completely bounded with
$\|\Phi\|_{\mathrm{cb}} \le 2\|\Phi\|$ via `thm_main_cb_two`. -/
theorem thm_main_cb_witness :
    let H := EuclideanSpace ℂ (Fin 2)
    let x : Fin 2 → H := fun k ↦ EuclideanSpace.single k (1 : ℂ)
    let Φ : (Fin 2 → ℂ) →L[ℂ] (H →L[ℂ] H) := rankOneSumCLM x x
    ‖Φ‖ = 1 ∧
      (∀ k : Fin 2, Module.finrank ℂ (LinearMap.range (Φ (Pi.single k 1)).toLinearMap) = 1) ∧
      (Φ.IsCompletelyBounded ℂ ∧
        ∃ Ψ : CompletelyBoundedMap ℂ (Fin 2 → ℂ) (H →L[ℂ] H),
          Ψ.toContinuousLinearMap = Φ ∧ ‖Ψ‖ ≤ 2 * ‖Φ‖) := by
  intro H x Φ
  have hPhi_apply : ∀ (a : Fin 2 → ℂ) (u : H) (j : Fin 2), Φ a u j = a j * u j := by
    intro a u j
    rw [rankOneSumCLM_apply, Fin.sum_univ_two]
    dsimp [x]
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_smul, WithLp.ofLp_smul,
      EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_left]
    fin_cases j <;> simp
  have hNorm : ‖Φ‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ ?_
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) fun u ↦ ?_
      have hsq : ‖Φ a u‖ ^ 2 ≤ (‖a‖ * ‖u‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq (Φ a u), EuclideanSpace.norm_sq_eq u,
          Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [hPhi_apply, norm_mul, mul_pow]
        gcongr
        exact norm_le_pi_norm a j
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg a) (norm_nonneg u))).mp hsq
    · let a : Fin 2 → ℂ := fun _ ↦ 1
      let u : H := EuclideanSpace.single 0 (1 : ℂ)
      have ha_norm : ‖a‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp [a]
      have hu_norm : ‖u‖ = 1 := by dsimp [u]; rw [PiLp.norm_single, norm_one]
      have hPhi_au : Φ a u = u := by ext j; rw [hPhi_apply]; simp [a]
      calc (1 : ℝ) = ‖u‖ := hu_norm.symm
        _ = ‖Φ a u‖ := by rw [hPhi_au]
        _ ≤ ‖Φ a‖ * ‖u‖ := (Φ a).le_opNorm u
        _ ≤ (‖Φ‖ * ‖a‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (Φ.le_opNorm a) (norm_nonneg u)
        _ ≤ (‖Φ‖ * 1) * 1 := by rw [hu_norm]; gcongr
        _ = ‖Φ‖ := by ring
  have hRank : ∀ k : Fin 2,
      Module.finrank ℂ (LinearMap.range (Φ (Pi.single k 1)).toLinearMap) = 1 := by
    intro k
    have hrange : LinearMap.range (Φ (Pi.single k 1)).toLinearMap =
        Submodule.span ℂ ({x k} : Set H) := by
      refine le_antisymm ?_ ?_
      · rintro w ⟨u, rfl⟩
        rw [ContinuousLinearMap.coe_coe, rankOneSumCLM_single_one]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      · rw [Submodule.span_singleton_le_iff_mem]
        refine ⟨x k, ?_⟩
        rw [ContinuousLinearMap.coe_coe, rankOneSumCLM_single_one]
        have hxx : ⟪x k, x k⟫_ℂ = 1 := by
          dsimp [x]; rw [EuclideanSpace.inner_single_left]; simp
        rw [hxx, one_smul]
    have hxk_ne : x k ≠ 0 := by
      intro h0
      have hn : ‖x k‖ = 1 := by dsimp [x]; rw [PiLp.norm_single, norm_one]
      rw [h0, norm_zero] at hn
      exact zero_ne_one hn
    rw [hrange, finrank_span_singleton hxk_ne]
  exact ⟨hNorm, hRank, thm_main_cb_two Φ hRank⟩

end Witnesses

end Papers.arxiv_2508_02802
