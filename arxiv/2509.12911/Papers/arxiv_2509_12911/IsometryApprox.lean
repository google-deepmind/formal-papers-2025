module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lauritz van Luijk, Alexander Stottmeister,
   Henrik Wilming, "Uniqueness of purifications is equivalent to Haag duality", arXiv:2509.12911
   (v1), https://arxiv.org/abs/2509.12911v1, DOI: https://doi.org/10.1103/d7nm-gx37. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.VonNeumannAlgebra.Basic

import TauCeti.Analysis.InnerProductSpace.InvariantSubspace
import TauCeti.Analysis.InnerProductSpace.PartialIsometry

/-!
# Strong Unitary Approximation of Isometries in von Neumann Algebras

Given a concrete von Neumann algebra $M \subseteq \mathcal{B}(\mathcal{H})$ and an isometry
$s \in M$ ($s^* s = 1$), the Wold decomposition splits $\mathcal{H}$ into the reducing subspace
$\mathcal{K}_\infty = \bigcap_{n \ge 0} \mathrm{ran}(s^n)$ (on which $s$ is unitary) and the
orthogonal wandering subspaces $e_n \mathcal{H} = s^n(1 - s s^*)(s^*)^n \mathcal{H}$. Replacing
the forward shift on $e_0, \dots, e_N$ by the finite cyclic permutation
$$u_N = s q_\infty + (1 - q_\infty - p_N) + s (p_N - e_N) + (s^*)^N e_N \in \mathcal{U}(M)$$
approximates $s \xi$ arbitrarily closely in norm for any $\xi \in \mathcal{H}$.

## Main declarations

* `Papers.arxiv_2509_12911.exists_unitary_norm_sub_apply_lt_of_isometry`
-/

public section

open Filter Topology
open scoped InnerProductSpace InnerProduct ComplexOrder

namespace Papers.arxiv_2509_12911

section IsometryApprox

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Every isometry `s` in a von Neumann algebra `M` (`star s * s = 1`) is a strong-operator limit
of unitaries in `M`: for every `ξ : H` and `δ > 0`, there exists `u : unitary M` with
`‖(u : H →L[ℂ] H) ξ - s ξ‖ < δ`. -/
theorem exists_unitary_norm_sub_apply_lt_of_isometry
    {M : VonNeumannAlgebra H} {s : H →L[ℂ] H} (hsM : s ∈ M)
    (hs_iso : star s * s = 1) (ξ : H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ u : unitary M, ‖(u : H →L[ℂ] H) ξ - s ξ‖ < δ := by
  let e0 : H →L[ℂ] H := 1 - s * star s
  have he0M : e0 ∈ M := sub_mem (one_mem M) (mul_mem hsM (star_mem hsM))
  have he0_sa : IsSelfAdjoint e0 := by
    rw [IsSelfAdjoint, star_sub, star_one, star_mul, star_star]
  have he0_idem : e0 * e0 = e0 := by
    dsimp [e0]
    calc (1 - s * star s) * (1 - s * star s)
        = 1 - s * star s - s * star s + s * (star s * s) * star s := by noncomm_ring
      _ = 1 - s * star s := by rw [hs_iso, mul_one]; abel
  have he0_s : e0 * s = 0 := by
    dsimp [e0]; rw [sub_mul, one_mul, mul_assoc, hs_iso, mul_one, sub_self]
  have hspow_iso : ∀ n : ℕ, star (s ^ n) * s ^ n = 1 := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', star_mul, mul_assoc, ← mul_assoc (star s) s, hs_iso, one_mul, ih]
  let e : ℕ → H →L[ℂ] H := fun n ↦ (s ^ n) * e0 * star (s ^ n)
  have heM : ∀ n : ℕ, e n ∈ M := fun n ↦
    mul_mem (mul_mem (pow_mem hsM n) he0M) (star_mem (pow_mem hsM n))
  have he_sa : ∀ n : ℕ, IsSelfAdjoint (e n) := fun n ↦ by
    dsimp [e]; rw [IsSelfAdjoint, star_mul, star_mul, star_star, he0_sa.star_eq, mul_assoc]
  have he_orth : ∀ m n : ℕ, m ≠ n → e m * e n = 0 := by
    suffices hlt : ∀ m n : ℕ, m < n → e m * e n = 0 by
      intro m n hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact hlt m n h
      · have := congrArg star (hlt n m h)
        simpa [star_mul, (he_sa m).star_eq, (he_sa n).star_eq] using this
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    dsimp [e]
    have hpow : star (s ^ m) * s ^ (m + k + 1) = s * s ^ k := by
      rw [show m + k + 1 = m + (1 + k) by omega, pow_add, ← mul_assoc, hspow_iso m, one_mul,
        pow_add, pow_one]
    calc (s ^ m * e0 * star (s ^ m)) * (s ^ (m + k + 1) * e0 * star (s ^ (m + k + 1)))
        = s ^ m * e0 * (star (s ^ m) * s ^ (m + k + 1)) * e0 * star (s ^ (m + k + 1)) := by
          simp only [mul_assoc]
      _ = s ^ m * (e0 * s) * s ^ k * e0 * star (s ^ (m + k + 1)) := by
          rw [hpow]; simp only [mul_assoc]
      _ = 0 := by rw [he0_s, mul_zero, zero_mul, zero_mul, zero_mul]
  have he_idem : ∀ n : ℕ, e n * e n = e n := fun n ↦ by
    dsimp [e]
    calc (s ^ n * e0 * star (s ^ n)) * (s ^ n * e0 * star (s ^ n))
        = s ^ n * e0 * (star (s ^ n) * s ^ n) * e0 * star (s ^ n) := by simp only [mul_assoc]
      _ = s ^ n * (e0 * e0) * star (s ^ n) := by rw [hspow_iso n, mul_one]; simp only [mul_assoc]
      _ = e n := by rw [he0_idem]
  -- Define `q_inf`, the orthogonal projection onto `⋂ n : ℕ, (s ^ n).range.topologicalClosure`.
  let K_inf : Submodule ℂ H := ⨅ n : ℕ, (s ^ n).range.topologicalClosure
  have hK_inf_closed : IsClosed (K_inf : Set H) := by
    rw [Submodule.coe_iInf]
    exact isClosed_iInter fun n ↦ Submodule.isClosed_topologicalClosure _
  have : CompleteSpace K_inf := hK_inf_closed.completeSpace_coe
  let q_inf : H →L[ℂ] H := K_inf.starProjection
  have hq_inf_M : q_inf ∈ M := by
    rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
    intro y hy
    have hy_comm_s : Commute y s :=
      (VonNeumannAlgebra.mem_commutant_iff.mp hy s hsM).symm
    have hy_adj_comm_s : Commute (y†) s := by
      have hy_star : star y ∈ M.commutant := star_mem hy
      rw [Commute, SemiconjBy, ← ContinuousLinearMap.star_eq_adjoint]
      exact (VonNeumannAlgebra.mem_commutant_iff.mp hy_star s hsM).symm
    have hinv : K_inf ∈ Module.End.invtSubmodule (y : Module.End ℂ H) := by
      rw [Module.End.mem_invtSubmodule_iff_map_le]
      refine le_iInf fun n ↦ ?_
      have hle : K_inf ≤ (s ^ n).range.topologicalClosure := iInf_le _ n
      refine (Submodule.map_mono hle).trans ?_
      rw [← Module.End.mem_invtSubmodule_iff_map_le, Module.End.mem_invtSubmodule]
      refine Submodule.topologicalClosure_minimal _ ?_
        ((Submodule.isClosed_topologicalClosure _).preimage y.continuous)
      rintro _ ⟨v, rfl⟩
      refine Submodule.le_topologicalClosure _ ⟨y v, ?_⟩
      change (s ^ n) (y v) = y ((s ^ n) v)
      exact congrArg (fun L : H →L[ℂ] H ↦ L v) (hy_comm_s.pow_right n).symm
    have hinv_adj : K_inf ∈ Module.End.invtSubmodule (y† : Module.End ℂ H) := by
      rw [Module.End.mem_invtSubmodule_iff_map_le]
      refine le_iInf fun n ↦ ?_
      have hle : K_inf ≤ (s ^ n).range.topologicalClosure := iInf_le _ n
      refine (Submodule.map_mono hle).trans ?_
      rw [← Module.End.mem_invtSubmodule_iff_map_le, Module.End.mem_invtSubmodule]
      refine Submodule.topologicalClosure_minimal _ ?_
        ((Submodule.isClosed_topologicalClosure _).preimage (y†).continuous)
      rintro _ ⟨v, rfl⟩
      refine Submodule.le_topologicalClosure _ ⟨(y†) v, ?_⟩
      change (s ^ n) ((y†) v) = (y†) ((s ^ n) v)
      exact congrArg (fun L : H →L[ℂ] H ↦ L v) (hy_adj_comm_s.pow_right n).symm
    have hred := ContinuousLinearMap.isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hinv, hinv_adj⟩
    exact ((Submodule.isReducing_coe_iff_commute_starProjection.mp hred).eq).symm
  have hproj_sa : ∀ (K : Submodule ℂ H) [CompleteSpace K],
      star K.starProjection = K.starProjection := by
    intro K _
    ext x
    refine ext_inner_left ℂ fun w ↦ ?_
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) w
    obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) x
    have hp1 : K.starProjection (u₁ + v₁) = u₁ := by
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr hu₁,
        (Submodule.starProjection_apply_eq_zero_iff K).mpr hv₁, add_zero]
    have hp2 : K.starProjection (u₂ + v₂) = u₂ := by
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr hu₂,
        (Submodule.starProjection_apply_eq_zero_iff K).mpr hv₂, add_zero]
    rw [hp1, hp2, inner_add_left, inner_add_right,
      inner_eq_zero_symm.mp (hv₁ u₂ hu₂), hv₂ u₁ hu₁, add_zero]
  have hq_sa : star q_inf = q_inf := hproj_sa K_inf
  have hq_idem : q_inf * q_inf = q_inf :=
    ContinuousLinearMap.ext fun x ↦
      Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem K_inf x)
  have hs_maps_Kinf : ∀ x ∈ K_inf, s x ∈ K_inf := by
    intro x hx
    rw [Submodule.mem_iInf] at hx ⊢
    intro n
    cases n with
    | zero =>
      rw [pow_zero]
      exact Submodule.le_topologicalClosure _ ⟨s x, rfl⟩
    | succ m =>
      have hm := hx m
      rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe] at hm ⊢
      have hmap := mem_closure_image s.continuous.continuousAt hm
      refine closure_mono ?_ hmap
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, by rw [pow_succ']; rfl⟩
  have hq_s_q : q_inf * s * q_inf = s * q_inf := by
    ext x
    change (K_inf.starProjection (s (K_inf.starProjection x : H)) : H) =
      s (K_inf.starProjection x : H)
    exact Submodule.starProjection_eq_self_iff.mpr
      (hs_maps_Kinf _ (Submodule.starProjection_apply_mem K_inf x))
  have hq_range_s : ∀ x ∈ K_inf, x ∈ s.range := by
    intro x hx
    have hx1 : x ∈ (s ^ 1).range.topologicalClosure := (Submodule.mem_iInf _).mp hx 1
    rw [pow_one] at hx1
    have hiso_s : s.IsPartialIsometry :=
      ContinuousLinearMap.isPartialIsometry_iff_starMul.mpr
        (TauCeti.isPartialIsometry_iff.mpr (by rw [mul_assoc, hs_iso, mul_one]))
    rw [hiso_s.isClosed_range.submodule_topologicalClosure_eq] at hx1
    exact hx1
  have hstar_s_maps_Kinf : ∀ x ∈ K_inf, (star s) x ∈ K_inf := by
    intro x hx
    rw [Submodule.mem_iInf] at hx ⊢
    intro n
    have hn1 := hx (n + 1)
    have hiso_pow : (s ^ (n + 1)).IsPartialIsometry :=
      ContinuousLinearMap.isPartialIsometry_iff_starMul.mpr
        (TauCeti.isPartialIsometry_iff.mpr (by rw [mul_assoc, hspow_iso (n + 1), mul_one]))
    rw [hiso_pow.isClosed_range.submodule_topologicalClosure_eq] at hn1
    obtain ⟨v, hv⟩ := hn1
    rw [← hv, ContinuousLinearMap.coe_coe, pow_succ', ← mul_apply_eq_comp,
      ← mul_assoc, hs_iso, one_mul]
    exact Submodule.le_topologicalClosure _ ⟨v, rfl⟩
  have hq_comm_s : q_inf * s = s * q_inf := by
    have h1 : q_inf * star s * q_inf = star s * q_inf := by
      ext x
      change (K_inf.starProjection ((star s) (K_inf.starProjection x : H)) : H) =
        (star s) (K_inf.starProjection x : H)
      exact Submodule.starProjection_eq_self_iff.mpr
        (hstar_s_maps_Kinf _ (Submodule.starProjection_apply_mem K_inf x))
    have h2 := congrArg star h1
    rw [star_mul, star_mul, hq_sa, star_star, star_mul, hq_sa, star_star, ← mul_assoc] at h2
    exact h2.symm.trans hq_s_q
  have hq_e : ∀ n : ℕ, q_inf * e n = 0 := fun n ↦ by
    have he0_q : e0 * q_inf = 0 := by
      ext x
      obtain ⟨v, hv⟩ := hq_range_s _ (Submodule.starProjection_apply_mem K_inf x)
      change e0 (K_inf.starProjection x : H) = 0
      rw [← hv, ContinuousLinearMap.coe_coe, ← mul_apply_eq_comp, he0_s, zero_apply]
    dsimp [e]
    calc q_inf * (s ^ n * e0 * star (s ^ n))
        = (q_inf * s ^ n) * e0 * star (s ^ n) := by simp only [mul_assoc]
      _ = (s ^ n * q_inf) * e0 * star (s ^ n) := by
          have hc : Commute q_inf s := hq_comm_s
          rw [(hc.pow_right n).eq]
      _ = s ^ n * (q_inf * e0) * star (s ^ n) := by simp only [mul_assoc]
      _ = 0 := by
          have hqe0 : q_inf * e0 = 0 := by
            have := congrArg star he0_q
            simpa [star_mul, hq_sa, he0_sa.star_eq] using this
          rw [hqe0, mul_zero, zero_mul]
  have he_q : ∀ n : ℕ, e n * q_inf = 0 := fun n ↦ by
    have := congrArg star (hq_e n)
    simpa [star_mul, hq_sa, (he_sa n).star_eq] using this
  -- Partial sums `p N = ∑_{n=0}^N e n` converge strongly to `1 - q_inf`.
  let p : ℕ → H →L[ℂ] H := fun N ↦ ∑ n ∈ Finset.range (N + 1), e n
  have hpM : ∀ N : ℕ, p N ∈ M := fun N ↦ sum_mem fun n _ ↦ heM n
  have hp_sa : ∀ N : ℕ, IsSelfAdjoint (p N) := fun N ↦ by
    dsimp [p]; rw [IsSelfAdjoint, star_sum]
    exact Finset.sum_congr rfl fun n _ ↦ (he_sa n).star_eq
  have hp_idem : ∀ N : ℕ, p N * p N = p N := fun N ↦ by
    dsimp [p]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single m (fun n _ hnm ↦ he_orth m n hnm.symm)
      (fun hm' ↦ absurd hm hm'), he_idem m]
  have hp_q : ∀ N : ℕ, p N * q_inf = 0 := fun N ↦ by
    dsimp [p]; rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun n _ ↦ he_q n
  have hq_p : ∀ N : ℕ, q_inf * p N = 0 := fun N ↦ by
    dsimp [p]; rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun n _ ↦ hq_e n
  have hp_eN : ∀ N : ℕ, p N * e N = e N := fun N ↦ by
    dsimp [p]; rw [Finset.sum_mul]
    rw [Finset.sum_eq_single N (fun n _ hnN ↦ he_orth n N hnN)
      (fun hN' ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hN'), he_idem N]
  have heN_p : ∀ N : ℕ, e N * p N = e N := fun N ↦ by
    dsimp [p]; rw [Finset.mul_sum]
    rw [Finset.sum_eq_single N (fun n _ hnN ↦ he_orth N n hnN.symm)
      (fun hN' ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) hN'), he_idem N]
  have hone_sub_p : ∀ N : ℕ, 1 - p N = (s ^ (N + 1)) * star (s ^ (N + 1)) := fun N ↦ by
    induction N with
    | zero => simp [p, e, e0]
    | succ N ih =>
      have hp_succ : p (N + 1) = p N + e (N + 1) := Finset.sum_range_succ _ _
      rw [hp_succ, ← sub_sub, ih]
      dsimp [e, e0]
      calc s ^ (N + 1) * star (s ^ (N + 1)) -
            s ^ (N + 1) * (1 - s * star s) * star (s ^ (N + 1))
          = s ^ (N + 1) * (s * star s) * star (s ^ (N + 1)) := by
              simp only [sub_mul, mul_sub, mul_one]; abel
        _ = (s ^ (N + 1) * s) * (star s * star (s ^ (N + 1))) := by simp only [mul_assoc]
        _ = s ^ (N + 1 + 1) * star (s ^ (N + 1 + 1)) := by
              rw [pow_succ s (N + 1), star_mul, pow_succ s N, star_mul]
  -- Shift-cycle unitary
  -- `uOp N = s * q_inf + (1 - q_inf - p N) + s * (p N - e N) + star (s ^ N) * e N`.
  let uOp : ℕ → H →L[ℂ] H := fun N ↦
    s * q_inf + (1 - q_inf - p N) + s * (p N - e N) + star (s ^ N) * e N
  have huM : ∀ N : ℕ, uOp N ∈ M := fun N ↦
    add_mem (add_mem (add_mem (mul_mem hsM hq_inf_M)
      (sub_mem (sub_mem (one_mem M) hq_inf_M) (hpM N)))
      (mul_mem hsM (sub_mem (hpM N) (heM N))))
      (mul_mem (star_mem (pow_mem hsM N)) (heM N))
  have hu_unitary : ∀ N : ℕ, star (uOp N) * uOp N = 1 ∧ uOp N * star (uOp N) = 1 := by
    intro N
    have hspow_eN : (s ^ N) * star (s ^ N) * e N = e N := by
      dsimp [e]
      calc s ^ N * star (s ^ N) * (s ^ N * e0 * star (s ^ N))
          = (s ^ N * (star (s ^ N) * s ^ N)) * e0 * star (s ^ N) := by simp only [mul_assoc]
        _ = s ^ N * e0 * star (s ^ N) := by rw [hspow_iso N, mul_one]
    have heN_spow : e N * ((s ^ N) * star (s ^ N)) = e N := by
      have := congrArg star hspow_eN
      simpa [star_mul, (he_sa N).star_eq] using this
    have hs_pSub_star : s * (p N - e N) * star s = p N - e 0 := by
      have hp_split : p N - e N = ∑ n ∈ Finset.range N, e n := by
        dsimp [p]; rw [Finset.sum_range_succ]; abel
      rw [hp_split, Finset.mul_sum, Finset.sum_mul]
      have hterm : ∀ n ∈ Finset.range N, s * e n * star s = e (n + 1) := fun n _ ↦ by
        dsimp [e]; rw [pow_succ', star_mul]; simp only [mul_assoc]
      rw [Finset.sum_congr rfl hterm]
      dsimp [p]
      rw [Finset.sum_range_succ' e N]
      abel
    have hstar_sN_eN_star : (star (s ^ N) * e N) * star (star (s ^ N) * e N) = e 0 := by
      rw [star_mul, star_star, (he_sa N).star_eq]
      calc star (s ^ N) * e N * (e N * s ^ N)
          = star (s ^ N) * (e N * e N) * s ^ N := by simp only [mul_assoc]
        _ = star (s ^ N) * (s ^ N * e0 * star (s ^ N)) * s ^ N := by rw [he_idem N]
        _ = (star (s ^ N) * s ^ N) * e0 * (star (s ^ N) * s ^ N) := by simp only [mul_assoc]
        _ = e 0 := by
            dsimp [e]
            rw [hspow_iso N, one_mul, mul_one, pow_zero, star_one, one_mul, mul_one]
    have heN_star_sN_self : star (star (s ^ N) * e N) * (star (s ^ N) * e N) = e N := by
      rw [star_mul, star_star, (he_sa N).star_eq]
      calc e N * s ^ N * star (s ^ N) * e N
          = (e N * (s ^ N * star (s ^ N))) * e N := by simp only [mul_assoc]
        _ = e N := by rw [heN_spow, he_idem N]
    let d1 := q_inf
    let d2 := 1 - q_inf - p N
    let d3 := p N - e N
    let d4 := e N
    have hd_sum : d1 + d2 + d3 + d4 = 1 := by dsimp [d1, d2, d3, d4]; abel
    have hd1_sa : star d1 = d1 := hq_sa
    have hd2_sa : star d2 = d2 := by
      dsimp [d2]; rw [star_sub, star_sub, star_one, hq_sa, (hp_sa N).star_eq]
    have hd3_sa : star d3 = d3 := by
      dsimp [d3]; rw [star_sub, (hp_sa N).star_eq, (he_sa N).star_eq]
    have hd4_sa : star d4 = d4 := (he_sa N).star_eq
    have hd12 : d1 * d2 = 0 := by
      dsimp [d1, d2]; rw [mul_sub, mul_sub, mul_one, hq_idem, hq_p N, sub_self, sub_zero]
    have hd13 : d1 * d3 = 0 := by
      dsimp [d1, d3]; rw [mul_sub, hq_p N, hq_e N, sub_zero]
    have hd14 : d1 * d4 = 0 := hq_e N
    have hd23 : d2 * d3 = 0 := by
      dsimp [d2, d3]
      calc (1 - q_inf - p N) * (p N - e N)
          = (p N - e N) - (q_inf * p N - q_inf * e N) - (p N * p N - p N * e N) := by
              simp only [sub_mul, mul_sub, one_mul]; abel
        _ = 0 := by rw [hq_p N, hq_e N, hp_idem N, hp_eN N]; abel
    have hd24 : d2 * d4 = 0 := by
      dsimp [d2, d4]; rw [sub_mul, sub_mul, one_mul, hq_e N, hp_eN N, sub_zero, sub_self]
    have hd34 : d3 * d4 = 0 := by
      dsimp [d3, d4]; rw [sub_mul, hp_eN N, he_idem N, sub_self]
    let r1 := q_inf
    let r2 := 1 - q_inf - p N
    let r3 := p N - e 0
    let r4 := e 0
    have hr_sum : r1 + r2 + r3 + r4 = 1 := by dsimp [r1, r2, r3, r4]; abel
    have he0_p : e 0 * p N = e 0 := by
      dsimp [p]; rw [Finset.mul_sum]
      rw [Finset.sum_eq_single 0 (fun n _ hn0 ↦ he_orth 0 n hn0.symm)
        (fun h0' ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos N)) h0'), he_idem 0]
    have hp_e0 : p N * e 0 = e 0 := by
      have := congrArg star he0_p
      simpa [star_mul, (hp_sa N).star_eq, (he_sa 0).star_eq] using this
    have hr12 : r1 * r2 = 0 := hd12
    have hr13 : r1 * r3 = 0 := by
      dsimp [r1, r3]; rw [mul_sub, hq_p N, hq_e 0, sub_zero]
    have hr14 : r1 * r4 = 0 := hq_e 0
    have hr23 : r2 * r3 = 0 := by
      dsimp [r2, r3]
      calc (1 - q_inf - p N) * (p N - e 0)
          = (p N - e 0) - (q_inf * p N - q_inf * e 0) - (p N * p N - p N * e 0) := by
              simp only [sub_mul, mul_sub, one_mul]; abel
        _ = 0 := by rw [hq_p N, hq_e 0, hp_idem N, hp_e0]; abel
    have hr24 : r2 * r4 = 0 := by
      dsimp [r2, r4]; rw [sub_mul, sub_mul, one_mul, hq_e 0, hp_e0, sub_zero, sub_self]
    have hr34 : r3 * r4 = 0 := by
      dsimp [r3, r4]; rw [sub_mul, hp_e0, he_idem 0, sub_self]
    let a1 := s * q_inf
    let a2 := 1 - q_inf - p N
    let a3 := s * (p N - e N)
    let a4 := star (s ^ N) * e N
    have ha1_d : a1 * d1 = a1 := by dsimp [a1, d1]; rw [mul_assoc, hq_idem]
    have ha2_d : a2 * d2 = a2 := by
      dsimp [a2, d2]
      calc (1 - q_inf - p N) * (1 - q_inf - p N)
          = 1 - q_inf - p N - q_inf + q_inf * q_inf + q_inf * p N - p N + p N * q_inf +
            p N * p N := by simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
        _ = 1 - q_inf - p N := by rw [hq_idem, hq_p N, hp_q N, hp_idem N]; abel
    have ha3_d : a3 * d3 = a3 := by
      have hd3_idem : d3 * d3 = d3 := by
        dsimp [d3]
        calc (p N - e N) * (p N - e N) = p N * p N - p N * e N - e N * p N + e N * e N := by
              simp only [sub_mul, mul_sub]; abel
          _ = p N - e N := by rw [hp_idem N, hp_eN N, heN_p N, he_idem N]; abel
      dsimp [a3, d3]; rw [mul_assoc, hd3_idem]
    have ha4_d : a4 * d4 = a4 := by dsimp [a4, d4]; rw [mul_assoc, he_idem N]
    have ha1_r : r1 * a1 = a1 := by
      dsimp [r1, a1]
      calc q_inf * (s * q_inf) = (q_inf * s) * q_inf := by simp only [mul_assoc]
        _ = s * (q_inf * q_inf) := by rw [hq_comm_s]; simp only [mul_assoc]
        _ = s * q_inf := by rw [hq_idem]
    have ha2_r : r2 * a2 = a2 := ha2_d
    have ha3_r : r3 * a3 = a3 := by
      have h2 : s * (p N - e N) * star s * (s * (p N - e N)) = s * (p N - e N) := by
        calc s * (p N - e N) * star s * (s * (p N - e N))
            = s * (p N - e N) * (star s * s) * (p N - e N) := by simp only [mul_assoc]
          _ = s * (p N - e N) := by
              rw [hs_iso, mul_one]
              have hd3_idem : (p N - e N) * (p N - e N) = p N - e N := by
                calc (p N - e N) * (p N - e N) = p N * p N - p N * e N - e N * p N + e N * e N := by
                      simp only [sub_mul, mul_sub]; abel
                  _ = p N - e N := by rw [hp_idem N, hp_eN N, heN_p N, he_idem N]; abel
              rw [mul_assoc, hd3_idem]
      simpa [r3, a3, hs_pSub_star] using h2
    have ha4_r : r4 * a4 = a4 := by
      have h1 : (star (s ^ N) * e N) * star (star (s ^ N) * e N) * (star (s ^ N) * e N) =
          star (s ^ N) * e N := by
        rw [star_mul, star_star, (he_sa N).star_eq]
        calc star (s ^ N) * e N * (e N * s ^ N) * (star (s ^ N) * e N)
            = star (s ^ N) * (e N * e N) * (s ^ N * star (s ^ N) * e N) := by simp only [mul_assoc]
          _ = star (s ^ N) * e N := by rw [he_idem N, hspow_eN, mul_assoc, he_idem N]
      simp only [hstar_sN_eN_star] at h1
      exact h1
    have ortho_left {ai aj ri rj : H →L[ℂ] H}
        (hai : ri * ai = ai) (haj : rj * aj = aj) (hri : star ri = ri) (hrij : ri * rj = 0) :
        star ai * aj = 0 := by
      calc star ai * aj = star (ri * ai) * (rj * aj) := by rw [hai, haj]
        _ = star ai * (star ri * rj) * aj := by rw [star_mul]; simp only [mul_assoc]
        _ = 0 := by rw [hri, hrij, mul_zero, zero_mul]
    have ortho_right {ai aj di dj : H →L[ℂ] H}
        (hai : ai * di = ai) (haj : aj * dj = aj) (hdj : star dj = dj) (hdij : di * dj = 0) :
        ai * star aj = 0 := by
      calc ai * star aj = (ai * di) * star (aj * dj) := by rw [hai, haj]
        _ = ai * (di * star dj) * star aj := by rw [star_mul]; simp only [mul_assoc]
        _ = 0 := by rw [hdj, hdij, mul_zero, zero_mul]
    have hr1_sa : star r1 = r1 := hd1_sa
    have hr2_sa : star r2 = r2 := hd2_sa
    have hr3_sa : star r3 = r3 := by
      dsimp [r3]; rw [star_sub, (hp_sa N).star_eq, (he_sa 0).star_eq]
    have hr4_sa : star r4 = r4 := (he_sa 0).star_eq
    have ha1_star_a1 : star a1 * a1 = d1 := by
      dsimp [a1, d1]
      rw [star_mul, hq_sa, mul_assoc, ← mul_assoc (star s) s, hs_iso, one_mul, hq_idem]
    have ha2_star_a2 : star a2 * a2 = d2 := by
      change star d2 * d2 = d2; rw [hd2_sa]; exact ha2_d
    have ha3_star_a3 : star a3 * a3 = d3 := by
      dsimp [a3, d3]; rw [star_mul, hd3_sa, mul_assoc, ← mul_assoc (star s) s, hs_iso, one_mul]
      calc (p N - e N) * (p N - e N) = p N * p N - p N * e N - e N * p N + e N * e N := by
            simp only [sub_mul, mul_sub]; abel
        _ = p N - e N := by rw [hp_idem N, hp_eN N, heN_p N, he_idem N]; abel
    have ha4_star_a4 : star a4 * a4 = d4 := heN_star_sN_self
    have ha1_a1_star : a1 * star a1 = r1 := by
      dsimp [a1, r1]
      calc (s * q_inf) * star (s * q_inf)
          = s * (q_inf * q_inf) * star s := by rw [star_mul, hq_sa]; simp only [mul_assoc]
        _ = s * q_inf * star s := by rw [hq_idem]
        _ = q_inf * (s * star s) := by rw [← hq_comm_s]; simp only [mul_assoc]
        _ = q_inf := by
            have h1 : s * star s = 1 - e0 := by dsimp [e0]; abel
            have hqe0 : q_inf * e0 = 0 := by simpa [e] using hq_e 0
            rw [h1, mul_sub, mul_one, hqe0, sub_zero]
    have ha2_a2_star : a2 * star a2 = r2 := by
      change d2 * star d2 = d2; rw [hd2_sa]; exact ha2_d
    have ha3_a3_star : a3 * star a3 = r3 := by
      have hd3_idem : d3 * d3 = d3 := by
        dsimp [d3]
        calc (p N - e N) * (p N - e N) = p N * p N - p N * e N - e N * p N + e N * e N := by
              simp only [sub_mul, mul_sub]; abel
          _ = p N - e N := by rw [hp_idem N, hp_eN N, heN_p N, he_idem N]; abel
      have ha3_eq : a3 = s * d3 := rfl
      calc a3 * star a3
          = (s * d3) * star (s * d3) := by rw [ha3_eq]
        _ = s * (d3 * d3) * star s := by rw [star_mul, hd3_sa]; simp only [mul_assoc]
        _ = s * d3 * star s := by rw [hd3_idem]
        _ = r3 := hs_pSub_star
    have ha4_a4_star : a4 * star a4 = r4 := hstar_sN_eN_star
    have h_l12 := ortho_left ha1_r ha2_r hr1_sa hr12
    have h_l13 := ortho_left ha1_r ha3_r hr1_sa hr13
    have h_l14 := ortho_left ha1_r ha4_r hr1_sa hr14
    have h_l23 := ortho_left ha2_r ha3_r hr2_sa hr23
    have h_l24 := ortho_left ha2_r ha4_r hr2_sa hr24
    have h_l34 := ortho_left ha3_r ha4_r hr3_sa hr34
    have h_l21 : star a2 * a1 = 0 := by simpa using congrArg star h_l12
    have h_l31 : star a3 * a1 = 0 := by simpa using congrArg star h_l13
    have h_l41 : star a4 * a1 = 0 := by simpa using congrArg star h_l14
    have h_l32 : star a3 * a2 = 0 := by simpa using congrArg star h_l23
    have h_l42 : star a4 * a2 = 0 := by simpa using congrArg star h_l24
    have h_l43 : star a4 * a3 = 0 := by simpa using congrArg star h_l34
    have h_r12 := ortho_right ha1_d ha2_d hd2_sa hd12
    have h_r13 := ortho_right ha1_d ha3_d hd3_sa hd13
    have h_r14 := ortho_right ha1_d ha4_d hd4_sa hd14
    have h_r23 := ortho_right ha2_d ha3_d hd3_sa hd23
    have h_r24 := ortho_right ha2_d ha4_d hd4_sa hd24
    have h_r34 := ortho_right ha3_d ha4_d hd4_sa hd34
    have h_r21 : a2 * star a1 = 0 := by simpa using congrArg star h_r12
    have h_r31 : a3 * star a1 = 0 := by simpa using congrArg star h_r13
    have h_r41 : a4 * star a1 = 0 := by simpa using congrArg star h_r14
    have h_r32 : a3 * star a2 = 0 := by simpa using congrArg star h_r23
    have h_r42 : a4 * star a2 = 0 := by simpa using congrArg star h_r24
    have h_r43 : a4 * star a3 = 0 := by simpa using congrArg star h_r34
    refine ⟨?_, ?_⟩
    · change star (a1 + a2 + a3 + a4) * (a1 + a2 + a3 + a4) = 1
      calc star (a1 + a2 + a3 + a4) * (a1 + a2 + a3 + a4)
          = (star a1 * a1 + star a2 * a2 + star a3 * a3 + star a4 * a4) +
            (star a1 * a2 + star a1 * a3 + star a1 * a4 +
             star a2 * a1 + star a2 * a3 + star a2 * a4 +
             star a3 * a1 + star a3 * a2 + star a3 * a4 +
             star a4 * a1 + star a4 * a2 + star a4 * a3) := by
            simp only [star_add, add_mul, mul_add]; abel
        _ = d1 + d2 + d3 + d4 := by
            rw [ha1_star_a1, ha2_star_a2, ha3_star_a3, ha4_star_a4,
              h_l12, h_l13, h_l14, h_l21, h_l23, h_l24, h_l31, h_l32, h_l34, h_l41, h_l42, h_l43]
            abel
        _ = 1 := hd_sum
    · change (a1 + a2 + a3 + a4) * star (a1 + a2 + a3 + a4) = 1
      calc (a1 + a2 + a3 + a4) * star (a1 + a2 + a3 + a4)
          = (a1 * star a1 + a2 * star a2 + a3 * star a3 + a4 * star a4) +
            (a1 * star a2 + a1 * star a3 + a1 * star a4 +
             a2 * star a1 + a2 * star a3 + a2 * star a4 +
             a3 * star a1 + a3 * star a2 + a3 * star a4 +
             a4 * star a1 + a4 * star a2 + a4 * star a3) := by
            simp only [star_add, add_mul, mul_add]; abel
        _ = r1 + r2 + r3 + r4 := by
            rw [ha1_a1_star, ha2_a2_star, ha3_a3_star, ha4_a4_star,
              h_r12, h_r13, h_r14, h_r21, h_r23, h_r24, h_r31, h_r32, h_r34, h_r41, h_r42, h_r43]
            abel
        _ = 1 := hr_sum
  have horth_vec : ∀ m n : ℕ, m ≠ n → inner ℂ (e m ξ) (e n ξ) = 0 := by
    intro m n hne
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      (he_sa m).star_eq, ← mul_apply_eq_comp, he_orth m n hne, zero_apply, inner_zero_right]
  have hp_norm_sq : ∀ N : ℕ, ‖p N ξ‖ ^ 2 = ∑ n ∈ Finset.range (N + 1), ‖e n ξ‖ ^ 2 := by
    intro N
    dsimp [p]
    rw [sum_apply, ← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sum]
    have hre : ∀ k : ℕ, ‖e k ξ‖ ^ 2 = RCLike.reLm (inner ℂ (e k ξ) (e k ξ)) := fun k ↦
      (inner_self_eq_norm_sq (𝕜 := ℂ) (e k ξ)).symm
    simp_rw [hre]
    change RCLike.reLm (∑ i ∈ Finset.range (N + 1),
      inner ℂ (∑ j ∈ Finset.range (N + 1), e j ξ) (e i ξ)) =
      ∑ x ∈ Finset.range (N + 1), RCLike.reLm (inner ℂ (e x ξ) (e x ξ))
    rw [map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ congrArg (RCLike.reLm (K := ℂ)) ?_
    rw [sum_inner, Finset.sum_eq_single m (fun n _ hnm ↦ horth_vec n m hnm)
      (fun hm' ↦ absurd hm hm')]
  have hsum_le : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ‖e n ξ‖ ^ 2 ≤ ‖ξ‖ ^ 2 := by
    intro N
    rw [← hp_norm_sq N]
    have hp_le1 : ‖p N‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← inner_self_eq_norm_sq (𝕜 := ℂ)]
      have hdecomp : v = p N v + (1 - p N) v := by simp
      have horth_p : inner ℂ (p N v) ((1 - p N) v) = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
          (hp_sa N).star_eq, ← mul_apply_eq_comp, mul_sub, mul_one,
          hp_idem N, sub_self, zero_apply, inner_zero_right]
      have hpyth : (inner ℂ v v).re =
          (inner ℂ (p N v) (p N v)).re + (inner ℂ ((1 - p N) v) ((1 - p N) v)).re := by
        conv_lhs => rw [hdecomp]
        rw [inner_add_left, inner_add_right, inner_add_right, horth_p,
          ← inner_conj_symm ((1 - p N) v) (p N v), horth_p, map_zero]
        simp
      have hnonneg : 0 ≤ (inner ℂ ((1 - p N) v) ((1 - p N) v)).re := by
        rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]; exact sq_nonneg _
      simp only [RCLike.re_to_complex]
      linarith
    have hnorm_le := (p N).le_of_opNorm_le hp_le1 ξ
    nlinarith [norm_nonneg (p N ξ), norm_nonneg ξ]
  have hsumm : Summable fun n : ℕ ↦ ‖e n ξ‖ ^ 2 :=
    summable_of_sum_range_le (c := ‖ξ‖ ^ 2) (fun _ ↦ sq_nonneg _) fun N ↦ by
      cases N with
      | zero => simp
      | succ m => exact hsum_le m
  have hproj_norm : ∀ N : ℕ, ‖(1 - q_inf - p N) ξ‖ ^ 2 =
      ‖(1 - q_inf) ξ‖ ^ 2 - ∑ n ∈ Finset.range (N + 1), ‖e n ξ‖ ^ 2 := by
    intro N
    have hq_le_one_sub_p : (1 - q_inf - p N) * (1 - q_inf - p N) = 1 - q_inf - p N := by
      calc (1 - q_inf - p N) * (1 - q_inf - p N)
          = 1 - q_inf - p N - q_inf + q_inf * q_inf + q_inf * p N - p N + p N * q_inf +
            p N * p N := by simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
        _ = 1 - q_inf - p N := by rw [hq_idem, hq_p N, hp_q N, hp_idem N]; abel
    have hsub_sa : star (1 - q_inf - p N) = 1 - q_inf - p N := by
      rw [star_sub, star_sub, star_one, hq_sa, (hp_sa N).star_eq]
    have h1 : ‖(1 - q_inf - p N) ξ‖ ^ 2 = (inner ℂ ξ ((1 - q_inf - p N) ξ)).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, hsub_sa,
        ← mul_apply_eq_comp, hq_le_one_sub_p]
      rfl
    have h2 : ‖(1 - q_inf) ξ‖ ^ 2 = (inner ℂ ξ ((1 - q_inf) ξ)).re := by
      have h1q_idem : (1 - q_inf) * (1 - q_inf) = 1 - q_inf := by
        calc (1 - q_inf) * (1 - q_inf)
            = 1 - q_inf - q_inf + q_inf * q_inf := by
                simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
          _ = 1 - q_inf := by rw [hq_idem]; abel
      have h1q_sa : star (1 - q_inf) = 1 - q_inf := by rw [star_sub, star_one, hq_sa]
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, h1q_sa,
        ← mul_apply_eq_comp, h1q_idem]
      rfl
    rw [h1, h2, ← hp_norm_sq N]
    have hp_sq2 : ‖p N ξ‖ ^ 2 = (inner ℂ ξ (p N ξ)).re := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
        ← ContinuousLinearMap.star_eq_adjoint, (hp_sa N).star_eq,
        ← mul_apply_eq_comp, hp_idem N]
      rfl
    rw [hp_sq2]
    have hop : (1 - q_inf - p N) ξ = (1 - q_inf) ξ - p N ξ := by simp [sub_apply]
    rw [hop, inner_sub_right, Complex.sub_re]
  have htsum_eq : ∑' n : ℕ, ‖e n ξ‖ ^ 2 = ‖(1 - q_inf) ξ‖ ^ 2 := by
    let K_wand : Submodule ℂ H := ⨆ n : ℕ, (e n).range
    have horth_eq_Kinf : K_wandᗮ = K_inf := by
      ext v
      rw [Submodule.mem_orthogonal, Submodule.mem_iInf]
      refine ⟨fun hv n ↦ ?_, fun hv w hw ↦ ?_⟩
      · have hev : ∀ k : ℕ, e k v = 0 := fun k ↦ by
          have hk : e k v ∈ (e k).range := ⟨v, rfl⟩
          have hmem : e k v ∈ K_wand := Submodule.mem_iSup_of_mem k hk
          rw [← inner_self_eq_zero (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
            ← ContinuousLinearMap.star_eq_adjoint, (he_sa k).star_eq,
            ← mul_apply_eq_comp, he_idem k]
          exact hv (e k v) hmem
        have hpv : ∀ k : ℕ, p k v = 0 := fun k ↦ by
          dsimp [p]; rw [sum_apply]
          exact Finset.sum_eq_zero fun i _ ↦ hev i
        cases n with
        | zero =>
          rw [pow_zero]; exact Submodule.le_topologicalClosure _ ⟨v, rfl⟩
        | succ m =>
          have h1 : (1 - p m) v = v := by simp [hpv m]
          rw [hone_sub_p m, mul_apply_eq_comp] at h1
          exact Submodule.le_topologicalClosure _ ⟨star (s ^ (m + 1)) v, h1⟩
      · have hsub_orth : K_wand ≤ K_infᗮ := by
          refine iSup_le fun k ↦ ?_
          rintro _ ⟨u, rfl⟩ z hz
          have hqz : q_inf z = z := Submodule.starProjection_eq_self_iff.mpr hz
          have hq_adj : q_inf† = q_inf := by
            rw [← ContinuousLinearMap.star_eq_adjoint, hq_sa]
          rw [← hqz]
          nth_rw 1 [← hq_adj]
          rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.coe_coe,
            ← mul_apply_eq_comp, hq_e k, zero_apply, inner_zero_right]
        exact inner_eq_zero_symm.mp (hsub_orth hw v ((Submodule.mem_iInf _).mpr hv))
    have hcl_orth : K_wand.topologicalClosureᗮ = K_inf := by
      rw [← horth_eq_Kinf]
      refine le_antisymm
        (Submodule.orthogonal_le (Submodule.le_topologicalClosure K_wand))
        (fun u hu ↦ ?_)
      rw [Submodule.mem_orthogonal] at hu ⊢
      intro v hv
      have hclosed : IsClosed {w : H | inner ℂ w u = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      exact closure_minimal (fun w hw ↦ hu w hw) hclosed hv
    have hproj_zero : ∀ (K : Submodule ℂ H) [CompleteSpace K] {x : H},
        x ∈ Kᗮ → K.starProjection x = 0 := by
      intro K _ x hx
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, hproj_sa K]
      exact hx _ (Submodule.starProjection_apply_mem K _)
    have hproj_orth_add : ∀ (K : Submodule ℂ H) [CompleteSpace K] (x : H),
        K.starProjection x + Kᗮ.starProjection x = x := by
      intro K _ x
      obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) x
      have hu1 : K.starProjection u = u := Submodule.starProjection_eq_self_iff.mpr hu
      have hu2 : Kᗮ.starProjection u = 0 :=
        hproj_zero Kᗮ ((Submodule.le_orthogonal_orthogonal K) hu)
      have hv1 : K.starProjection v = 0 := hproj_zero K hv
      have hv2 : Kᗮ.starProjection v = v := Submodule.starProjection_eq_self_iff.mpr hv
      simp [map_add, hu1, hu2, hv1, hv2]
    have hcl_closed : IsClosed (K_wand.topologicalClosure : Set H) :=
      Submodule.isClosed_topologicalClosure _
    have : CompleteSpace K_wand.topologicalClosure := hcl_closed.completeSpace_coe
    have hproj_eq : (1 - q_inf) ξ = K_wand.topologicalClosure.starProjection ξ := by
      have horth_sum := hproj_orth_add K_wand.topologicalClosure ξ
      have h_orth_proj : K_wand.topologicalClosureᗮ.starProjection ξ = q_inf ξ := by
        have hmem1 : q_inf ξ ∈ K_wand.topologicalClosureᗮ := by
          rw [hcl_orth]; exact Submodule.starProjection_apply_mem K_inf ξ
        have hmem2 : ξ - q_inf ξ ∈ K_wand.topologicalClosureᗮᗮ := by
          rw [hcl_orth]
          have hsub_eq : ξ - q_inf ξ = K_infᗮ.starProjection ξ :=
            (eq_sub_of_add_eq' (hproj_orth_add K_inf ξ)).symm
          rw [hsub_eq]; exact Submodule.starProjection_apply_mem K_infᗮ ξ
        have hdecomp : ξ = q_inf ξ + (ξ - q_inf ξ) := (add_sub_cancel _ _).symm
        conv_lhs => rw [hdecomp]
        rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem1, hproj_zero _ hmem2, add_zero]
      rw [h_orth_proj] at horth_sum
      calc (1 - q_inf) ξ = ξ - q_inf ξ := by simp [sub_apply]
        _ = K_wand.topologicalClosure.starProjection ξ := (eq_sub_of_add_eq horth_sum).symm
    refine le_antisymm (hsumm.tsum_le_of_sum_le fun s ↦ ?_) ?_
    · obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range s
      calc ∑ n ∈ s, ‖e n ξ‖ ^ 2
          ≤ ∑ n ∈ Finset.range (N + 1), ‖e n ξ‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (hN.trans (Finset.range_mono (Nat.le_succ N)))
              fun _ _ _ ↦ sq_nonneg _
        _ ≤ ‖(1 - q_inf) ξ‖ ^ 2 := by
            have := hproj_norm N
            linarith [sq_nonneg ‖(1 - q_inf - p N) ξ‖]
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hmem_cl : (1 - q_inf) ξ ∈ K_wand.topologicalClosure := by
        rw [hproj_eq]; exact Submodule.starProjection_apply_mem _ ξ
      have hfin_approx : ∃ (N : ℕ) (w : H), w ∈ ⨆ n ∈ Finset.range (N + 1), (e n).range ∧
          ‖(1 - q_inf) ξ - w‖ < ε / (2 * (‖ξ‖ + 1)) := by
        have hspan_eq : K_wand = ⨆ N : ℕ, ⨆ n ∈ Finset.range (N + 1), (e n).range := by
          refine le_antisymm (iSup_le fun n ↦ ?_)
            (iSup_le fun N ↦ iSup₂_le fun n _ ↦ le_iSup (fun k : ℕ ↦ (e k).range) n)
          exact le_iSup_of_le n
            (le_iSup₂_of_le n (Finset.mem_range.mpr (Nat.lt_succ_self n)) le_rfl)
        rw [hspan_eq] at hmem_cl
        change (1 - q_inf) ξ ∈
          ((⨆ N : ℕ, ⨆ n ∈ Finset.range (N + 1), (e n).range).topologicalClosure : Set H)
          at hmem_cl
        rw [Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem_cl
        obtain ⟨w, hw_mem, hw_dist⟩ := hmem_cl (ε / (2 * (‖ξ‖ + 1))) (div_pos hε (by positivity))
        have hdir : Directed (· ≤ ·) fun N : ℕ ↦ ⨆ n ∈ Finset.range (N + 1), (e n).range := by
          intro a b; refine ⟨max a b, ?_, ?_⟩
          · exact iSup₂_le fun n hn ↦ le_iSup₂_of_le n
              (Finset.range_mono (Nat.succ_le_succ (le_max_left a b)) hn) le_rfl
          · exact iSup₂_le fun n hn ↦ le_iSup₂_of_le n
              (Finset.range_mono (Nat.succ_le_succ (le_max_right a b)) hn) le_rfl
        rw [Submodule.coe_iSup_of_directed _ hdir] at hw_mem
        obtain ⟨N, hN_mem⟩ := Set.mem_iUnion.mp hw_mem
        exact ⟨N, w, hN_mem, by rwa [dist_eq_norm] at hw_dist⟩
      obtain ⟨N, w, hw_mem, hw_dist⟩ := hfin_approx
      have hpw : p N w = w := by
        have hle : (⨆ n ∈ Finset.range (N + 1), (e n).range) ≤
            LinearMap.ker (1 - p N : H →ₗ[ℂ] H) := by
          refine iSup₂_le fun n hn ↦ ?_
          rintro _ ⟨u, rfl⟩
          rw [LinearMap.mem_ker, LinearMap.sub_apply]
          change (1 : H →L[ℂ] H) (e n u) - p N (e n u) = 0
          rw [one_apply_eq_self, sub_eq_zero, ← mul_apply_eq_comp]
          have heq : p N * e n = e n := by
            dsimp [p]; rw [Finset.sum_mul, Finset.sum_eq_single n (fun m _ hmn ↦ he_orth m n hmn)
              (fun hn' ↦ absurd hn hn'), he_idem n]
          exact (congrArg (fun L : H →L[ℂ] H ↦ L u) heq).symm
        have hker := hle hw_mem
        rw [LinearMap.mem_ker, LinearMap.sub_apply] at hker
        change (1 : H →L[ℂ] H) w - p N w = 0 at hker
        rw [one_apply_eq_self, sub_eq_zero] at hker
        exact hker.symm
      have horth_diff : inner ℂ ((1 - q_inf - p N) ξ) w = 0 := by
        rw [← hpw, ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
          (hp_sa N).star_eq, ← mul_apply_eq_comp]
        have hmul0 : p N * (1 - q_inf - p N) = 0 := by
          rw [mul_sub, mul_sub, mul_one, hp_q N, hp_idem N, sub_zero, sub_self]
        rw [hmul0, zero_apply, inner_zero_left]
      have hsq_eq : ‖(1 - q_inf - p N) ξ‖ ^ 2 =
          (inner ℂ ((1 - q_inf - p N) ξ) ((1 - q_inf) ξ - w)).re := by
        rw [inner_sub_right, horth_diff, sub_zero]
        have hsub_sa : star (1 - q_inf - p N) = 1 - q_inf - p N := by
          rw [star_sub, star_sub, star_one, hq_sa, (hp_sa N).star_eq]
        have h1 : ‖(1 - q_inf - p N) ξ‖ ^ 2 = (inner ℂ ξ ((1 - q_inf - p N) ξ)).re := by
          rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint]
          have hsub_idem : (1 - q_inf - p N) * (1 - q_inf - p N) = 1 - q_inf - p N := by
            calc (1 - q_inf - p N) * (1 - q_inf - p N)
                = 1 - q_inf - p N - q_inf + q_inf * q_inf + q_inf * p N - p N + p N * q_inf +
                  p N * p N := by simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
              _ = 1 - q_inf - p N := by rw [hq_idem, hq_p N, hp_q N, hp_idem N]; abel
          rw [hsub_sa, ← mul_apply_eq_comp, hsub_idem]
          rfl
        have h2 : inner ℂ ((1 - q_inf - p N) ξ) ((1 - q_inf) ξ) =
            inner ℂ ξ ((1 - q_inf - p N) ξ) := by
          rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
          have h1q_sa : star (1 - q_inf) = 1 - q_inf := by rw [star_sub, star_one, hq_sa]
          rw [h1q_sa, ← mul_apply_eq_comp]
          have hmul : (1 - q_inf) * (1 - q_inf - p N) = 1 - q_inf - p N := by
            calc (1 - q_inf) * (1 - q_inf - p N)
                = 1 - q_inf - p N - q_inf + q_inf * q_inf + q_inf * p N := by
                    simp only [sub_mul, mul_sub, one_mul, mul_one]; abel
              _ = 1 - q_inf - p N := by rw [hq_idem, hq_p N]; abel
          rw [hmul, ← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint, hsub_sa]
        rw [h1, h2]
      have hbound : ‖(1 - q_inf - p N) ξ‖ ^ 2 ≤ ε := by
        rw [hsq_eq]
        calc (inner ℂ ((1 - q_inf - p N) ξ) ((1 - q_inf) ξ - w)).re
            ≤ ‖inner ℂ ((1 - q_inf - p N) ξ) ((1 - q_inf) ξ - w)‖ := Complex.re_le_norm _
          _ ≤ ‖(1 - q_inf - p N) ξ‖ * ‖(1 - q_inf) ξ - w‖ := norm_inner_le_norm _ _
          _ ≤ (2 * (‖ξ‖ + 1)) * (ε / (2 * (‖ξ‖ + 1))) := by
              gcongr
              have h1 : ‖(1 - q_inf - p N) ξ‖ ≤ ‖(1 - q_inf) ξ‖ + ‖p N ξ‖ := by
                have hop : (1 - q_inf - p N) ξ = (1 - q_inf) ξ - p N ξ := by simp [sub_apply]
                rw [hop]; exact norm_sub_le _ _
              have h2 : ‖(1 - q_inf) ξ‖ ≤ ‖ξ‖ := by
                have hop : (1 - q_inf) ξ = K_infᗮ.starProjection ξ := by
                  rw [sub_apply, one_apply_eq_self]
                  exact (eq_sub_of_add_eq' (hproj_orth_add K_inf ξ)).symm
                rw [hop]
                exact Submodule.norm_starProjection_apply_le _ ξ
              have h3 : ‖p N ξ‖ ≤ ‖ξ‖ := by
                have hsq := hp_norm_sq N
                have hle := hsum_le N
                nlinarith [norm_nonneg (p N ξ), norm_nonneg ξ]
              linarith
          _ = ε := mul_div_cancel₀ ε (by positivity)
      have hsum_N := hsumm.sum_le_tsum (Finset.range (N + 1)) fun _ _ ↦ sq_nonneg _
      linarith [hproj_norm N]
  have hlim_sum : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1), ‖e n ξ‖ ^ 2)
      atTop (nhds (‖(1 - q_inf) ξ‖ ^ 2)) :=
    htsum_eq ▸ (hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  have hlim_proj : Tendsto (fun N : ℕ ↦ ‖(1 - q_inf - p N) ξ‖) atTop (nhds 0) := by
    have hsq : Tendsto (fun N : ℕ ↦ ‖(1 - q_inf - p N) ξ‖ ^ 2) atTop (nhds 0) := by
      simp_rw [hproj_norm]
      have hsub := Tendsto.sub (tendsto_const_nhds (x := ‖(1 - q_inf) ξ‖ ^ 2)) hlim_sum
      rwa [sub_self] at hsub
    have hsqrt := (Real.continuous_sqrt.tendsto _).comp hsq
    simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
    exact hsqrt
  have hlim_e : Tendsto (fun N : ℕ ↦ ‖e N ξ‖) atTop (nhds 0) := by
    have hsq : Tendsto (fun N : ℕ ↦ ‖e N ξ‖ ^ 2) atTop (nhds 0) :=
      hsumm.tendsto_atTop_zero
    have hsqrt := (Real.continuous_sqrt.tendsto _).comp hsq
    simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at hsqrt
    exact hsqrt
  have hlim_diff : Tendsto (fun N : ℕ ↦ ‖uOp N ξ - s ξ‖) atTop (nhds 0) := by
    refine squeeze_zero (g := fun N : ℕ ↦ ‖1 - s‖ * ‖(1 - q_inf - p N) ξ‖ + 2 * ‖e N ξ‖)
      (fun _ ↦ norm_nonneg _) (fun N ↦ ?_) ?_
    · have hdiffN : uOp N ξ - s ξ =
          (1 - s) ((1 - q_inf - p N) ξ) + (star (s ^ N) - s) (e N ξ) := by
        have h_op : uOp N - s = (1 - s) * (1 - q_inf - p N) + (star (s ^ N) - s) * e N := by
          dsimp [uOp]
          simp only [sub_mul, mul_sub, one_mul]
          abel
        exact DFunLike.congr_fun h_op ξ
      rw [hdiffN]
      refine (norm_add_le _ _).trans (add_le_add ((1 - s).le_opNorm _) ?_)
      have hnorm_op : ‖star (s ^ N) - s‖ ≤ 2 := by
        have hs1 : ‖s‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
          rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
            ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
            ← ContinuousLinearMap.adjoint_inner_right,
            ← ContinuousLinearMap.star_eq_adjoint, ← mul_apply_eq_comp,
            hs_iso, one_apply_eq_self]
        have hspow1 : ‖star (s ^ N)‖ ≤ 1 := by
          rw [norm_star]
          cases N with
          | zero =>
            rw [pow_zero]
            exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
          | succ m =>
            exact (norm_pow_le' s (Nat.succ_pos m)).trans (pow_le_one₀ (norm_nonneg _) hs1)
        exact (norm_sub_le _ _).trans (by linarith)
      exact ((star (s ^ N) - s).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hnorm_op (norm_nonneg _))
    · simpa using (tendsto_const_nhds.mul hlim_proj).add (tendsto_const_nhds.mul hlim_e)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim_diff δ hδ
  have hN0 := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hN0
  exact ⟨⟨⟨uOp N, huM N⟩, Unitary.mem_iff.mpr
    ⟨Subtype.ext (hu_unitary N).1, Subtype.ext (hu_unitary N).2⟩⟩, hN0⟩

end IsometryApprox

end Papers.arxiv_2509_12911
