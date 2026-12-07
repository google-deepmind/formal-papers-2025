module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Herrera, U. A. Rozikov, M. V. Velasco,
   "Ising Models with Hidden Markov Structure: Applications to Probabilistic Inference in
   Machine Learning", arXiv:2504.13927 (v2), https://arxiv.org/abs/2504.13927. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GraphicalModel.BeliefPropagation
public import Papers.arxiv_2504_13927.ConditionalInference

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Machine Learning Applications, Exact Tree Belief Propagation, and Infinite-Volume Posteriors

Formalization of Subsection 5.2 (energy mismatch signs, image denoising MAP optimality, anomaly
discrepancy, and exact sum-product belief propagation on finite tree balls via
`PaperLib.Probability.GraphicalModel.BeliefPropagation`) and the infinite-volume SGM
single-edge posterior bridge from Subsection 5.1 of F. Herrera, U. A. Rozikov, and M. V. Velasco
(`arXiv:2504.13927v2`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2504_13927

open Filter Finset ProbabilityTheory SimpleGraph Topology

section LocalDefEquations

private theorem condHiddenProb_eq {V : Type*} {G : SimpleGraph V} (hG : G.IsTree) [G.LocallyFinite]
    [DecidableEq V] (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) :
    condHiddenProb hG x₀ β J p h n s σ =
      finiteVolumeProb hG x₀ β J p h n s σ / finiteVolumeObsMarginal hG x₀ β J p h n σ :=
  rfl

private theorem condHiddenFactorizedWeight_eq {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] [DecidableEq V] (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ)
    (h : V → Bool → Bool → ℝ) (n : ℕ) (s σ : volumeBall hG x₀ n → Bool) :
    condHiddenFactorizedWeight hG x₀ β J p h n s σ =
      (∏ x : volumeBall hG x₀ n, ∏ y ∈ directSuccessors hG x₀ x.1,
        if hy : y ∈ volumeBall hG x₀ n then
          (Real.exp (2 * J * β)) ^ (isingSpin (s x) * isingSpin (s ⟨y, hy⟩) / 2)
        else 1) *
      (∏ x : volumeBall hG x₀ n, Real.exp (β * p (s x) (σ x))) *
      (∏ x ∈ boundarySphere hG x₀ n,
        if hx : x ∈ volumeBall hG x₀ n then
          boundaryRatio h x (s ⟨x, hx⟩) (σ ⟨x, hx⟩)
        else 1) :=
  rfl

private theorem edgeCondWeight_eq (θ a b c : ℝ) (z : Bool → Bool → ℝ) (s₁ s₂ σ₁ σ₂ : Bool) :
    edgeCondWeight θ a b c z s₁ s₂ σ₁ σ₂ =
      (if s₁ = s₂ then θ else 1) *
        channelLikelihood a b c s₁ σ₁ * channelLikelihood a b c s₂ σ₂ *
        z s₁ σ₁ * z s₂ σ₂ :=
  rfl

private theorem channelLikelihood_eq (a b c : ℝ) (s σ : Bool) :
    channelLikelihood a b c s σ =
      match s, σ with
      | false, false => 1
      | false, true => a
      | true, false => b
      | true, true => c :=
  rfl

private theorem tiBoundaryField_eq (k : ℕ) (β J : ℝ) (p : Bool → Bool → ℝ)
    (u v w : ℝ) (x : Group.InvolutionFreeProduct (Fin (k + 1))) (ε δ : Bool) :
    tiBoundaryField k β J p u v w x ε δ =
      let θ : ℝ := Real.exp (2 * J * β)
      let a : ℝ := channelParamA β p
      let b : ℝ := channelParamB β p
      let c : ℝ := channelParamC β p
      let D : ℝ := tiDenom θ u v w
      if x = 1 then
        match ε, δ with
        | false, false => 0
        | false, true => Real.log (((θ + u + v + θ⁻¹ * w) / D) ^ (k + 1))
        | true, false => Real.log (((θ⁻¹ + u + v + θ * w) / D) ^ (k + 1))
        | true, true => Real.log (((1 + θ⁻¹ * u + θ * v + w) / D) ^ (k + 1))
      else
        match ε, δ with
        | false, false => 0
        | false, true => Real.log (u / a)
        | true, false => Real.log (v / b)
        | true, true => Real.log (w / c) :=
  rfl

end LocalDefEquations

section MLPenaltyAndExactBP

variable {V : Type*} {G : SimpleGraph V}

/-- **Subsection 5.2 (single-edge energy difference)**: exact Hamiltonian difference for two
hidden configurations agreeing on emission sums and all other directed edges in $V_n$. -/
theorem bilayerHamiltonian_edge_mismatch_diff (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (J : ℝ) (p : Bool → Bool → ℝ) (n : ℕ) (s s' σ : volumeBall hG x₀ n → Bool)
    (x : volumeBall hG x₀ n) (y : V) (hyS : y ∈ directSuccessors hG x₀ x.1)
    (hyV : y ∈ volumeBall hG x₀ n)
    (hp : (∑ z : volumeBall hG x₀ n, p (s z) (σ z)) = ∑ z : volumeBall hG x₀ n, p (s' z) (σ z))
    (hother : ∀ (u : volumeBall hG x₀ n) (v : V) (_ : v ∈ directSuccessors hG x₀ u.1)
      (hvV : v ∈ volumeBall hG x₀ n), (u ≠ x ∨ v ≠ y) →
        isingSpin (s u) * isingSpin (s ⟨v, hvV⟩) = isingSpin (s' u) * isingSpin (s' ⟨v, hvV⟩)) :
    bilayerHamiltonian hG x₀ J p n s σ - bilayerHamiltonian hG x₀ J p n s' σ =
      -J * ((isingSpin (s x) * isingSpin (s ⟨y, hyV⟩) - isingSpin (σ x) * isingSpin (σ ⟨y, hyV⟩)) -
        (isingSpin (s' x) * isingSpin (s' ⟨y, hyV⟩) -
          isingSpin (σ x) * isingSpin (σ ⟨y, hyV⟩))) := by
  rw [bilayerHamiltonian_eq_general, bilayerHamiltonian_eq_general, hp]
  have hsub :
      (∑ u : volumeBall hG x₀ n, ∑ v ∈ directSuccessors hG x₀ u.1,
        if hv : v ∈ volumeBall hG x₀ n then J * (isingSpin (s u) * isingSpin (s ⟨v, hv⟩) -
            isingSpin (σ u) * isingSpin (σ ⟨v, hv⟩)) else 0) -
      (∑ u : volumeBall hG x₀ n, ∑ v ∈ directSuccessors hG x₀ u.1,
        if hv : v ∈ volumeBall hG x₀ n then J * (isingSpin (s' u) * isingSpin (s' ⟨v, hv⟩) -
            isingSpin (σ u) * isingSpin (σ ⟨v, hv⟩)) else 0) =
      J * ((isingSpin (s x) * isingSpin (s ⟨y, hyV⟩) -
          isingSpin (σ x) * isingSpin (σ ⟨y, hyV⟩)) -
        (isingSpin (s' x) * isingSpin (s' ⟨y, hyV⟩) -
          isingSpin (σ x) * isingSpin (σ ⟨y, hyV⟩))) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single x]
    · rw [← Finset.sum_sub_distrib, Finset.sum_eq_single y]
      · simp only [hyV, ↓reduceDIte]; ring
      · intro v hvS hvy; split_ifs with hvV
        · rw [hother x v hvS hvV (Or.inr hvy), sub_self]
        · exact sub_self 0
      · exact fun h ↦ (h hyS).elim
    · intro u _ hux; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun v hvS ↦ ?_; split_ifs with hvV
      · rw [hother u v hvS hvV (Or.inl hux), sub_self]
      · exact sub_self 0
    · exact fun h ↦ (h (Finset.mem_univ x)).elim
  linarith

/-- **Subsection 5.2 (sign of the ML mismatch penalty, line 713)**: for $J > 0$,
$s(x)s(y) < \sigma(x)\sigma(y)$ is penalized; for $J < 0$, $s(x)s(y) > \sigma(x)\sigma(y)$ is
penalized and $s(x)s(y) < \sigma(x)\sigma(y)$ is favored. -/
theorem finiteVolumeWeight_edge_mismatch_le (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) {β : ℝ} (hβ : 0 < β) (J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ)
    (n : ℕ) (s s' σ : volumeBall hG x₀ n → Bool) (x : volumeBall hG x₀ n) (y : V)
    (hyS : y ∈ directSuccessors hG x₀ x.1) (hyV : y ∈ volumeBall hG x₀ n)
    (hp : (∑ z : volumeBall hG x₀ n, p (s z) (σ z)) = ∑ z : volumeBall hG x₀ n, p (s' z) (σ z))
    (hh : (∑ z ∈ boundarySphere hG x₀ n,
        if hz : z ∈ volumeBall hG x₀ n then h z (s ⟨z, hz⟩) (σ ⟨z, hz⟩) else 0) =
      ∑ z ∈ boundarySphere hG x₀ n,
        if hz : z ∈ volumeBall hG x₀ n then h z (s' ⟨z, hz⟩) (σ ⟨z, hz⟩) else 0)
    (hother : ∀ (u : volumeBall hG x₀ n) (v : V) (_ : v ∈ directSuccessors hG x₀ u.1)
      (hvV : v ∈ volumeBall hG x₀ n), (u ≠ x ∨ v ≠ y) →
        isingSpin (s u) * isingSpin (s ⟨v, hvV⟩) = isingSpin (s' u) * isingSpin (s' ⟨v, hvV⟩)) :
    (0 < J → isingSpin (s x) * isingSpin (s ⟨y, hyV⟩) < isingSpin (σ x) * isingSpin (σ ⟨y, hyV⟩) →
      isingSpin (σ x) * isingSpin (σ ⟨y, hyV⟩) ≤ isingSpin (s' x) * isingSpin (s' ⟨y, hyV⟩) →
      bilayerHamiltonian hG x₀ J p n s' σ < bilayerHamiltonian hG x₀ J p n s σ ∧
        finiteVolumeWeight hG x₀ β J p h n s σ < finiteVolumeWeight hG x₀ β J p h n s' σ) ∧
    (J < 0 → isingSpin (σ x) * isingSpin (σ ⟨y, hyV⟩) < isingSpin (s x) * isingSpin (s ⟨y, hyV⟩) →
      isingSpin (s' x) * isingSpin (s' ⟨y, hyV⟩) ≤ isingSpin (σ x) * isingSpin (σ ⟨y, hyV⟩) →
      bilayerHamiltonian hG x₀ J p n s' σ < bilayerHamiltonian hG x₀ J p n s σ ∧
        finiteVolumeWeight hG x₀ β J p h n s σ < finiteVolumeWeight hG x₀ β J p h n s' σ) ∧
    (J < 0 → isingSpin (s x) * isingSpin (s ⟨y, hyV⟩) < isingSpin (σ x) * isingSpin (σ ⟨y, hyV⟩) →
      isingSpin (σ x) * isingSpin (σ ⟨y, hyV⟩) ≤ isingSpin (s' x) * isingSpin (s' ⟨y, hyV⟩) →
      bilayerHamiltonian hG x₀ J p n s σ < bilayerHamiltonian hG x₀ J p n s' σ ∧
        finiteVolumeWeight hG x₀ β J p h n s' σ < finiteVolumeWeight hG x₀ β J p h n s σ) := by
  have hdiff := bilayerHamiltonian_edge_mismatch_diff hG x₀ J p n s s' σ x y hyS hyV hp hother
  have hw_lt : ∀ {a b : volumeBall hG x₀ n → Bool},
      bilayerHamiltonian hG x₀ J p n a σ < bilayerHamiltonian hG x₀ J p n b σ →
      ((∑ z ∈ boundarySphere hG x₀ n,
          if hz : z ∈ volumeBall hG x₀ n then h z (b ⟨z, hz⟩) (σ ⟨z, hz⟩) else 0) =
        ∑ z ∈ boundarySphere hG x₀ n,
          if hz : z ∈ volumeBall hG x₀ n then h z (a ⟨z, hz⟩) (σ ⟨z, hz⟩) else 0) →
      finiteVolumeWeight hG x₀ β J p h n b σ < finiteVolumeWeight hG x₀ β J p h n a σ := by
    intro a b hlt hbe; rw [finiteVolumeWeight_def, finiteVolumeWeight_def, hbe]
    exact Real.exp_lt_exp.mpr (by nlinarith)
  refine ⟨fun hJ h1 h2 ↦ ?_, fun hJ h1 h2 ↦ ?_, fun hJ h1 h2 ↦ ?_⟩
  · have hH : bilayerHamiltonian hG x₀ J p n s' σ < bilayerHamiltonian hG x₀ J p n s σ := by
      nlinarith
    exact ⟨hH, hw_lt hH hh⟩
  · have hH : bilayerHamiltonian hG x₀ J p n s' σ < bilayerHamiltonian hG x₀ J p n s σ := by
      nlinarith
    exact ⟨hH, hw_lt hH hh⟩
  · have hH : bilayerHamiltonian hG x₀ J p n s σ < bilayerHamiltonian hG x₀ J p n s' σ := by
      nlinarith
    exact ⟨hH, hw_lt hH hh.symm⟩

/-- **Subsection 5.2 (Image denoising MAP recovery, line 709)**: for ferromagnetic coupling
$J \ge 0$, free boundary $h \equiv 0$, and an aligned-favoring emission channel
$p(!b_0, b_0) < p(b_0, b_0)$, a constant signal $\sigma_n \equiv b_0$ has strictly minimal
energy and strictly maximal posterior probability $\mu_n(\sigma_n \mid \sigma_n)$ over all
hidden configurations $s_n \ne \sigma_n$. -/
theorem condHiddenProb_denoising_map_of_const (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) {β : ℝ} (hβ : 0 < β) {J : ℝ} (hJ : 0 ≤ J) (p : Bool → Bool → ℝ) (b₀ : Bool)
    (hp : p (!b₀) b₀ < p b₀ b₀) (n : ℕ) {s : volumeBall hG x₀ n → Bool}
    (hs : s ≠ fun _ ↦ b₀) :
    bilayerHamiltonian hG x₀ J p n (fun _ ↦ b₀) (fun _ ↦ b₀) <
        bilayerHamiltonian hG x₀ J p n s (fun _ ↦ b₀) ∧
      condHiddenProb hG x₀ β J p (fun _ _ _ ↦ 0) n s (fun _ ↦ b₀) <
        condHiddenProb hG x₀ β J p (fun _ _ _ ↦ 0) n (fun _ ↦ b₀) (fun _ ↦ b₀) := by
  let σ : volumeBall hG x₀ n → Bool := fun _ ↦ b₀
  have hx₀ : ∃ x : volumeBall hG x₀ n, s x ≠ b₀ := by
    by_contra hall; push Not at hall; exact hs (funext hall)
  obtain ⟨x₁, hx₁⟩ := hx₀
  have hedge_le :
      (∑ x : volumeBall hG x₀ n, ∑ y ∈ directSuccessors hG x₀ x.1,
        if hy : y ∈ volumeBall hG x₀ n then
          J * (isingSpin (s x) * isingSpin (s ⟨y, hy⟩) -
            isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩))
        else 0) ≤ 0 := by
    refine Finset.sum_nonpos fun x _ ↦ Finset.sum_nonpos fun y _ ↦ ?_
    split_ifs with hy
    · have hprod : isingSpin (s x) * isingSpin (s ⟨y, hy⟩) ≤
          isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩) := by
        cases s x <;> cases s ⟨y, hy⟩ <;> cases b₀ <;>
          norm_num [σ, isingSpin_true, isingSpin_false]
      nlinarith
    · exact le_rfl
  have hsite_lt :
      (∑ x : volumeBall hG x₀ n, p (s x) (σ x)) <
        ∑ x : volumeBall hG x₀ n, p (σ x) (σ x) := by
    refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₁, Finset.mem_univ x₁, ?_⟩
    · by_cases hxb : s x = b₀
      · simp [σ, hxb]
      · have hnot : s x = !b₀ := by cases hb : s x <;> cases b₀ <;> simp_all
        simp [σ, hnot, hp.le]
    · have hnot : s x₁ = !b₀ := by cases hb : s x₁ <;> cases b₀ <;> simp_all
      simp [σ, hnot, hp]
  have hH_lt : bilayerHamiltonian hG x₀ J p n σ σ < bilayerHamiltonian hG x₀ J p n s σ := by
    rw [bilayerHamiltonian_eq_general, bilayerHamiltonian_eq_general]
    have hzero :
        (∑ x : volumeBall hG x₀ n, ∑ y ∈ directSuccessors hG x₀ x.1,
          if hy : y ∈ volumeBall hG x₀ n then
            J * (isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩) -
              isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩))
          else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> ring
    rw [hzero]; linarith
  refine ⟨hH_lt, ?_⟩
  rw [condHiddenProb_eq, condHiddenProb_eq,
    div_lt_div_iff_of_pos_right (finiteVolumeObsMarginal_pos hG x₀ β J p _ n σ),
    finiteVolumeProb_def, finiteVolumeProb_def,
    div_lt_div_iff_of_pos_right (finiteVolumePartition_pos hG x₀ β J p _ n),
    finiteVolumeWeight_def, finiteVolumeWeight_def]
  have hb0 :
      (∑ x ∈ boundarySphere hG x₀ n,
        if hx : x ∈ volumeBall hG x₀ n then (0 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> rfl
  rw [hb0, add_zero, add_zero]
  exact Real.exp_lt_exp.mpr (by nlinarith)

private lemma sum_edges_cayley1_ball1_bp (f : volumeBall (cayleyTree_isTree 1) 1 1 →
    volumeBall (cayleyTree_isTree 1) 1 1 → ℝ) :
    let r : volumeBall (cayleyTree_isTree 1) 1 1 :=
      ⟨1, (mem_volumeBall_iff (cayleyTree_isTree 1)).mpr (by simp)⟩
    (∑ x : volumeBall (cayleyTree_isTree 1) 1 1,
      ∑ z ∈ directSuccessors (cayleyTree_isTree 1) 1 x.1,
        if hz : z ∈ volumeBall (cayleyTree_isTree 1) 1 1 then f x ⟨z, hz⟩ else 0) =
    ∑ z ∈ directSuccessors (cayleyTree_isTree 1) 1 1,
      if hz : z ∈ volumeBall (cayleyTree_isTree 1) 1 1 then f r ⟨z, hz⟩ else 0 := by
  dsimp only
  let r : volumeBall (cayleyTree_isTree 1) 1 1 :=
    ⟨1, (mem_volumeBall_iff (cayleyTree_isTree 1)).mpr (by simp)⟩
  refine Finset.sum_eq_single r (fun x _ hxr ↦ Finset.sum_eq_zero fun z hzS ↦ ?_)
    (fun h ↦ (h (Finset.mem_univ r)).elim)
  have hle := (mem_volumeBall_iff (cayleyTree_isTree 1)).mp x.2
  have hpos := (cayleyTree_isTree 1).vertexLength_pos_of_ne (o := 1) (fun h ↦ hxr (Subtype.ext h))
  rw [SimpleGraph.vertexLength_def] at hpos
  have hnot : z ∉ volumeBall (cayleyTree_isTree 1) 1 1 := by
    rw [mem_volumeBall_iff]
    have := ((mem_directSuccessors_iff (cayleyTree_isTree 1)).mp hzS).2; omega
  simp [hnot]

/-- **Subsection 5.2 counterexample (line 713)**: on `cayleyTreeGraph 1` ($n = 1$) at
$J = -1, \beta = 1, p \equiv 0, h \equiv 0$, $s(1)s(y) > \sigma(1)\sigma(y)$ has strictly higher
energy and lower probability than $s'(1)s'(y) < \sigma'(1)\sigma'(y)$. -/
theorem erratum_sec5_negJ_sign :
    let r : volumeBall (cayleyTree_isTree 1) 1 1 :=
      ⟨1, (mem_volumeBall_iff (cayleyTree_isTree 1)).mpr (by simp)⟩
    let s : volumeBall (cayleyTree_isTree 1) 1 1 → Bool := fun _ ↦ true
    let σ : volumeBall (cayleyTree_isTree 1) 1 1 → Bool := fun z ↦ decide (z.1 = 1)
    let s' : volumeBall (cayleyTree_isTree 1) 1 1 → Bool := fun z ↦ decide (z.1 = 1)
    let σ' : volumeBall (cayleyTree_isTree 1) 1 1 → Bool := fun _ ↦ true
    (∀ (y : Group.InvolutionFreeProduct (Fin 2))
      (_ : y ∈ directSuccessors (cayleyTree_isTree 1) 1 1)
      (hyV : y ∈ volumeBall (cayleyTree_isTree 1) 1 1),
        isingSpin (σ r) * isingSpin (σ ⟨y, hyV⟩) < isingSpin (s r) * isingSpin (s ⟨y, hyV⟩) ∧
        isingSpin (s' r) * isingSpin (s' ⟨y, hyV⟩) < isingSpin (σ' r) * isingSpin (σ' ⟨y, hyV⟩)) ∧
    bilayerHamiltonian (cayleyTree_isTree 1) 1 (-1) (fun _ _ ↦ 0) 1 s' σ' <
      bilayerHamiltonian (cayleyTree_isTree 1) 1 (-1) (fun _ _ ↦ 0) 1 s σ ∧
    finiteVolumeProb (cayleyTree_isTree 1) 1 1 (-1) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) 1 s σ <
      finiteVolumeProb (cayleyTree_isTree 1) 1 1 (-1) (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) 1 s' σ' := by
  classical
  dsimp only
  let r : volumeBall (cayleyTree_isTree 1) 1 1 :=
    ⟨1, (mem_volumeBall_iff (cayleyTree_isTree 1)).mpr (by simp)⟩
  have hne1 : ∀ y ∈ directSuccessors (cayleyTree_isTree 1) 1 1, y ≠ 1 := fun y hy heq ↦ by
    subst heq; have := ((mem_directSuccessors_iff (cayleyTree_isTree 1)).mp hy).2; simp at this
  have hmem1 : ∀ y ∈ directSuccessors (cayleyTree_isTree 1) 1 1,
      y ∈ volumeBall (cayleyTree_isTree 1) 1 1 := fun y hy ↦ by
    have := ((mem_directSuccessors_iff (cayleyTree_isTree 1)).mp hy).2
    rw [SimpleGraph.dist_self, zero_add] at this; exact (mem_volumeBall_iff _).mpr (by omega)
  have hH_eval : ∀ a b : volumeBall (cayleyTree_isTree 1) 1 1 → Bool,
      bilayerHamiltonian (cayleyTree_isTree 1) 1 (-1) (fun _ _ ↦ 0) 1 a b =
        ∑ y ∈ directSuccessors (cayleyTree_isTree 1) 1 1,
          if hy : y ∈ volumeBall (cayleyTree_isTree 1) 1 1 then
            isingSpin (a r) * isingSpin (a ⟨y, hy⟩) - isingSpin (b r) * isingSpin (b ⟨y, hy⟩)
          else 0 := fun a b ↦ by
    rw [bilayerHamiltonian_eq_general]; simp only [Finset.sum_const_zero, sub_zero, neg_one_mul]
    rw [sum_edges_cayley1_ball1_bp (fun u v ↦
      -(isingSpin (a u) * isingSpin (a v) - isingSpin (b u) * isingSpin (b v))),
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
  have hH1 : bilayerHamiltonian (cayleyTree_isTree 1) 1 (-1) (fun _ _ ↦ 0) 1
      (fun _ ↦ true) (fun z ↦ decide (z.1 = 1)) = 4 := by
    rw [hH_eval, Finset.sum_congr rfl (fun y hyS ↦
      show (if _ : y ∈ volumeBall (cayleyTree_isTree 1) 1 1 then
        isingSpin true * isingSpin true -
          isingSpin (decide (r.1 = 1)) * isingSpin (decide (y = 1)) else 0) = (2 : ℝ) by
        simp only [hmem1 y hyS, ↓reduceDIte, r, decide_true, decide_eq_false (hne1 y hyS),
          isingSpin_true, isingSpin_false]; norm_num),
      Finset.sum_const, card_directSuccessors_cayleyTree_root]; norm_num
  have hH2 : bilayerHamiltonian (cayleyTree_isTree 1) 1 (-1) (fun _ _ ↦ 0) 1
      (fun z ↦ decide (z.1 = 1)) (fun _ ↦ true) = -4 := by
    have heq : bilayerHamiltonian (cayleyTree_isTree 1) 1 (-1) (fun _ _ ↦ 0) 1
        (fun z ↦ decide (z.1 = 1)) (fun _ ↦ true) =
        -bilayerHamiltonian (cayleyTree_isTree 1) 1 (-1) (fun _ _ ↦ 0) 1
          (fun _ ↦ true) (fun z ↦ decide (z.1 = 1)) := by
      rw [hH_eval, hH_eval, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring
    linarith [hH1]
  refine ⟨fun y hyS _ ↦ by
      simp only [decide_true, decide_eq_false (hne1 y hyS), isingSpin_true, isingSpin_false]
      norm_num, by linarith, ?_⟩
  rw [finiteVolumeProb_def, finiteVolumeProb_def]
  refine div_lt_div_of_pos_right ?_ (finiteVolumePartition_pos _ _ _ _ _ _ _)
  rw [finiteVolumeWeight_def, finiteVolumeWeight_def, hH1, hH2,
    show (∑ x ∈ boundarySphere (cayleyTree_isTree 1) 1 1,
      if _ : x ∈ volumeBall (cayleyTree_isTree 1) 1 1 then (0 : ℝ) else 0) = 0 from
      Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> rfl, add_zero, add_zero]
  exact Real.exp_lt_exp.mpr (by norm_num)

/-- **Subsection 5.2 (anomaly detection discrepancy, line 715)**: $|s_1 s_2 - \sigma_1 \sigma_2|$
equals $0$ when alignments match and $2$ otherwise. -/
theorem edgeAnomalyDiscrepancy_eq (s₁ s₂ σ₁ σ₂ : Bool) :
    |isingSpin s₁ * isingSpin s₂ - isingSpin σ₁ * isingSpin σ₂| =
      if (s₁ == s₂) = (σ₁ == σ₂) then 0 else 2 := by
  cases s₁ <;> cases s₂ <;> cases σ₁ <;> cases σ₂ <;> norm_num [isingSpin_true, isingSpin_false]

/-- The induced subgraph of a locally finite tree on any closed root ball $V_n$ is a tree. -/
theorem isTree_induce_volumeBall (hG : G.IsTree) [G.LocallyFinite] (x₀ : V) (n : ℕ) :
    (G.induce (volumeBall hG x₀ n : Set V)).IsTree := by
  refine ⟨?_, fun _ _ hc ↦ hG.isAcyclic _
    (hc.map (f := (SimpleGraph.Embedding.induce (volumeBall hG x₀ n : Set V)).toHom)
      Subtype.val_injective)⟩
  have hx₀V : x₀ ∈ (volumeBall hG x₀ n : Set V) := by simp
  have : Nonempty (volumeBall hG x₀ n : Set V) := ⟨⟨x₀, hx₀V⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  have hreach : ∀ d : ℕ, ∀ x : (volumeBall hG x₀ n : Set V), G.dist x₀ x.1 = d →
      (G.induce (volumeBall hG x₀ n : Set V)).Reachable ⟨x₀, hx₀V⟩ x := by
    intro d; induction d with
    | zero => intro x hx; exact (Subtype.ext ((hG.vertexLength_eq_zero_iff (o := x₀)).mp hx) :
        x = ⟨x₀, hx₀V⟩) ▸ SimpleGraph.Reachable.refl _
    | succ d ih =>
      intro x hx
      have hne : x.1 ≠ x₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hx; omega
      have hlen := hG.vertexLength_treeParent_add_one (o := x₀) hne
      rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlen
      have hpV : hG.treeParent x₀ x.1 ∈ (volumeBall hG x₀ n : Set V) :=
        (mem_volumeBall_iff hG).mpr (by have := (mem_volumeBall_iff hG).mp x.2; omega)
      have hpd : G.dist x₀ (hG.treeParent x₀ x.1) = d := by omega
      exact (ih ⟨hG.treeParent x₀ x.1, hpV⟩ hpd).trans
        (SimpleGraph.Adj.reachable (hG.adj_treeParent hne))
  exact (hreach _ u rfl).symm.trans (hreach _ v rfl)

/-- Single-node graphical potential for the conditional posterior on $V_n$. -/
@[expose] noncomputable def condNodePot (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (σ : volumeBall hG x₀ n → Bool) (x : volumeBall hG x₀ n) (b : Bool) : ℝ :=
  Real.exp (β * p b (σ x)) *
    if x.1 ∈ boundarySphere hG x₀ n then boundaryRatio h x.1 b (σ x) else 1

/-- Pairwise edge potential $\exp(2 J \beta)^{s_a s_b / 2}$ for the conditional posterior. -/
@[expose] noncomputable def condPairPot (β J : ℝ) (a b : Bool) : ℝ :=
  (Real.exp (2 * J * β)) ^ (isingSpin a * isingSpin b / 2)

/-- Symmetry of the pairwise hidden-spin potential `condPairPot`. -/
theorem isSymmPairPot_condPairPot {W : Type*} (β J : ℝ) :
    IsSymmPairPotential (fun (_ _ : W) ↦ condPairPot β J) :=
  fun _ _ a b ↦ by simp only [condPairPot, mul_comm (isingSpin a)]

/-- **Exact graphical-model identification**: `condHiddenFactorizedWeight` on
$V_n$ equals `ProbabilityTheory.pairwiseWeight` on the induced finite tree $G[V_n]$. -/
theorem condHiddenFactorizedWeight_eq_pairwiseWeight (hG : G.IsTree) [G.LocallyFinite]
    [DecidableEq V] (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) :
    condHiddenFactorizedWeight hG x₀ β J p h n s σ =
      pairwiseWeight (G.induce (volumeBall hG x₀ n : Set V))
        (condNodePot hG x₀ β p h n σ) (fun _ _ ↦ condPairPot β J)
        (isSymmPairPot_condPairPot β J) s := by
  classical
  rw [pairwiseWeight_def, condHiddenFactorizedWeight_eq]
  have hnode :
      (∏ x : volumeBall hG x₀ n, Real.exp (β * p (s x) (σ x))) *
        (∏ x ∈ boundarySphere hG x₀ n,
          if hx : x ∈ volumeBall hG x₀ n then
            boundaryRatio h x (s ⟨x, hx⟩) (σ ⟨x, hx⟩) else 1) =
      @Finset.prod _ _ _ (@Finset.univ (volumeBall hG x₀ n : Set V) _)
        (fun x ↦ condNodePot hG x₀ β p h n σ x (s x)) := by
    rw [Finset.prod_congr (s₂ := Finset.univ) (by ext; simp) fun _ _ ↦ rfl]
    simp only [condNodePot, Finset.prod_mul_distrib]; congr 1; rw [← Finset.prod_filter]
    exact Finset.prod_bij (fun x hx ↦ ⟨x, boundarySphere_subset_volumeBall hG x₀ n hx⟩)
      (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
      (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
      (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2, Subtype.ext rfl⟩)
      (fun x hx ↦ by simp [boundarySphere_subset_volumeBall hG x₀ n hx])
  have hedge :
      (∏ x : volumeBall hG x₀ n, ∏ y ∈ directSuccessors hG x₀ x.1,
        if hy : y ∈ volumeBall hG x₀ n then
          (Real.exp (2 * J * β)) ^ (isingSpin (s x) * isingSpin (s ⟨y, hy⟩) / 2) else 1) =
      ∏ e ∈ (G.induce (volumeBall hG x₀ n : Set V)).edgeFinset,
        edgePotential (fun _ _ ↦ condPairPot β J) (isSymmPairPot_condPairPot β J) s e := by
    let F : volumeBall hG x₀ n → volumeBall hG x₀ n → ℝ := fun u v ↦
      (Real.exp (2 * J * β)) ^ (isingSpin (s u) * isingSpin (s v) / 2)
    have hstep1 : (∏ x : volumeBall hG x₀ n, ∏ y ∈ directSuccessors hG x₀ x.1,
          if hy : y ∈ volumeBall hG x₀ n then F x ⟨y, hy⟩ else 1) =
        ∏ x : volumeBall hG x₀ n, ∏ y : volumeBall hG x₀ n,
          if y.1 ∈ directSuccessors hG x₀ x.1 then F x y else 1 := by
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [← Finset.prod_filter, ← Finset.prod_subset (Finset.filter_subset
        (· ∈ volumeBall hG x₀ n) (directSuccessors hG x₀ x.1)) fun y hyS hnot ↦ by
          have : y ∉ volumeBall hG x₀ n := fun hv ↦ hnot (Finset.mem_filter.mpr ⟨hyS, hv⟩)
          simp [this]]
      exact Finset.prod_bij (fun y hy ↦ ⟨y, (Finset.mem_filter.mp hy).2⟩)
        (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).1⟩)
        (fun _ _ _ _ heq ↦ congrArg Subtype.val heq)
        (fun y hy ↦ ⟨y.1, Finset.mem_filter.mpr
          ⟨(Finset.mem_filter.mp hy).2, y.2⟩, Subtype.ext rfl⟩)
        (fun y hy ↦ by simp [(Finset.mem_filter.mp hy).2])
    rw [hstep1, ← Fintype.prod_prod_type', ← Finset.prod_filter]
    refine Finset.prod_bij (fun q _ ↦ s(q.1, q.2))
      (fun _ hq ↦ SimpleGraph.mem_edgeFinset.mpr
        ((mem_directSuccessors_iff hG).mp (Finset.mem_filter.mp hq).2).1)
      (fun _ hq₁ _ hq₂ heq ↦ by
        have hd₁ := ((mem_directSuccessors_iff hG).mp (Finset.mem_filter.mp hq₁).2).2
        have hd₂ := ((mem_directSuccessors_iff hG).mp (Finset.mem_filter.mp hq₂).2).2
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso; rw [h1, h2] at hd₁; omega)
      (fun e he ↦ by
        induction e using Sym2.ind with
        | _ u v =>
          rcases (hG.adj_iff_isChild_or_isChild (o := x₀)).mp (SimpleGraph.mem_edgeFinset.mp he)
            with huv | hvu
          · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (mem_directSuccessors_iff hG).mpr (hG.isChild_iff_adj_and_dist_eq.mp huv)⟩, rfl⟩
          · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (mem_directSuccessors_iff hG).mpr (hG.isChild_iff_adj_and_dist_eq.mp hvu)⟩,
              Sym2.eq_swap⟩) (fun _ _ ↦ rfl)
  rw [mul_assoc, hnode, hedge, mul_comm]; convert rfl

/-- **Subsection 5.2 (Exact Belief Propagation on $V_n$, lines 717–721)**: under the gauge
$h_{-1, -1, x} \equiv 0$, synchronous sum-product message passing on $G[V_n]$ converges in $|V_n|$
steps from any initial messages to the unique fixed point `mStar`, and computes every exact
single-site conditional marginal. -/
theorem condHiddenMarginal_eq_bp (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ)
    (hgauge : ∀ x : V, h x false false = 0) (n : ℕ) (σ : volumeBall hG x₀ n → Bool)
    (x : volumeBall hG x₀ n) (b : Bool) :
    let T := G.induce (volumeBall hG x₀ n : Set V)
    let φ := condNodePot hG x₀ β p h n σ
    let ψ : volumeBall hG x₀ n → volumeBall hG x₀ n → Bool → Bool → ℝ := fun _ _ ↦ condPairPot β J
    let mStar := sumProductFixedPoint T φ ψ
    (∀ m₀ : volumeBall hG x₀ n → volumeBall hG x₀ n → Bool → ℝ,
      (sumProductStep T φ ψ)^[Fintype.card (volumeBall hG x₀ n)] m₀ = mStar) ∧
    (∀ m, sumProductStep T φ ψ m = m → m = mStar) ∧
    (∑ s : volumeBall hG x₀ n → Bool,
        if s x = b then condHiddenProb hG x₀ β J p h n s σ else 0) =
      nodeBelief T φ mStar x b / ∑ b' : Bool, nodeBelief T φ mStar x b' := by
  dsimp only; set T := G.induce (volumeBall hG x₀ n : Set V)
  set φ := condNodePot hG x₀ β p h n σ
  set ψ : volumeBall hG x₀ n → volumeBall hG x₀ n → Bool → Bool → ℝ := fun _ _ ↦ condPairPot β J
  have hT : T.IsTree := isTree_induce_volumeBall hG x₀ n
  have hψ : IsSymmPairPotential ψ := isSymmPairPot_condPairPot β J
  have hcard_eq :
      Fintype.card (volumeBall hG x₀ n) = @Fintype.card (volumeBall hG x₀ n : Set V) _ :=
    congrArg (@Fintype.card (volumeBall hG x₀ n : Set V)) (Subsingleton.elim _ _)
  refine ⟨fun m₀ ↦ ?_, fun m hm ↦ (existsUnique_sumProductStep_eq hT.isAcyclic φ ψ).unique hm
    (sumProductStep_sumProductFixedPoint hT.isAcyclic φ ψ), ?_⟩
  · rw [hcard_eq]; exact sumProductStep_iterate_card_eq hT.isAcyclic φ ψ m₀
  · have hnum : (∑ s : volumeBall hG x₀ n → Bool,
        if s x = b then condHiddenProb hG x₀ β J p h n s σ else 0) =
        (∑ s : volumeBall hG x₀ n → Bool, if s x = b then pairwiseWeight T φ ψ hψ s else 0) /
          ∑ s' : volumeBall hG x₀ n → Bool, pairwiseWeight T φ ψ hψ s' := by
      rw [Finset.sum_div]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [condHiddenProb_eq_factorized hG x₀ β J p h hgauge n s σ,
        condHiddenFactorizedWeight_eq_pairwiseWeight hG x₀ β J p h n s σ]
      simp_rw [condHiddenFactorizedWeight_eq_pairwiseWeight hG x₀ β J p h n _ σ]
      split_ifs
      · rfl
      · simp only [zero_div]
    rw [hnum, nodeBelief_sumProductFixedPoint_eq_sum hT φ hψ x b,
      sum_nodeBelief_sumProductFixedPoint hT φ hψ x]
    exact congrArg₂ (· / ·)
      (Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl)
      (Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ ↦ rfl)

end MLPenaltyAndExactBP

section InfiniteVolumeEdgePosterior

private lemma cayleyTree_mem_directSuccessors_root_iff (k : ℕ)
    {y : Group.InvolutionFreeProduct (Fin (k + 1))} :
    y ∈ directSuccessors (cayleyTree_isTree k) 1 1 ↔
      y ∈ volumeBall (cayleyTree_isTree k) 1 1 ∧ y ≠ 1 := by
  rw [mem_directSuccessors_iff, mem_volumeBall_iff, SimpleGraph.dist_self, zero_add]
  refine ⟨fun ⟨_, hd⟩ ↦ ⟨by omega, fun h ↦ by subst h; simp at hd⟩, fun ⟨hle, hne⟩ ↦ ?_⟩
  have hd0 : (cayleyTreeGraph k).dist 1 y ≠ 0 := fun h ↦ by
    rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mp h with rfl | hnr
    · exact hne rfl
    · exact hnr ((cayleyTree_isTree k).connected 1 y)
  have hd1 : (cayleyTreeGraph k).dist 1 y = 1 := by omega
  exact ⟨SimpleGraph.dist_eq_one_iff_adj.mp hd1, hd1⟩

private noncomputable def tiEdgeZ (β : ℝ) (p : Bool → Bool → ℝ) (u v w : ℝ) (s σ : Bool) : ℝ :=
  match s, σ with
  | false, false => 1 | false, true => u / channelParamA β p
  | true, false => v / channelParamB β p | true, true => w / channelParamC β p

private lemma exp_tiBoundaryField_ne_root (k : ℕ) (β J : ℝ) (p : Bool → Bool → ℝ)
    {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    {y : Group.InvolutionFreeProduct (Fin (k + 1))} (hy : y ≠ 1) (s σ : Bool) :
    Real.exp (tiBoundaryField k β J p u v w y s σ) = tiEdgeZ β p u v w s σ := by
  rw [tiBoundaryField_eq]; dsimp only
  simp only [ite_eq_right hy, tiEdgeZ]
  cases s <;> cases σ
  · exact Real.exp_zero
  · exact Real.exp_log (div_pos hu (Real.exp_pos _))
  · exact Real.exp_log (div_pos hv (Real.exp_pos _))
  · exact Real.exp_log (div_pos hw (Real.exp_pos _))

private noncomputable def tiChildStepWeight (β J : ℝ) (p : Bool → Bool → ℝ)
    (u v w : ℝ) (ε δ j u' : Bool) : ℝ :=
  Real.exp (β * (J * isingSpin ε * isingSpin j - J * isingSpin δ * isingSpin u') +
    β * p j u') * tiEdgeZ β p u v w j u'

private lemma exp_betaJ_spin_diff (β J : ℝ) (ε δ j u' : Bool) :
    Real.exp (β * J * (isingSpin ε * isingSpin j - isingSpin δ * isingSpin u')) =
      if (ε == j) = (δ == u') then 1
      else if ε == j then Real.exp (2 * J * β) else (Real.exp (2 * J * β))⁻¹ := by
  cases ε <;> cases δ <;> cases j <;> cases u' <;>
  · simp only [isingSpin_true, isingSpin_false, beq_self_eq_true, Bool.true_beq,
      Bool.false_beq, Bool.not_true, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, ← Real.exp_neg]
    first | ((conv_rhs => rw [← Real.exp_zero]); congr 1; ring) | (congr 1; ring)

private lemma sum_tiChildStepWeight_pow_eq (k : ℕ) (β J : ℝ) (p : Bool → Bool → ℝ)
    {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hfix : IsTIFixedPoint k (Real.exp (2 * J * β))
      (channelParamA β p) (channelParamB β p) (channelParamC β p) u v w)
    (ε δ : Bool) :
    (∑ ju : Bool × Bool, tiChildStepWeight β J p u v w ε δ ju.1 ju.2) ^ k =
      (∑ ju : Bool × Bool, tiChildStepWeight β J p u v w false false ju.1 ju.2) ^ k *
        tiEdgeZ β p u v w ε δ := by
  set θ : ℝ := Real.exp (2 * J * β); set a : ℝ := channelParamA β p
  set b : ℝ := channelParamB β p; set c : ℝ := channelParamC β p
  set w₀ : ℝ := Real.exp (β * p false false)
  have hθ : 0 < θ := Real.exp_pos _; have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _; have hc : 0 < c := Real.exp_pos _
  have hD : 0 < tiDenom θ u v w := tiDenom_pos hθ hu hv hw
  have hterm : ∀ (ε' δ' j u' : Bool),
      tiChildStepWeight β J p u v w ε' δ' j u' =
        w₀ * (if (ε' == j) = (δ' == u') then 1 else if ε' == j then θ else θ⁻¹) *
          if j then (if u' then w else v) else (if u' then u else 1) := fun ε' δ' j u' ↦ by
    have h1 : tiChildStepWeight β J p u v w ε' δ' j u' =
        w₀ * Real.exp (β * J * (isingSpin ε' * isingSpin j - isingSpin δ' * isingSpin u')) *
          (Real.exp (β * (p j u' - p false false)) * tiEdgeZ β p u v w j u') := by
      rw [tiChildStepWeight, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    rw [h1, exp_betaJ_spin_diff]
    have h2 : Real.exp (β * (p j u' - p false false)) * tiEdgeZ β p u v w j u' =
        if j then (if u' then w else v) else (if u' then u else 1) := by
      simp only [tiEdgeZ, channelParamA_def, channelParamB_def, channelParamC_def]
      cases j <;> cases u'
      · simp
      · exact mul_div_cancel₀ u (Real.exp_pos _).ne'
      · exact mul_div_cancel₀ v (Real.exp_pos _).ne'
      · exact mul_div_cancel₀ w (Real.exp_pos _).ne'
    rw [h2]
  have hff : (∑ ju : Bool × Bool, tiChildStepWeight β J p u v w false false ju.1 ju.2) =
      w₀ * tiDenom θ u v w := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, hterm, tiDenom_def]; norm_num; ring
  rcases hfix with ⟨hfix1, hfix2, hfix3⟩
  cases ε <;> cases δ
  · simp [tiEdgeZ]
  · have hft : (∑ ju : Bool × Bool, tiChildStepWeight β J p u v w false true ju.1 ju.2) =
        w₀ * (θ + u + v + θ⁻¹ * w) := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, hterm]; norm_num; ring
    rw [hft, hff, tiEdgeZ]; conv_rhs => arg 2; rw [hfix1]
    rw [mul_pow, mul_pow, div_pow, mul_div_cancel_left₀ _ ha.ne', mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero k hD.ne')]
  · have htf : (∑ ju : Bool × Bool, tiChildStepWeight β J p u v w true false ju.1 ju.2) =
        w₀ * (θ⁻¹ + u + v + θ * w) := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, hterm]; norm_num; ring
    rw [htf, hff, tiEdgeZ]; conv_rhs => arg 2; rw [hfix2]
    rw [mul_pow, mul_pow, div_pow, mul_div_cancel_left₀ _ hb.ne', mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero k hD.ne')]
  · have htt : (∑ ju : Bool × Bool, tiChildStepWeight β J p u v w true true ju.1 ju.2) =
        w₀ * (1 + θ⁻¹ * u + θ * v + w) := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, hterm]; norm_num; ring
    rw [htt, hff, tiEdgeZ]; conv_rhs => arg 2; rw [hfix3]
    rw [mul_pow, mul_pow, div_pow, mul_div_cancel_left₀ _ hc.ne', mul_assoc,
      mul_div_cancel₀ _ (pow_ne_zero k hD.ne')]

private lemma tiEdgeMarginalWeight_eq_edgeCondWeight (β J : ℝ) (p : Bool → Bool → ℝ)
    (u v w : ℝ) (s₁ s₂ σ₁ σ₂ : Bool) :
    Real.exp (β * p s₁ σ₁) * tiChildStepWeight β J p u v w s₁ σ₁ s₂ σ₂ *
        tiEdgeZ β p u v w s₁ σ₁ =
      Real.exp (-(β * J) - β * J * isingSpin σ₁ * isingSpin σ₂ + 2 * β * p false false) *
        edgeCondWeight (Real.exp (2 * J * β))
          (channelParamA β p) (channelParamB β p) (channelParamC β p)
          (tiEdgeZ β p u v w) s₁ s₂ σ₁ σ₂ := by
  have hz : Real.exp (β * p s₁ σ₁) * tiChildStepWeight β J p u v w s₁ σ₁ s₂ σ₂ *
      tiEdgeZ β p u v w s₁ σ₁ = (Real.exp (β * p s₁ σ₁) *
      Real.exp (β * (J * isingSpin s₁ * isingSpin s₂ - J * isingSpin σ₁ * isingSpin σ₂) +
        β * p s₂ σ₂)) * (tiEdgeZ β p u v w s₁ σ₁ * tiEdgeZ β p u v w s₂ σ₂) := by
    rw [tiChildStepWeight]; ring
  have hzr : Real.exp (-(β * J) - β * J * isingSpin σ₁ * isingSpin σ₂ + 2 * β * p false false) *
      edgeCondWeight (Real.exp (2 * J * β)) (channelParamA β p) (channelParamB β p)
        (channelParamC β p) (tiEdgeZ β p u v w) s₁ s₂ σ₁ σ₂ =
      (Real.exp (-(β * J) - β * J * isingSpin σ₁ * isingSpin σ₂ + 2 * β * p false false) *
        ((if s₁ = s₂ then Real.exp (2 * J * β) else 1) *
          channelLikelihood (channelParamA β p) (channelParamB β p) (channelParamC β p) s₁ σ₁ *
          channelLikelihood (channelParamA β p) (channelParamB β p) (channelParamC β p) s₂ σ₂)) *
        (tiEdgeZ β p u v w s₁ σ₁ * tiEdgeZ β p u v w s₂ σ₂) := by
    rw [edgeCondWeight_eq]; ring
  rw [hz, hzr]; refine congrArg (· * (tiEdgeZ β p u v w s₁ σ₁ * tiEdgeZ β p u v w s₂ σ₂)) ?_
  simp only [channelLikelihood_eq, channelParamA_def, channelParamB_def, channelParamC_def]
  cases s₁ <;> cases s₂ <;> cases σ₁ <;> cases σ₂ <;>
  · simp only [isingSpin_true, isingSpin_false, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, mul_one, one_mul, ← Real.exp_add]
    congr 1; ring

private lemma finiteVolumeWeight_cayley_ball1 (k : ℕ) (β J : ℝ) (p : Bool → Bool → ℝ)
    {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (s σ : volumeBall (cayleyTree_isTree k) 1 1 → Bool) :
    let r : volumeBall (cayleyTree_isTree k) 1 1 :=
      ⟨1, (mem_volumeBall_iff (cayleyTree_isTree k)).mpr (by simp)⟩
    finiteVolumeWeight (cayleyTree_isTree k) 1 β J p (tiBoundaryField k β J p u v w) 1 s σ =
      Real.exp (β * p (s r) (σ r)) *
        ∏ y ∈ (directSuccessors (cayleyTree_isTree k) 1 1).attach,
          tiChildStepWeight β J p u v w (s r) (σ r)
            (s ⟨y.1, ((cayleyTree_mem_directSuccessors_root_iff k).mp y.2).1⟩)
            (σ ⟨y.1, ((cayleyTree_mem_directSuccessors_root_iff k).mp y.2).1⟩) := by
  classical
  dsimp only
  let B₁ := volumeBall (cayleyTree_isTree k) 1 1
  let S₁ := directSuccessors (cayleyTree_isTree k) 1 1
  let r : B₁ := ⟨1, (mem_volumeBall_iff (cayleyTree_isTree k)).mpr (by simp)⟩
  have hyV : ∀ y ∈ S₁, y ∈ B₁ := fun _ hy ↦ ((cayleyTree_mem_directSuccessors_root_iff k).mp hy).1
  have hy_ne : ∀ y ∈ S₁, y ≠ 1 := fun _ hy ↦ ((cayleyTree_mem_directSuccessors_root_iff k).mp hy).2
  rw [finiteVolumeWeight_def, bilayerHamiltonian_def, generalBilayerHamiltonian_def]
  have hedge : (∑ x : B₁, ∑ y ∈ directSuccessors (cayleyTree_isTree k) 1 x.1,
      if hy : y ∈ B₁ then J * isingSpin (s x) * isingSpin (s ⟨y, hy⟩) -
        J * isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩) else 0) =
      ∑ y ∈ S₁.attach, (J * isingSpin (s r) * isingSpin (s ⟨y.1, hyV y.1 y.2⟩) -
        J * isingSpin (σ r) * isingSpin (σ ⟨y.1, hyV y.1 y.2⟩)) := by
    refine (Finset.sum_eq_single r (fun x _ hxr ↦ Finset.sum_eq_zero fun y hyS ↦ ?_)
      (fun h ↦ (h (Finset.mem_univ r)).elim)).trans ?_
    · have hle := (mem_volumeBall_iff (cayleyTree_isTree k)).mp x.2
      have hpos := (cayleyTree_isTree k).vertexLength_pos_of_ne (o := 1)
        (fun h ↦ hxr (Subtype.ext h))
      rw [SimpleGraph.vertexLength_def] at hpos
      have hnot : y ∉ B₁ := by
        rw [mem_volumeBall_iff]; have := ((mem_directSuccessors_iff _).mp hyS).2; omega
      exact dite_eq_right hnot
    · rw [← Finset.sum_attach]; exact Finset.sum_congr rfl fun y _ ↦ dite_eq_left (hyV y.1 y.2)
  have hsite : (∑ x : B₁, p (s x) (σ x)) =
      p (s r) (σ r) + ∑ y ∈ S₁.attach, p (s ⟨y.1, hyV y.1 y.2⟩) (σ ⟨y.1, hyV y.1 y.2⟩) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]; congr 1
    symm
    refine Finset.sum_bij (s := S₁.attach) (fun y _ ↦ ⟨y.1, hyV y.1 y.2⟩)
      (fun y _ ↦ Finset.mem_erase.mpr ⟨fun h ↦ hy_ne y.1 y.2 (congrArg Subtype.val h),
        Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext (congrArg (fun z : B₁ ↦ z.1) h))
      (fun x hx ↦ ⟨⟨x.1, (cayleyTree_mem_directSuccessors_root_iff k).mpr
        ⟨x.2, fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext (show x.1 = r.1 from h))⟩⟩,
        Finset.mem_attach _ _, Subtype.ext rfl⟩) (fun _ _ ↦ rfl)
  have hbdry : (∑ x ∈ boundarySphere (cayleyTree_isTree k) 1 1,
      if hx : x ∈ B₁ then tiBoundaryField k β J p u v w x (s ⟨x, hx⟩) (σ ⟨x, hx⟩) else 0) =
      ∑ y ∈ S₁.attach, tiBoundaryField k β J p u v w y.1
        (s ⟨y.1, hyV y.1 y.2⟩) (σ ⟨y.1, hyV y.1 y.2⟩) := by
    have hbeq : boundarySphere (cayleyTree_isTree k) 1 1 = S₁ := by
      ext y; rw [mem_boundarySphere_iff, mem_directSuccessors_iff, SimpleGraph.dist_self, zero_add]
      exact ⟨fun hd ↦ ⟨SimpleGraph.dist_eq_one_iff_adj.mp hd, hd⟩, fun h ↦ h.2⟩
    rw [hbeq, ← Finset.sum_attach]; exact Finset.sum_congr rfl fun y _ ↦ dite_eq_left (hyV y.1 y.2)
  rw [hedge, hsite, hbdry]
  set E1 := ∑ y ∈ S₁.attach, (J * isingSpin (s r) * isingSpin (s ⟨y.1, hyV y.1 y.2⟩) -
    J * isingSpin (σ r) * isingSpin (σ ⟨y.1, hyV y.1 y.2⟩))
  set E2 := ∑ y ∈ S₁.attach, p (s ⟨y.1, hyV y.1 y.2⟩) (σ ⟨y.1, hyV y.1 y.2⟩)
  set E3 := ∑ y ∈ S₁.attach, tiBoundaryField k β J p u v w y.1
    (s ⟨y.1, hyV y.1 y.2⟩) (σ ⟨y.1, hyV y.1 y.2⟩)
  have hlin : -β * (-E1 - (p (s r) (σ r) + E2)) + E3 =
      β * p (s r) (σ r) + (β * E1 + β * E2 + E3) := by ring
  rw [hlin, Real.exp_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib, Real.exp_sum]
  congr 1; refine Finset.prod_congr rfl fun y _ ↦ ?_
  rw [Real.exp_add, exp_tiBoundaryField_ne_root k β J p hu hv hw (hy_ne y.1 y.2), tiChildStepWeight]

/-- **Subsection 5.1 (infinite-volume SGM edge-posterior bridge)**: on the $k$-branching Cayley
tree $\Gamma^k$ ($k \ge 1$), for any translation-invariant splitting Gibbs measure $\mu$
associated with a positive fixed point $(u, v, w)$ of `IsTIFixedPoint`, the conditional
distribution of $(s(1), s(y_0))$ given $(\sigma(1), \sigma(y_0))$ on any root-incident edge
$\langle 1, y_0 \rangle$ equals `edgeCondProb`. -/
theorem tiSplittingGibbsMeasure_edgeCondProb {k : ℕ} (hk : 1 ≤ k) (β J : ℝ)
    (p : Bool → Bool → ℝ) {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hfix : IsTIFixedPoint k (Real.exp (2 * J * β))
      (channelParamA β p) (channelParamB β p) (channelParamC β p) u v w)
    {y₀ : Group.InvolutionFreeProduct (Fin (k + 1))}
    (hy₀ : y₀ ∈ directSuccessors (cayleyTree_isTree k) 1 1)
    (s₁ s₂ σ₁ σ₂ : Bool) :
    let μ := tiSplittingGibbsMeasure k β J p hu hv hw hfix
    let z : Bool → Bool → ℝ := fun s σ ↦
      match s, σ with
      | false, false => 1 | false, true => u / channelParamA β p
      | true, false => v / channelParamB β p | true, true => w / channelParamC β p
    (μ {ω | (ω 1).1 = s₁ ∧ (ω y₀).1 = s₂ ∧ (ω 1).2 = σ₁ ∧ (ω y₀).2 = σ₂}).toReal /
        (μ {ω | (ω 1).2 = σ₁ ∧ (ω y₀).2 = σ₂}).toReal =
      edgeCondProb (Real.exp (2 * J * β))
        (channelParamA β p) (channelParamB β p) (channelParamC β p) z s₁ s₂ σ₁ σ₂ := by
  classical
  dsimp only
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  let hG := cayleyTree_isTree (k' + 1); let B₁ := volumeBall hG 1 1
  let S₁ := directSuccessors hG 1 1; let Rest := S₁.erase y₀
  let h := tiBoundaryField (k' + 1) β J p u v w
  let μ := tiSplittingGibbsMeasure (k' + 1) β J p hu hv hw hfix
  have hy₀V : y₀ ∈ B₁ := ((cayleyTree_mem_directSuccessors_root_iff (k' + 1)).mp hy₀).1
  have hy₀_ne : y₀ ≠ 1 := ((cayleyTree_mem_directSuccessors_root_iff (k' + 1)).mp hy₀).2
  let r : B₁ := ⟨1, (mem_volumeBall_iff hG).mpr (by simp)⟩; let y₀' : B₁ := ⟨y₀, hy₀V⟩
  have hyV : ∀ y ∈ S₁, y ∈ B₁ :=
    fun _ hy ↦ ((cayleyTree_mem_directSuccessors_root_iff (k' + 1)).mp hy).1
  have hcyl : ∀ (Q : (B₁ → Bool × Bool) → Prop) [DecidablePred Q],
      (μ {ω | Q (B₁.restrict ω)}).toReal = (∑ cfg : B₁ → Bool × Bool,
        if Q cfg then finiteVolumeWeight hG 1 β J p h 1 (fun x ↦ (cfg x).1) (fun x ↦ (cfg x).2)
        else 0) / finiteVolumePartition hG 1 β J p h 1 := fun Q _ ↦ by
    have hset : {ω : Group.InvolutionFreeProduct (Fin (k' + 1 + 1)) → Bool × Bool |
        Q (B₁.restrict ω)} =
        ⋃ cfg ∈ Finset.univ.filter Q, B₁.restrict ⁻¹' ({cfg} : Set (B₁ → Bool × Bool)) := by
      ext ω; simp
    have hmeas : μ (⋃ cfg ∈ Finset.univ.filter Q,
          B₁.restrict ⁻¹' ({cfg} : Set (B₁ → Bool × Bool))) =
        ∑ cfg ∈ Finset.univ.filter Q, μ (B₁.restrict ⁻¹' ({cfg} : Set (B₁ → Bool × Bool))) :=
      MeasureTheory.measure_biUnion_finset
        (fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
          hne ((Set.mem_singleton_iff.mp h₁).symm.trans (Set.mem_singleton_iff.mp h₂)))
        (fun cfg _ ↦ (Finset.measurable_restrict B₁) (measurableSet_singleton cfg))
    have hcyl_cfg : ∀ cfg : B₁ → Bool × Bool,
        μ (B₁.restrict ⁻¹' ({cfg} : Set (B₁ → Bool × Bool))) =
          ENNReal.ofReal
            (finiteVolumeProb hG 1 β J p h 1 (fun x ↦ (cfg x).1) (fun x ↦ (cfg x).2)) :=
      fun cfg ↦ splittingGibbsMeasure_cylinder_volumeBall hG 1 β J p h
        (tiBoundaryField_compatible (k' + 1) β J p hu hv hw hfix) 1 cfg
    rw [hset, hmeas, Finset.sum_congr rfl fun cfg _ ↦ hcyl_cfg cfg,
      ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), ← Finset.sum_filter, Finset.sum_div]
    refine Finset.sum_congr rfl fun cfg _ ↦ ?_
    rw [ENNReal.toReal_ofReal (finiteVolumeProb_pos hG 1 β J p h 1 _ _).le, finiteVolumeProb_def]
  let e : (B₁ → Bool × Bool) ≃ (Bool × Bool) × (Bool × Bool) × (Rest → Bool × Bool) :=
    { toFun := fun cfg ↦ (((cfg r).1, (cfg y₀').1), ((cfg r).2, (cfg y₀').2),
        fun y ↦ cfg ⟨y.1, hyV y.1 (Finset.mem_of_mem_erase y.2)⟩)
      invFun := fun q x ↦ if hx1 : x.1 = 1 then (q.1.1, q.2.1.1)
        else if hxy0 : x.1 = y₀ then (q.1.2, q.2.1.2)
        else q.2.2 ⟨x.1, Finset.mem_erase.mpr
          ⟨hxy0, ((cayleyTree_mem_directSuccessors_root_iff (k' + 1)).mpr ⟨x.2, hx1⟩)⟩⟩
      left_inv := fun cfg ↦ funext fun x ↦ by
        dsimp only; split_ifs with hx1 hxy0
        · exact congrArg cfg (Subtype.ext hx1.symm)
        · exact congrArg cfg (Subtype.ext hxy0.symm)
        · rfl
      right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (Prod.ext (by simp [r]) (by simp [y₀', hy₀_ne]))
        (Prod.ext (Prod.ext (by simp [r]) (by simp [y₀', hy₀_ne])) (funext fun y ↦ by
          have hy1 := ((cayleyTree_mem_directSuccessors_root_iff (k' + 1)).mp
            (Finset.mem_of_mem_erase y.2)).2
          simp [hy1, (Finset.mem_erase.mp y.2).1])) }
  let M₀ := ∑ ju : Bool × Bool, tiChildStepWeight β J p u v w false false ju.1 ju.2
  let Cσ : Bool × Bool → ℝ := fun σ12 ↦ M₀ ^ (k' + 1) * Real.exp
    (-(β * J) - β * J * isingSpin σ12.1 * isingSpin σ12.2 + 2 * β * p false false)
  let W := edgeCondWeight (Real.exp (2 * J * β))
    (channelParamA β p) (channelParamB β p) (channelParamC β p) (tiEdgeZ β p u v w)
  have hRest_card : Fintype.card Rest = k' + 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem hy₀, card_directSuccessors_cayleyTree_root,
      Nat.add_sub_cancel]
  have hslice : ∀ s12 σ12, (∑ τ : Rest → Bool × Bool, finiteVolumeWeight hG 1 β J p h 1
      (fun x ↦ (e.symm (s12, σ12, τ) x).1) (fun x ↦ (e.symm (s12, σ12, τ) x).2)) =
      Cσ σ12 * W s12.1 s12.2 σ12.1 σ12.2 := fun s12 σ12 ↦ by
    have hτ_w : ∀ τ : Rest → Bool × Bool, finiteVolumeWeight hG 1 β J p h 1
          (fun x ↦ (e.symm (s12, σ12, τ) x).1) (fun x ↦ (e.symm (s12, σ12, τ) x).2) =
        (Real.exp (β * p s12.1 σ12.1) * tiChildStepWeight β J p u v w s12.1 σ12.1 s12.2 σ12.2) *
          ∏ y : Rest, tiChildStepWeight β J p u v w s12.1 σ12.1 (τ y).1 (τ y).2 := fun τ ↦ by
      rw [finiteVolumeWeight_cayley_ball1 (k' + 1) β J p hu hv hw]
      have hr_eval : e.symm (s12, σ12, τ) r = (s12.1, σ12.1) := by simp [e, r]
      have hy0_eval : e.symm (s12, σ12, τ) y₀' = (s12.2, σ12.2) := by simp [e, y₀', hy₀_ne]
      rw [hr_eval, ← Finset.mul_prod_erase S₁.attach _ (Finset.mem_attach _ ⟨y₀, hy₀⟩),
        hy0_eval, ← mul_assoc]; congr 1
      refine Finset.prod_bij
        (fun z hz ↦ (⟨z.1, Finset.mem_erase.mpr
          ⟨fun heq ↦ (Finset.mem_erase.mp hz).1 (Subtype.ext heq), z.2⟩⟩ : Rest))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ heq ↦ Subtype.ext (congrArg (fun y : Rest ↦ y.1) heq))
        (fun y _ ↦ ⟨⟨y.1, Finset.mem_of_mem_erase y.2⟩,
          Finset.mem_erase.mpr ⟨fun heq ↦ (Finset.mem_erase.mp y.2).1
            (congrArg (fun x : S₁ ↦ x.1) heq), Finset.mem_attach _ _⟩,
          Subtype.ext rfl⟩)
        (fun z hz ↦ by
          have hz1 := ((cayleyTree_mem_directSuccessors_root_iff (k' + 1)).mp z.2).2
          have hzy0 : z.1 ≠ y₀ := fun heq ↦ (Finset.mem_erase.mp hz).1 (Subtype.ext heq)
          simp [e, hz1, hzy0])
    simp_rw [hτ_w, ← Finset.mul_sum]
    rw [← Fintype.prod_sum (fun (_ : Rest) (ju : Bool × Bool) ↦
        tiChildStepWeight β J p u v w s12.1 σ12.1 ju.1 ju.2),
      Finset.prod_const, Finset.card_univ, hRest_card,
      sum_tiChildStepWeight_pow_eq (k' + 1) β J p hu hv hw hfix s12.1 σ12.1]
    have hswap : Real.exp (β * p s12.1 σ12.1) *
        tiChildStepWeight β J p u v w s12.1 σ12.1 s12.2 σ12.2 *
        (M₀ ^ (k' + 1) * tiEdgeZ β p u v w s12.1 σ12.1) =
        M₀ ^ (k' + 1) * (Real.exp (β * p s12.1 σ12.1) *
          tiChildStepWeight β J p u v w s12.1 σ12.1 s12.2 σ12.2 * tiEdgeZ β p u v w s12.1 σ12.1) :=
      by ring
    rw [hswap, tiEdgeMarginalWeight_eq_edgeCondWeight]; dsimp only [Cσ, W]; ring
  have hsum_P : ∀ (P : (Bool × Bool) → (Bool × Bool) → Prop)
      [DecidablePred (fun q : (Bool × Bool) × (Bool × Bool) ↦ P q.1 q.2)],
      (∑ cfg : B₁ → Bool × Bool, if P ((cfg r).1, (cfg y₀').1) ((cfg r).2, (cfg y₀').2) then
        finiteVolumeWeight hG 1 β J p h 1 (fun x ↦ (cfg x).1) (fun x ↦ (cfg x).2) else 0) =
      ∑ s12 : Bool × Bool, ∑ σ12 : Bool × Bool,
        if P s12 σ12 then Cσ σ12 * W s12.1 s12.2 σ12.1 σ12.2 else 0 := fun P _ ↦ by
    rw [Fintype.sum_equiv e _ (fun q ↦ if P q.1 q.2.1 then finiteVolumeWeight hG 1 β J p h 1
        (fun x ↦ (e.symm q x).1) (fun x ↦ (e.symm q x).2) else 0) (fun cfg ↦ by
        have hsymm : e.symm (e cfg) = cfg := e.symm_apply_apply cfg
        have he1 : (e cfg).1 = ((cfg r).1, (cfg y₀').1) := rfl
        have he2 : (e cfg).2.1 = ((cfg r).2, (cfg y₀').2) := rfl
        rw [he1, he2]; split_ifs
        · exact congrArg₂ (finiteVolumeWeight hG 1 β J p h 1)
            (funext fun x ↦ congrArg Prod.fst (congrFun hsymm x).symm)
            (funext fun x ↦ congrArg Prod.snd (congrFun hsymm x).symm)
        · rfl), Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun s1 _ ↦ Finset.sum_congr rfl fun s2 _ ↦
      Finset.sum_congr rfl fun σ1 _ ↦ Finset.sum_congr rfl fun σ2 _ ↦ ?_
    split_ifs
    · exact hslice (s1, s2) (σ1, σ2)
    · simp
  have hnum_set : {ω : Group.InvolutionFreeProduct (Fin (k' + 1 + 1)) → Bool × Bool |
      (ω 1).1 = s₁ ∧ (ω y₀).1 = s₂ ∧ (ω 1).2 = σ₁ ∧ (ω y₀).2 = σ₂} =
      {ω | ((B₁.restrict ω r).1, (B₁.restrict ω y₀').1) = (s₁, s₂) ∧
        ((B₁.restrict ω r).2, (B₁.restrict ω y₀').2) = (σ₁, σ₂)} := by
    ext ω; simp [r, y₀', Prod.mk.injEq, and_assoc]
  have hden_set : {ω : Group.InvolutionFreeProduct (Fin (k' + 1 + 1)) → Bool × Bool |
      (ω 1).2 = σ₁ ∧ (ω y₀).2 = σ₂} =
      {ω | ((B₁.restrict ω r).2, (B₁.restrict ω y₀').2) = (σ₁, σ₂)} := by
    ext ω; simp [r, y₀', Prod.mk.injEq]
  have hμ_eq : tiSplittingGibbsMeasure (k' + 1) β J p hu hv hw hfix = μ := rfl
  have hnum_sum :
      (∑ cfg : B₁ → Bool × Bool,
        if ((cfg r).1, (cfg y₀').1) = (s₁, s₂) ∧ ((cfg r).2, (cfg y₀').2) = (σ₁, σ₂) then
          finiteVolumeWeight hG 1 β J p h 1 (fun x ↦ (cfg x).1) (fun x ↦ (cfg x).2)
        else 0) =
      ∑ s12 : Bool × Bool, ∑ σ12 : Bool × Bool,
        if s12 = (s₁, s₂) ∧ σ12 = (σ₁, σ₂) then
          Cσ σ12 * W s12.1 s12.2 σ12.1 σ12.2
        else 0 := by
    convert hsum_P (fun s12 σ12 ↦ s12 = (s₁, s₂) ∧ σ12 = (σ₁, σ₂))
  have hden_sum :
      (∑ cfg : B₁ → Bool × Bool,
        if ((cfg r).2, (cfg y₀').2) = (σ₁, σ₂) then
          finiteVolumeWeight hG 1 β J p h 1 (fun x ↦ (cfg x).1) (fun x ↦ (cfg x).2)
        else 0) =
      ∑ s12 : Bool × Bool, ∑ σ12 : Bool × Bool,
        if σ12 = (σ₁, σ₂) then Cσ σ12 * W s12.1 s12.2 σ12.1 σ12.2 else 0 := by
    convert hsum_P (fun _ σ12 ↦ σ12 = (σ₁, σ₂))
  rw [hnum_set, hden_set, hμ_eq,
    hcyl (fun cfg ↦ ((cfg r).1, (cfg y₀').1) = (s₁, s₂) ∧ ((cfg r).2, (cfg y₀').2) = (σ₁, σ₂)),
    hcyl (fun cfg ↦ ((cfg r).2, (cfg y₀').2) = (σ₁, σ₂)),
    div_div_div_cancel_right₀ (finiteVolumePartition_pos hG 1 β J p h 1).ne',
    hnum_sum, hden_sum]
  have hnum_eval :
      (∑ s12 : Bool × Bool, ∑ σ12 : Bool × Bool,
        if s12 = (s₁, s₂) ∧ σ12 = (σ₁, σ₂) then
          Cσ σ12 * W s12.1 s12.2 σ12.1 σ12.2 else 0) =
        Cσ (σ₁, σ₂) * W s₁ s₂ σ₁ σ₂ := by
    rw [Finset.sum_eq_single (s₁, s₂) (fun x _ hx ↦ by simp [hx])
        (fun h ↦ (h (Finset.mem_univ _)).elim),
      Finset.sum_eq_single (σ₁, σ₂) (fun y _ hy ↦ by simp [hy])
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  rw [hnum_eval]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le
    (show 0 < tiChildStepWeight β J p u v w false false false false by
      simp only [tiChildStepWeight, tiEdgeZ]; exact mul_pos (Real.exp_pos _) zero_lt_one)
    (Finset.single_le_sum
      (f := fun ju : Bool × Bool ↦ tiChildStepWeight β J p u v w false false ju.1 ju.2)
      (fun ju _ ↦ mul_nonneg (Real.exp_pos _).le
        (by cases ju.1 <;> cases ju.2 <;>
          simp only [tiEdgeZ, channelParamA_def, channelParamB_def, channelParamC_def] <;>
          positivity))
      (Finset.mem_univ (false, false)))
  have hCσ_pos : 0 < Cσ (σ₁, σ₂) := mul_pos (pow_pos hM₀_pos (k' + 1)) (Real.exp_pos _)
  rw [mul_div_mul_left _ _ hCσ_pos.ne']; rfl

end InfiniteVolumeEdgePosterior

end Papers.arxiv_2504_13927
