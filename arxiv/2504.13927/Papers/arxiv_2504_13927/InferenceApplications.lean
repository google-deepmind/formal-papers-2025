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

public import Papers.arxiv_2504_13927.ConditionalInference

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional Independence and Edge-Posterior Inference

Formalization of Section 2 (Remark 2 item 3) and Subsection 5.1 (posterior exponential form,
asymptotic concentration, edge-posterior ordering, MAP criteria, and $\mu_3$ root-box bounds) of
F. Herrera, U. A. Rozikov, and M. V. Velasco (`arXiv:2504.13927v2`), under standard Lean axioms,
together with concrete counterexamples for sign, ordering, and numerical claims in Subsection 5.1.
-/

public section

namespace Papers.arxiv_2504_13927

open Filter Finset ProbabilityTheory SimpleGraph Topology

section LocalDefEquations

private theorem finiteVolumeObsMarginal_eq {V : Type*} {G : SimpleGraph V} (hG : G.IsTree)
    [G.LocallyFinite] [DecidableEq V] (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ)
    (h : V → Bool → Bool → ℝ) (n : ℕ) (σ : volumeBall hG x₀ n → Bool) :
    finiteVolumeObsMarginal hG x₀ β J p h n σ =
      ∑ s : volumeBall hG x₀ n → Bool, finiteVolumeProb hG x₀ β J p h n s σ :=
  rfl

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

private theorem channelLikelihood_eq (a b c : ℝ) (s σ : Bool) :
    channelLikelihood a b c s σ =
      match s, σ with
      | false, false => 1
      | false, true => a
      | true, false => b
      | true, true => c :=
  rfl

private theorem edgeCondWeight_eq (θ a b c : ℝ) (z : Bool → Bool → ℝ) (s₁ s₂ σ₁ σ₂ : Bool) :
    edgeCondWeight θ a b c z s₁ s₂ σ₁ σ₂ =
      (if s₁ = s₂ then θ else 1) *
        channelLikelihood a b c s₁ σ₁ * channelLikelihood a b c s₂ σ₂ *
        z s₁ σ₁ * z s₂ σ₂ :=
  rfl

private theorem edgeCondProb_eq (θ a b c : ℝ) (z : Bool → Bool → ℝ) (s₁ s₂ σ₁ σ₂ : Bool) :
    edgeCondProb θ a b c z s₁ s₂ σ₁ σ₂ =
      edgeCondWeight θ a b c z s₁ s₂ σ₁ σ₂ /
        ∑ p : Bool × Bool, edgeCondWeight θ a b c z p.1 p.2 σ₁ σ₂ :=
  rfl

private theorem zPlane1_eq (v : ℝ) (s σ : Bool) :
    zPlane1 v s σ = if s then v else 1 :=
  rfl

private theorem zSymmK1_eq (a u₁ : ℝ) (s σ : Bool) :
    zSymmK1 a u₁ s σ =
      match s, σ with
      | false, false => 1
      | false, true => u₁ / a
      | true, false => u₁ / a
      | true, true => 1 :=
  rfl

end LocalDefEquations

section ConditionalIndependenceViolation

variable {V : Type*} {G : SimpleGraph V}

/-- Finite-volume hidden marginal $\mu_n(s_n) = \sum_{\sigma_n} \mu_n(s_n, \sigma_n)$ on $V_n$. -/
@[expose] noncomputable def finiteVolumeHiddenMarginal (hG : G.IsTree) [G.LocallyFinite]
    [DecidableEq V] (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s : volumeBall hG x₀ n → Bool) : ℝ :=
  ∑ σ : volumeBall hG x₀ n → Bool, finiteVolumeProb hG x₀ β J p h n s σ

theorem finiteVolumeHiddenMarginal_pos (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s : volumeBall hG x₀ n → Bool) :
    0 < finiteVolumeHiddenMarginal hG x₀ β J p h n s :=
  Finset.sum_pos (fun σ _ ↦ finiteVolumeProb_pos hG x₀ β J p h n s σ) Finset.univ_nonempty

/-- Conditional probability $\mu_n(\sigma_n \mid s_n) = \mu_n(s_n, \sigma_n) / \mu_n(s_n)$. -/
@[expose] noncomputable def condObsProb (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) : ℝ :=
  finiteVolumeProb hG x₀ β J p h n s σ / finiteVolumeHiddenMarginal hG x₀ β J p h n s

private lemma sum_prod_ite_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (q : ι → Bool → ℝ)
    (hq : ∀ i, ∑ b : Bool, q i b = 1) (x : ι) (b : Bool) :
    (∑ σ : ι → Bool, if σ x = b then ∏ i : ι, q i (σ i) else 0) = q x b := by
  let e : (ι → Bool) ≃ Bool × ({i : ι // i ≠ x} → Bool) :=
    ⟨fun σ ↦ (σ x, fun i ↦ σ i.1), fun p i ↦ if hi : i = x then p.1 else p.2 ⟨i, hi⟩,
     fun σ ↦ funext fun i ↦ by dsimp; by_cases hi : i = x <;> simp [hi],
     fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun i ↦ by simp [i.2])⟩
  · rw [Fintype.sum_equiv e _ (fun p ↦ if p.1 = b then
        q x p.1 * ∏ i : {i : ι // i ≠ x}, q i.1 (p.2 i) else 0)]
    · rw [Fintype.sum_prod_type]
      have h1 : ∀ a : Bool, (∑ τ : {i : ι // i ≠ x} → Bool,
          if a = b then q x a * ∏ i, q i.1 (τ i) else 0) =
          if a = b then q x a * ∑ τ : {i : ι // i ≠ x} → Bool, ∏ i, q i.1 (τ i) else 0 :=
        fun a ↦ by split_ifs <;> simp [Finset.mul_sum]
      simp only [h1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [← Fintype.prod_sum (fun (i : {i : ι // i ≠ x}) c ↦ q i.1 c),
        Finset.prod_eq_one (fun i _ ↦ hq i.1), mul_one]
    · intro σ; change (if σ x = b then ∏ i, q i (σ i) else 0) =
        if σ x = b then q x (σ x) * ∏ i : {i // i ≠ x}, q i.1 (σ i.1) else 0
      split_ifs
      · rw [← Finset.mul_prod_erase Finset.univ (fun i ↦ q i (σ i)) (Finset.mem_univ x)]
        congr 1; exact Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
          (fun _ _ ↦ rfl)
      · rfl

/-- **Section 2, Remark 2 item 3 (HMM factorization at $J = 0$)**: when $J = 0$, observed spins
are conditionally independent given hidden spins on any finite tree ball $V_n$. -/
theorem condObsProb_zero_coupling_eq_prod_marginals (hG : G.IsTree) [G.LocallyFinite]
    [DecidableEq V] (x₀ : V) (β : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) :
    condObsProb hG x₀ β 0 p h n s σ =
      ∏ x : volumeBall hG x₀ n, ∑ σ' : volumeBall hG x₀ n → Bool,
        if σ' x = σ x then condObsProb hG x₀ β 0 p h n s σ' else 0 := by
  let g : volumeBall hG x₀ n → Bool → ℝ := fun x b ↦
    Real.exp (β * p (s x) b + if x.1 ∈ boundarySphere hG x₀ n then h x.1 (s x) b else 0)
  have hw : ∀ τ, finiteVolumeWeight hG x₀ β 0 p h n s τ = ∏ x, g x (τ x) := fun τ ↦ by
    rw [finiteVolumeWeight_def, bilayerHamiltonian_eq_general]
    have h0 : (∑ x : volumeBall hG x₀ n, ∑ y ∈ directSuccessors hG x₀ x.1,
        if hy : y ∈ volumeBall hG x₀ n then (0 : ℝ) * (isingSpin (s x) * isingSpin (s ⟨y, hy⟩) -
            isingSpin (τ x) * isingSpin (τ ⟨y, hy⟩)) else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> simp
    have hbdry : (∑ x ∈ boundarySphere hG x₀ n,
        if hx : x ∈ volumeBall hG x₀ n then h x (s ⟨x, hx⟩) (τ ⟨x, hx⟩) else 0) =
        ∑ x : volumeBall hG x₀ n,
          if x.1 ∈ boundarySphere hG x₀ n then h x.1 (s x) (τ x) else 0 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_bij (fun x hx ↦ ⟨x, boundarySphere_subset_volumeBall hG x₀ n hx⟩)
        (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun x hx ↦ ⟨x.1, (Finset.mem_filter.mp hx).2, Subtype.ext rfl⟩)
        (fun x hx ↦ by simp [boundarySphere_subset_volumeBall hG x₀ n hx])
    rw [h0, neg_zero, zero_sub, neg_mul_neg, Finset.mul_sum, hbdry,
      ← Finset.sum_add_distrib, Real.exp_sum]
  let q : volumeBall hG x₀ n → Bool → ℝ := fun x b ↦ g x b / (∑ c : Bool, g x c)
  have hq : ∀ x, ∑ b : Bool, q x b = 1 := fun x ↦ by
    rw [← Finset.sum_div, div_self
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne']
  have hcond : ∀ τ, condObsProb hG x₀ β 0 p h n s τ = ∏ x, q x (τ x) := fun τ ↦ by
    unfold condObsProb finiteVolumeHiddenMarginal
    simp_rw [finiteVolumeProb_def, ← Finset.sum_div,
      div_div_div_cancel_right₀ (finiteVolumePartition_pos hG x₀ β 0 p h n).ne', hw]
    rw [← Fintype.prod_sum g, ← Finset.prod_div_distrib]
  simp_rw [hcond]
  exact (Finset.prod_congr rfl fun x _ ↦ sum_prod_ite_eq q hq x (σ x)).symm

private lemma sum_edges_cayley1_ball1 (f : volumeBall (cayleyTree_isTree 1) 1 1 →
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

/-- **Section 2, Remark 2 item 3 (violation of conditional independence for $J \ne 0$)**: on
`cayleyTreeGraph 1` ($n = 1$) with $p \equiv 0$, $h \equiv 0$, and $\beta J \ne 0$, the joint
conditional distribution of $(\sigma(1), \sigma(y))$ given $s$ does not factor. -/
theorem condObsProb_ne_prod_marginals_of_mul_ne_zero {β J : ℝ} (hβJ : β * J ≠ 0)
    (s : volumeBall (cayleyTree_isTree 1) 1 1 → Bool) :
    ∃ (y : volumeBall (cayleyTree_isTree 1) 1 1), (cayleyTreeGraph 1).Adj 1 y.1 ∧
      let r : volumeBall (cayleyTree_isTree 1) 1 1 :=
        ⟨1, (mem_volumeBall_iff (cayleyTree_isTree 1)).mpr (by simp)⟩
      let P := condObsProb (cayleyTree_isTree 1) 1 β J (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) 1 s
      (∑ σ, if σ r = true ∧ σ y = true then P σ else 0) ≠
        (∑ σ, if σ r = true then P σ else 0) * (∑ σ, if σ y = true then P σ else 0) := by
  classical
  obtain ⟨y₀, hy₀S⟩ := Finset.card_pos.mp (by rw [card_directSuccessors_cayleyTree_root 1]; omega)
  have hy₀_d : (cayleyTreeGraph 1).dist 1 y₀ = 1 := by
    have := ((mem_directSuccessors_iff (cayleyTree_isTree 1)).mp hy₀S).2
    rwa [SimpleGraph.dist_self, zero_add] at this
  let r : volumeBall (cayleyTree_isTree 1) 1 1 :=
    ⟨1, (mem_volumeBall_iff (cayleyTree_isTree 1)).mpr (by simp)⟩
  let y : volumeBall (cayleyTree_isTree 1) 1 1 :=
    ⟨y₀, (mem_volumeBall_iff (cayleyTree_isTree 1)).mpr (by omega)⟩
  refine ⟨y, ((mem_directSuccessors_iff (cayleyTree_isTree 1)).mp hy₀S).1, ?_⟩
  dsimp only; set t : ℝ := β * J
  let Leaves := {z : volumeBall (cayleyTree_isTree 1) 1 1 // z ≠ r}
  set C : ℝ := Real.exp (t * ∑ z ∈ directSuccessors (cayleyTree_isTree 1) 1 1,
    if hz : z ∈ volumeBall (cayleyTree_isTree 1) 1 1 then
      isingSpin (s r) * isingSpin (s ⟨z, hz⟩) else 0)
  let w : (volumeBall (cayleyTree_isTree 1) 1 1 → Bool) → ℝ := fun σ ↦
    ∏ z : Leaves, Real.exp (-(t * (isingSpin (σ r) * isingSpin (σ z.1))))
  have hw_eq : ∀ σ, finiteVolumeWeight (cayleyTree_isTree 1) 1 β J
      (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) 1 s σ = C * w σ := fun σ ↦ by
    rw [finiteVolumeWeight_def, bilayerHamiltonian_eq_general]
    have hb0 : (∑ x ∈ boundarySphere (cayleyTree_isTree 1) 1 1,
        if _ : x ∈ volumeBall (cayleyTree_isTree 1) 1 1 then (0 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ ↦ by split_ifs <;> rfl
    rw [Finset.sum_const_zero, sub_zero, hb0, add_zero, neg_mul_neg,
      sum_edges_cayley1_ball1 (fun a b ↦ J * (isingSpin (s a) * isingSpin (s b) -
        isingSpin (σ a) * isingSpin (σ b)))]
    dsimp only [C, w]; rw [← Real.exp_sum, ← Real.exp_add]; congr 1
    have hbij : (∑ z : Leaves, -(t * (isingSpin (σ r) * isingSpin (σ z.1)))) =
        -(t * ∑ z ∈ directSuccessors (cayleyTree_isTree 1) 1 1,
          if hz : z ∈ volumeBall (cayleyTree_isTree 1) 1 1 then
            isingSpin (σ r) * isingSpin (σ ⟨z, hz⟩) else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun z _ ↦ z.1.1) (fun z _ ↦ ?_)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)) (fun z hzS ↦ ?_)
        (fun z _ ↦ by simp [z.1.2])
      · have hle := (mem_volumeBall_iff (cayleyTree_isTree 1)).mp z.1.2
        have hpos := (cayleyTree_isTree 1).vertexLength_pos_of_ne (o := 1)
          (fun h ↦ z.2 (Subtype.ext h))
        rw [SimpleGraph.vertexLength_def] at hpos
        rw [mem_directSuccessors_iff, SimpleGraph.dist_self, zero_add]
        exact ⟨SimpleGraph.dist_eq_one_iff_adj.mp (by omega), by omega⟩
      · have hzd : (cayleyTreeGraph 1).dist 1 z = 1 := by
          have := ((mem_directSuccessors_iff (cayleyTree_isTree 1)).mp hzS).2
          rwa [SimpleGraph.dist_self, zero_add] at this
        refine ⟨⟨⟨z, (mem_volumeBall_iff (cayleyTree_isTree 1)).mpr (by omega)⟩, fun h ↦ ?_⟩,
          Finset.mem_univ _, rfl⟩
        have := congrArg Subtype.val h; simp only [r] at this; subst this; simp at hzd
    rw [hbij, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sub_eq_add_neg,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> [simp [t]; simp]; ring
  have hP : ∀ σ, condObsProb (cayleyTree_isTree 1) 1 β J (fun _ _ ↦ 0) (fun _ _ _ ↦ 0) 1 s σ =
      w σ / ∑ τ, w τ := fun σ ↦ by
    unfold condObsProb finiteVolumeHiddenMarginal
    simp_rw [finiteVolumeProb_def, ← Finset.sum_div,
      div_div_div_cancel_right₀ (finiteVolumePartition_pos _ _ _ _ _ _ _).ne', hw_eq]
    rw [← Finset.mul_sum, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  have hmarg : ∀ u, (∑ σ, if σ u = true then w σ else 0) = (∑ τ, w τ) / 2 := fun u ↦ by
    let notE : Bool ≃ Bool := ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩
    have hcomp : (∑ σ, if σ u = false then w σ else 0) = ∑ σ, if σ u = true then w σ else 0 :=
      Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ notE) _ _ fun σ ↦ by
        have hfl : w (fun v ↦ !(σ v)) = w σ :=
          Finset.prod_congr rfl fun _ _ ↦ by simp [isingSpin_not]
        change (if σ u = false then w σ else 0) =
          if !(σ u) = true then w (fun v ↦ !(σ v)) else 0
        rw [hfl]; cases σ u <;> simp
    have htot : (∑ σ, if σ u = true then w σ else 0) +
        (∑ σ, if σ u = false then w σ else 0) = ∑ τ, w τ := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun σ _ ↦ by cases σ u <;> simp
    linarith
  have hy_ne_r : y ≠ r := fun h ↦ by
    have := congrArg Subtype.val h; simp only [y, r] at this; subst this; simp at hy₀_d
  let e : (volumeBall (cayleyTree_isTree 1) 1 1 → Bool) ≃ Bool × (Leaves → Bool) :=
    ⟨fun σ ↦ (σ r, fun z ↦ σ z.1), fun p v ↦ if hv : v = r then p.1 else p.2 ⟨v, hv⟩,
     fun σ ↦ funext fun v ↦ by dsimp; by_cases hv : v = r <;> simp [hv],
     fun ⟨_, _⟩ ↦ Prod.ext (by simp) (funext fun z ↦ by simp [z.2])⟩
  set E : ℝ := Real.exp (-t) + Real.exp t; have hE : 0 < E := by positivity
  have hsub : ∀ b : Bool, (∑ τ : Leaves → Bool,
      ∏ z : Leaves, Real.exp (-(t * (isingSpin b * isingSpin (τ z))))) =
      E ^ Fintype.card Leaves := fun b ↦ by
    have hfac : (∑ c : Bool, Real.exp (-(t * (isingSpin b * isingSpin c)))) = E := by
      cases b <;> simp only [Fintype.sum_bool, isingSpin_true, isingSpin_false, E] <;> ring_nf
    rw [← Fintype.prod_sum (fun (_ : Leaves) c ↦ Real.exp (-(t * (isingSpin b * isingSpin c)))),
      Finset.prod_const, Finset.card_univ, hfac]
  have hZ : (∑ τ, w τ) = 2 * E ^ Fintype.card Leaves := by
    rw [Fintype.sum_equiv e w (fun p ↦ ∏ z, Real.exp (-(t * (isingSpin p.1 * isingSpin (p.2 z)))))
      (fun _ ↦ rfl), Fintype.sum_prod_type, Fintype.sum_bool, hsub, hsub]; ring
  let y' : Leaves := ⟨y, hy_ne_r⟩
  have hcard : 1 ≤ Fintype.card Leaves := Fintype.card_pos_iff.mpr ⟨y'⟩
  have hjoint : (∑ σ, if σ r = true ∧ σ y = true then w σ else 0) =
      Real.exp (-t) * E ^ (Fintype.card Leaves - 1) := by
    rw [Fintype.sum_equiv e (fun σ ↦ if σ r = true ∧ σ y = true then w σ else 0)
        (fun p ↦ if p.1 = true ∧ p.2 y' = true then
          ∏ z, Real.exp (-(t * (isingSpin p.1 * isingSpin (p.2 z)))) else 0) (fun _ ↦ rfl),
      Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Bool.false_eq_true, false_and, ↓reduceIte, Finset.sum_const_zero, add_zero, true_and,
      isingSpin_true, one_mul]
    have hq : ∀ _ : Leaves, ∑ c : Bool, (Real.exp (-(t * isingSpin c)) / E) = 1 := fun _ ↦ by
      rw [← Finset.sum_div, Fintype.sum_bool, isingSpin_true, isingSpin_false,
        show Real.exp (-(t * 1)) + Real.exp (-(t * -1)) = E by simp [E], div_self hE.ne']
    have hp := sum_prod_ite_eq (fun (_ : Leaves) c ↦ Real.exp (-(t * isingSpin c)) / E) hq y' true
    simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, isingSpin_true,
      mul_one] at hp
    have hp' : (∑ τ : Leaves → Bool, if τ y' = true then
        (∏ z : Leaves, Real.exp (-(t * isingSpin (τ z)))) else 0) / E ^ Fintype.card Leaves =
        Real.exp (-t) / E := by
      rw [Finset.sum_div]; convert hp using 2 with τ; split_ifs <;> simp
    have hpE := (div_eq_iff (pow_pos hE _).ne').mp hp'
    rw [hpE]
    conv_lhs => rw [← Nat.sub_add_cancel hcard, pow_succ']
    field_simp [hE.ne']
  have hdiv : ∀ (Q : (volumeBall (cayleyTree_isTree 1) 1 1 → Bool) → Prop) [DecidablePred Q],
      (∑ σ, if Q σ then condObsProb (cayleyTree_isTree 1) 1 β J (fun _ _ ↦ 0) (fun _ _ _ ↦ 0)
        1 s σ else 0) = (∑ σ, if Q σ then w σ else 0) / ∑ τ, w τ := fun Q _ ↦ by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun σ _ ↦ by rw [hP]; split_ifs <;> simp
  rw [hdiv, hdiv, hdiv, hmarg, hmarg, hjoint, hZ]
  set m := Fintype.card Leaves - 1; have hEm : 0 < E ^ m := pow_pos hE m
  have hpow : E ^ Fintype.card Leaves = E * E ^ m := by
    conv_lhs => rw [← Nat.sub_add_cancel hcard, pow_succ']
  rw [hpow]; intro heq
  have h1 : 2 * (E * E ^ m) / 2 / (2 * (E * E ^ m)) = (1 : ℝ) / 2 := by
    field_simp [hE.ne', hEm.ne']
  have h2 : Real.exp (-t) * E ^ m / (2 * (E * E ^ m)) = Real.exp (-t) / (2 * E) := by
    field_simp [hE.ne', hEm.ne']
  rw [h1, h2] at heq
  have hEeq := (div_eq_div_iff (by positivity : (2 * E) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)).mp
    (by linarith : Real.exp (-t) / (2 * E) = 1 / 4)
  have ht0 := Real.exp_injective (by simp only [E] at hEeq; linarith : Real.exp (-t) = Real.exp t)
  exact hβJ (by linarith)

end ConditionalIndependenceViolation

section UniformChannelInference

variable {V : Type*} {G : SimpleGraph V}

/-- **Posterior exponential formula (`\label{ms}`, lines 597–598)**: for an arbitrary boundary
field $h$, the observed-spin coupling cancels between numerator and denominator, expressing
$\mu_n(s_n \mid \sigma_n)$ directly via the effective hidden-spin exponent. -/
theorem condHiddenProb_eq_exp (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) (β J : ℝ) (p : Bool → Bool → ℝ) (h : V → Bool → Bool → ℝ) (n : ℕ)
    (s σ : volumeBall hG x₀ n → Bool) :
    let w : (volumeBall hG x₀ n → Bool) → ℝ := fun s' ↦
      Real.exp (β * J * (∑ x : volumeBall hG x₀ n,
          ∑ y ∈ directSuccessors hG x₀ x.1,
            if hy : y ∈ volumeBall hG x₀ n then
              isingSpin (s' x) * isingSpin (s' ⟨y, hy⟩)
            else 0) +
        (∑ x : volumeBall hG x₀ n, β * p (s' x) (σ x)) +
        (∑ x ∈ boundarySphere hG x₀ n,
          if hx : x ∈ volumeBall hG x₀ n then h x (s' ⟨x, hx⟩) (σ ⟨x, hx⟩) else 0))
    condHiddenProb hG x₀ β J p h n s σ =
      w s / ∑ s' : volumeBall hG x₀ n → Bool, w s' := by
  dsimp only
  let Cσ : ℝ :=
    Real.exp (-(β * J * ∑ x : volumeBall hG x₀ n,
      ∑ y ∈ directSuccessors hG x₀ x.1,
        if hy : y ∈ volumeBall hG x₀ n then
          isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩)
        else 0))
  let w : (volumeBall hG x₀ n → Bool) → ℝ := fun s' ↦
    Real.exp (β * J * (∑ x : volumeBall hG x₀ n,
        ∑ y ∈ directSuccessors hG x₀ x.1,
          if hy : y ∈ volumeBall hG x₀ n then
            isingSpin (s' x) * isingSpin (s' ⟨y, hy⟩)
          else 0) +
      (∑ x : volumeBall hG x₀ n, β * p (s' x) (σ x)) +
      (∑ x ∈ boundarySphere hG x₀ n,
        if hx : x ∈ volumeBall hG x₀ n then h x (s' ⟨x, hx⟩) (σ ⟨x, hx⟩) else 0))
  have hCσ_pos : 0 < Cσ := Real.exp_pos _
  have hw : ∀ s' : volumeBall hG x₀ n → Bool,
      finiteVolumeWeight hG x₀ β J p h n s' σ = Cσ * w s' := fun s' ↦ by
    rw [finiteVolumeWeight_def, bilayerHamiltonian_eq_general]
    dsimp only [Cσ, w]; rw [← Real.exp_add]; congr 1
    have hsum :
        (∑ x : volumeBall hG x₀ n, ∑ y ∈ directSuccessors hG x₀ x.1,
          if hy : y ∈ volumeBall hG x₀ n then
            J * (isingSpin (s' x) * isingSpin (s' ⟨y, hy⟩) -
              isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩))
          else 0) =
        J * (∑ x : volumeBall hG x₀ n, ∑ y ∈ directSuccessors hG x₀ x.1,
          if hy : y ∈ volumeBall hG x₀ n then
            isingSpin (s' x) * isingSpin (s' ⟨y, hy⟩)
          else 0) -
        J * (∑ x : volumeBall hG x₀ n, ∑ y ∈ directSuccessors hG x₀ x.1,
          if hy : y ∈ volumeBall hG x₀ n then
            isingSpin (σ x) * isingSpin (σ ⟨y, hy⟩)
          else 0) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    rw [hsum, ← Finset.mul_sum (a := β) (f := fun x ↦ p (s' x) (σ x))]; ring
  rw [condHiddenProb_eq, finiteVolumeObsMarginal_eq]
  simp_rw [finiteVolumeProb_def, ← Finset.sum_div,
    div_div_div_cancel_right₀ (finiteVolumePartition_pos hG x₀ β J p h n).ne', hw]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hCσ_pos.ne']

/-- **Subsection 5.1 Remark (lines 603–605)**: for `tiBoundaryField`, the boundary ratio
$z_{\epsilon, \delta, x}$ is independent of the non-root vertex $x \ne 1$. -/
theorem boundaryRatio_tiBoundaryField_ne_root (k : ℕ) (β J : ℝ) (p : Bool → Bool → ℝ)
    (u v w : ℝ) {x y : Group.InvolutionFreeProduct (Fin (k + 1))} (hx : x ≠ 1) (hy : y ≠ 1)
    (ε δ : Bool) :
    boundaryRatio (tiBoundaryField k β J p u v w) x ε δ =
      boundaryRatio (tiBoundaryField k β J p u v w) y ε δ := by
  simp only [boundaryRatio_def, tiBoundaryField_eq, ite_eq_right_iff.mpr (fun h ↦ (hx h).elim),
    ite_eq_right_iff.mpr (fun h ↦ (hy h).elim)]

/-- **Subsection 5.1 ($\mu_0$, lines 624, 648)**: equal vs. distinct hidden-spin probabilities
$\frac{\theta}{1 + \theta} \to 1$ and $\frac{1}{1 + \theta} \to 0$ as $\theta \to \infty$. -/
theorem edgeCondProb_mu0_equal_distinct {θ : ℝ} (hθ : 0 < θ) (σ₁ σ₂ : Bool) :
    (edgeCondProb θ 1 1 1 (fun _ _ ↦ 1) true true σ₁ σ₂ +
        edgeCondProb θ 1 1 1 (fun _ _ ↦ 1) false false σ₁ σ₂ = θ / (1 + θ)) ∧
    (edgeCondProb θ 1 1 1 (fun _ _ ↦ 1) true false σ₁ σ₂ +
        edgeCondProb θ 1 1 1 (fun _ _ ↦ 1) false true σ₁ σ₂ = 1 / (1 + θ)) ∧
    Tendsto (fun t : ℝ ↦ t / (1 + t)) atTop (𝓝 1) ∧
    Tendsto (fun t : ℝ ↦ 1 / (1 + t)) atTop (𝓝 0) := by
  have h1θ : (1 + θ) ≠ 0 := by linarith
  have ht0 : Tendsto (fun t : ℝ ↦ 1 / (1 + t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by linarith⟩)
  have ht1 : Tendsto (fun t : ℝ ↦ t / (1 + t)) atTop (𝓝 1) := by
    have hsub : Tendsto (fun t : ℝ ↦ 1 - 1 / (1 + t)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub ht0
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hden : 1 + t ≠ 0 := by linarith
    field_simp [hden]; ring
  refine ⟨?_, ?_, ht1, ht0⟩
  · rw [edgeCondProb_mu0 hθ, edgeCondProb_mu0 hθ]; simp only [↓reduceIte]; field_simp [h1θ]; ring
  · rw [edgeCondProb_mu0 hθ, edgeCondProb_mu0 hθ]
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]; field_simp [h1θ]; ring

private lemma exists_disagree_edge_of_nonconst (hG : G.IsTree) [G.LocallyFinite]
    (x₀ : V) (n : ℕ) {s : volumeBall hG x₀ n → Bool}
    (hnc : ∃ x y : volumeBall hG x₀ n, s x ≠ s y) :
    ∃ (x : volumeBall hG x₀ n) (y : V) (_ : y ∈ directSuccessors hG x₀ x.1)
      (hyV : y ∈ volumeBall hG x₀ n), s x ≠ s ⟨y, hyV⟩ := by
  let r : volumeBall hG x₀ n := ⟨x₀, (mem_volumeBall_iff hG).mpr (by simp)⟩
  obtain ⟨z, hz⟩ : ∃ z : volumeBall hG x₀ n, s z ≠ s r := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact if hxr : s x = s r then ⟨y, fun hyr ↦ hxy (hxr.trans hyr.symm)⟩ else ⟨x, hxr⟩
  suffices h : ∀ d : ℕ, ∀ w : volumeBall hG x₀ n, G.dist x₀ w.1 = d → s w ≠ s r →
      ∃ (x : volumeBall hG x₀ n) (y : V) (_ : y ∈ directSuccessors hG x₀ x.1)
        (hyV : y ∈ volumeBall hG x₀ n), s x ≠ s ⟨y, hyV⟩ from h (G.dist x₀ z.1) z rfl hz
  intro d; induction d with
  | zero => intro w hw hsw; exact (hsw (congrArg s (Subtype.ext
      ((hG.vertexLength_eq_zero_iff (o := x₀)).mp hw)))).elim
  | succ d ih =>
    intro w hw hsw
    have hne : w.1 ≠ x₀ := fun h ↦ by rw [h, SimpleGraph.dist_self] at hw; omega
    have hlen := hG.vertexLength_treeParent_add_one (o := x₀) hne
    rw [SimpleGraph.vertexLength_def, SimpleGraph.vertexLength_def] at hlen
    have hpV : hG.treeParent x₀ w.1 ∈ volumeBall hG x₀ n :=
      (mem_volumeBall_iff hG).mpr (by have := (mem_volumeBall_iff hG).mp w.2; omega)
    have hpd : G.dist x₀ (hG.treeParent x₀ w.1) = d := by omega
    have hwS : w.1 ∈ directSuccessors hG x₀ (hG.treeParent x₀ w.1) :=
      (mem_directSuccessors_iff hG).mpr ⟨hG.adj_treeParent hne, by omega⟩
    by_cases hpw : s ⟨hG.treeParent x₀ w.1, hpV⟩ = s w
    · exact ih ⟨hG.treeParent x₀ w.1, hpV⟩ hpd (hpw.symm ▸ hsw)
    · exact ⟨⟨hG.treeParent x₀ w.1, hpV⟩, w.1, hwS, w.2, hpw⟩

/-- **Subsection 5.1 Remark (line 648)**: on any finite tree ball $V_n$, for a uniform channel
and $h \equiv 0$, as $J \to +\infty$ ($\beta = 1$), the posterior mass of the two constant
configurations tends to $1$ and every non-constant configuration tends to $0$. -/
theorem condHiddenProb_uniform_tendsto_const (hG : G.IsTree) [G.LocallyFinite] [DecidableEq V]
    (x₀ : V) {p : Bool → Bool → ℝ} (hp : IsUniformChannel p) (n : ℕ)
    (σ : volumeBall hG x₀ n → Bool) :
    Tendsto (fun J : ℝ ↦
        condHiddenProb hG x₀ 1 J p (fun _ _ _ ↦ 0) n (fun _ ↦ true) σ +
        condHiddenProb hG x₀ 1 J p (fun _ _ _ ↦ 0) n (fun _ ↦ false) σ) atTop (𝓝 1) ∧
    ∀ s : volumeBall hG x₀ n → Bool, (∃ x y : volumeBall hG x₀ n, s x ≠ s y) →
      Tendsto (fun J : ℝ ↦ condHiddenProb hG x₀ 1 J p (fun _ _ _ ↦ 0) n s σ) atTop (𝓝 0) := by
  let E : (volumeBall hG x₀ n → Bool) → ℝ := fun s ↦
    ∑ x : volumeBall hG x₀ n, ∑ y ∈ directSuccessors hG x₀ x.1,
      if hy : y ∈ volumeBall hG x₀ n then isingSpin (s x) * isingSpin (s ⟨y, hy⟩) else 0
  let M : ℝ := ∑ x : volumeBall hG x₀ n, ∑ y ∈ directSuccessors hG x₀ x.1,
    if y ∈ volumeBall hG x₀ n then (1 : ℝ) else 0
  have hprob : ∀ (J : ℝ) s, condHiddenProb hG x₀ 1 J p (fun _ _ _ ↦ 0) n s σ =
      Real.exp (J * (E s - M)) / ∑ s', Real.exp (J * (E s' - M)) := fun J s ↦ by
    rw [condHiddenProb_eq_factorized hG x₀ 1 J p (fun _ _ _ ↦ 0) (fun _ ↦ rfl) n s σ]
    let Kp : ℝ := ∏ _x : volumeBall hG x₀ n, Real.exp (p false false)
    have hfac : ∀ s', condHiddenFactorizedWeight hG x₀ 1 J p (fun _ _ _ ↦ 0) n s' σ =
        (Kp * Real.exp (J * M)) * Real.exp (J * (E s' - M)) := fun s' ↦ by
      rw [condHiddenFactorizedWeight_eq]
      have hbdry : (∏ x ∈ boundarySphere hG x₀ n, if hx : x ∈ volumeBall hG x₀ n then
          boundaryRatio (fun _ _ _ ↦ 0) x (s' ⟨x, hx⟩) (σ ⟨x, hx⟩) else 1) = 1 :=
        Finset.prod_eq_one fun _ _ ↦ by split_ifs <;> simp [boundaryRatio_def]
      have hp_eq : (∏ x : volumeBall hG x₀ n, Real.exp (1 * p (s' x) (σ x))) = Kp :=
        Finset.prod_congr rfl fun x _ ↦ by
          rcases hp with ⟨h1, h2, h3⟩; cases s' x <;> cases σ x <;> simp [← h1, ← h2, ← h3]
      have hedge : (∏ x : volumeBall hG x₀ n, ∏ y ∈ directSuccessors hG x₀ x.1,
          if hy : y ∈ volumeBall hG x₀ n then
            (Real.exp (2 * J * 1)) ^ (isingSpin (s' x) * isingSpin (s' ⟨y, hy⟩) / 2)
          else 1) = Real.exp (J * E s') := by
        simp only [E, Finset.mul_sum, Real.exp_sum]
        refine Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ ?_
        split_ifs <;> [rw [← Real.exp_mul]; simp]; congr 1; ring
      rw [hbdry, hp_eq, hedge, mul_one, mul_assoc, ← Real.exp_add,
        show J * M + J * (E s' - M) = J * E s' by ring, mul_comm]
    simp_rw [hfac, ← Finset.mul_sum]
    have hKp : 0 < Kp := Finset.prod_pos fun _ _ ↦ Real.exp_pos _
    rw [mul_div_mul_left _ _ (mul_pos hKp (Real.exp_pos _)).ne']
  have hEc : ∀ b : Bool, E (fun _ ↦ b) = M := fun b ↦
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
      split_ifs <;> [cases b <;> simp [isingSpin_true, isingSpin_false]; rfl]
  have hElt : ∀ s, (∃ x y : volumeBall hG x₀ n, s x ≠ s y) → E s < M := fun s hnc ↦ by
    obtain ⟨x₀', y₀', hy₀'S, hy₀'V, hne⟩ := exists_disagree_edge_of_nonconst hG x₀ n hnc
    refine Finset.sum_lt_sum (fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_)
      ⟨x₀', Finset.mem_univ _, Finset.sum_lt_sum (fun y _ ↦ ?_) ⟨y₀', hy₀'S, ?_⟩⟩
    · split_ifs with hy
      · cases s x <;> cases s ⟨y, hy⟩ <;> norm_num [isingSpin_true, isingSpin_false]
      · exact le_rfl
    · split_ifs with hy
      · cases s x₀' <;> cases s ⟨y, hy⟩ <;> norm_num [isingSpin_true, isingSpin_false]
      · exact le_rfl
    · simp only [hy₀'V, ↓reduceDIte, ↓reduceIte]
      cases hx : s x₀' <;> cases hy : s ⟨y₀', hy₀'V⟩ <;> simp_all [isingSpin_true, isingSpin_false]
  have hterm : ∀ s : volumeBall hG x₀ n → Bool, Tendsto (fun J : ℝ ↦ Real.exp (J * (E s - M)))
      atTop (𝓝 (if s = (fun _ ↦ true) ∨ s = (fun _ ↦ false) then (1 : ℝ) else 0)) := fun s ↦ by
    by_cases hc : s = (fun _ ↦ true) ∨ s = (fun _ ↦ false)
    · rw [ite_eq_left_iff.mpr (fun h ↦ (h hc).elim)]; rcases hc with rfl | rfl <;> simp [hEc]
    · rw [ite_eq_right_iff.mpr (fun h ↦ (hc h).elim)]
      have hnc : ∃ x y : volumeBall hG x₀ n, s x ≠ s y := by
        by_contra hall; push Not at hall
        have hx₀V : x₀ ∈ volumeBall hG x₀ n := (mem_volumeBall_iff hG).mpr (by simp)
        cases hb : s ⟨x₀, hx₀V⟩
        · exact hc (Or.inr (funext fun x ↦ (hall x ⟨x₀, hx₀V⟩).trans hb))
        · exact hc (Or.inl (funext fun x ↦ (hall x ⟨x₀, hx₀V⟩).trans hb))
      exact Real.tendsto_exp_atBot.comp
        (Tendsto.atTop_mul_const_of_neg (sub_neg.mpr (hElt s hnc)) tendsto_id)
  have hden : Tendsto (fun J : ℝ ↦ ∑ s' : volumeBall hG x₀ n → Bool, Real.exp (J * (E s' - M)))
      atTop (𝓝 2) := by
    have hne_tf : (fun _ : volumeBall hG x₀ n ↦ true) ≠ (fun _ ↦ false) := fun h ↦ by
      have := congrFun h ⟨x₀, (mem_volumeBall_iff hG).mpr (by simp)⟩; simp at this
    have hs : Tendsto (fun J : ℝ ↦ ∑ s' : volumeBall hG x₀ n → Bool, Real.exp (J * (E s' - M)))
        atTop (𝓝 (∑ s' : volumeBall hG x₀ n → Bool,
          if s' = (fun _ ↦ true) ∨ s' = (fun _ ↦ false) then (1 : ℝ) else 0)) := by
      refine Finset.induction_on Finset.univ (by simp) fun a S ha ih ↦ ?_
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
    have hv : (∑ s' : volumeBall hG x₀ n → Bool,
        if s' = (fun _ ↦ true) ∨ s' = (fun _ ↦ false) then (1 : ℝ) else 0) = 2 := by
      rw [← Finset.sum_filter, show (Finset.univ.filter fun s' : volumeBall hG x₀ n → Bool ↦
        s' = (fun _ ↦ true) ∨ s' = (fun _ ↦ false)) = {(fun _ ↦ true), (fun _ ↦ false)} by
        ext s'; simp, Finset.sum_pair hne_tf]; norm_num
    rwa [hv] at hs
  refine ⟨?_, fun s hnc ↦ ?_⟩
  · simp_rw [hprob, hEc, sub_self, mul_zero, Real.exp_zero]
    have hl := ((tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)).add
      ((tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num))
    rwa [show (1 : ℝ) / 2 + 1 / 2 = 1 by norm_num] at hl
  · simp_rw [hprob]
    have hnotc : ¬ (s = (fun _ ↦ true) ∨ s = (fun _ ↦ false)) := by
      rintro (rfl | rfl) <;> obtain ⟨x, y, hxy⟩ := hnc <;> exact hxy rfl
    have hnum := hterm s; rw [ite_eq_right_iff.mpr (fun h ↦ (hnotc h).elim)] at hnum
    have hd := hnum.div hden (by norm_num)
    rwa [zero_div] at hd

/-- **Subsection 5.1 (`\label{M1}`, lines 627–635)**: four-state edge posterior on
$I_1$ ($a = b = c = 1$), independent of $(\sigma_1, \sigma_2)$. -/
theorem edgeCondProb_plane1_all (θ v : ℝ) (s₁ s₂ σ₁ σ₂ : Bool) :
    edgeCondProb θ 1 1 1 (zPlane1 v) s₁ s₂ σ₁ σ₂ =
      (if s₁ ∧ s₂ then θ * v ^ 2 else if !s₁ ∧ !s₂ then θ else v) /
        (θ * v ^ 2 + 2 * v + θ) := by
  rw [edgeCondProb_eq]
  have hnorm : (∑ p : Bool × Bool, edgeCondWeight θ 1 1 1 (zPlane1 v) p.1 p.2 σ₁ σ₂) =
      θ * v ^ 2 + 2 * v + θ := by
    cases σ₁ <;> cases σ₂ <;>
    · simp only [Fintype.sum_prod_type, Fintype.sum_bool, edgeCondWeight_eq,
        channelLikelihood_eq, zPlane1_eq, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
        mul_one, one_mul]
      ring
  rw [hnorm]
  cases s₁ <;> cases s₂ <;> cases σ₁ <;> cases σ₂ <;>
    simp only [edgeCondWeight_eq, channelLikelihood_eq, zPlane1_eq, ↓reduceIte, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, and_true, and_false, mul_one,
      one_mul] <;>
    ring

/-- **Formula (`\label{M1}`, line 630)**: for $\mu_1$ corresponding to $(1, v_1(\theta),
v_1(\theta))$ on $I_1$ ($a = b = c = 1$), $\mu_1((1, 1) \mid \sigma_{\ell_0}) =
\frac{\theta v_1(\theta)^2}{\theta v_1(\theta)^2 + 2v_1(\theta) + \theta}$. -/
theorem edgeCondProb_mu1_true_true (θ : ℝ) (σ₁ σ₂ : Bool) :
    let v₁ := k2BranchMinus θ
    edgeCondProb θ 1 1 1 (zPlane1 v₁) true true σ₁ σ₂ =
      θ * v₁ ^ 2 / (θ * v₁ ^ 2 + 2 * v₁ + θ) :=
  edgeCondProb_plane1_true_true θ (k2BranchMinus θ) σ₁ σ₂

/-- **Formula (`\label{M2}`, line 634)**: for $\mu_2$ corresponding to $(1, v_2(\theta),
v_2(\theta))$ on $I_1$ ($a = b = c = 1$), $\mu_2((1, 1) \mid \sigma_{\ell_0}) =
\frac{\theta v_2(\theta)^2}{\theta v_2(\theta)^2 + 2v_2(\theta) + \theta}$. -/
theorem edgeCondProb_mu2_true_true (θ : ℝ) (σ₁ σ₂ : Bool) :
    let v₂ := k2BranchPlus θ
    edgeCondProb θ 1 1 1 (zPlane1 v₂) true true σ₁ σ₂ =
      θ * v₂ ^ 2 / (θ * v₂ ^ 2 + 2 * v₂ + θ) :=
  edgeCondProb_plane1_true_true θ (k2BranchPlus θ) σ₁ σ₂

/-- **Subsection 5.1 (branch ordering for $k = 2, \theta > 3$, Fig. 1 & lines 649–650)**:
$\mu_1((1, 1) \mid \sigma) < \mu_0((1, 1) \mid \sigma) < \mu_2((1, 1) \mid \sigma)$ and the
reverse for $(-1, -1)$; $(-1, -1)$ is strictly maximal under $\mu_1$, $(1, 1)$ under $\mu_2$. -/
theorem edgeCondProb_k2_branch_ordering {θ : ℝ} (hθ : 3 < θ) (σ₁ σ₂ : Bool) :
    let v₁ := k2BranchMinus θ; let v₂ := k2BranchPlus θ
    let μ₀ s₁ s₂ := edgeCondProb θ 1 1 1 (fun _ _ ↦ 1) s₁ s₂ σ₁ σ₂
    let μ₁ s₁ s₂ := edgeCondProb θ 1 1 1 (zPlane1 v₁) s₁ s₂ σ₁ σ₂
    let μ₂ s₁ s₂ := edgeCondProb θ 1 1 1 (zPlane1 v₂) s₁ s₂ σ₁ σ₂
    (μ₁ true true < μ₀ true true ∧ μ₀ true true < μ₂ true true) ∧
    (μ₂ false false < μ₀ false false ∧ μ₀ false false < μ₁ false false) ∧
    (μ₁ true true < μ₁ false false ∧ μ₁ true false < μ₁ false false ∧
      μ₁ false true < μ₁ false false) ∧
    (μ₂ false false < μ₂ true true ∧ μ₂ true false < μ₂ true true ∧
      μ₂ false true < μ₂ true true) := by
  dsimp only; obtain ⟨hv₁_pos, hv₁_lt, hv₂_gt, _⟩ := k2Branch_bounds hθ
  set v₁ := k2BranchMinus θ; set v₂ := k2BranchPlus θ
  have hθ_pos : 0 < θ := by linarith
  have hD₀ : 0 < 2 * (1 + θ) := by linarith
  have hD₁ : 0 < θ * v₁ ^ 2 + 2 * v₁ + θ := by positivity
  have hD₂ : 0 < θ * v₂ ^ 2 + 2 * v₂ + θ := by positivity
  simp only [edgeCondProb_mu0 hθ_pos, edgeCondProb_plane1_all, ↓reduceIte, Bool.not_true,
    Bool.not_false, Bool.false_eq_true, and_true, and_false]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [div_lt_div_iff₀ hD₁ hD₀]
    nlinarith [mul_pos hθ_pos (by positivity : 0 < θ * (v₁ + 1) + 2 * v₁)]
  · rw [div_lt_div_iff₀ hD₀ hD₂]
    nlinarith [mul_pos hθ_pos (by positivity : 0 < θ * (v₂ + 1) + 2 * v₂)]
  · rw [div_lt_div_iff₀ hD₂ hD₀]
    nlinarith [mul_pos hθ_pos (by positivity : 0 < θ * (v₂ + 1) + 2)]
  · rw [div_lt_div_iff₀ hD₀ hD₁]
    nlinarith [mul_pos hθ_pos (by positivity : 0 < θ * (v₁ + 1) + 2)]
  · have hv₁_sq : v₁ ^ 2 < 1 := by nlinarith
    exact div_lt_div_of_pos_right (by nlinarith) hD₁
  · exact div_lt_div_of_pos_right (by linarith) hD₁
  · exact div_lt_div_of_pos_right (by linarith) hD₁
  · have hv₂_sq : 1 < v₂ ^ 2 := by nlinarith
    exact div_lt_div_of_pos_right (by nlinarith) hD₂
  · exact div_lt_div_of_pos_right (by nlinarith) hD₂
  · exact div_lt_div_of_pos_right (by nlinarith) hD₂

/-- **Subsection 5.1 counterexample (Subsection 5.1 Remark, lines 649–650)**: at $\theta = 4$,
$\mu_1((1, 1) \mid \sigma) < \mu_1((-1, -1) \mid \sigma)$ and
$\mu_2((-1, -1) \mid \sigma) < \mu_2((1, 1) \mid \sigma)$. -/
theorem erratum_sec5_mu1_mu2_swap (σ₁ σ₂ : Bool) :
    edgeCondProb 4 1 1 1 (zPlane1 (k2BranchMinus 4)) true true σ₁ σ₂ <
      edgeCondProb 4 1 1 1 (zPlane1 (k2BranchMinus 4)) false false σ₁ σ₂ ∧
    edgeCondProb 4 1 1 1 (zPlane1 (k2BranchPlus 4)) false false σ₁ σ₂ <
      edgeCondProb 4 1 1 1 (zPlane1 (k2BranchPlus 4)) true true σ₁ σ₂ :=
  let h := edgeCondProb_k2_branch_ordering (θ := 4) (by norm_num) σ₁ σ₂
  ⟨h.2.2.1.1, h.2.2.2.1⟩

end UniformChannelInference

section SymmetricChannelK1AndK2

/-- **Exact formulas for $\mu^*$ ($k = 1, a = b > 0, c = 1$) at $\sigma = (-1, -1)$**. -/
theorem edgeCondProb_k1_obs_false_false (θ : ℝ) {a : ℝ} (ha : a ≠ 0) (u₁ : ℝ) :
    let D := θ + 2 * u₁ + θ * u₁ ^ 2
    edgeCondProb θ a a 1 (zSymmK1 a u₁) true true false false = (θ * u₁ ^ 2) / D ∧
    edgeCondProb θ a a 1 (zSymmK1 a u₁) false true false false = u₁ / D ∧
    edgeCondProb θ a a 1 (zSymmK1 a u₁) true false false false = u₁ / D ∧
    edgeCondProb θ a a 1 (zSymmK1 a u₁) false false false false = θ / D := by
  dsimp only
  have hnorm : (∑ p : Bool × Bool, edgeCondWeight θ a a 1 (zSymmK1 a u₁) p.1 p.2 false false) =
      θ + 2 * u₁ + θ * u₁ ^ 2 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, edgeCondWeight_eq, channelLikelihood_eq,
      zSymmK1_eq, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    field_simp [ha]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [edgeCondProb_eq, hnorm]
    simp only [edgeCondWeight_eq, channelLikelihood_eq, zSymmK1_eq, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false]
    field_simp [ha]

/-- **Exact formulas for $\mu^*$ ($k = 1, a = b > 0, c = 1$) at $\sigma = (1, -1)$**. -/
theorem edgeCondProb_k1_obs_true_false (θ : ℝ) {a : ℝ} (ha : a ≠ 0) (u₁ : ℝ) :
    let D := 1 + 2 * θ * u₁ + u₁ ^ 2
    edgeCondProb θ a a 1 (zSymmK1 a u₁) true true true false = (θ * u₁) / D ∧
    edgeCondProb θ a a 1 (zSymmK1 a u₁) false true true false = (u₁ ^ 2) / D ∧
    edgeCondProb θ a a 1 (zSymmK1 a u₁) true false true false = 1 / D ∧
    edgeCondProb θ a a 1 (zSymmK1 a u₁) false false true false = (θ * u₁) / D := by
  dsimp only
  have hnorm : (∑ p : Bool × Bool, edgeCondWeight θ a a 1 (zSymmK1 a u₁) p.1 p.2 true false) =
      1 + 2 * θ * u₁ + u₁ ^ 2 := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, edgeCondWeight_eq, channelLikelihood_eq,
      zSymmK1_eq, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false]
    field_simp [ha]; ring
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · rw [edgeCondProb_eq, hnorm]
    simp only [edgeCondWeight_eq, channelLikelihood_eq, zSymmK1_eq, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false]
    field_simp [ha]

/-- **Subsection 5.1 Remark (line 675)**: for $\theta > 0, a > 0, a \ne 1$, the $\mu^*$ edge
posterior depends nontrivially on the observed configuration $\sigma$. -/
theorem edgeCondProb_k1_obs_dependent {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) (ha1 : a ≠ 1) :
    let u₁ := uniqueSolK1 θ a
    edgeCondProb θ a a 1 (zSymmK1 a u₁) true true true true ≠
      edgeCondProb θ a a 1 (zSymmK1 a u₁) true true false true := by
  dsimp only; set u₁ := uniqueSolK1 θ a
  have hu₁ : 0 < u₁ := uniqueSolK1_pos ha; have hΘ : 0 < thetaSymm θ := thetaSymm_pos hθ
  have hsq : 1 - u₁ ^ 2 = (1 - a) * (1 + thetaSymm θ * u₁) := by
    linarith [uniqueSolK1_quad (θ := θ) ha]
  have hu₁_ne : u₁ ≠ 1 := fun h ↦ by
    rw [h] at hsq
    have h1a : 1 - a = 0 := (mul_eq_zero.mp (by linarith : (1 - a) * (1 + thetaSymm θ * 1) = 0)
      ).resolve_right (by positivity)
    exact ha1 (by linarith)
  rw [(edgeCondProb_k1_obs_true_true θ ha.ne' u₁).1,
    (edgeCondProb_k1_obs_false_true θ ha.ne' u₁).1]
  have hD₁ : 0 < θ + 2 * u₁ + θ * u₁ ^ 2 := by positivity
  have hD₂ : 0 < 1 + 2 * θ * u₁ + u₁ ^ 2 := by positivity
  intro heq; rw [div_eq_div_iff hD₁.ne' hD₂.ne'] at heq
  have hfac : θ * (u₁ - 1) * (u₁ + 1) * (θ * u₁ + 1) = 0 := by linarith
  have hpos : 0 < θ * (u₁ + 1) * (θ * u₁ + 1) := by positivity
  exact hu₁_ne (sub_eq_zero.mp (by nlinarith))

private lemma uniqueSolK1_sq_lt_one_iff {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    uniqueSolK1 θ a ^ 2 < 1 ↔ a < 1 := by
  have hu₁ : 0 < uniqueSolK1 θ a := uniqueSolK1_pos ha
  have hΘ : 0 < thetaSymm θ := thetaSymm_pos hθ
  have hsq : 1 - uniqueSolK1 θ a ^ 2 = (1 - a) * (1 + thetaSymm θ * uniqueSolK1 θ a) := by
    linarith [uniqueSolK1_quad (θ := θ) ha]
  have : 0 < 1 + thetaSymm θ * uniqueSolK1 θ a := by positivity
  constructor <;> intro h <;> nlinarith

/-- **Subsection 5.1 (exact comparison for Figure 2 / `\label{muo}`)**: for all $\theta > 0$
and $0 < a < 1$, under the exact formulas (\ref{ona})–(\ref{ota}),
$\mu^*((1, 1) \mid (-1, 1)) < \mu^*((1, 1) \mid (1, 1))$. -/
theorem edgeCondProb_k1_obs_true_true_gt_false_true {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a)
    (ha1 : a < 1) :
    let u₁ := uniqueSolK1 θ a
    edgeCondProb θ a a 1 (zSymmK1 a u₁) true true false true <
      edgeCondProb θ a a 1 (zSymmK1 a u₁) true true true true := by
  dsimp only; set u₁ := uniqueSolK1 θ a
  have hu₁ : 0 < u₁ := uniqueSolK1_pos ha
  have hu₁_sq : u₁ ^ 2 < 1 := (uniqueSolK1_sq_lt_one_iff hθ ha).mpr ha1
  rw [(edgeCondProb_k1_obs_false_true θ ha.ne' u₁).1,
    (edgeCondProb_k1_obs_true_true θ ha.ne' u₁).1]
  have hD₁ : 0 < θ + 2 * u₁ + θ * u₁ ^ 2 := by positivity
  have hD₂ : 0 < 1 + 2 * θ * u₁ + u₁ ^ 2 := by positivity
  rw [div_lt_div_iff₀ hD₂ hD₁]
  have hdiff : 0 < θ * (1 - u₁ ^ 2) * (θ * u₁ + 1) := by positivity
  linarith

/-- **Subsection 5.1 (exact MAP criterion for $\mu^*$, lines 675–676)**: for $\theta > 0, a > 0$,
$(1, 1)$ is strictly maximal given $(1, 1)$ iff $a < 1 \land u_1 < \theta$, and $(-1, 1)$ is
strictly maximal given $(-1, 1)$ iff $a < 1 \land \theta u_1 < 1$. -/
theorem edgeCondProb_k1_map_iff {θ a : ℝ} (hθ : 0 < θ) (ha : 0 < a) :
    let u₁ := uniqueSolK1 θ a
    let μ s₁ s₂ σ₁ σ₂ := edgeCondProb θ a a 1 (zSymmK1 a u₁) s₁ s₂ σ₁ σ₂
    ((μ false true true true < μ true true true true ∧
      μ true false true true < μ true true true true ∧
      μ false false true true < μ true true true true) ↔ a < 1 ∧ u₁ < θ) ∧
    ((μ true true false true < μ false true false true ∧
      μ true false false true < μ false true false true ∧
      μ false false false true < μ false true false true) ↔ a < 1 ∧ θ * u₁ < 1) := by
  dsimp only; set u₁ := uniqueSolK1 θ a
  have hu₁ : 0 < u₁ := uniqueSolK1_pos ha
  have hu₁_lt : u₁ ^ 2 < 1 ↔ a < 1 := uniqueSolK1_sq_lt_one_iff hθ ha
  have hD₁ : 0 < θ + 2 * u₁ + θ * u₁ ^ 2 := by positivity
  have hD₂ : 0 < 1 + 2 * θ * u₁ + u₁ ^ 2 := by positivity
  obtain ⟨ht1, ht2, ht3, ht4⟩ := edgeCondProb_k1_obs_true_true θ ha.ne' u₁
  obtain ⟨hf1, hf2, hf3, hf4⟩ := edgeCondProb_k1_obs_false_true θ ha.ne' u₁
  rw [ht1, ht2, ht3, ht4, hf1, hf2, hf3, hf4]
  simp only [div_lt_div_iff_of_pos_right hD₁, div_lt_div_iff_of_pos_right hD₂]
  exact ⟨⟨fun ⟨h1, _, h3⟩ ↦ ⟨hu₁_lt.mp (by nlinarith), h1⟩,
      fun ⟨ha1, huθ⟩ ↦ ⟨huθ, huθ, by nlinarith [hu₁_lt.mpr ha1]⟩⟩,
    ⟨fun ⟨h1, h2, _⟩ ↦ ⟨hu₁_lt.mp h2, h1⟩, fun ⟨ha1, hθu⟩ ↦ ⟨hθu, hu₁_lt.mpr ha1, hθu⟩⟩⟩

/-- **Subsection 5.1 counterexample (Subsection 5.1 Remark, lines 675–676)**: refutation of the
universal MAP coincidence claim for $\mu^*$ at $(3/10, 3)$, $(3/10, 1/10)$, and $(2, 1)$. -/
theorem erratum_sec5_k1_map_false :
    (edgeCondProb 3 (3 / 10) (3 / 10) 1 (zSymmK1 (3 / 10) (uniqueSolK1 3 (3 / 10)))
        false true false true <
      edgeCondProb 3 (3 / 10) (3 / 10) 1 (zSymmK1 (3 / 10) (uniqueSolK1 3 (3 / 10)))
        true true false true) ∧
    (edgeCondProb (1 / 10) (3 / 10) (3 / 10) 1 (zSymmK1 (3 / 10) (uniqueSolK1 (1 / 10) (3 / 10)))
        true true true true <
      edgeCondProb (1 / 10) (3 / 10) (3 / 10) 1 (zSymmK1 (3 / 10) (uniqueSolK1 (1 / 10) (3 / 10)))
        false true true true) ∧
    (edgeCondProb 1 2 2 1 (zSymmK1 2 (uniqueSolK1 1 2)) true true true true <
      edgeCondProb 1 2 2 1 (zSymmK1 2 (uniqueSolK1 1 2)) false false true true) := by
  refine ⟨?_, ?_, ?_⟩
  · set u₁ := uniqueSolK1 3 (3 / 10); have hu₁ : 0 < u₁ := uniqueSolK1_pos (by norm_num)
    have hq := uniqueSolK1_quad (θ := 3) (a := 3 / 10) (by norm_num)
    rw [show thetaSymm 3 = 3 / 5 by rw [thetaSymm_def]; norm_num] at hq
    obtain ⟨hf1, hf2, _, _⟩ := edgeCondProb_k1_obs_false_true 3 (a := 3 / 10) (by norm_num) u₁
    rw [hf1, hf2]; exact div_lt_div_of_pos_right (by nlinarith) (by positivity)
  · set u₁ := uniqueSolK1 (1 / 10) (3 / 10); have hu₁ : 0 < u₁ := uniqueSolK1_pos (by norm_num)
    have hq := uniqueSolK1_quad (θ := 1 / 10) (a := 3 / 10) (by norm_num)
    rw [show thetaSymm (1 / 10) = 20 / 101 by rw [thetaSymm_def]; norm_num] at hq
    obtain ⟨ht1, ht2, _, _⟩ :=
      edgeCondProb_k1_obs_true_true (1 / 10) (a := 3 / 10) (by norm_num) u₁
    rw [ht1, ht2]; exact div_lt_div_of_pos_right (by nlinarith) (by positivity)
  · set u₁ := uniqueSolK1 1 2; have hu₁ : 0 < u₁ := uniqueSolK1_pos (by norm_num)
    have hq := uniqueSolK1_quad (θ := 1) (a := 2) (by norm_num)
    rw [show thetaSymm 1 = 1 by rw [thetaSymm_def]; norm_num] at hq
    obtain ⟨ht1, _, _, ht4⟩ := edgeCondProb_k1_obs_true_true 1 (a := 2) (by norm_num) u₁
    rw [ht1, ht4]; exact div_lt_div_of_pos_right (by nlinarith) (by positivity)

/-- Boundary ratio table $z_{\epsilon, \delta}$ for a general $a = b, c = 1$ solution $(u, v, w)$.
-/
@[expose] noncomputable def zSymmK2 (a u v w : ℝ) (s σ : Bool) : ℝ :=
  match s, σ with
  | false, false => 1 | false, true => u / a | true, false => v / a | true, true => w

private lemma edgeCondProb_k2_obs_eq (θ : ℝ) {a : ℝ} (ha : a ≠ 0) (u v w : ℝ) (σ₁ σ₂ : Bool)
    {D : ℝ}
    (hD : let f : Bool → Bool → ℝ := fun s σ ↦
        match s, σ with
        | false, false => 1 | false, true => u | true, false => v | true, true => w
      θ * f true σ₁ * f true σ₂ + f false σ₁ * f true σ₂ +
        f true σ₁ * f false σ₂ + θ * f false σ₁ * f false σ₂ = D) :
    let f : Bool → Bool → ℝ := fun s σ ↦
      match s, σ with
      | false, false => 1 | false, true => u | true, false => v | true, true => w
    edgeCondProb θ a a 1 (zSymmK2 a u v w) true true σ₁ σ₂ = (θ * f true σ₁ * f true σ₂) / D ∧
    edgeCondProb θ a a 1 (zSymmK2 a u v w) false true σ₁ σ₂ = (f false σ₁ * f true σ₂) / D ∧
    edgeCondProb θ a a 1 (zSymmK2 a u v w) true false σ₁ σ₂ = (f true σ₁ * f false σ₂) / D ∧
    edgeCondProb θ a a 1 (zSymmK2 a u v w) false false σ₁ σ₂ =
      (θ * f false σ₁ * f false σ₂) / D := by
  dsimp only at hD ⊢
  set f : Bool → Bool → ℝ := fun s σ ↦
    match s, σ with
    | false, false => 1 | false, true => u | true, false => v | true, true => w
  have hf : ∀ s σ, channelLikelihood a a 1 s σ * zSymmK2 a u v w s σ = f s σ := by
    intro s σ; cases s <;> cases σ <;>
      simp only [channelLikelihood_eq, zSymmK2, f, mul_one, one_mul, mul_div_cancel₀ _ ha]
  have hwt : ∀ s₁ s₂, edgeCondWeight θ a a 1 (zSymmK2 a u v w) s₁ s₂ σ₁ σ₂ =
      (if s₁ = s₂ then θ else 1) * f s₁ σ₁ * f s₂ σ₂ := by
    intro s₁ s₂; rw [edgeCondWeight_eq]
    calc (if s₁ = s₂ then θ else 1) * channelLikelihood a a 1 s₁ σ₁ *
          channelLikelihood a a 1 s₂ σ₂ * zSymmK2 a u v w s₁ σ₁ * zSymmK2 a u v w s₂ σ₂
        = (if s₁ = s₂ then θ else 1) *
            (channelLikelihood a a 1 s₁ σ₁ * zSymmK2 a u v w s₁ σ₁) *
            (channelLikelihood a a 1 s₂ σ₂ * zSymmK2 a u v w s₂ σ₂) := by ring
      _ = (if s₁ = s₂ then θ else 1) * f s₁ σ₁ * f s₂ σ₂ := by rw [hf, hf]
  have hnorm : (∑ p : Bool × Bool, edgeCondWeight θ a a 1 (zSymmK2 a u v w) p.1 p.2 σ₁ σ₂) = D := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, hwt, ↓reduceIte, Bool.false_eq_true,
      Bool.true_eq_false, one_mul]
    linarith
  simp_rw [edgeCondProb_eq, hnorm, hwt]
  simp only [↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, one_mul, f]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- Exact edge posterior for $(u, v, w)$ under $a = b \ne 0, c = 1$ at $\sigma = (1, 1)$. -/
theorem edgeCondProb_k2_obs_true_true (θ : ℝ) {a : ℝ} (ha : a ≠ 0) (u v w : ℝ) :
    let D := θ * w ^ 2 + 2 * u * w + θ * u ^ 2
    edgeCondProb θ a a 1 (zSymmK2 a u v w) true true true true = (θ * w ^ 2) / D ∧
    edgeCondProb θ a a 1 (zSymmK2 a u v w) false true true true = (u * w) / D ∧
    edgeCondProb θ a a 1 (zSymmK2 a u v w) true false true true = (u * w) / D ∧
    edgeCondProb θ a a 1 (zSymmK2 a u v w) false false true true = (θ * u ^ 2) / D := by
  have h := edgeCondProb_k2_obs_eq θ ha u v w true true (D := θ * w ^ 2 + 2 * u * w + θ * u ^ 2)
    (by ring)
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact edge posterior for $(u, v, w)$ under $a = b \ne 0, c = 1$ at $\sigma = (-1, -1)$. -/
theorem edgeCondProb_k2_obs_false_false (θ : ℝ) {a : ℝ} (ha : a ≠ 0) (u v w : ℝ) :
    let D := θ * v ^ 2 + 2 * v + θ
    edgeCondProb θ a a 1 (zSymmK2 a u v w) true true false false = (θ * v ^ 2) / D ∧
    edgeCondProb θ a a 1 (zSymmK2 a u v w) false true false false = v / D ∧
    edgeCondProb θ a a 1 (zSymmK2 a u v w) true false false false = v / D ∧
    edgeCondProb θ a a 1 (zSymmK2 a u v w) false false false false = θ / D := by
  have h := edgeCondProb_k2_obs_eq θ ha u v w false false (D := θ * v ^ 2 + 2 * v + θ) (by ring)
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact edge posterior for $(u, v, w)$ under $a = b \ne 0, c = 1$ at $\sigma = (1, -1)$. -/
theorem edgeCondProb_k2_obs_true_false (θ : ℝ) {a : ℝ} (ha : a ≠ 0) (u v w : ℝ) :
    let D := θ * v * w + w + u * v + θ * u
    edgeCondProb θ a a 1 (zSymmK2 a u v w) true true true false = (θ * v * w) / D ∧
    edgeCondProb θ a a 1 (zSymmK2 a u v w) false true true false = (u * v) / D ∧
    edgeCondProb θ a a 1 (zSymmK2 a u v w) true false true false = w / D ∧
    edgeCondProb θ a a 1 (zSymmK2 a u v w) false false true false = (θ * u) / D := by
  have h := edgeCondProb_k2_obs_eq θ ha u v w true false (D := θ * v * w + w + u * v + θ * u)
    (by ring)
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Exact edge posterior for $(u, v, w)$ under $a = b \ne 0, c = 1$ at $\sigma = (-1, 1)$. -/
theorem edgeCondProb_k2_obs_false_true (θ : ℝ) {a : ℝ} (ha : a ≠ 0) (u v w : ℝ) :
    let D := θ * v * w + w + u * v + θ * u
    edgeCondProb θ a a 1 (zSymmK2 a u v w) true true false true = (θ * v * w) / D ∧
    edgeCondProb θ a a 1 (zSymmK2 a u v w) false true false true = w / D ∧
    edgeCondProb θ a a 1 (zSymmK2 a u v w) true false false true = (u * v) / D ∧
    edgeCondProb θ a a 1 (zSymmK2 a u v w) false false false true = (θ * u) / D := by
  have h := edgeCondProb_k2_obs_eq θ ha u v w false true (D := θ * v * w + w + u * v + θ * u)
    (by ring)
  rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

private lemma div_bounds_of_box {x D a b xL xU DL DU : ℝ} (hD : 0 < D)
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hDL : DL ≤ D) (hDU : D ≤ DU) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hlo : a * DU < xL) (hhi : xU < b * DL) : a < x / D ∧ x / D < b :=
  ⟨(lt_div_iff₀ hD).mpr (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hDU ha) (hlo.trans_le hxL)),
   (div_lt_iff₀ hD).mpr (lt_of_lt_of_le (hxU.trans_lt hhi) (mul_le_mul_of_nonneg_left hDL hb))⟩

private lemma edgeCondProb_k2_box_cert {u v w uL uU vL vU wL wU a1 b1 a2 b2 a4 b4 a5 b5 a6 b6 a7 b7
    a8 b8 : ℝ} (huL : 0 < uL) (hvL : 0 < vL) (hwL : 0 < wL)
    (hu₁ : uL ≤ u) (hu₂ : u ≤ uU) (hv₁ : vL ≤ v) (hv₂ : v ≤ vU) (hw₁ : wL ≤ w) (hw₂ : w ≤ wU)
    (hcert : let DL₁ := 1 / 10 * wL ^ 2 + 2 * uL * wL + 1 / 10 * uL ^ 2
      let DU₁ := 1 / 10 * wU ^ 2 + 2 * uU * wU + 1 / 10 * uU ^ 2
      let DL₂ := 1 / 10 * vL * wL + wL + uL * vL + 1 / 10 * uL
      let DU₂ := 1 / 10 * vU * wU + wU + uU * vU + 1 / 10 * uU
      a1 * DU₁ < 1 / 10 * wL ^ 2 ∧ 1 / 10 * wU ^ 2 < b1 * DL₁ ∧
      a2 * DU₁ < uL * wL ∧ uU * wU < b2 * DL₁ ∧
      a4 * DU₁ < 1 / 10 * uL ^ 2 ∧ 1 / 10 * uU ^ 2 < b4 * DL₁ ∧
      a5 * DU₂ < 1 / 10 * vL * wL ∧ 1 / 10 * vU * wU < b5 * DL₂ ∧
      a6 * DU₂ < wL ∧ wU < b6 * DL₂ ∧ a7 * DU₂ < uL * vL ∧ uU * vU < b7 * DL₂ ∧
      a8 * DU₂ < 1 / 10 * uL ∧ 1 / 10 * uU < b8 * DL₂ ∧
      0 ≤ a1 ∧ 0 ≤ b1 ∧ 0 ≤ a2 ∧ 0 ≤ b2 ∧ 0 ≤ a4 ∧ 0 ≤ b4 ∧ 0 ≤ a5 ∧ 0 ≤ b5 ∧
      0 ≤ a6 ∧ 0 ≤ b6 ∧ 0 ≤ a7 ∧ 0 ≤ b7 ∧ 0 ≤ a8 ∧ 0 ≤ b8 ∧ b1 ≤ a2 ∧ b6 ≤ a7) :
    let μ s₁ s₂ σ₁ σ₂ := edgeCondProb (1 / 10) 2 2 1 (zSymmK2 2 u v w) s₁ s₂ σ₁ σ₂
    (a1 < μ true true true true ∧ μ true true true true < b1) ∧
    (a2 < μ false true true true ∧ μ false true true true < b2) ∧
    (a2 < μ true false true true ∧ μ true false true true < b2) ∧
    (a4 < μ false false true true ∧ μ false false true true < b4) ∧
    (a5 < μ true true false true ∧ μ true true false true < b5) ∧
    (a6 < μ false true false true ∧ μ false true false true < b6) ∧
    (a7 < μ true false false true ∧ μ true false false true < b7) ∧
    (a8 < μ false false false true ∧ μ false false false true < b8) ∧
    μ true true true true < μ false true true true ∧
    μ false true false true < μ true false false true := by
  dsimp only at hcert ⊢
  obtain ⟨ht1, ht2, ht3, ht4⟩ := edgeCondProb_k2_obs_true_true (1 / 10) (a := 2) (by norm_num) u v w
  obtain ⟨hf1, hf2, hf3, hf4⟩ :=
    edgeCondProb_k2_obs_false_true (1 / 10) (a := 2) (by norm_num) u v w
  rw [ht1, ht2, ht3, ht4, hf1, hf2, hf3, hf4]
  have hu0 : 0 ≤ u := huL.le.trans hu₁; have hv0 : 0 ≤ v := hvL.le.trans hv₁
  have hw0 : 0 ≤ w := hwL.le.trans hw₁; have huU0 : 0 ≤ uU := hu0.trans hu₂
  have hvU0 : 0 ≤ vU := hv0.trans hv₂; have hwU0 : 0 ≤ wU := hw0.trans hw₂
  have hw2L : wL ^ 2 ≤ w ^ 2 := by gcongr
  have hw2U : w ^ 2 ≤ wU ^ 2 := by gcongr
  have huwL : uL * wL ≤ u * w := by gcongr
  have huwU : u * w ≤ uU * wU := by gcongr
  have hu2L : uL ^ 2 ≤ u ^ 2 := by gcongr
  have hu2U : u ^ 2 ≤ uU ^ 2 := by gcongr
  have hvwL : vL * wL ≤ v * w := by gcongr
  have hvwU : v * w ≤ vU * wU := by gcongr
  have huvL : uL * vL ≤ u * v := by gcongr
  have huvU : u * v ≤ uU * vU := by gcongr
  let D₁ := 1 / 10 * w ^ 2 + 2 * u * w + 1 / 10 * u ^ 2
  let D₂ := 1 / 10 * v * w + w + u * v + 1 / 10 * u
  have hD₁L : 1 / 10 * wL ^ 2 + 2 * uL * wL + 1 / 10 * uL ^ 2 ≤ D₁ := by dsimp [D₁]; linarith
  have hD₁U : D₁ ≤ 1 / 10 * wU ^ 2 + 2 * uU * wU + 1 / 10 * uU ^ 2 := by dsimp [D₁]; linarith
  have hD₂L : 1 / 10 * vL * wL + wL + uL * vL + 1 / 10 * uL ≤ D₂ := by dsimp [D₂]; linarith
  have hD₂U : D₂ ≤ 1 / 10 * vU * wU + wU + uU * vU + 1 / 10 * uU := by dsimp [D₂]; linarith
  have hD₁ : 0 < D₁ := lt_of_lt_of_le (by positivity) hD₁L
  have hD₂ : 0 < D₂ := lt_of_lt_of_le (by positivity) hD₂L
  obtain ⟨h1l, h1u, h2l, h2u, h4l, h4u, h5l, h5u, h6l, h6u, h7l, h7u, h8l, h8u,
    ha1, hb1, ha2, hb2, ha4, hb4, ha5, hb5, ha6, hb6, ha7, hb7, ha8, hb8, ho1, ho2⟩ := hcert
  have h1 := div_bounds_of_box (x := 1 / 10 * w ^ 2) hD₁ (by linarith) (by linarith)
    hD₁L hD₁U ha1 hb1 h1l h1u
  have h2 := div_bounds_of_box hD₁ huwL huwU hD₁L hD₁U ha2 hb2 h2l h2u
  have h6 := div_bounds_of_box hD₂ hw₁ hw₂ hD₂L hD₂U ha6 hb6 h6l h6u
  have h7 := div_bounds_of_box hD₂ huvL huvU hD₂L hD₂U ha7 hb7 h7l h7u
  exact ⟨h1, h2, h2,
    div_bounds_of_box (x := 1 / 10 * u ^ 2) hD₁ (by linarith) (by linarith)
      hD₁L hD₁U ha4 hb4 h4l h4u,
    div_bounds_of_box (x := 1 / 10 * v * w) hD₂ (by linarith) (by linarith)
      hD₂L hD₂U ha5 hb5 h5l h5u, h6, h7,
    div_bounds_of_box (x := 1 / 10 * u) hD₂ (by linarith) (by linarith)
      hD₂L hD₂U ha8 hb8 h8l h8u,
    lt_of_lt_of_le h1.2 (ho1.trans_lt h2.1).le, lt_of_lt_of_le h6.2 (ho2.trans_lt h7.1).le⟩

/-- **Subsection 5.1 ($\mu_3$, `ABC` small-root box at $\theta = 1/10, a = 2$)**: certified
rational bounds refuting the line 682 MAP claim on the true `ABC` root box. -/
theorem edgeCondProb_mu3_abc_box {u v w : ℝ}
    (hu₁ : 47 / 2000 ≤ u) (hu₂ : u ≤ 59 / 2500) (hv₁ : 814 / 625 ≤ v) (hv₂ : v ≤ 521 / 400)
    (hw₁ : 19 / 2000 ≤ w) (hw₂ : w ≤ 6 / 625) :
    let μ s₁ s₂ σ₁ σ₂ := edgeCondProb (1 / 10) 2 2 1 (zSymmK2 2 u v w) s₁ s₂ σ₁ σ₂
    (17 / 1000 < μ true true true true ∧ μ true true true true < 19 / 1000) ∧
    (43 / 100 < μ false true true true ∧ μ false true true true < 45 / 100) ∧
    (43 / 100 < μ true false true true ∧ μ true false true true < 45 / 100) ∧
    (106 / 1000 < μ false false true true ∧ μ false false true true < 110 / 1000) ∧
    (28 / 1000 < μ true true false true ∧ μ true true false true < 29 / 1000) ∧
    (21 / 100 < μ false true false true ∧ μ false true false true < 22 / 100) ∧
    (69 / 100 < μ true false false true ∧ μ true false false true < 71 / 100) ∧
    (53 / 1000 < μ false false false true ∧ μ false false false true < 55 / 1000) ∧
    μ true true true true < μ false true true true ∧
    μ false true false true < μ true false false true :=
  edgeCondProb_k2_box_cert (by norm_num) (by norm_num) (by norm_num)
    hu₁ hu₂ hv₁ hv₂ hw₁ hw₂ (by norm_num)

/-- **Subsection 5.1 ($\mu_3$, `AV`-squared root box at $\theta = 1/10, a = 2$)**: certified
rational bounds likewise refuting the line 682 MAP claim. -/
theorem edgeCondProb_mu3_av_box {u v w : ℝ}
    (hu₁ : 229 / 5000 ≤ u) (hu₂ : u ≤ 459 / 10000) (hv₁ : 17 / 10 ≤ v) (hv₂ : v ≤ 1701 / 1000)
    (hw₁ : 41 / 5000 ≤ w) (hw₂ : w ≤ 83 / 10000) :
    let μ s₁ s₂ σ₁ σ₂ := edgeCondProb (1 / 10) 2 2 1 (zSymmK2 2 u v w) s₁ s₂ σ₁ σ₂
    (6 / 1000 < μ true true true true ∧ μ true true true true < 8 / 1000) ∧
    (38 / 100 < μ false true true true ∧ μ false true true true < 40 / 100) ∧
    (38 / 100 < μ true false true true ∧ μ true false true true < 40 / 100) ∧
    (21 / 100 < μ false false true true ∧ μ false false true true < 22 / 100) ∧
    (15 / 1000 < μ true true false true ∧ μ true true false true < 16 / 1000) ∧
    (88 / 1000 < μ false true false true ∧ μ false true false true < 91 / 1000) ∧
    (84 / 100 < μ true false false true ∧ μ true false false true < 85 / 100) ∧
    (49 / 1000 < μ false false false true ∧ μ false false false true < 50 / 1000) ∧
    μ true true true true < μ false true true true ∧
    μ false true false true < μ true false false true :=
  edgeCondProb_k2_box_cert (by norm_num) (by norm_num) (by norm_num)
    hu₁ hu₂ hv₁ hv₂ hw₁ hw₂ (by norm_num)

/-- **Subsection 5.1 counterexample (Subsection 5.1, line 680)**: at
$(u, v, w) = (0.04, 1.6, 0.432)$ with $\theta = 0.1, a = 2$, $\mu_3((1, 1) \mid (-1, 1)) > 1/10$,
refuting $\approx 0.003$. -/
theorem erratum_sec5_mu3_line680 :
    (1 : ℝ) / 10 <
      edgeCondProb (1 / 10) 2 2 1 (zSymmK2 2 (4 / 100) (16 / 10) (432 / 1000))
        true true false true := by
  rw [(edgeCondProb_k2_obs_false_true (1 / 10) (a := 2) (by norm_num)
    (4 / 100) (16 / 10) (432 / 1000)).1]; norm_num

end SymmetricChannelK1AndK2

end Papers.arxiv_2504_13927
