module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hinata Nishino, Kazumasa Omote, Keita
   Emura, "A Smart Contract-based Non-Transferable Signature Verification System using
   Nominative Signatures", arXiv:2506.17504, https://arxiv.org/abs/2506.17504. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Pairing

/-!
# Asymmetric Pairing Group-Assignment Obstruction and Consistency Check

Formalization of the asymmetric pairing transformation analysis in Section 5 of Nishino, Omote,
and Emura (*"A Smart Contract-based Non-Transferable Signature Verification System using
Nominative Signatures"*, `arXiv:2506.17504`, `main.tex:427-439`).

## Main definitions

* `Papers.arxiv_2506_17504.GroupSide`: the two source groups `G₁` and `G₂` of a Type 3
  asymmetric pairing `e : G₁ × G₂ → G_T`.
* `Papers.arxiv_2506_17504.NaiveHSAssignment` and `NaiveHSConstraints`: typing constraints for
  a naive single-generator assignment of the original Hanaoka–Schuldt elements to `G₁` or `G₂`
  (`main.tex:427-431`).
* `Papers.arxiv_2506_17504.ModifiedHSAssignment` and `ModifiedHSConstraints`: typing
  constraints for the modified scheme duplicating `g ↦ (g₁, g₂)` and `δ₁ ↦ (δ₁, δ₂)`
  (`main.tex:434-439`).

## Main results

* `Papers.arxiv_2506_17504.naive_asymmetric_assignment_impossible`: no assignment of the
  original single-generator Hanaoka–Schuldt elements to `G₁` or `G₂` satisfies the asymmetric
  pairing and group-operation typing constraints under either orientation of `e(g, σ₃)`
  (`main.tex:427-431`).
* `Papers.arxiv_2506_17504.modified_asymmetric_assignment_valid`: the paper's modified group
  assignment (`δ = (δ₁, δ₂, δ₃) ∈ G₁ × G₂²`, `main.tex:434-436`) satisfies every asymmetric
  typing constraint.
* `Papers.arxiv_2506_17504.pair_eq_iff_same_dlog`: over any prime-order `PairingGroupFamily`,
  `e(δ₁, g₂) = e(g₁, δ₂)` holds iff `δ₁` and `δ₂` have the same discrete logarithm with respect
  to `g₁` and `g₂` (`main.tex:438-439`).
-/

public section

namespace Papers.arxiv_2506_17504

open Cslib.Crypto

/-! ### Source Group Assignment Analysis (`main.tex:427-436`) -/

/-- The two distinct source groups `G₁` and `G₂` of a Type 3 asymmetric pairing
`e : G₁ × G₂ → G_T` (`main.tex:427`). -/
inductive GroupSide where
  /-- First source group `G₁` (left input of `e : G₁ × G₂ → G_T`). -/
  | G1
  /-- Second source group `G₂` (right input of `e : G₁ × G₂ → G_T`). -/
  | G2
  deriving DecidableEq, Repr

/-- A naive group assignment for the original Hanaoka–Schuldt nominative signature elements
(`main.tex:429-431`) where each symbol is placed into either `G₁` or `G₂` without duplication. -/
@[ext] structure NaiveHSAssignment where
  /-- Group of the single generator `g`. -/
  g : GroupSide
  /-- Group of `g_S = g^{α_S}`. -/
  gS : GroupSide
  /-- Group of `h_S`. -/
  hS : GroupSide
  /-- Group of `F_S(M_S)`. -/
  fS : GroupSide
  /-- Group of `δ₁ = g^r`. -/
  delta1 : GroupSide
  /-- Group of `δ₂ = h_S^{α_S} F_S(M_S)^r`. -/
  delta2 : GroupSide
  /-- Group of `δ₁' = δ₁ g^{r'}`. -/
  delta1' : GroupSide
  /-- Group of `δ₂' = δ₂ F_S(M_S)^{r'}`. -/
  delta2' : GroupSide
  /-- Group of `h_N`. -/
  hN : GroupSide
  /-- Group of `σ₃ = δ₂' h_N^{α_N} (δ₁')^c`. -/
  sigma3 : GroupSide

/-- Asymmetric pairing and group-multiplication typing constraints for a naive single-generator
Hanaoka–Schuldt assignment (`main.tex:429-431`), allowing either orientation `e(g, σ₃)` or
`e(σ₃, g)` (and either orientation of the other pairings, so long as every pairing takes
opposite source groups). -/
structure NaiveHSConstraints (A : NaiveHSAssignment) : Prop where
  /-- `g_S = g^{α_S}` lies in the same group as `g`. -/
  gS_eq_g : A.gS = A.g
  /-- `δ₁ = g^r` lies in the same group as `g`. -/
  delta1_eq_g : A.delta1 = A.g
  /-- `δ₁' = δ₁ g^{r'}` lies in the same group as `δ₁` and `g`. -/
  delta1'_eq_delta1 : A.delta1' = A.delta1
  /-- `δ₂ = h_S^{α_S} F_S(M_S)^r` combines `h_S` and `F_S(M_S)`. -/
  delta2_eq_hS : A.delta2 = A.hS
  /-- `δ₂ = h_S^{α_S} F_S(M_S)^r` combines `h_S` and `F_S(M_S)`. -/
  delta2_eq_fS : A.delta2 = A.fS
  /-- `δ₂' = δ₂ F_S(M_S)^{r'}` lies in the same group as `δ₂`. -/
  delta2'_eq_delta2 : A.delta2' = A.delta2
  /-- `σ₃ = δ₂' h_N^{α_N} (δ₁')^c` combines `δ₂'`, `h_N`, and `δ₁'`. -/
  sigma3_eq_delta2' : A.sigma3 = A.delta2'
  /-- `σ₃ = δ₂' h_N^{α_N} (δ₁')^c` combines `δ₂'`, `h_N`, and `δ₁'`. -/
  sigma3_eq_hN : A.sigma3 = A.hN
  /-- `σ₃ = δ₂' h_N^{α_N} (δ₁')^c` combines `δ₂'`, `h_N`, and `δ₁'`. -/
  sigma3_eq_delta1' : A.sigma3 = A.delta1'
  /-- Pairing `e(g_S, h_S)` requires opposite source groups. -/
  pair_gS_hS : A.gS ≠ A.hS
  /-- Pairing `e(δ₁, F_S(M_S))` requires opposite source groups. -/
  pair_delta1_fS : A.delta1 ≠ A.fS
  /-- Pairing `e(g, δ₂)` requires opposite source groups. -/
  pair_g_delta2 : A.g ≠ A.delta2
  /-- Pairing `e(g, σ₃)` (or `e(σ₃, g)`) requires opposite source groups. -/
  pair_g_sigma3 : A.g ≠ A.sigma3

/-- **Impossibility of naive asymmetric group assignment** (`main.tex:427-431`): no assignment of
the original Hanaoka–Schuldt elements to `G₁` or `G₂` satisfies the asymmetric pairing and
group-multiplication constraints, regardless of how pairings are oriented. -/
theorem naive_asymmetric_assignment_impossible :
    ¬ ∃ A : NaiveHSAssignment, NaiveHSConstraints A := by
  rintro ⟨A, hA⟩
  have h1 : A.sigma3 = A.g := by
    rw [hA.sigma3_eq_delta1', hA.delta1'_eq_delta1, hA.delta1_eq_g]
  exact hA.pair_g_sigma3 h1.symm

/-- Case 1 of the paper's obstruction (`main.tex:429-430`): fixing `e(g, σ₃)` (`g ∈ G₁`, `σ₃ ∈ G₂`)
and `e(δ₁, F_S) = e(g, δ₂)` forces `δ₁' ∈ G₁`, contradicting `σ₃ = δ₂' h_N^{α_N} (δ₁')^c ∈ G₂`. -/
theorem naive_asymmetric_case1_contradiction (A : NaiveHSAssignment)
    (hg : A.g = .G1) (hσ3 : A.sigma3 = .G2)
    (hδ1 : A.delta1 = A.g) (hδ1' : A.delta1' = A.delta1)
    (hσ3_δ1' : A.sigma3 = A.delta1') : False := by
  have : GroupSide.G2 = GroupSide.G1 := by rw [← hσ3, hσ3_δ1', hδ1', hδ1, hg]
  cases this

/-- Case 2 of the paper's obstruction (`main.tex:430`): reassigning `σ₃ ∈ G₁` while keeping
`g_S ∈ G₁` forces `δ₂ ∈ G₁`, `F_S ∈ G₁`, and `h_S ∈ G₁`, contradicting the asymmetric pairing
`e(g_S, h_S)` (`g_S ∈ G₁`, `h_S ∈ G₂`). -/
theorem naive_asymmetric_case2_contradiction (A : NaiveHSAssignment)
    (hgS : A.gS = .G1) (hσ3 : A.sigma3 = .G1)
    (hσ3_δ2' : A.sigma3 = A.delta2') (hδ2'_δ2 : A.delta2' = A.delta2)
    (hδ2_hS : A.delta2 = A.hS) (hpair : A.gS ≠ A.hS) : False := by
  have hhS : A.hS = .G1 := by rw [← hδ2_hS, ← hδ2'_δ2, ← hσ3_δ2', hσ3]
  exact hpair (hgS.trans hhS.symm)

/-- Group assignment for the modified Hanaoka–Schuldt scheme over asymmetric pairings
(`main.tex:434-436, 447-510`), where `g` is split into `(g₁, g₂) ∈ G₁ × G₂` and `δ` is expanded
to `(δ₁, δ₂, δ₃) ∈ G₁ × G₂ × G₂`. -/
@[ext] structure ModifiedHSAssignment where
  /-- First generator `g₁`. -/
  g1 : GroupSide
  /-- Second generator `g₂`. -/
  g2 : GroupSide
  /-- Signer key `g_S = g₁^{α_S}`. -/
  gS : GroupSide
  /-- Signer key `h_S`. -/
  hS : GroupSide
  /-- Waters hash `F_S(M_S)`. -/
  fS : GroupSide
  /-- Nominee key `g_N = g₁^{α_N}`. -/
  gN : GroupSide
  /-- Nominee key `h_N`. -/
  hN : GroupSide
  /-- Waters hash `F_N(M_N)`. -/
  fN : GroupSide
  /-- Nominee key `x₁ = g₂^{y₁⁻¹}` and `x₂ = g₂^{y₂⁻¹}`. -/
  x : GroupSide
  /-- Signing component `δ₁ = g₁^r`. -/
  delta1 : GroupSide
  /-- Duplicated signing component `δ₂ = g₂^r`. -/
  delta2 : GroupSide
  /-- Signing component `δ₃ = h_S^{α_S} F_S(M_S)^r`. -/
  delta3 : GroupSide
  /-- Re-randomized `δ₁' = δ₁ g₁^{r'}`. -/
  delta1' : GroupSide
  /-- Re-randomized `δ₂' = δ₂ g₂^{r'}`. -/
  delta2' : GroupSide
  /-- Re-randomized `δ₃' = δ₃ F_S(M_S)^{r'}`. -/
  delta3' : GroupSide
  /-- Nominative signature components `σ₁, σ₂`. -/
  sigma12 : GroupSide
  /-- Nominative signature component `σ₃`. -/
  sigma3 : GroupSide
  /-- Verification token components `tk₁, tk₂`. -/
  tk12 : GroupSide

/-- All asymmetric pairing (`G₁ × G₂ → G_T`) and group-operation typing constraints for the
modified Hanaoka–Schuldt scheme (`main.tex:434-510`). -/
structure ModifiedHSConstraints (A : ModifiedHSAssignment) : Prop where
  /-- Generators live in `G₁` and `G₂`. -/
  generators : A.g1 = .G1 ∧ A.g2 = .G2
  /-- `g_S = g₁^{α_S}`, `g_N = g₁^{α_N}`, `δ₁ = g₁^r`, `δ₁' = δ₁ g₁^{r'}`. -/
  g1_ops : A.gS = A.g1 ∧ A.gN = A.g1 ∧ A.delta1 = A.g1 ∧ A.delta1' = A.delta1 ∧
    A.sigma12 = A.delta1' ∧ A.tk12 = A.sigma12
  /-- `δ₂ = g₂^r`, `δ₂' = δ₂ g₂^{r'}`, `x_i = g₂^{y_i⁻¹}`. -/
  g2_ops : A.delta2 = A.g2 ∧ A.delta2' = A.delta2 ∧ A.x = A.g2
  /-- `δ₃ = h_S^{α_S} F_S^r`, `δ₃' = δ₃ F_S^{r'}`, `σ₃ = δ₃' h_N^{α_N} (δ₂')^c`. -/
  sigma3_ops : A.delta3 = A.hS ∧ A.delta3 = A.fS ∧ A.delta3' = A.delta3 ∧
    A.sigma3 = A.delta3' ∧ A.sigma3 = A.hN ∧ A.sigma3 = A.delta2' ∧ A.fN = A.fS
  /-- Every pairing `e(u, v)` in `Receive`, `Convert`, and `TkVerify` has `u ∈ G₁` and `v ∈ G₂`. -/
  pairings :
    (A.gS = .G1 ∧ A.hS = .G2) ∧
    (A.delta1 = .G1 ∧ A.fS = .G2) ∧
    (A.g1 = .G1 ∧ A.delta3 = .G2) ∧
    (A.delta1 = .G1 ∧ A.g2 = .G2) ∧
    (A.g1 = .G1 ∧ A.delta2 = .G2) ∧
    (A.g1 = .G1 ∧ A.sigma3 = .G2) ∧
    (A.gN = .G1 ∧ A.hN = .G2) ∧
    (A.sigma12 = .G1 ∧ A.g2 = .G2) ∧
    (A.tk12 = .G1 ∧ A.x = .G2) ∧
    (A.tk12 = .G1 ∧ A.fS = .G2) ∧
    (A.tk12 = .G1 ∧ A.fN = .G2)

/-- The concrete group assignment of Section 5 (`main.tex:434-436, 447-510`). -/
@[expose] def paperModifiedAssignment : ModifiedHSAssignment where
  g1 := .G1
  g2 := .G2
  gS := .G1
  hS := .G2
  fS := .G2
  gN := .G1
  hN := .G2
  fN := .G2
  x := .G2
  delta1 := .G1
  delta2 := .G2
  delta3 := .G2
  delta1' := .G1
  delta2' := .G2
  delta3' := .G2
  sigma12 := .G1
  sigma3 := .G2
  tk12 := .G1

/-- **Feasibility of the modified asymmetric group assignment** (`main.tex:434-436`): duplicating
`δ₁` across `G₁ × G₂` satisfies every asymmetric pairing and group-operation constraint. -/
theorem modified_asymmetric_assignment_valid :
    ModifiedHSConstraints paperModifiedAssignment := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  simp [paperModifiedAssignment]

/-! ### Equal Discrete-Logarithm Pairing Check (`main.tex:438-439`) -/

/-- **Equal discrete-logarithm check via asymmetric pairing** (`main.tex:438-439`): over any
prime-order pairing group family `P` with parameters `d`, the check `e(δ₁, g₂) = e(g₁, δ₂)`
holds if and only if `log_{g₁} δ₁ = log_{g₂} δ₂`, i.e., there exists a common scalar
`r : ZMod (P.G₀.order d)` with `δ₁ = r • g₁` and `δ₂ = r • g₂`. -/
theorem pair_eq_iff_same_dlog (P : PairingGroupFamily) (d : P.G₀.Desc)
    (δ₁ : P.G₀.Carrier d) (δ₂ : P.G₁.Carrier d) :
    P.pair d δ₁ (P.G₁.generator d) = P.pair d (P.G₀.generator d) δ₂ ↔
      ∃ r : ZMod (P.G₀.order d), δ₁ = r • P.G₀.generator d ∧ δ₂ = r • P.G₁.generator d := by
  constructor
  · intro hpair
    obtain ⟨r₁, rfl⟩ := P.G₀.smul_generator_surjective d δ₁
    have hsurj₁ : Function.Surjective (fun r : ZMod (P.G₀.order d) => r • P.G₁.generator d) :=
      P.G₁.toFamily.smul_generator_surjective d
    obtain ⟨r₂, rfl⟩ := hsurj₁ δ₂
    have h1 : P.pair d (r₁ • P.G₀.generator d) (P.G₁.generator d) = r₁ • P.GT.generator d := by
      simpa only [one_smul, mul_one] using P.pair_smul_generator_smul_generator (d := d) r₁ 1
    have h2 : P.pair d (P.G₀.generator d) (r₂ • P.G₁.generator d) = r₂ • P.GT.generator d := by
      simpa only [one_smul, one_mul] using P.pair_smul_generator_smul_generator (d := d) 1 r₂
    have heq : r₁ • P.GT.generator d = r₂ • P.GT.generator d := by
      rw [← h1, ← h2]
      exact hpair
    have hr : r₁ = r₂ := P.GT.toFamily.smul_generator_injective d heq
    exact ⟨r₁, rfl, hr ▸ rfl⟩
  · rintro ⟨r, rfl, rfl⟩
    have h1 : P.pair d (r • P.G₀.generator d) (P.G₁.generator d) = r • P.GT.generator d := by
      simpa only [one_smul, mul_one] using P.pair_smul_generator_smul_generator (d := d) r 1
    have h2 : P.pair d (P.G₀.generator d) (r • P.G₁.generator d) = r • P.GT.generator d := by
      simpa only [one_smul, one_mul] using P.pair_smul_generator_smul_generator (d := d) 1 r
    rw [h1, h2]

/-- Non-degeneracy cancellation in the first argument: `e(u, g₂) = e(u', g₂) ↔ u = u'`. -/
theorem pair_right_generator_injective (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Function.Injective (fun u : P.G₀.Carrier d => P.pair d u (P.G₁.generator d)) := by
  intro u u' h
  obtain ⟨α, rfl⟩ := P.G₀.smul_generator_surjective d u
  obtain ⟨β, rfl⟩ := P.G₀.smul_generator_surjective d u'
  have hα : P.pair d (α • P.G₀.generator d) (P.G₁.generator d) = α • P.GT.generator d := by
    simpa only [one_smul, mul_one] using P.pair_smul_generator_smul_generator (d := d) α 1
  have hβ : P.pair d (β • P.G₀.generator d) (P.G₁.generator d) = β • P.GT.generator d := by
    simpa only [one_smul, mul_one] using P.pair_smul_generator_smul_generator (d := d) β 1
  have heq : α • P.GT.generator d = β • P.GT.generator d := by
    rw [← hα, ← hβ]
    exact h
  rw [P.GT.toFamily.smul_generator_injective d heq]

/-- Non-degeneracy cancellation in the second argument: `e(g₁, v) = e(g₁, v') ↔ v = v'`. -/
theorem pair_left_generator_injective (P : PairingGroupFamily) (d : P.G₀.Desc) :
    Function.Injective (fun v : P.G₁.Carrier d => P.pair d (P.G₀.generator d) v) := by
  intro v v' h
  have hsurj₁ : Function.Surjective (fun r : ZMod (P.G₀.order d) => r • P.G₁.generator d) :=
    P.G₁.toFamily.smul_generator_surjective d
  obtain ⟨α, rfl⟩ := hsurj₁ v
  obtain ⟨β, rfl⟩ := hsurj₁ v'
  have hα : P.pair d (P.G₀.generator d) (α • P.G₁.generator d) = α • P.GT.generator d := by
    simpa only [one_smul, one_mul] using P.pair_smul_generator_smul_generator (d := d) 1 α
  have hβ : P.pair d (P.G₀.generator d) (β • P.G₁.generator d) = β • P.GT.generator d := by
    simpa only [one_smul, one_mul] using P.pair_smul_generator_smul_generator (d := d) 1 β
  have heq : α • P.GT.generator d = β • P.GT.generator d := by
    rw [← hα, ← hβ]
    exact h
  rw [P.GT.toFamily.smul_generator_injective d heq]

end Papers.arxiv_2506_17504
