module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erika Andersson, Akshay Bansal, James T.
   Peat, Jamie Sikora, Jiawei Wu, "Quantum protocols for Rabin oblivious transfer",
   arXiv:2507.04015, https://arxiv.org/abs/2507.04015. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_04015.ProtocolRedCF
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Balanced Composition of Two Quantum ROT Protocols via Weak Coin Flipping

Constructs the composed quantum Rabin oblivious transfer protocol `composeBalanceROT W P₁ P₂`
used in the proof of Lemma 1.2 (`lemma:balancing`, `main.tex:235-265`): Alice and Bob first run a
`z`-unbalanced coin-flipping protocol `W`, coherently dilate their outcomes `c_A, c_B : Option Bool`
via `povmDilationUnitary`, and then execute right-aligned copies of `P₁` (on `HEADS` = `some false`)
and `P₂` (on `TAILS` = `some true`), falling back to uniform independent outputs on abort (`none`).
To prevent a dishonest Bob from pre-tampering with `P₁.M` or `P₂.M` during `W`, honest Alice holds
clean copies of `P₁.initM` and `P₂.initM` and swaps them into the message register at the start of
each subprotocol.

## Main definitions

* `BalA`, `BalM`, `BalB`: register structures for `composeBalanceROT W P₁ P₂`.
* `composeBalanceROT`: composed ROT protocol selecting `P₁` on `HEADS` and `P₂` on `TAILS`.

## Main results

* `composeBalanceROT_complete`: `IsCFComplete z W → IsROTComplete P₁ → IsROTComplete P₂ →`
  `IsROTComplete (composeBalanceROT W P₁ P₂)`.
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Controlled Embeddings, Swap Unitary, State Preparation, and Round Splitting -/

/-- Controlled embedding of a unitary `U` on `β` into `α ≃ β × γ`: acts as `U` on `β` when
`p c` holds for `c : γ`, and as the identity otherwise. -/
noncomputable def ctrlEmbed {α β γ : Type}
    (e : α ≃ β × γ) (p : γ → Prop) [DecidablePred p] (U : Matrix β β ℂ) : Matrix α α ℂ :=
  let _ := Classical.decEq β
  let _ := Classical.decEq γ
  Matrix.of fun x y =>
    if (e x).2 = (e y).2 then
      if p (e x).2 then U (e x).1 (e y).1
      else if (e x).1 = (e y).1 then 1 else 0
    else 0

theorem ctrlEmbed_mem_unitaryGroup {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (e : α ≃ β × γ) (p : γ → Prop) [DecidablePred p]
    {U : Matrix β β ℂ} (hU : U ∈ unitaryGroup β ℂ) :
    ctrlEmbed e p U ∈ unitaryGroup α ℂ := by
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  let _ := Classical.decEq β
  let _ := Classical.decEq γ
  by_cases hβ : Nonempty β
  · obtain ⟨b₀⟩ := hβ
    have : Finite (β × γ) := Finite.of_equiv α e
    have : Finite γ := Finite.of_injective (fun c => (b₀, c)) (fun _ _ h => (Prod.mk.inj h).2)
    have : Fintype γ := Fintype.ofFinite γ
    rw [Matrix.mem_unitaryGroup_iff']
    ext x y
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      ctrlEmbed, Matrix.of_apply, Matrix.one_apply]
    rw [← e.symm.sum_comp]
    simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply]
    have hinner : ∀ b' : β,
        (∑ c' : γ,
          star (if c' = (e x).2 then if p c' then U b' (e x).1 else if b' = (e x).1 then 1 else 0
            else 0) *
          (if c' = (e y).2 then if p c' then U b' (e y).1 else if b' = (e y).1 then 1 else 0
            else 0)) =
        if (e x).2 = (e y).2 then
          if p (e x).2 then star (U b' (e x).1) * U b' (e y).1
          else if b' = (e x).1 ∧ b' = (e y).1 then 1 else 0
        else 0 := by
      intro b'
      rw [Finset.sum_eq_single (e x).2]
      · by_cases hc : (e x).2 = (e y).2
        · rw [hc]; simp only [ite_true]
          by_cases hp : p (e y).2
          · simp [hp]
          · simp only [hp, ite_false]
            by_cases h1 : b' = (e x).1 <;> by_cases h2 : b' = (e y).1 <;> simp [h1, h2]
        · simp [hc]
      · intro c' _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner]
    by_cases hc : (e x).2 = (e y).2
    · simp only [hc, ↓reduceIte]
      by_cases hp : p (e y).2
      · simp only [hp, ↓reduceIte]
        have hmul := congrFun (congrFun hU' (e x).1) (e y).1
        simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hmul
        rw [hmul]
        by_cases hb : (e x).1 = (e y).1
        · have hxy : x = y := e.injective (Prod.ext hb hc)
          simp [hxy]
        · have hxy : x ≠ y := fun h => hb (by rw [h])
          simp [hb, hxy]
      · simp only [hp, ↓reduceIte]
        rw [Finset.sum_eq_single (e x).1]
        · by_cases hb : (e x).1 = (e y).1
          · have hxy : x = y := e.injective (Prod.ext hb hc)
            simp [hxy]
          · have hxy : x ≠ y := fun h => hb (by rw [h])
            simp [hb, hxy]
        · intro b' _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
    · have hxy : x ≠ y := fun h => hc (by rw [h])
      simp [hc, hxy]
  · rw [Matrix.mem_unitaryGroup_iff']
    ext x y
    exact absurd ⟨(e x).1⟩ hβ

theorem applyMat_liftA_ctrlEmbed {A M B β γ : Type}
    [Fintype A] [Fintype M] [Fintype B] [DecidableEq B] [Fintype β]
    (e : (A × M) ≃ β × γ) (p : γ → Prop) [DecidablePred p]
    (U : Matrix β β ℂ) (ψ : EuclideanSpace ℂ (A × (M × B))) (a : A) (m : M) (b : B) :
    (applyMat (liftA (ctrlEmbed e p U)) ψ).ofLp (a, m, b) =
      if p (e (a, m)).2 then
        ∑ x' : β, U (e (a, m)).1 x' *
          ψ.ofLp ((e.symm (x', (e (a, m)).2)).1, (e.symm (x', (e (a, m)).2)).2, b)
      else ψ.ofLp (a, m, b) := by
  let _ := Classical.decEq β
  let _ := Classical.decEq γ
  have : Finite (β × γ) := Finite.of_equiv (A × M) e
  have : Finite γ :=
    Finite.of_injective (fun c => ((e (a, m)).1, c)) (fun _ _ h => (Prod.mk.inj h).2)
  have : Fintype γ := Fintype.ofFinite γ
  rw [applyMat_liftA_apply, ← Fintype.sum_prod_type', ← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type, ctrlEmbed, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  have hinner : ∀ x' : β,
      (∑ c' : γ,
        (if (e (a, m)).2 = c' then
          if p (e (a, m)).2 then U (e (a, m)).1 x'
          else if (e (a, m)).1 = x' then 1 else 0
        else 0) * ψ.ofLp ((e.symm (x', c')).1, (e.symm (x', c')).2, b)) =
      (if p (e (a, m)).2 then U (e (a, m)).1 x'
       else if (e (a, m)).1 = x' then 1 else 0) *
        ψ.ofLp ((e.symm (x', (e (a, m)).2)).1, (e.symm (x', (e (a, m)).2)).2, b) := by
    intro x'
    rw [Finset.sum_eq_single (e (a, m)).2]
    · simp
    · intro c' _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hinner]
  by_cases hp : p (e (a, m)).2
  · simp only [hp, ↓reduceIte]
  · simp only [hp, ↓reduceIte]
    rw [Finset.sum_eq_single (e (a, m)).1]
    · simp only [↓reduceIte, one_mul, Prod.mk.eta, Equiv.symm_apply_apply]
    · intro x' _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm

theorem applyMat_liftB_ctrlEmbed {A M B β γ : Type}
    [Fintype A] [DecidableEq A] [Fintype M] [Fintype B] [Fintype β]
    (e : (M × B) ≃ β × γ) (p : γ → Prop) [DecidablePred p]
    (U : Matrix β β ℂ) (ψ : EuclideanSpace ℂ (A × (M × B))) (a : A) (m : M) (b : B) :
    (applyMat (liftB (ctrlEmbed e p U)) ψ).ofLp (a, m, b) =
      if p (e (m, b)).2 then
        ∑ x' : β, U (e (m, b)).1 x' *
          ψ.ofLp (a, (e.symm (x', (e (m, b)).2)).1, (e.symm (x', (e (m, b)).2)).2)
      else ψ.ofLp (a, m, b) := by
  let _ := Classical.decEq β
  let _ := Classical.decEq γ
  have : Finite (β × γ) := Finite.of_equiv (M × B) e
  have : Finite γ :=
    Finite.of_injective (fun c => ((e (m, b)).1, c)) (fun _ _ h => (Prod.mk.inj h).2)
  have : Fintype γ := Fintype.ofFinite γ
  rw [applyMat_liftB_apply, ← Fintype.sum_prod_type', ← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type, ctrlEmbed, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]
  have hinner : ∀ x' : β,
      (∑ c' : γ,
        (if (e (m, b)).2 = c' then
          if p (e (m, b)).2 then U (e (m, b)).1 x'
          else if (e (m, b)).1 = x' then 1 else 0
        else 0) * ψ.ofLp (a, (e.symm (x', c')).1, (e.symm (x', c')).2)) =
      (if p (e (m, b)).2 then U (e (m, b)).1 x'
       else if (e (m, b)).1 = x' then 1 else 0) *
        ψ.ofLp (a, (e.symm (x', (e (m, b)).2)).1, (e.symm (x', (e (m, b)).2)).2) := by
    intro x'
    rw [Finset.sum_eq_single (e (m, b)).2]
    · simp
    · intro c' _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hinner]
  by_cases hp : p (e (m, b)).2
  · simp only [hp, ↓reduceIte]
  · simp only [hp, ↓reduceIte]
    rw [Finset.sum_eq_single (e (m, b)).1]
    · simp only [↓reduceIte, one_mul, Prod.mk.eta, Equiv.symm_apply_apply]
    · intro x' _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Swap unitary on `ι × ι` exchanging the two factors. -/
@[expose] noncomputable def swapUnitary (ι : Type) [DecidableEq ι] : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.of fun x y => if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0

theorem swapUnitary_apply {ι : Type} [DecidableEq ι] (x y : ι × ι) :
    swapUnitary ι x y = if x.1 = y.2 ∧ x.2 = y.1 then 1 else 0 := rfl

theorem swapUnitary_mem_unitaryGroup (ι : Type) [Fintype ι] [DecidableEq ι] :
    swapUnitary ι ∈ unitaryGroup (ι × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
    swapUnitary, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x₂]
  · rw [Finset.sum_eq_single x₁]
    · by_cases h1 : x₁ = y₁ <;> by_cases h2 : x₂ = y₂ <;> simp [h1, h2]
    · intro z₂ _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro z₁ _ hne
    exact Finset.sum_eq_zero fun z₂ _ => by simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- For any two unit vectors `u, v : EuclideanSpace ℂ ι`, there exists a unitary matrix `U`
mapping `u` to `v`. -/
theorem exists_unitary_map_vec {ι : Type} [Fintype ι] [DecidableEq ι]
    {u v : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    ∃ U ∈ unitaryGroup ι ℂ, applyMat U u = v := by
  have hne : Nonempty ι := by
    by_contra h
    have : IsEmpty ι := not_nonempty_iff.mp h
    have : ‖u‖ = 0 := by rw [show u = 0 from Subsingleton.elim _ _]; simp
    linarith
  obtain ⟨i₀⟩ := hne
  let s : Set ι := {i₀}
  have hu_ortho : Orthonormal ℂ (s.domRestrict (fun _ : ι => u)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hab : (⟨a, ha⟩ : s) = ⟨b, hb⟩ := Subtype.ext (ha.trans hb.symm)
    simp [hab, Set.domRestrict_apply, inner_self_eq_norm_sq_to_K, hu]
  have hv_ortho : Orthonormal ℂ (s.domRestrict (fun _ : ι => v)) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    have hab : (⟨a, ha⟩ : s) = ⟨b, hb⟩ := Subtype.ext (ha.trans hb.symm)
    simp [hab, Set.domRestrict_apply, inner_self_eq_norm_sq_to_K, hv]
  have hcard : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
  obtain ⟨b₁, hb₁⟩ := hu_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  obtain ⟨b₂, hb₂⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hcard
  let B₁ : Matrix ι ι ℂ := Matrix.of fun row col => (b₁ col).ofLp row
  let B₂ : Matrix ι ι ℂ := Matrix.of fun row col => (b₂ col).ofLp row
  have hB₁_u : B₁ ∈ unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext p q
    simp only [B₁, Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    have hin := (orthonormal_iff_ite.mp b₁.orthonormal) p q
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hin
    have hflip : (∑ x : ι, star ((b₁ p).ofLp x) * (b₁ q).ofLp x) =
        ∑ x : ι, (b₁ q).ofLp x * star ((b₁ p).ofLp x) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hflip]
    simpa [Pi.star_apply] using hin
  have hB₂_u : B₂ ∈ unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext p q
    simp only [B₂, Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply]
    have hin := (orthonormal_iff_ite.mp b₂.orthonormal) p q
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hin
    have hflip : (∑ x : ι, star ((b₂ p).ofLp x) * (b₂ q).ofLp x) =
        ∑ x : ι, (b₂ q).ofLp x * star ((b₂ p).ofLp x) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hflip]
    simpa [Pi.star_apply] using hin
  refine ⟨B₂ * B₁ᴴ, Submonoid.mul_mem _ hB₂_u (Unitary.star_mem hB₁_u), ?_⟩
  ext row
  have h1 : B₁ᴴ *ᵥ u.ofLp = Pi.single i₀ 1 := by
    ext k
    simp only [mulVec, dotProduct, B₁, conjTranspose_apply, Matrix.of_apply, Pi.single_apply]
    have hin := (orthonormal_iff_ite.mp b₁.orthonormal) k i₀
    rw [hb₁ i₀ rfl, EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hin
    have hflip : (∑ x : ι, star ((b₁ k).ofLp x) * u.ofLp x) =
        ∑ x : ι, u.ofLp x * star ((b₁ k).ofLp x) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hflip]
    simpa [Pi.star_apply, eq_comm] using hin
  change ((B₂ * B₁ᴴ) *ᵥ u.ofLp) row = v.ofLp row
  rw [← Matrix.mulVec_mulVec, h1]
  simp only [mulVec, dotProduct, B₂, Matrix.of_apply, Pi.single_apply]
  rw [Finset.sum_eq_single i₀]
  · simp [hb₂ i₀ rfl]
  · intro k _ hne; simp [hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Splitting `runRounds (r₁ + r₂)` into the first `r₁` rounds followed by the remaining `r₂`
rounds. -/
theorem runRounds_add {A M B : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [Fintype B] [DecidableEq B] (r₁ r₂ : ℕ)
    (uA : Fin (r₁ + r₂) → Matrix (A × M) (A × M) ℂ)
    (uB : Fin (r₁ + r₂) → Matrix (M × B) (M × B) ℂ)
    (ψ : EuclideanSpace ℂ (A × (M × B))) :
    runRounds (r₁ + r₂) uA uB ψ =
      runRounds r₂
        (fun i => uA ⟨r₁ + i.1, by omega⟩)
        (fun i => uB ⟨r₁ + i.1, by omega⟩)
        (runRounds r₁
          (fun i => uA ⟨i.1, by omega⟩)
          (fun i => uB ⟨i.1, by omega⟩) ψ) := by
  induction r₂ with
  | zero =>
    rw [runRounds_cast (Nat.add_zero r₁), runRounds_zero]
    rfl
  | succ r₂ ih =>
    rw [runRounds_cast (Nat.add_assoc r₁ r₂ 1).symm, runRounds_succ, ih]
    rw [runRounds_succ]
    congr 1

/-! ### Register Structures for `composeBalanceROT` -/

/-- Alice's private register in `composeBalanceROT W P₁ P₂`. -/
@[ext] structure BalA (W : CFProtocol) (P₁ P₂ : ROTProtocol) where
  /-- Coin-flipping register `W.A`. -/
  wA : W.A
  /-- Dilated coin-flipping outcome register `c_A : Option Bool`. -/
  cA : Option Bool
  /-- Subprotocol `P₁` Alice register. -/
  a1 : P₁.A
  /-- Subprotocol `P₂` Alice register. -/
  a2 : P₂.A
  /-- Clean initial message copy for `P₁.M`. -/
  m1A : P₁.M
  /-- Clean initial message copy for `P₂.M`. -/
  m2A : P₂.M

/-- Shared message register in `composeBalanceROT W P₁ P₂`. -/
@[ext] structure BalM (W : CFProtocol) (P₁ P₂ : ROTProtocol) where
  /-- Coin-flipping message register `W.M`. -/
  wM : W.M
  /-- Subprotocol `P₁` message register `P₁.M`. -/
  m1 : P₁.M
  /-- Subprotocol `P₂` message register `P₂.M`. -/
  m2 : P₂.M

/-- Bob's private register in `composeBalanceROT W P₁ P₂`. -/
@[ext] structure BalB (W : CFProtocol) (P₁ P₂ : ROTProtocol) where
  /-- Coin-flipping register `W.B`. -/
  wB : W.B
  /-- Dilated coin-flipping outcome register `c_B : Option Bool`. -/
  cB : Option Bool
  /-- Subprotocol `P₁` Bob register. -/
  b1 : P₁.B
  /-- Subprotocol `P₂` Bob register. -/
  b2 : P₂.B

/-- Equivalence unfolding `BalA W P₁ P₂` into nested products. -/
@[expose] def balAEquiv (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    BalA W P₁ P₂ ≃ (W.A × Option Bool) × ((P₁.A × P₂.A) × (P₁.M × P₂.M)) where
  toFun p := ((p.wA, p.cA), ((p.a1, p.a2), (p.m1A, p.m2A)))
  invFun q := ⟨q.1.1, q.1.2, q.2.1.1, q.2.1.2, q.2.2.1, q.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence unfolding `BalM W P₁ P₂` into nested products. -/
@[expose] def balMEquiv (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    BalM W P₁ P₂ ≃ W.M × (P₁.M × P₂.M) where
  toFun p := (p.wM, (p.m1, p.m2))
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence unfolding `BalB W P₁ P₂` into nested products. -/
@[expose] def balBEquiv (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    BalB W P₁ P₂ ≃ (W.B × Option Bool) × (P₁.B × P₂.B) where
  toFun p := ((p.wB, p.cB), (p.b1, p.b2))
  invFun q := ⟨q.1.1, q.1.2, q.2.1, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeBalA (W : CFProtocol) (P₁ P₂ : ROTProtocol) : Fintype (BalA W P₁ P₂) :=
  Fintype.ofEquiv _ (balAEquiv W P₁ P₂).symm

instance instDecEqBalA (W : CFProtocol) (P₁ P₂ : ROTProtocol) : DecidableEq (BalA W P₁ P₂) :=
  (balAEquiv W P₁ P₂).decidableEq

instance instFintypeBalM (W : CFProtocol) (P₁ P₂ : ROTProtocol) : Fintype (BalM W P₁ P₂) :=
  Fintype.ofEquiv _ (balMEquiv W P₁ P₂).symm

instance instDecEqBalM (W : CFProtocol) (P₁ P₂ : ROTProtocol) : DecidableEq (BalM W P₁ P₂) :=
  (balMEquiv W P₁ P₂).decidableEq

instance instFintypeBalB (W : CFProtocol) (P₁ P₂ : ROTProtocol) : Fintype (BalB W P₁ P₂) :=
  Fintype.ofEquiv _ (balBEquiv W P₁ P₂).symm

instance instDecEqBalB (W : CFProtocol) (P₁ P₂ : ROTProtocol) : DecidableEq (BalB W P₁ P₂) :=
  (balBEquiv W P₁ P₂).decidableEq

theorem sum_balA {W : CFProtocol} {P₁ P₂ : ROTProtocol} {α : Type*} [AddCommMonoid α]
    (f : BalA W P₁ P₂ → α) :
    (∑ p : BalA W P₁ P₂, f p) =
      ∑ wa : W.A, ∑ ca : Option Bool, ∑ a₁ : P₁.A, ∑ a₂ : P₂.A, ∑ m1A : P₁.M, ∑ m2A : P₂.M,
        f ⟨wa, ca, a₁, a₂, m1A, m2A⟩ := by
  rw [← (balAEquiv W P₁ P₂).symm.sum_comp (fun p => f p)]
  simp only [Fintype.sum_prod_type, balAEquiv, Equiv.coe_fn_symm_mk]

theorem sum_balM {W : CFProtocol} {P₁ P₂ : ROTProtocol} {α : Type*} [AddCommMonoid α]
    (f : BalM W P₁ P₂ → α) :
    (∑ p : BalM W P₁ P₂, f p) =
      ∑ wm : W.M, ∑ m₁ : P₁.M, ∑ m₂ : P₂.M, f ⟨wm, m₁, m₂⟩ := by
  rw [← (balMEquiv W P₁ P₂).symm.sum_comp (fun p => f p)]
  simp only [Fintype.sum_prod_type, balMEquiv, Equiv.coe_fn_symm_mk]

theorem sum_balB {W : CFProtocol} {P₁ P₂ : ROTProtocol} {α : Type*} [AddCommMonoid α]
    (f : BalB W P₁ P₂ → α) :
    (∑ p : BalB W P₁ P₂, f p) =
      ∑ wb : W.B, ∑ cb : Option Bool, ∑ b₁ : P₁.B, ∑ b₂ : P₂.B, f ⟨wb, cb, b₁, b₂⟩ := by
  rw [← (balBEquiv W P₁ P₂).symm.sum_comp (fun p => f p)]
  simp only [Fintype.sum_prod_type, balBEquiv, Equiv.coe_fn_symm_mk]

/-! ### Initial States, Round Unitaries, and Final POVMs -/

/-- Alice's initial state in `composeBalanceROT W P₁ P₂`. -/
@[expose] noncomputable def balInitA (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    EuclideanSpace ℂ (BalA W P₁ P₂) :=
  WithLp.toLp 2 fun p =>
    W.initA.ofLp p.wA * (basisKet (none : Option Bool)).ofLp p.cA *
      P₁.initA.ofLp p.a1 * P₂.initA.ofLp p.a2 * P₁.initM.ofLp p.m1A * P₂.initM.ofLp p.m2A

theorem balInitA_apply (W : CFProtocol) (P₁ P₂ : ROTProtocol) (p : BalA W P₁ P₂) :
    (balInitA W P₁ P₂).ofLp p =
      W.initA.ofLp p.wA * (basisKet (none : Option Bool)).ofLp p.cA *
        P₁.initA.ofLp p.a1 * P₂.initA.ofLp p.a2 * P₁.initM.ofLp p.m1A * P₂.initM.ofLp p.m2A := rfl

/-- Initial message-register state in `composeBalanceROT W P₁ P₂`. -/
@[expose] noncomputable def balInitM (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    EuclideanSpace ℂ (BalM W P₁ P₂) :=
  WithLp.toLp 2 fun p => W.initM.ofLp p.wM * P₁.initM.ofLp p.m1 * P₂.initM.ofLp p.m2

theorem balInitM_apply (W : CFProtocol) (P₁ P₂ : ROTProtocol) (p : BalM W P₁ P₂) :
    (balInitM W P₁ P₂).ofLp p = W.initM.ofLp p.wM * P₁.initM.ofLp p.m1 * P₂.initM.ofLp p.m2 := rfl

/-- Bob's initial state in `composeBalanceROT W P₁ P₂`. -/
@[expose] noncomputable def balInitB (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    EuclideanSpace ℂ (BalB W P₁ P₂) :=
  WithLp.toLp 2 fun p =>
    W.initB.ofLp p.wB * (basisKet (none : Option Bool)).ofLp p.cB *
      P₁.initB.ofLp p.b1 * P₂.initB.ofLp p.b2

theorem balInitB_apply (W : CFProtocol) (P₁ P₂ : ROTProtocol) (p : BalB W P₁ P₂) :
    (balInitB W P₁ P₂).ofLp p =
      W.initB.ofLp p.wB * (basisKet (none : Option Bool)).ofLp p.cB *
        P₁.initB.ofLp p.b1 * P₂.initB.ofLp p.b2 := rfl

theorem balInitA_norm (W : CFProtocol) (P₁ P₂ : ROTProtocol) : ‖balInitA W P₁ P₂‖ = 1 := by
  have hsq : ‖balInitA W P₁ P₂‖ ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq W.initA
    have h2 := EuclideanSpace.norm_sq_eq (basisKet (none : Option Bool))
    have h3 := EuclideanSpace.norm_sq_eq P₁.initA
    have h4 := EuclideanSpace.norm_sq_eq P₂.initA
    have h5 := EuclideanSpace.norm_sq_eq P₁.initM
    have h6 := EuclideanSpace.norm_sq_eq P₂.initM
    rw [W.initA_norm, one_pow] at h1
    rw [norm_basisKet, one_pow] at h2
    rw [P₁.initA_norm, one_pow] at h3
    rw [P₂.initA_norm, one_pow] at h4
    rw [P₁.initM_norm, one_pow] at h5
    rw [P₂.initM_norm, one_pow] at h6
    rw [EuclideanSpace.norm_sq_eq, sum_balA]
    simp only [balInitA, norm_mul, mul_pow, ← Finset.mul_sum, ← h6, ← h5, ← h4, ← h3, ← h2, ← h1,
      mul_one]
  nlinarith [norm_nonneg (balInitA W P₁ P₂)]

theorem balInitM_norm (W : CFProtocol) (P₁ P₂ : ROTProtocol) : ‖balInitM W P₁ P₂‖ = 1 := by
  have hsq : ‖balInitM W P₁ P₂‖ ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq W.initM
    have h2 := EuclideanSpace.norm_sq_eq P₁.initM
    have h3 := EuclideanSpace.norm_sq_eq P₂.initM
    rw [W.initM_norm, one_pow] at h1
    rw [P₁.initM_norm, one_pow] at h2
    rw [P₂.initM_norm, one_pow] at h3
    rw [EuclideanSpace.norm_sq_eq, sum_balM]
    simp only [balInitM, norm_mul, mul_pow, ← Finset.mul_sum, ← h3, ← h2, ← h1, mul_one]
  nlinarith [norm_nonneg (balInitM W P₁ P₂)]

theorem balInitB_norm (W : CFProtocol) (P₁ P₂ : ROTProtocol) : ‖balInitB W P₁ P₂‖ = 1 := by
  have hsq : ‖balInitB W P₁ P₂‖ ^ 2 = 1 := by
    have h1 := EuclideanSpace.norm_sq_eq W.initB
    have h2 := EuclideanSpace.norm_sq_eq (basisKet (none : Option Bool))
    have h3 := EuclideanSpace.norm_sq_eq P₁.initB
    have h4 := EuclideanSpace.norm_sq_eq P₂.initB
    rw [W.initB_norm, one_pow] at h1
    rw [norm_basisKet, one_pow] at h2
    rw [P₁.initB_norm, one_pow] at h3
    rw [P₂.initB_norm, one_pow] at h4
    rw [EuclideanSpace.norm_sq_eq, sum_balB]
    simp only [balInitB, norm_mul, mul_pow, ← Finset.mul_sum, ← h4, ← h3, ← h2, ← h1, mul_one]
  nlinarith [norm_nonneg (balInitB W P₁ P₂)]

/-- Equivalence exposing `(W.A × W.M)` on Alice's side `(BalA × BalM)`. -/
@[expose, simps] def equivAW (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (BalA W P₁ P₂ × BalM W P₁ P₂) ≃
      (W.A × W.M) × (Option Bool × ((P₁.A × P₂.A) × ((P₁.M × P₂.M) × (P₁.M × P₂.M)))) where
  toFun p :=
    ((p.1.wA, p.2.wM), (p.1.cA, ((p.1.a1, p.1.a2), ((p.1.m1A, p.1.m2A), (p.2.m1, p.2.m2)))))
  invFun q := (⟨q.1.1, q.2.1, q.2.2.1.1, q.2.2.1.2, q.2.2.2.1.1, q.2.2.2.1.2⟩,
    ⟨q.1.2, q.2.2.2.2.1, q.2.2.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence exposing `(W.A × Option Bool)` for Alice's coin-flip dilation step. -/
@[expose, simps] def equivADil (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (BalA W P₁ P₂ × BalM W P₁ P₂) ≃
      (W.A × Option Bool) × (((P₁.A × P₂.A) × (P₁.M × P₂.M)) × BalM W P₁ P₂) where
  toFun p := ((p.1.wA, p.1.cA), (((p.1.a1, p.1.a2), (p.1.m1A, p.1.m2A)), p.2))
  invFun q := (⟨q.1.1, q.1.2, q.2.1.1.1, q.2.1.1.2, q.2.1.2.1, q.2.1.2.2⟩, q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence exposing `(P₁.A × P₁.M)` on Alice's side `(BalA × BalM)`. -/
@[expose, simps] def equivAP1 (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (BalA W P₁ P₂ × BalM W P₁ P₂) ≃
      (P₁.A × P₁.M) × (Option Bool × ((W.A × P₂.A) × ((P₁.M × P₂.M) × (W.M × P₂.M)))) where
  toFun p :=
    ((p.1.a1, p.2.m1), (p.1.cA, ((p.1.wA, p.1.a2), ((p.1.m1A, p.1.m2A), (p.2.wM, p.2.m2)))))
  invFun q := (⟨q.2.2.1.1, q.2.1, q.1.1, q.2.2.1.2, q.2.2.2.1.1, q.2.2.2.1.2⟩,
    ⟨q.2.2.2.2.1, q.1.2, q.2.2.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence exposing `(P₂.A × P₂.M)` on Alice's side `(BalA × BalM)`. -/
@[expose, simps] def equivAP2 (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (BalA W P₁ P₂ × BalM W P₁ P₂) ≃
      (P₂.A × P₂.M) × (Option Bool × ((W.A × P₁.A) × ((P₁.M × P₂.M) × (W.M × P₁.M)))) where
  toFun p :=
    ((p.1.a2, p.2.m2), (p.1.cA, ((p.1.wA, p.1.a1), ((p.1.m1A, p.1.m2A), (p.2.wM, p.2.m1)))))
  invFun q := (⟨q.2.2.1.1, q.2.1, q.2.2.1.2, q.1.1, q.2.2.2.1.1, q.2.2.2.1.2⟩,
    ⟨q.2.2.2.2.1, q.2.2.2.2.2, q.1.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence exposing Alice's `P₁.M` refresh swap pair `(m1A, m1)`. -/
@[expose, simps] def equivASwap1 (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (BalA W P₁ P₂ × BalM W P₁ P₂) ≃
      (P₁.M × P₁.M) × (Option Bool × ((W.A × (P₁.A × P₂.A)) × (P₂.M × (W.M × P₂.M)))) where
  toFun p :=
    ((p.1.m1A, p.2.m1), (p.1.cA, ((p.1.wA, (p.1.a1, p.1.a2)), (p.1.m2A, (p.2.wM, p.2.m2)))))
  invFun q := (⟨q.2.2.1.1, q.2.1, q.2.2.1.2.1, q.2.2.1.2.2, q.1.1, q.2.2.2.1⟩,
    ⟨q.2.2.2.2.1, q.1.2, q.2.2.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence exposing Alice's `P₂.M` refresh swap pair `(m2A, m2)`. -/
@[expose, simps] def equivASwap2 (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (BalA W P₁ P₂ × BalM W P₁ P₂) ≃
      (P₂.M × P₂.M) × (Option Bool × ((W.A × (P₁.A × P₂.A)) × (P₁.M × (W.M × P₁.M)))) where
  toFun p :=
    ((p.1.m2A, p.2.m2), (p.1.cA, ((p.1.wA, (p.1.a1, p.1.a2)), (p.1.m1A, (p.2.wM, p.2.m1)))))
  invFun q := (⟨q.2.2.1.1, q.2.1, q.2.2.1.2.1, q.2.2.1.2.2, q.2.2.2.1, q.1.1⟩,
    ⟨q.2.2.2.2.1, q.2.2.2.2.2, q.1.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence exposing `(W.M × W.B)` on Bob's side `(BalM × BalB)`. -/
@[expose, simps] def equivBW (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (BalM W P₁ P₂ × BalB W P₁ P₂) ≃
      (W.M × W.B) × ((P₁.M × P₂.M) × (Option Bool × (P₁.B × P₂.B))) where
  toFun p := ((p.1.wM, p.2.wB), ((p.1.m1, p.1.m2), (p.2.cB, (p.2.b1, p.2.b2))))
  invFun q := (⟨q.1.1, q.2.1.1, q.2.1.2⟩, ⟨q.1.2, q.2.2.1, q.2.2.2.1, q.2.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence exposing `(W.B × Option Bool)` for Bob's coin-flip dilation step. -/
@[expose, simps] def equivBDil (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (BalM W P₁ P₂ × BalB W P₁ P₂) ≃
      (W.B × Option Bool) × (BalM W P₁ P₂ × (P₁.B × P₂.B)) where
  toFun p := ((p.2.wB, p.2.cB), (p.1, (p.2.b1, p.2.b2)))
  invFun q := (q.2.1, ⟨q.1.1, q.1.2, q.2.2.1, q.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence exposing `(P₁.M × P₁.B)` on Bob's side `(BalM × BalB)`. -/
@[expose, simps] def equivBP1 (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (BalM W P₁ P₂ × BalB W P₁ P₂) ≃
      (P₁.M × P₁.B) × (Option Bool × ((W.M × P₂.M) × (W.B × P₂.B))) where
  toFun p := ((p.1.m1, p.2.b1), (p.2.cB, ((p.1.wM, p.1.m2), (p.2.wB, p.2.b2))))
  invFun q := (⟨q.2.2.1.1, q.1.1, q.2.2.1.2⟩, ⟨q.2.2.2.1, q.2.1, q.1.2, q.2.2.2.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence exposing `(P₂.M × P₂.B)` on Bob's side `(BalM × BalB)`. -/
@[expose, simps] def equivBP2 (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (BalM W P₁ P₂ × BalB W P₁ P₂) ≃
      (P₂.M × P₂.B) × (Option Bool × ((W.M × P₁.M) × (W.B × P₁.B))) where
  toFun p := ((p.1.m2, p.2.b2), (p.2.cB, ((p.1.wM, p.1.m1), (p.2.wB, p.2.b1))))
  invFun q := (⟨q.2.2.1.1, q.2.2.1.2, q.1.1⟩, ⟨q.2.2.2.1, q.2.1, q.2.2.2.2, q.1.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Total number of rounds in `composeBalanceROT W P₁ P₂`. -/
@[expose] def balRounds (W : CFProtocol) (P₁ P₂ : ROTProtocol) : ℕ :=
  W.rounds + 1 + max P₁.rounds P₂.rounds

theorem balRounds_eq (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    balRounds W P₁ P₂ = W.rounds + 1 + max P₁.rounds P₂.rounds := rfl

/-- First round index of the right-aligned `P₁` block. -/
@[expose] def balStart1 (W : CFProtocol) (P₁ P₂ : ROTProtocol) : ℕ :=
  W.rounds + 1 + (max P₁.rounds P₂.rounds - P₁.rounds)

theorem balStart1_eq (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    balStart1 W P₁ P₂ = W.rounds + 1 + (max P₁.rounds P₂.rounds - P₁.rounds) := rfl

/-- First round index of the right-aligned `P₂` block. -/
@[expose] def balStart2 (W : CFProtocol) (P₁ P₂ : ROTProtocol) : ℕ :=
  W.rounds + 1 + (max P₁.rounds P₂.rounds - P₂.rounds)

theorem balStart2_eq (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    balStart2 W P₁ P₂ = W.rounds + 1 + (max P₁.rounds P₂.rounds - P₂.rounds) := rfl

/-- Alice's `P₁`-branch controlled round unitary at global round `r`. -/
@[expose] noncomputable def balStepA1 (W : CFProtocol) (P₁ P₂ : ROTProtocol) (r : ℕ) :
    Matrix (BalA W P₁ P₂ × BalM W P₁ P₂) (BalA W P₁ P₂ × BalM W P₁ P₂) ℂ :=
  if h1 : balStart1 W P₁ P₂ ≤ r ∧ r < balRounds W P₁ P₂ then
    let j : Fin P₁.rounds := ⟨r - balStart1 W P₁ P₂, by
      dsimp only [balStart1, balRounds] at h1 ⊢; omega⟩
    let Uj := ctrlEmbed (equivAP1 W P₁ P₂) (fun g => g.1 = some false) (P₁.unitaryA j)
    if j.1 = 0 then
      Uj * ctrlEmbed (equivASwap1 W P₁ P₂) (fun g => g.1 = some false) (swapUnitary P₁.M)
    else Uj
  else 1

theorem balStepA1_eq (W : CFProtocol) (P₁ P₂ : ROTProtocol) (r : ℕ) :
    balStepA1 W P₁ P₂ r =
      if h1 : balStart1 W P₁ P₂ ≤ r ∧ r < balRounds W P₁ P₂ then
        let j : Fin P₁.rounds := ⟨r - balStart1 W P₁ P₂, by
          dsimp only [balStart1, balRounds] at h1 ⊢; omega⟩
        let Uj := ctrlEmbed (equivAP1 W P₁ P₂) (fun g => g.1 = some false) (P₁.unitaryA j)
        if j.1 = 0 then
          Uj * ctrlEmbed (equivASwap1 W P₁ P₂) (fun g => g.1 = some false) (swapUnitary P₁.M)
        else Uj
      else 1 := rfl

/-- Alice's `P₂`-branch controlled round unitary at global round `r`. -/
@[expose] noncomputable def balStepA2 (W : CFProtocol) (P₁ P₂ : ROTProtocol) (r : ℕ) :
    Matrix (BalA W P₁ P₂ × BalM W P₁ P₂) (BalA W P₁ P₂ × BalM W P₁ P₂) ℂ :=
  if h2 : balStart2 W P₁ P₂ ≤ r ∧ r < balRounds W P₁ P₂ then
    let k : Fin P₂.rounds := ⟨r - balStart2 W P₁ P₂, by
      dsimp only [balStart2, balRounds] at h2 ⊢; omega⟩
    let Uk := ctrlEmbed (equivAP2 W P₁ P₂) (fun g => g.1 = some true) (P₂.unitaryA k)
    if k.1 = 0 then
      Uk * ctrlEmbed (equivASwap2 W P₁ P₂) (fun g => g.1 = some true) (swapUnitary P₂.M)
    else Uk
  else 1

theorem balStepA2_eq (W : CFProtocol) (P₁ P₂ : ROTProtocol) (r : ℕ) :
    balStepA2 W P₁ P₂ r =
      if h2 : balStart2 W P₁ P₂ ≤ r ∧ r < balRounds W P₁ P₂ then
        let k : Fin P₂.rounds := ⟨r - balStart2 W P₁ P₂, by
          dsimp only [balStart2, balRounds] at h2 ⊢; omega⟩
        let Uk := ctrlEmbed (equivAP2 W P₁ P₂) (fun g => g.1 = some true) (P₂.unitaryA k)
        if k.1 = 0 then
          Uk * ctrlEmbed (equivASwap2 W P₁ P₂) (fun g => g.1 = some true) (swapUnitary P₂.M)
        else Uk
      else 1 := rfl

/-- Alice's round-`r` unitary in `composeBalanceROT W P₁ P₂`. -/
@[expose] noncomputable def balUnitaryA (W : CFProtocol) (P₁ P₂ : ROTProtocol)
    (r : Fin (balRounds W P₁ P₂)) :
    Matrix (BalA W P₁ P₂ × BalM W P₁ P₂) (BalA W P₁ P₂ × BalM W P₁ P₂) ℂ :=
  if hW : r.1 < W.rounds then
    @embedUnitary _ _ _ (Classical.decEq _) (equivAW W P₁ P₂) (W.unitaryA ⟨r.1, hW⟩)
  else if r.1 = W.rounds then
    @embedUnitary _ _ _ (Classical.decEq _) (equivADil W P₁ P₂) (povmDilationUnitary W.measA none)
  else
    balStepA1 W P₁ P₂ r.1 * balStepA2 W P₁ P₂ r.1

theorem balUnitaryA_eq (W : CFProtocol) (P₁ P₂ : ROTProtocol) (r : Fin (balRounds W P₁ P₂)) :
    balUnitaryA W P₁ P₂ r =
      if hW : r.1 < W.rounds then
        @embedUnitary _ _ _ (Classical.decEq _) (equivAW W P₁ P₂) (W.unitaryA ⟨r.1, hW⟩)
      else if r.1 = W.rounds then
        @embedUnitary _ _ _ (Classical.decEq _) (equivADil W P₁ P₂)
          (povmDilationUnitary W.measA none)
      else
        balStepA1 W P₁ P₂ r.1 * balStepA2 W P₁ P₂ r.1 := rfl

/-- Bob's `P₁`-branch controlled round unitary at global round `r`. -/
@[expose] noncomputable def balStepB1 (W : CFProtocol) (P₁ P₂ : ROTProtocol) (r : ℕ) :
    Matrix (BalM W P₁ P₂ × BalB W P₁ P₂) (BalM W P₁ P₂ × BalB W P₁ P₂) ℂ :=
  if h1 : balStart1 W P₁ P₂ ≤ r ∧ r < balRounds W P₁ P₂ then
    let j : Fin P₁.rounds := ⟨r - balStart1 W P₁ P₂, by
      dsimp only [balStart1, balRounds] at h1 ⊢; omega⟩
    ctrlEmbed (equivBP1 W P₁ P₂) (fun g => g.1 = some false) (P₁.unitaryB j)
  else 1

theorem balStepB1_eq (W : CFProtocol) (P₁ P₂ : ROTProtocol) (r : ℕ) :
    balStepB1 W P₁ P₂ r =
      if h1 : balStart1 W P₁ P₂ ≤ r ∧ r < balRounds W P₁ P₂ then
        let j : Fin P₁.rounds := ⟨r - balStart1 W P₁ P₂, by
          dsimp only [balStart1, balRounds] at h1 ⊢; omega⟩
        ctrlEmbed (equivBP1 W P₁ P₂) (fun g => g.1 = some false) (P₁.unitaryB j)
      else 1 := rfl

/-- Bob's `P₂`-branch controlled round unitary at global round `r`. -/
@[expose] noncomputable def balStepB2 (W : CFProtocol) (P₁ P₂ : ROTProtocol) (r : ℕ) :
    Matrix (BalM W P₁ P₂ × BalB W P₁ P₂) (BalM W P₁ P₂ × BalB W P₁ P₂) ℂ :=
  if h2 : balStart2 W P₁ P₂ ≤ r ∧ r < balRounds W P₁ P₂ then
    let k : Fin P₂.rounds := ⟨r - balStart2 W P₁ P₂, by
      dsimp only [balStart2, balRounds] at h2 ⊢; omega⟩
    ctrlEmbed (equivBP2 W P₁ P₂) (fun g => g.1 = some true) (P₂.unitaryB k)
  else 1

theorem balStepB2_eq (W : CFProtocol) (P₁ P₂ : ROTProtocol) (r : ℕ) :
    balStepB2 W P₁ P₂ r =
      if h2 : balStart2 W P₁ P₂ ≤ r ∧ r < balRounds W P₁ P₂ then
        let k : Fin P₂.rounds := ⟨r - balStart2 W P₁ P₂, by
          dsimp only [balStart2, balRounds] at h2 ⊢; omega⟩
        ctrlEmbed (equivBP2 W P₁ P₂) (fun g => g.1 = some true) (P₂.unitaryB k)
      else 1 := rfl

/-- Bob's round-`r` unitary in `composeBalanceROT W P₁ P₂`. -/
@[expose] noncomputable def balUnitaryB (W : CFProtocol) (P₁ P₂ : ROTProtocol)
    (r : Fin (balRounds W P₁ P₂)) :
    Matrix (BalM W P₁ P₂ × BalB W P₁ P₂) (BalM W P₁ P₂ × BalB W P₁ P₂) ℂ :=
  if hW : r.1 < W.rounds then
    @embedUnitary _ _ _ (Classical.decEq _) (equivBW W P₁ P₂) (W.unitaryB ⟨r.1, hW⟩)
  else if r.1 = W.rounds then
    @embedUnitary _ _ _ (Classical.decEq _) (equivBDil W P₁ P₂) (povmDilationUnitary W.measB none)
  else
    balStepB1 W P₁ P₂ r.1 * balStepB2 W P₁ P₂ r.1

theorem balUnitaryB_eq (W : CFProtocol) (P₁ P₂ : ROTProtocol) (r : Fin (balRounds W P₁ P₂)) :
    balUnitaryB W P₁ P₂ r =
      if hW : r.1 < W.rounds then
        @embedUnitary _ _ _ (Classical.decEq _) (equivBW W P₁ P₂) (W.unitaryB ⟨r.1, hW⟩)
      else if r.1 = W.rounds then
        @embedUnitary _ _ _ (Classical.decEq _) (equivBDil W P₁ P₂)
          (povmDilationUnitary W.measB none)
      else
        balStepB1 W P₁ P₂ r.1 * balStepB2 W P₁ P₂ r.1 := rfl

private theorem balStepA1_mem (W : CFProtocol) (P₁ P₂ : ROTProtocol) (r : ℕ) :
    balStepA1 W P₁ P₂ r ∈ unitaryGroup (BalA W P₁ P₂ × BalM W P₁ P₂) ℂ := by
  dsimp only [balStepA1]
  split_ifs with h1 h0
  · refine Submonoid.mul_mem _ ?_ ?_
    · exact ctrlEmbed_mem_unitaryGroup (equivAP1 W P₁ P₂) (fun g => g.1 = some false)
        (P₁.unitaryA_mem _)
    · exact ctrlEmbed_mem_unitaryGroup (equivASwap1 W P₁ P₂) (fun g => g.1 = some false)
        (swapUnitary_mem_unitaryGroup _)
  · exact ctrlEmbed_mem_unitaryGroup (equivAP1 W P₁ P₂) (fun g => g.1 = some false)
      (P₁.unitaryA_mem _)
  · exact Submonoid.one_mem _

private theorem balStepA2_mem (W : CFProtocol) (P₁ P₂ : ROTProtocol) (r : ℕ) :
    balStepA2 W P₁ P₂ r ∈ unitaryGroup (BalA W P₁ P₂ × BalM W P₁ P₂) ℂ := by
  dsimp only [balStepA2]
  split_ifs with h2 h0
  · refine Submonoid.mul_mem _ ?_ ?_
    · exact ctrlEmbed_mem_unitaryGroup (equivAP2 W P₁ P₂) (fun g => g.1 = some true)
        (P₂.unitaryA_mem _)
    · exact ctrlEmbed_mem_unitaryGroup (equivASwap2 W P₁ P₂) (fun g => g.1 = some true)
        (swapUnitary_mem_unitaryGroup _)
  · exact ctrlEmbed_mem_unitaryGroup (equivAP2 W P₁ P₂) (fun g => g.1 = some true)
      (P₂.unitaryA_mem _)
  · exact Submonoid.one_mem _

theorem balUnitaryA_mem (W : CFProtocol) (P₁ P₂ : ROTProtocol)
    (r : Fin (balRounds W P₁ P₂)) :
    balUnitaryA W P₁ P₂ r ∈ unitaryGroup (BalA W P₁ P₂ × BalM W P₁ P₂) ℂ := by
  dsimp only [balUnitaryA]
  split_ifs with hW hEq
  · exact @embedUnitary_mem_unitaryGroup _ _ _ _ _ _ _ _ (Classical.decEq _)
      (equivAW W P₁ P₂) _ (W.unitaryA_mem _)
  · exact @embedUnitary_mem_unitaryGroup _ _ _ _ _ _ _ _ (Classical.decEq _)
      (equivADil W P₁ P₂) _ (povmDilationUnitary_mem_unitaryGroup _ _)
  · exact Submonoid.mul_mem _ (balStepA1_mem W P₁ P₂ r.1) (balStepA2_mem W P₁ P₂ r.1)

private theorem balStepB1_mem (W : CFProtocol) (P₁ P₂ : ROTProtocol) (r : ℕ) :
    balStepB1 W P₁ P₂ r ∈ unitaryGroup (BalM W P₁ P₂ × BalB W P₁ P₂) ℂ := by
  dsimp only [balStepB1]
  split_ifs with h1
  · exact ctrlEmbed_mem_unitaryGroup (equivBP1 W P₁ P₂) (fun g => g.1 = some false)
      (P₁.unitaryB_mem _)
  · exact Submonoid.one_mem _

private theorem balStepB2_mem (W : CFProtocol) (P₁ P₂ : ROTProtocol) (r : ℕ) :
    balStepB2 W P₁ P₂ r ∈ unitaryGroup (BalM W P₁ P₂ × BalB W P₁ P₂) ℂ := by
  dsimp only [balStepB2]
  split_ifs with h2
  · exact ctrlEmbed_mem_unitaryGroup (equivBP2 W P₁ P₂) (fun g => g.1 = some true)
      (P₂.unitaryB_mem _)
  · exact Submonoid.one_mem _

theorem balUnitaryB_mem (W : CFProtocol) (P₁ P₂ : ROTProtocol)
    (r : Fin (balRounds W P₁ P₂)) :
    balUnitaryB W P₁ P₂ r ∈ unitaryGroup (BalM W P₁ P₂ × BalB W P₁ P₂) ℂ := by
  dsimp only [balUnitaryB]
  split_ifs with hW hEq
  · exact @embedUnitary_mem_unitaryGroup _ _ _ _ _ _ _ _ (Classical.decEq _)
      (equivBW W P₁ P₂) _ (W.unitaryB_mem _)
  · exact @embedUnitary_mem_unitaryGroup _ _ _ _ _ _ _ _ (Classical.decEq _)
      (equivBDil W P₁ P₂) _ (povmDilationUnitary_mem_unitaryGroup _ _)
  · exact Submonoid.mul_mem _ (balStepB1_mem W P₁ P₂ r.1) (balStepB2_mem W P₁ P₂ r.1)

/-- Alice's fallback POVM weight on coin-flip abort (`c_A = none`): uniform on `assertBit`
(`some false` with weight `1/2`, `some true` with weight `0`, `none` with weight `1/2`). -/
@[expose] noncomputable def abortAliceWeight : Option Bool → ℂ
  | some false => (2⁻¹ : ℂ)
  | some true => 0
  | none => (2⁻¹ : ℂ)

theorem abortAliceWeight_some_false : abortAliceWeight (some false) = (2⁻¹ : ℂ) := rfl

theorem abortAliceWeight_some_true : abortAliceWeight (some true) = 0 := rfl

theorem abortAliceWeight_none : abortAliceWeight none = (2⁻¹ : ℂ) := rfl

private theorem abortAliceWeight_nonneg (o : Option Bool) : (0 : ℂ) ≤ abortAliceWeight o := by
  cases o with
  | none => rw [abortAliceWeight, Complex.nonneg_iff]; norm_num
  | some b =>
    cases b
    · rw [abortAliceWeight, Complex.nonneg_iff]; norm_num
    · simp [abortAliceWeight]

private theorem abortAliceWeight_star (o : Option Bool) :
    star (abortAliceWeight o) = abortAliceWeight o := by
  cases o with
  | none => simp [abortAliceWeight]
  | some b => cases b <;> simp [abortAliceWeight]

/-- Alice's final POVM in `composeBalanceROT W P₁ P₂`. -/
@[expose] noncomputable def balMeasA (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    POVM (Option Bool) (BalA W P₁ P₂) where
  effect o := Matrix.of fun p₁ p₂ =>
    if p₁.wA = p₂.wA ∧ p₁.cA = p₂.cA ∧ p₁.m1A = p₂.m1A ∧ p₁.m2A = p₂.m2A then
      match p₁.cA with
      | some false => P₁.measA.effect o p₁.a1 p₂.a1 * if p₁.a2 = p₂.a2 then 1 else 0
      | some true => (if p₁.a1 = p₂.a1 then 1 else 0) * P₂.measA.effect o p₁.a2 p₂.a2
      | none => if p₁.a1 = p₂.a1 ∧ p₁.a2 = p₂.a2 then abortAliceWeight o else 0
    else 0
  posSemidef o := by
    let E : Matrix (BalA W P₁ P₂) (BalA W P₁ P₂) ℂ := Matrix.of fun p₁ p₂ =>
      if p₁.wA = p₂.wA ∧ p₁.cA = p₂.cA ∧ p₁.m1A = p₂.m1A ∧ p₁.m2A = p₂.m2A then
        match p₁.cA with
        | some false => P₁.measA.effect o p₁.a1 p₂.a1 * if p₁.a2 = p₂.a2 then 1 else 0
        | some true => (if p₁.a1 = p₂.a1 then 1 else 0) * P₂.measA.effect o p₁.a2 p₂.a2
        | none => if p₁.a1 = p₂.a1 ∧ p₁.a2 = p₂.a2 then abortAliceWeight o else 0
      else 0
    change E.PosSemidef
    have hH : E.IsHermitian := by
      ext ⟨wa₁, ca₁, a₁₁, a₂₁, m1A₁, m2A₁⟩ ⟨wa₂, ca₂, a₁₂, a₂₂, m1A₂, m2A₂⟩
      simp only [E, conjTranspose_apply, Matrix.of_apply]
      by_cases h1 : wa₁ = wa₂ ∧ ca₁ = ca₂ ∧ m1A₁ = m1A₂ ∧ m2A₁ = m2A₂
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
        simp only [and_self, ↓reduceIte]
        cases ca₁ with
        | none =>
          by_cases h2 : a₁₁ = a₁₂ ∧ a₂₁ = a₂₂
          · obtain ⟨rfl, rfl⟩ := h2
            simp [abortAliceWeight_star]
          · have h2' : ¬(a₁₂ = a₁₁ ∧ a₂₂ = a₂₁) := fun ⟨ha, hb⟩ => h2 ⟨ha.symm, hb.symm⟩
            simp [h2, h2']
        | some b =>
          cases b with
          | false =>
            by_cases h2 : a₂₁ = a₂₂
            · subst h2
              have hP1 := congrFun (congrFun (P₁.measA.posSemidef o).1.eq a₁₁) a₁₂
              simpa [conjTranspose_apply] using hP1
            · simp [h2, Ne.symm h2]
          | true =>
            by_cases h2 : a₁₁ = a₁₂
            · subst h2
              have hP2 := congrFun (congrFun (P₂.measA.posSemidef o).1.eq a₂₁) a₂₂
              simpa [conjTranspose_apply] using hP2
            · simp [h2, Ne.symm h2]
      · have h1' : ¬(wa₂ = wa₁ ∧ ca₂ = ca₁ ∧ m1A₂ = m1A₁ ∧ m2A₂ = m2A₁) :=
          fun ⟨h1a, h1b, h1c, h1d⟩ => h1 ⟨h1a.symm, h1b.symm, h1c.symm, h1d.symm⟩
        simp [h1, h1']
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
    simp only [dotProduct, mulVec, Pi.star_apply]
    rw [sum_balA]
    refine Finset.sum_nonneg fun wa _ => Finset.sum_nonneg fun ca _ => ?_
    have hcoll : ∀ a₁₁ a₂₁ m1A m2A,
        (∑ p₂ : BalA W P₁ P₂, E ⟨wa, ca, a₁₁, a₂₁, m1A, m2A⟩ p₂ * v p₂) =
        ∑ a₁₂ : P₁.A, ∑ a₂₂ : P₂.A,
          (match ca with
          | some false => P₁.measA.effect o a₁₁ a₁₂ * if a₂₁ = a₂₂ then 1 else 0
          | some true => (if a₁₁ = a₁₂ then 1 else 0) * P₂.measA.effect o a₂₁ a₂₂
          | none => if a₁₁ = a₁₂ ∧ a₂₁ = a₂₂ then abortAliceWeight o else 0) *
            v ⟨wa, ca, a₁₂, a₂₂, m1A, m2A⟩ := by
      intro a₁₁ a₂₁ m1A m2A
      rw [sum_balA]
      rw [Finset.sum_eq_single wa]
      · rw [Finset.sum_eq_single ca]
        · refine Finset.sum_congr rfl fun a₁₂ _ => Finset.sum_congr rfl fun a₂₂ _ => ?_
          rw [Finset.sum_eq_single m1A]
          · rw [Finset.sum_eq_single m2A]
            · cases ca with
              | none => simp [E]
              | some c => cases c <;> simp [E]
            · intro z _ hne; simp [E, Ne.symm hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [E, Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro z _ hne
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [E, Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hne
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
            Finset.sum_eq_zero fun _ _ => by simp [E, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hcoll]
    have hreord : ∀ F : P₁.A → P₂.A → P₁.M → P₂.M → ℂ,
        (∑ a₁, ∑ a₂, ∑ m1A, ∑ m2A, F a₁ a₂ m1A m2A) =
        ∑ m1A, ∑ m2A, ∑ a₁, ∑ a₂, F a₁ a₂ m1A m2A := by
      intro F
      calc (∑ a₁, ∑ a₂, ∑ m1A, ∑ m2A, F a₁ a₂ m1A m2A)
          = ∑ a₁, ∑ m1A, ∑ a₂, ∑ m2A, F a₁ a₂ m1A m2A :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m1A, ∑ a₁, ∑ a₂, ∑ m2A, F a₁ a₂ m1A m2A := Finset.sum_comm
        _ = ∑ m1A, ∑ a₁, ∑ m2A, ∑ a₂, F a₁ a₂ m1A m2A :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ m1A, ∑ m2A, ∑ a₁, ∑ a₂, F a₁ a₂ m1A m2A :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hreord]
    refine Finset.sum_nonneg fun m1A _ => Finset.sum_nonneg fun m2A _ => ?_
    cases ca with
    | none =>
      refine Finset.sum_nonneg fun a₁ _ => Finset.sum_nonneg fun a₂ _ => ?_
      rw [Finset.sum_eq_single a₁]
      · rw [Finset.sum_eq_single a₂]
        · simp only [and_self, ↓reduceIte]
          have hnorm : star (v ⟨wa, none, a₁, a₂, m1A, m2A⟩) * v ⟨wa, none, a₁, a₂, m1A, m2A⟩ =
              ((‖v ⟨wa, none, a₁, a₂, m1A, m2A⟩‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have heq : star (v ⟨wa, none, a₁, a₂, m1A, m2A⟩) *
                (abortAliceWeight o * v ⟨wa, none, a₁, a₂, m1A, m2A⟩) =
              abortAliceWeight o * ((‖v ⟨wa, none, a₁, a₂, m1A, m2A⟩‖ ^ 2 : ℝ) : ℂ) := by
            rw [← hnorm]; ring
          rw [heq]
          exact mul_nonneg (abortAliceWeight_nonneg o)
            (by exact_mod_cast sq_nonneg ‖v ⟨wa, none, a₁, a₂, m1A, m2A⟩‖)
        · intro z _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    | some b =>
      cases b with
      | false =>
        rw [Finset.sum_comm]
        refine Finset.sum_nonneg fun a₂ _ => ?_
        have hcol2 : ∀ a₁₁,
            (∑ a₁₂, ∑ a₂₂, (P₁.measA.effect o a₁₁ a₁₂ * if a₂ = a₂₂ then 1 else 0) *
              v ⟨wa, some false, a₁₂, a₂₂, m1A, m2A⟩) =
            ∑ a₁₂, P₁.measA.effect o a₁₁ a₁₂ * v ⟨wa, some false, a₁₂, a₂, m1A, m2A⟩ := by
          intro a₁₁
          refine Finset.sum_congr rfl fun a₁₂ _ => ?_
          rw [Finset.sum_eq_single a₂]
          · simp
          · intro z _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hcol2]
        exact (P₁.measA.posSemidef o).dotProduct_mulVec_nonneg
          (fun a₁ => v ⟨wa, some false, a₁, a₂, m1A, m2A⟩)
      | true =>
        refine Finset.sum_nonneg fun a₁ _ => ?_
        have hcol1 : ∀ a₂₁,
            (∑ a₁₂, ∑ a₂₂, ((if a₁ = a₁₂ then 1 else 0) * P₂.measA.effect o a₂₁ a₂₂) *
              v ⟨wa, some true, a₁₂, a₂₂, m1A, m2A⟩) =
            ∑ a₂₂, P₂.measA.effect o a₂₁ a₂₂ * v ⟨wa, some true, a₁, a₂₂, m1A, m2A⟩ := by
          intro a₂₁
          rw [Finset.sum_eq_single a₁]
          · simp
          · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hcol1]
        exact (P₂.measA.posSemidef o).dotProduct_mulVec_nonneg
          (fun a₂ => v ⟨wa, some true, a₁, a₂, m1A, m2A⟩)
  sum_effect := by
    ext ⟨wa₁, ca₁, a₁₁, a₂₁, m1A₁, m2A₁⟩ ⟨wa₂, ca₂, a₁₂, a₂₂, m1A₂, m2A₂⟩
    simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases h1 : wa₁ = wa₂ ∧ ca₁ = ca₂ ∧ m1A₁ = m1A₂ ∧ m2A₁ = m2A₂
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
      simp only [and_self, ↓reduceIte]
      cases ca₁ with
      | none =>
        rw [Fintype.sum_option, Fintype.sum_bool]
        by_cases h2 : a₁₁ = a₁₂ ∧ a₂₁ = a₂₂
        · obtain ⟨rfl, rfl⟩ := h2
          simp only [and_self, ↓reduceIte, abortAliceWeight]
          norm_num
        · have hne : (⟨wa₁, none, a₁₁, a₂₁, m1A₁, m2A₁⟩ : BalA W P₁ P₂) ≠
              ⟨wa₁, none, a₁₂, a₂₂, m1A₁, m2A₁⟩ := fun h => by
            cases h; exact h2 ⟨rfl, rfl⟩
          simp [h2, hne]
      | some b =>
        cases b with
        | false =>
          rw [← Finset.sum_mul]
          have hsum := congrFun (congrFun P₁.measA.sum_effect a₁₁) a₁₂
          simp only [Matrix.sum_apply, Matrix.one_apply] at hsum
          rw [hsum]
          by_cases h2 : a₁₁ = a₁₂ <;> by_cases h3 : a₂₁ = a₂₂
          · subst h2 h3; simp
          · subst h2; simp [h3]
          · subst h3; simp [h2]
          · simp [h2, h3]
        | true =>
          rw [← Finset.mul_sum]
          have hsum := congrFun (congrFun P₂.measA.sum_effect a₂₁) a₂₂
          simp only [Matrix.sum_apply, Matrix.one_apply] at hsum
          rw [hsum]
          by_cases h2 : a₁₁ = a₁₂ <;> by_cases h3 : a₂₁ = a₂₂
          · subst h2 h3; simp
          · subst h2; simp [h3]
          · subst h3; simp [h2]
          · simp [h2, h3]
    · have hne : (⟨wa₁, ca₁, a₁₁, a₂₁, m1A₁, m2A₁⟩ : BalA W P₁ P₂) ≠
          ⟨wa₂, ca₂, a₁₂, a₂₂, m1A₂, m2A₂⟩ := fun h => by
        cases h; exact h1 ⟨rfl, rfl, rfl, rfl⟩
      simp [h1, hne]

/-- Bob's final POVM in `composeBalanceROT W P₁ P₂`. -/
@[expose] noncomputable def balMeasB (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    POVM Bool (BalB W P₁ P₂) where
  effect b := Matrix.of fun p₁ p₂ =>
    if p₁.wB = p₂.wB ∧ p₁.cB = p₂.cB then
      match p₁.cB with
      | some false => P₁.measB.effect b p₁.b1 p₂.b1 * if p₁.b2 = p₂.b2 then 1 else 0
      | some true => (if p₁.b1 = p₂.b1 then 1 else 0) * P₂.measB.effect b p₁.b2 p₂.b2
      | none => if p₁.b1 = p₂.b1 ∧ p₁.b2 = p₂.b2 then (2⁻¹ : ℂ) else 0
    else 0
  posSemidef b := by
    let E : Matrix (BalB W P₁ P₂) (BalB W P₁ P₂) ℂ := Matrix.of fun p₁ p₂ =>
      if p₁.wB = p₂.wB ∧ p₁.cB = p₂.cB then
        match p₁.cB with
        | some false => P₁.measB.effect b p₁.b1 p₂.b1 * if p₁.b2 = p₂.b2 then 1 else 0
        | some true => (if p₁.b1 = p₂.b1 then 1 else 0) * P₂.measB.effect b p₁.b2 p₂.b2
        | none => if p₁.b1 = p₂.b1 ∧ p₁.b2 = p₂.b2 then (2⁻¹ : ℂ) else 0
      else 0
    change E.PosSemidef
    have hH : E.IsHermitian := by
      ext ⟨wb₁, cb₁, b₁₁, b₂₁⟩ ⟨wb₂, cb₂, b₁₂, b₂₂⟩
      simp only [E, conjTranspose_apply, Matrix.of_apply]
      by_cases h1 : wb₁ = wb₂ ∧ cb₁ = cb₂
      · obtain ⟨rfl, rfl⟩ := h1
        simp only [and_self, ↓reduceIte]
        cases cb₁ with
        | none =>
          by_cases h2 : b₁₁ = b₁₂ ∧ b₂₁ = b₂₂
          · obtain ⟨rfl, rfl⟩ := h2; simp
          · have h2' : ¬(b₁₂ = b₁₁ ∧ b₂₂ = b₂₁) := fun ⟨ha, hb⟩ => h2 ⟨ha.symm, hb.symm⟩
            simp [h2, h2']
        | some c =>
          cases c with
          | false =>
            by_cases h2 : b₂₁ = b₂₂
            · subst h2
              have hP1 := congrFun (congrFun (P₁.measB.posSemidef b).1.eq b₁₁) b₁₂
              simpa [conjTranspose_apply] using hP1
            · simp [h2, Ne.symm h2]
          | true =>
            by_cases h2 : b₁₁ = b₁₂
            · subst h2
              have hP2 := congrFun (congrFun (P₂.measB.posSemidef b).1.eq b₂₁) b₂₂
              simpa [conjTranspose_apply] using hP2
            · simp [h2, Ne.symm h2]
      · have h1' : ¬(wb₂ = wb₁ ∧ cb₂ = cb₁) := fun ⟨ha, hb⟩ => h1 ⟨ha.symm, hb.symm⟩
        simp [h1, h1']
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v => ?_
    simp only [dotProduct, mulVec, Pi.star_apply]
    rw [sum_balB]
    refine Finset.sum_nonneg fun wb _ => Finset.sum_nonneg fun cb _ => ?_
    have hcoll : ∀ b₁₁ b₂₁,
        (∑ p₂ : BalB W P₁ P₂, E ⟨wb, cb, b₁₁, b₂₁⟩ p₂ * v p₂) =
        ∑ b₁₂ : P₁.B, ∑ b₂₂ : P₂.B,
          (match cb with
          | some false => P₁.measB.effect b b₁₁ b₁₂ * if b₂₁ = b₂₂ then 1 else 0
          | some true => (if b₁₁ = b₁₂ then 1 else 0) * P₂.measB.effect b b₂₁ b₂₂
          | none => if b₁₁ = b₁₂ ∧ b₂₁ = b₂₂ then (2⁻¹ : ℂ) else 0) *
            v ⟨wb, cb, b₁₂, b₂₂⟩ := by
      intro b₁₁ b₂₁
      rw [sum_balB]
      rw [Finset.sum_eq_single wb]
      · rw [Finset.sum_eq_single cb]
        · cases cb with
          | none => simp [E]
          | some c => cases c <;> simp [E]
        · intro z _ hne
          exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [E, Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hne
        exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
          Finset.sum_eq_zero fun _ _ => by simp [E, Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hcoll]
    cases cb with
    | none =>
      refine Finset.sum_nonneg fun b₁ _ => Finset.sum_nonneg fun b₂ _ => ?_
      rw [Finset.sum_eq_single b₁]
      · rw [Finset.sum_eq_single b₂]
        · simp only [and_self, ↓reduceIte]
          have hnorm : star (v ⟨wb, none, b₁, b₂⟩) * v ⟨wb, none, b₁, b₂⟩ =
              ((‖v ⟨wb, none, b₁, b₂⟩‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          have heq : star (v ⟨wb, none, b₁, b₂⟩) * ((2⁻¹ : ℂ) * v ⟨wb, none, b₁, b₂⟩) =
              (2⁻¹ : ℂ) * ((‖v ⟨wb, none, b₁, b₂⟩‖ ^ 2 : ℝ) : ℂ) := by
            rw [← hnorm]; ring
          rw [heq]
          exact mul_nonneg (by rw [Complex.nonneg_iff]; norm_num)
            (by exact_mod_cast sq_nonneg ‖v ⟨wb, none, b₁, b₂⟩‖)
        · intro z _ hne; simp [Ne.symm hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    | some c =>
      cases c with
      | false =>
        rw [Finset.sum_comm]
        refine Finset.sum_nonneg fun b₂ _ => ?_
        have hcol2 : ∀ b₁₁,
            (∑ b₁₂, ∑ b₂₂, (P₁.measB.effect b b₁₁ b₁₂ * if b₂ = b₂₂ then 1 else 0) *
              v ⟨wb, some false, b₁₂, b₂₂⟩) =
            ∑ b₁₂, P₁.measB.effect b b₁₁ b₁₂ * v ⟨wb, some false, b₁₂, b₂⟩ := by
          intro b₁₁
          refine Finset.sum_congr rfl fun b₁₂ _ => ?_
          rw [Finset.sum_eq_single b₂]
          · simp
          · intro z _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hcol2]
        exact (P₁.measB.posSemidef b).dotProduct_mulVec_nonneg
          (fun b₁ => v ⟨wb, some false, b₁, b₂⟩)
      | true =>
        refine Finset.sum_nonneg fun b₁ _ => ?_
        have hcol1 : ∀ b₂₁,
            (∑ b₁₂, ∑ b₂₂, ((if b₁ = b₁₂ then 1 else 0) * P₂.measB.effect b b₂₁ b₂₂) *
              v ⟨wb, some true, b₁₂, b₂₂⟩) =
            ∑ b₂₂, P₂.measB.effect b b₂₁ b₂₂ * v ⟨wb, some true, b₁, b₂₂⟩ := by
          intro b₂₁
          rw [Finset.sum_eq_single b₁]
          · simp
          · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        simp_rw [hcol1]
        exact (P₂.measB.posSemidef b).dotProduct_mulVec_nonneg
          (fun b₂ => v ⟨wb, some true, b₁, b₂⟩)
  sum_effect := by
    ext ⟨wb₁, cb₁, b₁₁, b₂₁⟩ ⟨wb₂, cb₂, b₁₂, b₂₂⟩
    simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases h1 : wb₁ = wb₂ ∧ cb₁ = cb₂
    · obtain ⟨rfl, rfl⟩ := h1
      simp only [and_self, ↓reduceIte]
      cases cb₁ with
      | none =>
        rw [Fintype.sum_bool]
        by_cases h2 : b₁₁ = b₁₂ ∧ b₂₁ = b₂₂
        · obtain ⟨rfl, rfl⟩ := h2
          simp only [and_self, ↓reduceIte]; norm_num
        · have hne : (⟨wb₁, none, b₁₁, b₂₁⟩ : BalB W P₁ P₂) ≠ ⟨wb₁, none, b₁₂, b₂₂⟩ :=
            fun h => by cases h; exact h2 ⟨rfl, rfl⟩
          simp [h2, hne]
      | some c =>
        cases c with
        | false =>
          rw [← Finset.sum_mul]
          have hsum := congrFun (congrFun P₁.measB.sum_effect b₁₁) b₁₂
          simp only [Matrix.sum_apply, Matrix.one_apply] at hsum
          rw [hsum]
          by_cases h2 : b₁₁ = b₁₂ <;> by_cases h3 : b₂₁ = b₂₂
          · subst h2 h3; simp
          · subst h2; simp [h3]
          · subst h3; simp [h2]
          · simp [h2, h3]
        | true =>
          rw [← Finset.mul_sum]
          have hsum := congrFun (congrFun P₂.measB.sum_effect b₂₁) b₂₂
          simp only [Matrix.sum_apply, Matrix.one_apply] at hsum
          rw [hsum]
          by_cases h2 : b₁₁ = b₁₂ <;> by_cases h3 : b₂₁ = b₂₂
          · subst h2 h3; simp
          · subst h2; simp [h3]
          · subst h3; simp [h2]
          · simp [h2, h3]
    · have hne : (⟨wb₁, cb₁, b₁₁, b₂₁⟩ : BalB W P₁ P₂) ≠ ⟨wb₂, cb₂, b₁₂, b₂₂⟩ :=
        fun h => by cases h; exact h1 ⟨rfl, rfl⟩
      simp [h1, hne]

/-- Composed quantum Rabin oblivious transfer protocol `composeBalanceROT W P₁ P₂` used in the
Balancing Lemma (Lemma 1.2, `main.tex:235-265`). -/
@[expose] noncomputable def composeBalanceROT (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    ROTProtocol where
  A := BalA W P₁ P₂
  M := BalM W P₁ P₂
  B := BalB W P₁ P₂
  fintypeA := inferInstance
  decEqA := inferInstance
  fintypeM := inferInstance
  decEqM := inferInstance
  fintypeB := inferInstance
  decEqB := inferInstance
  rounds := balRounds W P₁ P₂
  initA := balInitA W P₁ P₂
  initM := balInitM W P₁ P₂
  initB := balInitB W P₁ P₂
  initA_norm := balInitA_norm W P₁ P₂
  initM_norm := balInitM_norm W P₁ P₂
  initB_norm := balInitB_norm W P₁ P₂
  unitaryA := balUnitaryA W P₁ P₂
  unitaryA_mem := balUnitaryA_mem W P₁ P₂
  unitaryB := balUnitaryB W P₁ P₂
  unitaryB_mem := balUnitaryB_mem W P₁ P₂
  measA := balMeasA W P₁ P₂
  measB := balMeasB W P₁ P₂

theorem balMeasA_effect_apply (W : CFProtocol) (P₁ P₂ : ROTProtocol) (o : Option Bool)
    (p₁ p₂ : BalA W P₁ P₂) :
    (balMeasA W P₁ P₂).effect o p₁ p₂ =
      if p₁.wA = p₂.wA ∧ p₁.cA = p₂.cA ∧ p₁.m1A = p₂.m1A ∧ p₁.m2A = p₂.m2A then
        match p₁.cA with
        | some false => P₁.measA.effect o p₁.a1 p₂.a1 * if p₁.a2 = p₂.a2 then 1 else 0
        | some true => (if p₁.a1 = p₂.a1 then 1 else 0) * P₂.measA.effect o p₁.a2 p₂.a2
        | none => if p₁.a1 = p₂.a1 ∧ p₁.a2 = p₂.a2 then abortAliceWeight o else 0
      else 0 := rfl

theorem balMeasB_effect_apply (W : CFProtocol) (P₁ P₂ : ROTProtocol) (b : Bool)
    (p₁ p₂ : BalB W P₁ P₂) :
    (balMeasB W P₁ P₂).effect b p₁ p₂ =
      if p₁.wB = p₂.wB ∧ p₁.cB = p₂.cB then
        match p₁.cB with
        | some false => P₁.measB.effect b p₁.b1 p₂.b1 * if p₁.b2 = p₂.b2 then 1 else 0
        | some true => (if p₁.b1 = p₂.b1 then 1 else 0) * P₂.measB.effect b p₁.b2 p₂.b2
        | none => if p₁.b1 = p₂.b1 ∧ p₁.b2 = p₂.b2 then (2⁻¹ : ℂ) else 0
      else 0 := rfl

theorem composeBalanceROT_rounds (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (composeBalanceROT W P₁ P₂).rounds = balRounds W P₁ P₂ := rfl

theorem composeBalanceROT_initA (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (composeBalanceROT W P₁ P₂).initA = balInitA W P₁ P₂ := rfl

theorem composeBalanceROT_initM (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (composeBalanceROT W P₁ P₂).initM = balInitM W P₁ P₂ := rfl

theorem composeBalanceROT_initB (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (composeBalanceROT W P₁ P₂).initB = balInitB W P₁ P₂ := rfl

theorem composeBalanceROT_unitaryA (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (composeBalanceROT W P₁ P₂).unitaryA = balUnitaryA W P₁ P₂ := rfl

theorem composeBalanceROT_unitaryB (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (composeBalanceROT W P₁ P₂).unitaryB = balUnitaryB W P₁ P₂ := rfl

theorem composeBalanceROT_measA (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (composeBalanceROT W P₁ P₂).measA = balMeasA W P₁ P₂ := rfl

theorem composeBalanceROT_measB (W : CFProtocol) (P₁ P₂ : ROTProtocol) :
    (composeBalanceROT W P₁ P₂).measB = balMeasB W P₁ P₂ := rfl

/-! ### Shared Branch-Reduction Helpers -/

theorem reindex_mem_unitaryGroup {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (e : ι ≃ κ) {U : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) :
    U.reindex e e ∈ unitaryGroup κ ℂ := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.mem_unitaryGroup_iff']
  ext k₁ k₂
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply, reindex_apply,
    submatrix_apply, Matrix.one_apply]
  rw [e.symm.sum_comp (fun x => star (U x (e.symm k₁)) * U x (e.symm k₂))]
  have h := congrFun (congrFun hUU (e.symm k₁)) (e.symm k₂)
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at h
  rw [h]
  by_cases hk : k₁ = k₂ <;> simp [hk, e.symm.injective.eq_iff]

theorem trace_mul_posSemidef_im_zero {ι : Type*} [Fintype ι]
    {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A * B).trace.im = 0 :=
  ((Complex.nonneg_iff.mp (hA.trace_mul_nonneg hB)).2).symm

/-- Tensor a POVM on `Anc` with identity on a spectator register `Spec` on the right. -/
@[expose] noncomputable def povmTensorId {Out Anc Spec : Type} [Fintype Out]
    [Fintype Anc] [DecidableEq Anc] [Fintype Spec] [DecidableEq Spec]
    (M : POVM Out Anc) : POVM Out (Anc × Spec) where
  effect o := M.effect o ⊗ₖ (1 : Matrix Spec Spec ℂ)
  posSemidef o := (M.posSemidef o).kronecker PosSemidef.one
  sum_effect := by
    ext ⟨a₁, s₁⟩ ⟨a₂, s₂⟩
    have hsum := congrFun (congrFun M.sum_effect a₁) a₂
    simp only [Matrix.sum_apply, Matrix.one_apply] at hsum
    simp only [Matrix.sum_apply, kroneckerMap_apply, ← Finset.sum_mul, hsum, Matrix.one_apply]
    by_cases ha : a₁ = a₂ <;> by_cases hs : s₁ = s₂ <;> simp [ha, hs]

theorem povmTensorId_effect {Out Anc Spec : Type} [Fintype Out]
    [Fintype Anc] [DecidableEq Anc] [Fintype Spec] [DecidableEq Spec]
    (M : POVM Out Anc) (o : Out) :
    (povmTensorId (Spec := Spec) M).effect o = M.effect o ⊗ₖ (1 : Matrix Spec Spec ℂ) := rfl

/-- Tensor identity on a spectator register `Spec` on the left with a POVM on `Anc`. -/
@[expose] noncomputable def povmIdTensor {Out Spec Anc : Type} [Fintype Out]
    [Fintype Spec] [DecidableEq Spec] [Fintype Anc] [DecidableEq Anc]
    (M : POVM Out Anc) : POVM Out (Spec × Anc) where
  effect o := (1 : Matrix Spec Spec ℂ) ⊗ₖ M.effect o
  posSemidef o := PosSemidef.one.kronecker (M.posSemidef o)
  sum_effect := by
    ext ⟨s₁, a₁⟩ ⟨s₂, a₂⟩
    have hsum := congrFun (congrFun M.sum_effect a₁) a₂
    simp only [Matrix.sum_apply, Matrix.one_apply] at hsum
    simp only [Matrix.sum_apply, kroneckerMap_apply, ← Finset.mul_sum, hsum, Matrix.one_apply]
    by_cases hs : s₁ = s₂ <;> by_cases ha : a₁ = a₂ <;> simp [hs, ha]

theorem jointProb_smul {A M B OutA OutB : Type}
    [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    [Fintype OutA] [Fintype OutB]
    (measA : POVM OutA A) (measB : POVM OutB B)
    (c : ℝ) (ψ : EuclideanSpace ℂ (A × (M × B))) (a : OutA) (b : OutB) :
    jointProb (M := M) measA measB ((c : ℂ) • ψ) a b =
      c ^ 2 * jointProb (M := M) measA measB ψ a b := by
  rw [jointProb_eq_densityProb, jointProb_eq_densityProb, POVM.densityProb, POVM.densityProb]
  have hpure : pureState ((c : ℂ) • ψ) = ((c ^ 2 : ℝ) : ℂ) • pureState ψ := by
    ext i j
    simp only [pureState_apply, PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply, star_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
    ring
  rw [hpure, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]

theorem runRounds_smul {A M B : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [Fintype B] [DecidableEq B] (r : ℕ)
    (uA : Fin r → Matrix (A × M) (A × M) ℂ) (uB : Fin r → Matrix (M × B) (M × B) ℂ)
    (c : ℂ) (ψ : EuclideanSpace ℂ (A × (M × B))) :
    runRounds r uA uB (c • ψ) = c • runRounds r uA uB ψ := by
  induction r with
  | zero => simp [runRounds_zero]
  | succ r ih =>
    rw [runRounds_succ, runRounds_succ, ih]
    have hlin : ∀ {ι : Type} [Fintype ι] (U : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι),
        applyMat U (c • v) = c • applyMat U v := by
      intro ι _ U v
      ext i
      simp only [applyMat_apply, mulVec, dotProduct, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hlin, hlin]

theorem jointProb_eq_sum_re {A M B OutA OutB : Type}
    [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    [Fintype OutA] [Fintype OutB]
    (measA : POVM OutA A) (measB : POVM OutB B)
    (ψ : EuclideanSpace ℂ (A × (M × B))) (a : OutA) (b : OutB) :
    jointProb (M := M) measA measB ψ a b =
      (∑ a₁ : A, ∑ a₂ : A, ∑ m : M, ∑ b₁ : B, ∑ b₂ : B,
        measA.effect a a₁ a₂ * measB.effect b b₁ b₂ *
          (ψ.ofLp (a₂, m, b₂) * star (ψ.ofLp (a₁, m, b₁)))).re := by
  rw [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, pureState_apply]
  have hcol : ∀ a₁ m₁ b₁ a₂,
      (∑ m₂ : M, ∑ b₂ : B,
        measA.effect a a₁ a₂ * ((if m₁ = m₂ then (1 : ℂ) else 0) * measB.effect b b₁ b₂) *
          (ψ.ofLp (a₂, m₂, b₂) * star (ψ.ofLp (a₁, m₁, b₁)))) =
      ∑ b₂ : B, measA.effect a a₁ a₂ * measB.effect b b₁ b₂ *
        (ψ.ofLp (a₂, m₁, b₂) * star (ψ.ofLp (a₁, m₁, b₁))) := by
    intro a₁ m₁ b₁ a₂
    rw [Finset.sum_eq_single m₁]
    · simp
    · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hcol]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  let e : (M × B × A) ≃ (A × M × B) :=
    { toFun := fun ⟨m, b, a₂⟩ => ⟨a₂, m, b⟩
      invFun := fun ⟨a₂, m, b⟩ => ⟨m, b, a₂⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hrew := e.symm.sum_comp (fun q : M × B × A =>
    ∑ b₂ : B, measA.effect a a₁ q.2.2 * measB.effect b q.2.1 b₂ *
      (ψ.ofLp (q.2.2, q.1, b₂) * star (ψ.ofLp (a₁, q.1, q.2.1))))
  simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_symm_mk] using hrew.symm

theorem sum_ofLp_mul_star_eq_one {ι : Type*} [Fintype ι] {u : EuclideanSpace ℂ ι}
    (hu : ‖u‖ = 1) : (∑ x : ι, u.ofLp x * star (u.ofLp x)) = 1 := by
  have hsq : ∑ x : ι, ‖u.ofLp x‖ ^ 2 = 1 := by rw [← EuclideanSpace.norm_sq_eq, hu, one_pow]
  have h1 : ∀ x : ι, u.ofLp x * star (u.ofLp x) = ((‖u.ofLp x‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp_rw [h1, ← Complex.ofReal_sum, hsq, Complex.ofReal_one]

theorem jointProb_povmTensorId_eq_sum_re {A Spec M B OutA OutB : Type}
    [Fintype A] [DecidableEq A] [Fintype Spec] [DecidableEq Spec]
    [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    [Fintype OutA] [Fintype OutB]
    (measA : POVM OutA A) (measB : POVM OutB B)
    (ψ : EuclideanSpace ℂ ((A × Spec) × (M × B))) (a : OutA) (b : OutB) :
    jointProb (M := M) (povmTensorId (Spec := Spec) measA) measB ψ a b =
      (∑ a₁ : A, ∑ a₂ : A, ∑ s : Spec, ∑ m : M, ∑ b₁ : B, ∑ b₂ : B,
        measA.effect a a₁ a₂ * measB.effect b b₁ b₂ *
          (ψ.ofLp ((a₂, s), m, b₂) * star (ψ.ofLp ((a₁, s), m, b₁)))).re := by
  rw [jointProb_eq_sum_re]
  congr 1
  simp only [Fintype.sum_prod_type, povmTensorId, kroneckerMap_apply, Matrix.one_apply]
  have hcol : ∀ (a₁ : A) (s₁ : Spec) (a₂ : A),
      (∑ s₂ : Spec, ∑ m : M, ∑ b₁ : B, ∑ b₂ : B,
        measA.effect a a₁ a₂ * (if s₁ = s₂ then (1 : ℂ) else 0) * measB.effect b b₁ b₂ *
          (ψ.ofLp ((a₂, s₂), m, b₂) * star (ψ.ofLp ((a₁, s₁), m, b₁)))) =
      ∑ m : M, ∑ b₁ : B, ∑ b₂ : B, measA.effect a a₁ a₂ * measB.effect b b₁ b₂ *
        (ψ.ofLp ((a₂, s₁), m, b₂) * star (ψ.ofLp ((a₁, s₁), m, b₁))) := by
    intro a₁ s₁ a₂
    rw [Finset.sum_eq_single s₁]
    · simp
    · intro z _ hne
      exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ =>
        Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hcol]
  exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm

theorem jointProb_povmIdTensor_eq_sum_re {A M Spec B OutA OutB : Type}
    [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M]
    [Fintype Spec] [DecidableEq Spec] [Fintype B] [DecidableEq B]
    [Fintype OutA] [Fintype OutB]
    (measA : POVM OutA A) (measB : POVM OutB B)
    (ψ : EuclideanSpace ℂ (A × (M × (Spec × B)))) (a : OutA) (b : OutB) :
    jointProb (M := M) measA (povmIdTensor (Spec := Spec) measB) ψ a b =
      (∑ a₁ : A, ∑ a₂ : A, ∑ m : M, ∑ s : Spec, ∑ b₁ : B, ∑ b₂ : B,
        measA.effect a a₁ a₂ * measB.effect b b₁ b₂ *
          (ψ.ofLp (a₂, m, (s, b₂)) * star (ψ.ofLp (a₁, m, (s, b₁))))).re := by
  rw [jointProb_eq_sum_re]
  congr 1
  simp only [Fintype.sum_prod_type, povmIdTensor, kroneckerMap_apply, Matrix.one_apply]
  have hcol : ∀ (a₁ a₂ : A) (m : M) (s₁ : Spec) (b₁ : B),
      (∑ s₂ : Spec, ∑ b₂ : B,
        measA.effect a a₁ a₂ * ((if s₁ = s₂ then (1 : ℂ) else 0) * measB.effect b b₁ b₂) *
          (ψ.ofLp (a₂, m, (s₂, b₂)) * star (ψ.ofLp (a₁, m, (s₁, b₁))))) =
      ∑ b₂ : B, measA.effect a a₁ a₂ * measB.effect b b₁ b₂ *
        (ψ.ofLp (a₂, m, (s₁, b₂)) * star (ψ.ofLp (a₁, m, (s₁, b₁)))) := by
    intro a₁ a₂ m s₁ b₁
    rw [Finset.sum_eq_single s₁]
    · simp
    · intro z _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [hcol]

end Papers.arxiv_2507_04015
