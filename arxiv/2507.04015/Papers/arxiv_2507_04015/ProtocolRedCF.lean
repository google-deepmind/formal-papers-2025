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

public import Papers.arxiv_2507_04015.KitaevSDPStrong
public import Papers.arxiv_2507_04015.BadProtocols

/-!
# Protocol 5: Reduction from Rabin OT to Strong Coin Flipping (`main.tex:559-574`)

Formalizes Protocol 5 (`protocol:RedRabinToCF`, `main.tex:559-570`), which reduces any Rabin
oblivious transfer protocol `P` to a balanced coin-flipping protocol `redRabinToCF P`, together
with its completeness proof (`redRabinToCF_complete`) and reusable unitary-embedding and
POVM-dilation helpers used in the cheating-Alice (`ProtocolRedCFAlice.lean`) and cheating-Bob /
Theorem 1.9 (`KitaevLowerBound.lean`) analyses.

## Main definitions

* `redRabinToCF`: Protocol 5 reducing an ROT protocol to balanced coin flipping.

## Main results

* `redRabinToCF_complete`: completeness of Protocol 5 (`IsROTComplete P → IsBalancedCFComplete`).
-/

public section

namespace Papers.arxiv_2507_04015

open Matrix Cslib.Quantum
open scoped Kronecker ComplexOrder MatrixOrder

/-! ### Auxiliary Involution, Unitary Embedding, and POVM-Dilation Contraction Helpers -/

/-- Self-inverse permutation on `Option Bool` mapping `none ↦ g`. -/
@[expose] def optBoolPerm : Option Bool → Equiv.Perm (Option Bool)
  | none => Equiv.refl _
  | some false => Equiv.swap none (some false)
  | some true => Equiv.swap none (some true)

/-- `optBoolPerm g` maps `none` to `g`. -/
theorem optBoolPerm_none (g : Option Bool) : optBoolPerm g none = g := by
  cases g with
  | none => rfl
  | some b => cases b <;> simp [optBoolPerm]

/-- `optBoolPerm g` is an involution. -/
theorem optBoolPerm_symm (g : Option Bool) : (optBoolPerm g).symm = optBoolPerm g := by
  cases g with
  | none => rfl
  | some b => cases b <;> simp [optBoolPerm]

/-- Applying `optBoolPerm g` twice is the identity. -/
theorem optBoolPerm_involutive (g x : Option Bool) : optBoolPerm g (optBoolPerm g x) = x := by
  cases g with
  | none => rfl
  | some b => cases b <;> simp [optBoolPerm]

/-- Self-inverse permutation on `Bool × Option Bool` mapping `(false, none) ↦ p`. -/
@[expose] def pairPerm (p : Bool × Option Bool) : Equiv.Perm (Bool × Option Bool) where
  toFun q := (xor q.1 p.1, optBoolPerm p.2 q.2)
  invFun q := (xor q.1 p.1, optBoolPerm p.2 q.2)
  left_inv q := by
    dsimp only
    apply Prod.ext
    · cases q.1 <;> cases p.1 <;> rfl
    · exact optBoolPerm_involutive p.2 q.2
  right_inv q := by
    dsimp only
    apply Prod.ext
    · cases q.1 <;> cases p.1 <;> rfl
    · exact optBoolPerm_involutive p.2 q.2

/-- `pairPerm p` maps `(false, none)` to `p`. -/
theorem pairPerm_default (p : Bool × Option Bool) : pairPerm p (false, none) = p := by
  rcases p with ⟨a, g⟩
  apply Prod.ext
  · cases a <;> rfl
  · exact optBoolPerm_none g

/-- `pairPerm p` is an involution. -/
theorem pairPerm_symm (p : Bool × Option Bool) : (pairPerm p).symm = pairPerm p := rfl

/-- Applying `pairPerm p` twice is the identity. -/
theorem pairPerm_involutive (p q : Bool × Option Bool) : pairPerm p (pairPerm p q) = q :=
  (pairPerm p).symm_apply_apply q

/-- `pairPerm p q = (false, none)` holds if and only if `q = p`. -/
theorem pairPerm_eq_default_iff (p q : Bool × Option Bool) :
    pairPerm p q = (false, none) ↔ q = p := by
  constructor
  · intro h
    have := congrArg (pairPerm p) h
    rw [pairPerm_involutive, pairPerm_default] at this
    exact this
  · rintro rfl
    have h := congrArg (pairPerm q) (pairPerm_default q)
    rw [pairPerm_involutive] at h
    exact h.symm

/-- Squared amplitude of `plusKet` on either basis state is `1/2`. -/
theorem norm_plusKet_sq (b : Bool) : ‖plusKet.ofLp b‖ ^ 2 = 1 / 2 := by
  simp only [plusKet_apply, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The trivial `Unit`-valued POVM equals `(POVM.basis).map (fun _ => ())`. -/
theorem povm_const_eq_basis_map (H : Type) [Fintype H] [DecidableEq H] :
    (POVM.const () : POVM Unit H) = (POVM.basis (ι := H)).map (fun _ => ()) := by
  ext ⟨⟩ i j
  have h1 : (POVM.const () : POVM Unit H).effect () = 1 := by
    have hs := (POVM.const () : POVM Unit H).sum_effect
    rwa [Fintype.sum_unique] at hs
  simp [h1, povm_basis_map_effect, Matrix.one_apply]

/-- Embed a unitary matrix `U` on `β` into `α ≃ β × γ` acting as identity on `γ`. -/
@[expose] noncomputable def embedUnitary {α β γ : Type} [DecidableEq γ]
    (e : α ≃ β × γ) (U : Matrix β β ℂ) : Matrix α α ℂ :=
  (U ⊗ₖ (1 : Matrix γ γ ℂ)).reindex e.symm e.symm

/-- Matrix entry formula for `embedUnitary`. -/
theorem embedUnitary_apply {α β γ : Type} [DecidableEq γ]
    (e : α ≃ β × γ) (U : Matrix β β ℂ) (x y : α) :
    embedUnitary e U x y = if (e x).2 = (e y).2 then U (e x).1 (e y).1 else 0 := by
  simp only [embedUnitary, reindex_apply, submatrix_apply, Equiv.symm_symm, kroneckerMap_apply,
    Matrix.one_apply]
  split_ifs <;> simp

/-- `embedUnitary e U` is unitary whenever `U` is unitary. -/
theorem embedUnitary_mem_unitaryGroup {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Finite γ] [DecidableEq γ]
    (e : α ≃ β × γ) {U : Matrix β β ℂ} (hU : U ∈ unitaryGroup β ℂ) :
    embedUnitary e U ∈ unitaryGroup α ℂ := by
  have : Fintype γ := Fintype.ofFinite γ
  rw [Matrix.mem_unitaryGroup_iff']
  ext x y
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, conjTranspose_apply,
    embedUnitary_apply, Matrix.one_apply]
  rw [← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type, Equiv.apply_symm_apply]
  have h1 : ∀ b' : β,
      (∑ c' : γ,
        star (if c' = (e x).2 then U b' (e x).1 else 0) *
          (if c' = (e y).2 then U b' (e y).1 else 0)) =
      if (e x).2 = (e y).2 then star (U b' (e x).1) * U b' (e y).1 else 0 := by
    intro b'
    rw [Finset.sum_eq_single (e x).2]
    · by_cases hc : (e x).2 = (e y).2 <;> simp [hc]
    · intro c' _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp_rw [h1]
  by_cases hc : (e x).2 = (e y).2
  · simp only [hc, ↓reduceIte]
    have hmul := congrFun (congrFun hU' (e x).1) (e y).1
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] at hmul
    rw [hmul]
    by_cases hb : (e x).1 = (e y).1
    · have hxy : x = y := e.injective (Prod.ext hb hc)
      simp [hxy]
    · have hxy : x ≠ y := fun h => hb (by rw [h])
      simp [hb, hxy]
  · have hxy : x ≠ y := fun h => hc (by rw [h])
    simp [hc, hxy]

/-- Entrywise action of `liftA U` on a tripartite state. -/
theorem applyMat_liftA_apply {A M B : Type} [Fintype A] [Fintype M]
    [Fintype B] [DecidableEq B] (U : Matrix (A × M) (A × M) ℂ)
    (ψ : EuclideanSpace ℂ (A × (M × B))) (a : A) (m : M) (b : B) :
    (applyMat (liftA U) ψ).ofLp (a, m, b) =
      ∑ a' : A, ∑ m' : M, U (a, m) (a', m') * ψ.ofLp (a', m', b) := by
  simp only [applyMat_apply, mulVec, dotProduct, liftA_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun m' _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro b' _ hb'; simp [Ne.symm hb']
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Entrywise action of `liftB U` on a tripartite state. -/
theorem applyMat_liftB_apply {A M B : Type} [Fintype A] [DecidableEq A] [Fintype M]
    [Fintype B] (U : Matrix (M × B) (M × B) ℂ)
    (ψ : EuclideanSpace ℂ (A × (M × B))) (a : A) (m : M) (b : B) :
    (applyMat (liftB U) ψ).ofLp (a, m, b) =
      ∑ m' : M, ∑ b' : B, U (m, b) (m', b') * ψ.ofLp (a, m', b') := by
  simp only [applyMat_apply, mulVec, dotProduct, liftB_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · simp
  · intro a' _ ha'; simp [Ne.symm ha']
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Entrywise action of `liftA (embedUnitary e U)` on a tripartite state. -/
theorem applyMat_liftA_embedUnitary {A M B β γ : Type}
    [Fintype A] [Fintype M] [Fintype B] [DecidableEq B]
    [Fintype β] [Finite γ] [DecidableEq γ]
    (e : (A × M) ≃ β × γ) (U : Matrix β β ℂ)
    (ψ : EuclideanSpace ℂ (A × (M × B))) (a : A) (m : M) (b : B) :
    (applyMat (liftA (embedUnitary e U)) ψ).ofLp (a, m, b) =
      ∑ x' : β, U (e (a, m)).1 x' *
        ψ.ofLp ((e.symm (x', (e (a, m)).2)).1, (e.symm (x', (e (a, m)).2)).2, b) := by
  have : Fintype γ := Fintype.ofFinite γ
  rw [applyMat_liftA_apply, ← Fintype.sum_prod_type', ← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type, embedUnitary_apply]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single (e (a, m)).2]
  · simp
  · intro c' _ hne; simp [Ne.symm hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Entrywise action of `liftB (embedUnitary e U)` on a tripartite state. -/
theorem applyMat_liftB_embedUnitary {A M B β γ : Type}
    [Fintype A] [DecidableEq A] [Fintype M] [Fintype B]
    [Fintype β] [Finite γ] [DecidableEq γ]
    (e : (M × B) ≃ β × γ) (U : Matrix β β ℂ)
    (ψ : EuclideanSpace ℂ (A × (M × B))) (a : A) (m : M) (b : B) :
    (applyMat (liftB (embedUnitary e U)) ψ).ofLp (a, m, b) =
      ∑ x' : β, U (e (m, b)).1 x' *
        ψ.ofLp (a, (e.symm (x', (e (m, b)).2)).1, (e.symm (x', (e (m, b)).2)).2) := by
  have : Fintype γ := Fintype.ofFinite γ
  rw [applyMat_liftB_apply, ← Fintype.sum_prod_type', ← e.symm.sum_comp]
  simp only [Fintype.sum_prod_type, embedUnitary_apply]
  refine Finset.sum_congr rfl fun x' _ => ?_
  rw [Finset.sum_eq_single (e (m, b)).2]
  · simp
  · intro c' _ hne; simp [Ne.symm hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Left-cancellation `(liftA U)ᴴ * liftA U * X = X` for unitary `U` without requiring
`DecidableEq (A × (M × B))`. -/
theorem liftA_mul_conjTranspose_cancel {A M B : Type}
    [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    (U : Matrix (A × M) (A × M) ℂ) (hU : U ∈ unitaryGroup (A × M) ℂ)
    (X : Matrix (A × (M × B)) (A × (M × B)) ℂ) :
    (liftA U)ᴴ * liftA U * X = X := by
  have hU' : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hmul : (liftA U)ᴴ * liftA U =
      (1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ (1 : Matrix B B ℂ)) := by
    ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, liftA_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply]
    have h1 : ∀ a' m',
        (∑ b' : B, star (if b' = b₁ then U (a', m') (a₁, m₁) else 0) *
          (if b' = b₂ then U (a', m') (a₂, m₂) else 0)) =
        if b₁ = b₂ then star (U (a', m') (a₁, m₁)) * U (a', m') (a₂, m₂) else 0 := by
      intro a' m'
      rw [Finset.sum_eq_single b₁]
      · by_cases hb : b₁ = b₂ <;> simp [hb]
      · intro b' _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [h1]
    by_cases hb : b₁ = b₂
    · simp only [hb, ↓reduceIte, mul_one]
      have h := congrFun (congrFun hU' (a₁, m₁)) (a₂, m₂)
      simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
        Matrix.one_apply, Prod.mk.injEq] at h
      rw [h]
      by_cases ha : a₁ = a₂ <;> by_cases hm : m₁ = m₂ <;> simp [ha, hm]
    · simp [hb]
  rw [hmul]
  ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single m₁]
    · rw [Finset.sum_eq_single b₁]
      · simp
      · intro z _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro z _ hne; simp [Ne.symm hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Left-cancellation `(liftB V)ᴴ * liftB V * X = X` for unitary `V` without requiring
`DecidableEq (A × (M × B))`. -/
theorem liftB_mul_conjTranspose_cancel {A M B : Type}
    [Fintype A] [DecidableEq A] [Fintype M] [DecidableEq M] [Fintype B] [DecidableEq B]
    (V : Matrix (M × B) (M × B) ℂ) (hV : V ∈ unitaryGroup (M × B) ℂ)
    (X : Matrix (A × (M × B)) (A × (M × B)) ℂ) :
    (liftB V)ᴴ * liftB V * X = X := by
  have hV' : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hmul : (liftB V)ᴴ * liftB V =
      (1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix M M ℂ) ⊗ₖ (1 : Matrix B B ℂ)) := by
    ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
    simp only [Matrix.mul_apply, conjTranspose_apply, liftB_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single a₁]
    · by_cases ha : a₁ = a₂
      · simp only [ha, ↓reduceIte, one_mul]
        have h := congrFun (congrFun hV' (m₁, b₁)) (m₂, b₂)
        simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
          Matrix.one_apply, Prod.mk.injEq] at h
        rw [h]
        by_cases hm : m₁ = m₂ <;> by_cases hb : b₁ = b₂ <;> simp [hm, hb]
      · simp [ha]
    · intro a' _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hmul]
  ext ⟨a₁, m₁, b₁⟩ ⟨a₂, m₂, b₂⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single m₁]
    · rw [Finset.sum_eq_single b₁]
      · simp
      · intro z _ hne; simp [Ne.symm hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro z _ hne; simp [Ne.symm hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · intro z _ hne; simp [Ne.symm hne]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- Contraction of two POVM-dilation amplitudes over the dilated Hilbert space reproduces the
POVM effect matrix. -/
theorem sum_povmDilation_mul_star {Out H : Type} [Fintype Out]
    [Fintype H] [DecidableEq H] (M : POVM Out H) (o₀ : Out) (o : Out)
    (f₁ f₂ : H → ℂ) :
    (∑ h : H, (∑ h₁ : H, povmDilationUnitary M o₀ (h, o) (h₁, o₀) * f₁ h₁) *
      star (∑ h₂ : H, povmDilationUnitary M o₀ (h, o) (h₂, o₀) * f₂ h₂)) =
    ∑ h₁ : H, ∑ h₂ : H, M.effect o h₂ h₁ * (f₁ h₁ * star (f₂ h₂)) := by
  simp_rw [povmDilationUnitary_apply_default, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h₂ _ => ?_
  have hK_herm : (CFC.sqrt (M.effect o))ᴴ = CFC.sqrt (M.effect o) :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M.effect o))).1.eq
  have hK_sq : (CFC.sqrt (M.effect o))ᴴ * CFC.sqrt (M.effect o) = M.effect o := by
    rw [hK_herm]
    exact CFC.sqrt_mul_sqrt_self (M.effect o)
      (Matrix.nonneg_iff_posSemidef.mpr (M.posSemidef o))
  have hent := congrFun (congrFun hK_sq h₂) h₁
  simp only [Matrix.mul_apply, conjTranspose_apply] at hent
  rw [← hent, Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ => by ring

/-- Squared-norm contraction for a POVM dilation reproduces the POVM Born-rule expectation. -/
theorem sum_povmDilation_norm_sq {Out H : Type} [Fintype Out]
    [Fintype H] [DecidableEq H] (M : POVM Out H) (o₀ : Out) (o : Out) (f : H → ℂ) :
    (∑ h : H, ‖∑ h₁ : H, povmDilationUnitary M o₀ (h, o) (h₁, o₀) * f h₁‖ ^ 2) =
    (∑ h₁ : H, ∑ h₂ : H, M.effect o h₂ h₁ * (f h₁ * star (f h₂))).re := by
  have hre : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hre, ← Complex.re_sum]
  rw [sum_povmDilation_mul_star]

/-! ### Protocol 5: Coin Flipping from Rabin Oblivious Transfer (`main.tex:559-570`) -/

/-- Alice's private Hilbert space in Protocol 5: `(P.A, (ĝ, a_b))`. -/
abbrev RedCFA (P : ROTProtocol) : Type := P.A × (Option Bool × Bool)

/-- Message Hilbert space in Protocol 5: `((P.M, m_b), (m_a, m_g))`. -/
abbrev RedCFM (P : ROTProtocol) : Type := (P.M × Bool) × (Bool × Option Bool)

/-- Bob's private Hilbert space in Protocol 5: `((P.B, m_trash), ((y, b_coin), (b_a, b_g)))`. -/
abbrev RedCFB (P : ROTProtocol) : Type :=
  (P.B × P.M) × ((Bool × Bool) × (Bool × Option Bool))

/-- Bob's consistency check on `(y, a, ĝ)` in Protocol 5 (`main.tex:566, 855`). -/
@[expose] def redCFConsistent (y a : Bool) (g : Option Bool) : Bool :=
  (a == false && g == some y) || (a == true && g == none)

/-- Alice's classical output map in Protocol 5: `some (a ⊕ b)`. -/
@[expose] def redCFAliceOut {P : ROTProtocol} : RedCFA P → Option Bool
  | (_, (g, b)) => some (xor (assertBit g) b)

theorem redCFAliceOut_apply {P : ROTProtocol} (a : P.A) (g : Option Bool) (b : Bool) :
    redCFAliceOut (P := P) (a, (g, b)) = some (xor (assertBit g) b) := rfl

/-- Bob's classical output map in Protocol 5: `some (a ⊕ b)` if consistent, else `none` (abort). -/
@[expose] def redCFBobOut {P : ROTProtocol} : RedCFB P → Option Bool
  | (_, ((y, b), (a, g))) => if redCFConsistent y a g then some (xor a b) else none

/-- Equivalence isolating `(P.A, P.M)` inside `RedCFA P × RedCFM P`. -/
@[expose, simps] def redEquivAM (P : ROTProtocol) :
    (RedCFA P × RedCFM P) ≃ (P.A × P.M) × ((Option Bool × Bool) × (Bool × (Bool × Option Bool)))
    where
  toFun p := ((p.1.1, p.2.1.1), (p.1.2, (p.2.1.2, p.2.2)))
  invFun q := ((q.1.1, q.2.1), ((q.1.2, q.2.2.1), q.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence isolating `(P.A, Option Bool)` inside `RedCFA P × RedCFM P`. -/
@[expose, simps] def redEquivADil (P : ROTProtocol) :
    (RedCFA P × RedCFM P) ≃ (P.A × Option Bool) × (Bool × RedCFM P) where
  toFun p := ((p.1.1, p.1.2.1), (p.1.2.2, p.2))
  invFun q := ((q.1.1, (q.1.2, q.2.1)), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Alice's final classical round permutation: copy `m_b` into `a_b` and send `(a, ĝ)`. -/
@[expose] def redPermA2 (P : ROTProtocol) : Equiv.Perm (RedCFA P × RedCFM P) where
  toFun p :=
    let ((aP, (g, a_b)), ((mP, m_b), m_ag)) := p
    ((aP, (g, xor a_b m_b)), ((mP, m_b), pairPerm (assertBit g, g) m_ag))
  invFun p :=
    let ((aP, (g, a_b)), ((mP, m_b), m_ag)) := p
    ((aP, (g, xor a_b m_b)), ((mP, m_b), pairPerm (assertBit g, g) m_ag))
  left_inv p := by
    rcases p with ⟨⟨aP, g, a_b⟩, ⟨⟨mP, m_b⟩, m_ag⟩⟩
    dsimp only
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (Prod.ext rfl ?_)
    · cases a_b <;> cases m_b <;> rfl
    · rw [← pairPerm_symm (assertBit g, g)]
      exact (pairPerm (assertBit g, g)).symm_apply_apply m_ag
  right_inv p := by
    rcases p with ⟨⟨aP, g, a_b⟩, ⟨⟨mP, m_b⟩, m_ag⟩⟩
    dsimp only
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl ?_)) (Prod.ext rfl ?_)
    · cases a_b <;> cases m_b <;> rfl
    · rw [← pairPerm_symm (assertBit g, g)]
      exact (pairPerm (assertBit g, g)).apply_symm_apply m_ag

/-- Equivalence isolating `(P.M, P.B)` inside `RedCFM P × RedCFB P`. -/
@[expose, simps] def redEquivMB (P : ROTProtocol) :
    (RedCFM P × RedCFB P) ≃
      (P.M × P.B) × ((Bool × (Bool × Option Bool)) × (P.M × ((Bool × Bool) × (Bool × Option Bool))))
    where
  toFun p := ((p.1.1.1, p.2.1.1), ((p.1.1.2, p.1.2), (p.2.1.2, p.2.2)))
  invFun q := (((q.1.1, q.2.1.1), q.2.1.2), ((q.1.2, q.2.2.1), q.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bob's post-subroutine swap moving `P.M` into `m_trash` and refreshing `P.M` to `P.initM`. -/
@[expose] def redPermSwapM (P : ROTProtocol) : Equiv.Perm (RedCFM P × RedCFB P) where
  toFun p :=
    let (((mP, m_b), m_ag), ((bP, m_t), rest)) := p
    (((m_t, m_b), m_ag), ((bP, mP), rest))
  invFun p :=
    let (((mP, m_b), m_ag), ((bP, m_t), rest)) := p
    (((m_t, m_b), m_ag), ((bP, mP), rest))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence isolating `(P.B, Bool)` inside `RedCFM P × RedCFB P`. -/
@[expose, simps] def redEquivBDil (P : ROTProtocol) :
    (RedCFM P × RedCFB P) ≃
      (P.B × Bool) × ((RedCFM P × P.M) × (Bool × (Bool × Option Bool))) where
  toFun p := ((p.2.1.1, p.2.2.1.1), ((p.1, p.2.1.2), (p.2.2.1.2, p.2.2.2)))
  invFun q := (q.2.1.1, ((q.1.1, q.2.1.2), ((q.1.2, q.2.2.1), q.2.2.2)))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Bob's classical coin-send permutation copying `b_c` into `m_b`. -/
@[expose] def redPermBCoin (P : ROTProtocol) : Equiv.Perm (RedCFM P × RedCFB P) where
  toFun p :=
    let (((mP, m_b), m_ag), ((bP, m_t), ((y, b_c), b_ag))) := p
    (((mP, xor m_b b_c), m_ag), ((bP, m_t), ((y, b_c), b_ag)))
  invFun p :=
    let (((mP, m_b), m_ag), ((bP, m_t), ((y, b_c), b_ag))) := p
    (((mP, xor m_b b_c), m_ag), ((bP, m_t), ((y, b_c), b_ag)))
  left_inv p := by
    rcases p with ⟨⟨⟨mP, m_b⟩, m_ag⟩, ⟨⟨bP, m_t⟩, ⟨⟨y, b_c⟩, b_ag⟩⟩⟩
    dsimp only
    refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
    cases m_b <;> cases b_c <;> rfl
  right_inv p := by
    rcases p with ⟨⟨⟨mP, m_b⟩, m_ag⟩, ⟨⟨bP, m_t⟩, ⟨⟨y, b_c⟩, b_ag⟩⟩⟩
    dsimp only
    refine Prod.ext (Prod.ext (Prod.ext rfl ?_) rfl) rfl
    cases m_b <;> cases b_c <;> rfl

/-- Bob's final classical receive permutation copying `m_ag` into `b_ag`. -/
@[expose] def redPermB2 (P : ROTProtocol) : Equiv.Perm (RedCFM P × RedCFB P) where
  toFun p :=
    let ((mMb, m_ag), (bm, (yb, b_ag))) := p
    ((mMb, m_ag), (bm, (yb, pairPerm m_ag b_ag)))
  invFun p :=
    let ((mMb, m_ag), (bm, (yb, b_ag))) := p
    ((mMb, m_ag), (bm, (yb, pairPerm m_ag b_ag)))
  left_inv p := by
    rcases p with ⟨⟨mMb, m_ag⟩, ⟨bm, ⟨yb, b_ag⟩⟩⟩
    dsimp only
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    rw [← pairPerm_symm m_ag]
    exact (pairPerm m_ag).symm_apply_apply b_ag
  right_inv p := by
    rcases p with ⟨⟨mMb, m_ag⟩, ⟨bm, ⟨yb, b_ag⟩⟩⟩
    dsimp only
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl ?_))
    rw [← pairPerm_symm m_ag]
    exact (pairPerm m_ag).apply_symm_apply b_ag

/-- Alice's round-`k` unitary in Protocol 5. -/
@[expose] noncomputable def redUnitaryA (P : ROTProtocol) (k : Fin (P.rounds + 2)) :
    Matrix (RedCFA P × RedCFM P) (RedCFA P × RedCFM P) ℂ :=
  if hk : k.1 < P.rounds then
    embedUnitary (redEquivAM P) (P.unitaryA ⟨k.1, hk⟩)
  else if k.1 = P.rounds then
    embedUnitary (redEquivADil P) (povmDilationUnitary P.measA none)
  else
    permUnitary (redPermA2 P)

theorem redUnitaryA_eq (P : ROTProtocol) (k : Fin (P.rounds + 2)) :
    redUnitaryA P k =
      if hk : k.1 < P.rounds then
        embedUnitary (redEquivAM P) (P.unitaryA ⟨k.1, hk⟩)
      else if k.1 = P.rounds then
        embedUnitary (redEquivADil P) (povmDilationUnitary P.measA none)
      else
        permUnitary (redPermA2 P) := rfl

/-- Bob's round-`k` unitary in Protocol 5. -/
@[expose] noncomputable def redUnitaryB (P : ROTProtocol) (k : Fin (P.rounds + 2)) :
    Matrix (RedCFM P × RedCFB P) (RedCFM P × RedCFB P) ℂ :=
  if hk : k.1 < P.rounds then
    if k.1 + 1 = P.rounds then
      permUnitary (redPermSwapM P) * embedUnitary (redEquivMB P) (P.unitaryB ⟨k.1, hk⟩)
    else
      embedUnitary (redEquivMB P) (P.unitaryB ⟨k.1, hk⟩)
  else if k.1 = P.rounds then
    permUnitary (redPermBCoin P) * embedUnitary (redEquivBDil P) (povmDilationUnitary P.measB false)
  else
    permUnitary (redPermB2 P)

theorem redUnitaryB_eq (P : ROTProtocol) (k : Fin (P.rounds + 2)) :
    redUnitaryB P k =
      if hk : k.1 < P.rounds then
        if k.1 + 1 = P.rounds then
          permUnitary (redPermSwapM P) * embedUnitary (redEquivMB P) (P.unitaryB ⟨k.1, hk⟩)
        else
          embedUnitary (redEquivMB P) (P.unitaryB ⟨k.1, hk⟩)
      else if k.1 = P.rounds then
        permUnitary (redPermBCoin P) *
          embedUnitary (redEquivBDil P) (povmDilationUnitary P.measB false)
      else
        permUnitary (redPermB2 P) := rfl

/-- Unitarity of Alice's round-`k` operator in Protocol 5. -/
theorem redUnitaryA_mem (P : ROTProtocol) (k : Fin (P.rounds + 2)) :
    redUnitaryA P k ∈ unitaryGroup (RedCFA P × RedCFM P) ℂ := by
  dsimp only [redUnitaryA]
  split_ifs with hk hkr
  · exact embedUnitary_mem_unitaryGroup _ (P.unitaryA_mem ⟨k.1, hk⟩)
  · exact embedUnitary_mem_unitaryGroup _ (povmDilationUnitary_mem_unitaryGroup P.measA none)
  · exact permUnitary_mem_unitaryGroup _

/-- Unitarity of Bob's round-`k` operator in Protocol 5. -/
theorem redUnitaryB_mem (P : ROTProtocol) (k : Fin (P.rounds + 2)) :
    redUnitaryB P k ∈ unitaryGroup (RedCFM P × RedCFB P) ℂ := by
  dsimp only [redUnitaryB]
  split_ifs with hk hlast hkr
  · exact mul_mem (permUnitary_mem_unitaryGroup _)
      (embedUnitary_mem_unitaryGroup _ (P.unitaryB_mem ⟨k.1, hk⟩))
  · exact embedUnitary_mem_unitaryGroup _ (P.unitaryB_mem ⟨k.1, hk⟩)
  · exact mul_mem (permUnitary_mem_unitaryGroup _)
      (embedUnitary_mem_unitaryGroup _ (povmDilationUnitary_mem_unitaryGroup P.measB false))
  · exact permUnitary_mem_unitaryGroup _

/-- Protocol 5 (`protocol:RedRabinToCF`, `main.tex:559-570`): reduction from any Rabin oblivious
transfer protocol `P` to a balanced coin-flipping protocol. -/
@[expose] noncomputable def redRabinToCF (P : ROTProtocol) : CFProtocol where
  A := RedCFA P
  M := RedCFM P
  B := RedCFB P
  rounds := P.rounds + 2
  initA := prodState P.initA (basisKet (none, false))
  initA_norm := by rw [norm_prodState, P.initA_norm, norm_basisKet, mul_one]
  initM := prodState (prodState P.initM (basisKet false)) (basisKet (false, none))
  initM_norm := by
    simp only [norm_prodState, P.initM_norm, norm_basisKet, mul_one]
  initB := prodState (prodState P.initB P.initM)
    (prodState (prodState (basisKet false) plusKet) (basisKet (false, none)))
  initB_norm := by
    simp only [norm_prodState, P.initB_norm, P.initM_norm, norm_basisKet, norm_plusKet, mul_one]
  unitaryA := redUnitaryA P
  unitaryA_mem := redUnitaryA_mem P
  unitaryB := redUnitaryB P
  unitaryB_mem := redUnitaryB_mem P
  measA := (POVM.basis (ι := RedCFA P)).map redCFAliceOut
  measB := (POVM.basis (ι := RedCFB P)).map redCFBobOut

/-! ### Round-Tracking Invariants and Completeness of Protocol 5 -/

/-- Initial global pure state of Protocol 5 typed over `RedCFA P × (RedCFM P × RedCFB P)`. -/
@[expose] noncomputable def redInitState (P : ROTProtocol) :
    EuclideanSpace ℂ (RedCFA P × (RedCFM P × RedCFB P)) :=
  prodState (prodState P.initA (basisKet (none, false)))
    (prodState (prodState (prodState P.initM (basisKet false)) (basisKet (false, none)))
      (prodState (prodState P.initB P.initM)
        (prodState (prodState (basisKet false) plusKet) (basisKet (false, none)))))

private theorem redRabinToCF_honest_after_subroutine (P : ROTProtocol)
    (a : P.A) (g : Option Bool) (a_b : Bool) (m : P.M) (m_b : Bool)
    (m_ag : Bool × Option Bool) (b : P.B) (m_t : P.M) (y b_c : Bool)
    (b_ag : Bool × Option Bool) :
    (runRounds P.rounds
      (fun i => redUnitaryA P ⟨i.1, by omega⟩)
      (fun i => redUnitaryB P ⟨i.1, by omega⟩)
      (redInitState P)).ofLp ((a, (g, a_b)), (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag)))) =
      P.finalState.ofLp (a, m_t, b) * P.initM.ofLp m *
        (if g = none ∧ a_b = false ∧ m_b = false ∧ m_ag = (false, none) ∧
            y = false ∧ b_ag = (false, none)
         then plusKet.ofLp b_c else 0) := by
  let aux : Option Bool → Bool → Bool → (Bool × Option Bool) → Bool → Bool →
      (Bool × Option Bool) → ℂ :=
    fun g a_b m_b m_ag y b_c b_ag =>
      if g = none ∧ a_b = false ∧ m_b = false ∧ m_ag = (false, none) ∧
         y = false ∧ b_ag = (false, none)
      then plusKet.ofLp b_c else 0
  have hpre : ∀ (k : ℕ) (hk : k ≤ P.rounds),
      ∀ (a : P.A) (g : Option Bool) (a_b : Bool) (m : P.M) (m_b : Bool)
        (m_ag : Bool × Option Bool) (b : P.B) (m_t : P.M) (y b_c : Bool)
        (b_ag : Bool × Option Bool),
        (runRounds k
          (fun i => redUnitaryA P ⟨i.1, by omega⟩)
          (fun i => redUnitaryB P ⟨i.1, by omega⟩)
          (redInitState P)).ofLp
            ((a, (g, a_b)), (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag)))) =
        if k = P.rounds ∧ 0 < P.rounds then
          (runRounds k (fun i => P.unitaryA ⟨i.1, by omega⟩) (fun i => P.unitaryB ⟨i.1, by omega⟩)
            P.initState).ofLp (a, m_t, b) * P.initM.ofLp m * aux g a_b m_b m_ag y b_c b_ag
        else
          (runRounds k (fun i => P.unitaryA ⟨i.1, by omega⟩) (fun i => P.unitaryB ⟨i.1, by omega⟩)
            P.initState).ofLp (a, m, b) * P.initM.ofLp m_t * aux g a_b m_b m_ag y b_c b_ag := by
    intro k
    induction k with
    | zero =>
      intro _ a g a_b m m_b m_ag b m_t y b_c b_ag
      rw [runRounds_zero, runRounds_zero, P.initState_eq]
      simp only [redInitState, prodState_apply, basisKet_apply, aux]
      split_ifs <;> simp_all <;> ring
    | succ k ih =>
      intro hk a g a_b m m_b m_ag b m_t y b_c b_ag
      have hklt : k < P.rounds := hk
      have hne : ¬ (k = P.rounds ∧ 0 < P.rounds) := by omega
      have hprev := ih (Nat.le_of_succ_le hk)
      simp only [hne, ↓reduceIte] at hprev
      rw [runRounds_succ, runRounds_succ]
      simp only [Fin.val_last, Fin.val_castSucc]
      have hUA : redUnitaryA P ⟨k, by omega⟩ =
          embedUnitary (redEquivAM P) (P.unitaryA ⟨k, hklt⟩) := by
        simp only [redUnitaryA, hklt, ↓reduceDIte]
      have hstepA : ∀ (a₁ : P.A) (m₁ : P.M) (b₁ : P.B) (m_t₁ : P.M),
          (applyMat (liftA (redUnitaryA P ⟨k, by omega⟩))
            (runRounds k (fun i => redUnitaryA P ⟨i.1, by omega⟩)
              (fun i => redUnitaryB P ⟨i.1, by omega⟩)
              (redInitState P))).ofLp
              ((a₁, (g, a_b)), (((m₁, m_b), m_ag), ((b₁, m_t₁), ((y, b_c), b_ag)))) =
          (applyMat (liftA (P.unitaryA ⟨k, hklt⟩))
            (runRounds k (fun i => P.unitaryA ⟨i.1, by omega⟩)
              (fun i => P.unitaryB ⟨i.1, by omega⟩) P.initState)).ofLp (a₁, m₁, b₁) *
            P.initM.ofLp m_t₁ * aux g a_b m_b m_ag y b_c b_ag := by
        intro a₁ m₁ b₁ m_t₁
        rw [hUA, applyMat_liftA_embedUnitary]
        simp only [redEquivAM, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
        simp_rw [hprev]
        rw [applyMat_liftA_apply, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m' _ => by ring
      have hstepB_inner : ∀ (m₁ : P.M) (m_t₁ : P.M),
          (applyMat (liftB (embedUnitary (redEquivMB P) (P.unitaryB ⟨k, hklt⟩)))
            (applyMat (liftA (redUnitaryA P ⟨k, by omega⟩))
              (runRounds k (fun i => redUnitaryA P ⟨i.1, by omega⟩)
                (fun i => redUnitaryB P ⟨i.1, by omega⟩)
                (redInitState P)))).ofLp
              ((a, (g, a_b)), (((m₁, m_b), m_ag), ((b, m_t₁), ((y, b_c), b_ag)))) =
          (applyMat (liftB (P.unitaryB ⟨k, hklt⟩))
            (applyMat (liftA (P.unitaryA ⟨k, hklt⟩))
              (runRounds k (fun i => P.unitaryA ⟨i.1, by omega⟩)
                (fun i => P.unitaryB ⟨i.1, by omega⟩) P.initState))).ofLp (a, m₁, b) *
            P.initM.ofLp m_t₁ * aux g a_b m_b m_ag y b_c b_ag := by
        intro m₁ m_t₁
        rw [applyMat_liftB_embedUnitary]
        simp only [redEquivMB, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
        simp_rw [hstepA]
        rw [applyMat_liftB_apply, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m' _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b' _ => by ring
      by_cases hlast : k + 1 = P.rounds
      · have hpos : 0 < P.rounds := by omega
        simp only [hlast, hpos, and_self, ↓reduceIte]
        have hUB : redUnitaryB P ⟨k, by omega⟩ =
            permUnitary (redPermSwapM P) *
              embedUnitary (redEquivMB P) (P.unitaryB ⟨k, hklt⟩) := by
          simp only [redUnitaryB, hklt, hlast, ↓reduceDIte, ↓reduceIte]
        rw [hUB, liftB_mul, applyMat_mul, applyMat_liftB_permUnitary_apply]
        exact hstepB_inner m_t m
      · have hne' : ¬ (k + 1 = P.rounds ∧ 0 < P.rounds) := fun h => hlast h.1
        simp only [hne', ↓reduceIte]
        have hUB : redUnitaryB P ⟨k, by omega⟩ =
            embedUnitary (redEquivMB P) (P.unitaryB ⟨k, hklt⟩) := by
          simp only [redUnitaryB, hklt, hlast, ↓reduceDIte, ↓reduceIte]
        rw [hUB]
        exact hstepB_inner m m_t
  have h0 := hpre P.rounds le_rfl a g a_b m m_b m_ag b m_t y b_c b_ag
  have hfin : runRounds P.rounds (fun i => P.unitaryA ⟨i.1, i.2⟩)
      (fun i => P.unitaryB ⟨i.1, i.2⟩) P.initState = P.finalState := by
    rw [P.finalState_eq]
  rw [hfin] at h0
  by_cases hpos : 0 < P.rounds
  · simpa [hpos, aux] using h0
  · have hR0 : P.rounds = 0 := Nat.eq_zero_of_not_pos hpos
    simp only [hpos, and_false, ↓reduceIte] at h0
    have hst : P.finalState = prodState P.initA (prodState P.initM P.initB) := by
      rw [P.finalState_eq, P.initState_eq, runRounds_cast hR0, runRounds_zero]
    rw [h0, hst]
    simp only [prodState_apply, aux]; ring

private theorem redRabinToCF_finalState_apply (P : ROTProtocol)
    (a : P.A) (g : Option Bool) (a_b : Bool) (m : P.M) (m_b : Bool)
    (m_ag : Bool × Option Bool) (b : P.B) (m_t : P.M) (y b_c : Bool)
    (b_ag : Bool × Option Bool) :
    (runRounds (P.rounds + 2) (redUnitaryA P) (redUnitaryB P) (redInitState P)).ofLp
        ((a, (g, a_b)), (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag)))) =
      (if a_b = b_c ∧ m_b = b_c ∧ m_ag = (assertBit g, g) ∧ b_ag = (assertBit g, g) then
        plusKet.ofLp b_c * P.initM.ofLp m *
          ∑ a' : P.A, ∑ b' : P.B,
            povmDilationUnitary P.measA none (a, g) (a', none) *
            povmDilationUnitary P.measB false (b, y) (b', false) *
            P.finalState.ofLp (a', m_t, b')
       else 0) := by
  let ψ_P := runRounds P.rounds
    (fun i => redUnitaryA P ⟨i.1, by omega⟩)
    (fun i => redUnitaryB P ⟨i.1, by omega⟩) (redInitState P)
  let ψ_1 := applyMat (liftB (redUnitaryB P ⟨P.rounds, by omega⟩))
    (applyMat (liftA (redUnitaryA P ⟨P.rounds, by omega⟩)) ψ_P)
  have hfin : runRounds (P.rounds + 2) (redUnitaryA P) (redUnitaryB P) (redInitState P) =
      applyMat (liftB (redUnitaryB P ⟨P.rounds + 1, by omega⟩))
        (applyMat (liftA (redUnitaryA P ⟨P.rounds + 1, by omega⟩)) ψ_1) := by
    rw [runRounds_succ, runRounds_succ]; rfl
  have hψP := redRabinToCF_honest_after_subroutine P
  have hstep1A : ∀ (a₁ : P.A) (g₁ : Option Bool) (a_b₁ : Bool) (m₁ : P.M) (m_b₁ : Bool)
      (m_ag₁ : Bool × Option Bool) (b₁ : P.B) (m_t₁ : P.M) (y₁ b_c₁ : Bool)
      (b_ag₁ : Bool × Option Bool),
      (applyMat (liftA (redUnitaryA P ⟨P.rounds, by omega⟩)) ψ_P).ofLp
        ((a₁, (g₁, a_b₁)), (((m₁, m_b₁), m_ag₁), ((b₁, m_t₁), ((y₁, b_c₁), b_ag₁)))) =
      if a_b₁ = false ∧ m_b₁ = false ∧ m_ag₁ = (false, none) ∧
         y₁ = false ∧ b_ag₁ = (false, none) then
        plusKet.ofLp b_c₁ * P.initM.ofLp m₁ *
          ∑ a' : P.A, povmDilationUnitary P.measA none (a₁, g₁) (a', none) *
            P.finalState.ofLp (a', m_t₁, b₁)
      else 0 := by
    intro a₁ g₁ a_b₁ m₁ m_b₁ m_ag₁ b₁ m_t₁ y₁ b_c₁ b_ag₁
    have hUA : redUnitaryA P ⟨P.rounds, by omega⟩ =
        embedUnitary (redEquivADil P) (povmDilationUnitary P.measA none) := by
      simp [redUnitaryA]
    rw [hUA, applyMat_liftA_embedUnitary]
    simp only [redEquivADil, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    dsimp only [ψ_P]
    simp_rw [hψP]
    by_cases hcond : a_b₁ = false ∧ m_b₁ = false ∧ m_ag₁ = (false, none) ∧
        y₁ = false ∧ b_ag₁ = (false, none)
    · simp only [hcond, and_true, ↓reduceIte]
      have hg : ∀ a' : P.A,
          (∑ g' : Option Bool,
            povmDilationUnitary P.measA none (a₁, g₁) (a', g') *
              (P.finalState.ofLp (a', m_t₁, b₁) * P.initM.ofLp m₁ *
                if g' = none then plusKet.ofLp b_c₁ else 0)) =
          plusKet.ofLp b_c₁ * P.initM.ofLp m₁ *
            (povmDilationUnitary P.measA none (a₁, g₁) (a', none) *
              P.finalState.ofLp (a', m_t₁, b₁)) := by
        intro a'
        rw [Finset.sum_eq_single none]
        · simp only [↓reduceIte]; ring
        · intro g' _ hne; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hg, ← Finset.mul_sum]
    · conv_rhs => simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun a' _ => Finset.sum_eq_zero fun g' _ => ?_
      have hfalse : ¬ (g' = none ∧ a_b₁ = false ∧ m_b₁ = false ∧ m_ag₁ = (false, none) ∧
          y₁ = false ∧ b_ag₁ = (false, none)) := fun h => hcond h.2
      simp only [hfalse, ↓reduceIte, mul_zero]
  have hstep1 : ∀ (a₁ : P.A) (g₁ : Option Bool) (a_b₁ : Bool) (m₁ : P.M) (m_b₁ : Bool)
      (m_ag₁ : Bool × Option Bool) (b₁ : P.B) (m_t₁ : P.M) (y₁ b_c₁ : Bool)
      (b_ag₁ : Bool × Option Bool),
      ψ_1.ofLp ((a₁, (g₁, a_b₁)), (((m₁, m_b₁), m_ag₁), ((b₁, m_t₁), ((y₁, b_c₁), b_ag₁)))) =
      if a_b₁ = false ∧ m_b₁ = b_c₁ ∧ m_ag₁ = (false, none) ∧ b_ag₁ = (false, none) then
        plusKet.ofLp b_c₁ * P.initM.ofLp m₁ *
          ∑ a' : P.A, ∑ b' : P.B,
            povmDilationUnitary P.measA none (a₁, g₁) (a', none) *
            povmDilationUnitary P.measB false (b₁, y₁) (b', false) *
            P.finalState.ofLp (a', m_t₁, b')
      else 0 := by
    intro a₁ g₁ a_b₁ m₁ m_b₁ m_ag₁ b₁ m_t₁ y₁ b_c₁ b_ag₁
    have hUB : redUnitaryB P ⟨P.rounds, by omega⟩ =
        permUnitary (redPermBCoin P) *
          embedUnitary (redEquivBDil P) (povmDilationUnitary P.measB false) := by
      simp [redUnitaryB]
    dsimp only [ψ_1]
    rw [hUB, liftB_mul, applyMat_mul, applyMat_liftB_permUnitary_apply]
    have hsymm : (redPermBCoin P).symm
        (((m₁, m_b₁), m_ag₁), ((b₁, m_t₁), ((y₁, b_c₁), b_ag₁))) =
        (((m₁, xor m_b₁ b_c₁), m_ag₁), ((b₁, m_t₁), ((y₁, b_c₁), b_ag₁))) := rfl
    rw [hsymm, applyMat_liftB_embedUnitary]
    simp only [redEquivBDil, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    simp_rw [hstep1A]
    have hxor : xor m_b₁ b_c₁ = false ↔ m_b₁ = b_c₁ := by cases m_b₁ <;> cases b_c₁ <;> decide
    by_cases hcond : a_b₁ = false ∧ m_b₁ = b_c₁ ∧ m_ag₁ = (false, none) ∧ b_ag₁ = (false, none)
    · conv_rhs => simp only [hcond, and_self, ↓reduceIte]
      have hcond' : a_b₁ = false ∧ xor m_b₁ b_c₁ = false ∧
          m_ag₁ = (false, none) ∧ b_ag₁ = (false, none) :=
        ⟨hcond.1, hxor.mpr hcond.2.1, hcond.2.2.1, hcond.2.2.2⟩
      have hy : ∀ b' : P.B,
          (∑ y' : Bool,
            povmDilationUnitary P.measB false (b₁, y₁) (b', y') *
              if a_b₁ = false ∧ xor m_b₁ b_c₁ = false ∧ m_ag₁ = (false, none) ∧
                 y' = false ∧ b_ag₁ = (false, none) then
                plusKet.ofLp b_c₁ * P.initM.ofLp m₁ *
                  ∑ a' : P.A, povmDilationUnitary P.measA none (a₁, g₁) (a', none) *
                    P.finalState.ofLp (a', m_t₁, b')
              else 0) =
          plusKet.ofLp b_c₁ * P.initM.ofLp m₁ *
            ∑ a' : P.A,
              povmDilationUnitary P.measA none (a₁, g₁) (a', none) *
              povmDilationUnitary P.measB false (b₁, y₁) (b', false) *
              P.finalState.ofLp (a', m_t₁, b') := by
        intro b'
        rw [Finset.sum_eq_single false]
        · simp only [hcond'.1, hcond'.2.1, hcond'.2.2.1, hcond'.2.2.2,
            and_self, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a' _ => by ring
        · intro y' _ hy'; simp [hy']
        · intro hm; exact absurd (Finset.mem_univ _) hm
      simp_rw [hy, ← Finset.mul_sum]
      rw [Finset.sum_comm]
    · conv_rhs => simp only [hcond, ↓reduceIte]
      refine Finset.sum_eq_zero fun b' _ => Finset.sum_eq_zero fun y' _ => ?_
      have hfalse : ¬ (a_b₁ = false ∧ xor m_b₁ b_c₁ = false ∧ m_ag₁ = (false, none) ∧
          y' = false ∧ b_ag₁ = (false, none)) := by
        rintro ⟨h1, h2, h3, _, h4⟩
        exact hcond ⟨h1, hxor.mp h2, h3, h4⟩
      simp only [hfalse, ↓reduceIte, mul_zero]
  rw [hfin]
  have hUA2 : redUnitaryA P ⟨P.rounds + 1, by omega⟩ = permUnitary (redPermA2 P) := by
    simp [redUnitaryA]
  have hUB2 : redUnitaryB P ⟨P.rounds + 1, by omega⟩ = permUnitary (redPermB2 P) := by
    simp [redUnitaryB]
  rw [hUA2, hUB2, applyMat_liftB_permUnitary_apply, applyMat_liftA_permUnitary_apply]
  have hsB : (redPermB2 P).symm (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag))) =
      (((m, m_b), m_ag), ((b, m_t), ((y, b_c), pairPerm m_ag b_ag))) := rfl
  have hsA : (redPermA2 P).symm ((a, (g, a_b)), ((m, m_b), m_ag)) =
      ((a, (g, xor a_b m_b)), ((m, m_b), pairPerm (assertBit g, g) m_ag)) := rfl
  rw [hsB, hsA, hstep1]
  have hiff : (xor a_b m_b = false ∧ m_b = b_c ∧
      pairPerm (assertBit g, g) m_ag = (false, none) ∧ pairPerm m_ag b_ag = (false, none)) ↔
      (a_b = b_c ∧ m_b = b_c ∧ m_ag = (assertBit g, g) ∧ b_ag = (assertBit g, g)) := by
    constructor
    · rintro ⟨h1, rfl, h3, h4⟩
      have ha : a_b = m_b := by
        cases a_b <;> cases m_b <;> first | rfl | exact absurd h1 (by decide)
      have hm : m_ag = (assertBit g, g) := by
        have := congrArg (pairPerm (assertBit g, g)) h3
        rw [pairPerm_involutive, pairPerm_default] at this
        exact this
      subst hm
      have hb : b_ag = (assertBit g, g) := by
        have := congrArg (pairPerm (assertBit g, g)) h4
        rw [pairPerm_involutive, pairPerm_default] at this
        exact this
      exact ⟨ha, rfl, rfl, hb⟩
    · rintro ⟨rfl, rfl, rfl, rfl⟩
      refine ⟨by cases m_b <;> rfl, rfl, ?_, ?_⟩
      · have h' := congrArg (pairPerm (assertBit g, g)) (pairPerm_default (assertBit g, g))
        rw [pairPerm_involutive] at h'
        exact h'.symm
      · have h' := congrArg (pairPerm (assertBit g, g)) (pairPerm_default (assertBit g, g))
        rw [pairPerm_involutive] at h'
        exact h'.symm
  exact ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)

/-- Contraction of simultaneous Alice and Bob POVM dilations over a tripartite state reproduces
their joint Born-rule outcome probability `jointProb mA mB ψ oA oB`. -/
theorem povmDilation_joint_sum {H_A M H_B OutA OutB : Type}
    [Fintype H_A] [DecidableEq H_A] [Fintype M] [DecidableEq M] [Fintype H_B] [DecidableEq H_B]
    [Fintype OutA] [Fintype OutB]
    (mA : POVM OutA H_A) (oA₀ oA : OutA) (mB : POVM OutB H_B) (oB₀ oB : OutB)
    (ψ : EuclideanSpace ℂ (H_A × (M × H_B))) :
    (∑ a : H_A, ∑ m : M, ∑ b : H_B,
      ‖∑ a' : H_A, ∑ b' : H_B,
        povmDilationUnitary mA oA₀ (a, oA) (a', oA₀) *
        povmDilationUnitary mB oB₀ (b, oB) (b', oB₀) * ψ.ofLp (a', m, b')‖ ^ 2) =
    jointProb (M := M) mA mB ψ oA oB := by
  have hre : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hinner : ∀ m : M,
      (∑ a : H_A, ∑ b : H_B,
        ‖∑ a' : H_A, ∑ b' : H_B,
          povmDilationUnitary mA oA₀ (a, oA) (a', oA₀) *
          povmDilationUnitary mB oB₀ (b, oB) (b', oB₀) * ψ.ofLp (a', m, b')‖ ^ 2) =
      (∑ a₁ : H_A, ∑ a₂ : H_A, ∑ b₁ : H_B, ∑ b₂ : H_B,
        mA.effect oA a₂ a₁ * mB.effect oB b₂ b₁ *
          (ψ.ofLp (a₁, m, b₁) * star (ψ.ofLp (a₂, m, b₂)))).re := by
    intro m
    simp_rw [hre, ← Complex.re_sum]
    congr 1
    have hstepB : ∀ a : H_A,
        (∑ b : H_B,
          (∑ a' : H_A, ∑ b' : H_B,
            povmDilationUnitary mA oA₀ (a, oA) (a', oA₀) *
            povmDilationUnitary mB oB₀ (b, oB) (b', oB₀) * ψ.ofLp (a', m, b')) *
          star (∑ a' : H_A, ∑ b' : H_B,
            povmDilationUnitary mA oA₀ (a, oA) (a', oA₀) *
            povmDilationUnitary mB oB₀ (b, oB) (b', oB₀) * ψ.ofLp (a', m, b'))) =
        ∑ b₁ : H_B, ∑ b₂ : H_B, mB.effect oB b₂ b₁ *
          ((∑ a' : H_A, povmDilationUnitary mA oA₀ (a, oA) (a', oA₀) * ψ.ofLp (a', m, b₁)) *
            star (∑ a' : H_A,
              povmDilationUnitary mA oA₀ (a, oA) (a', oA₀) * ψ.ofLp (a', m, b₂))) := by
      intro a
      have hrew : ∀ b : H_B,
          (∑ a' : H_A, ∑ b' : H_B,
            povmDilationUnitary mA oA₀ (a, oA) (a', oA₀) *
            povmDilationUnitary mB oB₀ (b, oB) (b', oB₀) * ψ.ofLp (a', m, b')) =
          ∑ b' : H_B, povmDilationUnitary mB oB₀ (b, oB) (b', oB₀) *
            (∑ a' : H_A, povmDilationUnitary mA oA₀ (a, oA) (a', oA₀) * ψ.ofLp (a', m, b')) := by
        intro b; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b' _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a' _ => by ring
      simp_rw [hrew]
      exact sum_povmDilation_mul_star mB oB₀ oB _ _
    simp_rw [hstepB]
    rw [Finset.sum_comm]
    calc ∑ b₁ : H_B, ∑ a : H_A, ∑ b₂ : H_B, mB.effect oB b₂ b₁ *
          ((∑ a' : H_A, povmDilationUnitary mA oA₀ (a, oA) (a', oA₀) * ψ.ofLp (a', m, b₁)) *
            star (∑ a' : H_A,
              povmDilationUnitary mA oA₀ (a, oA) (a', oA₀) * ψ.ofLp (a', m, b₂)))
        = ∑ b₁ : H_B, ∑ b₂ : H_B, mB.effect oB b₂ b₁ *
          (∑ a₁ : H_A, ∑ a₂ : H_A, mA.effect oA a₂ a₁ *
            (ψ.ofLp (a₁, m, b₁) * star (ψ.ofLp (a₂, m, b₂)))) := by
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          rw [← Finset.mul_sum, sum_povmDilation_mul_star mA oA₀ oA]
      _ = ∑ a₁ : H_A, ∑ a₂ : H_A, ∑ b₁ : H_B, ∑ b₂ : H_B,
          mA.effect oA a₂ a₁ * mB.effect oB b₂ b₁ *
            (ψ.ofLp (a₁, m, b₁) * star (ψ.ofLp (a₂, m, b₂))) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b₂; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          conv_lhs => arg 2; ext b₂; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
  calc (∑ a : H_A, ∑ m : M, ∑ b : H_B,
          ‖∑ a' : H_A, ∑ b' : H_B,
            povmDilationUnitary mA oA₀ (a, oA) (a', oA₀) *
            povmDilationUnitary mB oB₀ (b, oB) (b', oB₀) * ψ.ofLp (a', m, b')‖ ^ 2)
      = ∑ m : M,
          (∑ a₁ : H_A, ∑ a₂ : H_A, ∑ b₁ : H_B, ∑ b₂ : H_B,
            mA.effect oA a₂ a₁ * mB.effect oB b₂ b₁ *
              (ψ.ofLp (a₁, m, b₁) * star (ψ.ofLp (a₂, m, b₂)))).re := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun m _ => hinner m
    _ = jointProb (M := M) mA mB ψ oA oB := by
        rw [jointProb_eq_densityProb, POVM.densityProb, jointPOVM_effect]
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
          kroneckerMap_apply, Matrix.one_apply, pureState_apply]
        have h1 : ∀ a₂ : H_A, ∀ m₂ : M, ∀ b₂ : H_B, ∀ a₁ : H_A,
            (∑ m₁ : M, ∑ b₁ : H_B,
              mA.effect oA a₂ a₁ * ((if m₂ = m₁ then (1 : ℂ) else 0) * mB.effect oB b₂ b₁) *
              (ψ.ofLp (a₁, m₁, b₁) * star (ψ.ofLp (a₂, m₂, b₂)))) =
            ∑ b₁ : H_B, mA.effect oA a₂ a₁ * mB.effect oB b₂ b₁ *
              (ψ.ofLp (a₁, m₂, b₁) * star (ψ.ofLp (a₂, m₂, b₂))) := by
          intro a₂ m₂ b₂ a₁
          rw [Finset.sum_eq_single m₂]
          · refine Finset.sum_congr rfl fun b₁ _ => by simp
          · intro m₁ _ hne; simp [Ne.symm hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [← Complex.re_sum]
        congr 1
        conv_rhs =>
          arg 2; ext a₂; arg 2; ext m₂; arg 2; ext b₂; arg 2; ext a₁
          rw [h1 a₂ m₂ b₂ a₁]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        conv_rhs =>
          rw [Finset.sum_comm]
          arg 2; ext a₁; rw [Finset.sum_comm]

/-- Completeness of Protocol 5 (`main.tex:572`): if `P` is a complete ROT protocol, then
`redRabinToCF P` is a balanced coin-flipping protocol (`z = 1/2`). -/
theorem redRabinToCF_complete (P : ROTProtocol) (hP : IsROTComplete P) :
    IsBalancedCFComplete (redRabinToCF P) := by
  have hdiag : ∀ d : Bool, (redRabinToCF P).honestProb (some d) (some d) = 1 / 2 := by
    intro d
    have hhon : (redRabinToCF P).honestProb (some d) (some d) =
        jointProb (M := RedCFM P) ((POVM.basis (ι := RedCFA P)).map redCFAliceOut)
          ((POVM.basis (ι := RedCFB P)).map redCFBobOut)
          (runRounds (P.rounds + 2) (redUnitaryA P) (redUnitaryB P) (redInitState P))
          (some d) (some d) := by
      rw [(redRabinToCF P).honestProb_eq, (redRabinToCF P).finalState_eq,
        (redRabinToCF P).initState_eq]
      rfl
    rw [hhon, jointProb_basis_map]
    have hexpand : ∀ (F : RedCFA P × (RedCFM P × RedCFB P) → ℝ),
        (∑ p : RedCFA P × (RedCFM P × RedCFB P), F p) =
        ∑ a : P.A, ∑ g : Option Bool, ∑ a_b : Bool, ∑ m : P.M, ∑ m_b : Bool,
          ∑ m_ag : Bool × Option Bool, ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool, ∑ b_c : Bool,
          ∑ b_ag : Bool × Option Bool,
          F ((a, (g, a_b)), (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag)))) := by
      intro F
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a_b _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m_b _ =>
        Finset.sum_congr rfl fun m_ag _ => ?_
      rw [Fintype.sum_prod_type]
      conv_lhs => arg 2; ext bm; rw [Fintype.sum_prod_type]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun m_t _ => ?_
      rw [Fintype.sum_prod_type]
    rw [hexpand]
    have hnormM : ∑ m : P.M, ‖P.initM.ofLp m‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, P.initM_norm, one_pow]
    have hplus : ∀ b_c : Bool, ‖plusKet.ofLp b_c‖ ^ 2 = 1 / 2 := fun _ => by
      simp only [plusKet_apply, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hcollapse_all :
        (∑ a : P.A, ∑ g : Option Bool, ∑ a_b : Bool, ∑ m : P.M, ∑ m_b : Bool,
          ∑ m_ag : Bool × Option Bool, ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool, ∑ b_c : Bool,
          ∑ b_ag : Bool × Option Bool,
          if redCFAliceOut (P := P) (a, (g, a_b)) = some d ∧
             redCFBobOut (P := P) ((b, m_t), ((y, b_c), b_ag)) = some d then
            ‖(runRounds (P.rounds + 2) (redUnitaryA P) (redUnitaryB P) (redInitState P)).ofLp
              ((a, (g, a_b)), (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag))))‖ ^ 2
          else 0) =
        ∑ g : Option Bool, ∑ y : Bool, ∑ b_c : Bool,
          if xor (assertBit g) b_c = d ∧ redCFConsistent y (assertBit g) g = true then
            (1 / 2) * P.honestProb g y
          else 0 := by
      have hmid : ∀ a g m b m_t y b_c,
          (∑ a_b : Bool, ∑ m_b : Bool, ∑ m_ag : Bool × Option Bool,
            ∑ b_ag : Bool × Option Bool,
            if redCFAliceOut (P := P) (a, (g, a_b)) = some d ∧
               redCFBobOut (P := P) ((b, m_t), ((y, b_c), b_ag)) = some d then
              ‖(runRounds (P.rounds + 2) (redUnitaryA P) (redUnitaryB P) (redInitState P)).ofLp
                ((a, (g, a_b)), (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag))))‖ ^ 2
            else 0) =
          if xor (assertBit g) b_c = d ∧ redCFConsistent y (assertBit g) g = true then
            (1 / 2) * ‖P.initM.ofLp m‖ ^ 2 *
              ‖∑ a' : P.A, ∑ b' : P.B,
                povmDilationUnitary P.measA none (a, g) (a', none) *
                povmDilationUnitary P.measB false (b, y) (b', false) *
                P.finalState.ofLp (a', m_t, b')‖ ^ 2
          else 0 := by
        intro a g m b m_t y b_c
        rw [Finset.sum_eq_single b_c]
        · rw [Finset.sum_eq_single b_c]
          · rw [Finset.sum_eq_single (assertBit g, g)]
            · rw [Finset.sum_eq_single (assertBit g, g)]
              · rw [redRabinToCF_finalState_apply]
                simp only [and_self, ↓reduceIte, redCFAliceOut, redCFBobOut, Option.some.injEq]
                by_cases hc : redCFConsistent y (assertBit g) g = true
                · simp only [hc, ↓reduceIte, Option.some.injEq, and_self, and_true]
                  by_cases hx : xor (assertBit g) b_c = d
                  · simp only [hx, ↓reduceIte, norm_mul, mul_pow, hplus b_c]
                  · simp [hx]
                · simp [hc]
              · intro x _ hne; rw [redRabinToCF_finalState_apply]; simp [hne]
              · intro hm; exact absurd (Finset.mem_univ _) hm
            · intro x _ hne
              refine Finset.sum_eq_zero fun b_ag _ => ?_
              rw [redRabinToCF_finalState_apply]; simp [hne]
            · intro hm; exact absurd (Finset.mem_univ _) hm
          · intro x _ hne
            refine Finset.sum_eq_zero fun m_ag _ => Finset.sum_eq_zero fun b_ag _ => ?_
            rw [redRabinToCF_finalState_apply]; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro x _ hne
          refine Finset.sum_eq_zero fun m_b _ => Finset.sum_eq_zero fun m_ag _ =>
            Finset.sum_eq_zero fun b_ag _ => ?_
          rw [redRabinToCF_finalState_apply]; simp [hne]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hreord : ∀ g y b_c,
          (∑ a : P.A, ∑ m : P.M, ∑ b : P.B, ∑ m_t : P.M,
            if xor (assertBit g) b_c = d ∧ redCFConsistent y (assertBit g) g = true then
              (1 / 2) * ‖P.initM.ofLp m‖ ^ 2 *
                ‖∑ a' : P.A, ∑ b' : P.B,
                  povmDilationUnitary P.measA none (a, g) (a', none) *
                  povmDilationUnitary P.measB false (b, y) (b', false) *
                  P.finalState.ofLp (a', m_t, b')‖ ^ 2
            else 0) =
          if xor (assertBit g) b_c = d ∧ redCFConsistent y (assertBit g) g = true then
            (1 / 2) * P.honestProb g y
          else 0 := by
        intro g y b_c
        by_cases hcond : xor (assertBit g) b_c = d ∧ redCFConsistent y (assertBit g) g = true
        · simp only [hcond, and_self, ↓reduceIte]
          have h1 : ∀ a : P.A, ∀ m : P.M,
              (∑ b : P.B, ∑ m_t : P.M, (1 / 2) * ‖P.initM.ofLp m‖ ^ 2 *
                ‖∑ a' : P.A, ∑ b' : P.B,
                  povmDilationUnitary P.measA none (a, g) (a', none) *
                  povmDilationUnitary P.measB false (b, y) (b', false) *
                  P.finalState.ofLp (a', m_t, b')‖ ^ 2) =
              ((1 / 2) * ‖P.initM.ofLp m‖ ^ 2) *
                (∑ m_t : P.M, ∑ b : P.B,
                  ‖∑ a' : P.A, ∑ b' : P.B,
                    povmDilationUnitary P.measA none (a, g) (a', none) *
                    povmDilationUnitary P.measB false (b, y) (b', false) *
                    P.finalState.ofLp (a', m_t, b')‖ ^ 2) := by
            intro a m
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun m_t _ => (Finset.mul_sum _ _ _).symm
          simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum, hnormM, mul_one]
          congr 1
          rw [P.honestProb_eq]
          exact povmDilation_joint_sum P.measA none g P.measB false y P.finalState
        · simp [hcond]
      calc (∑ a : P.A, ∑ g : Option Bool, ∑ a_b : Bool, ∑ m : P.M, ∑ m_b : Bool,
              ∑ m_ag : Bool × Option Bool, ∑ b : P.B, ∑ m_t : P.M, ∑ y : Bool, ∑ b_c : Bool,
              ∑ b_ag : Bool × Option Bool,
              if redCFAliceOut (P := P) (a, (g, a_b)) = some d ∧
                 redCFBobOut (P := P) ((b, m_t), ((y, b_c), b_ag)) = some d then
                ‖(runRounds (P.rounds + 2) (redUnitaryA P) (redUnitaryB P) (redInitState P)).ofLp
                  ((a, (g, a_b)), (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag))))‖ ^ 2
              else 0)
          = ∑ g : Option Bool, ∑ y : Bool, ∑ b_c : Bool,
              ∑ a : P.A, ∑ m : P.M, ∑ b : P.B, ∑ m_t : P.M,
                ∑ a_b : Bool, ∑ m_b : Bool, ∑ m_ag : Bool × Option Bool,
                ∑ b_ag : Bool × Option Bool,
                  if redCFAliceOut (P := P) (a, (g, a_b)) = some d ∧
                     redCFBobOut (P := P) ((b, m_t), ((y, b_c), b_ag)) = some d then
                    ‖(runRounds (P.rounds + 2) (redUnitaryA P) (redUnitaryB P)
                        (redInitState P)).ofLp
                      ((a, (g, a_b)), (((m, m_b), m_ag), ((b, m_t), ((y, b_c), b_ag))))‖ ^ 2
                  else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun g _ => ?_
            have hswap : ∀ {X : Type} [Fintype X]
                (F : P.A → Bool → P.M → Bool → X → P.B → P.M → Bool → Bool → X → ℝ),
                (∑ a, ∑ a_b, ∑ m, ∑ m_b, ∑ m_ag, ∑ b, ∑ m_t, ∑ y, ∑ b_c, ∑ b_ag,
                  F a a_b m m_b m_ag b m_t y b_c b_ag) =
                ∑ y, ∑ b_c, ∑ a, ∑ m, ∑ b, ∑ m_t, ∑ a_b, ∑ m_b, ∑ m_ag, ∑ b_ag,
                  F a a_b m m_b m_ag b m_t y b_c b_ag := by
              intro X _ F
              let e : (P.A × Bool × P.M × Bool × X × P.B × P.M × Bool × Bool × X) ≃
                  (Bool × Bool × P.A × P.M × P.B × P.M × Bool × Bool × X × X) :=
                { toFun := fun ⟨a, a_b, m, m_b, m_ag, b, m_t, y, b_c, b_ag⟩ =>
                    ⟨y, b_c, a, m, b, m_t, a_b, m_b, m_ag, b_ag⟩
                  invFun := fun ⟨y, b_c, a, m, b, m_t, a_b, m_b, m_ag, b_ag⟩ =>
                    ⟨a, a_b, m, m_b, m_ag, b, m_t, y, b_c, b_ag⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              simpa only [Fintype.sum_prod_type, e, Equiv.coe_fn_mk] using
                (e.sum_comp (fun q => F q.2.2.1 q.2.2.2.2.2.2.1 q.2.2.2.1 q.2.2.2.2.2.2.2.1
                  q.2.2.2.2.2.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1 q.1 q.2.1 q.2.2.2.2.2.2.2.2.2))
            exact hswap (X := Bool × Option Bool) _
        _ = ∑ g : Option Bool, ∑ y : Bool, ∑ b_c : Bool,
              if xor (assertBit g) b_c = d ∧ redCFConsistent y (assertBit g) g = true then
                (1 / 2) * P.honestProb g y
              else 0 := by
            refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun b_c _ => ?_
            simp_rw [hmid]
            exact hreord g y b_c
    have hcond_iff : ∀ (g : Option Bool) (y b_c : Bool),
        (xor (assertBit g) b_c = d ∧ redCFConsistent y (assertBit g) g = true) ↔
        ((g = some y ∧ b_c = d) ∨ (g = none ∧ b_c = !d)) := by
      intro g y b_c
      cases g with
      | none => cases y <;> cases b_c <;> cases d <;> decide
      | some v => cases v <;> cases y <;> cases b_c <;> cases d <;> decide
    rw [hcollapse_all]
    simp_rw [hcond_iff]
    rw [Fintype.sum_option]
    simp_rw [Fintype.sum_bool]
    have h1 := hP.1 false
    have h2 := hP.1 true
    have h3 := hP.2 false
    have h4 := hP.2 true
    cases d <;>
      simp only [Option.some.injEq, reduceCtorEq, Bool.false_eq_true, Bool.true_eq_false,
        Bool.not_false, Bool.not_true, and_self, and_false, false_and, or_false, false_or,
        ↓reduceIte] <;>
      linarith
  exact ⟨hdiag false, by norm_num [hdiag true]⟩

end Papers.arxiv_2507_04015
