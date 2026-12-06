module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oğuz Alp Ağırbaş, Anıl Ata, Eren Demirci,
   Ilmar Gahramanov, Tuğba Hırlı, R. Semih Kanber, Ahmet Berk Kavruk, Mustafa Mullahasanoğlu,
   Zehra Özcan, Cansu Özdemir, Irmak Özgüç, Sinan Ulaş Öztürk, Uveys Turhan, Ali Mert T. Yetkin,
   Yunus Emre Yıldırım, Reyhan Yumuşak, "Ising 100: review of solutions", arXiv:2504.09661 (v1),
   https://arxiv.org/abs/2504.09661. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09661.KaufmanSpinorOrthog

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Kastening's Simplification: `so(2n, ℂ) ⊕ so(2n, ℂ)` Projected Bilinears and Sector Factorization

Formalization of Subsections 7.1–7.2 (`chapter:6`, lines 4688–5209) of "Ising 100: review of
solutions" (`arXiv:2504.09661v1`), following Kastening's simplification of Kaufman's spinor
solution:

1. **Projected Clifford bilinears and `so(2n, ℂ) ⊕ so(2n, ℂ)` algebra**:
   - Parity identity $U_X = i^n \Gamma_0 \cdots \Gamma_{2n-1}$ (`kastUX_eq_prod_gamma`, eq. 5058),
     anticommutation $\{ \Gamma_\mu, U_X \} = 0$ (`kastGamma_anticomm_UX`), and projector
     commutation $[P^\pm, \Gamma_\alpha \Gamma_\beta] = 0$ (`kastProj_comm_gamma_mul`).
   - Bilinear generators $J_{\alpha\beta} = -\frac{i}{4}[\Gamma_\alpha, \Gamma_\beta]$ (`kastJ`)
     and sector-projected generators $J^\pm_{\alpha\beta} = P^\pm J_{\alpha\beta}$ (`kastJProj`),
     mutual commutativity $[J^+_{\alpha\beta}, J^-_{\gamma\delta}] = 0$
     (`commutator_kastJProj_pos_neg`), and the exact `so(2n, ℂ)` commutation relations
     (`commutator_kastJProj`, eq. 5123), together with a concrete `QubitSpace 2` counterexample
     `commutator_kastJProj_quarter_erratum` verifying the arithmetic factor error at line 5165.
2. **Pauli transfer generators and sector factorization**:
   - Expression of $X_r$, $Z_r Z_{r+1}$, and the periodic boundary bond $Z_{n-1} Z_0$ in terms of
     $J^\pm_{\alpha\beta}$ (eqs. 5169–5175).
   - Exact sector factorization $V = V_{a/2} V_b V_{a/2} = V^+ V^-$ with $[V^+, V^-] = 0$
     (`kastV_eq_mul_proj`, `commute_kastVProj`) and exact partition-function trace bridge
     `trace_kastV_pow_eq_torusPartition`.

## Source correspondence
- Section 7 (`chapter:6`, lines 4688–5209) of `arXiv:2504.09661v1`.

## Formalization notes
- Line 5165 prints the overall coefficient $\frac{i}{4}$ instead of $i$ in the final line of the
  derivation of $[J^\pm_{\alpha\beta}, J^\pm_{\gamma\delta}]$ (contradicting eq. 5123).
- Line 5198 omits the coupling factor $2b$ inside the bulk product
  $\prod_{\nu=1}^{n-1} \exp(2b J^\pm_{2\nu+1, 2\nu})$ (present in line 5193).
-/

public section

namespace Papers.arxiv_2504_09661

open Complex Matrix QuantumInformation ProbabilityTheory

/-! ### 1. Parity Product Identity & Projected Bilinears $J^\pm_{\alpha\beta}$ (L5051–5176) -/

private lemma end_mul_apply {n : ℕ} (A B : QubitSpace n →ₗ[ℂ] QubitSpace n) (ψ : QubitSpace n) :
    (A * B) ψ = A (B ψ) := rfl

private lemma end_one_apply {n : ℕ} (ψ : QubitSpace n) :
    (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) ψ = ψ := rfl

private lemma list_prod_ofFn_double {M : Type*} [Monoid M] :
    ∀ (n : ℕ) (f : Fin (2 * n) → M),
      (List.ofFn f).prod =
        (List.ofFn fun r : Fin n ↦ f ⟨2 * r.val, by omega⟩ * f ⟨2 * r.val + 1, by omega⟩).prod
  | 0, f => by simp
  | m + 1, f => by
    have h1 : (List.ofFn f).prod =
        f ⟨0, by omega⟩ * f ⟨1, by omega⟩ *
          (List.ofFn fun j : Fin (2 * m) ↦ f ⟨j.val + 2, by omega⟩).prod := by
      have hcast : (List.ofFn f).prod =
          (List.ofFn fun i : Fin (2 * m + 2) ↦ f ⟨i.val, by omega⟩).prod := by
        refine congrArg List.prod (List.ext_getElem (by simp) fun i h1 h2 ↦ by simp)
      rw [hcast, List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, ← mul_assoc]
      refine congrArg (f ⟨0, by omega⟩ * f ⟨1, by omega⟩ * ·) ?_
      refine congrArg List.prod (List.ext_getElem (by simp) fun i h1 h2 ↦ by simp)
    rw [h1, list_prod_ofFn_double m (fun j ↦ f ⟨j.val + 2, by omega⟩), List.ofFn_succ,
      List.prod_cons]
    refine congrArg ((f ⟨0, by omega⟩ * f ⟨1, by omega⟩) * ·) ?_
    refine congrArg List.prod (List.ext_getElem (by simp) fun i h1 h2 ↦ ?_)
    simp only [List.getElem_ofFn, Fin.val_succ]
    congr 1

private lemma list_prod_smul_end {n : ℕ} (c : ℂ) (l : List (QubitSpace n →ₗ[ℂ] QubitSpace n)) :
    (l.map fun A ↦ c • A).prod = c ^ l.length • l.prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.prod_cons, ih, List.length_cons, pow_succ']
    ext ψ x
    simp [mul_assoc, mul_left_comm]

/-- Kastening's parity-product identity (eq. 5058):
$U_X = X_0 \cdots X_{n-1} = i^n \Gamma_0 \Gamma_1 \cdots \Gamma_{2n-1}$. -/
theorem kastUX_eq_prod_gamma (n : ℕ) :
    kaufmanParity n = I ^ n • (List.ofFn (kaufmanGamma n)).prod := by
  rw [list_prod_ofFn_double]
  have hsmul := list_prod_smul_end I (List.ofFn fun r : Fin n ↦
    kaufmanGamma n ⟨2 * r.val, by omega⟩ * kaufmanGamma n ⟨2 * r.val + 1, by omega⟩)
  rw [List.length_ofFn, List.map_ofFn] at hsmul
  rw [← hsmul]
  have hlist : (List.ofFn ((fun A ↦ I • A) ∘ fun r : Fin n ↦
      kaufmanGamma n ⟨2 * r.val, by omega⟩ * kaufmanGamma n ⟨2 * r.val + 1, by omega⟩)).prod =
      (List.ofFn fun r : Fin n ↦ pauliXOp r).prod := by
    refine congrArg List.prod (congrArg List.ofFn (funext fun r ↦ ?_))
    exact kaufmanGamma_even_mul_odd n r
  rw [hlist]
  have hlist_apply : ∀ (l : List (Fin n)), l.Nodup → ∀ (ψ : QubitSpace n) (x : Fin n → Bool),
      ((l.map pauliXOp).prod ψ).ofLp x = ψ.ofLp (fun i ↦ if i ∈ l then !x i else x i) := by
    intro l
    induction l with
    | nil => intros; simp
    | cons a tl ih =>
      intro hl ψ x
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, end_mul_apply, pauliXOp_apply, ih hl.2]
      refine congrArg (fun z ↦ ψ.ofLp z) (funext fun i ↦ ?_)
      by_cases hia : i = a
      · subst hia; simp [hl.1]
      · simp [bitFlip_ne _ hia, hia]
  ext ψ x
  rw [kaufmanParity_apply, List.ofFn_eq_map,
    hlist_apply (List.finRange n) (List.nodup_finRange n)]
  simp [List.mem_finRange]

/-- Anticommutation $\{\Gamma_\mu, U_X\} = 0$ (eq. 5068). -/
theorem kastGamma_anticomm_UX (n : ℕ) (μ : Fin (2 * n)) :
    anticommutatorOp (kaufmanGamma n μ) (kaufmanParity n) = 0 := by
  rw [anticommutatorOp_eq_mul_add_mul, kaufmanParity_anticomm_gamma]
  abel

/-- Sector projector commutation $[P^\pm, \Gamma_\alpha \Gamma_\beta] = 0$ (eq. 5100). -/
theorem kastProj_comm_gamma_mul (n : ℕ) (s : Bool) (α β : Fin (2 * n)) :
    Commute (kaufmanProj n s) (kaufmanGamma n α * kaufmanGamma n β) := by
  have hUX : Commute (kaufmanParity n) (kaufmanGamma n α * kaufmanGamma n β) := by
    rw [Commute, SemiconjBy, ← mul_assoc, kaufmanParity_anticomm_gamma, neg_mul, mul_assoc,
      kaufmanParity_anticomm_gamma, mul_neg, neg_neg, ← mul_assoc]
  rw [kaufmanProj_def]
  exact ((Commute.one_left _).add_left (hUX.smul_left _)).smul_left _

/-- Sector projectors satisfy $U_X P^\pm = \pm P^\pm$ (eq. 5089). -/
theorem kastUX_mul_kastProj (n : ℕ) (s : Bool) :
    kaufmanParity n * kaufmanProj n s = (if s then (1 : ℂ) else -1) • kaufmanProj n s := by
  rw [kaufmanProj_def, mul_smul_comm, mul_add, mul_one, mul_smul_comm, kaufmanParity_mul_self]
  cases s <;> ext ψ x <;>
    simp only [Bool.false_eq_true, ↓reduceIte, one_smul, neg_one_smul, LinearMap.smul_apply,
      LinearMap.add_apply, LinearMap.neg_apply, end_one_apply, PiLp.smul_apply, PiLp.add_apply,
      PiLp.neg_apply, smul_eq_mul] <;> ring

/-- Kastening's unprojected `so(2n, ℂ)` spinor bilinear generator
$J_{\alpha\beta} = -\frac{i}{4}[\Gamma_\alpha, \Gamma_\beta]$ (eq. 5104). -/
noncomputable def kastJ (n : ℕ) (α β : Fin (2 * n)) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  -(I / 4) • (kaufmanGamma n α * kaufmanGamma n β - kaufmanGamma n β * kaufmanGamma n α)

/-- Definitional expansion of `kastJ`. -/
theorem kastJ_def (n : ℕ) (α β : Fin (2 * n)) :
    kastJ n α β =
      -(I / 4) • (kaufmanGamma n α * kaufmanGamma n β - kaufmanGamma n β * kaufmanGamma n α) := by
  rfl

/-- Antisymmetry $J_{\alpha\beta} = -J_{\beta\alpha}$ (L5112). -/
theorem kastJ_antisymm (n : ℕ) (α β : Fin (2 * n)) :
    kastJ n α β = -kastJ n β α := by
  rw [kastJ_def, kastJ_def, ← smul_neg, neg_sub]

/-- Diagonal vanishing $J_{\alpha\alpha} = 0$. -/
@[simp]
theorem kastJ_self (n : ℕ) (α : Fin (2 * n)) : kastJ n α α = 0 := by
  simp [kastJ_def]

/-- Simplified form $J_{\alpha\beta} = -\frac{i}{2}\Gamma_\alpha\Gamma_\beta$ for
$\alpha \ne \beta$. -/
theorem kastJ_eq_of_ne {n : ℕ} {α β : Fin (2 * n)} (hαβ : α ≠ β) :
    kastJ n α β = -(I / 2) • (kaufmanGamma n α * kaufmanGamma n β) := by
  rw [kastJ_def, kaufmanGamma_mul_of_ne hαβ.symm, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  congr 1; ring

/-- Square of a distinct-index generator: $J_{\alpha\beta}^2 = \frac{1}{4}\cdot 1$. -/
theorem kastJ_mul_self_of_ne {n : ℕ} {α β : Fin (2 * n)} (hαβ : α ≠ β) :
    kastJ n α β * kastJ n α β = ((1 / 4 : ℂ)) • 1 := by
  rw [kastJ_eq_of_ne hαβ, smul_mul_smul_comm, kaufmanGamma_mul_sq_of_ne hαβ, smul_neg, ← neg_smul]
  congr 1
  have hI2 : I * I = -1 := Complex.I_mul_I
  linear_combination -(1 / 4 : ℂ) * hI2

/-- Self-adjointness of `kastJ` on `QubitSpace n`. -/
theorem inner_kastJ_left (n : ℕ) (α β : Fin (2 * n)) (ψ φ : QubitSpace n) :
    @inner ℂ (QubitSpace n) _ (kastJ n α β ψ) φ =
      @inner ℂ (QubitSpace n) _ ψ (kastJ n α β φ) := by
  by_cases hαβ : α = β
  · subst hαβ; simp
  · rw [kastJ_eq_of_ne hαβ, LinearMap.smul_apply, LinearMap.smul_apply, inner_smul_left,
      inner_smul_right, end_mul_apply, inner_kaufmanGamma_left, inner_kaufmanGamma_left,
      ← end_mul_apply, kaufmanGamma_mul_of_ne (Ne.symm hαβ), LinearMap.neg_apply, inner_neg_right]
    simp only [map_neg, map_div₀, Complex.conj_I, map_ofNat]
    ring

/-- Kastening's sector-projected `so(2n, ℂ)` generator
$J^\pm_{\alpha\beta} = P^\pm J_{\alpha\beta}$ (eq. 5105). -/
noncomputable def kastJProj (n : ℕ) (s : Bool) (α β : Fin (2 * n)) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  kaufmanProj n s * kastJ n α β

/-- Definitional expansion of `kastJProj`. -/
theorem kastJProj_def (n : ℕ) (s : Bool) (α β : Fin (2 * n)) :
    kastJProj n s α β = kaufmanProj n s * kastJ n α β := by
  rfl

/-- Antisymmetry $J^\pm_{\alpha\beta} = -J^\pm_{\beta\alpha}$ (L5112). -/
theorem kastJProj_antisymm (n : ℕ) (s : Bool) (α β : Fin (2 * n)) :
    kastJProj n s α β = -kastJProj n s β α := by
  rw [kastJProj_def, kastJProj_def, kastJ_antisymm, mul_neg]

/-- Diagonal vanishing $J^\pm_{\alpha\alpha} = 0$. -/
@[simp]
theorem kastJProj_self (n : ℕ) (s : Bool) (α : Fin (2 * n)) : kastJProj n s α α = 0 := by
  simp [kastJProj_def]

/-- Sector projector commutes with `kastJ`. -/
theorem kastProj_comm_kastJ (n : ℕ) (s : Bool) (α β : Fin (2 * n)) :
    Commute (kaufmanProj n s) (kastJ n α β) := by
  rw [kastJ_def]
  exact ((kastProj_comm_gamma_mul n s α β).sub_right
    (kastProj_comm_gamma_mul n s β α)).smul_right _

/-- Sector decomposition $J_{\alpha\beta} = J^+_{\alpha\beta} + J^-_{\alpha\beta}$ (L5109). -/
theorem kastJ_eq_sum_proj (n : ℕ) (α β : Fin (2 * n)) :
    kastJ n α β = kastJProj n true α β + kastJProj n false α β := by
  rw [kastJProj_def, kastJProj_def, ← add_mul, kaufmanProj_add, one_mul]

/-- Parity eigenvalue on projected generators: $U_X J^\pm_{\alpha\beta} = \pm J^\pm_{\alpha\beta}$
(L5110). -/
theorem kastUX_mul_kastJProj (n : ℕ) (s : Bool) (α β : Fin (2 * n)) :
    kaufmanParity n * kastJProj n s α β = (if s then (1 : ℂ) else -1) • kastJProj n s α β := by
  rw [kastJProj_def, ← mul_assoc, kastUX_mul_kastProj, smul_mul_assoc]

/-- Mutual commutativity $[J^+_{\alpha\beta}, J^-_{\gamma\delta}] = 0$ (eqs. 5115–5120). -/
theorem commutator_kastJProj_pos_neg (n : ℕ) (α β γ δ : Fin (2 * n)) :
    commutatorOp (kastJProj n true α β) (kastJProj n false γ δ) = 0 := by
  rw [commutatorOp_eq_mul_sub_mul, kastJProj_def, kastJProj_def]
  have h10 : kaufmanProj n true * kaufmanProj n false = 0 := kaufmanProj_mul_not n true
  have h01 : kaufmanProj n false * kaufmanProj n true = 0 := by
    simpa using kaufmanProj_mul_not n false
  have h1 : (kaufmanProj n true * kastJ n α β) * (kaufmanProj n false * kastJ n γ δ) = 0 := by
    calc (kaufmanProj n true * kastJ n α β) * (kaufmanProj n false * kastJ n γ δ) =
          kaufmanProj n true * (kastJ n α β * kaufmanProj n false) * kastJ n γ δ := by
            simp [mul_assoc]
      _ = (kaufmanProj n true * kaufmanProj n false) * kastJ n α β * kastJ n γ δ := by
            rw [(kastProj_comm_kastJ n false α β).symm.eq]; simp [mul_assoc]
      _ = 0 := by rw [h10, zero_mul, zero_mul]
  have h2 : (kaufmanProj n false * kastJ n γ δ) * (kaufmanProj n true * kastJ n α β) = 0 := by
    calc (kaufmanProj n false * kastJ n γ δ) * (kaufmanProj n true * kastJ n α β) =
          kaufmanProj n false * (kastJ n γ δ * kaufmanProj n true) * kastJ n α β := by
            simp [mul_assoc]
      _ = (kaufmanProj n false * kaufmanProj n true) * kastJ n γ δ * kastJ n α β := by
            rw [(kastProj_comm_kastJ n true γ δ).symm.eq]; simp [mul_assoc]
      _ = 0 := by rw [h01, zero_mul, zero_mul]
  rw [h1, h2, sub_self]

/-- Exact `so(2n, ℂ)` Lie-algebra commutation relations for the unprojected generators `kastJ`:
$[J_{\alpha\beta}, J_{\gamma\delta}] = i(\delta_{\alpha\gamma} J_{\beta\delta} +
\delta_{\beta\delta} J_{\alpha\gamma} - \delta_{\alpha\delta} J_{\beta\gamma} -
\delta_{\beta\gamma} J_{\alpha\delta})$. -/
theorem commutator_kastJ (n : ℕ) (α β γ δ : Fin (2 * n)) :
    commutatorOp (kastJ n α β) (kastJ n γ δ) =
      I • ((if α = γ then kastJ n β δ else 0) + (if β = δ then kastJ n α γ else 0) -
        (if α = δ then kastJ n β γ else 0) - (if β = γ then kastJ n α δ else 0)) := by
  rw [commutatorOp_eq_mul_sub_mul]
  by_cases hαβ : α = β
  · subst hαβ
    simp only [kastJ_self, zero_mul, mul_zero, sub_self]
    by_cases h1 : α = γ <;> by_cases h2 : α = δ
    · subst h1; subst h2; simp
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1, h2]
  by_cases hγδ : γ = δ
  · subst hγδ
    simp only [kastJ_self, zero_mul, mul_zero, sub_self]
    by_cases h1 : α = γ <;> by_cases h2 : β = γ
    · subst h1; subst h2; simp
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1, h2]
  rw [kastJ_eq_of_ne hαβ, kastJ_eq_of_ne hγδ, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub]
  have hc : -(I / 2) * -(I / 2) = -(1 / 4 : ℂ) := by
    have hI2 : I * I = -1 := Complex.I_mul_I
    linear_combination (1 / 4 : ℂ) * hI2
  rw [hc]
  have hswap : ∀ {p q r : Fin (2 * n)}, p ≠ q → p ≠ r → q ≠ r →
      (kaufmanGamma n p * kaufmanGamma n q) * (kaufmanGamma n q * kaufmanGamma n r) -
        (kaufmanGamma n q * kaufmanGamma n r) * (kaufmanGamma n p * kaufmanGamma n q) =
      (2 : ℂ) • (kaufmanGamma n p * kaufmanGamma n r) := by
    intro p q r hpq hpr hqr
    have h1 : (kaufmanGamma n p * kaufmanGamma n q) * (kaufmanGamma n q * kaufmanGamma n r) =
        kaufmanGamma n p * kaufmanGamma n r := by
      rw [mul_assoc, ← mul_assoc (kaufmanGamma n q) (kaufmanGamma n q), kaufmanGamma_mul_self,
        one_mul]
    have h2 : (kaufmanGamma n q * kaufmanGamma n r) * (kaufmanGamma n p * kaufmanGamma n q) =
        -(kaufmanGamma n p * kaufmanGamma n r) := by
      calc (kaufmanGamma n q * kaufmanGamma n r) * (kaufmanGamma n p * kaufmanGamma n q) =
            (kaufmanGamma n q * kaufmanGamma n r) * (-(kaufmanGamma n q * kaufmanGamma n p)) := by
              rw [kaufmanGamma_mul_of_ne hpq]
        _ = -(kaufmanGamma n q * (kaufmanGamma n r * kaufmanGamma n q) * kaufmanGamma n p) := by
              rw [mul_neg, mul_assoc, mul_assoc, ← mul_assoc (kaufmanGamma n r), ← mul_assoc]
        _ = (kaufmanGamma n q * kaufmanGamma n q) * kaufmanGamma n r * kaufmanGamma n p := by
              rw [kaufmanGamma_mul_of_ne hqr.symm, mul_neg, neg_mul, neg_neg, ← mul_assoc]
        _ = -(kaufmanGamma n p * kaufmanGamma n r) := by
              rw [kaufmanGamma_mul_self, one_mul, kaufmanGamma_mul_of_ne hpr.symm]
    rw [h1, h2, sub_neg_eq_add, two_smul]
  have htwo_eq : ∀ {p r : Fin (2 * n)}, p ≠ r →
      (-(1 / 4 : ℂ)) • ((2 : ℂ) • (kaufmanGamma n p * kaufmanGamma n r)) =
        -(I • kastJ n p r) := by
    intro p r hpr
    rw [kastJ_eq_of_ne hpr, smul_smul, smul_smul, ← neg_smul]
    congr 1
    have hI2 : I * I = -1 := Complex.I_mul_I
    linear_combination -(1 / 2 : ℂ) * hI2
  by_cases hαγ : α = γ
  · subst hαγ
    by_cases hβδ : β = δ
    · subst hβδ
      simp only [↓reduceIte, sub_self, smul_zero, Ne.symm hαβ, hαβ, kastJ_self, add_zero]
    · have hβα : β ≠ α := Ne.symm hαβ
      simp only [↓reduceIte, hβδ, hγδ, hβα, add_zero, sub_zero]
      have hLHS : (kaufmanGamma n α * kaufmanGamma n β) * (kaufmanGamma n α * kaufmanGamma n δ) -
          (kaufmanGamma n α * kaufmanGamma n δ) * (kaufmanGamma n α * kaufmanGamma n β) =
          -((2 : ℂ) • (kaufmanGamma n β * kaufmanGamma n δ)) := by
        rw [kaufmanGamma_mul_of_ne hαβ]
        simp only [neg_mul, mul_neg, sub_neg_eq_add]
        have h := hswap hβα hβδ hγδ
        rw [← h]; abel
      rw [hLHS, smul_neg, htwo_eq hβδ, neg_neg]
  · by_cases hβδ : β = δ
    · subst hβδ
      have hβγ : β ≠ γ := Ne.symm hγδ
      simp only [hαγ, ↓reduceIte, zero_add, hαβ, hβγ, sub_zero]
      have hLHS : (kaufmanGamma n α * kaufmanGamma n β) * (kaufmanGamma n γ * kaufmanGamma n β) -
          (kaufmanGamma n γ * kaufmanGamma n β) * (kaufmanGamma n α * kaufmanGamma n β) =
          -((2 : ℂ) • (kaufmanGamma n α * kaufmanGamma n γ)) := by
        rw [kaufmanGamma_mul_of_ne hγδ]
        simp only [mul_neg, neg_mul, sub_neg_eq_add]
        have h := hswap hαβ hαγ hβγ
        rw [← h]; abel
      rw [hLHS, smul_neg, htwo_eq hαγ, neg_neg]
    · by_cases hαδ : α = δ
      · subst hαδ
        by_cases hβγ : β = γ
        · subst hβγ
          simp only [hαγ, hβδ, ↓reduceIte, zero_add, kastJ_self, sub_zero, smul_zero]
          rw [kaufmanGamma_mul_of_ne hαβ, neg_mul, mul_neg, sub_self, smul_zero]
        · simp only [hαγ, hβδ, ↓reduceIte, hβγ, zero_add, zero_sub, sub_zero]
          have hLHS :
              (kaufmanGamma n α * kaufmanGamma n β) * (kaufmanGamma n γ * kaufmanGamma n α) -
                (kaufmanGamma n γ * kaufmanGamma n α) * (kaufmanGamma n α * kaufmanGamma n β) =
              (2 : ℂ) • (kaufmanGamma n β * kaufmanGamma n γ) := by
            rw [kaufmanGamma_mul_of_ne hαβ, kaufmanGamma_mul_of_ne hγδ]
            simp only [neg_mul, mul_neg, neg_neg]
            exact hswap (Ne.symm hαβ) hβγ (Ne.symm hγδ)
          rw [hLHS, htwo_eq hβγ, smul_neg]
      · by_cases hβγ : β = γ
        · subst hβγ
          simp only [hαγ, hβδ, hαδ, ↓reduceIte, zero_add, sub_zero, zero_sub]
          rw [hswap hαβ hαδ hγδ, htwo_eq hαδ, smul_neg]
        · simp only [hαγ, hβδ, hαδ, hβγ, ↓reduceIte, add_zero, sub_self, smul_zero]
          have hcomm : (kaufmanGamma n α * kaufmanGamma n β) *
              (kaufmanGamma n γ * kaufmanGamma n δ) =
              (kaufmanGamma n γ * kaufmanGamma n δ) *
              (kaufmanGamma n α * kaufmanGamma n β) := by
            calc (kaufmanGamma n α * kaufmanGamma n β) * (kaufmanGamma n γ * kaufmanGamma n δ) =
                  kaufmanGamma n α * (kaufmanGamma n β * kaufmanGamma n γ) *
                    kaufmanGamma n δ := by
                    rw [mul_assoc, ← mul_assoc (kaufmanGamma n β), ← mul_assoc]
              _ = -((kaufmanGamma n α * kaufmanGamma n γ) *
                    (kaufmanGamma n β * kaufmanGamma n δ)) := by
                    rw [kaufmanGamma_mul_of_ne hβγ, mul_neg, neg_mul, mul_assoc, mul_assoc,
                      ← mul_assoc (kaufmanGamma n α)]
              _ = -(kaufmanGamma n γ * ((kaufmanGamma n α * kaufmanGamma n δ) *
                    kaufmanGamma n β)) := by
                    rw [kaufmanGamma_mul_of_ne hαγ, kaufmanGamma_mul_of_ne hβδ, neg_mul, mul_neg,
                      neg_neg, mul_assoc, ← mul_assoc (kaufmanGamma n α)]
              _ = (kaufmanGamma n γ * kaufmanGamma n δ) *
                    (kaufmanGamma n α * kaufmanGamma n β) := by
                    rw [kaufmanGamma_mul_of_ne hαδ, neg_mul, mul_neg, neg_neg, mul_assoc,
                      ← mul_assoc (kaufmanGamma n γ)]
          rw [hcomm, sub_self, smul_zero]

/-- **Exact `so(2n, ℂ)` commutation relations** for the projected generators `kastJProj` (eq. 5123):
$[J^\pm_{\alpha\beta}, J^\pm_{\gamma\delta}] = i(\delta_{\alpha\gamma} J^\pm_{\beta\delta} +
\delta_{\beta\delta} J^\pm_{\alpha\gamma} - \delta_{\alpha\delta} J^\pm_{\beta\gamma} -
\delta_{\beta\gamma} J^\pm_{\alpha\delta})$. -/
theorem commutator_kastJProj (n : ℕ) (s : Bool) (α β γ δ : Fin (2 * n)) :
    commutatorOp (kastJProj n s α β) (kastJProj n s γ δ) =
      I • ((if α = γ then kastJProj n s β δ else 0) +
        (if β = δ then kastJProj n s α γ else 0) -
        (if α = δ then kastJProj n s β γ else 0) -
        (if β = γ then kastJProj n s α δ else 0)) := by
  have hmul : ∀ p q r t : Fin (2 * n),
      kastJProj n s p q * kastJProj n s r t = kaufmanProj n s * (kastJ n p q * kastJ n r t) := by
    intro p q r t
    rw [kastJProj_def, kastJProj_def]
    calc (kaufmanProj n s * kastJ n p q) * (kaufmanProj n s * kastJ n r t) =
          kaufmanProj n s * (kastJ n p q * kaufmanProj n s) * kastJ n r t := by
            rw [mul_assoc, ← mul_assoc (kastJ n p q), ← mul_assoc]
      _ = (kaufmanProj n s * kaufmanProj n s) * (kastJ n p q * kastJ n r t) := by
            rw [(kastProj_comm_kastJ n s p q).symm.eq, ← mul_assoc, mul_assoc (kaufmanProj n s * _)]
      _ = kaufmanProj n s * (kastJ n p q * kastJ n r t) := by rw [kaufmanProj_mul_self]
  rw [commutatorOp_eq_mul_sub_mul, hmul, hmul, ← mul_sub, ← commutatorOp_eq_mul_sub_mul,
    commutator_kastJ, mul_smul_comm]
  congr 1
  simp only [mul_sub, mul_add]
  congr 1 <;> congr 1 <;> split_ifs <;> simp [kastJProj_def]

/-- Concrete compiled-source erratum witness on `QubitSpace 2`: line 5165 prints the factor `I / 4`
instead of `I` in $[J^+_{01}, J^+_{12}] = -i J^+_{02}$, which fails on $|00\rangle$. -/
theorem commutator_kastJProj_quarter_erratum :
    commutatorOp (kastJProj 2 true ⟨0, by omega⟩ ⟨1, by omega⟩)
        (kastJProj 2 true ⟨1, by omega⟩ ⟨2, by omega⟩) ≠
      (I / 4) • (-kastJProj 2 true ⟨0, by omega⟩ ⟨2, by omega⟩) := by
  rw [commutator_kastJProj]
  have h01 : (⟨0, by omega⟩ : Fin 4) ≠ ⟨1, by omega⟩ := by decide
  have h12 : (⟨1, by omega⟩ : Fin 4) ≠ ⟨2, by omega⟩ := by decide
  have h02 : (⟨0, by omega⟩ : Fin 4) ≠ ⟨2, by omega⟩ := by decide
  simp only [h01, h12, h02, ↓reduceIte, add_zero, sub_zero, zero_sub]
  intro h
  have hdiff : ((3 : ℂ) / 4 * I) • kastJProj 2 true ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 := by
    have hsub : I • (-kastJProj 2 true ⟨0, by omega⟩ ⟨2, by omega⟩) -
        (I / 4) • (-kastJProj 2 true ⟨0, by omega⟩ ⟨2, by omega⟩) = 0 := sub_eq_zero.mpr h
    rw [smul_neg, smul_neg, sub_neg_eq_add, ← neg_smul, ← add_smul] at hsub
    have hc : (-I + I / 4 : ℂ) = -((3 : ℂ) / 4 * I) := by ring
    rw [hc, neg_smul, neg_eq_zero] at hsub
    exact hsub
  have hcne : ((3 : ℂ) / 4 * I) ≠ 0 := by simp [Complex.I_ne_zero]
  have hJ0 : kastJProj 2 true ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 :=
    (smul_eq_zero.mp hdiff).resolve_left hcne
  have hJ0' : kaufmanProj 2 true * (-(I / 2) • (kaufmanGamma 2 ⟨0, by omega⟩ *
      kaufmanGamma 2 ⟨2, by omega⟩)) = 0 := by
    rw [← kastJ_eq_of_ne h02]; exact hJ0
  have hx := congrArg (fun v ↦ v.ofLp (fun i : Fin 2 ↦ decide (i = 0)))
    (LinearMap.congr_fun hJ0' (ket (fun _ : Fin 2 ↦ false)))
  simp only [kaufmanProj_def, ↓reduceIte, one_smul, end_mul_apply, LinearMap.smul_apply,
    LinearMap.add_apply, end_one_apply, kaufmanParity_apply, kaufmanGamma_apply, ket_apply,
    LinearMap.zero_apply, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul] at hx
  have htrue : (fun i : Fin 2 ↦ if i.val < 1 then
      !(if i.val < 0 then !decide (i = 0) else decide (i = 0))
      else (if i.val < 0 then !decide (i = 0) else decide (i = 0))) =
      fun _ : Fin 2 ↦ false := by
    ext i; fin_cases i <;> decide
  have hfalse : (fun i : Fin 2 ↦ if i.val < 1 then
      !(if i.val < 0 then !!decide (i = 0) else !decide (i = 0))
      else (if i.val < 0 then !!decide (i = 0) else !decide (i = 0))) ≠
      fun _ : Fin 2 ↦ false := by
    intro hf; have := congrFun hf 0; simp at this
  simp only [htrue, hfalse, ↓reduceIte] at hx
  norm_num [Complex.I_ne_zero] at hx

/-- Pauli-$X_r$ in terms of unprojected bilinears: $X_r = 2 J_{2r+1, 2r}$ (L5170). -/
theorem pauliXOp_eq_two_smul_kastJ (n : ℕ) (r : Fin n) :
    pauliXOp r = (2 : ℂ) • kastJ n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ := by
  have hne : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * r.val, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  rw [kastJ_eq_of_ne hne, smul_smul, kaufmanGamma_mul_of_ne hne, smul_neg, ← neg_smul,
    show -(2 * -(I / 2)) = I by ring, kaufmanGamma_even_mul_odd]

/-- Pauli-$X_r$ in terms of projected bilinears: $X_r = 2(J^+_{2r+1, 2r} + J^-_{2r+1, 2r})$
(eq. 5169). -/
theorem pauliXOp_eq_kastJProj (n : ℕ) (r : Fin n) :
    pauliXOp r =
      (2 : ℂ) • (kastJProj n true ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ +
        kastJProj n false ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩) := by
  rw [← kastJ_eq_sum_proj, pauliXOp_eq_two_smul_kastJ]

/-- Bulk nearest-neighbor bond $Z_r Z_{r+1} = 2 J_{2(r+1), 2r+1}$ for $r + 1 < n$ (L5174). -/
theorem pauliZOp_mul_succ_eq_two_smul_kastJ {n : ℕ} (r : Fin n) (hr : r.val + 1 < n) :
    pauliZOp r * pauliZOp ⟨r.val + 1, hr⟩ =
      (2 : ℂ) • kastJ n ⟨2 * (r.val + 1), by omega⟩ ⟨2 * r.val + 1, by omega⟩ := by
  have hne : (⟨2 * (r.val + 1), by omega⟩ : Fin (2 * n)) ≠ ⟨2 * r.val + 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  rw [kastJ_eq_of_ne hne, smul_smul, show (2 : ℂ) * -(I / 2) = -I by ring,
    kaufmanGamma_succ_even_mul_odd r hr]

/-- Bulk nearest-neighbor bond in terms of projected bilinears (eq. 5174):
$Z_r Z_{r+1} = 2(J^+_{2(r+1), 2r+1} + J^-_{2(r+1), 2r+1})$. -/
theorem pauliZOp_mul_succ_eq_kastJProj {n : ℕ} (r : Fin n) (hr : r.val + 1 < n) :
    pauliZOp r * pauliZOp ⟨r.val + 1, hr⟩ =
      (2 : ℂ) • (kastJProj n true ⟨2 * (r.val + 1), by omega⟩ ⟨2 * r.val + 1, by omega⟩ +
        kastJProj n false ⟨2 * (r.val + 1), by omega⟩ ⟨2 * r.val + 1, by omega⟩) := by
  rw [← kastJ_eq_sum_proj, pauliZOp_mul_succ_eq_two_smul_kastJ r hr]

/-- Boundary periodic bond in terms of projected bilinears (eq. 5175):
$Z_{n-1} Z_0 = -2(J^+_{0, 2n-1} - J^-_{0, 2n-1})$ for all $n \ge 1$. -/
theorem pauliZOp_boundary_eq_kastJProj {n : ℕ} (hn : 1 ≤ n) :
    pauliZOp ⟨n - 1, by omega⟩ * pauliZOp ⟨0, by omega⟩ =
      (-2 : ℂ) • (kastJProj n true ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩ -
        kastJProj n false ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩) := by
  have hne : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * n - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have h0 := kaufmanGamma_zero_mul_last hn
  have h1 : pauliZOp ⟨n - 1, by omega⟩ * pauliZOp ⟨0, by omega⟩ =
      (-2 : ℂ) • (kaufmanParity n * kastJ n ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩) := by
    rw [kastJ_eq_of_ne hne, mul_smul_comm, smul_smul, show (-2 : ℂ) * -(I / 2) = I by ring,
      ← mul_smul_comm, h0, ← mul_assoc, kaufmanParity_mul_self, one_mul]
  rw [h1, kastJ_eq_sum_proj, mul_add, kastUX_mul_kastJProj, kastUX_mul_kastJProj]
  simp [sub_eq_add_neg]

/-! ### 2. Sector Factorization $V = V^+ V^-$ & Exact Partition-Function Bridge (L5177–5208) -/

/-- Spinor exponential $\exp(\theta J_{\alpha\beta})$ on `QubitSpace n` (matching
`kaufmanPlaneRot n α β (-I * θ)` for $\alpha \ne \beta$ and $1$ for $\alpha = \beta$). -/
noncomputable def kastExpJ (n : ℕ) (α β : Fin (2 * n)) (θ : ℂ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  if α = β then 1 else kaufmanPlaneRot n α β (-I * θ)

/-- Definitional expansion of `kastExpJ`. -/
theorem kastExpJ_def (n : ℕ) (α β : Fin (2 * n)) (θ : ℂ) :
    kastExpJ n α β θ = if α = β then 1 else kaufmanPlaneRot n α β (-I * θ) := by
  rfl

/-- For $\alpha \ne \beta$, `kastExpJ n α β θ = kaufmanPlaneRot n α β (-I * θ)`. -/
theorem kastExpJ_of_ne {n : ℕ} {α β : Fin (2 * n)} (hαβ : α ≠ β) (θ : ℂ) :
    kastExpJ n α β θ = kaufmanPlaneRot n α β (-I * θ) := by
  simp [kastExpJ_def, hαβ]

/-- For all $\alpha, \beta$, `kastExpJ n α β θ` equals the Banach-algebra exponential
$\exp(\theta J_{\alpha\beta})$. -/
theorem kastExpJ_eq_exp (n : ℕ) (α β : Fin (2 * n)) (θ : ℂ) :
    (kastExpJ n α β θ).toContinuousLinearMap =
      NormedSpace.exp (θ • (kastJ n α β).toContinuousLinearMap) := by
  by_cases hαβ : α = β
  · subst hαβ
    have h0 : θ • (kastJ n α α).toContinuousLinearMap = 0 := by ext ψ x; simp
    rw [h0, NormedSpace.exp_zero]
    ext ψ x; simp [kastExpJ_def]
  · rw [kastExpJ_of_ne hαβ, kaufmanPlaneRot_eq_exp hαβ, kastJ_eq_of_ne hαβ, map_smul, smul_smul]
    congr 2; ring

/-- Hyperbolic expansion of `kastExpJ` for $\alpha \ne \beta$:
$\exp(\theta J_{\alpha\beta}) = \cosh(\theta/2) \cdot 1 +
\sinh(\theta/2) \cdot (2 J_{\alpha\beta})$. -/
theorem kastExpJ_eq_kaufmanExpPauli {n : ℕ} {α β : Fin (2 * n)} (hαβ : α ≠ β) (θ : ℂ) :
    kastExpJ n α β θ = kaufmanExpPauli (θ / 2) ((2 : ℂ) • kastJ n α β) := by
  rw [kastExpJ_of_ne hαβ, kaufmanPlaneRot_def, kaufmanExpPauli_def, kastJ_eq_of_ne hαβ, smul_smul,
    smul_smul, show -I * θ / 2 = -(θ / 2 * I) by ring, Complex.cos_neg, Complex.cos_mul_I,
    Complex.sin_neg, Complex.sin_mul_I]
  congr 2
  ring

/-- Sector projectors commute with `kastExpJ`. -/
theorem kastProj_comm_kastExpJ (n : ℕ) (s : Bool) (α β : Fin (2 * n)) (θ : ℂ) :
    Commute (kaufmanProj n s) (kastExpJ n α β θ) := by
  by_cases hαβ : α = β
  · subst hαβ; simp [kastExpJ_def]
  · rw [kastExpJ_of_ne hαβ, kaufmanPlaneRot_def]
    exact ((Commute.one_right _).smul_right _).add_right
      ((kastProj_comm_gamma_mul n s α β).smul_right _)

/-- Projected spinor exponential $\exp(\theta J^\pm_{\alpha\beta}) = P^\mp + P^\pm \exp(\theta
J_{\alpha\beta})$. -/
noncomputable def kastExpJProj (n : ℕ) (s : Bool) (α β : Fin (2 * n)) (θ : ℂ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  kaufmanProj n (!s) + kaufmanProj n s * kastExpJ n α β θ

/-- Definitional expansion of `kastExpJProj`. -/
theorem kastExpJProj_def (n : ℕ) (s : Bool) (α β : Fin (2 * n)) (θ : ℂ) :
    kastExpJProj n s α β θ = kaufmanProj n (!s) + kaufmanProj n s * kastExpJ n α β θ := by
  rfl

private lemma clm_exp_idempotent_mul {n : ℕ} (P A : QubitSpace n →L[ℂ] QubitSpace n)
    (hP : P * P = P) (hPA : Commute P A) :
    NormedSpace.exp (P * A) = (1 - P) + P * NormedSpace.exp A := by
  have hpow : ∀ k : ℕ, (P * A) ^ (k + 1) = P * A ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc P * A ^ (k + 1) * (P * A) = P * (A ^ (k + 1) * P) * A := by simp [mul_assoc]
        _ = (P * P) * A ^ (k + 1) * A := by
              rw [← (hPA.pow_right (k + 1)).eq]; simp [mul_assoc]
        _ = P * (A ^ (k + 1) * A) := by rw [hP, mul_assoc]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  dsimp only
  have hsumA : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • A ^ k) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) A
  have hsumPA : Summable fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • (P * A) ^ k) :=
    NormedSpace.expSeries_summable' (𝕂 := ℂ) (P * A)
  rw [← hsumPA.sum_add_tsum_nat_add 1, ← hsumA.sum_add_tsum_nat_add 1]
  simp only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul,
    mul_add, mul_one]
  have htail : (∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ • (P * A) ^ (k + 1)) =
      P * (∑' k : ℕ, ((k + 1).factorial : ℂ)⁻¹ • A ^ (k + 1)) := by
    have hcongr : (fun k : ℕ ↦ ((k + 1).factorial : ℂ)⁻¹ • (P * A) ^ (k + 1)) =
        fun k : ℕ ↦ P * (((k + 1).factorial : ℂ)⁻¹ • A ^ (k + 1)) := by
      ext k ψ x
      rw [hpow]
      simp
    rw [hcongr]
    exact (((summable_nat_add_iff 1).mpr hsumA).hasSum.mul_left P).tsum_eq
  rw [htail]
  abel

/-- For all $\alpha, \beta$, `kastExpJProj n s α β θ` equals the Banach-algebra exponential
$\exp(\theta J^\pm_{\alpha\beta})$. -/
theorem kastExpJProj_eq_exp (n : ℕ) (s : Bool) (α β : Fin (2 * n)) (θ : ℂ) :
    (kastExpJProj n s α β θ).toContinuousLinearMap =
      NormedSpace.exp (θ • (kastJProj n s α β).toContinuousLinearMap) := by
  let P := (kaufmanProj n s).toContinuousLinearMap
  let A := θ • (kastJ n α β).toContinuousLinearMap
  have hP : P * P = P := by
    ext ψ x
    exact congrArg (fun v ↦ v.ofLp x) (LinearMap.congr_fun (kaufmanProj_mul_self n s) ψ)
  have hPA : Commute P A := by
    ext ψ x
    have hc := congrArg (fun v ↦ v.ofLp x)
      (LinearMap.congr_fun ((kastProj_comm_kastJ n s α β).smul_right θ) ψ)
    exact hc
  have hEq : θ • (kastJProj n s α β).toContinuousLinearMap = P * A := by
    ext ψ x
    simp [P, A, kastJProj_def]
  rw [hEq, clm_exp_idempotent_mul P A hP hPA, ← kastExpJ_eq_exp n α β θ]
  have h1mP : (1 : QubitSpace n →L[ℂ] QubitSpace n) - P =
      (kaufmanProj n (!s)).toContinuousLinearMap := by
    ext ψ x
    have hsum : kaufmanProj n s + kaufmanProj n (!s) = 1 := by
      cases s
      · rw [add_comm]; exact kaufmanProj_add n
      · exact kaufmanProj_add n
    have hx := congrArg (fun v ↦ v.ofLp x) (LinearMap.congr_fun hsum ψ)
    simp only [LinearMap.add_apply, PiLp.add_apply, end_one_apply] at hx
    simp only [P, sub_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.coe_id', id_eq,
      LinearMap.coe_toContinuousLinearMap', PiLp.sub_apply]
    linear_combination -hx
  rw [h1mP]
  ext ψ x
  simp [kastExpJProj_def, P]

/-- Sector-embedded operator $P^\mp + P^\pm A$, preserving the $s$-sector action of $A$ while
acting as the identity on the complementary sector. -/
private noncomputable def sectorEmbed (n : ℕ) (s : Bool) (A : QubitSpace n →ₗ[ℂ] QubitSpace n) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  kaufmanProj n (!s) + kaufmanProj n s * A

private lemma sectorEmbed_mul {n : ℕ} (s : Bool) {A B : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hA : Commute (kaufmanProj n s) A) :
    sectorEmbed n s A * sectorEmbed n s B = sectorEmbed n s (A * B) := by
  have hnot1 : kaufmanProj n (!s) * kaufmanProj n s = 0 := by
    cases s
    · simpa using kaufmanProj_mul_not n true
    · simpa using kaufmanProj_mul_not n false
  have hnot2 : kaufmanProj n s * kaufmanProj n (!s) = 0 := kaufmanProj_mul_not n s
  have hcomm_not : Commute (kaufmanProj n (!s)) A := by
    have hsum : kaufmanProj n (!s) = 1 - kaufmanProj n s := by
      have h := kaufmanProj_add n
      cases s
      · exact eq_sub_of_add_eq h
      · exact eq_sub_of_add_eq' h
    rw [hsum]; exact (Commute.one_left A).sub_left hA
  unfold sectorEmbed
  rw [add_mul, mul_add, mul_add, kaufmanProj_mul_self, ← mul_assoc, hnot1, zero_mul, add_zero]
  have ht1 : (kaufmanProj n s * A) * kaufmanProj n (!s) = 0 := by
    rw [mul_assoc, ← hcomm_not.eq, ← mul_assoc, hnot2, zero_mul]
  have ht2 : (kaufmanProj n s * A) * (kaufmanProj n s * B) = kaufmanProj n s * (A * B) := by
    calc (kaufmanProj n s * A) * (kaufmanProj n s * B) =
          kaufmanProj n s * (A * kaufmanProj n s) * B := by
            rw [mul_assoc, ← mul_assoc A, ← mul_assoc]
      _ = (kaufmanProj n s * kaufmanProj n s) * (A * B) := by
            rw [← hA.eq, ← mul_assoc, mul_assoc (kaufmanProj n s * _)]
      _ = kaufmanProj n s * (A * B) := by rw [kaufmanProj_mul_self]
  rw [ht1, zero_add, ht2]

private lemma sectorEmbed_list_prod {n : ℕ} (s : Bool) :
    ∀ l : List (QubitSpace n →ₗ[ℂ] QubitSpace n),
      (∀ A ∈ l, Commute (kaufmanProj n s) A) →
      (l.map (sectorEmbed n s)).prod = sectorEmbed n s l.prod
  | [], _ => by
    simp only [List.map_nil, List.prod_nil, sectorEmbed, mul_one]
    cases s
    · exact (kaufmanProj_add n).symm
    · rw [add_comm]; exact (kaufmanProj_add n).symm
  | A :: tl, h => by
    have hA : Commute (kaufmanProj n s) A := h A List.mem_cons_self
    have htl := sectorEmbed_list_prod s tl fun B hB ↦ h B (List.mem_cons_of_mem A hB)
    rw [List.map_cons, List.prod_cons, List.prod_cons, htl, sectorEmbed_mul s hA]

private lemma sectorEmbed_mul_opposite {n : ℕ} {A B : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hA : Commute (kaufmanProj n true) A) :
    sectorEmbed n true A * sectorEmbed n false B =
      kaufmanProj n true * A + kaufmanProj n false * B := by
  have h10 : kaufmanProj n true * kaufmanProj n false = 0 := kaufmanProj_mul_not n true
  have h01 : kaufmanProj n false * kaufmanProj n true = 0 := by
    simpa using kaufmanProj_mul_not n false
  have hA0 : Commute (kaufmanProj n false) A := by
    have hsub : kaufmanProj n false = 1 - kaufmanProj n true :=
      eq_sub_of_add_eq' (kaufmanProj_add n)
    rw [hsub]; exact (Commute.one_left A).sub_left hA
  unfold sectorEmbed
  simp only [Bool.not_true, Bool.not_false]
  rw [add_mul, mul_add, mul_add, h01, zero_add, ← mul_assoc, kaufmanProj_mul_self]
  have ht1 : (kaufmanProj n true * A) * kaufmanProj n true = kaufmanProj n true * A := by
    rw [mul_assoc, ← hA.eq, ← mul_assoc, kaufmanProj_mul_self]
  have ht2 : (kaufmanProj n true * A) * (kaufmanProj n false * B) = 0 := by
    calc (kaufmanProj n true * A) * (kaufmanProj n false * B) =
          kaufmanProj n true * (A * kaufmanProj n false) * B := by simp [mul_assoc]
      _ = (kaufmanProj n true * kaufmanProj n false) * A * B := by rw [← hA0.eq]; simp [mul_assoc]
      _ = 0 := by rw [h10, zero_mul, zero_mul]
  rw [ht1, ht2, add_zero, add_comm]

private lemma sectorEmbed_comm_opposite {n : ℕ} {A B : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hA : Commute (kaufmanProj n true) A) (hB : Commute (kaufmanProj n false) B) :
    Commute (sectorEmbed n true A) (sectorEmbed n false B) := by
  have h10 : kaufmanProj n true * kaufmanProj n false = 0 := kaufmanProj_mul_not n true
  have h01 : kaufmanProj n false * kaufmanProj n true = 0 := by
    simpa using kaufmanProj_mul_not n false
  have hB1 : Commute (kaufmanProj n true) B := by
    have hsub : kaufmanProj n true = 1 - kaufmanProj n false :=
      eq_sub_of_add_eq (kaufmanProj_add n)
    rw [hsub]; exact (Commute.one_left B).sub_left hB
  rw [Commute, SemiconjBy, sectorEmbed_mul_opposite hA]
  unfold sectorEmbed
  simp only [Bool.not_true, Bool.not_false]
  rw [add_mul, mul_add, mul_add, h10, zero_add, ← mul_assoc, kaufmanProj_mul_self]
  have ht1 : (kaufmanProj n false * B) * kaufmanProj n false = kaufmanProj n false * B := by
    rw [mul_assoc, ← hB.eq, ← mul_assoc, kaufmanProj_mul_self]
  have ht2 : (kaufmanProj n false * B) * (kaufmanProj n true * A) = 0 := by
    calc (kaufmanProj n false * B) * (kaufmanProj n true * A) =
          kaufmanProj n false * (B * kaufmanProj n true) * A := by simp [mul_assoc]
      _ = (kaufmanProj n false * kaufmanProj n true) * B * A := by rw [← hB1.eq]; simp [mul_assoc]
      _ = 0 := by rw [h01, zero_mul, zero_mul]
  rw [ht1, ht2, add_zero]

/-- Kastening's half-step inter-row operator $V_{a/2} = \prod_{r=0}^{n-1} \exp(\bar a J_{2r+1, 2r})$
(eq. 5179). -/
noncomputable def kastVaHalf (n : ℕ) (aDual : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (List.ofFn fun r : Fin n ↦
    kastExpJ n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ (aDual : ℂ)).prod

/-- Definitional formula for `kastVaHalf`. -/
theorem kastVaHalf_def (n : ℕ) (aDual : ℝ) :
    kastVaHalf n aDual =
      (List.ofFn fun r : Fin n ↦
        kastExpJ n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ (aDual : ℂ)).prod := by rfl

/-- Sector-projected half-step operator
$V_{a/2}^\pm = \prod_{r=0}^{n-1} \exp(\bar a J^\pm_{2r+1, 2r})$ (eq. 5186). -/
noncomputable def kastVaHalfProj (n : ℕ) (s : Bool) (aDual : ℝ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (List.ofFn fun r : Fin n ↦
    kastExpJProj n s ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ (aDual : ℂ)).prod

/-- Unprojected sector intra-row operator
$\exp(\mp 2b J_{0, 2n-1}) \prod_{r=0}^{n-2} \exp(2b J_{2(r+1), 2r+1})$ (eq. 5193). -/
noncomputable def kastVbUnproj (n : ℕ) (s : Bool) (b : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  if hn : 1 ≤ n then
    kastExpJ n ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩ ((if s then (-2 : ℂ) else 2) * (b : ℂ)) *
      (List.ofFn fun r : Fin (n - 1) ↦
        kastExpJ n ⟨2 * (r.val + 1), by omega⟩ ⟨2 * r.val + 1, by omega⟩ (2 * (b : ℂ))).prod
  else 1

/-- Definitional formula for `kastVbUnproj`. -/
theorem kastVbUnproj_def (n : ℕ) (s : Bool) (b : ℝ) :
    kastVbUnproj n s b =
      if hn : 1 ≤ n then
        kastExpJ n ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩ ((if s then (-2 : ℂ) else 2) * (b : ℂ)) *
          (List.ofFn fun r : Fin (n - 1) ↦
            kastExpJ n ⟨2 * (r.val + 1), by omega⟩ ⟨2 * r.val + 1, by omega⟩ (2 * (b : ℂ))).prod
      else 1 := by rfl

/-- Sector-projected intra-row operator
$V_b^\pm = \exp(\mp 2b J^\pm_{0, 2n-1}) \prod_{r=0}^{n-2} \exp(2b J^\pm_{2(r+1), 2r+1})$
(eq. 5193). -/
noncomputable def kastVbProj (n : ℕ) (s : Bool) (b : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  if hn : 1 ≤ n then
    kastExpJProj n s ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩
        ((if s then (-2 : ℂ) else 2) * (b : ℂ)) *
      (List.ofFn fun r : Fin (n - 1) ↦
        kastExpJProj n s ⟨2 * (r.val + 1), by omega⟩ ⟨2 * r.val + 1, by omega⟩ (2 * (b : ℂ))).prod
  else 1

/-- Kastening's symmetrized reduced transfer operator $V = V_{a/2} V_b V_{a/2}$ (eq. 5202). -/
noncomputable def kastV (n : ℕ) (aDual b : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  kastVaHalf n aDual * kaufmanVa n b * kastVaHalf n aDual

/-- Sector-projected symmetrized transfer operator $V^\pm = V_{a/2}^\pm V_b^\pm V_{a/2}^\pm$
(eq. 5206). -/
noncomputable def kastVProj (n : ℕ) (s : Bool) (aDual b : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  kastVaHalfProj n s aDual * kastVbProj n s b * kastVaHalfProj n s aDual

/-- Unprojected sector symmetrized transfer operator
$V_{\mathrm{unproj}}^\pm = V_{a/2} V_{b,\mathrm{unproj}}^\pm V_{a/2}$. -/
noncomputable def kastVUnproj (n : ℕ) (s : Bool) (aDual b : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  kastVaHalf n aDual * kastVbUnproj n s b * kastVaHalf n aDual

/-- Definitional formula for `kastVUnproj`. -/
theorem kastVUnproj_def (n : ℕ) (s : Bool) (aDual b : ℝ) :
    kastVUnproj n s aDual b =
      kastVaHalf n aDual * kastVbUnproj n s b * kastVaHalf n aDual := by rfl

/-- Equality $V_{a/2} = \prod_{r=0}^{n-1} \exp(\frac{\bar a}{2} X_r)$ (eq. 5179). -/
theorem kastVaHalf_eq_prod_expPauli (n : ℕ) (aDual : ℝ) :
    kastVaHalf n aDual =
      (List.ofFn fun r : Fin n ↦ kaufmanExpPauli ((aDual / 2 : ℝ) : ℂ) (pauliXOp r)).prod := by
  unfold kastVaHalf
  refine congrArg List.prod (congrArg List.ofFn (funext fun r ↦ ?_))
  have hne : (⟨2 * r.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * r.val, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  rw [kastExpJ_eq_kaufmanExpPauli hne, ← pauliXOp_eq_two_smul_kastJ]
  push_cast; rfl

/-- Squaring identity $V_{a/2}^2 = \prod_{r=0}^{n-1} \exp(\bar a X_r)$. -/
theorem kastVaHalf_mul_self (n : ℕ) (aDual : ℝ) :
    kastVaHalf n aDual * kastVaHalf n aDual =
      (List.ofFn fun r : Fin n ↦ kaufmanExpPauli (aDual : ℂ) (pauliXOp r)).prod := by
  rw [kastVaHalf_eq_prod_expPauli]
  have hcomm : ∀ r s : Fin n,
      Commute (kaufmanExpPauli ((aDual / 2 : ℝ) : ℂ) (pauliXOp r))
        (kaufmanExpPauli ((aDual / 2 : ℝ) : ℂ) (pauliXOp s)) := by
    intro r s
    rw [kaufmanExpPauli_def, kaufmanExpPauli_def]
    exact ((Commute.one_left _).smul_left _ |>.add_left
      ((Commute.one_right _).smul_left _)).smul_right _ |>.add_right
      (((Commute.one_left _).smul_left _ |>.add_left
        ((kaufman_pauliXOp_comm r s).smul_left _)).smul_right _)
  have hlist : ∀ l : List (Fin n),
      (l.map fun r ↦ kaufmanExpPauli ((aDual / 2 : ℝ) : ℂ) (pauliXOp r)).prod *
        (l.map fun r ↦ kaufmanExpPauli ((aDual / 2 : ℝ) : ℂ) (pauliXOp r)).prod =
      (l.map fun r ↦ kaufmanExpPauli (aDual : ℂ) (pauliXOp r)).prod := by
    intro l
    induction l with
    | nil => simp
    | cons r tl ih =>
      simp only [List.map_cons, List.prod_cons]
      have hc : Commute (kaufmanExpPauli ((aDual / 2 : ℝ) : ℂ) (pauliXOp r))
          (tl.map fun s ↦ kaufmanExpPauli ((aDual / 2 : ℝ) : ℂ) (pauliXOp s)).prod :=
        Commute.list_prod_right _ _ fun A hA ↦ by
          rcases List.mem_map.mp hA with ⟨s, _, rfl⟩; exact hcomm r s
      calc _ = (kaufmanExpPauli ((aDual / 2 : ℝ) : ℂ) (pauliXOp r) *
                kaufmanExpPauli ((aDual / 2 : ℝ) : ℂ) (pauliXOp r)) *
              ((tl.map fun s ↦ kaufmanExpPauli ((aDual / 2 : ℝ) : ℂ) (pauliXOp s)).prod *
                (tl.map fun s ↦ kaufmanExpPauli ((aDual / 2 : ℝ) : ℂ) (pauliXOp s)).prod) := by
              rw [mul_assoc, ← mul_assoc (tl.map _).prod, ← hc.eq, mul_assoc, ← mul_assoc]
        _ = _ := by
              rw [kaufmanExpPauli_mul_of_sq_eq_one _ _ (kaufman_pauliXOp_mul_self r), ih]
              congr 2; push_cast; ring
  rw [List.ofFn_eq_map, List.ofFn_eq_map, hlist]

/-- Sector projectors commute with `kastVaHalf`. -/
theorem kastProj_comm_kastVaHalf (n : ℕ) (s : Bool) (aDual : ℝ) :
    Commute (kaufmanProj n s) (kastVaHalf n aDual) := by
  unfold kastVaHalf
  refine Commute.list_prod_right _ _ fun A hA ↦ ?_
  rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩
  exact kastProj_comm_kastExpJ n s _ _ _

/-- Sector projectors commute with `kastVbUnproj`. -/
theorem kastProj_comm_kastVbUnproj (n : ℕ) (s t : Bool) (b : ℝ) :
    Commute (kaufmanProj n s) (kastVbUnproj n t b) := by
  unfold kastVbUnproj
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceDIte]
    refine (kastProj_comm_kastExpJ n s _ _ _).mul_right ?_
    refine Commute.list_prod_right _ _ fun A hA ↦ ?_
    rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩
    exact kastProj_comm_kastExpJ n s _ _ _
  · simp only [hn, ↓reduceDIte]
    exact Commute.one_right _

/-- Sector projectors commute with `kastVUnproj`. -/
theorem kastProj_comm_kastVUnproj (n : ℕ) (s t : Bool) (aDual b : ℝ) :
    Commute (kaufmanProj n s) (kastVUnproj n t aDual b) :=
  ((kastProj_comm_kastVaHalf n s aDual).mul_right (kastProj_comm_kastVbUnproj n s t b)).mul_right
    (kastProj_comm_kastVaHalf n s aDual)

private lemma kastVaHalfProj_eq_sectorEmbed (n : ℕ) (s : Bool) (aDual : ℝ) :
    kastVaHalfProj n s aDual = sectorEmbed n s (kastVaHalf n aDual) := by
  unfold kastVaHalfProj kastVaHalf
  rw [List.ofFn_eq_map, List.ofFn_eq_map]
  have hmap : (List.finRange n).map (fun r : Fin n ↦
      kastExpJProj n s ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ (aDual : ℂ)) =
      ((List.finRange n).map fun r : Fin n ↦
        kastExpJ n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ (aDual : ℂ)).map
        (sectorEmbed n s) := by
    rw [List.map_map]; rfl
  rw [hmap, sectorEmbed_list_prod]
  intro A hA
  rcases List.mem_map.mp hA with ⟨r, _, rfl⟩
  exact kastProj_comm_kastExpJ n s _ _ _

private lemma kastVbProj_eq_sectorEmbed (n : ℕ) (s : Bool) (b : ℝ) :
    kastVbProj n s b = sectorEmbed n s (kastVbUnproj n s b) := by
  unfold kastVbProj kastVbUnproj
  by_cases hn : 1 ≤ n
  · simp only [hn, ↓reduceDIte]
    have hlist : (List.ofFn fun r : Fin (n - 1) ↦
        kastExpJProj n s ⟨2 * (r.val + 1), by omega⟩ ⟨2 * r.val + 1, by omega⟩ (2 * (b : ℂ))).prod =
        sectorEmbed n s (List.ofFn fun r : Fin (n - 1) ↦
          kastExpJ n ⟨2 * (r.val + 1), by omega⟩ ⟨2 * r.val + 1, by omega⟩ (2 * (b : ℂ))).prod := by
      rw [List.ofFn_eq_map, List.ofFn_eq_map]
      have hmap : (List.finRange (n - 1)).map (fun r : Fin (n - 1) ↦
          kastExpJProj n s ⟨2 * (r.val + 1), by omega⟩ ⟨2 * r.val + 1, by omega⟩ (2 * (b : ℂ))) =
          ((List.finRange (n - 1)).map fun r : Fin (n - 1) ↦
            kastExpJ n ⟨2 * (r.val + 1), by omega⟩ ⟨2 * r.val + 1, by omega⟩ (2 * (b : ℂ))).map
            (sectorEmbed n s) := by
        rw [List.map_map]; rfl
      rw [hmap, sectorEmbed_list_prod]
      intro A hA
      rcases List.mem_map.mp hA with ⟨r, _, rfl⟩
      exact kastProj_comm_kastExpJ n s _ _ _
    rw [hlist]
    exact sectorEmbed_mul s (kastProj_comm_kastExpJ n s _ _ _)
  · simp only [hn, ↓reduceDIte]
    unfold sectorEmbed; rw [mul_one]
    cases s
    · exact (kaufmanProj_add n).symm
    · rw [add_comm]; exact (kaufmanProj_add n).symm

private lemma kastVProj_eq_sectorEmbed (n : ℕ) (s : Bool) (aDual b : ℝ) :
    kastVProj n s aDual b = sectorEmbed n s (kastVUnproj n s aDual b) := by
  unfold kastVProj kastVUnproj
  rw [kastVaHalfProj_eq_sectorEmbed, kastVbProj_eq_sectorEmbed,
    sectorEmbed_mul s (kastProj_comm_kastVaHalf n s aDual),
    sectorEmbed_mul s ((kastProj_comm_kastVaHalf n s aDual).mul_right
      (kastProj_comm_kastVbUnproj n s s b))]

/-- Sector-projector expansion of `kastVProj`:
$V^\pm = P^\mp + P^\pm V_{\mathrm{unproj}}^\pm$. -/
theorem kastVProj_eq_proj_add (n : ℕ) (s : Bool) (aDual b : ℝ) :
    kastVProj n s aDual b = kaufmanProj n (!s) + kaufmanProj n s * kastVUnproj n s aDual b := by
  rw [kastVProj_eq_sectorEmbed]; rfl

/-- Sector action of $V_b$: $P^\pm V_b = P^\pm V_{b,\mathrm{unproj}}^\pm$ for all $n \ge 1$. -/
theorem kastProj_mul_kastVb {n : ℕ} (hn : 1 ≤ n) (s : Bool) (b : ℝ) :
    kaufmanProj n s * kaufmanVa n b = kaufmanProj n s * kastVbUnproj n s b := by
  rw [kaufmanVa_eq_prod_exp, kastVbUnproj]
  simp only [hn, ↓reduceDIte]
  have hsplit : (List.ofFn fun ν : Fin n ↦
      kaufmanExpPauli (b : ℂ) (pauliZOp ν * pauliZOp (finNext ν))).prod =
      kaufmanExpPauli (b : ℂ) (pauliZOp ⟨n - 1, by omega⟩ * pauliZOp ⟨0, by omega⟩) *
        (List.ofFn fun r : Fin (n - 1) ↦
          kastExpJ n ⟨2 * (r.val + 1), by omega⟩ ⟨2 * r.val + 1, by omega⟩ (2 * (b : ℂ))).prod := by
    have hcommZ : ∀ ν μ : Fin n,
        Commute (kaufmanExpPauli (b : ℂ) (pauliZOp ν * pauliZOp (finNext ν)))
          (kaufmanExpPauli (b : ℂ) (pauliZOp μ * pauliZOp (finNext μ))) := by
      intro ν μ
      have hZZ : Commute (pauliZOp ν * pauliZOp (finNext ν)) (pauliZOp μ * pauliZOp (finNext μ)) :=
        ((kaufman_pauliZOp_comm ν μ).mul_right (kaufman_pauliZOp_comm ν (finNext μ))).mul_left
          ((kaufman_pauliZOp_comm (finNext ν) μ).mul_right
            (kaufman_pauliZOp_comm (finNext ν) (finNext μ)))
      rw [kaufmanExpPauli_def, kaufmanExpPauli_def]
      exact ((Commute.one_left _).smul_left _ |>.add_left
        ((Commute.one_right _).smul_left _)).smul_right _ |>.add_right
        (((Commute.one_left _).smul_left _ |>.add_left (hZZ.smul_left _)).smul_right _)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [List.ofFn_succ', List.prod_concat]
    have hcomm_last : Commute
        (List.ofFn fun i : Fin k ↦
          kaufmanExpPauli (b : ℂ) (pauliZOp i.castSucc * pauliZOp (finNext i.castSucc))).prod
        (kaufmanExpPauli (b : ℂ) (pauliZOp (Fin.last k) * pauliZOp (finNext (Fin.last k)))) :=
      Commute.list_prod_left _ _ fun A hA ↦ by
        rcases List.mem_ofFn.mp hA with ⟨i, rfl⟩; exact hcommZ i.castSucc (Fin.last k)
    rw [hcomm_last.eq]
    congr 1
    · have hfl : finNext (Fin.last k) = ⟨0, by omega⟩ := Fin.ext (by simp [finNext_val])
      have hlast : Fin.last k = ⟨k + 1 - 1, by omega⟩ := Fin.ext (by simp)
      rw [hfl, hlast]
    · refine congrArg List.prod (List.ext_getElem (by simp) fun i h1 h2 ↦ ?_)
      have hik : i < k := by simpa using h1
      simp only [List.getElem_ofFn]
      have hne : (⟨2 * (i + 1), by omega⟩ : Fin (2 * (k + 1))) ≠ ⟨2 * i + 1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      have hstep := pauliZOp_mul_succ_eq_two_smul_kastJ (n := k + 1) ⟨i, by omega⟩ (by dsimp; omega)
      rw [kastExpJ_eq_kaufmanExpPauli hne,
        show (2 * (b : ℂ)) / 2 = (b : ℂ) by ring, ← hstep]
      have hcs : (⟨i, hik⟩ : Fin k).castSucc = (⟨i, by omega⟩ : Fin (k + 1)) := Fin.ext rfl
      have hfn : finNext (⟨i, by omega⟩ : Fin (k + 1)) = ⟨i + 1, by omega⟩ :=
        Fin.ext (by simp [finNext_val, Nat.mod_eq_of_lt (show i + 1 < k + 1 by omega)])
      rw [hcs, hfn]
  rw [hsplit, ← mul_assoc, ← mul_assoc]
  congr 1
  have hne : (⟨0, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * n - 1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; dsimp only at this; omega
  rw [kastExpJ_eq_kaufmanExpPauli hne, kaufmanExpPauli_def, kaufmanExpPauli_def,
    mul_add, mul_add, mul_smul_comm, mul_smul_comm, mul_smul_comm, mul_smul_comm,
    pauliZOp_boundary_eq_kastJProj hn, mul_smul_comm, mul_sub]
  have hP0 : kaufmanProj n s * kastJProj n true ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩ -
      kaufmanProj n s * kastJProj n false ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩ =
      (if s then (1 : ℂ) else -1) •
        (kaufmanProj n s * kastJ n ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩) := by
    rw [kastJProj_def, kastJProj_def, ← mul_assoc, ← mul_assoc]
    cases s
    · have h01 : kaufmanProj n false * kaufmanProj n true = 0 := by
        simpa using kaufmanProj_mul_not n false
      rw [h01, zero_mul, kaufmanProj_mul_self, zero_sub]; simp
    · have h10 : kaufmanProj n true * kaufmanProj n false = 0 := kaufmanProj_mul_not n true
      rw [kaufmanProj_mul_self, h10, zero_mul, sub_zero]; simp
  rw [hP0, smul_smul]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, show (2 : ℂ) * (b : ℂ) / 2 = (b : ℂ) by ring,
      mul_smul_comm, smul_smul]
    congr 2; ring
  · simp only [↓reduceIte, show (-2 : ℂ) * (b : ℂ) / 2 = -(b : ℂ) by ring,
      Complex.cosh_neg, Complex.sinh_neg, mul_smul_comm, smul_smul]
    congr 2; ring

/-- Sector factorization $V_{a/2} = V_{a/2}^+ V_{a/2}^-$ (eq. 5182). -/
theorem kastVaHalf_eq_mul_proj (n : ℕ) (aDual : ℝ) :
    kastVaHalf n aDual = kastVaHalfProj n true aDual * kastVaHalfProj n false aDual := by
  rw [kastVaHalfProj_eq_sectorEmbed, kastVaHalfProj_eq_sectorEmbed,
    sectorEmbed_mul_opposite (kastProj_comm_kastVaHalf n true aDual),
    ← add_mul, kaufmanProj_add, one_mul]

/-- Sector factorization $V_b = V_b^+ V_b^-$ for all $n \ge 1$ (eq. 5194). -/
theorem kastVb_eq_mul_proj {n : ℕ} (hn : 1 ≤ n) (b : ℝ) :
    kaufmanVa n b = kastVbProj n true b * kastVbProj n false b := by
  rw [kastVbProj_eq_sectorEmbed, kastVbProj_eq_sectorEmbed,
    sectorEmbed_mul_opposite (kastProj_comm_kastVbUnproj n true true b),
    ← kastProj_mul_kastVb hn true b, ← kastProj_mul_kastVb hn false b,
    ← add_mul, kaufmanProj_add, one_mul]

/-- Sector action $P^\pm V = P^\pm V_{\mathrm{unproj}}^\pm$ for all $n \ge 1$. -/
theorem kastProj_mul_kastV {n : ℕ} (hn : 1 ≤ n) (s : Bool) (aDual b : ℝ) :
    kaufmanProj n s * kastV n aDual b = kaufmanProj n s * kastVUnproj n s aDual b := by
  unfold kastV kastVUnproj
  calc kaufmanProj n s * (kastVaHalf n aDual * kaufmanVa n b * kastVaHalf n aDual) =
        kastVaHalf n aDual * (kaufmanProj n s * kaufmanVa n b) * kastVaHalf n aDual := by
          rw [← mul_assoc, ← mul_assoc, (kastProj_comm_kastVaHalf n s aDual).eq]; simp [mul_assoc]
    _ = kastVaHalf n aDual * (kaufmanProj n s * kastVbUnproj n s b) * kastVaHalf n aDual := by
          rw [kastProj_mul_kastVb hn s b]
    _ = kaufmanProj n s * (kastVaHalf n aDual * kastVbUnproj n s b * kastVaHalf n aDual) := by
          rw [← mul_assoc, ← (kastProj_comm_kastVaHalf n s aDual).eq]; simp [mul_assoc]

/-- Sector action on powers: $P^\pm V^m = P^\pm (V_{\mathrm{unproj}}^\pm)^m$. -/
theorem kastProj_mul_kastV_pow {n : ℕ} (hn : 1 ≤ n) (s : Bool) (aDual b : ℝ) (m : ℕ) :
    kaufmanProj n s * (kastV n aDual b) ^ m =
      kaufmanProj n s * (kastVUnproj n s aDual b) ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hck : kaufmanProj n s * kastVUnproj n s aDual b ^ k =
        kastVUnproj n s aDual b ^ k * kaufmanProj n s :=
      ((kastProj_comm_kastVUnproj n s s aDual b).pow_right k).eq
    calc kaufmanProj n s * kastV n aDual b ^ (k + 1) =
          (kaufmanProj n s * kastV n aDual b ^ k) * kastV n aDual b := by
            rw [pow_succ, ← mul_assoc]
      _ = (kaufmanProj n s * kastVUnproj n s aDual b ^ k) * kastV n aDual b := by rw [ih]
      _ = kastVUnproj n s aDual b ^ k * (kaufmanProj n s * kastV n aDual b) := by
            rw [hck, mul_assoc]
      _ = kastVUnproj n s aDual b ^ k * (kaufmanProj n s * kastVUnproj n s aDual b) := by
            rw [kastProj_mul_kastV hn s aDual b]
      _ = kaufmanProj n s * kastVUnproj n s aDual b ^ (k + 1) := by
            rw [← mul_assoc, ← hck, mul_assoc, ← pow_succ]

/-- **Exact sector factorization of Kastening's transfer matrix** (eq. 5202):
$V = V^+ V^-$ for all $n \ge 1$. -/
theorem kastV_eq_mul_proj {n : ℕ} (hn : 1 ≤ n) (aDual b : ℝ) :
    kastV n aDual b = kastVProj n true aDual b * kastVProj n false aDual b := by
  rw [kastVProj_eq_sectorEmbed, kastVProj_eq_sectorEmbed,
    sectorEmbed_mul_opposite (kastProj_comm_kastVUnproj n true true aDual b),
    ← kastProj_mul_kastV hn true aDual b, ← kastProj_mul_kastV hn false aDual b,
    ← add_mul, kaufmanProj_add, one_mul]

/-- **Commutativity of the sector transfer matrices** (L5208): $[V^+, V^-] = 0$. -/
theorem commute_kastVProj (n : ℕ) (aDual b : ℝ) :
    Commute (kastVProj n true aDual b) (kastVProj n false aDual b) := by
  rw [kastVProj_eq_sectorEmbed, kastVProj_eq_sectorEmbed]
  exact sectorEmbed_comm_opposite (kastProj_comm_kastVUnproj n true true aDual b)
    (kastProj_comm_kastVUnproj n false false aDual b)

/-- **Exact partition-function trace bridge** for Kastening's symmetrized transfer operator $V$:
for all $m \ge 1$, $a > 0$, $b \in \mathbb{R}$,
$$Z_{m,n}(b, a) = (2\sinh 2a)^{mn/2} \mathrm{Tr}\bigl(V(\bar a, b)^m\bigr).$$ -/
theorem trace_kastV_pow_eq_torusPartition {m : ℕ} (hm : 1 ≤ m) (n : ℕ) {a : ℝ} (ha : 0 < a)
    (b : ℝ) :
    (((2 * Real.sinh (2 * a)) ^ (((m * n : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        LinearMap.trace ℂ (QubitSpace n) ((kastV n (dualCoupling a) b) ^ m) =
      (torusPartition m n b a : ℂ) := by
  rw [← trace_kaufmanTransfer_pow_eq_torusPartition hm n b a, kaufmanTransfer_def,
    kaufmanVb_eq_prod_exp n ha, ← kastVaHalf_mul_self n (dualCoupling a)]
  have hT : (kaufmanVa n b ∘ₗ
      ((((2 * Real.sinh (2 * a)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        (kastVaHalf n (dualCoupling a) * kastVaHalf n (dualCoupling a)))) =
      (((2 * Real.sinh (2 * a)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        (kaufmanVa n b * (kastVaHalf n (dualCoupling a) * kastVaHalf n (dualCoupling a))) := by
    ext ψ x; simp
  rw [hT, smul_pow, map_smul, smul_eq_mul]
  have hpow : (((2 * Real.sinh (2 * a)) ^ ((n : ℝ) / 2) : ℝ) : ℂ) ^ m =
      (((2 * Real.sinh (2 * a)) ^ (((m * n : ℕ) : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow]
    congr 1
    have hpos : 0 ≤ 2 * Real.sinh (2 * a) := by
      have : 0 < Real.sinh (2 * a) := Real.sinh_pos_iff.mpr (by linarith)
      linarith
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos]
    congr 1; push_cast; ring
  rw [hpow]
  congr 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hcyc : ∀ (A B : QubitSpace n →ₗ[ℂ] QubitSpace n) (r : ℕ),
      (A * B * A) ^ (r + 1) = A * ((B * (A * A)) ^ r * (B * A)) := by
    intro A B r
    induction r with
    | zero => simp [mul_assoc]
    | succ r ih =>
      rw [pow_succ, ih, pow_succ]
      simp [mul_assoc]
  set H := kastVaHalf n (dualCoupling a)
  rw [kastV, hcyc, LinearMap.trace_mul_comm]
  have hrhs : (kaufmanVa n b * (H * H)) ^ k * (kaufmanVa n b * H) * H =
      (kaufmanVa n b * (H * H)) ^ (k + 1) := by
    rw [pow_succ]; simp [mul_assoc]
  rw [hrhs]

end Papers.arxiv_2504_09661
