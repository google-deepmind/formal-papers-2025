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

public import Papers.arxiv_2504_09661.KasteningDiagonalization

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Determinant

/-!
# Kastening's Simplification: Diagonalization of `V`, `R_Y`, and Exact Torus Partition Function

Formalization of Subsection 7.4 (`chapter:6`, lines 5691–5760) of
"Ising 100: review of solutions" (`arXiv:2504.09661v1`):

1. **Spinor diagonalization $V_S = S V S^{-1} = V_S^+ V_S^-$**:
   - Sector operators `kastVSProj` ($V_S^\pm$) and `kastVS` ($V_S = V_S^+ V_S^-$),
     sector decomposition `kastVS_eq_sector_sum`, and Banach-algebra exponential identities
     `kastVSProj_eq_exp` and `kastVS_eq_exp` (eqs. 5723–5734).
   - Unitary spinor lifts of Kastening's $\mathcal{S}_\pm \in SO(2n, \mathbb{R})$ in each sector
     (`exists_kastSpinDiag_sector`) and full commuting product $S = S^+ S^-$ satisfying
     $S^\pm V^\pm (S^\pm)^{-1} = V_S^\pm$ and $S V S^{-1} = V_S$ (`exists_kastSpinDiag`,
     eqs. 5694–5724).
2. **Pauli-$Y$ similarity transform $R_Y$, computational-basis $V_Y$, and partition function**:
   - `kastRY` / `kastRYInv` ($R_Y^{\pm 1} = 2^{-n/2}\prod_\nu (I \pm i Y_\nu)$, eq. 5741),
     invertibility (`kastRY_mul_inv`, `kastRYInv_mul`), conjugation `kastRY_conj_pauliXOp`
     ($R_Y X_\nu R_Y^{-1} = Z_\nu$, eq. 5745), and `kastRY_conj_UX` ($R_Y U_X R_Y^{-1} = U_Z$,
     eq. 5753).
   - Computational-basis operator `kastVY` ($V_Y = R_Y V_S R_Y^{-1}$), exponential form
     `kastVY_eq_exp` (eq. 5749), and exact basis eigenvalues `kastVY_ket`.
   - Parity-split trace sum `trace_kastVY_pow_eq_parity_sums` (eq. 5757), four-product trace
     `trace_kastVY_pow_eq_four_products` (eq. 5758), and Kastening's exact 2D toroidal Ising
     partition function `torusPartition_eq_kastening` (eq. 5758).

## Source correspondence
- Section 7 (`chapter:6`), Subsection 7.4, lines 5691–5760 of `arXiv:2504.09661v1`.
-/

public section

namespace Papers.arxiv_2504_09661

open Complex Matrix QuantumInformation

/-! ### 1. Sector Operators `V_S^±`, `V_S`, and Spinor Diagonalization `S V S⁻¹ = V_S` -/

private lemma end_one_applyP {n : ℕ} (ψ : QubitSpace n) :
    (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) ψ = ψ := rfl

private lemma end_mul_applyP {n : ℕ} (A B : QubitSpace n →ₗ[ℂ] QubitSpace n) (ψ : QubitSpace n) :
    (A * B) ψ = A (B ψ) := rfl

private lemma fin_mk_ne {m a b : ℕ} {ha : a < m} {hb : b < m} (h : a ≠ b) :
    (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ :=
  fun heq ↦ h (congrArg Fin.val heq)

private lemma clm_exp_add_commP {n : ℕ} {X Y : QubitSpace n →L[ℂ] QubitSpace n}
    (h : Commute X Y) :
    NormedSpace.exp (X + Y) = NormedSpace.exp X * NormedSpace.exp Y :=
  NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) h
    ((NormedSpace.expSeries_radius_eq_top ℂ (QubitSpace n →L[ℂ] QubitSpace n)).symm ▸
      edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℂ (QubitSpace n →L[ℂ] QubitSpace n)).symm ▸
      edist_lt_top _ _)

private lemma clm_exp_sum_commP {n : ℕ} (f : Fin n → QubitSpace n →L[ℂ] QubitSpace n)
    (hcomm : ∀ i j : Fin n, Commute (f i) (f j)) :
    NormedSpace.exp (∑ i : Fin n, f i) =
      (List.ofFn fun i : Fin n ↦ NormedSpace.exp (f i)).prod := by
  have hlist : ∀ l : List (Fin n),
      NormedSpace.exp (l.map f).sum = (l.map fun i ↦ NormedSpace.exp (f i)).prod := by
    intro l
    induction l with
    | nil => simp [NormedSpace.exp_zero]
    | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, ← ih]
      exact clm_exp_add_commP (Commute.list_sum_right _ _ fun A hA ↦ by
        rcases List.mem_map.mp hA with ⟨j, _, rfl⟩; exact hcomm hd j)
  rw [Fin.sum_univ_def, List.ofFn_eq_map, hlist]

private lemma kastProj_mul_not_any (n : ℕ) (s : Bool) :
    kaufmanProj n s * kaufmanProj n (!s) = 0 := kaufmanProj_mul_not n s

private lemma kastProj_not_mul_any (n : ℕ) (s : Bool) :
    kaufmanProj n (!s) * kaufmanProj n s = 0 := by
  simpa using kaufmanProj_mul_not n (!s)

private lemma kastProj_add_not (n : ℕ) (s : Bool) : kaufmanProj n (!s) + kaufmanProj n s = 1 := by
  cases s
  · exact kaufmanProj_add n
  · rw [add_comm]; exact kaufmanProj_add n

private lemma proj_embed_mul {n : ℕ} (s : Bool) {A B : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hA : Commute (kaufmanProj n s) A) :
    (kaufmanProj n (!s) + kaufmanProj n s * A) * (kaufmanProj n (!s) + kaufmanProj n s * B) =
      kaufmanProj n (!s) + kaufmanProj n s * (A * B) := by
  have h1 := kastProj_not_mul_any n s
  have h2 := kastProj_mul_not_any n s
  have hA' : Commute (kaufmanProj n (!s)) A := by
    have hs : kaufmanProj n (!s) = 1 - kaufmanProj n s :=
      eq_sub_of_add_eq (kastProj_add_not n s)
    rw [hs]; exact (Commute.one_left A).sub_left hA
  rw [add_mul, mul_add, mul_add, kaufmanProj_mul_self, ← mul_assoc, h1, zero_mul, add_zero,
    mul_assoc (kaufmanProj n s), ← hA'.eq, ← mul_assoc _ (kaufmanProj n (!s)), h2, zero_mul,
    zero_add, mul_assoc (kaufmanProj n s), ← mul_assoc A, ← hA.eq, ← mul_assoc (kaufmanProj n s),
    ← mul_assoc (kaufmanProj n s), kaufmanProj_mul_self, mul_assoc]

private lemma proj_sum_mul {n : ℕ} {A₁ A₂ B₁ B₂ : QubitSpace n →ₗ[ℂ] QubitSpace n}
    (hA₁ : Commute (kaufmanProj n true) A₁) (hA₂ : Commute (kaufmanProj n false) A₂) :
    (kaufmanProj n true * A₁ + kaufmanProj n false * A₂) *
        (kaufmanProj n true * B₁ + kaufmanProj n false * B₂) =
      kaufmanProj n true * (A₁ * B₁) + kaufmanProj n false * (A₂ * B₂) := by
  have h10 : kaufmanProj n true * kaufmanProj n false = 0 := kaufmanProj_mul_not n true
  have h01 : kaufmanProj n false * kaufmanProj n true = 0 := by
    simpa using kaufmanProj_mul_not n false
  have hA₁' : Commute (kaufmanProj n false) A₁ := by
    have h : kaufmanProj n false = 1 - kaufmanProj n true :=
      eq_sub_of_add_eq (by rw [add_comm]; exact kaufmanProj_add n)
    rw [h]; exact (Commute.one_left _).sub_left hA₁
  have hA₂' : Commute (kaufmanProj n true) A₂ := by
    have h : kaufmanProj n true = 1 - kaufmanProj n false := eq_sub_of_add_eq (kaufmanProj_add n)
    rw [h]; exact (Commute.one_left _).sub_left hA₂
  have step : ∀ (P Q A B : QubitSpace n →ₗ[ℂ] QubitSpace n), Commute Q A →
      (P * A) * (Q * B) = (P * Q) * (A * B) := fun P Q A B h ↦ by
    rw [mul_assoc, ← mul_assoc A, ← h.eq, ← mul_assoc P, ← mul_assoc P, mul_assoc]
  rw [add_mul, mul_add, mul_add, step _ _ _ _ hA₁, step _ _ _ _ hA₁', step _ _ _ _ hA₂',
    step _ _ _ _ hA₂, kaufmanProj_mul_self, kaufmanProj_mul_self, h10, h01, zero_mul, zero_mul,
    add_zero, zero_add]

private lemma kastExpJ_mul_addP (n : ℕ) (α β : Fin (2 * n)) (θ₁ θ₂ : ℂ) :
    kastExpJ n α β θ₁ * kastExpJ n α β θ₂ = kastExpJ n α β (θ₁ + θ₂) := by
  by_cases hαβ : α = β
  · subst hαβ; simp [kastExpJ_def]
  · rw [kastExpJ_of_ne hαβ, kastExpJ_of_ne hαβ, kastExpJ_of_ne hαβ,
      kaufmanPlaneRot_mul_add hαβ]
    congr 1; ring

private lemma kastExpJ_zeroP (n : ℕ) (α β : Fin (2 * n)) : kastExpJ n α β 0 = 1 := by
  by_cases hαβ : α = β
  · subst hαβ; simp [kastExpJ_def]
  · rw [kastExpJ_of_ne hαβ, mul_zero, kaufmanPlaneRot_def]; simp

/-- Sector-projected diagonal spinor transfer operator
$V_S^\pm = \prod_{\nu=1}^n \exp(\gamma_\nu^\pm J^\pm_{2\nu, 2\nu-1})$ (eq. 5728). -/
noncomputable def kastVSProj (n : ℕ) (s : Bool) (aDual b : ℝ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (List.ofFn fun ν : Fin n ↦
    kastExpJProj n s ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩
      (kaufmanSectorGamma n s aDual b ν : ℂ)).prod

/-- Full diagonalized spinor transfer operator $V_S = V_S^+ V_S^-$ (eq. 5724). -/
noncomputable def kastVS (n : ℕ) (aDual b : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  kastVSProj n true aDual b * kastVSProj n false aDual b

/-- Definitional formula for `kastVS`. -/
theorem kastVS_def (n : ℕ) (aDual b : ℝ) :
    kastVS n aDual b = kastVSProj n true aDual b * kastVSProj n false aDual b := by rfl

private lemma kastExpJ_pair_eq_kaufmanPlaneRot (n : ℕ) (ν : Fin n) (θ : ℝ) :
    kastExpJ n ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩ (θ : ℂ) =
      kaufmanPlaneRot n ⟨2 * ν.val, by omega⟩ ⟨2 * ν.val + 1, by omega⟩ ((θ : ℂ) * I) := by
  have hne : (⟨2 * ν.val + 1, by omega⟩ : Fin (2 * n)) ≠ ⟨2 * ν.val, by omega⟩ :=
    fin_mk_ne (by omega)
  rw [kastExpJ_of_ne hne, kaufmanPlaneRot_def, kaufmanPlaneRot_def,
    kaufmanGamma_mul_of_ne hne]
  have h1 : -I * (θ : ℂ) / 2 = -((θ : ℂ) * I / 2) := by ring
  rw [h1, Complex.cos_neg, Complex.sin_neg, smul_neg, neg_smul, neg_neg]

private lemma kastDiagSpin_eq_list_kastExpJ (n : ℕ) (γ : Fin n → ℝ) :
    kaufmanDiagSpin n γ =
      (List.ofFn fun ν : Fin n ↦
        kastExpJ n ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩ (γ ν : ℂ)).prod := by
  rw [kaufmanDiagSpin_def]
  exact congrArg List.prod (congrArg List.ofFn (funext fun ν ↦
    (kastExpJ_pair_eq_kaufmanPlaneRot n ν (γ ν)).symm))

private lemma kastProj_comm_kaufmanDiagSpin (n : ℕ) (s : Bool) (γ : Fin n → ℝ) :
    Commute (kaufmanProj n s) (kaufmanDiagSpin n γ) := by
  rw [kastDiagSpin_eq_list_kastExpJ]
  refine Commute.list_prod_right _ _ fun A hA ↦ ?_
  rcases List.mem_ofFn.mp hA with ⟨ν, rfl⟩
  exact kastProj_comm_kastExpJ n s _ _ _

/-- Sector-embedding formula for `kastVSProj`:
$V_S^\pm = P^\mp + P^\pm \mathrm{kaufmanDiagSpin}(\gamma^\pm)$. -/
theorem kastVSProj_eq_sectorEmbed (n : ℕ) (s : Bool) (aDual b : ℝ) :
    kastVSProj n s aDual b =
      kaufmanProj n (!s) +
        kaufmanProj n s * kaufmanDiagSpin n (kaufmanSectorGamma n s aDual b) := by
  let emb : (QubitSpace n →ₗ[ℂ] QubitSpace n) → (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
    fun A ↦ kaufmanProj n (!s) + kaufmanProj n s * A
  have hlist : ∀ l : List (QubitSpace n →ₗ[ℂ] QubitSpace n),
      (∀ A ∈ l, Commute (kaufmanProj n s) A) → (l.map emb).prod = emb l.prod := by
    intro l
    induction l with
    | nil => intro _; simp only [List.map_nil, List.prod_nil, emb, mul_one]
             exact (kastProj_add_not n s).symm
    | cons A tl ih =>
      intro hcomm; simp only [List.map_cons, List.prod_cons]
      rw [ih fun B hB ↦ hcomm B (List.mem_cons_of_mem A hB)]
      exact proj_embed_mul s (hcomm A List.mem_cons_self)
  rw [kastVSProj, kastDiagSpin_eq_list_kastExpJ, List.ofFn_eq_map, List.ofFn_eq_map]
  have hmap : (List.finRange n).map (fun ν : Fin n ↦
      kastExpJProj n s ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩
        (kaufmanSectorGamma n s aDual b ν : ℂ)) =
      ((List.finRange n).map fun ν : Fin n ↦
        kastExpJ n ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩
          (kaufmanSectorGamma n s aDual b ν : ℂ)).map emb := by
    rw [List.map_map]
    exact List.map_congr_left fun ν _ ↦ kastExpJProj_def n s _ _ _
  rw [hmap, hlist]
  intro A hA
  rcases List.mem_map.mp hA with ⟨ν, _, rfl⟩
  exact kastProj_comm_kastExpJ n s _ _ _

/-- Sector decomposition of $V_S$:
$V_S = P^+ \mathrm{kaufmanDiagSpin}(\gamma^+) + P^- \mathrm{kaufmanDiagSpin}(\gamma^-)$. -/
theorem kastVS_eq_sector_sum (n : ℕ) (aDual b : ℝ) :
    kastVS n aDual b =
      kaufmanProj n true * kaufmanDiagSpin n (kaufmanSectorGamma n true aDual b) +
      kaufmanProj n false * kaufmanDiagSpin n (kaufmanSectorGamma n false aDual b) := by
  rw [kastVS_def, kastVSProj_eq_sectorEmbed, kastVSProj_eq_sectorEmbed]
  simp only [Bool.not_true, Bool.not_false]
  calc (kaufmanProj n false + kaufmanProj n true *
          kaufmanDiagSpin n (kaufmanSectorGamma n true aDual b)) *
        (kaufmanProj n true + kaufmanProj n false *
          kaufmanDiagSpin n (kaufmanSectorGamma n false aDual b)) =
      (kaufmanProj n true * kaufmanDiagSpin n (kaufmanSectorGamma n true aDual b) +
        kaufmanProj n false * 1) *
      (kaufmanProj n true * 1 +
        kaufmanProj n false * kaufmanDiagSpin n (kaufmanSectorGamma n false aDual b)) := by
        simp only [mul_one, add_comm (kaufmanProj n false)]
    _ = _ := by
        rw [proj_sum_mul (kastProj_comm_kaufmanDiagSpin n true _) (Commute.one_right _)]
        simp [mul_one, one_mul]

/-- Exponential formula for each sector operator
$V_S^\pm = \exp(\sum_\nu \gamma_\nu^\pm J^\pm_{2\nu, 2\nu-1})$ (eq. 5728). -/
theorem kastVSProj_eq_exp (n : ℕ) (s : Bool) (aDual b : ℝ) :
    (kastVSProj n s aDual b).toContinuousLinearMap =
      NormedSpace.exp (∑ ν : Fin n,
        (kaufmanSectorGamma n s aDual b ν : ℂ) •
          (kastJProj n s ⟨2 * ν.val + 1, by omega⟩
            ⟨2 * ν.val, by omega⟩).toContinuousLinearMap) := by
  let g : Fin n → QubitSpace n →L[ℂ] QubitSpace n := fun ν ↦
    (kaufmanSectorGamma n s aDual b ν : ℂ) •
      (kastJProj n s ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩).toContinuousLinearMap
  have hcomm : ∀ ν μ : Fin n, Commute (g ν) (g μ) := by
    intro ν μ
    have hX : Commute (kastJ n ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩)
        (kastJ n ⟨2 * μ.val + 1, by omega⟩ ⟨2 * μ.val, by omega⟩) := by
      rw [show kastJ n ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩ =
          (2⁻¹ : ℂ) • pauliXOp ν by
          rw [pauliXOp_eq_two_smul_kastJ n ν, smul_smul]; norm_num,
        show kastJ n ⟨2 * μ.val + 1, by omega⟩ ⟨2 * μ.val, by omega⟩ =
          (2⁻¹ : ℂ) • pauliXOp μ by
          rw [pauliXOp_eq_two_smul_kastJ n μ, smul_smul]; norm_num]
      exact ((kaufman_pauliXOp_comm ν μ).smul_left (2⁻¹ : ℂ)).smul_right (2⁻¹ : ℂ)
    have hJP : Commute (kastJProj n s ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩)
        (kastJProj n s ⟨2 * μ.val + 1, by omega⟩ ⟨2 * μ.val, by omega⟩) := by
      rw [kastJProj_def, kastJProj_def]
      exact ((Commute.refl _).mul_right (kastProj_comm_kastJ n s _ _)).mul_left
        ((kastProj_comm_kastJ n s _ _).symm.mul_right hX)
    ext ψ x
    exact congrArg (fun v ↦ v.ofLp x)
      (LinearMap.congr_fun ((hJP.smul_left (kaufmanSectorGamma n s aDual b ν : ℂ)).smul_right
        (kaufmanSectorGamma n s aDual b μ : ℂ)) ψ)
  rw [clm_exp_sum_commP g hcomm]
  have hprod : ∀ l : List (QubitSpace n →ₗ[ℂ] QubitSpace n),
      l.prod.toContinuousLinearMap = (l.map LinearMap.toContinuousLinearMap).prod := by
    intro l; induction l with
    | nil => rfl
    | cons A tl ih => simp only [List.prod_cons, List.map_cons, ← ih]; rfl
  rw [kastVSProj, hprod, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun ν ↦ ?_))
  exact kastExpJProj_eq_exp n s _ _ _

/-- **Exponential formula for $V_S$** (eqs. 5732–5734):
$$V_S = \exp\!\left(\frac{1}{4}\sum_{\nu=1}^n \gamma_{2\nu-1}(I + U_X) X_\nu +
\frac{1}{4}\sum_{\nu=1}^n \gamma_{2\nu-2}(I - U_X) X_\nu\right).$$ -/
theorem kastVS_eq_exp (n : ℕ) (aDual b : ℝ) :
    (kastVS n aDual b).toContinuousLinearMap =
      NormedSpace.exp
        (∑ ν : Fin n,
            ((kaufmanSectorGamma n true aDual b ν / 4 : ℝ) : ℂ) •
              ((1 + kaufmanParity n) * pauliXOp ν).toContinuousLinearMap +
          ∑ ν : Fin n,
            ((kaufmanSectorGamma n false aDual b ν / 4 : ℝ) : ℂ) •
              ((1 - kaufmanParity n) * pauliXOp ν).toContinuousLinearMap) := by
  have hterm : ∀ (s : Bool) (ν : Fin n),
      (kaufmanSectorGamma n s aDual b ν : ℂ) •
          (kastJProj n s ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩).toContinuousLinearMap =
        ((kaufmanSectorGamma n s aDual b ν / 4 : ℝ) : ℂ) •
          ((if s then 1 + kaufmanParity n else 1 - kaufmanParity n) *
            pauliXOp ν).toContinuousLinearMap := by
    intro s ν; ext ψ x
    have hJ : kastJ n ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩ =
        (2⁻¹ : ℂ) • pauliXOp ν := by
      rw [pauliXOp_eq_two_smul_kastJ n ν, smul_smul]; norm_num
    have hP : kaufmanProj n s =
        (2⁻¹ : ℂ) • (if s then 1 + kaufmanParity n else 1 - kaufmanParity n) := by
      cases s <;> simp [kaufmanProj_def, sub_eq_add_neg]
    have hlin : (kaufmanSectorGamma n s aDual b ν : ℂ) •
        kastJProj n s ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩ =
        ((kaufmanSectorGamma n s aDual b ν / 4 : ℝ) : ℂ) •
          ((if s then 1 + kaufmanParity n else 1 - kaufmanParity n) * pauliXOp ν) := by
      rw [kastJProj_def, hP, hJ, smul_mul_smul_comm, smul_smul]
      congr 1; push_cast; ring
    exact congrArg (fun v ↦ v.ofLp x) (LinearMap.congr_fun hlin ψ)
  let A := ∑ ν : Fin n, (kaufmanSectorGamma n true aDual b ν : ℂ) •
    (kastJProj n true ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩).toContinuousLinearMap
  let B := ∑ ν : Fin n, (kaufmanSectorGamma n false aDual b ν : ℂ) •
    (kastJProj n false ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩).toContinuousLinearMap
  have hAB : Commute A B := by
    refine Commute.sum_left _ _ _ fun ν _ ↦ Commute.sum_right _ _ _ fun μ _ ↦ ?_
    ext ψ x
    have hcomm : Commute
        (kastJProj n true ⟨2 * ν.val + 1, by omega⟩ ⟨2 * ν.val, by omega⟩)
        (kastJProj n false ⟨2 * μ.val + 1, by omega⟩ ⟨2 * μ.val, by omega⟩) :=
      sub_eq_zero.mp (commutator_kastJProj_pos_neg n _ _ _ _)
    exact congrArg (fun v ↦ v.ofLp x)
      (LinearMap.congr_fun ((hcomm.smul_left (kaufmanSectorGamma n true aDual b ν : ℂ)).smul_right
        (kaufmanSectorGamma n false aDual b μ : ℂ)) ψ)
  have hAeq : A = ∑ ν : Fin n, ((kaufmanSectorGamma n true aDual b ν / 4 : ℝ) : ℂ) •
      ((1 + kaufmanParity n) * pauliXOp ν).toContinuousLinearMap :=
    Finset.sum_congr rfl fun ν _ ↦ by simpa using hterm true ν
  have hBeq : B = ∑ ν : Fin n, ((kaufmanSectorGamma n false aDual b ν / 4 : ℝ) : ℂ) •
      ((1 - kaufmanParity n) * pauliXOp ν).toContinuousLinearMap :=
    Finset.sum_congr rfl fun ν _ ↦ by simpa using hterm false ν
  rw [← hAeq, ← hBeq, clm_exp_add_commP hAB, ← kastVSProj_eq_exp, ← kastVSProj_eq_exp, kastVS_def]
  rfl

private lemma det_kastExpJ {n : ℕ} (α β : Fin (2 * n)) (θ : ℂ) :
    LinearMap.det (kastExpJ n α β θ) = 1 := by
  by_cases hαβ : α = β
  · subst hαβ; simp [kastExpJ_def]
  · have hhalf : kastExpJ n α β (θ / 2) * kastExpJ n α β (θ / 2) = kastExpJ n α β θ := by
      rw [kastExpJ_mul_addP]; congr 1; ring
    have hconj : kaufmanGamma n α * kastExpJ n α β (θ / 2) * kaufmanGamma n α =
        kastExpJ n α β (-(θ / 2)) := by
      rw [kastExpJ_of_ne hαβ, kastExpJ_of_ne hαβ, kaufmanPlaneRot_def, kaufmanPlaneRot_def]
      have h1 : -I * -(θ / 2) / 2 = -(-I * (θ / 2) / 2) := by ring
      rw [h1, Complex.cos_neg, Complex.sin_neg, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
        mul_smul_comm, smul_mul_assoc, mul_one, kaufmanGamma_mul_self]
      have hgg : kaufmanGamma n α * (kaufmanGamma n α * kaufmanGamma n β) * kaufmanGamma n α =
          -(kaufmanGamma n α * kaufmanGamma n β) := by
        rw [← mul_assoc (kaufmanGamma n α), kaufmanGamma_mul_self, one_mul,
          kaufmanGamma_mul_of_ne (Ne.symm hαβ)]
      rw [hgg, smul_neg, neg_smul]
    have hprod : kastExpJ n α β (θ / 2) *
        (kaufmanGamma n α * kastExpJ n α β (θ / 2) * kaufmanGamma n α) = 1 := by
      rw [hconj, kastExpJ_mul_addP, add_neg_cancel, kastExpJ_zeroP]
    have hdet_prod := congrArg LinearMap.det hprod
    have hdet_gam : LinearMap.det (kaufmanGamma n α) * LinearMap.det (kaufmanGamma n α) = 1 := by
      rw [← map_mul LinearMap.det, kaufmanGamma_mul_self, map_one LinearMap.det]
    simp only [map_mul LinearMap.det, map_one LinearMap.det] at hdet_prod
    rw [← hhalf, map_mul LinearMap.det]
    calc LinearMap.det (kastExpJ n α β (θ / 2)) * LinearMap.det (kastExpJ n α β (θ / 2)) =
          (LinearMap.det (kastExpJ n α β (θ / 2)) * LinearMap.det (kastExpJ n α β (θ / 2))) *
            (LinearMap.det (kaufmanGamma n α) * LinearMap.det (kaufmanGamma n α)) := by
            rw [hdet_gam, mul_one]
      _ = LinearMap.det (kastExpJ n α β (θ / 2)) *
            (LinearMap.det (kaufmanGamma n α) * LinearMap.det (kastExpJ n α β (θ / 2)) *
              LinearMap.det (kaufmanGamma n α)) := by ring
      _ = 1 := hdet_prod

private lemma det_list_prod_eq_one {n : ℕ} (l : List (QubitSpace n →ₗ[ℂ] QubitSpace n))
    (hl : ∀ A ∈ l, LinearMap.det A = 1) : LinearMap.det l.prod = 1 := by
  induction l with
  | nil => simp
  | cons A tl ih =>
    rw [List.prod_cons, map_mul LinearMap.det, hl A List.mem_cons_self,
      ih fun B hB ↦ hl B (List.mem_cons_of_mem A hB), one_mul]

private lemma kastExpJ_real_hermitian {n : ℕ} {α β : Fin (2 * n)} (hαβ : α ≠ β) (θ : ℝ)
    (ψ φ : QubitSpace n) :
    inner ℂ (kastExpJ n α β (θ : ℂ) ψ) φ = inner ℂ ψ (kastExpJ n α β (θ : ℂ) φ) := by
  rw [kastExpJ_of_ne hαβ, kaufmanPlaneRot_def]
  have hcos : Complex.cos (-I * (θ : ℂ) / 2) = (Real.cosh (θ / 2) : ℂ) := by
    rw [show -I * (θ : ℂ) / 2 = -(((θ / 2 : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.cos_neg, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hsin : Complex.sin (-I * (θ : ℂ) / 2) = -((Real.sinh (θ / 2) : ℂ) * I) := by
    rw [show -I * (θ : ℂ) / 2 = -(((θ / 2 : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.sin_neg, Complex.sin_mul_I, Complex.ofReal_sinh]
  rw [hcos, hsin]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, end_one_applyP, inner_add_left,
    inner_add_right, inner_smul_left, inner_smul_right, map_neg, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 1
  rw [end_mul_applyP, inner_kaufmanGamma_left, inner_kaufmanGamma_left, ← end_mul_applyP,
    kaufmanGamma_mul_of_ne hαβ.symm, LinearMap.neg_apply, inner_neg_right]
  ring

private lemma kastExpJ_disjoint_comm {n : ℕ} {a b c d : Fin (2 * n)} (θ₁ θ₂ : ℂ)
    (h1 : a ≠ c) (h2 : a ≠ d) (h3 : b ≠ c) (h4 : b ≠ d) :
    Commute (kastExpJ n a b θ₁) (kastExpJ n c d θ₂) := by
  by_cases hab : a = b
  · subst hab; simp [kastExpJ_def]
  · by_cases hcd : c = d
    · subst hcd; simp [kastExpJ_def]
    · have hgg : Commute (kaufmanGamma n a * kaufmanGamma n b)
          (kaufmanGamma n c * kaufmanGamma n d) := by
        rw [Commute, SemiconjBy]
        calc _ = kaufmanGamma n a * (kaufmanGamma n b * kaufmanGamma n c) *
              kaufmanGamma n d := by simp [mul_assoc]
          _ = -((kaufmanGamma n a * kaufmanGamma n c) *
              (kaufmanGamma n b * kaufmanGamma n d)) := by
              rw [kaufmanGamma_mul_of_ne h3]; simp [mul_assoc]
          _ = kaufmanGamma n c * (kaufmanGamma n a *
              (kaufmanGamma n b * kaufmanGamma n d)) := by
              rw [kaufmanGamma_mul_of_ne h1]; simp [mul_assoc]
          _ = -(kaufmanGamma n c * ((kaufmanGamma n a * kaufmanGamma n d) *
              kaufmanGamma n b)) := by rw [kaufmanGamma_mul_of_ne h4]; simp [mul_assoc]
          _ = _ := by rw [kaufmanGamma_mul_of_ne h2]; simp [mul_assoc]
      rw [kastExpJ_of_ne hab, kastExpJ_of_ne hcd, kaufmanPlaneRot_def, kaufmanPlaneRot_def]
      exact ((Commute.one_left _).smul_left _ |>.add_left
        ((Commute.one_right _).smul_left _)).smul_right _ |>.add_right
        (((Commute.one_left _).smul_left _ |>.add_left (hgg.smul_left _)).smul_right _)

private lemma hermitian_comm_list_prod {n : ℕ} (l : List (QubitSpace n →ₗ[ℂ] QubitSpace n))
    (hherm : ∀ A ∈ l, ∀ v w : QubitSpace n, inner ℂ (A v) w = inner ℂ v (A w))
    (hcomm : l.Pairwise Commute) (v w : QubitSpace n) :
    inner ℂ (l.prod v) w = inner ℂ v (l.prod w) := by
  have hrev_inner : ∀ (xs : List (QubitSpace n →ₗ[ℂ] QubitSpace n)),
      (∀ A ∈ xs, ∀ x y : QubitSpace n, inner ℂ (A x) y = inner ℂ x (A y)) →
      ∀ x y : QubitSpace n, inner ℂ (xs.prod x) y = inner ℂ x (xs.reverse.prod y) := by
    intro xs; induction xs with
    | nil => simp
    | cons A tl ih =>
      intro hh x y
      simp only [List.prod_cons, List.reverse_cons, List.prod_append, List.prod_nil, mul_one,
        end_mul_applyP]
      rw [hh A List.mem_cons_self, ih (fun B hB ↦ hh B (List.mem_cons_of_mem A hB))]
  have hrev_eq : ∀ (xs : List (QubitSpace n →ₗ[ℂ] QubitSpace n)),
      xs.Pairwise Commute → xs.reverse.prod = xs.prod := by
    intro xs; induction xs with
    | nil => simp
    | cons A tl ih =>
      intro hp; rw [List.pairwise_cons] at hp
      simp only [List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
        ih hp.2]
      exact Commute.list_prod_left _ _ fun B hB ↦ (hp.1 B hB).symm
  rw [hrev_inner l hherm, hrev_eq l hcomm]

private lemma kastDiagSpin_hermitian (n : ℕ) (γ : Fin n → ℝ) (v w : QubitSpace n) :
    inner ℂ (kaufmanDiagSpin n γ v) w = inner ℂ v (kaufmanDiagSpin n γ w) := by
  rw [kastDiagSpin_eq_list_kastExpJ, List.ofFn_eq_map]
  refine hermitian_comm_list_prod _ ?_ ?_ v w
  · intro A hA x y; rcases List.mem_map.mp hA with ⟨ν, _, rfl⟩
    exact kastExpJ_real_hermitian (fin_mk_ne (by omega)) (γ ν) x y
  · rw [List.pairwise_map]
    refine (List.nodup_finRange n).imp_of_mem fun {ν μ} _ _ hne ↦ ?_
    have hv : ν.val ≠ μ.val := fun hv ↦ hne (Fin.ext hv)
    exact kastExpJ_disjoint_comm _ _ (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
      (fin_mk_ne (by omega)) (fin_mk_ne (by omega))

private lemma kastVbUnproj_hermitian {n : ℕ} (hn : 1 ≤ n) (s : Bool) (b : ℝ)
    (v w : QubitSpace n) :
    inner ℂ (kastVbUnproj n s b v) w = inner ℂ v (kastVbUnproj n s b w) := by
  rw [kastVbUnproj_def]
  simp only [hn, ↓reduceDIte, List.ofFn_eq_map]
  let B : QubitSpace n →ₗ[ℂ] QubitSpace n :=
    kastExpJ n ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩ (((if s then -2 else 2) * b : ℝ) : ℂ)
  let tail : List (QubitSpace n →ₗ[ℂ] QubitSpace n) :=
    (List.finRange (n - 1)).map fun r : Fin (n - 1) ↦
      kastExpJ n ⟨2 * (r.val + 1), by omega⟩ ⟨2 * r.val + 1, by omega⟩ ((2 * b : ℝ) : ℂ)
  have hEq : kastExpJ n ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩ ((if s then -2 else 2) * (b : ℂ)) *
      ((List.finRange (n - 1)).map fun r : Fin (n - 1) ↦
        kastExpJ n ⟨2 * (r.val + 1), by omega⟩ ⟨2 * r.val + 1, by omega⟩ (2 * (b : ℂ))).prod =
      (B :: tail).prod := by
    simp only [B, tail, List.prod_cons]
    congr 1
    · congr 1; cases s <;> simp
    · exact congrArg List.prod (List.map_congr_left fun r _ ↦ by congr 1; push_cast; ring)
  rw [hEq]
  refine hermitian_comm_list_prod (B :: tail) ?_ ?_ v w
  · intro A hA x y
    rcases List.mem_cons.mp hA with rfl | ht
    · exact kastExpJ_real_hermitian (fin_mk_ne (by omega)) _ x y
    · rcases List.mem_map.mp ht with ⟨r, _, rfl⟩
      exact kastExpJ_real_hermitian (fin_mk_ne (by omega)) _ x y
  · rw [List.pairwise_cons]
    refine ⟨?_, ?_⟩
    · intro A hA; rcases List.mem_map.mp hA with ⟨r, _, rfl⟩
      exact kastExpJ_disjoint_comm _ _ (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
        (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
    · rw [List.pairwise_map]
      refine (List.nodup_finRange (n - 1)).imp_of_mem fun {r t} _ _ hne ↦ ?_
      have hv : r.val ≠ t.val := fun hv ↦ hne (Fin.ext hv)
      exact kastExpJ_disjoint_comm _ _ (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
        (fin_mk_ne (by omega)) (fin_mk_ne (by omega))

private lemma kastVbUnproj_mul_half {n : ℕ} (hn : 1 ≤ n) (s : Bool) (b : ℝ) :
    kastVbUnproj n s (b / 2) * kastVbUnproj n s (b / 2) = kastVbUnproj n s b := by
  rw [kastVbUnproj_def, kastVbUnproj_def]; simp only [hn, ↓reduceDIte]
  let f : ℝ → Fin (n - 1) → QubitSpace n →ₗ[ℂ] QubitSpace n := fun c r ↦
    kastExpJ n ⟨2 * (r.val + 1), by omega⟩ ⟨2 * r.val + 1, by omega⟩ (2 * (c : ℂ))
  let B : ℝ → QubitSpace n →ₗ[ℂ] QubitSpace n := fun c ↦
    kastExpJ n ⟨0, by omega⟩ ⟨2 * n - 1, by omega⟩ ((if s then -2 else 2) * (c : ℂ))
  have hBf : ∀ c₁ c₂ r, Commute (B c₁) (f c₂ r) := fun c₁ c₂ r ↦
    kastExpJ_disjoint_comm _ _ (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
      (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
  have hff : ∀ c₁ c₂ (r t : Fin (n - 1)), r ≠ t → Commute (f c₁ r) (f c₂ t) := fun c₁ c₂ r t h ↦
    have hv : r.val ≠ t.val := fun hv ↦ h (Fin.ext hv)
    kastExpJ_disjoint_comm _ _ (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
      (fin_mk_ne (by omega)) (fin_mk_ne (by omega))
  have hBmul : B (b / 2) * B (b / 2) = B b := by
    dsimp only [B]; rw [kastExpJ_mul_addP]; congr 1; cases s <;> (simp; ring)
  have hfmul : ∀ l : List (Fin (n - 1)), l.Nodup →
      (l.map (f (b / 2))).prod * (l.map (f (b / 2))).prod = (l.map (f b)).prod := by
    intro l; induction l with
    | nil => simp
    | cons r tl ih =>
      intro hnd; rw [List.nodup_cons] at hnd; simp only [List.map_cons, List.prod_cons]
      have hc : Commute (f (b / 2) r) (tl.map (f (b / 2))).prod :=
        Commute.list_prod_right _ _ fun A hA ↦ by
          rcases List.mem_map.mp hA with ⟨t, ht, rfl⟩; exact hff _ _ r t fun h ↦ hnd.1 (h ▸ ht)
      calc _ = (f (b / 2) r * f (b / 2) r) *
            ((tl.map (f (b / 2))).prod * (tl.map (f (b / 2))).prod) := by
            rw [mul_assoc, ← mul_assoc (tl.map _).prod, ← hc.eq, mul_assoc, ← mul_assoc]
        _ = _ := by
            rw [ih hnd.2]; congr 1; dsimp only [f]; rw [kastExpJ_mul_addP]; congr 1; push_cast; ring
  have hcomm : Commute (List.ofFn (f (b / 2))).prod (B (b / 2)) :=
    Commute.list_prod_left _ _ fun A hA ↦ by
      rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact (hBf _ _ r).symm
  change (B (b / 2) * (List.ofFn (f (b / 2))).prod) *
      (B (b / 2) * (List.ofFn (f (b / 2))).prod) = B b * (List.ofFn (f b)).prod
  calc _ = (B (b / 2) * B (b / 2)) *
        ((List.ofFn (f (b / 2))).prod * (List.ofFn (f (b / 2))).prod) := by
        rw [mul_assoc, ← mul_assoc (List.ofFn _).prod, hcomm.eq, mul_assoc, ← mul_assoc]
    _ = _ := by
        rw [hBmul, List.ofFn_eq_map, List.ofFn_eq_map,
          hfmul (List.finRange _) (List.nodup_finRange _)]

/-- **Sector spinor diagonalization via Kastening's $\mathcal{S}_\pm \in SO(2n, \mathbb{R})$**:
for $n \ge 1$, `s : Bool`, and $\bar a + b \ge 0$, there exist inverse unitary spinor operators
$S_s, S_s^{-1}$ lifting $\mathcal{S}_s$, commuting with $U_X$ (since $\det \mathcal{S}_s = 1$),
and conjugating `kastVUnproj n s aDual b` to
`kaufmanDiagSpin n (kaufmanSectorGamma n s aDual b)`. -/
theorem exists_kastSpinDiag_sector {n : ℕ} (hn : 1 ≤ n) (s : Bool) {aDual b : ℝ}
    (hab : 0 ≤ aDual + b) :
    ∃ U U_inv : QubitSpace n →ₗ[ℂ] QubitSpace n,
      U * U_inv = 1 ∧ U_inv * U = 1 ∧
      U * kaufmanParity n * U_inv = kaufmanParity n ∧
      U * kastVUnproj n s aDual b * U_inv =
        kaufmanDiagSpin n (kaufmanSectorGamma n s aDual b) := by
  set δ := kastDelta n aDual b
  set T := kastSParam n s δ
  set γ := kaufmanSectorGamma n s aDual b
  have hTT : T * Tᵀ = 1 := by
    have ho := kastSParam_orthogonal hn s (kastDelta_zero n aDual b)
      (fun k hk1 hk2 ↦ kastDelta_symm aDual b hk1 hk2)
    simpa [T, kastSParam_def] using ho.1
  have hTTt : Tᵀ * T = 1 := mul_eq_one_comm.mp hTT
  have hdetT : T.det = 1 := det_kastSParam hn s (kastDelta_zero n aDual b)
    (fun k hk1 hk2 ↦ kastDelta_symm aDual b hk1 hk2)
  rcases exists_unitary_kaufmanSpinLift T hTT with ⟨U, U_inv, hliftU, hunitU, hparU⟩
  have hparU' : U * kaufmanParity n * U_inv = kaufmanParity n := by
    rw [hdetT, Complex.ofReal_one, one_smul] at hparU
    calc _ = U * (U_inv * kaufmanParity n * U) * U_inv := by rw [hparU]
      _ = (U * U_inv) * kaufmanParity n * (U * U_inv) := by simp only [mul_assoc]
      _ = kaufmanParity n := by rw [hliftU.1, one_mul, mul_one]
  have hliftUinv : IsKaufmanSpinLift n ((Tᵀ).map Complex.ofReal) U_inv U := by
    refine ⟨hliftU.2.1, hliftU.1, fun k ↦ ?_⟩
    have hsum : ∑ l : Fin (2 * n), (T l k : ℂ) • (U_inv * kaufmanGamma n l * U) =
        kaufmanGamma n k := by
      simp_rw [hliftU.2.2]
      change ∑ l, (T l k : ℂ) • (∑ j, (T l j : ℂ) • kaufmanGamma n j) = kaufmanGamma n k
      simp_rw [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      have hinner : ∀ j : Fin (2 * n),
          (∑ l, ((T l k : ℂ) * (T l j : ℂ)) • kaufmanGamma n j) =
            (if k = j then (1 : ℂ) else 0) • kaufmanGamma n j := fun j ↦ by
        rw [← Finset.sum_smul]
        have hkj := congrArg (fun M : Matrix _ _ ℝ ↦ M k j) hTTt
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hkj
        have hC := congrArg Complex.ofReal hkj
        rw [Complex.ofReal_sum] at hC; simp only [Complex.ofReal_mul] at hC
        rw [hC]; split_ifs <;> simp
      simp_rw [hinner]; simp
    calc U * kaufmanGamma n k * U_inv =
          U * (∑ l, (T l k : ℂ) • (U_inv * kaufmanGamma n l * U)) * U_inv := by rw [hsum]
      _ = ∑ l, (T l k : ℂ) • kaufmanGamma n l := by
            rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [mul_smul_comm, smul_mul_assoc,
              show U * (U_inv * kaufmanGamma n l * U) * U_inv =
                (U * U_inv) * kaufmanGamma n l * (U * U_inv) by simp only [mul_assoc],
              hliftU.1, one_mul, mul_one]
  have hlift_comb : IsKaufmanSpinLift n (kaufmanDiagRot n γ)
      (U * kastVUnproj n s aDual b * U_inv) (U * kastVUnproj n s (-aDual) (-b) * U_inv) := by
    have hcomb := (hliftU.mul (isKaufmanSpinLift_kastVUnproj hn s aDual b)).mul hliftUinv
    have hconj : T.map Complex.ofReal * kastCalV n s aDual b * (Tᵀ).map Complex.ofReal =
        kaufmanDiagRot n γ := by
      have hTt : Tᵀ = kastSInvParam n s δ := by simp [T, kastSParam_def]
      rw [hTt, kastS_conj_kastCalV hn s hab, kastCalVDiag_eq_kaufmanDiagRot]
    rw [hconj] at hcomb; simpa only [mul_assoc] using hcomb
  rcases hlift_comb.eq_smul (isKaufmanSpinLift_kaufmanDiagSpin n γ) with ⟨c, hc_ne0, hc_raw⟩
  have hc : U * kastVUnproj n s aDual b * U_inv = c⁻¹ • kaufmanDiagSpin n γ := by
    have h := congrArg (c⁻¹ • ·) hc_raw
    rw [smul_smul, inv_mul_cancel₀ hc_ne0, one_smul] at h; exact h.symm
  have hc_pos : ∃ r : ℝ, 0 < r ∧ c⁻¹ = (r : ℂ) := by
    let ψ₀ : QubitSpace n := ket (fun _ ↦ false)
    have hψ₀ : ψ₀ ≠ 0 := fun h0 ↦ by
      have hx := congrArg (fun v ↦ v.ofLp (fun _ ↦ false)) h0; simp [ψ₀, ket_apply] at hx
    let D := kaufmanDiagSpin n (fun r ↦ γ r / 2)
    have hDD : D * D = kaufmanDiagSpin n γ := by
      dsimp only [D]; rw [kaufmanDiagSpin_mul_add]; congr 1; ext r; ring
    have hD_inv : kaufmanDiagSpin n (fun r ↦ -(γ r / 2)) * D = 1 := by
      dsimp only [D]; rw [kaufmanDiagSpin_mul_add]; simp [kaufmanDiagSpin_zero]
    have hDψ : D ψ₀ ≠ 0 := fun h0 ↦ hψ₀ <| by
      have := congrArg (kaufmanDiagSpin n fun r ↦ -(γ r / 2)) h0
      rw [map_zero, ← end_mul_applyP, hD_inv, end_one_applyP] at this; exact this
    have hR_pos : inner ℂ ψ₀ (kaufmanDiagSpin n γ ψ₀) = ((‖D ψ₀‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hDD, end_mul_applyP, ← kastDiagSpin_hermitian, inner_self_eq_norm_sq_to_K]; simp [D]
    have hva_eq : kastVaHalf n aDual = kaufmanDiagSpin n (fun _ ↦ aDual) := by
      rw [kastVaHalf_def, kastDiagSpin_eq_list_kastExpJ]
    let φ₀ : QubitSpace n := U_inv ψ₀
    let χ₀ : QubitSpace n := kastVbUnproj n s (b / 2) (kastVaHalf n aDual φ₀)
    have hχ₀ : χ₀ ≠ 0 := fun h0 ↦ hψ₀ <| by
      have hvb_inv : kastVbUnproj n s (-(b / 2)) * kastVbUnproj n s (b / 2) = 1 := by
        have hliftV := isKaufmanSpinLift_kastVUnproj hn s 0 (b / 2)
        have h00 : kastVaHalf n 0 = 1 := by
          rw [kastVaHalf_def, List.ofFn_eq_map]
          have : ((List.finRange n).map fun r : Fin n ↦
              kastExpJ n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩ ((0 : ℝ) : ℂ)) =
              (List.finRange n).map fun _ ↦ (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) :=
            List.map_congr_left fun r _ ↦ by
              simpa using kastExpJ_zeroP n ⟨2 * r.val + 1, by omega⟩ ⟨2 * r.val, by omega⟩
          rw [this]; simp
        have hl2 := hliftV.2.1
        rw [kastVUnproj_def, kastVUnproj_def, neg_zero, h00, one_mul, mul_one, one_mul, mul_one]
          at hl2
        exact hl2
      have h1 := congrArg (kastVbUnproj n s (-(b / 2))) h0
      rw [map_zero, ← end_mul_applyP, hvb_inv, end_one_applyP] at h1
      have h2 := congrArg (kaufmanDiagSpin n fun _ ↦ -aDual) h1
      rw [hva_eq, map_zero, ← end_mul_applyP,
        (isKaufmanSpinLift_kaufmanDiagSpin n (fun _ ↦ aDual)).2.1, end_one_applyP] at h2
      have h3 := congrArg U h2
      rw [map_zero, ← end_mul_applyP, hliftU.1, end_one_applyP] at h3; exact h3
    have hL_pos : inner ℂ ψ₀ ((U * kastVUnproj n s aDual b * U_inv) ψ₀) =
        ((‖χ₀‖ ^ 2 : ℝ) : ℂ) := by
      have hunitU' : ∀ v w : QubitSpace n, inner ℂ v (U w) = inner ℂ (U_inv v) w := by
        intro v w; rw [← inner_conj_symm, hunitU, inner_conj_symm]
      calc inner ℂ ψ₀ ((U * kastVUnproj n s aDual b * U_inv) ψ₀) =
            inner ℂ φ₀ (kastVUnproj n s aDual b φ₀) := by
              rw [mul_assoc, end_mul_applyP, hunitU', end_mul_applyP]
        _ = inner ℂ (kastVaHalf n aDual φ₀) (kastVbUnproj n s b (kastVaHalf n aDual φ₀)) := by
              rw [kastVUnproj_def, end_mul_applyP, end_mul_applyP, hva_eq,
                ← kastDiagSpin_hermitian]
        _ = inner ℂ χ₀ χ₀ := by
              rw [← kastVbUnproj_mul_half hn s b, end_mul_applyP,
                ← kastVbUnproj_hermitian hn s (b / 2)]
        _ = ((‖χ₀‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp
    have hinner_eq := congrArg (fun M : QubitSpace n →ₗ[ℂ] QubitSpace n ↦ inner ℂ ψ₀ (M ψ₀)) hc
    rw [hL_pos, LinearMap.smul_apply, inner_smul_right, hR_pos] at hinner_eq
    have hden_pos : (0 : ℝ) < ‖D ψ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hDψ)
    have hnum_pos : (0 : ℝ) < ‖χ₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hχ₀)
    have hdenC : ((‖D ψ₀‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    refine ⟨‖χ₀‖ ^ 2 / ‖D ψ₀‖ ^ 2, div_pos hnum_pos hden_pos, ?_⟩
    rw [Complex.ofReal_div]; exact (eq_div_iff hdenC).mpr hinner_eq.symm
  have hdet_diag : LinearMap.det (kaufmanDiagSpin n γ) = 1 := by
    rw [kastDiagSpin_eq_list_kastExpJ]
    refine det_list_prod_eq_one _ fun A hA ↦ ?_
    rcases List.mem_ofFn.mp hA with ⟨ν, rfl⟩; exact det_kastExpJ _ _ _
  have hdet_V : LinearMap.det (kastVUnproj n s aDual b) = 1 := by
    have hdet_a : LinearMap.det (kastVaHalf n aDual) = 1 := by
      rw [kastVaHalf_def]
      refine det_list_prod_eq_one _ fun A hA ↦ ?_
      rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact det_kastExpJ _ _ _
    have hdet_b : LinearMap.det (kastVbUnproj n s b) = 1 := by
      rw [kastVbUnproj_def]; simp only [hn, ↓reduceDIte]
      rw [map_mul LinearMap.det, det_kastExpJ, one_mul]
      refine det_list_prod_eq_one _ fun A hA ↦ ?_
      rcases List.mem_ofFn.mp hA with ⟨r, rfl⟩; exact det_kastExpJ _ _ _
    rw [kastVUnproj_def, map_mul LinearMap.det, map_mul LinearMap.det, hdet_a, hdet_b, mul_one,
      mul_one]
  have hdet_eq := congrArg LinearMap.det hc
  rw [map_mul LinearMap.det, map_mul LinearMap.det, mul_comm (LinearMap.det U), mul_assoc,
    ← map_mul LinearMap.det, hliftU.1, map_one LinearMap.det, mul_one, hdet_V,
    LinearMap.det_smul, hdet_diag, mul_one] at hdet_eq
  have hdim_pos : 0 < Module.finrank ℂ (QubitSpace n) := by
    have : Nontrivial (QubitSpace n) := ⟨⟨ket (fun _ ↦ false), 0, fun h0 ↦ by
      have hx := congrArg (fun v ↦ v.ofLp (fun _ ↦ false)) h0; simp [ket_apply] at hx⟩⟩
    exact Module.finrank_pos
  rcases hc_pos with ⟨r, hr_pos, hcr⟩
  have hr_pow : r ^ Module.finrank ℂ (QubitSpace n) = 1 := by
    rw [hcr] at hdet_eq
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hdet_eq.symm)
  have hr1 : r = 1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [pow_lt_one₀ hr_pos.le hlt hdim_pos.ne']
    · linarith [one_lt_pow₀ hgt hdim_pos.ne']
  rw [hcr, hr1, Complex.ofReal_one, one_smul] at hc
  exact ⟨U, U_inv, hliftU.1, hliftU.2.1, hparU', hc⟩

/-- **Full spinor diagonalization $S V S^{-1} = V_S = V_S^+ V_S^-$** (eqs. 5694–5724):
for $n \ge 1$ and $\bar a + b \ge 0$, there exist commuting sector spinor transforms $S^+, S^-$
with $S = S^+ S^-$ and inverse $S^{-1}$ satisfying $S^\pm V^\pm (S^\pm)^{-1} = V_S^\pm$ and
$S V S^{-1} = V_S$. -/
theorem exists_kastSpinDiag {n : ℕ} (hn : 1 ≤ n) {aDual b : ℝ} (hab : 0 ≤ aDual + b) :
    ∃ (S S_inv Splus Splus_inv Sminus Sminus_inv : QubitSpace n →ₗ[ℂ] QubitSpace n),
      S = Splus * Sminus ∧ S_inv = Sminus_inv * Splus_inv ∧
      S * S_inv = 1 ∧ S_inv * S = 1 ∧ Splus * Splus_inv = 1 ∧ Sminus * Sminus_inv = 1 ∧
      Commute Splus Sminus ∧
      Splus * kastVProj n true aDual b * Splus_inv = kastVSProj n true aDual b ∧
      Sminus * kastVProj n false aDual b * Sminus_inv = kastVSProj n false aDual b ∧
      S * kastV n aDual b * S_inv = kastVS n aDual b := by
  rcases exists_kastSpinDiag_sector hn true hab with ⟨Up, Up_inv, hUp1, hUp2, hUpPar, hUpConj⟩
  rcases exists_kastSpinDiag_sector hn false hab with ⟨Um, Um_inv, hUm1, hUm2, hUmPar, hUmConj⟩
  have hcomm_proj : ∀ (U U_inv : QubitSpace n →ₗ[ℂ] QubitSpace n),
      U * U_inv = 1 → U_inv * U = 1 → U * kaufmanParity n * U_inv = kaufmanParity n →
      ∀ s : Bool, Commute (kaufmanProj n s) U ∧ Commute (kaufmanProj n s) U_inv := by
    intro U U_inv h1 h2 hpar s
    have hU : kaufmanParity n * U = U * kaufmanParity n := by
      calc kaufmanParity n * U = (U * kaufmanParity n * U_inv) * U := by rw [hpar]
        _ = U * kaufmanParity n := by rw [mul_assoc, mul_assoc, h2, mul_one]
    have hUi : kaufmanParity n * U_inv = U_inv * kaufmanParity n := by
      calc kaufmanParity n * U_inv = (U_inv * U) * kaufmanParity n * U_inv := by rw [h2, one_mul]
        _ = U_inv * (kaufmanParity n * U) * U_inv := by rw [hU]; simp only [mul_assoc]
        _ = U_inv * kaufmanParity n := by simp only [mul_assoc, h1, mul_one]
    exact ⟨by rw [Commute, SemiconjBy, kaufmanProj_def]; simp only [mul_smul_comm, smul_mul_assoc,
        mul_add, add_mul, mul_one, one_mul, hU],
      by rw [Commute, SemiconjBy, kaufmanProj_def]; simp only [mul_smul_comm, smul_mul_assoc,
        mul_add, add_mul, mul_one, one_mul, hUi]⟩
  have hPp := hcomm_proj Up Up_inv hUp1 hUp2 hUpPar
  have hPm := hcomm_proj Um Um_inv hUm1 hUm2 hUmPar
  let Splus := kaufmanProj n (!true) + kaufmanProj n true * Up
  let Splus_inv := kaufmanProj n (!true) + kaufmanProj n true * Up_inv
  let Sminus := kaufmanProj n (!false) + kaufmanProj n false * Um
  let Sminus_inv := kaufmanProj n (!false) + kaufmanProj n false * Um_inv
  let S := Splus * Sminus; let S_inv := Sminus_inv * Splus_inv
  have hS1 : Splus * Splus_inv = 1 := by
    dsimp only [Splus, Splus_inv]; rw [proj_embed_mul true (hPp true).1, hUp1, mul_one]
    exact kastProj_add_not n true
  have hS1' : Splus_inv * Splus = 1 := by
    dsimp only [Splus, Splus_inv]; rw [proj_embed_mul true (hPp true).2, hUp2, mul_one]
    exact kastProj_add_not n true
  have hS2 : Sminus * Sminus_inv = 1 := by
    dsimp only [Sminus, Sminus_inv]; rw [proj_embed_mul false (hPm false).1, hUm1, mul_one]
    exact kastProj_add_not n false
  have hS2' : Sminus_inv * Sminus = 1 := by
    dsimp only [Sminus, Sminus_inv]; rw [proj_embed_mul false (hPm false).2, hUm2, mul_one]
    exact kastProj_add_not n false
  have hcomb : ∀ (A B : QubitSpace n →ₗ[ℂ] QubitSpace n),
      Commute (kaufmanProj n true) A → Commute (kaufmanProj n false) B →
      (kaufmanProj n false + kaufmanProj n true * A) *
          (kaufmanProj n true + kaufmanProj n false * B) =
        kaufmanProj n true * A + kaufmanProj n false * B ∧
      (kaufmanProj n true + kaufmanProj n false * B) *
          (kaufmanProj n false + kaufmanProj n true * A) =
        kaufmanProj n true * A + kaufmanProj n false * B := by
    intro A B hA hB; constructor
    · calc _ = (kaufmanProj n true * A + kaufmanProj n false * 1) *
            (kaufmanProj n true * 1 + kaufmanProj n false * B) := by
            simp only [mul_one, add_comm (kaufmanProj n false)]
        _ = _ := by rw [proj_sum_mul hA (Commute.one_right _)]; simp [mul_one, one_mul]
    · calc _ = (kaufmanProj n true * 1 + kaufmanProj n false * B) *
            (kaufmanProj n true * A + kaufmanProj n false * 1) := by
            simp only [mul_one, add_comm (kaufmanProj n false)]
        _ = _ := by rw [proj_sum_mul (Commute.one_right _) hB]; simp [mul_one, one_mul]
  have hS_eq : S = kaufmanProj n true * Up + kaufmanProj n false * Um :=
    (hcomb Up Um (hPp true).1 (hPm false).1).1
  have hSinv_eq : S_inv = kaufmanProj n true * Up_inv + kaufmanProj n false * Um_inv :=
    (hcomb Up_inv Um_inv (hPp true).2 (hPm false).2).2
  have hcommS : Commute Splus Sminus := by
    rw [Commute, SemiconjBy, ← show S = Splus * Sminus from rfl, hS_eq]
    exact (hcomb Up Um (hPp true).1 (hPm false).1).2.symm
  have hSS1 : S * S_inv = 1 := by
    dsimp only [S, S_inv]; rw [mul_assoc, ← mul_assoc Sminus, hS2, one_mul, hS1]
  have hSS2 : S_inv * S = 1 := by
    dsimp only [S, S_inv]; rw [mul_assoc, ← mul_assoc Splus_inv, hS1', one_mul, hS2']
  have hconj_p : Splus * kastVProj n true aDual b * Splus_inv = kastVSProj n true aDual b := by
    rw [kastVProj_eq_proj_add, kastVSProj_eq_sectorEmbed]; dsimp only [Splus, Splus_inv]
    rw [proj_embed_mul true (hPp true).1,
      proj_embed_mul true ((hPp true).1.mul_right (kastProj_comm_kastVUnproj n true true aDual b)),
      hUpConj]
  have hconj_m : Sminus * kastVProj n false aDual b * Sminus_inv = kastVSProj n false aDual b := by
    rw [kastVProj_eq_proj_add, kastVSProj_eq_sectorEmbed]; dsimp only [Sminus, Sminus_inv]
    rw [proj_embed_mul false (hPm false).1,
      proj_embed_mul false
        ((hPm false).1.mul_right (kastProj_comm_kastVUnproj n false false aDual b)),
      hUmConj]
  have hconj_V : S * kastV n aDual b * S_inv = kastVS n aDual b := by
    have hV_eq : kastV n aDual b =
        kaufmanProj n true * kastVUnproj n true aDual b +
        kaufmanProj n false * kastVUnproj n false aDual b := by
      rw [← kastProj_mul_kastV hn true aDual b, ← kastProj_mul_kastV hn false aDual b,
        ← add_mul, kaufmanProj_add, one_mul]
    rw [hS_eq, hSinv_eq, hV_eq, kastVS_eq_sector_sum,
      proj_sum_mul (hPp true).1 (hPm false).1,
      proj_sum_mul ((hPp true).1.mul_right (kastProj_comm_kastVUnproj n true true aDual b))
        ((hPm false).1.mul_right (kastProj_comm_kastVUnproj n false false aDual b)),
      hUpConj, hUmConj]
  exact ⟨S, S_inv, Splus, Splus_inv, Sminus, Sminus_inv, rfl, rfl, hSS1, hSS2, hS1, hS2, hcommS,
    hconj_p, hconj_m, hconj_V⟩

/-! ### 2. Transform `R_Y`, Computational-Basis `V_Y`, and Partition Function (L5735–5760) -/

/-- Kastening's Pauli-$Y$ similarity transform
$R_Y = 2^{-n/2} \prod_{\nu=1}^n (I + i Y_\nu)$ (eq. 5741). -/
noncomputable def kastRY (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (((2 : ℝ) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) •
    (List.ofFn fun ν : Fin n ↦ (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + I • pauliYOp ν).prod

/-- Inverse Pauli-$Y$ similarity transform
$R_Y^{-1} = 2^{-n/2} \prod_{\nu=1}^n (I - i Y_\nu)$ (eq. 5741). -/
noncomputable def kastRYInv (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (((2 : ℝ) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) •
    (List.ofFn fun ν : Fin n ↦ (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) - I • pauliYOp ν).prod

/-- Pauli-$Z$ parity operator $U_Z = Z_1 \cdots Z_n$ (eq. 5753). -/
noncomputable def kastUZ (n : ℕ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  (List.ofFn fun ν : Fin n ↦ pauliZOp ν).prod

/-- Definitional formula for `kastRY`. -/
theorem kastRY_def (n : ℕ) :
    kastRY n = (((2 : ℝ) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) •
      (List.ofFn fun ν : Fin n ↦ (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + I • pauliYOp ν).prod := by
  rfl

/-- Definitional formula for `kastRYInv`. -/
theorem kastRYInv_def (n : ℕ) :
    kastRYInv n = (((2 : ℝ) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) •
      (List.ofFn fun ν : Fin n ↦ (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) - I • pauliYOp ν).prod := by
  rfl

/-- Definitional formula for `kastUZ`. -/
theorem kastUZ_def (n : ℕ) : kastUZ n = (List.ofFn fun ν : Fin n ↦ pauliZOp ν).prod := by rfl

private lemma kaufmanParity_eq_prod (n : ℕ) :
    kaufmanParity n = (List.ofFn fun ν : Fin n ↦ pauliXOp ν).prod := by
  have hlist : ∀ (l : List (Fin n)), l.Nodup → ∀ (ψ : QubitSpace n) (x : Fin n → Bool),
      ((l.map pauliXOp).prod ψ).ofLp x = ψ.ofLp (fun i ↦ if i ∈ l then !x i else x i) := by
    intro l; induction l with
    | nil => intro _ ψ x; simp
    | cons hd tl ih =>
      intro hnd ψ x; rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons, end_mul_applyP, pauliXOp_apply, ih hnd.2]
      exact congrArg ψ.ofLp <| funext fun i ↦ by
        by_cases hi : i = hd
        · subst hi; simp [hnd.1, bitFlip_same]
        · simp [hi, bitFlip_ne _ hi]
  ext ψ x; rw [kaufmanParity_apply, List.ofFn_eq_map, hlist _ (List.nodup_finRange n)]
  exact congrArg ψ.ofLp <| funext fun i ↦ by simp [List.mem_finRange]

private lemma bitFlip_commP {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    bitFlip i (bitFlip j x) = bitFlip j (bitFlip i x) := by
  funext k
  by_cases hki : k = i
  · subst hki; rw [bitFlip_same, bitFlip_ne _ hij, bitFlip_ne _ hij, bitFlip_same]
  · by_cases hkj : k = j
    · subst hkj
      rw [bitFlip_ne _ (Ne.symm hij), bitFlip_same, bitFlip_same, bitFlip_ne _ (Ne.symm hij)]
    · rw [bitFlip_ne _ hki, bitFlip_ne _ hkj, bitFlip_ne _ hkj, bitFlip_ne _ hki]

private lemma pauliYOp_comm {n : ℕ} (i j : Fin n) : Commute (pauliYOp i) (pauliYOp j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · ext ψ x; have hji : j ≠ i := fun h ↦ hij h.symm
    simp only [end_mul_applyP, pauliYOp_apply, bitFlip_ne _ hji, bitFlip_ne _ hij,
      bitFlip_commP hij]; ring

private lemma pauliYOp_comm_pauliXOp_of_ne {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Commute (pauliYOp i) (pauliXOp j) := by
  ext ψ x
  simp only [end_mul_applyP, pauliYOp_apply, pauliXOp_apply, bitFlip_ne _ hij, bitFlip_commP hij]

private lemma pauliYOp_mul_pauliXOp {n : ℕ} (i : Fin n) :
    pauliYOp i * pauliXOp i = -(I • pauliZOp i) := by
  ext ψ x
  simp only [end_mul_applyP, pauliYOp_apply, pauliXOp_apply, bitFlip_bitFlip, LinearMap.neg_apply,
    PiLp.neg_apply, LinearMap.smul_apply, PiLp.smul_apply, pauliZOp_apply, smul_eq_mul]; ring

private lemma rpow_neg_half_mul_self (n : ℕ) :
    (((2 : ℝ) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) * (((2 : ℝ) ^ (-((n : ℝ) / 2)) : ℝ) : ℂ) =
      ((2 : ℂ) ^ n)⁻¹ := by
  rw [← Complex.ofReal_mul, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have h1 : -((n : ℝ) / 2) + -((n : ℝ) / 2) = -(n : ℝ) := by ring
  rw [h1, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]; push_cast; rfl

private lemma ry_factor_comm {n : ℕ} (c₁ c₂ : ℂ) (i j : Fin n) :
    Commute ((1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + c₁ • pauliYOp i)
      (1 + c₂ • pauliYOp j) :=
  ((Commute.one_left _).add_left (Commute.one_right _ |>.smul_left _)).add_right
    ((Commute.one_left _).smul_right _ |>.add_left
      (((pauliYOp_comm i j).smul_left _).smul_right _))

private lemma ry_prod_mul_neg {n : ℕ} (c : ℂ) (hc : c * c = -1) (l : List (Fin n)) :
    (l.map fun ν ↦ (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + c • pauliYOp ν).prod *
      (l.map fun ν ↦ (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + (-c) • pauliYOp ν).prod =
    ((2 : ℂ) ^ l.length) • (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    have hcomm : Commute
        (tl.map fun ν ↦ (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + c • pauliYOp ν).prod
        ((1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + (-c) • pauliYOp hd) :=
      Commute.list_prod_left _ _ fun A hA ↦ by
        rcases List.mem_map.mp hA with ⟨μ, _, rfl⟩; exact ry_factor_comm c (-c) μ hd
    have hpair : ((1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + c • pauliYOp hd) *
        (1 + (-c) • pauliYOp hd) = (2 : ℂ) • 1 := by
      rw [add_mul, mul_add, mul_add, one_mul, mul_one, mul_smul_comm, one_mul,
        smul_mul_smul_comm, mul_neg, hc, neg_neg, kaufman_pauliYOp_mul_self, one_smul, neg_smul,
        two_smul]; abel
    calc _ = (((1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + c • pauliYOp hd) *
          (1 + (-c) • pauliYOp hd)) *
          ((tl.map fun ν ↦ (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + c • pauliYOp ν).prod *
            (tl.map fun ν ↦ (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + (-c) • pauliYOp ν).prod) := by
          rw [mul_assoc, ← mul_assoc (tl.map _).prod, hcomm.eq, mul_assoc, ← mul_assoc]
      _ = _ := by rw [hpair, ih, smul_mul_smul_comm, one_mul, pow_succ']

/-- Invertibility $R_Y R_Y^{-1} = I$ (eq. 5741). -/
theorem kastRY_mul_inv (n : ℕ) : kastRY n * kastRYInv n = 1 := by
  rw [kastRY_def, kastRYInv_def, smul_mul_smul_comm, rpow_neg_half_mul_self,
    List.ofFn_eq_map, List.ofFn_eq_map]
  have hsub : ((List.finRange n).map fun ν : Fin n ↦
      (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) - I • pauliYOp ν) =
      (List.finRange n).map fun ν : Fin n ↦ 1 + (-I) • pauliYOp ν :=
    List.map_congr_left fun _ _ ↦ by simp [sub_eq_add_neg]
  rw [hsub, ry_prod_mul_neg I Complex.I_mul_I, List.length_finRange, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_smul]

/-- Invertibility $R_Y^{-1} R_Y = I$ (eq. 5741). -/
theorem kastRYInv_mul (n : ℕ) : kastRYInv n * kastRY n = 1 := by
  rw [kastRYInv_def, kastRY_def, smul_mul_smul_comm, rpow_neg_half_mul_self,
    List.ofFn_eq_map, List.ofFn_eq_map]
  have hsub : ((List.finRange n).map fun ν : Fin n ↦
      (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) - I • pauliYOp ν) =
      (List.finRange n).map fun ν : Fin n ↦ 1 + (-I) • pauliYOp ν :=
    List.map_congr_left fun _ _ ↦ by simp [sub_eq_add_neg]
  have hneg : ((List.finRange n).map fun ν : Fin n ↦
      (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + I • pauliYOp ν) =
      (List.finRange n).map fun ν : Fin n ↦ 1 + (-(-I)) • pauliYOp ν :=
    List.map_congr_left fun _ _ ↦ by simp
  rw [hsub, hneg, ry_prod_mul_neg (-I) (by simp), List.length_finRange, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_smul]

/-- **Pauli rotation $R_Y X_\nu R_Y^{-1} = Z_\nu$** (eq. 5745). -/
theorem kastRY_conj_pauliXOp {n : ℕ} (ν : Fin n) :
    kastRY n * pauliXOp ν * kastRYInv n = pauliZOp ν := by
  have hsingle : ((1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + I • pauliYOp ν) * pauliXOp ν *
      (1 + (-I) • pauliYOp ν) = (2 : ℂ) • pauliZOp ν := by
    have hL : ((1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + I • pauliYOp ν) * pauliXOp ν =
        pauliXOp ν + pauliZOp ν := by
      rw [add_mul, one_mul, smul_mul_assoc, pauliYOp_mul_pauliXOp, smul_neg, smul_smul,
        Complex.I_mul_I, neg_one_smul, neg_neg]
    rw [hL, add_mul, mul_add, mul_add, mul_one, mul_one, mul_smul_comm, mul_smul_comm,
      kaufman_pauliXOp_mul_pauliYOp, kaufman_pauliZOp_mul_pauliYOp, smul_neg, smul_smul,
      smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, one_smul, two_smul]; abel
  have hlist : ∀ (l : List (Fin n)), l.Nodup →
      (l.map fun μ ↦ (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + I • pauliYOp μ).prod * pauliXOp ν *
        (l.map fun μ ↦ (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + (-I) • pauliYOp μ).prod =
      ((2 : ℂ) ^ l.length) • (if ν ∈ l then pauliZOp ν else pauliXOp ν) := by
    intro l; induction l with
    | nil => simp
    | cons hd tl ih =>
      intro hnd; rw [List.nodup_cons] at hnd
      simp only [List.map_cons, List.prod_cons, List.length_cons, List.mem_cons]
      have hc1 : Commute
          (tl.map fun μ ↦ (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + I • pauliYOp μ).prod
          ((1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + (-I) • pauliYOp hd) :=
        Commute.list_prod_left _ _ fun A hA ↦ by
          rcases List.mem_map.mp hA with ⟨μ, _, rfl⟩; exact ry_factor_comm I (-I) μ hd
      by_cases hhd : ν = hd
      · subst hhd
        have hnot : ν ∉ tl := hnd.1
        have hcommX : Commute
            (tl.map fun μ ↦ (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + I • pauliYOp μ).prod
            (pauliXOp ν) :=
          Commute.list_prod_left _ _ fun A hA ↦ by
            rcases List.mem_map.mp hA with ⟨μ, hμ, rfl⟩
            exact (Commute.one_left _).add_left
              ((pauliYOp_comm_pauliXOp_of_ne fun h : μ = ν ↦ hnot (h ▸ hμ)).smul_left _)
        calc ((1 + I • pauliYOp ν) *
                (tl.map fun μ ↦ 1 + I • pauliYOp μ).prod * pauliXOp ν) *
              ((1 + (-I) • pauliYOp ν) * (tl.map fun μ ↦ 1 + (-I) • pauliYOp μ).prod) =
            ((1 + I • pauliYOp ν) * pauliXOp ν * (1 + (-I) • pauliYOp ν)) *
              ((tl.map fun μ ↦ 1 + I • pauliYOp μ).prod *
                (tl.map fun μ ↦ 1 + (-I) • pauliYOp μ).prod) := by
              rw [mul_assoc (1 + I • pauliYOp ν), hcommX.eq]
              calc _ = ((1 + I • pauliYOp ν) * pauliXOp ν) *
                    (((tl.map fun μ ↦ 1 + I • pauliYOp μ).prod * (1 + (-I) • pauliYOp ν)) *
                      (tl.map fun μ ↦ 1 + (-I) • pauliYOp μ).prod) := by simp only [mul_assoc]
                _ = _ := by rw [hc1.eq]; simp only [mul_assoc]
          _ = ((2 : ℂ) ^ (tl.length + 1)) • pauliZOp ν := by
              rw [hsingle, ry_prod_mul_neg I Complex.I_mul_I, smul_mul_smul_comm, mul_one,
                pow_succ']
          _ = _ := by simp
      · have hcomm_hd : Commute (1 + (-I) • pauliYOp hd)
            ((tl.map fun μ ↦ 1 + I • pauliYOp μ).prod * pauliXOp ν) :=
          hc1.symm.mul_right ((Commute.one_left _).add_left
            ((pauliYOp_comm_pauliXOp_of_ne (Ne.symm hhd)).smul_left _))
        have hpair : ((1 : QubitSpace n →ₗ[ℂ] QubitSpace n) + I • pauliYOp hd) *
            (1 + (-I) • pauliYOp hd) = (2 : ℂ) • 1 := by
          simpa using ry_prod_mul_neg I Complex.I_mul_I [hd]
        calc ((1 + I • pauliYOp hd) *
                (tl.map fun μ ↦ 1 + I • pauliYOp μ).prod * pauliXOp ν) *
              ((1 + (-I) • pauliYOp hd) * (tl.map fun μ ↦ 1 + (-I) • pauliYOp μ).prod) =
            ((1 + I • pauliYOp hd) * (1 + (-I) • pauliYOp hd)) *
              ((tl.map fun μ ↦ 1 + I • pauliYOp μ).prod * pauliXOp ν *
                (tl.map fun μ ↦ 1 + (-I) • pauliYOp μ).prod) := by
              calc _ = (1 + I • pauliYOp hd) *
                    (((tl.map fun μ ↦ 1 + I • pauliYOp μ).prod * pauliXOp ν) *
                      (1 + (-I) • pauliYOp hd)) *
                    (tl.map fun μ ↦ 1 + (-I) • pauliYOp μ).prod := by simp only [mul_assoc]
                _ = _ := by rw [← hcomm_hd.eq]; simp only [mul_assoc]
          _ = _ := by
              rw [hpair, ih hnd.2, smul_mul_smul_comm, one_mul, pow_succ']; simp [hhd]
  rw [kastRY_def, kastRYInv_def, smul_mul_assoc, smul_mul_smul_comm, rpow_neg_half_mul_self,
    List.ofFn_eq_map, List.ofFn_eq_map]
  have hsub : ((List.finRange n).map fun μ : Fin n ↦
      (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) - I • pauliYOp μ) =
      (List.finRange n).map fun μ : Fin n ↦ 1 + (-I) • pauliYOp μ :=
    List.map_congr_left fun _ _ ↦ by simp [sub_eq_add_neg]
  rw [hsub, hlist (List.finRange n) (List.nodup_finRange n), List.length_finRange, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_smul]
  simp [List.mem_finRange]

/-- **Parity conjugation $R_Y U_X R_Y^{-1} = U_Z$** (eq. 5753). -/
theorem kastRY_conj_UX (n : ℕ) : kastRY n * kaufmanParity n * kastRYInv n = kastUZ n := by
  have hconj_list : ∀ l : List (Fin n),
      kastRY n * (l.map fun ν ↦ pauliXOp ν).prod * kastRYInv n =
        (l.map fun ν ↦ pauliZOp ν).prod := by
    intro l; induction l with
    | nil => simp [kastRY_mul_inv]
    | cons hd tl ih =>
      simp only [List.map_cons, List.prod_cons, ← ih]
      calc kastRY n * (pauliXOp hd * (tl.map fun ν ↦ pauliXOp ν).prod) * kastRYInv n =
            kastRY n * pauliXOp hd * (kastRYInv n * kastRY n) *
              (tl.map fun ν ↦ pauliXOp ν).prod * kastRYInv n := by
              rw [kastRYInv_mul]; simp only [mul_assoc, mul_one]
        _ = (kastRY n * pauliXOp hd * kastRYInv n) *
              (kastRY n * (tl.map fun ν ↦ pauliXOp ν).prod * kastRYInv n) := by
              simp only [mul_assoc]
        _ = _ := by rw [kastRY_conj_pauliXOp]
  rw [kaufmanParity_eq_prod, kastUZ_def, List.ofFn_eq_map, List.ofFn_eq_map, hconj_list]

/-- Computational-basis diagonalized transfer operator $V_Y = R_Y V_S R_Y^{-1}$ (eq. 5737). -/
noncomputable def kastVY (n : ℕ) (aDual b : ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  kastRY n * kastVS n aDual b * kastRYInv n

/-- Definitional formula for `kastVY`. -/
theorem kastVY_def (n : ℕ) (aDual b : ℝ) :
    kastVY n aDual b = kastRY n * kastVS n aDual b * kastRYInv n := by rfl

private lemma kastRY_conj_kaufmanProj (n : ℕ) (s : Bool) :
    kastRY n * kaufmanProj n s * kastRYInv n =
      (2⁻¹ : ℂ) • (1 + (if s then (1 : ℂ) else -1) • kastUZ n) := by
  rw [kaufmanProj_def, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one,
    kastRY_mul_inv, mul_smul_comm, smul_mul_assoc, kastRY_conj_UX]

private lemma kastRY_conj_kaufmanDiagSpin (n : ℕ) (γ : Fin n → ℝ) :
    kastRY n * kaufmanDiagSpin n γ * kastRYInv n =
      (List.ofFn fun ν : Fin n ↦ kaufmanExpPauli ((γ ν / 2 : ℝ) : ℂ) (pauliZOp ν)).prod := by
  rw [kaufmanDiagSpin_eq_prod_expPauli, List.ofFn_eq_map, List.ofFn_eq_map]
  have hconj_list : ∀ l : List (Fin n),
      kastRY n * (l.map fun ν ↦ kaufmanExpPauli ((γ ν / 2 : ℝ) : ℂ) (pauliXOp ν)).prod *
          kastRYInv n =
        (l.map fun ν ↦ kaufmanExpPauli ((γ ν / 2 : ℝ) : ℂ) (pauliZOp ν)).prod := by
    intro l; induction l with
    | nil => simp [kastRY_mul_inv]
    | cons hd tl ih =>
      simp only [List.map_cons, List.prod_cons, ← ih]
      have hhd : kastRY n * kaufmanExpPauli ((γ hd / 2 : ℝ) : ℂ) (pauliXOp hd) * kastRYInv n =
          kaufmanExpPauli ((γ hd / 2 : ℝ) : ℂ) (pauliZOp hd) := by
        rw [kaufmanExpPauli_def, kaufmanExpPauli_def, mul_add, add_mul, mul_smul_comm,
          smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one, kastRY_mul_inv,
          kastRY_conj_pauliXOp]
      calc _ = kastRY n * kaufmanExpPauli ((γ hd / 2 : ℝ) : ℂ) (pauliXOp hd) *
              (kastRYInv n * kastRY n) *
              (tl.map fun ν ↦ kaufmanExpPauli ((γ ν / 2 : ℝ) : ℂ) (pauliXOp ν)).prod *
              kastRYInv n := by rw [kastRYInv_mul]; simp only [mul_assoc, mul_one]
        _ = (kastRY n * kaufmanExpPauli ((γ hd / 2 : ℝ) : ℂ) (pauliXOp hd) * kastRYInv n) *
              (kastRY n * (tl.map fun ν ↦ kaufmanExpPauli ((γ ν / 2 : ℝ) : ℂ) (pauliXOp ν)).prod *
                kastRYInv n) := by simp only [mul_assoc]
        _ = _ := by rw [hhd]
  exact hconj_list _

/-- **Exponential formula for $V_Y$** (eq. 5749):
$$V_Y = \exp\!\left[\frac{1}{4}\sum_{\nu=1}^n \gamma_{2\nu-1}(I + U_Z) Z_\nu +
\frac{1}{4}\sum_{\nu=1}^n \gamma_{2\nu-2}(I - U_Z) Z_\nu\right].$$ -/
theorem kastVY_eq_exp (n : ℕ) (aDual b : ℝ) :
    (kastVY n aDual b).toContinuousLinearMap =
      NormedSpace.exp
        (∑ ν : Fin n,
            ((kaufmanSectorGamma n true aDual b ν / 4 : ℝ) : ℂ) •
              ((1 + kastUZ n) * pauliZOp ν).toContinuousLinearMap +
          ∑ ν : Fin n,
            ((kaufmanSectorGamma n false aDual b ν / 4 : ℝ) : ℂ) •
              ((1 - kastUZ n) * pauliZOp ν).toContinuousLinearMap) := by
  let R := (kastRY n).toContinuousLinearMap
  let Rinv := (kastRYInv n).toContinuousLinearMap
  have hRR : R * Rinv = 1 := by
    ext ψ x; exact congrArg (fun v ↦ v.ofLp x) (LinearMap.congr_fun (kastRY_mul_inv n) ψ)
  have hRiR : Rinv * R = 1 := by
    ext ψ x; exact congrArg (fun v ↦ v.ofLp x) (LinearMap.congr_fun (kastRYInv_mul n) ψ)
  have hsmul_conj : ∀ (c : ℂ) (T : QubitSpace n →L[ℂ] QubitSpace n),
      R * (c • T) * Rinv = c • (R * T * Rinv) := fun c T ↦ by ext ψ; simp
  let A : QubitSpace n →L[ℂ] QubitSpace n :=
    ∑ ν : Fin n, ((kaufmanSectorGamma n true aDual b ν / 4 : ℝ) : ℂ) •
        ((1 + kaufmanParity n) * pauliXOp ν).toContinuousLinearMap +
      ∑ ν : Fin n, ((kaufmanSectorGamma n false aDual b ν / 4 : ℝ) : ℂ) •
        ((1 - kaufmanParity n) * pauliXOp ν).toContinuousLinearMap
  have hconj_A : R * A * Rinv =
      ∑ ν : Fin n, ((kaufmanSectorGamma n true aDual b ν / 4 : ℝ) : ℂ) •
          ((1 + kastUZ n) * pauliZOp ν).toContinuousLinearMap +
        ∑ ν : Fin n, ((kaufmanSectorGamma n false aDual b ν / 4 : ℝ) : ℂ) •
          ((1 - kastUZ n) * pauliZOp ν).toContinuousLinearMap := by
    have hconj_term : ∀ (s : Bool) (ν : Fin n),
        R * ((if s then 1 + kaufmanParity n else 1 - kaufmanParity n) *
            pauliXOp ν).toContinuousLinearMap * Rinv =
          ((if s then 1 + kastUZ n else 1 - kastUZ n) * pauliZOp ν).toContinuousLinearMap := by
      intro s ν; ext ψ x
      have hlin : kastRY n *
          ((if s then 1 + kaufmanParity n else 1 - kaufmanParity n) * pauliXOp ν) * kastRYInv n =
          (if s then 1 + kastUZ n else 1 - kastUZ n) * pauliZOp ν := by
        calc _ = (kastRY n * (if s then 1 + kaufmanParity n else 1 - kaufmanParity n) *
                  kastRYInv n) * (kastRY n * pauliXOp ν * kastRYInv n) := by
                calc _ = kastRY n * (if s then 1 + kaufmanParity n else 1 - kaufmanParity n) *
                      (kastRYInv n * kastRY n) * pauliXOp ν * kastRYInv n := by
                      rw [kastRYInv_mul]; simp only [mul_assoc, mul_one]
                  _ = _ := by simp only [mul_assoc]
          _ = _ := by
                rw [kastRY_conj_pauliXOp]; cases s
                · simp [mul_sub, sub_mul, kastRY_mul_inv, kastRY_conj_UX]
                · simp [mul_add, add_mul, kastRY_mul_inv, kastRY_conj_UX]
      exact congrArg (fun v ↦ v.ofLp x) (LinearMap.congr_fun hlin ψ)
    dsimp only [A]
    rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [hsmul_conj]; exact congrArg (_ • ·) (by simpa using hconj_term true ν)
    · refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [hsmul_conj]; exact congrArg (_ • ·) (by simpa using hconj_term false ν)
  have hconj_pow : ∀ k : ℕ, R * A ^ k * Rinv = (R * A * Rinv) ^ k := by
    intro k; induction k with
    | zero => simp [hRR]
    | succ k ih =>
      rw [pow_succ, pow_succ, ← ih]
      calc R * (A ^ k * A) * Rinv = R * A ^ k * (Rinv * R) * A * Rinv := by
            rw [hRiR]; simp only [mul_assoc, mul_one]
        _ = (R * A ^ k * Rinv) * (R * A * Rinv) := by simp only [mul_assoc]
  have hconj_exp : R * NormedSpace.exp A * Rinv = NormedSpace.exp (R * A * Rinv) := by
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    have hsumA := NormedSpace.expSeries_summable' (𝕂 := ℂ) A
    have h1 : R * (∑' k : ℕ, ((k.factorial : ℂ)⁻¹ • A ^ k)) * Rinv =
        ∑' k : ℕ, R * (((k.factorial : ℂ)⁻¹ • A ^ k)) * Rinv :=
      ((hsumA.hasSum.mul_left R).mul_right Rinv).tsum_eq.symm
    rw [h1]; exact tsum_congr fun k ↦ by rw [hsmul_conj, hconj_pow]
  have hVY : (kastVY n aDual b).toContinuousLinearMap =
      R * (kastVS n aDual b).toContinuousLinearMap * Rinv := rfl
  rw [hVY, kastVS_eq_exp, ← hconj_A, hconj_exp]

private lemma bitSpin_sqP (b : Bool) : bitSpin b * bitSpin b = 1 := by
  cases b
  · rw [bitSpin_false]; norm_num
  · rw [bitSpin_true]; norm_num

private lemma bitSpin_prod_eq_one_or_neg_one {n : ℕ} (x : Fin n → Bool) :
    (∏ ν : Fin n, bitSpin (x ν)) = 1 ∨ (∏ ν : Fin n, bitSpin (x ν)) = -1 := by
  have hsq : (∏ ν : Fin n, bitSpin (x ν)) ^ 2 = 1 := by
    rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun ν _ ↦ by rw [sq]; exact bitSpin_sqP (x ν)
  rcases mul_eq_zero.mp (by linarith :
    ((∏ ν : Fin n, bitSpin (x ν)) - 1) * ((∏ ν : Fin n, bitSpin (x ν)) + 1) = 0) with h1 | h2
  · left; linarith
  · right; linarith

private lemma kastUZ_ket {n : ℕ} (x : Fin n → Bool) :
    kastUZ n (ket x) = ((∏ ν : Fin n, bitSpin (x ν) : ℝ) : ℂ) • ket x := by
  rw [kastUZ_def, List.ofFn_eq_map]
  have hlist : ∀ l : List (Fin n),
      (l.map fun ν ↦ pauliZOp ν).prod (ket x) =
        ((l.map fun ν ↦ bitSpin (x ν)).prod : ℂ) • ket x := by
    intro l; induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.prod_cons, end_mul_applyP, ih, LinearMap.map_smul,
        kaufman_pauliZOp_ket, smul_smul, Complex.ofReal_mul]; rw [mul_comm]
  rw [hlist, Fin.prod_univ_def]

private lemma kastDiagZ_ket {n : ℕ} (γ : Fin n → ℝ) (x : Fin n → Bool) :
    (List.ofFn fun ν : Fin n ↦ kaufmanExpPauli ((γ ν / 2 : ℝ) : ℂ) (pauliZOp ν)).prod (ket x) =
      (Real.exp (∑ ν : Fin n, bitSpin (x ν) * (γ ν / 2)) : ℂ) • ket x := by
  rw [List.ofFn_eq_map]
  have hsite : ∀ (ν : Fin n),
      kaufmanExpPauli ((γ ν / 2 : ℝ) : ℂ) (pauliZOp ν) (ket x) =
        (Real.exp (bitSpin (x ν) * (γ ν / 2)) : ℂ) • ket x := fun ν ↦ by
    rw [kaufmanExpPauli_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
      end_one_applyP, kaufman_pauliZOp_ket, smul_smul, ← add_smul]
    congr 1; cases x ν
    · rw [bitSpin_false]
      simp only [one_mul, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_mul,
        ← Complex.ofReal_add]
      exact_mod_cast (by linarith [Real.cosh_add_sinh (γ ν / 2)] :
        Real.cosh (γ ν / 2) + Real.sinh (γ ν / 2) * 1 = Real.exp (γ ν / 2))
    · rw [bitSpin_true]
      simp only [neg_one_mul, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh, ← Complex.ofReal_mul,
        ← Complex.ofReal_add]
      exact_mod_cast (by linarith [Real.cosh_sub_sinh (γ ν / 2)] :
        Real.cosh (γ ν / 2) + Real.sinh (γ ν / 2) * (-1) = Real.exp (-(γ ν / 2)))
  have hlist : ∀ l : List (Fin n),
      (l.map fun ν ↦ kaufmanExpPauli ((γ ν / 2 : ℝ) : ℂ) (pauliZOp ν)).prod (ket x) =
        (Real.exp (l.map fun ν ↦ bitSpin (x ν) * (γ ν / 2)).sum : ℂ) • ket x := by
    intro l; induction l with
    | nil => simp
    | cons hd tl ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, end_mul_applyP, ih,
        LinearMap.map_smul, hsite, smul_smul, Real.exp_add, Complex.ofReal_mul]; rw [mul_comm]
  rw [hlist, Fin.sum_univ_def]

/-- **Exact computational-basis eigenvalues of $V_Y$** (L5749–5757): every basis ket $|x\rangle$
is an eigenvector of $V_Y$ with eigenvalue $\exp(\frac{1}{2}\sum_\nu s_\nu(x)\gamma_{2\nu-1})$
when $\prod_\nu s_\nu(x) = +1$ and $\exp(\frac{1}{2}\sum_\nu s_\nu(x)\gamma_{2\nu-2})$ when
$\prod_\nu s_\nu(x) = -1$. -/
theorem kastVY_ket (n : ℕ) (aDual b : ℝ) (x : Fin n → Bool) :
    kastVY n aDual b (ket x) =
      (if (∏ ν : Fin n, bitSpin (x ν)) = 1 then
        (Real.exp ((1 / 2 : ℝ) * ∑ ν : Fin n,
          bitSpin (x ν) * kaufmanSectorGamma n true aDual b ν) : ℂ)
      else
        (Real.exp ((1 / 2 : ℝ) * ∑ ν : Fin n,
          bitSpin (x ν) * kaufmanSectorGamma n false aDual b ν) : ℂ)) • ket x := by
  let Zp := (List.ofFn fun ν : Fin n ↦
    kaufmanExpPauli ((kaufmanSectorGamma n true aDual b ν / 2 : ℝ) : ℂ) (pauliZOp ν)).prod
  let Zm := (List.ofFn fun ν : Fin n ↦
    kaufmanExpPauli ((kaufmanSectorGamma n false aDual b ν / 2 : ℝ) : ℂ) (pauliZOp ν)).prod
  have hVY_sum : kastVY n aDual b =
      ((2⁻¹ : ℂ) • (1 + kastUZ n)) * Zp + ((2⁻¹ : ℂ) • (1 - kastUZ n)) * Zm := by
    rw [kastVY_def, kastVS_eq_sector_sum, mul_add, add_mul]
    have hsplit : ∀ (s : Bool),
        kastRY n * (kaufmanProj n s * kaufmanDiagSpin n (kaufmanSectorGamma n s aDual b)) *
            kastRYInv n =
          (kastRY n * kaufmanProj n s * kastRYInv n) *
            (kastRY n * kaufmanDiagSpin n (kaufmanSectorGamma n s aDual b) * kastRYInv n) := by
      intro s
      calc _ = kastRY n * kaufmanProj n s * (kastRYInv n * kastRY n) *
              kaufmanDiagSpin n (kaufmanSectorGamma n s aDual b) * kastRYInv n := by
            rw [kastRYInv_mul]; simp only [mul_assoc, mul_one]
        _ = _ := by simp only [mul_assoc]
    rw [hsplit true, hsplit false, kastRY_conj_kaufmanProj, kastRY_conj_kaufmanProj,
      kastRY_conj_kaufmanDiagSpin, kastRY_conj_kaufmanDiagSpin]
    simp [Zp, Zm, sub_eq_add_neg]
  have hsum_half : ∀ (s : Bool),
      (∑ ν : Fin n, bitSpin (x ν) * (kaufmanSectorGamma n s aDual b ν / 2)) =
        (1 / 2 : ℝ) * ∑ ν : Fin n, bitSpin (x ν) * kaufmanSectorGamma n s aDual b ν := fun s ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by ring
  have hZp : Zp (ket x) = (Real.exp ((1 / 2 : ℝ) * ∑ ν : Fin n,
      bitSpin (x ν) * kaufmanSectorGamma n true aDual b ν) : ℂ) • ket x := by
    dsimp only [Zp]; rw [kastDiagZ_ket, hsum_half]
  have hZm : Zm (ket x) = (Real.exp ((1 / 2 : ℝ) * ∑ ν : Fin n,
      bitSpin (x ν) * kaufmanSectorGamma n false aDual b ν) : ℂ) • ket x := by
    dsimp only [Zm]; rw [kastDiagZ_ket, hsum_half]
  rw [hVY_sum, LinearMap.add_apply, end_mul_applyP, end_mul_applyP, hZp, hZm,
    LinearMap.map_smul, LinearMap.map_smul]
  rcases bitSpin_prod_eq_one_or_neg_one x with hp | hm
  · have hP1 : ((2⁻¹ : ℂ) • (1 + kastUZ n)) (ket x) = ket x := by
      rw [LinearMap.smul_apply, LinearMap.add_apply, end_one_applyP, kastUZ_ket, hp,
        Complex.ofReal_one, one_smul, ← two_smul ℂ (ket x), smul_smul]; norm_num
    have hP0 : ((2⁻¹ : ℂ) • (1 - kastUZ n)) (ket x) = 0 := by
      rw [LinearMap.smul_apply, LinearMap.sub_apply, end_one_applyP, kastUZ_ket, hp,
        Complex.ofReal_one, one_smul, sub_self, smul_zero]
    rw [hP1, hP0, smul_zero, add_zero]; simp only [hp, ↓reduceIte]
  · have hne : (∏ ν : Fin n, bitSpin (x ν)) ≠ 1 := by linarith
    have hP0 : ((2⁻¹ : ℂ) • (1 + kastUZ n)) (ket x) = 0 := by
      rw [LinearMap.smul_apply, LinearMap.add_apply, end_one_applyP, kastUZ_ket, hm,
        Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, add_neg_cancel, smul_zero]
    have hP1 : ((2⁻¹ : ℂ) • (1 - kastUZ n)) (ket x) = ket x := by
      rw [LinearMap.smul_apply, LinearMap.sub_apply, end_one_applyP, kastUZ_ket, hm,
        Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, sub_neg_eq_add,
        ← two_smul ℂ (ket x), smul_smul]; norm_num
    rw [hP0, hP1, smul_zero, zero_add]; simp only [hne, ↓reduceIte]

private lemma kastVY_pow_ket (n m : ℕ) (aDual b : ℝ) (x : Fin n → Bool) :
    (kastVY n aDual b ^ m) (ket x) =
      (if (∏ ν : Fin n, bitSpin (x ν)) = 1 then
        (Real.exp (((m : ℝ) / 2) * ∑ ν : Fin n,
          bitSpin (x ν) * kaufmanSectorGamma n true aDual b ν) : ℂ)
      else
        (Real.exp (((m : ℝ) / 2) * ∑ ν : Fin n,
          bitSpin (x ν) * kaufmanSectorGamma n false aDual b ν) : ℂ)) • ket x := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', end_mul_applyP, ih, LinearMap.map_smul, kastVY_ket, smul_smul]
    congr 1; split_ifs <;> rw [← Complex.ofReal_mul, ← Real.exp_add] <;>
      congr 2 <;> push_cast <;> ring

private lemma trace_of_diag_ket {n : ℕ} (T : QubitSpace n →ₗ[ℂ] QubitSpace n)
    (lam : (Fin n → Bool) → ℂ) (hT : ∀ x, T (ket x) = lam x • ket x) :
    LinearMap.trace ℂ (QubitSpace n) T = ∑ x : Fin n → Bool, lam x := by
  let b := EuclideanSpace.basisFun (Fin n → Bool) ℂ
  have hket : ∀ x : Fin n → Bool, b.toBasis x = ket x := fun x ↦ by
    ext y; simp only [b, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, ket_apply]
    by_cases h : y = x <;> simp [h]
  rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hket x, hT x, map_smul, Finsupp.smul_apply,
    smul_eq_mul, ← hket x, b.toBasis.repr_self, Finsupp.single_eq_same, mul_one]

/-- **Parity-split exponential sum for $\mathrm{Tr}(V_Y^m)$** (eq. 5757):
$\mathrm{Tr}(V_Y^m) = \sum_{\prod s_\nu = +1} \exp(\frac{m}{2}\sum_\nu s_\nu \gamma_{2\nu-1})
+ \sum_{\prod s_\nu = -1} \exp(\frac{m}{2}\sum_\nu s_\nu \gamma_{2\nu-2})$. -/
theorem trace_kastVY_pow_eq_parity_sums (m n : ℕ) (aDual b : ℝ) :
    LinearMap.trace ℂ (QubitSpace n) ((kastVY n aDual b) ^ m) =
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ (∏ ν : Fin n, bitSpin (x ν)) = 1),
          (Real.exp (((m : ℝ) / 2) * ∑ ν : Fin n,
            bitSpin (x ν) * kastGamma n aDual b (2 * ν.val + 1)) : ℂ)) +
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ (∏ ν : Fin n, bitSpin (x ν)) = -1),
          (Real.exp (((m : ℝ) / 2) * ∑ ν : Fin n,
            bitSpin (x ν) * kastGamma n aDual b (2 * ν.val)) : ℂ)) := by
  rw [trace_of_diag_ket _ _ (kastVY_pow_ket n m aDual b)]
  have hgt : ∀ ν : Fin n, kaufmanSectorGamma n true aDual b ν =
      kastGamma n aDual b (2 * ν.val + 1) := fun ν ↦
    (kastGamma_eq_kaufmanSectorGamma n true aDual b ν).symm
  have hgf : ∀ ν : Fin n, kaufmanSectorGamma n false aDual b ν =
      kastGamma n aDual b (2 * ν.val) := fun ν ↦
    (kastGamma_eq_kaufmanSectorGamma n false aDual b ν).symm
  simp_rw [hgt, hgf]; rw [Finset.sum_ite]; congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases bitSpin_prod_eq_one_or_neg_one x with h1 | hm1
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

private lemma sum_exp_bitSpin (n : ℕ) (w : Fin n → ℝ) :
    (∑ x : Fin n → Bool, Real.exp (∑ ν : Fin n, bitSpin (x ν) * w ν)) =
      ∏ ν : Fin n, (2 * Real.cosh (w ν)) := by
  simp_rw [Real.exp_sum]
  rw [← Fintype.prod_sum (fun ν b ↦ Real.exp (bitSpin b * w ν))]
  refine Finset.prod_congr rfl fun ν _ ↦ ?_
  rw [Fintype.sum_bool, bitSpin_true, bitSpin_false, neg_one_mul, one_mul, Real.cosh_eq]; ring

private lemma sum_parity_exp_bitSpin (n : ℕ) (w : Fin n → ℝ) :
    (∑ x : Fin n → Bool, (∏ ν : Fin n, bitSpin (x ν)) *
        Real.exp (∑ ν : Fin n, bitSpin (x ν) * w ν)) =
      ∏ ν : Fin n, (2 * Real.sinh (w ν)) := by
  have hprod : ∀ x : Fin n → Bool,
      (∏ ν : Fin n, bitSpin (x ν)) * Real.exp (∑ ν : Fin n, bitSpin (x ν) * w ν) =
        ∏ ν : Fin n, (bitSpin (x ν) * Real.exp (bitSpin (x ν) * w ν)) := fun x ↦ by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun ν b ↦ bitSpin b * Real.exp (bitSpin b * w ν))]
  refine Finset.prod_congr rfl fun ν _ ↦ ?_
  rw [Fintype.sum_bool, bitSpin_true, bitSpin_false, neg_one_mul, neg_one_mul, one_mul, one_mul,
    Real.sinh_eq]
  ring

/-- **Exact four-product trace formula for $\mathrm{Tr}(V_Y^m)$** (eq. 5758):
$\mathrm{Tr}(V_Y^m) = \frac{1}{2}[\prod_{\nu} 2\cosh(\frac{m}{2}\gamma_{2\nu-1})
+ \prod_{\nu} 2\sinh(\frac{m}{2}\gamma_{2\nu-1})
+ \prod_{\nu} 2\cosh(\frac{m}{2}\gamma_{2\nu-2})
- \prod_{\nu} 2\sinh(\frac{m}{2}\gamma_{2\nu-2})]$. -/
theorem trace_kastVY_pow_eq_four_products (m n : ℕ) (aDual b : ℝ) :
    LinearMap.trace ℂ (QubitSpace n) ((kastVY n aDual b) ^ m) =
      (((1 / 2 : ℝ) *
        ((∏ ν : Fin n, 2 * Real.cosh (((m : ℝ) / 2) * kastGamma n aDual b (2 * ν.val + 1))) +
         (∏ ν : Fin n, 2 * Real.sinh (((m : ℝ) / 2) * kastGamma n aDual b (2 * ν.val + 1))) +
         (∏ ν : Fin n, 2 * Real.cosh (((m : ℝ) / 2) * kastGamma n aDual b (2 * ν.val))) -
         (∏ ν : Fin n, 2 * Real.sinh (((m : ℝ) / 2) * kastGamma n aDual b (2 * ν.val)))) : ℝ)
        : ℂ) := by
  rw [trace_kastVY_pow_eq_parity_sums]
  let wt : Fin n → ℝ := fun ν ↦ ((m : ℝ) / 2) * kastGamma n aDual b (2 * ν.val + 1)
  let wf : Fin n → ℝ := fun ν ↦ ((m : ℝ) / 2) * kastGamma n aDual b (2 * ν.val)
  have hsplit_e :
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ (∏ ν : Fin n, bitSpin (x ν)) = 1),
          Real.exp (∑ ν : Fin n, bitSpin (x ν) * wt ν)) =
        (1 / 2 : ℝ) * ((∏ ν : Fin n, 2 * Real.cosh (wt ν)) +
          (∏ ν : Fin n, 2 * Real.sinh (wt ν))) := by
    rw [← sum_exp_bitSpin n wt, ← sum_parity_exp_bitSpin n wt, ← Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases bitSpin_prod_eq_one_or_neg_one x with h1 | hm1
    · simp [h1]; ring
    · simp only [hm1, show (-1 : ℝ) ≠ 1 by norm_num, ↓reduceIte]; ring
  have hsplit_o :
      (∑ x ∈ Finset.univ.filter (fun x : Fin n → Bool ↦ (∏ ν : Fin n, bitSpin (x ν)) = -1),
          Real.exp (∑ ν : Fin n, bitSpin (x ν) * wf ν)) =
        (1 / 2 : ℝ) * ((∏ ν : Fin n, 2 * Real.cosh (wf ν)) -
          (∏ ν : Fin n, 2 * Real.sinh (wf ν))) := by
    rw [← sum_exp_bitSpin n wf, ← sum_parity_exp_bitSpin n wf, ← Finset.sum_sub_distrib,
      Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rcases bitSpin_prod_eq_one_or_neg_one x with h1 | hm1
    · simp only [h1, show (1 : ℝ) ≠ -1 by norm_num, ↓reduceIte]; ring
    · simp [hm1]; ring
  have harg_t : ∀ x : Fin n → Bool,
      ((m : ℝ) / 2) * ∑ ν : Fin n, bitSpin (x ν) * kastGamma n aDual b (2 * ν.val + 1) =
        ∑ ν : Fin n, bitSpin (x ν) * wt ν := fun x ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by dsimp [wt]; ring
  have harg_f : ∀ x : Fin n → Bool,
      ((m : ℝ) / 2) * ∑ ν : Fin n, bitSpin (x ν) * kastGamma n aDual b (2 * ν.val) =
        ∑ ν : Fin n, bitSpin (x ν) * wf ν := fun x ↦ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ν _ ↦ by dsimp [wf]; ring
  simp_rw [harg_t, harg_f]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_add, hsplit_e, hsplit_o]
  congr 1; dsimp [wt, wf]; ring

/-- **Kastening's exact 2D toroidal Ising partition function** (eq. 5758):
for all $m \ge 1$, $n \ge 1$, inter-row coupling $a > 0$, and intra-row coupling $b \in \mathbb{R}$
with $\bar a + b \ge 0$ (in particular all $b \ge 0$),
$$Z_{m,n}(b, a) = \frac{1}{2}(2\sinh 2a)^{mn/2}
\left[\prod_{\nu=1}^n 2\cosh\!\left(\tfrac{m}{2}\gamma_{2\nu-1}\right)
+ \prod_{\nu=1}^n 2\sinh\!\left(\tfrac{m}{2}\gamma_{2\nu-1}\right)
+ \prod_{\nu=1}^n 2\cosh\!\left(\tfrac{m}{2}\gamma_{2\nu-2}\right)
- \prod_{\nu=1}^n 2\sinh\!\left(\tfrac{m}{2}\gamma_{2\nu-2}\right)\right].$$ -/
theorem torusPartition_eq_kastening {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) {a b : ℝ}
    (ha : 0 < a) (hab : 0 ≤ dualCoupling a + b) :
    torusPartition m n b a =
      (1 / 2 : ℝ) * (2 * Real.sinh (2 * a)) ^ (((m * n : ℕ) : ℝ) / 2) *
        ((∏ ν : Fin n,
            2 * Real.cosh (((m : ℝ) / 2) * kastGamma n (dualCoupling a) b (2 * ν.val + 1))) +
         (∏ ν : Fin n,
            2 * Real.sinh (((m : ℝ) / 2) * kastGamma n (dualCoupling a) b (2 * ν.val + 1))) +
         (∏ ν : Fin n,
            2 * Real.cosh (((m : ℝ) / 2) * kastGamma n (dualCoupling a) b (2 * ν.val))) -
         (∏ ν : Fin n,
            2 * Real.sinh (((m : ℝ) / 2) * kastGamma n (dualCoupling a) b (2 * ν.val)))) := by
  rcases exists_kastSpinDiag hn hab with
    ⟨S, S_inv, _, _, _, _, _, _, hSS1, hSS2, _, _, _, _, _, hconj⟩
  have htr_conj : ∀ (A B P P_inv : QubitSpace n →ₗ[ℂ] QubitSpace n),
      P * P_inv = 1 → P_inv * P = 1 → P * A * P_inv = B →
      LinearMap.trace ℂ (QubitSpace n) (A ^ m) = LinearMap.trace ℂ (QubitSpace n) (B ^ m) := by
    intro A B P P_inv h1 h2 hAB
    have hpow : ∀ r : ℕ, B ^ r = P * A ^ r * P_inv := fun r ↦ by
      induction r with
      | zero => simp [h1]
      | succ k ih =>
        rw [pow_succ, pow_succ, ih, ← hAB]
        calc P * A ^ k * P_inv * (P * A * P_inv) =
              P * A ^ k * (P_inv * P) * A * P_inv := by simp only [mul_assoc]
          _ = _ := by rw [h2]; simp only [mul_assoc, mul_one]
    rw [hpow m, LinearMap.trace_mul_comm, ← mul_assoc, h2, one_mul]
  have htr_S := htr_conj _ _ S S_inv hSS1 hSS2 hconj
  have htr_Y := htr_conj (kastVS n (dualCoupling a) b) (kastVY n (dualCoupling a) b)
    (kastRY n) (kastRYInv n) (kastRY_mul_inv n) (kastRYInv_mul n) rfl
  have hC := trace_kastV_pow_eq_torusPartition hm n ha b
  rw [htr_S, htr_Y, trace_kastVY_pow_eq_four_products, ← Complex.ofReal_mul] at hC
  have hR := Complex.ofReal_injective hC.symm
  rw [hR]; ring

end Papers.arxiv_2504_09661
