module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stromberg, "Compact Schemes for
   $A^+B$, $A^+AB$ and $AA^+B$", arXiv:2511.12855, https://arxiv.org/abs/2511.12855. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_12855.HermitianSolver
public import Papers.arxiv_2511_12855.LURankDecomposition

/-!
# Compact In-Place Schemes for $A^+ A B$ and $A A^+ B$

This module formalizes the compact in-place orthogonal-projector schemes for $A^+ A B$
(Section 1.2) and $A A^+ B$ (Section 1.3) from Marc Stromberg, *Compact Schemes for $A^+B$,
$A^+AB$ and $AA^+B$* (`arXiv:2511.12855v2`), under standard Lean axioms over any scalar field
`{𝕜 : Type*} [RCLike 𝕜]`.

Given `A₀ : Matrix (Fin m) (Fin n) 𝕜` factored in place by `st := luFactor rowNorm A₀` with
rank `r := st.rankCount`, pivot row embedding `ρ := luRowEmb rowNorm A₀`, and strictly increasing
pivot column embedding `γ := luColOrderEmb rowNorm A₀`:

1. **Scheme for $A^+ A B$ (`pinvSelfPrep`, `pinvSelfApply`, `compactPinvSelfMul`)**:
   - Preparation (`pinvSelfPrep`) overwrites the indexed lower triangle `(ρ j, γ i)` (`i ≤ j`)
     with the lower triangle of $U U^*$ and computes its in-place
     $\mathcal{L}\mathcal{D}\mathcal{L}^*$ factorization via `hfsFactor ρ γ.toEmbedding`, leaving
     $U$ untouched in `(ρ i, c)` (`γ i < c`).
   - Application (`pinvSelfApply`) computes $C = U B$ in rows `γ i` of $B$, solves
     $(U U^*) D = C$ in place via `hfsSolve ρ γ.toEmbedding γ.toEmbedding`, and forms
     $G = U^* D = A^+ A B$ for arbitrary $B \in \mathrm{M}_{n \times p}(\mathbb{K})$.
2. **Scheme for $A A^+ B$ (`selfPinvPrep`, `selfPinvApply`, `compactSelfPinvMul`)**:
   - Preparation (`selfPinvPrep`) scales the strict subdiagonal columns of $L$ by the reciprocals
     of its diagonal pivots to form $L_{\mathrm{norm}} = L Q$, overwrites the indexed upper
     triangle `(ρ i, γ j)` (`i ≤ j`) with the lower triangle of
     $L_{\mathrm{norm}}^* L_{\mathrm{norm}}$, and computes its transposed upper-triangular
     $\mathcal{L}\mathcal{D}\mathcal{L}^*$ factorization via `upperHfsFactor ρ γ.toEmbedding`,
     preserving $L_{\mathrm{norm}}$ in the strict lower triangle `(st.rho k, γ q)` (`q < k`).
   - Application (`selfPinvApply`) computes $C = L_{\mathrm{norm}}^* P B$ in rows `ρ i` of $B$,
     solves $(L_{\mathrm{norm}}^* L_{\mathrm{norm}}) D = C$ in place via
     `upperHfsSolve ρ γ.toEmbedding ρ`, and forms $G = P^* L_{\mathrm{norm}} D = A A^+ B$ for
     arbitrary $B \in \mathrm{M}_{m \times p}(\mathbb{K})$.

## Main declarations

* `Papers.«arxiv-2511.12855».pinvSelfStep1`, `Papers.«arxiv-2511.12855».pinvSelfFactor`,
  `Papers.«arxiv-2511.12855».pinvSelfPrep`: reusable in-place preparation of $A$ for $A^+ A B$.
* `Papers.«arxiv-2511.12855».pinvSelfApplyStep1`, `Papers.«arxiv-2511.12855».pinvSelfApply`,
  `Papers.«arxiv-2511.12855».compactPinvSelfMul`: in-place application of $A^+ A$ to $B$.
* `Papers.«arxiv-2511.12855».pinvSelfApply_prep_eq_pinv_mul_self_mul`,
  `Papers.«arxiv-2511.12855».compactPinvSelfMul_eq_pinv_mul_self_mul`: reusability and exact
  identity `compactPinvSelfMul rowNorm A₀ B = A₀.pinv * A₀ * B`.
* `Papers.«arxiv-2511.12855».selfPinvStep1`, `Papers.«arxiv-2511.12855».selfPinvStep2`,
  `Papers.«arxiv-2511.12855».selfPinvFactor`, `Papers.«arxiv-2511.12855».selfPinvPrep`,
  `Papers.«arxiv-2511.12855».selfPinvNormalizedLower`: reusable in-place preparation of $A$ for
  $A A^+ B$.
* `Papers.«arxiv-2511.12855».selfPinvApplyStep1`, `Papers.«arxiv-2511.12855».selfPinvApply`,
  `Papers.«arxiv-2511.12855».compactSelfPinvMul`: in-place application of $A A^+$ to $B$.
* `Papers.«arxiv-2511.12855».selfPinvApply_prep_eq_self_mul_pinv_mul`,
  `Papers.«arxiv-2511.12855».compactSelfPinvMul_eq_self_mul_pinv_mul`: reusability and exact
  identity `compactSelfPinvMul rowNorm A₀ B = A₀ * A₀.pinv * B`.

## Source correspondence

* Section 1.2 (`compact.tex`, lines 263–304):
  - Step 1 (`(1.10)`): `pinvSelfStep1`, `pinvSelfStep1_apply_lower`,
    `pinvSelfStep1_luFactor_apply_lower`.
  - Step 2: `pinvSelfFactor`, `pinvSelfPrep`, `pinvSelfPrep_lower_mul_diag_mul_conjTranspose`.
  - Step 3, Algorithm $A^+ A B$ (`(1.12)`–`(1.16)`):
    `pinvSelfApplyStep1`, `pinvSelfApply`, `compactPinvSelfMul`,
    `compactPinvSelfMul_eq_pinv_mul_self_mul`.
* Section 1.3 (`compact.tex`, lines 306–398):
  - Step 1 (`(1.17)`–`(1.18)`): `selfPinvStep1`,
    `selfPinvNormalizedLower`, `selfPinvStep1_luFactor_apply_strictLower`.
  - Step 2 (`(1.19)`): `selfPinvStep2`, `selfPinvStep2_apply_upper`,
    `selfPinvStep2_luFactor_apply_upper`.
  - Step 3 (`(1.21)`–`(1.22)`): `selfPinvFactor`, `selfPinvPrep`,
    `selfPinvPrep_upperHfs_mul_diag_mul_conjTranspose`.
  - Step 4, Algorithm $A A^+ B$ (`(1.23)`–`(1.27)`):
    `selfPinvApplyStep1`, `selfPinvApply`, `compactSelfPinvMul`,
    `compactSelfPinvMul_eq_self_mul_pinv_mul`.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2511_12855

/-! ### 1. Sequential loop combinators for non-interfering in-place updates -/

section LoopCombinators

private theorem foldl_colwise_update {d p : ℕ} {α : Type*}
    (op : Fin p → Matrix (Fin d) (Fin p) α → Matrix (Fin d) (Fin p) α)
    (hop_other : ∀ q B s q', q' ≠ q → op q B s q' = B s q')
    (hop_congr : ∀ q B₁ B₂, (∀ s, B₁ s q = B₂ s q) → ∀ s, op q B₁ s q = op q B₂ s q)
    (B : Matrix (Fin d) (Fin p) α) (s : Fin d) (q : Fin p) :
    Fin.foldl p (fun acc q' ↦ op q' acc) B s q = op q B s q := by
  have h_inv : ∀ (t : ℕ) (ht : t ≤ p), ∃ F : Matrix (Fin d) (Fin p) α,
      Fin.foldl t (fun acc (q' : Fin t) ↦ op ⟨q'.val, q'.isLt.trans_le ht⟩ acc) B = F ∧
      ∀ s' q', F s' q' = if q'.val < t then op q' B s' q' else B s' q' := by
    intro t ht; induction t with
    | zero => exact ⟨B, rfl, fun _ _ ↦ by simp⟩
    | succ t ih =>
      obtain ⟨F, hF, ih_eq⟩ := ih (Nat.le_of_succ_le ht)
      let q_t : Fin p := ⟨t, ht⟩
      have hfold : Fin.foldl (t + 1) (fun acc (q' : Fin (t + 1)) ↦
          op ⟨q'.val, q'.isLt.trans_le ht⟩ acc) B = op q_t F := by
        rw [Fin.foldl_succ_last]; exact congrArg (op q_t) hF
      refine ⟨op q_t F, hfold, fun s' q' ↦ ?_⟩
      by_cases hq : q' = q_t
      · subst hq
        have hlt : q_t.val < t + 1 := by simp [q_t]
        have hnotlt : ¬ q_t.val < t := by simp [q_t]
        simp only [hlt, ite_true]
        exact hop_congr q_t F B (fun s'' ↦ by simpa only [hnotlt, ite_false] using ih_eq s'' q_t) s'
      · rw [hop_other q_t F s' q' hq, ih_eq s' q']
        have hne_val : q'.val ≠ t := fun hv ↦ hq (Fin.ext hv)
        split_ifs with h1 h2 h2 <;> first | rfl | omega
  obtain ⟨F, hF, heq⟩ := h_inv p le_rfl
  have hFp : Fin.foldl p (fun acc q' ↦ op q' acc) B = F := hF
  rw [hFp, heq s q]; simp [q.isLt]

private def forwardRowGtRun {d p r : ℕ} {α : Type*} (β : Fin r ↪ Fin d) (q : Fin p)
    (step : Fin r → α → (Fin d → α) → α) (t : ℕ) (ht : t ≤ r)
    (M : Matrix (Fin d) (Fin p) α) : Matrix (Fin d) (Fin p) α :=
  Fin.foldl t (fun acc (i : Fin t) ↦
    let i' : Fin r := ⟨i.val, i.isLt.trans_le ht⟩
    hfsUpdate acc (β i') q (step i' (acc (β i') q) fun s ↦ acc s q)) M

private theorem foldl_row_update_gt_spec {d p r : ℕ} {α : Type*} (β : Fin r ↪ Fin d) (q : Fin p)
    (step : Fin r → α → (Fin d → α) → α)
    (hstep : ∀ (i : Fin r) (v : α) (f₁ f₂ : Fin d → α),
      (∀ s : Fin d, (∀ k : Fin r, k ≤ i → s ≠ β k) → f₁ s = f₂ s) → step i v f₁ = step i v f₂)
    (B : Matrix (Fin d) (Fin p) α) :
    (∀ s q', (s ∉ Set.range β ∨ q' ≠ q) → forwardRowGtRun β q step r le_rfl B s q' = B s q') ∧
    (∀ B₂ : Matrix (Fin d) (Fin p) α, (∀ s, B s q = B₂ s q) →
      ∀ s, forwardRowGtRun β q step r le_rfl B s q = forwardRowGtRun β q step r le_rfl B₂ s q) ∧
    (∀ i : Fin r, forwardRowGtRun β q step r le_rfl B (β i) q =
      step i (B (β i) q) fun s ↦ B s q) := by
  have h_inv : ∀ (t : ℕ) (ht : t ≤ r),
      (∀ s q', ((¬ ∃ i : Fin r, i.val < t ∧ s = β i) ∨ q' ≠ q) →
        forwardRowGtRun β q step t ht B s q' = B s q') ∧
      (∀ B₂ : Matrix (Fin d) (Fin p) α, (∀ s, B s q = B₂ s q) →
        ∀ s, forwardRowGtRun β q step t ht B s q = forwardRowGtRun β q step t ht B₂ s q) ∧
      (∀ i : Fin r, i.val < t → forwardRowGtRun β q step t ht B (β i) q =
        step i (B (β i) q) fun s ↦ B s q) := by
    intro t ht; induction t with
    | zero => exact ⟨fun _ _ _ ↦ rfl, fun _ hB s ↦ hB s, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ t ih =>
      have ht' := Nat.le_of_succ_le ht
      obtain ⟨ih_frame, ih_congr, ih_eq⟩ := ih ht'
      let i_t : Fin r := ⟨t, ht⟩
      have hfold : ∀ M : Matrix (Fin d) (Fin p) α, forwardRowGtRun β q step (t + 1) ht M =
          hfsUpdate (forwardRowGtRun β q step t ht' M) (β i_t) q
            (step i_t (forwardRowGtRun β q step t ht' M (β i_t) q)
              fun s ↦ forwardRowGtRun β q step t ht' M s q) := by
        intro M; dsimp only [forwardRowGtRun]; rw [Fin.foldl_succ_last]; rfl
      refine ⟨fun s q' hne ↦ ?_, fun B₂ hB s ↦ ?_, fun i hi ↦ ?_⟩
      · rw [hfold B, hfsUpdate_of_ne _ _ (hne.imp_left fun hs hlast ↦
            hs ⟨i_t, Nat.lt_succ_self t, hlast⟩),
          ih_frame s q' (hne.imp_left fun hs ⟨i, hi, hs_eq⟩ ↦
            hs ⟨i, Nat.lt_succ_of_lt hi, hs_eq⟩)]
      · rw [hfold B, hfold B₂]; have hprev := ih_congr B₂ hB
        by_cases hs : s = β i_t
        · subst hs; rw [hfsUpdate_self, hfsUpdate_self, hprev (β i_t)]
          exact hstep i_t _ _ _ fun s' _ ↦ hprev s'
        · rw [hfsUpdate_of_row_ne _ _ _ _ hs, hfsUpdate_of_row_ne _ _ _ _ hs, hprev s]
      · rw [hfold B]; rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hval
        · rw [hfsUpdate_of_row_ne _ _ _ _ (β.injective.ne (Fin.ne_of_lt hlt)), ih_eq i hlt]
        · have hi_eq : i = i_t := Fin.ext hval
          subst hi_eq
          have hnot_mem : ¬ ∃ k : Fin r, k.val < t ∧ β i_t = β k := by
            rintro ⟨k, hk, hk_eq⟩; have hki : k = i_t := β.injective hk_eq.symm
            subst hki; exact Nat.lt_irrefl t hk
          rw [hfsUpdate_self, ih_frame (β i_t) q (Or.inl hnot_mem)]
          exact hstep i_t _ _ _ fun s' hs' ↦ ih_frame s' q (Or.inl fun ⟨k, hk, hs_eq⟩ ↦
            hs' k (Fin.le_of_lt hk) hs_eq)
  obtain ⟨hframe, hcongr, heq⟩ := h_inv r le_rfl
  exact ⟨fun s q' hne ↦ hframe s q' (hne.imp_left fun hs ⟨i, _, hs_eq⟩ ↦ hs ⟨i, hs_eq.symm⟩),
    hcongr, fun i ↦ heq i i.isLt⟩

private def innerSegUpdate {m n : ℕ} {α : Type*} (row : ℕ → Fin m) (col : ℕ → Fin n)
    (val : ℕ → Matrix (Fin m) (Fin n) α → α) (base len : ℕ)
    (M : Matrix (Fin m) (Fin n) α) : Matrix (Fin m) (Fin n) α :=
  Fin.foldl len (fun acc (t : Fin len) ↦
    let idx := base + t.val
    hfsUpdate acc (row idx) (col idx) (val idx acc)) M

private theorem innerSegUpdate_spec {m n : ℕ} {α : Type*} (row : ℕ → Fin m) (col : ℕ → Fin n)
    (val : ℕ → Matrix (Fin m) (Fin n) α → α) (base len : ℕ)
    (hinj : ∀ t₁ t₂ : ℕ, t₁ < len → t₂ < len →
      row (base + t₁) = row (base + t₂) → col (base + t₁) = col (base + t₂) → t₁ = t₂)
    (hval : ∀ (t : ℕ) (M₁ M₂ : Matrix (Fin m) (Fin n) α), t < len →
      (∀ s c, (∀ u : ℕ, u < t → ¬ (s = row (base + u) ∧ c = col (base + u))) →
        M₁ s c = M₂ s c) →
      val (base + t) M₁ = val (base + t) M₂)
    (M₀ : Matrix (Fin m) (Fin n) α) :
    (∀ s c, (∀ t : ℕ, t < len → ¬ (s = row (base + t) ∧ c = col (base + t))) →
      innerSegUpdate row col val base len M₀ s c = M₀ s c) ∧
    (∀ t : ℕ, t < len →
      innerSegUpdate row col val base len M₀ (row (base + t)) (col (base + t)) =
        val (base + t) M₀) := by
  have h_inv : ∀ (step : ℕ) (hstep : step ≤ len),
      (∀ s c, (∀ t : ℕ, t < step → ¬ (s = row (base + t) ∧ c = col (base + t))) →
        innerSegUpdate row col val base step M₀ s c = M₀ s c) ∧
      (∀ t : ℕ, t < step →
        innerSegUpdate row col val base step M₀ (row (base + t)) (col (base + t)) =
          val (base + t) M₀) := by
    intro step hstep; induction step with
    | zero => exact ⟨fun _ _ _ ↦ rfl, fun _ ht ↦ (Nat.not_lt_zero _ ht).elim⟩
    | succ step ih =>
      have hstep' : step ≤ len := Nat.le_of_succ_le hstep
      obtain ⟨ih_frame, ih_eq⟩ := ih hstep'
      have hfold : innerSegUpdate row col val base (step + 1) M₀ =
          hfsUpdate (innerSegUpdate row col val base step M₀)
            (row (base + step)) (col (base + step))
            (val (base + step) (innerSegUpdate row col val base step M₀)) := by
        dsimp only [innerSegUpdate]; rw [Fin.foldl_succ_last]; rfl
      refine ⟨fun s c hnot ↦ ?_, fun t ht ↦ ?_⟩
      · rw [hfold, hfsUpdate_of_ne]
        · exact ih_frame s c fun t ht ↦ hnot t (Nat.lt_succ_of_lt ht)
        · rw [← not_and_or]; exact hnot step (Nat.lt_succ_self step)
      · rw [hfold]; rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
        · rw [hfsUpdate_of_ne]
          · exact ih_eq t hlt
          · rw [← not_and_or]; rintro ⟨hrow, hcol⟩
            exact hlt.ne (hinj t step (hlt.trans_le hstep') hstep hrow hcol)
        · rw [hfsUpdate_self]
          exact hval t _ M₀ hstep fun s c hnot ↦ ih_frame s c hnot
  exact h_inv len le_rfl

end LoopCombinators

/-! ### 2. Section 1.2: Compact Scheme for $A^+ A B$ -/

section PinvSelfScheme

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Step 1 of preparation for $A^+ A B$ (`(1.10)`): overwrites the indexed lower
triangle `(ρ j, γ i)` (`i ≤ j`) of `A` in place with the lower triangular entries of $U U^*$
while leaving all other entries untouched. -/
def pinvSelfStep1 {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  Fin.foldl r (fun acc (i : Fin r) ↦
    Fin.foldl (r - i.val) (fun acc' (t : Fin (r - i.val)) ↦
      let j : Fin r := ⟨i.val + t.val, by omega⟩
      let diagOrUpper : 𝕜 :=
        if i < j then star (acc' (ρ i) (γ j)) else if j = i then 1 else 0
      let tail : 𝕜 := ∑ k ∈ Finset.Ioi (γ j), acc' (ρ j) k * star (acc' (ρ i) k)
      hfsUpdate acc' (ρ j) (γ i) (diagOrUpper + tail)) acc) A

/-- Definitional unfolding of `pinvSelfStep1`. -/
theorem pinvSelfStep1_def {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    pinvSelfStep1 ρ γ A = Fin.foldl r (fun acc (i : Fin r) ↦
      Fin.foldl (r - i.val) (fun acc' (t : Fin (r - i.val)) ↦
        let j : Fin r := ⟨i.val + t.val, by omega⟩
        let diagOrUpper : 𝕜 :=
          if i < j then star (acc' (ρ i) (γ j)) else if j = i then 1 else 0
        let tail : 𝕜 := ∑ k ∈ Finset.Ioi (γ j), acc' (ρ j) k * star (acc' (ρ i) k)
        hfsUpdate acc' (ρ j) (γ i) (diagOrUpper + tail)) acc) A := by rfl

/-- Step 2 of preparation for $A^+ A B$: applies `hfsFactor ρ γ.toEmbedding` to compute the
in-place $\mathcal{L}\mathcal{D}\mathcal{L}^*$ factorization of $U U^*$ in `(ρ j, γ i)`
(`i ≤ j`) after `pinvSelfStep1`. -/
def pinvSelfFactor {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  hfsFactor ρ γ.toEmbedding (pinvSelfStep1 ρ γ A)

/-- Definitional unfolding of `pinvSelfFactor`. -/
theorem pinvSelfFactor_def {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    pinvSelfFactor ρ γ A = hfsFactor ρ γ.toEmbedding (pinvSelfStep1 ρ γ A) := by rfl

/-- Reusable preparation phase for $A^+ A B$ starting from `A₀ : Matrix (Fin m) (Fin n) 𝕜` and
row norm `rowNorm`. -/
noncomputable def pinvSelfPrep {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  pinvSelfFactor (luRowEmb rowNorm A₀) (luColOrderEmb rowNorm A₀) (luFactor rowNorm A₀).mat

/-- Definitional unfolding of `pinvSelfPrep`. -/
theorem pinvSelfPrep_def {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) :
    pinvSelfPrep rowNorm A₀ =
      pinvSelfFactor (luRowEmb rowNorm A₀) (luColOrderEmb rowNorm A₀)
        (luFactor rowNorm A₀).mat := by rfl

/-- Equation `(1.12)` of Algorithm $A^+ A B$: computes $C = U B$ in place
inside rows `γ i` of `B`. -/
def pinvSelfApplyStep1 {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A_prep : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜) :
    Matrix (Fin n) (Fin p) 𝕜 :=
  Fin.foldl p (fun acc q ↦
    Fin.foldl r (fun acc' i ↦
      hfsUpdate acc' (γ i) q
        (acc' (γ i) q + ∑ j ∈ Finset.Ioi (γ i), A_prep (ρ i) j * acc' j q)) acc) B

/-- Definitional unfolding of `pinvSelfApplyStep1`. -/
theorem pinvSelfApplyStep1_def {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A_prep : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜) :
    pinvSelfApplyStep1 ρ γ A_prep B = Fin.foldl p (fun acc q ↦
      Fin.foldl r (fun acc' i ↦
        hfsUpdate acc' (γ i) q
          (acc' (γ i) q + ∑ j ∈ Finset.Ioi (γ i), A_prep (ρ i) j * acc' j q)) acc) B := by rfl

/-- Application phase (`Algorithm A^+AB`, equations `(1.12)`–`(1.16)`): given a prepared matrix
`A_prep` and arbitrary `B : Matrix (Fin n) (Fin p) 𝕜`, computes $U^* (U U^*)^{-1} U B$. -/
def pinvSelfApply {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A_prep : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜) :
    Matrix (Fin n) (Fin p) 𝕜 :=
  let B₁ := pinvSelfApplyStep1 ρ γ A_prep B
  let B₂ := hfsSolve ρ γ.toEmbedding γ.toEmbedding A_prep B₁
  Matrix.of fun i q ↦ ∑ k : Fin r,
    B₂ (γ k) q * (if i = γ k then 1 else if γ k < i then star (A_prep (ρ k) i) else 0)

/-- Definitional unfolding of `pinvSelfApply`. -/
theorem pinvSelfApply_def {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A_prep : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜) :
    pinvSelfApply ρ γ A_prep B =
      let B₁ := pinvSelfApplyStep1 ρ γ A_prep B
      let B₂ := hfsSolve ρ γ.toEmbedding γ.toEmbedding A_prep B₁
      Matrix.of fun i q ↦ ∑ k : Fin r,
        B₂ (γ k) q * (if i = γ k then 1 else if γ k < i then star (A_prep (ρ k) i) else 0) :=
  by rfl

/-- Full compact scheme for $A^+ A B$: factors `A₀`, prepares `A_prep = pinvSelfPrep rowNorm A₀`,
and applies `pinvSelfApply` to `B`. -/
noncomputable def compactPinvSelfMul {m n p : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜) :
    Matrix (Fin n) (Fin p) 𝕜 :=
  pinvSelfApply (luRowEmb rowNorm A₀) (luColOrderEmb rowNorm A₀) (pinvSelfPrep rowNorm A₀) B

/-- Definitional unfolding of `compactPinvSelfMul`. -/
theorem compactPinvSelfMul_def {m n p : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜) :
    compactPinvSelfMul rowNorm A₀ B =
      pinvSelfApply (luRowEmb rowNorm A₀) (luColOrderEmb rowNorm A₀)
        (pinvSelfPrep rowNorm A₀) B := by rfl

private theorem pinvSelfStep1_spec {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    (∀ s c, (¬ ∃ i j : Fin r, i ≤ j ∧ s = ρ j ∧ c = γ i) → pinvSelfStep1 ρ γ A s c = A s c) ∧
    (∀ i j : Fin r, i ≤ j → pinvSelfStep1 ρ γ A (ρ j) (γ i) =
      (if i < j then star (A (ρ i) (γ j)) else if j = i then 1 else 0) +
        ∑ k ∈ Finset.Ioi (γ j), A (ρ j) k * star (A (ρ i) k)) := by
  have h_inv : ∀ (t : ℕ) (ht : t ≤ r),
      ∃ F : Matrix (Fin m) (Fin n) 𝕜,
        Fin.foldl t (fun acc (i : Fin t) ↦
          let i' : Fin r := ⟨i.val, i.isLt.trans_le ht⟩
          Fin.foldl (r - i'.val) (fun acc' (u : Fin (r - i'.val)) ↦
            let j : Fin r := ⟨i'.val + u.val, by omega⟩
            let diagOrUpper : 𝕜 :=
              if i' < j then star (acc' (ρ i') (γ j)) else if j = i' then 1 else 0
            let tail : 𝕜 := ∑ k ∈ Finset.Ioi (γ j), acc' (ρ j) k * star (acc' (ρ i') k)
            hfsUpdate acc' (ρ j) (γ i') (diagOrUpper + tail)) acc) A = F ∧
        (∀ s c, (¬ ∃ i j : Fin r, i.val < t ∧ i ≤ j ∧ s = ρ j ∧ c = γ i) → F s c = A s c) ∧
        (∀ i j : Fin r, i.val < t → i ≤ j → F (ρ j) (γ i) =
          (if i < j then star (A (ρ i) (γ j)) else if j = i then 1 else 0) +
            ∑ k ∈ Finset.Ioi (γ j), A (ρ j) k * star (A (ρ i) k)) := by
    intro t ht; induction t with
    | zero =>
      exact ⟨A, rfl, fun _ _ _ ↦ rfl, fun _ _ hi _ ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ t ih =>
      obtain ⟨F, hF, ih_frame, ih_eq⟩ := ih (Nat.le_of_succ_le ht)
      let i_t : Fin r := ⟨t, ht⟩
      let row : ℕ → Fin m := fun idx ↦ if h : idx < r then ρ ⟨idx, h⟩ else ρ i_t
      let col : ℕ → Fin n := fun _ ↦ γ i_t
      let val : ℕ → Matrix (Fin m) (Fin n) 𝕜 → 𝕜 := fun idx M ↦
        if h : idx < r then
          let j : Fin r := ⟨idx, h⟩
          (if i_t < j then star (M (ρ i_t) (γ j)) else if j = i_t then 1 else 0) +
            ∑ k ∈ Finset.Ioi (γ j), M (ρ j) k * star (M (ρ i_t) k)
        else 0
      have hseg := innerSegUpdate_spec row col val i_t.val (r - i_t.val)
        (fun u₁ u₂ hu₁ hu₂ hrow _ ↦ by
          have h1 : i_t.val + u₁ < r := by omega
          have h2 : i_t.val + u₂ < r := by omega
          dsimp only [row] at hrow; simp only [h1, h2, ↓reduceDIte] at hrow
          have heq := congrArg Fin.val (ρ.injective hrow); dsimp at heq; omega)
        (fun u M₁ M₂ hu hM ↦ by
          have h1 : i_t.val + u < r := by omega
          dsimp only [val]; simp only [h1, ↓reduceDIte]
          let j : Fin r := ⟨i_t.val + u, h1⟩
          have h_not_col : ∀ (a : Fin r) {c : Fin n}, c ≠ γ i_t → M₁ (ρ a) c = M₂ (ρ a) c := by
            intro a c hc; apply hM; intro u' _ ⟨_, hcol⟩; exact hc hcol
          have h_tail : ∀ a : Fin r,
              ∑ k ∈ Finset.Ioi (γ j), M₁ (ρ a) k * star (M₁ (ρ i_t) k) =
                ∑ k ∈ Finset.Ioi (γ j), M₂ (ρ a) k * star (M₂ (ρ i_t) k) := by
            intro a; refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_gt : γ i_t < k := lt_of_le_of_lt
              (γ.monotone (show i_t ≤ j by simp [Fin.le_def, j])) (Finset.mem_Ioi.mp hk)
            rw [h_not_col a hk_gt.ne', h_not_col i_t hk_gt.ne']
          by_cases hlt : i_t < j
          · split_ifs with h1
            · rw [h_not_col i_t (γ.injective.ne hlt.ne'), h_tail j]
            · exact absurd hlt h1
          · split_ifs with h1
            · exact absurd h1 hlt
            · rw [h_tail j]
            · rw [h_tail j]) F
      have hfold : Fin.foldl (t + 1) (fun acc (i : Fin (t + 1)) ↦
          let i' : Fin r := ⟨i.val, i.isLt.trans_le ht⟩
          Fin.foldl (r - i'.val) (fun acc' (u : Fin (r - i'.val)) ↦
            let j : Fin r := ⟨i'.val + u.val, by omega⟩
            let diagOrUpper : 𝕜 :=
              if i' < j then star (acc' (ρ i') (γ j)) else if j = i' then 1 else 0
            let tail : 𝕜 := ∑ k ∈ Finset.Ioi (γ j), acc' (ρ j) k * star (acc' (ρ i') k)
            hfsUpdate acc' (ρ j) (γ i') (diagOrUpper + tail)) acc) A =
          innerSegUpdate row col val i_t.val (r - i_t.val) F := by
        rw [Fin.foldl_succ_last]; refine (congrArg _ hF).trans ?_
        simp only [Fin.val_last, show (⟨t, ht⟩ : Fin r) = i_t from rfl, show i_t.val = t from rfl]
        dsimp only [innerSegUpdate]; congr 1; funext acc' u
        dsimp only [row, col, val]; simp only [show t + u.val < r by omega, ↓reduceDIte]
      have hF_not_lt : ∀ (a : Fin r) {c : Fin n},
          (∀ i' : Fin r, i'.val < t → c ≠ γ i') → F (ρ a) c = A (ρ a) c := by
        intro a c hc; exact ih_frame (ρ a) c fun ⟨i', _, hi', _, _, hcol⟩ ↦ hc i' hi' hcol
      refine ⟨innerSegUpdate row col val i_t.val (r - i_t.val) F, hfold, fun s c hnot ↦ ?_,
        fun i j hi hij ↦ ?_⟩
      · have hnot_seg : ∀ u < r - i_t.val,
            ¬ (s = row (i_t.val + u) ∧ c = col (i_t.val + u)) := by
          intro u hu ⟨hrow, hcol⟩
          have h1 : i_t.val + u < r := by omega
          dsimp only [row, col] at hrow hcol; simp only [h1, ↓reduceDIte] at hrow
          exact hnot ⟨i_t, ⟨i_t.val + u, h1⟩, Nat.lt_succ_self t,
            by simp [Fin.le_def, i_t], hrow, hcol⟩
        rw [hseg.1 s c hnot_seg, ih_frame s c fun ⟨i, j, hi, hij, hrow, hcol⟩ ↦
          hnot ⟨i, j, Nat.lt_succ_of_lt hi, hij, hrow, hcol⟩]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hval_eq
        · have hnot_seg : ∀ u < r - i_t.val,
              ¬ (ρ j = row (i_t.val + u) ∧ γ i = col (i_t.val + u)) := by
            intro u _ ⟨_, hcol⟩; dsimp only [col] at hcol
            have hi_eq : i = i_t := γ.injective hcol
            subst hi_eq; exact Nat.lt_irrefl t hlt
          rw [hseg.1 (ρ j) (γ i) hnot_seg, ih_eq i j hlt hij]
        · have hi_eq : i = i_t := Fin.ext hval_eq
          subst hi_eq
          have h1 : i_t.val + (j.val - i_t.val) < r := by
            have := j.isLt; have := Fin.le_def.mp hij; omega
          have hj_eq : ⟨i_t.val + (j.val - i_t.val), h1⟩ = j := by
            ext; dsimp; have := Fin.le_def.mp hij; omega
          have hrow_eq : ρ j = row (i_t.val + (j.val - i_t.val)) := by
            dsimp only [row]; simp only [h1, ↓reduceDIte, hj_eq]
          have hcol_eq : γ i_t = col (i_t.val + (j.val - i_t.val)) := rfl
          rw [hrow_eq, hcol_eq,
            hseg.2 (j.val - i_t.val) (by have := j.isLt; simp only [i_t]; omega)]
          dsimp only [val]; simp only [h1, ↓reduceDIte, hj_eq]
          have h_clean : ∀ a : Fin r, ∀ {c : Fin n}, γ i_t ≤ c → F (ρ a) c = A (ρ a) c := by
            intro a c hc; apply hF_not_lt; intro i' hi' hcol
            have hlt' : γ i' < γ i_t := γ.strictMono hi'
            exact (lt_of_lt_of_le hlt' hc).ne hcol.symm
          have h_tail :
              ∑ k ∈ Finset.Ioi (γ j), F (row (i_t.val + (j.val - i_t.val))) k *
                star (F (ρ i_t) k) =
              ∑ k ∈ Finset.Ioi (γ j), A (row (i_t.val + (j.val - i_t.val))) k *
                star (A (ρ i_t) k) := by
            rw [← hrow_eq]; refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hk_le : γ i_t ≤ k := le_trans (γ.monotone hij) (le_of_lt (Finset.mem_Ioi.mp hk))
            rw [h_clean _ hk_le, h_clean _ hk_le]
          rw [← hrow_eq] at h_tail ⊢
          split_ifs with hlt_j
          · rw [h_clean i_t (le_of_lt (γ.strictMono hlt_j)), h_tail]
          · rw [h_tail]
          · rw [h_tail]
  obtain ⟨F, hF, hframe, heq⟩ := h_inv r le_rfl
  rw [show pinvSelfStep1 ρ γ A = F from hF]
  exact ⟨fun s c hnot ↦ hframe s c fun ⟨i, j, _, hij, hs, hc⟩ ↦ hnot ⟨i, j, hij, hs, hc⟩,
    fun i j hij ↦ heq i j i.isLt hij⟩

/-- **Frame preservation for `pinvSelfStep1`**: every entry outside the indexed lower triangle
`{(ρ j, γ i) | i ≤ j}` is completely untouched. -/
theorem pinvSelfStep1_apply_of_not_mem_lower {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) {s : Fin m} {c : Fin n}
    (h : ¬ ∃ i j : Fin r, i ≤ j ∧ s = ρ j ∧ c = γ i) : pinvSelfStep1 ρ γ A s c = A s c :=
  (pinvSelfStep1_spec ρ γ A).1 s c h

/-- Entries `(ρ a, c)` with `γ a < c` (where $U$ is stored) are untouched by `pinvSelfStep1`. -/
theorem pinvSelfStep1_apply_of_col_gt {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) (a : Fin r) {c : Fin n} (hc : γ a < c) :
    pinvSelfStep1 ρ γ A (ρ a) c = A (ρ a) c :=
  pinvSelfStep1_apply_of_not_mem_lower ρ γ A fun ⟨_, _, hij, hrow, hcol⟩ ↦
    not_le_of_gt hc (hcol ▸ ρ.injective hrow ▸ γ.monotone hij)

/-- Closed-form entry formula (`(1.10)`) on the indexed lower triangle `(ρ j, γ i)`
(`i ≤ j`) after `pinvSelfStep1`. -/
theorem pinvSelfStep1_apply_lower {m n r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A : Matrix (Fin m) (Fin n) 𝕜) {i j : Fin r} (hij : i ≤ j) :
    pinvSelfStep1 ρ γ A (ρ j) (γ i) =
      (if i < j then star (A (ρ i) (γ j)) else if j = i then 1 else 0) +
        ∑ k ∈ Finset.Ioi (γ j), A (ρ j) k * star (A (ρ i) k) :=
  (pinvSelfStep1_spec ρ γ A).2 i j hij

/-- After `pinvSelfStep1`, the indexed lower triangle `(ρ j, γ i)` (`i ≤ j`) of
`(luFactor rowNorm A₀).mat` stores the lower triangular part `(U * Uᴴ) j i` of $U U^*$. -/
theorem pinvSelfStep1_luFactor_apply_lower {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    {i j : Fin (luFactor rowNorm A₀).rankCount} (hij : i ≤ j) :
    pinvSelfStep1 (luRowEmb rowNorm A₀) (luColOrderEmb rowNorm A₀)
      (luFactor rowNorm A₀).mat (luRowEmb rowNorm A₀ j) (luColOrderEmb rowNorm A₀ i) =
      (luUpper rowNorm A₀ * (luUpper rowNorm A₀)ᴴ) j i := by
  let γ := luColOrderEmb rowNorm A₀
  let st := luFactor rowNorm A₀
  let ρ := luRowEmb rowNorm A₀
  rw [pinvSelfStep1_apply_lower _ _ _ hij, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply]
  have hsum_ge : ∑ k : Fin n, luUpper rowNorm A₀ j k * star ((luUpper rowNorm A₀) i k) =
      ∑ k ∈ Finset.Ici (γ j), luUpper rowNorm A₀ j k * star ((luUpper rowNorm A₀) i k) := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    rw [Finset.mem_Ici, not_le] at hk
    have hlt : k < luColOrderEmb rowNorm A₀ j := hk
    simp [luUpper_apply, hlt.ne, not_lt_of_gt hlt]
  have hIci : (Finset.Ici (γ j) : Finset (Fin n)) = insert (γ j) (Finset.Ioi (γ j)) := by
    ext k; simp [le_iff_lt_or_eq]
  rw [hsum_ge, hIci, Finset.sum_insert (by simp [Finset.mem_Ioi])]
  have hdiag_term : luUpper rowNorm A₀ j (γ j) * star ((luUpper rowNorm A₀) i (γ j)) =
      if i < j then star (st.mat (ρ i) (γ j)) else if j = i then 1 else 0 := by
    dsimp only [γ, st, ρ]
    simp only [luUpper_apply, ↓reduceIte, one_mul]
    rcases hij.eq_or_lt with rfl | hlt
    · simp
    · have hne : luColOrderEmb rowNorm A₀ j ≠ luColOrderEmb rowNorm A₀ i :=
        (luColOrderEmb rowNorm A₀).injective.ne hlt.ne'
      have hgt : luColOrderEmb rowNorm A₀ i < luColOrderEmb rowNorm A₀ j :=
        (luColOrderEmb rowNorm A₀).strictMono hlt
      simp [hlt, hne, hgt]
  have htail : ∑ k ∈ Finset.Ioi (γ j),
      luUpper rowNorm A₀ j k * star ((luUpper rowNorm A₀) i k) =
      ∑ k ∈ Finset.Ioi (γ j), st.mat (ρ j) k * star (st.mat (ρ i) k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_j : luColOrderEmb rowNorm A₀ j < k := Finset.mem_Ioi.mp hk
    have hk_i : luColOrderEmb rowNorm A₀ i < k :=
      lt_of_le_of_lt ((luColOrderEmb rowNorm A₀).monotone hij) hk_j
    dsimp only [st, ρ]
    simp [luUpper_apply, hk_j.ne', hk_j, hk_i.ne', hk_i]
  rw [hdiag_term, htail]

/-- `pinvSelfPrep` preserves all super-pivot entries `(ρ a, c)` (`γ a < c`) storing $U$. -/
theorem pinvSelfPrep_apply_of_col_gt {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) (a : Fin (luFactor rowNorm A₀).rankCount)
    {c : Fin n} (hc : luColOrderEmb rowNorm A₀ a < c) :
    pinvSelfPrep rowNorm A₀ (luRowEmb rowNorm A₀ a) c =
      (luFactor rowNorm A₀).mat (luRowEmb rowNorm A₀ a) c := by
  rw [pinvSelfPrep_def, pinvSelfFactor_def,
    hfsFactor_apply_of_col_gt _ (luColOrderEmb rowNorm A₀).strictMono _ a hc,
    pinvSelfStep1_apply_of_col_gt _ _ _ a hc]

/-- Exact $\mathcal{L}\mathcal{D}\mathcal{L}^*$ factorization of $U U^*$ produced by
`pinvSelfPrep`. -/
theorem pinvSelfPrep_lower_mul_diag_mul_conjTranspose {m n : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜) :
    let ρ := luRowEmb rowNorm A₀
    let γ := (luColOrderEmb rowNorm A₀).toEmbedding
    let A_prep := pinvSelfPrep rowNorm A₀
    let U := luUpper rowNorm A₀
    hfsLower ρ γ A_prep * hfsDiag ρ γ A_prep * (hfsLower ρ γ A_prep)ᴴ = U * Uᴴ :=
  hfsLower_mul_hfsDiag_mul_conjTranspose _ _ (posDef_luUpper_mul_conjTranspose_self rowNorm A₀)
    fun _ _ hij ↦ pinvSelfStep1_luFactor_apply_lower rowNorm A₀ hij

private theorem pinvSelfApplyStep1_col_spec {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A_prep : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜) (q : Fin p) :
    (∀ s : Fin n, s ∉ Set.range γ → pinvSelfApplyStep1 ρ γ A_prep B s q = B s q) ∧
    (∀ i : Fin r, pinvSelfApplyStep1 ρ γ A_prep B (γ i) q =
      B (γ i) q + ∑ j ∈ Finset.Ioi (γ i), A_prep (ρ i) j * B j q) := by
  have hstep : ∀ (i' : Fin r) (v : 𝕜) (f₁ f₂ : Fin n → 𝕜),
      (∀ s : Fin n, (∀ k : Fin r, k ≤ i' → s ≠ γ k) → f₁ s = f₂ s) →
      v + ∑ j ∈ Finset.Ioi (γ i'), A_prep (ρ i') j * f₁ j =
        v + ∑ j ∈ Finset.Ioi (γ i'), A_prep (ρ i') j * f₂ j := by
    intro i' v f₁ f₂ hf; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hf j fun k hk ↦ (lt_of_le_of_lt (γ.monotone hk) (Finset.mem_Ioi.mp hj)).ne']
  have hcol : ∀ s : Fin n, pinvSelfApplyStep1 ρ γ A_prep B s q =
      forwardRowGtRun γ.toEmbedding q
        (fun i' v f ↦ v + ∑ j ∈ Finset.Ioi (γ i'), A_prep (ρ i') j * f j) r le_rfl B s q := by
    intro s; rw [pinvSelfApplyStep1_def]
    exact foldl_colwise_update _
      (fun q' M s' _ hne ↦
        (foldl_row_update_gt_spec γ.toEmbedding q' _ hstep M).1 s' _ (Or.inr hne))
      (fun q' M₁ _ hM s' ↦
        (foldl_row_update_gt_spec γ.toEmbedding q' _ hstep M₁).2.1 _ hM s') B s q
  exact ⟨fun s hs ↦
      (hcol s).trans ((foldl_row_update_gt_spec γ.toEmbedding q _ hstep B).1 s q (Or.inl hs)),
    fun i ↦ (hcol (γ i)).trans ((foldl_row_update_gt_spec γ.toEmbedding q _ hstep B).2.2 i)⟩

/-- Rows outside `Set.range γ` are untouched by `pinvSelfApplyStep1` (`(1.12)`). -/
theorem pinvSelfApplyStep1_apply_of_not_mem_range {m n p r : ℕ} (ρ : Fin r ↪ Fin m)
    (γ : Fin r ↪o Fin n) (A_prep : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜)
    {s : Fin n} (hs : s ∉ Set.range γ) (q : Fin p) :
    pinvSelfApplyStep1 ρ γ A_prep B s q = B s q :=
  (pinvSelfApplyStep1_col_spec ρ γ A_prep B q).1 s hs

/-- Entrywise evaluation of `pinvSelfApplyStep1` (`(1.12)`) at pivot row `γ i`. -/
theorem pinvSelfApplyStep1_apply_gamma {m n p r : ℕ} (ρ : Fin r ↪ Fin m) (γ : Fin r ↪o Fin n)
    (A_prep : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜)
    (i : Fin r) (q : Fin p) :
    pinvSelfApplyStep1 ρ γ A_prep B (γ i) q =
      B (γ i) q + ∑ j ∈ Finset.Ioi (γ i), A_prep (ρ i) j * B j q :=
  (pinvSelfApplyStep1_col_spec ρ γ A_prep B q).2 i

/-- After `pinvSelfApplyStep1` on `pinvSelfPrep rowNorm A₀`, row `γ i` stores `(U * B) i q`. -/
theorem pinvSelfApplyStep1_prep_apply_gamma {m n p : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin n) (Fin p) 𝕜)
    (i : Fin (luFactor rowNorm A₀).rankCount) (q : Fin p) :
    pinvSelfApplyStep1 (luRowEmb rowNorm A₀) (luColOrderEmb rowNorm A₀)
      (pinvSelfPrep rowNorm A₀) B (luColOrderEmb rowNorm A₀ i) q =
      (luUpper rowNorm A₀ * B) i q := by
  let γ := luColOrderEmb rowNorm A₀
  rw [pinvSelfApplyStep1_apply_gamma, Matrix.mul_apply]
  have hsum : ∑ j : Fin n, luUpper rowNorm A₀ i j * B j q =
      ∑ j ∈ Finset.Ici (γ i), luUpper rowNorm A₀ i j * B j q := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
    rw [Finset.mem_Ici, not_le] at hj
    have hlt : j < luColOrderEmb rowNorm A₀ i := hj
    simp [luUpper_apply, hlt.ne, not_lt_of_gt hlt]
  have hIci : (Finset.Ici (γ i) : Finset (Fin n)) = insert (γ i) (Finset.Ioi (γ i)) := by
    ext k; simp [le_iff_lt_or_eq]
  rw [hsum, hIci, Finset.sum_insert (by simp [Finset.mem_Ioi])]
  have hdiag_term : luUpper rowNorm A₀ i (γ i) * B (γ i) q = B (γ i) q := by
    dsimp only [γ]; simp [luUpper_apply]
  rw [hdiag_term]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_gt : luColOrderEmb rowNorm A₀ i < j := Finset.mem_Ioi.mp hj
  rw [pinvSelfPrep_apply_of_col_gt rowNorm A₀ i hj_gt]
  simp [luUpper_apply, hj_gt.ne', hj_gt]

/-- **Reusability and exactness theorem for `pinvSelfApply`**: once
`A_prep = pinvSelfPrep rowNorm A₀` has been computed, applying `pinvSelfApply` to any
`B : Matrix (Fin n) (Fin p) 𝕜` computes `A₀.pinv * A₀ * B`. -/
theorem pinvSelfApply_prep_eq_pinv_mul_self_mul {m n p : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin n) (Fin p) 𝕜) :
    pinvSelfApply (luRowEmb rowNorm A₀) (luColOrderEmb rowNorm A₀)
      (pinvSelfPrep rowNorm A₀) B = A₀.pinv * A₀ * B := by
  let ρ := luRowEmb rowNorm A₀
  let γ := luColOrderEmb rowNorm A₀
  let A_prep := pinvSelfPrep rowNorm A₀
  let U := luUpper rowNorm A₀
  let B₁ := pinvSelfApplyStep1 ρ γ A_prep B
  let B₂ := hfsSolve ρ γ.toEmbedding γ.toEmbedding A_prep B₁
  have hB₁ : Matrix.of (fun k q ↦ B₁ (γ k) q) = U * B := by
    ext k q; exact pinvSelfApplyStep1_prep_apply_gamma rowNorm A₀ B k q
  have hB₂ : Matrix.of (fun k q ↦ B₂ (γ k) q) = (U * Uᴴ)⁻¹ * (U * B) := by
    rw [← hB₁]
    exact hfsSolve_hfsFactor_eq_inv_mul ρ γ.toEmbedding γ.toEmbedding
      (posDef_luUpper_mul_conjTranspose_self rowNorm A₀)
      (fun _ _ hij ↦ pinvSelfStep1_luFactor_apply_lower rowNorm A₀ hij) B₁
  have hG : pinvSelfApply ρ γ A_prep B = Uᴴ * Matrix.of (fun k q ↦ B₂ (γ k) q) := by
    ext i q; rw [pinvSelfApply_def, Matrix.mul_apply]; simp only [Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [U]; rw [Matrix.conjTranspose_apply, mul_comm]
    congr 1; simp only [luUpper_apply]
    split_ifs with h1 h2
    · simp
    · dsimp only [A_prep, ρ]; rw [pinvSelfPrep_apply_of_col_gt rowNorm A₀ k h2]
    · simp
  rw [hG, hB₂, luFactor_pinv_mul_self_eq rowNorm A₀, Matrix.mul_assoc, Matrix.mul_assoc]

/-- **Main correctness theorem for Section 1.2 (`Algorithm A^+AB`)**: for any
`A₀ : Matrix (Fin m) (Fin n) 𝕜` and `B : Matrix (Fin n) (Fin p) 𝕜`,
`compactPinvSelfMul rowNorm A₀ B = A₀.pinv * A₀ * B`. -/
theorem compactPinvSelfMul_eq_pinv_mul_self_mul {m n p : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin n) (Fin p) 𝕜) :
    compactPinvSelfMul rowNorm A₀ B = A₀.pinv * A₀ * B :=
  pinvSelfApply_prep_eq_pinv_mul_self_mul rowNorm A₀ B

end PinvSelfScheme

/-! ### 3. Section 1.3: Compact Scheme for $A A^+ B$ -/

section SelfPinvScheme

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Step 1 of preparation for $A A^+ B$ (`(1.18)`): divides strict subdiagonal
entries `A (ρ_perm k) (γ i)` (`i < k`) in place by the diagonal pivot `A (ρ i) (γ i)`. -/
def selfPinvStep1 {m n r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans ρ_perm.toEmbedding
  Fin.foldl r (fun acc (i : Fin r) ↦
    Fin.foldl (m - (i.val + 1)) (fun acc' (t : Fin (m - (i.val + 1))) ↦
      let k : Fin m := ⟨i.val + 1 + t.val, by omega⟩
      hfsUpdate acc' (ρ_perm k) (γ i) (acc' (ρ_perm k) (γ i) / acc' (ρ i) (γ i))) acc) A

/-- Definitional unfolding of `selfPinvStep1`. -/
theorem selfPinvStep1_def {m n r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) :
    selfPinvStep1 ρ_perm hrm γ A =
      let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans ρ_perm.toEmbedding
      Fin.foldl r (fun acc (i : Fin r) ↦
        Fin.foldl (m - (i.val + 1)) (fun acc' (t : Fin (m - (i.val + 1))) ↦
          let k : Fin m := ⟨i.val + 1 + t.val, by omega⟩
          hfsUpdate acc' (ρ_perm k) (γ i) (acc' (ρ_perm k) (γ i) / acc' (ρ i) (γ i))) acc) A :=
  by rfl

/-- Diagonal pivot-reciprocal scaling matrix $Q = \mathrm{diag}(1 / A_{\rho_i, \gamma_i})$
(`compact.tex`, line 308). -/
noncomputable def selfPinvScaleDiag {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) :
    Matrix (Fin (luFactor rowNorm A₀).rankCount) (Fin (luFactor rowNorm A₀).rankCount) 𝕜 :=
  Matrix.diagonal fun i ↦
    ((luFactor rowNorm A₀).mat (luRowEmb rowNorm A₀ i) (luColOrderEmb rowNorm A₀ i))⁻¹

/-- Column-normalized lower-trapezoidal factor $L_{\mathrm{norm}} = L Q$ with unit diagonal
pivots (`compact.tex`, line 308). -/
noncomputable def selfPinvNormalizedLower {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) :
    Matrix (Fin m) (Fin (luFactor rowNorm A₀).rankCount) 𝕜 :=
  luLower rowNorm A₀ * selfPinvScaleDiag rowNorm A₀

/-- The pivot-reciprocal scaling matrix `selfPinvScaleDiag rowNorm A₀` is invertible (`IsUnit`). -/
theorem isUnit_selfPinvScaleDiag {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) :
    IsUnit (selfPinvScaleDiag rowNorm A₀) := by
  refine ⟨⟨selfPinvScaleDiag rowNorm A₀,
    Matrix.diagonal (fun i ↦
      (luFactor rowNorm A₀).mat (luRowEmb rowNorm A₀ i) (luColOrderEmb rowNorm A₀ i)), ?_, ?_⟩, rfl⟩
  · ext i j; by_cases hij : i = j
    · subst hij
      rw [selfPinvScaleDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        inv_mul_cancel₀ (luFactor_pivot_ne_zero rowNorm A₀ i), Matrix.one_apply_eq]
    · simp [selfPinvScaleDiag, hij]
  · ext i j; by_cases hij : i = j
    · subst hij
      rw [selfPinvScaleDiag, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
        mul_inv_cancel₀ (luFactor_pivot_ne_zero rowNorm A₀ i), Matrix.one_apply_eq]
    · simp [selfPinvScaleDiag, hij]

/-- Entrywise characterization of the normalized lower-trapezoidal matrix
`selfPinvNormalizedLower rowNorm A₀`. -/
@[simp, grind =]
theorem selfPinvNormalizedLower_apply {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) (k : Fin m)
    (i : Fin (luFactor rowNorm A₀).rankCount) :
    selfPinvNormalizedLower rowNorm A₀ k i =
      if i.val < k.val then
        (luFactor rowNorm A₀).mat ((luFactor rowNorm A₀).rho k) (luColOrderEmb rowNorm A₀ i) /
          (luFactor rowNorm A₀).mat (luRowEmb rowNorm A₀ i) (luColOrderEmb rowNorm A₀ i)
      else if k.val = i.val then 1 else 0 := by
  rw [selfPinvNormalizedLower, selfPinvScaleDiag, Matrix.mul_diagonal, luLower_apply]
  rcases lt_trichotomy i.val k.val with hlt | heq | hgt
  · have hle : i.val ≤ k.val := Nat.le_of_lt hlt
    simp [hlt, hle, div_eq_mul_inv]
  · have hk_eq : k = Fin.castLE (luFactor_rankCount_le_rows rowNorm A₀) i := Fin.ext heq.symm
    subst hk_eq
    simp only [Fin.val_castLE, le_refl, lt_irrefl, ↓reduceIte]
    rw [← luRowEmb_apply]; exact mul_inv_cancel₀ (luFactor_pivot_ne_zero rowNorm A₀ i)
  · have hnle : ¬ i.val ≤ k.val := Nat.not_le_of_gt hgt
    have hnlt : ¬ i.val < k.val := Nat.not_lt_of_gt hgt
    have hne : k.val ≠ i.val := Nat.ne_of_lt hgt
    simp [hnle, hnlt, hne]

/-- Step 2 of preparation for $A A^+ B$ (`(1.19)`): overwrites the indexed upper
triangle `(ρ i, γ j)` (`i ≤ j`) in place with the lower triangular part of
$L_{\mathrm{norm}}^* L_{\mathrm{norm}}$ while preserving strict lower-triangle entries
`(ρ_perm k, γ q)` (`q < k`). -/
def selfPinvStep2 {m n r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans ρ_perm.toEmbedding
  let entry' : Matrix (Fin m) (Fin n) 𝕜 → Fin m → Fin r → 𝕜 := fun M k q ↦
    if q.val < k.val then M (ρ_perm k) (γ q) else if k.val = q.val then 1 else 0
  Fin.foldl r (fun acc (i : Fin r) ↦
    Fin.foldl (r - i.val) (fun acc' (t : Fin (r - i.val)) ↦
      let j : Fin r := ⟨i.val + t.val, by omega⟩
      let val : 𝕜 := ∑ k ∈ Finset.Ici (Fin.castLE hrm j),
        entry' acc' k i * star (entry' acc' k j)
      hfsUpdate acc' (ρ i) (γ j) val) acc) A

/-- Definitional unfolding of `selfPinvStep2`. -/
theorem selfPinvStep2_def {m n r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) :
    selfPinvStep2 ρ_perm hrm γ A =
      let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans ρ_perm.toEmbedding
      let entry' : Matrix (Fin m) (Fin n) 𝕜 → Fin m → Fin r → 𝕜 := fun M k q ↦
        if q.val < k.val then M (ρ_perm k) (γ q) else if k.val = q.val then 1 else 0
      Fin.foldl r (fun acc (i : Fin r) ↦
        Fin.foldl (r - i.val) (fun acc' (t : Fin (r - i.val)) ↦
          let j : Fin r := ⟨i.val + t.val, by omega⟩
          let val : 𝕜 := ∑ k ∈ Finset.Ici (Fin.castLE hrm j),
            entry' acc' k i * star (entry' acc' k j)
          hfsUpdate acc' (ρ i) (γ j) val) acc) A := by rfl

/-- Step 3 of preparation for $A A^+ B$ (`(1.21)`–`(1.22)`): applies
`upperHfsFactor` to compute the transposed upper-triangular $\mathcal{L}\mathcal{D}\mathcal{L}^*$
factorization of $L_{\mathrm{norm}}^* L_{\mathrm{norm}}$ in `(ρ i, γ j)` (`i ≤ j`) while preserving
$L_{\mathrm{norm}}$ in `(ρ_perm k, γ q)` (`q < k`). -/
def selfPinvFactor {m n r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans ρ_perm.toEmbedding
  upperHfsFactor ρ γ.toEmbedding (selfPinvStep2 ρ_perm hrm γ (selfPinvStep1 ρ_perm hrm γ A))

/-- Definitional unfolding of `selfPinvFactor`. -/
theorem selfPinvFactor_def {m n r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) :
    selfPinvFactor ρ_perm hrm γ A =
      let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans ρ_perm.toEmbedding
      upperHfsFactor ρ γ.toEmbedding
        (selfPinvStep2 ρ_perm hrm γ (selfPinvStep1 ρ_perm hrm γ A)) := by rfl

/-- Reusable preparation phase for $A A^+ B$ starting from `A₀ : Matrix (Fin m) (Fin n) 𝕜` and
row norm `rowNorm`. -/
noncomputable def selfPinvPrep {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) : Matrix (Fin m) (Fin n) 𝕜 :=
  let st := luFactor rowNorm A₀
  selfPinvFactor st.rho (luFactor_rankCount_le_rows rowNorm A₀)
    (luColOrderEmb rowNorm A₀) st.mat

/-- Definitional unfolding of `selfPinvPrep`. -/
theorem selfPinvPrep_def {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) :
    selfPinvPrep rowNorm A₀ =
      let st := luFactor rowNorm A₀
      selfPinvFactor st.rho (luFactor_rankCount_le_rows rowNorm A₀)
        (luColOrderEmb rowNorm A₀) st.mat := by rfl

/-- Equation `(1.23)` of Algorithm $A A^+ B$: computes
$C = L_{\mathrm{norm}}^* P B$ in place inside rows `ρ i` of `B`. -/
def selfPinvApplyStep1 {m n p r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A_prep : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin p) 𝕜) :
    Matrix (Fin m) (Fin p) 𝕜 :=
  let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans ρ_perm.toEmbedding
  Fin.foldl p (fun acc q ↦
    Fin.foldl r (fun acc' i ↦
      hfsUpdate acc' (ρ i) q
        (acc' (ρ i) q + ∑ k ∈ Finset.Ioi (Fin.castLE hrm i),
          star (A_prep (ρ_perm k) (γ i)) * acc' (ρ_perm k) q)) acc) B

/-- Definitional unfolding of `selfPinvApplyStep1`. -/
theorem selfPinvApplyStep1_def {m n p r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A_prep : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin p) 𝕜) :
    selfPinvApplyStep1 ρ_perm hrm γ A_prep B =
      let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans ρ_perm.toEmbedding
      Fin.foldl p (fun acc q ↦
        Fin.foldl r (fun acc' i ↦
          hfsUpdate acc' (ρ i) q
            (acc' (ρ i) q + ∑ k ∈ Finset.Ioi (Fin.castLE hrm i),
              star (A_prep (ρ_perm k) (γ i)) * acc' (ρ_perm k) q)) acc) B := by rfl

/-- Application phase (`Algorithm AA^+B`, equations `(1.23)`–`(1.27)`): given a prepared matrix
`A_prep` and arbitrary `B : Matrix (Fin m) (Fin p) 𝕜`, computes
$P^* L_{\mathrm{norm}} (L_{\mathrm{norm}}^* L_{\mathrm{norm}})^{-1} L_{\mathrm{norm}}^* P B$. -/
def selfPinvApply {m n p r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A_prep : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin p) 𝕜) :
    Matrix (Fin m) (Fin p) 𝕜 :=
  let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans ρ_perm.toEmbedding
  let B₁ := selfPinvApplyStep1 ρ_perm hrm γ A_prep B
  let B₂ := upperHfsSolve ρ γ.toEmbedding ρ A_prep B₁
  Matrix.of fun s q ↦
    let i : Fin m := ρ_perm.symm s
    ∑ k : Fin r, B₂ (ρ k) q *
      (if k.val < i.val then A_prep s (γ k) else if i.val = k.val then 1 else 0)

/-- Definitional unfolding of `selfPinvApply`. -/
theorem selfPinvApply_def {m n p r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A_prep : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin p) 𝕜) :
    selfPinvApply ρ_perm hrm γ A_prep B =
      let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans ρ_perm.toEmbedding
      let B₁ := selfPinvApplyStep1 ρ_perm hrm γ A_prep B
      let B₂ := upperHfsSolve ρ γ.toEmbedding ρ A_prep B₁
      Matrix.of fun s q ↦
        let i : Fin m := ρ_perm.symm s
        ∑ k : Fin r, B₂ (ρ k) q *
          (if k.val < i.val then A_prep s (γ k) else if i.val = k.val then 1 else 0) := by rfl

/-- Full compact scheme for $A A^+ B$: factors `A₀`, prepares `A_prep = selfPinvPrep rowNorm A₀`,
and applies `selfPinvApply` to `B`. -/
noncomputable def compactSelfPinvMul {m n p : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin p) 𝕜) :
    Matrix (Fin m) (Fin p) 𝕜 :=
  let st := luFactor rowNorm A₀
  selfPinvApply st.rho (luFactor_rankCount_le_rows rowNorm A₀)
    (luColOrderEmb rowNorm A₀) (selfPinvPrep rowNorm A₀) B

/-- Definitional unfolding of `compactSelfPinvMul`. -/
theorem compactSelfPinvMul_def {m n p : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin p) 𝕜) :
    compactSelfPinvMul rowNorm A₀ B =
      let st := luFactor rowNorm A₀
      selfPinvApply st.rho (luFactor_rankCount_le_rows rowNorm A₀)
        (luColOrderEmb rowNorm A₀) (selfPinvPrep rowNorm A₀) B := by rfl

private theorem selfPinvStep1_spec {m n r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) :
    (∀ s c, (¬ ∃ (i : Fin r) (k : Fin m), i.val < k.val ∧ s = ρ_perm k ∧ c = γ i) →
      selfPinvStep1 ρ_perm hrm γ A s c = A s c) ∧
    (∀ (i : Fin r) (k : Fin m), i.val < k.val →
      selfPinvStep1 ρ_perm hrm γ A (ρ_perm k) (γ i) =
        A (ρ_perm k) (γ i) / A (ρ_perm (Fin.castLE hrm i)) (γ i)) := by
  let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans ρ_perm.toEmbedding
  have h_inv : ∀ (t : ℕ) (ht : t ≤ r),
      ∃ F : Matrix (Fin m) (Fin n) 𝕜,
        Fin.foldl t (fun acc (i : Fin t) ↦
          let i' : Fin r := ⟨i.val, i.isLt.trans_le ht⟩
          Fin.foldl (m - (i'.val + 1)) (fun acc' (u : Fin (m - (i'.val + 1))) ↦
            let k : Fin m := ⟨i'.val + 1 + u.val, by omega⟩
            hfsUpdate acc' (ρ_perm k) (γ i') (acc' (ρ_perm k) (γ i') / acc' (ρ i') (γ i'))) acc) A =
          F ∧
        (∀ s c, (¬ ∃ (i : Fin r) (k : Fin m), i.val < t ∧ i.val < k.val ∧ s = ρ_perm k ∧ c = γ i) →
          F s c = A s c) ∧
        (∀ (i : Fin r) (k : Fin m), i.val < t → i.val < k.val →
          F (ρ_perm k) (γ i) = A (ρ_perm k) (γ i) / A (ρ i) (γ i)) := by
    intro t ht; induction t with
    | zero =>
      exact ⟨A, rfl, fun _ _ _ ↦ rfl, fun _ _ hi _ ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ t ih =>
      obtain ⟨F, hF, ih_frame, ih_eq⟩ := ih (Nat.le_of_succ_le ht)
      let i_t : Fin r := ⟨t, ht⟩
      let row : ℕ → Fin m := fun idx ↦ if h : idx < m then ρ_perm ⟨idx, h⟩ else ρ i_t
      let col : ℕ → Fin n := fun _ ↦ γ i_t
      let val : ℕ → Matrix (Fin m) (Fin n) 𝕜 → 𝕜 := fun idx M ↦
        if h : idx < m then M (ρ_perm ⟨idx, h⟩) (γ i_t) / M (ρ i_t) (γ i_t) else 0
      have hseg := innerSegUpdate_spec row col val (i_t.val + 1) (m - (i_t.val + 1))
        (fun u₁ u₂ hu₁ hu₂ hrow _ ↦ by
          have h1 : i_t.val + 1 + u₁ < m := by omega
          have h2 : i_t.val + 1 + u₂ < m := by omega
          dsimp only [row] at hrow; simp only [h1, h2, ↓reduceDIte] at hrow
          have heq := congrArg Fin.val (ρ_perm.injective hrow); dsimp at heq; omega)
        (fun u M₁ M₂ hu hM ↦ by
          have h1 : i_t.val + 1 + u < m := by omega
          dsimp only [val]; simp only [h1, ↓reduceDIte]
          have h1_eq : M₁ (ρ_perm ⟨i_t.val + 1 + u, h1⟩) (γ i_t) =
              M₂ (ρ_perm ⟨i_t.val + 1 + u, h1⟩) (γ i_t) := by
            apply hM; intro u' _ ⟨hrow, _⟩
            have h2 : i_t.val + 1 + u' < m := by omega
            dsimp only [row] at hrow; simp only [h2, ↓reduceDIte] at hrow
            have heq := congrArg Fin.val (ρ_perm.injective hrow); dsimp at heq; omega
          have h2_eq : M₁ (ρ i_t) (γ i_t) = M₂ (ρ i_t) (γ i_t) := by
            apply hM; intro u' _ ⟨hrow, _⟩
            have h2 : i_t.val + 1 + u' < m := by omega
            dsimp only [row] at hrow; simp only [h2, ↓reduceDIte] at hrow
            have heq := congrArg Fin.val (ρ_perm.injective hrow); dsimp [ρ, i_t] at heq; omega
          rw [h1_eq, h2_eq]) F
      have hfold : Fin.foldl (t + 1) (fun acc (i : Fin (t + 1)) ↦
          let i' : Fin r := ⟨i.val, i.isLt.trans_le ht⟩
          Fin.foldl (m - (i'.val + 1)) (fun acc' (u : Fin (m - (i'.val + 1))) ↦
            let k : Fin m := ⟨i'.val + 1 + u.val, by omega⟩
            hfsUpdate acc' (ρ_perm k) (γ i') (acc' (ρ_perm k) (γ i') / acc' (ρ i') (γ i'))) acc) A =
          innerSegUpdate row col val (i_t.val + 1) (m - (i_t.val + 1)) F := by
        rw [Fin.foldl_succ_last]; refine (congrArg _ hF).trans ?_
        simp only [Fin.val_last, show (⟨t, ht⟩ : Fin r) = i_t from rfl, show i_t.val = t from rfl]
        dsimp only [innerSegUpdate]; congr 1; funext acc' u
        dsimp only [row, col, val]; simp only [show t + 1 + u.val < m by omega, ↓reduceDIte]
      refine ⟨innerSegUpdate row col val (i_t.val + 1) (m - (i_t.val + 1)) F, hfold,
        fun s c hnot ↦ ?_, fun i k hi hik ↦ ?_⟩
      · have hnot_seg : ∀ u < m - (i_t.val + 1),
            ¬ (s = row (i_t.val + 1 + u) ∧ c = col (i_t.val + 1 + u)) := by
          intro u hu ⟨hrow, hcol⟩
          have h1 : i_t.val + 1 + u < m := by omega
          dsimp only [row, col] at hrow hcol; simp only [h1, ↓reduceDIte] at hrow
          exact hnot ⟨i_t, ⟨i_t.val + 1 + u, h1⟩, Nat.lt_succ_self t,
            by dsimp [i_t]; omega, hrow, hcol⟩
        rw [hseg.1 s c hnot_seg, ih_frame s c fun ⟨i, k, hi, hik, hrow, hcol⟩ ↦
          hnot ⟨i, k, Nat.lt_succ_of_lt hi, hik, hrow, hcol⟩]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hval_eq
        · have hnot_seg : ∀ u < m - (i_t.val + 1),
              ¬ (ρ_perm k = row (i_t.val + 1 + u) ∧ γ i = col (i_t.val + 1 + u)) := by
            intro u _ ⟨_, hcol⟩; dsimp only [col] at hcol
            have hi_eq : i = i_t := γ.injective hcol
            subst hi_eq; exact Nat.lt_irrefl t hlt
          rw [hseg.1 (ρ_perm k) (γ i) hnot_seg, ih_eq i k hlt hik]
        · have hi_eq : i = i_t := Fin.ext hval_eq
          subst hi_eq
          have h1 : i_t.val + 1 + (k.val - (i_t.val + 1)) < m := by
            have := k.isLt; simp only [i_t] at hik ⊢; omega
          have hk_eq : ⟨i_t.val + 1 + (k.val - (i_t.val + 1)), h1⟩ = k := by
            ext; dsimp; simp only [i_t] at hik; omega
          have hrow_eq : ρ_perm k = row (i_t.val + 1 + (k.val - (i_t.val + 1))) := by
            dsimp only [row]; simp only [h1, ↓reduceDIte, hk_eq]
          have hcol_eq : γ i_t = col (i_t.val + 1 + (k.val - (i_t.val + 1))) := rfl
          rw [hrow_eq, hcol_eq,
            hseg.2 (k.val - (i_t.val + 1)) (by have := k.isLt; simp only [i_t] at hik ⊢; omega)]
          dsimp only [val]; simp only [h1, ↓reduceDIte, hk_eq]
          have hF_col : ∀ s, F s (γ i_t) = A s (γ i_t) := fun s ↦
            ih_frame s (γ i_t) fun ⟨i', _, hi', _, _, hcol⟩ ↦ by
              have hi_eq : i_t = i' := γ.injective hcol
              subst hi_eq; exact Nat.lt_irrefl t hi'
          rw [← hrow_eq, ← hcol_eq, hF_col, hF_col]
  obtain ⟨F, hF, hframe, heq⟩ := h_inv r le_rfl
  rw [show selfPinvStep1 ρ_perm hrm γ A = F from hF]
  exact ⟨fun s c hnot ↦ hframe s c fun ⟨i, k, _, hik, hs, hc⟩ ↦ hnot ⟨i, k, hik, hs, hc⟩,
    fun i k hik ↦ heq i k i.isLt hik⟩

/-- **Frame preservation for `selfPinvStep1`**: entries outside the indexed strict lower
triangle `{(ρ_perm k, γ i) | i.val < k.val}` are untouched. -/
theorem selfPinvStep1_apply_of_not_mem_strictLower {m n r : ℕ} (ρ_perm : Equiv.Perm (Fin m))
    (hrm : r ≤ m) (γ : Fin r ↪o Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) {s : Fin m} {c : Fin n}
    (h : ¬ ∃ (i : Fin r) (k : Fin m), i.val < k.val ∧ s = ρ_perm k ∧ c = γ i) :
    selfPinvStep1 ρ_perm hrm γ A s c = A s c :=
  (selfPinvStep1_spec ρ_perm hrm γ A).1 s c h

/-- Closed-form entry formula (`(1.18)`) on the strict lower triangle
`(ρ_perm k, γ i)` (`i < k`) after `selfPinvStep1`. -/
theorem selfPinvStep1_apply_strictLower {m n r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) {i : Fin r} {k : Fin m}
    (hik : i.val < k.val) :
    selfPinvStep1 ρ_perm hrm γ A (ρ_perm k) (γ i) =
      A (ρ_perm k) (γ i) / A (ρ_perm (Fin.castLE hrm i)) (γ i) :=
  (selfPinvStep1_spec ρ_perm hrm γ A).2 i k hik

/-- After `selfPinvStep1`, strict lower-triangle entries `(st.rho k, γ i)` (`i < k`) of
`st.mat` store `(selfPinvNormalizedLower rowNorm A₀) k i`. -/
theorem selfPinvStep1_luFactor_apply_strictLower {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) {i : Fin (luFactor rowNorm A₀).rankCount} {k : Fin m}
    (hik : i.val < k.val) :
    selfPinvStep1 (luFactor rowNorm A₀).rho (luFactor_rankCount_le_rows rowNorm A₀)
      (luColOrderEmb rowNorm A₀) (luFactor rowNorm A₀).mat
      ((luFactor rowNorm A₀).rho k) (luColOrderEmb rowNorm A₀ i) =
      selfPinvNormalizedLower rowNorm A₀ k i := by
  rw [selfPinvStep1_apply_strictLower _ _ _ _ hik, selfPinvNormalizedLower_apply]
  simp [hik, luRowEmb_apply]

private theorem selfPinvStep2_spec {m n r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) :
    let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans ρ_perm.toEmbedding
    let entry' : Matrix (Fin m) (Fin n) 𝕜 → Fin m → Fin r → 𝕜 := fun M k q ↦
      if q.val < k.val then M (ρ_perm k) (γ q) else if k.val = q.val then 1 else 0
    (∀ s c, (¬ ∃ i j : Fin r, i ≤ j ∧ s = ρ i ∧ c = γ j) →
      selfPinvStep2 ρ_perm hrm γ A s c = A s c) ∧
    (∀ i j : Fin r, i ≤ j → selfPinvStep2 ρ_perm hrm γ A (ρ i) (γ j) =
      ∑ k ∈ Finset.Ici (Fin.castLE hrm j), entry' A k i * star (entry' A k j)) := by
  let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans ρ_perm.toEmbedding
  let entry' : Matrix (Fin m) (Fin n) 𝕜 → Fin m → Fin r → 𝕜 := fun M k q ↦
    if q.val < k.val then M (ρ_perm k) (γ q) else if k.val = q.val then 1 else 0
  have h_entry_congr : ∀ (M₁ M₂ : Matrix (Fin m) (Fin n) 𝕜) (k : Fin m) (q : Fin r),
      (q.val < k.val → M₁ (ρ_perm k) (γ q) = M₂ (ρ_perm k) (γ q)) →
      entry' M₁ k q = entry' M₂ k q := by
    intro M₁ M₂ k q h; dsimp only [entry']; split_ifs with hlt
    · exact h hlt
    · rfl
    · rfl
  have h_inv : ∀ (t : ℕ) (ht : t ≤ r),
      ∃ F : Matrix (Fin m) (Fin n) 𝕜,
        Fin.foldl t (fun acc (i : Fin t) ↦
          let i' : Fin r := ⟨i.val, i.isLt.trans_le ht⟩
          Fin.foldl (r - i'.val) (fun acc' (u : Fin (r - i'.val)) ↦
            let j : Fin r := ⟨i'.val + u.val, by omega⟩
            let val : 𝕜 := ∑ k ∈ Finset.Ici (Fin.castLE hrm j),
              entry' acc' k i' * star (entry' acc' k j)
            hfsUpdate acc' (ρ i') (γ j) val) acc) A = F ∧
        (∀ s c, (¬ ∃ i j : Fin r, i.val < t ∧ i ≤ j ∧ s = ρ i ∧ c = γ j) → F s c = A s c) ∧
        (∀ i j : Fin r, i.val < t → i ≤ j → F (ρ i) (γ j) =
          ∑ k ∈ Finset.Ici (Fin.castLE hrm j), entry' A k i * star (entry' A k j)) := by
    intro t ht; induction t with
    | zero =>
      exact ⟨A, rfl, fun _ _ _ ↦ rfl, fun _ _ hi _ ↦ (Nat.not_lt_zero _ hi).elim⟩
    | succ t ih =>
      obtain ⟨F, hF, ih_frame, ih_eq⟩ := ih (Nat.le_of_succ_le ht)
      let i_t : Fin r := ⟨t, ht⟩
      let row : ℕ → Fin m := fun _ ↦ ρ i_t
      let col : ℕ → Fin n := fun idx ↦ if h : idx < r then γ ⟨idx, h⟩ else γ i_t
      let val : ℕ → Matrix (Fin m) (Fin n) 𝕜 → 𝕜 := fun idx M ↦
        if h : idx < r then
          let j : Fin r := ⟨idx, h⟩
          ∑ k ∈ Finset.Ici (Fin.castLE hrm j), entry' M k i_t * star (entry' M k j)
        else 0
      have hseg := innerSegUpdate_spec row col val i_t.val (r - i_t.val)
        (fun u₁ u₂ hu₁ hu₂ _ hcol ↦ by
          have h1 : i_t.val + u₁ < r := by omega
          have h2 : i_t.val + u₂ < r := by omega
          dsimp only [col] at hcol; simp only [h1, h2, ↓reduceDIte] at hcol
          have heq := congrArg Fin.val (γ.injective hcol); dsimp at heq; omega)
        (fun u M₁ M₂ hu hM ↦ by
          have h1 : i_t.val + u < r := by omega
          dsimp only [val]; simp only [h1, ↓reduceDIte]
          let j : Fin r := ⟨i_t.val + u, h1⟩
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hk_ge : j.val ≤ k.val := Fin.le_def.mp (Finset.mem_Ici.mp hk)
          have h_sl : ∀ (q : Fin r), q.val < k.val → M₁ (ρ_perm k) (γ q) = M₂ (ρ_perm k) (γ q) := by
            intro q hqk; apply hM; intro u' _ ⟨hrow, _⟩
            dsimp only [row] at hrow
            have hk_eq := congrArg Fin.val (ρ_perm.injective hrow)
            dsimp [ρ, j, i_t] at hk_eq hk_ge; omega
          rw [h_entry_congr M₁ M₂ k i_t (h_sl i_t), h_entry_congr M₁ M₂ k j (h_sl j)]) F
      have hfold : Fin.foldl (t + 1) (fun acc (i : Fin (t + 1)) ↦
          let i' : Fin r := ⟨i.val, i.isLt.trans_le ht⟩
          Fin.foldl (r - i'.val) (fun acc' (u : Fin (r - i'.val)) ↦
            let j : Fin r := ⟨i'.val + u.val, by omega⟩
            let val : 𝕜 := ∑ k ∈ Finset.Ici (Fin.castLE hrm j),
              entry' acc' k i' * star (entry' acc' k j)
            hfsUpdate acc' (ρ i') (γ j) val) acc) A =
          innerSegUpdate row col val i_t.val (r - i_t.val) F := by
        rw [Fin.foldl_succ_last]; refine (congrArg _ hF).trans ?_
        simp only [Fin.val_last, show (⟨t, ht⟩ : Fin r) = i_t from rfl, show i_t.val = t from rfl]
        dsimp only [innerSegUpdate]; congr 1; funext acc' u
        dsimp only [row, col, val]; simp only [show t + u.val < r by omega, ↓reduceDIte]
      have hF_strictLower : ∀ (q : Fin r) (k : Fin m), q.val < k.val →
          F (ρ_perm k) (γ q) = A (ρ_perm k) (γ q) := by
        intro q k hqk; apply ih_frame; rintro ⟨i', j', _, hi'j', hrow, hcol⟩
        have hk_eq := congrArg Fin.val (ρ_perm.injective hrow); simp at hk_eq
        have hq_eq : q.val = j'.val := congrArg Fin.val (γ.injective hcol)
        have := Fin.le_def.mp hi'j'; omega
      refine ⟨innerSegUpdate row col val i_t.val (r - i_t.val) F, hfold, fun s c hnot ↦ ?_,
        fun i j hi hij ↦ ?_⟩
      · have hnot_seg : ∀ u < r - i_t.val,
            ¬ (s = row (i_t.val + u) ∧ c = col (i_t.val + u)) := by
          intro u hu ⟨hrow, hcol⟩
          have h1 : i_t.val + u < r := by omega
          dsimp only [row, col] at hrow hcol; simp only [h1, ↓reduceDIte] at hcol
          exact hnot ⟨i_t, ⟨i_t.val + u, h1⟩, Nat.lt_succ_self t,
            by simp [Fin.le_def, i_t], hrow, hcol⟩
        rw [hseg.1 s c hnot_seg, ih_frame s c fun ⟨i, j, hi, hij, hrow, hcol⟩ ↦
          hnot ⟨i, j, Nat.lt_succ_of_lt hi, hij, hrow, hcol⟩]
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hval_eq
        · have hnot_seg : ∀ u < r - i_t.val,
              ¬ (ρ i = row (i_t.val + u) ∧ γ j = col (i_t.val + u)) := by
            intro u _ ⟨hrow, _⟩; dsimp only [row] at hrow
            have hi_eq : i = i_t := ρ.injective hrow
            subst hi_eq; exact Nat.lt_irrefl t hlt
          rw [hseg.1 (ρ i) (γ j) hnot_seg, ih_eq i j hlt hij]
        · have hi_eq : i = i_t := Fin.ext hval_eq
          subst hi_eq
          have h1 : i_t.val + (j.val - i_t.val) < r := by
            have := j.isLt; have := Fin.le_def.mp hij; omega
          have hj_eq : ⟨i_t.val + (j.val - i_t.val), h1⟩ = j := by
            ext; dsimp; have := Fin.le_def.mp hij; omega
          have hrow_eq : ρ i_t = row (i_t.val + (j.val - i_t.val)) := rfl
          have hcol_eq : γ j = col (i_t.val + (j.val - i_t.val)) := by
            dsimp only [col]; simp only [h1, ↓reduceDIte, hj_eq]
          rw [hrow_eq, hcol_eq,
            hseg.2 (j.val - i_t.val) (by have := j.isLt; simp only [i_t]; omega)]
          dsimp only [val]; simp only [h1, ↓reduceDIte, hj_eq]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [h_entry_congr F A k i_t (hF_strictLower i_t k),
            h_entry_congr F A k j (hF_strictLower j k)]
  obtain ⟨F, hF, hframe, heq⟩ := h_inv r le_rfl
  dsimp only [ρ, entry']; rw [show selfPinvStep2 ρ_perm hrm γ A = F from hF]
  exact ⟨fun s c hnot ↦ hframe s c fun ⟨i, j, _, hij, hs, hc⟩ ↦ hnot ⟨i, j, hij, hs, hc⟩,
    fun i j hij ↦ heq i j i.isLt hij⟩

/-- **Frame preservation for `selfPinvStep2`**: entries outside the indexed upper triangle
`{(ρ i, γ j) | i ≤ j}` are completely untouched. -/
theorem selfPinvStep2_apply_of_not_mem_upper {m n r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) {s : Fin m} {c : Fin n}
    (h : ¬ ∃ i j : Fin r, i ≤ j ∧ s = ρ_perm (Fin.castLE hrm i) ∧ c = γ j) :
    selfPinvStep2 ρ_perm hrm γ A s c = A s c :=
  (selfPinvStep2_spec ρ_perm hrm γ A).1 s c h

/-- Strict lower-triangle entries `(ρ_perm k, γ q)` (`q < k`) are untouched by `selfPinvStep2`. -/
theorem selfPinvStep2_apply_strictLower {m n r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) {q : Fin r} {k : Fin m}
    (hqk : q.val < k.val) :
    selfPinvStep2 ρ_perm hrm γ A (ρ_perm k) (γ q) = A (ρ_perm k) (γ q) :=
  selfPinvStep2_apply_of_not_mem_upper ρ_perm hrm γ A fun ⟨i, j, hij, hrow, hcol⟩ ↦ by
    have hk_eq := congrArg Fin.val (ρ_perm.injective hrow); simp at hk_eq
    have hq_eq : q.val = j.val := congrArg Fin.val (γ.injective hcol)
    have := Fin.le_def.mp hij; omega

/-- Closed-form entry formula (`(1.19)`) on the indexed upper triangle `(ρ i, γ j)`
(`i ≤ j`) after `selfPinvStep2`. -/
theorem selfPinvStep2_apply_upper {m n r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A : Matrix (Fin m) (Fin n) 𝕜) {i j : Fin r} (hij : i ≤ j) :
    let entry' : Fin m → Fin r → 𝕜 := fun k q ↦
      if q.val < k.val then A (ρ_perm k) (γ q) else if k.val = q.val then 1 else 0
    selfPinvStep2 ρ_perm hrm γ A (ρ_perm (Fin.castLE hrm i)) (γ j) =
      ∑ k ∈ Finset.Ici (Fin.castLE hrm j), entry' k i * star (entry' k j) :=
  (selfPinvStep2_spec ρ_perm hrm γ A).2 i j hij

/-- After `selfPinvStep1` and `selfPinvStep2`, the indexed upper triangle `(ρ i, γ j)`
(`i ≤ j`) stores the lower triangular part `(L_normᴴ * L_norm) j i` of
$L_{\mathrm{norm}}^* L_{\mathrm{norm}}$. -/
theorem selfPinvStep2_luFactor_apply_upper {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    {i j : Fin (luFactor rowNorm A₀).rankCount} (hij : i ≤ j) :
    let st := luFactor rowNorm A₀
    let hrm := luFactor_rankCount_le_rows rowNorm A₀
    let γ := luColOrderEmb rowNorm A₀
    let L_norm := selfPinvNormalizedLower rowNorm A₀
    selfPinvStep2 st.rho hrm γ (selfPinvStep1 st.rho hrm γ st.mat)
      (luRowEmb rowNorm A₀ i) (γ j) = (L_normᴴ * L_norm) j i := by
  dsimp only
  rw [luRowEmb_apply, selfPinvStep2_apply_upper _ _ _ _ hij, Matrix.mul_apply]
  have hsum_ge : ∑ k : Fin m, ((selfPinvNormalizedLower rowNorm A₀)ᴴ) j k *
      selfPinvNormalizedLower rowNorm A₀ k i =
      ∑ k ∈ Finset.Ici (Fin.castLE (luFactor_rankCount_le_rows rowNorm A₀) j),
        ((selfPinvNormalizedLower rowNorm A₀)ᴴ) j k *
          selfPinvNormalizedLower rowNorm A₀ k i := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    rw [Finset.mem_Ici, not_le, Fin.lt_def] at hk
    simp only [Fin.val_castLE] at hk
    rw [Matrix.conjTranspose_apply, selfPinvNormalizedLower_apply]
    simp only [ite_eq_right_iff.mpr fun h ↦ (Nat.not_lt_of_gt hk h).elim,
      ite_eq_right_iff.mpr fun h ↦ (Nat.ne_of_lt hk h).elim, star_zero, zero_mul]
  rw [hsum_ge]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.conjTranspose_apply, mul_comm]
  have hentry : ∀ q : Fin (luFactor rowNorm A₀).rankCount,
      (if q.val < k.val then
        selfPinvStep1 (luFactor rowNorm A₀).rho (luFactor_rankCount_le_rows rowNorm A₀)
          (luColOrderEmb rowNorm A₀) (luFactor rowNorm A₀).mat
          ((luFactor rowNorm A₀).rho k) (luColOrderEmb rowNorm A₀ q)
      else if k.val = q.val then 1 else 0) = selfPinvNormalizedLower rowNorm A₀ k q := by
    intro q; split_ifs with hlt heq
    · exact selfPinvStep1_luFactor_apply_strictLower rowNorm A₀ hlt
    · rw [selfPinvNormalizedLower_apply]; split_ifs; rfl
    · rw [selfPinvNormalizedLower_apply]; split_ifs; rfl
  dsimp only; rw [hentry i, hentry j]

private theorem luRowEmb_eq_trans {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) :
    luRowEmb rowNorm A₀ =
      (Fin.castLEEmb (luFactor_rankCount_le_rows rowNorm A₀)).trans
        (luFactor rowNorm A₀).rho.toEmbedding :=
  Function.Embedding.ext (luRowEmb_apply rowNorm A₀)

private theorem selfPinvPrep_eq_upperHfsFactor {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) :
    let st := luFactor rowNorm A₀
    let hrm := luFactor_rankCount_le_rows rowNorm A₀
    let γ := luColOrderEmb rowNorm A₀
    selfPinvPrep rowNorm A₀ =
      upperHfsFactor (luRowEmb rowNorm A₀) γ.toEmbedding
        (selfPinvStep2 st.rho hrm γ (selfPinvStep1 st.rho hrm γ st.mat)) := by
  dsimp only; rw [selfPinvPrep_def, selfPinvFactor_def, ← luRowEmb_eq_trans]

/-- `selfPinvPrep` preserves all normalized strict lower-triangle entries `(st.rho k, γ q)`
(`q < k`), storing $L_{\mathrm{norm}}$. -/
theorem selfPinvPrep_apply_strictLower {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    {q : Fin (luFactor rowNorm A₀).rankCount} {k : Fin m} (hqk : q.val < k.val) :
    selfPinvPrep rowNorm A₀ ((luFactor rowNorm A₀).rho k) (luColOrderEmb rowNorm A₀ q) =
      selfPinvNormalizedLower rowNorm A₀ k q := by
  let st := luFactor rowNorm A₀
  let hrm := luFactor_rankCount_le_rows rowNorm A₀
  let γ := luColOrderEmb rowNorm A₀
  rw [selfPinvPrep_eq_upperHfsFactor,
    upperHfsFactor_apply_of_not_mem_upper (luRowEmb rowNorm A₀) γ.toEmbedding _
      fun ⟨i, j, hij, hrow, hcol⟩ ↦ by
        rw [luRowEmb_apply] at hrow
        have hk_eq := congrArg Fin.val (st.rho.injective hrow); simp at hk_eq
        have hq_eq : q.val = j.val := congrArg Fin.val (γ.injective hcol)
        have := Fin.le_def.mp hij; omega,
    selfPinvStep2_apply_strictLower st.rho hrm γ _ hqk,
    selfPinvStep1_luFactor_apply_strictLower rowNorm A₀ hqk]

private theorem rank_selfPinvNormalizedLower {m n : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) :
    (selfPinvNormalizedLower rowNorm A₀).rank = (luFactor rowNorm A₀).rankCount := by
  have hdet : IsUnit (selfPinvScaleDiag rowNorm A₀).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_selfPinvScaleDiag rowNorm A₀)
  rw [selfPinvNormalizedLower, Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet,
    rank_luLower rowNorm A₀]

/-- Exact transposed $\mathcal{L}\mathcal{D}\mathcal{L}^*$ factorization of
$L_{\mathrm{norm}}^* L_{\mathrm{norm}}$ produced by `selfPinvPrep`. -/
theorem selfPinvPrep_upperHfs_mul_diag_mul_conjTranspose {m n : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜) :
    let ρ := luRowEmb rowNorm A₀
    let γ := (luColOrderEmb rowNorm A₀).toEmbedding
    let A_prep := selfPinvPrep rowNorm A₀
    let L_norm := selfPinvNormalizedLower rowNorm A₀
    upperHfsLower ρ γ A_prep * upperHfsDiag ρ γ A_prep * (upperHfsLower ρ γ A_prep)ᴴ =
      L_normᴴ * L_norm := by
  dsimp only; rw [selfPinvPrep_eq_upperHfsFactor]
  exact upperHfsLower_mul_upperHfsDiag_mul_conjTranspose _ _
    (posDef_conjTranspose_mul_self_of_rank_eq (rank_selfPinvNormalizedLower rowNorm A₀))
    fun _ _ hij ↦ selfPinvStep2_luFactor_apply_upper rowNorm A₀ hij

private theorem selfPinvApplyStep1_col_spec {m n p r : ℕ} (ρ_perm : Equiv.Perm (Fin m))
    (hrm : r ≤ m) (γ : Fin r ↪o Fin n) (A_prep : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin p) 𝕜) (q : Fin p) :
    (∀ s : Fin m, s ∉ Set.range ((Fin.castLEEmb hrm).trans ρ_perm.toEmbedding) →
      selfPinvApplyStep1 ρ_perm hrm γ A_prep B s q = B s q) ∧
    (∀ i : Fin r, selfPinvApplyStep1 ρ_perm hrm γ A_prep B (ρ_perm (Fin.castLE hrm i)) q =
      B (ρ_perm (Fin.castLE hrm i)) q +
        ∑ k ∈ Finset.Ioi (Fin.castLE hrm i),
          star (A_prep (ρ_perm k) (γ i)) * B (ρ_perm k) q) := by
  let ρ : Fin r ↪ Fin m := (Fin.castLEEmb hrm).trans ρ_perm.toEmbedding
  have hstep : ∀ (i' : Fin r) (v : 𝕜) (f₁ f₂ : Fin m → 𝕜),
      (∀ s' : Fin m, (∀ k : Fin r, k ≤ i' → s' ≠ ρ k) → f₁ s' = f₂ s') →
      v + ∑ k ∈ Finset.Ioi (Fin.castLE hrm i'), star (A_prep (ρ_perm k) (γ i')) * f₁ (ρ_perm k) =
        v + ∑ k ∈ Finset.Ioi (Fin.castLE hrm i'),
          star (A_prep (ρ_perm k) (γ i')) * f₂ (ρ_perm k) := by
    intro i' v f₁ f₂ hf; congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hf (ρ_perm k) fun k' hk' hrow ↦ by
      have hk_eq := congrArg Fin.val (ρ_perm.injective hrow); dsimp [ρ] at hk_eq
      have hlt := Fin.lt_def.mp (Finset.mem_Ioi.mp hk); dsimp at hlt
      have := Fin.le_def.mp hk'; omega]
  have hcol : ∀ s : Fin m, selfPinvApplyStep1 ρ_perm hrm γ A_prep B s q =
      forwardRowGtRun ρ q
        (fun i' v f ↦ v + ∑ k ∈ Finset.Ioi (Fin.castLE hrm i'),
          star (A_prep (ρ_perm k) (γ i')) * f (ρ_perm k)) r le_rfl B s q := by
    intro s; rw [selfPinvApplyStep1_def]; dsimp only
    exact foldl_colwise_update _
      (fun q' M s' _ hne ↦ (foldl_row_update_gt_spec ρ q' _ hstep M).1 s' _ (Or.inr hne))
      (fun q' M₁ _ hM s' ↦ (foldl_row_update_gt_spec ρ q' _ hstep M₁).2.1 _ hM s') B s q
  exact ⟨fun s hs ↦ (hcol s).trans ((foldl_row_update_gt_spec ρ q _ hstep B).1 s q (Or.inl hs)),
    fun i ↦ (hcol (ρ i)).trans ((foldl_row_update_gt_spec ρ q _ hstep B).2.2 i)⟩

/-- Rows outside `Set.range ρ` are untouched by `selfPinvApplyStep1` (`(1.23)`). -/
theorem selfPinvApplyStep1_apply_of_not_mem_range {m n p r : ℕ} (ρ_perm : Equiv.Perm (Fin m))
    (hrm : r ≤ m) (γ : Fin r ↪o Fin n) (A_prep : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin p) 𝕜) {s : Fin m}
    (hs : s ∉ Set.range ((Fin.castLEEmb hrm).trans ρ_perm.toEmbedding)) (q : Fin p) :
    selfPinvApplyStep1 ρ_perm hrm γ A_prep B s q = B s q :=
  (selfPinvApplyStep1_col_spec ρ_perm hrm γ A_prep B q).1 s hs

/-- Entrywise evaluation of `selfPinvApplyStep1` (`(1.23)`) at pivot row `ρ i`. -/
theorem selfPinvApplyStep1_apply_rho {m n p r : ℕ} (ρ_perm : Equiv.Perm (Fin m)) (hrm : r ≤ m)
    (γ : Fin r ↪o Fin n) (A_prep : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin p) 𝕜)
    (i : Fin r) (q : Fin p) :
    selfPinvApplyStep1 ρ_perm hrm γ A_prep B (ρ_perm (Fin.castLE hrm i)) q =
      B (ρ_perm (Fin.castLE hrm i)) q +
        ∑ k ∈ Finset.Ioi (Fin.castLE hrm i),
          star (A_prep (ρ_perm k) (γ i)) * B (ρ_perm k) q :=
  (selfPinvApplyStep1_col_spec ρ_perm hrm γ A_prep B q).2 i

/-- After `selfPinvApplyStep1` on `selfPinvPrep rowNorm A₀`, row `ρ i` stores
`(L_normᴴ * st.rho.permMatrix 𝕜 * B) i q`. -/
theorem selfPinvApplyStep1_prep_apply_rho {m n p : ℕ} (rowNorm : AddGroupNorm (Fin n → 𝕜))
    (A₀ : Matrix (Fin m) (Fin n) 𝕜) (B : Matrix (Fin m) (Fin p) 𝕜)
    (i : Fin (luFactor rowNorm A₀).rankCount) (q : Fin p) :
    let st := luFactor rowNorm A₀
    let hrm := luFactor_rankCount_le_rows rowNorm A₀
    let L_norm := selfPinvNormalizedLower rowNorm A₀
    selfPinvApplyStep1 st.rho hrm (luColOrderEmb rowNorm A₀) (selfPinvPrep rowNorm A₀) B
      (luRowEmb rowNorm A₀ i) q = (L_normᴴ * (st.rho.permMatrix 𝕜 * B)) i q := by
  dsimp only
  rw [luRowEmb_apply, selfPinvApplyStep1_apply_rho (luFactor rowNorm A₀).rho
    (luFactor_rankCount_le_rows rowNorm A₀), Matrix.mul_apply]
  have hsum : ∑ k : Fin m, ((selfPinvNormalizedLower rowNorm A₀)ᴴ) i k *
      ((luFactor rowNorm A₀).rho.permMatrix 𝕜 * B) k q =
      ∑ k ∈ Finset.Ici (Fin.castLE (luFactor_rankCount_le_rows rowNorm A₀) i),
        ((selfPinvNormalizedLower rowNorm A₀)ᴴ) i k *
          ((luFactor rowNorm A₀).rho.permMatrix 𝕜 * B) k q := by
    symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
    rw [Finset.mem_Ici, not_le, Fin.lt_def] at hk
    simp only [Fin.val_castLE] at hk
    rw [Matrix.conjTranspose_apply, selfPinvNormalizedLower_apply]
    simp only [ite_eq_right_iff.mpr fun h ↦ (Nat.not_lt_of_gt hk h).elim,
      ite_eq_right_iff.mpr fun h ↦ (Nat.ne_of_lt hk h).elim, star_zero, zero_mul]
  have hIci : (Finset.Ici (Fin.castLE (luFactor_rankCount_le_rows rowNorm A₀) i) : Finset (Fin m)) =
      insert (Fin.castLE (luFactor_rankCount_le_rows rowNorm A₀) i)
        (Finset.Ioi (Fin.castLE (luFactor_rankCount_le_rows rowNorm A₀) i)) := by
    ext k; simp [le_iff_lt_or_eq]
  rw [hsum, hIci, Finset.sum_insert (by simp)]
  simp only [Matrix.conjTranspose_apply, permMatrix_mul_apply, selfPinvNormalizedLower_apply,
    Fin.val_castLE, lt_irrefl, ↓reduceIte, star_one, one_mul]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_gt : i.val < k.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hk)
  rw [selfPinvPrep_apply_strictLower rowNorm A₀ hk_gt, selfPinvNormalizedLower_apply]

/-- **Reusability and exactness theorem for `selfPinvApply`**: once
`A_prep = selfPinvPrep rowNorm A₀` has been computed, applying `selfPinvApply` to any
`B : Matrix (Fin m) (Fin p) 𝕜` computes `A₀ * A₀.pinv * B`. -/
theorem selfPinvApply_prep_eq_self_mul_pinv_mul {m n p : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin p) 𝕜) :
    let st := luFactor rowNorm A₀
    selfPinvApply st.rho (luFactor_rankCount_le_rows rowNorm A₀)
      (luColOrderEmb rowNorm A₀) (selfPinvPrep rowNorm A₀) B = A₀ * A₀.pinv * B := by
  dsimp only
  let st := luFactor rowNorm A₀
  let hrm := luFactor_rankCount_le_rows rowNorm A₀
  let ρ := luRowEmb rowNorm A₀
  let γ := luColOrderEmb rowNorm A₀
  let L_norm := selfPinvNormalizedLower rowNorm A₀
  let B₁ := selfPinvApplyStep1 st.rho hrm γ (selfPinvPrep rowNorm A₀) B
  let D := Matrix.of fun i q ↦ upperHfsSolve ρ γ.toEmbedding ρ (selfPinvPrep rowNorm A₀) B₁ (ρ i) q
  have hB₁ : Matrix.of (fun i q ↦ B₁ (ρ i) q) = L_normᴴ * (st.rho.permMatrix 𝕜 * B) := by
    ext i q; exact selfPinvApplyStep1_prep_apply_rho rowNorm A₀ B i q
  have hD : D = (L_normᴴ * L_norm)⁻¹ * (L_normᴴ * (st.rho.permMatrix 𝕜 * B)) := by
    dsimp only [D]; rw [← hB₁, selfPinvPrep_eq_upperHfsFactor]
    exact upperHfsSolve_eq_inv_mul ρ γ.toEmbedding ρ
      (posDef_conjTranspose_mul_self_of_rank_eq (rank_selfPinvNormalizedLower rowNorm A₀))
      (fun _ _ hij ↦ selfPinvStep2_luFactor_apply_upper rowNorm A₀ hij) B₁
  have hPG : st.rho.permMatrix 𝕜 *
      selfPinvApply st.rho hrm γ (selfPinvPrep rowNorm A₀) B = L_norm * D := by
    ext i q; rw [permMatrix_mul_apply, selfPinvApply_def]
    simp only [Matrix.of_apply, Equiv.symm_apply_apply]
    rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [D, B₁, L_norm, ρ, st, hrm, γ]
    rw [← luRowEmb_eq_trans, Matrix.of_apply, mul_comm]
    congr 1; split_ifs with h1
    · rw [selfPinvPrep_apply_strictLower rowNorm A₀ h1]
    · rw [selfPinvNormalizedLower_apply]; split_ifs; rfl
    · rw [selfPinvNormalizedLower_apply]; split_ifs; rfl
  have hG : selfPinvApply st.rho hrm γ (selfPinvPrep rowNorm A₀) B =
      (st.rho.permMatrix 𝕜)ᴴ * (L_norm * D) := by
    rw [← hPG, ← Matrix.mul_assoc, conjTranspose_permMatrix_mul_self, Matrix.one_mul]
  have hproj : A₀ * A₀.pinv =
      (st.rho.permMatrix 𝕜)ᴴ * L_norm * (L_normᴴ * L_norm)⁻¹ * L_normᴴ *
        st.rho.permMatrix 𝕜 :=
    self_mul_pinv_eq_of_perm_lu_mul_isUnit
      (permMatrix_mul_eq_luLower_mul_luUpper rowNorm A₀)
      (rank_luLower rowNorm A₀) (rank_luUpper rowNorm A₀)
      (isUnit_selfPinvScaleDiag rowNorm A₀)
  rw [hG, hD, hproj]; simp only [Matrix.mul_assoc]

/-- **Main correctness theorem for Section 1.3 (`Algorithm AA^+B`)**: for any
`A₀ : Matrix (Fin m) (Fin n) 𝕜` and `B : Matrix (Fin m) (Fin p) 𝕜`,
`compactSelfPinvMul rowNorm A₀ B = A₀ * A₀.pinv * B`. -/
theorem compactSelfPinvMul_eq_self_mul_pinv_mul {m n p : ℕ}
    (rowNorm : AddGroupNorm (Fin n → 𝕜)) (A₀ : Matrix (Fin m) (Fin n) 𝕜)
    (B : Matrix (Fin m) (Fin p) 𝕜) :
    compactSelfPinvMul rowNorm A₀ B = A₀ * A₀.pinv * B :=
  selfPinvApply_prep_eq_self_mul_pinv_mul rowNorm A₀ B
end SelfPinvScheme
/-! ### 4. Intended-domain complex rank-deficient benchmark witness -/
section Witness

/-- Joint satisfiability and reusability witness over `ℂ`: a nonzero rank-deficient `3 × 4`
complex matrix `A₀` of rank `2` (with nontrivial row permutation and non-contiguous pivot columns)
together with two pairs of complex right-hand sides `B₁, B₂` and `C₁, C₂`, demonstrating that
`pinvSelfPrep` and `selfPinvPrep` are computed once and reused across arbitrary right-hand sides
to produce `A₀.pinv * A₀ * B` and `A₀ * A₀.pinv * C`. -/
theorem exists_complex_projector_schemes_benchmark :
    ∃ (A₀ : Matrix (Fin 3) (Fin 4) ℂ)
      (B₁ B₂ : Matrix (Fin 4) (Fin 2) ℂ)
      (C₁ C₂ : Matrix (Fin 3) (Fin 2) ℂ),
      A₀ ≠ 0 ∧ A₀.rank = 2 ∧
      let rowNorm := supRowNorm 4 ℂ
      let ρ := luRowEmb rowNorm A₀
      let γ := luColOrderEmb rowNorm A₀
      let st := luFactor rowNorm A₀
      let hrm := luFactor_rankCount_le_rows rowNorm A₀
      let A_pinvSelf := pinvSelfPrep rowNorm A₀
      let A_selfPinv := selfPinvPrep rowNorm A₀
      pinvSelfApply ρ γ A_pinvSelf B₁ = A₀.pinv * A₀ * B₁ ∧
      pinvSelfApply ρ γ A_pinvSelf B₂ = A₀.pinv * A₀ * B₂ ∧
      selfPinvApply st.rho hrm γ A_selfPinv C₁ = A₀ * A₀.pinv * C₁ ∧
      selfPinvApply st.rho hrm γ A_selfPinv C₂ = A₀ * A₀.pinv * C₂ := by
  let A₀ : Matrix (Fin 3) (Fin 4) ℂ := Matrix.of fun i j ↦
    if i = 0 then 0
    else if i = 1 then
      if j = 0 then 1 else if j = 1 then 2 + Complex.I else if j = 2 then 0 else 1 - Complex.I
    else
      if j = 0 then 0 else if j = 1 then 0 else if j = 2 then 2 else Complex.I
  let B₁ : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of fun i q ↦ (i.val + 1 : ℂ) + Complex.I * q.val
  let B₂ : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of fun i q ↦ (q.val + 2 : ℂ) - Complex.I * i.val
  let C₁ : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun i q ↦ (i.val + 3 : ℂ) + Complex.I * q.val
  let C₂ : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun i q ↦ (q.val + 1 : ℂ) - Complex.I * i.val
  have hA₀_ne : A₀ ≠ 0 := by intro h0; have h10 := congrFun (congrFun h0 1) 0; simp [A₀] at h10
  have hrank : A₀.rank = 2 := by
    let P : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then 1 else 0
    let L : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun i k ↦ if i.val = k.val then 1 else 0
    let E : Matrix (Fin 3) (Fin 2) ℂ := Matrix.of fun i k ↦ if i.val = k.val + 1 then 1 else 0
    let U : Matrix (Fin 2) (Fin 4) ℂ := Matrix.of fun k j ↦
      if k = 0 then
        if j = 0 then 1 else if j = 1 then 2 + Complex.I else if j = 2 then 0 else 1 - Complex.I
      else if j = 0 then 0 else if j = 1 then 0 else if j = 2 then 2 else Complex.I
    have hPA : P * A₀ = L * U := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [P, A₀, L, U, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]
    have hA₀_eq : A₀ = E * U := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A₀, E, U, Matrix.mul_apply]
    let L_left : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of fun k i ↦ if k.val = i.val then 1 else 0
    let U_right : Matrix (Fin 4) (Fin 2) ℂ := Matrix.of fun j k ↦
      if j = 0 ∧ k = 0 then 1 else if j = 2 ∧ k = 1 then (2 : ℂ)⁻¹ else 0
    have hLL : L_left * L = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [L_left, L, Matrix.mul_apply, Fin.sum_univ_three]
    have hUU : U * U_right = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Matrix.one_apply, ↓reduceIte]
      · refine (Finset.sum_eq_single 0 (fun x _ hx ↦ ?_) (by simp)).trans (by simp [U, U_right])
        fin_cases x <;> simp_all [U, U_right]
      · exact Finset.sum_eq_zero fun x _ ↦ by fin_cases x <;> simp [U, U_right]
      · exact Finset.sum_eq_zero fun x _ ↦ by fin_cases x <;> simp [U, U_right]
      · refine (Finset.sum_eq_single 2 (fun x _ hx ↦ ?_) (by simp)).trans (by simp [U, U_right])
        fin_cases x <;> simp_all [U, U_right]
    have hL_rank : L.rank = 2 := le_antisymm (Matrix.rank_le_width L)
      (by have h := Matrix.rank_mul_le_right L_left L
          rwa [hLL, Matrix.rank_one, Fintype.card_fin] at h)
    have hU_rank : U.rank = 2 := le_antisymm
      ((Matrix.rank_transpose U).symm.trans_le (Matrix.rank_le_width Uᵀ))
      (by have h := Matrix.rank_mul_le_left U U_right
          rwa [hUU, Matrix.rank_one, Fintype.card_fin] at h)
    have hle : A₀.rank ≤ 2 := hA₀_eq ▸ (Matrix.rank_mul_le_right E U).trans_eq hU_rank
    have hsylv := Matrix.rank_mul_ge L U
    rw [hL_rank, hU_rank, Fintype.card_fin, ← hPA] at hsylv
    have hge : 2 ≤ A₀.rank := by have := Matrix.rank_mul_le_right P A₀; omega
    omega
  exact ⟨A₀, B₁, B₂, C₁, C₂, hA₀_ne, hrank,
    pinvSelfApply_prep_eq_pinv_mul_self_mul (supRowNorm 4 ℂ) A₀ B₁,
    pinvSelfApply_prep_eq_pinv_mul_self_mul (supRowNorm 4 ℂ) A₀ B₂,
    selfPinvApply_prep_eq_self_mul_pinv_mul (supRowNorm 4 ℂ) A₀ C₁,
    selfPinvApply_prep_eq_self_mul_pinv_mul (supRowNorm 4 ℂ) A₀ C₂⟩
end Witness

attribute [nolint defsWithUnderscore] pinvSelfStep1 pinvSelfFactor pinvSelfPrep pinvSelfApplyStep1
attribute [nolint defsWithUnderscore] pinvSelfApply compactPinvSelfMul selfPinvStep1
attribute [nolint defsWithUnderscore] selfPinvScaleDiag selfPinvNormalizedLower selfPinvStep2
attribute [nolint defsWithUnderscore] selfPinvFactor selfPinvPrep selfPinvApplyStep1
attribute [nolint defsWithUnderscore] selfPinvApply compactSelfPinvMul

end Papers.arxiv_2511_12855
