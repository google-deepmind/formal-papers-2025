module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anup Kushwaha, Indibar Debnath, Om Prakash,
   Patrick Solé, "Classification of LCD and self-dual codes over a finite non-unital local
   ring", arXiv:2501.03016 (v3), https://arxiv.org/abs/2501.03016. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_03016.CodeBasic

import Mathlib.Tactic.Ring

/-!
# Left and Right Duals, Monomial Equivalence, and Distance Invariance over $E_p$

This module develops duality and equivalence notions for left $E_p$-linear codes:

- `epInner`, `leftDual`, `rightDual`: the inner product
  $\langle \boldsymbol{x}, \boldsymbol{y} \rangle = \sum_j x_j y_j$, left dual $C^{\perp_L}$,
  and right dual $C^{\perp_R}$, together with their exact residue/torsion descriptions:
  $C^{\perp_L} = r \mathrm{Res}(C)^\perp \oplus t \mathrm{Res}(C)^\perp$ and
  $C^{\perp_R} = r \mathrm{Tor}(C)^\perp \oplus t \mathbb{F}_p^\iota$.
- `natCard_mul_natCard_leftDual`, `natCard_mul_natCard_rightDual`,
  `natCard_mul_natCard_leftDual_inf_rightDual`: cardinality relations for dual codes.
- `IsEpMonomialMatrix`, `IsEpMonomialEquivalent`, `IsEpPermutationEquivalent`: monomial and
  permutation equivalence over $E_p$, their coincidence over $E_2$, and invariance of code
  cardinality and minimum Hamming distance.

## Source correspondence

- Section 2 (`Classification_of_LCD_and_self-dual_codes_over_a_finite_non-unital_local_ring.tex`,
  lines 134–138, 162–172): minimum Hamming distance, inner product, and left and right duals.
- Section 3
  (`Classification_of_LCD_and_self-dual_codes_over_a_finite_non-unital_local_ring.tex`,
  lines 261–275): monomial equivalence over $E_p$ and equivalence with permutation equivalence
  over $E_2$.
-/

public section

namespace Papers.arxiv_2501_03016

open TauCeti

namespace EpCode

section PrivateSumHelpers

private theorem fst_sum {p : ℕ} {κ : Type*} (s : Finset κ) (f : κ → Ep p) :
    (∑ j ∈ s, f j).fst = ∑ j ∈ s, (f j).fst := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private theorem snd_sum {p : ℕ} {κ : Type*} (s : Finset κ) (f : κ → Ep p) :
    (∑ j ∈ s, f j).snd = ∑ j ∈ s, (f j).snd := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

end PrivateSumHelpers

section Duals

variable {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι]

/-- Euclidean-type inner product $\langle \boldsymbol{x}, \boldsymbol{y} \rangle = \sum_j x_j y_j$
on $E_p^\iota$. -/
def epInner (x y : ι → Ep p) : Ep p :=
  ∑ j : ι, x j * y j

omit [NeZero p] in
/-- Reduction of the inner product via $x_j y_j = \alpha(y_j) x_j$. -/
theorem epInner_eq_sum_alpha_smul (x y : ι → Ep p) :
    epInner x y = ∑ j : ι, Ep.alpha p (y j) • x j := by
  simp only [epInner, Ep.mul_eq_alpha_smul]

/-- Left dual $C^{\perp_L} = \{ \boldsymbol{z} \in E_p^\iota \mid \forall \boldsymbol{w} \in C,
\langle \boldsymbol{z}, \boldsymbol{w} \rangle = 0 \}$. -/
def leftDual (C : EpCode p ι) : EpCode p ι where
  carrier := { z | ∀ w ∈ C, epInner z w = 0 }
  zero_mem' := fun _ _ ↦ by simp [epInner]
  add_mem' := fun hz₁ hz₂ w hw ↦ by
    have h1 := hz₁ w hw
    have h2 := hz₂ w hw
    simp only [epInner, Pi.add_apply, add_mul, Finset.sum_add_distrib] at h1 h2 ⊢
    rw [h1, h2, add_zero]
  neg_mem' := fun hz w hw ↦ by
    have h1 := hz w hw
    simp only [epInner, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at h1 ⊢
    rw [h1, neg_zero]
  smul_mem' := fun e z hz w hw ↦ by
    have hsum : epInner (fun i ↦ e * z i) w = e * epInner z w := by
      simp only [epInner, Finset.mul_sum, mul_assoc]
    rw [hsum, hz w hw, mul_zero]

omit [NeZero p] in
theorem mem_leftDual_iff {C : EpCode p ι} {z : ι → Ep p} :
    z ∈ leftDual C ↔ ∀ w ∈ C, epInner z w = 0 := Iff.rfl

/-- Right dual $C^{\perp_R} = \{ \boldsymbol{z} \in E_p^\iota \mid \forall \boldsymbol{w} \in C,
\langle \boldsymbol{w}, \boldsymbol{z} \rangle = 0 \}$. -/
def rightDual (C : EpCode p ι) : EpCode p ι where
  carrier := { z | ∀ w ∈ C, epInner w z = 0 }
  zero_mem' := fun _ _ ↦ by simp [epInner]
  add_mem' := fun hz₁ hz₂ w hw ↦ by
    have h1 := hz₁ w hw
    have h2 := hz₂ w hw
    simp only [epInner, Pi.add_apply, mul_add, Finset.sum_add_distrib] at h1 h2 ⊢
    rw [h1, h2, add_zero]
  neg_mem' := fun hz w hw ↦ by
    have h1 := hz w hw
    simp only [epInner, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h1 ⊢
    rw [h1, neg_zero]
  smul_mem' := fun e z hz w hw ↦ by
    have hsum : epInner w (fun i ↦ e * z i) = Ep.alpha p e • epInner w z := by
      simp only [epInner, Ep.mul_eq_alpha_smul, Ep.alpha_smul, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (Ep.alpha p (z j)), mul_smul]
    rw [hsum, hz w hw, smul_zero]

omit [NeZero p] in
theorem mem_rightDual_iff {C : EpCode p ι} {z : ι → Ep p} :
    z ∈ rightDual C ↔ ∀ w ∈ C, epInner w z = 0 := Iff.rfl

/-- Characterization of $C^{\perp_L}$ in terms of $\mathrm{Res}(C)^\perp$:
$\boldsymbol{z} \in C^{\perp_L}$ iff $\alpha(\boldsymbol{z}), \beta(\boldsymbol{z}) \in
\mathrm{Res}(C)^\perp$. -/
theorem mem_leftDual_iff_alpha_beta {C : EpCode p ι} {z : ι → Ep p} :
    z ∈ leftDual C ↔
      (fun i ↦ Ep.alpha p (z i)) ∈ (resCode C).euclideanDual ∧
      (fun i ↦ Ep.beta p (z i)) ∈ (resCode C).euclideanDual := by
  rw [mem_leftDual_iff, Submodule.mem_euclideanDual', Submodule.mem_euclideanDual']
  constructor
  · intro hz
    refine ⟨?_, ?_⟩ <;> intro u hu
    · rcases mem_resCode_iff.mp hu with ⟨w, hw, rfl⟩
      have h0 := congrArg (Ep.alpha p) (hz w hw)
      simp only [epInner_eq_sum_alpha_smul, map_sum, Ep.alpha_smul, map_zero] at h0
      simpa [dotProduct, mul_comm] using h0
    · rcases mem_resCode_iff.mp hu with ⟨w, hw, rfl⟩
      have h0 := congrArg (Ep.beta p) (hz w hw)
      simp only [epInner_eq_sum_alpha_smul, map_sum, map_smul, smul_eq_mul, map_zero] at h0
      simpa [dotProduct, mul_comm] using h0
  · rintro ⟨ha, hb⟩ w hw
    have hw_res : (fun i ↦ Ep.alpha p (w i)) ∈ resCode C := mem_resCode_iff.mpr ⟨w, hw, rfl⟩
    have ha0 : ∑ j : ι, Ep.alpha p (z j) * Ep.alpha p (w j) = 0 := ha _ hw_res
    have hb0 : ∑ j : ι, Ep.beta p (z j) * Ep.alpha p (w j) = 0 := hb _ hw_res
    rw [epInner_eq_sum_alpha_smul]
    ext
    · rw [fst_sum, Ep.zero_fst]
      simp only [Ep.smul_fst]
      have hb_snd : ∑ j : ι, Ep.alpha p (w j) * (z j).snd = 0 := by
        have hb' : -(∑ j : ι, Ep.alpha p (w j) * (z j).snd) = 0 := by
          simpa [Ep.beta_def, Finset.sum_neg_distrib, mul_comm] using hb0
        exact neg_eq_zero.mp hb'
      have hsum : (∑ j : ι, Ep.alpha p (w j) * (z j).fst) +
          (∑ j : ι, Ep.alpha p (w j) * (z j).snd) = 0 := by
        rw [← Finset.sum_add_distrib]
        convert ha0 using 2 with j
        simp only [Ep.alpha_def]
        ring
      rw [hb_snd, add_zero] at hsum
      exact hsum
    · rw [snd_sum, Ep.zero_snd]
      simp only [Ep.smul_snd]
      have hb' : -(∑ j : ι, Ep.alpha p (w j) * (z j).snd) = 0 := by
        simpa [Ep.beta_def, Finset.sum_neg_distrib, mul_comm] using hb0
      exact neg_eq_zero.mp hb'

@[simp] theorem resCode_leftDual (C : EpCode p ι) :
    resCode (leftDual C) = (resCode C).euclideanDual := by
  ext u
  rw [mem_resCode_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (mem_leftDual_iff_alpha_beta.mp hz).1
  · intro hu
    refine ⟨fun i ↦ u i • Ep.rEp p, mem_leftDual_iff_alpha_beta.mpr ⟨?_, ?_⟩, ?_⟩
    · simpa using hu
    · have h0 : (fun i : ι ↦ Ep.beta p (u i • Ep.rEp p)) = 0 := by funext i; simp
      rw [h0]
      exact Submodule.zero_mem _
    · funext i; simp

@[simp] theorem torCode_leftDual (C : EpCode p ι) :
    torCode (leftDual C) = (resCode C).euclideanDual := by
  ext v
  rw [mem_torCode_iff, mem_leftDual_iff_alpha_beta]
  have ha0 : (fun i : ι ↦ Ep.alpha p (v i • Ep.tEp p)) = 0 := by funext i; simp
  have hb : (fun i : ι ↦ Ep.beta p (v i • Ep.tEp p)) = v := by funext i; simp
  rw [ha0, hb]
  exact ⟨fun h ↦ h.2, fun hv ↦ ⟨Submodule.zero_mem _, hv⟩⟩

/-- Characterization of $C^{\perp_R}$ in terms of $\mathrm{Tor}(C)^\perp$: $\boldsymbol{z} \in
C^{\perp_R}$ if and only if $\alpha(\boldsymbol{z}) \in \mathrm{Tor}(C)^\perp$. -/
theorem mem_rightDual_iff_alpha {C : EpCode p ι} {z : ι → Ep p} :
    z ∈ rightDual C ↔ (fun i ↦ Ep.alpha p (z i)) ∈ (torCode C).euclideanDual := by
  rw [mem_rightDual_iff, Submodule.mem_euclideanDual]
  constructor
  · intro hz v hv
    have hv' : (fun i ↦ v i • Ep.tEp p) ∈ C := mem_torCode_iff.mp hv
    have h0 := congrArg (Ep.beta p) (hz (fun i ↦ v i • Ep.tEp p) hv')
    simp only [epInner_eq_sum_alpha_smul, map_sum, map_smul, Ep.beta_tEp, smul_eq_mul, mul_one,
      map_zero] at h0
    simpa [dotProduct, mul_comm] using h0
  · intro ha w hw
    rw [epInner_eq_sum_alpha_smul]
    have ha_res := ha (fun i ↦ Ep.alpha p (w i))
      (resCode_le_torCode C (mem_resCode_iff.mpr ⟨w, hw, rfl⟩))
    have ha_tor := ha (fun i ↦ Ep.beta p (w i)) ((mem_iff_alpha_beta C w).mp hw).2
    simp only [dotProduct] at ha_res ha_tor
    ext
    · rw [fst_sum, Ep.zero_fst]
      have hsum : (∑ j : ι, (Ep.alpha p (z j) • w j).fst) =
          (∑ j : ι, Ep.alpha p (w j) * Ep.alpha p (z j)) +
          (∑ j : ι, Ep.beta p (w j) * Ep.alpha p (z j)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Ep.smul_fst, Ep.alpha_def, Ep.beta_def]
        ring
      rw [hsum, ha_res, ha_tor, add_zero]
    · rw [snd_sum, Ep.zero_snd]
      have hsum : (∑ j : ι, (Ep.alpha p (z j) • w j).snd) =
          -(∑ j : ι, Ep.beta p (w j) * Ep.alpha p (z j)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Ep.smul_snd, Ep.beta_def]
        ring
      rw [hsum, ha_tor, neg_zero]

@[simp] theorem resCode_rightDual (C : EpCode p ι) :
    resCode (rightDual C) = (torCode C).euclideanDual := by
  ext u
  rw [mem_resCode_iff]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact mem_rightDual_iff_alpha.mp hz
  · intro hu
    refine ⟨fun i ↦ u i • Ep.rEp p, mem_rightDual_iff_alpha.mpr ?_, by funext i; simp⟩
    simpa using hu

@[simp] theorem torCode_rightDual (C : EpCode p ι) :
    torCode (rightDual C) = ⊤ := by
  ext v
  simp only [Submodule.mem_top, iff_true, mem_torCode_iff, mem_rightDual_iff_alpha (C := C)]
  have ha0 : (fun i : ι ↦ Ep.alpha p (v i • Ep.tEp p)) = 0 := by funext i; simp
  rw [ha0]
  exact Submodule.zero_mem _

end Duals

section DualCardinality

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

/-- Cardinality product $|C| \cdot |C^{\perp_L}| = p^{2n + m_2}$. -/
theorem natCard_mul_natCard_leftDual (C : EpCode p ι) :
    Nat.card C * Nat.card (leftDual C) =
      p ^ (2 * Fintype.card ι +
        (Module.finrank (ZMod p) (torCode C) - Module.finrank (ZMod p) (resCode C))) := by
  have hle : Module.finrank (ZMod p) (resCode C) ≤ Module.finrank (ZMod p) (torCode C) :=
    Submodule.finrank_mono (resCode_le_torCode C)
  have hsum := Submodule.finrank_add_finrank_euclideanDual (resCode C)
  have hdual : Nat.card (leftDual C) =
      p ^ (2 * (Fintype.card ι - Module.finrank (ZMod p) (resCode C))) := by
    rw [natCard_eq_mul, resCode_leftDual, torCode_leftDual,
      Module.natCard_eq_pow_finrank (K := ZMod p), Nat.card_zmod, ← pow_add]
    congr 1
    omega
  rw [natCard_eq_pow, hdual, ← pow_add]
  congr 1
  omega

/-- Cardinality product $|C| \cdot |C^{\perp_R}| = p^{2n + m_1}$. -/
theorem natCard_mul_natCard_rightDual (C : EpCode p ι) :
    Nat.card C * Nat.card (rightDual C) =
      p ^ (2 * Fintype.card ι + Module.finrank (ZMod p) (resCode C)) := by
  have hle : Module.finrank (ZMod p) (resCode C) ≤ Module.finrank (ZMod p) (torCode C) :=
    Submodule.finrank_mono (resCode_le_torCode C)
  have hsum := Submodule.finrank_add_finrank_euclideanDual (torCode C)
  have hdual : Nat.card (rightDual C) =
      p ^ (2 * Fintype.card ι - Module.finrank (ZMod p) (torCode C)) := by
    rw [natCard_eq_mul, resCode_rightDual, torCode_rightDual,
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := (torCode C).euclideanDual),
      Module.natCard_eq_pow_finrank (K := ZMod p) (V := (⊤ : LinearCode (ZMod p) ι)),
      Nat.card_zmod, ← pow_add, finrank_top, Module.finrank_fintype_fun_eq_card]
    congr 1
    omega
  rw [natCard_eq_pow, hdual, ← pow_add]
  congr 1
  omega

/-- Cardinality product $|C| \cdot |C^{\perp_L} \cap C^{\perp_R}| = p^{2n}$ for every
$E_p$-linear code $C$. -/
theorem natCard_mul_natCard_leftDual_inf_rightDual (C : EpCode p ι) :
    Nat.card C * Nat.card (leftDual C ⊓ rightDual C : EpCode p ι) = p ^ (2 * Fintype.card ι) := by
  have hres : resCode (leftDual C ⊓ rightDual C) = (torCode C).euclideanDual := by
    ext u
    rw [mem_resCode_iff]
    constructor
    · rintro ⟨z, ⟨_, hzR⟩, rfl⟩
      exact mem_rightDual_iff_alpha.mp hzR
    · intro hu
      have hu_res : u ∈ (resCode C).euclideanDual :=
        Submodule.euclideanDual_antitone (resCode_le_torCode C) hu
      refine ⟨fun i ↦ u i • Ep.rEp p, ⟨?_, ?_⟩, by funext i; simp⟩
      · change (fun i ↦ u i • Ep.rEp p) ∈ leftDual C
        rw [mem_leftDual_iff_alpha_beta]
        refine ⟨by simpa using hu_res, ?_⟩
        have h0 : (fun i : ι ↦ Ep.beta p (u i • Ep.rEp p)) = 0 := by funext i; simp
        rw [h0]
        exact Submodule.zero_mem _
      · change (fun i ↦ u i • Ep.rEp p) ∈ rightDual C
        rw [mem_rightDual_iff_alpha]
        simpa using hu
  have htor : torCode (leftDual C ⊓ rightDual C) = (resCode C).euclideanDual := by
    ext v
    rw [mem_torCode_iff, mem_inf, mem_leftDual_iff_alpha_beta, mem_rightDual_iff_alpha]
    have ha0 : (fun i : ι ↦ Ep.alpha p (v i • Ep.tEp p)) = 0 := by funext i; simp
    have hb : (fun i : ι ↦ Ep.beta p (v i • Ep.tEp p)) = v := by funext i; simp
    rw [ha0, hb]
    exact ⟨fun h ↦ h.1.2, fun hv ↦ ⟨⟨Submodule.zero_mem _, hv⟩, Submodule.zero_mem _⟩⟩
  have hle : Module.finrank (ZMod p) (resCode C) ≤ Module.finrank (ZMod p) (torCode C) :=
    Submodule.finrank_mono (resCode_le_torCode C)
  have hsum1 := Submodule.finrank_add_finrank_euclideanDual (resCode C)
  have hsum2 := Submodule.finrank_add_finrank_euclideanDual (torCode C)
  rw [natCard_eq_pow, natCard_eq_mul, hres, htor,
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := (torCode C).euclideanDual),
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := (resCode C).euclideanDual),
    Nat.card_zmod, ← pow_add, ← pow_add]
  congr 1
  omega

end DualCardinality

section MonomialAndPermutation

variable {p : ℕ} [NeZero p] {ι κ : Type*}

/-- Monomial matrix over $E_p$: each row and each column contains a unique non-zero-divisor
entry ($m \in E_p \setminus J$, i.e. $\alpha(m) \neq 0$) and zeros elsewhere. -/
def IsEpMonomialMatrix (M : Matrix ι κ (Ep p)) : Prop :=
  (∀ i : ι, ∀ j : κ, M i j ≠ 0 → Ep.alpha p (M i j) ≠ 0) ∧
  (∀ i : ι, ∃! j : κ, M i j ≠ 0) ∧
  (∀ j : κ, ∃! i : ι, M i j ≠ 0)

/-- Two $E_p$-linear codes $C_1$ and $C_2$ are monomial equivalent over $E_p$ if $C_1 = C_2 M$
for some monomial matrix $M$ over $E_p$. -/
def IsEpMonomialEquivalent [Fintype κ] (C₁ : EpCode p ι) (C₂ : EpCode p κ) : Prop :=
  ∃ M : Matrix κ ι (Ep p), IsEpMonomialMatrix M ∧
    (C₁ : Set (ι → Ep p)) = { Matrix.vecMul x M | x ∈ C₂ }

/-- Two $E_p$-linear codes $C_1$ and $C_2$ are permutation equivalent if $C_1$ is obtained from
$C_2$ by a coordinate permutation. -/
def IsEpPermutationEquivalent (C₁ : EpCode p ι) (C₂ : EpCode p κ) : Prop :=
  ∃ e : κ ≃ ι, (C₁ : Set (ι → Ep p)) = { x ∘ e.symm | x ∈ C₂ }

/-- Explicit monomial map
$(x_i)_{i \in \kappa} \mapsto (u_{e^{-1}(j)} x_{e^{-1}(j)})_{j \in \iota}$
induced by a monomial matrix over $E_p$. -/
@[expose] def epMonomialAction (u : κ → (ZMod p)ˣ) (e : κ ≃ ι) (x : κ → Ep p) : ι → Ep p :=
  fun j ↦ (u (e.symm j) : ZMod p) • x (e.symm j)

omit [NeZero p] in
@[simp] theorem epMonomialAction_apply (u : κ → (ZMod p)ˣ) (e : κ ≃ ι) (x : κ → Ep p) (j : ι) :
    epMonomialAction u e x j = (u (e.symm j) : ZMod p) • x (e.symm j) := rfl

omit [NeZero p] in
theorem epMonomialAction_injective (u : κ → (ZMod p)ˣ) (e : κ ≃ ι) :
    Function.Injective (epMonomialAction u e) := by
  intro x y h
  funext i
  have hj := congrFun h (e i)
  simp only [epMonomialAction_apply, Equiv.symm_apply_apply] at hj
  have hinv := congrArg ((↑(u i)⁻¹ : ZMod p) • ·) hj
  simpa [← mul_smul] using hinv

omit [NeZero p] in
theorem hammingDist_epMonomialAction [Fintype ι] [Fintype κ]
    (u : κ → (ZMod p)ˣ) (e : κ ≃ ι) (x y : κ → Ep p) :
    hammingDist (epMonomialAction u e x) (epMonomialAction u e y) = hammingDist x y := by
  simp only [hammingDist]
  refine Finset.card_bij (fun j _ ↦ e.symm j) ?_ ?_ ?_
  · intro j hj
    have hj' : epMonomialAction u e x j ≠ epMonomialAction u e y j := (Finset.mem_filter.mp hj).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
    exact fun hxy ↦ hj' (by simp only [epMonomialAction_apply, hxy])
  · intro j₁ _ j₂ _ h
    exact e.symm.injective h
  · intro i hi
    have hi' : x i ≠ y i := (Finset.mem_filter.mp hi).2
    refine ⟨e i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
    simp only [epMonomialAction_apply, Equiv.symm_apply_apply]
    intro h
    have hinv := congrArg ((↑(u i)⁻¹ : ZMod p) • ·) h
    simp only [← mul_smul, Units.inv_mul, one_smul] at hinv
    exact hi' hinv

omit [NeZero p] in
/-- Characterization of monomial equivalence over $E_p$ via coordinate scaling by units
$u_i \in \mathbb{F}_p^\times$ and a coordinate bijection $e : \kappa \simeq \iota$. -/
theorem isEpMonomialEquivalent_iff_exists_units_equiv [Fact p.Prime] [Finite ι] [Fintype κ]
    (C₁ : EpCode p ι) (C₂ : EpCode p κ) :
    IsEpMonomialEquivalent C₁ C₂ ↔
      ∃ (u : κ → (ZMod p)ˣ) (e : κ ≃ ι),
        (C₁ : Set (ι → Ep p)) = epMonomialAction u e '' (C₂ : Set (κ → Ep p)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  constructor
  · rintro ⟨M, ⟨hunit, hrow, hcol⟩, hset⟩
    choose f hf using hrow
    choose g hg using hcol
    have hfg : ∀ i : κ, g (f i) = i := fun i ↦ ((hg (f i)).2 i (hf i).1).symm
    have hgf : ∀ j : ι, f (g j) = j := fun j ↦ ((hf (g j)).2 j (hg j).1).symm
    let e : κ ≃ ι := ⟨f, g, hfg, hgf⟩
    let u : κ → (ZMod p)ˣ := fun i ↦ Units.mk0 (Ep.alpha p (M i (f i))) (hunit i (f i) (hf i).1)
    refine ⟨u, e, ?_⟩
    rw [hset]
    ext y
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Set.mem_image]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    have hvec : Matrix.vecMul x M = epMonomialAction u e x := by
      funext j
      simp only [Matrix.vecMul, dotProduct, epMonomialAction_apply]
      rw [Finset.sum_eq_single (e.symm j)]
      · rw [Ep.mul_eq_alpha_smul]
        have hM : Ep.alpha p (M (e.symm j) j) = (u (e.symm j) : ZMod p) := by
          dsimp [u, e]
          have h1 : M (g j) j = M (g j) (f (g j)) := by
            conv_lhs => rw [← hgf j]
            rw [hfg]
          rw [h1]
        rw [hM]
      · intro i _ hi
        have hne : M i j = 0 := by
          by_contra h0
          exact hi ((hg j).2 i h0)
        rw [hne, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rw [hvec, eq_comm]
  · rintro ⟨u, e, hset⟩
    let M : Matrix κ ι (Ep p) :=
      Matrix.of fun i j ↦ if j = e i then (u i : ZMod p) • Ep.rEp p else 0
    refine ⟨M, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro i j hne
      by_cases hj : j = e i
      · subst hj
        simp [M]
      · simp [M, hj] at hne
    · intro i
      refine ⟨e i, ?_, ?_⟩
      · simp only [M, Matrix.of_apply, ↓reduceIte]
        intro h0
        have h1 : (u i : ZMod p) = 0 := by
          have := congrArg Ep.fst h0
          simp at this
        exact (u i).ne_zero h1
      · intro j hj
        by_contra hne
        simp [M, hne] at hj
    · intro j
      refine ⟨e.symm j, ?_, ?_⟩
      · simp only [M, Matrix.of_apply, Equiv.apply_symm_apply, ↓reduceIte]
        intro h0
        have h1 : (u (e.symm j) : ZMod p) = 0 := by
          have := congrArg Ep.fst h0
          simp at this
        exact (u (e.symm j)).ne_zero h1
      · intro i hi
        by_contra hne
        have hjne : j ≠ e i := fun h ↦ hne (e.symm_apply_eq.mpr h).symm
        simp [M, hjne] at hi
    · rw [hset]
      ext y
      simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
      refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
      have hvec : Matrix.vecMul x M = epMonomialAction u e x := by
        funext j
        simp only [Matrix.vecMul, dotProduct, epMonomialAction_apply, M, Matrix.of_apply]
        rw [Finset.sum_eq_single (e.symm j)]
        · simp
        · intro i _ hi
          have hjne : j ≠ e i := fun h ↦ hi (e.symm_apply_eq.mpr h).symm
          simp [hjne]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      rw [hvec, eq_comm]

/-- Over $E_2$, monomial equivalence and permutation equivalence coincide. -/
theorem isEpMonomialEquivalent_iff_isEpPermutationEquivalent_of_two [Finite ι] [Fintype κ]
    (C₁ : EpCode 2 ι) (C₂ : EpCode 2 κ) :
    IsEpMonomialEquivalent C₁ C₂ ↔ IsEpPermutationEquivalent C₁ C₂ := by
  rw [isEpMonomialEquivalent_iff_exists_units_equiv]
  constructor
  · rintro ⟨u, e, hset⟩
    refine ⟨e, ?_⟩
    rw [hset]
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, Set.mem_ofPred_eq]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    have h1 : ∀ i, u i = 1 := fun i ↦ Subsingleton.elim (u i) 1
    have hact : epMonomialAction u e x = x ∘ e.symm := by
      funext j
      simp [epMonomialAction_apply, h1]
    rw [hact, eq_comm]
  · rintro ⟨e, hset⟩
    refine ⟨fun _ ↦ 1, e, ?_⟩
    rw [hset]
    ext y
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Set.mem_image]
    refine exists_congr fun x ↦ and_congr_right fun _ ↦ ?_
    have hact : epMonomialAction (fun _ : κ ↦ (1 : (ZMod 2)ˣ)) e x = x ∘ e.symm := by
      funext j
      simp [epMonomialAction_apply]
    rw [hact, eq_comm]

omit [NeZero p] in
/-- Monomial equivalence over $E_p$ preserves code cardinality. -/
theorem IsEpMonomialEquivalent.card_eq [Fact p.Prime] [Finite ι] [Fintype κ]
    {C₁ : EpCode p ι} {C₂ : EpCode p κ} (h : IsEpMonomialEquivalent C₁ C₂) :
    Nat.card C₁ = Nat.card C₂ := by
  rcases (isEpMonomialEquivalent_iff_exists_units_equiv C₁ C₂).mp h with ⟨u, e, hset⟩
  have hbij : Set.BijOn (epMonomialAction u e) (C₂ : Set (κ → Ep p)) (C₁ : Set (ι → Ep p)) := by
    rw [hset]
    exact (epMonomialAction_injective u e).injOn.bijOn_image
  exact (Nat.card_congr hbij.equiv).symm

omit [NeZero p] in
/-- Monomial equivalence over $E_p$ preserves minimum Hamming distance. -/
theorem IsEpMonomialEquivalent.hammingMinDist_eq [Fact p.Prime] [Fintype ι] [Fintype κ]
    {C₁ : EpCode p ι} {C₂ : EpCode p κ} (h : IsEpMonomialEquivalent C₁ C₂) :
    Set.hammingMinDist (C₁ : Set (ι → Ep p)) = Set.hammingMinDist (C₂ : Set (κ → Ep p)) := by
  classical
  rcases (isEpMonomialEquivalent_iff_exists_units_equiv C₁ C₂).mp h with ⟨u, e, hset⟩
  rw [hset]
  exact Set.hammingMinDist_image (epMonomialAction u e)
    fun x _ y _ _ ↦ hammingDist_epMonomialAction u e x y

end MonomialAndPermutation

end EpCode

end Papers.arxiv_2501_03016
