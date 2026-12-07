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

public import Papers.arxiv_2501_03016.LCDCodes
public import PaperLib.InformationTheory.Coding.AlmostMDS

/-!
# MDS and AMDS LCD Codes over $E_p$

This module formalizes Subsection 3.1 of `arXiv:2501.03016` (theoretical results and helpers):

- Singleton bound (`epSingletonBound`, `epSingletonBound_holds`), `IsEpMDS`, and `IsEpAMDS` for
  $E_p$-linear codes.
- `thm13` (`IsFreeEpCode.isEpMDS_iff_resCode`, `IsFreeEpCode.isEpAMDS_iff_resCode`):
  characterization of free MDS and AMDS codes over $E_p$ via their residue codes over
  $\mathbb{F}_p$.
- `cor1` (`IsLeftLCD.isEpMDS_iff_resCode`, `IsLeftLCD.isEpAMDS_iff_resCode`): characterization of
  MDS and AMDS $E_p$-LCD codes via $\mathbb{F}_p$-LCD MDS and AMDS residue codes.
- Examples 3 and 4 (`example_nonFree_mds_amds_counterexamples`): non-free $E_2$-linear codes whose
  residue codes are MDS or AMDS while the $E_2$-codes are neither MDS nor AMDS.
- Enumeration theorem for MDS and AMDS $E_p$-LCD codes (`natCard_mdsLeftLCDWithDistQuotient_eq`,
  `natCard_amdsLeftLCDWithDistQuotient_eq`).

## Source correspondence

- Subsection 3.1
  (`Classification_of_LCD_and_self-dual_codes_over_a_finite_non-unital_local_ring.tex`,
  lines 445–509): Definitions of Singleton bound, MDS, and AMDS codes over $E_p$; Theorem
  `thm13`, Corollary `cor1`, Examples 3–4, and MDS/AMDS LCD enumeration theorem.

## Formalization Notes

- `IsEpMDS` and `IsEpAMDS` include the non-degeneracy guard `C ≠ ⊥` (lines 454–456 of `.tex`
  implicitly consider nonzero $(n, M, d)$-codes). This matches `TauCeti.IsMDS` and
  `TauCeti.IsAMDS` and guards Lean's totalization `Set.hammingMinDist ⊥ = 0`: without `C ≠ ⊥`,
  at length $n = 0$ the zero code `⊥` would satisfy $|⊥| = 1 = |E_p|^{0 - 0}$ while
  `¬ TauCeti.IsAMDS (⊥ : LinearCode (ZMod p) (Fin 0))`, invalidating `thm13`.
-/

public section

namespace Papers.arxiv_2501_03016

open scoped Matrix

open TauCeti

namespace EpCode

section SingletonMDSAndAMDSDefs

variable {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι]

/-- Singleton bound (Subsection 3.1, line 466): an $E_p$-linear code $C$ of length $|\iota|$ and
minimum distance $d$ satisfies $|C| \le |E_p|^{|\iota| - d + 1}$. -/
def epSingletonBound (C : EpCode p ι) : Prop :=
  Nat.card C ≤ Fintype.card (Ep p) ^
    (Fintype.card ι - Set.hammingMinDist (C : Set (ι → Ep p)) + 1)

/-- The Singleton bound holds for every $E_p$-linear code. -/
theorem epSingletonBound_holds (C : EpCode p ι) : epSingletonBound C := by
  classical
  rw [epSingletonBound]
  by_cases hnt : (C : Set (ι → Ep p)).Nontrivial
  · exact Set.natCard_le_pow_card_sub_hammingMinDist_add_one hnt
  · have hsub : (C : Set (ι → Ep p)).Subsingleton := by
      intro x hx y hy
      by_contra hne
      exact hnt ⟨x, hx, y, hy, hne⟩
    have hsubC : Subsingleton C := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ Subtype.ext (hsub hx hy)⟩
    have hneC : Nonempty C := ⟨⟨0, C.zero_mem⟩⟩
    have hcard : Nat.card C = 1 := @Nat.card_unique C hneC hsubC
    rw [hcard]
    exact Nat.one_le_pow _ _ Fintype.card_pos

/-- An $E_p$-linear code $C$ is Maximum Distance Separable (MDS) if $C \neq \bot$ and
$|C| = |E_p|^{|\iota| - d(C) + 1}$. -/
def IsEpMDS (C : EpCode p ι) : Prop :=
  C ≠ ⊥ ∧ Nat.card C = Fintype.card (Ep p) ^
    (Fintype.card ι - Set.hammingMinDist (C : Set (ι → Ep p)) + 1)

theorem isEpMDS_iff (C : EpCode p ι) :
    IsEpMDS C ↔ C ≠ ⊥ ∧ Nat.card C = Fintype.card (Ep p) ^
      (Fintype.card ι - Set.hammingMinDist (C : Set (ι → Ep p)) + 1) := by rfl

theorem IsEpMDS.ne_bot {C : EpCode p ι} (h : IsEpMDS C) : C ≠ ⊥ := h.1

/-- An $E_p$-linear code $C$ is Almost MDS (AMDS) if $C \neq \bot$ and
$|C| = |E_p|^{|\iota| - d(C)}$. -/
def IsEpAMDS (C : EpCode p ι) : Prop :=
  C ≠ ⊥ ∧ Nat.card C = Fintype.card (Ep p) ^
    (Fintype.card ι - Set.hammingMinDist (C : Set (ι → Ep p)))

theorem isEpAMDS_iff (C : EpCode p ι) :
    IsEpAMDS C ↔ C ≠ ⊥ ∧ Nat.card C = Fintype.card (Ep p) ^
      (Fintype.card ι - Set.hammingMinDist (C : Set (ι → Ep p))) := by rfl

theorem IsEpAMDS.ne_bot {C : EpCode p ι} (h : IsEpAMDS C) : C ≠ ⊥ := h.1

end SingletonMDSAndAMDSDefs

section SingletonMDSAndAMDS

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

/-- Theorem `thm13` of the paper (MDS case): a free $E_p$-linear code $C$ is MDS over $E_p$ if and
only if its residue code $\mathrm{Res}(C)$ is MDS over $\mathbb{F}_p$. -/
theorem IsFreeEpCode.isEpMDS_iff_resCode
    {C : EpCode p ι} (hfree : IsFreeEpCode C) :
    IsEpMDS C ↔ TauCeti.IsMDS (resCode C) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [IsEpMDS, TauCeti.isMDS_def (resCode C), ← resCode_ne_bot_iff_of_isFree hfree]
  refine and_congr_right fun hres_ne ↦ ?_
  have hCne : C ≠ ⊥ := (resCode_ne_bot_iff_of_isFree hfree).mp hres_ne
  rw [natCard_eq_pow, Ep.card_eq, ← pow_mul, Nat.pow_right_inj hp,
    hfree.hammingMinDist_eq_resCode hCne]
  have hdim : Module.finrank (ZMod p) (torCode C) = Module.finrank (ZMod p) (resCode C) := by
    rw [← (isFreeEpCode_iff C).mp hfree]
  have hdle : Set.hammingMinDist (resCode C : Set (ι → ZMod p)) ≤ Fintype.card ι :=
    Set.hammingMinDist_le_card
  omega

/-- Theorem `thm13` of the paper (AMDS case): a free $E_p$-linear code $C$ is AMDS over $E_p$ if
and only if its residue code $\mathrm{Res}(C)$ is AMDS over $\mathbb{F}_p$. -/
theorem IsFreeEpCode.isEpAMDS_iff_resCode
    {C : EpCode p ι} (hfree : IsFreeEpCode C) :
    IsEpAMDS C ↔ TauCeti.IsAMDS (resCode C) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [IsEpAMDS, TauCeti.isAMDS_def (resCode C), ← resCode_ne_bot_iff_of_isFree hfree]
  refine and_congr_right fun hres_ne ↦ ?_
  have hCne : C ≠ ⊥ := (resCode_ne_bot_iff_of_isFree hfree).mp hres_ne
  rw [natCard_eq_pow, Ep.card_eq, ← pow_mul, Nat.pow_right_inj hp,
    hfree.hammingMinDist_eq_resCode hCne]
  have hdim : Module.finrank (ZMod p) (torCode C) = Module.finrank (ZMod p) (resCode C) := by
    rw [← (isFreeEpCode_iff C).mp hfree]
  have hdle : Set.hammingMinDist (resCode C : Set (ι → ZMod p)) ≤ Fintype.card ι :=
    Set.hammingMinDist_le_card
  omega

/-- Corollary `cor1` of the paper (MDS case): an $E_p$-LCD code $C$ is MDS if and only if its
residue code is an MDS $\mathbb{F}_p$-LCD code. -/
theorem IsLeftLCD.isEpMDS_iff_resCode
    {C : EpCode p ι} (hC : IsLeftLCD C) :
    IsEpMDS C ↔ (resCode C).IsLCD ∧ TauCeti.IsMDS (resCode C) := by
  have hres_lcd : (resCode C).IsLCD := (isLeftLCD_iff_isFree_and_resCode_isLCD C).mp hC |>.2
  rw [hC.isFreeEpCode.isEpMDS_iff_resCode]
  exact ⟨fun h ↦ ⟨hres_lcd, h⟩, fun h ↦ h.2⟩

/-- Corollary `cor1` of the paper (AMDS case): an $E_p$-LCD code $C$ is AMDS if and only if its
residue code is an AMDS $\mathbb{F}_p$-LCD code. -/
theorem IsLeftLCD.isEpAMDS_iff_resCode
    {C : EpCode p ι} (hC : IsLeftLCD C) :
    IsEpAMDS C ↔ (resCode C).IsLCD ∧ TauCeti.IsAMDS (resCode C) := by
  have hres_lcd : (resCode C).IsLCD := (isLeftLCD_iff_isFree_and_resCode_isLCD C).mp hC |>.2
  rw [hC.isFreeEpCode.isEpAMDS_iff_resCode]
  exact ⟨fun h ↦ ⟨hres_lcd, h⟩, fun h ↦ h.2⟩

end SingletonMDSAndAMDS

section NonFreeCounterexamplesAndEnumeration

/-- Printed $4 \times 4$ generator matrix $G_{E_2}$ for Example 3 (lines 500–506). -/
def example3GenMatrix : Matrix (Fin 4) (Fin 4) (Ep 2) :=
  Matrix.of ![
    ![Ep.rEp 2, Ep.rEp 2, Ep.rEp 2, Ep.rEp 2],
    ![Ep.tEp 2, 0, 0, Ep.tEp 2],
    ![0, Ep.tEp 2, 0, Ep.tEp 2],
    ![0, 0, Ep.tEp 2, Ep.tEp 2]]

/-- Defining equation for `example3GenMatrix`. -/
theorem example3_genMatrix_eq :
    example3GenMatrix = Matrix.of ![
      ![Ep.rEp 2, Ep.rEp 2, Ep.rEp 2, Ep.rEp 2],
      ![Ep.tEp 2, 0, 0, Ep.tEp 2],
      ![0, Ep.tEp 2, 0, Ep.tEp 2],
      ![0, 0, Ep.tEp 2, Ep.tEp 2]] := by rfl

/-- Examples 3 and 4 of the paper (lines 498–519):
- Example 3: $C \le E_2^4$ generated by `example3GenMatrix` ($r (1,1,1,1)$ and
  $t (e_i + e_4)$ for $i = 1,2,3$) is non-free, $\mathrm{Res}(C)$ is a $(4, 2, 4)$ binary MDS code,
  whereas $|C| = 16 \neq 64 = |E_2|^{4 - 2 + 1}$, so $C$ is not MDS.
- Example 4: $C = \{000, r0r, s0s, t0t, 0t0, rtr, sts, ttt\} \le E_2^3$ is non-free,
  $\mathrm{Res}(C)$ is a $(3, 2, 2)$ binary AMDS code, whereas $|C| = 8 \neq 16 =
  |E_2|^{3 - 1}$, so $C$ is not AMDS. -/
theorem example_nonFree_mds_amds_counterexamples :
    let res₃ : LinearCode (ZMod 2) (Fin 4) :=
      (Matrix.of ![![(1 : ZMod 2), 1, 1, 1]]).generatedBy
    let tor₃ : LinearCode (ZMod 2) (Fin 4) :=
      (Matrix.of ![![(1 : ZMod 2), 1, 1, 1], ![1, 0, 0, 1], ![0, 1, 0, 1],
        ![0, 0, 1, 1]]).generatedBy
    let C₃ : EpCode 2 (Fin 4) := ofResTor res₃ tor₃ (by
      intro x hx
      rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
      refine Matrix.mem_generatedBy_iff.mpr ⟨![a 0, 0, 0, 0], ?_⟩
      ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four])
    let res₄ : LinearCode (ZMod 2) (Fin 3) :=
      (Matrix.of ![![(1 : ZMod 2), 0, 1]]).generatedBy
    let tor₄ : LinearCode (ZMod 2) (Fin 3) :=
      (Matrix.of ![![(1 : ZMod 2), 0, 1], ![0, 1, 0]]).generatedBy
    let C₄ : EpCode 2 (Fin 3) := ofResTor res₄ tor₄ (by
      intro x hx
      rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
      refine Matrix.mem_generatedBy_iff.mpr ⟨![a 0, 0], ?_⟩
      ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two])
    (C₃.IsGeneratorMatrix example3GenMatrix ∧ ¬ IsFreeEpCode C₃ ∧
      TauCeti.IsMDS (resCode C₃) ∧ Nat.card C₃ = 16 ∧ ¬ IsEpMDS C₃) ∧
    (¬ IsFreeEpCode C₄ ∧ TauCeti.IsAMDS (resCode C₄) ∧ Nat.card C₄ = 8 ∧ ¬ IsEpAMDS C₄) := by
  intro res₃ tor₃ C₃ res₄ tor₄ C₄
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by revert z; decide
  constructor
  · have hres₃ : resCode C₃ = res₃ := resCode_ofResTor _ _ _
    have htor₃ : torCode C₃ = tor₃ := torCode_ofResTor _ _ _
    have hrow₃ : ∀ k : Fin 4, example3GenMatrix.row k ∈ C₃ := by
      intro k
      rw [mem_iff_alpha_beta, hres₃, htor₃, example3_genMatrix_eq]
      fin_cases k
      · refine ⟨Matrix.mem_generatedBy_iff.mpr ⟨![1], ?_⟩,
            Matrix.mem_generatedBy_iff.mpr ⟨0, ?_⟩⟩ <;>
          (ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct])
      · refine ⟨Matrix.mem_generatedBy_iff.mpr ⟨0, ?_⟩,
            Matrix.mem_generatedBy_iff.mpr ⟨![0, 1, 0, 0], ?_⟩⟩ <;>
          (ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four])
      · refine ⟨Matrix.mem_generatedBy_iff.mpr ⟨0, ?_⟩,
            Matrix.mem_generatedBy_iff.mpr ⟨![0, 0, 1, 0], ?_⟩⟩ <;>
          (ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four])
      · refine ⟨Matrix.mem_generatedBy_iff.mpr ⟨0, ?_⟩,
            Matrix.mem_generatedBy_iff.mpr ⟨![0, 0, 0, 1], ?_⟩⟩ <;>
          (ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four])
    have hgen₃ : C₃.IsGeneratorMatrix example3GenMatrix := by
      refine isGeneratorMatrix_of_zmod_sum hrow₃ fun x hxC ↦ ?_
      rcases (mem_iff_alpha_beta C₃ x).mp hxC with ⟨ha, hb⟩
      rw [hres₃] at ha; rw [htor₃] at hb
      rcases Matrix.mem_generatedBy_iff.mp ha with ⟨a, ha_eq⟩
      rcases Matrix.mem_generatedBy_iff.mp hb with ⟨b, hb_eq⟩
      refine ⟨![a 0, b 0 + b 1, b 0 + b 2, b 0 + b 3], ?_⟩
      funext j
      rw [Ep.tAdic_decomp (x j), ← congrFun ha_eq j, ← congrFun hb_eq j,
        example3_genMatrix_eq]
      simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Finset.sum_apply, Pi.smul_apply, Matrix.row_apply, Matrix.of_apply]
      fin_cases j
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      · have h3 : (3 : ZMod 2) = 1 := by decide
        have hcoeff : b 0 + b 1 + b 2 + b 3 =
            b 0 + b 1 + (b 0 + b 2) + (b 0 + b 3) := by
          calc b 0 + b 1 + b 2 + b 3
              = 3 * b 0 + b 1 + b 2 + b 3 := by rw [h3, one_mul]
            _ = b 0 + b 1 + (b 0 + b 2) + (b 0 + b 3) := by ring
        have hsep : a 0 • Ep.rEp 2 + (b 0 + b 1 + b 2 + b 3) • Ep.tEp 2 =
            a 0 • Ep.rEp 2 + (b 0 + b 1) • Ep.tEp 2 + (b 0 + b 2) • Ep.tEp 2 +
              (b 0 + b 3) • Ep.tEp 2 := by
          rw [hcoeff, add_smul, add_smul]
          abel
        simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_four] using hsep
    have hnotFree₃ : ¬ IsFreeEpCode C₃ := by
      rw [isFreeEpCode_iff, hres₃, htor₃]
      intro h
      have hmem : (![(1 : ZMod 2), 0, 0, 1]) ∈ res₃ := by
        rw [h]
        refine Matrix.mem_generatedBy_iff.mpr ⟨![0, 1, 0, 0], ?_⟩
        ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      rcases Matrix.mem_generatedBy_iff.mp hmem with ⟨a, ha⟩
      have h0 : a 0 = 1 := by simpa [Matrix.vecMul, dotProduct] using congrFun ha 0
      have h1 : a 0 = 0 := by simpa [Matrix.vecMul, dotProduct] using congrFun ha 1
      rw [h0] at h1
      exact one_ne_zero h1
    have hdim_res₃ : Module.finrank (ZMod 2) res₃ = 1 := by
      have hlin : LinearIndependent (ZMod 2)
          (Matrix.of ![![(1 : ZMod 2), 1, 1, 1]]).row :=
        Fintype.linearIndependent_iff.mpr fun g hg i ↦ by revert g i; decide
      have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy _) hlin).symm
      rwa [Fintype.card_fin] at h
    have hdim_tor₃ : Module.finrank (ZMod 2) tor₃ = 3 := by
      let B : Matrix (Fin 3) (Fin 4) (ZMod 2) :=
        Matrix.of ![![(1 : ZMod 2), 0, 0, 1], ![0, 1, 0, 1], ![0, 0, 1, 1]]
      have htor_eq : tor₃ = B.generatedBy := by
        apply le_antisymm
        · rw [Matrix.generatedBy_le_iff]
          intro r
          fin_cases r
          · refine Matrix.mem_generatedBy_iff.mpr ⟨![1, 1, 1], ?_⟩
            ext j; fin_cases j <;> decide
          · refine Matrix.mem_generatedBy_iff.mpr ⟨![1, 0, 0], ?_⟩
            ext j; fin_cases j <;> simp [B, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
          · refine Matrix.mem_generatedBy_iff.mpr ⟨![0, 1, 0], ?_⟩
            ext j; fin_cases j <;> simp [B, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
          · refine Matrix.mem_generatedBy_iff.mpr ⟨![0, 0, 1], ?_⟩
            ext j; fin_cases j <;> simp [B, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
        · rw [Matrix.generatedBy_le_iff]
          intro r
          fin_cases r
          · exact Matrix.mem_generatedBy_iff.mpr ⟨![0, 1, 0, 0], by
              ext j; fin_cases j <;> simp [B, Matrix.vecMul, dotProduct, Fin.sum_univ_four]⟩
          · exact Matrix.mem_generatedBy_iff.mpr ⟨![0, 0, 1, 0], by
              ext j; fin_cases j <;> simp [B, Matrix.vecMul, dotProduct, Fin.sum_univ_four]⟩
          · exact Matrix.mem_generatedBy_iff.mpr ⟨![0, 0, 0, 1], by
              ext j; fin_cases j <;> simp [B, Matrix.vecMul, dotProduct, Fin.sum_univ_four]⟩
      rw [htor_eq]
      have hlin : LinearIndependent (ZMod 2) B.row :=
        Fintype.linearIndependent_iff.mpr fun g hg i ↦ by revert g i; decide
      have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy B) hlin).symm
      rwa [Fintype.card_fin] at h
    have hcard₃ : Nat.card C₃ = 16 := by
      rw [natCard_eq_pow, hres₃, htor₃, hdim_res₃, hdim_tor₃]
      norm_num
    have hd_res₃ : Set.hammingMinDist (res₃ : Set (Fin 4 → ZMod 2)) = 4 := by
      apply le_antisymm
      · have hmem : (![(1 : ZMod 2), 1, 1, 1]) ∈ res₃ :=
          Matrix.mem_generatedBy_iff.mpr ⟨![1], by
            ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct]⟩
        have hne0 : (![(1 : ZMod 2), 1, 1, 1]) ≠ 0 := by
          intro h; have := congrFun h 0; simp at this
        calc Set.hammingMinDist (res₃ : Set (Fin 4 → ZMod 2))
            ≤ hammingNorm (![(1 : ZMod 2), 1, 1, 1]) :=
              Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem res₃) hmem hne0
          _ = 4 := by decide
      · have hne_bot : res₃ ≠ ⊥ := by
          intro hbot
          have hmem : (![(1 : ZMod 2), 1, 1, 1]) ∈ res₃ :=
            Matrix.mem_generatedBy_iff.mpr ⟨![1], by
              ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct]⟩
          rw [hbot, Submodule.mem_bot] at hmem
          have := congrFun hmem 0; simp at this
        refine (Set.le_hammingMinDist_iff_hammingNorm (E := res₃.toAddSubgroup)
          (fun h ↦ hne_bot (Submodule.toAddSubgroup_injective h)) (d := 4)).mpr ?_
        intro u hu hu0
        rcases Matrix.mem_generatedBy_iff.mp hu with ⟨a, rfl⟩
        have ha0 : a 0 = 1 := by
          rcases hz2 (a 0) with h0 | h1
          · exfalso; apply hu0; ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, h0]
          · exact h1
        have hall : (Finset.univ.filter fun i : Fin 4 ↦
            Matrix.vecMul a (Matrix.of ![![(1 : ZMod 2), 1, 1, 1]]) i ≠ 0) = Finset.univ := by
          ext j; fin_cases j <;> simp [Matrix.vecHead, ha0]
        rw [hammingNorm, hall, Finset.card_univ, Fintype.card_fin]
    have hmds_res₃ : TauCeti.IsMDS (resCode C₃) := by
      rw [hres₃, TauCeti.isMDS_def]
      refine ⟨?_, ?_⟩
      · intro hbot
        have h1 : Module.finrank (ZMod 2) (⊥ : LinearCode (ZMod 2) (Fin 4)) = 1 :=
          hbot ▸ hdim_res₃
        simp at h1
      · rw [hdim_res₃, hd_res₃, Fintype.card_fin]
    have hd₃ : Set.hammingMinDist (C₃ : Set (Fin 4 → Ep 2)) = 2 := by
      let w : Fin 4 → Ep 2 := ![Ep.tEp 2, 0, 0, Ep.tEp 2]
      have hw_mem : w ∈ C₃ := by
        rw [mem_iff_alpha_beta, hres₃, htor₃]
        refine ⟨Matrix.mem_generatedBy_iff.mpr ⟨0, by
            ext j; fin_cases j <;> simp [w, Matrix.vecMul, dotProduct]⟩,
          Matrix.mem_generatedBy_iff.mpr ⟨![0, 1, 0, 0], ?_⟩⟩
        ext j; fin_cases j <;> simp [w, Matrix.vecMul, dotProduct, Fin.sum_univ_four]
      have ht2_ne : Ep.tEp 2 ≠ 0 := by intro h; have := congrArg Ep.snd h; simp at this
      have hw_ne : w ≠ 0 := by intro h; exact ht2_ne (congrFun h 0)
      have hw_norm : hammingNorm w = 2 := by
        have hflt : (Finset.univ.filter fun i : Fin 4 ↦ w i ≠ 0) = {0, 3} := by
          ext i; fin_cases i <;> simp [w, ht2_ne]
        rw [hammingNorm, hflt]; decide
      apply le_antisymm
      · exact (Set.hammingMinDist_le_hammingNorm C₃.zero_mem hw_mem hw_ne).trans hw_norm.le
      · have hcarrier : (C₃.toZModSubmodule.toAddSubgroup : Set (Fin 4 → Ep 2)) =
            (C₃ : Set (Fin 4 → Ep 2)) := Set.ext fun x ↦ mem_toZModSubmodule
        rw [← hcarrier]
        refine (Set.le_hammingMinDist_iff_hammingNorm (E := C₃.toZModSubmodule.toAddSubgroup)
          (fun h ↦ by
            have h0 : w ∈ C₃.toZModSubmodule.toAddSubgroup := mem_toZModSubmodule.mpr hw_mem
            rw [h, AddSubgroup.mem_bot] at h0
            exact hw_ne h0) (d := 2)).mpr ?_
        intro x hx hx0
        have hxC : x ∈ C₃ := mem_toZModSubmodule.mp hx
        rcases (mem_iff_alpha_beta C₃ x).mp hxC with ⟨ha, hb⟩
        rw [hres₃] at ha; rw [htor₃] at hb
        rcases Matrix.mem_generatedBy_iff.mp ha with ⟨a, ha_eq⟩
        rcases Matrix.mem_generatedBy_iff.mp hb with ⟨b, hb_eq⟩
        by_cases ha0 : a 0 = 1
        · have hall : (Finset.univ.filter fun i : Fin 4 ↦ x i ≠ 0) = Finset.univ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, iff_true]
            intro hj0
            have h1 := congrArg (Ep.alpha 2) hj0
            have h2 := congrFun ha_eq j
            have hax : Ep.alpha 2 (x j) = 1 := by
              rw [← h2]
              fin_cases j <;> simp [Matrix.vecHead, ha0]
            rw [hax] at h1
            simp at h1
          rw [hammingNorm, hall, Finset.card_univ, Fintype.card_fin]
          norm_num
        · have ha0' : a 0 = 0 := (hz2 (a 0)).resolve_right ha0
          have ha_zero : ∀ j : Fin 4, Ep.alpha 2 (x j) = 0 := by
            intro j; rw [← congrFun ha_eq j]; fin_cases j <;> simp [Matrix.vecHead, ha0']
          have hcard_ge : ∃ i j : Fin 4, i ≠ j ∧ x i ≠ 0 ∧ x j ≠ 0 := by
            by_contra hno
            push Not at hno
            have hx_sub : ∀ i j : Fin 4, x i ≠ 0 → x j ≠ 0 → i = j := by
              intro i j hi hj
              by_contra hij
              exact hj (hno i j hij hi)
            have hsum_zero : ∑ j : Fin 4, Ep.beta 2 (x j) = 0 := by
              rw [Fin.sum_univ_four, ← congrFun hb_eq 0, ← congrFun hb_eq 1,
                ← congrFun hb_eq 2, ← congrFun hb_eq 3]
              simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_four, Fin.isValue,
                Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
              have h4 : (4 : ZMod 2) = 0 := by decide
              have h2 : (2 : ZMod 2) = 0 := by decide
              calc (b 0 * 1 + b 1 * 1 + b 2 * 0 + b 3 * 0) +
                  (b 0 * 1 + b 1 * 0 + b 2 * 1 + b 3 * 0) +
                  (b 0 * 1 + b 1 * 0 + b 2 * 0 + b 3 * 1) +
                  (b 0 * 1 + b 1 * 1 + b 2 * 1 + b 3 * 1)
                  = b 0 * 4 + b 1 * 2 + b 2 * 2 + b 3 * 2 := by ring
                _ = 0 := by rw [h4, h2]; simp
            have huniq : ∀ i : Fin 4, x i ≠ 0 → ∀ j : Fin 4, j ≠ i → x j = 0 := by
              intro i hi j hji; by_contra hj; exact hji (hx_sub j i hj hi)
            have hx_all0 : x = 0 := by
              funext i
              by_cases hi : x i = 0
              · exact hi
              · exfalso
                have hbi0 : Ep.beta 2 (x i) = 0 := by
                  rw [← hsum_zero]
                  symm
                  refine Finset.sum_eq_single i ?_ (fun hm ↦ False.elim (hm (Finset.mem_univ i)))
                  intro j _ hji
                  rw [huniq i hi j hji]
                  simp
                apply hi
                rw [Ep.tAdic_decomp (x i), ha_zero i, hbi0]; simp
            exact hx0 hx_all0
          rcases hcard_ge with ⟨i, j, hij, hi, hj⟩
          have hsub : ({i, j} : Finset (Fin 4)) ⊆ Finset.univ.filter fun k : Fin 4 ↦ x k ≠ 0 := by
            intro k hk
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            rcases hk with rfl | rfl <;> assumption
          calc 2 = ({i, j} : Finset (Fin 4)).card := (Finset.card_pair hij).symm
            _ ≤ hammingNorm x := Finset.card_le_card hsub
    refine ⟨hgen₃, hnotFree₃, hmds_res₃, hcard₃, ?_⟩
    rintro ⟨_, hmds⟩
    rw [hcard₃, Ep.card_eq, hd₃, Fintype.card_fin] at hmds
    norm_num at hmds
  · have hres₄ : resCode C₄ = res₄ := resCode_ofResTor _ _ _
    have htor₄ : torCode C₄ = tor₄ := torCode_ofResTor _ _ _
    have hnotFree₄ : ¬ IsFreeEpCode C₄ := by
      rw [isFreeEpCode_iff, hres₄, htor₄]
      intro h
      have hmem : (![(0 : ZMod 2), 1, 0]) ∈ res₄ := by
        rw [h]
        refine Matrix.mem_generatedBy_iff.mpr ⟨![0, 1], ?_⟩
        ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      rcases Matrix.mem_generatedBy_iff.mp hmem with ⟨a, ha⟩
      have h0 : a 0 = 0 := by simpa [Matrix.vecMul, dotProduct] using congrFun ha 0
      have h1 : a 0 = 1 := by simpa [Matrix.vecMul, dotProduct] using congrFun ha 1
      rw [h0] at h1
      exact zero_ne_one h1
    have hdim_res₄ : Module.finrank (ZMod 2) res₄ = 1 := by
      have hlin : LinearIndependent (ZMod 2)
          (Matrix.of ![![(1 : ZMod 2), 0, 1]]).row :=
        Fintype.linearIndependent_iff.mpr fun g hg i ↦ by revert g i; decide
      have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy _) hlin).symm
      rwa [Fintype.card_fin] at h
    have hdim_tor₄ : Module.finrank (ZMod 2) tor₄ = 2 := by
      have hlin : LinearIndependent (ZMod 2)
          (Matrix.of ![![(1 : ZMod 2), 0, 1], ![0, 1, 0]]).row :=
        Fintype.linearIndependent_iff.mpr fun g hg i ↦ by revert g i; decide
      have h := (TauCeti.LinearCode.card_eq_finrank_of_isGeneratorMatrix_of_linearIndependent
        (Matrix.isGeneratorMatrix_generatedBy _) hlin).symm
      rwa [Fintype.card_fin] at h
    have hcard₄ : Nat.card C₄ = 8 := by
      rw [natCard_eq_pow, hres₄, htor₄, hdim_res₄, hdim_tor₄]
      norm_num
    have hd_res₄ : Set.hammingMinDist (res₄ : Set (Fin 3 → ZMod 2)) = 2 := by
      apply le_antisymm
      · have hmem : (![(1 : ZMod 2), 0, 1]) ∈ res₄ :=
          Matrix.mem_generatedBy_iff.mpr ⟨![1], by
            ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct]⟩
        have hne0 : (![(1 : ZMod 2), 0, 1]) ≠ 0 := by
          intro h; have := congrFun h 0; simp at this
        calc Set.hammingMinDist (res₄ : Set (Fin 3 → ZMod 2))
            ≤ hammingNorm (![(1 : ZMod 2), 0, 1]) :=
              Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem res₄) hmem hne0
          _ = 2 := by decide
      · have hne_bot : res₄ ≠ ⊥ := by
          intro hbot
          have hmem : (![(1 : ZMod 2), 0, 1]) ∈ res₄ :=
            Matrix.mem_generatedBy_iff.mpr ⟨![1], by
              ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct]⟩
          rw [hbot, Submodule.mem_bot] at hmem
          have := congrFun hmem 0; simp at this
        refine (Set.le_hammingMinDist_iff_hammingNorm (E := res₄.toAddSubgroup)
          (fun h ↦ hne_bot (Submodule.toAddSubgroup_injective h)) (d := 2)).mpr ?_
        intro u hu hu0
        rcases Matrix.mem_generatedBy_iff.mp hu with ⟨a, rfl⟩
        have ha0 : a 0 = 1 := by
          rcases hz2 (a 0) with h0 | h1
          · exfalso; apply hu0; ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, h0]
          · exact h1
        have hsub : ({0, 2} : Finset (Fin 3)) ⊆
            Finset.univ.filter fun i : Fin 3 ↦
              Matrix.vecMul a (Matrix.of ![![(1 : ZMod 2), 0, 1]]) i ≠ 0 := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hi with rfl | rfl <;> simp [Matrix.vecHead, ha0]
        calc 2 = ({0, 2} : Finset (Fin 3)).card := by decide
          _ ≤ hammingNorm (Matrix.vecMul a (Matrix.of ![![(1 : ZMod 2), 0, 1]])) :=
            Finset.card_le_card hsub
    have hamds_res₄ : TauCeti.IsAMDS (resCode C₄) := by
      rw [hres₄, TauCeti.isAMDS_def]
      refine ⟨?_, ?_⟩
      · intro hbot
        have h1 : Module.finrank (ZMod 2) (⊥ : LinearCode (ZMod 2) (Fin 3)) = 1 :=
          hbot ▸ hdim_res₄
        simp at h1
      · rw [hdim_res₄, hd_res₄, Fintype.card_fin]
    have hd₄ : Set.hammingMinDist (C₄ : Set (Fin 3 → Ep 2)) = 1 := by
      let w : Fin 3 → Ep 2 := ![0, Ep.tEp 2, 0]
      have hw_mem : w ∈ C₄ := by
        rw [mem_iff_alpha_beta, hres₄, htor₄]
        refine ⟨Matrix.mem_generatedBy_iff.mpr ⟨0, by
            ext j; fin_cases j <;> simp [w, Matrix.vecMul, dotProduct]⟩,
          Matrix.mem_generatedBy_iff.mpr ⟨![0, 1], ?_⟩⟩
        ext j; fin_cases j <;> simp [w, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
      have ht2_ne : Ep.tEp 2 ≠ 0 := by intro h; have := congrArg Ep.snd h; simp at this
      have hw_ne : w ≠ 0 := by intro h; exact ht2_ne (congrFun h 1)
      have hw_norm : hammingNorm w = 1 := by
        have hflt : (Finset.univ.filter fun i : Fin 3 ↦ w i ≠ 0) = {1} := by
          ext i; fin_cases i <;> simp [w, ht2_ne]
        rw [hammingNorm, hflt, Finset.card_singleton]
      apply le_antisymm
      · exact (Set.hammingMinDist_le_hammingNorm C₄.zero_mem hw_mem hw_ne).trans hw_norm.le
      · rw [Nat.succ_le_iff, Set.hammingMinDist_pos_iff]
        exact ⟨0, C₄.zero_mem, w, hw_mem, hw_ne.symm⟩
    refine ⟨hnotFree₄, hamds_res₄, hcard₄, ?_⟩
    rintro ⟨_, hamds⟩
    rw [hcard₄, Ep.card_eq, hd₄, Fintype.card_fin] at hamds
    norm_num at hamds

/-- Monomial equivalence over $E_p$ is reflexive. -/
theorem IsEpMonomialEquivalent.refl {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    (C : EpCode p ι) : IsEpMonomialEquivalent C C := by
  rw [isEpMonomialEquivalent_iff_exists_units_equiv]
  refine ⟨fun _ ↦ 1, Equiv.refl ι, ?_⟩
  ext x
  have hid : ∀ z : ι → Ep p,
      epMonomialAction (fun _ : ι ↦ (1 : (ZMod p)ˣ)) (Equiv.refl ι) z = z := by
    intro z
    funext i
    simp [epMonomialAction_apply]
  simp only [SetLike.mem_coe, Set.mem_image]
  exact ⟨fun hx ↦ ⟨x, hx, hid x⟩, fun ⟨y, hy, hyx⟩ ↦ by rw [hid y] at hyx; exact hyx ▸ hy⟩

/-- Monomial equivalence over $E_p$ is symmetric. -/
theorem IsEpMonomialEquivalent.symm {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {B C : EpCode p ι} (h : IsEpMonomialEquivalent B C) : IsEpMonomialEquivalent C B := by
  rw [isEpMonomialEquivalent_iff_exists_units_equiv] at h ⊢
  rcases h with ⟨u, e, hset⟩
  let u' : ι → (ZMod p)ˣ := fun k ↦ (u (e.symm k))⁻¹
  have hinv : ∀ y : ι → Ep p, epMonomialAction u' e.symm (epMonomialAction u e y) = y := by
    intro y
    funext i
    simp only [u', epMonomialAction_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
      ← mul_smul]
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  refine ⟨u', e.symm, ?_⟩
  ext y
  simp only [SetLike.mem_coe, Set.mem_image]
  constructor
  · intro hyC
    have hxB : epMonomialAction u e y ∈ (B : Set (ι → Ep p)) := by
      rw [hset]
      exact ⟨y, hyC, rfl⟩
    exact ⟨epMonomialAction u e y, hxB, hinv y⟩
  · rintro ⟨x, hxB, rfl⟩
    have hx_im : x ∈ epMonomialAction u e '' (C : Set (ι → Ep p)) := hset ▸ hxB
    rcases hx_im with ⟨y, hyC, rfl⟩
    rwa [hinv y]

/-- Monomial equivalence over $E_p$ is transitive. -/
theorem IsEpMonomialEquivalent.trans {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {A B C : EpCode p ι} (h1 : IsEpMonomialEquivalent A B) (h2 : IsEpMonomialEquivalent B C) :
    IsEpMonomialEquivalent A C := by
  rw [isEpMonomialEquivalent_iff_exists_units_equiv] at h1 h2 ⊢
  rcases h1 with ⟨u₁, e₁, h1⟩
  rcases h2 with ⟨u₂, e₂, h2⟩
  refine ⟨fun i ↦ u₁ (e₂ i) * u₂ i, e₂.trans e₁, ?_⟩
  rw [h1, h2, ← Set.image_comp]
  congr 1
  funext x j
  simp only [Function.comp_apply, epMonomialAction_apply, Equiv.symm_trans_apply,
    Equiv.apply_symm_apply, Units.val_mul, mul_smul]

/-- `Setoid` of MDS $E_p$-LCD codes of length `ι` and minimum distance `d` modulo monomial
equivalence over $E_p$. -/
def mdsLeftLCDWithDistSetoid (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Setoid { C : EpCode p ι //
      IsLeftLCD C ∧ IsEpMDS C ∧ Set.hammingMinDist (C : Set (ι → Ep p)) = d } where
  r B C := IsEpMonomialEquivalent B.1 C.1
  iseqv :=
    { refl := fun C ↦ show IsEpMonomialEquivalent C.1 C.1 from
        IsEpMonomialEquivalent.refl C.1
      symm := fun {_B C} h ↦ show IsEpMonomialEquivalent C.1 _ from
        IsEpMonomialEquivalent.symm h
      trans := fun {A _B C} h1 h2 ↦ show IsEpMonomialEquivalent A.1 C.1 from
        IsEpMonomialEquivalent.trans h1 h2 }

/-- `Setoid` of MDS $\mathbb{F}_p$-LCD codes of length `ι` and minimum distance `d` modulo monomial
equivalence over $\mathbb{F}_p$. -/
def mdsFpLCDWithDistSetoid (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Setoid { D : LinearCode (ZMod p) ι //
      D.IsLCD ∧ TauCeti.IsMDS D ∧ Set.hammingMinDist (D : Set (ι → ZMod p)) = d } where
  r D₁ D₂ := TauCeti.IsMonomialEquivalent D₁.1 D₂.1
  iseqv :=
    { refl := fun D ↦ TauCeti.IsMonomialEquivalent.refl D.1
      symm := fun h ↦ h.symm
      trans := fun h1 h2 ↦ h1.trans h2 }

/-- `Setoid` of AMDS $E_p$-LCD codes of length `ι` and minimum distance `d` modulo monomial
equivalence over $E_p$. -/
def amdsLeftLCDWithDistSetoid (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Setoid { C : EpCode p ι //
      IsLeftLCD C ∧ IsEpAMDS C ∧ Set.hammingMinDist (C : Set (ι → Ep p)) = d } where
  r B C := IsEpMonomialEquivalent B.1 C.1
  iseqv :=
    { refl := fun C ↦ show IsEpMonomialEquivalent C.1 C.1 from
        IsEpMonomialEquivalent.refl C.1
      symm := fun {_B C} h ↦ show IsEpMonomialEquivalent C.1 _ from
        IsEpMonomialEquivalent.symm h
      trans := fun {A _B C} h1 h2 ↦ show IsEpMonomialEquivalent A.1 C.1 from
        IsEpMonomialEquivalent.trans h1 h2 }

/-- `Setoid` of AMDS $\mathbb{F}_p$-LCD codes of length `ι` and minimum distance `d` modulo
monomial equivalence over $\mathbb{F}_p$. -/
def amdsFpLCDWithDistSetoid (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Setoid { D : LinearCode (ZMod p) ι //
      D.IsLCD ∧ TauCeti.IsAMDS D ∧ Set.hammingMinDist (D : Set (ι → ZMod p)) = d } where
  r D₁ D₂ := TauCeti.IsMonomialEquivalent D₁.1 D₂.1
  iseqv :=
    { refl := fun D ↦ TauCeti.IsMonomialEquivalent.refl D.1
      symm := fun h ↦ h.symm
      trans := fun h1 h2 ↦ h1.trans h2 }

/-- Bijection between monomial equivalence classes of MDS $E_p$-LCD codes of length `ι` with
minimum distance `d` and those of MDS $\mathbb{F}_p$-LCD codes of length `ι` with minimum
distance `d`. -/
def mdsLeftLCDWithDistQuotientEquiv (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Quotient (mdsLeftLCDWithDistSetoid p ι d) ≃ Quotient (mdsFpLCDWithDistSetoid p ι d) where
  toFun := Quotient.map
    (fun ⟨C, hLCD, hMDS, hd⟩ ↦ ⟨resCode C,
      (isLeftLCD_iff_isFree_and_resCode_isLCD C).mp hLCD |>.2,
      hLCD.isFreeEpCode.isEpMDS_iff_resCode.mp hMDS, by
        rw [← hd]
        exact (hLCD.isFreeEpCode.hammingMinDist_eq_resCode hMDS.1).symm⟩)
    (fun B C h ↦ by
      change TauCeti.IsMonomialEquivalent (resCode B.1) (resCode C.1)
      exact (isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        B.2.1.isFreeEpCode C.2.1.isFreeEpCode).mp h)
  invFun := Quotient.map
    (fun ⟨D, hLCD, hMDS, hd⟩ ↦ ⟨ofResTor D D le_rfl,
      ⟨(isLeftLCD_iff_isFree_and_resCode_isLCD (ofResTor D D le_rfl)).mpr
        ⟨isFreeEpCode_ofResTor D, by simpa [resCode_ofResTor] using hLCD⟩,
        (isFreeEpCode_ofResTor D).isEpMDS_iff_resCode.mpr
          (by simpa [resCode_ofResTor] using hMDS), by
          have hCne : ofResTor D D le_rfl ≠ ⊥ :=
            (resCode_ne_bot_iff_of_isFree (isFreeEpCode_ofResTor D)).mp
              (by simpa [resCode_ofResTor] using ((TauCeti.isMDS_def D).mp hMDS).1)
          rw [(isFreeEpCode_ofResTor D).hammingMinDist_eq_resCode hCne,
            resCode_ofResTor, hd]⟩⟩)
    (fun D₁ D₂ h ↦ by
      change IsEpMonomialEquivalent (ofResTor D₁.1 D₁.1 le_rfl) (ofResTor D₂.1 D₂.1 le_rfl)
      exact (isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        (isFreeEpCode_ofResTor D₁.1) (isFreeEpCode_ofResTor D₂.1)).mpr
        (by simpa [resCode_ofResTor] using (show TauCeti.IsMonomialEquivalent D₁.1 D₂.1 from h)))
  left_inv q := by
    induction q using Quotient.ind with
    | _ C =>
      apply Quotient.sound
      change IsEpMonomialEquivalent (ofResTor (resCode C.1) (resCode C.1) le_rfl) C.1
      have hfree := C.2.1.isFreeEpCode
      have heq : ofResTor (resCode C.1) (resCode C.1) le_rfl = C.1 := by
        ext x
        change x ∈ ofResTor (resCode C.1) (resCode C.1) le_rfl ↔ x ∈ C.1
        rw [mem_iff_alpha_beta, mem_iff_alpha_beta, resCode_ofResTor, torCode_ofResTor,
          ← (isFreeEpCode_iff C.1).mp hfree]
      rw [heq]
      exact IsEpMonomialEquivalent.refl C.1
  right_inv q := by
    induction q using Quotient.ind with
    | _ D =>
      apply Quotient.sound
      change TauCeti.IsMonomialEquivalent (resCode (ofResTor D.1 D.1 le_rfl)) D.1
      rw [resCode_ofResTor]
      exact TauCeti.IsMonomialEquivalent.refl D.1

/-- Bijection between monomial equivalence classes of AMDS $E_p$-LCD codes of length `ι` with
minimum distance `d` and those of AMDS $\mathbb{F}_p$-LCD codes of length `ι` with minimum
distance `d`. -/
def amdsLeftLCDWithDistQuotientEquiv (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Quotient (amdsLeftLCDWithDistSetoid p ι d) ≃ Quotient (amdsFpLCDWithDistSetoid p ι d) where
  toFun := Quotient.map
    (fun ⟨C, hLCD, hAMDS, hd⟩ ↦ ⟨resCode C,
      (isLeftLCD_iff_isFree_and_resCode_isLCD C).mp hLCD |>.2,
      hLCD.isFreeEpCode.isEpAMDS_iff_resCode.mp hAMDS, by
        rw [← hd]
        exact (hLCD.isFreeEpCode.hammingMinDist_eq_resCode hAMDS.1).symm⟩)
    (fun B C h ↦ by
      change TauCeti.IsMonomialEquivalent (resCode B.1) (resCode C.1)
      exact (isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        B.2.1.isFreeEpCode C.2.1.isFreeEpCode).mp h)
  invFun := Quotient.map
    (fun ⟨D, hLCD, hAMDS, hd⟩ ↦ ⟨ofResTor D D le_rfl,
      ⟨(isLeftLCD_iff_isFree_and_resCode_isLCD (ofResTor D D le_rfl)).mpr
        ⟨isFreeEpCode_ofResTor D, by simpa [resCode_ofResTor] using hLCD⟩,
        (isFreeEpCode_ofResTor D).isEpAMDS_iff_resCode.mpr
          (by simpa [resCode_ofResTor] using hAMDS), by
          have hCne : ofResTor D D le_rfl ≠ ⊥ :=
            (resCode_ne_bot_iff_of_isFree (isFreeEpCode_ofResTor D)).mp
              (by simpa [resCode_ofResTor] using ((TauCeti.isAMDS_def D).mp hAMDS).1)
          rw [(isFreeEpCode_ofResTor D).hammingMinDist_eq_resCode hCne,
            resCode_ofResTor, hd]⟩⟩)
    (fun D₁ D₂ h ↦ by
      change IsEpMonomialEquivalent (ofResTor D₁.1 D₁.1 le_rfl) (ofResTor D₂.1 D₂.1 le_rfl)
      exact (isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        (isFreeEpCode_ofResTor D₁.1) (isFreeEpCode_ofResTor D₂.1)).mpr
        (by simpa [resCode_ofResTor] using (show TauCeti.IsMonomialEquivalent D₁.1 D₂.1 from h)))
  left_inv q := by
    induction q using Quotient.ind with
    | _ C =>
      apply Quotient.sound
      change IsEpMonomialEquivalent (ofResTor (resCode C.1) (resCode C.1) le_rfl) C.1
      have hfree := C.2.1.isFreeEpCode
      have heq : ofResTor (resCode C.1) (resCode C.1) le_rfl = C.1 := by
        ext x
        change x ∈ ofResTor (resCode C.1) (resCode C.1) le_rfl ↔ x ∈ C.1
        rw [mem_iff_alpha_beta, mem_iff_alpha_beta, resCode_ofResTor, torCode_ofResTor,
          ← (isFreeEpCode_iff C.1).mp hfree]
      rw [heq]
      exact IsEpMonomialEquivalent.refl C.1
  right_inv q := by
    induction q using Quotient.ind with
    | _ D =>
      apply Quotient.sound
      change TauCeti.IsMonomialEquivalent (resCode (ofResTor D.1 D.1 le_rfl)) D.1
      rw [resCode_ofResTor]
      exact TauCeti.IsMonomialEquivalent.refl D.1

/-- Theorem (Subsection 3.1, line 522, MDS case): the number of monomial inequivalent MDS
$E_p$-LCD codes of length `ι` with minimum distance `d` equals that of MDS $\mathbb{F}_p$-LCD
codes of the same length and minimum distance. -/
theorem natCard_mdsLeftLCDWithDistQuotient_eq
    (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Nat.card (Quotient (mdsLeftLCDWithDistSetoid p ι d)) =
      Nat.card (Quotient (mdsFpLCDWithDistSetoid p ι d)) :=
  Nat.card_congr (mdsLeftLCDWithDistQuotientEquiv p ι d)

/-- Theorem (Subsection 3.1, line 522, AMDS case): the number of monomial inequivalent AMDS
$E_p$-LCD codes of length `ι` with minimum distance `d` equals that of AMDS $\mathbb{F}_p$-LCD
codes of the same length and minimum distance. -/
theorem natCard_amdsLeftLCDWithDistQuotient_eq
    (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Nat.card (Quotient (amdsLeftLCDWithDistSetoid p ι d)) =
      Nat.card (Quotient (amdsFpLCDWithDistSetoid p ι d)) :=
  Nat.card_congr (amdsLeftLCDWithDistQuotientEquiv p ι d)

end NonFreeCounterexamplesAndEnumeration

end EpCode

end Papers.arxiv_2501_03016
