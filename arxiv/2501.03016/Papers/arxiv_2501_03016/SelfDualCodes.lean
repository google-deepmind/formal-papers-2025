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

public import Papers.arxiv_2501_03016.MDSLCDCodes

/-!
# Left, Right, and Two-Sided Self-Dual Codes over $E_p$

This module formalizes the theoretical results of Section 4 of `arXiv:2501.03016`:

- `IsLeftSelfDual`, `IsRightSelfDual`, `IsQuasiSelfDual`, `IsTwoSidedSelfDual`: self-duality
  notions for $E_p$-linear codes.
- `thm25` (`isLeftSelfDual_iff_isFree_and_resCode_isSelfDual`): a code over $E_p$ is left
  self-dual if and only if it is free and its residue code is Euclidean self-dual over
  $\mathbb{F}_p$.
- `thm26` (`IsLeftSelfDual.isEpMDS_iff_resCode`, `IsLeftSelfDual.isEpAMDS_iff_resCode`):
  characterization of MDS and AMDS left self-dual codes over $E_p$ via their residue codes.
- Enumeration theorem for MDS and AMDS left self-dual codes
  (`natCard_mdsLeftSelfDualWithDistQuotient_eq`,
  `natCard_amdsLeftSelfDualWithDistQuotient_eq`).
- `isRightSelfDual_iff_eq_tTop`, `not_isEpMDS_of_isRightSelfDual`, and
  `isEpAMDS_iff_card_eq_two_of_isRightSelfDual`: characterization of right self-dual codes as
  $t \mathbb{F}_p^n$, non-existence of MDS right self-dual codes, and characterization of AMDS right
  self-dual codes as length $2$.
- `isQuasiSelfDual_iff_isTwoSidedSelfDual`, `isQuasiSelfDual_iff_resCode_torCode`, `thm21a`
  (`even_card_and_even_m2_of_isEpMDS_or_isEpAMDS_of_isTwoSidedSelfDual`), and
  `not_isEpMDS_of_isTwoSidedSelfDual_of_dist_one`: coincidence of quasi-self-dual and two-sided
  self-dual codes over $E_p$, characterization via $\mathrm{Res}(C) \le \mathrm{Res}(C)^\perp$ and
  $\mathrm{Tor}(C) = \mathrm{Res}(C)^\perp$, evenness of length $n$ and $m_2$ for MDS/AMDS
  self-dual codes, and impossibility of MDS self-dual codes with $d(C) = 1$.

## Source correspondence

- Section 4
  (`Classification_of_LCD_and_self-dual_codes_over_a_finite_non-unital_local_ring.tex`,
  lines 873–1028): definitions of left/right self-dual, QSD, and self-dual codes; `thm25`,
  `thm26`, left self-dual MDS/AMDS enumeration theorem, right self-dual MDS/AMDS theorem, QSD
  $\iff$ self-dual remark, `thm21a`, and $d(C) \neq 1$ theorem.

## Formalization Notes

None for the theoretical theorems in this file (see `Errata.lean` for Table 7's $n = 8$ generator
matrix).
-/

public section

namespace Papers.arxiv_2501_03016

open TauCeti

namespace EpCode

section SelfDualDefs

variable {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι]

/-- An $E_p$-linear code $C$ is left self-dual if $C = C^{\perp_L}$. -/
def IsLeftSelfDual (C : EpCode p ι) : Prop :=
  C = leftDual C

/-- An $E_p$-linear code $C$ is right self-dual if $C = C^{\perp_R}$. -/
def IsRightSelfDual (C : EpCode p ι) : Prop :=
  C = rightDual C

/-- An $E_p$-linear code $C$ of length $|\iota|$ is quasi-self-dual (QSD) if
$C \subseteq C^{\perp_L} \cap C^{\perp_R}$ and $|C| = p^{|\iota|}$. -/
def IsQuasiSelfDual (C : EpCode p ι) : Prop :=
  C ≤ leftDual C ⊓ rightDual C ∧ Nat.card C = p ^ Fintype.card ι

/-- An $E_p$-linear code $C$ is (two-sided) self-dual if $C = C^{\perp_L} \cap C^{\perp_R}$. -/
def IsTwoSidedSelfDual (C : EpCode p ι) : Prop :=
  C = leftDual C ⊓ rightDual C

end SelfDualDefs

section LeftSelfDual

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

/-- Theorem `thm25` of the paper: an $E_p$-linear code $C$ is left self-dual if and only if $C$
is free and its residue code $\mathrm{Res}(C)$ is Euclidean self-dual over $\mathbb{F}_p$. -/
theorem isLeftSelfDual_iff_isFree_and_resCode_isSelfDual (C : EpCode p ι) :
    IsLeftSelfDual C ↔ IsFreeEpCode C ∧ (resCode C).IsSelfDual := by
  constructor
  · intro hC
    have hres_eq : resCode C = resCode (leftDual C) := congrArg resCode hC
    have htor_eq : torCode C = torCode (leftDual C) := congrArg torCode hC
    rw [resCode_leftDual] at hres_eq
    rw [torCode_leftDual] at htor_eq
    refine ⟨?_, ?_⟩
    · rw [isFreeEpCode_iff, hres_eq, htor_eq]
    · rw [Submodule.isSelfDual_iff, hres_eq, Submodule.euclideanDual_euclideanDual]
      exact hres_eq.symm
  · rintro ⟨hfree, hsd⟩
    rw [IsLeftSelfDual]
    ext x
    change x ∈ C ↔ x ∈ leftDual C
    rw [mem_iff_alpha_beta, mem_leftDual_iff_alpha_beta, ← (isFreeEpCode_iff C).mp hfree,
      ← Submodule.isSelfDual_iff.mp hsd]

/-- Every left self-dual $E_p$-linear code is free. -/
theorem IsLeftSelfDual.isFreeEpCode {C : EpCode p ι} (hC : IsLeftSelfDual C) :
    IsFreeEpCode C :=
  ((isLeftSelfDual_iff_isFree_and_resCode_isSelfDual C).mp hC).1

/-- Theorem `thm26` of the paper (MDS case): a left self-dual $E_p$-code $C$ is MDS if and only
if its residue code is an MDS code over $\mathbb{F}_p$. -/
theorem IsLeftSelfDual.isEpMDS_iff_resCode {C : EpCode p ι} (hC : IsLeftSelfDual C) :
    IsEpMDS C ↔ TauCeti.IsMDS (resCode C) :=
  hC.isFreeEpCode.isEpMDS_iff_resCode

/-- Theorem `thm26` of the paper (AMDS case): a left self-dual $E_p$-code $C$ is AMDS if and only
if its residue code is an AMDS code over $\mathbb{F}_p$. -/
theorem IsLeftSelfDual.isEpAMDS_iff_resCode {C : EpCode p ι} (hC : IsLeftSelfDual C) :
    IsEpAMDS C ↔ TauCeti.IsAMDS (resCode C) :=
  hC.isFreeEpCode.isEpAMDS_iff_resCode

private lemma isEpMonomialEquivalent_refl_sd {C : EpCode p ι} :
    IsEpMonomialEquivalent C C := by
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

private lemma isEpMonomialEquivalent_symm_sd {B C : EpCode p ι}
    (h : IsEpMonomialEquivalent B C) : IsEpMonomialEquivalent C B := by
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

private lemma isEpMonomialEquivalent_trans_sd {A B C : EpCode p ι}
    (h1 : IsEpMonomialEquivalent A B) (h2 : IsEpMonomialEquivalent B C) :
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

end LeftSelfDual

section LeftSelfDualQuotients

/-- `Setoid` of MDS left self-dual $E_p$-codes of length `ι` and minimum distance `d` modulo
monomial equivalence over $E_p$. -/
def mdsLeftSelfDualWithDistSetoid (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Setoid { C : EpCode p ι //
      IsLeftSelfDual C ∧ IsEpMDS C ∧ Set.hammingMinDist (C : Set (ι → Ep p)) = d } where
  r B C := IsEpMonomialEquivalent B.1 C.1
  iseqv :=
    { refl := fun _ ↦ isEpMonomialEquivalent_refl_sd
      symm := fun h ↦ isEpMonomialEquivalent_symm_sd h
      trans := fun h1 h2 ↦ isEpMonomialEquivalent_trans_sd h1 h2 }

/-- `Setoid` of MDS self-dual $\mathbb{F}_p$-codes of length `ι` and minimum distance `d` modulo
monomial equivalence over $\mathbb{F}_p$. -/
def mdsFpSelfDualWithDistSetoid (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Setoid { D : LinearCode (ZMod p) ι //
      D.IsSelfDual ∧ TauCeti.IsMDS D ∧ Set.hammingMinDist (D : Set (ι → ZMod p)) = d } where
  r D₁ D₂ := TauCeti.IsMonomialEquivalent D₁.1 D₂.1
  iseqv :=
    { refl := fun D ↦ TauCeti.IsMonomialEquivalent.refl D.1
      symm := fun h ↦ h.symm
      trans := fun h1 h2 ↦ h1.trans h2 }

/-- `Setoid` of AMDS left self-dual $E_p$-codes of length `ι` and minimum distance `d` modulo
monomial equivalence over $E_p$. -/
def amdsLeftSelfDualWithDistSetoid (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Setoid { C : EpCode p ι //
      IsLeftSelfDual C ∧ IsEpAMDS C ∧ Set.hammingMinDist (C : Set (ι → Ep p)) = d } where
  r B C := IsEpMonomialEquivalent B.1 C.1
  iseqv :=
    { refl := fun _ ↦ isEpMonomialEquivalent_refl_sd
      symm := fun h ↦ isEpMonomialEquivalent_symm_sd h
      trans := fun h1 h2 ↦ isEpMonomialEquivalent_trans_sd h1 h2 }

/-- `Setoid` of AMDS self-dual $\mathbb{F}_p$-codes of length `ι` and minimum distance `d` modulo
monomial equivalence over $\mathbb{F}_p$. -/
def amdsFpSelfDualWithDistSetoid (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Setoid { D : LinearCode (ZMod p) ι //
      D.IsSelfDual ∧ TauCeti.IsAMDS D ∧ Set.hammingMinDist (D : Set (ι → ZMod p)) = d } where
  r D₁ D₂ := TauCeti.IsMonomialEquivalent D₁.1 D₂.1
  iseqv :=
    { refl := fun D ↦ TauCeti.IsMonomialEquivalent.refl D.1
      symm := fun h ↦ h.symm
      trans := fun h1 h2 ↦ h1.trans h2 }

/-- Bijection between monomial equivalence classes of MDS left self-dual $E_p$-codes of length `ι`
with minimum distance `d` and those of MDS self-dual $\mathbb{F}_p$-codes of length `ι` with
minimum distance `d`. -/
def mdsLeftSelfDualWithDistQuotientEquiv
    (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Quotient (mdsLeftSelfDualWithDistSetoid p ι d) ≃
      Quotient (mdsFpSelfDualWithDistSetoid p ι d) where
  toFun := Quotient.map
    (fun ⟨C, hSD, hMDS, hd⟩ ↦ ⟨resCode C,
      ((isLeftSelfDual_iff_isFree_and_resCode_isSelfDual C).mp hSD).2,
      hSD.isEpMDS_iff_resCode.mp hMDS, by
        rw [← hd]
        exact (hSD.isFreeEpCode.hammingMinDist_eq_resCode hMDS.ne_bot).symm⟩)
    (fun B C h ↦ by
      change TauCeti.IsMonomialEquivalent (resCode B.1) (resCode C.1)
      exact (isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        B.2.1.isFreeEpCode C.2.1.isFreeEpCode).mp h)
  invFun := Quotient.map
    (fun ⟨D, hSD, hMDS, hd⟩ ↦ ⟨ofResTor D D le_rfl,
      ⟨(isLeftSelfDual_iff_isFree_and_resCode_isSelfDual (ofResTor D D le_rfl)).mpr
        ⟨isFreeEpCode_ofResTor D, by simpa [resCode_ofResTor] using hSD⟩,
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
      exact isEpMonomialEquivalent_refl_sd
  right_inv q := by
    induction q using Quotient.ind with
    | _ D =>
      apply Quotient.sound
      change TauCeti.IsMonomialEquivalent (resCode (ofResTor D.1 D.1 le_rfl)) D.1
      rw [resCode_ofResTor]
      exact TauCeti.IsMonomialEquivalent.refl D.1

/-- Bijection between monomial equivalence classes of AMDS left self-dual $E_p$-codes of length
`ι` with minimum distance `d` and those of AMDS self-dual $\mathbb{F}_p$-codes of length `ι` with
minimum distance `d`. -/
def amdsLeftSelfDualWithDistQuotientEquiv
    (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Quotient (amdsLeftSelfDualWithDistSetoid p ι d) ≃
      Quotient (amdsFpSelfDualWithDistSetoid p ι d) where
  toFun := Quotient.map
    (fun ⟨C, hSD, hAMDS, hd⟩ ↦ ⟨resCode C,
      ((isLeftSelfDual_iff_isFree_and_resCode_isSelfDual C).mp hSD).2,
      hSD.isEpAMDS_iff_resCode.mp hAMDS, by
        rw [← hd]
        exact (hSD.isFreeEpCode.hammingMinDist_eq_resCode hAMDS.ne_bot).symm⟩)
    (fun B C h ↦ by
      change TauCeti.IsMonomialEquivalent (resCode B.1) (resCode C.1)
      exact (isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        B.2.1.isFreeEpCode C.2.1.isFreeEpCode).mp h)
  invFun := Quotient.map
    (fun ⟨D, hSD, hAMDS, hd⟩ ↦ ⟨ofResTor D D le_rfl,
      ⟨(isLeftSelfDual_iff_isFree_and_resCode_isSelfDual (ofResTor D D le_rfl)).mpr
        ⟨isFreeEpCode_ofResTor D, by simpa [resCode_ofResTor] using hSD⟩,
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
      exact isEpMonomialEquivalent_refl_sd
  right_inv q := by
    induction q using Quotient.ind with
    | _ D =>
      apply Quotient.sound
      change TauCeti.IsMonomialEquivalent (resCode (ofResTor D.1 D.1 le_rfl)) D.1
      rw [resCode_ofResTor]
      exact TauCeti.IsMonomialEquivalent.refl D.1

/-- Theorem (Section 4, line 937, MDS case): the number of monomial inequivalent MDS left
self-dual codes of length `ι` over $E_p$ with minimum distance `d` equals that of MDS self-dual
codes over $\mathbb{F}_p$ with the same length and minimum distance. -/
theorem natCard_mdsLeftSelfDualWithDistQuotient_eq
    (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Nat.card (Quotient (mdsLeftSelfDualWithDistSetoid p ι d)) =
      Nat.card (Quotient (mdsFpSelfDualWithDistSetoid p ι d)) :=
  Nat.card_congr (mdsLeftSelfDualWithDistQuotientEquiv p ι d)

/-- Theorem (Section 4, line 937, AMDS case): the number of monomial inequivalent AMDS left
self-dual codes of length `ι` over $E_p$ with minimum distance `d` equals that of AMDS self-dual
codes over $\mathbb{F}_p$ with the same length and minimum distance. -/
theorem natCard_amdsLeftSelfDualWithDistQuotient_eq
    (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Nat.card (Quotient (amdsLeftSelfDualWithDistSetoid p ι d)) =
      Nat.card (Quotient (amdsFpSelfDualWithDistSetoid p ι d)) :=
  Nat.card_congr (amdsLeftSelfDualWithDistQuotientEquiv p ι d)

end LeftSelfDualQuotients

section RightSelfDualAndTwoSidedSelfDual

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

/-- Characterization of right self-dual codes over $E_p$ (Theorem 2(iv) of Alahmadi et al.):
an $E_p$-code $C$ of length $|\iota|$ is right self-dual if and only if
$C = t \mathbb{F}_p^\iota$ (i.e., $\mathrm{Res}(C) = \bot$ and $\mathrm{Tor}(C) = \top$). -/
theorem isRightSelfDual_iff_eq_tTop (C : EpCode p ι) :
    IsRightSelfDual C ↔ C = ofResTor ⊥ ⊤ bot_le := by
  constructor
  · intro hC
    have hres_eq : resCode C = resCode (rightDual C) := congrArg resCode hC
    have htor_eq : torCode C = torCode (rightDual C) := congrArg torCode hC
    rw [torCode_rightDual] at htor_eq
    rw [resCode_rightDual, htor_eq, Submodule.euclideanDual_top_eq_bot] at hres_eq
    ext x
    change x ∈ C ↔ x ∈ ofResTor (⊥ : LinearCode (ZMod p) ι) ⊤ bot_le
    rw [mem_iff_alpha_beta, mem_iff_alpha_beta, resCode_ofResTor, torCode_ofResTor, hres_eq,
      htor_eq]
  · intro hC
    rw [IsRightSelfDual]
    ext x
    change x ∈ C ↔ x ∈ rightDual C
    rw [hC, mem_iff_alpha_beta, resCode_ofResTor, torCode_ofResTor, mem_rightDual_iff_alpha,
      torCode_ofResTor, Submodule.euclideanDual_top_eq_bot]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Submodule.mem_top⟩⟩

/-- For a right self-dual code $C$ of nonempty length $|\iota|$, $|C| = p^{|\iota|}$ and
$d(C) = 1$. -/
theorem card_and_hammingMinDist_of_isRightSelfDual [Nonempty ι]
    {C : EpCode p ι} (hC : IsRightSelfDual C) :
    Nat.card C = p ^ Fintype.card ι ∧ Set.hammingMinDist (C : Set (ι → Ep p)) = 1 := by
  classical
  rw [isRightSelfDual_iff_eq_tTop] at hC
  have hres : resCode C = ⊥ := by rw [hC, resCode_ofResTor]
  have htor : torCode C = ⊤ := by rw [hC, torCode_ofResTor]
  have hcard : Nat.card C = p ^ Fintype.card ι := by
    rw [natCard_eq_pow, hres, htor, finrank_bot, finrank_top,
      Module.finrank_fintype_fun_eq_card]
    simp
  let i0 : ι := Classical.arbitrary ι
  let w : ι → Ep p := Pi.single i0 (Ep.tEp p)
  have hw_mem : w ∈ C := by
    rw [hC, mem_iff_alpha_beta, resCode_ofResTor, torCode_ofResTor]
    refine ⟨?_, Submodule.mem_top⟩
    rw [Submodule.mem_bot]
    funext i
    by_cases hi : i = i0
    · subst hi; simp [w]
    · simp [w, Pi.single_eq_of_ne hi]
  have ht_ne : Ep.tEp p ≠ 0 := by
    intro h0
    have h1 : (1 : ZMod p) = 0 := by simpa using congrArg Ep.fst h0
    exact one_ne_zero h1
  have hw_ne : w ≠ 0 := by
    intro h0
    have hi : w i0 = 0 := congrFun h0 i0
    simp only [w, Pi.single_eq_same] at hi
    exact ht_ne hi
  have hw_norm : hammingNorm w = 1 := by
    have hflt : (Finset.univ.filter fun i : ι ↦ w i ≠ 0) = {i0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, w]
      by_cases hi : i = i0
      · subst hi; simp [ht_ne]
      · simp [hi]
    rw [hammingNorm, hflt, Finset.card_singleton]
  have hdist : Set.hammingMinDist (C : Set (ι → Ep p)) = 1 := by
    apply le_antisymm
    · exact (Set.hammingMinDist_le_hammingNorm C.zero_mem hw_mem hw_ne).trans hw_norm.le
    · rw [Nat.succ_le_iff, Set.hammingMinDist_pos_iff]
      exact ⟨0, C.zero_mem, w, hw_mem, hw_ne.symm⟩
  exact ⟨hcard, hdist⟩

/-- Theorem (Section 4, line 1014): no MDS right self-dual code exists over $E_p$, and a right
self-dual code over $E_p$ is AMDS if and only if its length is $2$. -/
theorem not_isEpMDS_of_isRightSelfDual (C : EpCode p ι) (hC : IsRightSelfDual C) :
    ¬ IsEpMDS C := by
  by_cases hne : Nonempty ι
  · intro hmds
    rw [isEpMDS_iff] at hmds
    rcases hmds with ⟨_, hmds⟩
    rcases card_and_hammingMinDist_of_isRightSelfDual hC with ⟨hcard, hdist⟩
    rw [hcard, hdist, Ep.card_eq, ← pow_mul, Nat.pow_right_inj (Fact.out : p.Prime).one_lt] at hmds
    have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
    omega
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    intro hmds
    apply hmds.ne_bot
    ext x
    change x ∈ C ↔ x ∈ (⊥ : EpCode p ι)
    rw [mem_bot]
    exact ⟨fun _ ↦ Subsingleton.elim x 0, fun hx ↦ hx ▸ C.zero_mem⟩

/-- Theorem (Section 4, line 1014, second part): a right self-dual code $C$ over $E_p$ is AMDS
if and only if its length $|\iota|$ equals $2$. -/
theorem isEpAMDS_iff_card_eq_two_of_isRightSelfDual
    {C : EpCode p ι} (hC : IsRightSelfDual C) :
    IsEpAMDS C ↔ Fintype.card ι = 2 := by
  constructor
  · intro hamds
    rw [isEpAMDS_iff] at hamds
    rcases hamds with ⟨hbot, hamds⟩
    have hne : Nonempty ι := by
      by_contra h
      have : IsEmpty ι := not_nonempty_iff.mp h
      apply hbot
      ext x
      change x ∈ C ↔ x ∈ (⊥ : EpCode p ι)
      rw [mem_bot]
      exact ⟨fun _ ↦ Subsingleton.elim x 0, fun hx ↦ hx ▸ C.zero_mem⟩
    rcases card_and_hammingMinDist_of_isRightSelfDual hC with ⟨hcard, hdist⟩
    rw [hcard, hdist, Ep.card_eq, ← pow_mul, Nat.pow_right_inj (Fact.out : p.Prime).one_lt]
      at hamds
    have hn : 1 ≤ Fintype.card ι := Fintype.card_pos
    omega
  · intro h2
    have hne : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
    rcases card_and_hammingMinDist_of_isRightSelfDual hC with ⟨hcard, hdist⟩
    have hCne : C ≠ ⊥ := by
      intro hbot
      have hcard1 : Nat.card C = 1 := by
        have hsub : Subsingleton C := ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ by
          rw [hbot, mem_bot] at hx hy; exact Subtype.ext (hx.trans hy.symm)⟩
        exact @Nat.card_unique C ⟨⟨0, C.zero_mem⟩⟩ hsub
      rw [hcard, h2] at hcard1
      have hp : 1 < p := (Fact.out : p.Prime).one_lt
      have : p ^ 2 > 1 := by nlinarith
      omega
    rw [isEpAMDS_iff]
    refine ⟨hCne, ?_⟩
    rw [hcard, hdist, Ep.card_eq, h2]
    simp

/-- Remark (Section 4, line 1025): for an $E_p$-linear code $C$, $C$ is quasi-self-dual (QSD) if
and only if $C$ is (two-sided) self-dual ($C = C^{\perp_L} \cap C^{\perp_R}$). -/
theorem isQuasiSelfDual_iff_isTwoSidedSelfDual (C : EpCode p ι) :
    IsQuasiSelfDual C ↔ IsTwoSidedSelfDual C := by
  classical
  have hprod := natCard_mul_natCard_leftDual_inf_rightDual C
  have hfin_amb : Finite (ι → Ep p) := Finite.of_fintype _
  have hfin_C : Finite C := Subtype.finite
  have hfin_D : Finite (leftDual C ⊓ rightDual C : EpCode p ι) := Subtype.finite
  let hFC : Fintype C := Fintype.ofFinite C
  let hFD : Fintype (leftDual C ⊓ rightDual C : EpCode p ι) := Fintype.ofFinite _
  constructor
  · rintro ⟨hle, hcard⟩
    have hdual_card : Nat.card (leftDual C ⊓ rightDual C : EpCode p ι) = p ^ Fintype.card ι := by
      rw [hcard, two_mul, pow_add] at hprod
      exact mul_left_cancel₀ (pow_ne_zero _ (NeZero.ne p)) hprod
    have hinj : Function.Injective (fun x : C ↦ (⟨x.1, hle x.2⟩ :
        (leftDual C ⊓ rightDual C : EpCode p ι))) :=
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    have hsurj : Function.Surjective (fun x : C ↦ (⟨x.1, hle x.2⟩ :
        (leftDual C ⊓ rightDual C : EpCode p ι))) := by
      refine (@Fintype.bijective_iff_injective_and_card _ _ hFC hFD _).mpr ⟨hinj, ?_⟩ |>.2
      rw [← @Nat.card_eq_fintype_card C hFC,
        ← @Nat.card_eq_fintype_card (leftDual C ⊓ rightDual C : EpCode p ι) hFD,
        hcard, hdual_card]
    apply SetLike.coe_injective
    ext x
    refine ⟨fun hx ↦ hle hx, fun hx ↦ ?_⟩
    obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
    have hyx : y.1 = x := Subtype.mk.inj hy
    exact hyx ▸ y.2
  · intro hC
    refine ⟨le_of_eq hC, ?_⟩
    have hsq : Nat.card C * Nat.card C = p ^ (2 * Fintype.card ι) := by
      conv_lhs => rhs; rw [hC]
      exact hprod
    have hsq' : (Nat.card C) ^ 2 = (p ^ Fintype.card ι) ^ 2 := by
      rw [sq, sq, ← pow_add, ← two_mul]
      exact hsq
    nlinarith [Nat.zero_le (Nat.card C), Nat.zero_le (p ^ Fintype.card ι)]

/-- Characterization of QSD / two-sided self-dual codes over $E_p$ (line 1043): $C$ is
quasi-self-dual (equivalently two-sided self-dual) if and only if $\mathrm{Res}(C)$ is
self-orthogonal and $\mathrm{Tor}(C) = \mathrm{Res}(C)^\perp$. -/
theorem isQuasiSelfDual_iff_resCode_torCode (C : EpCode p ι) :
    IsQuasiSelfDual C ↔
      (resCode C).IsSelfOrthogonal ∧ torCode C = (resCode C).euclideanDual := by
  rw [isQuasiSelfDual_iff_isTwoSidedSelfDual, IsTwoSidedSelfDual]
  have hres_inf : resCode (leftDual C ⊓ rightDual C) = (torCode C).euclideanDual := by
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
        rw [h0]; exact Submodule.zero_mem _
      · change (fun i ↦ u i • Ep.rEp p) ∈ rightDual C
        rw [mem_rightDual_iff_alpha]
        simpa using hu
  have htor_inf : torCode (leftDual C ⊓ rightDual C) = (resCode C).euclideanDual := by
    ext v
    rw [mem_torCode_iff, mem_inf, mem_leftDual_iff_alpha_beta, mem_rightDual_iff_alpha]
    have ha0 : (fun i : ι ↦ Ep.alpha p (v i • Ep.tEp p)) = 0 := by funext i; simp
    have hb : (fun i : ι ↦ Ep.beta p (v i • Ep.tEp p)) = v := by funext i; simp
    rw [ha0, hb]
    exact ⟨fun h ↦ h.1.2, fun hv ↦ ⟨⟨Submodule.zero_mem _, hv⟩, Submodule.zero_mem _⟩⟩
  constructor
  · intro hC
    have htor_eq : torCode C = (resCode C).euclideanDual := by
      have h := congrArg torCode hC
      rwa [htor_inf] at h
    refine ⟨?_, htor_eq⟩
    rw [Submodule.isSelfOrthogonal_iff_le, ← htor_eq]
    exact resCode_le_torCode C
  · rintro ⟨_, htor_eq⟩
    have hres_eq : resCode C = (torCode C).euclideanDual := by
      rw [htor_eq, Submodule.euclideanDual_euclideanDual]
    ext x
    change x ∈ C ↔ x ∈ leftDual C ⊓ rightDual C
    rw [mem_iff_alpha_beta, mem_iff_alpha_beta, hres_inf, htor_inf]
    rw [← hres_eq, ← htor_eq]

/-- Theorem `thm21a` of the paper: any MDS or AMDS two-sided self-dual code $C$ over $E_p$ must
have even length, and $m_2 = \dim \mathrm{Tor}(C) - \dim \mathrm{Res}(C)$ is also even. -/
theorem even_card_and_even_m2_of_isEpMDS_or_isEpAMDS_of_isTwoSidedSelfDual
    {C : EpCode p ι} (hC : IsTwoSidedSelfDual C)
    (hmds : IsEpMDS C ∨ IsEpAMDS C) :
    (IsEpMDS C → Fintype.card ι = 2 * (Set.hammingMinDist (C : Set (ι → Ep p)) - 1)) ∧
    (IsEpAMDS C → Fintype.card ι = 2 * Set.hammingMinDist (C : Set (ι → Ep p))) ∧
    Even (Fintype.card ι) ∧
    Even (Module.finrank (ZMod p) (torCode C) - Module.finrank (ZMod p) (resCode C)) := by
  have hqsd : IsQuasiSelfDual C := (isQuasiSelfDual_iff_isTwoSidedSelfDual C).mpr hC
  have hcard : Nat.card C = p ^ Fintype.card ι := hqsd.2
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hle : Module.finrank (ZMod p) (resCode C) ≤ Module.finrank (ZMod p) (torCode C) :=
    Submodule.finrank_mono (resCode_le_torCode C)
  have hm2_eq : 2 * Module.finrank (ZMod p) (resCode C) +
      (Module.finrank (ZMod p) (torCode C) - Module.finrank (ZMod p) (resCode C)) =
      Fintype.card ι := by
    have hc := hcard
    rw [natCard_eq_pow, Nat.pow_right_inj hp] at hc
    exact hc
  have hd_le : Set.hammingMinDist (C : Set (ι → Ep p)) ≤ Fintype.card ι :=
    Set.hammingMinDist_le_card
  have hmds_len : IsEpMDS C →
      Fintype.card ι = 2 * (Set.hammingMinDist (C : Set (ι → Ep p)) - 1) := by
    intro hmds'
    rw [isEpMDS_iff] at hmds'
    rcases hmds' with ⟨hbot, hpow⟩
    have hd_pos : 1 ≤ Set.hammingMinDist (C : Set (ι → Ep p)) := by
      rw [Nat.succ_le_iff, Set.hammingMinDist_pos_iff]
      have hex : ∃ x ∈ C, x ≠ 0 := by
        by_contra hno
        push Not at hno
        apply hbot
        exact eq_bot_iff_forall.mpr hno
      rcases hex with ⟨x, hx, hx0⟩
      exact ⟨0, C.zero_mem, x, hx, hx0.symm⟩
    rw [hcard, Ep.card_eq, ← pow_mul, Nat.pow_right_inj hp] at hpow
    omega
  have hamds_len : IsEpAMDS C →
      Fintype.card ι = 2 * Set.hammingMinDist (C : Set (ι → Ep p)) := by
    intro hamds'
    rw [isEpAMDS_iff] at hamds'
    rcases hamds' with ⟨_, hpow⟩
    rw [hcard, Ep.card_eq, ← pow_mul, Nat.pow_right_inj hp] at hpow
    omega
  have heven_n : Even (Fintype.card ι) := by
    rcases hmds with h1 | h2
    · rw [hmds_len h1]
      exact ⟨Set.hammingMinDist (C : Set (ι → Ep p)) - 1, by ring⟩
    · rw [hamds_len h2]
      exact ⟨Set.hammingMinDist (C : Set (ι → Ep p)), by ring⟩
  have heven_m2 : Even (Module.finrank (ZMod p) (torCode C) -
      Module.finrank (ZMod p) (resCode C)) := by
    rcases heven_n with ⟨k, hk⟩
    have hk_ge : Module.finrank (ZMod p) (resCode C) ≤ k := by omega
    refine ⟨k - Module.finrank (ZMod p) (resCode C), ?_⟩
    omega
  exact ⟨hmds_len, hamds_len, heven_n, heven_m2⟩

/-- Theorem (Section 4, line 1035): there exists no MDS two-sided self-dual code over $E_p$ with
minimum Hamming distance $d(C) = 1$. -/
theorem not_isEpMDS_of_isTwoSidedSelfDual_of_dist_one
    {C : EpCode p ι} (hC : IsTwoSidedSelfDual C)
    (hd : Set.hammingMinDist (C : Set (ι → Ep p)) = 1) :
    ¬ IsEpMDS C := by
  intro hmds
  have hlen := (even_card_and_even_m2_of_isEpMDS_or_isEpAMDS_of_isTwoSidedSelfDual
    hC (Or.inl hmds)).1 hmds
  rw [hd] at hlen
  have hzero : Fintype.card ι = 0 := by omega
  have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hzero
  apply hmds.ne_bot
  ext x
  change x ∈ C ↔ x ∈ (⊥ : EpCode p ι)
  rw [mem_bot]
  exact ⟨fun _ ↦ Subsingleton.elim x 0, fun hx ↦ hx ▸ C.zero_mem⟩

end RightSelfDualAndTwoSidedSelfDual

end EpCode

end Papers.arxiv_2501_03016
