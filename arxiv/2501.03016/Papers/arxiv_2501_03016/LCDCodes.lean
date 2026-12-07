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

public import Papers.arxiv_2501_03016.DualAndEquiv
public import PaperLib.InformationTheory.Coding.LCD

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# LCD Codes over $E_p$, Monomial Equivalence, and Enumeration

This module formalizes Section 3 (before Subsection 3.1) of `arXiv:2501.03016`:

- `IsLeftNice`, `IsRightNice`, `IsLeftLCD`, `IsRightLCD`, `IsFreeEpCode`: left and right nice
  codes, left and right LCD codes, free $E_p$-linear codes (defined directly as a finite direct
  sum of copies of $E_p$ as a left $E_p$-module, and shown equivalent via `isFreeEpCode_iff`
  to $\mathrm{Res}(C) = \mathrm{Tor}(C)$), and direct sums $C \oplus C^{\perp_L} = E_p^\iota$.
- `eq_bot_of_isRightLCD`: non-existence of nonzero right LCD codes over $E_p$.
- `thm2` (`epSpanMatrix_liftMatrix_eq_of_isFree`), `thm1e` (`IsLeftLCD.isFreeEpCode`),
  `thm3` (`isLeftLCD_epSpanMatrix_liftMatrix`), `thm1a` / `thm4`
  (`exists_generatorMatrix_liftMatrix_of_isLeftLCD`), `thm5e`
  (`isLeftLCD_iff_exists_generatorMatrix_liftMatrix`): characterization of $E_p$-LCD codes via
  lifts $r G$ of $\mathbb{F}_p$-LCD generator matrices.
- `thm4E` (`isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent`): monomial equivalence of
  free $E_p$-linear codes via residue codes, together with the non-free counterexample
  (`Example 1`).
- `thm7a` (`leftLCDQuotientEquiv`, `natCard_leftLCDQuotient_eq`): bijection and equinumerosity
  between monomial equivalence classes of $E_p$-LCD codes and $\mathbb{F}_p$-LCD codes.
- Ternary lower bound (`sum_ceil_phi_le_natCard_leftLCDQuotient_three`):
  $\sum_{m=0}^n \lceil \phi(n,m) / (2^{n-1} n!) \rceil$ lower bound on monomial inequivalent
  $E_3$-LCD codes of length $n$.
- `thm 5E` (`IsFreeEpCode.hammingMinDist_eq_resCode`) and `Example 2`: equality of minimum
  Hamming distances $d(C) = d(\mathrm{Res}(C))$ for nonzero free $E_p$-linear codes and its
  failure for non-free codes.
- `thm11` (`leftLCDWithDistQuotientEquiv`, `natCard_leftLCDWithDistQuotient_eq`): equinumerosity
  of monomial inequivalent $E_p$-LCD and $\mathbb{F}_p$-LCD codes with fixed length and minimum
  distance.

## Source correspondence

- Section 3 (`Classification_of_LCD_and_self-dual_codes_over_a_finite_non-unital_local_ring.tex`,
  lines 180–371): Definitions of left/right nice, left/right LCD, free codes; Remark 3.1 on right
  LCD codes; Theorems `thm2`, `thm1e`, `thm3`, `thm1a`, `thm4`, `thm5e`, `thm4E`, `thm7a`,
  Theorem 3.10 (ternary lower bound), `thm 5E`, `thm11`, and Examples 1–2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_03016

open TauCeti

namespace EpCode

section NiceLCDFreeDefs

variable {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι]

/-- An $E_p$-linear code $C$ of length $|\iota|$ is left nice if
$|C| \cdot |C^{\perp_L}| = |E_p|^{|\iota|}$. -/
def IsLeftNice (C : EpCode p ι) : Prop :=
  Nat.card C * Nat.card (leftDual C) = Fintype.card (Ep p) ^ Fintype.card ι

/-- An $E_p$-linear code $C$ of length $|\iota|$ is right nice if
$|C| \cdot |C^{\perp_R}| = |E_p|^{|\iota|}$. -/
def IsRightNice (C : EpCode p ι) : Prop :=
  Nat.card C * Nat.card (rightDual C) = Fintype.card (Ep p) ^ Fintype.card ι

/-- An $E_p$-linear code $C$ is left LCD if it is left nice and
$C \cap C^{\perp_L} = \{\boldsymbol{0}\}$. -/
def IsLeftLCD (C : EpCode p ι) : Prop :=
  IsLeftNice C ∧ C ⊓ leftDual C = ⊥

/-- An $E_p$-linear code $C$ is right LCD if it is right nice and
$C \cap C^{\perp_R} = \{\boldsymbol{0}\}$. -/
def IsRightLCD (C : EpCode p ι) : Prop :=
  IsRightNice C ∧ C ⊓ rightDual C = ⊥

/-- An $E_p$-linear code $C$ is free (Definition 7, line 202) if it is isomorphic as a left
$E_p$-module to a finite direct sum $E_p^k = \bigoplus_{i=1}^k E_p$ of copies of $E_p$. -/
def IsFreeEpCode (C : EpCode p ι) : Prop :=
  ∃ (k : ℕ) (φ : (Fin k → Ep p) → (ι → Ep p)),
    Function.Injective φ ∧
    (∀ a b, φ (a + b) = φ a + φ b) ∧
    (∀ (e : Ep p) (c : Fin k → Ep p), φ (fun i ↦ e * c i) = fun j ↦ e * φ c j) ∧
    Set.range φ = (C : Set (ι → Ep p))

end NiceLCDFreeDefs

section NiceLCDFree

variable {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private lemma isFreeEpCode_of_finite_res_eq_tor {C : EpCode p ι}
    [Module.Finite (ZMod p) (resCode C)] (heq : resCode C = torCode C) :
    IsFreeEpCode C := by
  let k := Module.finrank (ZMod p) (resCode C)
  let b : Module.Basis (Fin k) (ZMod p) (resCode C) := Module.finBasis (ZMod p) (resCode C)
  let φ : (Fin k → Ep p) → (ι → Ep p) :=
    fun c j ↦ ∑ i : Fin k, c i * ((b i : ι → ZMod p) j • Ep.rEp p)
  refine ⟨k, φ, ?_, ?_, ?_, ?_⟩
  · intro c₁ c₂ h12
    have hdiff : φ (c₁ - c₂) = 0 := by
      funext j
      have hadd : ∀ x y : Fin k → Ep p, φ (x + y) = φ x + φ y := fun x y ↦ by
        funext l
        simp only [φ, Pi.add_apply, add_mul, Finset.sum_add_distrib]
      have h0 : φ (c₁ - c₂) + φ c₂ = φ c₂ := by
        rw [← hadd, sub_add_cancel, h12]
      exact add_eq_right.mp (congrFun h0 j)
    have ha : ∀ i, Ep.alpha p ((c₁ - c₂) i) = 0 := by
      have hlin : ∑ i : Fin k, Ep.alpha p ((c₁ - c₂) i) • (b i : resCode C) = 0 := by
        apply Subtype.ext
        funext j
        have hj := congrArg (Ep.alpha p) (congrFun hdiff j)
        simp only [φ, Pi.zero_apply, map_zero, map_sum, mul_smul_comm, Ep.mul_rEp,
          Ep.alpha_smul, mul_comm, Submodule.coe_sum, Submodule.coe_smul,
          Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero] at hj ⊢
        exact hj
      simpa using linearIndependent_iff'.mp b.linearIndependent Finset.univ
        (fun i ↦ Ep.alpha p ((c₁ - c₂) i)) hlin
    have hb : ∀ i, Ep.beta p ((c₁ - c₂) i) = 0 := by
      have hlin : ∑ i : Fin k, Ep.beta p ((c₁ - c₂) i) • (b i : resCode C) = 0 := by
        apply Subtype.ext
        funext j
        have hj := congrArg (Ep.beta p) (congrFun hdiff j)
        simp only [φ, Pi.zero_apply, map_zero, map_sum, mul_smul_comm, Ep.mul_rEp,
          map_smul, smul_eq_mul, mul_comm, Submodule.coe_sum, Submodule.coe_smul,
          Finset.sum_apply, Pi.smul_apply, Submodule.coe_zero] at hj ⊢
        exact hj
      simpa using linearIndependent_iff'.mp b.linearIndependent Finset.univ
        (fun i ↦ Ep.beta p ((c₁ - c₂) i)) hlin
    funext i
    have h0 : (c₁ - c₂) i = 0 := by
      rw [Ep.tAdic_decomp ((c₁ - c₂) i), ha i, hb i]
      simp
    exact sub_eq_zero.mp h0
  · intro x y
    funext j
    simp only [φ, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  · intro e c
    funext j
    simp only [φ, Finset.mul_sum, mul_assoc]
  · ext y
    simp only [Set.mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨c, rfl⟩
      rw [mem_iff_alpha_beta]
      refine ⟨?_, ?_⟩
      · have hmem : (∑ i : Fin k, Ep.alpha p (c i) • (b i : resCode C) : resCode C).1 ∈
            resCode C := Submodule.coe_mem _
        have heq_a : (fun j ↦ Ep.alpha p (φ c j)) =
            (∑ i : Fin k, Ep.alpha p (c i) • (b i : resCode C) : resCode C).1 := by
          funext j
          simp only [φ, map_sum, mul_smul_comm, Ep.mul_rEp, Ep.alpha_smul, mul_comm,
            Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rwa [heq_a]
      · rw [← heq]
        have hmem : (∑ i : Fin k, Ep.beta p (c i) • (b i : resCode C) : resCode C).1 ∈
            resCode C := Submodule.coe_mem _
        have heq_b : (fun j ↦ Ep.beta p (φ c j)) =
            (∑ i : Fin k, Ep.beta p (c i) • (b i : resCode C) : resCode C).1 := by
          funext j
          simp only [φ, map_sum, mul_smul_comm, Ep.mul_rEp, map_smul, smul_eq_mul, mul_comm,
            Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply]
        rwa [heq_b]
    · intro hy
      rcases (mem_iff_alpha_beta C y).mp hy with ⟨ha, hb⟩
      rw [← heq] at hb
      let ca := b.repr ⟨_, ha⟩
      let cb := b.repr ⟨_, hb⟩
      refine ⟨fun i ↦ ca i • Ep.rEp p + cb i • Ep.tEp p, ?_⟩
      funext j
      have ha_sum : ∑ i : Fin k, ca i * (b i : ι → ZMod p) j = Ep.alpha p (y j) := by
        have h := congrFun (congrArg Subtype.val (b.sum_repr ⟨_, ha⟩)) j
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at h
        exact h
      have hb_sum : ∑ i : Fin k, cb i * (b i : ι → ZMod p) j = Ep.beta p (y j) := by
        have h := congrFun (congrArg Subtype.val (b.sum_repr ⟨_, hb⟩)) j
        simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul] at h
        exact h
      rw [Ep.tAdic_decomp (y j), ← ha_sum, ← hb_sum, Finset.sum_smul, Finset.sum_smul,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [mul_smul_comm, Ep.mul_rEp, smul_add, smul_smul, mul_comm]

omit [Fintype ι] in
/-- A free $E_p$-linear code has $\mathrm{Res}(C) = \mathrm{Tor}(C)$. -/
theorem IsFreeEpCode.resCode_eq_torCode {C : EpCode p ι} (hfree : IsFreeEpCode C) :
    resCode C = torCode C := by
  rcases hfree with ⟨k, φ, _, hadd, hmul, hrange⟩
  refine le_antisymm (resCode_le_torCode C) ?_
  intro v hv
  have htv : (fun j ↦ v j • Ep.tEp p) ∈ (C : Set (ι → Ep p)) := mem_torCode_iff.mp hv
  rw [← hrange] at htv
  rcases htv with ⟨c, hfc⟩
  let δ : Fin k → Fin k → Ep p := fun i i' ↦ if i' = i then Ep.rEp p else 0
  have hsum_add : ∀ (s : Finset (Fin k)) (g : Fin k → Fin k → Ep p),
      φ (∑ i ∈ s, g i) = ∑ i ∈ s, φ (g i) := by
    intro s g
    classical
    induction s using Finset.induction with
    | empty =>
      have h0 : φ 0 = 0 := by
        have hself : φ 0 + φ 0 = φ 0 := by rw [← hadd, add_zero]
        funext j
        exact add_eq_right.mp (congrFun hself j)
      simpa using h0
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, hadd, ih, Finset.sum_insert hi]
  have hc_decomp : c = ∑ i : Fin k, fun i' ↦ c i * δ i i' := by
    funext i'
    simp [δ]
  have hfc_sum : φ c = ∑ i : Fin k, fun j ↦ c i * φ (δ i) j := by
    conv_lhs => rw [hc_decomp, hsum_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact hmul (c i) (δ i)
  have hx_mem : ∀ i : Fin k, φ (δ i) ∈ C := fun i ↦ by
    change φ (δ i) ∈ (C : Set (ι → Ep p))
    rw [← hrange]
    exact Set.mem_range_self (δ i)
  have hv_eq : v = (∑ i : Fin k, Ep.beta p (c i) •
      (⟨fun j ↦ Ep.alpha p (φ (δ i) j),
        mem_resCode_iff.mpr ⟨φ (δ i), hx_mem i, rfl⟩⟩ : resCode C) : resCode C).1 := by
    funext j
    have hj := congrArg (Ep.beta p) (congrFun hfc j)
    rw [hfc_sum] at hj
    simp only [Finset.sum_apply, map_sum, Ep.mul_eq_alpha_smul, map_smul, smul_eq_mul,
      Ep.beta_tEp, mul_one, mul_comm, Submodule.coe_sum, Submodule.coe_smul,
      Pi.smul_apply] at hj ⊢
    exact hj.symm
  rw [hv_eq]
  exact Submodule.coe_mem _

omit [Fintype ι] in
/-- Equivalence between the direct-sum definition of a free $E_p$-linear code (Definition 7,
line 202) and $\mathrm{Res}(C) = \mathrm{Tor}(C)$ (paper line 205). -/
@[simp] theorem isFreeEpCode_iff [Finite ι] (C : EpCode p ι) :
    IsFreeEpCode C ↔ resCode C = torCode C :=
  ⟨IsFreeEpCode.resCode_eq_torCode, isFreeEpCode_of_finite_res_eq_tor⟩

omit [Fintype ι] in
theorem isFreeEpCode_ofResTor [Finite ι] (D : LinearCode (ZMod p) ι) :
    IsFreeEpCode (ofResTor D D le_rfl) := by
  rw [isFreeEpCode_iff, resCode_ofResTor, torCode_ofResTor]

omit [Fintype ι] in
/-- For a free $E_p$-linear code $C$, $\mathrm{Res}(C) \neq \bot$ iff $C \neq \bot$. -/
theorem resCode_ne_bot_iff_of_isFree
    {C : EpCode p ι} (hfree : IsFreeEpCode C) :
    resCode C ≠ ⊥ ↔ C ≠ ⊥ := by
  constructor
  · intro hres hbot
    apply hres
    rw [hbot]
    ext u
    simp only [mem_resCode_iff, mem_bot, Submodule.mem_bot]
    exact ⟨by rintro ⟨_, rfl, rfl⟩; funext i; simp,
      by rintro rfl; exact ⟨0, rfl, by funext i; simp⟩⟩
  · intro hne hbot
    apply hne
    ext x
    change x ∈ C ↔ x ∈ (⊥ : EpCode p ι)
    rw [mem_iff_alpha_beta, mem_bot, hbot, ← hfree.resCode_eq_torCode, hbot,
      Submodule.mem_bot, Submodule.mem_bot]
    constructor
    · rintro ⟨ha, hb⟩
      funext i
      rw [Ep.tAdic_decomp (x i), congrFun ha i, congrFun hb i]
      simp
    · rintro rfl
      exact ⟨by funext i; simp, by funext i; simp⟩

/-- A code is left nice if and only if it is free ($\mathrm{Res}(C) = \mathrm{Tor}(C)$). -/
theorem isLeftNice_iff_isFreeEpCode (C : EpCode p ι) :
    IsLeftNice C ↔ IsFreeEpCode C := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have hle : Module.finrank (ZMod p) (resCode C) ≤ Module.finrank (ZMod p) (torCode C) :=
    Submodule.finrank_mono (resCode_le_torCode C)
  rw [IsLeftNice, natCard_mul_natCard_leftDual, Ep.card_eq, ← pow_mul, Nat.pow_right_inj hp]
  constructor
  · intro h
    have hm2 : Module.finrank (ZMod p) (torCode C) - Module.finrank (ZMod p) (resCode C) = 0 := by
      omega
    have hdim : Module.finrank (ZMod p) (resCode C) = Module.finrank (ZMod p) (torCode C) := by
      omega
    exact (isFreeEpCode_iff C).mpr (Submodule.eq_of_le_of_finrank_eq (resCode_le_torCode C) hdim)
  · intro h
    rw [isFreeEpCode_iff] at h
    rw [h, Nat.sub_self, add_zero]

/-- A code is right nice if and only if $\mathrm{Res}(C) = \bot$. -/
theorem isRightNice_iff_resCode_eq_bot (C : EpCode p ι) :
    IsRightNice C ↔ resCode C = ⊥ := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [IsRightNice, natCard_mul_natCard_rightDual, Ep.card_eq, ← pow_mul, Nat.pow_right_inj hp]
  constructor
  · intro h
    have hm1 : Module.finrank (ZMod p) (resCode C) = 0 := by omega
    exact Submodule.finrank_eq_zero.mp hm1
  · intro h
    rw [h, finrank_bot, add_zero]

/-- Characterization of left LCD codes via direct-sum decomposition
$C \oplus C^{\perp_L} = E_p^\iota$. -/
theorem isLeftLCD_iff_sup_inf (C : EpCode p ι) :
    IsLeftLCD C ↔ C ⊔ leftDual C = ⊤ ∧ C ⊓ leftDual C = ⊥ := by
  constructor
  · rintro ⟨hnice, hinf⟩
    refine ⟨?_, hinf⟩
    have hfree : IsFreeEpCode C := (isLeftNice_iff_isFreeEpCode C).mp hnice
    have hres_inf : resCode C ⊓ (resCode C).euclideanDual = ⊥ := by
      rw [eq_bot_iff]
      intro u ⟨hu, hu'⟩
      have hru : (fun i ↦ u i • Ep.rEp p) ∈ C ⊓ leftDual C := by
        refine ⟨mem_toZModSubmodule.mp
          (rSubmodule_resCode_le C (mem_rSubmodule_iff.mpr ⟨u, hu, rfl⟩)), ?_⟩
        change (fun i ↦ u i • Ep.rEp p) ∈ leftDual C
        rw [mem_leftDual_iff_alpha_beta]
        refine ⟨by simpa using hu', ?_⟩
        have h0 : (fun i : ι ↦ Ep.beta p (u i • Ep.rEp p)) = 0 := by funext i; simp
        rw [h0]
        exact Submodule.zero_mem _
      rw [hinf, mem_bot] at hru
      funext i
      have hi := congrArg (Ep.alpha p) (congrFun hru i)
      simpa using hi
    have hres_lcd : (resCode C).IsLCD := Submodule.isLCD_iff_inf_eq_bot.mpr hres_inf
    have hres_sup : resCode C ⊔ (resCode C).euclideanDual = ⊤ := hres_lcd.sup_euclideanDual_eq_top
    rw [eq_top_iff]
    intro x _
    have ha : (fun i ↦ Ep.alpha p (x i)) ∈ resCode C ⊔ (resCode C).euclideanDual := by
      rw [hres_sup]; exact Submodule.mem_top
    have hb : (fun i ↦ Ep.beta p (x i)) ∈ resCode C ⊔ (resCode C).euclideanDual := by
      rw [hres_sup]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at ha hb
    rcases ha with ⟨u₁, hu₁, u₂, hu₂, hu_eq⟩
    rcases hb with ⟨v₁, hv₁, v₂, hv₂, hv_eq⟩
    have hx_split : x =
        ((fun i ↦ u₁ i • Ep.rEp p) + (fun i ↦ v₁ i • Ep.tEp p)) +
        ((fun i ↦ u₂ i • Ep.rEp p) + (fun i ↦ v₂ i • Ep.tEp p)) := by
      funext i
      have hau : u₁ i + u₂ i = Ep.alpha p (x i) := congrFun hu_eq i
      have hbv : v₁ i + v₂ i = Ep.beta p (x i) := congrFun hv_eq i
      calc x i
          = Ep.alpha p (x i) • Ep.rEp p + Ep.beta p (x i) • Ep.tEp p := Ep.tAdic_decomp (x i)
        _ = (u₁ i + u₂ i) • Ep.rEp p + (v₁ i + v₂ i) • Ep.tEp p := by rw [hau, hbv]
        _ = (u₁ i • Ep.rEp p + v₁ i • Ep.tEp p) + (u₂ i • Ep.rEp p + v₂ i • Ep.tEp p) := by
            simp only [add_smul]; abel
    have hmemC : (fun i ↦ u₁ i • Ep.rEp p) + (fun i ↦ v₁ i • Ep.tEp p) ∈ C := by
      rw [(isFreeEpCode_iff C).mp hfree] at hv₁
      exact C.add_mem
        (mem_toZModSubmodule.mp (rSubmodule_resCode_le C (mem_rSubmodule_iff.mpr ⟨u₁, hu₁, rfl⟩)))
        (mem_torCode_iff.mp hv₁)
    have hmemD : (fun i ↦ u₂ i • Ep.rEp p) + (fun i ↦ v₂ i • Ep.tEp p) ∈ leftDual C := by
      rw [mem_leftDual_iff_alpha_beta]
      refine ⟨?_, ?_⟩
      · have h1 : (fun i ↦ Ep.alpha p (((fun i ↦ u₂ i • Ep.rEp p) +
            (fun i ↦ v₂ i • Ep.tEp p)) i)) = u₂ := by funext i; simp
        rwa [h1]
      · have h2 : (fun i ↦ Ep.beta p (((fun i ↦ u₂ i • Ep.rEp p) +
            (fun i ↦ v₂ i • Ep.tEp p)) i)) = v₂ := by funext i; simp
        rwa [h2]
    rw [hx_split]
    exact (C ⊔ leftDual C).add_mem
      ((le_sup_left : C ≤ C ⊔ leftDual C) hmemC)
      ((le_sup_right : leftDual C ≤ C ⊔ leftDual C) hmemD)
  · rintro ⟨hsup, hinf⟩
    refine ⟨?_, hinf⟩
    have hres_inf : resCode C ⊓ (resCode C).euclideanDual = ⊥ := by
      rw [eq_bot_iff]
      intro u ⟨hu, hu'⟩
      have htu : (fun i ↦ u i • Ep.tEp p) ∈ C ⊓ leftDual C := by
        refine ⟨mem_torCode_iff.mp (resCode_le_torCode C hu), ?_⟩
        change (fun i ↦ u i • Ep.tEp p) ∈ leftDual C
        rw [mem_leftDual_iff_alpha_beta]
        have h0 : (fun i : ι ↦ Ep.alpha p (u i • Ep.tEp p)) = 0 := by funext i; simp
        have h1 : (fun i : ι ↦ Ep.beta p (u i • Ep.tEp p)) = u := by funext i; simp
        rw [h0, h1]
        exact ⟨Submodule.zero_mem _, hu'⟩
      rw [hinf, mem_bot] at htu
      funext i
      have hi := congrArg (Ep.beta p) (congrFun htu i)
      simpa using hi
    have hres_lcd : (resCode C).IsLCD := Submodule.isLCD_iff_inf_eq_bot.mpr hres_inf
    have hres_sup : resCode C ⊔ (resCode C).euclideanDual = ⊤ := hres_lcd.sup_euclideanDual_eq_top
    rw [isLeftNice_iff_isFreeEpCode, isFreeEpCode_iff]
    refine le_antisymm (resCode_le_torCode C) ?_
    intro v hv
    have hv_sup : v ∈ resCode C ⊔ (resCode C).euclideanDual := by
      rw [hres_sup]; exact Submodule.mem_top
    rw [Submodule.mem_sup] at hv_sup
    rcases hv_sup with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    have htu₂ : (fun i ↦ u₂ i • Ep.tEp p) ∈ C ⊓ leftDual C := by
      refine ⟨?_, ?_⟩
      · have h1 : (fun i ↦ u₂ i • Ep.tEp p) =
            (fun i ↦ (u₁ + u₂) i • Ep.tEp p) - (fun i ↦ u₁ i • Ep.tEp p) := by
          funext i; simp [add_smul]
        rw [h1]
        exact C.sub_mem (mem_torCode_iff.mp hv) (mem_torCode_iff.mp (resCode_le_torCode C hu₁))
      · change (fun i ↦ u₂ i • Ep.tEp p) ∈ leftDual C
        rw [mem_leftDual_iff_alpha_beta]
        have h0 : (fun i : ι ↦ Ep.alpha p (u₂ i • Ep.tEp p)) = 0 := by funext i; simp
        have h1 : (fun i : ι ↦ Ep.beta p (u₂ i • Ep.tEp p)) = u₂ := by funext i; simp
        rw [h0, h1]
        exact ⟨Submodule.zero_mem _, hu₂⟩
    rw [hinf, mem_bot] at htu₂
    have hu₂0 : u₂ = 0 := by
      funext i
      have hi := congrArg (Ep.beta p) (congrFun htu₂ i)
      simpa using hi
    rw [hu₂0, add_zero]
    exact hu₁

/-- Remark 3.1 (Section 3, line 209): there exists no nonzero right LCD code over $E_p$. -/
theorem eq_bot_of_isRightLCD {C : EpCode p ι} (hC : IsRightLCD C) : C = ⊥ := by
  have hres : resCode C = ⊥ := (isRightNice_iff_resCode_eq_bot C).mp hC.1
  rw [eq_bot_iff]
  intro x hx
  have hmem : x ∈ C ⊓ rightDual C := by
    refine ⟨hx, ?_⟩
    change x ∈ rightDual C
    rw [mem_rightDual_iff_alpha]
    have ha : (fun i ↦ Ep.alpha p (x i)) ∈ resCode C := mem_resCode_iff.mpr ⟨x, hx, rfl⟩
    rw [hres, Submodule.mem_bot] at ha
    rw [ha]
    exact Submodule.zero_mem _
  rwa [hC.2] at hmem

/-- Theorem `thm1e` of the paper: every left LCD code over $E_p$ is free. -/
theorem IsLeftLCD.isFreeEpCode {C : EpCode p ι} (hC : IsLeftLCD C) :
    IsFreeEpCode C :=
  (isLeftNice_iff_isFreeEpCode C).mp hC.1

/-- An $E_p$-linear code $C$ is left LCD if and only if it is free and its residue code is an
$\mathbb{F}_p$-LCD code. -/
theorem isLeftLCD_iff_isFree_and_resCode_isLCD (C : EpCode p ι) :
    IsLeftLCD C ↔ IsFreeEpCode C ∧ (resCode C).IsLCD := by
  rw [IsLeftLCD, isLeftNice_iff_isFreeEpCode, Submodule.isLCD_iff_inf_eq_bot]
  refine and_congr_right fun hfree ↦ ?_
  constructor
  · intro hinf
    rw [eq_bot_iff]
    intro u ⟨hu, hu'⟩
    have hru : (fun i ↦ u i • Ep.rEp p) ∈ C ⊓ leftDual C := by
      refine ⟨mem_toZModSubmodule.mp
        (rSubmodule_resCode_le C (mem_rSubmodule_iff.mpr ⟨u, hu, rfl⟩)), ?_⟩
      change (fun i ↦ u i • Ep.rEp p) ∈ leftDual C
      rw [mem_leftDual_iff_alpha_beta]
      refine ⟨by simpa using hu', ?_⟩
      have h0 : (fun i : ι ↦ Ep.beta p (u i • Ep.rEp p)) = 0 := by funext i; simp
      rw [h0]
      exact Submodule.zero_mem _
    rw [hinf, mem_bot] at hru
    funext i
    have hi := congrArg (Ep.alpha p) (congrFun hru i)
    simpa using hi
  · intro hres_inf
    rw [eq_bot_iff]
    intro x ⟨hxC, hxD⟩
    rcases (mem_iff_alpha_beta C x).mp hxC with ⟨haC, hbC⟩
    rw [← (isFreeEpCode_iff C).mp hfree] at hbC
    rcases mem_leftDual_iff_alpha_beta.mp hxD with ⟨haD, hbD⟩
    have ha0 : (fun i ↦ Ep.alpha p (x i)) = 0 :=
      (Submodule.mem_bot (ZMod p)).mp (hres_inf ▸ ⟨haC, haD⟩)
    have hb0 : (fun i ↦ Ep.beta p (x i)) = 0 :=
      (Submodule.mem_bot (ZMod p)).mp (hres_inf ▸ ⟨hbC, hbD⟩)
    change x ∈ (⊥ : EpCode p ι)
    rw [mem_bot]
    funext i
    have hai : Ep.alpha p (x i) = 0 := congrFun ha0 i
    have hbi : Ep.beta p (x i) = 0 := congrFun hb0 i
    rw [Ep.tAdic_decomp (x i), hai, hbi]
    simp

omit [Fintype ι] in
/-- Helper: for any matrix $G$ over $\mathbb{F}_p$, $\langle r G \rangle_{E_p} =
r \mathrm{generatedBy}(G) \oplus t \mathrm{generatedBy}(G)$. -/
theorem epSpanMatrix_liftMatrix_eq_ofResTor {κ : Type*} [Fintype κ]
    (G : Matrix κ ι (ZMod p)) :
    epSpanMatrix (liftMatrix p G) = ofResTor G.generatedBy G.generatedBy le_rfl := by
  ext x
  change x ∈ epSpanMatrix (liftMatrix p G) ↔ x ∈ ofResTor G.generatedBy G.generatedBy le_rfl
  rw [mem_epSpanMatrix_iff, mem_iff_alpha_beta, resCode_ofResTor, torCode_ofResTor]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨?_, ?_⟩
    · have ha : (fun i ↦ Ep.alpha p ((∑ k : κ, fun j ↦ c k * liftMatrix p G k j) i)) =
          Matrix.vecMul (fun k ↦ Ep.alpha p (c k)) G := by
        funext i
        simp only [Finset.sum_apply, liftMatrix_apply, Matrix.vecMul, dotProduct,
          map_sum, mul_smul_comm, Ep.mul_rEp, Ep.alpha_smul, mul_comm]
      rw [ha]
      exact Matrix.mem_generatedBy_iff.mpr ⟨fun k ↦ Ep.alpha p (c k), rfl⟩
    · have hb : (fun i ↦ Ep.beta p ((∑ k : κ, fun j ↦ c k * liftMatrix p G k j) i)) =
          Matrix.vecMul (fun k ↦ Ep.beta p (c k)) G := by
        funext i
        simp only [Finset.sum_apply, liftMatrix_apply, Matrix.vecMul, dotProduct,
          map_sum, mul_smul_comm, Ep.mul_rEp, map_smul, smul_eq_mul, mul_comm]
      rw [hb]
      exact Matrix.mem_generatedBy_iff.mpr ⟨fun k ↦ Ep.beta p (c k), rfl⟩
  · rintro ⟨hu, hv⟩
    rcases Matrix.mem_generatedBy_iff.mp hu with ⟨a, ha_eq⟩
    rcases Matrix.mem_generatedBy_iff.mp hv with ⟨b, hb_eq⟩
    refine ⟨fun k ↦ a k • Ep.rEp p + b k • Ep.tEp p, ?_⟩
    funext i
    have hai := congrFun ha_eq i
    have hbi := congrFun hb_eq i
    simp only [Finset.sum_apply, liftMatrix_apply, Matrix.vecMul, dotProduct] at hai hbi ⊢
    rw [Ep.tAdic_decomp (x i), ← hai, ← hbi, Finset.sum_smul, Finset.sum_smul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_smul_comm, Ep.mul_rEp, smul_add, smul_smul, mul_comm]

omit [Fintype ι] in
@[simp] theorem resCode_epSpanMatrix_liftMatrix {κ : Type*} [Fintype κ]
    (G : Matrix κ ι (ZMod p)) :
    resCode (epSpanMatrix (liftMatrix p G)) = G.generatedBy := by
  rw [epSpanMatrix_liftMatrix_eq_ofResTor, resCode_ofResTor]

omit [Fintype ι] in
@[simp] theorem torCode_epSpanMatrix_liftMatrix {κ : Type*} [Fintype κ]
    (G : Matrix κ ι (ZMod p)) :
    torCode (epSpanMatrix (liftMatrix p G)) = G.generatedBy := by
  rw [epSpanMatrix_liftMatrix_eq_ofResTor, torCode_ofResTor]

omit [Fintype ι] in
theorem isFreeEpCode_epSpanMatrix_liftMatrix {κ : Type*} [Fintype κ]
    (G : Matrix κ ι (ZMod p)) :
    IsFreeEpCode (epSpanMatrix (liftMatrix p G)) := by
  have : Module.Finite (ZMod p) (resCode (epSpanMatrix (liftMatrix p G))) := by
    rw [resCode_epSpanMatrix_liftMatrix, Matrix.generatedBy_def]
    exact Module.Finite.range G.vecMulLinear
  exact isFreeEpCode_of_finite_res_eq_tor
    (by rw [resCode_epSpanMatrix_liftMatrix, torCode_epSpanMatrix_liftMatrix])

/-- Theorem `thm2` of the paper: if $C$ is a free $E_p$-linear code, $G$ is a generator matrix of
$\mathrm{Res}(C)$, and $H$ is a parity-check matrix of $\mathrm{Res}(C)$, then
(i) $C = \langle r G \rangle_{E_p}$ and (ii) $C^{\perp_L} = \langle r H \rangle_{E_p}$. -/
theorem epSpanMatrix_liftMatrix_eq_of_isFree {κ ρ : Type*} [Fintype κ] [Fintype ρ]
    {C : EpCode p ι} (hfree : IsFreeEpCode C) {G : Matrix κ ι (ZMod p)} {H : Matrix ρ ι (ZMod p)}
    (hG : (resCode C).IsGeneratorMatrix G) (hH : (resCode C).IsParityCheckMatrix H) :
    C = epSpanMatrix (liftMatrix p G) ∧ leftDual C = epSpanMatrix (liftMatrix p H) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG
  have hH_dual : H.generatedBy = (resCode C).euclideanDual := by
    rw [TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual,
      TauCeti.LinearCode.isGeneratorMatrix_def] at hH
    exact hH
  constructor
  · ext x
    change x ∈ C ↔ x ∈ epSpanMatrix (liftMatrix p G)
    rw [epSpanMatrix_liftMatrix_eq_ofResTor, mem_iff_alpha_beta, mem_iff_alpha_beta,
      resCode_ofResTor, torCode_ofResTor, ← (isFreeEpCode_iff C).mp hfree, hG]
  · ext x
    change x ∈ leftDual C ↔ x ∈ epSpanMatrix (liftMatrix p H)
    rw [epSpanMatrix_liftMatrix_eq_ofResTor, mem_iff_alpha_beta, mem_iff_alpha_beta,
      resCode_ofResTor, torCode_ofResTor, resCode_leftDual, torCode_leftDual, hH_dual]

/-- Theorem `thm3` of the paper: if $G$ generates an $\mathbb{F}_p$-LCD code $D$, then
$\langle r G \rangle_{E_p}$ is an $E_p$-LCD code. -/
theorem isLeftLCD_epSpanMatrix_liftMatrix {κ : Type*} [Fintype κ]
    {D : LinearCode (ZMod p) ι} {G : Matrix κ ι (ZMod p)}
    (hG : D.IsGeneratorMatrix G) (hLCD : D.IsLCD) :
    IsLeftLCD (epSpanMatrix (liftMatrix p G)) := by
  rw [TauCeti.LinearCode.isGeneratorMatrix_def] at hG
  rw [isLeftLCD_iff_isFree_and_resCode_isLCD, resCode_epSpanMatrix_liftMatrix, hG]
  exact ⟨isFreeEpCode_epSpanMatrix_liftMatrix G, hLCD⟩

/-- Theorems `thm1a` and `thm4` of the paper: every $E_p$-LCD code $C$ has a generator matrix of
the form $r G$ where $G$ generates the $\mathbb{F}_p$-LCD code $\mathrm{Res}(C)$. -/
theorem exists_generatorMatrix_liftMatrix_of_isLeftLCD {C : EpCode p ι}
    (hC : IsLeftLCD C) :
    ∃ (k : ℕ) (G : Matrix (Fin k) ι (ZMod p)),
      C.IsGeneratorMatrix (liftMatrix p G) ∧
      (resCode C).IsGeneratorMatrix G ∧
      (resCode C).IsLCD := by
  rcases (isLeftLCD_iff_isFree_and_resCode_isLCD C).mp hC with ⟨hfree, hLCD⟩
  rcases TauCeti.LinearCode.exists_isGeneratorMatrix (resCode C) with ⟨G, hG, _⟩
  have hCeq : C = epSpanMatrix (liftMatrix p G) := by
    ext x
    change x ∈ C ↔ x ∈ epSpanMatrix (liftMatrix p G)
    rw [epSpanMatrix_liftMatrix_eq_ofResTor, mem_iff_alpha_beta, mem_iff_alpha_beta,
      resCode_ofResTor, torCode_ofResTor, ← (isFreeEpCode_iff C).mp hfree,
      (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp hG]
  refine ⟨Module.finrank (ZMod p) (resCode C), G, ?_, hG, hLCD⟩
  have hgen : (epSpanMatrix (liftMatrix p G)).IsGeneratorMatrix (liftMatrix p G) :=
    isGeneratorMatrix_liftMatrix G
  rwa [← hCeq] at hgen

/-- Theorem `thm5e` of the paper: an $E_p$-linear code $C$ is LCD if and only if it is generated
by a matrix of the form $r G$ where $G$ generates an $\mathbb{F}_p$-LCD code $D$. -/
theorem isLeftLCD_iff_exists_generatorMatrix_liftMatrix (C : EpCode p ι) :
    IsLeftLCD C ↔
      ∃ (k : ℕ) (G : Matrix (Fin k) ι (ZMod p)) (D : LinearCode (ZMod p) ι),
        C.IsGeneratorMatrix (liftMatrix p G) ∧ D.IsGeneratorMatrix G ∧ D.IsLCD := by
  constructor
  · intro hC
    rcases exists_generatorMatrix_liftMatrix_of_isLeftLCD hC with ⟨k, G, hCG, hG, hLCD⟩
    exact ⟨k, G, resCode C, hCG, hG, hLCD⟩
  · rintro ⟨k, G, D, hCG, hG, hLCD⟩
    have hspan_eq : C = epSpanMatrix (liftMatrix p G) :=
      eq_epSpanMatrix_liftMatrix_of_isGeneratorMatrix hCG
    rw [hspan_eq]
    exact isLeftLCD_epSpanMatrix_liftMatrix hG hLCD

end NiceLCDFree

section MonomialEquivalenceAndEnumeration

variable {p : ℕ} [Fact p.Prime] {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Theorem `thm4E` of the paper: two free $E_p$-linear codes of the same length are monomial
equivalent over $E_p$ if and only if their residue codes are monomial equivalent over
$\mathbb{F}_p$. -/
theorem isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
    {B C : EpCode p ι} (hB : IsFreeEpCode B) (hC : IsFreeEpCode C) :
    IsEpMonomialEquivalent B C ↔ TauCeti.IsMonomialEquivalent (resCode B) (resCode C) := by
  rw [isEpMonomialEquivalent_iff_exists_units_equiv, TauCeti.isMonomialEquivalent_iff]
  constructor
  · rintro ⟨u, e, hset⟩
    refine ⟨fun k ↦ (u (e.symm k))⁻¹, e.symm, ?_⟩
    ext w
    simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_resCode_iff]
    constructor
    · rintro ⟨v, ⟨y, hyB, rfl⟩, rfl⟩
      have hy_im : y ∈ epMonomialAction u e '' (C : Set (ι → Ep p)) := hset ▸ hyB
      rcases hy_im with ⟨z, hzC, rfl⟩
      refine ⟨z, hzC, ?_⟩
      funext i
      simp only [TauCeti.monomialEquiv_apply, Equiv.symm_symm, epMonomialAction_apply,
        Ep.alpha_smul, Equiv.symm_apply_apply, ← mul_assoc, Units.inv_mul, one_mul]
    · rintro ⟨z, hzC, rfl⟩
      have hact : epMonomialAction u e z ∈ (B : Set (ι → Ep p)) := by
        rw [hset]
        exact ⟨z, hzC, rfl⟩
      refine ⟨fun j ↦ Ep.alpha p (epMonomialAction u e z j),
        ⟨epMonomialAction u e z, hact, rfl⟩, ?_⟩
      funext i
      simp only [TauCeti.monomialEquiv_apply, Equiv.symm_symm, epMonomialAction_apply,
        Ep.alpha_smul, Equiv.symm_apply_apply, ← mul_assoc, Units.inv_mul, one_mul]
  · rintro ⟨u, e, hmap⟩
    refine ⟨fun k ↦ (u (e.symm k))⁻¹, e.symm, ?_⟩
    ext x
    simp only [SetLike.mem_coe, Set.mem_image]
    constructor
    · intro hxB
      have haB : (fun i ↦ Ep.alpha p (x i)) ∈ resCode B := mem_resCode_iff.mpr ⟨x, hxB, rfl⟩
      have hbB : (fun i ↦ Ep.beta p (x i)) ∈ resCode B := by
        rw [(isFreeEpCode_iff B).mp hB]
        exact ((mem_iff_alpha_beta B x).mp hxB).2
      let y : ι → Ep p := epMonomialAction u e x
      have hyC : y ∈ C := by
        rw [mem_iff_alpha_beta]
        have ha_y : (fun j ↦ Ep.alpha p (y j)) ∈ resCode C := by
          rw [← hmap]
          refine Submodule.mem_map.mpr ⟨fun i ↦ Ep.alpha p (x i), haB, ?_⟩
          funext j
          simp [TauCeti.monomialEquiv_apply, epMonomialAction_apply, y]
        have hb_y : (fun j ↦ Ep.beta p (y j)) ∈ torCode C := by
          rw [← (isFreeEpCode_iff C).mp hC, ← hmap]
          refine Submodule.mem_map.mpr ⟨fun i ↦ Ep.beta p (x i), hbB, ?_⟩
          funext j
          simp [TauCeti.monomialEquiv_apply, epMonomialAction_apply, y]
        exact ⟨ha_y, hb_y⟩
      refine ⟨y, hyC, ?_⟩
      funext i
      simp only [epMonomialAction_apply, Equiv.symm_symm, Equiv.symm_apply_apply, y,
        ← mul_smul, Units.inv_mul, one_smul]
    · rintro ⟨y, hyC, rfl⟩
      rcases (mem_iff_alpha_beta C y).mp hyC with ⟨haC, hbC⟩
      rw [← (isFreeEpCode_iff C).mp hC] at hbC
      rw [← hmap] at haC hbC
      rcases Submodule.mem_map.mp haC with ⟨u₀, hu₀, hu_eq⟩
      rcases Submodule.mem_map.mp hbC with ⟨v₀, hv₀, hv_eq⟩
      rw [mem_iff_alpha_beta]
      have ha_map : (fun i ↦ Ep.alpha p (epMonomialAction (fun k ↦ (u (e.symm k))⁻¹) e.symm y i)) ∈
          resCode B := by
        have heq : (fun i ↦ Ep.alpha p (epMonomialAction (fun k ↦ (u (e.symm k))⁻¹) e.symm y i)) =
            u₀ := by
          funext i
          have h1 := congrFun hu_eq (e i)
          simp only [LinearEquiv.coe_coe, TauCeti.monomialEquiv_apply, Equiv.symm_apply_apply] at h1
          simp only [epMonomialAction_apply, Ep.alpha_smul, Equiv.symm_symm,
            Equiv.symm_apply_apply, ← h1, ← mul_assoc, Units.inv_mul, one_mul]
        rwa [heq]
      have hb_map : (fun i ↦ Ep.beta p (epMonomialAction (fun k ↦ (u (e.symm k))⁻¹) e.symm y i)) ∈
          torCode B := by
        rw [← hB.resCode_eq_torCode]
        have heq : (fun i ↦ Ep.beta p (epMonomialAction (fun k ↦ (u (e.symm k))⁻¹) e.symm y i)) =
            v₀ := by
          funext i
          have h1 := congrFun hv_eq (e i)
          simp only [LinearEquiv.coe_coe, TauCeti.monomialEquiv_apply, Equiv.symm_apply_apply] at h1
          simp only [epMonomialAction_apply, map_smul, smul_eq_mul, Equiv.symm_symm,
            Equiv.symm_apply_apply, ← h1, ← mul_assoc, Units.inv_mul, one_mul]
        rwa [heq]
      exact ⟨ha_map, hb_map⟩

end MonomialEquivalenceAndEnumeration

section Quotients

/-- `Setoid` of $E_p$-LCD codes of length `ι` modulo monomial equivalence over $E_p$. -/
def leftLCDSetoid (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] :
    Setoid { C : EpCode p ι // IsLeftLCD C } where
  r B C := IsEpMonomialEquivalent B.1 C.1
  iseqv :=
    { refl := fun C ↦ (isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        C.2.isFreeEpCode C.2.isFreeEpCode).mpr (TauCeti.IsMonomialEquivalent.refl (resCode C.1))
      symm := fun {B C} h ↦ (isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        C.2.isFreeEpCode B.2.isFreeEpCode).mpr
        ((isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
          B.2.isFreeEpCode C.2.isFreeEpCode).mp h).symm
      trans := fun {A B C} h1 h2 ↦ (isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        A.2.isFreeEpCode C.2.isFreeEpCode).mpr
        (((isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
          A.2.isFreeEpCode B.2.isFreeEpCode).mp h1).trans
          ((isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
            B.2.isFreeEpCode C.2.isFreeEpCode).mp h2)) }

/-- `Setoid` of $\mathbb{F}_p$-LCD codes of length `ι` modulo monomial equivalence over
$\mathbb{F}_p$. -/
def fpLCDSetoid (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] :
    Setoid { D : LinearCode (ZMod p) ι // D.IsLCD } where
  r D₁ D₂ := TauCeti.IsMonomialEquivalent D₁.1 D₂.1
  iseqv :=
    { refl := fun D ↦ TauCeti.IsMonomialEquivalent.refl D.1
      symm := fun h ↦ h.symm
      trans := fun h1 h2 ↦ h1.trans h2 }

/-- Theorem `thm7a` of the paper (equivalence of quotients): monomial equivalence classes of
$E_p$-LCD codes of length `ι` correspond bijectively via $C \mapsto \mathrm{Res}(C)$ and
$D \mapsto r D \oplus t D$ to monomial equivalence classes of $\mathbb{F}_p$-LCD codes of length
`ι`. -/
def leftLCDQuotientEquiv (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] :
    Quotient (leftLCDSetoid p ι) ≃ Quotient (fpLCDSetoid p ι) where
  toFun := Quotient.map
    (fun C ↦ ⟨resCode C.1, (isLeftLCD_iff_isFree_and_resCode_isLCD C.1).mp C.2 |>.2⟩)
    (fun B C h ↦ by
      change TauCeti.IsMonomialEquivalent (resCode B.1) (resCode C.1)
      exact (isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        B.2.isFreeEpCode C.2.isFreeEpCode).mp h)
  invFun := Quotient.map
    (fun D ↦ ⟨ofResTor D.1 D.1 le_rfl,
      (isLeftLCD_iff_isFree_and_resCode_isLCD (ofResTor D.1 D.1 le_rfl)).mpr
        ⟨isFreeEpCode_ofResTor D.1, by simp [D.2]⟩⟩)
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
      have hfree := C.2.isFreeEpCode
      have heq : ofResTor (resCode C.1) (resCode C.1) le_rfl = C.1 := by
        ext x
        change x ∈ ofResTor (resCode C.1) (resCode C.1) le_rfl ↔ x ∈ C.1
        rw [mem_iff_alpha_beta, mem_iff_alpha_beta, resCode_ofResTor, torCode_ofResTor,
          ← (isFreeEpCode_iff C.1).mp hfree]
      rw [heq]
      exact (leftLCDSetoid p ι).refl C
  right_inv q := by
    induction q using Quotient.ind with
    | _ D =>
      apply Quotient.sound
      change TauCeti.IsMonomialEquivalent (resCode (ofResTor D.1 D.1 le_rfl)) D.1
      rw [resCode_ofResTor]
      exact (fpLCDSetoid p ι).refl D

/-- Theorem `thm7a` of the paper: the number of monomial inequivalent $E_p$-LCD codes and the
number of monomial inequivalent $\mathbb{F}_p$-LCD codes of the same length are equal. -/
theorem natCard_leftLCDQuotient_eq (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] :
    Nat.card (Quotient (leftLCDSetoid p ι)) = Nat.card (Quotient (fpLCDSetoid p ι)) :=
  Nat.card_congr (leftLCDQuotientEquiv p ι)

/-- Theorem `thm 5E` of the paper: if $C$ is a nonzero free $E_p$-linear code, then the minimum
Hamming distances of $C$ and $\mathrm{Res}(C)$ are equal. -/
theorem IsFreeEpCode.hammingMinDist_eq_resCode {p : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι]
    {C : EpCode p ι} (hfree : IsFreeEpCode C) (hne : C ≠ ⊥) :
    Set.hammingMinDist (C : Set (ι → Ep p)) =
      Set.hammingMinDist (resCode C : Set (ι → ZMod p)) := by
  classical
  have hres_ne : resCode C ≠ ⊥ := by
    intro hbot
    apply hne
    ext x
    change x ∈ C ↔ x ∈ (⊥ : EpCode p ι)
    rw [mem_iff_alpha_beta, mem_bot, hbot, ← (isFreeEpCode_iff C).mp hfree, hbot,
      Submodule.mem_bot, Submodule.mem_bot]
    constructor
    · rintro ⟨ha, hb⟩
      funext i
      rw [Ep.tAdic_decomp (x i), congrFun ha i, congrFun hb i]
      simp
    · rintro rfl
      exact ⟨by funext i; simp, by funext i; simp⟩
  apply le_antisymm
  · obtain ⟨u, hu, hu0, hwt⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (E := (resCode C).toAddSubgroup)
        (fun h ↦ hres_ne (Submodule.toAddSubgroup_injective h))
    have hru_mem : (fun i ↦ u i • Ep.rEp p) ∈ C :=
      mem_toZModSubmodule.mp (rSubmodule_resCode_le C (mem_rSubmodule_iff.mpr ⟨u, hu, rfl⟩))
    have hru_ne : (fun i ↦ u i • Ep.rEp p) ≠ 0 := by
      intro h0
      apply hu0
      funext i
      have hi := congrArg (Ep.alpha p) (congrFun h0 i)
      simpa using hi
    have hnorm : hammingNorm (fun i ↦ u i • Ep.rEp p) = hammingNorm u := by
      simp only [hammingNorm]
      refine Finset.card_bij (fun i _ ↦ i) ?_ (fun _ _ _ _ h ↦ h) ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi ⊢
        intro hui
        exact hi (by simp [hui])
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi ⊢
        refine ⟨i, ?_, rfl⟩
        intro h0
        have hai := congrArg (Ep.alpha p) h0
        simp only [Ep.alpha_smul, Ep.alpha_rEp, mul_one, map_zero] at hai
        exact hi hai
    exact (Set.hammingMinDist_le_hammingNorm C.zero_mem hru_mem hru_ne).trans
      (hnorm.trans hwt).le
  · obtain ⟨z, hz, hz0, hwt⟩ :=
      Set.exists_hammingNorm_eq_hammingMinDist (E := C.toZModSubmodule.toAddSubgroup)
        (fun h ↦ hne (eq_bot_iff_forall.mpr fun x hx ↦
          AddSubgroup.mem_bot.mp (h ▸ (mem_toZModSubmodule.mpr hx :
            x ∈ C.toZModSubmodule.toAddSubgroup))))
    have hcarrier : (C.toZModSubmodule.toAddSubgroup : Set (ι → Ep p)) = (C : Set (ι → Ep p)) :=
      Set.ext fun x ↦ mem_toZModSubmodule
    rw [hcarrier] at hwt
    rw [← hwt]
    have hzC : z ∈ C := mem_toZModSubmodule.mp hz
    rcases (mem_iff_alpha_beta C z).mp hzC with ⟨hz1, hz2⟩
    rw [← (isFreeEpCode_iff C).mp hfree] at hz2
    by_cases h1 : (fun i ↦ Ep.alpha p (z i)) = 0
    · have h2 : (fun i ↦ Ep.beta p (z i)) ≠ 0 := by
        intro h20
        apply hz0
        funext i
        have hai : Ep.alpha p (z i) = 0 := congrFun h1 i
        have hbi : Ep.beta p (z i) = 0 := congrFun h20 i
        rw [Ep.tAdic_decomp (z i), hai, hbi]
        simp
      have hd2 : Set.hammingMinDist (resCode C : Set (ι → ZMod p)) ≤
          hammingNorm (fun i ↦ Ep.beta p (z i)) :=
        Set.hammingMinDist_le_hammingNorm (resCode C).zero_mem hz2 h2
      have hle : hammingNorm (fun i ↦ Ep.beta p (z i)) ≤ hammingNorm z := by
        simp only [hammingNorm]
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi ⊢
        intro hzi
        exact hi (by simp [hzi])
      exact hd2.trans hle
    · have hd1 : Set.hammingMinDist (resCode C : Set (ι → ZMod p)) ≤
          hammingNorm (fun i ↦ Ep.alpha p (z i)) :=
        Set.hammingMinDist_le_hammingNorm (resCode C).zero_mem hz1 h1
      have hle : hammingNorm (fun i ↦ Ep.alpha p (z i)) ≤ hammingNorm z := by
        simp only [hammingNorm]
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq] at hi ⊢
        intro hzi
        exact hi (by simp [hzi])
      exact hd1.trans hle

/-- `Setoid` of $E_p$-LCD codes of length `ι` and minimum distance `d` modulo monomial
equivalence over $E_p$. -/
def leftLCDWithDistSetoid (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Setoid { C : EpCode p ι // IsLeftLCD C ∧ Set.hammingMinDist (C : Set (ι → Ep p)) = d } where
  r B C := IsEpMonomialEquivalent B.1 C.1
  iseqv :=
    { refl := fun C ↦ (leftLCDSetoid p ι).refl ⟨C.1, C.2.1⟩
      symm := fun {B C} h ↦ (leftLCDSetoid p ι).symm (a := ⟨B.1, B.2.1⟩) (b := ⟨C.1, C.2.1⟩) h
      trans := fun {A B C} h1 h2 ↦
        (leftLCDSetoid p ι).trans (a := ⟨A.1, A.2.1⟩) (b := ⟨B.1, B.2.1⟩) (c := ⟨C.1, C.2.1⟩)
          h1 h2 }

/-- `Setoid` of $\mathbb{F}_p$-LCD codes of length `ι` and minimum distance `d` modulo monomial
equivalence over $\mathbb{F}_p$. -/
def fpLCDWithDistSetoid (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Setoid { D : LinearCode (ZMod p) ι //
      D.IsLCD ∧ Set.hammingMinDist (D : Set (ι → ZMod p)) = d } where
  r D₁ D₂ := TauCeti.IsMonomialEquivalent D₁.1 D₂.1
  iseqv :=
    { refl := fun D ↦ (fpLCDSetoid p ι).refl ⟨D.1, D.2.1⟩
      symm := fun h ↦ h.symm
      trans := fun h1 h2 ↦ h1.trans h2 }

/-- Theorem `thm11` of the paper (equivalence of quotients): bijection between monomial
equivalence classes of $E_p$-LCD codes of length `ι` with minimum distance `d` and those of
$\mathbb{F}_p$-LCD codes of length `ι` with minimum distance `d`. -/
def leftLCDWithDistQuotientEquiv (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Quotient (leftLCDWithDistSetoid p ι d) ≃ Quotient (fpLCDWithDistSetoid p ι d) where
  toFun := Quotient.map
    (fun ⟨C, hLCD, hd⟩ ↦ ⟨resCode C,
      (isLeftLCD_iff_isFree_and_resCode_isLCD C).mp hLCD |>.2, by
        by_cases hbot : C = ⊥
        · have hres_bot : resCode C = ⊥ := by
            rw [hbot]
            ext u
            simp only [mem_resCode_iff, mem_bot, Submodule.mem_bot]
            exact ⟨by rintro ⟨_, rfl, rfl⟩; funext i; simp,
              by rintro rfl; exact ⟨0, rfl, by funext i; simp⟩⟩
          have hsub_C : Set.Subsingleton ((⊥ : EpCode p ι) : Set (ι → Ep p)) :=
            Set.subsingleton_singleton (a := (0 : ι → Ep p))
          have hsub_res : Set.Subsingleton (resCode C : Set (ι → ZMod p)) := by
            rw [hres_bot]; exact Set.subsingleton_singleton
          rw [← hd]
          have h1 : Set.hammingMinDist (resCode C : Set (ι → ZMod p)) = 0 :=
            Set.hammingMinDist_eq_zero_of_subsingleton hsub_res
          have h2 : Set.hammingMinDist (C : Set (ι → Ep p)) = 0 := by
            rw [hbot]; exact Set.hammingMinDist_eq_zero_of_subsingleton hsub_C
          exact h1.trans h2.symm
        · rw [← hd]
          exact (hLCD.isFreeEpCode.hammingMinDist_eq_resCode hbot).symm⟩)
    (fun B C h ↦ by
      change TauCeti.IsMonomialEquivalent (resCode B.1) (resCode C.1)
      exact (isEpMonomialEquivalent_iff_resCode_isMonomialEquivalent
        B.2.1.isFreeEpCode C.2.1.isFreeEpCode).mp h)
  invFun := Quotient.map
    (fun ⟨D, hLCD, hd⟩ ↦ ⟨ofResTor D D le_rfl,
      ⟨(isLeftLCD_iff_isFree_and_resCode_isLCD (ofResTor D D le_rfl)).mpr
        ⟨isFreeEpCode_ofResTor D, by simp [hLCD]⟩, by
        by_cases hbot : D = ⊥
        · have hCbot : ofResTor D D le_rfl = ⊥ := by
            rw [hbot]
            ext x
            change x ∈ ofResTor (⊥ : LinearCode (ZMod p) ι) (⊥ : LinearCode (ZMod p) ι) le_rfl ↔
              x ∈ (⊥ : EpCode p ι)
            rw [mem_iff_alpha_beta, mem_bot, resCode_ofResTor, torCode_ofResTor,
              Submodule.mem_bot, Submodule.mem_bot]
            constructor
            · rintro ⟨ha, hb⟩
              funext i
              rw [Ep.tAdic_decomp (x i), congrFun ha i, congrFun hb i]
              simp
            · rintro rfl; exact ⟨by funext i; simp, by funext i; simp⟩
          have hsub_C : Set.Subsingleton ((⊥ : EpCode p ι) : Set (ι → Ep p)) :=
            Set.subsingleton_singleton (a := (0 : ι → Ep p))
          rw [← hd, hCbot, hbot]
          exact (Set.hammingMinDist_eq_zero_of_subsingleton hsub_C).trans
            (Set.hammingMinDist_eq_zero_of_subsingleton
              Set.subsingleton_singleton).symm
        · have hCne : ofResTor D D le_rfl ≠ ⊥ := by
            intro hC0
            apply hbot
            have hres0 := congrArg resCode hC0
            rw [resCode_ofResTor] at hres0
            ext u
            rw [hres0]
            simp only [mem_resCode_iff, mem_bot, Submodule.mem_bot]
            exact ⟨by rintro ⟨_, rfl, rfl⟩; funext i; simp,
              by rintro rfl; exact ⟨0, rfl, by funext i; simp⟩⟩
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
      exact (leftLCDSetoid p ι).refl ⟨C.1, C.2.1⟩
  right_inv q := by
    induction q using Quotient.ind with
    | _ D =>
      apply Quotient.sound
      change TauCeti.IsMonomialEquivalent (resCode (ofResTor D.1 D.1 le_rfl)) D.1
      rw [resCode_ofResTor]
      exact (fpLCDSetoid p ι).refl ⟨D.1, D.2.1⟩

/-- Theorem `thm11` of the paper: the number of monomial inequivalent $E_p$-LCD codes of length
$n$ with minimum distance $d$ is equal to the number of monomial inequivalent $\mathbb{F}_p$-LCD
codes of length $n$ with minimum distance $d$. -/
theorem natCard_leftLCDWithDistQuotient_eq (p : ℕ) [Fact p.Prime] (ι : Type*) [Fintype ι] (d : ℕ) :
    Nat.card (Quotient (leftLCDWithDistSetoid p ι d)) =
      Nat.card (Quotient (fpLCDWithDistSetoid p ι d)) :=
  Nat.card_congr (leftLCDWithDistQuotientEquiv p ι d)

end Quotients

section TernaryLowerBoundAndCounterexamples

/-- Ternary LCD lower bound theorem (Theorem 3.10, Section 3, line 326): if $\phi(n, m)$ denotes
the number of ternary LCD codes of length $n$ and dimension $m$, then there exist at least
$\sum_{m=0}^n \lceil \phi(n, m) / (2^{n-1} n!) \rceil$ monomial inequivalent $E_3$-LCD codes of
length $n$. -/
theorem sum_ceil_phi_le_natCard_leftLCDQuotient_three (n : ℕ) :
    (∑ m ∈ Finset.range (n + 1),
      Nat.ceil ((Nat.card { D : LinearCode (ZMod 3) (Fin n) //
        D.IsLCD ∧ Module.finrank (ZMod 3) D = m } : ℚ) /
        ((2 ^ (n - 1) * Nat.factorial n : ℕ) : ℚ))) ≤
      Nat.card (Quotient (leftLCDSetoid 3 (Fin n))) := by
  classical
  rw [natCard_leftLCDQuotient_eq 3 (Fin n)]
  let Param := (Fin n → (ZMod 3)ˣ) × Equiv.Perm (Fin n)
  have hParamCard : Fintype.card Param = 2 ^ n * Nat.factorial n := by
    simp [Param, Fintype.card_prod, ZMod.card_units_eq_totient,
      Nat.totient_prime Nat.prime_three, Fintype.card_perm]
  let act : LinearCode (ZMod 3) (Fin n) → Param → LinearCode (ZMod 3) (Fin n) :=
    fun D g ↦ D.map (TauCeti.monomialEquiv g.1 g.2).toLinearMap
  have horbit_card : ∀ D : LinearCode (ZMod 3) (Fin n),
      (Finset.univ.image (act D)).card ≤ 2 ^ (n - 1) * Nat.factorial n := by
    intro D
    by_cases hn : n = 0
    · subst hn
      calc (Finset.univ.image (act D)).card
          ≤ Finset.univ.card := Finset.card_image_le
        _ = Fintype.card Param := Finset.card_univ
        _ = 2 ^ (0 - 1) * Nat.factorial 0 := by simp [hParamCard]
    · have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        conv_lhs => rw [← Nat.sub_add_cancel hn1, pow_succ']
      have hact_flip : ∀ (g : Param), act D (-g.1, g.2) = act D g := by
        intro g
        ext x
        simp only [act, Submodule.mem_map, LinearEquiv.coe_coe]
        constructor
        · rintro ⟨y, hy, rfl⟩
          refine ⟨-y, D.neg_mem hy, ?_⟩
          funext j
          simp [TauCeti.monomialEquiv_apply]
        · rintro ⟨y, hy, rfl⟩
          refine ⟨-y, D.neg_mem hy, ?_⟩
          funext j
          simp [TauCeti.monomialEquiv_apply]
      have hflip_ne : ∀ g : Param, (-g.1, g.2) ≠ g := by
        intro g h
        have hu : -g.1 = g.1 := congrArg Prod.fst h
        have hn1 : 0 < n := Nat.pos_of_ne_zero hn
        have h0 : -(g.1 ⟨0, hn1⟩) = g.1 ⟨0, hn1⟩ := congrFun hu ⟨0, hn1⟩
        have hval : (-1 : ZMod 3) * (g.1 ⟨0, hn1⟩ : ZMod 3) =
            1 * (g.1 ⟨0, hn1⟩ : ZMod 3) := by
          simpa using congrArg Units.val h0
        have hcancel : (-1 : ZMod 3) = 1 := mul_right_cancel₀ (g.1 ⟨0, hn1⟩).ne_zero hval
        revert hcancel
        decide
      have h2le : 2 * (Finset.univ.image (act D)).card ≤ Fintype.card Param := by
        rw [← Finset.card_univ, Finset.card_eq_sum_card_image (act D) Finset.univ]
        have hfib : ∀ c ∈ Finset.univ.image (act D),
            2 ≤ (Finset.univ.filter fun g : Param ↦ act D g = c).card := by
          intro c hc
          rcases Finset.mem_image.mp hc with ⟨g, _, rfl⟩
          have hsub : ({(-g.1, g.2), g} : Finset Param) ⊆
              Finset.univ.filter fun g' : Param ↦ act D g' = act D g := by
            intro g' hg'
            simp only [Finset.mem_insert, Finset.mem_singleton] at hg'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rcases hg' with rfl | rfl
            · exact hact_flip g
            · rfl
          calc 2 = ({(-g.1, g.2), g} : Finset Param).card := (Finset.card_pair (hflip_ne g)).symm
            _ ≤ (Finset.univ.filter fun g' : Param ↦ act D g' = act D g).card :=
              Finset.card_le_card hsub
        simpa [Finset.sum_const, smul_eq_mul, mul_comm] using Finset.sum_le_sum hfib
      rw [hParamCard, h2pow] at h2le
      exact Nat.le_of_mul_le_mul_left (by simpa [mul_assoc] using h2le) (by decide : 0 < 2)
  let X (m : ℕ) := { D : LinearCode (ZMod 3) (Fin n) // D.IsLCD ∧ Module.finrank (ZMod 3) D = m }
  let toLCD {m : ℕ} (D : X m) : { D : LinearCode (ZMod 3) (Fin n) // D.IsLCD } := ⟨D.1, D.2.1⟩
  let R (m : ℕ) : Setoid (X m) := Setoid.comap toLCD (fpLCDSetoid 3 (Fin n))
  have hceil_le : ∀ m : ℕ,
      Nat.ceil ((Nat.card (X m) : ℚ) / ((2 ^ (n - 1) * Nat.factorial n : ℕ) : ℚ)) ≤
        Nat.card (Quotient (R m)) := by
    intro m
    let B := 2 ^ (n - 1) * Nat.factorial n
    have hBpos : 0 < B := Nat.mul_pos (pow_pos (by decide) _) (Nat.factorial_pos n)
    rw [Nat.ceil_le, div_le_iff₀ (Nat.cast_pos.mpr hBpos)]
    norm_cast
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcov : (Finset.univ : Finset (X m)) ⊆
        (Finset.univ : Finset (Quotient (R m))).biUnion
          (fun q ↦ (Finset.univ.image (act (Quotient.out q).1)).preimage Subtype.val
            (Subtype.val_injective.injOn)) := by
      intro D _
      rw [Finset.mem_biUnion]
      refine ⟨Quotient.mk (R m) D, Finset.mem_univ _, ?_⟩
      rw [Finset.mem_preimage, Finset.mem_image]
      have heq : TauCeti.IsMonomialEquivalent (Quotient.out (Quotient.mk (R m) D)).1 D.1 :=
        Quotient.exact (Quotient.out_eq (Quotient.mk (R m) D))
      rcases TauCeti.isMonomialEquivalent_iff.mp heq with ⟨u, e, hmap⟩
      exact ⟨(u, e), Finset.mem_univ _, hmap⟩
    calc Fintype.card (X m)
        = (Finset.univ : Finset (X m)).card := (Finset.card_univ).symm
      _ ≤ ((Finset.univ : Finset (Quotient (R m))).biUnion
            (fun q ↦ (Finset.univ.image (act (Quotient.out q).1)).preimage Subtype.val
              (Subtype.val_injective.injOn))).card := Finset.card_le_card hcov
      _ ≤ ∑ q : Quotient (R m),
            ((Finset.univ.image (act (Quotient.out q).1)).preimage Subtype.val
              (Subtype.val_injective.injOn)).card := Finset.card_biUnion_le
      _ ≤ ∑ _q : Quotient (R m), B := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [Finset.card_preimage]
          exact (Finset.card_filter_le _ _).trans (horbit_card _)
      _ = Fintype.card (Quotient (R m)) * B := by simp [Finset.sum_const, smul_eq_mul]
  let inj : (Σ m : Finset.range (n + 1), Quotient (R m.1)) → Quotient (fpLCDSetoid 3 (Fin n)) :=
    fun ⟨m, q⟩ ↦ Quotient.map toLCD (fun _ _ h ↦ h) q
  have hinj : Function.Injective inj := by
    rintro ⟨⟨m₁, hm₁⟩, q₁⟩ ⟨⟨m₂, hm₂⟩, q₂⟩ h
    induction q₁ using Quotient.ind with
    | _ D₁ =>
      induction q₂ using Quotient.ind with
      | _ D₂ =>
        have hmeq : TauCeti.IsMonomialEquivalent D₁.1 D₂.1 := Quotient.exact h
        have hdim : m₁ = m₂ := D₁.2.2.symm.trans (hmeq.finrank_eq.trans D₂.2.2)
        subst hdim
        have hq : Quotient.mk (R m₁) D₁ = Quotient.mk (R m₁) D₂ := Quotient.sound hmeq
        exact Sigma.ext rfl (heq_of_eq hq)
  calc ∑ m ∈ Finset.range (n + 1),
        Nat.ceil ((Nat.card (X m) : ℚ) / ((2 ^ (n - 1) * Nat.factorial n : ℕ) : ℚ))
      ≤ ∑ m ∈ Finset.range (n + 1), Nat.card (Quotient (R m)) :=
        Finset.sum_le_sum fun m _ ↦ hceil_le m
    _ = ∑ m ∈ Finset.range (n + 1), Fintype.card (Quotient (R m)) := by
        simp [Nat.card_eq_fintype_card]
    _ = Fintype.card (Σ m : Finset.range (n + 1), Quotient (R m.1)) := by
        rw [Fintype.card_sigma,
          ← Finset.sum_coe_sort (Finset.range (n + 1)) (fun m ↦ Fintype.card (Quotient (R m)))]
    _ ≤ Fintype.card (Quotient (fpLCDSetoid 3 (Fin n))) := Fintype.card_le_of_injective inj hinj
    _ = Nat.card (Quotient (fpLCDSetoid 3 (Fin n))) := (Nat.card_eq_fintype_card).symm

/-- Examples 1 and 2 of the paper (lines 279–281 and 361–363): the $E_2$-linear codes
$B = \{000, rr0, ss0, tt0, 0t0, rs0, sr0, t00\}$ and
$C = \{000, r0r, s0s, t0t, 0t0, rtr, sts, ttt\}$ are non-free ($m_2 = 1 > 0$), have monomial
equivalent residue codes over $\mathbb{F}_2$, yet are not monomial equivalent over $E_2$
($|B_{\mathrm{wt}=1}| = 2 \neq 1 = |C_{\mathrm{wt}=1}|$), and $B$ satisfies $d(B) = 1 \neq 2 =
d(\mathrm{Res}(B))$, showing that neither Theorem `thm4E` nor Theorem `thm 5E` extends to
non-free $E_p$-linear codes. -/
theorem example_nonFree_counterexamples :
    let resB : LinearCode (ZMod 2) (Fin 3) :=
      (Matrix.of ![![(1 : ZMod 2), 1, 0]]).generatedBy
    let torB : LinearCode (ZMod 2) (Fin 3) :=
      (Matrix.of ![![(1 : ZMod 2), 1, 0], ![0, 1, 0]]).generatedBy
    let resC : LinearCode (ZMod 2) (Fin 3) :=
      (Matrix.of ![![(1 : ZMod 2), 0, 1]]).generatedBy
    let torC : LinearCode (ZMod 2) (Fin 3) :=
      (Matrix.of ![![(1 : ZMod 2), 0, 1], ![0, 1, 0]]).generatedBy
    let B : EpCode 2 (Fin 3) := ofResTor resB torB (by
      intro x hx
      rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
      refine Matrix.mem_generatedBy_iff.mpr ⟨![a 0, 0], ?_⟩
      ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct])
    let C : EpCode 2 (Fin 3) := ofResTor resC torC (by
      intro x hx
      rcases Matrix.mem_generatedBy_iff.mp hx with ⟨a, rfl⟩
      refine Matrix.mem_generatedBy_iff.mpr ⟨![a 0, 0], ?_⟩
      ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct])
    ¬ IsFreeEpCode B ∧
    ¬ IsFreeEpCode C ∧
    TauCeti.IsMonomialEquivalent (resCode B) (resCode C) ∧
    ¬ IsEpMonomialEquivalent B C ∧
    Set.hammingMinDist (B : Set (Fin 3 → Ep 2)) ≠
      Set.hammingMinDist (resCode B : Set (Fin 3 → ZMod 2)) := by
  intro resB torB resC torC B C
  have hresB : resCode B = resB := resCode_ofResTor _ _ _
  have htorB : torCode B = torB := torCode_ofResTor _ _ _
  have hresC : resCode C = resC := resCode_ofResTor _ _ _
  have htorC : torCode C = torC := torCode_ofResTor _ _ _
  have hnotFreeB : ¬ IsFreeEpCode B := by
    rw [isFreeEpCode_iff, hresB, htorB]
    intro h
    have hmem : (![(0 : ZMod 2), 1, 0]) ∈ resB := by
      rw [h]
      refine Matrix.mem_generatedBy_iff.mpr ⟨![0, 1], ?_⟩
      ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct]
    rcases Matrix.mem_generatedBy_iff.mp hmem with ⟨a, ha⟩
    have h0 : a 0 = 0 := by simpa [Matrix.vecMul, dotProduct] using congrFun ha 0
    have h1 : a 0 = 1 := by simpa [Matrix.vecMul, dotProduct] using congrFun ha 1
    rw [h0] at h1
    exact zero_ne_one h1
  have hnotFreeC : ¬ IsFreeEpCode C := by
    rw [isFreeEpCode_iff, hresC, htorC]
    intro h
    have hmem : (![(0 : ZMod 2), 1, 0]) ∈ resC := by
      rw [h]
      refine Matrix.mem_generatedBy_iff.mpr ⟨![0, 1], ?_⟩
      ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct]
    rcases Matrix.mem_generatedBy_iff.mp hmem with ⟨a, ha⟩
    have h0 : a 0 = 0 := by simpa [Matrix.vecMul, dotProduct] using congrFun ha 0
    have h1 : a 0 = 1 := by simpa [Matrix.vecMul, dotProduct] using congrFun ha 1
    rw [h0] at h1
    exact zero_ne_one h1
  have hres_equiv : TauCeti.IsMonomialEquivalent (resCode B) (resCode C) := by
    rw [hresB, hresC, TauCeti.isMonomialEquivalent_iff]
    refine ⟨1, Equiv.swap 1 2, ?_⟩
    have hmemB : ∀ y : Fin 3 → ZMod 2,
        y ∈ resB ↔ ∃ a : Fin 1 → ZMod 2, Matrix.vecMul a (Matrix.of ![![(1 : ZMod 2), 1, 0]]) = y :=
      fun _ ↦ Matrix.mem_generatedBy_iff
    have hmemC : ∀ y : Fin 3 → ZMod 2,
        y ∈ resC ↔ ∃ a : Fin 1 → ZMod 2, Matrix.vecMul a (Matrix.of ![![(1 : ZMod 2), 0, 1]]) = y :=
      fun _ ↦ Matrix.mem_generatedBy_iff
    ext x
    rw [Submodule.mem_map, hmemC]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rcases (hmemB y).mp hy with ⟨a, rfl⟩
      refine ⟨a, ?_⟩
      ext j; fin_cases j <;>
        simp [Matrix.vecMul, dotProduct, Matrix.vecHead, Equiv.swap_apply_of_ne_of_ne]
    · rintro ⟨a, rfl⟩
      refine ⟨Matrix.vecMul a (Matrix.of ![![(1 : ZMod 2), 1, 0]]), (hmemB _).mpr ⟨a, rfl⟩, ?_⟩
      ext j; fin_cases j <;>
        simp [Matrix.vecMul, dotProduct, Matrix.vecHead, Equiv.swap_apply_of_ne_of_ne]
  have hw2_mem : ![0, Ep.tEp 2, 0] ∈ B := by
    rw [mem_iff_alpha_beta, hresB, htorB]
    refine ⟨Matrix.mem_generatedBy_iff.mpr ⟨0, by
        ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct]⟩,
      Matrix.mem_generatedBy_iff.mpr ⟨![0, 1], ?_⟩⟩
    ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct]
  have hw2_ne : (![0, Ep.tEp 2, 0] : Fin 3 → Ep 2) ≠ 0 := by
    intro h; have := congrArg Ep.snd (congrFun h 1); simp at this
  have hw2_norm : hammingNorm (![0, Ep.tEp 2, 0] : Fin 3 → Ep 2) = 1 := by
    have h1 : Ep.tEp 2 ≠ 0 := by
      intro h; have := congrArg Ep.snd h; simp at this
    have hflt : (Finset.univ.filter fun i : Fin 3 ↦
        (![0, Ep.tEp 2, 0] : Fin 3 → Ep 2) i ≠ 0) = {1} := by
      ext i; fin_cases i <;> simp [h1]
    rw [hammingNorm, hflt, Finset.card_singleton]
  have hz2_cases : ∀ z : ZMod 2, z = 0 ∨ z = 1 := fun z ↦ by
    revert z; decide
  have hnotEquiv : ¬ IsEpMonomialEquivalent B C := by
    rw [isEpMonomialEquivalent_iff_exists_units_equiv]
    rintro ⟨u, e, hset⟩
    have hw1 : ![Ep.tEp 2, 0, 0] ∈ B := by
      rw [mem_iff_alpha_beta, hresB, htorB]
      refine ⟨Matrix.mem_generatedBy_iff.mpr ⟨0, by
          ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct]⟩,
        Matrix.mem_generatedBy_iff.mpr ⟨![1, 1], ?_⟩⟩
      ext j; fin_cases j <;>
        simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] <;> decide
    have h1_im : ![Ep.tEp 2, 0, 0] ∈ epMonomialAction u e '' (C : Set (Fin 3 → Ep 2)) :=
      hset ▸ hw1
    have h2_im : ![0, Ep.tEp 2, 0] ∈ epMonomialAction u e '' (C : Set (Fin 3 → Ep 2)) :=
      hset ▸ hw2_mem
    rcases h1_im with ⟨y₁, hy₁C, hy₁_eq⟩
    rcases h2_im with ⟨y₂, hy₂C, hy₂_eq⟩
    have hy_one_pos : ∀ y ∈ C, hammingNorm y = 1 → y = ![0, Ep.tEp 2, 0] := by
      intro y hy hwt1
      rcases (mem_iff_alpha_beta C y).mp hy with ⟨ha, hb⟩
      rw [hresC] at ha
      rw [htorC] at hb
      rcases Matrix.mem_generatedBy_iff.mp ha with ⟨a, ha_eq⟩
      rcases Matrix.mem_generatedBy_iff.mp hb with ⟨b, hb_eq⟩
      have ha0 : a 0 = 0 := by
        rcases hz2_cases (a 0) with h0 | ha1'
        · exact h0
        · exfalso
          have hpos0 : y 0 ≠ 0 := by
            intro h0
            have := congrArg (Ep.alpha 2) h0
            have ha_0 := congrFun ha_eq 0
            simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_fin_one, ha1', mul_one] at ha_0
            rw [← ha_0] at this; simp at this
          have hpos2 : y 2 ≠ 0 := by
            intro h2
            have := congrArg (Ep.alpha 2) h2
            have ha_2 := congrFun ha_eq 2
            simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_one, Fin.isValue, Matrix.of_apply,
              Matrix.cons_val_fin_one, ha1'] at ha_2
            have ha_2' : (1 : ZMod 2) = Ep.alpha 2 (y 2) := by
              simpa using ha_2
            rw [← ha_2'] at this; simp at this
          have hge2 : 2 ≤ hammingNorm y := by
            have hsub : ({0, 2} : Finset (Fin 3)) ⊆
                Finset.univ.filter fun i : Fin 3 ↦ y i ≠ 0 := by
              intro i hi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hi with rfl | rfl <;> assumption
            calc 2 = ({0, 2} : Finset (Fin 3)).card := by decide
              _ ≤ hammingNorm y := Finset.card_le_card hsub
          omega
      have ha_zero : ∀ j : Fin 3, Ep.alpha 2 (y j) = 0 := by
        intro j
        rw [← congrFun ha_eq j]
        fin_cases j <;> simp [Matrix.vecMul, dotProduct, ha0]
      have hb0 : b 0 = 0 := by
        rcases hz2_cases (b 0) with h0 | hb1'
        · exact h0
        · exfalso
          have hpos0 : y 0 ≠ 0 := by
            intro h0
            have := congrArg (Ep.beta 2) h0
            have hb_0 := congrFun hb_eq 0
            simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hb1', mul_one,
              mul_zero, add_zero] at hb_0
            rw [← hb_0] at this; simp at this
          have hpos2 : y 2 ≠ 0 := by
            intro h2
            have := congrArg (Ep.beta 2) h2
            have hb_2 := congrFun hb_eq 2
            simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hb1'] at hb_2
            have hb_2' : (1 : ZMod 2) = Ep.beta 2 (y 2) := by
              simpa using hb_2
            rw [← hb_2'] at this; simp at this
          have hge2 : 2 ≤ hammingNorm y := by
            have hsub : ({0, 2} : Finset (Fin 3)) ⊆
                Finset.univ.filter fun i : Fin 3 ↦ y i ≠ 0 := by
              intro i hi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
              rcases hi with rfl | rfl <;> assumption
            calc 2 = ({0, 2} : Finset (Fin 3)).card := by decide
              _ ≤ hammingNorm y := Finset.card_le_card hsub
          omega
      have hb1_val : b 1 = 1 := by
        rcases hz2_cases (b 1) with hb10' | h1
        · exfalso
          have hy0 : y = 0 := by
            funext j
            rw [Ep.tAdic_decomp (y j), ha_zero j, ← congrFun hb_eq j]
            fin_cases j <;> simp [Matrix.vecMul, dotProduct, hb0, hb10']
          simp [hy0] at hwt1
        · exact h1
      funext j
      rw [Ep.tAdic_decomp (y j), ha_zero j, ← congrFun hb_eq j]
      fin_cases j <;> simp [Matrix.vecMul, dotProduct, hb0, hb1_val]
    have hwt_y1 : hammingNorm y₁ = 1 := by
      have h := hammingDist_epMonomialAction u e y₁ 0
      have hact0 : epMonomialAction u e 0 = 0 := by funext j; simp [epMonomialAction_apply]
      rw [hy₁_eq, hact0, hammingDist_zero_right, hammingDist_zero_right] at h
      rw [← h]
      have h1 : Ep.tEp 2 ≠ 0 := by
        intro h'; have := congrArg Ep.snd h'; simp at this
      have hflt : (Finset.univ.filter fun i : Fin 3 ↦
          (![Ep.tEp 2, 0, 0] : Fin 3 → Ep 2) i ≠ 0) = {0} := by
        ext i; fin_cases i <;> simp [h1]
      rw [hammingNorm, hflt, Finset.card_singleton]
    have hwt_y2 : hammingNorm y₂ = 1 := by
      have h := hammingDist_epMonomialAction u e y₂ 0
      have hact0 : epMonomialAction u e 0 = 0 := by funext j; simp [epMonomialAction_apply]
      rw [hy₂_eq, hact0, hammingDist_zero_right, hammingDist_zero_right] at h
      rw [← h, hw2_norm]
    have hy12 : y₁ = y₂ := (hy_one_pos y₁ hy₁C hwt_y1).trans (hy_one_pos y₂ hy₂C hwt_y2).symm
    have heq_vec : (![Ep.tEp 2, 0, 0] : Fin 3 → Ep 2) = ![0, Ep.tEp 2, 0] := by
      rw [← hy₁_eq, ← hy₂_eq, hy12]
    have h0 := congrArg Ep.snd (congrFun heq_vec 0)
    simp at h0
  refine ⟨hnotFreeB, hnotFreeC, hres_equiv, hnotEquiv, ?_⟩
  have hdB : Set.hammingMinDist (B : Set (Fin 3 → Ep 2)) = 1 := by
    apply le_antisymm
    · exact (Set.hammingMinDist_le_hammingNorm B.zero_mem hw2_mem hw2_ne).trans hw2_norm.le
    · rw [Nat.succ_le_iff, Set.hammingMinDist_pos_iff]
      exact ⟨0, B.zero_mem, ![0, Ep.tEp 2, 0], hw2_mem, hw2_ne.symm⟩
  have hdResB : Set.hammingMinDist (resCode B : Set (Fin 3 → ZMod 2)) = 2 := by
    rw [hresB]
    apply le_antisymm
    · have hmem : (![(1 : ZMod 2), 1, 0]) ∈ resB :=
        Matrix.mem_generatedBy_iff.mpr ⟨![1], by
          ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct]⟩
      have hne0 : (![(1 : ZMod 2), 1, 0]) ≠ 0 := by
        intro h; have := congrFun h 0; simp at this
      calc Set.hammingMinDist (resB : Set (Fin 3 → ZMod 2))
          ≤ hammingNorm (![(1 : ZMod 2), 1, 0]) :=
            Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem resB) hmem hne0
        _ = 2 := by decide
    · have hne_bot : resB ≠ ⊥ := by
        intro hbot
        have hmem : (![(1 : ZMod 2), 1, 0]) ∈ resB :=
          Matrix.mem_generatedBy_iff.mpr ⟨![1], by
            ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct]⟩
        rw [hbot, Submodule.mem_bot] at hmem
        have := congrFun hmem 0
        simp at this
      have hle_iff := Set.le_hammingMinDist_iff_hammingNorm (E := resB.toAddSubgroup)
        (fun h ↦ hne_bot (Submodule.toAddSubgroup_injective h)) (d := 2)
      refine hle_iff.mpr fun u hu hu0 ↦ ?_
      rcases Matrix.mem_generatedBy_iff.mp hu with ⟨a, rfl⟩
      have ha0 : a 0 = 1 := by
        rcases hz2_cases (a 0) with ha_eq | h1
        · exfalso
          apply hu0
          ext j; fin_cases j <;> simp [Matrix.vecMul, dotProduct, ha_eq]
        · exact h1
      have hsub : ({0, 1} : Finset (Fin 3)) ⊆
          Finset.univ.filter fun i : Fin 3 ↦
            Matrix.vecMul a (Matrix.of ![![(1 : ZMod 2), 1, 0]]) i ≠ 0 := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rcases hi with rfl | rfl <;> simp [Matrix.vecHead, ha0]
      calc 2 = ({0, 1} : Finset (Fin 3)).card := by decide
        _ ≤ hammingNorm (Matrix.vecMul a (Matrix.of ![![(1 : ZMod 2), 1, 0]])) :=
          Finset.card_le_card hsub
  omega

end TernaryLowerBoundAndCounterexamples

end EpCode

end Papers.arxiv_2501_03016
