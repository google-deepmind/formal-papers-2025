module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean Eberhard, Luca Sabatini,
   "Probabilistic construction of some extremal p-groups", arXiv:2502.05821,
   https://arxiv.org/abs/2502.05821, DOI: https://doi.org/10.1016/j.jalgebra.2025.06.013.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_05821.ExteriorIsotropy
public import Papers.arxiv_2502_05821.ThompsonLaffey

import PaperLib.GroupTheory.PGroup.AgemoOhm
import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Alperin's Isotropy Theorem, Exclusion of Order $p^7$, and Higman's Rank Bound

This module formalizes three structural results from Sections 2.1 and 3 of Eberhard and Sabatini's
*"Probabilistic construction of some extremal $p$-groups"* (`arXiv:2502.05821v2`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Alperin's Theorem 3 (`exists_three_dim_totally_isotropic_of_finrank_five`)**: over any field
   $K$, every alternating bilinear map $B : V \times V \to W$ with $\dim_K V = 5$ and $\dim_K W = 2$
   admits a $3$-dimensional totally isotropic subspace $U \le V$.
2. **Lemma 2.6 (`not_isExtremalAbMaximal_of_natCard_eq_pow_seven`)**: no extremal ab-maximal
   $p$-group has order $p^7$.
3. **Higman's upper bound (`HigmanClass.le_half_mul_succ`)**: every group
   $G \in \mathcal{H}_p(n, m)$ satisfies $m \le n(n + 1)/2$.
-/

@[expose] public section

namespace Papers.arxiv_2502_05821

open scoped commutatorElement

/-! ### 1. Alperin's Theorem 3: Totally Isotropic 3-Subspaces in Dimension 5 -/

section Alperin

private lemma alt_eq_neg_swap {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M]
    (f : M →ₗ[K] M →ₗ[K] K) (hf : ∀ x : M, f x x = 0) (x y : M) :
    f y x = -f x y := by
  have h := hf (x + y)
  simp only [map_add, LinearMap.add_apply, hf x, hf y, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

private lemma exists_ne_zero_forall_alt_eq_zero_of_odd_finrank
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    (hodd : Odd (Module.finrank K M)) (f : M →ₗ[K] M →ₗ[K] K) (hf : ∀ x : M, f x x = 0) :
    ∃ v : M, v ≠ 0 ∧ ∀ y : M, f v y = 0 := by
  have hmain : ∀ (d : ℕ) (N : Submodule K M),
      Module.finrank K N = d → Odd d → ∃ v : N, v ≠ 0 ∧ ∀ w : N, f v.1 w.1 = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro N hd hodd'
      have : Nontrivial N := Module.finrank_pos_iff.mp (hd ▸ hodd'.pos)
      obtain ⟨x₀, hx₀⟩ := exists_ne (0 : N)
      by_cases hall : ∀ w : N, f x₀.1 w.1 = 0
      · exact ⟨x₀, hx₀, hall⟩
      · push Not at hall
        obtain ⟨y₀, hy₀⟩ := hall
        let φ : N →ₗ[K] K × K :=
          { toFun := fun w ↦ (f x₀.1 w.1, f y₀.1 w.1)
            map_add' := fun _ _ ↦ by simp
            map_smul' := fun _ _ ↦ by simp }
        let P : Submodule K N := Submodule.span K {x₀, y₀}
        let L : Submodule K N := LinearMap.ker φ
        have hdisj : Disjoint P L := by
          rw [Submodule.disjoint_def]
          intro z hzP hzL
          obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hzP
          have h1 : f x₀.1 (a • x₀ + b • y₀).1 = 0 := congrArg Prod.fst hzL
          have h2 : f y₀.1 (a • x₀ + b • y₀).1 = 0 := congrArg Prod.snd hzL
          simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul,
            hf x₀.1, hf y₀.1, smul_eq_mul, mul_zero, zero_add, add_zero] at h1 h2
          have hb0 : b = 0 := (mul_eq_zero.mp h1).resolve_right hy₀
          have hyx0 : f y₀.1 x₀.1 ≠ 0 :=
            alt_eq_neg_swap f hf x₀.1 y₀.1 ▸ neg_ne_zero.mpr hy₀
          have ha0 : a = 0 := (mul_eq_zero.mp h2).resolve_right hyx0
          simp [ha0, hb0]
        have hli : LinearIndependent K ![x₀, y₀] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hg' : g 0 • x₀ + g 1 • y₀ = 0 := by simpa [Fin.sum_univ_two] using hg
          have h1 : f x₀.1 (g 0 • x₀ + g 1 • y₀).1 = 0 := by rw [hg']; simp
          simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul,
            hf x₀.1, smul_eq_mul, mul_zero, zero_add] at h1
          have hg1 : g 1 = 0 := (mul_eq_zero.mp h1).resolve_right hy₀
          have hg0 : g 0 = 0 := by
            rw [hg1, zero_smul, add_zero] at hg'
            exact (smul_eq_zero.mp hg').resolve_right hx₀
          intro i; fin_cases i <;> assumption
        have hP_fin : Module.finrank K P = 2 := by
          have hrange : Set.range ![x₀, y₀] = ({x₀, y₀} : Set N) := by
            ext z; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero,
              Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
          have hP_eq : P = Submodule.span K (Set.range ![x₀, y₀]) := by rw [hrange]
          rw [hP_eq]; exact finrank_span_eq_card hli
        have hle_d : 2 + Module.finrank K L ≤ d := by
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq P L
          rw [hdisj.eq_bot, finrank_bot, add_zero, hP_fin] at hsum
          exact hsum ▸ hd ▸ Submodule.finrank_le (P ⊔ L)
        have hge_d : d ≤ 2 + Module.finrank K L := by
          have hrn := φ.finrank_range_add_finrank_ker
          have hL_ker : Module.finrank K L = Module.finrank K ↥φ.ker := rfl
          have hr : Module.finrank K (LinearMap.range φ) ≤ 2 := by
            simpa using Submodule.finrank_le (LinearMap.range φ)
          rw [← hL_ker, hd] at hrn; omega
        have hPL_top : P ⊔ L = ⊤ := by
          apply Submodule.eq_top_of_finrank_eq
          have hsum := Submodule.finrank_sup_add_finrank_inf_eq P L
          rw [hdisj.eq_bot, finrank_bot, add_zero, hP_fin] at hsum; omega
        let N' : Submodule K M := L.map N.subtype
        have hN'_dim : Module.finrank K N' = Module.finrank K L :=
          (Submodule.equivMapOfInjective N.subtype N.injective_subtype L).symm.finrank_eq
        have hodd_N' : Odd (Module.finrank K N') := by
          obtain ⟨k, hk⟩ := hodd'; exact ⟨k - 1, by omega⟩
        obtain ⟨v', hv'0, hv'w⟩ := ih (Module.finrank K N') (by omega) N' rfl hodd_N'
        obtain ⟨v, hvL, hvv'⟩ := Submodule.mem_map.mp v'.2
        have hv0 : v ≠ 0 := fun h ↦ hv'0 (Subtype.ext (by
          change (v' : M) = 0; rw [← hvv', h, map_zero]))
        refine ⟨v, hv0, fun w ↦ ?_⟩
        obtain ⟨p, hpP, l, hlL, rfl⟩ := Submodule.mem_sup.mp (hPL_top ▸ trivial : w ∈ P ⊔ L)
        obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hpP
        have hfx : f v.1 x₀.1 = 0 := by
          rw [alt_eq_neg_swap f hf x₀.1 v.1, neg_eq_zero]; exact congrArg Prod.fst hvL
        have hfy : f v.1 y₀.1 = 0 := by
          rw [alt_eq_neg_swap f hf y₀.1 v.1, neg_eq_zero]; exact congrArg Prod.snd hvL
        have hfl : f v.1 l.1 = 0 := by
          have h : f (N.subtype v) l.1 = 0 := by
            rw [hvv']; exact hv'w ⟨l.1, Submodule.mem_map_of_mem hlL⟩
          exact h
        simp only [Submodule.coe_add, Submodule.coe_smul, map_add, map_smul,
          hfx, hfy, hfl, smul_eq_mul, mul_zero, add_zero]
  obtain ⟨v, hv0, hvy⟩ := hmain (Module.finrank K M) (⊤ : Submodule K M) (finrank_top K M) hodd
  exact ⟨v.1, fun h ↦ hv0 (Subtype.ext h), fun y ↦ hvy ⟨y, trivial⟩⟩

private lemma forall_span_bilin_eq_zero {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (f : V →ₗ[K] V →ₗ[K] K) (T : Set V) (hT : ∀ a ∈ T, ∀ b ∈ T, f a b = 0) :
    ∀ x ∈ Submodule.span K T, ∀ y ∈ Submodule.span K T, f x y = 0 := by
  have h1 : ∀ a ∈ T, ∀ y ∈ Submodule.span K T, f a y = 0 := fun a ha y hy ↦
    (Submodule.span_le.mpr fun b hb ↦ hT a ha b hb : Submodule.span K T ≤ LinearMap.ker (f a)) hy
  intro x hx y hy
  have hle : Submodule.span K T ≤ LinearMap.ker (f.flip y) :=
    Submodule.span_le.mpr fun a ha ↦ h1 a ha y hy
  exact hle hx

/-- **Alperin's Theorem 3**: over any field $K$, every alternating bilinear map
$B : V \times V \to W$ with $\dim_K V = 5$ and $\dim_K W = 2$ admits a $3$-dimensional totally
isotropic subspace $U \le V$. -/
theorem exists_three_dim_totally_isotropic_of_finrank_five
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hV : Module.finrank K V = 5) (hW : Module.finrank K W = 2)
    (B : LinearMap.BilinMap.altSubmodule K V W) :
    ∃ U : Submodule K V, Module.finrank K U = 3 ∧
      ∀ x ∈ U, ∀ y ∈ U, (B : LinearMap.BilinMap K V W) x y = 0 := by
  let eW : W ≃ₗ[K] (Fin 2 → K) := (Module.finBasisOfFinrankEq K W hW).equivFun
  let B₀ : V →ₗ[K] V →ₗ[K] K := LinearMap.mk₂ K
    (fun x y ↦ eW ((B : LinearMap.BilinMap K V W) x y) 0)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  let B₁ : V →ₗ[K] V →ₗ[K] K := LinearMap.mk₂ K
    (fun x y ↦ eW ((B : LinearMap.BilinMap K V W) x y) 1)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hB₀_alt : ∀ x : V, B₀ x x = 0 := fun x ↦ by
    change eW ((B : LinearMap.BilinMap K V W) x x) 0 = 0
    rw [B.2 x, map_zero, Pi.zero_apply]
  have hB₁_alt : ∀ x : V, B₁ x x = 0 := fun x ↦ by
    change eW ((B : LinearMap.BilinMap K V W) x x) 1 = 0
    rw [B.2 x, map_zero, Pi.zero_apply]
  obtain ⟨v₁, hv₁0, hv₁B₀⟩ :=
    exists_ne_zero_forall_alt_eq_zero_of_odd_finrank (hV ▸ ⟨2, rfl⟩) B₀ hB₀_alt
  let L₁ : Submodule K V := LinearMap.ker (B₁ v₁)
  have hL₁_dim : 4 ≤ Module.finrank K L₁ := by
    have hrn := (B₁ v₁).finrank_range_add_finrank_ker
    have hL₁_ker : Module.finrank K L₁ = Module.finrank K ↥(B₁ v₁).ker := rfl
    have hr : Module.finrank K (LinearMap.range (B₁ v₁)) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range (B₁ v₁))
    rw [← hL₁_ker, hV] at hrn; omega
  let u₁ : L₁ := ⟨v₁, hB₁_alt v₁⟩
  have hu₁0 : u₁ ≠ 0 := fun h ↦ hv₁0 (congrArg Subtype.val h)
  obtain ⟨C, hC⟩ := (K ∙ u₁).exists_isCompl
  have hC_dim : 3 ≤ Module.finrank K C := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq (K ∙ u₁) C
    rw [hC.sup_eq_top, hC.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      finrank_span_singleton hu₁0] at hsum; omega
  let bC := Module.finBasis K C
  let f3 : Fin 3 → V := fun i ↦ ((bC ⟨i.1, by omega⟩ : C) : L₁).1
  let S : Submodule K V := Submodule.span K (Set.range f3)
  have hf3_li : LinearIndependent K f3 := by
    have hidx : Function.Injective (fun i : Fin 3 ↦ (⟨i.1, by omega⟩ : Fin (Module.finrank K C))) :=
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
    exact (bC.linearIndependent.comp _ hidx).map' (L₁.subtype.comp C.subtype)
      (LinearMap.ker_eq_bot.mpr (L₁.injective_subtype.comp C.injective_subtype))
  have hS_dim : Module.finrank K S = 3 := by simpa [S] using finrank_span_eq_card hf3_li
  have hS_le_C : S ≤ C.map L₁.subtype := Submodule.span_le.mpr <| by
    rintro _ ⟨i, rfl⟩; exact Submodule.mem_map_of_mem (bC ⟨i.1, by omega⟩).2
  have hS_le_L₁ : S ≤ L₁ := hS_le_C.trans (Submodule.map_subtype_le L₁ C)
  have hv₁_not_S : v₁ ∉ S := fun hv₁S ↦ by
    obtain ⟨u, huC, huv₁⟩ := Submodule.mem_map.mp (hS_le_C hv₁S)
    have hu_mem : u₁ ∈ (K ∙ u₁) ⊓ C :=
      ⟨Submodule.mem_span_singleton_self u₁, (Subtype.ext huv₁ : u = u₁) ▸ huC⟩
    rw [hC.inf_eq_bot, Submodule.mem_bot] at hu_mem; exact hu₁0 hu_mem
  let B₀S : S →ₗ[K] S →ₗ[K] K := LinearMap.mk₂ K (fun x y : S ↦ B₀ x.1 y.1)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  obtain ⟨v₂, hv₂0, hv₂B₀⟩ :=
    exists_ne_zero_forall_alt_eq_zero_of_odd_finrank (hS_dim ▸ ⟨1, rfl⟩) B₀S
      (fun x ↦ hB₀_alt x.1)
  let ψ : S →ₗ[K] K := (B₁ v₂.1).comp S.subtype
  have hkerψ_dim : 2 ≤ Module.finrank K (LinearMap.ker ψ) := by
    have hrn := ψ.finrank_range_add_finrank_ker
    have hr : Module.finrank K (LinearMap.range ψ) ≤ 1 := by
      simpa using Submodule.finrank_le (LinearMap.range ψ)
    omega
  have hv₃_ex : ∃ v₃ ∈ LinearMap.ker ψ, v₃ ∉ K ∙ v₂ := by
    by_contra hnot; push Not at hnot
    have hle_dim := Submodule.finrank_mono (hnot : LinearMap.ker ψ ≤ K ∙ v₂)
    have hsp_dim : Module.finrank K (K ∙ v₂) ≤ 1 :=
      (finrank_span_le_card ({v₂} : Set S)).trans (by simp)
    omega
  obtain ⟨v₃, hv₃ψ, hv₃_not_span⟩ := hv₃_ex
  let g : Fin 3 → V := ![v₁, v₂.1, v₃.1]
  let U : Submodule K V := Submodule.span K (Set.range g)
  have hg_li : LinearIndependent K g := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc' : c 0 • v₁ + (c 1 • v₂.1 + c 2 • v₃.1) = 0 := by
      simpa [g, Fin.sum_univ_three, add_assoc] using hc
    have hc0 : c 0 = 0 := by
      by_contra h0; apply hv₁_not_S
      have h1 : c 0 • v₁ = -(c 1 • v₂.1 + c 2 • v₃.1) := eq_neg_of_add_eq_zero_left hc'
      have heq : v₁ = -(c 0)⁻¹ • (c 1 • v₂.1 + c 2 • v₃.1) := by
        calc v₁ = (c 0)⁻¹ • (c 0 • v₁) := (inv_smul_smul₀ h0 v₁).symm
          _ = -(c 0)⁻¹ • (c 1 • v₂.1 + c 2 • v₃.1) := by rw [h1, smul_neg, neg_smul]
      rw [heq]; exact S.smul_mem _ (S.add_mem (S.smul_mem _ v₂.2) (S.smul_mem _ v₃.2))
    rw [hc0, zero_smul, zero_add] at hc'
    have hsubS : c 1 • v₂ + c 2 • v₃ = 0 := Subtype.ext hc'
    have hc2 : c 2 = 0 := by
      by_contra h2; apply hv₃_not_span; rw [Submodule.mem_span_singleton]
      refine ⟨-(c 2)⁻¹ * c 1, ?_⟩
      have h1 : c 2 • v₃ = -(c 1 • v₂) := eq_neg_of_add_eq_zero_right hsubS
      calc (-(c 2)⁻¹ * c 1) • v₂ = (c 2)⁻¹ • (-(c 1 • v₂)) := by
            rw [neg_mul, neg_smul, mul_smul, ← smul_neg]
        _ = v₃ := by rw [← h1, inv_smul_smul₀ h2 v₃]
    have hc1 : c 1 = 0 := by
      rw [hc2, zero_smul, add_zero] at hsubS
      exact (smul_eq_zero.mp hsubS).resolve_right hv₂0
    intro i; fin_cases i <;> assumption
  have hB₀_pair : ∀ i j : Fin 3, B₀ (g i) (g j) = 0 := by
    intro i j
    have h21 : B₀ v₂.1 v₁ = 0 := by rw [alt_eq_neg_swap B₀ hB₀_alt v₁ v₂.1, hv₁B₀ v₂.1, neg_zero]
    have h31 : B₀ v₃.1 v₁ = 0 := by rw [alt_eq_neg_swap B₀ hB₀_alt v₁ v₃.1, hv₁B₀ v₃.1, neg_zero]
    have h23 : B₀ v₂.1 v₃.1 = 0 := hv₂B₀ v₃
    have h32 : B₀ v₃.1 v₂.1 = 0 := by rw [alt_eq_neg_swap B₀ hB₀_alt v₂.1 v₃.1, h23, neg_zero]
    dsimp [g]; fin_cases i <;> fin_cases j <;> simp [hB₀_alt, hv₁B₀, h21, h31, h23, h32]
  have hB₁_pair : ∀ i j : Fin 3, B₁ (g i) (g j) = 0 := by
    intro i j
    have h12 : B₁ v₁ v₂.1 = 0 := hS_le_L₁ v₂.2
    have h13 : B₁ v₁ v₃.1 = 0 := hS_le_L₁ v₃.2
    have h21 : B₁ v₂.1 v₁ = 0 := by rw [alt_eq_neg_swap B₁ hB₁_alt v₁ v₂.1, h12, neg_zero]
    have h31 : B₁ v₃.1 v₁ = 0 := by rw [alt_eq_neg_swap B₁ hB₁_alt v₁ v₃.1, h13, neg_zero]
    have h23 : B₁ v₂.1 v₃.1 = 0 := hv₃ψ
    have h32 : B₁ v₃.1 v₂.1 = 0 := by rw [alt_eq_neg_swap B₁ hB₁_alt v₂.1 v₃.1, h23, neg_zero]
    dsimp [g]; fin_cases i <;> fin_cases j <;> simp [hB₁_alt, h12, h13, h21, h31, h23, h32]
  refine ⟨U, by simpa [U] using finrank_span_eq_card hg_li, fun x hx y hy ↦ eW.injective ?_⟩
  rw [map_zero]; ext k; fin_cases k
  · exact forall_span_bilin_eq_zero B₀ (Set.range g)
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hB₀_pair i j) x hx y hy
  · exact forall_span_bilin_eq_zero B₁ (Set.range g)
      (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩; exact hB₁_pair i j) x hx y hy

private lemma exists_three_dim_totally_isotropic_of_finrank_five_card
    {K V W : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (hV : Module.finrank K V = 5) (hW : Module.finrank K W = 2)
    (B : LinearMap.BilinMap.altSubmodule K V W) :
    ∃ U : Submodule K V, Nat.card U = Nat.card K ^ 3 ∧
      ∀ x ∈ U, ∀ y ∈ U, (B : LinearMap.BilinMap K V W) x y = 0 := by
  obtain ⟨U, hU_dim, hU_iso⟩ := exists_three_dim_totally_isotropic_of_finrank_five hV hW B
  exact ⟨U, by rw [@Module.natCard_eq_pow_finrank K ↥U, hU_dim], hU_iso⟩

end Alperin

/-! ### 2. Lemma 2.6: Exclusion of Extremal Ab-Maximal Groups of Order $p^7$ -/

section ExcludeOrderPowSeven

/-- **Lemma 2.6**: for every prime $p$, there is no extremal ab-maximal $p$-group of order
$p^7$. -/
theorem not_isExtremalAbMaximal_of_natCard_eq_pow_seven {p : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hcard : Nat.card G = p ^ 7) : ¬ IsExtremalAbMaximal p G := by
  intro hG
  have : Finite G := hG.finite
  have : Fact p.Prime := ⟨hp⟩
  let C : Subgroup G := commutator G
  let Q := G ⧸ C
  have hZeq : C = Subgroup.center G := hG.commutator_eq_center hp
  have hQ_el : (⊤ : Subgroup Q).IsElemAbelian p := hG.isElemAbelian_quotient_commutator hp
  have hC_el : C.IsElemAbelian p := hG.isElemAbelian_commutator hp
  obtain ⟨k, hk⟩ := (hG.isPGroup.to_subgroup C).exists_card_eq
  have hpow7 : p ^ (2 * k + 3) = p ^ 7 := by
    calc p ^ (2 * k + 3) = (p ^ k) ^ 2 * p ^ 3 := by
          rw [pow_add, ← pow_mul, mul_comm 2 k, pow_mul]
      _ = Nat.card ↥C ^ 2 * p ^ 3 := by rw [hk]
      _ = Nat.card G := hG.natCard_eq.symm
      _ = p ^ 7 := hcard
  have hk2 : k = 2 := by have := Nat.pow_right_injective hp.two_le hpow7; omega
  have hC_card : Nat.card ↥C = p ^ 2 := hk.trans (congrArg (p ^ ·) hk2)
  have hC_idx : C.index = p ^ 5 := by rw [hG.index_commutator_eq, hC_card]; ring
  let _ : CommGroup Q :=
    { __ := QuotientGroup.Quotient.group C
      mul_comm := fun a b ↦ congrArg Subtype.val
        (@mul_comm' ↥(⊤ : Subgroup Q) _ hQ_el.1 ⟨a, trivial⟩ ⟨b, trivial⟩) }
  let _ : CommGroup ↥C := hC_el.commGroup
  let _ : Module (ZMod p) (Additive Q) := AddCommGroup.zmodModule fun x ↦ by
    rw [← ofMul_toMul x, ← ofMul_pow, hQ_el.2 _ (Subgroup.mem_top _), ofMul_one]
  let _ : Module (ZMod p) (Additive ↥C) := hC_el.moduleZMod
  have hfin_eq : ∀ {M : Type _} [AddCommGroup M] [Module (ZMod p) M] [Finite M] {d : ℕ},
      Nat.card M = p ^ d → Module.finrank (ZMod p) M = d := by
    intro M _ _ _ d hM
    rw [@Module.natCard_eq_pow_finrank (ZMod p) M _ _ _ Module.Finite.of_finite,
      Nat.card_zmod] at hM
    exact Nat.pow_right_injective hp.two_le hM
  have hV_dim : Module.finrank (ZMod p) (Additive Q) = 5 :=
    hfin_eq ((Nat.card_congr Additive.toMul).trans (C.index_eq_card.symm.trans hC_idx))
  have hW_dim : Module.finrank (ZMod p) (Additive ↥C) = 2 :=
    hfin_eq ((Nat.card_congr Additive.toMul).trans hC_card)
  let commRight (x : G) : G →* ↥C :=
    { toFun := fun y ↦
        ⟨⁅x, y⁆, Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun y₁ y₂ ↦ Subtype.ext <| by
        have hmemZ : ⁅x, y₂⁆ ∈ Subgroup.center G := hZeq ▸
          Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y₂)
        have hcomm : Commute y₁ ⁅x, y₂⁆ := Subgroup.mem_center_iff.mp hmemZ y₁
        calc ⁅x, y₁ * y₂⁆ = ⁅x, y₁⁆ * (y₁ * ⁅x, y₂⁆ * y₁⁻¹) := by
              rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]; group
          _ = ⁅x, y₁⁆ * ⁅x, y₂⁆ := by rw [hcomm.eq, mul_inv_cancel_right] }
  let commQuotRight (x : G) : Q →* ↥C :=
    QuotientGroup.lift C (commRight x) fun y hy ↦ Subtype.ext <| by
      change ⁅x, y⁆ = 1; rw [commutatorElement_def, Subgroup.mem_center_iff.mp (hZeq ▸ hy) x]; group
  let commHom : G →* (Q →* ↥C) :=
    { toFun := commQuotRight
      map_one' := MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun y ↦
        Subtype.ext (by change ⁅(1 : G), y⁆ = 1; simp)
      map_mul' := fun x₁ x₂ ↦ MonoidHom.ext fun q ↦ QuotientGroup.induction_on q fun y ↦
        Subtype.ext <| by
          change ⁅x₁ * x₂, y⁆ = ⁅x₁, y⁆ * ⁅x₂, y⁆
          have hmemZ2 : ⁅x₂, y⁆ ∈ Subgroup.center G := hZeq ▸
            Subgroup.commutator_mem_commutator (Subgroup.mem_top x₂) (Subgroup.mem_top y)
          have hmemZ1 : ⁅x₁, y⁆ ∈ Subgroup.center G := hZeq ▸
            Subgroup.commutator_mem_commutator (Subgroup.mem_top x₁) (Subgroup.mem_top y)
          have hcomm : Commute x₁ ⁅x₂, y⁆ := Subgroup.mem_center_iff.mp hmemZ2 x₁
          have hcomm12 : Commute ⁅x₂, y⁆ ⁅x₁, y⁆ := Subgroup.mem_center_iff.mp hmemZ1 ⁅x₂, y⁆
          calc ⁅x₁ * x₂, y⁆ = (x₁ * ⁅x₂, y⁆) * y * x₁⁻¹ * y⁻¹ := by
                rw [commutatorElement_def, commutatorElement_def]; group
            _ = ⁅x₂, y⁆ * (x₁ * y * x₁⁻¹ * y⁻¹) := by rw [hcomm.eq]; group
            _ = ⁅x₂, y⁆ * ⁅x₁, y⁆ := by rw [← commutatorElement_def]
            _ = ⁅x₁, y⁆ * ⁅x₂, y⁆ := hcomm12.eq }
  let commQuot : Q →* (Q →* ↥C) :=
    QuotientGroup.lift C commHom fun x hx ↦ MonoidHom.ext fun q ↦
      QuotientGroup.induction_on q fun y ↦ Subtype.ext <| by
        change ⁅x, y⁆ = 1
        rw [commutatorElement_def, (Subgroup.mem_center_iff.mp (hZeq ▸ hx) y).symm]; group
  let B₀ : LinearMap.BilinMap (ZMod p) (Additive Q) (Additive ↥C) :=
    LinearMap.mk₂ (ZMod p)
      (fun u v ↦ Additive.ofMul (commQuot (Additive.toMul u) (Additive.toMul v)))
      (fun _ _ _ ↦ by simp [toMul_add, map_mul, ofMul_mul])
      (fun c u v ↦ by
        obtain ⟨m, rfl⟩ := ZMod.natCast_zmod_surjective c
        rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
        induction m with
        | zero => simp [toMul_zero, map_one, ofMul_one]
        | succ m ih =>
          rw [succ_nsmul, succ_nsmul, toMul_add, map_mul, MonoidHom.mul_apply, ofMul_mul, ih])
      (fun _ _ _ ↦ by simp [toMul_add, map_mul, ofMul_mul])
      (fun c u v ↦ by
        have hmap := map_smul ((commQuot (Additive.toMul u)).toZModLinearMap p) c v
        rw [MonoidHom.toZModLinearMap_apply, MonoidHom.toZModLinearMap_apply] at hmap
        exact hmap)
  obtain ⟨U, hU_card, hU_iso⟩ :=
    @exists_three_dim_totally_isotropic_of_finrank_five_card
      (ZMod p) (Additive Q) (Additive ↥C) _ _ ‹Module (ZMod p) (Additive Q)›
      Module.Finite.of_finite _ ‹Module (ZMod p) (Additive ↥C)› Module.Finite.of_finite
      hV_dim hW_dim ⟨B₀, fun u ↦ by
        change Additive.ofMul (commQuot (Additive.toMul u) (Additive.toMul u)) = (0 : Additive ↥C)
        obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective (Additive.toMul u)
        rw [← hx]; exact congrArg Additive.ofMul (Subtype.ext (by change ⁅x, x⁆ = 1; simp))⟩
  let K : Subgroup Q :=
    { carrier := {q : Q | Additive.ofMul q ∈ U.carrier}
      mul_mem' := fun {a b} ha hb ↦ by
        rw [Set.mem_ofPred_eq, ofMul_mul]; exact U.add_mem' ha hb
      one_mem' := by rw [Set.mem_ofPred_eq, ofMul_one]; exact U.zero_mem'
      inv_mem' := fun {a} ha ↦ by
        rw [Set.mem_ofPred_eq, ofMul_inv]
        have hsmul := U.smul_mem' (-1 : ZMod p) (Set.mem_ofPred_eq.mp ha)
        have hneg : (-1 : ZMod p) • Additive.ofMul a = -Additive.ofMul a := by simp
        exact hneg ▸ hsmul }
  let eKU : ↥K ≃ {x : Additive Q // x ∈ U.carrier} :=
    ⟨fun q ↦ ⟨Additive.ofMul q.1, q.2⟩,
      fun u ↦ ⟨Additive.toMul u.1, Set.mem_ofPred_eq.mpr u.2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hK_card : Nat.card ↥K = p ^ 3 :=
    (Nat.card_congr eKU).trans (hU_card.trans (by rw [Nat.card_zmod]))
  let H : Subgroup G := K.comap (QuotientGroup.mk' C)
  have hH_comm : IsMulCommutative ↥H := by
    refine ⟨⟨fun a b ↦ Subtype.ext ?_⟩⟩
    have h2 : ⁅a.1, b.1⁆ = 1 :=
      congrArg Subtype.val (Additive.ofMul.injective (hU_iso _ a.2 _ b.2))
    rw [commutatorElement_def] at h2
    calc a.1 * b.1 = (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) * b.1 * a.1 := by group
      _ = b.1 * a.1 := by rw [h2]; simp
  let φ : ↥H →* ↥K := (QuotientGroup.mk' C).subgroupComap K
  have hφ_surj : Function.Surjective φ :=
    MonoidHom.subgroupComap_surjective (QuotientGroup.mk' C) K (QuotientGroup.mk'_surjective C)
  let eKer : ↥φ.ker ≃ ↥C :=
    { toFun := fun x ↦ ⟨x.1.1, (QuotientGroup.eq_one_iff x.1.1).mp (congrArg Subtype.val x.2)⟩
      invFun := fun c ↦
        ⟨⟨c.1, show (c.1 : Q) ∈ K by rw [(QuotientGroup.eq_one_iff c.1).mpr c.2]; exact K.one_mem⟩,
          Subtype.ext ((QuotientGroup.eq_one_iff c.1).mpr c.2)⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hH_card : Nat.card ↥H = p ^ 5 := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup φ.ker,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective φ hφ_surj).toEquiv,
      Nat.card_congr eKer, hK_card, hC_card]; ring
  have hH_lt : H < ⊤ := lt_top_iff_ne_top.mpr fun htop ↦ by
    have heq : Nat.card ↥H = Nat.card G := by rw [htop, Subgroup.card_top]
    rw [hH_card, hcard] at heq
    have hp5_lt : p ^ 5 < p ^ 7 := Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hidx_ge : C.index ≤ (commutator ↥H).index := by
    rw [commutator_eq_bot (G := ↥H), Subgroup.index_bot, hH_card, hC_idx]
  exact Nat.not_lt_of_ge hidx_ge (hG.isAbMaximal.index_commutator_lt hH_lt)

end ExcludeOrderPowSeven

/-! ### 3. Higman's Upper Bound $m \le n(n + 1)/2$ -/

section HigmanUpperBound

private lemma add_choose_two_eq (n : ℕ) : n + n.choose 2 = n * (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Nat.choose_succ_succ, show k.choose (Nat.succ 1) = k.choose 2 from rfl,
      Nat.choose_one_right]
    have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 := by ring
    rw [hmul, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
    omega

private lemma card_lt_pairs_fin (n : ℕ) :
    (Finset.univ.filter fun a : Fin n × Fin n ↦ a.1 < a.2).card = n.choose 2 := by
  have hfib : (Finset.univ.filter fun a : Fin n × Fin n ↦ a.1 < a.2).card =
      ∑ j : Fin n, (j : ℕ) := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.card_filter]
    refine (Finset.card_bij (fun (i : Fin n) (hi : i ∈ Finset.univ.filter (· < j)) ↦
        (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin j.1))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun k _ ↦ ⟨⟨k.1, lt_trans k.2 j.2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩)).trans (Finset.card_fin j.1)
  rw [hfib, Nat.choose_two_right]
  clear hfib
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [ih]
    rcases k with _ | m
    · simp
    · have hmul : (m + 1 + 1) * (m + 1 + 1 - 1) = (m + 1) * (m + 1 - 1) + (m + 1) * 2 := by
        simp; ring
      rw [hmul, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]

/-- **Higman's upper bound**: if $G \in \mathcal{H}_p(n, m)$ for a prime $p$, then
$m \le n(n + 1)/2$. -/
theorem HigmanClass.le_half_mul_succ {p n m : ℕ} {G : Type*} [Group G]
    (hp : p.Prime) (hG : HigmanClass p n m G) : m ≤ n * (n + 1) / 2 := by
  classical
  have : Finite G := hG.finite
  have : Fact p.Prime := ⟨hp⟩
  have hrank : Group.rank G = n := hG.rank_eq hp
  obtain ⟨S, hScard, hScl⟩ := Group.rank_spec G
  rw [hrank] at hScard
  let e : Fin n ≃ S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hScard)).symm
  let x : Fin n → G := fun i ↦ (e i).1
  have hx_cl : Subgroup.closure (Set.range x) = ⊤ := by
    have hrange : Set.range x = (S : Set G) := by
      ext g; simp only [Set.mem_range, Finset.mem_coe, x]
      exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).2, fun hg ↦ ⟨e.symm ⟨g, hg⟩, by simp⟩⟩
    rwa [hrange]
  let Φ : Subgroup G := frattini G
  let K : Subgroup G := Subgroup.closure
    ((Set.range fun i : Fin n ↦ x i ^ p) ∪ {g : G | ∃ i j : Fin n, i < j ∧ ⁅x i, x j⁆ = g})
  have hK_le_Φ : K ≤ Φ := by
    rw [Subgroup.closure_le]
    rintro g (⟨i, hi⟩ | ⟨i, j, _, hi⟩)
    · rw [← hi]
      refine hG.isPGroup.top_agemo_one_le_frattini ?_
      have hp1 := Subgroup.pow_mem_agemo (H := (⊤ : Subgroup G)) (p := p) (k := 1)
        (x := x i) (Subgroup.mem_top _)
      rwa [pow_one] at hp1
    · rw [← hi]
      exact hG.isPGroup.commutator_le_frattini
        (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  have hK_norm : K.Normal :=
    ⟨fun g hg a ↦ by
      have hcent := Subgroup.mem_center_iff.mp (hG.frattini_le_center (hK_le_Φ hg)) a
      rw [hcent, mul_inv_cancel_right]; exact hg⟩
  let q : Fin n → G ⧸ K := fun i ↦ (x i : G ⧸ K)
  have hq_cl : Subgroup.closure (Set.range q) = ⊤ := by
    have hmap := congrArg (Subgroup.map (QuotientGroup.mk' K)) hx_cl
    rw [MonoidHom.map_closure, Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective K),
      ← Set.range_comp] at hmap
    exact hmap
  have hcomm_x : ∀ i j : Fin n, ⁅x i, x j⁆ ∈ K := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · exact Subgroup.subset_closure (Or.inr ⟨i, j, hij, rfl⟩)
    · simp
    · rw [← commutatorElement_inv]
      exact K.inv_mem (Subgroup.subset_closure (Or.inr ⟨j, i, hji, rfl⟩))
  have hq_comm : ∀ i j : Fin n, Commute (q i) (q j) := by
    intro i j
    have h1 : (QuotientGroup.mk' K ⁅x i, x j⁆ : G ⧸ K) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (hcomm_x i j)
    rw [QuotientGroup.mk'_apply, commutatorElement_def, QuotientGroup.mk_mul,
      QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv, QuotientGroup.mk_inv] at h1
    change q i * q j * (q i)⁻¹ * (q j)⁻¹ = 1 at h1
    calc q i * q j = (q i * q j * (q i)⁻¹ * (q j)⁻¹) * q j * q i := by group
      _ = q j * q i := by rw [h1]; simp
  have hQ_comm : IsMulCommutative (G ⧸ K) := by
    have h1 : ∀ i : Fin n, ∀ z ∈ Subgroup.closure (Set.range q), Commute (q i) z := by
      intro i z hz
      induction hz using Subgroup.closure_induction with
      | mem _ h => obtain ⟨j, rfl⟩ := h; exact hq_comm i j
      | one => exact Commute.one_right (q i)
      | mul u v _ _ hu hv => exact hu.mul_right hv
      | inv u _ hu => exact hu.inv_right
    refine ⟨⟨fun a b ↦ ?_⟩⟩
    have ha : a ∈ Subgroup.closure (Set.range q) := by rw [hq_cl]; trivial
    have hb : b ∈ Subgroup.closure (Set.range q) := by rw [hq_cl]; trivial
    induction ha using Subgroup.closure_induction with
    | mem _ h => obtain ⟨i, rfl⟩ := h; exact (h1 i b hb).eq
    | one => simp
    | mul u v _ _ hu hv => rw [mul_assoc, hv, ← mul_assoc, hu, mul_assoc]
    | inv u _ hu => calc u⁻¹ * b = u⁻¹ * (b * u) * u⁻¹ := by group
        _ = b * u⁻¹ := by rw [← hu]; group
  have hQ_pow : ∀ z : G ⧸ K, z ^ p = 1 := by
    intro z
    have hz : z ∈ Subgroup.closure (Set.range q) := by rw [hq_cl]; trivial
    induction hz using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      rw [← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩))
    | one => exact one_pow p
    | mul u v _ _ hu hv =>
      have huv : Commute u v := @mul_comm' (G ⧸ K) _ hQ_comm u v
      rw [huv.mul_pow, hu, hv, mul_one]
    | inv u _ hu => rw [inv_pow, hu, inv_one]
  have hΦ_le_K : Φ ≤ K := (hG.isPGroup.frattini_le_iff (N := K)).mpr ⟨hQ_comm, hQ_pow⟩
  have hK_eq_Φ : K = Φ := le_antisymm hK_le_Φ hΦ_le_K
  let _ : CommGroup ↥Φ := hG.isElemAbelian_frattini.commGroup
  let _ : Module (ZMod p) (Additive ↥Φ) := hG.isElemAbelian_frattini.moduleZMod
  have hm : Module.finrank (ZMod p) (Additive ↥Φ) = m := by
    have h1 : Nat.card (Additive ↥Φ) = p ^ m :=
      (Nat.card_congr Additive.toMul).trans hG.natCard_frattini_eq
    rw [@Module.natCard_eq_pow_finrank (ZMod p) (Additive ↥Φ) _ _ _ Module.Finite.of_finite,
      Nat.card_zmod] at h1
    exact Nat.pow_right_injective hp.two_le h1
  let s1 : Finset (Additive ↥Φ) := Finset.univ.image fun i : Fin n ↦
    Additive.ofMul (⟨x i ^ p, hK_le_Φ (Subgroup.subset_closure (Or.inl ⟨i, rfl⟩))⟩ : ↥Φ)
  let pairs : Finset (Fin n × Fin n) := Finset.univ.filter fun a : Fin n × Fin n ↦ a.1 < a.2
  let s2 : Finset (Additive ↥Φ) := pairs.attach.image fun a ↦
    Additive.ofMul (⟨⁅x a.1.1, x a.1.2⁆,
      hK_le_Φ (Subgroup.subset_closure (Or.inr ⟨a.1.1, a.1.2,
        (Finset.mem_filter.mp (a.2 : a.1 ∈ pairs)).2, rfl⟩))⟩ : ↥Φ)
  let F : Finset (Additive ↥Φ) := s1 ∪ s2
  have hspan : Submodule.span (ZMod p) (F : Set (Additive ↥Φ)) = ⊤ := by
    rw [eq_top_iff]; intro w _
    let g : ↥Φ := Additive.toMul w
    have hgK : g.1 ∈ K := hK_eq_Φ.symm ▸ g.2
    have hmem : ∀ (u : G) (huK : u ∈ K) (huΦ : u ∈ Φ),
        Additive.ofMul (⟨u, huΦ⟩ : ↥Φ) ∈ Submodule.span (ZMod p) (F : Set (Additive ↥Φ)) := by
      intro u huK
      induction huK using Subgroup.closure_induction with
      | mem z hz =>
        intro hzΦ; apply Submodule.subset_span; rw [Finset.mem_coe]
        change Additive.ofMul (⟨z, hzΦ⟩ : ↥Φ) ∈ s1 ∪ s2; rw [Finset.mem_union]
        rcases hz with ⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩
        · exact Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        · have hp_mem : (i, j) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
          exact Or.inr (Finset.mem_image.mpr ⟨⟨(i, j), hp_mem⟩, Finset.mem_attach _ _, rfl⟩)
      | one => intro _; exact Submodule.zero_mem _
      | mul a b haK hbK iha ihb =>
        intro habΦ
        have heq : (⟨a * b, habΦ⟩ : ↥Φ) = ⟨a, hK_le_Φ haK⟩ * ⟨b, hK_le_Φ hbK⟩ := rfl
        rw [heq, ofMul_mul]; exact Submodule.add_mem _ (iha (hK_le_Φ haK)) (ihb (hK_le_Φ hbK))
      | inv a haK iha =>
        intro haInvΦ
        have heq : (⟨a⁻¹, haInvΦ⟩ : ↥Φ) = (⟨a, hK_le_Φ haK⟩ : ↥Φ)⁻¹ := rfl
        rw [heq, ofMul_inv]; exact Submodule.neg_mem _ (iha (hK_le_Φ haK))
    simpa [g] using hmem g.1 hgK g.2
  have hF_card : F.card ≤ n * (n + 1) / 2 := by
    have hs1 : s1.card ≤ n := (Finset.card_image_le).trans (by simp)
    have hs2 : s2.card ≤ n.choose 2 := by
      calc s2.card ≤ pairs.attach.card := Finset.card_image_le
        _ = pairs.card := Finset.card_attach
        _ = n.choose 2 := card_lt_pairs_fin n
    have hunion : F.card ≤ s1.card + s2.card := Finset.card_union_le s1 s2
    exact hunion.trans ((Nat.add_le_add hs1 hs2).trans (add_choose_two_eq n).le)
  calc m = Module.finrank (ZMod p) (Additive ↥Φ) := hm.symm
    _ = Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive ↥Φ)) :=
        (finrank_top _ _).symm
    _ = Module.finrank (ZMod p) (Submodule.span (ZMod p) (F : Set (Additive ↥Φ))) := by
        rw [hspan]
    _ ≤ (F : Set (Additive ↥Φ)).toFinset.card := finrank_span_le_card (F : Set (Additive ↥Φ))
    _ = F.card := by rw [Finset.toFinset_coe]
    _ ≤ n * (n + 1) / 2 := hF_card

end HigmanUpperBound

end Papers.arxiv_2502_05821
