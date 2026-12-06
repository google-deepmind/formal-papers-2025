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

public import PaperLib.LinearAlgebra.Determinant.Pfaffian
public import TauCeti.Combinatorics.Enumerative.PerfectMatching
public import Papers.arxiv_2504_09661.LatticeIsing

import Mathlib.Data.Finset.Sort
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign

/-!
# Kasteleyn's Dimer Method and Pfaffian Theorems (Abstract Theory)

Formalization of the abstract Kasteleyn dimer method and Pfaffian theorems from Sections 3.1 and
3.2 of "Ising 100: review of solutions" (`arXiv:2504.09661v1`), built on
`Matrix.IsAlternating.pfaffian` and `TauCeti.PerfectMatching`. Rectangular, cylindrical, and
toroidal lattice applications (Theorems B, C, D, E, and the toroidal 4-Pfaffian Arf formula) are
formalized in `Papers/arxiv-2504.09661/KasteleynLattice.lean`.

## Main declarations
- Section 3.1: `matchingWeight`, `hafnian`, `factorial_mul_two_pow_mul_hafnian`,
  `hafnian_eq_div_factorial_mul_two_pow`, `IsCanonicalPerm`, `canonicalPermEquiv`, `matchingSign`,
  `pfaffian_eq_sum_perfectMatching`, `matchingCrossings`, `matchingSign_eq_neg_one_pow_crossings`,
  `pfaffian_abs_eq_sqrt_det`, `pfaffian_two_example`.
- Section 3.2: `IsTransitionCycle`, `cycleOrientationParity`, `termSign`, `flipAlongCycle`,
  `termSign_flipAlongCycle`, `termSign_eq_of_transitionCycles_odd`, `kasteleyn_theorem_A`,
  `kasteleyn_theorem_A_prime`.
-/

public section

namespace Papers.arxiv_2504_09661

open scoped Matrix
open TauCeti Equiv

private lemma pmExt {α : Type*} {M₁ M₂ : PerfectMatching α}
    (h : ∀ x, M₁.val x = M₂.val x) : M₁ = M₂ := Subtype.ext (Equiv.ext h)
private lemma finRotate_eq_finNext {m : ℕ} (i : Fin m) : finRotate m i = finNext i := by
  have : NeZero m := i.neZero; rw [finRotate_apply]; apply Fin.ext
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    rw [Fin.val_add_one, finNext_val]; by_cases hlast : i = Fin.last m
    · subst hlast; simp [Fin.last]
    · simp [hlast, Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last hlast))]

/-! ### 1. Hafnians, Canonical Matchings, and Pfaffian Matching Expansion -/

/-- The weight of a perfect matching `M` on `Fin (2 * n)` with respect to `A` over `u < M.val u`. -/
def matchingWeight {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (M : PerfectMatching (Fin (2 * n))) : R :=
  ∏ u ∈ Finset.univ.filter (fun u : Fin (2 * n) ↦ u < M.val u), A u (M.val u)
/-- Definitional formula for `matchingWeight`. -/
theorem matchingWeight_def {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (M : PerfectMatching (Fin (2 * n))) :
    matchingWeight A M =
      ∏ u ∈ Finset.univ.filter (fun u : Fin (2 * n) ↦ u < M.val u), A u (M.val u) := by rfl
/-- The Hafnian of a `2n × 2n` matrix `A`, summing `matchingWeight A M` over perfect matchings. -/
def hafnian {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) : R :=
  ∑ M : PerfectMatching (Fin (2 * n)), matchingWeight A M
/-- Definitional formula for `hafnian`. -/
theorem hafnian_def {n : ℕ} {R : Type*} [CommRing R] (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) :
    hafnian A = ∑ M : PerfectMatching (Fin (2 * n)), matchingWeight A M := by rfl
/-- Canonical bijection `Fin n × Fin 2 ≃ Fin (2 * n)` grouping consecutive pairs `(2j, 2j + 1)`. -/
@[expose] def pairEquiv (n : ℕ) : Fin n × Fin 2 ≃ Fin (2 * n) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  left_inv p := Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
  right_inv k := Fin.ext (by dsimp; omega)
private lemma pe0 (n : ℕ) (j : Fin n) : pairEquiv n (j, 0) = ⟨2 * j.val, by omega⟩ :=
  Fin.ext (by simp [pairEquiv])
private lemma pe1 (n : ℕ) (j : Fin n) : pairEquiv n (j, 1) = ⟨2 * j.val + 1, by omega⟩ :=
  Fin.ext (by simp [pairEquiv])
/-- The standard reference perfect matching `|0,1|2,3|...|2n-2,2n-1|` on `Fin (2 * n)`. -/
def pairInv (n : ℕ) : PerfectMatching (Fin (2 * n)) :=
  PerfectMatching.mk
    ((pairEquiv n).permCongr (prodCongr (Equiv.refl (Fin n)) (swap (0 : Fin 2) 1)))
    (fun k ↦ by obtain ⟨⟨j, c⟩, rfl⟩ := (pairEquiv n).surjective k; simp [permCongr_apply])
    (fun k h ↦ by
      obtain ⟨⟨j, c⟩, rfl⟩ := (pairEquiv n).surjective k
      simp only [permCongr_apply, symm_apply_apply] at h
      have hc := congrArg Prod.snd ((pairEquiv n).injective h); fin_cases c <;> simp at hc)
/-- Evaluation of `pairInv` on an even index `2 * j`. -/
@[simp] theorem pairInv_even (n : ℕ) (j : Fin n) :
    (pairInv n).val ⟨2 * j.val, by omega⟩ = ⟨2 * j.val + 1, by omega⟩ := by
  rw [← pe0, ← pe1]; simp [pairInv]
/-- Evaluation of `pairInv` on an odd index `2 * j + 1`. -/
@[simp] theorem pairInv_odd (n : ℕ) (j : Fin n) :
    (pairInv n).val ⟨2 * j.val + 1, by omega⟩ = ⟨2 * j.val, by omega⟩ := by
  rw [← pe0, ← pe1]; simp [pairInv]
/-- The perfect matching on `Fin (2 * n)` obtained by pairing `σ (2j)` with `σ (2j + 1)`. -/
def permToMatching {n : ℕ} (σ : Perm (Fin (2 * n))) : PerfectMatching (Fin (2 * n)) :=
  PerfectMatching.congr σ (pairInv n)
/-- `permToMatching σ` pairs `σ (2j)` with `σ (2j + 1)`. -/
@[simp] theorem permToMatching_even {n : ℕ} (σ : Perm (Fin (2 * n))) (j : Fin n) :
    (permToMatching σ).val (σ ⟨2 * j.val, by omega⟩) = σ ⟨2 * j.val + 1, by omega⟩ := by
  rw [permToMatching, PerfectMatching.congr_val_apply_apply, pairInv_even]
/-- `permToMatching σ` pairs `σ (2j + 1)` with `σ (2j)`. -/
@[simp] theorem permToMatching_odd {n : ℕ} (σ : Perm (Fin (2 * n))) (j : Fin n) :
    (permToMatching σ).val (σ ⟨2 * j.val + 1, by omega⟩) = σ ⟨2 * j.val, by omega⟩ := by
  rw [permToMatching, PerfectMatching.congr_val_apply_apply, pairInv_odd]
private lemma ptm_eq {n : ℕ} {σ : Perm (Fin (2 * n))} {M : PerfectMatching (Fin (2 * n))}
    (h : ∀ j : Fin n, M.val (σ ⟨2 * j.val, by omega⟩) = σ ⟨2 * j.val + 1, by omega⟩) :
    permToMatching σ = M := pmExt fun x ↦ by
  obtain ⟨k, rfl⟩ := σ.surjective x; obtain ⟨⟨j, c⟩, rfl⟩ := (pairEquiv n).surjective k
  fin_cases c <;> dsimp
  · rw [pe0, permToMatching_even, h]
  · rw [pe1, permToMatching_odd, ← h, M.apply_apply]
/-- Predicate asserting `σ(2j) < σ(2j + 1)` and `σ(0) < σ(2) < ⋯ < σ(2n - 2)`. -/
def IsCanonicalPerm {n : ℕ} (σ : Perm (Fin (2 * n))) : Prop :=
  (∀ j : Fin n, σ ⟨2 * j.val, by omega⟩ < σ ⟨2 * j.val + 1, by omega⟩) ∧
  (∀ j₁ j₂ : Fin n, j₁ < j₂ → σ ⟨2 * j₁.val, by omega⟩ < σ ⟨2 * j₂.val, by omega⟩)
/-- Definitional characterization of `IsCanonicalPerm`. -/
theorem isCanonicalPerm_iff {n : ℕ} (σ : Perm (Fin (2 * n))) :
    IsCanonicalPerm σ ↔
      (∀ j : Fin n, σ ⟨2 * j.val, by omega⟩ < σ ⟨2 * j.val + 1, by omega⟩) ∧
      (∀ j₁ j₂ : Fin n, j₁ < j₂ → σ ⟨2 * j₁.val, by omega⟩ < σ ⟨2 * j₂.val, by omega⟩) := Iff.rfl
/-- The number of lower endpoints `u < M.val u` of a perfect matching on `Fin (2 * n)` is `n`. -/
theorem card_lower_edges {n : ℕ} (M : PerfectMatching (Fin (2 * n))) :
    (Finset.univ.filter fun u : Fin (2 * n) ↦ u < M.val u).card = n := by
  let L := Finset.univ.filter fun u : Fin (2 * n) ↦ u < M.val u
  let U := Finset.univ.filter fun u : Fin (2 * n) ↦ M.val u < u
  have hc : L.card = U.card := Finset.card_bij (fun u _ ↦ M.val u)
    (fun u hu ↦ by simp only [L, U, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
                   rwa [M.apply_apply]) (fun _ _ _ _ h ↦ M.val.injective h)
    (fun v hv ↦ ⟨M.val v, by simp only [L, U, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
                             rwa [M.apply_apply], M.apply_apply v⟩)
  have ht : L.card + U.card = 2 * n := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2),
      show L ∪ U = Finset.univ by ext u; simp [L, U, lt_or_gt_of_ne (Ne.symm (M.apply_ne u))],
      Finset.card_univ, Fintype.card_fin]
  change L.card = n; omega
/-- Canonical bijection between canonical pairing permutations and perfect matchings. -/
noncomputable def canonicalPermEquiv (n : ℕ) :
    {σ : Perm (Fin (2 * n)) // IsCanonicalPerm σ} ≃ PerfectMatching (Fin (2 * n)) :=
  ofBijective (fun σ ↦ permToMatching σ.val) ⟨by
    rintro ⟨σ₁, h₁⟩ ⟨σ₂, h₂⟩ heq
    have hv : ∀ x, (permToMatching σ₁).val x = (permToMatching σ₂).val x :=
      fun x ↦ congrArg (fun D : PerfectMatching _ ↦ D.val x) heq
    have hr : ∀ (σ : Perm (Fin (2 * n))), IsCanonicalPerm σ →
        Finset.univ.image (fun j : Fin n ↦ σ ⟨2 * j.val, by omega⟩) =
          Finset.univ.filter (fun u ↦ u < (permToMatching σ).val u) := fun σ hσ ↦
      Finset.eq_of_subset_of_card_le
        (fun u hu ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hu; simp [hσ.1 j])
        (by rw [card_lower_edges, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by
              have := congrArg Fin.val (σ.injective h); dsimp at this; omega)),
              Finset.card_univ, Fintype.card_fin])
    have he : ∀ j : Fin n, σ₁ ⟨2 * j.val, by omega⟩ = σ₂ ⟨2 * j.val, by omega⟩ :=
      congrFun ((StrictMono.range_inj_of_wellFoundedLT h₁.2 h₂.2).mp (by
        simpa [Finset.coe_image, Finset.coe_univ] using
          congrArg (fun s : Finset (Fin (2 * n)) ↦ (s : Set (Fin (2 * n))))
            ((hr σ₁ h₁).trans ((by ext u; simp [hv] : _ = _).trans (hr σ₂ h₂).symm))))
    apply Subtype.ext; ext k; obtain ⟨⟨j, c⟩, rfl⟩ := (pairEquiv n).surjective k
    fin_cases c <;> dsimp
    · rw [pe0]; exact congrArg Fin.val (he j)
    · rw [pe1]; exact congrArg Fin.val (by
        rw [← permToMatching_even σ₁ j, ← permToMatching_even σ₂ j, hv, he j]),
  by
    intro M
    let e :=
      (Finset.univ.filter fun u : Fin (2 * n) ↦ u < M.val u).orderIsoOfFin (card_lower_edges M)
    have hlt : ∀ j, (e j).val < M.val (e j).val := fun j ↦ (Finset.mem_filter.mp (e j).prop).2
    let f : Fin n × Fin 2 → Fin (2 * n) :=
      fun p ↦ if p.2 = 0 then (e p.1).val else M.val (e p.1).val
    have hf : Function.Injective f := by
      rintro ⟨j₁, c₁⟩ ⟨j₂, c₂⟩ h; fin_cases c₁ <;> fin_cases c₂ <;> dsimp at h <;>
        simp only [f, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide] at h
      · exact Prod.ext (e.injective (Subtype.ext h)) rfl
      · have h1 := hlt j₁; rw [h, M.apply_apply] at h1; exact absurd h1 (lt_asymm (hlt j₂))
      · have h2 := hlt j₂; rw [← h, M.apply_apply] at h2; exact absurd h2 (lt_asymm (hlt j₁))
      · exact Prod.ext (e.injective (Subtype.ext (M.val.injective h))) rfl
    let σ : Perm (Fin (2 * n)) := (pairEquiv n).symm.trans (ofBijective f
      ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hf, by simp [Nat.mul_comm]⟩))
    have hσe : ∀ j : Fin n, σ ⟨2 * j.val, by omega⟩ = (e j).val := fun j ↦ by
      rw [← pe0]; simp [σ, f]
    have hσo : ∀ j : Fin n, σ ⟨2 * j.val + 1, by omega⟩ = M.val (e j).val := fun j ↦ by
      rw [← pe1]; simp [σ, f]
    exact ⟨⟨σ, ⟨fun j ↦ by rw [hσe, hσo]; exact hlt j,
      fun j₁ j₂ hj ↦ by rw [hσe, hσe]; exact e.strictMono hj⟩⟩,
      ptm_eq fun j ↦ by rw [hσe, hσo]⟩⟩
/-- Forward map of `canonicalPermEquiv`. -/
@[simp] theorem canonicalPermEquiv_apply {n : ℕ}
    (σ : {σ : Perm (Fin (2 * n)) // IsCanonicalPerm σ}) :
    canonicalPermEquiv n σ = permToMatching σ.val := by rfl
private def pairSymCore {n : ℕ} (τ : Perm (Fin n)) (b : Fin n → Bool) : Perm (Fin n × Fin 2) where
  toFun p := (τ p.1, if b (τ p.1) then swap (0 : Fin 2) 1 p.2 else p.2)
  invFun p := (τ.symm p.1, if b p.1 then swap (0 : Fin 2) 1 p.2 else p.2)
  left_inv p := by rcases p with ⟨j, c⟩; cases h : b (τ j) <;> simp [h]
  right_inv p := by rcases p with ⟨j, c⟩; cases h : b j <;> simp [h]
private def pairSym {n : ℕ} (τ : Perm (Fin n)) (b : Fin n → Bool) : Perm (Fin (2 * n)) :=
  (pairEquiv n).permCongr (pairSymCore τ b)
private lemma ptm_pairSym {n : ℕ} (σ : Perm (Fin (2 * n))) (τ : Perm (Fin n)) (b : Fin n → Bool) :
    permToMatching (σ * pairSym τ b) = permToMatching σ := ptm_eq fun j ↦ by
  rw [← pe0, ← pe1]
  simp only [Perm.coe_mul, Function.comp_apply, pairSym, permCongr_apply, symm_apply_apply]
  cases hb : b (τ j) <;> simp [pairSymCore, hb, pe0, pe1]
private lemma sign_pairSym {n : ℕ} (τ : Perm (Fin n)) (b : Fin n → Bool) :
    Perm.sign (pairSym τ b) = ∏ j : Fin n, if b j then (-1 : ℤˣ) else 1 := by
  have hs : pairSymCore τ b = prodCongrRight (fun j ↦ if b j then swap (0 : Fin 2) 1 else 1) *
      prodCongrLeft (fun _ : Fin 2 ↦ τ) := Equiv.ext fun ⟨j, c⟩ ↦ by
    cases hb : b (τ j) <;> simp [pairSymCore, prodCongrRight, prodCongrLeft, hb]
  rw [pairSym, Perm.sign_permCongr, hs, map_mul, Perm.sign_prodCongrRight,
    Perm.sign_prodCongrLeft, Fin.prod_univ_two, Int.units_mul_self, mul_one]
  exact Finset.prod_congr rfl fun j _ ↦ by cases b j <;> simp
private lemma dfact_mul_fact_pow (n : ℕ) :
    (2 * n - 1).doubleFactorial * (n.factorial * 2 ^ n) = (2 * n).factorial := by
  induction n with
  | zero => simp [Nat.doubleFactorial]
  | succ m ih =>
    cases m with
    | zero => simp [Nat.doubleFactorial, Nat.factorial]
    | succ k =>
      have h1 : (2 * (k + 2) - 1).doubleFactorial =
          (2 * (k + 1) + 1) * (2 * (k + 1) - 1).doubleFactorial := by
        rw [show 2 * (k + 2) - 1 = (2 * (k + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two,
          show 2 * (k + 1) - 1 + 2 = 2 * (k + 1) + 1 by omega]
      have h2 : (2 * (k + 2)).factorial = (2 * (k + 1) + 2) * (2 * (k + 1) + 1) *
          (2 * (k + 1)).factorial := by
        rw [show 2 * (k + 2) = 2 * (k + 1) + 1 + 1 by omega, Nat.factorial_succ,
          Nat.factorial_succ, mul_assoc]
      rw [h1, h2, ← ih, Nat.factorial_succ, pow_succ]; ring
private noncomputable def permFiberEquiv {n : ℕ} (M : PerfectMatching (Fin (2 * n))) :
    (Perm (Fin n) × (Fin n → Bool)) ≃ {σ : Perm (Fin (2 * n)) // permToMatching σ = M} := by
  let f : ∀ D : PerfectMatching (Fin (2 * n)), (Perm (Fin n) × (Fin n → Bool)) →
      {σ : Perm (Fin (2 * n)) // permToMatching σ = D} := fun D p ↦
    ⟨((canonicalPermEquiv n).symm D).val * pairSym p.1 p.2, by
      rw [ptm_pairSym, ← canonicalPermEquiv_apply, apply_symm_apply]⟩
  have hfinj : ∀ D, Function.Injective (f D) := by
    rintro D ⟨τ₁, b₁⟩ ⟨τ₂, b₂⟩ h
    have hps := (pairEquiv n).permCongr.injective (mul_left_cancel (congrArg Subtype.val h))
    have hτ : τ₁ = τ₂ := Equiv.ext fun j ↦ by
      simpa [pairSymCore] using congrArg (fun g : Perm _ ↦ (g (j, 0)).1) hps
    subst hτ; refine Prod.ext rfl (funext fun j ↦ ?_)
    obtain ⟨i, hi⟩ := τ₁.surjective j; have h2 := congrArg (fun g : Perm _ ↦ (g (i, 0)).2) hps
    simp only [pairSymCore, coe_fn_mk, hi] at h2; cases h1 : b₁ j <;> cases h3 : b₂ j <;>
      simp [h1, h3] at h2 ⊢
  have hsum : ∑ _ : PerfectMatching (Fin (2 * n)), (n.factorial * 2 ^ n) =
      ∑ D : PerfectMatching (Fin (2 * n)),
        Fintype.card {σ : Perm (Fin (2 * n)) // permToMatching σ = D} := by
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul,
      card_perfectMatching (Fin (2 * n)) (Fintype.card_fin _), dfact_mul_fact_pow]
    simp_rw [Fintype.card_subtype]
    rw [← Finset.card_biUnion (fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      hne (h1.symm.trans h2)), show Finset.univ.biUnion (fun D ↦ Finset.univ.filter fun σ ↦
        permToMatching σ = D) = Finset.univ by ext σ; simp, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
  exact ofBijective (f M) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hfinj M, by
    simpa [Fintype.card_prod, Fintype.card_perm] using
      ((Finset.sum_eq_sum_iff_of_le (fun D _ ↦ by
        simpa [Fintype.card_prod, Fintype.card_perm] using
          Fintype.card_le_of_injective _ (hfinj D))).mp hsum) M (Finset.mem_univ M)⟩)
private lemma pairProd_canon {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (M : PerfectMatching (Fin (2 * n))) :
    let σ₀ := ((canonicalPermEquiv n).symm M).val
    ∏ j : Fin n, A (σ₀ ⟨2 * j.val, by omega⟩) (σ₀ ⟨2 * j.val + 1, by omega⟩) =
      matchingWeight A M := by
  intro σ₀; have hcan := ((canonicalPermEquiv n).symm M).prop
  have hMv : ∀ x, M.val x = (permToMatching σ₀).val x := fun x ↦
    congrArg (fun D : PerfectMatching _ ↦ D.val x) ((canonicalPermEquiv n).apply_symm_apply M).symm
  refine Finset.prod_bij (fun j _ ↦ σ₀ ⟨2 * j.val, by omega⟩)
    (fun j _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMv,
      permToMatching_even]; exact hcan.1 j)
    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val (σ₀.injective h); dsimp at this; omega))
    (fun u hu ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hMv] at hu
      obtain ⟨k, rfl⟩ := σ₀.surjective u; obtain ⟨⟨j, c⟩, rfl⟩ := (pairEquiv n).surjective k
      fin_cases c <;> dsimp at hu ⊢
      · exact ⟨j, Finset.mem_univ _, congrArg σ₀ (pe0 n j)⟩
      · rw [pe1, permToMatching_odd] at hu; exact absurd (hcan.1 j) (lt_asymm hu))
    (fun j _ ↦ by rw [hMv, permToMatching_even])
private lemma pairProd_pairSym {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (c : R) (hA : ∀ x y, A y x = c * A x y)
    (σ : Perm (Fin (2 * n))) (τ : Perm (Fin n)) (b : Fin n → Bool) :
    ∏ j : Fin n, A ((σ * pairSym τ b) ⟨2 * j.val, by omega⟩)
        ((σ * pairSym τ b) ⟨2 * j.val + 1, by omega⟩) =
      (∏ j : Fin n, if b j then c else 1) *
        ∏ j : Fin n, A (σ ⟨2 * j.val, by omega⟩) (σ ⟨2 * j.val + 1, by omega⟩) := by
  rw [← prod_comp τ (fun j : Fin n ↦ if b j then c else 1),
    ← prod_comp τ (fun j : Fin n ↦ A (σ ⟨2 * j.val, by omega⟩) (σ ⟨2 * j.val + 1, by omega⟩)),
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← pe0, ← pe1]
  simp only [Perm.coe_mul, Function.comp_apply, pairSym, permCongr_apply, symm_apply_apply]
  cases hb : b (τ j)
  · simp [pairSymCore, hb, pe0, pe1]
  · simp only [pairSymCore, coe_fn_mk, hb, ↓reduceIte, swap_apply_left, swap_apply_right, pe0, pe1]
    exact hA _ _
/-- **Hafnian symmetric-group identity**: for any symmetric `2n × 2n` matrix `A` (`Aᵀ = A`),
$$(n! \cdot 2^n)\, \mathrm{haf}(A) = \sum_{\sigma \in S_{2n}} \prod_{j=0}^{n-1}
  A_{\sigma(2j), \sigma(2j+1)}.$$ -/
theorem factorial_mul_two_pow_mul_hafnian {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hA : Aᵀ = A) :
    (n.factorial * 2 ^ n : R) * hafnian A =
      ∑ σ : Perm (Fin (2 * n)),
        ∏ j : Fin n, A (σ ⟨2 * j.val, by omega⟩) (σ ⟨2 * j.val + 1, by omega⟩) := by
  have hterm : ∀ σ : Perm (Fin (2 * n)),
      ∏ j : Fin n, A (σ ⟨2 * j.val, by omega⟩) (σ ⟨2 * j.val + 1, by omega⟩) =
        matchingWeight A (permToMatching σ) := fun σ ↦ by
    let M := permToMatching σ; obtain ⟨⟨τ, b⟩, hfib⟩ := (permFiberEquiv M).surjective ⟨σ, rfl⟩
    have hσ : σ = ((canonicalPermEquiv n).symm M).val * pairSym τ b :=
      (congrArg Subtype.val hfib).symm
    change _ = matchingWeight A M
    rw [hσ, pairProd_pairSym A 1 (fun x y ↦ by rw [one_mul]; exact congrFun (congrFun hA x) y),
      Finset.prod_eq_one (fun j _ ↦ by cases b j <;> rfl), one_mul]; exact pairProd_canon A M
  simp_rw [hterm]; rw [hafnian_def, Finset.mul_sum]; symm
  rw [← Finset.sum_fiberwise_of_maps_to (g := permToMatching) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [Finset.sum_congr rfl (fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]),
    Finset.sum_const, nsmul_eq_mul,
    show (Finset.univ.filter fun σ ↦ permToMatching σ = M).card = n.factorial * 2 ^ n by
      rw [← Fintype.card_subtype, ← Fintype.card_congr (permFiberEquiv M)]
      simp [Fintype.card_prod, Fintype.card_perm]]
  push_cast; rfl
/-- Division form of the Hafnian symmetric-group formula over a characteristic-zero field. -/
theorem hafnian_eq_div_factorial_mul_two_pow {n : ℕ} {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) K} (hA : Aᵀ = A) :
    hafnian A = (1 / (n.factorial * 2 ^ n : K)) *
      ∑ σ : Perm (Fin (2 * n)),
        ∏ j : Fin n, A (σ ⟨2 * j.val, by omega⟩) (σ ⟨2 * j.val + 1, by omega⟩) := by
  have hne : (n.factorial * 2 ^ n : K) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)) (pow_ne_zero n two_ne_zero)
  rw [← factorial_mul_two_pow_mul_hafnian hA, one_div, inv_mul_cancel_left₀ hne]
/-- The canonical sign of a perfect matching `M` on `Fin (2 * n)`. -/
noncomputable def matchingSign {n : ℕ} (M : PerfectMatching (Fin (2 * n))) : ℤˣ :=
  Perm.sign ((canonicalPermEquiv n).symm M).val
/-- Definitional formula for `matchingSign`. -/
theorem matchingSign_def {n : ℕ} (M : PerfectMatching (Fin (2 * n))) :
    matchingSign M = Perm.sign ((canonicalPermEquiv n).symm M).val := by rfl
/-- **Invariance of signed pairing products under arbitrary matching representations**: for any
alternating matrix `A` and any permutation `σ` representing `M = permToMatching σ`,
`sign(σ) * ∏ j, A (σ (2j)) (σ (2j + 1)) = matchingSign M * matchingWeight A M`. -/
theorem sign_mul_pairProd_eq_matchingSign_mul_weight {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hA : A.IsAlternating)
    (σ : Perm (Fin (2 * n))) :
    ((Perm.sign σ : ℤ) : R) *
        ∏ j : Fin n, A (σ ⟨2 * j.val, by omega⟩) (σ ⟨2 * j.val + 1, by omega⟩) =
      ((matchingSign (permToMatching σ) : ℤ) : R) * matchingWeight A (permToMatching σ) := by
  let M := permToMatching σ; obtain ⟨⟨τ, b⟩, hfib⟩ := (permFiberEquiv M).surjective ⟨σ, rfl⟩
  have hσ : σ = ((canonicalPermEquiv n).symm M).val * pairSym τ b :=
    (congrArg Subtype.val hfib).symm
  have hcast : ((↑(∏ j : Fin n, if b j then (-1 : ℤˣ) else 1) : ℤ) : R) =
      ∏ j : Fin n, if b j then (-1 : R) else 1 := by
    rw [Units.coe_prod, Int.cast_prod]; exact Finset.prod_congr rfl fun j _ ↦ by cases b j <;> simp
  have hsq : (∏ j : Fin n, if b j then (-1 : R) else 1) ^ 2 = 1 := by
    rw [sq, ← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun j _ ↦ by cases b j <;> simp
  change _ = ((matchingSign M : ℤ) : R) * matchingWeight A M
  rw [hσ, map_mul, Units.val_mul, Int.cast_mul, sign_pairSym,
    pairProd_pairSym A (-1) (fun x y ↦ by rw [neg_one_mul]; exact hA.apply_symm x y),
    pairProd_canon A M, hcast, ← matchingSign_def]
  linear_combination ((matchingSign M : ℤ) : R) * matchingWeight A M * hsq
private abbrev skipEmb {n : ℕ} (k : Fin (2 * n + 1)) (j : Fin (2 * n)) : Fin (2 * (n + 1)) :=
  Fin.cast (by omega) (k.succAbove j).succ
private lemma skipEmb_mono {n : ℕ} (k : Fin (2 * n + 1)) : StrictMono (skipEmb k) :=
  fun _ _ hab ↦ Fin.succ_lt_succ_iff.mpr (k.strictMono_succAbove hab)
private def insPerm {n : ℕ} (k : Fin (2 * n + 1)) : Perm (Fin (2 * (n + 1))) :=
  (finCongr (by omega : 2 * n + 1 + 1 = 2 * (n + 1))).permCongr
    (Perm.decomposeFin.symm (0, (Fin.cycleRange k).symm))
private lemma sign_insPerm {n : ℕ} (k : Fin (2 * n + 1)) :
    Perm.sign (insPerm k) = (-1 : ℤˣ) ^ (k : ℕ) := by
  rw [insPerm, Perm.sign_permCongr, Perm.decomposeFin.symm_sign]; simp
private lemma insPerm_zero {n : ℕ} (k : Fin (2 * n + 1)) : insPerm k 0 = 0 := by
  change (insPerm k) (finCongr (by omega : 2 * n + 1 + 1 = 2 * (n + 1)) 0) = 0
  rw [insPerm, permCongr_apply, symm_apply_apply]; simp
private lemma insPerm_one {n : ℕ} (k : Fin (2 * n + 1)) :
    insPerm k ⟨1, by omega⟩ = Fin.cast (by omega) k.succ := by
  change (insPerm k) (finCongr (by omega : 2 * n + 1 + 1 = 2 * (n + 1)) (0 : Fin _).succ) = _
  rw [insPerm, permCongr_apply, symm_apply_apply, Perm.decomposeFin_symm_apply_succ, swap_self,
    refl_apply, ((Fin.cycleRange k).symm_apply_eq).mpr (Fin.cycleRange_self k).symm]; rfl
private lemma insPerm_add2 {n : ℕ} (k : Fin (2 * n + 1)) (j : Fin (2 * n)) :
    insPerm k ⟨j.val + 2, by omega⟩ = skipEmb k j := by
  have hcs : (Fin.cycleRange k).symm j.succ = k.succAbove j :=
    ((Fin.cycleRange k).symm_apply_eq).mpr (by
      by_cases hlt : j.castSucc < k
      · rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.cycleRange_of_lt hlt]; exact Fin.ext (by simp)
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hlt),
          Fin.cycleRange_of_gt (lt_of_le_of_lt (le_of_not_gt hlt) j.castSucc_lt_succ)])
  change (insPerm k) (finCongr (by omega : 2 * n + 1 + 1 = 2 * (n + 1)) j.succ.succ) = _
  rw [insPerm, permCongr_apply, symm_apply_apply, Perm.decomposeFin_symm_apply_succ, swap_self,
    refl_apply, hcs]; rfl
private lemma skipEmb_surj {n : ℕ} (k : Fin (2 * n + 1)) {x : Fin (2 * (n + 1))}
    (hx0 : x ≠ 0) (hxk : x ≠ Fin.cast (by omega) k.succ) : ∃ j : Fin (2 * n), skipEmb k j = x := by
  obtain ⟨i, hi⟩ := (insPerm k).surjective x
  have hi0 : i.val ≠ 0 := fun h ↦ hx0 (by rw [← hi, show i = 0 from Fin.ext h, insPerm_zero])
  have hi1 : i.val ≠ 1 := fun h ↦
    hxk (by rw [← hi, show i = ⟨1, by omega⟩ from Fin.ext h, insPerm_one])
  exact ⟨⟨i.val - 2, by omega⟩, by
    rw [← hi, ← insPerm_add2]; exact congrArg (insPerm k) (Fin.ext (by dsimp; omega))⟩
private def baseShift (n : ℕ) : Fin 2 ⊕ Fin (2 * n) ≃ Fin (2 * (n + 1)) :=
  finSumFinEquiv.trans (finCongr (by omega))
private def extM0 {n : ℕ} (k : Fin (2 * n + 1)) (M' : PerfectMatching (Fin (2 * n))) :
    PerfectMatching (Fin (2 * (n + 1))) :=
  PerfectMatching.congr (insPerm k) (PerfectMatching.mk
    ((baseShift n).permCongr (Perm.sumCongr (swap (0 : Fin 2) 1) M'.val))
    (fun i ↦ by obtain ⟨x, rfl⟩ := (baseShift n).surjective i
                cases x <;> simp [permCongr_apply, M'.apply_apply])
    (fun i h ↦ by
      obtain ⟨x, rfl⟩ := (baseShift n).surjective i
      have hx := (baseShift n).injective (by simpa [permCongr_apply] using h)
      cases x with
      | inl a => fin_cases a <;> simp at hx
      | inr b => exact M'.apply_ne b (by simp at hx)))
private lemma extM0_zero {n : ℕ} (k : Fin (2 * n + 1)) (M' : PerfectMatching (Fin (2 * n))) :
    (extM0 k M').val 0 = Fin.cast (by omega) k.succ := by
  rw [extM0, ← insPerm_zero k, PerfectMatching.congr_val_apply_apply, PerfectMatching.val_mk,
    show (0 : Fin _) = baseShift n (Sum.inl 0) from Fin.ext rfl, permCongr_apply, symm_apply_apply]
  exact insPerm_one k
private lemma extM0_skip {n : ℕ} (k : Fin (2 * n + 1)) (M' : PerfectMatching (Fin (2 * n)))
    (j : Fin (2 * n)) : (extM0 k M').val (skipEmb k j) = skipEmb k (M'.val j) := by
  rw [extM0, ← insPerm_add2 k j, ← insPerm_add2 k (M'.val j),
    show (⟨j.val + 2, by omega⟩ : Fin _) = baseShift n (Sum.inr j) from
      Fin.ext (by simp [baseShift]),
    PerfectMatching.congr_val_apply_apply, PerfectMatching.val_mk,
    permCongr_apply, symm_apply_apply]
  exact congrArg (insPerm k) (Fin.ext (by simp [baseShift]))
private lemma matchingSign_extM0 {n : ℕ} (k : Fin (2 * n + 1))
    (M' : PerfectMatching (Fin (2 * n))) :
    matchingSign (extM0 k M') = (-1 : ℤˣ) ^ (k : ℕ) * matchingSign M' := by
  let σ' := ((canonicalPermEquiv n).symm M').val
  have hσ'_can := ((canonicalPermEquiv n).symm M').prop
  have hσ'_M : permToMatching σ' = M' := (canonicalPermEquiv n).apply_symm_apply M'
  let σ : Perm (Fin (2 * (n + 1))) := insPerm k * (baseShift n).permCongr (Perm.sumCongr 1 σ')
  have hσ0 : σ 0 = 0 := by
    change insPerm k (((baseShift n).permCongr _) (baseShift n (Sum.inl 0))) = 0
    rw [permCongr_apply, symm_apply_apply]; exact insPerm_zero k
  have hσ1 : σ ⟨1, by omega⟩ = Fin.cast (by omega) k.succ := by
    change insPerm k (((baseShift n).permCongr _) (baseShift n (Sum.inl 1))) = _
    rw [permCongr_apply, symm_apply_apply]; exact insPerm_one k
  have hσ_sh : ∀ j : Fin (2 * n), σ ⟨j.val + 2, by omega⟩ = skipEmb k (σ' j) := fun j ↦ by
    change insPerm k (((baseShift n).permCongr _) ⟨j.val + 2, by omega⟩) = _
    rw [show (⟨j.val + 2, by omega⟩ : Fin _) = baseShift n (Sum.inr j) from
      Fin.ext (by simp [baseShift]), permCongr_apply, symm_apply_apply]
    simpa [show baseShift n (Sum.inr (σ' j)) = ⟨(σ' j).val + 2, by omega⟩ from
      Fin.ext (by simp [baseShift])] using insPerm_add2 k (σ' j)
  have hlt : ∀ j : Fin (n + 1), σ ⟨2 * j.val, by omega⟩ < σ ⟨2 * j.val + 1, by omega⟩ := fun j ↦ by
    rcases j with ⟨_ | j, hj⟩
    · change σ 0 < σ ⟨1, by omega⟩; rw [hσ0, hσ1]; exact Fin.mk_lt_mk.mpr (Nat.succ_pos _)
    · simpa only [Nat.mul_succ] using (hσ_sh ⟨2 * j, by omega⟩).symm ▸
        (hσ_sh ⟨2 * j + 1, by omega⟩).symm ▸ skipEmb_mono k (hσ'_can.1 ⟨j, by omega⟩)
  have hσ_M : permToMatching σ = extM0 k M' := ptm_eq fun j ↦ by
    rcases j with ⟨_ | j, hj⟩
    · change (extM0 k M').val (σ 0) = σ ⟨1, by omega⟩; rw [hσ0, hσ1, extM0_zero]
    · have hM := congrArg (fun D : PerfectMatching _ ↦ D.val (σ' ⟨2 * j, by omega⟩)) hσ'_M.symm
      rw [show (⟨2 * (j + 1), by omega⟩ : Fin _) = ⟨2 * j + 2, by omega⟩ from rfl,
        show (⟨2 * (j + 1) + 1, by omega⟩ : Fin _) = ⟨2 * j + 1 + 2, by omega⟩ from rfl,
        hσ_sh ⟨2 * j, by omega⟩, hσ_sh ⟨2 * j + 1, by omega⟩, extM0_skip, hM,
        permToMatching_even σ' ⟨j, by omega⟩]
  let U : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) ℤ :=
    Matrix.of fun u v ↦ if u < v then 1 else if v < u then -1 else 0
  have hU : U.IsAlternating := Matrix.isAlternating_iff.mpr ⟨by
    ext u v; simp only [Matrix.transpose_apply, Matrix.neg_apply, U, Matrix.of_apply]
    rcases lt_trichotomy u v with h | rfl | h
    · simp [h, lt_asymm h]
    · simp
    · simp [h, lt_asymm h], fun u ↦ by simp [U]⟩
  have h1 := sign_mul_pairProd_eq_matchingSign_mul_weight hU σ
  rw [matchingWeight_def, Finset.prod_eq_one (fun j _ ↦ by simp [U, hlt j]),
    Finset.prod_eq_one (fun u hu ↦ by simp [U, (Finset.mem_filter.mp hu).2]),
    mul_one, mul_one, hσ_M] at h1
  rw [show matchingSign (extM0 k M') = Perm.sign σ from Units.ext (by simpa using h1.symm)]
  simp only [σ, map_mul, sign_insPerm, Perm.sign_permCongr, Perm.sign_sumCongr, map_one, one_mul,
    matchingSign_def, σ']
private lemma matchingWeight_extM0 {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * (n + 1))) (Fin (2 * (n + 1))) R) (k : Fin (2 * n + 1))
    (M' : PerfectMatching (Fin (2 * n))) :
    matchingWeight A (extM0 k M') = A 0 (Fin.cast (by omega) k.succ) *
      matchingWeight (A.submatrix (skipEmb k) (skipEmb k)) M' := by
  have h0 : (0 : Fin (2 * (n + 1))) ∈ Finset.univ.filter (fun u ↦ u < (extM0 k M').val u) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, extM0_zero]
    exact Fin.mk_lt_mk.mpr (Nat.succ_pos _)
  rw [matchingWeight_def, ← Finset.mul_prod_erase _ _ h0, extM0_zero]; congr 1; symm
  refine Finset.prod_bij (fun j _ ↦ skipEmb k j) (fun j hj ↦ by
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, extM0_skip] at hj ⊢
      exact ⟨fun h ↦ by have := congrArg Fin.val h; simp [skipEmb] at this, skipEmb_mono k hj⟩)
    (fun _ _ _ _ h ↦ (skipEmb_mono k).injective h) (fun u hu ↦ by
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      have hne : u ≠ Fin.cast (by omega) k.succ := fun h ↦ by
        have hm0 := h ▸ (extM0 k M').apply_eq_of_apply_eq (extM0_zero k M')
        rw [hm0] at hu; exact absurd hu.2 (Fin.not_lt_zero _)
      obtain ⟨j, hjval⟩ := skipEmb_surj k hu.1 hne
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hjval⟩
      rw [← hjval, extM0_skip] at hu; exact (skipEmb_mono k).lt_iff_lt.mp hu.2)
    (fun j _ ↦ by simp only [Matrix.submatrix_apply]; rw [extM0_skip])
private noncomputable def matchingDecompEquiv (n : ℕ) :
    PerfectMatching (Fin (2 * (n + 1))) ≃ Fin (2 * n + 1) × PerfectMatching (Fin (2 * n)) :=
  (ofBijective (fun p : Fin (2 * n + 1) × PerfectMatching (Fin (2 * n)) ↦ extM0 p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro ⟨k₁, M₁⟩ ⟨k₂, M₂⟩ h
      have hk : k₁ = k₂ := Fin.ext (by
        have h0 := congrArg (fun M : PerfectMatching _ ↦ (M.val 0).val) h
        simp only [extM0_zero, Fin.val_cast, Fin.val_succ] at h0; omega)
      subst hk; refine Prod.ext rfl (pmExt fun j ↦ (skipEmb_mono k₁).injective (by
        simpa only [extM0_skip] using
          congrArg (fun M : PerfectMatching _ ↦ M.val (skipEmb k₁ j)) h)), by
      rw [Fintype.card_prod, Fintype.card_fin,
        card_perfectMatching (Fin (2 * n)) (Fintype.card_fin _),
        card_perfectMatching (Fin (2 * (n + 1))) (Fintype.card_fin _)]
      cases n with
      | zero => simp [Nat.doubleFactorial]
      | succ m =>
        rw [show 2 * (m + 1 + 1) - 1 = (2 * (m + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two,
          show 2 * (m + 1) - 1 + 2 = 2 * (m + 1) + 1 by omega]⟩)).symm
/-- **Pfaffian expansion over perfect matchings**: for every `2n × 2n` alternating matrix `A`,
$$\mathrm{Pf}(A) = \sum_{M \in \mathcal{M}(2n)} \mathrm{sgn}(M) \prod_{u < M(u)} A_{u, M(u)}.$$ -/
theorem pfaffian_eq_sum_perfectMatching {n : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin (2 * n)) (Fin (2 * n)) R} (hA : A.IsAlternating) :
    hA.pfaffian =
      ∑ M : PerfectMatching (Fin (2 * n)), ((matchingSign M : ℤ) : R) * matchingWeight A M := by
  induction n with
  | zero =>
    rw [hA.pfaffian_zero, Finset.sum_eq_single (pairInv 0)]
    · have hperm : ((canonicalPermEquiv 0).symm (pairInv 0)).val = 1 := by ext x; exact Fin.elim0 x
      simp [matchingSign_def, hperm, matchingWeight_def]
    · intro M _ hne; exact absurd (pmExt fun x ↦ Fin.elim0 x) hne
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ n ih =>
    rw [hA.pfaffian_succ, ← sum_comp (matchingDecompEquiv n).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [ih (hA.submatrix (skipEmb k)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun M' _ ↦ ?_
    rw [show (matchingDecompEquiv n).symm (k, M') = extM0 k M' from rfl,
      matchingSign_extM0, matchingWeight_extM0]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; ring
/-- The number of crossing edge pairs `a < c < b < d` in a perfect matching `M` of `Fin (2 * n)`. -/
def matchingCrossings {n : ℕ} (M : PerfectMatching (Fin (2 * n))) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin (2 * n) × Fin (2 * n) ↦
    p.1 < p.2 ∧ p.2 < M.val p.1 ∧ M.val p.1 < M.val p.2).card
/-- Definitional formula for `matchingCrossings`. -/
theorem matchingCrossings_def {n : ℕ} (M : PerfectMatching (Fin (2 * n))) :
    matchingCrossings M =
      ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin (2 * n) × Fin (2 * n) ↦
        p.1 < p.2 ∧ p.2 < M.val p.1 ∧ M.val p.1 < M.val p.2).card := by rfl
/-- **Crossing-parity characterization of the matching sign**:
`matchingSign M = (-1) ^ matchingCrossings M`. -/
theorem matchingSign_eq_neg_one_pow_crossings {n : ℕ} (M : PerfectMatching (Fin (2 * n))) :
    matchingSign M = (-1 : ℤˣ) ^ matchingCrossings M := by
  induction n with
  | zero =>
    have hperm : ((canonicalPermEquiv 0).symm M).val = 1 := by ext x; exact Fin.elim0 x
    simp [matchingSign_def, hperm, matchingCrossings_def]
  | succ n ih =>
    obtain ⟨⟨k, M'⟩, rfl⟩ := (matchingDecompEquiv n).symm.surjective M
    rw [show (matchingDecompEquiv n).symm (k, M') = extM0 k M' from rfl, matchingSign_extM0, ih M']
    let M₀ := extM0 k M'; let P := (Finset.univ ×ˢ Finset.univ).filter
      fun p : Fin (2 * (n + 1)) × Fin (2 * (n + 1)) ↦
        p.1 < p.2 ∧ p.2 < M₀.val p.1 ∧ M₀.val p.1 < M₀.val p.2
    have hM0 : M₀.val 0 = Fin.cast (by omega) k.succ := extM0_zero k M'
    have hM0s : M₀.val (Fin.cast (by omega) k.succ) = 0 := M₀.apply_eq_of_apply_eq hM0
    have hP_card : matchingCrossings M₀ =
        (P.filter fun p ↦ p.1 = 0).card + (P.filter fun p ↦ p.1 ≠ 0).card := by
      rw [matchingCrossings_def,
        ← Finset.card_filter_add_card_filter_not (s := P) (p := fun p ↦ p.1 = 0)]
    have hP₁ : (P.filter fun p ↦ p.1 ≠ 0).card = matchingCrossings M' :=
      (Finset.card_bij (fun p _ ↦ (skipEmb k p.1, skipEmb k p.2)) (fun p hp ↦ by
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, M₀,
            extM0_skip] at hp ⊢
          exact ⟨⟨skipEmb_mono k hp.1, skipEmb_mono k hp.2.1, skipEmb_mono k hp.2.2⟩,
            fun h ↦ by have := congrArg Fin.val h; simp [skipEmb] at this⟩)
        (fun _ _ _ _ h ↦ Prod.ext ((skipEmb_mono k).injective (congrArg Prod.fst h))
          ((skipEmb_mono k).injective (congrArg Prod.snd h))) (fun q hq ↦ by
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
          have hq1 : q.1 ≠ Fin.cast (by omega) k.succ := fun h ↦ by
            rw [h, hM0s] at hq; exact absurd hq.1.2.1 (Fin.not_lt_zero _)
          have hq20 : q.2 ≠ 0 := fun h ↦ by rw [h] at hq; exact absurd hq.1.1 (Fin.not_lt_zero _)
          have hq2k : q.2 ≠ Fin.cast (by omega) k.succ := fun h ↦ by
            rw [h, hM0s] at hq; exact absurd hq.1.2.2 (Fin.not_lt_zero _)
          obtain ⟨j₁, h1⟩ := skipEmb_surj k hq.2 hq1; obtain ⟨j₂, h2⟩ := skipEmb_surj k hq20 hq2k
          refine ⟨(j₁, j₂), ?_, Prod.ext h1 h2⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          rw [← h1, ← h2] at hq; simp only [M₀, extM0_skip] at hq
          exact ⟨(skipEmb_mono k).lt_iff_lt.mp hq.1.1, (skipEmb_mono k).lt_iff_lt.mp hq.1.2.1,
            (skipEmb_mono k).lt_iff_lt.mp hq.1.2.2⟩)).symm
    let B : Finset (Fin (2 * (n + 1))) := Finset.Ioo 0 (Fin.cast (by omega) k.succ)
    obtain ⟨r, hr⟩ : Even (B.filter fun x ↦ M₀.val x < Fin.cast (by omega) k.succ).card :=
      M₀.prop.even_card_of_mapsTo fun x hx ↦ by
        simp only [B, Finset.mem_filter, Finset.mem_Ioo] at hx ⊢
        have hne0 : M₀.val x ≠ 0 := fun h0 ↦
          ne_of_lt hx.1.2 ((M₀.apply_eq_of_apply_eq h0).symm.trans hM0)
        exact ⟨⟨Fin.pos_iff_ne_zero.mpr hne0, hx.2⟩, by rw [M₀.apply_apply]; exact hx.1.2⟩
    have hP₀ : (P.filter fun p ↦ p.1 = 0).card =
        (B.filter fun x ↦ ¬M₀.val x < Fin.cast (by omega) k.succ).card :=
      Finset.card_bij (fun p _ ↦ p.2) (fun p hp ↦ by
          simp only [P, B, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_Ioo,
            true_and] at hp ⊢
          rcases hp with ⟨⟨h1, h2, h3⟩, hp1⟩; rw [hp1] at h1 h2 h3; rw [hM0] at h2 h3
          exact ⟨⟨h1, h2⟩, not_lt_of_gt h3⟩)
        (fun _ hp₁ _ hp₂ h ↦ Prod.ext ((Finset.mem_filter.mp hp₁).2.trans
          (Finset.mem_filter.mp hp₂).2.symm) h) (fun x hx ↦ by
          simp only [B, Finset.mem_filter, Finset.mem_Ioo] at hx
          refine ⟨(0, x), ?_, rfl⟩
          simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, hM0]
          have hne : M₀.val x ≠ Fin.cast (by omega) k.succ := fun h ↦
            ne_of_gt hx.1.1 ((M₀.apply_eq_of_apply_eq h).symm.trans hM0s)
          exact ⟨⟨hx.1.1, hx.1.2, lt_of_le_of_ne (le_of_not_gt hx.2) hne.symm⟩, trivial⟩)
    have hB := Finset.card_filter_add_card_filter_not (s := B)
      (p := fun x ↦ M₀.val x < Fin.cast (by omega) k.succ)
    rw [show B.card = k.val by simp [B]] at hB
    rw [hP_card, hP₀, hP₁, pow_add, ← hB, hr, ← two_mul, pow_add, pow_mul]; simp
/-- Real square-root identity $|\mathrm{Pf}(A)| = \sqrt{\det A}$ for real alternating `A`. -/
theorem pfaffian_abs_eq_sqrt_det {n : ℕ} {A : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ}
    (hA : A.IsAlternating) : |hA.pfaffian| = Real.sqrt A.det := by
  rw [← hA.pfaffian_sq_eq_det, Real.sqrt_sq_eq_abs]
/-- Explicit `2 × 2` lattice verification example (L1112–1149): $\mathrm{Pf}(A) = -2$. -/
theorem pfaffian_two_example :
    let A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℤ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1
      else if i = 0 ∧ j = 2 then 1 else if i = 2 ∧ j = 0 then -1
      else if i = 1 ∧ j = 3 then 1 else if i = 3 ∧ j = 1 then -1
      else if i = 2 ∧ j = 3 then -1 else if i = 3 ∧ j = 2 then 1 else 0
    ∃ hA : A.IsAlternating, A 1 0 * A 0 2 * A 2 3 * A 3 1 = -1 ∧
      A 0 1 * A 2 3 = -1 ∧ -(A 0 2 * A 1 3) = -1 ∧ A 0 3 * A 1 2 = 0 ∧ hA.pfaffian = -2 := by
  intro A
  have hA : A.IsAlternating := Matrix.isAlternating_iff.mpr ⟨by
    ext i j; fin_cases i <;> fin_cases j <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  refine ⟨hA, by decide, by decide, by decide, by decide, ?_⟩; rw [hA.pfaffian_two]; decide

/-! ### 2. Transition Graphs, Transition Cycles, Theorem A, and Theorem A' -/

/-- A transition cycle of length `2k` (`k ≥ 2`) between perfect matchings `M₁` and `M₂`. -/
@[expose] def IsTransitionCycle {n k : ℕ} (M₁ M₂ : PerfectMatching (Fin (2 * n)))
    (v : Fin (2 * k) → Fin (2 * n)) : Prop :=
  2 ≤ k ∧ Function.Injective v ∧
    (∀ j : Fin k, M₁.val (v ⟨2 * j.val, by omega⟩) = v ⟨2 * j.val + 1, by omega⟩) ∧
    (∀ j : Fin k, M₂.val (v ⟨2 * j.val + 1, by omega⟩) = v (finNext ⟨2 * j.val + 1, by omega⟩))
/-- Definitional characterization of `IsTransitionCycle`. -/
theorem isTransitionCycle_iff {n k : ℕ} (M₁ M₂ : PerfectMatching (Fin (2 * n)))
    (v : Fin (2 * k) → Fin (2 * n)) :
    IsTransitionCycle M₁ M₂ v ↔
      2 ≤ k ∧ Function.Injective v ∧
        (∀ j : Fin k, M₁.val (v ⟨2 * j.val, by omega⟩) = v ⟨2 * j.val + 1, by omega⟩) ∧
        (∀ j : Fin k,
          M₂.val (v ⟨2 * j.val + 1, by omega⟩) = v (finNext ⟨2 * j.val + 1, by omega⟩)) := Iff.rfl
/-- Orientation parity $\prod_{i=0}^{L-1} S(v_i, v_{i+1 \bmod L})$ of a directed cycle `v`. -/
def cycleOrientationParity {α : Type*} {L : ℕ} (S : α → α → ℤ) (v : Fin L → α) : ℤ :=
  ∏ i : Fin L, S (v i) (v (finNext i))
/-- Definitional formula for `cycleOrientationParity`. -/
theorem cycleOrientationParity_def {α : Type*} {L : ℕ} (S : α → α → ℤ) (v : Fin L → α) :
    cycleOrientationParity S v = ∏ i : Fin L, S (v i) (v (finNext i)) := by rfl
/-- When `S` takes values in `{-1, 1}` along `v`, `cycleOrientationParity` counts backward edges. -/
theorem cycleOrientationParity_eq_neg_one_pow {α : Type*} {L : ℕ} (S : α → α → ℤ)
    (v : Fin L → α) (hunit : ∀ i : Fin L, S (v i) (v (finNext i)) = 1 ∨
      S (v i) (v (finNext i)) = -1) :
    cycleOrientationParity S v =
      (-1 : ℤ) ^ (Finset.univ.filter fun i : Fin L ↦ S (v i) (v (finNext i)) = -1).card := by
  rw [cycleOrientationParity_def, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin L ↦ S (v i) (v (finNext i)) = -1),
    Finset.prod_congr rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2), Finset.prod_const,
    Finset.prod_eq_one (fun i hi ↦ (hunit i).resolve_right (Finset.mem_filter.mp hi).2), mul_one]
/-- The signed weight `matchingSign M * ∏_{u < M u} S u (M u)` of `M` for a sign matrix `S`. -/
noncomputable def termSign {n : ℕ} (S : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ)
    (M : PerfectMatching (Fin (2 * n))) : ℤ := (matchingSign M : ℤ) * matchingWeight S M
/-- Definitional formula for `termSign`. -/
theorem termSign_def {n : ℕ} (S : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ)
    (M : PerfectMatching (Fin (2 * n))) :
    termSign S M = (matchingSign M : ℤ) * matchingWeight S M := by rfl
/-- Factorization of `matchingWeight` on an entrywise sign-weighted matrix `S ⊙ W`. -/
theorem matchingWeight_sign_mul {n : ℕ} {R : Type*} [CommRing R]
    (S : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ) (W : Matrix (Fin (2 * n)) (Fin (2 * n)) R)
    (M : PerfectMatching (Fin (2 * n))) :
    matchingWeight (Matrix.of fun u v ↦ (S u v : R) * W u v) M =
      ((matchingWeight S M : ℤ) : R) * matchingWeight W M := by
  simp only [matchingWeight_def, Matrix.of_apply, Int.cast_prod, Finset.prod_mul_distrib]
/-- The cyclic permutation `v i ↦ v (finNext i)` on `Set.range v`, fixing all other vertices. -/
noncomputable def cyclePerm {n k : ℕ} (v : Fin (2 * k) → Fin (2 * n)) (hv : Function.Injective v) :
    Perm (Fin (2 * n)) :=
  (finRotate (2 * k)).extendDomain
    (((ofInjective v hv).trans (subtypeEquivRight fun _ ↦ by simp)) :
      Fin (2 * k) ≃ {x // x ∈ Finset.univ.image v})
private lemma cyclePerm_apply {n k : ℕ} (v : Fin (2 * k) → Fin (2 * n)) (hv : Function.Injective v)
    (i : Fin (2 * k)) : cyclePerm v hv (v i) = v (finNext i) := by
  have h := Perm.extendDomain_apply_image (e := finRotate (2 * k))
    (f := (((ofInjective v hv).trans (subtypeEquivRight fun _ ↦ by simp)) :
      Fin (2 * k) ≃ {x // x ∈ Finset.univ.image v})) i
  simp only [trans_apply, ofInjective_apply, subtypeEquivRight_apply, Subtype.coe_mk] at h
  rw [cyclePerm, ← finRotate_eq_finNext]; exact h
private lemma cyclePerm_notMem {n k : ℕ} (v : Fin (2 * k) → Fin (2 * n)) (hv : Function.Injective v)
    {x : Fin (2 * n)} (hx : x ∉ Set.range v) : cyclePerm v hv x = x :=
  Perm.extendDomain_apply_not_subtype (e := finRotate (2 * k))
    (f := (((ofInjective v hv).trans (subtypeEquivRight fun _ ↦ by simp)) :
      Fin (2 * k) ≃ {x // x ∈ Finset.univ.image v})) (by simpa using hx)
private lemma range_mem_pairs {n k : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (v : Fin (2 * k) → Fin (2 * n))
    (hM : ∀ j : Fin k, M.val (v ⟨2 * j.val, by omega⟩) = v ⟨2 * j.val + 1, by omega⟩)
    {x : Fin (2 * n)} (hx : x ∈ Set.range v) : M.val x ∈ Set.range v := by
  rcases hx with ⟨i, rfl⟩; by_cases h0 : i.val % 2 = 0
  · have h1 := hM ⟨i.val / 2, by omega⟩
    rw [show (⟨2 * (i.val / 2), by omega⟩ : Fin _) = i from Fin.ext (by dsimp; omega)] at h1
    exact ⟨⟨i.val + 1, by omega⟩, by rw [h1]; exact congrArg v (Fin.ext (by dsimp; omega))⟩
  · have h1 := M.apply_eq_of_apply_eq (hM ⟨i.val / 2, by omega⟩)
    rw [show (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin _) = i from Fin.ext (by dsimp; omega)] at h1
    exact ⟨⟨i.val - 1, by omega⟩, by rw [h1]; exact congrArg v (Fin.ext (by dsimp; omega))⟩
/-- Reversing `M` along an `M`-alternating cycle `v : Fin (2 * k) → Fin (2 * n)` by conjugating
`M` with the `2k`-cycle `cyclePerm v hv`. -/
noncomputable def flipAlongCycle {n k : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (v : Fin (2 * k) → Fin (2 * n)) (hv : Function.Injective v) :
    PerfectMatching (Fin (2 * n)) := PerfectMatching.congr (cyclePerm v hv) M
/-- On odd cycle vertices `v (2j + 1)`, `flipAlongCycle M v` pairs with `v (finNext (2j + 1))`. -/
theorem flipAlongCycle_odd {n k : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (v : Fin (2 * k) → Fin (2 * n)) (hv : Function.Injective v)
    (hM : ∀ j : Fin k, M.val (v ⟨2 * j.val, by omega⟩) = v ⟨2 * j.val + 1, by omega⟩) (j : Fin k) :
    (flipAlongCycle M v hv).val (v ⟨2 * j.val + 1, by omega⟩) =
      v (finNext ⟨2 * j.val + 1, by omega⟩) := by
  have h0 : cyclePerm v hv (v ⟨2 * j.val, by omega⟩) = v ⟨2 * j.val + 1, by omega⟩ := by
    rw [cyclePerm_apply]; congr 1
    exact Fin.ext (by simp [finNext_val, Nat.mod_eq_of_lt (show 2 * j.val + 1 < 2 * k by omega)])
  rw [flipAlongCycle, ← h0, PerfectMatching.congr_val_apply_apply, hM j, cyclePerm_apply]
/-- Outside `Set.range v`, `flipAlongCycle M v` agrees with `M`. -/
theorem flipAlongCycle_of_notMem {n k : ℕ} (M : PerfectMatching (Fin (2 * n)))
    (v : Fin (2 * k) → Fin (2 * n)) (hv : Function.Injective v)
    (hM : ∀ j : Fin k, M.val (v ⟨2 * j.val, by omega⟩) = v ⟨2 * j.val + 1, by omega⟩)
    {x : Fin (2 * n)} (hx : x ∉ Set.range v) : (flipAlongCycle M v hv).val x = M.val x := by
  have hMx : M.val x ∉ Set.range v := fun h ↦
    hx (by rw [← M.apply_apply x]; exact range_mem_pairs M v hM h)
  have hsym : (cyclePerm v hv).symm x = x :=
    (cyclePerm v hv).symm_apply_eq.mpr (cyclePerm_notMem v hv hx).symm
  rw [flipAlongCycle, PerfectMatching.congr_val_apply, hsym, cyclePerm_notMem v hv hMx]
/-- **Single-cycle sign-reversal identity (eq. 1084)**: flipping `M` along an `M`-alternating
cycle `v` of length `2k` (`k ≥ 1`) multiplies `termSign S M` by `-cycleOrientationParity S v`. -/
theorem termSign_flipAlongCycle {n k : ℕ} (hk : 1 ≤ k)
    {S : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ} (hS : S.IsAlternating)
    (M : PerfectMatching (Fin (2 * n))) (v : Fin (2 * k) → Fin (2 * n)) (hv : Function.Injective v)
    (hM : ∀ j : Fin k, M.val (v ⟨2 * j.val, by omega⟩) = v ⟨2 * j.val + 1, by omega⟩)
    (hunit : ∀ j : Fin k, S (v ⟨2 * j.val, by omega⟩) (v ⟨2 * j.val + 1, by omega⟩) ^ 2 = 1) :
    termSign S (flipAlongCycle M v hv) =
      -cycleOrientationParity (fun a b ↦ S a b) v * termSign S M := by
  classical
  let σ₀ := ((canonicalPermEquiv n).symm M).val
  have hσ₀_M : permToMatching σ₀ = M := (canonicalPermEquiv n).apply_symm_apply M
  have hM_pair : ∀ j : Fin n, M.val (σ₀ ⟨2 * j.val, by omega⟩) = σ₀ ⟨2 * j.val + 1, by omega⟩ :=
    fun j ↦ by rw [← congrArg (fun D : PerfectMatching _ ↦ D.val (σ₀ ⟨2 * j.val, by omega⟩)) hσ₀_M,
      permToMatching_even]
  have hpm : permToMatching (cyclePerm v hv * σ₀) = flipAlongCycle M v hv := by
    rw [permToMatching, flipAlongCycle, ← hσ₀_M, permToMatching, PerfectMatching.congr_trans]; rfl
  have h1 := sign_mul_pairProd_eq_matchingSign_mul_weight hS σ₀
  have h2 := sign_mul_pairProd_eq_matchingSign_mul_weight hS (cyclePerm v hv * σ₀)
  rw [hσ₀_M] at h1; rw [hpm] at h2; simp only [Int.cast_id] at h1 h2
  have hsignγ : Perm.sign (cyclePerm v hv) = (-1 : ℤˣ) := by
    rw [cyclePerm, Perm.sign_extendDomain, sign_finRotate]
    exact (show Odd (2 * k - 1) from ⟨k - 1, by omega⟩).neg_one_pow
  let f : Fin k → Fin n := fun r ↦ ((pairEquiv n).symm (σ₀.symm (v ⟨2 * r.val, by omega⟩))).1
  have hf_or : ∀ r : Fin k, σ₀ ⟨2 * (f r).val, by omega⟩ = v ⟨2 * r.val, by omega⟩ ∨
      σ₀ ⟨2 * (f r).val, by omega⟩ = v ⟨2 * r.val + 1, by omega⟩ := fun r ↦ by
    rcases hp_def : (pairEquiv n).symm (σ₀.symm (v ⟨2 * r.val, by omega⟩)) with ⟨j, c⟩
    have hfj : f r = j := congrArg Prod.fst hp_def
    have hp : σ₀ (pairEquiv n (j, c)) = v ⟨2 * r.val, by omega⟩ := by
      rw [← hp_def, apply_symm_apply, apply_symm_apply]
    simp only [hfj]; fin_cases c <;> dsimp at hp
    · left; simpa [pe0] using hp
    · right; rw [pe1] at hp; rw [← M.apply_apply (σ₀ ⟨2 * j.val, by omega⟩), hM_pair j, hp, hM r]
  have hf_inj : Function.Injective f := fun r₁ r₂ h ↦ by
    rcases hf_or r₁ with h1 | h1 <;> rcases hf_or r₂ with h2 | h2 <;> simp only [h] at h1 <;>
      (have := congrArg Fin.val (hv (h1.symm.trans h2)); dsimp at this; omega)
  let On := Finset.univ.filter fun j : Fin n ↦ σ₀ ⟨2 * j.val, by omega⟩ ∈ Set.range v
  have hOn_eq : On = Finset.univ.image f := by
    ext j; simp only [On, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨⟨i.val / 2, by omega⟩, ?_⟩, fun ⟨r, hr⟩ ↦ by
      rw [← hr]; rcases hf_or r with h | h <;> exact ⟨_, h.symm⟩⟩
    have hv2 : v ⟨2 * (i.val / 2), by omega⟩ = σ₀ ⟨2 * j.val, by omega⟩ ∨
        v ⟨2 * (i.val / 2), by omega⟩ = σ₀ ⟨2 * j.val + 1, by omega⟩ := by
      by_cases h0 : i.val % 2 = 0
      · left; rw [← hi]; exact congrArg v (Fin.ext (by dsimp; omega))
      · right; rw [← hM_pair j, ← hi]
        have := M.apply_eq_of_apply_eq (hM ⟨i.val / 2, by omega⟩)
        rw [show (⟨2 * (i.val / 2) + 1, by omega⟩ : Fin _) = i from
          Fin.ext (by dsimp; omega)] at this; exact this.symm
    rcases hv2 with h | h <;> simp only [f, h, symm_apply_apply]
    · rw [← pe0, symm_apply_apply]
    · rw [← pe1, symm_apply_apply]
  have hprod_off :
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ σ₀ ⟨2 * j.val, by omega⟩ ∉ Set.range v),
        S ((cyclePerm v hv * σ₀) ⟨2 * j.val, by omega⟩)
          ((cyclePerm v hv * σ₀) ⟨2 * j.val + 1, by omega⟩) =
      ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ σ₀ ⟨2 * j.val, by omega⟩ ∉ Set.range v),
        S (σ₀ ⟨2 * j.val, by omega⟩) (σ₀ ⟨2 * j.val + 1, by omega⟩) :=
    Finset.prod_congr rfl fun j hj ↦ by
      have hnot : σ₀ ⟨2 * j.val, by omega⟩ ∉ Set.range v := (Finset.mem_filter.mp hj).2
      have hnot1 : σ₀ ⟨2 * j.val + 1, by omega⟩ ∉ Set.range v := fun h ↦ hnot (by
        rw [← M.apply_apply (σ₀ ⟨2 * j.val, by omega⟩), hM_pair j]; exact range_mem_pairs M v hM h)
      simp only [Perm.coe_mul, Function.comp_apply,
        cyclePerm_notMem v hv hnot, cyclePerm_notMem v hv hnot1]
  have hprod_on : ∏ j ∈ On, S ((cyclePerm v hv * σ₀) ⟨2 * j.val, by omega⟩)
        ((cyclePerm v hv * σ₀) ⟨2 * j.val + 1, by omega⟩) =
      (∏ j ∈ On, S (σ₀ ⟨2 * j.val, by omega⟩) (σ₀ ⟨2 * j.val + 1, by omega⟩)) *
        cycleOrientationParity (fun a b ↦ S a b) v := by
    rw [hOn_eq, Finset.prod_image (fun _ _ _ _ h ↦ hf_inj h),
      Finset.prod_image (fun _ _ _ _ h ↦ hf_inj h), cycleOrientationParity_def,
      ← prod_comp (pairEquiv k), Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    have hfn : finNext (⟨2 * r.val, by omega⟩ : Fin (2 * k)) = ⟨2 * r.val + 1, by omega⟩ :=
      Fin.ext (by simp [finNext_val, Nat.mod_eq_of_lt (show 2 * r.val + 1 < 2 * k by omega)])
    rw [Fin.prod_univ_two, pe0, pe1, hfn]; have hsq := hunit r
    rcases hf_or r with he | ho
    · have h1' : σ₀ ⟨2 * (f r).val + 1, by omega⟩ = v ⟨2 * r.val + 1, by omega⟩ := by
        rw [← hM_pair (f r), he, hM r]
      simp only [Perm.coe_mul, Function.comp_apply, he, h1', cyclePerm_apply, hfn]
      linear_combination
        -S (v ⟨2 * r.val + 1, by omega⟩) (v (finNext ⟨2 * r.val + 1, by omega⟩)) * hsq
    · have h1' : σ₀ ⟨2 * (f r).val + 1, by omega⟩ = v ⟨2 * r.val, by omega⟩ := by
        rw [← hM_pair (f r), ho]; exact M.apply_eq_of_apply_eq (hM r)
      simp only [Perm.coe_mul, Function.comp_apply, ho, h1', cyclePerm_apply, hfn]
      rw [hS.apply_symm (v ⟨2 * r.val + 1, by omega⟩) (v (finNext ⟨2 * r.val + 1, by omega⟩)),
        hS.apply_symm (v ⟨2 * r.val, by omega⟩) (v ⟨2 * r.val + 1, by omega⟩)]
      linear_combination
        S (v ⟨2 * r.val + 1, by omega⟩) (v (finNext ⟨2 * r.val + 1, by omega⟩)) * hsq
  rw [termSign_def, termSign_def, ← h1, ← h2, map_mul, hsignγ, Units.val_mul, Units.val_neg,
    Units.val_one, neg_one_mul, ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j : Fin n ↦ σ₀ ⟨2 * j.val, by omega⟩ ∈ Set.range v), hprod_on, hprod_off,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun j : Fin n ↦ σ₀ ⟨2 * j.val, by omega⟩ ∈ Set.range v)]; ring
private lemma finNext_odd_ne_even {k : ℕ} (hk : 2 ≤ k) (j : Fin k) :
    (⟨2 * j.val, by omega⟩ : Fin (2 * k)) ≠ finNext ⟨2 * j.val + 1, by omega⟩ := fun h ↦ by
  have hv := congrArg Fin.val h; simp only [finNext_val] at hv
  by_cases hlast : j.val + 1 = k
  · rw [show 2 * j.val + 1 + 1 = 2 * k by omega, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega
private lemma exists_tc_of_ne {n : ℕ} {M₁ M₂ : PerfectMatching (Fin (2 * n))} (hne : M₁ ≠ M₂) :
    ∃ (k : ℕ) (v : Fin (2 * k) → Fin (2 * n)),
      IsTransitionCycle M₁ M₂ v ∧ ∀ i, M₁.val (v i) ≠ M₂.val (v i) := by
  obtain ⟨u₀, hu₀⟩ : ∃ u₀ : Fin (2 * n), M₁.val u₀ ≠ M₂.val u₀ := by
    by_contra h; push Not at h; exact hne (pmExt h)
  let π : Perm (Fin (2 * n)) := M₂.val * M₁.val
  set k := Function.minimalPeriod (π : Fin (2 * n) → Fin (2 * n)) u₀
  have hk_pos : 0 < k := Function.minimalPeriod_pos_of_mem_periodicPts
    ⟨Fintype.card (Perm (Fin (2 * n))), Fintype.card_pos, by
      rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow, pow_card_eq_one]; rfl⟩
  have hk_ge2 : 2 ≤ k := by
    by_contra hlt
    have hfix : π u₀ = u₀ := Function.minimalPeriod_eq_one_iff_isFixedPt.mp (by omega)
    exact hu₀ (by rw [← M₂.apply_apply (M₁.val u₀)]; exact congrArg M₂.val hfix)
  let v : Fin (2 * k) → Fin (2 * n) := fun i ↦
    if i.val % 2 = 0 then (π ^ (i.val / 2)) u₀ else M₁.val ((π ^ (i.val / 2)) u₀)
  have hpow_inj : ∀ a b : ℕ, a < k → b < k → (π ^ a) u₀ = (π ^ b) u₀ → a = b := fun a b ha hb h ↦ by
    wlog hle : a ≤ b generalizing a b
    · exact (this b a hb ha h.symm (by omega)).symm
    have hdiff : (π ^ (b - a)) u₀ = u₀ := (π ^ a).injective (by
      rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hle, h])
    have hper : Function.IsPeriodicPt (π : Fin (2 * n) → Fin (2 * n)) (b - a) u₀ := by
      simpa [Function.IsPeriodicPt, Function.IsFixedPt, Perm.coe_pow] using hdiff
    by_cases hba : b - a = 0
    · omega
    · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hba) hper.minimalPeriod_dvd; omega
  have hno_cross : ∀ a b : ℕ, (π ^ a) u₀ ≠ M₁.val ((π ^ b) u₀) := fun a b h ↦ by
    have h3 : (π ^ (a : ℤ)) u₀ = (π ^ (-(b : ℤ))) (M₁.val u₀) := by
      rw [zpow_natCast, h, ← zpow_natCast, zpow_neg, ← inv_zpow]
      exact Function.Semiconj.perm_zpow_right
        (M₂.prop.involutive.semiconj_mul M₁.prop.involutive) (b : ℤ) u₀
    exact M₂.prop.not_sameCycle_self_apply M₁.prop u₀ ⟨(a : ℤ) + (b : ℤ), by
      rw [add_comm, zpow_add, Perm.mul_apply, h3, ← Perm.mul_apply, ← zpow_add,
        add_neg_cancel, zpow_zero]; rfl⟩
  have hv_inj : Function.Injective v := fun i₁ i₂ h ↦ by
    by_cases h1 : i₁.val % 2 = 0 <;> by_cases h2 : i₂.val % 2 = 0 <;>
      simp only [v, h1, h2, ↓reduceIte] at h
    · exact Fin.ext (by have := hpow_inj _ _ (by omega) (by omega) h; omega)
    · exact absurd h (hno_cross _ _)
    · exact absurd h.symm (hno_cross _ _)
    · have := hpow_inj _ _ (by omega) (by omega) (M₁.val.injective h); exact Fin.ext (by omega)
  have hM₁_cyc : ∀ j : Fin k, M₁.val (v ⟨2 * j.val, by omega⟩) = v ⟨2 * j.val + 1, by omega⟩ :=
    fun j ↦ by simp only [v, show (2 * j.val) % 2 = 0 by omega,
      show ¬((2 * j.val + 1) % 2 = 0) by omega, ↓reduceIte,
      show 2 * j.val / 2 = j.val by omega, show (2 * j.val + 1) / 2 = j.val by omega]
  have hM₂_cyc : ∀ j : Fin k,
      M₂.val (v ⟨2 * j.val + 1, by omega⟩) = v (finNext ⟨2 * j.val + 1, by omega⟩) := fun j ↦ by
    have hstep : M₂.val (v ⟨2 * j.val + 1, by omega⟩) = (π ^ (j.val + 1)) u₀ := by
      simp only [v, show ¬((2 * j.val + 1) % 2 = 0) by omega, ↓reduceIte,
        show (2 * j.val + 1) / 2 = j.val by omega, pow_succ', Perm.mul_apply, π]
    rw [hstep]; by_cases hlast : j.val + 1 = k
    · have hmod : (finNext ⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)).val = 0 := by
        simp [finNext_val, show 2 * j.val + 1 + 1 = 2 * k by omega]
      have hper : (π ^ k) u₀ = u₀ := by rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
      simp only [v, hmod, Nat.zero_mod, ↓reduceIte, Nat.zero_div, pow_zero, Perm.coe_one, id_eq,
        hlast, hper]
    · have hmod : (finNext ⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)).val = 2 * j.val + 2 := by
        simp [finNext_val, Nat.mod_eq_of_lt (show 2 * j.val + 1 + 1 < 2 * k by omega)]
      simp only [v, hmod, show (2 * j.val + 2) % 2 = 0 by omega, ↓reduceIte,
        show (2 * j.val + 2) / 2 = j.val + 1 by omega]
  refine ⟨k, v, ⟨hk_ge2, hv_inj, hM₁_cyc, hM₂_cyc⟩, fun i heq ↦ ?_⟩
  let j : Fin k := ⟨i.val / 2, by omega⟩
  by_cases h0 : i.val % 2 = 0
  · rw [show i = ⟨2 * j.val, by omega⟩ from Fin.ext (by dsimp [j]; omega), hM₁_cyc j] at heq
    have h2 := M₂.apply_eq_of_apply_eq heq.symm; rw [hM₂_cyc j] at h2
    exact finNext_odd_ne_even hk_ge2 j (hv_inj h2.symm)
  · rw [show i = ⟨2 * j.val + 1, by omega⟩ from Fin.ext (by dsimp [j]; omega),
      hM₂_cyc j, ← hM₁_cyc j, M₁.apply_apply] at heq
    exact finNext_odd_ne_even hk_ge2 j (hv_inj heq)
/-- **Transition-graph sign equality (eq. 1090)**: if every transition cycle between `M₁` and `M₂`
has orientation parity `-1` and `S` takes values in `{-1, 1}` on `M₁`, then
`termSign S M₂ = termSign S M₁`. -/
theorem termSign_eq_of_transitionCycles_odd {n : ℕ}
    {S : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ} (hS : S.IsAlternating)
    (M₁ M₂ : PerfectMatching (Fin (2 * n)))
    (hunit : ∀ u : Fin (2 * n), M₁.val u ≠ M₂.val u → S u (M₁.val u) ^ 2 = 1)
    (hcyc : ∀ (k : ℕ) (v : Fin (2 * k) → Fin (2 * n)),
      IsTransitionCycle M₁ M₂ v → cycleOrientationParity (fun a b ↦ S a b) v = -1) :
    termSign S M₂ = termSign S M₁ := by
  suffices h : ∀ (d : ℕ) (M₁ : PerfectMatching (Fin (2 * n))),
      (Finset.univ.filter fun u : Fin (2 * n) ↦ M₁.val u ≠ M₂.val u).card = d →
      (∀ u, M₁.val u ≠ M₂.val u → S u (M₁.val u) ^ 2 = 1) →
      (∀ (k : ℕ) (v : Fin (2 * k) → Fin (2 * n)),
        IsTransitionCycle M₁ M₂ v → cycleOrientationParity (fun a b ↦ S a b) v = -1) →
      termSign S M₂ = termSign S M₁ from h _ M₁ rfl hunit hcyc
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro M₁ hd hu hc
    by_cases heq : M₁ = M₂
    · rw [heq]
    · obtain ⟨k, v, htc, hdiff⟩ := exists_tc_of_ne heq
      have hk2 : 2 ≤ k := htc.1; let M₁' := flipAlongCycle M₁ v htc.2.1
      have hflip : termSign S M₁' = termSign S M₁ := by
        have hstep := termSign_flipAlongCycle (by omega : 1 ≤ k) hS M₁ v htc.2.1 htc.2.2.1
          (fun j ↦ by rw [← htc.2.2.1 j]; exact hu _ (hdiff ⟨2 * j.val, by omega⟩))
        rw [hc k v htc] at hstep; simpa using hstep
      have hM₁'_ag : ∀ i : Fin (2 * k), M₁'.val (v i) = M₂.val (v i) := fun i ↦ by
        by_cases h0 : i.val % 2 = 0
        · let j : Fin k := if i.val / 2 = 0 then ⟨k - 1, by omega⟩ else ⟨i.val / 2 - 1, by omega⟩
          have h2 : finNext (⟨2 * j.val + 1, by omega⟩ : Fin (2 * k)) = i := Fin.ext (by
            simp only [finNext_val, j]; split_ifs
            · rw [show 2 * (k - 1) + 1 + 1 = 2 * k by omega, Nat.mod_self]; omega
            · rw [show 2 * (i.val / 2 - 1) + 1 + 1 = i.val by omega, Nat.mod_eq_of_lt i.isLt])
          exact (M₁'.apply_eq_of_apply_eq ((flipAlongCycle_odd M₁ v htc.2.1 htc.2.2.1 j).trans
            (congrArg v h2))).trans
            (M₂.apply_eq_of_apply_eq ((htc.2.2.2 j).trans (congrArg v h2))).symm
        · let j : Fin k := ⟨i.val / 2, by omega⟩
          rw [show i = ⟨2 * j.val + 1, by omega⟩ from Fin.ext (by dsimp [j]; omega),
            flipAlongCycle_odd M₁ v htc.2.1 htc.2.2.1 j, htc.2.2.2 j]
      have hlt : (Finset.univ.filter fun u : Fin (2 * n) ↦ M₁'.val u ≠ M₂.val u).card < d := by
        rw [← hd]
        refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun u hu ↦ ?_, fun heqS ↦ ?_⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          have hnot : u ∉ Set.range v := by rintro ⟨i, rfl⟩; exact hu (hM₁'_ag i)
          rwa [flipAlongCycle_of_notMem M₁ v htc.2.1 htc.2.2.1 hnot] at hu
        · have hv0 : v ⟨0, by omega⟩ ∈ Finset.univ.filter (fun u ↦ M₁.val u ≠ M₂.val u) := by
            simp [hdiff ⟨0, by omega⟩]
          rw [← heqS] at hv0; exact (Finset.mem_filter.mp hv0).2 (hM₁'_ag ⟨0, by omega⟩)
      have hu' : ∀ u, M₁'.val u ≠ M₂.val u → S u (M₁'.val u) ^ 2 = 1 := fun u hne' ↦ by
        have hnot : u ∉ Set.range v := by rintro ⟨i, rfl⟩; exact hne' (hM₁'_ag i)
        rw [flipAlongCycle_of_notMem M₁ v htc.2.1 htc.2.2.1 hnot] at hne' ⊢; exact hu u hne'
      have hc' : ∀ (k' : ℕ) (w : Fin (2 * k') → Fin (2 * n)),
          IsTransitionCycle M₁' M₂ w → cycleOrientationParity (fun a b ↦ S a b) w = -1 :=
        fun k' w htc' ↦ hc k' w ⟨htc'.1, htc'.2.1, fun j ↦ by
          have hnot : w ⟨2 * j.val, by omega⟩ ∉ Set.range v := by
            rintro ⟨i, hi⟩
            have h1 : M₁'.val (w ⟨2 * j.val, by omega⟩) = M₂.val (w ⟨2 * j.val, by omega⟩) := by
              rw [← hi, hM₁'_ag i]
            rw [htc'.2.2.1 j] at h1
            have h2 := congrArg M₂.val h1; rw [M₂.apply_apply, htc'.2.2.2 j] at h2
            exact finNext_odd_ne_even htc'.1 j (htc'.2.1 h2.symm)
          rw [← flipAlongCycle_of_notMem M₁ v htc.2.1 htc.2.2.1 hnot, htc'.2.2.1 j], htc'.2.2.2⟩
      rw [ih _ hlt M₁' rfl hu' hc', hflip]
/-- **Theorem A' (Kasteleyn, L1754)**: if every `C₀`-transition cycle to a `W`-supported matching
has orientation parity `-1`, then `Pf(S ⊙ W) = termSign S C₀ * hafnian W`. -/
theorem kasteleyn_theorem_A_prime {n : ℕ} {R : Type*} [CommRing R]
    {S : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ} (hS : S.IsAlternating)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (hW : Wᵀ = W) (C₀ : PerfectMatching (Fin (2 * n)))
    (hunitC₀ : ∀ u : Fin (2 * n), S u (C₀.val u) ^ 2 = 1)
    (hC₀_cyc : ∀ (M : PerfectMatching (Fin (2 * n))), matchingWeight W M ≠ 0 →
      ∀ (k : ℕ) (v : Fin (2 * k) → Fin (2 * n)),
        IsTransitionCycle C₀ M v → cycleOrientationParity (fun a b ↦ S a b) v = -1) :
    let A : Matrix (Fin (2 * n)) (Fin (2 * n)) R := Matrix.of fun u v ↦ (S u v : R) * W u v
    ∃ hA : A.IsAlternating, hA.pfaffian = (termSign S C₀ : R) * hafnian W := by
  intro A
  have hA : A.IsAlternating := Matrix.isAlternating_iff.mpr ⟨by
    ext u v; simp only [Matrix.transpose_apply, Matrix.neg_apply, A, Matrix.of_apply]
    have hWuv : W v u = W u v := congrFun (congrFun hW u) v
    rw [hS.apply_symm, Int.cast_neg, neg_mul, hWuv], fun u ↦ by simp [A, hS.diag_eq_zero]⟩
  refine ⟨hA, ?_⟩; rw [pfaffian_eq_sum_perfectMatching hA, hafnian_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  rw [matchingWeight_sign_mul, ← mul_assoc, ← Int.cast_mul, ← termSign_def]
  by_cases hM : matchingWeight W M = 0
  · simp [hM]
  · rw [termSign_eq_of_transitionCycles_odd hS C₀ M (fun u _ ↦ hunitC₀ u) (hC₀_cyc M hM)]
/-- **Theorem A (Kasteleyn, L1157)**: if every transition cycle between `W`-supported perfect
matchings has orientation parity `-1`, then `Pf(S ⊙ W) = termSign S C₀ * hafnian W`. -/
theorem kasteleyn_theorem_A {n : ℕ} {R : Type*} [CommRing R]
    {S : Matrix (Fin (2 * n)) (Fin (2 * n)) ℤ} (hS : S.IsAlternating)
    (W : Matrix (Fin (2 * n)) (Fin (2 * n)) R) (hW : Wᵀ = W) (C₀ : PerfectMatching (Fin (2 * n)))
    (hC₀_sup : matchingWeight W C₀ ≠ 0) (hunitC₀ : ∀ u : Fin (2 * n), S u (C₀.val u) ^ 2 = 1)
    (hcyc : ∀ (M₁ M₂ : PerfectMatching (Fin (2 * n))),
      matchingWeight W M₁ ≠ 0 → matchingWeight W M₂ ≠ 0 →
      ∀ (k : ℕ) (v : Fin (2 * k) → Fin (2 * n)),
        IsTransitionCycle M₁ M₂ v → cycleOrientationParity (fun a b ↦ S a b) v = -1) :
    let A : Matrix (Fin (2 * n)) (Fin (2 * n)) R := Matrix.of fun u v ↦ (S u v : R) * W u v
    ∃ hA : A.IsAlternating, hA.pfaffian = (termSign S C₀ : R) * hafnian W :=
  kasteleyn_theorem_A_prime hS W hW C₀ hunitC₀ (fun M hM ↦ hcyc C₀ M hC₀_sup hM)

end Papers.arxiv_2504_09661
