module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oliver Schnetz, "Graphical functions with
   spin", arXiv:2504.05850 (v2), https://arxiv.org/abs/2504.05850. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05850.LoopOrbits

import Mathlib.GroupTheory.OrderOfElement

/-!
# Open-String Endpoint Matching for Pairs of Involutions

Constructs the canonical fixed-point-free involution `openStringMatching` pairing the two fixed
endpoints of each open alternating string in $\pi_1 \cup \pi_2$, formalizing the open-string
contraction structure in Sections 5 and 6 of `arXiv:2504.05850v2`.

## Main declarations

* `openStringMatching`: perfect matching on `{x // σ₁ x = x} ⊕ {x // σ₂ x = x}`.
* `openStringMatching_isolated_inl`, `openStringMatching_isolated_inr`.
* `openStringMatching_same_orbit`, `openStringOrbitEquiv`, `filter_endpointVal_eq_pair`.

## Source correspondence

Corresponds to `gft2.tex` (`arXiv:2504.05850v2`), Section 5
(lines 623--636) and Section 6 (lines 754--758).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_05850

section OpenStringMatching

section DoubledSpace

variable {A : Type*} [Finite A]

private theorem exists_succ_pow_fix (e f : Equiv.Perm A) {a : A} (ha : e a = a) :
    ∃ m : ℕ, e (((e * f) ^ (m + 1)) a) = ((e * f) ^ (m + 1)) a := by
  have hord : 0 < orderOf (e * f) := orderOf_pos (e * f)
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hord)
  rw [Nat.succ_eq_add_one] at hm
  refine ⟨m, ?_⟩
  have hpow : (e * f) ^ (m + 1) = 1 := by rw [← hm, pow_orderOf_eq_one]
  rw [hpow, Equiv.Perm.one_apply, ha]

private noncomputable def openStringSteps (e f : Equiv.Perm A) {a : A} (ha : e a = a) : ℕ := by
  classical
  exact Nat.find (exists_succ_pow_fix e f ha) + 1

private noncomputable def openStringEnd (e f : Equiv.Perm A) {a : A} (ha : e a = a) : A :=
  ((e * f) ^ openStringSteps e f ha) a

private theorem openStringEnd_fix (e f : Equiv.Perm A) {a : A} (ha : e a = a) :
    e (openStringEnd e f ha) = openStringEnd e f ha := by
  classical
  exact Nat.find_spec (exists_succ_pow_fix e f ha)

private theorem openStringSteps_min (e f : Equiv.Perm A) {a : A} (ha : e a = a)
    {j : ℕ} (hj0 : 0 < j) (hjk : j < openStringSteps e f ha) :
    e (((e * f) ^ j) a) ≠ ((e * f) ^ j) a := by
  classical
  obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj0)
  simp only [openStringSteps, Nat.succ_eq_add_one] at hjk ⊢
  exact Nat.find_min (exists_succ_pow_fix e f ha) (by omega)

private theorem openStringEnd_pow_sub (e f : Equiv.Perm A) (he : Function.Involutive e)
    (hf : Function.Involutive f) {a : A} (ha : e a = a) :
    ∀ j ≤ openStringSteps e f ha,
      ((e * f) ^ j) (openStringEnd e f ha) =
        e (((e * f) ^ (openStringSteps e f ha - j)) a) := by
  set k := openStringSteps e f ha
  intro j hj
  induction j with
  | zero =>
    simp only [pow_zero, Equiv.Perm.one_apply, Nat.sub_zero]
    exact (openStringEnd_fix e f ha).symm
  | succ j ih =>
    have ihj := ih (by omega)
    have hsub : k - j = (k - (j + 1)) + 1 := by omega
    rw [hsub, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at ihj
    have hf_eq : ((e * f) ^ j) (openStringEnd e f ha) =
        f (((e * f) ^ (k - (j + 1))) a) := by
      rw [ihj, he _]
    rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hf_eq, hf _]

private theorem openStringSteps_end_eq (e f : Equiv.Perm A) (he : Function.Involutive e)
    (hf : Function.Involutive f) {a : A} (ha : e a = a) :
    openStringSteps e f (openStringEnd_fix e f ha) = openStringSteps e f ha := by
  classical
  set k := openStringSteps e f ha
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by simp [k, openStringSteps])
  rw [Nat.succ_eq_add_one] at hm
  have h1 : e (((e * f) ^ (m + 1)) (openStringEnd e f ha)) =
      ((e * f) ^ (m + 1)) (openStringEnd e f ha) := by
    have hpow := openStringEnd_pow_sub e f he hf ha k (le_refl k)
    rw [Nat.sub_self, pow_zero, Equiv.Perm.one_apply, ha] at hpow
    rw [← hm, hpow, ha]
  have hmin : ∀ j' < m, e (((e * f) ^ (j' + 1)) (openStringEnd e f ha)) ≠
      ((e * f) ^ (j' + 1)) (openStringEnd e f ha) := by
    intro j' hj' heq
    rw [openStringEnd_pow_sub e f he hf ha (j' + 1) (by omega), he _] at heq
    exact openStringSteps_min e f ha (by omega) (by omega) heq.symm
  have hfind : Nat.find (exists_succ_pow_fix e f (openStringEnd_fix e f ha)) = m :=
    (Nat.find_eq_iff _).mpr ⟨h1, hmin⟩
  rw [openStringSteps, hfind, ← hm]

private theorem openStringEnd_involutive (e f : Equiv.Perm A) (he : Function.Involutive e)
    (hf : Function.Involutive f) {a : A} (ha : e a = a) :
    openStringEnd e f (openStringEnd_fix e f ha) = a := by
  rw [openStringEnd, openStringSteps_end_eq e f he hf ha]
  have h := openStringEnd_pow_sub e f he hf ha (openStringSteps e f ha) (le_refl _)
  simpa [ha] using h

private theorem openStringEnd_ne (e f : Equiv.Perm A) (he : Function.Involutive e)
    (hf : Function.Involutive f) (hf_ne : ∀ x, f x ≠ x) {a : A} (ha : e a = a) :
    openStringEnd e f ha ≠ a := by
  intro heq
  set k := openStringSteps e f ha
  have hsub : ∀ j ≤ k, ((e * f) ^ j) a = e (((e * f) ^ (k - j)) a) := by
    intro j hj
    have h := openStringEnd_pow_sub e f he hf ha j hj
    rwa [heq] at h
  rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hrpos : 0 < r := by
      have hkpos : 0 < k := by simp [k, openStringSteps]
      omega
    have h := hsub r (by omega)
    have hkr : k - r = r := by omega
    rw [hkr] at h
    exact openStringSteps_min e f ha hrpos (by omega) h.symm
  · have h := hsub r (by omega)
    have hkr : k - r = r + 1 := by omega
    rw [hkr, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, he _] at h
    exact hf_ne (((e * f) ^ r) a) h.symm

private theorem openStringEnd_of_flip_fix (e f : Equiv.Perm A) {a : A} (ha : e a = a)
    (hfa : e (f a) = f a) :
    openStringSteps e f ha = 1 ∧ openStringEnd e f ha = f a := by
  classical
  have h0 : e (((e * f) ^ (0 + 1)) a) = ((e * f) ^ (0 + 1)) a := by simpa using hfa
  have hfind : Nat.find (exists_succ_pow_fix e f ha) = 0 :=
    (Nat.find_eq_iff _).mpr ⟨h0, fun j hj => by omega⟩
  have hsteps : openStringSteps e f ha = 1 := by rw [openStringSteps, hfind]
  refine ⟨hsteps, ?_⟩
  rw [openStringEnd, hsteps, pow_one, Equiv.Perm.mul_apply, hfa]

private theorem openStringEnd_mem_orbit (e f : Equiv.Perm A) {a : A} (ha : e a = a) :
    (Quotient.mk'' (openStringEnd e f ha) :
      MulAction.orbitRel.Quotient (Subgroup.closure ({e, f} : Set (Equiv.Perm A))) A) =
      Quotient.mk'' a := by
  have hemem : e ∈ Subgroup.closure ({e, f} : Set (Equiv.Perm A)) :=
    Subgroup.subset_closure (by simp)
  have hfmem : f ∈ Subgroup.closure ({e, f} : Set (Equiv.Perm A)) :=
    Subgroup.subset_closure (by simp)
  exact Quotient.sound ⟨⟨_, pow_mem (mul_mem hemem hfmem) _⟩, rfl⟩

private theorem openStringEnd_eq_or_eq_of_mk_eq (e f : Equiv.Perm A)
    (he : Function.Involutive e) (hf : Function.Involutive f) {a b : A}
    (ha : e a = a) (hb : e b = b)
    (horb : (Quotient.mk'' b :
      MulAction.orbitRel.Quotient (Subgroup.closure ({e, f} : Set (Equiv.Perm A))) A) =
      Quotient.mk'' a) :
    b = a ∨ b = openStringEnd e f ha := by
  let S : Set A := {x | ∃ j : ℕ, x = ((e * f) ^ j) a ∨ x = f (((e * f) ^ j) a)}
  have haS : a ∈ S := ⟨0, Or.inl rfl⟩
  have hfS : ∀ x ∈ S, f x ∈ S := by
    rintro x ⟨j, rfl | rfl⟩
    · exact ⟨j, Or.inr rfl⟩
    · exact ⟨j, Or.inl (hf (((e * f) ^ j) a))⟩
  have heS : ∀ x ∈ S, e x ∈ S := by
    rintro x ⟨j, rfl | rfl⟩
    · cases j with
      | zero => exact ⟨0, Or.inl ha⟩
      | succ m =>
        refine ⟨m, Or.inr ?_⟩
        rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, he _]
    · refine ⟨j + 1, Or.inl ?_⟩
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hbS : b ∈ S := by
    obtain ⟨⟨g, hg⟩, hga⟩ := Quotient.exact horb
    change g a = b at hga
    rw [← hga]
    refine Subgroup.closure_induction
      (p := fun k _ => ∀ x ∈ S, k x ∈ S) ?_ ?_ ?_ ?_ hg a haS
    · rintro k (rfl | rfl) x hx
      · exact heS x hx
      · exact hfS x hx
    · exact fun x hx => hx
    · intro g₁ g₂ _ _ ih₁ ih₂ x hx
      exact ih₁ (g₂ x) (ih₂ x hx)
    · rintro g _ ih x hx
      have hiff : ∀ y, g y ∈ S ↔ y ∈ S := by
        intro y
        refine ⟨fun hy => ?_, ih y⟩
        have hord : 0 < orderOf g := orderOf_pos g
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hord)
        rw [Nat.succ_eq_add_one] at hm
        have hpow : (g ^ m) (g y) = y := by
          have h1 : g ^ (m + 1) = 1 := hm ▸ pow_orderOf_eq_one g
          have h2 : (g ^ m * g) y = y := by rw [← pow_succ, h1, Equiv.Perm.one_apply]
          simpa [Equiv.Perm.mul_apply] using h2
        rw [← hpow]
        clear hpow hm hord
        induction m generalizing y with
        | zero => simpa using hy
        | succ m ihm =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact ih _ (ihm y hy)
      exact (hiff (g⁻¹ x)).mp (by simpa using hx)
  set k := openStringSteps e f ha
  have hk_pos : 0 < k := by simp [k, openStringSteps]
  have h2k : ((e * f) ^ (2 * k)) a = a := by
    have hend : ((e * f) ^ k) a = openStringEnd e f ha := rfl
    have hk_end := openStringSteps_end_eq e f he hf ha
    have hend2 : ((e * f) ^ k) (openStringEnd e f ha) =
        openStringEnd e f (openStringEnd_fix e f ha) :=
      congrArg (fun m => ((e * f) ^ m) (openStringEnd e f ha)) hk_end.symm
    rw [two_mul, pow_add, Equiv.Perm.mul_apply, hend, hend2]
    exact openStringEnd_involutive e f he hf ha
  have hpow_mod : ∀ j : ℕ, ((e * f) ^ j) a = ((e * f) ^ (j % (2 * k))) a := by
    intro j
    have hqr : (j / (2 * k)) * (2 * k) + j % (2 * k) = j := by
      rw [mul_comm]
      exact Nat.div_add_mod j (2 * k)
    have hqpow : ∀ t : ℕ, ((e * f) ^ (t * (2 * k))) a = a := by
      intro t
      induction t with
      | zero => simp
      | succ t iht =>
        rw [Nat.succ_mul, add_comm, pow_add, Equiv.Perm.mul_apply, iht, h2k]
    conv_lhs => rw [← hqr, add_comm, pow_add, Equiv.Perm.mul_apply, hqpow (j / (2 * k))]
  have hpow_fix : ∀ j : ℕ, e (((e * f) ^ j) a) = ((e * f) ^ j) a →
      ((e * f) ^ j) a = a ∨ ((e * f) ^ j) a = openStringEnd e f ha := by
    intro j hj
    rw [hpow_mod j] at hj ⊢
    obtain ⟨r, hr_def⟩ : ∃ r, r = j % (2 * k) := ⟨_, rfl⟩
    rw [← hr_def] at hj ⊢
    have hrlt : r < 2 * k := hr_def ▸ Nat.mod_lt j (by omega)
    rcases lt_trichotomy r k with hrk | rfl | hrk
    · rcases Nat.eq_zero_or_pos r with rfl | hr0
      · exact Or.inl rfl
      · exact False.elim (openStringSteps_min e f ha hr0 hrk hj)
    · exact Or.inr rfl
    · have hk_end := openStringSteps_end_eq e f he hf ha
      have hsub0 : 0 < r - k := by omega
      have hsublt : r - k < openStringSteps e f (openStringEnd_fix e f ha) := by omega
      have hr_eq : r = (r - k) + k := by omega
      have hend : ((e * f) ^ k) a = openStringEnd e f ha := rfl
      have hpow_r : ((e * f) ^ r) a = ((e * f) ^ (r - k)) (openStringEnd e f ha) := by
        conv_lhs => rw [hr_eq, pow_add, Equiv.Perm.mul_apply, hend]
      rw [hpow_r] at hj
      exact False.elim (openStringSteps_min e f (openStringEnd_fix e f ha) hsub0 hsublt hj)
  rcases hbS with ⟨j, rfl | rfl⟩
  · exact hpow_fix j hb
  · have hsucc : e (((e * f) ^ (j + 1)) a) = ((e * f) ^ (j + 1)) a := by
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, he _]
      exact hb.symm
    have hsucc_eq : ((e * f) ^ (j + 1)) a = f (((e * f) ^ j) a) := by
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact hb
    rw [← hsucc_eq]
    exact hpow_fix (j + 1) hsucc

end DoubledSpace

section SumConstruction

variable {I : Type*}

@[simp]
private theorem doubleEdgePerm_inl (σ₁ σ₂ : Equiv.Perm I) (x : I) :
    doubleEdgePerm σ₁ σ₂ (Sum.inl x) = Sum.inl (σ₁ x) := rfl

@[simp]
private theorem doubleEdgePerm_inr (σ₁ σ₂ : Equiv.Perm I) (x : I) :
    doubleEdgePerm σ₁ σ₂ (Sum.inr x) = Sum.inr (σ₂ x) := rfl

@[simp]
private theorem doubleFlipPerm_inl (I : Type*) (x : I) :
    doubleFlipPerm I (Sum.inl x) = Sum.inr x := rfl

@[simp]
private theorem doubleFlipPerm_inr (I : Type*) (x : I) :
    doubleFlipPerm I (Sum.inr x) = Sum.inl x := rfl

private theorem doubleEdgePerm_involutive {σ₁ σ₂ : Equiv.Perm I}
    (hσ₁ : Function.Involutive σ₁) (hσ₂ : Function.Involutive σ₂) :
    Function.Involutive (doubleEdgePerm σ₁ σ₂) := by
  rintro (x | x)
  · simp [hσ₁ x]
  · simp [hσ₂ x]

private theorem doubleFlipPerm_involutive (I : Type*) :
    Function.Involutive (doubleFlipPerm I) := by
  rintro (x | x) <;> rfl

private theorem doubleFlipPerm_ne (I : Type*) (a : I ⊕ I) :
    doubleFlipPerm I a ≠ a := by
  rcases a with x | x <;> simp

private noncomputable def doubleOpenStringMatching [Fintype I]
    {σ₁ σ₂ : Equiv.Perm I} (hσ₁ : Function.Involutive σ₁) (hσ₂ : Function.Involutive σ₂) :
    TauCeti.PerfectMatching {a : I ⊕ I // doubleEdgePerm σ₁ σ₂ a = a} := by
  classical
  let e := doubleEdgePerm σ₁ σ₂
  let f := doubleFlipPerm I
  have he := doubleEdgePerm_involutive hσ₁ hσ₂
  have hf := doubleFlipPerm_involutive I
  have hf_ne := doubleFlipPerm_ne I
  let fn : {a : I ⊕ I // e a = a} → {a : I ⊕ I // e a = a} :=
    fun a => ⟨openStringEnd e f a.2, openStringEnd_fix e f a.2⟩
  have hfn_inv : Function.Involutive fn := fun a =>
    Subtype.ext (openStringEnd_involutive e f he hf a.2)
  exact TauCeti.PerfectMatching.mk (hfn_inv.toPerm fn)
    (fun a => by rw [Function.Involutive.coe_toPerm]; exact hfn_inv a)
    (fun a h => openStringEnd_ne e f he hf hf_ne a.2 (congrArg Subtype.val h))

private theorem doubleOpenStringMatching_val [Fintype I]
    {σ₁ σ₂ : Equiv.Perm I} (hσ₁ : Function.Involutive σ₁) (hσ₂ : Function.Involutive σ₂)
    (a : {a : I ⊕ I // doubleEdgePerm σ₁ σ₂ a = a}) :
    ((doubleOpenStringMatching hσ₁ hσ₂).val a).1 =
      openStringEnd (doubleEdgePerm σ₁ σ₂) (doubleFlipPerm I) a.2 := by
  rw [doubleOpenStringMatching, TauCeti.PerfectMatching.val_mk]
  rfl

/-- Canonical fixed-point-free involution (`TauCeti.PerfectMatching`) on
`{x : I // σ₁ x = x} ⊕ {x : I // σ₂ x = x}` pairing the two endpoints of each open path component
of `σ₁ ∪ σ₂` (and pairing `(Sum.inl x, Sum.inr x)` on isolated vertices fixed by both `σ₁` and
`σ₂`). -/
noncomputable def openStringMatching [Fintype I] {σ₁ σ₂ : Equiv.Perm I}
    (hσ₁ : Function.Involutive σ₁) (hσ₂ : Function.Involutive σ₂) :
    TauCeti.PerfectMatching ({x : I // σ₁ x = x} ⊕ {x : I // σ₂ x = x}) :=
  TauCeti.PerfectMatching.congr (fixedSumEquiv σ₁ σ₂) (doubleOpenStringMatching hσ₁ hσ₂)

/-- An isolated vertex `x` fixed by both `σ₁` and `σ₂` pairs `Sum.inl ⟨x, hx₁⟩` with
`Sum.inr ⟨x, hx₂⟩` under `openStringMatching`. -/
theorem openStringMatching_isolated_inl [Fintype I] {σ₁ σ₂ : Equiv.Perm I}
    (hσ₁ : Function.Involutive σ₁) (hσ₂ : Function.Involutive σ₂) {x : I}
    (hx₁ : σ₁ x = x) (hx₂ : σ₂ x = x) :
    (openStringMatching hσ₁ hσ₂).val (Sum.inl ⟨x, hx₁⟩) = Sum.inr ⟨x, hx₂⟩ := by
  classical
  rw [openStringMatching]
  have hinl : Sum.inl ⟨x, hx₁⟩ = fixedSumEquiv σ₁ σ₂
      ⟨Sum.inl x, by simpa using hx₁⟩ := rfl
  rw [hinl, TauCeti.PerfectMatching.congr_val_apply_apply]
  have hfa : doubleEdgePerm σ₁ σ₂ (doubleFlipPerm I (Sum.inl x)) =
      doubleFlipPerm I (Sum.inl x) := by
    simpa using hx₂
  have h1 := (openStringEnd_of_flip_fix (doubleEdgePerm σ₁ σ₂) (doubleFlipPerm I)
    (a := Sum.inl x) (by simpa using hx₁) hfa).2
  have hval : ((doubleOpenStringMatching hσ₁ hσ₂).val
      ⟨Sum.inl x, by simpa using hx₁⟩).1 = Sum.inr x := by
    rw [doubleOpenStringMatching_val]
    simpa using h1
  apply (fixedSumEquiv σ₁ σ₂).symm.injective
  rw [Equiv.symm_apply_apply]
  exact Subtype.ext hval

/-- An isolated vertex `x` fixed by both `σ₁` and `σ₂` pairs `Sum.inr ⟨x, hx₂⟩` with
`Sum.inl ⟨x, hx₁⟩` under `openStringMatching`. -/
theorem openStringMatching_isolated_inr [Fintype I] {σ₁ σ₂ : Equiv.Perm I}
    (hσ₁ : Function.Involutive σ₁) (hσ₂ : Function.Involutive σ₂) {x : I}
    (hx₁ : σ₁ x = x) (hx₂ : σ₂ x = x) :
    (openStringMatching hσ₁ hσ₂).val (Sum.inr ⟨x, hx₂⟩) = Sum.inl ⟨x, hx₁⟩ := by
  rw [← openStringMatching_isolated_inl hσ₁ hσ₂ hx₁ hx₂,
    (openStringMatching hσ₁ hσ₂).apply_apply]

/-- Evaluating `endpointVal` on `Sum.inl`. -/
@[simp]
theorem endpointVal_inl (σ₁ σ₂ : Equiv.Perm I) (x : {x : I // σ₁ x = x}) :
    endpointVal σ₁ σ₂ (Sum.inl x) = x.1 := rfl

/-- Evaluating `endpointVal` on `Sum.inr`. -/
@[simp]
theorem endpointVal_inr (σ₁ σ₂ : Equiv.Perm I) (x : {x : I // σ₂ x = x}) :
    endpointVal σ₁ σ₂ (Sum.inr x) = x.1 := rfl

private def sumProj (I : Type*) : I ⊕ I → I :=
  Sum.elim id id

private theorem mk_sumProj_eq_of_mk_eq (σ₁ σ₂ : Equiv.Perm I) {a b : I ⊕ I}
    (h : (Quotient.mk'' b : MulAction.orbitRel.Quotient
      (Subgroup.closure ({doubleEdgePerm σ₁ σ₂, doubleFlipPerm I} :
        Set (Equiv.Perm (I ⊕ I)))) (I ⊕ I)) = Quotient.mk'' a) :
    (Quotient.mk'' (sumProj I b) : MulAction.orbitRel.Quotient (pairClosure σ₁ σ₂) I) =
      Quotient.mk'' (sumProj I a) := by
  obtain ⟨⟨g, hg⟩, hga⟩ := Quotient.exact h
  change g a = b at hga
  subst hga
  refine Subgroup.closure_induction
    (p := fun k _ => ∀ x : I ⊕ I, (Quotient.mk'' (sumProj I (k x)) :
      MulAction.orbitRel.Quotient (pairClosure σ₁ σ₂) I) = Quotient.mk'' (sumProj I x))
    ?_ ?_ ?_ ?_ hg a
  · rintro k (rfl | rfl) (x | x)
    · exact mk_mem_orbit_left σ₁ σ₂ x
    · exact mk_mem_orbit_right σ₁ σ₂ x
    · rfl
    · rfl
  · exact fun _ => rfl
  · intro g₁ g₂ _ _ ih₁ ih₂ x
    rw [Equiv.Perm.mul_apply, ih₁ (g₂ x), ih₂ x]
  · rintro g _ ih x
    have hback := ih (g⁻¹ x)
    simpa using hback.symm

private theorem mk_eq_of_mk_sumProj_eq (σ₁ σ₂ : Equiv.Perm I) {a b : I ⊕ I}
    (h : (Quotient.mk'' (sumProj I b) : MulAction.orbitRel.Quotient (pairClosure σ₁ σ₂) I) =
      Quotient.mk'' (sumProj I a)) :
    (Quotient.mk'' b : MulAction.orbitRel.Quotient
      (Subgroup.closure ({doubleEdgePerm σ₁ σ₂, doubleFlipPerm I} :
        Set (Equiv.Perm (I ⊕ I)))) (I ⊕ I)) = Quotient.mk'' a := by
  let H := Subgroup.closure
    ({doubleEdgePerm σ₁ σ₂, doubleFlipPerm I} : Set (Equiv.Perm (I ⊕ I)))
  have hemem : doubleEdgePerm σ₁ σ₂ ∈ H := Subgroup.subset_closure (by simp)
  have hfmem : doubleFlipPerm I ∈ H := Subgroup.subset_closure (by simp)
  have hflip_orb : ∀ z : I,
      (Quotient.mk'' (Sum.inr z : I ⊕ I) : MulAction.orbitRel.Quotient H (I ⊕ I)) =
        Quotient.mk'' (Sum.inl z) := fun z =>
    Quotient.sound ⟨⟨doubleFlipPerm I, hfmem⟩, rfl⟩
  have hlift : ∀ {x y : I},
      (Quotient.mk'' y : MulAction.orbitRel.Quotient (pairClosure σ₁ σ₂) I) = Quotient.mk'' x →
      (Quotient.mk'' (Sum.inl y : I ⊕ I) : MulAction.orbitRel.Quotient H (I ⊕ I)) =
        Quotient.mk'' (Sum.inl x) := by
    intro x y hxy
    obtain ⟨⟨g, hg⟩, hgx⟩ := Quotient.exact hxy
    change g x = y at hgx
    subst hgx
    refine Subgroup.closure_induction
      (p := fun k _ => ∀ z : I,
        (Quotient.mk'' (Sum.inl (k z) : I ⊕ I) : MulAction.orbitRel.Quotient H (I ⊕ I)) =
          Quotient.mk'' (Sum.inl z))
      ?_ ?_ ?_ ?_ hg x
    · rintro k (hk | hk) z
      · rw [hk]
        exact Quotient.sound ⟨⟨doubleEdgePerm σ₁ σ₂, hemem⟩, rfl⟩
      · rw [hk]
        have h1 : (Quotient.mk'' (Sum.inr z : I ⊕ I) : MulAction.orbitRel.Quotient H (I ⊕ I)) =
            Quotient.mk'' (Sum.inl z) := hflip_orb z
        have h2 : (Quotient.mk'' (Sum.inr (σ₂ z) : I ⊕ I) :
            MulAction.orbitRel.Quotient H (I ⊕ I)) = Quotient.mk'' (Sum.inr z) :=
          Quotient.sound ⟨⟨doubleEdgePerm σ₁ σ₂, hemem⟩, rfl⟩
        have h3 : (Quotient.mk'' (Sum.inl (σ₂ z) : I ⊕ I) :
            MulAction.orbitRel.Quotient H (I ⊕ I)) = Quotient.mk'' (Sum.inr (σ₂ z)) :=
          (hflip_orb (σ₂ z)).symm
        exact h3.trans (h2.trans h1)
    · exact fun _ => rfl
    · intro g₁ g₂ _ _ ih₁ ih₂ z
      rw [Equiv.Perm.mul_apply]
      exact (ih₁ (g₂ z)).trans (ih₂ z)
    · rintro g _ ih z
      have hrev : (Quotient.mk'' (Sum.inl z : I ⊕ I) : MulAction.orbitRel.Quotient H (I ⊕ I)) =
          Quotient.mk'' (Sum.inl (g⁻¹ z)) := by
        simpa using ih (g⁻¹ z)
      exact hrev.symm
  have ha_inl : (Quotient.mk'' a : MulAction.orbitRel.Quotient H (I ⊕ I)) =
      Quotient.mk'' (Sum.inl (sumProj I a)) := by
    rcases a with x | x
    · rfl
    · exact hflip_orb x
  have hb_inl : (Quotient.mk'' b : MulAction.orbitRel.Quotient H (I ⊕ I)) =
      Quotient.mk'' (Sum.inl (sumProj I b)) := by
    rcases b with y | y
    · rfl
    · exact hflip_orb y
  exact hb_inl.trans ((hlift h).trans ha_inl.symm)

/-- Both endpoints of an open string in `openStringMatching` lie in the same orbit of
`pairClosure σ₁ σ₂` on `I`. -/
theorem openStringMatching_same_orbit [Fintype I] {σ₁ σ₂ : Equiv.Perm I}
    (hσ₁ : Function.Involutive σ₁) (hσ₂ : Function.Involutive σ₂)
    (v : {x : I // σ₁ x = x} ⊕ {x : I // σ₂ x = x}) :
    (Quotient.mk'' (endpointVal σ₁ σ₂ ((openStringMatching hσ₁ hσ₂).val v)) :
      MulAction.orbitRel.Quotient (pairClosure σ₁ σ₂) I) =
      Quotient.mk'' (endpointVal σ₁ σ₂ v) := by
  classical
  let a := (fixedSumEquiv σ₁ σ₂).symm v
  have ha_proj : sumProj I a.1 = endpointVal σ₁ σ₂ v := by
    rcases v with ⟨x, hx⟩ | ⟨x, hx⟩ <;> rfl
  have hva_proj : sumProj I ((doubleOpenStringMatching hσ₁ hσ₂).val a).1 =
      endpointVal σ₁ σ₂ ((openStringMatching hσ₁ hσ₂).val v) := by
    have hv_eq : (openStringMatching hσ₁ hσ₂).val v =
        fixedSumEquiv σ₁ σ₂ ((doubleOpenStringMatching hσ₁ hσ₂).val a) := by
      rw [openStringMatching, TauCeti.PerfectMatching.congr_val_apply]
    rw [hv_eq]
    rcases ((doubleOpenStringMatching hσ₁ hσ₂).val a) with ⟨y | y, hy⟩ <;> rfl
  have horb : (Quotient.mk'' ((doubleOpenStringMatching hσ₁ hσ₂).val a).1 :
      MulAction.orbitRel.Quotient (Subgroup.closure
        ({doubleEdgePerm σ₁ σ₂, doubleFlipPerm I} : Set (Equiv.Perm (I ⊕ I)))) (I ⊕ I)) =
      Quotient.mk'' a.1 := by
    rw [doubleOpenStringMatching_val]
    exact openStringEnd_mem_orbit (doubleEdgePerm σ₁ σ₂) (doubleFlipPerm I) a.2
  have hmk := mk_sumProj_eq_of_mk_eq σ₁ σ₂ horb
  rwa [ha_proj, hva_proj] at hmk

private theorem openStringMatching_eq_or_eq_of_mk_eq [Fintype I]
    {σ₁ σ₂ : Equiv.Perm I} (hσ₁ : Function.Involutive σ₁) (hσ₂ : Function.Involutive σ₂)
    {v₁ v₂ : {x : I // σ₁ x = x} ⊕ {x : I // σ₂ x = x}}
    (h : (Quotient.mk'' (endpointVal σ₁ σ₂ v₂) :
      MulAction.orbitRel.Quotient (pairClosure σ₁ σ₂) I) =
      Quotient.mk'' (endpointVal σ₁ σ₂ v₁)) :
    v₂ = v₁ ∨ v₂ = (openStringMatching hσ₁ hσ₂).val v₁ := by
  classical
  let a₁ := (fixedSumEquiv σ₁ σ₂).symm v₁
  let a₂ := (fixedSumEquiv σ₁ σ₂).symm v₂
  have hp₁ : sumProj I a₁.1 = endpointVal σ₁ σ₂ v₁ := by
    rcases v₁ with ⟨x, _⟩ | ⟨x, _⟩ <;> rfl
  have hp₂ : sumProj I a₂.1 = endpointVal σ₁ σ₂ v₂ := by
    rcases v₂ with ⟨x, _⟩ | ⟨x, _⟩ <;> rfl
  have horb : (Quotient.mk'' a₂.1 : MulAction.orbitRel.Quotient (Subgroup.closure
      ({doubleEdgePerm σ₁ σ₂, doubleFlipPerm I} : Set (Equiv.Perm (I ⊕ I)))) (I ⊕ I)) =
      Quotient.mk'' a₁.1 := by
    apply mk_eq_of_mk_sumProj_eq σ₁ σ₂
    rwa [hp₁, hp₂]
  have hres := openStringEnd_eq_or_eq_of_mk_eq (doubleEdgePerm σ₁ σ₂) (doubleFlipPerm I)
    (doubleEdgePerm_involutive hσ₁ hσ₂) (doubleFlipPerm_involutive I) a₁.2 a₂.2 horb
  rcases hres with h1 | h2
  · left
    apply (fixedSumEquiv σ₁ σ₂).symm.injective
    exact Subtype.ext h1
  · right
    have hsub : a₂ = (doubleOpenStringMatching hσ₁ hσ₂).val a₁ := by
      apply Subtype.ext
      rw [doubleOpenStringMatching_val]
      exact h2
    have hv : v₂ = (openStringMatching hσ₁ hσ₂).val v₁ := by
      rw [openStringMatching, TauCeti.PerfectMatching.congr_val_apply]
      have := congrArg (fixedSumEquiv σ₁ σ₂) hsub
      simpa [a₁, a₂] using this
    exact hv

/-- Canonical bijection between open-string unordered pairs (cycles of `openStringMatching`) and
non-loop orbits of `pairClosure σ₁ σ₂` on `I`. -/
noncomputable def openStringOrbitEquiv [Fintype I] {σ₁ σ₂ : Equiv.Perm I}
    (hσ₁ : Function.Involutive σ₁) (hσ₂ : Function.Involutive σ₂) :
    Quotient (Equiv.Perm.SameCycle.setoid (openStringMatching hσ₁ hσ₂).val) ≃
      {q : MulAction.orbitRel.Quotient (pairClosure σ₁ σ₂) I // ¬ IsClosedLoop σ₁ σ₂ q} := by
  classical
  let M := openStringMatching hσ₁ hσ₂
  have hnotloop : ∀ v : {x : I // σ₁ x = x} ⊕ {x : I // σ₂ x = x},
      ¬ IsClosedLoop σ₁ σ₂ (Quotient.mk'' (endpointVal σ₁ σ₂ v)) := by
    intro v hloop
    rcases v with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact (hloop x rfl).1 hx
    · exact (hloop x rfl).2 hx
  let toFun : Quotient (Equiv.Perm.SameCycle.setoid M.val) →
      {q : MulAction.orbitRel.Quotient (pairClosure σ₁ σ₂) I // ¬ IsClosedLoop σ₁ σ₂ q} :=
    fun c => Quotient.liftOn c
      (fun v => ⟨Quotient.mk'' (endpointVal σ₁ σ₂ v), hnotloop v⟩)
      (fun v₁ v₂ hsc => by
        rcases (involutive_sameCycle_iff M.val M.apply_apply v₁ v₂).mp hsc with rfl | rfl
        · rfl
        · exact Subtype.ext (openStringMatching_same_orbit hσ₁ hσ₂ v₁).symm)
  have hsurj : Function.Surjective toFun := by
    rintro ⟨q, hq⟩
    rw [isClosedLoop_iff] at hq
    push Not at hq
    obtain ⟨x, rfl, hfix⟩ := hq
    by_cases hx1 : σ₁ x = x
    · exact ⟨Quotient.mk'' (Sum.inl ⟨x, hx1⟩), rfl⟩
    · exact ⟨Quotient.mk'' (Sum.inr ⟨x, hfix hx1⟩), rfl⟩
  have hinj : Function.Injective toFun := by
    intro c₁ c₂ h
    induction c₁ using Quotient.ind with | _ v₁
    induction c₂ using Quotient.ind with | _ v₂
    have hmk : (Quotient.mk'' (endpointVal σ₁ σ₂ v₂) :
        MulAction.orbitRel.Quotient (pairClosure σ₁ σ₂) I) =
        Quotient.mk'' (endpointVal σ₁ σ₂ v₁) :=
      (Subtype.ext_iff.mp h).symm
    rcases openStringMatching_eq_or_eq_of_mk_eq hσ₁ hσ₂ hmk with rfl | rfl
    · rfl
    · exact Quotient.sound ((involutive_sameCycle_iff M.val M.apply_apply v₁ (M.val v₁)).mpr
        (Or.inr rfl))
  exact Equiv.ofBijective toFun ⟨hinj, hsurj⟩

/-- Applying `openStringOrbitEquiv` to a cycle class `⟦v⟧` gives
`Quotient.mk'' (endpointVal σ₁ σ₂ v)`. -/
@[simp]
theorem openStringOrbitEquiv_mk [Fintype I] {σ₁ σ₂ : Equiv.Perm I}
    (hσ₁ : Function.Involutive σ₁) (hσ₂ : Function.Involutive σ₂)
    (v : {x : I // σ₁ x = x} ⊕ {x : I // σ₂ x = x}) :
    (openStringOrbitEquiv hσ₁ hσ₂ (Quotient.mk'' v)).1 =
      Quotient.mk'' (endpointVal σ₁ σ₂ v) := by
  rw [openStringOrbitEquiv]
  rfl

/-- For any open-string endpoint `v`, the endpoints mapping to the same orbit as `v` form the
two-element set `{v, (openStringMatching hσ₁ hσ₂).val v}`. -/
theorem filter_endpointVal_eq_pair [Fintype I] [DecidableEq I] {σ₁ σ₂ : Equiv.Perm I}
    (hσ₁ : Function.Involutive σ₁) (hσ₂ : Function.Involutive σ₂)
    (v : {x : I // σ₁ x = x} ⊕ {x : I // σ₂ x = x}) :
    @Finset.filter ({x : I // σ₁ x = x} ⊕ {x : I // σ₂ x = x})
      (fun u => (Quotient.mk'' (endpointVal σ₁ σ₂ u) :
        MulAction.orbitRel.Quotient (pairClosure σ₁ σ₂) I) =
        Quotient.mk'' (endpointVal σ₁ σ₂ v))
      (by classical infer_instance) Finset.univ =
      {v, (openStringMatching hσ₁ hσ₂).val v} := by
  classical
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · exact openStringMatching_eq_or_eq_of_mk_eq hσ₁ hσ₂
  · rintro (rfl | rfl)
    · rfl
    · exact openStringMatching_same_orbit hσ₁ hσ₂ v

end SumConstruction

end OpenStringMatching

end Papers.arxiv_2504_05850

end
