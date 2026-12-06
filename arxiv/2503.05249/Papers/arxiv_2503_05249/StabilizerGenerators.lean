module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: En-Jui Chang, "Quantum dual extended
   Hamming code immune to collective coherent errors", arXiv:2503.05249 (v1),
   https://arxiv.org/abs/2503.05249v1, DOI: https://doi.org/10.1103/qzd2-b2mx. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05249.StabilizerBasic

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

/-!
# Stabilizer Code Construction from Independent Commuting Generators

Symplectic binary representation `pauliSympVec`, commuting generator products `pauliGenProd`,
and `PauliStabilizerCode.ofGenerators` constructing stabilizer codes from `m` pairwise
commuting involutive generators with `ZMod 2`-linearly independent symplectic vectors,
establishing exact stabilizer order `2 ^ m`, codespace dimension `2 ^ (n - m)`, and span
characterization of `phaseStabilizer`.

## Source correspondence

- `arxiv.tex`, Section II (`Preliminary`, lines 239-240)
  (formalized for `arXiv:2503.05249v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_05249

open Finset QuantumInformation

/-! ### Symplectic Vectors and Independent Commuting Generator Construction -/

section GeneratorConstruction

/-- Binary `(X, Z)` symplectic vector of an element of `pauliQubitGroup n`. -/
@[nolint defsWithUnderscore]
noncomputable def pauliSympVec {n : ℕ} (u : pauliQubitGroup n) :
    (Fin n → ZMod 2) × (Fin n → ZMod 2) :=
  let p := (equivPauliQubitGroup n).symm u
  (fun q ↦ if p.2.1 q then 1 else 0, fun q ↦ if p.2.2 q then 1 else 0)

@[simp]
theorem pauliSympVec_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliSympVec ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ =
      (fun q ↦ if x q then (1 : ZMod 2) else 0,
       fun q ↦ if z q then (1 : ZMod 2) else 0) := by
  simp [pauliSympVec]

@[simp]
theorem pauliSympVec_one {n : ℕ} : pauliSympVec (1 : pauliQubitGroup n) = 0 := by
  have h1 : (1 : pauliQubitGroup n) =
      ⟨pauliNUnitary 0 (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup 0 _ _⟩ :=
    Subtype.ext pauliNUnitary_zero_false_false.symm
  rw [h1, pauliSympVec_pauliNUnitary]
  ext <;> simp

@[simp]
theorem pauliSympVec_mul {n : ℕ} (u v : pauliQubitGroup n) :
    pauliSympVec (u * v) = pauliSympVec u + pauliSympVec v := by
  obtain ⟨k₁, x₁, z₁, hu⟩ := mem_pauliQubitGroup_iff.mp u.2
  obtain ⟨k₂, x₂, z₂, hv⟩ := mem_pauliQubitGroup_iff.mp v.2
  have hu' : u = ⟨pauliNUnitary k₁ x₁ z₁, pauliNUnitary_mem_pauliQubitGroup k₁ x₁ z₁⟩ :=
    Subtype.ext hu
  have hv' : v = ⟨pauliNUnitary k₂ x₂ z₂, pauliNUnitary_mem_pauliQubitGroup k₂ x₂ z₂⟩ :=
    Subtype.ext hv
  rw [hu', hv']
  have huv : (⟨pauliNUnitary k₁ x₁ z₁, pauliNUnitary_mem_pauliQubitGroup k₁ x₁ z₁⟩ *
        ⟨pauliNUnitary k₂ x₂ z₂, pauliNUnitary_mem_pauliQubitGroup k₂ x₂ z₂⟩ :
        pauliQubitGroup n) =
      ⟨pauliNUnitary (k₁ + k₂ + ∑ i, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)),
        pauliNUnitary_mem_pauliQubitGroup _ _ _⟩ := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, pauliNUnitary_mul]
  rw [huv, pauliSympVec_pauliNUnitary, pauliSympVec_pauliNUnitary, pauliSympVec_pauliNUnitary]
  ext q <;>
    · dsimp
      first
      | (generalize x₁ q = a; generalize x₂ q = b; revert a b; decide)
      | (generalize z₁ q = a; generalize z₂ q = b; revert a b; decide)

@[simp]
theorem pauliSympVec_inv {n : ℕ} (u : pauliQubitGroup n) : pauliSympVec u⁻¹ = pauliSympVec u := by
  have h := congrArg pauliSympVec (mul_inv_cancel u)
  rw [pauliSympVec_mul, pauliSympVec_one] at h
  have h2 : ∀ a b : (Fin n → ZMod 2) × (Fin n → ZMod 2), a + b = 0 → b = a := by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hab
    ext q
    · have hq := congrFun (congrArg Prod.fst hab) q
      dsimp at hq ⊢; generalize a₁ q = x at hq ⊢; generalize b₁ q = y at hq ⊢
      revert x y hq; decide
    · have hq := congrFun (congrArg Prod.snd hab) q
      dsimp at hq ⊢; generalize a₂ q = x at hq ⊢; generalize b₂ q = y at hq ⊢
      revert x y hq; decide
  exact h2 _ _ h

/-- An element of `pauliQubitGroup n` lies in `scalarPhaseSubgroup n` iff its symplectic vector
vanishes. -/
theorem pauliSympVec_eq_zero_iff {n : ℕ} (u : pauliQubitGroup n) :
    pauliSympVec u = 0 ↔ u ∈ PauliStabilizerCode.scalarPhaseSubgroup n := by
  obtain ⟨k, x, z, hu⟩ := mem_pauliQubitGroup_iff.mp u.2
  have hu' : u = ⟨pauliNUnitary k x z, pauliNUnitary_mem_pauliQubitGroup k x z⟩ := Subtype.ext hu
  rw [hu', PauliStabilizerCode.mem_scalarPhaseSubgroup_iff, pauliSympVec_pauliNUnitary]
  constructor
  · intro h
    have hx : x = fun _ ↦ false := funext fun q ↦ by
      have hq := congrFun (congrArg Prod.fst h) q
      dsimp at hq
      cases hxq : x q
      · rfl
      · simp [hxq] at hq
    have hz : z = fun _ ↦ false := funext fun q ↦ by
      have hq := congrFun (congrArg Prod.snd h) q
      dsimp at hq
      cases hzq : z q
      · rfl
      · simp [hzq] at hq
    exact ⟨k, by dsimp; rw [hx, hz]⟩
  · rintro ⟨k', hk'⟩
    have hp := pauliNUnitary_injective (a₁ := (k, x, z))
      (a₂ := (k', fun _ ↦ false, fun _ ↦ false)) hk'
    have hx : x = fun _ ↦ false := congrArg (Prod.fst ∘ Prod.snd) hp
    have hz : z = fun _ ↦ false := congrArg (Prod.snd ∘ Prod.snd) hp
    rw [hx, hz]; ext <;> simp

/-- Ordered product of a commuting family of involutive Pauli generators masked by `f`. -/
@[nolint defsWithUnderscore]
noncomputable def pauliGenProd {n m : ℕ} (g : Fin m → pauliQubitGroup n)
    (f : Fin m → ZMod 2) : pauliQubitGroup n :=
  (List.finRange m).foldr (fun i acc ↦ if f i = 1 then g i * acc else acc) 1

private lemma pauliSympVec_foldr {n m : ℕ} (g : Fin m → pauliQubitGroup n)
    (f : Fin m → ZMod 2) (l : List (Fin m)) :
    pauliSympVec (l.foldr (fun i acc ↦ if f i = 1 then g i * acc else acc) 1) =
      (l.map fun i ↦ f i • pauliSympVec (g i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    have hfi : f i = 0 ∨ f i = 1 := by generalize f i = a; revert a; decide
    rcases hfi with h0 | h1
    · simp [h0, ih]
    · simp [h1, ih]

/-- Symplectic vector of `pauliGenProd g f` is the `ZMod 2`-linear combination `∑ i, f i • v_i`. -/
@[simp]
theorem pauliSympVec_pauliGenProd {n m : ℕ} (g : Fin m → pauliQubitGroup n)
    (f : Fin m → ZMod 2) :
    pauliSympVec (pauliGenProd g f) = ∑ i : Fin m, f i • pauliSympVec (g i) := by
  rw [pauliGenProd, pauliSympVec_foldr, ← List.sum_toFinset _ (List.nodup_finRange m)]
  congr 1
  ext i
  simp

private lemma commute_foldr_acc {G : Type*} [Group G] {m : ℕ} (g : Fin m → G)
    (hcomm : ∀ i j, Commute (g i) (g j)) (f : Fin m → ZMod 2) (l : List (Fin m))
    (acc : G) (hacc : ∀ j, Commute (g j) acc) (j : Fin m) :
    Commute (g j) (l.foldr (fun i a ↦ if f i = 1 then g i * a else a) acc) := by
  induction l with
  | nil => exact hacc j
  | cons i l ih =>
    dsimp [List.foldr_cons]
    split_ifs
    · exact (hcomm j i).mul_right ih
    · exact ih

private lemma mul_foldr_eq {G : Type*} [Group G] {m : ℕ} (g : Fin m → G)
    (hsq : ∀ i, g i * g i = 1) (hcomm : ∀ i j, Commute (g i) (g j))
    (f : Fin m → ZMod 2) (j : Fin m) :
    ∀ l : List (Fin m), l.Nodup → j ∈ l →
      g j * l.foldr (fun i acc ↦ if f i = 1 then g i * acc else acc) 1 =
        l.foldr (fun i acc ↦
          if (f + (Pi.single j 1 : Fin m → ZMod 2)) i = 1 then g i * acc else acc) 1
  | [], _, hj => by simp at hj
  | i :: l, hnd, hj => by
    rw [List.nodup_cons] at hnd
    by_cases hij : i = j
    · subst hij
      have hrest : ∀ k ∈ l, (f + (Pi.single i 1 : Fin m → ZMod 2)) k = f k := fun k hk ↦ by
        have hki : k ≠ i := fun h ↦ hnd.1 (h ▸ hk)
        simp [hki]
      have hfold :
          l.foldr (fun a acc ↦
            if (f + (Pi.single i 1 : Fin m → ZMod 2)) a = 1 then g a * acc else acc) 1 =
          l.foldr (fun a acc ↦ if f a = 1 then g a * acc else acc) 1 := by
        clear hj hnd
        induction l with
        | nil => rfl
        | cons a t ih =>
          have ha : (f + (Pi.single i 1 : Fin m → ZMod 2)) a = f a := hrest a (by simp)
          simp only [List.foldr_cons, ha, ih (fun k hk ↦ hrest k (by simp [hk]))]
      simp only [List.foldr_cons, hfold]
      have hf : f i = 0 ∨ f i = 1 := by generalize f i = a; revert a; decide
      rcases hf with h0 | h1
      · have hsum : (f + (Pi.single i 1 : Fin m → ZMod 2)) i = 1 := by simp [h0]
        simp [h0, hsum]
      · have hsum : (f + (Pi.single i 1 : Fin m → ZMod 2)) i = 0 := by
          simp only [Pi.add_apply, Pi.single_eq_same, h1]
          decide
        simp only [h1, ↓reduceIte, hsum]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)), ← mul_assoc, hsq i, one_mul]
    · have hj_l : j ∈ l := (List.mem_cons.mp hj).resolve_left (Ne.symm hij)
      have hfi : (f + (Pi.single j 1 : Fin m → ZMod 2)) i = f i := by simp [hij]
      simp only [List.foldr_cons, hfi]
      split_ifs
      · rw [← mul_assoc, (hcomm j i).eq, mul_assoc,
          mul_foldr_eq g hsq hcomm f j l hnd.2 hj_l]
      · exact mul_foldr_eq g hsq hcomm f j l hnd.2 hj_l

private lemma pauliGenProd_zero {n m : ℕ} (g : Fin m → pauliQubitGroup n) :
    pauliGenProd g 0 = 1 := by
  have h : ∀ l : List (Fin m),
      l.foldr (fun i acc ↦ if (0 : Fin m → ZMod 2) i = 1 then g i * acc else acc) 1 = 1 := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      dsimp [List.foldr_cons]
      exact ih
  exact h (List.finRange m)

private lemma mul_pauliGenProd {n m : ℕ} (g : Fin m → pauliQubitGroup n)
    (hsq : ∀ i, g i * g i = 1) (hcomm : ∀ i j, Commute (g i) (g j))
    (j : Fin m) (f : Fin m → ZMod 2) :
    g j * pauliGenProd g f = pauliGenProd g (f + Pi.single j (1 : ZMod 2)) :=
  mul_foldr_eq g hsq hcomm f j (List.finRange m) (List.nodup_finRange m)
    (List.mem_finRange j)

private lemma mem_closure_pauliGenProd {n m : ℕ} (g : Fin m → pauliQubitGroup n)
    (f : Fin m → ZMod 2) : pauliGenProd g f ∈ Subgroup.closure (Set.range g) := by
  have h : ∀ l : List (Fin m),
      l.foldr (fun i acc ↦ if f i = 1 then g i * acc else acc) 1 ∈
        Subgroup.closure (Set.range g) := by
    intro l
    induction l with
    | nil => exact (Subgroup.closure _).one_mem
    | cons i l ih =>
      dsimp [List.foldr_cons]
      split_ifs
      · exact (Subgroup.closure _).mul_mem (Subgroup.subset_closure ⟨i, rfl⟩) ih
      · exact ih
  exact h (List.finRange m)

private lemma eq_pauliGenProd_of_mem_closure {n m : ℕ} (g : Fin m → pauliQubitGroup n)
    (hsq : ∀ i, g i * g i = 1) (hcomm : ∀ i j, Commute (g i) (g j))
    {u : pauliQubitGroup n} (hu : u ∈ Subgroup.closure (Set.range g)) :
    ∃ f : Fin m → ZMod 2, u = pauliGenProd g f := by
  refine Subgroup.closure_induction (fun x hx ↦ ?_) ⟨0, (pauliGenProd_zero g).symm⟩
    (fun x y _ _ ⟨fx, hfx⟩ ⟨fy, hfy⟩ ↦ ?_) (fun x _ ⟨fx, hfx⟩ ↦ ?_) hu
  · rcases hx with ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    have h0 := mul_pauliGenProd g hsq hcomm i 0
    rw [pauliGenProd_zero, mul_one, zero_add] at h0
    exact h0
  · have hm : ∀ (l : List (Fin m)) (fy : Fin m → ZMod 2),
        ∃ f : Fin m → ZMod 2,
          l.foldr (fun i acc ↦ if fx i = 1 then g i * acc else acc) 1 * pauliGenProd g fy =
            pauliGenProd g f := by
      intro l fy
      induction l generalizing fy with
      | nil => exact ⟨fy, by simp⟩
      | cons i l ih =>
        dsimp [List.foldr_cons]
        split_ifs
        · obtain ⟨f', hf'⟩ := ih fy
          refine ⟨f' + Pi.single i 1, ?_⟩
          rw [mul_assoc, hf', mul_pauliGenProd g hsq hcomm i f']
        · exact ih fy
    subst hfx; subst hfy
    exact hm (List.finRange m) fy
  · have hinv : ∀ (l : List (Fin m)),
        (l.foldr (fun i a ↦ if fx i = 1 then g i * a else a) 1) *
          (l.foldr (fun i a ↦ if fx i = 1 then g i * a else a) 1) = 1 := by
      intro l
      induction l with
      | nil => simp
      | cons i l ih =>
        dsimp [List.foldr_cons]
        split_ifs
        · have hci : Commute (g i)
              (l.foldr (fun j a ↦ if fx j = 1 then g j * a else a) 1) :=
            commute_foldr_acc g hcomm fx l 1 (fun _ ↦ Commute.one_right _) i
          calc (g i * l.foldr _ 1) * (g i * l.foldr _ 1)
              = (g i * g i) * (l.foldr _ 1 * l.foldr _ 1) := by
                  rw [mul_assoc, ← mul_assoc (l.foldr _ 1) (g i), ← hci.eq,
                    mul_assoc (g i), ← mul_assoc (g i)]
            _ = 1 := by rw [hsq i, one_mul, ih]
        · exact ih
    have hsq_u : pauliGenProd g fx * pauliGenProd g fx = 1 := hinv (List.finRange m)
    exact ⟨fx, by rw [hfx]; exact (eq_inv_of_mul_eq_one_left hsq_u).symm⟩

/-- Construct a `PauliStabilizerCode n` from `m` pairwise commuting involutive generators
whose binary symplectic vectors are `ZMod 2`-linearly independent. -/
@[nolint defsWithUnderscore]
noncomputable def PauliStabilizerCode.ofGenerators {n m : ℕ}
    (g : Fin m → pauliQubitGroup n)
    (hsq : ∀ i, g i * g i = 1)
    (hcomm : ∀ i j, Commute (g i) (g j))
    (hind : ∀ f : Fin m → ZMod 2, (∑ i : Fin m, f i • pauliSympVec (g i)) = 0 → f = 0) :
    PauliStabilizerCode n where
  stabilizer := Subgroup.closure (Set.range g)
  negOne_notMem hmem := by
    obtain ⟨f, hf⟩ := eq_pauliGenProd_of_mem_closure g hsq hcomm hmem
    have hv : pauliSympVec (pauliGenProd g f) = 0 := by
      rw [← hf]
      exact (pauliSympVec_eq_zero_iff _).mpr
        ((PauliStabilizerCode.mem_scalarPhaseSubgroup_iff n _).mpr ⟨2, pauliNegOne_def n⟩)
    rw [pauliSympVec_pauliGenProd] at hv
    have hf0 := hind f hv
    rw [hf0, pauliGenProd_zero] at hf
    have hmat := congrArg (fun u : pauliQubitGroup n ↦
      ((u : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) hf
    rw [coe_pauliNegOne, Subgroup.coe_one, Matrix.UnitaryGroup.one_val] at hmat
    have h00 := congrFun (congrFun hmat (fun _ ↦ false)) (fun _ ↦ false)
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    exact (by norm_num : (-1 : ℂ) ≠ 1) h00

/-- The stabilizer subgroup of `PauliStabilizerCode.ofGenerators g ...` is
`Subgroup.closure (Set.range g)`. -/
@[simp]
theorem ofGenerators_stabilizer {n m : ℕ} (g : Fin m → pauliQubitGroup n)
    (hsq : ∀ i, g i * g i = 1) (hcomm : ∀ i j, Commute (g i) (g j))
    (hind : ∀ f : Fin m → ZMod 2, (∑ i : Fin m, f i • pauliSympVec (g i)) = 0 → f = 0) :
    (PauliStabilizerCode.ofGenerators g hsq hcomm hind).stabilizer =
      Subgroup.closure (Set.range g) := by rfl

/-- Membership in `normalizer` for `ofGenerators` reduces to commuting with each generator. -/
theorem mem_normalizer_ofGenerators_iff {n m : ℕ} (g : Fin m → pauliQubitGroup n)
    (hsq : ∀ i, g i * g i = 1) (hcomm : ∀ i j, Commute (g i) (g j))
    (hind : ∀ f : Fin m → ZMod 2, (∑ i : Fin m, f i • pauliSympVec (g i)) = 0 → f = 0)
    (u : pauliQubitGroup n) :
    u ∈ (PauliStabilizerCode.ofGenerators g hsq hcomm hind).normalizer ↔
      ∀ i : Fin m, Commute (g i) u := by
  rw [PauliStabilizerCode.mem_normalizer_iff, ofGenerators_stabilizer]
  refine ⟨fun h i ↦ h (g i) (Subgroup.subset_closure ⟨i, rfl⟩), fun h s hs ↦ ?_⟩
  exact Subgroup.closure_induction (fun _ ⟨i, hi⟩ ↦ (hi ▸ h i).eq) (by simp)
    (fun a b _ _ ha hb ↦ by rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc])
    (fun a _ ha ↦ (Commute.inv_left ha).eq) hs

/-- Membership in `phaseStabilizer` for `ofGenerators` is equivalent to `pauliSympVec` lying
in the `ZMod 2`-span of the generator symplectic vectors. -/
theorem mem_phaseStabilizer_ofGenerators_iff {n m : ℕ}
    (g : Fin m → pauliQubitGroup n) (hsq : ∀ i, g i * g i = 1)
    (hcomm : ∀ i j, Commute (g i) (g j))
    (hind : ∀ f : Fin m → ZMod 2, (∑ i : Fin m, f i • pauliSympVec (g i)) = 0 → f = 0)
    (u : pauliQubitGroup n) :
    u ∈ (PauliStabilizerCode.ofGenerators g hsq hcomm hind).phaseStabilizer ↔
      ∃ f : Fin m → ZMod 2, pauliSympVec u = ∑ i : Fin m, f i • pauliSympVec (g i) := by
  let C := PauliStabilizerCode.ofGenerators g hsq hcomm hind
  rw [PauliStabilizerCode.mem_phaseStabilizer_iff]
  constructor
  · rintro ⟨k, s, hs, rfl⟩
    obtain ⟨f, rfl⟩ := eq_pauliGenProd_of_mem_closure g hsq hcomm hs
    refine ⟨f, ?_⟩
    rw [pauliSympVec_mul, pauliSympVec_pauliNUnitary, pauliSympVec_pauliGenProd]
    ext q <;> simp
  · rintro ⟨f, hf⟩
    have hprod : pauliSympVec (u * (pauliGenProd g f)⁻¹) = 0 := by
      rw [pauliSympVec_mul, pauliSympVec_inv, hf, pauliSympVec_pauliGenProd]
      ext q
      · dsimp; generalize (∑ i : Fin m, f i • pauliSympVec (g i)).1 q = a; revert a; decide
      · dsimp; generalize (∑ i : Fin m, f i • pauliSympVec (g i)).2 q = a; revert a; decide
    obtain ⟨k, hk⟩ := (PauliStabilizerCode.mem_scalarPhaseSubgroup_iff n _).mp
      ((pauliSympVec_eq_zero_iff _).mp hprod)
    refine ⟨k, pauliGenProd g f, mem_closure_pauliGenProd g f, ?_⟩
    apply Subtype.ext
    have hk' : (u * (pauliGenProd g f)⁻¹ : pauliQubitGroup n) =
        ⟨pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false),
          pauliNUnitary_mem_pauliQubitGroup k _ _⟩ := Subtype.ext hk
    have heq : u = ⟨pauliNUnitary k (fun _ ↦ false) (fun _ ↦ false),
        pauliNUnitary_mem_pauliQubitGroup k _ _⟩ * pauliGenProd g f :=
      eq_mul_of_mul_inv_eq hk'
    exact congrArg Subtype.val heq

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  revert a; decide

/-- Exact stabilizer order `2 ^ m` and codespace dimension `2 ^ (n - m)` for
`PauliStabilizerCode.ofGenerators`. -/
theorem natCard_and_finrank_ofGenerators {n m : ℕ}
    (g : Fin m → pauliQubitGroup n) (hsq : ∀ i, g i * g i = 1)
    (hcomm : ∀ i j, Commute (g i) (g j))
    (hind : ∀ f : Fin m → ZMod 2, (∑ i : Fin m, f i • pauliSympVec (g i)) = 0 → f = 0) :
    Nat.card (PauliStabilizerCode.ofGenerators g hsq hcomm hind).stabilizer = 2 ^ m ∧
      (m ≤ n → Module.finrank ℂ
        (PauliStabilizerCode.ofGenerators g hsq hcomm hind).codespace = 2 ^ (n - m)) := by
  let C := PauliStabilizerCode.ofGenerators g hsq hcomm hind
  have hinj : Function.Injective (pauliGenProd g) := by
    intro f₁ f₂ hfeq
    have hdiff : ∑ i : Fin m, (f₁ + f₂) i • pauliSympVec (g i) = 0 := by
      have hv1 := congrArg pauliSympVec hfeq
      rw [pauliSympVec_pauliGenProd, pauliSympVec_pauliGenProd] at hv1
      simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, ← hv1]
      ext q
      · exact zmod2_add_self _
      · exact zmod2_add_self _
    have h0 := hind (f₁ + f₂) hdiff
    funext i
    have hi := congrFun h0 i
    dsimp at hi
    generalize f₁ i = a at hi; generalize f₂ i = b at hi; revert a b hi; decide
  have hequiv : (Fin m → ZMod 2) ≃ C.stabilizer :=
    { toFun := fun f ↦ ⟨pauliGenProd g f, mem_closure_pauliGenProd g f⟩
      invFun := fun s ↦ Classical.choose (eq_pauliGenProd_of_mem_closure g hsq hcomm s.2)
      left_inv := fun f ↦ by
        apply hinj
        exact (Classical.choose_spec (eq_pauliGenProd_of_mem_closure g hsq hcomm
          (mem_closure_pauliGenProd g f))).symm
      right_inv := fun s ↦ Subtype.ext
        (Classical.choose_spec (eq_pauliGenProd_of_mem_closure g hsq hcomm s.2)).symm }
  have hcard : Nat.card C.stabilizer = 2 ^ m := by
    rw [← Nat.card_congr hequiv, Nat.card_fun, Nat.card_eq_fintype_card, ZMod.card, Nat.card_fin]
  refine ⟨hcard, fun hmn ↦ ?_⟩
  have hmul := C.finrank_codespace_mul_natCard
  rw [hcard, show 2 ^ n = 2 ^ (n - m) * 2 ^ m from by
    rw [← pow_add, Nat.sub_add_cancel hmn]] at hmul
  exact Nat.eq_of_mul_eq_mul_right (by positivity) hmul

end GeneratorConstruction

end Papers.arxiv_2503_05249
