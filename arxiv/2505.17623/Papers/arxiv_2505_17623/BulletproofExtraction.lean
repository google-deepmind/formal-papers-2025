module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Rahimi, Babak H. Khalaj, Mohammad Ali
   Maddah-Ali, "\texttt{Range-Arithmetic}: Verifiable Deep Learning Inference on an Untrusted
   Party", arXiv:2505.17623, https://arxiv.org/abs/2505.17623. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17623.VectorCommitAndBulletproofs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Discrete-Log Binding and Computable Tree Extraction for IPA and PolyCommit

Formalizes computable `Type`-level special-soundness tree extractors and discrete-logarithm binding
reductions for:
* Vector commitments `vectorCommit` and Pedersen commitments `pedersenVecCommit`;
* Algorithm 3 (`main.tex:576-612`): recursive `4`-ary computable extractor `ipaVerifyExtract`
  (`ipaVerify_tree_extract`) and outer 2-challenge computable extractor `ipaProtocolExtract`
  (`ipa_protocol_tree_extract`);
* Algorithm 2 (`main.tex:615-629`): multilinear polynomial commitment computable extractor
  `polyCommitExtract` / `polyCommitFalseOpeningExtract` (`polyCommit_tree_extract`,
  `polyCommit_false_opening_implies_dlogRel`).

Each extractor runs purely on transcript field elements over `[Field F] [DecidableEq F]` without
group operations, `Fintype G`, `DecidableEq G`, or `Classical.choice`, and its soundness theorem
verifies `IsNonTrivialDLogRel g h u` on the specific returned `DLogRelTuple`.
-/

public section

namespace Papers.arxiv_2505_17623

open MvPolynomial

/-- A non-trivial discrete-logarithm relation among generators `(g, h, u)` (`main.tex:262, 576`):
a nonzero tuple `(α, β, γ)` whose Pedersen multi-exponentiation vanishes,
`g^α h^β u^γ = 0`. -/
@[expose] def IsNonTrivialDLogRel {ι F G : Type*} [Fintype ι] [CommRing F] [AddCommGroup G]
    [Module F G] (g h : ι → G) (u : G) (α β : ι → F) (γ : F) : Prop :=
  (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0) ∧ pedersenVecCommit g h α β + γ • u = 0

/-- An explicit tuple `(alpha, beta, gamma)` representing a candidate discrete-logarithm relation
among generators `(g, h, u)`. -/
structure DLogRelTuple (ι F : Type*) where
  /-- Coefficients for `g`. -/
  alpha : ι → F
  /-- Coefficients for `h`. -/
  beta : ι → F
  /-- Coefficient for `u`. -/
  gamma : F

/-- Validity of a `DLogRelTuple` with respect to generators `(g, h, u)`. -/
@[expose] def DLogRelTuple.Valid {ι F G : Type*} [Fintype ι] [CommRing F] [AddCommGroup G]
    [Module F G] (g h : ι → G) (u : G) (rel : DLogRelTuple ι F) : Prop :=
  IsNonTrivialDLogRel g h u rel.alpha rel.beta rel.gamma

/-- Definitional characterization of `DLogRelTuple.Valid`. -/
theorem DLogRelTuple.valid_iff {ι F G : Type*} [Fintype ι] [CommRing F] [AddCommGroup G]
    [Module F G] (g h : ι → G) (u : G) (rel : DLogRelTuple ι F) :
    rel.Valid g h u ↔ IsNonTrivialDLogRel g h u rel.alpha rel.beta rel.gamma := by rfl

/-- Rescale the `u`-coefficient of a `DLogRelTuple` by `y : F`. -/
@[expose] def DLogRelTuple.scaleU {ι F : Type*} [Mul F] (y : F)
    (rel : DLogRelTuple ι F) : DLogRelTuple ι F :=
  ⟨rel.alpha, rel.beta, rel.gamma * y⟩

/-- Rescale the `h`-coefficients of a `DLogRelTuple` by `c : ι → F`. -/
@[expose] def DLogRelTuple.scaleH {ι F : Type*} [Mul F] (c : ι → F)
    (rel : DLogRelTuple ι F) : DLogRelTuple ι F :=
  ⟨rel.alpha, fun i => c i * rel.beta i, rel.gamma⟩

theorem DLogRelTuple.Valid_scaleU {ι F G : Type*} [Fintype ι] [Field F] [AddCommGroup G]
    [Module F G] {g h : ι → G} {u : G} {y : F} (hy : y ≠ 0) {rel : DLogRelTuple ι F}
    (hrel : rel.Valid g h (y • u)) : (rel.scaleU y).Valid g h u := by
  refine ⟨?_, ?_⟩
  · rcases hrel.1 with hα | hβ | hγ
    · exact Or.inl hα
    · exact Or.inr (Or.inl hβ)
    · exact Or.inr (Or.inr (mul_ne_zero hγ hy))
  · dsimp [DLogRelTuple.scaleU]
    rw [mul_smul]
    exact hrel.2

/-- Computable search over `Fin n` returning the first `some` result, without `Fintype` or
`Classical.choice`. -/
@[expose] def findSomeFin {α : Type*} : ∀ {n : ℕ}, (Fin n → Option α) → Option α
  | 0, _ => none
  | _ + 1, f => match f 0 with
    | some a => some a
    | none => findSomeFin (fun i => f i.succ)

theorem findSomeFin_eq_none {α : Type*} :
    ∀ {n : ℕ} (f : Fin n → Option α), findSomeFin f = none ↔ ∀ i, f i = none
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | _ + 1, f => by
    constructor
    · intro h i
      dsimp [findSomeFin] at h
      cases h0 : f 0 with
      | some a => rw [h0] at h; cases h
      | none =>
        rw [h0] at h
        exact Fin.cases h0 (fun j => (findSomeFin_eq_none (fun k => f k.succ)).mp h j) i
    · intro h
      dsimp [findSomeFin]
      rw [h 0]
      exact (findSomeFin_eq_none (fun k => f k.succ)).mpr (fun j => h j.succ)

theorem findSomeFin_eq_some {α : Type*} :
    ∀ {n : ℕ} (f : Fin n → Option α) (a : α), findSomeFin f = some a → ∃ i, f i = some a
  | 0, _, _, h => by cases h
  | _ + 1, f, a, h => by
    dsimp [findSomeFin] at h
    cases h0 : f 0 with
    | some a₀ =>
      rw [h0] at h
      cases h
      exact ⟨0, h0⟩
    | none =>
      rw [h0] at h
      obtain ⟨j, hj⟩ := findSomeFin_eq_some (fun k => f k.succ) a h
      exact ⟨j.succ, hj⟩

/-- Computable search over `Bool` returning the `false` branch first if `some`, else `true`. -/
@[expose] def findSomeBool {α : Type*} (f : Bool → Option α) : Option α :=
  match f false with
  | some a => some a
  | none => f true

theorem findSomeBool_eq_none {α : Type*} (f : Bool → Option α) :
    findSomeBool f = none ↔ ∀ b, f b = none := by
  dsimp [findSomeBool]
  cases hf : f false with
  | some _ => simp [hf]
  | none => simp [hf, Bool.forall_bool]

theorem findSomeBool_eq_some {α : Type*} (f : Bool → Option α) (a : α) :
    findSomeBool f = some a → ∃ b, f b = some a := by
  dsimp [findSomeBool]
  cases hf : f false with
  | some _ => intro h; cases h; exact ⟨false, hf⟩
  | none => intro h; exact ⟨true, h⟩

/-- Computable search over `(Fin k → Fin m)` by recursion on `k`, without `Fintype` or
`Classical.choice`. -/
@[expose] def findSomeFinFun {α : Type*} (m : ℕ) :
    ∀ {k : ℕ}, ((Fin k → Fin m) → Option α) → Option α
  | 0, f => f Fin.elim0
  | _ + 1, f => findSomeFin fun i => findSomeFinFun m fun p => f (Fin.cons i p)

theorem findSomeFinFun_eq_none {α : Type*} {m : ℕ} :
    ∀ {k : ℕ} (f : (Fin k → Fin m) → Option α), findSomeFinFun m f = none ↔ ∀ p, f p = none
  | 0, f => by
    constructor
    · intro h p
      simpa [findSomeFinFun, Subsingleton.elim p Fin.elim0] using h
    · intro h
      exact h Fin.elim0
  | _ + 1, f => by
    constructor
    · intro h p
      rw [findSomeFinFun, findSomeFin_eq_none] at h
      have hp := (findSomeFinFun_eq_none (m := m) (fun q => f (Fin.cons (p 0) q))).mp (h (p 0))
        (Fin.tail p)
      simpa [Fin.cons_self_tail] using hp
    · intro h
      rw [findSomeFinFun, findSomeFin_eq_none]
      intro i
      exact (findSomeFinFun_eq_none (m := m) (fun q => f (Fin.cons i q))).mpr
        (fun q => h (Fin.cons i q))

theorem findSomeFinFun_eq_some {α : Type*} {m : ℕ} :
    ∀ {k : ℕ} (f : (Fin k → Fin m) → Option α) (a : α),
      findSomeFinFun m f = some a → ∃ p, f p = some a
  | 0, f, a, h => ⟨Fin.elim0, h⟩
  | _ + 1, f, a, h => by
    rw [findSomeFinFun] at h
    obtain ⟨i, hi⟩ := findSomeFin_eq_some _ a h
    obtain ⟨q, hq⟩ := findSomeFinFun_eq_some (m := m) (fun q => f (Fin.cons i q)) a hi
    exact ⟨Fin.cons i q, hq⟩

/-- Computable vector inequality test on `Fin n → F`, without `Fintype` or `Classical.choice`. -/
@[expose] def finFunNe {n : ℕ} {F : Type*} [DecidableEq F] (u v : Fin n → F) : Bool :=
  (findSomeFin fun i => if u i = v i then none else some i).isSome

theorem finFunNe_eq_true_iff {n : ℕ} {F : Type*} [DecidableEq F] (u v : Fin n → F) :
    finFunNe u v = true ↔ u ≠ v := by
  dsimp [finFunNe]
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨i, hi⟩ heq
    obtain ⟨j, hj⟩ := findSomeFin_eq_some _ i hi
    split_ifs at hj with h
    exact absurd (congrFun heq j) (fun heq' => by rw [heq'] at h; exact h rfl)
  · intro hne
    by_contra hnone
    have hnone' : findSomeFin (fun i => if u i = v i then none else some i) = none := by
      cases hres : findSomeFin (fun i => if u i = v i then none else some i) with
      | none => rfl
      | some a => exfalso; exact hnone ⟨a, hres⟩
    rw [findSomeFin_eq_none] at hnone'
    apply hne
    funext i
    have hi := hnone' i
    split_ifs at hi with h
    exact h

theorem finFunNe_eq_false_iff {n : ℕ} {F : Type*} [DecidableEq F] (u v : Fin n → F) :
    finFunNe u v = false ↔ u = v := by
  rw [← Bool.not_eq_true, finFunNe_eq_true_iff, not_not]

/-- Two distinct openings of a single-generator vector commitment `vectorCommit g` yield an
explicit non-trivial discrete-logarithm relation. -/
theorem vectorCommit_eq_implies_dlogRel {ι F G : Type*} [Fintype ι] [CommRing F] [AddCommGroup G]
    [Module F G] (g h : ι → G) (u : G) {a a' : ι → F} (hne : a ≠ a')
    (heq : vectorCommit g a = vectorCommit g a') :
    IsNonTrivialDLogRel g h u (a - a') 0 0 := by
  refine ⟨Or.inl (sub_ne_zero.mpr hne), ?_⟩
  rw [pedersenVecCommit_def, zero_smul, add_zero, vectorCommit_zero, add_zero]
  change vectorCommit g (fun i => a i - a' i) = 0
  rw [vectorCommit_sub, heq, sub_self]

/-- Two distinct openings of `pedersenVecCommit g h a b + c • u` yield an explicit non-trivial
discrete-logarithm relation. -/
theorem pedersenVecCommit_eq_implies_dlogRel {ι F G : Type*} [Fintype ι] [CommRing F]
    [AddCommGroup G] [Module F G] (g h : ι → G) (u : G) {a a' b b' : ι → F} {c c' : F}
    (hne : a ≠ a' ∨ b ≠ b' ∨ c ≠ c')
    (heq : pedersenVecCommit g h a b + c • u = pedersenVecCommit g h a' b' + c' • u) :
    IsNonTrivialDLogRel g h u (a - a') (b - b') (c - c') := by
  refine ⟨?_, ?_⟩
  · rcases hne with h1 | h2 | h3
    · exact Or.inl (sub_ne_zero.mpr h1)
    · exact Or.inr (Or.inl (sub_ne_zero.mpr h2))
    · exact Or.inr (Or.inr (sub_ne_zero.mpr h3))
  · have hsub : (pedersenVecCommit g h a b + c • u) -
        (pedersenVecCommit g h a' b' + c' • u) = 0 := sub_eq_zero.mpr heq
    rw [pedersenVecCommit_def, pedersenVecCommit_def] at hsub
    have ha : vectorCommit g (a - a') = vectorCommit g a - vectorCommit g a' :=
      vectorCommit_sub g a a'
    have hb : vectorCommit h (b - b') = vectorCommit h b - vectorCommit h b' :=
      vectorCommit_sub h b b'
    rw [pedersenVecCommit_def, ha, hb, sub_smul]
    calc
      (vectorCommit g a - vectorCommit g a') + (vectorCommit h b - vectorCommit h b') +
          (c • u - c' • u)
          = (vectorCommit g a + vectorCommit h b + c • u) -
              (vectorCommit g a' + vectorCommit h b' + c' • u) := by abel
      _ = 0 := hsub

private theorem poly_deg2_zero_of_three_roots {F : Type*} [Field F]
    {z : Fin 3 → F} (hz : ∀ i j : Fin 3, i ≠ j → z i ≠ z j)
    {a b c : F} (heval : ∀ i : Fin 3, a * z i ^ 2 + b * z i + c = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 := heval 0
  have h1 := heval 1
  have h2 := heval 2
  have hz10 : z 1 - z 0 ≠ 0 := sub_ne_zero.mpr (hz 1 0 (by decide))
  have hz20 : z 2 - z 0 ≠ 0 := sub_ne_zero.mpr (hz 2 0 (by decide))
  have hz21 : z 2 - z 1 ≠ 0 := sub_ne_zero.mpr (hz 2 1 (by decide))
  have hd1 : (z 1 - z 0) * (a * (z 1 + z 0) + b) = 0 := by linear_combination h1 - h0
  have hd2 : (z 2 - z 0) * (a * (z 2 + z 0) + b) = 0 := by linear_combination h2 - h0
  have hq1 : a * (z 1 + z 0) + b = 0 := (mul_eq_zero.mp hd1).resolve_left hz10
  have hq2 : a * (z 2 + z 0) + b = 0 := (mul_eq_zero.mp hd2).resolve_left hz20
  have ha0 : (z 2 - z 1) * a = 0 := by linear_combination hq2 - hq1
  have ha : a = 0 := (mul_eq_zero.mp ha0).resolve_left hz21
  have hb : b = 0 := by linear_combination hq1 - (z 1 + z 0) * ha
  have hc : c = 0 := by linear_combination h0 - z 0 ^ 2 * ha - z 0 * hb
  exact ⟨ha, hb, hc⟩

private theorem poly_deg3_zero_of_four_roots {F : Type*} [Field F]
    {z : Fin 4 → F} (hz : ∀ i j : Fin 4, i ≠ j → z i ≠ z j)
    {d a b c : F} (heval : ∀ i : Fin 4, d * z i ^ 3 + a * z i ^ 2 + b * z i + c = 0) :
    d = 0 ∧ a = 0 ∧ b = 0 ∧ c = 0 := by
  have h0 := heval 0
  let z3 : Fin 3 → F := fun i => z i.succ
  have hz3 : ∀ i j : Fin 3, i ≠ j → z3 i ≠ z3 j := fun i j hij =>
    hz i.succ j.succ (Fin.succ_inj.ne.mpr hij)
  have hred : ∀ i : Fin 3,
      d * z3 i ^ 2 + (d * z 0 + a) * z3 i + (d * z 0 ^ 2 + a * z 0 + b) = 0 := by
    intro i
    have hi := heval i.succ
    have hne : z3 i - z 0 ≠ 0 := sub_ne_zero.mpr (hz i.succ 0 (Fin.succ_ne_zero _))
    have hmul : (z3 i - z 0) *
        (d * z3 i ^ 2 + (d * z 0 + a) * z3 i + (d * z 0 ^ 2 + a * z 0 + b)) = 0 := by
      dsimp [z3]
      linear_combination hi - h0
    exact (mul_eq_zero.mp hmul).resolve_left hne
  obtain ⟨hd, hda, hdab⟩ := poly_deg2_zero_of_three_roots hz3 hred
  have ha : a = 0 := by linear_combination hda - z 0 * hd
  have hb : b = 0 := by linear_combination hdab - z 0 ^ 2 * hd - z 0 * ha
  have hc : c = 0 := by linear_combination h0 - z 0 ^ 3 * hd - z 0 ^ 2 * ha - z 0 * hb
  exact ⟨hd, ha, hb, hc⟩

private theorem lagrange_quad_coeff {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    (z₀ z₁ z₂ : F) (h01 : z₀ ≠ z₁) (h02 : z₀ ≠ z₂) (h12 : z₁ ≠ z₂) (L P R : M) :
    let q : F → M := fun z => z ^ 2 • L + z • P + R
    let d₀ := (z₀ - z₁) * (z₀ - z₂)
    let d₁ := (z₁ - z₀) * (z₁ - z₂)
    let d₂ := (z₂ - z₀) * (z₂ - z₁)
    L = d₀⁻¹ • q z₀ + d₁⁻¹ • q z₁ + d₂⁻¹ • q z₂ ∧
    P = (-(z₁ + z₂) * d₀⁻¹) • q z₀ + (-(z₀ + z₂) * d₁⁻¹) • q z₁ +
        (-(z₀ + z₁) * d₂⁻¹) • q z₂ ∧
    R = ((z₁ * z₂) * d₀⁻¹) • q z₀ + ((z₀ * z₂) * d₁⁻¹) • q z₁ +
        ((z₀ * z₁) * d₂⁻¹) • q z₂ := by
  intro q d₀ d₁ d₂
  have hd0 : d₀ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h01) (sub_ne_zero.mpr h02)
  have hd1 : d₁ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h01.symm) (sub_ne_zero.mpr h12)
  have hd2 : d₂ ≠ 0 := mul_ne_zero (sub_ne_zero.mpr h02.symm) (sub_ne_zero.mpr h12.symm)
  have h1 : d₀⁻¹ + d₁⁻¹ + d₂⁻¹ = 0 := by field_simp; ring
  have h2 : z₀ ^ 2 * d₀⁻¹ + z₁ ^ 2 * d₁⁻¹ + z₂ ^ 2 * d₂⁻¹ = 1 := by field_simp; ring
  have h3 : z₀ * d₀⁻¹ + z₁ * d₁⁻¹ + z₂ * d₂⁻¹ = 0 := by field_simp; ring
  have h4 : (-(z₁ + z₂) * d₀⁻¹) * z₀ ^ 2 + (-(z₀ + z₂) * d₁⁻¹) * z₁ ^ 2 +
      (-(z₀ + z₁) * d₂⁻¹) * z₂ ^ 2 = 0 := by field_simp; ring
  have h5 : (-(z₁ + z₂) * d₀⁻¹) * z₀ + (-(z₀ + z₂) * d₁⁻¹) * z₁ +
      (-(z₀ + z₁) * d₂⁻¹) * z₂ = 1 := by field_simp; ring
  have h6 : (-(z₁ + z₂) * d₀⁻¹) + (-(z₀ + z₂) * d₁⁻¹) + (-(z₀ + z₁) * d₂⁻¹) = 0 := by
    field_simp; ring
  have h7 : ((z₁ * z₂) * d₀⁻¹) * z₀ ^ 2 + ((z₀ * z₂) * d₁⁻¹) * z₁ ^ 2 +
      ((z₀ * z₁) * d₂⁻¹) * z₂ ^ 2 = 0 := by field_simp; ring
  have h8 : ((z₁ * z₂) * d₀⁻¹) * z₀ + ((z₀ * z₂) * d₁⁻¹) * z₁ +
      ((z₀ * z₁) * d₂⁻¹) * z₂ = 0 := by field_simp; ring
  have h9 : (z₁ * z₂) * d₀⁻¹ + (z₀ * z₂) * d₁⁻¹ + (z₀ * z₁) * d₂⁻¹ = 1 := by
    field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp [q]
    simp only [smul_add, ← mul_smul]
    calc
      L = (z₀ ^ 2 * d₀⁻¹ + z₁ ^ 2 * d₁⁻¹ + z₂ ^ 2 * d₂⁻¹) • L +
          (z₀ * d₀⁻¹ + z₁ * d₁⁻¹ + z₂ * d₂⁻¹) • P + (d₀⁻¹ + d₁⁻¹ + d₂⁻¹) • R := by
            rw [h2, h3, h1, one_smul, zero_smul, zero_smul, add_zero, add_zero]
      _ = ((d₀⁻¹ * z₀ ^ 2) • L + (d₀⁻¹ * z₀) • P + d₀⁻¹ • R) +
          ((d₁⁻¹ * z₁ ^ 2) • L + (d₁⁻¹ * z₁) • P + d₁⁻¹ • R) +
          ((d₂⁻¹ * z₂ ^ 2) • L + (d₂⁻¹ * z₂) • P + d₂⁻¹ • R) := by
            simp only [add_smul, mul_comm d₀⁻¹, mul_comm d₁⁻¹, mul_comm d₂⁻¹]; abel
  · dsimp [q]
    simp only [smul_add, ← mul_smul]
    calc
      P = ((-(z₁ + z₂) * d₀⁻¹) * z₀ ^ 2 + (-(z₀ + z₂) * d₁⁻¹) * z₁ ^ 2 +
            (-(z₀ + z₁) * d₂⁻¹) * z₂ ^ 2) • L +
          ((-(z₁ + z₂) * d₀⁻¹) * z₀ + (-(z₀ + z₂) * d₁⁻¹) * z₁ +
            (-(z₀ + z₁) * d₂⁻¹) * z₂) • P +
          ((-(z₁ + z₂) * d₀⁻¹) + (-(z₀ + z₂) * d₁⁻¹) + (-(z₀ + z₁) * d₂⁻¹)) • R := by
            rw [h4, h5, h6, zero_smul, one_smul, zero_smul, zero_add, add_zero]
      _ = ((-(z₁ + z₂) * d₀⁻¹ * z₀ ^ 2) • L + (-(z₁ + z₂) * d₀⁻¹ * z₀) • P +
            (-(z₁ + z₂) * d₀⁻¹) • R) +
          ((-(z₀ + z₂) * d₁⁻¹ * z₁ ^ 2) • L + (-(z₀ + z₂) * d₁⁻¹ * z₁) • P +
            (-(z₀ + z₂) * d₁⁻¹) • R) +
          ((-(z₀ + z₁) * d₂⁻¹ * z₂ ^ 2) • L + (-(z₀ + z₁) * d₂⁻¹ * z₂) • P +
            (-(z₀ + z₁) * d₂⁻¹) • R) := by
            simp only [add_smul]; abel
  · dsimp [q]
    simp only [smul_add, ← mul_smul]
    calc
      R = (((z₁ * z₂) * d₀⁻¹) * z₀ ^ 2 + ((z₀ * z₂) * d₁⁻¹) * z₁ ^ 2 +
            ((z₀ * z₁) * d₂⁻¹) * z₂ ^ 2) • L +
          (((z₁ * z₂) * d₀⁻¹) * z₀ + ((z₀ * z₂) * d₁⁻¹) * z₁ +
            ((z₀ * z₁) * d₂⁻¹) * z₂) • P +
          ((z₁ * z₂) * d₀⁻¹ + (z₀ * z₂) * d₁⁻¹ + (z₀ * z₁) * d₂⁻¹) • R := by
            rw [h7, h8, h9, zero_smul, zero_smul, one_smul, zero_add, zero_add]
      _ = (((z₁ * z₂) * d₀⁻¹ * z₀ ^ 2) • L + ((z₁ * z₂) * d₀⁻¹ * z₀) • P +
            ((z₁ * z₂) * d₀⁻¹) • R) +
          (((z₀ * z₂) * d₁⁻¹ * z₁ ^ 2) • L + ((z₀ * z₂) * d₁⁻¹ * z₁) • P +
            ((z₀ * z₂) * d₁⁻¹) • R) +
          (((z₀ * z₁) * d₂⁻¹ * z₂ ^ 2) • L + ((z₀ * z₁) * d₂⁻¹ * z₂) • P +
            ((z₀ * z₁) * d₂⁻¹) • R) := by
            simp only [add_smul]; abel

/-- Join two half-length vectors `u₁, u₂ : Fin (2^k) → α` into a vector on `Fin (2^(k+1))`. -/
@[expose] def joinHalves {α : Type*} {k : ℕ} (u₁ u₂ : Fin (2 ^ k) → α) :
    Fin (2 ^ (k + 1)) → α :=
  fun i =>
    if h : i.val < 2 ^ k then u₁ ⟨i.val, h⟩
    else u₂ ⟨i.val - 2 ^ k, by
      have hi : i.val < 2 ^ k * 2 := Nat.lt_of_lt_of_eq i.isLt (pow_succ 2 k)
      omega⟩

@[simp]
private theorem joinHalves_leftHalf {α : Type*} {k : ℕ} (u₁ u₂ : Fin (2 ^ k) → α)
    (i : Fin (2 ^ k)) : joinHalves u₁ u₂ (leftHalf i) = u₁ i := by
  unfold joinHalves
  split_ifs with h
  · rfl
  · exact absurd i.isLt h

@[simp]
private theorem joinHalves_rightHalf {α : Type*} {k : ℕ} (u₁ u₂ : Fin (2 ^ k) → α)
    (i : Fin (2 ^ k)) : joinHalves u₁ u₂ (rightHalf i) = u₂ i := by
  unfold joinHalves
  split_ifs with h
  · exfalso; rw [rightHalf_val] at h; omega
  · congr 1; ext; simp only [rightHalf_val]; omega

private theorem pedersenVecCommit_folded_eq {F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    {k : ℕ} (g h : Fin (2 ^ (k + 1)) → G) (u : G) (x : F) (a' b' : Fin (2 ^ k) → F) (c' : F) :
    pedersenVecCommit (ipaFoldG g x) (ipaFoldH h x) a' b' + c' • u =
      pedersenVecCommit g h
        (joinHalves (fun j => x⁻¹ * a' j) (fun j => x * a' j))
        (joinHalves (fun j => x * b' j) (fun j => x⁻¹ * b' j)) +
      c' • u := by
  simp only [pedersenVecCommit_def, vectorCommit_def, ipaFoldG_apply, ipaFoldH_apply,
    ipaLeft_apply, ipaRight_apply, smul_add, Finset.sum_add_distrib]
  rw [sum_pow_two_succ (fun i => joinHalves (fun j => x⁻¹ * a' j) (fun j => x * a' j) i • g i),
    sum_pow_two_succ (fun i => joinHalves (fun j => x * b' j) (fun j => x⁻¹ * b' j) i • h i)]
  simp only [joinHalves_leftHalf, joinHalves_rightHalf]
  have hsum : ∀ (f₁ f₂ : Fin (2 ^ k) → G), (∀ j, f₁ j = f₂ j) → ∑ j, f₁ j = ∑ j, f₂ j :=
    fun f₁ f₂ h => Finset.sum_congr rfl fun j _ => h j
  have hs₁ : ∑ j : Fin (2 ^ k), a' j • x⁻¹ • g (leftHalf j) =
      ∑ j : Fin (2 ^ k), (x⁻¹ * a' j) • g (leftHalf j) :=
    hsum _ _ fun j => by rw [← mul_smul, mul_comm]
  have hs₂ : ∑ j : Fin (2 ^ k), a' j • x • g (rightHalf j) =
      ∑ j : Fin (2 ^ k), (x * a' j) • g (rightHalf j) :=
    hsum _ _ fun j => by rw [← mul_smul, mul_comm]
  have hs₃ : ∑ j : Fin (2 ^ k), b' j • x • h (leftHalf j) =
      ∑ j : Fin (2 ^ k), (x * b' j) • h (leftHalf j) :=
    hsum _ _ fun j => by rw [← mul_smul, mul_comm]
  have hs₄ : ∑ j : Fin (2 ^ k), b' j • x⁻¹ • h (rightHalf j) =
      ∑ j : Fin (2 ^ k), (x⁻¹ * b' j) • h (rightHalf j) :=
    hsum _ _ fun j => by rw [← mul_smul, mul_comm]
  rw [hs₁, hs₂, hs₃, hs₄]

private theorem pedersenVecCommit_add_smul {ι F G : Type*} [Fintype ι] [CommRing F] [AddCommGroup G]
    [Module F G] (g h : ι → G) (u : G) (s : F) (a b : ι → F) (c : F) :
    s • (pedersenVecCommit g h a b + c • u) =
      pedersenVecCommit g h (fun i => s * a i) (fun i => s * b i) + (s * c) • u := by
  rw [smul_add, pedersenVecCommit_def, smul_add, ← vectorCommit_smul, ← vectorCommit_smul,
    ← mul_smul, pedersenVecCommit_def]

private theorem pedersenVecCommit_add_comb {ι F G : Type*} [Fintype ι] [CommRing F]
    [AddCommGroup G] [Module F G] (g h : ι → G) (u : G) (a₁ a₂ b₁ b₂ : ι → F) (c₁ c₂ : F) :
    (pedersenVecCommit g h a₁ b₁ + c₁ • u) + (pedersenVecCommit g h a₂ b₂ + c₂ • u) =
      pedersenVecCommit g h (fun i => a₁ i + a₂ i) (fun i => b₁ i + b₂ i) + (c₁ + c₂) • u := by
  rw [pedersenVecCommit_def, pedersenVecCommit_def, pedersenVecCommit_def, vectorCommit_add,
    vectorCommit_add, add_smul]
  abel

/-- A `4`-branching tree of recursive `INNERPRODUCT` transcripts at depth `k` (Algorithm 3),
where each recursive level branches over `4` verifier challenges. -/
inductive IpaExtractTree (G F : Type*) : ℕ → Type _ where
  /-- Base case `k = 0`: final scalars `(a, b)`. -/
  | base (a b : F) : IpaExtractTree G F 0
  /-- Recursive step `k + 1`: prover `(L, R)`, `4` challenges `x`, and `4` child subtrees. -/
  | step {k : ℕ} (L R : G) (x : Fin 4 → F) (sub : Fin 4 → IpaExtractTree G F k) :
      IpaExtractTree G F (k + 1)

/-- Validity predicate for an `IpaExtractTree`: every challenge is nonzero, the four challenges at
each level have pairwise distinct squares, and every branch satisfies `ipaVerify` recursively. -/
@[expose] def IpaExtractTree.Valid {F G : Type*} [Field F] [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ}, (Fin (2 ^ k) → G) → (Fin (2 ^ k) → G) → G → G → IpaExtractTree G F k → Prop
  | 0, g, h, u, P, .base a b =>
    P = a • g ⟨0, by decide⟩ + b • h ⟨0, by decide⟩ + (a * b) • u
  | _ + 1, g, h, u, P, .step L R x sub =>
    (∀ i : Fin 4, x i ≠ 0) ∧
    (∀ i j : Fin 4, i ≠ j → x i ^ 2 ≠ x j ^ 2) ∧
    ∀ i : Fin 4, (sub i).Valid (ipaFoldG g (x i)) (ipaFoldH h (x i)) u (ipaFoldP P L R (x i))

private theorem sum_fin_pow_zero' {M : Type*} [AddCommMonoid M] (f : Fin (2 ^ 0) → M) :
    ∑ i : Fin (2 ^ 0), f i = f ⟨0, by decide⟩ :=
  Finset.sum_eq_single ⟨0, by decide⟩
    (fun j _ hj => absurd (Fin.ext (by have := j.isLt; simp at this; omega)) hj)
    (fun h => absurd (Finset.mem_univ _) h)

/-- Unfold one recursive IPA step (`2 ^ k → 2 ^ (k + 1)`) on a `DLogRelTuple`. -/
@[expose] def DLogRelTuple.unfold {F : Type*} [Field F] {k : ℕ} (x : F)
    (rel : DLogRelTuple (Fin (2 ^ k)) F) : DLogRelTuple (Fin (2 ^ (k + 1))) F :=
  ⟨joinHalves (fun j => x⁻¹ * rel.alpha j) (fun j => x * rel.alpha j),
   joinHalves (fun j => x * rel.beta j) (fun j => x⁻¹ * rel.beta j),
   rel.gamma⟩

theorem DLogRelTuple.Valid_unfold {F G : Type*} [Field F] [AddCommGroup G] [Module F G] {k : ℕ}
    {g h : Fin (2 ^ (k + 1)) → G} {u : G} {x : F} (hx : x ≠ 0)
    {rel : DLogRelTuple (Fin (2 ^ k)) F}
    (hrel : rel.Valid (ipaFoldG g x) (ipaFoldH h x) u) :
    (rel.unfold x).Valid g h u := by
  rcases hrel with ⟨hne, hsum⟩
  refine ⟨?_, ?_⟩
  · rcases hne with hα | hβ | hγ
    · refine Or.inl ?_
      intro hzero
      apply hα
      funext j
      have hj : (rel.unfold x).alpha (rightHalf j) = 0 := congrFun hzero (rightHalf j)
      dsimp [DLogRelTuple.unfold] at hj
      rw [joinHalves_rightHalf] at hj
      exact (mul_eq_zero.mp hj).resolve_left hx
    · refine Or.inr (Or.inl ?_)
      intro hzero
      apply hβ
      funext j
      have hj : (rel.unfold x).beta (leftHalf j) = 0 := congrFun hzero (leftHalf j)
      dsimp [DLogRelTuple.unfold] at hj
      rw [joinHalves_leftHalf] at hj
      exact (mul_eq_zero.mp hj).resolve_left hx
    · exact Or.inr (Or.inr hγ)
  · dsimp [DLogRelTuple.unfold]
    rw [← pedersenVecCommit_folded_eq g h u x rel.alpha rel.beta rel.gamma]
    exact hsum

/-- Lagrange-interpolation step combining four recursive child openings `(a', b')` at challenges
`x : Fin 4 → F` into either a parent `(aP, bP)` or an explicit `DLogRelTuple`. -/
@[expose] def ipaVerifyStep {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (x : Fin 4 → F) (a' b' : Fin 4 → Fin (2 ^ k) → F) :
    Sum ((Fin (2 ^ (k + 1)) → F) × (Fin (2 ^ (k + 1)) → F))
      (DLogRelTuple (Fin (2 ^ (k + 1))) F) :=
  let z : Fin 4 → F := fun i => x i ^ 2
  let A_rhs : Fin 4 → Fin (2 ^ (k + 1)) → F := fun i =>
    joinHalves (fun j => (x i)⁻¹ * a' i j) (fun j => x i * a' i j)
  let B_rhs : Fin 4 → Fin (2 ^ (k + 1)) → F := fun i =>
    joinHalves (fun j => x i * b' i j) (fun j => (x i)⁻¹ * b' i j)
  let C_rhs : Fin 4 → F := fun i => vecInner (a' i) (b' i)
  let d₀ := (z 0 - z 1) * (z 0 - z 2)
  let d₁ := (z 1 - z 0) * (z 1 - z 2)
  let d₂ := (z 2 - z 0) * (z 2 - z 1)
  let wL : Fin 3 → F := ![d₀⁻¹, d₁⁻¹, d₂⁻¹]
  let wP : Fin 3 → F := ![-(z 1 + z 2) * d₀⁻¹, -(z 0 + z 2) * d₁⁻¹, -(z 0 + z 1) * d₂⁻¹]
  let wR : Fin 3 → F := ![(z 1 * z 2) * d₀⁻¹, (z 0 * z 2) * d₁⁻¹, (z 0 * z 1) * d₂⁻¹]
  let mkA := fun (w : Fin 3 → F) (t : Fin (2 ^ (k + 1))) =>
    w 0 * (z 0 * A_rhs 0 t) + w 1 * (z 1 * A_rhs 1 t) + w 2 * (z 2 * A_rhs 2 t)
  let mkB := fun (w : Fin 3 → F) (t : Fin (2 ^ (k + 1))) =>
    w 0 * (z 0 * B_rhs 0 t) + w 1 * (z 1 * B_rhs 1 t) + w 2 * (z 2 * B_rhs 2 t)
  let mkC := fun (w : Fin 3 → F) =>
    w 0 * (z 0 * C_rhs 0) + w 1 * (z 1 * C_rhs 1) + w 2 * (z 2 * C_rhs 2)
  let aL := mkA wL; let bL := mkB wL; let cL := mkC wL
  let aP := mkA wP; let bP := mkB wP; let cP := mkC wP
  let aR := mkA wR; let bR := mkB wR; let cR := mkC wR
  let lhsA : Fin 4 → Fin (2 ^ (k + 1)) → F := fun i t =>
    z i * aL t + aP t + (z i)⁻¹ * aR t
  let lhsB : Fin 4 → Fin (2 ^ (k + 1)) → F := fun i t =>
    z i * bL t + bP t + (z i)⁻¹ * bR t
  let lhsC : Fin 4 → F := fun i => z i * cL + cP + (z i)⁻¹ * cR
  match findSomeFin fun i : Fin 4 =>
    if finFunNe (lhsA i) (A_rhs i) || finFunNe (lhsB i) (B_rhs i) ||
        !decide (lhsC i = C_rhs i) then
      some (DLogRelTuple.mk (fun t => lhsA i t - A_rhs i t)
        (fun t => lhsB i t - B_rhs i t) (lhsC i - C_rhs i))
    else none with
  | some rel => Sum.inr rel
  | none => Sum.inl (aP, bP)

private theorem ipaVerifyStep_sound {F G : Type*} [Field F] [DecidableEq F]
    [AddCommGroup G] [Module F G] {k : ℕ} (g h : Fin (2 ^ (k + 1)) → G) (u P L R : G)
    (x : Fin 4 → F) (hx0 : ∀ i, x i ≠ 0) (hxsq : ∀ i j, i ≠ j → x i ^ 2 ≠ x j ^ 2)
    (a' b' : Fin 4 → Fin (2 ^ k) → F)
    (hfold : ∀ i : Fin 4,
      ipaFoldP P L R (x i) =
        pedersenVecCommit (ipaFoldG g (x i)) (ipaFoldH h (x i)) (a' i) (b' i) +
          vecInner (a' i) (b' i) • u) :
    match ipaVerifyStep x a' b' with
    | Sum.inl (a, b) => P = pedersenVecCommit g h a b + vecInner a b • u
    | Sum.inr rel => rel.Valid g h u := by
  dsimp only [ipaVerifyStep]
  set z : Fin 4 → F := fun i => x i ^ 2
  have h01 : z 0 ≠ z 1 := hxsq 0 1 (by decide)
  have h02 : z 0 ≠ z 2 := hxsq 0 2 (by decide)
  have h12 : z 1 ≠ z 2 := hxsq 1 2 (by decide)
  let A_rhs : Fin 4 → Fin (2 ^ (k + 1)) → F := fun i =>
    joinHalves (fun j => (x i)⁻¹ * a' i j) (fun j => x i * a' i j)
  let B_rhs : Fin 4 → Fin (2 ^ (k + 1)) → F := fun i =>
    joinHalves (fun j => x i * b' i j) (fun j => (x i)⁻¹ * b' i j)
  let C_rhs : Fin 4 → F := fun i => vecInner (a' i) (b' i)
  have hfold_join : ∀ i : Fin 4,
      z i ^ 2 • L + z i • P + R =
        pedersenVecCommit g h (fun t => z i * A_rhs i t) (fun t => z i * B_rhs i t) +
          (z i * C_rhs i) • u := by
    intro i
    have hLHS : z i ^ 2 • L + z i • P + R = z i • ipaFoldP P L R (x i) := by
      rw [ipaFoldP_def, smul_add, smul_add, ← mul_smul, ← mul_smul]
      have hzinv : z i * (x i)⁻¹ ^ 2 = 1 := by
        dsimp [z]; rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (hx0 i))]
      rw [hzinv, one_smul]
      simp only [z, sq]
    rw [hLHS, hfold i, pedersenVecCommit_folded_eq, pedersenVecCommit_add_smul]
  let d₀ := (z 0 - z 1) * (z 0 - z 2)
  let d₁ := (z 1 - z 0) * (z 1 - z 2)
  let d₂ := (z 2 - z 0) * (z 2 - z 1)
  let wL : Fin 3 → F := ![d₀⁻¹, d₁⁻¹, d₂⁻¹]
  let wP : Fin 3 → F := ![-(z 1 + z 2) * d₀⁻¹, -(z 0 + z 2) * d₁⁻¹, -(z 0 + z 1) * d₂⁻¹]
  let wR : Fin 3 → F := ![(z 1 * z 2) * d₀⁻¹, (z 0 * z 2) * d₁⁻¹, (z 0 * z 1) * d₂⁻¹]
  let mkA := fun (w : Fin 3 → F) (t : Fin (2 ^ (k + 1))) =>
    w 0 * (z 0 * A_rhs 0 t) + w 1 * (z 1 * A_rhs 1 t) + w 2 * (z 2 * A_rhs 2 t)
  let mkB := fun (w : Fin 3 → F) (t : Fin (2 ^ (k + 1))) =>
    w 0 * (z 0 * B_rhs 0 t) + w 1 * (z 1 * B_rhs 1 t) + w 2 * (z 2 * B_rhs 2 t)
  let mkC := fun (w : Fin 3 → F) =>
    w 0 * (z 0 * C_rhs 0) + w 1 * (z 1 * C_rhs 1) + w 2 * (z 2 * C_rhs 2)
  have hL_eq : L = pedersenVecCommit g h (mkA wL) (mkB wL) + mkC wL • u := by
    have hlag := (lagrange_quad_coeff (z 0) (z 1) (z 2) h01 h02 h12 L P R).1
    dsimp only at hlag
    rw [hlag, hfold_join 0, hfold_join 1, hfold_join 2]
    simp only [pedersenVecCommit_add_smul, pedersenVecCommit_add_comb]
    rfl
  have hP_eq : P = pedersenVecCommit g h (mkA wP) (mkB wP) + mkC wP • u := by
    have hlag := (lagrange_quad_coeff (z 0) (z 1) (z 2) h01 h02 h12 L P R).2.1
    dsimp only at hlag
    rw [hlag, hfold_join 0, hfold_join 1, hfold_join 2]
    simp only [pedersenVecCommit_add_smul, pedersenVecCommit_add_comb]
    rfl
  have hR_eq : R = pedersenVecCommit g h (mkA wR) (mkB wR) + mkC wR • u := by
    have hlag := (lagrange_quad_coeff (z 0) (z 1) (z 2) h01 h02 h12 L P R).2.2
    dsimp only at hlag
    rw [hlag, hfold_join 0, hfold_join 1, hfold_join 2]
    simp only [pedersenVecCommit_add_smul, pedersenVecCommit_add_comb]
    rfl
  let aL := mkA wL; let bL := mkB wL; let cL := mkC wL
  let aP := mkA wP; let bP := mkB wP; let cP := mkC wP
  let aR := mkA wR; let bR := mkB wR; let cR := mkC wR
  let lhsA : Fin 4 → Fin (2 ^ (k + 1)) → F := fun i t =>
    z i * aL t + aP t + (z i)⁻¹ * aR t
  let lhsB : Fin 4 → Fin (2 ^ (k + 1)) → F := fun i t =>
    z i * bL t + bP t + (z i)⁻¹ * bR t
  let lhsC : Fin 4 → F := fun i => z i * cL + cP + (z i)⁻¹ * cR
  have hcompat : ∀ i : Fin 4,
      pedersenVecCommit g h (lhsA i) (lhsB i) + lhsC i • u =
        pedersenVecCommit g h (A_rhs i) (B_rhs i) + C_rhs i • u := by
    intro i
    have hLPR : ipaFoldP P L R (x i) =
        pedersenVecCommit g h (lhsA i) (lhsB i) + lhsC i • u := by
      rw [ipaFoldP_def, hL_eq, hP_eq, hR_eq]
      have hx2 : x i ^ 2 = z i := rfl
      have hxinv2 : (x i)⁻¹ ^ 2 = (z i)⁻¹ := by rw [inv_pow]
      rw [hx2, hxinv2, pedersenVecCommit_add_smul, pedersenVecCommit_add_smul,
        pedersenVecCommit_add_comb, pedersenVecCommit_add_comb]
    rw [← hLPR, hfold i, pedersenVecCommit_folded_eq]
  cases hdiff : findSomeFin (fun i : Fin 4 =>
      if finFunNe (lhsA i) (A_rhs i) || finFunNe (lhsB i) (B_rhs i) ||
          !decide (lhsC i = C_rhs i) then
        some (DLogRelTuple.mk (fun t => lhsA i t - A_rhs i t)
          (fun t => lhsB i t - B_rhs i t) (lhsC i - C_rhs i))
      else none) with
  | some rel =>
    obtain ⟨i, hi⟩ := findSomeFin_eq_some _ rel hdiff
    split_ifs at hi with hcond
    cases hi
    have hne : lhsA i ≠ A_rhs i ∨ lhsB i ≠ B_rhs i ∨ lhsC i ≠ C_rhs i := by
      simp only [Bool.or_eq_true, finFunNe_eq_true_iff, Bool.not_eq_true',
        decide_eq_false_iff_not] at hcond
      rcases hcond with (hA | hB) | hC
      · exact Or.inl hA
      · exact Or.inr (Or.inl hB)
      · exact Or.inr (Or.inr hC)
    exact pedersenVecCommit_eq_implies_dlogRel g h u hne (hcompat i)
  | none =>
    rw [findSomeFin_eq_none] at hdiff
    have hA_eq : ∀ i : Fin 4, ∀ t, lhsA i t = A_rhs i t := by
      intro i t
      have hi := hdiff i
      split_ifs at hi with hcond
      have hfalse : (finFunNe (lhsA i) (A_rhs i) || finFunNe (lhsB i) (B_rhs i) ||
          !decide (lhsC i = C_rhs i)) = false := Bool.eq_false_iff.mpr hcond
      simp only [Bool.or_eq_false_iff, finFunNe_eq_false_iff] at hfalse
      exact congrFun hfalse.1.1 t
    have hB_eq : ∀ i : Fin 4, ∀ t, lhsB i t = B_rhs i t := by
      intro i t
      have hi := hdiff i
      split_ifs at hi with hcond
      have hfalse : (finFunNe (lhsA i) (A_rhs i) || finFunNe (lhsB i) (B_rhs i) ||
          !decide (lhsC i = C_rhs i)) = false := Bool.eq_false_iff.mpr hcond
      simp only [Bool.or_eq_false_iff, finFunNe_eq_false_iff] at hfalse
      exact congrFun hfalse.1.2 t
    have hC_eq : ∀ i : Fin 4, lhsC i = C_rhs i := by
      intro i
      have hi := hdiff i
      split_ifs at hi with hcond
      have hfalse : (finFunNe (lhsA i) (A_rhs i) || finFunNe (lhsB i) (B_rhs i) ||
          !decide (lhsC i = C_rhs i)) = false := Bool.eq_false_iff.mpr hcond
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at hfalse
      exact hfalse.2
    have ha_struct : ∀ j : Fin (2 ^ k),
        aL (leftHalf j) = 0 ∧ aP (leftHalf j) = aL (rightHalf j) ∧
        aR (leftHalf j) = aP (rightHalf j) ∧ aR (rightHalf j) = 0 := by
      intro j
      have hdeg3 : ∀ i : Fin 4,
          aL (leftHalf j) * z i ^ 3 +
          (aP (leftHalf j) - aL (rightHalf j)) * z i ^ 2 +
          (aR (leftHalf j) - aP (rightHalf j)) * z i +
          (-aR (rightHalf j)) = 0 := by
        intro i
        have h1 := hA_eq i (leftHalf j)
        have h2 := hA_eq i (rightHalf j)
        dsimp only [lhsA, A_rhs] at h1 h2
        rw [joinHalves_leftHalf] at h1
        rw [joinHalves_rightHalf] at h2
        have hzx : z i ^ 2 * ((x i)⁻¹ * a' i j) = z i * (x i * a' i j) := by
          have hx : x i ≠ 0 := hx0 i
          dsimp [z]; field_simp
        have hzi : z i ≠ 0 := pow_ne_zero 2 (hx0 i)
        have hzinv2 : z i ^ 2 * (z i)⁻¹ = z i := by field_simp
        have hzinv1 : z i * (z i)⁻¹ = 1 := mul_inv_cancel₀ hzi
        have hmul1 : z i ^ 2 * (z i * aL (leftHalf j) + aP (leftHalf j)) +
            z i * aR (leftHalf j) = z i ^ 2 * ((x i)⁻¹ * a' i j) := by
          have := congrArg (z i ^ 2 * ·) h1
          linear_combination this - aR (leftHalf j) * hzinv2
        have hmul2 : z i * (z i * aL (rightHalf j) + aP (rightHalf j)) +
            aR (rightHalf j) = z i * (x i * a' i j) := by
          have := congrArg (z i * ·) h2
          linear_combination this - aR (rightHalf j) * hzinv1
        linear_combination hmul1 - hmul2 + hzx
      obtain ⟨h0, h1, h2, h3⟩ := poly_deg3_zero_of_four_roots (fun i j hij => hxsq i j hij) hdeg3
      exact ⟨h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2, neg_eq_zero.mp h3⟩
    have hb_struct : ∀ j : Fin (2 ^ k),
        bL (rightHalf j) = 0 ∧ bP (rightHalf j) = bL (leftHalf j) ∧
        bR (rightHalf j) = bP (leftHalf j) ∧ bR (leftHalf j) = 0 := by
      intro j
      have hdeg3 : ∀ i : Fin 4,
          bL (rightHalf j) * z i ^ 3 +
          (bP (rightHalf j) - bL (leftHalf j)) * z i ^ 2 +
          (bR (rightHalf j) - bP (leftHalf j)) * z i +
          (-bR (leftHalf j)) = 0 := by
        intro i
        have h1 := hB_eq i (leftHalf j)
        have h2 := hB_eq i (rightHalf j)
        dsimp only [lhsB, B_rhs] at h1 h2
        rw [joinHalves_leftHalf] at h1
        rw [joinHalves_rightHalf] at h2
        have hzx : z i ^ 2 * ((x i)⁻¹ * b' i j) = z i * (x i * b' i j) := by
          have hx : x i ≠ 0 := hx0 i
          dsimp [z]; field_simp
        have hzi : z i ≠ 0 := pow_ne_zero 2 (hx0 i)
        have hzinv2 : z i ^ 2 * (z i)⁻¹ = z i := by field_simp
        have hzinv1 : z i * (z i)⁻¹ = 1 := mul_inv_cancel₀ hzi
        have hmul1 : z i * (z i * bL (leftHalf j) + bP (leftHalf j)) +
            bR (leftHalf j) = z i * (x i * b' i j) := by
          have := congrArg (z i * ·) h1
          linear_combination this - bR (leftHalf j) * hzinv1
        have hmul2 : z i ^ 2 * (z i * bL (rightHalf j) + bP (rightHalf j)) +
            z i * bR (rightHalf j) = z i ^ 2 * ((x i)⁻¹ * b' i j) := by
          have := congrArg (z i ^ 2 * ·) h2
          linear_combination this - bR (rightHalf j) * hzinv2
        linear_combination hmul2 - hmul1 + hzx
      obtain ⟨h0, h1, h2, h3⟩ := poly_deg3_zero_of_four_roots (fun i j hij => hxsq i j hij) hdeg3
      exact ⟨h0, sub_eq_zero.mp h1, sub_eq_zero.mp h2, neg_eq_zero.mp h3⟩
    have ha'_expr : ∀ i : Fin 4, ∀ j : Fin (2 ^ k),
        a' i j = x i * aP (leftHalf j) + (x i)⁻¹ * aP (rightHalf j) := by
      intro i j
      have h1 := hA_eq i (rightHalf j)
      dsimp only [lhsA, A_rhs] at h1
      rw [joinHalves_rightHalf] at h1
      obtain ⟨_, hPl, _, hRr⟩ := ha_struct j
      rw [← hPl, hRr, mul_zero, add_zero] at h1
      have hxi : x i ≠ 0 := hx0 i
      have hxz : z i * aP (leftHalf j) + aP (rightHalf j) = x i * a' i j := h1
      have hmul := congrArg ((x i)⁻¹ * ·) hxz
      dsimp [z] at hmul
      calc
        a' i j = (x i)⁻¹ * (x i * a' i j) := by field_simp
        _ = (x i)⁻¹ * (x i ^ 2 * aP (leftHalf j) + aP (rightHalf j)) := hmul.symm
        _ = x i * aP (leftHalf j) + (x i)⁻¹ * aP (rightHalf j) := by field_simp
    have hb'_expr : ∀ i : Fin 4, ∀ j : Fin (2 ^ k),
        b' i j = (x i)⁻¹ * bP (leftHalf j) + x i * bP (rightHalf j) := by
      intro i j
      have h1 := hB_eq i (leftHalf j)
      dsimp only [lhsB, B_rhs] at h1
      rw [joinHalves_leftHalf] at h1
      obtain ⟨_, hPr, _, hRr⟩ := hb_struct j
      rw [← hPr, hRr, mul_zero, add_zero] at h1
      have hxi : x i ≠ 0 := hx0 i
      have hxz : z i * bP (rightHalf j) + bP (leftHalf j) = x i * b' i j := h1
      have hmul := congrArg ((x i)⁻¹ * ·) hxz
      dsimp [z] at hmul
      calc
        b' i j = (x i)⁻¹ * (x i * b' i j) := by field_simp
        _ = (x i)⁻¹ * (x i ^ 2 * bP (rightHalf j) + bP (leftHalf j)) := hmul.symm
        _ = (x i)⁻¹ * bP (leftHalf j) + x i * bP (rightHalf j) := by field_simp; ring
    let K₂ : F := ∑ j : Fin (2 ^ k), aP (leftHalf j) * bP (rightHalf j)
    let K₀ : F := ∑ j : Fin (2 ^ k), aP (rightHalf j) * bP (leftHalf j)
    let K₁ : F := vecInner aP bP
    have hK₁_eq : K₁ = (∑ j : Fin (2 ^ k), aP (leftHalf j) * bP (leftHalf j)) +
        ∑ j : Fin (2 ^ k), aP (rightHalf j) * bP (rightHalf j) := by
      dsimp only [K₁]
      rw [vecInner_def]
      exact sum_pow_two_succ (fun i => aP i * bP i)
    have hC_poly : ∀ i : Fin 3,
        (cL - K₂) * z i.castSucc ^ 2 + (cP - K₁) * z i.castSucc + (cR - K₀) = 0 := by
      intro i
      have hi := hC_eq i.castSucc
      have hrhs : C_rhs i.castSucc = z i.castSucc * K₂ + K₁ + (z i.castSucc)⁻¹ * K₀ := by
        dsimp only [C_rhs]
        rw [vecInner_def]
        have hterm : ∀ j : Fin (2 ^ k),
            a' i.castSucc j * b' i.castSucc j =
              z i.castSucc * (aP (leftHalf j) * bP (rightHalf j)) +
              (aP (leftHalf j) * bP (leftHalf j) + aP (rightHalf j) * bP (rightHalf j)) +
              (z i.castSucc)⁻¹ * (aP (rightHalf j) * bP (leftHalf j)) := by
          intro j
          rw [ha'_expr i.castSucc j, hb'_expr i.castSucc j]
          have hxi : x i.castSucc ≠ 0 := hx0 i.castSucc
          dsimp [z]
          field_simp
          ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hK₁_eq]
      have hzi : z i.castSucc ≠ 0 := pow_ne_zero 2 (hx0 i.castSucc)
      have hzinv1 : z i.castSucc * (z i.castSucc)⁻¹ = 1 := mul_inv_cancel₀ hzi
      have hsub : z i.castSucc * (lhsC i.castSucc - C_rhs i.castSucc) = 0 := by
        rw [hi, sub_self, mul_zero]
      dsimp only [lhsC] at hsub
      rw [hrhs] at hsub
      linear_combination hsub - (cR - K₀) * hzinv1
    have hz3 : ∀ i j : Fin 3, i ≠ j → z i.castSucc ≠ z j.castSucc := fun i j hij =>
      hxsq i.castSucc j.castSucc (Fin.castSucc_inj.ne.mpr hij)
    obtain ⟨_, hcP, _⟩ := poly_deg2_zero_of_three_roots hz3 hC_poly
    have hcP_eq : cP = vecInner aP bP := sub_eq_zero.mp hcP
    rw [hP_eq]
    change pedersenVecCommit g h aP bP + cP • u =
      pedersenVecCommit g h aP bP + vecInner aP bP • u
    rw [hcP_eq]

/-- **Computable tree extractor for recursive `INNERPRODUCT` (Algorithm 3)**: operates purely on
transcript field elements over `[Field F] [DecidableEq F]` (parametric in `G`, with no group
operations, `Fintype G`, `DecidableEq G`, or `Classical.choice`) and returns either witness vectors
`(a, b)` or a concrete `DLogRelTuple`. -/
@[expose] def ipaVerifyExtract {F G : Type*} [Field F] [DecidableEq F] :
    ∀ {k : ℕ}, IpaExtractTree G F k →
      Sum ((Fin (2 ^ k) → F) × (Fin (2 ^ k) → F)) (DLogRelTuple (Fin (2 ^ k)) F)
  | 0, .base a b => Sum.inl (fun _ => a, fun _ => b)
  | _ + 1, .step _L _R x sub =>
    let subRes := fun i => ipaVerifyExtract (sub i)
    match findSomeFin fun i : Fin 4 =>
      match subRes i with
      | Sum.inr rel => some (rel.unfold (x i))
      | Sum.inl _ => none with
    | some rel => Sum.inr rel
    | none =>
      let a' := fun i => match subRes i with | Sum.inl ab => ab.1 | Sum.inr _ => 0
      let b' := fun i => match subRes i with | Sum.inl ab => ab.2 | Sum.inr _ => 0
      ipaVerifyStep x a' b'

/-- **Tree-extraction soundness of recursive `INNERPRODUCT` (Algorithm 3)**: on any valid
`4`-branching accepting transcript tree of depth `k`, `ipaVerifyExtract` either extracts vectors
`(a, b)` satisfying `P = g^a h^b u^{⟨a, b⟩}` or returns a valid `DLogRelTuple` for `(g, h, u)`. -/
theorem ipaVerify_tree_extract {F G : Type*} [Field F] [DecidableEq F]
    [AddCommGroup G] [Module F G] :
    ∀ {k : ℕ} (g h : Fin (2 ^ k) → G) (u P : G) (tr : IpaExtractTree G F k),
      tr.Valid g h u P →
      match ipaVerifyExtract tr with
      | Sum.inl (a, b) => P = pedersenVecCommit g h a b + vecInner a b • u
      | Sum.inr rel => rel.Valid g h u
  | 0, g, h, u, P, .base a b, hvalid => by
    change P = pedersenVecCommit g h (fun _ => a) (fun _ => b) +
      vecInner (fun _ => a) (fun _ => b) • u
    rw [hvalid, pedersenVecCommit_def, vectorCommit_def, vectorCommit_def, vecInner_def]
    simp only [sum_fin_pow_zero']
  | k + 1, g, h, u, P, .step L R x sub, ⟨hx0, hxsq, hsub⟩ => by
    set subRes := fun i : Fin 4 => ipaVerifyExtract (sub i)
    have hstep : ipaVerifyExtract (IpaExtractTree.step L R x sub) =
        match findSomeFin (fun i : Fin 4 =>
          match subRes i with
          | Sum.inr rel => some (rel.unfold (x i))
          | Sum.inl _ => none) with
        | some rel => Sum.inr rel
        | none =>
          ipaVerifyStep x
            (fun i => match subRes i with | Sum.inl ab => ab.1 | Sum.inr _ => 0)
            (fun i => match subRes i with | Sum.inl ab => ab.2 | Sum.inr _ => 0) := rfl
    rw [hstep]
    cases hchild : findSomeFin (fun i : Fin 4 =>
        match subRes i with
        | Sum.inr rel => some (rel.unfold (x i))
        | Sum.inl _ => none) with
    | some rel =>
      obtain ⟨i, hi⟩ := findSomeFin_eq_some _ rel hchild
      have hih := ipaVerify_tree_extract (ipaFoldG g (x i)) (ipaFoldH h (x i)) u
        (ipaFoldP P L R (x i)) (sub i) (hsub i)
      cases hri : subRes i with
      | inl ab =>
        rw [hri] at hi
        cases hi
      | inr rel' =>
        rw [hri] at hi
        cases hi
        change match subRes i with
          | Sum.inl (a, b) =>
            ipaFoldP P L R (x i) =
              pedersenVecCommit (ipaFoldG g (x i)) (ipaFoldH h (x i)) a b + vecInner a b • u
          | Sum.inr r => r.Valid (ipaFoldG g (x i)) (ipaFoldH h (x i)) u at hih
        rw [hri] at hih
        exact DLogRelTuple.Valid_unfold (hx0 i) hih
    | none =>
      dsimp only
      rw [findSomeFin_eq_none] at hchild
      let a' : Fin 4 → Fin (2 ^ k) → F := fun i =>
        match subRes i with
        | Sum.inl ab => ab.1
        | Sum.inr _ => 0
      let b' : Fin 4 → Fin (2 ^ k) → F := fun i =>
        match subRes i with
        | Sum.inl ab => ab.2
        | Sum.inr _ => 0
      have hfold : ∀ i : Fin 4,
          ipaFoldP P L R (x i) =
            pedersenVecCommit (ipaFoldG g (x i)) (ipaFoldH h (x i)) (a' i) (b' i) +
              vecInner (a' i) (b' i) • u := by
        intro i
        have hih := ipaVerify_tree_extract (ipaFoldG g (x i)) (ipaFoldH h (x i)) u
          (ipaFoldP P L R (x i)) (sub i) (hsub i)
        have hni := hchild i
        cases hri : subRes i with
        | inr rel' =>
          rw [hri] at hni
          cases hni
        | inl ab =>
          change match subRes i with
            | Sum.inl (a, b) =>
              ipaFoldP P L R (x i) =
                pedersenVecCommit (ipaFoldG g (x i)) (ipaFoldH h (x i)) a b + vecInner a b • u
            | Sum.inr r => r.Valid (ipaFoldG g (x i)) (ipaFoldH h (x i)) u at hih
          rw [hri] at hih
          dsimp [a', b']
          rw [hri]
          exact hih
      have hs := ipaVerifyStep_sound g h u P L R x hx0 hxsq a' b' hfold
      cases hst : ipaVerifyStep x
          (fun i => match subRes i with | Sum.inl ab => ab.1 | Sum.inr _ => 0)
          (fun i => match subRes i with | Sum.inl ab => ab.2 | Sum.inr _ => 0) with
      | inl ab =>
        have hst' : ipaVerifyStep x a' b' = Sum.inl ab := hst
        rw [hst'] at hs
        exact hs
      | inr rel =>
        have hst' : ipaVerifyStep x a' b' = Sum.inr rel := hst
        rw [hst'] at hs
        exact hs

/-- **Computable outer extractor for Algorithm 3 (`main.tex:576-612`)**: given claimed inner
product `c`, outer scaling challenges `x₀, x₀'`, and two depth-`k` extraction trees, returns
either witness vectors `(a, b)` or a concrete `DLogRelTuple`. -/
@[expose] def ipaProtocolExtract {F G : Type*} [Field F] [DecidableEq F] {k : ℕ}
    (c x₀ x₀' : F) (tr₁ tr₂ : IpaExtractTree G F k) :
    Sum ((Fin (2 ^ k) → F) × (Fin (2 ^ k) → F)) (DLogRelTuple (Fin (2 ^ k)) F) :=
  match ipaVerifyExtract tr₁ with
  | Sum.inr rel₁ => Sum.inr (rel₁.scaleU x₀)
  | Sum.inl (a₁, b₁) =>
    match ipaVerifyExtract tr₂ with
    | Sum.inr rel₂ => Sum.inr (rel₂.scaleU x₀')
    | Sum.inl (a₂, b₂) =>
      let c₁ := (vecInner a₁ b₁ - c) * x₀
      let c₂ := (vecInner a₂ b₂ - c) * x₀'
      if finFunNe a₁ a₂ || finFunNe b₁ b₂ || !decide (c₁ = c₂) then
        Sum.inr ⟨fun t => a₁ t - a₂ t, fun t => b₁ t - b₂ t, c₁ - c₂⟩
      else
        Sum.inl (a₁, b₁)

/-- **Tree-extraction soundness of Algorithm 3 (`main.tex:576-612`)**:
given two distinct nonzero outer scaling challenges `x₀ ≠ x₀'` with valid depth-`k` extraction trees
for `(g, h, x₀ • u, P + c • (x₀ • u))` and `(g, h, x₀' • u, P + c • (x₀' • u))`,
`ipaProtocolExtract` either extracts `(a, b)` satisfying `P = g^a h^b` and `c = ⟨a, b⟩`, or returns
a valid `DLogRelTuple` among `(g, h, u)`. -/
theorem ipa_protocol_tree_extract {F G : Type*} [Field F] [DecidableEq F] [AddCommGroup G]
    [Module F G] {k : ℕ} (g h : Fin (2 ^ k) → G) (u P : G) (c : F)
    {x₀ x₀' : F} (hx₀ : x₀ ≠ 0) (hx₀' : x₀' ≠ 0) (hne : x₀ ≠ x₀')
    (tr₁ tr₂ : IpaExtractTree G F k)
    (htr₁ : tr₁.Valid g h (x₀ • u) (P + c • (x₀ • u)))
    (htr₂ : tr₂.Valid g h (x₀' • u) (P + c • (x₀' • u))) :
    match ipaProtocolExtract c x₀ x₀' tr₁ tr₂ with
    | Sum.inl (a, b) => P = pedersenVecCommit g h a b ∧ c = vecInner a b
    | Sum.inr rel => rel.Valid g h u := by
  dsimp only [ipaProtocolExtract]
  have hih₁ := ipaVerify_tree_extract g h (x₀ • u) (P + c • (x₀ • u)) tr₁ htr₁
  cases hr₁ : ipaVerifyExtract tr₁ with
  | inr rel₁ =>
    rw [hr₁] at hih₁
    exact DLogRelTuple.Valid_scaleU hx₀ hih₁
  | inl ab₁ =>
    rw [hr₁] at hih₁
    rcases ab₁ with ⟨a₁, b₁⟩
    dsimp only at hih₁ ⊢
    have hih₂ := ipaVerify_tree_extract g h (x₀' • u) (P + c • (x₀' • u)) tr₂ htr₂
    cases hr₂ : ipaVerifyExtract tr₂ with
    | inr rel₂ =>
      rw [hr₂] at hih₂
      exact DLogRelTuple.Valid_scaleU hx₀' hih₂
    | inl ab₂ =>
      rw [hr₂] at hih₂
      rcases ab₂ with ⟨a₂, b₂⟩
      dsimp only at hih₂ ⊢
      have hP₁ : P = pedersenVecCommit g h a₁ b₁ + ((vecInner a₁ b₁ - c) * x₀) • u := by
        calc
          P = P + c • (x₀ • u) - c • (x₀ • u) := (add_sub_cancel_right P _).symm
          _ = pedersenVecCommit g h a₁ b₁ + (vecInner a₁ b₁ • (x₀ • u) - c • (x₀ • u)) := by
                rw [hih₁]; abel
          _ = pedersenVecCommit g h a₁ b₁ + ((vecInner a₁ b₁ - c) * x₀) • u := by
                rw [← sub_smul, mul_smul]
      have hP₂ : P = pedersenVecCommit g h a₂ b₂ + ((vecInner a₂ b₂ - c) * x₀') • u := by
        calc
          P = P + c • (x₀' • u) - c • (x₀' • u) := (add_sub_cancel_right P _).symm
          _ = pedersenVecCommit g h a₂ b₂ + (vecInner a₂ b₂ • (x₀' • u) - c • (x₀' • u)) := by
                rw [hih₂]; abel
          _ = pedersenVecCommit g h a₂ b₂ + ((vecInner a₂ b₂ - c) * x₀') • u := by
                rw [← sub_smul, mul_smul]
      split_ifs with hcond
      · have hne' : a₁ ≠ a₂ ∨ b₁ ≠ b₂ ∨
            (vecInner a₁ b₁ - c) * x₀ ≠ (vecInner a₂ b₂ - c) * x₀' := by
          simp only [Bool.or_eq_true, finFunNe_eq_true_iff, Bool.not_eq_true',
            decide_eq_false_iff_not] at hcond
          rcases hcond with (ha | hb) | hc
          · exact Or.inl ha
          · exact Or.inr (Or.inl hb)
          · exact Or.inr (Or.inr hc)
        exact pedersenVecCommit_eq_implies_dlogRel g h u hne' (hP₁.symm.trans hP₂)
      · have hfalse : (finFunNe a₁ a₂ || finFunNe b₁ b₂ ||
            !decide ((vecInner a₁ b₁ - c) * x₀ = (vecInner a₂ b₂ - c) * x₀')) =
            false := Bool.eq_false_iff.mpr hcond
        simp only [Bool.or_eq_false_iff, finFunNe_eq_false_iff, Bool.not_eq_false',
          decide_eq_true_eq] at hfalse
        rcases hfalse with ⟨⟨ha, hb⟩, hc⟩
        rw [← ha, ← hb] at hc
        have hdiff : (vecInner a₁ b₁ - c) * (x₀ - x₀') = 0 := by linear_combination hc
        have hcx : vecInner a₁ b₁ - c = 0 :=
          (mul_eq_zero.mp hdiff).resolve_right (sub_ne_zero.mpr hne)
        have hc_eq : c = vecInner a₁ b₁ := (sub_eq_zero.mp hcx).symm
        rw [hc_eq, sub_self, zero_mul, zero_smul, add_zero] at hP₁
        exact ⟨hP₁, hc_eq⟩

/-- **Computable extractor for Algorithm 2 (`main.tex:615-629`)**: returns `none` when the
extracted opening matches `a₀ ∘ e.symm` and `mleBasisVec z ∘ e.symm` (forcing `val = eval z
(mle a₀)`), or `some rel` with an explicit `DLogRelTuple`. -/
@[expose] def polyCommitExtract {v : ℕ} {F G : Type*} [Field F] [DecidableEq F]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (a₀ : (Fin v → Bool) → F) (z : Fin v → F) (val : F)
    (x₀ x₀' : F) (tr₁ tr₂ : IpaExtractTree G F v) : Option (DLogRelTuple (Fin (2 ^ v)) F) :=
  match ipaProtocolExtract val x₀ x₀' tr₁ tr₂ with
  | Sum.inr rel => some rel
  | Sum.inl (a_vec, b_vec) =>
    if finFunNe a_vec (a₀ ∘ e.symm) || finFunNe b_vec (mleBasisVec z ∘ e.symm) then
      some ⟨a_vec - (a₀ ∘ e.symm), b_vec - (mleBasisVec z ∘ e.symm), 0⟩
    else
      none

/-- **Tree-extraction soundness of Algorithm 2 (`main.tex:615-629`)**:
given a commitment `P₁ = g^{a₀}` to a `v`-variate multilinear polynomial `mle a₀`, evaluation
point `z`, claimed value `val`, and two distinct nonzero outer challenges `x₀ ≠ x₀'` with valid
IPA extraction trees for opening `(P₁ + h^b, val)`, `polyCommitExtract` returns either `none` (and
then `val = MvPolynomial.eval z (mle a₀)`) or `some rel` with `rel.Valid g h u`. -/
theorem polyCommit_tree_extract {v : ℕ} {F G : Type*} [Field F] [DecidableEq F]
    [AddCommGroup G] [Module F G]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v))
    (g h : Fin (2 ^ v) → G) (u P₁ : G) (a₀ : (Fin v → Bool) → F)
    (hP₁ : P₁ = vectorCommit g (a₀ ∘ e.symm)) (z : Fin v → F) (val : F)
    {x₀ x₀' : F} (hx₀ : x₀ ≠ 0) (hx₀' : x₀' ≠ 0) (hne : x₀ ≠ x₀')
    (tr₁ tr₂ : IpaExtractTree G F v)
    (htr₁ : tr₁.Valid g h (x₀ • u)
      (polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm) + val • (x₀ • u)))
    (htr₂ : tr₂.Valid g h (x₀' • u)
      (polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm) + val • (x₀' • u))) :
    match polyCommitExtract e a₀ z val x₀ x₀' tr₁ tr₂ with
    | none => val = MvPolynomial.eval z (mle a₀)
    | some rel => rel.Valid g h u := by
  let P := polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm)
  have hipa := ipa_protocol_tree_extract g h u P val hx₀ hx₀' hne tr₁ tr₂ htr₁ htr₂
  dsimp only [polyCommitExtract]
  cases hr : ipaProtocolExtract val x₀ x₀' tr₁ tr₂ with
  | inr rel =>
    rw [hr] at hipa
    exact hipa
  | inl ab =>
    rw [hr] at hipa
    rcases ab with ⟨a_vec, b_vec⟩
    dsimp only at hipa ⊢
    rcases hipa with ⟨hP, hval⟩
    have hP_honest : P = pedersenVecCommit g h (a₀ ∘ e.symm) (mleBasisVec z ∘ e.symm) := by
      dsimp only [P]
      rw [polyCommitOpenP_def, hP₁, pedersenVecCommit_def]
    split_ifs with hcond
    · have hne' : a_vec ≠ a₀ ∘ e.symm ∨ b_vec ≠ mleBasisVec z ∘ e.symm ∨ (0 : F) ≠ 0 := by
        simp only [Bool.or_eq_true, finFunNe_eq_true_iff] at hcond
        rcases hcond with ha | hb
        · exact Or.inl ha
        · exact Or.inr (Or.inl hb)
      have hcomm : pedersenVecCommit g h a_vec b_vec + (0 : F) • u =
          pedersenVecCommit g h (a₀ ∘ e.symm) (mleBasisVec z ∘ e.symm) + (0 : F) • u := by
        rw [zero_smul, add_zero, add_zero, ← hP, hP_honest]
      simpa only [DLogRelTuple.Valid, sub_zero] using
        pedersenVecCommit_eq_implies_dlogRel g h u hne' hcomm
    · have hfalse : (finFunNe a_vec (a₀ ∘ e.symm) || finFunNe b_vec (mleBasisVec z ∘ e.symm)) =
          false := Bool.eq_false_iff.mpr hcond
      simp only [Bool.or_eq_false_iff, finFunNe_eq_false_iff] at hfalse
      rw [hval, hfalse.1, hfalse.2, polyCommit_eval_eq_inner]
      exact vecInner_equiv e.symm a₀ (mleBasisVec z)

/-- Computable `DLogRelTuple` extractor for a false Algorithm 2 opening claim. -/
@[expose] def polyCommitFalseOpeningExtract {v : ℕ} {F G : Type*} [Field F] [DecidableEq F]
    (e : (Fin v → Bool) ≃ Fin (2 ^ v)) (a₀ : (Fin v → Bool) → F) (z : Fin v → F) (val : F)
    (x₀ x₀' : F) (tr₁ tr₂ : IpaExtractTree G F v) : DLogRelTuple (Fin (2 ^ v)) F :=
  (polyCommitExtract e a₀ z val x₀ x₀' tr₁ tr₂).getD ⟨0, 0, 0⟩

/-- Contrapositive form of `polyCommit_tree_extract`: any accepting extraction tree for a false
evaluation claim `val ≠ MvPolynomial.eval z (mle a₀)` yields a valid `DLogRelTuple` via
`polyCommitFalseOpeningExtract`. -/
theorem polyCommit_false_opening_implies_dlogRel {v : ℕ} {F G : Type*} [Field F] [DecidableEq F]
    [AddCommGroup G] [Module F G] (e : (Fin v → Bool) ≃ Fin (2 ^ v))
    (g h : Fin (2 ^ v) → G) (u P₁ : G) (a₀ : (Fin v → Bool) → F)
    (hP₁ : P₁ = vectorCommit g (a₀ ∘ e.symm)) (z : Fin v → F) (val : F)
    (hfalse : val ≠ MvPolynomial.eval z (mle a₀))
    {x₀ x₀' : F} (hx₀ : x₀ ≠ 0) (hx₀' : x₀' ≠ 0) (hne : x₀ ≠ x₀')
    (tr₁ tr₂ : IpaExtractTree G F v)
    (htr₁ : tr₁.Valid g h (x₀ • u)
      (polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm) + val • (x₀ • u)))
    (htr₂ : tr₂.Valid g h (x₀' • u)
      (polyCommitOpenP P₁ h (mleBasisVec z ∘ e.symm) + val • (x₀' • u))) :
    (polyCommitFalseOpeningExtract e a₀ z val x₀ x₀' tr₁ tr₂).Valid g h u := by
  have htree := polyCommit_tree_extract e g h u P₁ a₀ hP₁ z val hx₀ hx₀' hne tr₁ tr₂ htr₁ htr₂
  dsimp only [polyCommitFalseOpeningExtract]
  cases hres : polyCommitExtract e a₀ z val x₀ x₀' tr₁ tr₂ with
  | none =>
    rw [hres] at htree
    exact absurd htree hfalse
  | some rel =>
    rw [hres] at htree
    exact htree

/-- Rescaling the `h` generators by nonzero scalars preserves non-trivial discrete-logarithm
relations. -/
theorem isNonTrivialDLogRel_scale_h {ι F G : Type*} [Fintype ι] [Field F] [AddCommGroup G]
    [Module F G] (g h : ι → G) (u : G) (c : ι → F) (hc : ∀ i, c i ≠ 0)
    {α β : ι → F} {γ : F}
    (hrel : IsNonTrivialDLogRel g (fun i => c i • h i) u α β γ) :
    IsNonTrivialDLogRel g h u α (fun i => c i * β i) γ := by
  refine ⟨?_, ?_⟩
  · rcases hrel.1 with hα | hβ | hγ
    · exact Or.inl hα
    · refine Or.inr (Or.inl fun h0 => hβ ?_)
      funext i
      have hi := congrFun h0 i
      exact (mul_eq_zero.mp hi).resolve_left (hc i)
    · exact Or.inr (Or.inr hγ)
  · have hsum : vectorCommit (fun i => c i • h i) β = vectorCommit h (fun i => c i * β i) := by
      simp only [vectorCommit_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_comm, mul_smul]
    simpa only [IsNonTrivialDLogRel, pedersenVecCommit_def, hsum] using hrel.2

theorem DLogRelTuple.Valid_scaleH {ι F G : Type*} [Fintype ι] [Field F] [AddCommGroup G]
    [Module F G] {g h : ι → G} {u : G} {c : ι → F} (hc : ∀ i, c i ≠ 0)
    {rel : DLogRelTuple ι F} (hrel : rel.Valid g (fun i => c i • h i) u) :
    (rel.scaleH c).Valid g h u :=
  isNonTrivialDLogRel_scale_h g h u c hc hrel

end Papers.arxiv_2505_17623
