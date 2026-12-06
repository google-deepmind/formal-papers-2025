module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil Thapen, "On the consistency of
   stronger lower bounds for NEXP", arXiv:2504.03320, https://arxiv.org/abs/2504.03320, DOI:
   https://doi.org/10.46298/lmcs-21(4:23)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03320.SwitchingLemma
public import Papers.arxiv_2504_03320.Syntax
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# PHP decision-tree forcing for bounded formulas in `ℕ`

This module builds the finitary (`ℕ`-level) tree-forcing engine on top of the PHP switching
lemma (`SwitchingLemma.lean`):
- Boolean grafting `PHPTree.impTree` for implication (depth additive, zero switching cost).
- Relativized bounded arithmetic formulas `RelFormula n` ($\Sigma^b_\infty(R, \vec U)$) with
  one generic PHP oracle `R` and countably many standard oracles `U_k`.
- Growth bounds `BATerm.eval_lt_pow2` and `exists_poly_lt_pow2_div`.
- Structural tree representation `TreeRep d φ m U ρ v T` and its inductive existence theorem
  `exists_treeRep_family` over all tuples in `[0, 2^(n^k))^arity`.
- Binary search induction forcing lemma `binary_search_forcing` for
  $\Sigma^b_\infty(R, \vec U)$-IND.
-/

public section

namespace Papers.arxiv_2504_03320

open Finset PMatch

/-! ## Tree boolean operations (`impTree` and `neg`) -/

namespace PMatch.PHPTree

variable {m : ℕ}

theorem reachesLeaf_leaf_iff {b₁ b₂ : Bool} {τ : PMatch m} :
    (PHPTree.leaf b₁).ReachesLeaf τ b₂ ↔ b₁ = b₂ := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .leaf

/-- Graft `T₂` onto every `true` leaf of `T₁`, and `leaf true` onto every `false` leaf of `T₁`. -/
@[expose] def impTree : PHPTree m → PHPTree m → PHPTree m
  | leaf false, _ => leaf true
  | leaf true, T₂ => T₂
  | queryPigeon p ch, T₂ => queryPigeon p fun h => (ch h).impTree T₂
  | queryHole h ch, T₂ => queryHole h fun p => (ch p).impTree T₂

theorem depth_impTree_le (T₁ T₂ : PHPTree m) : (T₁.impTree T₂).depth ≤ T₁.depth + T₂.depth := by
  induction T₁ with
  | leaf b => cases b <;> simp [impTree, depth_leaf]
  | queryPigeon p ch ih =>
    simp only [impTree, depth_queryPigeon]
    have hsup : univ.sup (fun h => ((ch h).impTree T₂).depth) ≤
        univ.sup (fun h => (ch h).depth) + T₂.depth := by
      refine Finset.sup_le fun h _ => ?_
      have h1 := ih h
      have h2 := Finset.le_sup (f := fun x => (ch x).depth) (mem_univ h)
      omega
    omega
  | queryHole h ch ih =>
    simp only [impTree, depth_queryHole]
    have hsup : univ.sup (fun p => ((ch p).impTree T₂).depth) ≤
        univ.sup (fun p => (ch p).depth) + T₂.depth := by
      refine Finset.sup_le fun p _ => ?_
      have h1 := ih p
      have h2 := Finset.le_sup (f := fun x => (ch x).depth) (mem_univ p)
      omega
    omega

theorem reachesLeaf_impTree_true (T₁ T₂ : PHPTree m) (τ : PMatch m) :
    (T₁.impTree T₂).ReachesLeaf τ true → T₁.ReachesLeaf τ false ∨ T₂.ReachesLeaf τ true := by
  induction T₁ with
  | leaf b =>
    cases b with
    | false => intro _; exact Or.inl .leaf
    | true => intro hr; exact Or.inr hr
  | queryPigeon p ch ih =>
    intro hr
    cases hr with
    | queryPigeon hp hr' =>
      rcases ih _ hr' with h1 | h2
      · exact Or.inl (.queryPigeon hp h1)
      · exact Or.inr h2
  | queryHole h ch ih =>
    intro hr
    cases hr with
    | queryHole hp hr' =>
      rcases ih _ hr' with h1 | h2
      · exact Or.inl (.queryHole hp h1)
      · exact Or.inr h2

theorem reachesLeaf_impTree_false (T₁ T₂ : PHPTree m) (τ : PMatch m) :
    (T₁.impTree T₂).ReachesLeaf τ false → T₁.ReachesLeaf τ true ∧ T₂.ReachesLeaf τ false := by
  induction T₁ with
  | leaf b =>
    cases b with
    | false => intro hr; cases hr
    | true => intro hr; exact ⟨.leaf, hr⟩
  | queryPigeon p ch ih =>
    intro hr
    cases hr with
    | queryPigeon hp hr' =>
      rcases ih _ hr' with ⟨h1, h2⟩
      exact ⟨.queryPigeon hp h1, h2⟩
  | queryHole h ch ih =>
    intro hr
    cases hr with
    | queryHole hp hr' =>
      rcases ih _ hr' with ⟨h1, h2⟩
      exact ⟨.queryHole hp h1, h2⟩

theorem depth_neg_eq (T : PHPTree m) : T.neg.depth = T.depth := by
  induction T with
  | leaf b => cases b <;> rfl
  | queryPigeon p ch ih => simp [neg_queryPigeon, depth_queryPigeon, ih]
  | queryHole h ch ih => simp [neg_queryHole, depth_queryHole, ih]

end PMatch.PHPTree

/-! ## Relativized bounded formulas $\Sigma^b_\infty(R, \vec U)$ -/

/-- Bounded arithmetic formulas with `n` free number variables, one generic PHP oracle `R`,
and countably many standard oracles `U k`. -/
inductive RelFormula : ℕ → Type
  | eq {n : ℕ} : BATerm n → BATerm n → RelFormula n
  | le {n : ℕ} : BATerm n → BATerm n → RelFormula n
  | memU {n : ℕ} : ℕ → BATerm n → RelFormula n
  | memR {n : ℕ} : BATerm n → RelFormula n
  | bot {n : ℕ} : RelFormula n
  | imp {n : ℕ} : RelFormula n → RelFormula n → RelFormula n
  | bAllNum {n : ℕ} : BATerm n → RelFormula (n + 1) → RelFormula n
  deriving DecidableEq

namespace RelFormula

universe u v

/-- Tarski evaluation of a `RelFormula` in a number-sort structure with oracles `U` and `R`. -/
@[expose] def eval {N : Type u} {S : Type v} (M : TwoSortedStruct N S)
    (U : ℕ → N → Prop) (R : N → Prop) : ∀ {n : ℕ}, (Fin n → N) → RelFormula n → Prop
  | _, v, eq t₁ t₂ => t₁.eval M v = t₂.eval M v
  | _, v, le t₁ t₂ => M.le (t₁.eval M v) (t₂.eval M v)
  | _, v, memU k t => U k (t.eval M v)
  | _, v, memR t => R (t.eval M v)
  | _, _, bot => False
  | _, v, imp φ ψ => φ.eval M U R v → ψ.eval M U R v
  | _, v, bAllNum bnd ψ =>
      ∀ a : N, (M.le a (bnd.eval M v) ∧ a ≠ bnd.eval M v) → ψ.eval M U R (Fin.cons a v)

theorem eval_eq {N : Type u} {S : Type v} (M : TwoSortedStruct N S)
    (U : ℕ → N → Prop) (R : N → Prop) {n : ℕ} (v : Fin n → N) (t₁ t₂ : BATerm n) :
    (RelFormula.eq t₁ t₂).eval M U R v ↔ t₁.eval M v = t₂.eval M v := by rfl

theorem eval_le {N : Type u} {S : Type v} (M : TwoSortedStruct N S)
    (U : ℕ → N → Prop) (R : N → Prop) {n : ℕ} (v : Fin n → N) (t₁ t₂ : BATerm n) :
    (RelFormula.le t₁ t₂).eval M U R v ↔ M.le (t₁.eval M v) (t₂.eval M v) := by rfl

theorem eval_memU {N : Type u} {S : Type v} (M : TwoSortedStruct N S)
    (U : ℕ → N → Prop) (R : N → Prop) {n : ℕ} (v : Fin n → N) (k : ℕ) (t : BATerm n) :
    (RelFormula.memU k t).eval M U R v ↔ U k (t.eval M v) := by rfl

theorem eval_memR {N : Type u} {S : Type v} (M : TwoSortedStruct N S)
    (U : ℕ → N → Prop) (R : N → Prop) {n : ℕ} (v : Fin n → N) (t : BATerm n) :
    (RelFormula.memR t).eval M U R v ↔ R (t.eval M v) := by rfl

theorem eval_bot {N : Type u} {S : Type v} (M : TwoSortedStruct N S)
    (U : ℕ → N → Prop) (R : N → Prop) {n : ℕ} (v : Fin n → N) :
    (RelFormula.bot (n := n)).eval M U R v ↔ False := by rfl

theorem eval_imp {N : Type u} {S : Type v} (M : TwoSortedStruct N S)
    (U : ℕ → N → Prop) (R : N → Prop) {n : ℕ} (v : Fin n → N) (φ ψ : RelFormula n) :
    (RelFormula.imp φ ψ).eval M U R v ↔ (φ.eval M U R v → ψ.eval M U R v) := by rfl

theorem eval_bAllNum {N : Type u} {S : Type v} (M : TwoSortedStruct N S)
    (U : ℕ → N → Prop) (R : N → Prop) {n : ℕ} (v : Fin n → N)
    (bnd : BATerm n) (ψ : RelFormula (n + 1)) :
    (RelFormula.bAllNum bnd ψ).eval M U R v ↔
      ∀ a : N, (M.le a (bnd.eval M v) ∧ a ≠ bnd.eval M v) → ψ.eval M U R (Fin.cons a v) :=
  by rfl

/-- Relabel free number variables in a `RelFormula`. -/
@[expose] def relabel {n n' : ℕ} (f : Fin n → Fin n') : RelFormula n → RelFormula n'
  | eq t₁ t₂ => eq (t₁.relabel f) (t₂.relabel f)
  | le t₁ t₂ => le (t₁.relabel f) (t₂.relabel f)
  | memU k t => memU k (t.relabel f)
  | memR t => memR (t.relabel f)
  | bot => bot
  | imp φ ψ => imp (φ.relabel f) (ψ.relabel f)
  | bAllNum bnd ψ => bAllNum (bnd.relabel f) (ψ.relabel (Formula.liftFin f))

theorem eval_relabel {N : Type u} {S : Type v} (M : TwoSortedStruct N S)
    (U : ℕ → N → Prop) (R : N → Prop) {n n' : ℕ} (f : Fin n → Fin n')
    (v : Fin n' → N) (φ : RelFormula n) :
    (φ.relabel f).eval M U R v ↔ φ.eval M U R (v ∘ f) := by
  induction φ generalizing n' with
  | eq t₁ t₂ => simp [relabel, eval, BATerm.eval_relabel]
  | le t₁ t₂ => simp [relabel, eval, BATerm.eval_relabel]
  | memU k t => simp [relabel, eval, BATerm.eval_relabel]
  | memR t => simp [relabel, eval, BATerm.eval_relabel]
  | bot => rfl
  | imp φ ψ ih₁ ih₂ => simp [relabel, eval, ih₁, ih₂]
  | bAllNum bnd ψ ih =>
    simp only [relabel, eval, BATerm.eval_relabel]
    refine forall_congr' fun a => imp_congr_right fun _ => ?_
    rw [ih]
    have hc : Fin.cons a v ∘ Formula.liftFin f = Fin.cons a (v ∘ f) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp [Formula.liftFin_zero, Formula.liftFin_succ]
    rw [hc]

/-- Substitute terms for free number variables in a `RelFormula`. -/
@[expose] def substNum {n n' : ℕ} (σ : Fin n → BATerm n') : RelFormula n → RelFormula n'
  | eq t₁ t₂ => eq (t₁.subst σ) (t₂.subst σ)
  | le t₁ t₂ => le (t₁.subst σ) (t₂.subst σ)
  | memU k t => memU k (t.subst σ)
  | memR t => memR (t.subst σ)
  | bot => bot
  | imp φ ψ => imp (φ.substNum σ) (ψ.substNum σ)
  | bAllNum bnd ψ => bAllNum (bnd.subst σ) (ψ.substNum (Formula.liftSubstNum σ))

theorem eval_substNum {N : Type u} {S : Type v} (M : TwoSortedStruct N S)
    (U : ℕ → N → Prop) (R : N → Prop) {n n' : ℕ} (σ : Fin n → BATerm n')
    (v : Fin n' → N) (φ : RelFormula n) :
    (φ.substNum σ).eval M U R v ↔ φ.eval M U R (fun i => (σ i).eval M v) := by
  induction φ generalizing n' with
  | eq t₁ t₂ => simp [substNum, eval, BATerm.eval_subst]
  | le t₁ t₂ => simp [substNum, eval, BATerm.eval_subst]
  | memU k t => simp [substNum, eval, BATerm.eval_subst]
  | memR t => simp [substNum, eval, BATerm.eval_subst]
  | bot => rfl
  | imp φ ψ ih₁ ih₂ => simp [substNum, eval, ih₁, ih₂]
  | bAllNum bnd ψ ih =>
    simp only [substNum, eval, BATerm.eval_subst]
    refine forall_congr' fun a => imp_congr_right fun _ => ?_
    rw [ih]
    have hc : (fun i => (Formula.liftSubstNum σ i).eval M (Fin.cons a v)) =
        Fin.cons a (fun i => (σ i).eval M v) := by
      ext i
      refine Fin.cases ?_ ?_ i <;> simp [Formula.liftSubstNum_zero, Formula.liftSubstNum_succ,
        BATerm.eval_var, BATerm.eval_weaken]
    rw [hc]

end RelFormula

/-! ## Pure-`ℕ` polynomial vs. exponential growth bounds -/

private theorem two_mul_pow_le_pow_add {n a b : ℕ} (hn : 2 ≤ n) (hb : 1 ≤ b) :
    2 * n ^ a ≤ n ^ (a + b) := by
  calc 2 * n ^ a ≤ n * n ^ a := Nat.mul_le_mul_right _ hn
    _ = n ^ (a + 1) := by rw [pow_succ, Nat.mul_comm]
    _ ≤ n ^ (a + b) := Nat.pow_le_pow_right (by omega) (by omega)

/-- Every bounded-arithmetic term `t` has a fixed exponent `c ≥ 1` such that on inputs
`< 2 ^ (n ^ k)` (with `n ≥ 2`, `k ≥ 1`), `t.eval StdModel v < 2 ^ (n ^ (c * k))`. -/
theorem bat_eval_lt_pow2 {arity : ℕ} (t : BATerm arity) :
    ∃ c : ℕ, 1 ≤ c ∧
      ∀ (n k : ℕ), 2 ≤ n → 1 ≤ k →
        ∀ v : Fin arity → ℕ, (∀ i, v i < 2 ^ (n ^ k)) →
          t.eval StdModel v < 2 ^ (n ^ (c * k)) := by
  induction t with
  | var i =>
    exact ⟨1, le_rfl, fun _ _ _ _ v hv => by simpa [BATerm.eval_var] using hv i⟩
  | zero =>
    refine ⟨1, le_rfl, fun n k hn hk _ _ => ?_⟩
    change 0 < 2 ^ (n ^ (1 * k))
    exact Nat.two_pow_pos _
  | one =>
    refine ⟨1, le_rfl, fun n k hn hk _ _ => ?_⟩
    change 1 < 2 ^ (n ^ (1 * k))
    have hpos : 1 ≤ n ^ (1 * k) := Nat.one_le_pow _ _ (by omega)
    calc 1 < 2 ^ 1 := by decide
      _ ≤ 2 ^ (n ^ (1 * k)) := Nat.pow_le_pow_right (by decide) hpos
  | add t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, hc₁, h₁⟩
    rcases ih₂ with ⟨c₂, hc₂, h₂⟩
    refine ⟨max c₁ c₂ + 1, by omega, fun n k hn hk v hv => ?_⟩
    change t₁.eval StdModel v + t₂.eval StdModel v < 2 ^ (n ^ ((max c₁ c₂ + 1) * k))
    have ha : t₁.eval StdModel v < 2 ^ (n ^ (max c₁ c₂ * k)) :=
      lt_of_lt_of_le (h₁ n k hn hk v hv)
        (Nat.pow_le_pow_right (by decide)
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right k (le_max_left _ _))))
    have hb : t₂.eval StdModel v < 2 ^ (n ^ (max c₁ c₂ * k)) :=
      lt_of_lt_of_le (h₂ n k hn hk v hv)
        (Nat.pow_le_pow_right (by decide)
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right k (le_max_right _ _))))
    have hexp : n ^ (max c₁ c₂ * k) + 1 ≤ n ^ ((max c₁ c₂ + 1) * k) := by
      have h1 : 1 ≤ n ^ (max c₁ c₂ * k) := Nat.one_le_pow _ _ (by omega)
      have h2 := two_mul_pow_le_pow_add (a := max c₁ c₂ * k) (b := k) hn hk
      rw [Nat.add_mul, one_mul]
      omega
    calc t₁.eval StdModel v + t₂.eval StdModel v
        < 2 ^ (n ^ (max c₁ c₂ * k)) + 2 ^ (n ^ (max c₁ c₂ * k)) := Nat.add_lt_add ha hb
      _ = 2 ^ (n ^ (max c₁ c₂ * k) + 1) := by rw [pow_succ, mul_two]
      _ ≤ 2 ^ (n ^ ((max c₁ c₂ + 1) * k)) := Nat.pow_le_pow_right (by decide) hexp
  | mul t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, hc₁, h₁⟩
    rcases ih₂ with ⟨c₂, hc₂, h₂⟩
    refine ⟨max c₁ c₂ + 1, by omega, fun n k hn hk v hv => ?_⟩
    change t₁.eval StdModel v * t₂.eval StdModel v < 2 ^ (n ^ ((max c₁ c₂ + 1) * k))
    have ha : t₁.eval StdModel v < 2 ^ (n ^ (max c₁ c₂ * k)) :=
      lt_of_lt_of_le (h₁ n k hn hk v hv)
        (Nat.pow_le_pow_right (by decide)
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right k (le_max_left _ _))))
    have hb : t₂.eval StdModel v < 2 ^ (n ^ (max c₁ c₂ * k)) :=
      lt_of_lt_of_le (h₂ n k hn hk v hv)
        (Nat.pow_le_pow_right (by decide)
          (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right k (le_max_right _ _))))
    have hexp : 2 * n ^ (max c₁ c₂ * k) ≤ n ^ ((max c₁ c₂ + 1) * k) := by
      rw [Nat.add_mul, one_mul]
      exact two_mul_pow_le_pow_add hn hk
    calc t₁.eval StdModel v * t₂.eval StdModel v
        < 2 ^ (n ^ (max c₁ c₂ * k)) * 2 ^ (n ^ (max c₁ c₂ * k)) :=
          Nat.mul_lt_mul_of_lt_of_lt ha hb
      _ = 2 ^ (2 * n ^ (max c₁ c₂ * k)) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ (n ^ ((max c₁ c₂ + 1) * k)) := Nat.pow_le_pow_right (by decide) hexp
  | half t ih =>
    rcases ih with ⟨c, hc, h⟩
    refine ⟨c, hc, fun n k hn hk v hv => ?_⟩
    change t.eval StdModel v / 2 < 2 ^ (n ^ (c * k))
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (h n k hn hk v hv)
  | len t ih =>
    rcases ih with ⟨c, hc, h⟩
    refine ⟨c, hc, fun n k hn hk v hv => ?_⟩
    change (t.eval StdModel v).size < 2 ^ (n ^ (c * k))
    have hle : (t.eval StdModel v).size ≤ t.eval StdModel v :=
      Nat.size_le.mpr Nat.lt_two_pow_self
    exact lt_of_le_of_lt hle (h n k hn hk v hv)
  | smash t₁ t₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨c₁, hc₁, h₁⟩
    rcases ih₂ with ⟨c₂, hc₂, h₂⟩
    refine ⟨c₁ + c₂ + 1, by omega, fun n k hn hk v hv => ?_⟩
    change 2 ^ ((t₁.eval StdModel v).size * (t₂.eval StdModel v).size) <
      2 ^ (n ^ ((c₁ + c₂ + 1) * k))
    have hs1 : (t₁.eval StdModel v).size ≤ n ^ (c₁ * k) :=
      Nat.size_le.mpr (h₁ n k hn hk v hv)
    have hs2 : (t₂.eval StdModel v).size ≤ n ^ (c₂ * k) :=
      Nat.size_le.mpr (h₂ n k hn hk v hv)
    have hprod : (t₁.eval StdModel v).size * (t₂.eval StdModel v).size ≤ n ^ ((c₁ + c₂) * k) := by
      calc (t₁.eval StdModel v).size * (t₂.eval StdModel v).size
          ≤ n ^ (c₁ * k) * n ^ (c₂ * k) := Nat.mul_le_mul hs1 hs2
        _ = n ^ ((c₁ + c₂) * k) := by rw [← pow_add, ← Nat.add_mul]
    have hlt : n ^ ((c₁ + c₂) * k) < n ^ ((c₁ + c₂ + 1) * k) := by
      have h1 : 1 ≤ n ^ ((c₁ + c₂) * k) := Nat.one_le_pow _ _ (by omega)
      have h2 := two_mul_pow_le_pow_add (a := (c₁ + c₂) * k) (b := k) hn hk
      have heq : (c₁ + c₂) * k + k = (c₁ + c₂ + 1) * k := by ring
      rw [heq] at h2
      omega
    exact Nat.pow_lt_pow_right (by decide) (lt_of_le_of_lt hprod hlt)

private theorem three_mul_lt_two_pow : ∀ x : ℕ, 4 ≤ x → 3 * x < 2 ^ x := by
  intro x hx
  induction x with
  | zero => omega
  | succ k ih =>
    match k with
    | 0 | 1 | 2 => omega
    | 3 => decide
    | k' + 4 =>
      have hk4 : 4 ≤ k' + 4 := by omega
      have h1 := ih hk4
      rw [pow_succ, mul_two]
      omega

/-- Elementary polynomial vs. exponential bound: for all `a, d`, `a * x ^ d < 2 ^ x` eventually. -/
theorem exists_mul_pow_lt_two_pow (a d : ℕ) :
    ∃ N : ℕ, ∀ x ≥ N, a * x ^ d < 2 ^ x := by
  induction d generalizing a with
  | zero =>
    refine ⟨a + 1, fun x hx => ?_⟩
    simp only [pow_zero, mul_one]
    exact lt_trans (by omega : a < x) (Nat.lt_two_pow_self (n := x))
  | succ d ih =>
    obtain ⟨M, hM⟩ := ih (a * 3 ^ (d + 1))
    refine ⟨2 * max M 4, fun x hx => ?_⟩
    set q := x / 2
    have hqM : M ≤ q := by omega
    have hq4 : 4 ≤ q := by omega
    have hx3q : x ≤ 3 * q := by omega
    have h1 : a * 3 ^ (d + 1) * q ^ d < 2 ^ q := hM q hqM
    have h2 : 3 * q < 2 ^ q := three_mul_lt_two_pow q hq4
    have h2q : 2 * q ≤ x := by omega
    calc a * x ^ (d + 1) ≤ a * (3 * q) ^ (d + 1) :=
          Nat.mul_le_mul_left a (Nat.pow_le_pow_left hx3q _)
      _ = (a * 3 ^ (d + 1) * q ^ d) * q := by rw [mul_pow, pow_succ]; ring
      _ ≤ (a * 3 ^ (d + 1) * q ^ d) * (3 * q) := Nat.mul_le_mul_left _ (by omega)
      _ < 2 ^ q * 2 ^ q := Nat.mul_lt_mul_of_lt_of_lt h1 h2
      _ = 2 ^ (2 * q) := by rw [← pow_add, two_mul]
      _ ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) h2q

/-- For every `a, d` and `C ≥ 1`, eventually `a * n ^ d < 2 ^ (n / C)`. -/
theorem exists_poly_lt_pow2_div (a d C : ℕ) (hC : 1 ≤ C) :
    ∃ N : ℕ, ∀ n ≥ N, a * n ^ d < 2 ^ (n / C) := by
  obtain ⟨M, hM⟩ := exists_mul_pow_lt_two_pow (a * (2 * C) ^ d) d
  refine ⟨max (C * M) C, fun n hn => ?_⟩
  set q := n / C
  have hqM : M ≤ q := by
    have : C * M ≤ n := le_trans (le_max_left _ _) hn
    exact (Nat.le_div_iff_mul_le hC).mpr (by rw [Nat.mul_comm]; exact this)
  have hq1 : 1 ≤ q := by
    have : C ≤ n := le_trans (le_max_right _ _) hn
    exact (Nat.le_div_iff_mul_le hC).mpr (by omega)
  have hn2Cq : n ≤ 2 * C * q := by
    have hmod : n % C < C := Nat.mod_lt n hC
    have hdiv : C * q + n % C = n := Nat.div_add_mod n C
    have : C ≤ C * q := by nlinarith
    nlinarith
  calc a * n ^ d ≤ a * (2 * C * q) ^ d := Nat.mul_le_mul_left a (Nat.pow_le_pow_left hn2Cq d)
    _ = a * (2 * C) ^ d * q ^ d := by rw [mul_pow]; ring
    _ < 2 ^ q := hM q hqM

/-! ## Structural tree representation `TreeRep` -/

/-- `TreeRep d φ m U ρ v T` asserts that `T` is a depth-`≤ d` PHP decision tree representing
`φ(v)` over partial matching `ρ` (together with depth-`≤ d` witness trees for all subformulas). -/
@[expose] def TreeRep {n : ℕ} (d : ℕ) :
    RelFormula n → (m : ℕ) → (ℕ → ℕ → Prop) → PMatch m → (Fin n → ℕ) → PHPTree m → Prop
  | .eq t₁ t₂, _, _, ρ, v, T =>
      T.depth ≤ d ∧
      ∀ τ, τ.Extends ρ →
        (T.ReachesLeaf τ true → t₁.eval StdModel v = t₂.eval StdModel v) ∧
        (T.ReachesLeaf τ false → t₁.eval StdModel v ≠ t₂.eval StdModel v)
  | .le t₁ t₂, _, _, ρ, v, T =>
      T.depth ≤ d ∧
      ∀ τ, τ.Extends ρ →
        (T.ReachesLeaf τ true → t₁.eval StdModel v ≤ t₂.eval StdModel v) ∧
        (T.ReachesLeaf τ false → ¬ t₁.eval StdModel v ≤ t₂.eval StdModel v)
  | .memU k t, _, U, ρ, v, T =>
      T.depth ≤ d ∧
      ∀ τ, τ.Extends ρ →
        (T.ReachesLeaf τ true → U k (t.eval StdModel v)) ∧
        (T.ReachesLeaf τ false → ¬ U k (t.eval StdModel v))
  | .memR t, m, _, ρ, v, T =>
      T.depth ≤ d ∧
      ∀ τ, τ.Extends ρ →
        (T.ReachesLeaf τ true →
          ∃ (p : Fin (m + 1)) (h : Fin m),
            t.eval StdModel v = cantorPair p.1 h.1 ∧ τ.toFun p = some h) ∧
        (T.ReachesLeaf τ false →
          ∀ (p : Fin (m + 1)) (h : Fin m),
            t.eval StdModel v = cantorPair p.1 h.1 →
              ∃ h' : Fin m, h' ≠ h ∧ τ.toFun p = some h')
  | .bot, _, _, ρ, _, T =>
      T.depth ≤ d ∧ ∀ τ, τ.Extends ρ → ¬ T.ReachesLeaf τ true
  | .imp φ₁ φ₂, m, U, ρ, v, T =>
      T.depth ≤ d ∧
      ∃ T₁ T₂ : PHPTree m,
        TreeRep d φ₁ m U ρ v T₁ ∧ TreeRep d φ₂ m U ρ v T₂ ∧
        (∀ τ, τ.Extends ρ → T.ReachesLeaf τ true →
          T₁.ReachesLeaf τ false ∨ T₂.ReachesLeaf τ true) ∧
        (∀ τ, τ.Extends ρ → T.ReachesLeaf τ false →
          T₁.ReachesLeaf τ true ∧ T₂.ReachesLeaf τ false)
  | .bAllNum bnd ψ, m, U, ρ, v, T =>
      T.depth ≤ d ∧
      ∃ f : Fin (bnd.eval StdModel v) → PHPTree m,
        (∀ x, TreeRep d ψ m U ρ (Fin.cons x.1 v) (f x)) ∧
        (∀ τ, τ.Extends ρ → T.ReachesLeaf τ true →
          ∀ (x : Fin (bnd.eval StdModel v)) (τ' : PMatch m),
            τ'.Extends τ → ¬ (f x).ReachesLeaf τ' false) ∧
        (∀ τ, τ.Extends ρ → T.ReachesLeaf τ false →
          ∃ x : Fin (bnd.eval StdModel v), (f x).ReachesLeaf τ false)

theorem TreeRep.depth_le {n d m : ℕ} {φ : RelFormula n} {U : ℕ → ℕ → Prop}
    {ρ : PMatch m} {v : Fin n → ℕ} {T : PHPTree m}
    (h : TreeRep d φ m U ρ v T) : T.depth ≤ d := by
  cases φ <;> exact h.1

theorem TreeRep.mono {n d₁ d₂ m : ℕ} {φ : RelFormula n} {U : ℕ → ℕ → Prop}
    {ρ ρ' : PMatch m} {v : Fin n → ℕ} {T : PHPTree m}
    (hd : d₁ ≤ d₂) (hext : ρ'.Extends ρ) (h : TreeRep d₁ φ m U ρ v T) :
    TreeRep d₂ φ m U ρ' v T := by
  induction φ generalizing T with
  | eq t₁ t₂ => exact ⟨le_trans h.1 hd, fun τ hτ => h.2 τ (hτ.trans hext)⟩
  | le t₁ t₂ => exact ⟨le_trans h.1 hd, fun τ hτ => h.2 τ (hτ.trans hext)⟩
  | memU k t => exact ⟨le_trans h.1 hd, fun τ hτ => h.2 τ (hτ.trans hext)⟩
  | memR t => exact ⟨le_trans h.1 hd, fun τ hτ => h.2 τ (hτ.trans hext)⟩
  | bot => exact ⟨le_trans h.1 hd, fun τ hτ => h.2 τ (hτ.trans hext)⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    rcases h with ⟨hdep, T₁, T₂, h1, h2, ht, hf⟩
    exact ⟨le_trans hdep hd, T₁, T₂, ih₁ h1, ih₂ h2,
      fun τ hτ => ht τ (hτ.trans hext), fun τ hτ => hf τ (hτ.trans hext)⟩
  | bAllNum bnd ψ ih =>
    rcases h with ⟨hdep, f, hfrep, ht, hf⟩
    exact ⟨le_trans hdep hd, f, fun x => ih (hfrep x),
      fun τ hτ => ht τ (hτ.trans hext), fun τ hτ => hf τ (hτ.trans hext)⟩

/-! ## Inductive existence of polylog-depth tree families -/

/-- For every fixed `φ : RelFormula arity`, exponent `k ≥ 1`, and starting free-hole parameter
`C₀ ≥ 1`, there exist standard constants `C, d, N` such that for all `n ≥ N` and every partial
matching `ρ₀` of size `2^n - 1` leaving at least `2^(n / C₀)` free holes, there exists an
extension `ρ ⊇ ρ₀` leaving at least `2^(n / C)` free holes and a family of depth-`≤ n^d` PHP
decision trees representing `φ(v)` over `ρ` for all `v ∈ [0, 2^(n^k))^arity`. -/
theorem exists_treeRep_family {arity : ℕ} (φ : RelFormula arity)
    (U : ℕ → ℕ → Prop) (k C₀ : ℕ) (hk : 1 ≤ k) (hC₀ : 1 ≤ C₀) :
    ∃ (C d N : ℕ), 1 ≤ C ∧ 1 ≤ d ∧
      ∀ n ≥ N, ∀ (ρ₀ : PMatch (2 ^ n - 1)),
        2 ^ (n / C₀) ≤ (2 ^ n - 1) - ρ₀.card →
        ∃ (ρ : PMatch (2 ^ n - 1))
          (F : (Fin arity → Fin (2 ^ (n ^ k))) → PHPTree (2 ^ n - 1)),
          ρ.Extends ρ₀ ∧
          2 ^ (n / C) ≤ (2 ^ n - 1) - ρ.card ∧
          ∀ v : Fin arity → Fin (2 ^ (n ^ k)),
            TreeRep (n ^ d) φ (2 ^ n - 1) U ρ (fun i => (v i).1) (F v) := by
  induction φ generalizing k C₀ with
  | eq t₁ t₂ =>
    refine ⟨C₀, 1, 1, hC₀, le_rfl, fun n hn ρ₀ hfree => ?_⟩
    refine ⟨ρ₀, fun v => PHPTree.leaf (decide (t₁.eval StdModel (fun i => (v i).1) =
        t₂.eval StdModel (fun i => (v i).1))), .refl ρ₀, hfree, fun v => ?_⟩
    refine ⟨by simp [PHPTree.depth], fun τ _ => ⟨fun hr => ?_, fun hr => ?_⟩⟩
    · rw [PHPTree.reachesLeaf_leaf_iff] at hr
      exact of_decide_eq_true hr
    · rw [PHPTree.reachesLeaf_leaf_iff] at hr
      exact of_decide_eq_false hr
  | le t₁ t₂ =>
    refine ⟨C₀, 1, 1, hC₀, le_rfl, fun n hn ρ₀ hfree => ?_⟩
    refine ⟨ρ₀, fun v => PHPTree.leaf (decide (t₁.eval StdModel (fun i => (v i).1) ≤
        t₂.eval StdModel (fun i => (v i).1))), .refl ρ₀, hfree, fun v => ?_⟩
    refine ⟨by simp [PHPTree.depth], fun τ _ => ⟨fun hr => ?_, fun hr => ?_⟩⟩
    · rw [PHPTree.reachesLeaf_leaf_iff] at hr
      exact of_decide_eq_true hr
    · rw [PHPTree.reachesLeaf_leaf_iff] at hr
      exact of_decide_eq_false hr
  | memU idx t =>
    classical
    refine ⟨C₀, 1, 1, hC₀, le_rfl, fun n hn ρ₀ hfree => ?_⟩
    refine ⟨ρ₀, fun v => PHPTree.leaf (decide (U idx (t.eval StdModel (fun i => (v i).1)))),
      .refl ρ₀, hfree, fun v => ?_⟩
    refine ⟨by simp [PHPTree.depth], fun τ _ => ⟨fun hr => ?_, fun hr => ?_⟩⟩
    · rw [PHPTree.reachesLeaf_leaf_iff] at hr
      exact of_decide_eq_true hr
    · rw [PHPTree.reachesLeaf_leaf_iff] at hr
      exact of_decide_eq_false hr
  | memR t =>
    classical
    refine ⟨C₀, 1, 1, hC₀, le_rfl, fun n hn ρ₀ hfree => ?_⟩
    let m := 2 ^ n - 1
    let mkTree (v : Fin _ → Fin (2 ^ (n ^ k))) : PHPTree m :=
      if h : ∃ (p : Fin (m + 1)) (h0 : Fin m),
          t.eval StdModel (fun i => (v i).1) = cantorPair p.1 h0.1 then
        let p := h.choose
        let h0 := h.choose_spec.choose
        PHPTree.queryPigeon p fun h' => PHPTree.leaf (h' == h0)
      else
        PHPTree.leaf false
    refine ⟨ρ₀, mkTree, .refl ρ₀, hfree, fun v => ?_⟩
    dsimp only [TreeRep, mkTree]
    split_ifs with hex
    · set p := hex.choose
      set h0 := hex.choose_spec.choose
      have hpair : t.eval StdModel (fun i => (v i).1) = cantorPair p.1 h0.1 :=
        hex.choose_spec.choose_spec
      have hdep : (PHPTree.queryPigeon p fun h' => PHPTree.leaf (h' == h0)).depth ≤ n ^ 1 := by
        simp only [PHPTree.depth, pow_one]
        have hsup : univ.sup (fun _ : Fin m => 0) = 0 :=
          Finset.sup_const_le.antisymm (Nat.zero_le _)
        omega
      refine ⟨hdep, fun τ _ => ⟨fun hr => ?_, fun hr => ?_⟩⟩
      · cases hr with
        | queryPigeon hp hr' =>
          rename_i h''
          rw [PHPTree.reachesLeaf_leaf_iff] at hr'
          have heq : h'' = h0 := beq_iff_eq.mp hr'
          subst heq
          exact ⟨p, h0, hpair, hp⟩
      · intro p' h' hp'
        have heq := cantorPair_injective (hpair.symm.trans hp')
        have hp_eq : p = p' := Fin.ext heq.1
        have hh_eq : h0 = h' := Fin.ext heq.2
        subst hp_eq hh_eq
        cases hr with
        | queryPigeon hp hr' =>
          rename_i h''
          rw [PHPTree.reachesLeaf_leaf_iff] at hr'
          have hne : h'' ≠ h0 := by
            intro heq; subst heq; simp at hr'
          exact ⟨h'', hne, hp⟩
    · refine ⟨by simp [PHPTree.depth], fun τ _ => ⟨fun hr => ?_, fun _ p h hp => ?_⟩⟩
      · rw [PHPTree.reachesLeaf_leaf_iff] at hr; cases hr
      · exact False.elim (hex ⟨p, h, hp⟩)
  | bot =>
    refine ⟨C₀, 1, 1, hC₀, le_rfl, fun n hn ρ₀ hfree => ?_⟩
    refine ⟨ρ₀, fun _ => PHPTree.leaf false, .refl ρ₀, hfree, fun _ => ?_⟩
    exact ⟨by simp [PHPTree.depth], fun _ _ hr => by
      rw [PHPTree.reachesLeaf_leaf_iff] at hr; cases hr⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    obtain ⟨C₁, d₁, N₁, hC₁, hd₁, h1⟩ := ih₁ k C₀ hk hC₀
    obtain ⟨C₂, d₂, N₂, hC₂, hd₂, h2⟩ := ih₂ k C₁ hk hC₁
    refine ⟨C₂, max d₁ d₂ + 1, max (max N₁ N₂) 2, hC₂, by omega, fun n hn ρ₀ hfree => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
    have hn_two : 2 ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨ρ₁, F₁, hρ₁ext, hρ₁free, hF₁⟩ := h1 n hn1 ρ₀ hfree
    obtain ⟨ρ₂, F₂, hρ₂ext, hρ₂free, hF₂⟩ := h2 n hn2 ρ₁ hρ₁free
    refine ⟨ρ₂, fun v => (F₁ v).impTree (F₂ v), hρ₂ext.trans hρ₁ext, hρ₂free, fun v => ?_⟩
    have hd_sum : n ^ d₁ + n ^ d₂ ≤ n ^ (max d₁ d₂ + 1) := by
      have ha : n ^ d₁ ≤ n ^ max d₁ d₂ := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have hb : n ^ d₂ ≤ n ^ max d₁ d₂ := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      calc n ^ d₁ + n ^ d₂ ≤ 2 * n ^ max d₁ d₂ := by omega
        _ ≤ n * n ^ max d₁ d₂ := Nat.mul_le_mul_right _ hn_two
        _ = n ^ (max d₁ d₂ + 1) := by rw [pow_succ, Nat.mul_comm]
    have h1v := (hF₁ v).mono (d₂ := n ^ (max d₁ d₂ + 1)) (by omega) hρ₂ext
    have h2v := (hF₂ v).mono (d₂ := n ^ (max d₁ d₂ + 1)) (by omega) (.refl ρ₂)
    have hdep : ((F₁ v).impTree (F₂ v)).depth ≤ n ^ (max d₁ d₂ + 1) :=
      le_trans (PHPTree.depth_impTree_le _ _)
        (le_trans (Nat.add_le_add (hF₁ v).depth_le (hF₂ v).depth_le) hd_sum)
    exact ⟨hdep, F₁ v, F₂ v, h1v, h2v,
      fun τ _ hr => PHPTree.reachesLeaf_impTree_true _ _ τ hr,
      fun τ _ hr => PHPTree.reachesLeaf_impTree_false _ _ τ hr⟩
  | @bAllNum ar bnd ψ ih =>
    obtain ⟨c_bnd, hc_bnd, hbnd⟩ := bat_eval_lt_pow2 bnd
    have hk' : 1 ≤ c_bnd * k := Nat.mul_pos hc_bnd hk
    obtain ⟨C₁, d₁, N₁, hC₁, hd₁, hψ⟩ := ih (c_bnd * k) C₀ hk' hC₀
    let C₂ := 5 * C₁
    let d₂ := max (k + 1) d₁
    have hC₂ : 1 ≤ C₂ := by omega
    obtain ⟨Na, hNa⟩ := exists_poly_lt_pow2_div 128 (2 * d₁) C₂ hC₂
    obtain ⟨Nb, hNb⟩ := exists_poly_lt_pow2_div 4 d₂ C₂ hC₂
    obtain ⟨Nc, hNc⟩ := exists_poly_lt_pow2_div 16 (2 * d₂) 1 le_rfl
    let N := max (max N₁ (max Na Nb)) (max Nc (max (ar + 1) (max C₂ 2)))
    refine ⟨C₂, d₂ + 1, N, hC₂, by omega, fun n hn ρ₀ hfree => ?_⟩
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
    have hna : Na ≤ n :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hn
    have hnb : Nb ≤ n :=
      le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hn
    have hnc : Nc ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnar : ar + 1 ≤ n :=
      le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hn
    have hnC₂ : C₂ ≤ n :=
      le_trans (le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _)) (le_max_right _ _)) hn
    have hn2 : 2 ≤ n :=
      le_trans (le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_max_right _ _)) (le_max_right _ _)) hn
    obtain ⟨ρ₁, Fψ, hρ₁ext, hρ₁free, hFψ⟩ := hψ n hn1 ρ₀ hfree
    let m := 2 ^ n - 1
    let m₁ := m - ρ₁.card
    let B := 2 ^ (n ^ k)
    let B' := 2 ^ (n ^ (c_bnd * k))
    have hB_le_B' : B ≤ B' :=
      Nat.pow_le_pow_right (by decide)
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left k hc_bnd))
    -- Lift any `v : Fin ar → Fin B` and `x < bnd.eval v` into `Fin (ar + 1) → Fin B'`
    let liftVec (v : Fin ar → Fin B) (x : Fin (bnd.eval StdModel (fun i => (v i).1))) :
        Fin (ar + 1) → Fin B' :=
      Fin.cons
        ⟨x.1, lt_trans x.2 (hbnd n k hn2 hk (fun i => (v i).1) (fun i => (v i).2))⟩
        (fun i => ⟨(v i).1, lt_of_lt_of_le (v i).2 hB_le_B'⟩)
    let subTree (v : Fin ar → Fin B) (x : Fin (bnd.eval StdModel (fun i => (v i).1))) :
        PHPTree m :=
      Fψ (liftVec v x)
    let dnfOf (v : Fin ar → Fin B) : List (PMatch m) :=
      (List.finRange (bnd.eval StdModel (fun i => (v i).1))).flatMap fun x =>
        ((subTree v x).neg.restrict ρ₁).trueBranches
    let fam : Finset (List (PMatch m)) := univ.image dnfOf
    let t := n ^ d₁
    let ℓ := 2 ^ (n / C₂)
    let s := 2 * n ^ d₂
    have ht : 1 ≤ t := Nat.one_le_pow d₁ n (by omega)
    have hℓ1 : 1 ≤ ℓ := Nat.one_le_two_pow
    have hℓ2 : 2 ≤ ℓ := by
      have hdiv : 1 ≤ n / C₂ := (Nat.le_div_iff_mul_le hC₂).mpr (by omega)
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (n / C₂) := Nat.pow_le_pow_right (by decide) hdiv
    have hℓ5_le_m₁ : ℓ ^ 5 ≤ m₁ := by
      have hdiv : 5 * (n / C₂) ≤ n / C₁ := by
        have h1 : C₂ * (n / C₂) ≤ n := Nat.mul_div_le n C₂
        exact (Nat.le_div_iff_mul_le hC₁).mpr (by dsimp only [C₂] at h1 ⊢; linarith)
      calc ℓ ^ 5 = 2 ^ (5 * (n / C₂)) := by rw [← pow_mul, Nat.mul_comm]
        _ ≤ 2 ^ (n / C₁) := Nat.pow_le_pow_right (by decide) hdiv
        _ ≤ m₁ := hρ₁free
    have h2ℓ : 2 * ℓ ≤ m₁ := by
      calc 2 * ℓ ≤ ℓ * ℓ := Nat.mul_le_mul_right ℓ hℓ2
        _ = ℓ ^ 2 := (sq ℓ).symm
        _ ≤ ℓ ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
        _ ≤ m₁ := hℓ5_le_m₁
    have ht_le_d₂ : t ≤ n ^ d₂ := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hcap : s + 2 * t ≤ ℓ := by
      have h4 := hNb n hnb
      have : s + 2 * t ≤ 4 * n ^ d₂ := by dsimp only [s]; omega
      exact le_of_lt (lt_of_le_of_lt this h4)
    have h128 : 2 * (64 * t ^ 2) < ℓ := by
      have h := hNa n hna
      have ht2 : t ^ 2 = n ^ (2 * d₁) := by dsimp only [t]; rw [← pow_mul, Nat.mul_comm]
      rw [ht2]
      dsimp only [ℓ]
      linarith
    have h2A_le_m₁ : 2 * (64 * t ^ 2 * ℓ ^ 4) ≤ m₁ := by
      calc 2 * (64 * t ^ 2 * ℓ ^ 4) = (2 * (64 * t ^ 2)) * ℓ ^ 4 := by ring
        _ ≤ ℓ * ℓ ^ 4 := Nat.mul_le_mul_right _ (le_of_lt h128)
        _ = ℓ ^ 5 := by ring
        _ ≤ m₁ := hℓ5_le_m₁
    have hsmall : 64 * t ^ 2 * ℓ ^ 4 ≤ m₁ := by omega
    have hF_width : ∀ D ∈ fam, ∀ π ∈ D, π.card ≤ t := by
      intro D hD π hπ
      rw [Finset.mem_image] at hD
      rcases hD with ⟨v, _, rfl⟩
      rw [List.mem_flatMap] at hπ
      rcases hπ with ⟨x, _, hmem⟩
      calc π.card ≤ ((subTree v x).neg.restrict ρ₁).depth :=
            PHPTree.card_le_depth_of_mem_trueBranches hmem
        _ ≤ (subTree v x).neg.depth := PHPTree.depth_restrict_le _ _
        _ = (subTree v x).depth := PHPTree.depth_neg_eq _
        _ ≤ t := (hFψ (liftVec v x)).depth_le
    have hunion : fam.card * (s + 2 * t) ^ 2 * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2) < m₁ ^ (s / 2) := by
      have hfam_card : fam.card ≤ 2 ^ (ar * n ^ k) := by
        calc fam.card ≤ (univ : Finset (Fin ar → Fin B)).card := Finset.card_image_le
          _ = B ^ ar := by simp
          _ = 2 ^ (ar * n ^ k) := by dsimp only [B]; rw [← pow_mul, Nat.mul_comm]
      have hst2 : (s + 2 * t) ^ 2 < 2 ^ (n ^ k) := by
        have h16 := hNc n hnc
        simp only [Nat.div_one] at h16
        have hle : (s + 2 * t) ^ 2 ≤ 16 * n ^ (2 * d₂) := by
          have h4 : s + 2 * t ≤ 4 * n ^ d₂ := by dsimp only [s]; omega
          calc (s + 2 * t) ^ 2 ≤ (4 * n ^ d₂) ^ 2 := Nat.pow_le_pow_left h4 2
            _ = 16 * n ^ (2 * d₂) := by rw [mul_pow, ← pow_mul, Nat.mul_comm d₂ 2]; norm_num
        have hpow : n ≤ n ^ k := le_self_pow₀ (by omega) (by omega)
        exact lt_of_le_of_lt hle (lt_of_lt_of_le h16 (Nat.pow_le_pow_right (by decide) hpow))
      have hprod : fam.card * (s + 2 * t) ^ 2 < 2 ^ (s / 2) := by
        have hs2 : s / 2 = n ^ d₂ := by dsimp only [s]; omega
        rw [hs2]
        have hexp : (ar + 1) * n ^ k ≤ n ^ d₂ := by
          calc (ar + 1) * n ^ k ≤ n * n ^ k := Nat.mul_le_mul_right _ hnar
            _ = n ^ (k + 1) := by rw [pow_succ, Nat.mul_comm]
            _ ≤ n ^ d₂ := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
        calc fam.card * (s + 2 * t) ^ 2
            < 2 ^ (ar * n ^ k) * 2 ^ (n ^ k) := by
              have hpos : 0 < 2 ^ (ar * n ^ k) := Nat.two_pow_pos _
              calc fam.card * (s + 2 * t) ^ 2
                  ≤ 2 ^ (ar * n ^ k) * (s + 2 * t) ^ 2 := Nat.mul_le_mul_right _ hfam_card
                _ < 2 ^ (ar * n ^ k) * 2 ^ (n ^ k) := Nat.mul_lt_mul_of_pos_left hst2 hpos
          _ = 2 ^ ((ar + 1) * n ^ k) := by rw [← pow_add]; congr 1; ring
          _ ≤ 2 ^ (n ^ d₂) := Nat.pow_le_pow_right (by decide) hexp
      have hApos : 0 < (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2) :=
        Nat.pow_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
          (Nat.pow_pos (by omega)))
      calc fam.card * (s + 2 * t) ^ 2 * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2)
          < 2 ^ (s / 2) * (64 * t ^ 2 * ℓ ^ 4) ^ (s / 2) :=
            Nat.mul_lt_mul_of_pos_right hprod hApos
        _ = (2 * (64 * t ^ 2 * ℓ ^ 4)) ^ (s / 2) := (mul_pow _ _ _).symm
        _ ≤ m₁ ^ (s / 2) := Nat.pow_le_pow_left h2A_le_m₁ _
    obtain ⟨ρ₂, hρ₂ext, hρ₂card, hgood⟩ :=
      exists_good_ext_family ρ₁ fam t ℓ s hF_width ht hℓ1 hcap h2ℓ hsmall hunion
    have hρ₂free : 2 ^ (n / C₂) ≤ m - ρ₂.card := by omega
    have hchoice : ∀ v : Fin ar → Fin B,
        ∃ T : PHPTree m,
          T.depth < s ∧
          (∀ τ, τ.Extends ρ₂ → T.ReachesLeaf τ true → ∃ π ∈ dnfOf v, τ.Extends π) ∧
          (∀ τ, τ.Extends ρ₂ → T.ReachesLeaf τ false → ∀ π ∈ dnfOf v, ¬ τ.Consistent π) :=
      fun v => hgood (dnfOf v) (Finset.mem_image.mpr ⟨v, mem_univ v, rfl⟩)
    choose G hG_dep hG_true hG_false using hchoice
    refine ⟨ρ₂, fun v => (G v).neg, hρ₂ext.trans hρ₁ext, hρ₂free, fun v => ?_⟩
    have hs_le : s ≤ n ^ (d₂ + 1) := by
      calc s = 2 * n ^ d₂ := rfl
        _ ≤ n * n ^ d₂ := Nat.mul_le_mul_right _ hn2
        _ = n ^ (d₂ + 1) := by rw [pow_succ, Nat.mul_comm]
    have ht_le_nd : t ≤ n ^ (d₂ + 1) := by
      calc t ≤ n ^ d₂ := ht_le_d₂
        _ ≤ 2 * n ^ d₂ := by omega
        _ ≤ n ^ (d₂ + 1) := hs_le
    refine ⟨by rw [PHPTree.depth_neg_eq]; exact le_trans (le_of_lt (hG_dep v)) hs_le,
      subTree v, fun x => ?_, fun τ hτ htr x τ' hτ' hfx => ?_, fun τ hτ hfl => ?_⟩
    · have hvec : (fun i => (liftVec v x i).1) = Fin.cons x.1 (fun i => (v i).1) := by
        ext i; refine Fin.cases rfl (fun _ => rfl) i
      have hrep := (hFψ (liftVec v x)).mono ht_le_nd hρ₂ext
      rwa [hvec] at hrep
    · have hGf : (G v).ReachesLeaf τ false := PHPTree.ReachesLeaf.neg_iff.mp htr
      have hneg_t : (subTree v x).neg.ReachesLeaf τ' true :=
        PHPTree.ReachesLeaf.neg_iff.mpr hfx
      have hτ'1 : τ'.Extends ρ₁ := (hτ'.trans hτ).trans hρ₂ext
      have hres_t : ((subTree v x).neg.restrict ρ₁).ReachesLeaf τ' true :=
        (PHPTree.ReachesLeaf.restrict_iff hτ'1).mpr hneg_t
      obtain ⟨π, hπmem, hτ'π⟩ :=
        (PHPTree.reachesLeaf_true_iff_exists_trueBranches _ τ').mp hres_t
      have hπD : π ∈ dnfOf v := List.mem_flatMap.mpr ⟨x, List.mem_finRange x, hπmem⟩
      exact hG_false v τ hτ hGf π hπD (Consistent.of_extends hτ' hτ'π)
    · have hGt : (G v).ReachesLeaf τ true := PHPTree.ReachesLeaf.neg_iff.mp hfl
      obtain ⟨π, hπD, hτπ⟩ := hG_true v τ hτ hGt
      rw [List.mem_flatMap] at hπD
      rcases hπD with ⟨x, _, hπmem⟩
      have hres_t : ((subTree v x).neg.restrict ρ₁).ReachesLeaf τ true :=
        (PHPTree.reachesLeaf_true_iff_exists_trueBranches _ τ).mpr ⟨π, hπmem, hτπ⟩
      have hneg_t : (subTree v x).neg.ReachesLeaf τ true :=
        (PHPTree.ReachesLeaf.restrict_iff (hτ.trans hρ₂ext)).mp hres_t
      exact ⟨x, PHPTree.ReachesLeaf.neg_iff.mp hneg_t⟩

/-! ## Binary search induction forcing lemma -/

/-- Binary search forcing for induction on `[0, z]`: given trees `T 0, ..., T z` of depth `≤ d`
and a partial matching `ρ` with `(z.size + 2) * d ≤ m - ρ.card`, there exists an extension
`ρ' ⊇ ρ` adding at most `(z.size + 2) * d` edges that forces either `T 0 = false`, `T z = true`,
or an induction counterexample `T y = true ∧ T (y + 1) = false` for some `y < z`. -/
theorem binary_search_forcing {m : ℕ} (z d : ℕ) (T : Fin (z + 1) → PHPTree m)
    (hdep : ∀ i, (T i).depth ≤ d) (ρ : PMatch m)
    (hroom : (z.size + 2) * d ≤ m - ρ.card) :
    ∃ ρ' : PMatch m, ρ'.Extends ρ ∧ ρ'.card ≤ ρ.card + (z.size + 2) * d ∧
      ((T 0).ReachesLeaf ρ' false ∨
       (T ⟨z, Nat.lt_succ_self z⟩).ReachesLeaf ρ' true ∨
       ∃ (y : ℕ) (hy : y < z),
         (T ⟨y, Nat.lt_succ_of_lt hy⟩).ReachesLeaf ρ' true ∧
         (T ⟨y + 1, Nat.succ_lt_succ hy⟩).ReachesLeaf ρ' false) := by
  have hmul : (z.size + 2) * d = z.size * d + 2 * d := by ring
  have h0room : (T 0).depth ≤ m - ρ.card := by
    have := hdep 0; omega
  obtain ⟨ρ₁, b0, h1ext, h1card, h1reach⟩ := PHPTree.exists_reachesLeaf_ext (T 0) ρ h0room
  have h1c : ρ₁.card ≤ ρ.card + d := by have := hdep 0; omega
  cases b0 with
  | false =>
    refine ⟨ρ₁, h1ext, by omega, Or.inl h1reach⟩
  | true =>
    have hzroom : (T ⟨z, Nat.lt_succ_self z⟩).depth ≤ m - ρ₁.card := by
      have := hdep ⟨z, Nat.lt_succ_self z⟩; omega
    obtain ⟨ρ₂, bz, h2ext, h2card, h2reach⟩ :=
      PHPTree.exists_reachesLeaf_ext (T ⟨z, Nat.lt_succ_self z⟩) ρ₁ hzroom
    have h2c : ρ₂.card ≤ ρ.card + 2 * d := by
      have := hdep ⟨z, Nat.lt_succ_self z⟩; omega
    cases bz with
    | true =>
      refine ⟨ρ₂, h2ext.trans h1ext, by omega, Or.inr (Or.inl h2reach)⟩
    | false =>
      have h0reach₂ : (T 0).ReachesLeaf ρ₂ true := h1reach.mono h2ext
      have hz_pos : 0 < z := by
        by_contra h0
        have hz0 : z = 0 := by omega
        subst hz0
        have hfalse : (T 0).ReachesLeaf ρ₂ false := h2reach
        have heq := PHPTree.ReachesLeaf.unique h0reach₂ hfalse
        exact Bool.noConfusion heq
      -- Binary search invariant: given `lo < hi ≤ z` with `hi - lo ≤ 2 ^ k`,
      -- `T lo = true`, `T hi = false`, find adjacent `y, y + 1` in `≤ k` tree queries.
      have hsearch : ∀ (k lo hi : ℕ) (hlo : lo < hi) (hhi : hi ≤ z) (hpow : hi - lo ≤ 2 ^ k)
          (σ : PMatch m),
          k * d ≤ m - σ.card →
          (T ⟨lo, by omega⟩).ReachesLeaf σ true →
          (T ⟨hi, by omega⟩).ReachesLeaf σ false →
          ∃ σ' : PMatch m, σ'.Extends σ ∧ σ'.card ≤ σ.card + k * d ∧
            ∃ (y : ℕ) (hy : y < z),
              (T ⟨y, Nat.lt_succ_of_lt hy⟩).ReachesLeaf σ' true ∧
              (T ⟨y + 1, Nat.succ_lt_succ hy⟩).ReachesLeaf σ' false := by
        intro k
        induction k with
        | zero =>
          intro lo hi hlo hhi hpow σ _ ht hf
          have hstep : hi = lo + 1 := by simp at hpow; omega
          subst hstep
          exact ⟨σ, .refl σ, by simp, lo, by omega, ht, hf⟩
        | succ k ih =>
          intro lo hi hlo hhi hpow σ hkroom ht hf
          have hkmul : (k + 1) * d = k * d + d := by ring
          by_cases hadj : hi = lo + 1
          · subst hadj
            exact ⟨σ, .refl σ, by omega, lo, by omega, ht, hf⟩
          · let mid := (lo + hi) / 2
            have hmid_lo : lo < mid := by omega
            have hmid_hi : mid < hi := by omega
            have hmid_room : (T ⟨mid, by omega⟩).depth ≤ m - σ.card := by
              have := hdep ⟨mid, by omega⟩; omega
            obtain ⟨σ₁, bm, hsext, hscard, hsreach⟩ :=
              PHPTree.exists_reachesLeaf_ext (T ⟨mid, by omega⟩) σ hmid_room
            have hs1c : σ₁.card ≤ σ.card + d := by have := hdep ⟨mid, by omega⟩; omega
            have hnext_room : k * d ≤ m - σ₁.card := by omega
            have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, Nat.mul_comm]
            cases bm with
            | true =>
              have hdiff : hi - mid ≤ 2 ^ k := by omega
              obtain ⟨σ', h'ext, h'card, y, hy, hyt, hyf⟩ :=
                ih mid hi hmid_hi hhi hdiff σ₁ hnext_room hsreach (hf.mono hsext)
              exact ⟨σ', h'ext.trans hsext, by omega, y, hy, hyt, hyf⟩
            | false =>
              have hdiff : mid - lo ≤ 2 ^ k := by omega
              obtain ⟨σ', h'ext, h'card, y, hy, hyt, hyf⟩ :=
                ih lo mid hmid_lo (by omega) hdiff σ₁ hnext_room (ht.mono hsext) hsreach
              exact ⟨σ', h'ext.trans hsext, by omega, y, hy, hyt, hyf⟩
      have hz_pow : z - 0 ≤ 2 ^ z.size := by
        have := Nat.lt_size_self z
        omega
      obtain ⟨ρ', h'ext, h'card, y, hy, hyt, hyf⟩ :=
        hsearch z.size 0 z hz_pos le_rfl hz_pow ρ₂ (by omega) h0reach₂ h2reach
      exact ⟨ρ', h'ext.trans (h2ext.trans h1ext), by omega, Or.inr (Or.inr ⟨y, hy, hyt, hyf⟩)⟩

end Papers.arxiv_2504_03320
