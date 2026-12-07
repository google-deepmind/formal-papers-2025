module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12939.CircuitDirectionOne
public import Papers.arxiv_2502_12939.CircuitDirectionTwo
import CslibFrontier.Computability.Circuit.FanIn
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Tactic.FinCases

/-!
# Circuit Characterisation of `FO_K(O, Arb_K)` (`thm:fo_aco`)

This module combines Direction 1 (`CircuitDirectionOne`) and Direction 2 (`CircuitDirectionTwo`) to
establish Theorem `thm:fo_aco` (`main.tex:1274-1288`), and proves the counterexample showing
that the literal unnested BNF of `main.tex:817` (forbidding nested comparisons `φ ∘ ψ`) breaks the
inclusion `FAC⁰_ℕ[{=}] ⊆ FO_ℕ({=}, Arb_ℕ)`.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

open Cslib.Circuits

/-! ### Theorem `thm:fo_aco` (`main.tex:1274-1288`): `FO_K(O, Arb_K) = FAC⁰_K[O]` -/

private theorem fanInAtMost_toCircuit {σ : Signature} {n r : ℕ} {F : Formula σ n}
    (hF : F.FanInAtMost r) : F.toCircuit.FanInAtMost r := by
  induction F with
  | input _ => exact Circuit.fanInAtMost_wiring _ r
  | gate op args ih =>
    rw [Formula.toCircuit]
    exact Circuit.FanInAtMost.comp
      ((Circuit.fanInAtMost_oneGate op id r).mpr hF.1)
      (Circuit.fanInAtMost_pi fun a => ih a (hF.2 a))

/-- **Theorem `thm:fo_aco` (`main.tex:1274-1288`)**: for every commutative semiring `K`, branching
order `bo`, comparison set `O ⊆ {=, ≠, ≤, ≰}`, and finite relational vocabulary `τ`, a function on
encoded finite ordered `K`-interpretations is definable in `FO_K(O, Arb_K)` if and only if it agrees
on all encoded `K`-interpretations with a function in `FAC⁰_K[O]`. -/
theorem fo_arb_eq_fac0 {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} {O : Set RelOp} (f : List K → K) :
    InFOKOnVocab K bo τ O Set.univ f ↔
      ∃ g : List K → K, InFAC0With K bo O g ∧
        ∀ (m : ℕ) (π : KInterp τ (Fin m) K), f (encodeInterpFin τ π) = g (encodeInterpFin τ π) := by
  by_cases hne : 0 < τ.numRels
  · constructor
    · rintro ⟨σ, ρ, φ, _, _, hagree⟩
      obtain ⟨g, hfac0, hpos, hnil, _⟩ := fo_arb_subset_fac0 bo hne ρ φ
      refine ⟨g, hfac0, fun m π => ?_⟩
      rcases m with _ | m'
      · have hlen0 : (encodeInterpFin τ π).length = 0 := by
          rw [encodeInterpFin_length, encLength_eq_sum]
          exact Finset.sum_eq_zero fun R _ => by
            have : max (τ.arity R) 1 ≠ 0 := by omega
            simp [Nat.zero_pow (Nat.pos_of_ne_zero this)]
        have hlen0' : (encodeInterpFin τ (fun _ : Literal τ (Fin 0) => (0 : K))).length = 0 := by
          rw [encodeInterpFin_length, encLength_eq_sum]
          exact Finset.sum_eq_zero fun R _ => by
            have : max (τ.arity R) 1 ≠ 0 := by omega
            simp [Nat.zero_pow (Nat.pos_of_ne_zero this)]
        rw [List.eq_nil_of_length_eq_zero hlen0, hnil]
        have h0 := hagree 0 (fun _ => 0)
        rw [List.eq_nil_of_length_eq_zero hlen0'] at h0
        exact h0
      · rw [hagree (m' + 1) π, hpos (m' + 1) (Nat.succ_pos m') π]
    · rintro ⟨g, hfac0, hagree⟩
      obtain ⟨σ, ρ, φ, hρ, hsent, hg⟩ := fac0_subset_fo_arb bo hne hfac0
      exact ⟨σ, ρ, φ, hρ, hsent, fun m π => (hagree m π).trans (hg m π)⟩
  · have hτ0 : τ.numRels = 0 := by omega
    have hNil : ∀ (m : ℕ) (π : KInterp τ (Fin m) K), encodeInterpFin τ π = [] := fun m π => by
      rw [List.eq_nil_iff_length_eq_zero, encodeInterpFin_length, encLength_eq_sum]
      exact Finset.sum_eq_zero fun R _ => Fin.elim0 (hτ0 ▸ R)
    constructor
    · rintro _
      let circ : ∀ n : ℕ, SemiringCircuit K O n 1 := fun n =>
        (Formula.gate (σ := semiringArithSignature K O)
          (SemiringArithOp.const (if n = 0 then f [] else 0)) Fin.elim0).toCircuit
      let fam : SemiringCircuitFamily K O := ⟨circ⟩
      refine ⟨fam.eval bo, ⟨fam, ?_, ?_, ?_, fun _ => rfl⟩, fun m π => ?_⟩
      · have hbound : ∀ n, (fam.circuit n).size ≤ 1 := fun n => by
          simp [fam, circ, Formula.size_toCircuit, Formula.size]
        exact (by fun_prop : Cslib.PolynomiallyBounded (fun _ : ℕ => 1)).mono_of_le hbound
      · intro n
        exact Circuit.FanInAtMost.mono
          (fanInAtMost_toCircuit (r := 0) (by simp [Formula.FanInAtMost])) (by omega)
      · refine ⟨1, fun n => ?_⟩
        exact (Formula.depth_toCircuit_le _).trans (by simp [Formula.depth])
      · rw [hNil m π, SemiringCircuitFamily.eval_eq]
        simp [fam, circ, Formula.eval_toCircuit, Formula.eval_gate]
    · rintro ⟨g, _, hagree⟩
      let σ : RelVocab := ⟨1, fun _ => 0⟩
      let ρ : BuiltInInterp σ K := fun _ _ => g []
      let φ : FOExtFormula τ σ O := .builtInAtom 0 Fin.elim0
      refine ⟨σ, ρ, φ, BuiltInInterp.inFamily_univ ρ,
        (FOExtFormula.isSentence_iff_freeVars φ).mpr (by simp [φ]), fun m π => ?_⟩
      rw [hagree m π, hNil m π]
      simp [φ, FOExtFormula.evalSentence_eq, ρ]

private theorem exists_fin_prefix_interval_cc : ∀ {N : ℕ} (b : Fin N → ℕ) {j : ℕ},
    j < ∑ R : Fin N, b R →
    ∃ R : Fin N, (∑ S : Fin N, if S < R then b S else 0) ≤ j ∧
      j < (∑ S : Fin N, if S < R then b S else 0) + b R
  | 0, _, _, hj => by simp at hj
  | N + 1, b, j, hj => by
    rw [Fin.sum_univ_succ] at hj
    by_cases h0 : j < b 0
    · exact ⟨0, by simp, by simpa using h0⟩
    · obtain ⟨R', hlo, hhi⟩ := exists_fin_prefix_interval_cc (fun R => b R.succ) (j := j - b 0)
        (by omega)
      have hpref : (∑ S : Fin (N + 1), if S < R'.succ then b S else 0) =
          b 0 + ∑ S : Fin N, if S < R' then b S.succ else 0 := by
        rw [Fin.sum_univ_succ]
        simp [Fin.succ_pos, Fin.succ_lt_succ_iff]
      exact ⟨R'.succ, by rw [hpref]; omega, by rw [hpref]; omega⟩

private theorem exists_interp_of_length_eq_cc {K : Type u} [Zero K] {τ : RelVocab}
    (hPosArity : ∀ R : Fin τ.numRels, 0 < τ.arity R)
    {m : ℕ} {xs : List K} (hLen : xs.length = encLength τ m) :
    ∃ π : KInterp τ (Fin m) K, xs = encodeInterpFin τ π := by
  cases m with
  | zero =>
    refine ⟨fun _ => 0, ?_⟩
    have h0 : encLength τ 0 = 0 := by
      rw [encLength_eq_sum]
      exact Finset.sum_eq_zero fun R _ => by simp [zero_pow (by omega : max (τ.arity R) 1 ≠ 0)]
    have hxs0 : xs.length = 0 := hLen.trans h0
    have henc0 : (encodeInterpFin τ (fun _ : Literal τ (Fin 0) => (0 : K))).length = 0 := by
      rw [encodeInterpFin_length, h0]
    rw [List.eq_nil_of_length_eq_zero hxs0, List.eq_nil_of_length_eq_zero henc0]
  | succ m' =>
    have hm : 0 < m' + 1 := Nat.succ_pos m'
    let π : KInterp τ (Fin (m' + 1)) K := fun l =>
      xs[literalIndex τ (m' + 1) l]'(by rw [hLen]; exact literalIndex_lt_encLength τ hm l)
    refine ⟨π, List.ext_getElem (by rw [hLen, encodeInterpFin_length]) fun j hj1 _ => ?_⟩
    have hjEnc : j < encLength τ (m' + 1) := hLen ▸ hj1
    rw [encLength_eq_sum] at hjEnc
    obtain ⟨R, hlo, hhi⟩ := exists_fin_prefix_interval_cc
      (fun R : Fin τ.numRels => (m' + 1) ^ max (τ.arity R) 1 * 2) hjEnc
    have hRne : τ.arity R ≠ 0 := Nat.ne_of_gt (hPosArity R)
    have hmax : max (τ.arity R) 1 = τ.arity R := max_eq_left (hPosArity R)
    have hoff : (∑ S : Fin τ.numRels,
        if S < R then (m' + 1) ^ max (τ.arity S) 1 * 2 else 0) = relOffset τ (m' + 1) R :=
      (relOffset_eq_sum τ (m' + 1) R).symm
    rw [hoff] at hlo hhi
    rw [hmax] at hhi
    set rem := j - relOffset τ (m' + 1) R
    have hrem : rem < (m' + 1) ^ τ.arity R * 2 := by omega
    by_cases hpos : rem < (m' + 1) ^ τ.arity R
    · let l : Literal τ (Fin (m' + 1)) := ⟨R, true, finPowEquiv (m' + 1) (τ.arity R) ⟨rem, hpos⟩⟩
      have hidx : literalIndex τ (m' + 1) l = j := by
        rw [literalIndex_eq_of_ne_zero τ (m' + 1) l hRne]
        simp only [l, ↓reduceIte, add_zero, Equiv.symm_apply_apply]
        omega
      have hget := getElem_encodeInterpFin_literalIndex τ hm π l
      simpa [hidx, π] using hget.symm
    · have hrem2 : rem - (m' + 1) ^ τ.arity R < (m' + 1) ^ τ.arity R := by omega
      let l : Literal τ (Fin (m' + 1)) :=
        ⟨R, false, finPowEquiv (m' + 1) (τ.arity R) ⟨rem - (m' + 1) ^ τ.arity R, hrem2⟩⟩
      have hidx : literalIndex τ (m' + 1) l = j := by
        rw [literalIndex_eq_of_ne_zero τ (m' + 1) l hRne]
        simp only [l, Bool.false_eq_true, ↓reduceIte, Equiv.symm_apply_apply]
        omega
      have hget := getElem_encodeInterpFin_literalIndex τ hm π l
      simpa [hidx, π] using hget.symm

/-- Exact all-of-`K^*` variant of Theorem `thm:fo_aco` (`main.tex:1274-1288`): when every relation
symbol in `τ` has positive arity and `f : K^* → K` vanishes off valid encoding lengths,
`f ∈ FO_K(O, Arb_K)` over `τ` if and only if `f ∈ FAC⁰_K[O]`. -/
theorem fo_arb_eq_fac0_of_zero_off {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {τ : RelVocab} (hPosArity : ∀ R : Fin τ.numRels, 0 < τ.arity R)
    {O : Set RelOp} {f : List K → K}
    (hZeroOff : ∀ xs : List K, (∀ m : ℕ, xs.length ≠ encLength τ m) → f xs = 0) :
    InFOKOnVocab K bo τ O Set.univ f ↔ InFAC0With K bo O f := by
  classical
  constructor
  · intro hf
    obtain ⟨g, ⟨fam, hSize, hFanIn, ⟨d, hd⟩, hg⟩, hagree⟩ := (fo_arb_eq_fac0 bo f).mp hf
    let zeroCirc (n : ℕ) : SemiringCircuit K O n 1 :=
      (Formula.gate (σ := semiringArithSignature K O) (SemiringArithOp.const 0) Fin.elim0).toCircuit
    let fam' : SemiringCircuitFamily K O :=
      ⟨fun n => if ∃ m : ℕ, n = encLength τ m then fam.circuit n else zeroCirc n⟩
    refine ⟨fam', ?_, ?_, ⟨max d 1, fun n => ?_⟩, fun xs => ?_⟩
    · have hle : ∀ n, (fam'.circuit n).size ≤ (fam.circuit n).size + 1 := fun n => by
        dsimp only [fam']
        split_ifs
        · omega
        · simp [zeroCirc, Formula.size_toCircuit, Formula.size]
      exact (hSize.add (by fun_prop : Cslib.PolynomiallyBounded (fun _ : ℕ => 1))).mono_of_le hle
    · intro n
      dsimp only [fam']
      split_ifs with h
      · exact hFanIn n
      · exact Circuit.FanInAtMost.mono
          (fanInAtMost_toCircuit (r := 0) (by simp [Formula.FanInAtMost])) (by omega)
    · dsimp only [fam']
      split_ifs
      · exact (hd n).trans (le_max_left _ _)
      · exact ((Formula.depth_toCircuit_le _).trans
          (by simp [Formula.depth])).trans (le_max_right _ _)
    · rw [SemiringCircuitFamily.eval_eq]
      dsimp only [fam']
      split_ifs with hLen
      · obtain ⟨m, hm⟩ := hLen
        obtain ⟨π, hπ⟩ := exists_interp_of_length_eq_cc hPosArity hm
        have hev : (fam.circuit xs.length).eval (semiringArithInterpretation K bo O)
            (fun i => xs[i.1]'i.isLt) 0 = g xs := by
          simpa [SemiringCircuitFamily.eval_eq] using hg xs
        rw [hev, hπ, ← hagree m π]
      · push Not at hLen
        rw [hZeroOff xs hLen]
        simp [zeroCirc, Formula.eval_toCircuit, Formula.eval_gate]
  · intro hfac0
    exact (fo_arb_eq_fac0 bo f).mpr ⟨f, hfac0, fun _ _ => rfl⟩

/-! ### Comparison-Nesting Discrepancy Witness: Literal Unnested BNF (`main.tex:817`) vs.
`thm:fo_aco` -/

section UnnestedCounterexample

/-- Single unary relation vocabulary `τ₁ = {R¹}`. -/
def unaryRelVocab : RelVocab := ⟨1, fun _ => 1⟩

/-- The `FAC⁰_ℕ[{=}]` function `[x₀ ≠ x₁] = [[x₀ = x₁] = 0]` on lists of length `≥ 2`. -/
def neqFirstTwoNat (xs : List ℕ) : ℕ :=
  match xs with
  | x₀ :: x₁ :: _ => if x₀ = x₁ then 0 else 1
  | _ => 0

/-- `neqFirstTwoNat ∈ FAC⁰_ℕ[{=}]` via depth-2 constant-size arithmetic circuits using only `=`. -/
theorem neqFirstTwoNat_mem_fac0_eq :
    InFAC0With ℕ .unordered ({.eq} : Set RelOp) neqFirstTwoNat := by
  let circ : ∀ n : ℕ, SemiringCircuit ℕ ({.eq} : Set RelOp) n 1 := fun n =>
    if h : 2 ≤ n then
      let f : Formula (semiringArithSignature ℕ ({.eq} : Set RelOp)) n :=
        .gate (SemiringArithOp.rel .eq (Set.mem_singleton RelOp.eq))
          ![.gate (SemiringArithOp.rel .eq (Set.mem_singleton RelOp.eq))
              ![.input ⟨0, by omega⟩, .input ⟨1, by omega⟩],
            .gate (SemiringArithOp.const 0) Fin.elim0]
      f.toCircuit
    else
      (Formula.gate (SemiringArithOp.const 0) Fin.elim0).toCircuit
  refine ⟨⟨circ⟩, ?_, ?_, ?_, ?_⟩
  · have hbound : ∀ n, (circ n).size ≤ 3 := fun n => by
      dsimp only [circ]
      split_ifs with h
      · rw [Formula.size_toCircuit]
        simp [Formula.size, Fin.sum_univ_two]
      · rw [Formula.size_toCircuit]
        simp [Formula.size]
    have hpb : Cslib.PolynomiallyBounded (fun _ : ℕ => 3) := by fun_prop
    exact hpb.mono_of_le hbound
  · intro n
    dsimp only [circ]
    split_ifs with h
    · refine Circuit.FanInAtMost.mono (fanInAtMost_toCircuit (r := 2) ?_) (by omega)
      refine ⟨by simp, fun j => ?_⟩
      fin_cases j
      · refine ⟨by simp, fun k => ?_⟩
        fin_cases k <;> simp [Formula.FanInAtMost]
      · simp [Formula.FanInAtMost]
    · refine Circuit.FanInAtMost.mono (fanInAtMost_toCircuit (r := 0) ?_) (by omega)
      simp [Formula.FanInAtMost]
  · refine ⟨2, fun n => ?_⟩
    dsimp only [circ]
    split_ifs with h
    · refine (Formula.depth_toCircuit_le _).trans ?_
      simp only [Formula.depth]
      let sub : Fin 2 → Formula (semiringArithSignature ℕ ({.eq} : Set RelOp)) n :=
        ![Formula.gate (SemiringArithOp.rel .eq (Set.mem_singleton RelOp.eq))
            ![Formula.input ⟨0, by omega⟩, Formula.input ⟨1, by omega⟩],
          Formula.gate (SemiringArithOp.const 0) Fin.elim0]
      have hsup1 : Finset.univ.sup (fun j : Fin 2 => (sub j).depth) ≤ 1 := by
        refine Finset.sup_le fun j _ => ?_
        fin_cases j
        · simp only [sub]
          have hsup0 : Finset.univ.sup (fun k : Fin 2 =>
              (![Formula.input (σ := semiringArithSignature ℕ {.eq}) (n := n) ⟨0, by omega⟩,
                 Formula.input (σ := semiringArithSignature ℕ {.eq}) (n := n) ⟨1, by omega⟩]
                k).depth) ≤ 0 := by
            refine Finset.sup_le fun k _ => ?_
            fin_cases k <;> simp
          exact Nat.succ_le_succ hsup0
        · simp [sub]
      exact Nat.succ_le_succ hsup1
    · exact (Formula.depth_toCircuit_le _).trans (by simp [Formula.depth])
  · intro xs
    rw [SemiringCircuitFamily.eval_eq]
    rcases xs with _ | ⟨x₀, _ | ⟨x₁, rest⟩⟩
    · simp [circ, neqFirstTwoNat, Formula.eval_toCircuit, Formula.eval_gate]
    · simp [circ, neqFirstTwoNat, Formula.eval_toCircuit, Formula.eval_gate]
    · have h2 : 2 ≤ (x₀ :: x₁ :: rest).length := by simp
      simp only [circ, h2, ↓reduceDIte, Formula.eval_toCircuit, Formula.eval_gate,
        semiringArithInterpretation_rel, semiringArithInterpretation_const,
        BranchOrder.relChar_eq, Matrix.cons_val_zero, Matrix.cons_val_one, neqFirstTwoNat]
      by_cases hx : x₀ = x₁ <;> simp [hx]

private def twoValInterp (a b : ℕ) : KInterp unaryRelVocab (Fin 1) ℕ :=
  fun l => if l.pos then a else b

private theorem encodeInterpFin_twoValInterp (a b : ℕ) :
    encodeInterpFin unaryRelVocab (twoValInterp a b) = [a, b] := by
  have h1 : encodeInterpFin unaryRelVocab (twoValInterp a b) =
      encodeRel unaryRelVocab (twoValInterp a b) ⟨0, by simp [unaryRelVocab]⟩ := by
    rw [encodeInterpFin_eq_flatten]
    simp [unaryRelVocab]
  rw [h1, encodeRel_eq_of_ne_zero _ _ _ (by simp [unaryRelVocab])]
  simp [unaryRelVocab, twoValInterp]

private theorem pure_eval_eq_mvPoly {σ : RelVocab} (ρ : BuiltInInterp σ ℕ)
    (φ : FOExtFormula unaryRelVocab σ ({.eq} : Set RelOp)) (hpure : φ.IsPureExtFO) :
    ∀ (s : ℕ → Option (Fin 1)),
      ∃ p : MvPolynomial (Fin 2) ℕ,
        ∀ a b : ℕ, φ.evalOpt .unordered (twoValInterp a b) ρ s = MvPolynomial.eval ![a, b] p := by
  induction φ with
  | eqVar x y =>
    intro s
    refine ⟨MvPolynomial.C (match s x, s y with
      | some u, some v => if u = v then 1 else 0 | _, _ => 0), fun a b => ?_⟩
    cases hx : s x <;> cases hy : s y <;> simp [hx, hy]
  | neqVar x y =>
    intro s
    refine ⟨MvPolynomial.C (match s x, s y with
      | some u, some v => if u ≠ v then 1 else 0 | _, _ => 0), fun a b => ?_⟩
    cases hx : s x <;> cases hy : s y <;> simp [hx, hy]
  | relAtom R vs =>
    intro s
    by_cases h : ∀ i, (s (vs i)).isSome
    · refine ⟨MvPolynomial.X 0, fun a b => ?_⟩
      simp [h, ↓reduceDIte, twoValInterp]
    · refine ⟨0, fun a b => ?_⟩
      simp [h, ↓reduceDIte]
  | negRelAtom R vs =>
    intro s
    by_cases h : ∀ i, (s (vs i)).isSome
    · refine ⟨MvPolynomial.X 1, fun a b => ?_⟩
      simp [h, ↓reduceDIte, twoValInterp]
    · refine ⟨0, fun a b => ?_⟩
      simp [h, ↓reduceDIte]
  | builtInAtom P vs =>
    intro s
    refine ⟨MvPolynomial.C (if h : ∀ i, (s (vs i)).isSome then
      ρ 1 ⟨P, true, fun i => (s (vs i)).get (h i)⟩ else 0), fun a b => ?_⟩
    simp
  | negBuiltInAtom P vs =>
    intro s
    refine ⟨MvPolynomial.C (if h : ∀ i, (s (vs i)).isSome then
      ρ 1 ⟨P, false, fun i => (s (vs i)).get (h i)⟩ else 0), fun a b => ?_⟩
    simp
  | and φ ψ ih1 ih2 =>
    intro s
    have ⟨hp1, hp2⟩ := (FOExtFormula.isPureExtFO_and_iff φ ψ).mp hpure
    obtain ⟨p₁, hp₁⟩ := ih1 hp1 s
    obtain ⟨p₂, hp₂⟩ := ih2 hp2 s
    refine ⟨p₁ * p₂, fun a b => ?_⟩
    simp [hp₁, hp₂]
  | or φ ψ ih1 ih2 =>
    intro s
    have ⟨hp1, hp2⟩ := (FOExtFormula.isPureExtFO_or_iff φ ψ).mp hpure
    obtain ⟨p₁, hp₁⟩ := ih1 hp1 s
    obtain ⟨p₂, hp₂⟩ := ih2 hp2 s
    refine ⟨p₁ + p₂, fun a b => ?_⟩
    simp [hp₁, hp₂]
  | exists_ x φ ih =>
    intro s
    have hp1 := (FOExtFormula.isPureExtFO_exists_iff x φ).mp hpure
    obtain ⟨p, hp⟩ := ih hp1 (Function.update s x (some 0))
    refine ⟨p, fun a b => ?_⟩
    simp [hp]
  | forall_ x φ ih =>
    intro s
    have hp1 := (FOExtFormula.isPureExtFO_forall_iff x φ).mp hpure
    obtain ⟨p, hp⟩ := ih hp1 (Function.update s x (some 0))
    refine ⟨p, fun a b => ?_⟩
    simp [hp]
  | cmp op hop φ ψ _ _ =>
    exact False.elim (FOExtFormula.not_isPureExtFO_cmp op hop φ ψ hpure)

private theorem unnested_eval_poly_bounds {σ : RelVocab} (ρ : BuiltInInterp σ ℕ)
    (φ : FOExtFormula unaryRelVocab σ ({.eq} : Set RelOp)) (hunn : φ.IsUnnested) :
    ∀ (s : ℕ → Option (Fin 1)),
      ∃ (P : MvPolynomial (Fin 2) ℕ)
        (L : List (MvPolynomial (Fin 2) ℕ × MvPolynomial (Fin 2) ℕ)),
        (∀ pq ∈ L, pq.1 ≠ pq.2) ∧
        (∀ a b : ℕ, MvPolynomial.eval ![a, b] P ≤ φ.evalOpt .unordered (twoValInterp a b) ρ s) ∧
        (∀ a b : ℕ,
          (∀ pq ∈ L, MvPolynomial.eval ![a, b] pq.1 ≠ MvPolynomial.eval ![a, b] pq.2) →
          φ.evalOpt .unordered (twoValInterp a b) ρ s = MvPolynomial.eval ![a, b] P) := by
  induction φ with
  | eqVar x y =>
    intro s
    obtain ⟨p, hp⟩ := pure_eval_eq_mvPoly ρ (.eqVar x y) (by simp) s
    exact ⟨p, [], by simp, fun a b => (hp a b).ge, fun a b _ => hp a b⟩
  | neqVar x y =>
    intro s
    obtain ⟨p, hp⟩ := pure_eval_eq_mvPoly ρ (.neqVar x y) (by simp) s
    exact ⟨p, [], by simp, fun a b => (hp a b).ge, fun a b _ => hp a b⟩
  | relAtom R vs =>
    intro s
    obtain ⟨p, hp⟩ := pure_eval_eq_mvPoly ρ (.relAtom R vs) (by simp) s
    exact ⟨p, [], by simp, fun a b => (hp a b).ge, fun a b _ => hp a b⟩
  | negRelAtom R vs =>
    intro s
    obtain ⟨p, hp⟩ :=
      pure_eval_eq_mvPoly ρ (.negRelAtom R vs) (by simp) s
    exact ⟨p, [], by simp, fun a b => (hp a b).ge, fun a b _ => hp a b⟩
  | builtInAtom P vs =>
    intro s
    obtain ⟨p, hp⟩ :=
      pure_eval_eq_mvPoly ρ (.builtInAtom P vs) (by simp) s
    exact ⟨p, [], by simp, fun a b => (hp a b).ge, fun a b _ => hp a b⟩
  | negBuiltInAtom P vs =>
    intro s
    obtain ⟨p, hp⟩ :=
      pure_eval_eq_mvPoly ρ (.negBuiltInAtom P vs) (by simp) s
    exact ⟨p, [], by simp, fun a b => (hp a b).ge, fun a b _ => hp a b⟩
  | and φ ψ ih1 ih2 =>
    intro s
    have ⟨hu1, hu2⟩ := (FOExtFormula.isUnnested_and_iff φ ψ).mp hunn
    obtain ⟨P₁, L₁, hd₁, hle₁, heq₁⟩ := ih1 hu1 s
    obtain ⟨P₂, L₂, hd₂, hle₂, heq₂⟩ := ih2 hu2 s
    refine ⟨P₁ * P₂, L₁ ++ L₂, ?_, ?_, ?_⟩
    · intro pq hpq
      rcases List.mem_append.mp hpq with h | h
      · exact hd₁ pq h
      · exact hd₂ pq h
    · intro a b
      simp only [FOExtFormula.evalOpt_and, map_mul]
      exact Nat.mul_le_mul (hle₁ a b) (hle₂ a b)
    · intro a b hne
      simp only [FOExtFormula.evalOpt_and, map_mul]
      rw [heq₁ a b fun pq hpq => hne pq (List.mem_append_left _ hpq),
          heq₂ a b fun pq hpq => hne pq (List.mem_append_right _ hpq)]
  | or φ ψ ih1 ih2 =>
    intro s
    have ⟨hu1, hu2⟩ := (FOExtFormula.isUnnested_or_iff φ ψ).mp hunn
    obtain ⟨P₁, L₁, hd₁, hle₁, heq₁⟩ := ih1 hu1 s
    obtain ⟨P₂, L₂, hd₂, hle₂, heq₂⟩ := ih2 hu2 s
    refine ⟨P₁ + P₂, L₁ ++ L₂, ?_, ?_, ?_⟩
    · intro pq hpq
      rcases List.mem_append.mp hpq with h | h
      · exact hd₁ pq h
      · exact hd₂ pq h
    · intro a b
      simp only [FOExtFormula.evalOpt_or, map_add]
      exact Nat.add_le_add (hle₁ a b) (hle₂ a b)
    · intro a b hne
      simp only [FOExtFormula.evalOpt_or, map_add]
      rw [heq₁ a b fun pq hpq => hne pq (List.mem_append_left _ hpq),
          heq₂ a b fun pq hpq => hne pq (List.mem_append_right _ hpq)]
  | exists_ x φ ih =>
    intro s
    have hu1 := (FOExtFormula.isUnnested_exists_iff x φ).mp hunn
    obtain ⟨P, L, hd, hle, heq⟩ := ih hu1 (Function.update s x (some 0))
    refine ⟨P, L, hd, fun a b => ?_, fun a b hne => ?_⟩
    · simpa [Fin.sum_univ_one] using hle a b
    · simpa [Fin.sum_univ_one] using heq a b hne
  | forall_ x φ ih =>
    intro s
    have hu1 := (FOExtFormula.isUnnested_forall_iff x φ).mp hunn
    obtain ⟨P, L, hd, hle, heq⟩ := ih hu1 (Function.update s x (some 0))
    refine ⟨P, L, hd, fun a b => ?_, fun a b hne => ?_⟩
    · simpa [Fin.prod_univ_one] using hle a b
    · simpa [Fin.prod_univ_one] using heq a b hne
  | cmp op hop φ ψ _ _ =>
    intro s
    have hop_eq : op = .eq := Set.mem_singleton_iff.mp hop
    subst hop_eq
    have ⟨hp1, hp2⟩ := (FOExtFormula.isUnnested_cmp_iff .eq hop φ ψ).mp hunn
    obtain ⟨p₁, hp₁⟩ := pure_eval_eq_mvPoly ρ φ hp1 s
    obtain ⟨p₂, hp₂⟩ := pure_eval_eq_mvPoly ρ ψ hp2 s
    by_cases hpeq : p₁ = p₂
    · subst hpeq
      refine ⟨1, [], by simp, fun a b => ?_, fun a b _ => ?_⟩
      · simp [hp₁, hp₂]
      · simp [hp₁, hp₂]
    · refine ⟨0, [(p₁, p₂)], by simp [hpeq], fun a b => by simp, fun a b hne => ?_⟩
      have hne' : MvPolynomial.eval ![a, b] p₁ ≠ MvPolynomial.eval ![a, b] p₂ :=
        hne (p₁, p₂) (by simp)
      simp [hp₁, hp₂, hne']

/-- **Counterexample to literal unnested BNF (`main.tex:817`) in Theorem `thm:fo_aco`**:
over `K = ℕ`, `O = {=}`, and `τ₁ = {R¹}`, `neqFirstTwoNat` lies in `FAC⁰_ℕ[{=}]` (proved by
`neqFirstTwoNat_mem_fac0_eq`), yet no unnested `FO({=}, Arb_ℕ)` sentence defines it. -/
theorem exists_fac0_not_unnested_fo :
    ∃ f : List ℕ → ℕ,
      InFAC0With ℕ .unordered ({.eq} : Set RelOp) f ∧
      ¬ InUnnestedFOKOnVocab ℕ .unordered unaryRelVocab ({.eq} : Set RelOp) Set.univ f := by
  classical
  refine ⟨neqFirstTwoNat, neqFirstTwoNat_mem_fac0_eq, ?_⟩
  rintro ⟨σ, ρ, φ, _, _, hunn, hagree⟩
  obtain ⟨P, L, hdist, hle, heq⟩ := unnested_eval_poly_bounds ρ φ hunn (fun _ => none)
  have h11 : MvPolynomial.eval ![1, 1] P = 0 := by
    have hle1 := hle 1 1
    have hag1 := hagree 1 (twoValInterp 1 1)
    rw [encodeInterpFin_twoValInterp, neqFirstTwoNat, FOExtFormula.evalSentence_eq] at hag1
    simp only [↓reduceIte] at hag1
    omega
  have hP0 : P = 0 := by
    rw [MvPolynomial.eval_eq'] at h11
    have hsum0 : ∑ d ∈ P.support, P.coeff d = 0 := by
      simpa using h11
    rw [Finset.sum_eq_zero_iff] at hsum0
    ext d
    by_cases hd : d ∈ P.support
    · exact hsum0 d hd
    · exact MvPolynomial.notMem_support_iff.mp hd
  let castHom : ℕ →+* ℤ := Nat.castRingHom ℤ
  let Q : MvPolynomial (Fin 2) ℤ :=
    (MvPolynomial.X 0 - MvPolynomial.X 1) *
      ∏ pq ∈ L.toFinset, (MvPolynomial.map castHom pq.1 - MvPolynomial.map castHom pq.2)
  have hQne : Q ≠ 0 := by
    refine mul_ne_zero ?_ ?_
    · intro hsub
      have h01 : (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) = MvPolynomial.X 1 :=
        sub_eq_zero.mp hsub
      have := congrArg (MvPolynomial.eval ![(0 : ℤ), 1]) h01
      simp at this
    · rw [Finset.prod_ne_zero_iff]
      intro pq hpq hsub
      have hpqL : pq ∈ L := List.mem_toFinset.mp hpq
      have hmap : MvPolynomial.map castHom pq.1 = MvPolynomial.map castHom pq.2 :=
        sub_eq_zero.mp hsub
      exact hdist pq hpqL (MvPolynomial.map_injective castHom Nat.cast_injective hmap)
  have hinf : (Set.range ((↑) : ℕ → ℤ)).Infinite :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hex : ∃ a b : ℕ, MvPolynomial.eval ![(a : ℤ), (b : ℤ)] Q ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hQne
    refine MvPolynomial.funext_set (fun _ : Fin 2 => Set.range ((↑) : ℕ → ℤ)) (fun _ => hinf) ?_
    intro x hx
    obtain ⟨a, ha⟩ := hx 0 (Set.mem_univ 0)
    obtain ⟨b, hb⟩ := hx 1 (Set.mem_univ 1)
    have hx_eq : x = ![(a : ℤ), (b : ℤ)] := by
      ext i; fin_cases i <;> simp [ha, hb]
    rw [hx_eq, hall a b, map_zero]
  obtain ⟨a, b, hQab⟩ := hex
  have hab : a ≠ b := by
    intro h
    subst h
    apply hQab
    simp [Q]
  have hLne : ∀ pq ∈ L, MvPolynomial.eval ![a, b] pq.1 ≠ MvPolynomial.eval ![a, b] pq.2 := by
    intro pq hpq heval
    apply hQab
    have hmem : pq ∈ L.toFinset := List.mem_toFinset.mpr hpq
    have hfac : MvPolynomial.eval ![(a : ℤ), (b : ℤ)]
        (MvPolynomial.map castHom pq.1 - MvPolynomial.map castHom pq.2) = 0 := by
      rw [map_sub]
      have hcast_ev (p : MvPolynomial (Fin 2) ℕ) :
          MvPolynomial.eval ![(a : ℤ), (b : ℤ)] (MvPolynomial.map castHom p) =
            (MvPolynomial.eval ![a, b] p : ℤ) := by
        rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq']
        simp only [castHom, eq_natCast, Nat.cast_sum, Nat.cast_mul, Nat.cast_prod, Nat.cast_pow]
        refine Finset.sum_congr rfl fun d _ => congrArg _ (Finset.prod_congr rfl fun i _ => ?_)
        fin_cases i <;> rfl
      rw [hcast_ev, hcast_ev, heval, sub_self]
    simp only [Q, map_mul, map_prod]
    rw [Finset.prod_eq_zero hmem hfac, mul_zero]
  have hval := heq a b hLne
  rw [hP0, map_zero] at hval
  have hag := hagree 1 (twoValInterp a b)
  rw [encodeInterpFin_twoValInterp, neqFirstTwoNat, FOExtFormula.evalSentence_eq] at hag
  simp only [hab, ↓reduceIte] at hag
  omega

end UnnestedCounterexample

end Papers.arxiv_2502_12939
