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

public import Papers.arxiv_2502_12939.CircuitCharacterization
public import Papers.arxiv_2502_12939.ModelCheckingAlgo
public import Papers.arxiv_2502_12939.ModelCheckingExt
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Basic.Countable.Basic
import Mathlib.Basic.Countable.Defs
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 Model Checking: Main Theorem, Corollaries 1–3, Disproof & Repairs (`ModelChecking`)

This module packages all Section 3 headline results (`main.tex:1170-1262`) of `arXiv:2502.12939`
together with unconditional non-degenerate joint non-vacuity witnesses:

## Main results

* `Papers.arxiv_2502_12939.modelChecking_ktm_time_space` & `modelChecking_bss_time_space`:
  **Section 3 Theorem (`main.tex:1187-1191`)** — evaluating any `FO(O)` formula `φ` over any
  `K`-interpretation `π` (with partial assignment `s`) on a `K`-Turing machine and on a `BSS_K`
  machine in time `O(n² · |φ| · (max m 1)^{|φ|})` and space `O(n + |φ| · m)`.
* `Papers.arxiv_2502_12939.not_exists_modelChecking_at_empty_domain`:
  nonemptiness (`0 < m`) obstruction showing `enc(π)` collapses distinct `0`-ary interpretations at
  `m = 0`.
* `Papers.arxiv_2502_12939.exists_mem_FOK_arb_not_bssComputable`:
  **Disproof of unrestricted Section 3 Corollary 1 (`main.tex:1245-1248`)** — for every
  countable nontrivial commutative semiring `K`, branching mode `bo`, nonempty vocabulary `τ`, and
  comparison set `O`, there exists a function `f ∈ FO_K(O, Arb_K)` (witnessed by an unnested
  0-ary built-in sentence) that is not computed by ANY `BSS_K` machine (even with unbounded time
  and space), hence not in `PSPACE_K`.
* `Papers.arxiv_2502_12939.corollary1_repair_empty_builtIn` (**Repair 1**) and
  `Papers.arxiv_2502_12939.corollary1_repair_polySpace_builtIn` (**Repair 2**):
  sharp repairs to Section 3 Corollary 1 (`FO_K(O) ⊆ PSPACE_K` and
  `FO_K(O, PolySpaceArb) ⊆ PSPACE_K` on encoded `K`-interpretations).
* `Papers.arxiv_2502_12939.fokMCFixed_inPK`:
  **Section 3 Corollary 2 (`main.tex:1253-1255`)** — for every fixed `φ ∈ FO(O)`,
  `FOKMCFixed K bo φ ∈ P_K`.
* `Papers.arxiv_2502_12939.fokMC_inPSPACEK`:
  **Section 3 Corollary 3 (`main.tex:1260-1262`)** — combined model checking
  `FOKMC K bo O ∈ PSPACE_K`.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

section MainTheoremAndCorollaries

variable {K : Type u} [CommSemiring K] {bo : BranchOrder K}

/-! ### Section 3 Theorem (`main.tex:1187-1191`): Model-Checking Time & Space Bounds -/

/-- **Section 3 Theorem (`main.tex:1187-1191`), `K`-Turing machine form**: there exists a single
`K`-Turing machine `M` evaluating every valid encoded tuple `(π, φ, s)` (`0 < m`) to
`[evalFOPartial bo π s φ]` in time `O(n² · |φ| · (max m 1)^{|φ|})` and space `O(n + |φ| · m)`. -/
theorem modelChecking_ktm_time_space [Nontrivial K] (O : Set RelOp) (hO : bo.AllowsSet O) :
    ∃ (M : KTuringMachine K bo) (C : ℕ),
      ∀ (τ : RelVocab) (m : ℕ) (_hm : 0 < m) (φ : FOFormula τ O) (s : List (ℕ × Fin m))
        (π : KInterp τ (Fin m) K),
        let xs := encodeMCInput τ φ s π
        ∃ t ≤ C * ((xs.length + 1) ^ 2 * φ.size * (max m 1) ^ φ.size),
          M.HaltsWith xs [evalFOPartial bo π s φ] t ∧
          M.spaceUsed xs t ≤ C * (xs.length + φ.size * m + 1) := by
  refine ⟨(evalMCProg (K := K) (bo := bo) O hO).toMachine .rZero, 500000,
    fun τ m hm φ s π => ?_⟩
  dsimp only
  obtain ⟨t, ht, hHalt, hSp⟩ := evalMCProg_halts_valid (K := K) (bo := bo) O hO τ hm φ s π
  refine ⟨t, ?_, hHalt, ?_⟩
  · simpa [mul_assoc] using ht
  · omega

/-- **Section 3 Theorem (`main.tex:1187-1191`), `BSS_K` machine form**: via Lemma `lemma:turing`
(`exists_bss_simulating_ktm`), there exists a single `BSS_K` machine `M` evaluating every valid
encoded tuple `(π, φ, s)` (`0 < m`) to `[evalFOPartial bo π s φ]` in time
`O(n² · |φ| · (max m 1)^{|φ|})` and space `O(n + |φ| · m)`. -/
theorem modelChecking_bss_time_space [Nontrivial K] (O : Set RelOp) (hO : bo.AllowsSet O) :
    ∃ (M : BSSMachine K bo) (C : ℕ),
      ∀ (τ : RelVocab) (m : ℕ) (_hm : 0 < m) (φ : FOFormula τ O) (s : List (ℕ × Fin m))
        (π : KInterp τ (Fin m) K),
        let xs := encodeMCInput τ φ s π
        ∃ t ≤ C * ((xs.length + 1) ^ 2 * φ.size * (max m 1) ^ φ.size),
          M.HaltsWith xs [evalFOPartial bo π s φ] t ∧
          M.spaceUsed xs t ≤ C * (xs.length + φ.size * m + 1) := by
  let Mktm := (evalMCProg (K := K) (bo := bo) O hO).toMachine .rZero
  obtain ⟨Mbss, c, hSim⟩ := exists_bss_simulating_ktm Mktm
  refine ⟨Mbss, c * 500002 + 41 * c + 1, fun τ m hm φ s π => ?_⟩
  dsimp only
  set xs := encodeMCInput τ φ s π
  set n := xs.length
  obtain ⟨tK, htK, hHaltK, hSpK⟩ := evalMCProg_halts_valid (K := K) (bo := bo) O hO τ hm φ s π
  obtain ⟨tB, htB, hHaltB, hSpB⟩ := hSim xs [evalFOPartial bo π s φ] tK hHaltK
  change tB ≤ c * (tK + n * n + [evalFOPartial bo π s φ].length *
    [evalFOPartial bo π s φ].length + 1) at htB
  change Mktm.spaceUsed xs tK ≤ 12 * n + φ.size * m + 40 at hSpK
  have hSz1 : 1 ≤ φ.size := FOFormula.size_pos φ
  have hPow1 : 1 ≤ (max m 1) ^ φ.size := Nat.one_le_pow _ _ (by omega)
  have hProd1 : 1 ≤ φ.size * (max m 1) ^ φ.size := Nat.mul_pos hSz1 hPow1
  have hNN : n * n + 2 ≤ 2 * ((n + 1) ^ 2 * φ.size * (max m 1) ^ φ.size) := by
    have h1 : n * n + 2 ≤ 2 * (n + 1) ^ 2 := by nlinarith only
    have h2 : (n + 1) ^ 2 ≤ (n + 1) ^ 2 * (φ.size * (max m 1) ^ φ.size) :=
      Nat.le_mul_of_pos_right _ hProd1
    have h3 : (n + 1) ^ 2 * (φ.size * (max m 1) ^ φ.size) =
        (n + 1) ^ 2 * φ.size * (max m 1) ^ φ.size := by ring
    omega
  refine ⟨tB, ?_, hHaltB, ?_⟩
  · have hSum : tK + n * n + [evalFOPartial bo π s φ].length *
        [evalFOPartial bo π s φ].length + 1 ≤
        500002 * ((n + 1) ^ 2 * φ.size * (max m 1) ^ φ.size) := by
      simp only [List.length_singleton, mul_one]
      have htK' : tK ≤ 500000 * ((n + 1) ^ 2 * φ.size * (max m 1) ^ φ.size) := by
        simpa [mul_assoc] using htK
      omega
    have hMul := Nat.mul_le_mul_left c hSum
    have hCoeff : c * 500002 ≤ c * 500002 + 41 * c + 1 := by omega
    have hMul2 := Nat.mul_le_mul_right ((n + 1) ^ 2 * φ.size * (max m 1) ^ φ.size) hCoeff
    have hAssoc : c * (500002 * ((n + 1) ^ 2 * φ.size * (max m 1) ^ φ.size)) =
        (c * 500002) * ((n + 1) ^ 2 * φ.size * (max m 1) ^ φ.size) := by ring
    omega
  · have hSp1 : Mktm.spaceUsed xs tK ≤ 40 * (n + φ.size * m + 1) := by omega
    have hSp2 : c * Mktm.spaceUsed xs tK + c ≤ 41 * c * (n + φ.size * m + 1) := by
      have h1 := Nat.mul_le_mul_left c hSp1
      have h2 : c * (40 * (n + φ.size * m + 1)) + c ≤ 41 * c * (n + φ.size * m + 1) := by
        have hle : c ≤ c * (n + φ.size * m + 1) := Nat.le_mul_of_pos_right c (by omega)
        have hr : c * (40 * (n + φ.size * m + 1)) + c * (n + φ.size * m + 1) =
            41 * c * (n + φ.size * m + 1) := by ring
        omega
      omega
    have hCoeff : 41 * c ≤ c * 500002 + 41 * c + 1 := by omega
    have hSp3 := Nat.mul_le_mul_right (n + φ.size * m + 1) hCoeff
    omega

/-! ### Section 3 Corollary 1 (`main.tex:1245-1248`): Disproof and Repairs 1 & 2 -/

omit [CommSemiring K] in
private theorem countable_bssCompOp [Countable K] : Countable (BSSCompOp K) := by
  let f : BSSCompOp K → (ℤ × ℤ × ℤ) ⊕ (ℤ × ℤ × ℤ) ⊕ (ℤ × K)
    | .add i j k => .inl (i, j, k)
    | .mul i j k => .inr (.inl (i, j, k))
    | .const i c => .inr (.inr (i, c))
  refine Function.Injective.countable (f := f) ?_
  intro a b h
  cases a <;> cases b <;>
    simp only [f, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl

private theorem countable_bssShiftDir : Countable BSSShiftDir := by
  let f : BSSShiftDir → Bool | .left => true | .right => false
  refine Function.Injective.countable (f := f) ?_
  intro a b h; cases a <;> cases b <;> simp only [f, reduceCtorEq] at h <;> rfl

omit [CommSemiring K] in
private theorem countable_bssNode [Countable K] (N : ℕ) : Countable (BSSNode K N) := by
  have : Countable (BSSCompOp K) := countable_bssCompOp
  have : Countable BSSShiftDir := countable_bssShiftDir
  let f : BSSNode K N →
      Fin N ⊕ Unit ⊕ (BSSCompOp K × Fin N) ⊕ (Fin N × Fin N) ⊕ (BSSShiftDir × Fin N)
    | .input next => .inl next
    | .output => .inr (.inl ())
    | .compute op next => .inr (.inr (.inl (op, next)))
    | .branch neg pos => .inr (.inr (.inr (.inl (neg, pos))))
    | .shift dir next => .inr (.inr (.inr (.inr (dir, next))))
  refine Function.Injective.countable (f := f) ?_
  intro a b h
  cases a <;> cases b <;>
    simp only [f, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
  · rw [h]
  · rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · obtain ⟨rfl, rfl⟩ := h; rfl

omit [CommSemiring K] in
/-- Over any countable semiring `K`, the type of `BSS_K` machines is countable. -/
theorem countable_bssMachine [Countable K] (bo : BranchOrder K) : Countable (BSSMachine K bo) := by
  have : ∀ N : ℕ, Countable (BSSNode K N) := countable_bssNode
  let f : BSSMachine K bo → Σ N : ℕ, (Fin N → BSSNode K N) := fun M => ⟨M.numNodes, M.nodes⟩
  refine Function.Injective.countable (f := f) ?_
  intro M₁ M₂ h
  cases M₁; cases M₂
  simp only [f, Sigma.mk.inj_iff] at h
  obtain ⟨rfl, hnodes⟩ := h
  simp only [heq_eq_eq] at hnodes
  subst hnodes
  rfl

private theorem bssMachine_haltsWith_unique [Nontrivial K] {M : BSSMachine K bo}
    {xs ys₁ ys₂ : List K}
    {t₁ t₂ : ℕ} (h₁ : M.HaltsWith xs ys₁ t₁) (h₂ : M.HaltsWith xs ys₂ t₂) : ys₁ = ys₂ := by
  have h1' := M.haltsWith_iff.mp (h₁.mono (le_max_left t₁ t₂))
  have h2' := M.haltsWith_iff.mp (h₂.mono (le_max_right t₁ t₂))
  exact h1'.2.symm.trans h2'.2

/-- **Empty-domain (`m = 0`) obstruction for `enc(π)` model checking**:
for a `0`-ary relation symbol `R⁰`, `encodeInterpFin ⟨1, fun _ => 0⟩ π = []` at `m = 0`
regardless of `π(R())`, so `encodeMCInput` collapses distinct `K`-interpretations at `m = 0` and no
`BSS_K` algorithm can recover `evalFOPartial` from `encodeMCInput` when `m = 0`. -/
theorem not_exists_modelChecking_at_empty_domain [Nontrivial K] (O : Set RelOp) :
    let τ : RelVocab := ⟨1, fun _ => 0⟩
    let φ : FOFormula τ O := .relAtom 0 Fin.elim0
    ∃ (π₀ π₁ : KInterp τ (Fin 0) K),
      encodeMCInput τ φ [] π₀ = encodeMCInput τ φ [] π₁ ∧
      evalFOPartial bo π₀ [] φ ≠ evalFOPartial bo π₁ [] φ ∧
      ¬ ∃ M : BSSMachine K bo, ∀ (π : KInterp τ (Fin 0) K),
        ∃ t : ℕ, M.HaltsWith (encodeMCInput τ φ [] π) [evalFOPartial bo π [] φ] t := by
  intro τ φ
  let π₀ : KInterp τ (Fin 0) K := fun _ => 0
  let π₁ : KInterp τ (Fin 0) K := fun _ => 1
  have hNil : ∀ π : KInterp τ (Fin 0) K, encodeInterpFin τ π = [] := fun π => by
    rw [List.eq_nil_iff_length_eq_zero, encodeInterpFin_length, encLength_eq_sum]
    simp [τ]
  have hEnc : encodeMCInput τ φ [] π₀ = encodeMCInput τ φ [] π₁ :=
    show encodeToks K (encodeHdrBody τ 0 φ [] ++ [.endHdr]) ++ encodeInterpFin τ π₀ =
        encodeToks K (encodeHdrBody τ 0 φ [] ++ [.endHdr]) ++ encodeInterpFin τ π₁ by
      rw [hNil π₀, hNil π₁]
  have hVal0 : evalFOPartial bo π₀ [] φ = (0 : K) := by
    simp [φ, evalFOPartial_relAtom, Fin.elim0, π₀]
  have hVal1 : evalFOPartial bo π₁ [] φ = (1 : K) := by
    simp [φ, evalFOPartial_relAtom, Fin.elim0, π₁]
  have hNe : evalFOPartial bo π₀ [] φ ≠ evalFOPartial bo π₁ [] φ := by
    rw [hVal0, hVal1]
    exact zero_ne_one
  refine ⟨π₀, π₁, hEnc, hNe, ?_⟩
  rintro ⟨M, hM⟩
  obtain ⟨t₀, ht₀⟩ := hM π₀
  obtain ⟨t₁, ht₁⟩ := hM π₁
  rw [hEnc] at ht₀
  exact hNe (List.cons.inj (bssMachine_haltsWith_unique ht₀ ht₁)).1

/-- **Disproof of unrestricted Section 3 Corollary 1 (`main.tex:1245-1248`)**:
over every countable nontrivial commutative semiring `K` (including `ℕ`, `ℤ`, `ℚ`, `BoolSemiring`,
`MinTropical (WithTop ℤ)`), every branching order `bo`, every nonempty vocabulary `τ`, and every
comparison set `O`, there exists a function `f : K^* → K` in `FO_K(O, Arb_K)` (even witnessed by
an unnested, quantifier-free 0-ary built-in sentence, and vanishing off valid encoding lengths)
that is NOT computed on valid encodings by ANY `BSS_K` machine (even with unbounded time and space),
and hence is not in `PSPACE_K`. -/
theorem exists_mem_FOK_arb_not_bssComputable [Countable K] [Nontrivial K]
    (bo : BranchOrder K) (τ : RelVocab) (hτ : 0 < τ.numRels) (O : Set RelOp) :
    ∃ f : List K → K,
      InUnnestedFOKOnVocab K bo τ O Set.univ f ∧
      InFOKOnVocab K bo τ O Set.univ f ∧
      (∀ xs : List K, (∀ m : ℕ, xs.length ≠ encLength τ m) → f xs = 0) ∧
      ¬ ∃ M : BSSMachine K bo, ∀ (m : ℕ) (π : KInterp τ (Fin m) K),
        ∃ t : ℕ, M.HaltsWith (encodeInterpFin τ π) [f (encodeInterpFin τ π)] t := by
  classical
  have : Countable (BSSMachine K bo) := countable_bssMachine bo
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat (BSSMachine K bo)
  let zeroEnc : ℕ → List K := fun k =>
    encodeInterpFin τ (fun _ : Literal τ (Fin (k + 1)) => (0 : K))
  let diagVal : ℕ → K := fun k =>
    if ∃ M : BSSMachine K bo, idx M = k ∧ ∃ t : ℕ, M.HaltsWith (zeroEnc k) [0] t then 1 else 0
  let σ : RelVocab := ⟨1, fun _ => 0⟩
  let ρ : BuiltInInterp σ K := fun m _ => if m = 0 then 0 else diagVal (m - 1)
  let φ : FOExtFormula τ σ O := .builtInAtom 0 Fin.elim0
  let f : List K → K := fun xs =>
    if h : ∃ m : ℕ, 0 < m ∧ xs.length = encLength τ m then diagVal (h.choose - 1) else 0
  have hf_enc : ∀ (m : ℕ) (π : KInterp τ (Fin m) K),
      f (encodeInterpFin τ π) = φ.evalSentence bo π ρ := by
    intro m π
    have hEval : φ.evalSentence bo π ρ = if m = 0 then 0 else diagVal (m - 1) := by
      simp [φ, FOExtFormula.evalSentence_eq, ρ]
    rw [hEval]
    cases m with
    | zero =>
      have hNoPos : ¬ ∃ m' : ℕ, 0 < m' ∧ (encodeInterpFin τ π).length = encLength τ m' := by
        rintro ⟨m', hm', hlen⟩
        rw [encodeInterpFin_length] at hlen
        have hlt := encLength_strictMono hτ hm'
        omega
      simp [f, hNoPos]
    | succ k =>
      have hex : ∃ m' : ℕ, 0 < m' ∧ (encodeInterpFin τ π).length = encLength τ m' :=
        ⟨k + 1, Nat.succ_pos k, encodeInterpFin_length τ π⟩
      simp only [f, hex, ↓reduceDIte, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hCh2 : encLength τ (k + 1) = encLength τ hex.choose :=
        (encodeInterpFin_length τ π).symm.trans hex.choose_spec.2
      have hmEq : hex.choose = k + 1 := encLength_injective hτ hCh2.symm
      rw [hmEq]; simp
  have hSent : φ.IsSentence := (FOExtFormula.isSentence_iff_freeVars φ).mpr (by simp [φ])
  have hUnn : InUnnestedFOKOnVocab K bo τ O Set.univ f :=
    ⟨σ, ρ, φ, BuiltInInterp.inFamily_univ ρ, hSent,
      by simp [φ], hf_enc⟩
  refine ⟨f, hUnn, ⟨σ, ρ, φ, BuiltInInterp.inFamily_univ ρ, hSent, hf_enc⟩, ?_, ?_⟩
  · intro xs hNo
    have hNoPos : ¬ ∃ m : ℕ, 0 < m ∧ xs.length = encLength τ m := fun ⟨m, _, hm⟩ => hNo m hm
    simp [f, hNoPos]
  · rintro ⟨M, hM⟩
    set k := idx M
    obtain ⟨t, ht⟩ := hM (k + 1) (fun _ => 0)
    have hfVal : f (zeroEnc k) = diagVal k := by
      simpa [zeroEnc, φ, FOExtFormula.evalSentence_eq, ρ] using
        hf_enc (k + 1) (fun _ : Literal τ (Fin (k + 1)) => (0 : K))
    rw [hfVal] at ht
    by_cases hDiag : ∃ M' : BSSMachine K bo, idx M' = k ∧ ∃ t' : ℕ, M'.HaltsWith (zeroEnc k) [0] t'
    · have hd1 : diagVal k = 1 := by simp [diagVal, hDiag]
      obtain ⟨M', hEqIdx, t', ht'⟩ := hDiag
      have hMEq : M' = M := hidx hEqIdx
      subst hMEq
      rw [hd1] at ht
      have h01 : ([0] : List K) = [1] := bssMachine_haltsWith_unique ht' ht
      exact zero_ne_one (List.cons.inj h01).1
    · have hd0 : diagVal k = 0 := by simp [diagVal, hDiag]
      rw [hd0] at ht
      exact hDiag ⟨M, rfl, t, ht⟩

/-- **Repair 1 to Section 3 Corollary 1 (`main.tex:1245-1248`)**: without built-in relations
(`F = ∅`), every function in `FO_K(O)` over any relational vocabulary `τ` agrees on all encoded
`K`-interpretations with a `BSS_K` polynomial-space computable function. -/
theorem corollary1_repair_empty_builtIn [Nontrivial K]
    (τ : RelVocab) {O : Set RelOp} (hO : bo.AllowsSet O)
    {f : List K → K} (hf : InFOKOnVocab K bo τ O ∅ f) :
    ∃ (M : BSSMachine K bo) (s : ℕ → ℕ), Cslib.PolynomiallyBounded s ∧
      ∀ (m : ℕ) (π : KInterp τ (Fin m) K),
        ∃ t : ℕ, M.HaltsWith (encodeInterpFin τ π) [f (encodeInterpFin τ π)] t ∧
          M.spaceUsed (encodeInterpFin τ π) t ≤ s (encodeInterpFin τ π).length := by
  obtain ⟨M, s, hs, hM⟩ := fok_empty_builtIn_bssPolySpaceComputable τ hO hf
  exact ⟨M, s, hs, hM⟩

/-- **Repair 2 to Section 3 Corollary 1 (`main.tex:1245-1248`)**: restricting built-in relations to
`PolySpaceArb K bo`, every function in `FO_K(O, PolySpaceArb K bo)` over any relational vocabulary
`τ` agrees on all encoded `K`-interpretations with a `BSS_K` polynomial-space computable
function. -/
theorem corollary1_repair_polySpace_builtIn [Nontrivial K]
    (τ : RelVocab) {O : Set RelOp} (hO : bo.AllowsSet O)
    {f : List K → K} (hf : InFOKOnVocab K bo τ O (PolySpaceArb K bo) f) :
    ∃ (M : BSSMachine K bo) (s : ℕ → ℕ), Cslib.PolynomiallyBounded s ∧
      ∀ (m : ℕ) (π : KInterp τ (Fin m) K),
        ∃ t : ℕ, M.HaltsWith (encodeInterpFin τ π) [f (encodeInterpFin τ π)] t ∧
          M.spaceUsed (encodeInterpFin τ π) t ≤ s (encodeInterpFin τ π).length := by
  obtain ⟨M, s, hs, hM⟩ := fok_polySpaceBuiltIn_bssPolySpaceComputable τ hO hf
  exact ⟨M, s, hs, hM⟩

/-! ### Section 3 Corollaries 2 and 3 (`main.tex:1253-1262`): `P_K` and `PSPACE_K` -/

private theorem polyBounded_add_one_pow (d : ℕ) :
    Cslib.PolynomiallyBounded (fun n : ℕ => (n + 1) ^ d) := by
  induction d with
  | zero => simp only [pow_zero]; fun_prop
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul ((by fun_prop : Cslib.PolynomiallyBounded (fun n : ℕ => n)).add (by fun_prop))

/-- **Section 3 Corollary 2 (`main.tex:1253-1255`)**: for every fixed `FO(O)` formula `φ`,
the fixed-formula model-checking decision problem `FOKMCFixed K bo φ` lies in `P_K`. -/
theorem fokMCFixed_inPK [Nontrivial K] (τ : RelVocab) {O : Set RelOp} (φ : FOFormula τ O)
    (hO : bo.AllowsSet O) : BSSMachine.InPK bo (FOKMCFixed K bo φ) := by
  let Kφ := (encodeVocab τ).length + (encodeFormula φ).length + 4
  let Cφ := 500000 * (Kφ + 10) ^ 2 * (φ.size + 4) ^ 2
  have htPoly : Cslib.PolynomiallyBounded (fun n => Cφ * (n + 1) ^ (φ.size + 2) + Cφ) :=
    ((by fun_prop : Cslib.PolynomiallyBounded (fun _ => Cφ)).mul
      (polyBounded_add_one_pow (φ.size + 2))).add (by fun_prop)
  exact ktm_inPK ((fixedMCProg (K := K) (bo := bo) τ φ hO).toMachine .rZero)
    (FOKMCFixed K bo φ) _ _ htPoly (fixedMCProg_computes_FOKMCFixed τ φ hO)

/-- **Section 3 Corollary 3 (`main.tex:1260-1262`)**: for every comparison set `O` supported by
`bo`, the combined model-checking decision problem `FOKMC K bo O` lies in `PSPACE_K`. -/
theorem fokMC_inPSPACEK [Nontrivial K] (O : Set RelOp) (hO : bo.AllowsSet O) :
    BSSMachine.InPSPACEK bo (FOKMC K bo O) := by
  have hsPoly : Cslib.PolynomiallyBounded (fun n => 13 * (n + 1) ^ 2 + 40) :=
    ((by fun_prop : Cslib.PolynomiallyBounded (fun _ => 13)).mul
      (polyBounded_add_one_pow 2)).add (by fun_prop)
  exact ktm_inPSPACEK ((decideMCProg (K := K) (bo := bo) O hO).toMachine .rZero)
    (FOKMC K bo O) _ _ hsPoly (decideMCProg_computes_FOKMC O hO)

end MainTheoremAndCorollaries

/-! ### Unconditional Non-Degenerate Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Non-degenerate witness on ordered `ℕ`: instantiates Section 3 Theorem (`BSS_ℕ`), Corollary 1
disproof + Repair 1, Corollary 2 (`P_ℕ`), Corollary 3 (`PSPACE_ℕ`), and Theorem `thm:fo_aco` on the
nontrivial sentence `∃ x R(x)` over `τ = {R¹}`. -/
theorem witness_ordered_nat :
    let τ : RelVocab := ⟨1, fun _ => 1⟩
    let φ : FOFormula τ RelOp.allOps := .exists_ 0 (.relAtom 0 fun _ => 0)
    BSSMachine.InPK (K := ℕ) .ordered (FOKMCFixed ℕ .ordered φ) ∧
    BSSMachine.InPSPACEK (K := ℕ) .ordered (FOKMC ℕ .ordered RelOp.allOps) ∧
    (∃ f : List ℕ → ℕ, InFOKOnVocab ℕ .ordered τ RelOp.allOps Set.univ f ∧
      ¬ ∃ M : BSSMachine ℕ .ordered, ∀ (m : ℕ) (π : KInterp τ (Fin m) ℕ),
        ∃ t : ℕ, M.HaltsWith (encodeInterpFin τ π) [f (encodeInterpFin τ π)] t) ∧
    (∀ g : List ℕ → ℕ, InFAC0With ℕ .ordered RelOp.allOps g →
      InFOKOnVocab ℕ .ordered τ RelOp.allOps Set.univ g) := by
  intro τ φ
  have hO : (BranchOrder.ordered (K := ℕ)).AllowsSet RelOp.allOps :=
    BranchOrder.allowsSet_ordered RelOp.allOps
  have hτ : 0 < τ.numRels := by simp [τ]
  refine ⟨fokMCFixed_inPK τ φ hO, fokMC_inPSPACEK RelOp.allOps hO, ?_, fun g hg => ?_⟩
  · obtain ⟨f, _, hIn, _, hNot⟩ :=
      exists_mem_FOK_arb_not_bssComputable (K := ℕ) .ordered τ hτ RelOp.allOps
    exact ⟨f, hIn, hNot⟩
  · exact (fo_arb_eq_fac0 (K := ℕ) .ordered g).mpr ⟨g, hg, fun _ _ => rfl⟩

/-- Non-degenerate witness on unordered `BoolSemiring`: instantiates Corollaries 1–3 with equality
branching `O = {=, ≠}`. -/
theorem witness_unordered_bool :
    let τ : RelVocab := ⟨1, fun _ => 2⟩
    let O : Set RelOp := {.eq, .neq}
    let φ : FOFormula τ O := .exists_ 0 (.exists_ 1 (.relAtom 0 ![0, 1]))
    BSSMachine.InPK (K := BoolSemiring) .unordered (FOKMCFixed BoolSemiring .unordered φ) ∧
    BSSMachine.InPSPACEK (K := BoolSemiring) .unordered (FOKMC BoolSemiring .unordered O) ∧
    (∃ f : List BoolSemiring → BoolSemiring,
      InFOKOnVocab BoolSemiring .unordered τ O Set.univ f ∧
      ¬ ∃ M : BSSMachine BoolSemiring .unordered,
        ∀ (m : ℕ) (π : KInterp τ (Fin m) BoolSemiring),
          ∃ t : ℕ, M.HaltsWith (encodeInterpFin τ π) [f (encodeInterpFin τ π)] t) := by
  intro τ O φ
  have hO : (BranchOrder.unordered (K := BoolSemiring)).AllowsSet O := by
    intro op hop
    rcases hop with rfl | rfl <;> simp [BranchOrder.allowsOp_eq, BranchOrder.allowsOp_neq]
  have hτ : 0 < τ.numRels := by simp [τ]
  refine ⟨fokMCFixed_inPK τ φ hO, fokMC_inPSPACEK O hO, ?_⟩
  obtain ⟨f, _, hIn, _, hNot⟩ :=
    exists_mem_FOK_arb_not_bssComputable (K := BoolSemiring) .unordered τ hτ O
  exact ⟨f, hIn, hNot⟩

/-- Non-degenerate witness on ordered `MinTropical (WithTop ℤ)` using the Figure `fig:air`
flight-network interpretation `flightNetworkInterp`. -/
theorem witness_tropical_flightNetwork :
    let τ : RelVocab := ⟨1, fun _ => 2⟩
    let φ : FOFormula τ RelOp.allOps := .exists_ 0 (.exists_ 1 (.relAtom 0 ![0, 1]))
    BSSMachine.InPK (K := MinTropical (WithTop ℤ)) .ordered
      (FOKMCFixed (MinTropical (WithTop ℤ)) .ordered φ) ∧
    BSSMachine.InPSPACEK (K := MinTropical (WithTop ℤ)) .ordered
      (FOKMC (MinTropical (WithTop ℤ)) .ordered RelOp.allOps) ∧
    (∃ (M : BSSMachine (MinTropical (WithTop ℤ)) .ordered) (t : ℕ),
      M.HaltsWith (encodeMCInput τ φ [] flightNetworkInterp)
        [evalFOPartial .ordered flightNetworkInterp [] φ] t) := by
  intro τ φ
  have hO : (BranchOrder.ordered (K := MinTropical (WithTop ℤ))).AllowsSet RelOp.allOps :=
    BranchOrder.allowsSet_ordered RelOp.allOps
  refine ⟨fokMCFixed_inPK τ φ hO, fokMC_inPSPACEK RelOp.allOps hO, ?_⟩
  obtain ⟨M, _, hM⟩ :=
    modelChecking_bss_time_space (K := MinTropical (WithTop ℤ)) (bo := .ordered) RelOp.allOps hO
  obtain ⟨t, _, hHalt, _⟩ := hM τ 4 (by omega) φ [] flightNetworkInterp
  exact ⟨M, t, hHalt⟩

end NonVacuityWitnesses

end Papers.arxiv_2502_12939
