module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "The Tribonacci constant
   and finite automata", arXiv:2510.10834 (v2), https://arxiv.org/abs/2510.10834v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10834.AdditionAutomaton
public import Papers.arxiv_2510_10834.LogicImplications

/-!
# Myhill–Nerode Distinguishability and Main Theorems 1 and 2

This module completes the formalization of Section 4 ("The main theorem", lines 160–270) and
Section 5 ("Implications for logic", lines 272–305) of Jeffrey Shallit, *The Tribonacci constant
and finite automata* (`arXiv:2510.10834v2`), over the canonical `Bool` Tribonacci alphabet:

1. **Myhill–Nerode distinguishability of $1 0^i$ by $0^k$ and non-automaticity of $c(n)$**
   (`tribPowerWord`, `exists_zero_pow_distinguishes_cSeq`, `cSeqOneLanguage`,
   `not_nerodeCongruence_cSeqOneLanguage_tribPowerWord`, `not_isRegular_cSeqOneLanguage`,
   `injective_eval_tribPowerWord_of_computes_cSeq`, `not_isTribonacciAutomatic_cSeq`,
   `not_isTribonacciAutomatic_cNatSeq`).
2. **Main Theorem 1(a) and Theorem 1(b)** (`not_isTribonacciAutomatic_bSeq`,
   `not_isTribonacciAutomatic_bNatSeq`, `not_isTribonacciAutomatic_bSeq_all_valid`,
   `not_isTribonacciSynchronized_aNatSeq`, `not_isRegular_minimalTribTupleLanguage_aNatSeq`,
   `not_isTribonacciRecognizable_aSeq_graph`, `main_theorem_one`, `main_theorem_one_nat`):
   including both the arbitrary-leading-zero and minimal-length parallel conventions.
3. **Main Theorem 2: Non-definability of $n \mapsto \lfloor \psi n \rfloor$ in
   $\langle \mathbb{N}, +, V'(n) \rangle$** (`not_exists_boundedFormula_aNatSeq_withZero`,
   `not_definable_aNatSeq_graph_withZero`, `not_definable₂_aNatSeq_withZero`,
   `main_theorem_two_withZero`, and the standard $V'(0) = 0$ specializations
   `not_exists_boundedFormula_aNatSeq`, `not_exists_formula_aNatSeq`,
   `not_definable_aNatSeq_graph`, `not_definable₂_aNatSeq`, `not_definable₂_aNatSeq_graph`,
   `not_termDefinable₁_aNatSeq`, `main_theorem_two`), holding for every convention
   $V'(0) = c \in \mathbb{N}$.

## Source correspondence

* `trib2.tex`, Section 1 (lines 76–107), Section 4 (lines 160–270),
  and Section 5 (lines 272–305, `arXiv:2510.10834v2`).
-/

public section

namespace Papers.arxiv_2510_10834

/-! ### 1. Myhill–Nerode Distinguishability of $1 0^i$ by $0^k$ and Non-Automaticity of $c(n)$ -/

/-- The canonical MSB-first Tribonacci word $1 0^i \in \{\mathrm{false}, \mathrm{true}\}^*$
representing the Tribonacci number $T_{i+2}$ (Section 4, line 195 of `arXiv:2510.10834v2`). -/
def tribPowerWord (i : ℕ) : List Bool :=
  true :: List.replicate i false

theorem tribPowerWord_def (i : ℕ) : tribPowerWord i = true :: List.replicate i false := by rfl

/-- The length of `tribPowerWord i` is $i + 1$. -/
@[simp]
theorem length_tribPowerWord (i : ℕ) : (tribPowerWord i).length = i + 1 := by
  simp [tribPowerWord_def]

/-- `tribPowerWord i = 1 0^i` is a valid Tribonacci word (avoids $111$) for all
$i \in \mathbb{N}$. -/
@[simp]
theorem isTribValid_tribPowerWord (i : ℕ) : IsTribValid (tribPowerWord i) := by
  rw [tribPowerWord_def]
  have h : (true :: List.replicate i false) = [true] ++ List.replicate i false := rfl
  rw [h]
  exact (List.no111_append_replicate_false [true] i).mpr (List.no111_singleton true)

/-- `tribPowerWord i = 1 0^i` is a canonical Tribonacci word for every $i \in \mathbb{N}$. -/
@[simp]
theorem isCanonicalTribWord_tribPowerWord (i : ℕ) : IsCanonicalTribWord (tribPowerWord i) := by
  change List.IsTribRep (tribPowerWord i)
  rw [List.isTribRep_def]
  exact ⟨isTribValid_tribPowerWord i, by simp [tribPowerWord_def]⟩

/-- Evaluating `tribPowerWord i = 1 0^i` in Tribonacci base yields $T_{i+2}$. -/
@[simp]
theorem evalTribWord_tribPowerWord (i : ℕ) :
    evalTribWord (tribPowerWord i) = tribonacci (i + 2) := by
  rw [tribPowerWord_def, ← tribWord_tribonacci i, evalTribWord_tribWord]

/-- Appending $0^k$ to $1 0^i$ yields $1 0^{i+k}$. -/
@[simp]
theorem tribPowerWord_append_replicate_false (i k : ℕ) :
    tribPowerWord i ++ List.replicate k false = tribPowerWord (i + k) := by
  rw [tribPowerWord_def, tribPowerWord_def, List.cons_append, ← List.replicate_add]

/-- The canonical Tribonacci representation of $T_{i+2}$ is `tribPowerWord i = 1 0^i`. -/
theorem tribWord_tribonacci_eq_tribPowerWord (i : ℕ) :
    tribWord (tribonacci (i + 2)) = tribPowerWord i :=
  tribWord_tribonacci i

/-- Evaluating `tribPowerWord i ++ 0^k` in Tribonacci base yields $T_{i+k+2}$. -/
theorem evalTribWord_tribPowerWord_append_replicate_false (i k : ℕ) :
    evalTribWord (tribPowerWord i ++ List.replicate k false) = tribonacci (i + k + 2) := by
  rw [tribPowerWord_append_replicate_false, evalTribWord_tribPowerWord]

/-- The family of words `i ↦ tribPowerWord i` is injective. -/
theorem tribPowerWord_injective : Function.Injective tribPowerWord := fun _ _ h ↦ by
  simpa [tribPowerWord_def] using congrArg List.length h

/-- **Distinguishability of $1 0^i$ and $1 0^j$ by a suffix $0^k$ for $c(n)$** (Section 4,
lines 196–201 and 260–266 of `arXiv:2510.10834v2`):
For all $i < j$, there exists $k \in \mathbb{N}$ such that $1 0^i \cdot 0^k$ and $1 0^j \cdot 0^k$
evaluate to Tribonacci numbers with different values of $c$. -/
theorem exists_zero_pow_distinguishes_cSeq {i j : ℕ} (hij : i < j) :
    ∃ k : ℕ,
      cSeq (evalTribWord (tribPowerWord i ++ List.replicate k false)) ≠
        cSeq (evalTribWord (tribPowerWord j ++ List.replicate k false)) := by
  obtain ⟨k, hk⟩ := exists_cSeq_tribonacci_ne (show i + 2 < j + 2 by omega)
  refine ⟨k, ?_⟩
  simpa [tribPowerWord_append_replicate_false, Nat.add_right_comm _ 2 k] using hk

/-- Natural-number form of `exists_zero_pow_distinguishes_cSeq` for `cNatSeq`. -/
theorem exists_zero_pow_distinguishes_cNatSeq {i j : ℕ} (hij : i < j) :
    ∃ k : ℕ,
      cNatSeq (evalTribWord (tribPowerWord i ++ List.replicate k false)) ≠
        cNatSeq (evalTribWord (tribPowerWord j ++ List.replicate k false)) := by
  obtain ⟨k, hk⟩ := exists_cNatSeq_tribonacci_ne (show i + 2 < j + 2 by omega)
  refine ⟨k, ?_⟩
  simpa [tribPowerWord_append_replicate_false, Nat.add_right_comm _ 2 k] using hk

/-- The binary language of valid Tribonacci words $w \in \{\mathrm{false}, \mathrm{true}\}^*$ on
which $c(\mathrm{eval}(w))$ takes the value $1$. -/
def cSeqOneLanguage : Language Bool :=
  {w : List Bool | IsTribValid w ∧ cSeq (evalTribWord w) = 1}

@[simp]
theorem mem_cSeqOneLanguage_iff (w : List Bool) :
    w ∈ cSeqOneLanguage ↔ IsTribValid w ∧ cSeq (evalTribWord w) = 1 := Iff.rfl

theorem tribPowerWord_mem_cSeqOneLanguage_iff (i : ℕ) :
    tribPowerWord i ∈ cSeqOneLanguage ↔ cSeq (tribonacci (i + 2)) = 1 := by
  rw [mem_cSeqOneLanguage_iff]
  simp

private lemma cSeq_eq_of_eq_one_iff {m n : ℕ} (h : cSeq m = 1 ↔ cSeq n = 1) :
    cSeq m = cSeq n := by
  rcases cSeq_eq_one_or_two m with hm1 | hm2 <;>
    rcases cSeq_eq_one_or_two n with hn1 | hn2 <;>
    omega

/-- **Myhill–Nerode distinguishability for `cSeqOneLanguage`** (Section 4, lines 196–201 and
265–268 of `arXiv:2510.10834v2`):
For all $i < j$, the words `tribPowerWord i = 1 0^i` and `tribPowerWord j = 1 0^j` are not
Nerode-congruent with respect to `cSeqOneLanguage`. -/
theorem not_nerodeCongruence_cSeqOneLanguage_tribPowerWord {i j : ℕ} (hij : i < j) :
    ¬ cSeqOneLanguage.NerodeCongruence (tribPowerWord i) (tribPowerWord j) := by
  intro hcong
  obtain ⟨k, hk⟩ := exists_zero_pow_distinguishes_cSeq hij
  have hmem := (cSeqOneLanguage.nerodeCongruence_iff_forall.mp hcong) (List.replicate k false)
  simp only [tribPowerWord_append_replicate_false,
    tribPowerWord_mem_cSeqOneLanguage_iff] at hmem
  simp only [evalTribWord_tribPowerWord_append_replicate_false] at hk
  exact hk (cSeq_eq_of_eq_one_iff hmem)

/-- Symmetric form of `not_nerodeCongruence_cSeqOneLanguage_tribPowerWord` for $i \ne j$. -/
theorem ne_nerodeCongruence_cSeqOneLanguage_tribPowerWord {i j : ℕ} (hij : i ≠ j) :
    ¬ cSeqOneLanguage.NerodeCongruence (tribPowerWord i) (tribPowerWord j) := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact not_nerodeCongruence_cSeqOneLanguage_tribPowerWord hlt
  · exact fun h ↦ not_nerodeCongruence_cSeqOneLanguage_tribPowerWord hgt h.symm

/-- The map sending $i \in \mathbb{N}$ to the Myhill–Nerode equivalence class of
`tribPowerWord i = 1 0^i` in `cSeqOneLanguage.NerodeQuotient` is injective. -/
theorem injective_nerodeQuotientMk_cSeqOneLanguage_tribPowerWord :
    Function.Injective (fun i : ℕ ↦ cSeqOneLanguage.nerodeQuotientMk (tribPowerWord i)) := by
  intro i j h
  by_contra hij
  rw [Language.nerodeQuotientMk_eq_iff] at h
  exact ne_nerodeCongruence_cSeqOneLanguage_tribPowerWord hij h

/-- The Myhill–Nerode quotient state space `cSeqOneLanguage.NerodeQuotient` is infinite. -/
theorem infinite_nerodeQuotient_cSeqOneLanguage :
    Infinite cSeqOneLanguage.NerodeQuotient :=
  Infinite.of_injective _ injective_nerodeQuotientMk_cSeqOneLanguage_tribPowerWord

/-- By the Myhill–Nerode theorem (`Language.isRegular_iff_finite_nerodeQuotient`), the language
`cSeqOneLanguage` is not regular. -/
theorem not_isRegular_cSeqOneLanguage : ¬ cSeqOneLanguage.IsRegular := by
  rw [Language.isRegular_iff_finite_nerodeQuotient]
  intro hfin
  have : Infinite cSeqOneLanguage.NerodeQuotient := infinite_nerodeQuotient_cSeqOneLanguage
  exact not_finite cSeqOneLanguage.NerodeQuotient

/-- **Direct DFAO state distinguishability on $1 0^i$** (Section 4, lines 194–201 and 265–268 of
`arXiv:2510.10834v2`):
If a DFAO `M` over `Bool` computes `cSeq n` on every canonical Tribonacci word `tribWord n`,
then the states `q_i = M.eval (tribPowerWord i)` reached on $1 0^i$ ($i \in \mathbb{N}$) are
pairwise distinct. -/
theorem injective_eval_tribPowerWord_of_computes_cSeq {σ : Type*}
    (M : TauCeti.DFAO Bool σ ℤ)
    (hM : ∀ n : ℕ, M.output (M.eval (tribWord n)) = cSeq n) :
    Function.Injective (fun i : ℕ ↦ M.eval (tribPowerWord i)) := by
  have hlt : ∀ {i j : ℕ}, i < j → M.eval (tribPowerWord i) ≠ M.eval (tribPowerWord j) := by
    intro i j hij heq
    obtain ⟨k, hk⟩ := exists_zero_pow_distinguishes_cSeq hij
    apply hk
    simp only [evalTribWord_tribPowerWord_append_replicate_false]
    rw [← hM (tribonacci (i + k + 2)), ← hM (tribonacci (j + k + 2)),
      tribWord_tribonacci_eq_tribPowerWord, tribWord_tribonacci_eq_tribPowerWord,
      ← tribPowerWord_append_replicate_false, ← tribPowerWord_append_replicate_false,
      TauCeti.DFAO.eval_append, TauCeti.DFAO.eval_append, heq]
  intro i j heq
  by_contra hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hlt h heq
  · exact hlt h heq.symm

/-- Natural-number DFAO state distinguishability on $1 0^i$ for any DFAO computing `cNatSeq`. -/
theorem injective_eval_tribPowerWord_of_computes_cNatSeq {σ : Type*}
    (M : TauCeti.DFAO Bool σ ℕ)
    (hM : ∀ n : ℕ, M.output (M.eval (tribWord n)) = cNatSeq n) :
    Function.Injective (fun i : ℕ ↦ M.eval (tribPowerWord i)) := by
  have hM' : ∀ n : ℕ, (M.mapOutput (Nat.cast : ℕ → ℤ)).output
      ((M.mapOutput (Nat.cast : ℕ → ℤ)).eval (tribWord n)) = cSeq n := by
    intro n
    simp [hM n, natCast_cNatSeq]
  simpa using injective_eval_tribPowerWord_of_computes_cSeq (M.mapOutput (Nat.cast : ℕ → ℤ)) hM'

/-- **The sequence $c(n) = \lfloor \psi(n + 1) \rfloor - \lfloor \psi n \rfloor$ is not
Tribonacci-automatic** (Section 4, lines 191–269 of `arXiv:2510.10834v2`). -/
theorem not_isTribonacciAutomatic_cSeq : ¬ IsTribonacciAutomatic cSeq := by
  rw [isTribonacciAutomatic_def]
  rintro ⟨σ, _, M, hM⟩
  have hinj := injective_eval_tribPowerWord_of_computes_cSeq M hM
  have : Infinite σ := Infinite.of_injective _ hinj
  exact not_finite σ

/-- The $\mathbb{N}$-valued sequence `cNatSeq` is not Tribonacci-automatic. -/
theorem not_isTribonacciAutomatic_cNatSeq : ¬ IsTribonacciAutomatic cNatSeq := by
  rw [isTribonacciAutomatic_cNatSeq_iff_cSeq]
  exact not_isTribonacciAutomatic_cSeq

/-- The fiber $\{n \in \mathbb{N} \mid c(n) = 1\}$ is not Tribonacci-recognizable. -/
theorem not_isTribonacciRecognizable_cSeq_one_fiber :
    ¬ IsTribonacciRecognizable {v : Fin 1 → ℕ | cSeq (v 0) = 1} :=
  fun hrec ↦ not_isTribonacciAutomatic_cSeq
    (isTribonacciAutomatic_of_two_valued_of_isTribonacciRecognizable cSeq_eq_one_or_two hrec)

/-- The fiber $\{n \in \mathbb{N} \mid c(n) = 2\}$ is not Tribonacci-recognizable. -/
theorem not_isTribonacciRecognizable_cSeq_two_fiber :
    ¬ IsTribonacciRecognizable {v : Fin 1 → ℕ | cSeq (v 0) = 2} := by
  intro hrec
  have hval : ∀ n : ℕ, cSeq n = 2 ∨ cSeq n = 1 := fun n ↦ (cSeq_eq_one_or_two n).symm
  exact not_isTribonacciAutomatic_cSeq
    (isTribonacciAutomatic_of_two_valued_of_isTribonacciRecognizable hval hrec)

/-! ### 2. Main Theorem 1(a) and Theorem 1(b) -/

/-- **Theorem 1(b)** (Section 4, lines 173 and 188–193 of `arXiv:2510.10834v2`):
The Sturmian sequence
$b(n) = \lfloor (\psi - 1)(n + 2) \rfloor - \lfloor (\psi - 1)(n + 1) \rfloor$
is not Tribonacci-automatic. -/
theorem not_isTribonacciAutomatic_bSeq : ¬ IsTribonacciAutomatic bSeq :=
  fun hb ↦ not_isTribonacciAutomatic_cSeq hb.isTribonacciAutomatic_cSeq_of_bSeq

/-- **Theorem 1(b)** ($\mathbb{N}$-valued form): `bNatSeq` is not Tribonacci-automatic. -/
theorem not_isTribonacciAutomatic_bNatSeq : ¬ IsTribonacciAutomatic bNatSeq := by
  rw [isTribonacciAutomatic_bNatSeq_iff_bSeq]
  exact not_isTribonacciAutomatic_bSeq

/-- **Theorem 1(b)** (all-valid-words leading-zero convention): no finite-state DFAO computes
$b(\mathrm{eval}(w))$ on all valid Tribonacci words $w$. -/
theorem not_isTribonacciAutomatic_bSeq_all_valid :
    ¬ ∃ (σ : Type) (_ : Fintype σ) (M : TauCeti.DFAO Bool σ ℤ),
      ∀ w : List Bool, IsTribValid w → M.output (M.eval w) = bSeq (evalTribWord w) := by
  rw [← isTribonacciAutomatic_iff_all_valid]
  exact not_isTribonacciAutomatic_bSeq

/-- The fiber $\{n \in \mathbb{N} \mid b(n) = 0\}$ is not Tribonacci-recognizable. -/
theorem not_isTribonacciRecognizable_bSeq_zero_fiber :
    ¬ IsTribonacciRecognizable {v : Fin 1 → ℕ | bSeq (v 0) = 0} :=
  fun hrec ↦ not_isTribonacciAutomatic_bSeq
    (isTribonacciAutomatic_of_two_valued_of_isTribonacciRecognizable bSeq_eq_zero_or_one hrec)

/-- The fiber $\{n \in \mathbb{N} \mid b(n) = 1\}$ is not Tribonacci-recognizable. -/
theorem not_isTribonacciRecognizable_bSeq_one_fiber :
    ¬ IsTribonacciRecognizable {v : Fin 1 → ℕ | bSeq (v 0) = 1} := by
  intro hrec
  have hval : ∀ n : ℕ, bSeq n = 1 ∨ bSeq n = 0 := fun n ↦ (bSeq_eq_zero_or_one n).symm
  exact not_isTribonacciAutomatic_bSeq
    (isTribonacciAutomatic_of_two_valued_of_isTribonacciRecognizable hval hrec)

/-- **Theorem 1(a)** (Section 4, lines 171 and 177–187 of `arXiv:2510.10834v2`):
The sequence $a(n) = \lfloor \psi n \rfloor$ is not Tribonacci-synchronized. -/
theorem not_isTribonacciSynchronized_aNatSeq : ¬ IsTribonacciSynchronized aNatSeq :=
  fun ha ↦ not_isTribonacciAutomatic_bSeq ha.isTribonacciAutomatic_bSeq

/-- **Theorem 1(a)** (minimal-length parallel convention, no common leading all-`false` symbol):
the minimal-length parallel language of $\{(n, \lfloor \psi n \rfloor)\}$ is not regular. -/
theorem not_isRegular_minimalTribTupleLanguage_aNatSeq :
    ¬ (minimalTribTupleLanguage {v : Fin 2 → ℕ | v 1 = aNatSeq (v 0)}).IsRegular := by
  rw [← isTribonacciSynchronized_iff_minimalParallel]
  exact not_isTribonacciSynchronized_aNatSeq

/-- **Theorem 1(a)** (graph relation form for `aSeq`):
The graph $\{(n, x) \in \mathbb{N}^2 \mid x = \lfloor \psi n \rfloor\}$ is not
Tribonacci-recognizable. -/
theorem not_isTribonacciRecognizable_aSeq_graph :
    ¬ IsTribonacciRecognizable {v : Fin 2 → ℕ | (v 1 : ℤ) = aSeq (v 0)} := by
  have heq :
      {v : Fin 2 → ℕ | (v 1 : ℤ) = aSeq (v 0)} =
        {v : Fin 2 → ℕ | v 1 = aNatSeq (v 0)} := by
    ext v
    simp only [Set.mem_ofPred_eq, ← natCast_aNatSeq (v 0), Nat.cast_inj]
  rw [heq, ← isTribonacciSynchronized_def]
  exact not_isTribonacciSynchronized_aNatSeq

/-- **Theorem 1 of Shallit (`arXiv:2510.10834v2`, Section 4, lines 168–174)**:
(a) The sequence $(a(n))_{n \ge 0} = (\lfloor \psi n \rfloor)_{n \ge 0}$ is not
Tribonacci-synchronized, and
(b) the sequence
$(b(n))_{n \ge 0} =
  (\lfloor (\psi - 1)(n + 2) \rfloor - \lfloor (\psi - 1)(n + 1) \rfloor)_{n \ge 0}$
is not Tribonacci-automatic. -/
theorem main_theorem_one :
    ¬ IsTribonacciSynchronized aNatSeq ∧ ¬ IsTribonacciAutomatic bSeq :=
  ⟨not_isTribonacciSynchronized_aNatSeq, not_isTribonacciAutomatic_bSeq⟩

/-- Natural-number form of Theorem 1 for `aNatSeq` and `bNatSeq`. -/
theorem main_theorem_one_nat :
    ¬ IsTribonacciSynchronized aNatSeq ∧ ¬ IsTribonacciAutomatic bNatSeq :=
  ⟨not_isTribonacciSynchronized_aNatSeq, not_isTribonacciAutomatic_bNatSeq⟩

/-- **Theorem 1(a)** (canonical `Beatty.natSeq` carrier): the Beatty sequence `Beatty.natSeq psi`
is not Tribonacci-synchronized. -/
theorem not_isTribonacciSynchronized_beattyNatSeq :
    ¬ IsTribonacciSynchronized (Beatty.natSeq psi) := by
  have heq : Beatty.natSeq psi = aNatSeq :=
    funext fun n ↦ (aNatSeq_eq_beattyNatSeq n).symm
  rw [heq]
  exact not_isTribonacciSynchronized_aNatSeq

/-- **Theorem 1(b)** (canonical `List.characteristicSturmian` carrier): the characteristic Sturmian
word of slope $\psi - 1$ is not Tribonacci-automatic. -/
theorem not_isTribonacciAutomatic_characteristicSturmian :
    ¬ IsTribonacciAutomatic (List.characteristicSturmian (psi - 1)) := by
  intro h
  have hmap := h.map (fun c : Bool ↦ if c then (1 : ℕ) else 0)
  have heq :
      (fun n ↦ if List.characteristicSturmian (psi - 1) n then (1 : ℕ) else 0) = bNatSeq :=
    funext fun n ↦ (bNatSeq_eq_characteristicSturmian n).symm
  rw [heq] at hmap
  exact not_isTribonacciAutomatic_bNatSeq hmap

/-- **Theorem 1(a)** (invalid-input-agnostic DFA form): no finite-state $2$-track DFA agrees with
$x = \lfloor \psi n \rfloor$ on all componentwise valid Tribonacci words (regardless of its
behavior on invalid `111`-containing words). -/
theorem not_exists_dfa_agree_on_valid_aNatSeq :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (M : DFA (Fin 2 → Bool) Q),
      ∀ w : List (Fin 2 → Bool), IsTribTupleValid w →
        (w ∈ M.accepts ↔ evalTribTuple w 1 = aNatSeq (evalTribTuple w 0)) := by
  rw [← isTribonacciSynchronized_iff_exists_dfa_agree_on_valid aNatSeq]
  exact not_isTribonacciSynchronized_aNatSeq

/-- **Theorem 1(b)** (arbitrary-universe `[Finite σ]` DFAO form for `bSeq`): no DFAO over any
finite state space $\sigma : \mathrm{Type}^*$ computes $b(n)$ on all canonical Tribonacci
representations `tribWord n`. -/
theorem not_exists_finite_dfao_bSeq {σ : Type*} [Finite σ] (M : TauCeti.DFAO Bool σ ℤ) :
    ¬ ∀ n : ℕ, M.output (M.eval (tribWord n)) = bSeq n :=
  not_isTribonacciAutomatic_of_finite not_isTribonacciAutomatic_bSeq M

/-- **Theorem 1(b)** (arbitrary-universe `[Finite σ]` DFAO form for `List.characteristicSturmian`):
no DFAO over any finite state space $\sigma : \mathrm{Type}^*$ computes the characteristic Sturmian
word of slope $\psi - 1$ on all canonical Tribonacci representations `tribWord n`. -/
theorem not_exists_finite_dfao_characteristicSturmian {σ : Type*} [Finite σ]
    (M : TauCeti.DFAO Bool σ Bool) :
    ¬ ∀ n : ℕ, M.output (M.eval (tribWord n)) = List.characteristicSturmian (psi - 1) n :=
  not_isTribonacciAutomatic_of_finite not_isTribonacciAutomatic_characteristicSturmian M

/-! ### 3. Main Theorem 2: Non-Definability of $n \mapsto \lfloor \psi n \rfloor$ in
$\langle \mathbb{N}, +, V'_c(n) \rangle$ -/

/-- **Theorem 2 under arbitrary convention $V'(0) = c \in \mathbb{N}$** (bounded-formula form):
for every $c \in \mathbb{N}$ and every parameter assignment $\mathrm{env} : \alpha \to \mathbb{N}$,
no bounded formula of `tribLogicLang` defines $x = \lfloor \psi n \rfloor$ in
$\langle \mathbb{N}, +, V'_c(n) \rangle$. -/
theorem not_exists_boundedFormula_aNatSeq_withZero (c : ℕ) {α : Type*} (env : α → ℕ) :
    ¬ ∃ φ : tribLogicLang.BoundedFormula α 2,
      ∀ n x : ℕ,
        @FirstOrder.Language.BoundedFormula.Realize _ ℕ (tribLogicStructureWithZero c) _ _
          φ env ![n, x] ↔ x = aNatSeq n := by
  rintro ⟨φ, hφ⟩
  exact not_isTribonacciSynchronized_aNatSeq
    (isTribonacciSynchronized_of_exists_boundedFormula_withZero c env φ hφ)

/-- **Theorem 2 under arbitrary convention $V'(0) = c \in \mathbb{N}$** (`Set.Definable` form). -/
theorem not_definable_aNatSeq_graph_withZero (c : ℕ) (S : Set ℕ) :
    ¬ @Set.Definable ℕ S tribLogicLang (tribLogicStructureWithZero c) _
      {v : Fin 2 → ℕ | v 1 = aNatSeq (v 0)} :=
  fun h ↦ not_isTribonacciSynchronized_aNatSeq
    (isTribonacciSynchronized_of_definable_graph_withZero c S h)

/-- **Theorem 2 under arbitrary convention $V'(0) = c \in \mathbb{N}$** (`Set.Definable₂` form). -/
theorem not_definable₂_aNatSeq_withZero (c : ℕ) (S : Set ℕ) :
    ¬ @Set.Definable₂ ℕ S tribLogicLang (tribLogicStructureWithZero c)
      {p : ℕ × ℕ | p.2 = aNatSeq p.1} :=
  fun h ↦ not_isTribonacciSynchronized_aNatSeq
    (isTribonacciSynchronized_of_definable₂_withZero c S h)

/-- **Theorem 2 of Shallit (`arXiv:2510.10834v2`, Section 5, lines 290–293, arbitrary $V'(0) = c$,
parameter-free)**: for every convention $V'(0) = c \in \mathbb{N}$, the map
$n \mapsto \lfloor \psi n \rfloor$ is not expressible in the first-order theory of
$\langle \mathbb{N}, +, V'_c(n) \rangle$. -/
theorem main_theorem_two_withZero (c : ℕ) :
    ¬ @Set.Definable₂ ℕ ∅ tribLogicLang (tribLogicStructureWithZero c)
      {p : ℕ × ℕ | p.2 = aNatSeq p.1} :=
  not_definable₂_aNatSeq_withZero c ∅

/-- **Theorem 2 of Shallit (`arXiv:2510.10834v2`, Section 5, lines 290–304)**:
There is no first-order bounded formula $\varphi$ of `tribLogicLang`
($\langle \mathbb{N}, +, V' \rangle$), even with parameters $\mathrm{env} : \alpha \to \mathbb{N}$,
defining $x = \lfloor \psi n \rfloor$. -/
theorem not_exists_boundedFormula_aNatSeq {α : Type*} (env : α → ℕ) :
    ¬ ∃ φ : tribLogicLang.BoundedFormula α 2,
      ∀ n x : ℕ, φ.Realize env ![n, x] ↔ x = aNatSeq n :=
  not_exists_boundedFormula_aNatSeq_withZero 0 env

/-- **Theorem 2** (formula form). -/
theorem not_exists_formula_aNatSeq {α : Type*} (env : α → ℕ) :
    ¬ ∃ φ : tribLogicLang.Formula (α ⊕ Fin 2),
      ∀ n x : ℕ, φ.Realize (Sum.elim env ![n, x]) ↔ x = aNatSeq n := by
  rintro ⟨φ, hφ⟩
  exact not_isTribonacciSynchronized_aNatSeq
    (isTribonacciSynchronized_of_exists_formula env φ hφ)

/-- **Theorem 2** (`Set.Definable` form). -/
theorem not_definable_aNatSeq_graph (S : Set ℕ) :
    ¬ S.Definable tribLogicLang {v : Fin 2 → ℕ | v 1 = aNatSeq (v 0)} :=
  not_definable_aNatSeq_graph_withZero 0 S

/-- **Theorem 2** (`Set.Definable₂` form). -/
theorem not_definable₂_aNatSeq (S : Set ℕ) :
    ¬ S.Definable₂ tribLogicLang {p : ℕ × ℕ | p.2 = aNatSeq p.1} :=
  not_definable₂_aNatSeq_withZero 0 S

/-- **Theorem 2** (`Function.graph` `Set.Definable₂` form). -/
theorem not_definable₂_aNatSeq_graph (S : Set ℕ) :
    ¬ S.Definable₂ tribLogicLang aNatSeq.graph :=
  fun h ↦ not_isTribonacciSynchronized_aNatSeq (isTribonacciSynchronized_of_definable₂_graph S h)

/-- **Theorem 2** (`Set.TermDefinable₁` form). -/
theorem not_termDefinable₁_aNatSeq (S : Set ℕ) :
    ¬ S.TermDefinable₁ tribLogicLang aNatSeq :=
  fun h ↦ not_isTribonacciSynchronized_aNatSeq (isTribonacciSynchronized_of_termDefinable₁ S h)

/-- **Theorem 2 of Shallit (`arXiv:2510.10834v2`, Section 5, lines 290–293, parameter-free)**:
The map $n \mapsto \lfloor \psi n \rfloor$ is not expressible in the first-order theory of
$\langle \mathbb{N}, +, V'(n) \rangle$. -/
theorem main_theorem_two :
    ¬ (∅ : Set ℕ).Definable₂ tribLogicLang {p : ℕ × ℕ | p.2 = aNatSeq p.1} :=
  not_definable₂_aNatSeq ∅

end Papers.arxiv_2510_10834
