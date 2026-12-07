module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Narutaka Ozawa, "Total sequences and the
   lower frame inequality", arXiv:2507.04899, https://arxiv.org/abs/2507.04899v2. Original
   paper copyright (c) 2025 the author, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md. -/

public import Papers.arxiv_2507_04899.Defs

/-!
# Decreasing Tail Subspaces and Interleaved Orthonormal Decomposition (`arXiv:2507.04899`)

Transparent 1-to-1 recalls inside `namespace Papers.arxiv_2507_04899` of the decreasing tail
subspaces `H_n = \overline{\mathrm{span}}\{v_k : k ≥ n\}` and `H_∞ = ⋂_n H_n`, the
one-dimensional step bound `\dim(H_n ∩ H_{n+1}^\perp) ≤ 1`, the orthonormal (zero-padded)
sequences `(x_n)` for `H_∞^\perp` and `(y_n)` for `H_∞`, and the interleaved orthonormal basis
`u_{2n-1} = x_n`, `u_{2n} = y_n` with `u_n ∈ H_{\lceil n/2 \rceil}` and
`z = ∑_{n=1}^∞ ⟪u_n, z⟫ u_n`, proved under standard Lean axioms in
`PaperLib.Analysis.InnerProductSpace.TailSubspaceBasis`.

## Main declarations

- `tailSpan`, `tailInfty`: the closed tail spans `H_n` and their intersection `H_∞`.
- `finrank_tailSpan_inf_orthogonal_succ_le_one`, `rank_tailSpan_inf_orthogonal_succ_le_one`:
  the one-dimensional step bound `dim(H_n ∩ H_{n+1}ᗮ) ≤ 1`.
- `stepOrthoVec`: the orthonormal (or zero) sequence `(x_n)_{n ≥ 1}` spanning `H_∞ᗮ`.
- `tailInftyOrthoSeq`, `exists_countable_orthonormal_seq_of_separable`: the countable orthonormal
  (or zero) sequence `(y_n)_{n ≥ 1}` spanning `H_∞` in any separable Hilbert space.
- `interleavedOrthoSeq`, `interleavedOrthoSeq_mem_tailSpan`,
  `hasSum_inner_smul_interleavedOrthoSeq`: the interleaved sequence `(u_n)_{n ≥ 1}` with
  `u_n ∈ H_{\lceil n/2 \rceil}`, `‖u_n‖ ≤ 1`, and unconditional orthonormal expansion in `H`.

## Source correspondence

- `lower_frame.tex` (lines 88–101):
  - `H_n`, `H_∞`, `H = H_1 ⊃ H_2 ⊃ ⋯` (lines 88–89): `tailSpan`, `tailInfty`,
    `tailSpan_one_eq_top`, `tailSpan_antitone`.
  - `\dim(H_n ∩ H_{n+1}^\perp) ≤ 1` (line 90):
    `finrank_tailSpan_inf_orthogonal_succ_le_one`, `rank_tailSpan_inf_orthogonal_succ_le_one`.
  - Sequence `(x_n)` for `H_∞^\perp` (lines 91–95): `stepOrthoVec`.
  - Countable orthonormal basis `(y_n)` for `H_∞` (lines 96–99):
    `exists_countable_orthonormal_seq_of_separable`, `tailInftyOrthoSeq`.
  - Interleaved orthonormal basis `(u_n)` with `u_n ∈ H_{\lceil n/2 \rceil}` (lines 98–101):
    `interleavedOrthoSeq`, `interleavedOrthoSeq_mem_tailSpan`,
    `hasSum_inner_smul_interleavedOrthoSeq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_04899

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Tail subspaces `H_n` and `H_∞` -/

section TailSubspaces

/-- The closed `𝕜`-linear span `H_n = \overline{\mathrm{span}}\{v_k : k ≥ n\}` of the `n`-th
tail of `v : ℕ+ → H`. -/
abbrev tailSpan := @InnerProductSpace.tailSpan

/-- The intersection `H_∞ = ⋂_{n ≥ 1} H_n` of all tail spans of `v`. -/
abbrev tailInfty := @InnerProductSpace.tailInfty

variable (𝕜 : Type*) {H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Definitional equation for `tailSpan`. -/
theorem tailSpan_def (v : ℕ+ → H) (n : ℕ+) :
    tailSpan 𝕜 v n =
      (Submodule.span 𝕜 (v '' {k : ℕ+ | (n : ℕ) ≤ (k : ℕ)})).topologicalClosure :=
  InnerProductSpace.tailSpan_def 𝕜 v n

/-- Definitional equation for `tailInfty`. -/
theorem tailInfty_def (v : ℕ+ → H) :
    tailInfty 𝕜 v = ⨅ n : ℕ+, tailSpan 𝕜 v n :=
  InnerProductSpace.tailInfty_def 𝕜 v

variable {𝕜}

/-- Membership characterization for `tailInfty`. -/
theorem mem_tailInfty_iff {v : ℕ+ → H} {x : H} :
    x ∈ tailInfty 𝕜 v ↔ ∀ n : ℕ+, x ∈ tailSpan 𝕜 v n :=
  InnerProductSpace.mem_tailInfty_iff

/-- Each tail subspace `tailSpan 𝕜 v n` is closed in `H`. -/
theorem isClosed_tailSpan (v : ℕ+ → H) (n : ℕ+) :
    IsClosed (tailSpan 𝕜 v n : Set H) :=
  InnerProductSpace.isClosed_tailSpan v n

/-- The intersection subspace `tailInfty 𝕜 v` is closed in `H`. -/
theorem isClosed_tailInfty (v : ℕ+ → H) :
    IsClosed (tailInfty 𝕜 v : Set H) :=
  InnerProductSpace.isClosed_tailInfty v

/-- For a total sequence `v`, `tailSpan 𝕜 v 1 = ⊤`. -/
theorem tailSpan_one_eq_top {v : ℕ+ → H} (hv : InnerProductSpace.IsTotalFamily 𝕜 v) :
    tailSpan 𝕜 v 1 = ⊤ :=
  InnerProductSpace.tailSpan_one_eq_top hv

/-- The tail subspaces decrease with `n`: `m ≤ n → tailSpan 𝕜 v n ≤ tailSpan 𝕜 v m`. -/
theorem tailSpan_antitone (v : ℕ+ → H) : Antitone (tailSpan 𝕜 v) :=
  InnerProductSpace.tailSpan_antitone v

/-- `tailSpan 𝕜 v (n + 1) ≤ tailSpan 𝕜 v n`. -/
theorem tailSpan_succ_le (v : ℕ+ → H) (n : ℕ+) :
    tailSpan 𝕜 v (n + 1) ≤ tailSpan 𝕜 v n :=
  InnerProductSpace.tailSpan_succ_le v n

/-- `tailInfty 𝕜 v ≤ tailSpan 𝕜 v n` for every `n : ℕ+`. -/
theorem tailInfty_le_tailSpan (v : ℕ+ → H) (n : ℕ+) :
    tailInfty 𝕜 v ≤ tailSpan 𝕜 v n :=
  InnerProductSpace.tailInfty_le_tailSpan v n

/-- Every vector `v k` with `n ≤ k` lies in `tailSpan 𝕜 v n`. -/
theorem mem_tailSpan_of_ge (v : ℕ+ → H) {n k : ℕ+} (hnk : n ≤ k) :
    v k ∈ tailSpan 𝕜 v n :=
  InnerProductSpace.mem_tailSpan_of_ge v hnk

/-- `v n ∈ tailSpan 𝕜 v n`. -/
theorem mem_tailSpan_self (v : ℕ+ → H) (n : ℕ+) : v n ∈ tailSpan 𝕜 v n :=
  InnerProductSpace.mem_tailSpan_self v n

/-- The linear span of the `n`-th tail is contained in `tailSpan 𝕜 v n`. -/
theorem span_le_tailSpan (v : ℕ+ → H) (n : ℕ+) :
    Submodule.span 𝕜 (v '' {k : ℕ+ | (n : ℕ) ≤ (k : ℕ)}) ≤ tailSpan 𝕜 v n :=
  InnerProductSpace.span_le_tailSpan v n

end TailSubspaces

/-! ### One-dimensional step subspaces `H_n ∩ H_{n+1}ᗮ` and `(x_n)` -/

section StepOrthoVec

/-- The orthogonal step sequence `(x_n)_{n ≥ 1}`: `x_n = 0` if `H_n = H_{n+1}`, otherwise a unit
vector in `H_n ∩ H_{n+1}ᗮ`. -/
abbrev stepOrthoVec := @InnerProductSpace.stepOrthoVec

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- `H_n ∩ H_{n+1}ᗮ` lies inside the 1-dimensional span of `P_{H_{n+1}ᗮ}(v_n)`. -/
theorem tailSpan_inf_orthogonal_succ_le_span (v : ℕ+ → H) (n : ℕ+) :
    tailSpan 𝕜 v n ⊓ (tailSpan 𝕜 v (n + 1))ᗮ ≤
      Submodule.span 𝕜 {(tailSpan 𝕜 v (n + 1))ᗮ.starProjection (v n)} :=
  InnerProductSpace.tailSpan_inf_orthogonal_succ_le_span v n

/-- `H_n ∩ H_{n+1}ᗮ` is finite-dimensional for every `n : ℕ+`. -/
theorem finiteDimensional_tailSpan_inf_orthogonal_succ (v : ℕ+ → H) (n : ℕ+) :
    FiniteDimensional 𝕜 ↥(tailSpan 𝕜 v n ⊓ (tailSpan 𝕜 v (n + 1))ᗮ) :=
  InnerProductSpace.finiteDimensional_tailSpan_inf_orthogonal_succ v n

/-- `dim(H_n ∩ H_{n+1}ᗮ) ≤ 1` in `Cardinal` for every `n : ℕ+`. -/
theorem rank_tailSpan_inf_orthogonal_succ_le_one (v : ℕ+ → H) (n : ℕ+) :
    Module.rank 𝕜 ↥(tailSpan 𝕜 v n ⊓ (tailSpan 𝕜 v (n + 1))ᗮ) ≤ 1 :=
  InnerProductSpace.rank_tailSpan_inf_orthogonal_succ_le_one v n

/-- `dim(H_n ∩ H_{n+1}ᗮ) ≤ 1` for every `n : ℕ+`. -/
theorem finrank_tailSpan_inf_orthogonal_succ_le_one (v : ℕ+ → H) (n : ℕ+) :
    Module.finrank 𝕜 ↥(tailSpan 𝕜 v n ⊓ (tailSpan 𝕜 v (n + 1))ᗮ) ≤ 1 :=
  InnerProductSpace.finrank_tailSpan_inf_orthogonal_succ_le_one v n

/-- When `H_n ≠ H_{n+1}`, `H_n ∩ H_{n+1}ᗮ` contains a unit vector. -/
theorem exists_norm_one_mem_tailSpan_inf_orthogonal_succ (v : ℕ+ → H) (n : ℕ+)
    (hne : tailSpan 𝕜 v n ≠ tailSpan 𝕜 v (n + 1)) :
    ∃ x : H, x ∈ tailSpan 𝕜 v n ⊓ (tailSpan 𝕜 v (n + 1))ᗮ ∧ ‖x‖ = 1 :=
  InnerProductSpace.exists_norm_one_mem_tailSpan_inf_orthogonal_succ v n hne

/-- Each vector `stepOrthoVec 𝕜 v n` belongs to `tailSpan 𝕜 v n`. -/
theorem stepOrthoVec_mem_tailSpan (v : ℕ+ → H) (n : ℕ+) :
    stepOrthoVec 𝕜 v n ∈ tailSpan 𝕜 v n :=
  InnerProductSpace.stepOrthoVec_mem_tailSpan v n

/-- Each vector `stepOrthoVec 𝕜 v n` is orthogonal to `tailSpan 𝕜 v (n + 1)`. -/
theorem stepOrthoVec_mem_orthogonal_succ (v : ℕ+ → H) (n : ℕ+) :
    stepOrthoVec 𝕜 v n ∈ (tailSpan 𝕜 v (n + 1))ᗮ :=
  InnerProductSpace.stepOrthoVec_mem_orthogonal_succ v n

/-- Each vector `stepOrthoVec 𝕜 v n` belongs to `(tailInfty 𝕜 v)ᗮ`. -/
theorem stepOrthoVec_mem_orthogonal_tailInfty (v : ℕ+ → H) (n : ℕ+) :
    stepOrthoVec 𝕜 v n ∈ (tailInfty 𝕜 v)ᗮ :=
  InnerProductSpace.stepOrthoVec_mem_orthogonal_tailInfty v n

/-- Each vector `stepOrthoVec 𝕜 v n` is either `0` or has norm `1`. -/
theorem norm_stepOrthoVec_eq_zero_or_one (v : ℕ+ → H) (n : ℕ+) :
    stepOrthoVec 𝕜 v n = 0 ∨ ‖stepOrthoVec 𝕜 v n‖ = 1 :=
  InnerProductSpace.norm_stepOrthoVec_eq_zero_or_one v n

/-- Distinct vectors of `stepOrthoVec 𝕜 v` are orthogonal. -/
theorem inner_stepOrthoVec_eq_zero (v : ℕ+ → H) {m n : ℕ+} (hmn : m ≠ n) :
    ⟪stepOrthoVec 𝕜 v m, stepOrthoVec 𝕜 v n⟫_𝕜 = 0 :=
  InnerProductSpace.inner_stepOrthoVec_eq_zero v hmn

/-- For a total sequence `v`, any vector orthogonal to every `stepOrthoVec 𝕜 v n` lies in every
tail subspace `tailSpan 𝕜 v n` (hence in `tailInfty 𝕜 v`). -/
theorem mem_tailSpan_of_forall_inner_stepOrthoVec_eq_zero {v : ℕ+ → H}
    (hv : InnerProductSpace.IsTotalFamily 𝕜 v) {z : H}
    (hz : ∀ n : ℕ+, ⟪stepOrthoVec 𝕜 v n, z⟫_𝕜 = 0) (n : ℕ+) :
    z ∈ tailSpan 𝕜 v n :=
  InnerProductSpace.mem_tailSpan_of_forall_inner_stepOrthoVec_eq_zero hv hz n

/-- For a total sequence `v`, any vector in `(tailInfty 𝕜 v)ᗮ` orthogonal to every
`stepOrthoVec 𝕜 v n` is zero. -/
theorem eq_zero_of_mem_orthogonal_tailInfty_of_forall_inner_stepOrthoVec_eq_zero
    {v : ℕ+ → H} (hv : InnerProductSpace.IsTotalFamily 𝕜 v) {z : H}
    (hz_orth : z ∈ (tailInfty 𝕜 v)ᗮ)
    (hz : ∀ n : ℕ+, ⟪stepOrthoVec 𝕜 v n, z⟫_𝕜 = 0) : z = 0 :=
  InnerProductSpace.eq_zero_of_mem_orthogonal_tailInfty_of_forall_inner_stepOrthoVec_eq_zero
    hv hz_orth hz

end StepOrthoVec

/-! ### Countable orthonormal basis `(y_n)` for `H_∞` -/

section TailInftyOrthoSeq

/-- Any separable Hilbert space admits a countable orthonormal (padded by `0`) sequence whose
orthogonal complement is trivial. -/
theorem exists_countable_orthonormal_seq_of_separable (𝕜 M : Type*) [RCLike 𝕜]
    [NormedAddCommGroup M] [InnerProductSpace 𝕜 M] [CompleteSpace M]
    [TopologicalSpace.SeparableSpace M] :
    ∃ y : ℕ+ → M, (∀ n, y n = 0 ∨ ‖y n‖ = 1) ∧
      (∀ {m n : ℕ+}, m ≠ n → ⟪y m, y n⟫_𝕜 = 0) ∧
      (∀ z : M, (∀ n : ℕ+, ⟪y n, z⟫_𝕜 = 0) → z = 0) :=
  InnerProductSpace.exists_countable_orthonormal_seq_of_separable 𝕜 M

/-- A countable orthonormal (padded by `0`) sequence `(y_n)_{n ≥ 1}` spanning `tailInfty 𝕜 v`
when `v` is total in `H` (or `0` otherwise). -/
abbrev tailInftyOrthoSeq := @InnerProductSpace.tailInftyOrthoSeq

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- Every term of `tailInftyOrthoSeq 𝕜 v` lies in `tailInfty 𝕜 v`. -/
theorem tailInftyOrthoSeq_mem_tailInfty (v : ℕ+ → H) (n : ℕ+) :
    tailInftyOrthoSeq 𝕜 v n ∈ tailInfty 𝕜 v :=
  InnerProductSpace.tailInftyOrthoSeq_mem_tailInfty v n

/-- Every term of `tailInftyOrthoSeq 𝕜 v` is either `0` or has norm `1`. -/
theorem norm_tailInftyOrthoSeq_eq_zero_or_one (v : ℕ+ → H) (n : ℕ+) :
    tailInftyOrthoSeq 𝕜 v n = 0 ∨ ‖tailInftyOrthoSeq 𝕜 v n‖ = 1 :=
  InnerProductSpace.norm_tailInftyOrthoSeq_eq_zero_or_one v n

/-- Distinct terms of `tailInftyOrthoSeq 𝕜 v` are orthogonal. -/
theorem inner_tailInftyOrthoSeq_eq_zero (v : ℕ+ → H) {m n : ℕ+} (hmn : m ≠ n) :
    ⟪tailInftyOrthoSeq 𝕜 v m, tailInftyOrthoSeq 𝕜 v n⟫_𝕜 = 0 :=
  InnerProductSpace.inner_tailInftyOrthoSeq_eq_zero v hmn

/-- Any vector in `tailInfty 𝕜 v` orthogonal to every term of `tailInftyOrthoSeq 𝕜 v` is `0`. -/
theorem eq_zero_of_mem_tailInfty_of_forall_inner_tailInftyOrthoSeq_eq_zero
    {v : ℕ+ → H} (hv : InnerProductSpace.IsTotalFamily 𝕜 v) {z : H}
    (hz_mem : z ∈ tailInfty 𝕜 v)
    (hz : ∀ n : ℕ+, ⟪tailInftyOrthoSeq 𝕜 v n, z⟫_𝕜 = 0) : z = 0 :=
  InnerProductSpace.eq_zero_of_mem_tailInfty_of_forall_inner_tailInftyOrthoSeq_eq_zero
    hv hz_mem hz

end TailInftyOrthoSeq

/-! ### Interleaved orthonormal basis `(u_n)` with `u_n ∈ H_{\lceil n/2 \rceil}` -/

section InterleavedOrthoSeq

/-- Interleaved sequence `u_{2n-1} = x_n`, `u_{2n} = y_n` combining `stepOrthoVec 𝕜 v`
and `tailInftyOrthoSeq 𝕜 v`. -/
abbrev interleavedOrthoSeq := @InnerProductSpace.interleavedOrthoSeq

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- At odd indices `2n - 1`, `interleavedOrthoSeq 𝕜 v` evaluates to `stepOrthoVec 𝕜 v n`. -/
theorem interleavedOrthoSeq_two_mul_sub_one (v : ℕ+ → H) (n : ℕ+) :
    interleavedOrthoSeq 𝕜 v (⟨2 * (n : ℕ) - 1, by have := n.pos; omega⟩ : ℕ+) =
      stepOrthoVec 𝕜 v n :=
  InnerProductSpace.interleavedOrthoSeq_two_mul_sub_one v n

/-- At even indices `2n`, `interleavedOrthoSeq 𝕜 v` evaluates to `tailInftyOrthoSeq 𝕜 v n`. -/
theorem interleavedOrthoSeq_two_mul (v : ℕ+ → H) (n : ℕ+) :
    interleavedOrthoSeq 𝕜 v (2 * n) = tailInftyOrthoSeq 𝕜 v n :=
  InnerProductSpace.interleavedOrthoSeq_two_mul v n

/-- Every term `u_n` lies in `H_{\lceil n/2 \rceil} = tailSpan 𝕜 v ⟨(n + 1) / 2, _⟩`. -/
theorem interleavedOrthoSeq_mem_tailSpan (v : ℕ+ → H) (n : ℕ+) :
    interleavedOrthoSeq 𝕜 v n ∈
      tailSpan 𝕜 v (⟨((n : ℕ) + 1) / 2, by have := n.pos; omega⟩ : ℕ+) :=
  InnerProductSpace.interleavedOrthoSeq_mem_tailSpan v n

/-- Every term `u_n` is either `0` or has norm `1`. -/
theorem norm_interleavedOrthoSeq_eq_zero_or_one (v : ℕ+ → H) (n : ℕ+) :
    interleavedOrthoSeq 𝕜 v n = 0 ∨ ‖interleavedOrthoSeq 𝕜 v n‖ = 1 :=
  InnerProductSpace.norm_interleavedOrthoSeq_eq_zero_or_one v n

/-- Every term `u_n` satisfies `‖u_n‖ ≤ 1`. -/
theorem norm_interleavedOrthoSeq_le_one (v : ℕ+ → H) (n : ℕ+) :
    ‖interleavedOrthoSeq 𝕜 v n‖ ≤ 1 :=
  InnerProductSpace.norm_interleavedOrthoSeq_le_one v n

/-- Distinct terms of `interleavedOrthoSeq 𝕜 v` are orthogonal. -/
theorem inner_interleavedOrthoSeq_eq_zero (v : ℕ+ → H) {m n : ℕ+} (hmn : m ≠ n) :
    ⟪interleavedOrthoSeq 𝕜 v m, interleavedOrthoSeq 𝕜 v n⟫_𝕜 = 0 :=
  InnerProductSpace.inner_interleavedOrthoSeq_eq_zero v hmn

/-- For a total sequence `v`, only `0` is orthogonal to every `interleavedOrthoSeq 𝕜 v n`. -/
theorem eq_zero_of_forall_inner_interleavedOrthoSeq_eq_zero {v : ℕ+ → H}
    (hv : InnerProductSpace.IsTotalFamily 𝕜 v) {z : H}
    (hz : ∀ n : ℕ+, ⟪interleavedOrthoSeq 𝕜 v n, z⟫_𝕜 = 0) : z = 0 :=
  InnerProductSpace.eq_zero_of_forall_inner_interleavedOrthoSeq_eq_zero hv hz

/-- **Orthonormal expansion in `(u_n)`**: for every `z : H`, `∑' n, ⟪u_n, z⟫ u_n = z`
unconditionally in `H`. -/
theorem hasSum_inner_smul_interleavedOrthoSeq {v : ℕ+ → H}
    (hv : InnerProductSpace.IsTotalFamily 𝕜 v) (z : H) :
    HasSum (fun n : ℕ+ ↦ ⟪interleavedOrthoSeq 𝕜 v n, z⟫_𝕜 • interleavedOrthoSeq 𝕜 v n) z :=
  InnerProductSpace.hasSum_inner_smul_interleavedOrthoSeq hv z

end InterleavedOrthoSeq

end Papers.arxiv_2507_04899
