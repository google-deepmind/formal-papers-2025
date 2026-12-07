module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demian Banakh, Lorenzo Ciardo, Marcin
   Kozik, Jan Tułowiecki, "Classical Simulation of Quantum CSP Strategies", arXiv:2503.23206
   (v1), https://arxiv.org/abs/2503.23206v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23206.CommunicationPowers
public import Papers.arxiv_2503_23206.Defs
public import Papers.arxiv_2503_23206.SphereColoring
public import Mathlib.Data.Nat.Log

/-!
# Classical Simulation of Quantum Digraph CSP Strategies and the Chromatic Gap

This module formalizes Section 4.1 (*Binary case*) and Section 4.3 (*The quantum vs. classical
chromatic gap*) of Banakh, Ciardo, Kozik, and Tułowiecki, *Classical Simulation of Quantum CSP
Strategies* (`arXiv:2503.23206v1`):

1. **Complex and real frame digraphs $\mathbf{S}_{\mathbb{C}}(d, n)$ and
   $\mathbf{S}_{\mathbb{R}}(d, n)$**:
   - Definitions of $n \times d$ complex and real frames (`IsComplexFrame`, `IsRealFrame`) and
     $(n^2 - n) \times d$ off-diagonal frames (`OffDiag`, `IsOffDiagComplexFrame`,
     `IsOffDiagRealFrame`).
   - Frame digraphs `sMinionComplex` and `sMinionReal` and the homomorphism chain
     $\mathbf{K}_n^{\mathbb{H}} \to \mathbf{S}_{\mathbb{C}}(d, n) \to
     \mathbf{S}_{\mathbb{R}}(2d, n)$ (`hom_quantumCompleteGraph_to_sMinionComplex`,
     `hom_sMinionComplex_to_sMinionReal`, `lem_QH_vs_Sminion`).
   - Orthogonal sphere-colouring homomorphism
     $\mathbf{S}_{\mathbb{R}}(2d, n) \to \mathbf{K}_{n C}$ from any unit-distance colouring of
     $S(1/\sqrt{2}, 2d)$ with $C$ colours (`hom_sMinionReal_to_completeGraph`), yielding
     $\mathbf{K}_n^{\mathbb{H}} \to \mathbf{K}_m$ with $m = n (2 + o(1))^{d - 1}$
     (`prop_QKn_to_Km_exact`, `eventually_rogersColorCount_two_mul_le`, `prop_QKn_to_Km`).

2. **Simulation of quantum strategies for binary digraphs (`thm_main_digraphs`)**:
   - Loopless digraph predicate `IsLooplessDigraph`, digraph chromatic number
     `digraphChromaticNumber`, and triviality of communication powers when $\mathbf{Y}$ has a loop
     (`homomorphic_alicePower_of_hasLoop`, `homomorphic_bobPower_of_hasLoop`).
   - Balanced binary tuple (Sperner middle-layer) clique embedding
     $\mathbf{K}_m \to \mathbf{Y}^{\to k}$ for all $m \le \binom{k}{\lfloor k / 2 \rfloor}$ whenever
     $\mathbf{Y}$ contains a non-loop directed edge
     (`card_balancedBitstrings`, `hom_completeGraph_to_alicePower_of_edge`,
     `homomorphic_completeGraph_alicePower_of_le_centralBinom`).
   - Explicit central binomial lower bound $m \le \binom{k}{\lfloor k / 2 \rfloor}$ for
     $k = \lceil \log_2 m \rceil + 2 \lceil \log_2 (\lceil \log_2 m \rceil + 2) \rceil + 2$
     (`le_centralBinom_aliceDigraphMessages`), yielding Part (i):
     $\mathrm{CSP}^{\mathbb{H}}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\to k}(\mathbf{Y})$ with
     $k = d + \log_2 \chi(\mathbf{Y}) + o(d) + o(\log_2 \chi(\mathbf{Y}))$
     (`thm_main_digraphs_alice_exact`, `thm_main_digraphs_alice`).
   - In-degree/out-degree vertex characterization when $\mathbf{Y} \not\to \mathbf{D}_2$
     (`exists_vertex_in_and_out_edge_of_not_homomorphic_directedEdge`), clique embedding
     $\mathbf{K}_m \to \mathbf{Y}^{\leftarrow m}$
     (`hom_completeGraph_to_bobPower_of_in_out_vertex`), and direct PVM support homomorphism
     $\mathbf{Y}^{\mathbb{H}} \to \mathbf{Y}^{\leftarrow m}$ from any $m$-colouring of
     $\mathbf{Y}^{\mathbb{H}}$ (`hom_quantumStructure_to_bobPower_of_coloring`), yielding Part (ii):
     $\mathrm{CSP}^{\mathbb{H}}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\leftarrow k}(\mathbf{Y})$ with
     $k = \chi(\mathbf{Y}) \cdot (2 + o(1))^{d - 1}$
     (`thm_main_digraphs_bob_exact`, `thm_main_digraphs_bob`).

3. **Quantum vs. classical chromatic gap (`thm_upper_bound_qcn`)**:
   - Classical and $d$-dimensional quantum chromatic numbers (`graphChromaticNumber`,
     `quantumChromaticNumber`), inequality $\chi_d(\mathbf{X}) \le \chi(\mathbf{X})$
     (`quantumChromaticNumber_le_graphChromaticNumber`), and the upper bound
     $\chi(\mathbf{X}) \le \alpha_d \cdot \chi_d(\mathbf{X})$ with
     $\alpha_d = \mathrm{rogersColorCount}(1/\sqrt{2}, 2d) \le (2 + o(1))^{d - 1}$
     (`thm_upper_bound_qcn_exact`, `thm_upper_bound_qcn`).

## Main declarations

- `Papers.arxiv_2503_23206.IsComplexFrame`, `Papers.arxiv_2503_23206.IsRealFrame`,
  `Papers.arxiv_2503_23206.sMinionComplex`, `Papers.arxiv_2503_23206.sMinionReal`
- `Papers.arxiv_2503_23206.hom_quantumCompleteGraph_to_sMinionComplex`,
  `Papers.arxiv_2503_23206.hom_sMinionComplex_to_sMinionReal`,
  `Papers.arxiv_2503_23206.lem_QH_vs_Sminion`
- `Papers.arxiv_2503_23206.hom_sMinionReal_to_completeGraph`,
  `Papers.arxiv_2503_23206.prop_QKn_to_Km_exact`,
  `Papers.arxiv_2503_23206.prop_QKn_to_Km`
- `Papers.arxiv_2503_23206.IsLooplessDigraph`,
  `Papers.arxiv_2503_23206.digraphChromaticNumber`,
  `Papers.arxiv_2503_23206.homomorphic_completeGraph_alicePower_of_le_centralBinom`
- `Papers.arxiv_2503_23206.thm_main_digraphs_alice_exact`,
  `Papers.arxiv_2503_23206.thm_main_digraphs_alice`,
  `Papers.arxiv_2503_23206.thm_main_digraphs_bob_exact`,
  `Papers.arxiv_2503_23206.thm_main_digraphs_bob`,
  `Papers.arxiv_2503_23206.thm_main_digraphs`
- `Papers.arxiv_2503_23206.graphChromaticNumber`,
  `Papers.arxiv_2503_23206.quantumChromaticNumber`,
  `Papers.arxiv_2503_23206.quantumChromaticNumber_le_graphChromaticNumber`,
  `Papers.arxiv_2503_23206.thm_upper_bound_qcn_exact`,
  `Papers.arxiv_2503_23206.thm_upper_bound_qcn`

## Source correspondence

- Section 4.1, Lemma 21:
  `IsComplexFrame`, `IsRealFrame`, `OffDiag`, `IsOffDiagComplexFrame`, `IsOffDiagRealFrame`,
  `sMinionComplex`, `sMinionReal`, `hom_quantumCompleteGraph_to_sMinionComplex`,
  `hom_sMinionComplex_to_sMinionReal`, `lem_QH_vs_Sminion`
- Section 4.1, Proposition 19:
  `hom_sMinionReal_to_completeGraph`, `prop_QKn_to_Km_exact`,
  `eventually_rogersColorCount_two_mul_le`, `prop_QKn_to_Km`
- Section 4.1, Theorem 17:
  `IsLooplessDigraph`, `digraphChromaticNumber`, `card_balancedBitstrings`,
  `hom_completeGraph_to_alicePower_of_edge`,
  `homomorphic_completeGraph_alicePower_of_le_centralBinom`,
  `le_centralBinom_aliceDigraphMessages`, `thm_main_digraphs_alice_exact`,
  `thm_main_digraphs_alice`, `exists_vertex_in_and_out_edge_of_not_homomorphic_directedEdge`,
  `hom_completeGraph_to_bobPower_of_in_out_vertex`,
  `hom_quantumStructure_to_bobPower_of_coloring`, `thm_main_digraphs_bob_exact`,
  `thm_main_digraphs_bob`, `thm_main_digraphs`
- Section 4.3, Theorem 29:
  `graphChromaticNumber`, `quantumChromaticNumber`,
  `quantumChromaticNumber_le_graphChromaticNumber`, `thm_upper_bound_qcn_exact`,
  `thm_upper_bound_qcn`

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2503_23206

@[reducible]
instance instFintypeCompleteGraphCarrier (n : ℕ) : Fintype (completeGraph n).Carrier :=
  inferInstanceAs (Fintype (Fin n))

@[reducible]
instance instDecidableEqCompleteGraphCarrier (n : ℕ) : DecidableEq (completeGraph n).Carrier :=
  inferInstanceAs (DecidableEq (Fin n))

instance instNeZeroBinarySigArity (u : binarySig.Symbol) : NeZero (binarySig.arity u) :=
  inferInstanceAs (NeZero 2)

/-! ## Section 1: Frame Digraphs $\mathbf{S}_{\mathbb{C}}(d, n)$ and $\mathbf{S}_{\mathbb{R}}(d, n)$
    and Lemma 21 -/

/-- An $n \times d$ complex matrix (represented by its $n$ rows in
$\mathrm{EuclideanSpace}\,\mathbb{C}\,(\mathrm{Fin}\,d)$) is a complex frame if $M M^*$ is diagonal
of trace $1$, i.e., distinct rows are mutually orthogonal and the squared norms of the rows sum to
$1$. -/
@[expose] def IsComplexFrame (d n : ℕ) (M : Fin n → EuclideanSpace ℂ (Fin d)) : Prop :=
  (∀ i j : Fin n, i ≠ j → inner ℂ (M i) (M j) = 0) ∧ ∑ i : Fin n, ‖M i‖ ^ 2 = 1

lemma isComplexFrame_def (d n : ℕ) (M : Fin n → EuclideanSpace ℂ (Fin d)) :
    IsComplexFrame d n M =
      ((∀ i j : Fin n, i ≠ j → inner ℂ (M i) (M j) = 0) ∧ ∑ i : Fin n, ‖M i‖ ^ 2 = 1) := rfl

@[simp, grind =]
lemma isComplexFrame_iff (d n : ℕ) (M : Fin n → EuclideanSpace ℂ (Fin d)) :
    IsComplexFrame d n M ↔
      (∀ i j : Fin n, i ≠ j → inner ℂ (M i) (M j) = 0) ∧ ∑ i : Fin n, ‖M i‖ ^ 2 = 1 := Iff.rfl

/-- An $n \times d$ real matrix (represented by its $n$ rows in
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,d)$) is a real frame if $M M^{\mathsf{T}}$ is
diagonal of trace $1$, i.e., distinct rows are mutually orthogonal and the squared norms of the rows
sum to $1$. -/
@[expose] def IsRealFrame (d n : ℕ) (M : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i j : Fin n, i ≠ j → inner ℝ (M i) (M j) = 0) ∧ ∑ i : Fin n, ‖M i‖ ^ 2 = 1

lemma isRealFrame_def (d n : ℕ) (M : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsRealFrame d n M =
      ((∀ i j : Fin n, i ≠ j → inner ℝ (M i) (M j) = 0) ∧ ∑ i : Fin n, ‖M i‖ ^ 2 = 1) := rfl

@[simp, grind =]
lemma isRealFrame_iff (d n : ℕ) (M : Fin n → EuclideanSpace ℝ (Fin d)) :
    IsRealFrame d n M ↔
      (∀ i j : Fin n, i ≠ j → inner ℝ (M i) (M j) = 0) ∧ ∑ i : Fin n, ‖M i‖ ^ 2 = 1 := Iff.rfl

/-- The index type of off-diagonal pairs $\{(i, j) \in [n]^2 \mid i \neq j\}$ of cardinality
$n^2 - n$. -/
abbrev OffDiag (n : ℕ) : Type := {p : Fin n × Fin n // p.1 ≠ p.2}

/-- An $(n^2 - n) \times d$ complex matrix indexed by `OffDiag n` is an off-diagonal complex frame
if distinct rows are mutually orthogonal and the squared norms of the rows sum to $1$. -/
@[expose] def IsOffDiagComplexFrame (d n : ℕ) (N : OffDiag n → EuclideanSpace ℂ (Fin d)) : Prop :=
  (∀ p q : OffDiag n, p ≠ q → inner ℂ (N p) (N q) = 0) ∧ ∑ p : OffDiag n, ‖N p‖ ^ 2 = 1

lemma isOffDiagComplexFrame_def (d n : ℕ) (N : OffDiag n → EuclideanSpace ℂ (Fin d)) :
    IsOffDiagComplexFrame d n N =
      ((∀ p q : OffDiag n, p ≠ q → inner ℂ (N p) (N q) = 0) ∧
        ∑ p : OffDiag n, ‖N p‖ ^ 2 = 1) := rfl

@[simp, grind =]
lemma isOffDiagComplexFrame_iff (d n : ℕ) (N : OffDiag n → EuclideanSpace ℂ (Fin d)) :
    IsOffDiagComplexFrame d n N ↔
      (∀ p q : OffDiag n, p ≠ q → inner ℂ (N p) (N q) = 0) ∧
        ∑ p : OffDiag n, ‖N p‖ ^ 2 = 1 := Iff.rfl

/-- An $(n^2 - n) \times d$ real matrix indexed by `OffDiag n` is an off-diagonal real frame if
distinct rows are mutually orthogonal and the squared norms of the rows sum to $1$. -/
@[expose] def IsOffDiagRealFrame (d n : ℕ) (N : OffDiag n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ p q : OffDiag n, p ≠ q → inner ℝ (N p) (N q) = 0) ∧ ∑ p : OffDiag n, ‖N p‖ ^ 2 = 1

lemma isOffDiagRealFrame_def (d n : ℕ) (N : OffDiag n → EuclideanSpace ℝ (Fin d)) :
    IsOffDiagRealFrame d n N =
      ((∀ p q : OffDiag n, p ≠ q → inner ℝ (N p) (N q) = 0) ∧
        ∑ p : OffDiag n, ‖N p‖ ^ 2 = 1) := rfl

@[simp, grind =]
lemma isOffDiagRealFrame_iff (d n : ℕ) (N : OffDiag n → EuclideanSpace ℝ (Fin d)) :
    IsOffDiagRealFrame d n N ↔
      (∀ p q : OffDiag n, p ≠ q → inner ℝ (N p) (N q) = 0) ∧
        ∑ p : OffDiag n, ‖N p‖ ^ 2 = 1 := Iff.rfl

/-- The complex frame digraph $\mathbf{S}_{\mathbb{C}}(d, n)$ whose vertices are $n \times d$
complex frames, with an edge $(M, M')$ if and only if there exists an $(n^2 - n) \times d$
off-diagonal complex frame $N$ such that $M_i = \sum_{j \neq i} N_{(i, j)}$ and
$M'_i = \sum_{j \neq i} N_{(j, i)}$ for all $i \in [n]$. -/
@[expose] def sMinionComplex (d n : ℕ) : RelStructure binarySig where
  Carrier := {M : Fin n → EuclideanSpace ℂ (Fin d) // IsComplexFrame d n M}
  rel _ := {x : Fin 2 → {M : Fin n → EuclideanSpace ℂ (Fin d) // IsComplexFrame d n M} |
    ∃ N : OffDiag n → EuclideanSpace ℂ (Fin d), IsOffDiagComplexFrame d n N ∧
      (∀ i : Fin n, (x 0).1 i =
        ∑ j : Fin n with j ≠ i, if h : i ≠ j then N ⟨(i, j), h⟩ else 0) ∧
      (∀ i : Fin n, (x 1).1 i =
        ∑ j : Fin n with j ≠ i, if h : j ≠ i then N ⟨(j, i), h⟩ else 0)}

@[simp]
lemma sMinionComplex_carrier (d n : ℕ) :
    (sMinionComplex d n).Carrier =
      {M : Fin n → EuclideanSpace ℂ (Fin d) // IsComplexFrame d n M} := rfl

@[simp, grind =]
lemma mem_sMinionComplex_rel_iff (d n : ℕ) (u : binarySig.Symbol)
    (x : Fin 2 → (sMinionComplex d n).Carrier) :
    x ∈ (sMinionComplex d n).rel u ↔
      ∃ N : OffDiag n → EuclideanSpace ℂ (Fin d), IsOffDiagComplexFrame d n N ∧
        (∀ i : Fin n, (x 0).1 i =
          ∑ j : Fin n with j ≠ i, if h : i ≠ j then N ⟨(i, j), h⟩ else 0) ∧
        (∀ i : Fin n, (x 1).1 i =
          ∑ j : Fin n with j ≠ i, if h : j ≠ i then N ⟨(j, i), h⟩ else 0) := Iff.rfl

/-- The real frame digraph $\mathbf{S}_{\mathbb{R}}(d, n)$ whose vertices are $n \times d$ real
frames, with an edge $(M, M')$ if and only if there exists an $(n^2 - n) \times d$ off-diagonal
real frame $N$ such that $M_i = \sum_{j \neq i} N_{(i, j)}$ and
$M'_i = \sum_{j \neq i} N_{(j, i)}$ for all $i \in [n]$. -/
@[expose] def sMinionReal (d n : ℕ) : RelStructure binarySig where
  Carrier := {M : Fin n → EuclideanSpace ℝ (Fin d) // IsRealFrame d n M}
  rel _ := {x : Fin 2 → {M : Fin n → EuclideanSpace ℝ (Fin d) // IsRealFrame d n M} |
    ∃ N : OffDiag n → EuclideanSpace ℝ (Fin d), IsOffDiagRealFrame d n N ∧
      (∀ i : Fin n, (x 0).1 i =
        ∑ j : Fin n with j ≠ i, if h : i ≠ j then N ⟨(i, j), h⟩ else 0) ∧
      (∀ i : Fin n, (x 1).1 i =
        ∑ j : Fin n with j ≠ i, if h : j ≠ i then N ⟨(j, i), h⟩ else 0)}

@[simp]
lemma sMinionReal_carrier (d n : ℕ) :
    (sMinionReal d n).Carrier =
      {M : Fin n → EuclideanSpace ℝ (Fin d) // IsRealFrame d n M} := rfl

@[simp, grind =]
lemma mem_sMinionReal_rel_iff (d n : ℕ) (u : binarySig.Symbol)
    (x : Fin 2 → (sMinionReal d n).Carrier) :
    x ∈ (sMinionReal d n).rel u ↔
      ∃ N : OffDiag n → EuclideanSpace ℝ (Fin d), IsOffDiagRealFrame d n N ∧
        (∀ i : Fin n, (x 0).1 i =
          ∑ j : Fin n with j ≠ i, if h : i ≠ j then N ⟨(i, j), h⟩ else 0) ∧
        (∀ i : Fin n, (x 1).1 i =
          ∑ j : Fin n with j ≠ i, if h : j ≠ i then N ⟨(j, i), h⟩ else 0) := Iff.rfl

section QHvsSminion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Given an orthonormal basis $b : \mathrm{OrthonormalBasis}\,(\mathrm{Fin}\,d)\,\mathbb{C}\,H$
and a unit vector $v_0 \in H$ ($\|v_0\| = 1$), evaluating a PVM
$\mathcal{E} \in \mathrm{PVM}_{\mathbb{H}}([n])$ on $v_0$ and expressing the resulting vectors in
coordinates with respect to $b$ produces an $n \times d$ complex frame. -/
theorem isComplexFrame_of_pvm {d n : ℕ} (b : OrthonormalBasis (Fin d) ℂ H)
    {v₀ : H} (hv₀ : ‖v₀‖ = 1) (P : PVM H (Fin n)) :
    IsComplexFrame d n (fun i => b.repr (P.E i v₀)) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · rw [b.repr.inner_map_map]
    exact (isStarProjection_mul_eq_zero_iff_inner_eq_zero
      (P.isStarProjection i) (P.isStarProjection j)).mp (P.mul_eq_zero hij) v₀
  · simp_rw [b.repr.norm_map]
    rw [P.sum_norm_sq_eq v₀, hv₀, one_pow]

/-- Explicit homomorphism $\mathbf{K}_n^{\mathbb{H}} \to \mathbf{S}_{\mathbb{C}}(d, n)$ for any
finite-dimensional complex Hilbert space $H$ of dimension
$d = \mathrm{finrank}_{\mathbb{C}}\,H \ge 1$. -/
def hom_quantumCompleteGraph_to_sMinionComplex [Nontrivial H] {d : ℕ}
    (hd : Module.finrank ℂ H = d) (n : ℕ) :
    Hom (quantumStructure H (completeGraph n)) (sMinionComplex d n) := by
  let b : OrthonormalBasis (Fin d) ℂ H :=
    (stdOrthonormalBasis ℂ H).reindex (finCongr hd)
  have hd_pos : 0 < d := hd ▸ Module.finrank_pos
  let v₀ : H := b ⟨0, hd_pos⟩
  have hv₀ : ‖v₀‖ = 1 := b.orthonormal.1 ⟨0, hd_pos⟩
  refine
    { toFun := fun P => ⟨fun i => b.repr (P.E i v₀), isComplexFrame_of_pvm b hv₀ P⟩
      map_rel' := fun u E_tuple hE => ?_ }
  cases u
  rcases hE with ⟨F, hsupp, hmarg⟩
  let e : (Fin 2 → Fin n) ≃ Fin n × Fin n := finTwoArrowEquiv (Fin n)
  let N : OffDiag n → EuclideanSpace ℂ (Fin d) :=
    fun p => b.repr (F.E (e.symm p.1) v₀)
  have hF_diag : ∀ i : Fin n, F.E (e.symm (i, i)) = 0 := fun i =>
    hsupp (e.symm (i, i)) (fun h : (e.symm (i, i)) (0 : Fin 2) ≠ (e.symm (i, i)) (1 : Fin 2) =>
      h rfl)
  refine ⟨N, ⟨fun p q hpq => ?_, ?_⟩, fun i => ?_, fun i => ?_⟩
  · dsimp [N]
    rw [b.repr.inner_map_map]
    have hne : e.symm p.1 ≠ e.symm q.1 :=
      e.symm.injective.ne (Subtype.coe_ne_coe.mpr hpq)
    exact (isStarProjection_mul_eq_zero_iff_inner_eq_zero
      (F.isStarProjection _) (F.isStarProjection _)).mp (F.mul_eq_zero hne) v₀
  · have hsum_F : ∑ z : Fin 2 → Fin n, ‖b.repr (F.E z v₀)‖ ^ 2 = 1 := by
      simp_rw [b.repr.norm_map]
      exact (F.sum_norm_sq_eq v₀).trans (by rw [hv₀, one_pow])
    have hsum_prod :
        ∑ p : Fin n × Fin n, ‖b.repr (F.E (e.symm p) v₀)‖ ^ 2 = 1 := by
      rw [← hsum_F]
      exact Equiv.sum_comp e.symm (fun z => ‖b.repr (F.E z v₀)‖ ^ 2)
    change (∑ p : OffDiag n, ‖b.repr (F.E (e.symm p.1) v₀)‖ ^ 2) = 1
    rw [← Finset.sum_subtype (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2)
      (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      (fun p : Fin n × Fin n => ‖b.repr (F.E (e.symm p) v₀)‖ ^ 2),
      ← hsum_prod,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n => p.1 ≠ p.2)]
    have hzero :
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬p.1 ≠ p.2),
          ‖b.repr (F.E (e.symm p) v₀)‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp_eq : p.1 = p.2 := not_ne_iff.mp (Finset.mem_filter.mp hp).2
      have hFp : F.E (e.symm p) = 0 := by
        rcases p with ⟨p₁, p₂⟩
        dsimp at hp_eq
        subst hp_eq
        exact hF_diag p₁
      simp [hFp]
    rw [hzero, add_zero]
  · change b.repr ((E_tuple (0 : Fin 2)).E i v₀) =
      ∑ j : Fin n with j ≠ i, if h : i ≠ j then N ⟨(i, j), h⟩ else 0
    rw [hmarg (0 : Fin 2) i, LinearMap.sum_apply, map_sum]
    have hbij :
        (∑ z : Fin 2 → Fin n with z (0 : Fin 2) = i, b.repr (F.E z v₀)) =
          ∑ j : Fin n, b.repr (F.E (e.symm (i, j)) v₀) := by
      refine Finset.sum_bij (fun z _ => z (1 : Fin 2)) (fun _ _ => Finset.mem_univ _)
        (fun z₁ hz₁ z₂ hz₂ h1 => ?_) (fun j _ => ⟨e.symm (i, j), ?_, ?_⟩) (fun z hz => ?_)
      · have h0 : z₁ (0 : Fin 2) = z₂ (0 : Fin 2) :=
          (Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm
        exact e.injective (Prod.ext h0 h1)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · rfl
      · have hz0 : z (0 : Fin 2) = i := (Finset.mem_filter.mp hz).2
        have heq : z = e.symm (i, z (1 : Fin 2)) := e.injective (Prod.ext hz0 rfl)
        exact congrArg (fun w => b.repr (F.E w v₀)) heq
    refine hbij.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ≠ i)]
    have hdiag0 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬j ≠ i),
          b.repr (F.E (e.symm (i, j)) v₀) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j = i := not_ne_iff.mp (Finset.mem_filter.mp hj).2
      subst hji
      simp [hF_diag j]
    rw [hdiag0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_filter.mp hj).2.symm
    exact (dite_eq_left_iff.mpr fun h => (h hij).elim).symm
  · change b.repr ((E_tuple (1 : Fin 2)).E i v₀) =
      ∑ j : Fin n with j ≠ i, if h : j ≠ i then N ⟨(j, i), h⟩ else 0
    rw [hmarg (1 : Fin 2) i, LinearMap.sum_apply, map_sum]
    have hbij :
        (∑ z : Fin 2 → Fin n with z (1 : Fin 2) = i, b.repr (F.E z v₀)) =
          ∑ j : Fin n, b.repr (F.E (e.symm (j, i)) v₀) := by
      refine Finset.sum_bij (fun z _ => z (0 : Fin 2)) (fun _ _ => Finset.mem_univ _)
        (fun z₁ hz₁ z₂ hz₂ h0 => ?_) (fun j _ => ⟨e.symm (j, i), ?_, ?_⟩) (fun z hz => ?_)
      · have h1 : z₁ (1 : Fin 2) = z₂ (1 : Fin 2) :=
          (Finset.mem_filter.mp hz₁).2.trans (Finset.mem_filter.mp hz₂).2.symm
        exact e.injective (Prod.ext h0 h1)
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · rfl
      · have hz1 : z (1 : Fin 2) = i := (Finset.mem_filter.mp hz).2
        have heq : z = e.symm (z (0 : Fin 2), i) := e.injective (Prod.ext rfl hz1)
        exact congrArg (fun w => b.repr (F.E w v₀)) heq
    refine hbij.trans ?_
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ≠ i)]
    have hdiag0 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬j ≠ i),
          b.repr (F.E (e.symm (j, i)) v₀) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hji : j = i := not_ne_iff.mp (Finset.mem_filter.mp hj).2
      subst hji
      simp [hF_diag j]
    rw [hdiag0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hji : j ≠ i := (Finset.mem_filter.mp hj).2
    exact (dite_eq_left_iff.mpr fun h => (h hji).elim).symm

end QHvsSminion

/-- Equivalence `(Fin d ⊕ Fin d) ≃ Fin (2 * d)` used to split complex coordinates into real and
imaginary parts. -/
def equivFinTwoMul (d : ℕ) : Fin d ⊕ Fin d ≃ Fin (2 * d) :=
  finSumFinEquiv.trans (finCongr (two_mul d).symm)

/-- Real-linear isometric embedding $\mathbb{C}^d \to \mathbb{R}^{2d}$ splitting each complex
vector into its real and imaginary parts along `equivFinTwoMul d`. -/
def complexToRealVec (d : ℕ) (u : EuclideanSpace ℂ (Fin d)) :
    EuclideanSpace ℝ (Fin (2 * d)) :=
  WithLp.toLp 2 fun j : Fin (2 * d) =>
    Sum.elim (fun k : Fin d => (u.ofLp k).re) (fun k : Fin d => (u.ofLp k).im)
      ((equivFinTwoMul d).symm j)

@[simp]
lemma complexToRealVec_zero (d : ℕ) :
    complexToRealVec d 0 = 0 := by
  ext j
  change Sum.elim (fun k : Fin d => ((0 : EuclideanSpace ℂ (Fin d)).ofLp k).re)
    (fun k : Fin d => ((0 : EuclideanSpace ℂ (Fin d)).ofLp k).im)
    ((equivFinTwoMul d).symm j) = 0
  rcases (equivFinTwoMul d).symm j with k | k <;> simp

lemma complexToRealVec_add (d : ℕ) (u v : EuclideanSpace ℂ (Fin d)) :
    complexToRealVec d (u + v) = complexToRealVec d u + complexToRealVec d v := by
  ext j
  change Sum.elim (fun k : Fin d => ((u + v).ofLp k).re)
      (fun k : Fin d => ((u + v).ofLp k).im) ((equivFinTwoMul d).symm j) =
    Sum.elim (fun k : Fin d => (u.ofLp k).re)
      (fun k : Fin d => (u.ofLp k).im) ((equivFinTwoMul d).symm j) +
    Sum.elim (fun k : Fin d => (v.ofLp k).re)
      (fun k : Fin d => (v.ofLp k).im) ((equivFinTwoMul d).symm j)
  rcases (equivFinTwoMul d).symm j with k | k <;> simp

lemma complexToRealVec_sum {α : Type*} (d : ℕ) (s : Finset α)
    (f : α → EuclideanSpace ℂ (Fin d)) :
    complexToRealVec d (∑ a ∈ s, f a) = ∑ a ∈ s, complexToRealVec d (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, complexToRealVec_add, ih, Finset.sum_insert ha]

/-- The real inner product of `complexToRealVec d u` and `complexToRealVec d w` equals the real
part of their complex inner product $\mathrm{Re}\,\langle u, w \rangle_{\mathbb{C}}$. -/
theorem inner_complexToRealVec (d : ℕ) (u w : EuclideanSpace ℂ (Fin d)) :
    inner ℝ (complexToRealVec d u) (complexToRealVec d w) = (inner ℂ u w).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  let g : Fin d ⊕ Fin d → ℝ := fun s =>
    Sum.elim (fun k : Fin d => (w.ofLp k).re) (fun k : Fin d => (w.ofLp k).im) s *
      (starRingEnd ℝ)
        (Sum.elim (fun k : Fin d => (u.ofLp k).re) (fun k : Fin d => (u.ofLp k).im) s)
  change (∑ j : Fin (2 * d), g ((equivFinTwoMul d).symm j)) = _
  rw [Equiv.sum_comp (equivFinTwoMul d).symm g, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp [g]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [starRingEnd_apply, star_trivial, starRingEnd_apply, star_trivial]
  ring

/-- `complexToRealVec d` preserves Euclidean norms: $\|\Phi(u)\| = \|u\|$. -/
theorem norm_sq_complexToRealVec (d : ℕ) (u : EuclideanSpace ℂ (Fin d)) :
    ‖complexToRealVec d u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_complexToRealVec]
  exact inner_self_eq_norm_sq (𝕜 := ℂ) u

/-- Applying `complexToRealVec d` row-wise sends any $n \times d$ complex frame to an
$n \times 2d$ real frame. -/
theorem IsComplexFrame.toReal {d n : ℕ} {M : Fin n → EuclideanSpace ℂ (Fin d)}
    (hM : IsComplexFrame d n M) :
    IsRealFrame (2 * d) n (fun i => complexToRealVec d (M i)) := by
  refine ⟨fun i j hij => ?_, ?_⟩
  · rw [inner_complexToRealVec, hM.1 i j hij, Complex.zero_re]
  · simp_rw [norm_sq_complexToRealVec]
    exact hM.2

/-- Applying `complexToRealVec d` row-wise sends any $(n^2 - n) \times d$ off-diagonal complex
frame to an $(n^2 - n) \times 2d$ off-diagonal real frame. -/
theorem IsOffDiagComplexFrame.toReal {d n : ℕ} {N : OffDiag n → EuclideanSpace ℂ (Fin d)}
    (hN : IsOffDiagComplexFrame d n N) :
    IsOffDiagRealFrame (2 * d) n (fun p => complexToRealVec d (N p)) := by
  refine ⟨fun p q hpq => ?_, ?_⟩
  · rw [inner_complexToRealVec, hN.1 p q hpq, Complex.zero_re]
  · simp_rw [norm_sq_complexToRealVec]
    exact hN.2

/-- Explicit homomorphism $\mathbf{S}_{\mathbb{C}}(d, n) \to \mathbf{S}_{\mathbb{R}}(2d, n)$
splitting each complex row into its real and imaginary parts. -/
def hom_sMinionComplex_to_sMinionReal (d n : ℕ) :
    Hom (sMinionComplex d n) (sMinionReal (2 * d) n) where
  toFun M := ⟨fun i => complexToRealVec d (M.1 i), M.2.toReal⟩
  map_rel' _ x hx := by
    rcases hx with ⟨N, hN, hx0, hx1⟩
    refine ⟨fun p => complexToRealVec d (N p), hN.toReal, fun i => ?_, fun i => ?_⟩
    · refine (congrArg (complexToRealVec d) (hx0 i)).trans ?_
      rw [complexToRealVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    · refine (congrArg (complexToRealVec d) (hx1 i)).trans ?_
      rw [complexToRealVec_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp

/-- For any finite-dimensional complex Hilbert space $H$ of dimension
$d = \mathrm{finrank}_{\mathbb{C}}\,H \ge 1$ and any $n \in \mathbb{N}$,
$\mathbf{K}_n^{\mathbb{H}} \to \mathbf{S}_{\mathbb{C}}(d, n) \to
\mathbf{S}_{\mathbb{R}}(2d, n)$. -/
theorem lem_QH_vs_Sminion (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H] {d : ℕ} (hd : Module.finrank ℂ H = d) (n : ℕ) :
    Homomorphic (quantumStructure H (completeGraph n)) (sMinionComplex d n) ∧
      Homomorphic (sMinionComplex d n) (sMinionReal (2 * d) n) :=
  ⟨⟨hom_quantumCompleteGraph_to_sMinionComplex hd n⟩, ⟨hom_sMinionComplex_to_sMinionReal d n⟩⟩

/-! ## Section 2: Proposition 19 ($\mathbf{K}_n^{\mathbb{H}} \to \mathbf{K}_m$) via Sphere
    Colouring -/

/-- Every real frame $M \in \mathbf{S}_{\mathbb{R}}(D, n)$ has at least one nonzero row. -/
theorem IsRealFrame.exists_row_ne_zero {D n : ℕ} {M : Fin n → EuclideanSpace ℝ (Fin D)}
    (hM : IsRealFrame D n M) :
    ∃ i : Fin n, M i ≠ 0 := by
  by_contra hall
  push Not at hall
  have h0 : ∑ i : Fin n, ‖M i‖ ^ 2 = 0 := Finset.sum_eq_zero fun i _ => by simp [hall i]
  exact one_ne_zero (hM.2.symm.trans h0)

/-- Given a valid unit-distance colouring $c : \mathbb{R}^D \to [C]$ of the sphere
$S(1/\sqrt{2}, D)$, assigning to each real frame $M \in \mathbf{S}_{\mathbb{R}}(D, n)$ a chosen
nonzero row index $i \in [n]$ together with the sphere colour
$c\bigl(M_i / (\sqrt{2}\,\|M_i\|)\bigr) \in [C]$ defines a homomorphism
$\mathbf{S}_{\mathbb{R}}(D, n) \to \mathbf{K}_{n C}$. -/
def hom_sMinionReal_to_completeGraph {D n C : ℕ} {c : EuclideanSpace ℝ (Fin D) → Fin C}
    (hc : IsSphereUnitDistColoring (1 / Real.sqrt 2) D C c) :
    Hom (sMinionReal D n) (completeGraph (n * C)) := by
  let idx (M : {M : Fin n → EuclideanSpace ℝ (Fin D) // IsRealFrame D n M}) : Fin n :=
    M.2.exists_row_ne_zero.choose
  have hidx_ne (M : {M : Fin n → EuclideanSpace ℝ (Fin D) // IsRealFrame D n M}) :
      M.1 (idx M) ≠ 0 :=
    M.2.exists_row_ne_zero.choose_spec
  let normRow (M : {M : Fin n → EuclideanSpace ℝ (Fin D) // IsRealFrame D n M}) :
      EuclideanSpace ℝ (Fin D) :=
    (1 / (Real.sqrt 2 * ‖M.1 (idx M)‖)) • M.1 (idx M)
  have hnormRow_mem (M : {M : Fin n → EuclideanSpace ℝ (Fin D) // IsRealFrame D n M}) :
      normRow M ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin D)) (1 / Real.sqrt 2) := by
    have hpos : 0 < ‖M.1 (idx M)‖ := norm_pos_iff.mpr (hidx_ne M)
    have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (by positivity)]
    field_simp [hpos.ne', hsqrt2.ne']
  refine
    { toFun := fun M => finProdFinEquiv (idx M, c (normRow M))
      map_rel' := fun _ x hx hEq => ?_ }
  have hpair := finProdFinEquiv.injective hEq
  have hidx_eq : idx (x 0) = idx (x 1) := congrArg Prod.fst hpair
  have hc_eq : c (normRow (x 0)) = c (normRow (x 1)) := congrArg Prod.snd hpair
  rcases hx with ⟨N, hN, hx0, hx1⟩
  let i := idx (x 0)
  have horth_row : inner ℝ ((x 0).1 i) ((x 1).1 i) = 0 := by
    refine (congr_arg₂ (inner ℝ) (hx0 i) (hx1 i)).trans ?_
    rw [sum_inner]
    refine Finset.sum_eq_zero fun j₁ hj₁ => ?_
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j₂ hj₂ => ?_
    have hj₁_ne : i ≠ j₁ := (Finset.mem_filter.mp hj₁).2.symm
    have hj₂_ne : j₂ ≠ i := (Finset.mem_filter.mp hj₂).2
    have h1 : (if h : i ≠ j₁ then N ⟨(i, j₁), h⟩ else 0) = N ⟨(i, j₁), hj₁_ne⟩ := by
      simp [hj₁_ne]
    have h2 : (if h : j₂ ≠ i then N ⟨(j₂, i), h⟩ else 0) = N ⟨(j₂, i), hj₂_ne⟩ := by
      simp [hj₂_ne]
    rw [h1, h2]
    refine hN.1 ⟨(i, j₁), hj₁_ne⟩ ⟨(j₂, i), hj₂_ne⟩ fun hpq => ?_
    exact hj₂_ne (congrArg Prod.fst (congrArg Subtype.val hpq)).symm
  have horth_norm : inner ℝ (normRow (x 0)) (normRow (x 1)) = 0 := by
    dsimp [normRow]
    rw [← hidx_eq, real_inner_smul_left, real_inner_smul_right]
    change (1 / (Real.sqrt 2 * ‖(x 0).1 i‖)) *
      ((1 / (Real.sqrt 2 * ‖(x 1).1 i‖)) * inner ℝ ((x 0).1 i) ((x 1).1 i)) = 0
    rw [horth_row, mul_zero, mul_zero]
  exact hc.ne_of_orthogonal_inv_sqrt_two (hnormRow_mem (x 0)) (hnormRow_mem (x 1))
    horth_norm hc_eq

/-- Exact finite-dimension bound for Proposition 19: for any finite-dimensional complex Hilbert
space $H$ of dimension $d = \mathrm{finrank}_{\mathbb{C}}\,H \ge 1$ and any $n \in \mathbb{N}$,
$\mathbf{K}_n^{\mathbb{H}} \to \mathbf{K}_{n \cdot \mathrm{rogersColorCount}(1/\sqrt{2}, 2d)}$. -/
theorem prop_QKn_to_Km_exact (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H] {d : ℕ} (hd : Module.finrank ℂ H = d) (n : ℕ) :
    Homomorphic (quantumStructure H (completeGraph n))
      (completeGraph (n * rogersColorCount (1 / Real.sqrt 2) (2 * d))) := by
  have hρ : 0 < (1 / Real.sqrt 2 : ℝ) := div_pos one_pos (Real.sqrt_pos.mpr zero_lt_two)
  obtain ⟨c, hc⟩ := exists_sphereUnitDistColoring_rogersColorCount hρ (2 * d)
  exact ⟨(hom_sMinionReal_to_completeGraph hc).comp
    ((hom_sMinionComplex_to_sMinionReal d n).comp
      (hom_quantumCompleteGraph_to_sMinionComplex hd n))⟩

/-- Asymptotic bound on the sphere-colouring factor in dimension $2d$ at radius $1/\sqrt{2}$: for
every $\varepsilon > 0$, for all sufficiently large $d \in \mathbb{N}$,
$\mathrm{rogersColorCount}(1/\sqrt{2}, 2d) \le (2 + \varepsilon)^{d - 1}$. -/
theorem eventually_rogersColorCount_two_mul_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop,
      (rogersColorCount (1 / Real.sqrt 2) (2 * d) : ℝ) ≤ (2 + ε) ^ (d - 1) := by
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    have hsq : (Real.sqrt 2) ^ 2 < (2 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt zero_le_two]
      norm_num
    exact (sq_lt_sq₀ (Real.sqrt_nonneg 2) zero_le_two).mp hsq
  have hρ_gt : (1 / 2 : ℝ) < 1 / Real.sqrt 2 :=
    one_div_lt_one_div_of_lt (Real.sqrt_pos.mpr zero_lt_two) hsqrt2_lt
  let r₂ : ℝ := Real.sqrt (2 + ε / 2)
  have hr₂_sq : r₂ ^ 2 = 2 + ε / 2 := Real.sq_sqrt (by linarith)
  have h2ρ_eq : 2 * (1 / Real.sqrt 2 : ℝ) = Real.sqrt 2 := by
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    calc
      2 * (1 / Real.sqrt 2) = (Real.sqrt 2) ^ 2 / Real.sqrt 2 := by
        rw [Real.sq_sqrt zero_le_two, mul_one_div]
      _ = Real.sqrt 2 := by rw [sq, mul_div_cancel_right₀ _ hne]
  have hr₂_gt : 2 * (1 / Real.sqrt 2 : ℝ) < r₂ := by
    rw [h2ρ_eq]
    exact Real.sqrt_lt_sqrt zero_le_two (by linarith)
  let δ : ℝ := r₂ - 2 * (1 / Real.sqrt 2 : ℝ)
  have hδ : 0 < δ := sub_pos.mpr hr₂_gt
  obtain ⟨D₀, hD₀⟩ := Filter.eventually_atTop.mp (eventually_rogersColorCount_le hρ_gt hδ)
  let q : ℝ := (2 + ε) / (2 + ε / 2)
  have hq_gt1 : 1 < q := (one_lt_div (by linarith)).mpr (by linarith)
  have hlog_q_pos : 0 < Real.log q := Real.log_pos hq_gt1
  let D₁ : ℕ := ⌈r₂ / Real.log q⌉₊ + 2
  rw [Filter.eventually_atTop]
  refine ⟨max D₀ D₁, fun d hd => ?_⟩
  have hd₀ : D₀ ≤ 2 * d := le_trans (le_max_left D₀ D₁) (by omega)
  have hd₁ : D₁ ≤ d := le_trans (le_max_right D₀ D₁) hd
  have hd_ge2 : 2 ≤ d := le_trans (by dsimp [D₁]; omega) hd₁
  have hstep1 : (rogersColorCount (1 / Real.sqrt 2) (2 * d) : ℝ) ≤ r₂ ^ (2 * d - 1) := by
    have h := hD₀ (2 * d) hd₀
    have heq : 2 * (1 / Real.sqrt 2 : ℝ) + δ = r₂ := by dsimp [δ]; ring
    rwa [heq] at h
  have hpow_eq : r₂ ^ (2 * d - 1) = r₂ * (2 + ε / 2) ^ (d - 1) := by
    have hidx : 2 * d - 1 = 1 + 2 * (d - 1) := by omega
    rw [hidx, pow_add, pow_one, pow_mul, hr₂_sq]
  have hr₂_le_q : r₂ ≤ q ^ (d - 1) := by
    have hm : r₂ / Real.log q ≤ ((d - 1 : ℕ) : ℝ) := by
      have h1 : (D₁ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd₁
      have h2 : r₂ / Real.log q + 2 ≤ (D₁ : ℝ) := by
        dsimp [D₁]
        push_cast
        linarith [Nat.le_ceil (r₂ / Real.log q)]
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      linarith
    have hmul : r₂ ≤ ((d - 1 : ℕ) : ℝ) * Real.log q := (div_le_iff₀ hlog_q_pos).mp hm
    calc
      r₂ ≤ ((d - 1 : ℕ) : ℝ) * Real.log q + 1 := by linarith
      _ ≤ Real.exp (((d - 1 : ℕ) : ℝ) * Real.log q) := Real.add_one_le_exp _
      _ = q ^ (d - 1) := by
        rw [Real.exp_nat_mul, Real.exp_log (lt_trans zero_lt_one hq_gt1)]
  calc
    (rogersColorCount (1 / Real.sqrt 2) (2 * d) : ℝ) ≤ r₂ ^ (2 * d - 1) := hstep1
    _ = r₂ * (2 + ε / 2) ^ (d - 1) := hpow_eq
    _ ≤ q ^ (d - 1) * (2 + ε / 2) ^ (d - 1) :=
      mul_le_mul_of_nonneg_right hr₂_le_q (by positivity)
    _ = (q * (2 + ε / 2)) ^ (d - 1) := (mul_pow q (2 + ε / 2) (d - 1)).symm
    _ = (2 + ε) ^ (d - 1) := by
      dsimp [q]
      rw [div_mul_cancel₀ _ (by linarith)]

/-- Proposition 19 (`prop_QKn_to_Km`): there exists a sequence $\alpha : \mathbb{N} \to \mathbb{N}$
with $\alpha_d \le (2 + \varepsilon)^{d - 1}$ eventually for every $\varepsilon > 0$ such that for
every Hilbert-space dimension $d$, every $n \in \mathbb{N}$, and every $d$-dimensional complex
Hilbert space $H$, $\mathbf{K}_n^H \to \mathbf{K}_{n \cdot \alpha_d}$. -/
theorem prop_QKn_to_Km :
    ∃ α : ℕ → ℕ,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in Filter.atTop, (α d : ℝ) ≤ (2 + ε) ^ (d - 1)) ∧
      ∀ (d n : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [FiniteDimensional ℂ H] [Nontrivial H], Module.finrank ℂ H = d →
        Homomorphic (quantumStructure H (completeGraph n)) (completeGraph (n * α d)) :=
  ⟨fun d => rogersColorCount (1 / Real.sqrt 2) (2 * d),
    fun _ hε => eventually_rogersColorCount_two_mul_le hε,
    fun _ n H _ _ _ _ hfin => prop_QKn_to_Km_exact H hfin n⟩

/-! ## Section 3: Theorem 17 (`thm_main_digraphs`) — Quantum vs. Classical Simulation for
    Digraphs -/

/-- A digraph $\mathbf{Y}$ (`RelStructure binarySig`) is loopless if no constant $2$-tuple
$(y, y)$ belongs to its binary relation. -/
@[expose] def IsLooplessDigraph (Y : RelStructure binarySig) : Prop :=
  ∀ (u : binarySig.Symbol) (y : Y.Carrier), (fun _ => y) ∉ Y.rel u

lemma isLooplessDigraph_def (Y : RelStructure binarySig) :
    IsLooplessDigraph Y = ∀ (u : binarySig.Symbol) (y : Y.Carrier), (fun _ => y) ∉ Y.rel u := rfl

@[simp, grind =]
lemma isLooplessDigraph_iff (Y : RelStructure binarySig) :
    IsLooplessDigraph Y ↔ ∀ (u : binarySig.Symbol) (y : Y.Carrier), (fun _ => y) ∉ Y.rel u :=
  Iff.rfl

/-- For any edge $e \in R^{\mathbf{Y}}$ of a loopless digraph $\mathbf{Y}$, its endpoints are
distinct: $e_0 \neq e_1$. -/
lemma IsLooplessDigraph.ne_of_mem_rel {Y : RelStructure binarySig} (hY : IsLooplessDigraph Y)
    {u : binarySig.Symbol} {e : Fin 2 → Y.Carrier} (he : e ∈ Y.rel u) :
    e 0 ≠ e 1 := by
  intro hEq
  have hconst : e = fun _ => e 0 := funext fun i => by fin_cases i <;> simp [hEq]
  exact hY u (e 0) (hconst ▸ he)

/-- If a digraph $\mathbf{Y}$ is not loopless (i.e., contains a loop), then every digraph
$\mathbf{X}$ maps homomorphically to $\mathbf{Y}$. -/
theorem homomorphic_of_not_isLooplessDigraph (X : RelStructure binarySig)
    {Y : RelStructure binarySig} (hY : ¬IsLooplessDigraph Y) :
    Homomorphic X Y := by
  rw [isLooplessDigraph_iff] at hY
  push Not at hY
  rcases hY with ⟨u₀, y₀, hy₀⟩
  exact ⟨⟨fun _ => y₀, fun u _ _ => by cases u; cases u₀; exact hy₀⟩⟩

/-- If a digraph $\mathbf{Y}$ contains a loop, then for every $k \ge 1$ every digraph
$\mathbf{X}$ maps homomorphically to $\mathbf{Y}^{\to k}$. -/
theorem homomorphic_alicePower_of_hasLoop (k : ℕ) [NeZero k] (X : RelStructure binarySig)
    {Y : RelStructure binarySig} (hY : ¬IsLooplessDigraph Y) :
    Homomorphic X (alicePower k Y) :=
  (homomorphic_of_not_isLooplessDigraph X hY).trans (homomorphic_to_alicePower k Y)

/-- If a digraph $\mathbf{Y}$ contains a loop, then for every $k \ge 1$ every digraph
$\mathbf{X}$ maps homomorphically to $\mathbf{Y}^{\leftarrow k}$. -/
theorem homomorphic_bobPower_of_hasLoop (k : ℕ) [NeZero k] (X : RelStructure binarySig)
    {Y : RelStructure binarySig} (hY : ¬IsLooplessDigraph Y) :
    Homomorphic X (bobPower k Y) :=
  (homomorphic_of_not_isLooplessDigraph X hY).trans (homomorphic_to_bobPower k Y)

/-- Canonical inclusion homomorphism $\mathbf{K}_m \to \mathbf{K}_n$ for $m \le n$. -/
def completeGraph_castLE_hom {m n : ℕ} (h : m ≤ n) :
    Hom (completeGraph m) (completeGraph n) where
  toFun := Fin.castLE h
  map_rel' _ _ hx hEq := hx ((Fin.castLE_injective h) hEq)

theorem completeGraph_mono {m n : ℕ} (h : m ≤ n) :
    Homomorphic (completeGraph m) (completeGraph n) :=
  ⟨completeGraph_castLE_hom h⟩

/-- Every finite loopless digraph $\mathbf{Y}$ admits a homomorphism to
$\mathbf{K}_{\max 2 |Y|}$. -/
theorem homomorphic_completeGraph_of_isLooplessDigraph {Y : RelStructure binarySig}
    [Fintype Y.Carrier] (hY : IsLooplessDigraph Y) :
    Homomorphic Y (completeGraph (max 2 (Fintype.card Y.Carrier))) := by
  let e : Y.Carrier ≃ Fin (Fintype.card Y.Carrier) := Fintype.equivFin Y.Carrier
  have hhom : Homomorphic Y (completeGraph (Fintype.card Y.Carrier)) :=
    ⟨⟨e, fun u x hx => e.injective.ne (hY.ne_of_mem_rel hx)⟩⟩
  exact hhom.trans (completeGraph_mono (le_max_right 2 (Fintype.card Y.Carrier)))

/-- The digraph chromatic number $\chi(\mathbf{Y})$ of a digraph $\mathbf{Y}$, defined as in
Section 4.1 as the minimum integer $n \ge 2$ such that $\mathbf{Y} \to \mathbf{K}_n$. -/
@[expose] def digraphChromaticNumber (Y : RelStructure binarySig) : ℕ :=
  sInf {n : ℕ | 2 ≤ n ∧ Homomorphic Y (completeGraph n)}

lemma digraphChromaticNumber_def (Y : RelStructure binarySig) :
    digraphChromaticNumber Y = sInf {n : ℕ | 2 ≤ n ∧ Homomorphic Y (completeGraph n)} := rfl

/-- For any finite loopless digraph $\mathbf{Y}$, $\chi(\mathbf{Y}) \ge 2$ and
$\mathbf{Y} \to \mathbf{K}_{\chi(\mathbf{Y})}$. -/
theorem digraphChromaticNumber_spec {Y : RelStructure binarySig} [Finite Y.Carrier]
    (hY : IsLooplessDigraph Y) :
    2 ≤ digraphChromaticNumber Y ∧
      Homomorphic Y (completeGraph (digraphChromaticNumber Y)) := by
  cases nonempty_fintype Y.Carrier
  have hne : {n : ℕ | 2 ≤ n ∧ Homomorphic Y (completeGraph n)}.Nonempty :=
    ⟨max 2 (Fintype.card Y.Carrier),
      ⟨le_max_left 2 _, homomorphic_completeGraph_of_isLooplessDigraph hY⟩⟩
  exact Nat.sInf_mem hne

/-- If a digraph $\mathbf{Y}$ has empty relation $R^{\mathbf{Y}} = \emptyset$ and $H$ is a
nontrivial finite-dimensional complex Hilbert space, then $\mathbf{Y}^{\mathbb{H}}$ also has empty
relation and maps homomorphically to $\mathbf{Y}$. -/
theorem homomorphic_quantumStructure_of_rel_empty (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H]
    (Y : RelStructure binarySig) [Fintype Y.Carrier] [DecidableEq Y.Carrier]
    (hemp : Y.rel () = ∅) :
    Homomorphic (quantumStructure H Y) Y := by
  refine ⟨⟨fun P => P.exists_ne_zero.choose, fun u E_tuple hE => ?_⟩⟩
  cases u
  rcases hE with ⟨F, hsupp, _⟩
  obtain ⟨z, hz⟩ := F.exists_ne_zero
  exact (hz (hsupp z (by simp [hemp]))).elim

/-! ### Part (i) of Theorem 17: Balanced Binary Tuple (Sperner) Clique Embedding into
    $\mathbf{Y}^{\to k}$ -/

/-- The finite set of balanced bitstrings $b : \mathrm{Fin}\,k \to \mathrm{Fin}\,2$ containing
exactly $\lfloor k / 2 \rfloor$ zeros. -/
def balancedBitstrings (k : ℕ) : Finset (Fin k → Fin 2) :=
  Finset.univ.filter fun b : Fin k → Fin 2 =>
    (Finset.univ.filter fun j : Fin k => b j = 0).card = k / 2

private lemma fin_two_eq_of_eq_zero_iff {a b : Fin 2} (h : a = 0 ↔ b = 0) : a = b := by
  fin_cases a <;> fin_cases b <;> simp_all

private lemma fin_two_eq_one_of_ne_zero {a : Fin 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact (h rfl).elim
  · rfl

/-- The number of balanced bitstrings of length $k$ equals the central binomial coefficient
$\binom{k}{\lfloor k / 2 \rfloor}$. -/
theorem card_balancedBitstrings (k : ℕ) :
    (balancedBitstrings k).card = Nat.choose k (k / 2) := by
  have hcard :
      (balancedBitstrings k).card =
        (Finset.powersetCard (k / 2) (Finset.univ : Finset (Fin k))).card := by
    refine Finset.card_bij
      (fun (b : Fin k → Fin 2) _ => Finset.univ.filter fun j : Fin k => b j = 0)
      (fun b hb => Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (Finset.mem_filter.mp hb).2⟩)
      (fun b₁ _ b₂ _ hEq => funext fun j => fin_two_eq_of_eq_zero_iff ?_)
      (fun A hA => ?_)
    · simpa [Finset.ext_iff] using congrFun (congrArg Membership.mem hEq) j
    · have hfilter :
          (Finset.univ.filter fun j : Fin k => (if j ∈ A then (0 : Fin 2) else 1) = 0) = A := by
        ext j
        by_cases hj : j ∈ A <;> simp [hj]
      refine ⟨fun j => if j ∈ A then 0 else 1, ?_, hfilter⟩
      rw [balancedBitstrings, Finset.mem_filter, hfilter]
      exact ⟨Finset.mem_univ _, (Finset.mem_powersetCard.mp hA).2⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_fin]

/-- Sperner property of balanced bitstrings: for any two distinct bitstrings
$b_1 \neq b_2$ in `balancedBitstrings k`, there exists a coordinate $j \in [k]$ such that
$b_1(j) = 0$ and $b_2(j) = 1$. -/
theorem exists_zero_one_of_mem_balancedBitstrings {k : ℕ} {b₁ b₂ : Fin k → Fin 2}
    (hb₁ : b₁ ∈ balancedBitstrings k) (hb₂ : b₂ ∈ balancedBitstrings k) (hne : b₁ ≠ b₂) :
    ∃ j : Fin k, b₁ j = 0 ∧ b₂ j = 1 := by
  let Z₁ := Finset.univ.filter fun j : Fin k => b₁ j = 0
  let Z₂ := Finset.univ.filter fun j : Fin k => b₂ j = 0
  have hcard : Z₂.card ≤ Z₁.card := by
    dsimp [Z₁, Z₂]
    rw [(Finset.mem_filter.mp hb₁).2, (Finset.mem_filter.mp hb₂).2]
  have hnot_sub : ¬Z₁ ⊆ Z₂ := fun hsub => by
    have hEq : Z₁ = Z₂ := Finset.eq_of_subset_of_card_le hsub hcard
    apply hne
    funext j
    refine fin_two_eq_of_eq_zero_iff ?_
    simpa [Z₁, Z₂, Finset.ext_iff] using congrFun (congrArg Membership.mem hEq) j
  obtain ⟨j, hj₁, hj₂⟩ := Finset.not_subset.mp hnot_sub
  have hb₁j : b₁ j = 0 := (Finset.mem_filter.mp hj₁).2
  have hb₂j_ne : b₂ j ≠ 0 := fun h0 => hj₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h0⟩)
  exact ⟨j, hb₁j, fin_two_eq_one_of_ne_zero hb₂j_ne⟩

/-- Given a directed edge $y = (y_0, y_1) \in R^{\mathbf{Y}}$, mapping balanced bitstrings of
length $k$ to $\{y_0, y_1\}^k$ embeds $\mathbf{K}_m$ homomorphically into $\mathbf{Y}^{\to k}$ for
every $m \le \binom{k}{\lfloor k / 2 \rfloor}$. -/
def hom_completeGraph_to_alicePower_of_edge {Y : RelStructure binarySig}
    {y : Fin 2 → Y.Carrier} (hy : y ∈ Y.rel ()) {m k : ℕ}
    (hm : m ≤ Nat.choose k (k / 2)) :
    Hom (completeGraph m) (alicePower k Y) := by
  have hm' : m ≤ (balancedBitstrings k).card := by rwa [card_balancedBitstrings]
  let e : Fin (balancedBitstrings k).card ≃ balancedBitstrings k :=
    (balancedBitstrings k).equivFin.symm
  let bOf (v : Fin m) : balancedBitstrings k := e (Fin.castLE hm' v)
  refine
    { toFun := fun v j => if (bOf v).1 j = 0 then y 0 else y 1
      map_rel' := fun u x hx => ?_ }
  cases u
  have hx01 : x (0 : Fin 2) ≠ x (1 : Fin 2) := hx
  have hne_b : (bOf (x (0 : Fin 2))).1 ≠ (bOf (x (1 : Fin 2))).1 := by
    intro hEq
    exact hx01 ((Fin.castLE_injective hm') (e.injective (Subtype.ext hEq)))
  obtain ⟨j, hj0, hj1⟩ :=
    exists_zero_one_of_mem_balancedBitstrings (bOf (x (0 : Fin 2))).2
      (bOf (x (1 : Fin 2))).2 hne_b
  refine ⟨j, ?_⟩
  have heq : (fun i : Fin 2 => if (bOf (x i)).1 j = 0 then y 0 else y 1) = y := by
    funext i
    fin_cases i
    · change (if (bOf (x (0 : Fin 2))).1 j = 0 then y 0 else y 1) = y 0
      exact ite_eq_left_iff.mpr fun h => (h hj0).elim
    · change (if (bOf (x (1 : Fin 2))).1 j = 0 then y 0 else y 1) = y 1
      exact ite_eq_right_iff.mpr fun h => by rw [hj1] at h; exact absurd h (by decide)
  change (fun i : Fin 2 => if (bOf (x i)).1 j = 0 then y 0 else y 1) ∈ Y.rel ()
  rwa [heq]

/-- If $\mathbf{Y}$ contains a directed edge $y \in R^{\mathbf{Y}}$, then
$\mathbf{K}_m \to \mathbf{Y}^{\to k}$ for every $m \le \binom{k}{\lfloor k / 2 \rfloor}$. -/
theorem homomorphic_completeGraph_alicePower_of_le_centralBinom {Y : RelStructure binarySig}
    {y : Fin 2 → Y.Carrier} (hy : y ∈ Y.rel ()) {m k : ℕ}
    (hm : m ≤ Nat.choose k (k / 2)) :
    Homomorphic (completeGraph m) (alicePower k Y) :=
  ⟨hom_completeGraph_to_alicePower_of_edge hy hm⟩

/-- The central binomial coefficient $\binom{k}{\lfloor k / 2 \rfloor}$ satisfies
$2^k \le (k + 1) \binom{k}{\lfloor k / 2 \rfloor}$ for every $k \in \mathbb{N}$. -/
theorem two_pow_le_succ_mul_centralBinom (k : ℕ) :
    2 ^ k ≤ (k + 1) * Nat.choose k (k / 2) := by
  rw [← Nat.sum_range_choose k]
  calc
    (∑ i ∈ Finset.range (k + 1), Nat.choose k i) ≤
        ∑ _i ∈ Finset.range (k + 1), Nat.choose k (k / 2) :=
      Finset.sum_le_sum fun i _ => Nat.choose_le_middle i k
    _ = (k + 1) * Nat.choose k (k / 2) := by simp

/-- Explicit message length $k(m) = \lceil \log_2 m \rceil + 2 \lceil \log_2 (\lceil \log_2 m
\rceil + 2) \rceil + 2$ ensuring $m \le \binom{k(m)}{\lfloor k(m) / 2 \rfloor}$. -/
@[expose] def aliceDigraphMessages (m : ℕ) : ℕ :=
  Nat.clog 2 m + 2 * Nat.clog 2 (Nat.clog 2 m + 2) + 2

lemma aliceDigraphMessages_def (m : ℕ) :
    aliceDigraphMessages m = Nat.clog 2 m + 2 * Nat.clog 2 (Nat.clog 2 m + 2) + 2 := rfl

instance instNeZeroAliceDigraphMessages (m : ℕ) : NeZero (aliceDigraphMessages m) :=
  ⟨by rw [aliceDigraphMessages_def]; omega⟩

/-- For every $m \in \mathbb{N}$,
$m \le \binom{\mathrm{aliceDigraphMessages}(m)}{\lfloor
\mathrm{aliceDigraphMessages}(m) / 2 \rfloor}$. -/
theorem le_centralBinom_aliceDigraphMessages (m : ℕ) :
    m ≤ Nat.choose (aliceDigraphMessages m) (aliceDigraphMessages m / 2) := by
  let r := Nat.clog 2 m
  let s := Nat.clog 2 (r + 2)
  let k := aliceDigraphMessages m
  have hk_def : k = r + (2 * s + 2) := by dsimp [k, aliceDigraphMessages, r, s]; omega
  have hs_pos : 1 ≤ s := by
    have : 1 < r + 2 := by omega
    exact Nat.clog_pos one_lt_two this
  have hm_le : m ≤ 2 ^ r := Nat.le_pow_clog one_lt_two m
  have hr2_le : r + 2 ≤ 2 ^ s := Nat.le_pow_clog one_lt_two (r + 2)
  have hs_le : s ≤ 2 ^ s := (Nat.lt_pow_self one_lt_two).le
  have h1_le : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hk1_le : k + 1 ≤ 2 ^ (2 * s + 2) := by
    have hsum : k + 1 ≤ 4 * 2 ^ s := by
      have : k + 1 = (r + 2) + 2 * s + 1 := by omega
      linarith
    have h4 : 4 * 2 ^ s = 2 ^ (s + 2) := by
      change 2 ^ 2 * 2 ^ s = 2 ^ (s + 2)
      rw [← pow_add, add_comm]
    rw [h4] at hsum
    exact hsum.trans (Nat.pow_le_pow_right zero_lt_two (by omega))
  have hprod : m * (k + 1) ≤ 2 ^ k := by
    calc
      m * (k + 1) ≤ 2 ^ r * 2 ^ (2 * s + 2) := Nat.mul_le_mul hm_le hk1_le
      _ = 2 ^ k := by rw [← pow_add, hk_def]
  have hcentral := two_pow_le_succ_mul_centralBinom k
  have hle : (k + 1) * m ≤ (k + 1) * Nat.choose k (k / 2) := by
    rw [mul_comm]
    exact hprod.trans hcentral
  exact Nat.le_of_mul_le_mul_left hle (by omega)

/-- Exact finite-dimension version of Theorem 17(i): for any finite digraph $\mathbf{Y}$ and any
finite-dimensional complex Hilbert space $H$ of dimension
$d = \mathrm{finrank}_{\mathbb{C}}\,H \ge 1$, setting
$m = \chi(\mathbf{Y}) \cdot \mathrm{rogersColorCount}(1/\sqrt{2}, 2d)$ and
$k = \mathrm{aliceDigraphMessages}(m)$, we have
$\mathbf{Y}^{\mathbb{H}} \to \mathbf{Y}^{\to k}$ and
$\mathrm{CSP}^{\mathbb{H}}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\to k}(\mathbf{Y})$. -/
theorem thm_main_digraphs_alice_exact (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H] {d : ℕ} (hd : Module.finrank ℂ H = d)
    (Y : RelStructure binarySig) [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    let m := digraphChromaticNumber Y * rogersColorCount (1 / Real.sqrt 2) (2 * d)
    let k := aliceDigraphMessages m
    Homomorphic (quantumStructure H Y) (alicePower k Y) ∧
      quantumCSP H Y ⊆ GameAB k Y := by
  intro m k
  have hhom : Homomorphic (quantumStructure H Y) (alicePower k Y) := by
    by_cases hloop : IsLooplessDigraph Y
    · by_cases hemp : Y.rel () = ∅
      · exact (homomorphic_quantumStructure_of_rel_empty H Y hemp).trans
          (homomorphic_to_alicePower k Y)
      · obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hemp
        have hY_col := (digraphChromaticNumber_spec hloop).2
        have hYH_to_KnH :
            Homomorphic (quantumStructure H Y)
              (quantumStructure H (completeGraph (digraphChromaticNumber Y))) :=
          prop_YH_monadic H hY_col
        have hKnH_to_Km :
            Homomorphic (quantumStructure H (completeGraph (digraphChromaticNumber Y)))
              (completeGraph m) :=
          prop_QKn_to_Km_exact H hd (digraphChromaticNumber Y)
        have hKm_to_alice : Homomorphic (completeGraph m) (alicePower k Y) :=
          homomorphic_completeGraph_alicePower_of_le_centralBinom hy
            (le_centralBinom_aliceDigraphMessages m)
        exact (hYH_to_KnH.trans hKnH_to_Km).trans hKm_to_alice
    · exact homomorphic_alicePower_of_hasLoop k (quantumStructure H Y) hloop
  refine ⟨hhom, ?_⟩
  rw [quantumCSP_eq_CSP_quantumStructure, thm_algebraic_characterisation_alice_to_bob]
  exact CSP_mono hhom

private lemma sq_div_two_le_exp {y : ℝ} (hy : 0 ≤ y) : (y / 2) ^ 2 ≤ Real.exp y := by
  have h1 : y / 2 ≤ Real.exp (y / 2) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (y / 2))
  calc
    (y / 2) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    _ = Real.exp y := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring

/-- Asymptotic upper bound on `aliceDigraphMessages`: for every $\varepsilon > 0$, for all
sufficiently large $d \in \mathbb{N}$ and all $n \ge 2$, the message length
$k = \mathrm{aliceDigraphMessages}\bigl(n \cdot \mathrm{rogersColorCount}(1/\sqrt{2}, 2d)\bigr)$
satisfies $k \le (1 + \varepsilon)(d + \log_2 n)$. -/
theorem eventually_aliceDigraphMessages_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop, ∀ n : ℕ, 2 ≤ n →
      (aliceDigraphMessages (n * rogersColorCount (1 / Real.sqrt 2) (2 * d)) : ℝ) ≤
        (1 + ε) * ((d : ℝ) + Real.logb 2 n) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let ε₁ : ℝ := min (ε / 4) (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁_le_half : ε₁ ≤ 1 / 2 := min_le_right _ _
  have hε₁_le_ε4 : ε₁ ≤ ε / 4 := min_le_left _ _
  have h2_pow : (2 : ℝ) < (2 : ℝ) ^ (1 + ε₁) := by
    nth_rw 1 [← Real.rpow_one 2]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  let δ : ℝ := (2 : ℝ) ^ (1 + ε₁) - 2
  have hδ_pos : 0 < δ := sub_pos.mpr h2_pow
  obtain ⟨D₀, hD₀⟩ := Filter.eventually_atTop.mp (eventually_rogersColorCount_two_mul_le hδ_pos)
  let c₁ : ℝ := ε₁ * Real.log 2 / 2
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let D₁ : ℕ := ⌈3 / c₁ ^ 2 + 5 / ε₁⌉₊ + 5
  rw [Filter.eventually_atTop]
  refine ⟨max D₀ D₁, fun d hd n hn => ?_⟩
  have hd₀ : D₀ ≤ d := le_trans (le_max_left D₀ D₁) hd
  have hd₁ : D₁ ≤ d := le_trans (le_max_right D₀ D₁) hd
  have hd_ge5 : 5 ≤ d := le_trans (by dsimp [D₁]; omega) hd₁
  let m := n * rogersColorCount (1 / Real.sqrt 2) (2 * d)
  let r := Nat.clog 2 m
  let s := Nat.clog 2 (r + 2)
  let X : ℝ := (d : ℝ) + Real.logb 2 n
  have hlogb_n_ge1 : 1 ≤ Real.logb 2 n := by
    rw [Real.logb, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log zero_lt_two (by exact_mod_cast hn)
  have hX_ge_d : (d : ℝ) ≤ X := by dsimp [X]; linarith
  have hX_ge5 : 5 ≤ X := by
    have : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge5
    linarith
  have hX_pos : 0 < X := by linarith
  have hX_ge_bound : 3 / c₁ ^ 2 + 5 / ε₁ ≤ X := by
    have h1 : (D₁ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd₁
    have h2 : 3 / c₁ ^ 2 + 5 / ε₁ ≤ (D₁ : ℝ) := by
      dsimp [D₁]
      push_cast
      linarith [Nat.le_ceil (3 / c₁ ^ 2 + 5 / ε₁)]
    linarith
  let r₀ : ℕ := ⌈(1 + ε₁) * X⌉₊
  have hr₀_ge : (1 + ε₁) * X ≤ (r₀ : ℝ) := Nat.le_ceil _
  have hr₀_le : (r₀ : ℝ) ≤ (1 + ε₁) * X + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hm_le_pow : m ≤ 2 ^ r₀ := by
    have hrogers := hD₀ d hd₀
    have heq : 2 + δ = (2 : ℝ) ^ (1 + ε₁) := by dsimp [δ]; ring
    rw [heq] at hrogers
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_eq : (n : ℝ) = (2 : ℝ) ^ (Real.logb 2 n) :=
      (Real.rpow_logb zero_lt_two one_lt_two.ne' hn_pos).symm
    have hpow_le : ((2 : ℝ) ^ (1 + ε₁)) ^ (d - 1) ≤ (2 : ℝ) ^ ((1 + ε₁) * (d : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (1 + ε₁)) (d - 1),
        ← Real.rpow_mul zero_le_two]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        linarith
      nlinarith
    have hm_real : (m : ℝ) ≤ ((2 ^ r₀ : ℕ) : ℝ) := by
      calc
        (m : ℝ) = (n : ℝ) * (rogersColorCount (1 / Real.sqrt 2) (2 * d) : ℝ) := by
          dsimp [m]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ (Real.logb 2 n) * (2 : ℝ) ^ ((1 + ε₁) * (d : ℝ)) := by
          rw [← hn_eq]
          exact mul_le_mul_of_nonneg_left (hrogers.trans hpow_le) hn_pos.le
        _ = (2 : ℝ) ^ (Real.logb 2 n + (1 + ε₁) * (d : ℝ)) :=
          (Real.rpow_add zero_lt_two _ _).symm
        _ ≤ (2 : ℝ) ^ ((1 + ε₁) * X) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          dsimp [X]
          nlinarith
        _ ≤ (2 : ℝ) ^ (r₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two hr₀_ge
        _ = ((2 ^ r₀ : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
    exact Nat.cast_le.mp hm_real
  have hr_le : r ≤ r₀ := Nat.clog_le_of_le_pow hm_le_pow
  let s₀ : ℕ := ⌈ε₁ * X⌉₊
  have hs₀_ge : ε₁ * X ≤ (s₀ : ℝ) := Nat.le_ceil _
  have hs₀_le : (s₀ : ℝ) ≤ ε₁ * X + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hr2_le_pow : r + 2 ≤ 2 ^ s₀ := by
    have hreal : ((r + 2 : ℕ) : ℝ) ≤ ((2 ^ s₀ : ℕ) : ℝ) := by
      have hr_real : (r : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr_le
      have h1 : ((r + 2 : ℕ) : ℝ) ≤ 3 * X := by
        push_cast
        nlinarith [hr_real, hr₀_le, hε₁_le_half, hX_ge5]
      have h2 : 3 * X ≤ (c₁ * X) ^ 2 := by
        have hX_c₁ : 3 / c₁ ^ 2 ≤ X := by
          have : 0 ≤ 5 / ε₁ := by positivity
          linarith
        have hmul := (div_le_iff₀ (by positivity : 0 < c₁ ^ 2)).mp hX_c₁
        nlinarith
      have h3 : (c₁ * X) ^ 2 ≤ ((s₀ : ℝ) * Real.log 2 / 2) ^ 2 := by
        have hle : c₁ * X ≤ (s₀ : ℝ) * Real.log 2 / 2 := by
          dsimp [c₁]
          have := mul_le_mul_of_nonneg_right hs₀_ge hlog2_pos.le
          linarith
        exact pow_le_pow_left₀ (by positivity) hle 2
      have h4 : ((s₀ : ℝ) * Real.log 2 / 2) ^ 2 ≤ ((2 ^ s₀ : ℕ) : ℝ) := by
        have hexp := sq_div_two_le_exp (by positivity : 0 ≤ (s₀ : ℝ) * Real.log 2)
        rw [Real.exp_nat_mul, Real.exp_log zero_lt_two] at hexp
        exact_mod_cast hexp
      exact h1.trans (h2.trans (h3.trans h4))
    exact Nat.cast_le.mp hreal
  have hs_le : s ≤ s₀ := Nat.clog_le_of_le_pow hr2_le_pow
  have hr_real : (r : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr_le
  have hs_real : (s : ℝ) ≤ (s₀ : ℝ) := by exact_mod_cast hs_le
  have h5_le : 5 ≤ ε₁ * X := by
    have hdiv : 5 / ε₁ ≤ X := by
      have : 0 ≤ 3 / c₁ ^ 2 := by positivity
      linarith
    have hmul := (div_le_iff₀ hε₁_pos).mp hdiv
    linarith
  change ((r + 2 * s + 2 : ℕ) : ℝ) ≤ (1 + ε) * X
  push_cast
  calc
    (r : ℝ) + 2 * (s : ℝ) + 2 ≤ (r₀ : ℝ) + 2 * (s₀ : ℝ) + 2 := by linarith
    _ ≤ ((1 + ε₁) * X + 1) + 2 * (ε₁ * X + 1) + 2 := by linarith
    _ = (1 + 3 * ε₁) * X + 5 := by ring
    _ ≤ (1 + 4 * ε₁) * X := by linarith
    _ ≤ (1 + ε) * X := by nlinarith [hε₁_le_ε4]

/-- Theorem 17(i): for every $\varepsilon > 0$, for all sufficiently large Hilbert-space dimensions
$d = \mathrm{finrank}_{\mathbb{C}}\,H$ and every finite digraph $\mathbf{Y}$, there exists a
message count $k \ge 1$ with $k \le (1 + \varepsilon)(d + \log_2 \chi(\mathbf{Y}))$ (when
$\mathbf{Y}$ is loopless, and $k = 1$ when $\mathbf{Y}$ has a loop) such that
$\mathrm{CSP}^{\mathbb{H}}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\to k}(\mathbf{Y})$. -/
theorem thm_main_digraphs_alice {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop,
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
        [Nontrivial H], Module.finrank ℂ H = d →
        ∀ (Y : RelStructure binarySig) [Fintype Y.Carrier] [DecidableEq Y.Carrier],
          ∃ k : ℕ, 1 ≤ k ∧
            (IsLooplessDigraph Y →
              (k : ℝ) ≤ (1 + ε) * ((d : ℝ) + Real.logb 2 (digraphChromaticNumber Y))) ∧
            quantumCSP H Y ⊆ GameAB k Y := by
  filter_upwards [eventually_aliceDigraphMessages_le hε] with d hd H _ _ _ _ hfin Y _ _
  by_cases hloop : IsLooplessDigraph Y
  · let m := digraphChromaticNumber Y * rogersColorCount (1 / Real.sqrt 2) (2 * d)
    let k := aliceDigraphMessages m
    refine ⟨k, NeZero.pos k, fun _ => hd (digraphChromaticNumber Y)
      (digraphChromaticNumber_spec hloop).1, (thm_main_digraphs_alice_exact H hfin Y).2⟩
  · refine ⟨1, le_rfl, fun h => (hloop h).elim, ?_⟩
    rw [quantumCSP_eq_CSP_quantumStructure, thm_algebraic_characterisation_alice_to_bob]
    exact CSP_mono (homomorphic_alicePower_of_hasLoop 1 (quantumStructure H Y) hloop)

/-! ### Part (ii) of Theorem 17: Bob-to-Alice Digraph Simulation -/

/-- If a digraph $\mathbf{Y}$ does not map homomorphically to the single directed edge
$\mathbf{D}_2$, then $\mathbf{Y}$ contains a vertex $v \in Y$ that has both an incoming edge
$e_{\mathrm{in}} \in R^{\mathbf{Y}}$ ($e_{\mathrm{in}, 1} = v$) and an outgoing edge
$e_{\mathrm{out}} \in R^{\mathbf{Y}}$ ($e_{\mathrm{out}, 0} = v$). -/
theorem exists_vertex_in_and_out_edge_of_not_homomorphic_directedEdge
    {Y : RelStructure binarySig} (hY : ¬Homomorphic Y directedEdge) :
    ∃ (v : Y.Carrier) (e_in e_out : Fin 2 → Y.Carrier),
      e_in ∈ Y.rel () ∧ e_out ∈ Y.rel () ∧ e_in 1 = v ∧ e_out 0 = v := by
  classical
  by_contra hno
  push Not at hno
  let hasOut (y : Y.Carrier) : Prop := ∃ e ∈ Y.rel (), e (0 : Fin 2) = y
  let f : Hom Y directedEdge :=
    { toFun := fun y => if hasOut y then (0 : Fin 2) else (1 : Fin 2)
      map_rel' := fun u e he => by
        cases u
        have hout0 : hasOut (e (0 : Fin 2)) := ⟨e, he, rfl⟩
        have hnot_out1 : ¬hasOut (e (1 : Fin 2)) := by
          rintro ⟨e_out, he_out, h0⟩
          exact hno (e (1 : Fin 2)) e e_out he he_out rfl h0
        change (if hasOut (e (0 : Fin 2)) then (0 : Fin 2) else 1) = 0 ∧
          (if hasOut (e (1 : Fin 2)) then (0 : Fin 2) else 1) = 1
        exact ⟨ite_eq_left_iff.mpr fun h => (h hout0).elim,
          ite_eq_right_iff.mpr fun h => (hnot_out1 h).elim⟩ }
  exact hY ⟨f⟩

/-- Given a vertex $v \in Y$ with both an incoming edge $e_{\mathrm{in}} \in R^{\mathbf{Y}}$
($e_{\mathrm{in}, 1} = v$) and an outgoing edge $e_{\mathrm{out}} \in R^{\mathbf{Y}}$
($e_{\mathrm{out}, 0} = v$), the map $i \mapsto (i, v)$ embeds $\mathbf{K}_m$ homomorphically into
$\mathbf{Y}^{\leftarrow m}$ for every $m \in \mathbb{N}$. -/
def hom_completeGraph_to_bobPower_of_in_out_vertex {Y : RelStructure binarySig}
    {v : Y.Carrier} {e_in e_out : Fin 2 → Y.Carrier}
    (he_in : e_in ∈ Y.rel ()) (he_out : e_out ∈ Y.rel ())
    (hin : e_in 1 = v) (hout : e_out 0 = v) (m : ℕ) :
    Hom (completeGraph m) (bobPower m Y) where
  toFun i := (i, v)
  map_rel' u x hx s := by
    cases u
    have hx01 : x (0 : Fin 2) ≠ x (1 : Fin 2) := hx
    by_cases h0 : x (0 : Fin 2) = s
    · refine ⟨e_out, he_out, fun j hj => ?_⟩
      fin_cases j
      · exact hout.symm
      · exact (hx01 (h0.trans hj.symm)).elim
    · refine ⟨e_in, he_in, fun j hj => ?_⟩
      fin_cases j
      · exact (h0 hj).elim
      · exact hin.symm

/-- Direct PVM support construction for Bob-to-Alice digraph simulation: for any finite digraph
$\mathbf{Y}$, nontrivial Hilbert space $H$, and $m$-colouring
$c : \mathbf{Y}^{\mathbb{H}} \to \mathbf{K}_m$, sending each PVM $\mathcal{E}$ to
$(c(\mathcal{E}), y(\mathcal{E}))$ where $E_{y(\mathcal{E})} \neq 0$ defines a homomorphism
$\mathbf{Y}^{\mathbb{H}} \to \mathbf{Y}^{\leftarrow m}$. -/
def hom_quantumStructure_to_bobPower_of_coloring (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Nontrivial H]
    (Y : RelStructure binarySig) [Fintype Y.Carrier] [DecidableEq Y.Carrier]
    {m : ℕ} (c : Hom (quantumStructure H Y) (completeGraph m)) :
    Hom (quantumStructure H Y) (bobPower m Y) where
  toFun P := (c P, P.exists_ne_zero.choose)
  map_rel' u E_tuple hE s := by
    cases u
    have hc_ne : c (E_tuple (0 : Fin 2)) ≠ c (E_tuple (1 : Fin 2)) := c.map_rel () hE
    rcases hE with ⟨F, hsupp, hmarg⟩
    have hex0 : ∃ z₀ ∈ Y.rel (), z₀ (0 : Fin 2) = (E_tuple (0 : Fin 2)).exists_ne_zero.choose := by
      by_contra hno
      push Not at hno
      have h0 : (E_tuple (0 : Fin 2)).E (E_tuple (0 : Fin 2)).exists_ne_zero.choose = 0 := by
        rw [hmarg (0 : Fin 2)]
        refine Finset.sum_eq_zero fun z hz => hsupp z fun hz_rel => ?_
        exact hno z hz_rel (Finset.mem_filter.mp hz).2
      exact (E_tuple (0 : Fin 2)).exists_ne_zero.choose_spec h0
    have hex1 : ∃ z₁ ∈ Y.rel (), z₁ (1 : Fin 2) = (E_tuple (1 : Fin 2)).exists_ne_zero.choose := by
      by_contra hno
      push Not at hno
      have h0 : (E_tuple (1 : Fin 2)).E (E_tuple (1 : Fin 2)).exists_ne_zero.choose = 0 := by
        rw [hmarg (1 : Fin 2)]
        refine Finset.sum_eq_zero fun z hz => hsupp z fun hz_rel => ?_
        exact hno z hz_rel (Finset.mem_filter.mp hz).2
      exact (E_tuple (1 : Fin 2)).exists_ne_zero.choose_spec h0
    rcases hex0 with ⟨z₀, hz₀_rel, hz₀⟩
    rcases hex1 with ⟨z₁, hz₁_rel, hz₁⟩
    by_cases hs : c (E_tuple (0 : Fin 2)) = s
    · refine ⟨z₀, hz₀_rel, fun j hj => ?_⟩
      fin_cases j
      · exact hz₀.symm
      · exact (hc_ne (hs.trans hj.symm)).elim
    · refine ⟨z₁, hz₁_rel, fun j hj => ?_⟩
      fin_cases j
      · exact (hs hj).elim
      · exact hz₁.symm

/-- Exact finite-dimension version of Theorem 17(ii): for any finite loopless digraph $\mathbf{Y}$
and any finite-dimensional complex Hilbert space $H$ of dimension
$d = \mathrm{finrank}_{\mathbb{C}}\,H \ge 1$, setting
$m = \chi(\mathbf{Y}) \cdot \mathrm{rogersColorCount}(1/\sqrt{2}, 2d)$, we have
$\mathbf{Y}^{\mathbb{H}} \to \mathbf{Y}^{\leftarrow m}$ and
$\mathrm{CSP}^{\mathbb{H}}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\leftarrow m}(\mathbf{Y})$. -/
theorem thm_main_digraphs_bob_exact (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H] {d : ℕ} (hd : Module.finrank ℂ H = d)
    (Y : RelStructure binarySig) [Fintype Y.Carrier] [DecidableEq Y.Carrier]
    (hloop : IsLooplessDigraph Y) :
    let m := digraphChromaticNumber Y * rogersColorCount (1 / Real.sqrt 2) (2 * d)
    Homomorphic (quantumStructure H Y) (bobPower m Y) ∧ quantumCSP H Y ⊆ GameBA m Y := by
  intro m
  have hY_col := (digraphChromaticNumber_spec hloop).2
  have hYH_to_KnH :
      Homomorphic (quantumStructure H Y)
        (quantumStructure H (completeGraph (digraphChromaticNumber Y))) :=
    prop_YH_monadic H hY_col
  have hKnH_to_Km :
      Homomorphic (quantumStructure H (completeGraph (digraphChromaticNumber Y)))
        (completeGraph m) :=
    prop_QKn_to_Km_exact H hd (digraphChromaticNumber Y)
  rcases hYH_to_KnH.trans hKnH_to_Km with ⟨c⟩
  have hhom : Homomorphic (quantumStructure H Y) (bobPower m Y) :=
    ⟨hom_quantumStructure_to_bobPower_of_coloring H Y c⟩
  refine ⟨hhom, ?_⟩
  rw [quantumCSP_eq_CSP_quantumStructure, thm_algebraic_characterisation_bob_to_alice]
  exact CSP_mono hhom

/-- Theorem 17(ii): for every $\varepsilon > 0$, for all sufficiently large Hilbert-space
dimensions $d = \mathrm{finrank}_{\mathbb{C}}\,H$ and every finite digraph $\mathbf{Y}$, there
exists a message count $k \ge 1$ with
$k \le \chi(\mathbf{Y}) \cdot (2 + \varepsilon)^{d - 1}$ (when $\mathbf{Y}$ is loopless, and
$k = 1$ when $\mathbf{Y}$ has a loop) such that
$\mathrm{CSP}^{\mathbb{H}}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\leftarrow k}(\mathbf{Y})$. -/
theorem thm_main_digraphs_bob {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop,
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
        [Nontrivial H], Module.finrank ℂ H = d →
        ∀ (Y : RelStructure binarySig) [Fintype Y.Carrier] [DecidableEq Y.Carrier],
          ∃ k : ℕ, 1 ≤ k ∧
            (IsLooplessDigraph Y →
              (k : ℝ) ≤ (digraphChromaticNumber Y : ℝ) * (2 + ε) ^ (d - 1)) ∧
            quantumCSP H Y ⊆ GameBA k Y := by
  filter_upwards [eventually_rogersColorCount_two_mul_le hε] with d hd H _ _ _ _ hfin Y _ _
  by_cases hloop : IsLooplessDigraph Y
  · let m := digraphChromaticNumber Y * rogersColorCount (1 / Real.sqrt 2) (2 * d)
    have hm_pos : 1 ≤ m := by
      have h1 := (digraphChromaticNumber_spec hloop).1
      have h2 := rogersColorCount_pos (1 / Real.sqrt 2) (2 * d)
      dsimp [m]
      nlinarith
    refine ⟨m, hm_pos, fun _ => ?_, (thm_main_digraphs_bob_exact H hfin Y hloop).2⟩
    dsimp [m]
    push_cast
    exact mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)
  · refine ⟨1, le_rfl, fun h => (hloop h).elim, ?_⟩
    rw [quantumCSP_eq_CSP_quantumStructure, thm_algebraic_characterisation_bob_to_alice]
    exact CSP_mono (homomorphic_bobPower_of_hasLoop 1 (quantumStructure H Y) hloop)

/-- Combined statement of Theorem 17 (`thm_main_digraphs`), pairing the Alice-to-Bob bound (i) and
the Bob-to-Alice bound (ii) for binary digraphs. -/
theorem thm_main_digraphs {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop,
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
        [Nontrivial H], Module.finrank ℂ H = d →
        ∀ (Y : RelStructure binarySig) [Fintype Y.Carrier] [DecidableEq Y.Carrier],
          (∃ kA : ℕ, 1 ≤ kA ∧
            (IsLooplessDigraph Y →
              (kA : ℝ) ≤ (1 + ε) * ((d : ℝ) + Real.logb 2 (digraphChromaticNumber Y))) ∧
            quantumCSP H Y ⊆ GameAB kA Y) ∧
          (∃ kB : ℕ, 1 ≤ kB ∧
            (IsLooplessDigraph Y →
              (kB : ℝ) ≤ (digraphChromaticNumber Y : ℝ) * (2 + ε) ^ (d - 1)) ∧
            quantumCSP H Y ⊆ GameBA kB Y) := by
  filter_upwards [thm_main_digraphs_alice hε, thm_main_digraphs_bob hε] with d hA hB H _ _ _ _
    hfin Y _ _
  exact ⟨hA H hfin Y, hB H hfin Y⟩

/-! ## Section 4: Section 4.3 — The Quantum vs. Classical Chromatic Gap (`thm_upper_bound_qcn`) -/

/-- The classical chromatic number $\chi(\mathbf{X})$ of a binary structure (graph/digraph)
$\mathbf{X}$, defined as the minimum $n \in \mathbb{N}$ such that
$\mathbf{X} \to \mathbf{K}_n$. -/
@[expose] def graphChromaticNumber (X : RelStructure binarySig) : ℕ :=
  sInf {n : ℕ | Homomorphic X (completeGraph n)}

lemma graphChromaticNumber_def (X : RelStructure binarySig) :
    graphChromaticNumber X = sInf {n : ℕ | Homomorphic X (completeGraph n)} := rfl

/-- The quantum chromatic number $\chi_d(\mathbf{X})$ of a binary structure (graph/digraph)
$\mathbf{X}$ in Hilbert-space dimension $d \in \mathbb{N}$, defined as the minimum
$n \in \mathbb{N}$ such that $\mathbf{X} \to \mathbf{K}_n^{\mathbb{C}^d}$. -/
@[expose] def quantumChromaticNumber (d : ℕ) (X : RelStructure binarySig) : ℕ :=
  sInf {n : ℕ | Homomorphic X (quantumStructure (EuclideanSpace ℂ (Fin d)) (completeGraph n))}

lemma quantumChromaticNumber_def (d : ℕ) (X : RelStructure binarySig) :
    quantumChromaticNumber d X =
      sInf {n : ℕ |
        Homomorphic X (quantumStructure (EuclideanSpace ℂ (Fin d)) (completeGraph n))} := rfl

/-- For every dimension $d \in \mathbb{N}$ and every binary structure $\mathbf{X}$ admitting a
finite classical colouring ($\exists n,\, \mathbf{X} \to \mathbf{K}_n$),
$\chi_d(\mathbf{X}) \le \chi(\mathbf{X})$. -/
theorem quantumChromaticNumber_le_graphChromaticNumber (d : ℕ) {X : RelStructure binarySig}
    (hX : ∃ n : ℕ, Homomorphic X (completeGraph n)) :
    quantumChromaticNumber d X ≤ graphChromaticNumber X := by
  have hne : {n : ℕ | Homomorphic X (completeGraph n)}.Nonempty := hX
  have hmem : Homomorphic X (completeGraph (graphChromaticNumber X)) := Nat.sInf_mem hne
  exact Nat.sInf_le (hmem.trans
    (homomorphic_to_quantumStructure (EuclideanSpace ℂ (Fin d))
      (completeGraph (graphChromaticNumber X))))

/-- On any binary structure $\mathbf{X}$ with at least one directed edge ($R^{\mathbf{X}} \neq
\emptyset$), `graphChromaticNumber X` coincides with `digraphChromaticNumber X`. -/
theorem graphChromaticNumber_eq_digraphChromaticNumber_of_nonempty_rel
    {X : RelStructure binarySig} (hne : (X.rel ()).Nonempty) :
    graphChromaticNumber X = digraphChromaticNumber X := by
  unfold graphChromaticNumber digraphChromaticNumber
  congr 1
  ext n
  refine ⟨fun h => ⟨?_, h⟩, And.right⟩
  rcases h with ⟨f⟩
  rcases hne with ⟨e, he⟩
  have hne_f : f (e (0 : Fin 2)) ≠ f (e (1 : Fin 2)) := f.map_rel () he
  have h0 : (f (e (0 : Fin 2))).1 < n := (f (e (0 : Fin 2))).2
  have h1 : (f (e (1 : Fin 2))).1 < n := (f (e (1 : Fin 2))).2
  have hval_ne : (f (e (0 : Fin 2))).1 ≠ (f (e (1 : Fin 2))).1 := fun hEq => hne_f (Fin.ext hEq)
  omega

/-- Exact finite-dimension version of Theorem 29: for every binary structure (graph/digraph)
$\mathbf{X}$ and every Hilbert-space dimension $d \ge 1$,
$\chi(\mathbf{X}) \le \mathrm{rogersColorCount}(1/\sqrt{2}, 2d) \cdot \chi_d(\mathbf{X})$. -/
theorem thm_upper_bound_qcn_exact {d : ℕ} (hd : 1 ≤ d) (X : RelStructure binarySig) :
    graphChromaticNumber X ≤
      rogersColorCount (1 / Real.sqrt 2) (2 * d) * quantumChromaticNumber d X := by
  have hnt : Nontrivial (EuclideanSpace ℂ (Fin d)) := by
    have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    infer_instance
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ (Fin d)) = d := by simp
  by_cases hex :
      ∃ n : ℕ, Homomorphic X (quantumStructure (EuclideanSpace ℂ (Fin d)) (completeGraph n))
  · have hne :
        {n : ℕ |
          Homomorphic X (quantumStructure (EuclideanSpace ℂ (Fin d)) (completeGraph n))}.Nonempty :=
      hex
    have hmem :
        Homomorphic X
          (quantumStructure (EuclideanSpace ℂ (Fin d))
            (completeGraph (quantumChromaticNumber d X))) :=
      Nat.sInf_mem hne
    have hto_Km :=
      prop_QKn_to_Km_exact (EuclideanSpace ℂ (Fin d)) hfin (quantumChromaticNumber d X)
    have hX_to_Km :
        Homomorphic X
          (completeGraph
            (quantumChromaticNumber d X * rogersColorCount (1 / Real.sqrt 2) (2 * d))) :=
      hmem.trans hto_Km
    rw [mul_comm]
    exact Nat.sInf_le hX_to_Km
  · have hemp : {n : ℕ | Homomorphic X (completeGraph n)} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro n hn
      exact hex ⟨n, hn.trans
        (homomorphic_to_quantumStructure (EuclideanSpace ℂ (Fin d)) (completeGraph n))⟩
    have h0 : graphChromaticNumber X = 0 := by rw [graphChromaticNumber, hemp, Nat.sInf_empty]
    rw [h0]
    exact Nat.zero_le _

/-- Theorem 29 (`thm_upper_bound_qcn`): there exists a sequence of factors
$\alpha : \mathbb{N} \to \mathbb{N}$ satisfying $\alpha_d \le (2 + \varepsilon)^{d - 1}$
eventually for every $\varepsilon > 0$ such that for every binary structure (graph/digraph)
$\mathbf{X}$ and every $d \ge 1$, $\chi(\mathbf{X}) \le \alpha_d \cdot \chi_d(\mathbf{X})$. -/
theorem thm_upper_bound_qcn :
    ∃ α : ℕ → ℕ,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in Filter.atTop, (α d : ℝ) ≤ (2 + ε) ^ (d - 1)) ∧
      ∀ (d : ℕ), 1 ≤ d → ∀ (X : RelStructure binarySig),
        graphChromaticNumber X ≤ α d * quantumChromaticNumber d X :=
  ⟨fun d => rogersColorCount (1 / Real.sqrt 2) (2 * d),
    fun _ hε => eventually_rogersColorCount_two_mul_le hε,
    fun _ hd X => thm_upper_bound_qcn_exact hd X⟩

end Papers.arxiv_2503_23206
