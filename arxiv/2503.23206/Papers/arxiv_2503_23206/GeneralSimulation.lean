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

public import Papers.arxiv_2503_23206.Defs
public import Papers.arxiv_2503_23206.SphereColoring
public import Papers.arxiv_2503_23206.CommunicationPowers

/-!
# Classical Simulation of General Quantum CSP Strategies and Central Vertex Characterisations

This module formalizes Section 4.2 (*General case*) and Appendix A (*Large complete structures in
Bob powers*), together with the omitted general-arity proofs in Appendix B, of Banakh, Ciardo,
Kozik, and Tułowiecki, *Classical Simulation of Quantum CSP Strategies* (`arXiv:2503.23206v1`):

1. **Patterns, complete pattern structures $\mathbf{K}_{n, \mathcal{P}}$, and general chromatic
   number $\chi(\mathbf{Y})$**:
   - Tuple kernel partitions $\pi_{\mathbf{s}}$ (`tuplePartition`), $r$-patterns (`RPattern`),
     $\sigma$-patterns (`SigmaPattern`), and the pattern $\mathrm{ptn}(\mathbf{Y})$ of a
     relational structure (`structurePattern`).
   - Complete pattern structures $\mathbf{K}_{n, \mathcal{P}}$ (`completePatternStructure`),
     canonical embedding $\mathbf{Y} \to \mathbf{K}_{|Y|, \mathrm{ptn}(\mathbf{Y})}$
     (`hom_to_completePatternStructure_card`), coincidence with the classical complete graph
     $\mathbf{K}_m$ on loopless digraphs with at least one edge
     (`completePatternStructure_looplessDigraph_eq_completeGraph`), and the general chromatic
     number $\chi(\mathbf{Y})$ (`chromaticNumber`,
     `homomorphic_completePatternStructure_chromaticNumber`, `chromaticNumber_le_card`).
2. **Pattern preservation under quantum structures**:
   - Proof that $\mathrm{ptn}(\mathbf{Y}^{\mathbb{H}}) = \mathrm{ptn}(\mathbf{Y})$ for every
     finite $\sigma$-structure $\mathbf{Y}$ and nontrivial finite-dimensional complex Hilbert
     space $H$ (`prop_pattern_preservation_under_quantum`).
3. **Pattern-preserving quantum colourings**:
   - Bridge between algebraic projection-valued measurements (`PVM H S`) and continuous-operator
     PVM families (`IsPVMFamily`), universal orthonormal basis-indicator factor $f(d)$
     (`quColoringFactor`), and existence of a pattern-preserving homomorphism
     $\vartheta : \mathbf{Y}^{\mathbb{H}} \to \mathbf{K}_{m, \mathrm{ptn}(\mathbf{Y})}$ with
     $m = |Y|^d \cdot f(d)$ (`hom_quantumStructure_to_completePatternStructure`,
     `prop_QU_coloring_separable_structures_general`).
4. **Embedding complete pattern structures into Alice powers**:
   - Concatenation of Godbole–Skipper–Sunley covering matrices over all $(R, \pi)$ in
     $\mathrm{ptn}(\mathbf{Y})$ to obtain
     $\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})} \to \mathbf{Y}^{\to k}$ with
     $k = \sum_{R \in \sigma} |P_R| \cdot \mathcal{O}_{\mathrm{ar}(R)}(\log_2 n)$
     (`aliceCliqueBound`, `prop_any_cliques_in_Alice`).
5. **General simulation theorems for Alice-to-Bob and Bob-to-Alice communication**:
   - Simulation of any finite-dimensional quantum CSP strategy by classical Alice-to-Bob
     communication: $\mathbf{Y}^{\mathbb{H}} \to \mathbf{Y}^{\to k}$ and
     $\mathrm{CSP}^{\mathbb{H}}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\to k}(\mathbf{Y})$
     (`thm_main_alice_general`, `thm_main_alice_general_explicit`).
   - Simulation of any finite-dimensional quantum CSP strategy by classical Bob-to-Alice
     communication: $\mathbf{Y}^{\mathbb{H}} \to \mathbf{Y}^{\leftarrow k}$ and
     $\mathrm{CSP}^{\mathbb{H}}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\leftarrow k}(\mathbf{Y})$
     with $k \le |Y|^{d + 1} \cdot f(d)$ (`thm_main_bob_general`).
6. **Large complete structures in Bob powers and central vertices (Appendix A)**:
   - Central vertices (`IsCentralVertex`, `isCentralVertex_iff_forall_rel`), the 4-ary benchmark
     structure on $7$ vertices (`example33Structure`, `isCentralVertex_example33_zero`,
     `example33_zero_not_in_maximal_pattern`), the unconditional embedding
     $\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})} \to \mathbf{Y}^{\leftarrow n}$ for any central
     vertex (`hom_completePatternStructure_to_bobPower_of_isCentralVertex`), the $n = 1$
     counterexample on $\mathbf{D}_2$ (`prop34_counterexample_n_eq_one`), and the sharp repaired
     equivalences (`prop34_repaired_forall_n`, `prop34_repaired_fixed_n`,
     `prop34_repaired_card_le`).

## Main declarations

- `Papers.arxiv_2503_23206.tuplePartition`, `Papers.arxiv_2503_23206.structurePattern`,
  `Papers.arxiv_2503_23206.completePatternStructure`,
  `Papers.arxiv_2503_23206.chromaticNumber`
- `Papers.arxiv_2503_23206.prop_pattern_preservation_under_quantum`
- `Papers.arxiv_2503_23206.quColoringFactor`,
  `Papers.arxiv_2503_23206.hom_quantumStructure_to_completePatternStructure`,
  `Papers.arxiv_2503_23206.prop_QU_coloring_separable_structures_general`
- `Papers.arxiv_2503_23206.aliceCliqueBound`,
  `Papers.arxiv_2503_23206.prop_any_cliques_in_Alice`
- `Papers.arxiv_2503_23206.thm_main_alice_general`,
  `Papers.arxiv_2503_23206.thm_main_bob_general`
- `Papers.arxiv_2503_23206.IsCentralVertex`,
  `Papers.arxiv_2503_23206.example33Structure`,
  `Papers.arxiv_2503_23206.prop34_counterexample_n_eq_one`,
  `Papers.arxiv_2503_23206.prop34_repaired_forall_n`,
  `Papers.arxiv_2503_23206.prop34_repaired_fixed_n`

## Source correspondence

- Section 2.3, Theorem 3 & Section 4.2, Remark 27:
  `thm_main_alice_general`, `thm_main_alice_general_explicit`
- Section 2.4, Theorem 5 & Section 4.2, Remark 27:
  `thm_main_bob_general`
- Section 4.2, Proposition 22:
  `tuplePartition`, `RPattern`, `SigmaPattern`, `structurePattern`, `completePatternStructure`,
  `chromaticNumber`, `quColoringFactor`, `hom_quantumStructure_to_completePatternStructure`,
  `prop_QU_coloring_separable_structures_general`
- Section 4.2 & Appendix B, Proposition 25:
  `prop_pattern_preservation_under_quantum`
- Section 4.2 & Appendix B, Proposition 26:
  `aliceCliqueBound`, `prop_any_cliques_in_Alice`, `prop_any_cliques_in_Alice_exact`
- Appendix A, Definition 32, Example 33,
  Proposition 34:
  `IsCentralVertex`, `example33Structure`, `isCentralVertex_example33_zero`,
  `example33_zero_not_in_maximal_pattern`,
  `hom_completePatternStructure_to_bobPower_of_isCentralVertex`,
  `prop34_counterexample_n_eq_one`, `prop34_repaired_forall_n`, `prop34_repaired_fixed_n`,
  `prop34_repaired_card_le`

## Formalization Notes

- Appendix A, Proposition 34 (`arXiv:2503.23206v1`, p. 25): The statement quantifies over an
  arbitrary $n \in \mathbb{N}$ before stating the equivalence between
  $(i)\ \exists k,\, \mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})} \to \mathbf{Y}^{\leftarrow k}$ and
  $(ii)$ existence of a central vertex $v \in Y$. In the proof of $(i) \implies (ii)$, the third
  sentence asserts that for any block $V \in \pi \in P_R$ there exists a tuple
  $\mathbf{a} \in R^{\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})}}$ with $a_i = 1$ for all $i \in V$
  and $\pi_{\mathbf{a}} = \pi$. Such a tuple requires $n$ to be at least the number of blocks of
  $\pi$. When $n = 1$ and $\mathbf{Y} = \mathbf{D}_2$ (`directedEdge`),
  $R^{\mathbf{K}_{1, \mathrm{ptn}(\mathbf{D}_2)}} = \emptyset$ so $(i)$ holds with $k = 1$, while
  $\mathbf{D}_2$ has no central vertex (`prop34_counterexample_n_eq_one`). Both sharp repaired
  equivalences — quantifying $\forall n \ge 1$ inside $(i)$ (`prop34_repaired_forall_n`) or
  requiring $\mathrm{ar}(R) \le n$ for all $R \in \sigma$ (`prop34_repaired_fixed_n`, as well as
  $|Y| \le n$ in `prop34_repaired_card_le`) — are formalized and proved.
-/

public section

open scoped InnerProductSpace ComplexOrder

namespace Papers.arxiv_2503_23206

/-! ## Section 1: Patterns, Complete Pattern Structures $\mathbf{K}_{n, \mathcal{P}}$,
    and General Chromatic Number $\chi(\mathbf{Y})$ -/

/-- Noncomputable `Fintype` instance on `Setoid α` for any finite type `α`, obtained via the
injective map sending a setoid to its underlying binary relation. -/
noncomputable scoped instance instFintypeSetoid {α : Type*} [Fintype α] : Fintype (Setoid α) := by
  classical
  exact Fintype.ofInjective (fun s : Setoid α => s.r)
    (fun s₁ s₂ h => by cases s₁; cases s₂; cases h; rfl)

/-- The equality-kernel partition $\pi_{\mathbf{s}}$ of $[r]$ (`Fin r`) induced by an $r$-tuple
$\mathbf{s} : \mathrm{Fin}\,r \to S$, where $i \sim j \iff s_i = s_j$. -/
@[expose] def tuplePartition {S : Type*} {r : ℕ} (s : Fin r → S) : Setoid (Fin r) :=
  Setoid.ker s

lemma tuplePartition_def {S : Type*} {r : ℕ} (s : Fin r → S) :
    tuplePartition s = Setoid.ker s := rfl

@[simp]
lemma tuplePartition_rel_iff {S : Type*} {r : ℕ} (s : Fin r → S) (i j : Fin r) :
    (tuplePartition s).r i j ↔ s i = s j := Iff.rfl

@[simp, grind =]
lemma tuplePartition_le_iff {S₁ S₂ : Type*} {r : ℕ} (s₁ : Fin r → S₁) (s₂ : Fin r → S₂) :
    tuplePartition s₁ ≤ tuplePartition s₂ ↔ ∀ i j : Fin r, s₁ i = s₁ j → s₂ i = s₂ j :=
  ⟨fun h _ _ hij => h hij, fun h i j hij => h i j hij⟩

/-- Composing a tuple with an arbitrary function coarsens its kernel partition:
$\pi_{\mathbf{s}} \preceq \pi_{f \circ \mathbf{s}}$. -/
lemma tuplePartition_le_comp {S₁ S₂ : Type*} {r : ℕ} (f : S₁ → S₂) (s : Fin r → S₁) :
    tuplePartition s ≤ tuplePartition (f ∘ s) := by
  intro _ _ h
  exact congr_arg f h

/-- Composing a tuple with an injective function preserves its kernel partition:
$\pi_{f \circ \mathbf{s}} = \pi_{\mathbf{s}}$. -/
lemma tuplePartition_comp_of_injective {S₁ S₂ : Type*} {r : ℕ} {f : S₁ → S₂}
    (hf : Function.Injective f) (s : Fin r → S₁) :
    tuplePartition (f ∘ s) = tuplePartition s :=
  Setoid.ext fun _ _ => hf.eq_iff

/-- An $r$-pattern is a set of partitions of $[r]$ (`Set (Setoid (Fin r))`). -/
abbrev RPattern (r : ℕ) : Type := Set (Setoid (Fin r))

/-- A $\sigma$-pattern $\mathcal{P} = (P_R)_{R \in \sigma}$ assigns an $\mathrm{ar}(R)$-pattern
$P_R$ to each relation symbol $R \in \sigma$. -/
abbrev SigmaPattern (σ : RelSignature) : Type _ :=
  (R : σ.Symbol) → Set (Setoid (Fin (σ.arity R)))

/-- The $\sigma$-pattern $\mathrm{ptn}(\mathbf{Y}) = (P_R)_{R \in \sigma}$ of a $\sigma$-structure
$\mathbf{Y}$, where $P_R$ consists of all partitions $\pi$ of $[\mathrm{ar}(R)]$ such that
$\pi \preceq \pi_{\mathbf{y}}$ for some $\mathbf{y} \in R^{\mathbf{Y}}$. -/
@[expose] def structurePattern {σ : RelSignature} (Y : RelStructure σ) : SigmaPattern σ :=
  fun R => {π : Setoid (Fin (σ.arity R)) | ∃ y ∈ Y.rel R, π ≤ tuplePartition y}

lemma structurePattern_def {σ : RelSignature} (Y : RelStructure σ) :
    structurePattern Y =
      fun R => {π : Setoid (Fin (σ.arity R)) | ∃ y ∈ Y.rel R, π ≤ tuplePartition y} := rfl

@[simp, grind =]
lemma mem_structurePattern_iff {σ : RelSignature} (Y : RelStructure σ) (R : σ.Symbol)
    (π : Setoid (Fin (σ.arity R))) :
    π ∈ structurePattern Y R ↔ ∃ y ∈ Y.rel R, π ≤ tuplePartition y := Iff.rfl

/-- For every tuple $\mathbf{y} \in R^{\mathbf{Y}}$, its kernel partition $\pi_{\mathbf{y}}$
belongs to $\mathrm{ptn}(\mathbf{Y})_R$. -/
lemma tuplePartition_mem_structurePattern {σ : RelSignature} {Y : RelStructure σ}
    {R : σ.Symbol} {y : Fin (σ.arity R) → Y.Carrier} (hy : y ∈ Y.rel R) :
    tuplePartition y ∈ structurePattern Y R :=
  ⟨y, hy, le_rfl⟩

/-- The pattern $\mathrm{ptn}(\mathbf{Y})_R$ is downward closed with respect to refinement
$\preceq$. -/
lemma structurePattern_downward_closed {σ : RelSignature} {Y : RelStructure σ}
    {R : σ.Symbol} {π₁ π₂ : Setoid (Fin (σ.arity R))} (hle : π₁ ≤ π₂)
    (hπ₂ : π₂ ∈ structurePattern Y R) :
    π₁ ∈ structurePattern Y R := by
  rcases hπ₂ with ⟨y, hy, h₂⟩
  exact ⟨y, hy, hle.trans h₂⟩

/-- The discrete partition $\bot$ belongs to $\mathrm{ptn}(\mathbf{Y})_R$ if and only if
$R^{\mathbf{Y}}$ is nonempty. -/
lemma bot_mem_structurePattern_iff {σ : RelSignature} (Y : RelStructure σ) (R : σ.Symbol) :
    (⊥ : Setoid (Fin (σ.arity R))) ∈ structurePattern Y R ↔ (Y.rel R).Nonempty := by
  rw [mem_structurePattern_iff]
  exact ⟨fun ⟨y, hy, _⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨y, hy, bot_le⟩⟩

/-- Any homomorphism $f : \mathbf{X} \to \mathbf{Y}$ induces an inclusion of patterns
$\mathrm{ptn}(\mathbf{X})_R \subseteq \mathrm{ptn}(\mathbf{Y})_R$. -/
lemma structurePattern_mono_of_homomorphic {σ : RelSignature} {X Y : RelStructure σ}
    (h : Homomorphic X Y) (R : σ.Symbol) :
    structurePattern X R ⊆ structurePattern Y R := by
  rcases h with ⟨f⟩
  rintro π ⟨x, hx, hπ⟩
  exact ⟨f ∘ x, f.map_rel R hx, hπ.trans (tuplePartition_le_comp f x)⟩

/-- The complete structure $\mathbf{K}_{n, \mathcal{P}}$ of size $n$ on a $\sigma$-pattern
$\mathcal{P} = (P_R)_{R \in \sigma}$, with carrier $[n]$ (`Fin n`) and relations
$R^{\mathbf{K}_{n, \mathcal{P}}} = \{\mathbf{a} \in [n]^{\mathrm{ar}(R)} \mid \exists \pi \in P_R,\,
\pi_{\mathbf{a}} \preceq \pi\}$. -/
@[expose]
def completePatternStructure {σ : RelSignature} (n : ℕ) (P : SigmaPattern σ) : RelStructure σ where
  Carrier := Fin n
  rel R := {a : Fin (σ.arity R) → Fin n | ∃ π ∈ P R, tuplePartition a ≤ π}

@[simp]
lemma completePatternStructure_carrier {σ : RelSignature} (n : ℕ) (P : SigmaPattern σ) :
    (completePatternStructure n P).Carrier = Fin n := rfl

instance instFintypeCompletePatternStructureCarrier {σ : RelSignature} (n : ℕ)
    (P : SigmaPattern σ) : Fintype (completePatternStructure n P).Carrier :=
  inferInstanceAs (Fintype (Fin n))

instance instDecidableEqCompletePatternStructureCarrier {σ : RelSignature} (n : ℕ)
    (P : SigmaPattern σ) : DecidableEq (completePatternStructure n P).Carrier :=
  inferInstanceAs (DecidableEq (Fin n))

@[simp, grind =]
lemma mem_completePatternStructure_rel_iff {σ : RelSignature} (n : ℕ) (P : SigmaPattern σ)
    (R : σ.Symbol) (a : Fin (σ.arity R) → (completePatternStructure n P).Carrier) :
    a ∈ (completePatternStructure n P).rel R ↔ ∃ π ∈ P R, tuplePartition a ≤ π := Iff.rfl

/-- Characterization of tuples in $\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})}$ directly in terms of
tuples $\mathbf{y} \in R^{\mathbf{Y}}$ satisfying $\pi_{\mathbf{a}} \preceq \pi_{\mathbf{y}}$. -/
@[simp, grind =]
theorem mem_completePatternStructure_structurePattern_iff {σ : RelSignature} (n : ℕ)
    (Y : RelStructure σ) (R : σ.Symbol)
    (a : Fin (σ.arity R) → (completePatternStructure n (structurePattern Y)).Carrier) :
    a ∈ (completePatternStructure n (structurePattern Y)).rel R ↔
      ∃ y ∈ Y.rel R, tuplePartition a ≤ tuplePartition y := by
  change (∃ π ∈ structurePattern Y R, tuplePartition a ≤ π) ↔
    ∃ y ∈ Y.rel R, tuplePartition a ≤ tuplePartition y
  simp only [mem_structurePattern_iff]
  exact ⟨fun ⟨π, ⟨y, hy, hπy⟩, haπ⟩ => ⟨y, hy, haπ.trans hπy⟩,
    fun ⟨y, hy, hay⟩ => ⟨tuplePartition y, ⟨y, hy, le_rfl⟩, hay⟩⟩

/-- Monotonicity of complete pattern structures with respect to pattern inclusion. -/
def completePatternStructure_mono_hom {σ : RelSignature} (n : ℕ)
    {P₁ P₂ : SigmaPattern σ} (hP : ∀ R, P₁ R ⊆ P₂ R) :
    Hom (completePatternStructure n P₁) (completePatternStructure n P₂) where
  toFun := _root_.id
  map_rel' R a ha := by
    rcases ha with ⟨π, hπ, ha⟩
    exact ⟨π, hP R hπ, ha⟩

/-- The pattern of $\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})}$ is contained in
$\mathrm{ptn}(\mathbf{Y})$. -/
theorem structurePattern_completePatternStructure_le {σ : RelSignature} (n : ℕ)
    (Y : RelStructure σ) (R : σ.Symbol) :
    structurePattern (completePatternStructure n (structurePattern Y)) R ⊆
      structurePattern Y R := by
  rintro π ⟨a, ha, hπa⟩
  rw [mem_completePatternStructure_structurePattern_iff] at ha
  rcases ha with ⟨y, hy, hay⟩
  exact ⟨y, hy, hπa.trans hay⟩

/-- Canonical homomorphism
$\mathbf{K}_{m, \mathrm{ptn}(\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})})} \to
\mathbf{K}_{m, \mathrm{ptn}(\mathbf{Y})}$. -/
def hom_completePatternStructure_of_completePatternStructure {σ : RelSignature}
    (m n : ℕ) (Y : RelStructure σ) :
    Hom (completePatternStructure m
      (structurePattern (completePatternStructure n (structurePattern Y))))
      (completePatternStructure m (structurePattern Y)) :=
  completePatternStructure_mono_hom m (structurePattern_completePatternStructure_le n Y)

/-- Every finite $\sigma$-structure $\mathbf{Y}$ admits a canonical embedding homomorphism
$\mathbf{Y} \to \mathbf{K}_{|Y|, \mathrm{ptn}(\mathbf{Y})}$ via `Fintype.equivFin Y.Carrier`. -/
noncomputable def hom_to_completePatternStructure_card {σ : RelSignature}
    (Y : RelStructure σ) [Fintype Y.Carrier] :
    Hom Y (completePatternStructure (Fintype.card Y.Carrier) (structurePattern Y)) where
  toFun := Fintype.equivFin Y.Carrier
  map_rel' R y hy := by
    rw [mem_completePatternStructure_structurePattern_iff]
    refine ⟨y, hy, ?_⟩
    have hinj : Function.Injective
        (Fintype.equivFin Y.Carrier : Y.Carrier → Fin (Fintype.card Y.Carrier)) :=
      (Fintype.equivFin Y.Carrier).injective
    exact (tuplePartition_comp_of_injective hinj y).le

/-- Every finite $\sigma$-structure $\mathbf{Y}$ maps homomorphically to
$\mathbf{K}_{|Y|, \mathrm{ptn}(\mathbf{Y})}$. -/
theorem homomorphic_completePatternStructure_card {σ : RelSignature}
    (Y : RelStructure σ) [Fintype Y.Carrier] :
    Homomorphic Y (completePatternStructure (Fintype.card Y.Carrier) (structurePattern Y)) :=
  ⟨hom_to_completePatternStructure_card Y⟩

/-- For any loopless digraph $\mathbf{Y}$ with at least one edge, the complete pattern structure
$\mathbf{K}_{m, \mathrm{ptn}(\mathbf{Y})}$ coincides with the classical complete graph
$\mathbf{K}_m$. -/
theorem completePatternStructure_looplessDigraph_eq_completeGraph
    (Y : RelStructure binarySig) (m : ℕ)
    (hloopless : ∀ y ∈ Y.rel (), y (0 : Fin 2) ≠ y (1 : Fin 2))
    (hne : (Y.rel ()).Nonempty) :
    completePatternStructure m (structurePattern Y) = completeGraph m := by
  have hrel :
      (fun R : binarySig.Symbol =>
        {a : Fin (binarySig.arity R) → Fin m |
          ∃ π ∈ structurePattern Y R, tuplePartition a ≤ π}) =
      (fun _ : binarySig.Symbol => {a : Fin 2 → Fin m | a 0 ≠ a 1}) := by
    funext u
    ext (a : Fin 2 → Fin m)
    change (∃ π ∈ structurePattern Y u, tuplePartition a ≤ π) ↔ a 0 ≠ a 1
    simp only [mem_structurePattern_iff]
    refine ⟨fun ⟨π, ⟨y, hy, hπy⟩, haπ⟩ hEq => hloopless y hy (hπy (haπ hEq)), fun hne_a => ?_⟩
    rcases hne with ⟨y₀, hy₀⟩
    refine ⟨tuplePartition y₀, ⟨y₀, hy₀, le_rfl⟩, fun i j hij => ?_⟩
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hne_a hij).elim
    · exact (hne_a hij.symm).elim
    · rfl
  exact congrArg (@RelStructure.mk binarySig (Fin m)) hrel

/-- For $n \ge 2$ and any $m \in \mathbb{N}$,
$\mathbf{K}_{m, \mathrm{ptn}(\mathbf{K}_n)} = \mathbf{K}_m$. -/
theorem completePatternStructure_completeGraph_eq {n : ℕ} (hn : 2 ≤ n) (m : ℕ) :
    completePatternStructure m (structurePattern (completeGraph n)) = completeGraph m := by
  refine completePatternStructure_looplessDigraph_eq_completeGraph (completeGraph n) m
    (fun _ hy => hy) ?_
  refine ⟨![⟨0, by omega⟩, ⟨1, by omega⟩], ?_⟩
  change (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩
  simp

/-- The general chromatic number
$\chi(\mathbf{Y}) = \min \{n \in \mathbb{N} \mid \mathbf{Y} \to
\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})}\}$ of a finite $\sigma$-structure $\mathbf{Y}$. -/
@[expose] noncomputable def chromaticNumber {σ : RelSignature} (Y : RelStructure σ) : ℕ :=
  sInf {n : ℕ | Homomorphic Y (completePatternStructure n (structurePattern Y))}

lemma chromaticNumber_def {σ : RelSignature} (Y : RelStructure σ) :
    chromaticNumber Y =
      sInf {n : ℕ | Homomorphic Y (completePatternStructure n (structurePattern Y))} := rfl

/-- Every finite $\sigma$-structure $\mathbf{Y}$ maps homomorphically to
$\mathbf{K}_{\chi(\mathbf{Y}), \mathrm{ptn}(\mathbf{Y})}$. -/
theorem homomorphic_completePatternStructure_chromaticNumber {σ : RelSignature}
    (Y : RelStructure σ) [Finite Y.Carrier] :
    Homomorphic Y
      (completePatternStructure (chromaticNumber Y) (structurePattern Y)) := by
  let _ : Fintype Y.Carrier := Fintype.ofFinite Y.Carrier
  have hne : ({n : ℕ | Homomorphic Y (completePatternStructure n (structurePattern Y))}).Nonempty :=
    ⟨Fintype.card Y.Carrier, homomorphic_completePatternStructure_card Y⟩
  exact Nat.sInf_mem hne

/-- Minimality of $\chi(\mathbf{Y})$: if $\mathbf{Y} \to \mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})}$,
then $\chi(\mathbf{Y}) \le n$. -/
theorem chromaticNumber_le_of_homomorphic {σ : RelSignature} (Y : RelStructure σ)
    {n : ℕ}
    (h : Homomorphic Y (completePatternStructure n (structurePattern Y))) :
    chromaticNumber Y ≤ n :=
  Nat.sInf_le h

/-- For every finite $\sigma$-structure $\mathbf{Y}$, $\chi(\mathbf{Y}) \le |Y|$. -/
theorem chromaticNumber_le_card {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] :
    chromaticNumber Y ≤ Fintype.card Y.Carrier :=
  chromaticNumber_le_of_homomorphic Y (homomorphic_completePatternStructure_card Y)

/-- For any nonempty finite $\sigma$-structure $\mathbf{Y}$, $1 \le \chi(\mathbf{Y})$. -/
theorem chromaticNumber_pos {σ : RelSignature} (Y : RelStructure σ)
    [Finite Y.Carrier] [Nonempty Y.Carrier] :
    1 ≤ chromaticNumber Y := by
  by_contra hlt
  have hzero : chromaticNumber Y = 0 := by omega
  have hhom := homomorphic_completePatternStructure_chromaticNumber Y
  rw [hzero] at hhom
  rcases hhom with ⟨f⟩
  exact Fin.elim0 (f (Classical.arbitrary Y.Carrier))

/-! ## Section 2: Pattern Preservation under Quantum Structures (Proposition 25) -/

/-- On a nontrivial Hilbert space $H$, the deterministic point-mass map
`PVM.single H : U → PVM H U` is injective. -/
theorem PVM.single_injective (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H] {U : Type*} [Fintype U] [DecidableEq U] :
    Function.Injective (PVM.single H : U → PVM H U) := by
  intro u₁ u₂ hEq
  have h1 : (PVM.single H u₁).E u₁ = (PVM.single H u₂).E u₁ := by rw [hEq]
  simp only [PVM.single_apply, ↓reduceIte] at h1
  split_ifs at h1 with h
  · exact h
  · exact (one_ne_zero h1).elim

/-- If $F \in \mathrm{PVM}_{\mathbb{H}}(Y^r)$ witnesses
$(\mathcal{E}^{(1)}, \dots, \mathcal{E}^{(r)}) \in R^{\mathbf{Y}^{\mathbb{H}}}$ and
$F_{\mathbf{y}} \neq 0$, then $\mathbf{y} \in R^{\mathbf{Y}}$ and
$\pi_{\mathcal{E}} \preceq \pi_{\mathbf{y}}$ (i.e.,
$\mathcal{E}^{(i)} = \mathcal{E}^{(j)} \implies y_i = y_j$). -/
theorem quantumStructure_tuplePartition_le_of_ne_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {σ : RelSignature} {Y : RelStructure σ} [Fintype Y.Carrier] [DecidableEq Y.Carrier]
    {R : σ.Symbol} {E_tuple : Fin (σ.arity R) → PVM H Y.Carrier}
    {F : PVM H (Fin (σ.arity R) → Y.Carrier)}
    (hsupp : ∀ y, y ∉ Y.rel R → F.E y = 0)
    (hmarg : ∀ (i : Fin (σ.arity R)) (v : Y.Carrier),
      (E_tuple i).E v = ∑ z : Fin (σ.arity R) → Y.Carrier with z i = v, F.E z)
    {y : Fin (σ.arity R) → Y.Carrier} (hy_ne : F.E y ≠ 0) :
    y ∈ Y.rel R ∧ tuplePartition E_tuple ≤ tuplePartition y := by
  have hy_mem : y ∈ Y.rel R := by
    by_contra hnot
    exact hy_ne (hsupp y hnot)
  refine ⟨hy_mem, fun i j hEij => ?_⟩
  have hmul : ∀ (k : Fin (σ.arity R)) (v : Y.Carrier),
      (E_tuple k).E v * F.E y = if y k = v then F.E y else 0 := by
    intro k v
    rw [hmarg k v, Finset.sum_mul]
    split_ifs with hyk
    · rw [Finset.sum_eq_single y]
      · exact F.mul_self y
      · intro z _ hzy
        exact F.mul_eq_zero hzy
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyk⟩)).elim
    · refine Finset.sum_eq_zero fun z hz => F.mul_eq_zero ?_
      rintro rfl
      exact hyk (Finset.mem_filter.mp hz).2
  have h1 : (E_tuple i).E (y i) * F.E y = (E_tuple j).E (y i) * F.E y := by rw [hEij]
  rw [hmul i (y i), ite_eq_left_iff.mpr (fun h => (h rfl).elim), hmul j (y i)] at h1
  split_ifs at h1 with hyj
  · exact hyj.symm
  · exact (hy_ne h1).elim

/-- If $F \in \mathrm{PVM}_{\mathbb{H}}(Y^r)$ witnesses
$(\mathcal{E}^{(1)}, \dots, \mathcal{E}^{(r)}) \in R^{\mathbf{Y}^{\mathbb{H}}}$ and
$E^{(i_0)}_{s_0} \neq 0$, then there exists $\mathbf{y} \in R^{\mathbf{Y}}$ such that
$y_{i_0} = s_0$ and $\pi_{\mathcal{E}} \preceq \pi_{\mathbf{y}}$. -/
theorem exists_rel_tuple_of_quantumStructure_projector_ne_zero
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {σ : RelSignature} {Y : RelStructure σ} [Fintype Y.Carrier] [DecidableEq Y.Carrier]
    {R : σ.Symbol} {E_tuple : Fin (σ.arity R) → PVM H Y.Carrier}
    (hE : E_tuple ∈ (quantumStructure H Y).rel R)
    (i₀ : Fin (σ.arity R)) (s₀ : Y.Carrier) (hne : (E_tuple i₀).E s₀ ≠ 0) :
    ∃ y ∈ Y.rel R, y i₀ = s₀ ∧ tuplePartition E_tuple ≤ tuplePartition y := by
  rcases hE with ⟨F, hsupp, hmarg⟩
  have hsum_ne : (∑ z : Fin (σ.arity R) → Y.Carrier with z i₀ = s₀, F.E z) ≠ 0 := by
    rwa [← hmarg i₀ s₀]
  obtain ⟨y, hy_filt, hy_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  have hy_i₀ : y i₀ = s₀ := (Finset.mem_filter.mp hy_filt).2
  obtain ⟨hy_rel, hle⟩ := quantumStructure_tuplePartition_le_of_ne_zero hsupp hmarg hy_ne
  exact ⟨y, hy_rel, hy_i₀, hle⟩

/-- **Pattern preservation under quantum structures**: for any finite $\sigma$-structure
$\mathbf{Y}$ and any nontrivial finite-dimensional complex Hilbert space $H$,
$\mathrm{ptn}(\mathbf{Y}^{\mathbb{H}}) = \mathrm{ptn}(\mathbf{Y})$. -/
theorem prop_pattern_preservation_under_quantum
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H]
    {σ : RelSignature} (Y : RelStructure σ) [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    structurePattern (quantumStructure H Y) = structurePattern Y := by
  funext R
  refine Set.Subset.antisymm ?_
    (structurePattern_mono_of_homomorphic (homomorphic_to_quantumStructure H Y) R)
  rintro π ⟨E_tuple, hE, hπE⟩
  rcases hE with ⟨F, hsupp, hmarg⟩
  obtain ⟨y, hy_ne⟩ := F.exists_ne_zero
  obtain ⟨hy_rel, hEy⟩ := quantumStructure_tuplePartition_le_of_ne_zero hsupp hmarg hy_ne
  exact ⟨y, hy_rel, hπE.trans hEy⟩

/-! ## Section 3: Pattern-Preserving Quantum Colourings (Proposition 22) -/

section PVMToCLMBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {d : ℕ}

/-- Conjugate a linear operator $T : H \to_{\mathbb{C}} H$ by a linear isometry equivalence
$e : H \simeq_{\mathbb{C}} \mathbb{C}^d$ and view the result as a continuous linear operator on
`EuclideanSpace ℂ (Fin d)`. -/
@[expose] noncomputable def conjCLM (e : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) (T : H →ₗ[ℂ] H) :
    EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d) :=
  (e.toLinearMap.comp (T.comp e.symm.toLinearMap)).toContinuousLinearMap

@[simp]
lemma conjCLM_apply (e : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) (T : H →ₗ[ℂ] H)
    (x : EuclideanSpace ℂ (Fin d)) :
    conjCLM e T x = e (T (e.symm x)) := rfl

lemma conjCLM_injective (e : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    Function.Injective (conjCLM e) := by
  intro T₁ T₂ hEq
  ext z
  have h1 : conjCLM e T₁ (e z) = conjCLM e T₂ (e z) := DFunLike.congr_fun hEq (e z)
  simp only [conjCLM_apply, LinearIsometryEquiv.symm_apply_apply,
    EmbeddingLike.apply_eq_iff_eq] at h1
  exact h1

lemma conjCLM_comp (e : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) (T₁ T₂ : H →ₗ[ℂ] H) :
    (conjCLM e T₁).comp (conjCLM e T₂) = conjCLM e (T₁ * T₂) := by
  ext x
  simp [conjCLM_apply]

lemma conjCLM_mul (e : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) (T₁ T₂ : H →ₗ[ℂ] H) :
    conjCLM e (T₁ * T₂) = conjCLM e T₁ * conjCLM e T₂ :=
  (conjCLM_comp e T₁ T₂).symm

lemma conjCLM_commute (e : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) {T₁ T₂ : H →ₗ[ℂ] H}
    (h : Commute T₁ T₂) :
    Commute (conjCLM e T₁) (conjCLM e T₂) := by
  rw [Commute, SemiconjBy, ← conjCLM_mul, ← conjCLM_mul, h.eq]

lemma isOrthogonalProj_conjCLM [FiniteDimensional ℂ H]
    (e : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) {T : H →ₗ[ℂ] H}
    (hT : IsStarProjection T) :
    IsOrthogonalProj (conjCLM e T) := by
  have hTsym : T.IsSymmetric :=
    (LinearMap.isStarProjection_iff_isSymmetricProjection.mp hT).isPositive.isSymmetric
  rw [isOrthogonalProj_iff]
  refine ⟨?_, fun x y => ?_⟩
  · rw [conjCLM_comp, hT.isIdempotentElem.eq]
  · calc
      ⟪conjCLM e T x, y⟫_ℂ = ⟪e (T (e.symm x)), e (e.symm y)⟫_ℂ := by simp
      _ = ⟪T (e.symm x), e.symm y⟫_ℂ := e.inner_map_map _ _
      _ = ⟪e.symm x, T (e.symm y)⟫_ℂ := hTsym (e.symm x) (e.symm y)
      _ = ⟪e (e.symm x), e (T (e.symm y))⟫_ℂ := (e.inner_map_map _ _).symm
      _ = ⟪x, conjCLM e T y⟫_ℂ := by simp

/-- Transport a `PVM H S` along $e : H \simeq_{\mathbb{C}} \mathbb{C}^d$ and an outcome equivalence
$e_S : S \simeq \mathrm{Fin}\,|S|$ to a `Type 0`-indexed continuous-operator family
`Fin (Fintype.card S) → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d))`. -/
@[expose] noncomputable def PVM.toCLMFamily [FiniteDimensional ℂ H] {S : Type*} [Fintype S]
    (e : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) (P : PVM H S) :
    Fin (Fintype.card S) → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :=
  fun k => conjCLM e (P.E ((Fintype.equivFin S).symm k))

lemma PVM.isPVMFamily_toCLMFamily [FiniteDimensional ℂ H] {S : Type*} [Fintype S]
    (e : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) (P : PVM H S) :
    IsPVMFamily (P.toCLMFamily e) := by
  rw [isPVMFamily_iff]
  refine ⟨fun k => isOrthogonalProj_conjCLM e (P.isStarProjection _),
    ContinuousLinearMap.ext fun x => ?_⟩
  change (∑ k : Fin (Fintype.card S), conjCLM e (P.E ((Fintype.equivFin S).symm k))) x = x
  rw [_root_.sum_apply]
  have hsum : (∑ k : Fin (Fintype.card S), P.E ((Fintype.equivFin S).symm k)) = 1 := by
    rw [Equiv.sum_comp (Fintype.equivFin S).symm P.E]
    exact P.sum_eq_one
  simp only [conjCLM_apply, ← map_sum, ← LinearMap.sum_apply, hsum,
    one_apply_eq_self, LinearIsometryEquiv.apply_symm_apply]

lemma PVM.toCLMFamily_injective [FiniteDimensional ℂ H] {S : Type*} [Fintype S]
    (e : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d)) :
    Function.Injective (PVM.toCLMFamily e : PVM H S → _) := by
  intro P₁ P₂ hEq
  ext s : 2
  have hk := congr_fun hEq (Fintype.equivFin S s)
  dsimp [PVM.toCLMFamily] at hk
  rw [(Fintype.equivFin S).symm_apply_apply s] at hk
  exact conjCLM_injective e hk

end PVMToCLMBridge

/-- Totalized threshold function agreeing with `pvmThreshold d` for $d \ge 1$ and strictly less
than $1$ for all $d \in \mathbb{N}$. -/
noncomputable def quThreshold (d : ℕ) : ℝ :=
  if 1 ≤ d then pvmThreshold d else 0

lemma quThreshold_eq_pvmThreshold {d : ℕ} (hd : 1 ≤ d) :
    quThreshold d = pvmThreshold d :=
  ite_eq_left_iff.mpr fun h => (h hd).elim

lemma quThreshold_lt_one (d : ℕ) : quThreshold d < 1 := by
  unfold quThreshold
  split_ifs with hd
  · exact pvmThreshold_lt_one hd
  · norm_num

/-- Chosen finite indicator family $\mathcal{B}_d$ of orthonormal bases of
`EuclideanSpace ℂ (Fin d)` from `lem_compactness_Ud` at threshold `quThreshold d`. -/
noncomputable def quBasisFinset (d : ℕ) :
    Finset (OrthonormalBasis (Fin d) ℂ (EuclideanSpace ℂ (Fin d))) :=
  Classical.choose (lem_compactness_Ud.{0} d (quThreshold_lt_one d))

lemma quBasisFinset_spec (d : ℕ) (S : Type*) [Fintype S]
    (E : S → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)))
    (hE : IsPVMFamily E) :
    ∃ v ∈ quBasisFinset d, ∃ τ : Fin d → S, ∀ j : Fin d, quThreshold d < ‖E (τ j) (v j)‖ := by
  let e : S ≃ Fin (Fintype.card S) := Fintype.equivFin S
  let E' : Fin (Fintype.card S) → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :=
    fun k => E (e.symm k)
  rw [isPVMFamily_iff] at hE
  have hE' : IsPVMFamily E' := by
    rw [isPVMFamily_iff]
    refine ⟨fun k => hE.1 (e.symm k), ?_⟩
    rw [← hE.2]
    exact Equiv.sum_comp e.symm E
  obtain ⟨v, hv, τ', hgt⟩ :=
    Classical.choose_spec (lem_compactness_Ud.{0} d (quThreshold_lt_one d)) (Fin (Fintype.card S))
      E' hE'
  exact ⟨v, hv, fun j => e.symm (τ' j), hgt⟩

/-- For every dimension $d \in \mathbb{N}$, the indicator basis family `quBasisFinset d` is
nonempty. -/
theorem quBasisFinset_nonempty (d : ℕ) : (quBasisFinset d).Nonempty := by
  let E : Unit → (EuclideanSpace ℂ (Fin d) →L[ℂ] EuclideanSpace ℂ (Fin d)) :=
    fun _ => ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin d))
  have hE : IsPVMFamily E := by
    rw [isPVMFamily_iff]
    refine ⟨fun _ => (isOrthogonalProj_iff _).mpr ⟨rfl, fun _ _ => rfl⟩, ?_⟩
    simp [E]
  obtain ⟨v, hv, _⟩ := quBasisFinset_spec d Unit E hE
  exact ⟨v, hv⟩

/-- The universal dimension-dependent basis-indicator count $f(d) = |\mathcal{B}_d|$ appearing in
Proposition 22 and Remark 27. -/
@[expose] noncomputable def quColoringFactor (d : ℕ) : ℕ :=
  (quBasisFinset d).card

/-- For every $d \in \mathbb{N}$, $1 \le f(d)$. -/
theorem quColoringFactor_pos (d : ℕ) : 1 ≤ quColoringFactor d :=
  Finset.card_pos.mpr (quBasisFinset_nonempty d)

instance instNeZeroQuColoringFactor (d : ℕ) : NeZero (quColoringFactor d) :=
  ⟨Nat.ne_of_gt (quColoringFactor_pos d)⟩

/-- Helper constructing a pattern-preserving homomorphism
$\vartheta : \mathbf{Y}^{\mathbb{H}} \to \mathbf{K}_{m, \mathrm{ptn}(\mathbf{Y})}$ with
$m = |Y|^d \cdot f(d)$ given a linear isometry equivalence
$e : H \simeq_{\mathbb{C}} \mathbb{C}^d$ ($d \ge 1$). -/
noncomputable def homQuantumToCompleteOfEquiv
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {d : ℕ} (hd : 1 ≤ d) (e : H ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin d))
    {σ : RelSignature} (Y : RelStructure σ) [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    {ϑ : Hom (quantumStructure H Y)
        (completePatternStructure ((Fintype.card Y.Carrier) ^ d * quColoringFactor d)
          (structurePattern Y)) //
      ∀ (R : σ.Symbol) (E_tuple : Fin (σ.arity R) → PVM H Y.Carrier),
        E_tuple ∈ (quantumStructure H Y).rel R →
        tuplePartition (ϑ ∘ E_tuple) = tuplePartition E_tuple} := by
  classical
  have hNontriv : Nontrivial H :=
    ⟨⟨0, e.symm (WithLp.toLp 2 fun _ : Fin d => (1 : ℂ)), fun h => by
      have h0 : (0 : ℂ) = 1 := by
        simpa using congr_arg (fun v => (e v).ofLp ⟨0, hd⟩) h
      exact zero_ne_one h0⟩⟩
  let nY := Fintype.card Y.Carrier
  let m := nY ^ d * quColoringFactor d
  have hcard : Fintype.card ((Fin d → Fin nY) × quBasisFinset d) = Fintype.card (Fin m) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, Fintype.card_fin]
    rfl
  let enc : ((Fin d → Fin nY) × quBasisFinset d) ≃ Fin m := Fintype.equivOfCardEq hcard
  have hex_pair (P : PVM H Y.Carrier) :
      ∃ p : (Fin d → Fin nY) × quBasisFinset d,
        ∀ j : Fin d, pvmThreshold d < ‖P.toCLMFamily e (p.1 j) (p.2.1 j)‖ := by
    obtain ⟨v, hv, τ, hgt⟩ :=
      quBasisFinset_spec d (Fin nY) (P.toCLMFamily e) (P.isPVMFamily_toCLMFamily e)
    refine ⟨(τ, ⟨v, hv⟩), fun j => ?_⟩
    simpa [quThreshold_eq_pvmThreshold hd] using hgt j
  let toFun (P : PVM H Y.Carrier) : Fin m := enc (Classical.choose (hex_pair P))
  have hptn : ∀ (R : σ.Symbol) (E_tuple : Fin (σ.arity R) → PVM H Y.Carrier),
      E_tuple ∈ (quantumStructure H Y).rel R →
      tuplePartition (toFun ∘ E_tuple) = tuplePartition E_tuple := by
    intro R E_tuple hE
    refine le_antisymm (fun i j hEq => ?_) (tuplePartition_le_comp toFun E_tuple)
    have hpair_eq : Classical.choose (hex_pair (E_tuple i)) =
        Classical.choose (hex_pair (E_tuple j)) := enc.injective hEq
    set p := Classical.choose (hex_pair (E_tuple i))
    have hi_spec : ∀ k : Fin d,
        pvmThreshold d < ‖(E_tuple i).toCLMFamily e (p.1 k) (p.2.1 k)‖ :=
      Classical.choose_spec (hex_pair (E_tuple i))
    have hj_spec : ∀ k : Fin d,
        pvmThreshold d < ‖(E_tuple j).toCLMFamily e (p.1 k) (p.2.1 k)‖ := by
      simpa [← hpair_eq] using Classical.choose_spec (hex_pair (E_tuple j))
    have hcomm : ∀ k₁ k₂ : Fin nY,
        Commute ((E_tuple i).toCLMFamily e k₁) ((E_tuple j).toCLMFamily e k₂) :=
      fun k₁ k₂ => conjCLM_commute e (quantumStructure_rel_commute hE i j _ _)
    have hfam_eq : (E_tuple i).toCLMFamily e = (E_tuple j).toCLMFamily e :=
      (lem_close_PVMs_means_equal hd ((E_tuple i).isPVMFamily_toCLMFamily e)
        ((E_tuple j).isPVMFamily_toCLMFamily e) hcomm).mpr
        ⟨p.2.1, p.1, fun k => ⟨hi_spec k, hj_spec k⟩⟩
    exact PVM.toCLMFamily_injective e hfam_eq
  refine ⟨⟨toFun, fun R E_tuple hE => ?_⟩, hptn⟩
  rw [mem_completePatternStructure_rel_iff]
  have hmem : tuplePartition E_tuple ∈ structurePattern Y R := by
    rw [← @prop_pattern_preservation_under_quantum H _ _ _ hNontriv _ Y _ _]
    exact tuplePartition_mem_structurePattern hE
  exact ⟨tuplePartition E_tuple, hmem, (hptn R E_tuple hE).le⟩

/-- Pattern-preserving homomorphism
$\vartheta : \mathbf{Y}^{\mathbb{C}^d} \to \mathbf{K}_{m, \mathrm{ptn}(\mathbf{Y})}$ with
$m = |Y|^d \cdot f(d)$ for $d \ge 1$. -/
noncomputable def hom_quantumStructure_to_completePatternStructure
    {d : ℕ} (hd : 1 ≤ d) {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    Hom (quantumStructure (EuclideanSpace ℂ (Fin d)) Y)
      (completePatternStructure ((Fintype.card Y.Carrier) ^ d * quColoringFactor d)
        (structurePattern Y)) :=
  (homQuantumToCompleteOfEquiv hd (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin d))) Y).1

/-- The homomorphism `hom_quantumStructure_to_completePatternStructure` preserves tuple equality
patterns: $\pi_{\vartheta \circ \mathcal{E}} = \pi_{\mathcal{E}}$ for every $R \in \sigma$ and
every $\mathcal{E} \in R^{\mathbf{Y}^{\mathbb{C}^d}}$. -/
theorem hom_quantumStructure_to_completePatternStructure_tuplePartition
    {d : ℕ} (hd : 1 ≤ d) {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] [DecidableEq Y.Carrier]
    (R : σ.Symbol) (E_tuple : Fin (σ.arity R) → PVM (EuclideanSpace ℂ (Fin d)) Y.Carrier)
    (hE : E_tuple ∈ (quantumStructure (EuclideanSpace ℂ (Fin d)) Y).rel R) :
    tuplePartition (hom_quantumStructure_to_completePatternStructure hd Y ∘ E_tuple) =
      tuplePartition E_tuple :=
  (homQuantumToCompleteOfEquiv hd (LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin d))) Y).2
    R E_tuple hE

/-- For every $d \ge 1$ and every finite $\sigma$-structure $\mathbf{Y}$,
$\mathbf{Y}^{\mathbb{C}^d} \to \mathbf{K}_{m, \mathrm{ptn}(\mathbf{Y})}$ with
$m = |Y|^d \cdot f(d)$. -/
theorem prop_QU_coloring_separable_structures_general
    {d : ℕ} (hd : 1 ≤ d) {σ : RelSignature} (Y : RelStructure σ)
    [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    Homomorphic (quantumStructure (EuclideanSpace ℂ (Fin d)) Y)
      (completePatternStructure ((Fintype.card Y.Carrier) ^ d * quColoringFactor d)
        (structurePattern Y)) :=
  ⟨hom_quantumStructure_to_completePatternStructure hd Y⟩

/-- General Hilbert-space version of `hom_quantumStructure_to_completePatternStructure`: for any
nontrivial finite-dimensional complex Hilbert space $H$ of dimension
$d = \dim_{\mathbb{C}}(H)$, there exists a pattern-preserving homomorphism
$\vartheta : \mathbf{Y}^{\mathbb{H}} \to \mathbf{K}_{m, \mathrm{ptn}(\mathbf{Y})}$ with
$m = |Y|^d \cdot f(d)$. -/
noncomputable def hom_quantumStructure_to_completePatternStructure_hilbert
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H]
    {σ : RelSignature} (Y : RelStructure σ) [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    {ϑ : Hom (quantumStructure H Y)
        (completePatternStructure
          ((Fintype.card Y.Carrier) ^ (Module.finrank ℂ H) *
            quColoringFactor (Module.finrank ℂ H))
          (structurePattern Y)) //
      ∀ (R : σ.Symbol) (E_tuple : Fin (σ.arity R) → PVM H Y.Carrier),
        E_tuple ∈ (quantumStructure H Y).rel R →
        tuplePartition (ϑ ∘ E_tuple) = tuplePartition E_tuple} :=
  homQuantumToCompleteOfEquiv Module.finrank_pos (stdOrthonormalBasis ℂ H).repr Y

/-- For any nontrivial finite-dimensional complex Hilbert space $H$ of dimension
$d = \dim_{\mathbb{C}}(H)$ and any finite $\sigma$-structure $\mathbf{Y}$,
$\mathbf{Y}^{\mathbb{H}} \to \mathbf{K}_{m, \mathrm{ptn}(\mathbf{Y})}$ with
$m = |Y|^d \cdot f(d)$. -/
theorem homomorphic_quantumStructure_completePatternStructure_hilbert
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H]
    {σ : RelSignature} (Y : RelStructure σ) [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    Homomorphic (quantumStructure H Y)
      (completePatternStructure
        ((Fintype.card Y.Carrier) ^ (Module.finrank ℂ H) *
          quColoringFactor (Module.finrank ℂ H))
        (structurePattern Y)) :=
  ⟨(hom_quantumStructure_to_completePatternStructure_hilbert H Y).1⟩

/-! ## Section 4: Embedding Complete Pattern Structures in Alice Powers (Proposition 26) -/

/-- Given a tuple $y : \mathrm{Fin}\,r \to Y$ in a nonempty type $Y$ and $n \in \mathbb{N}$, there
exists an $n \times m$ matrix $M$ over $Y$ with $m = \mathrm{coveringMatrixCols}(\max 1 r, r, n)$
such that for every $a : \mathrm{Fin}\,r \to \mathrm{Fin}\,n$ satisfying
$\pi_{\mathbf{a}} \preceq \pi_{\mathbf{y}}$, some column of $M$ restricted to rows $\mathbf{a}$
equals $\mathbf{y}$. -/
private lemma exists_tuple_covering_matrix {Y : Type*} [Nonempty Y] {r : ℕ}
    (n : ℕ) (y : Fin r → Y) :
    ∃ M : Fin n → Fin (coveringMatrixCols (max 1 r) r n) → Y,
      ∀ a : Fin r → Fin n, tuplePartition a ≤ tuplePartition y →
        ∃ j : Fin (coveringMatrixCols (max 1 r) r n), ∀ i : Fin r, M (a i) j = y i := by
  classical
  have hmax_pos : 0 < max 1 r := Nat.pos_of_ne_zero (by omega)
  have : Nonempty (Fin (max 1 r)) := ⟨⟨0, hmax_pos⟩⟩
  obtain ⟨M₀, hM₀⟩ := thm_covering_matrix n r (Fin (max 1 r))
  let M₀' : Fin n → Fin (coveringMatrixCols (max 1 r) r n) → Fin (max 1 r) :=
    fun row col => M₀ row (Fin.cast (by simp) col)
  let B (i : Fin r) : Finset (Fin r) := Finset.univ.filter (fun k : Fin r => y k = y i)
  have hmem_B (i : Fin r) : i ∈ B i := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  let rep (i : Fin r) : Fin r := (B i).min' ⟨i, hmem_B i⟩
  have hrep_eq (i : Fin r) : y (rep i) = y i :=
    (Finset.mem_filter.mp ((B i).min'_mem ⟨i, hmem_B i⟩)).2
  have hrep_congr {i₁ i₂ : Fin r} (h : y i₁ = y i₂) : rep i₁ = rep i₂ := by
    have hB : B i₁ = B i₂ := by ext k; simp [B, h]
    dsimp [rep]
    congr 1
  let decode (k : Fin (max 1 r)) : Y :=
    if hk : k.1 < r then y ⟨k.1, hk⟩ else Classical.arbitrary Y
  let M : Fin n → Fin (coveringMatrixCols (max 1 r) r n) → Y :=
    fun row col => decode (M₀' row col)
  refine ⟨M, fun a ha => ?_⟩
  let x : Fin r → Fin (max 1 r) := fun i => Fin.castLE (le_max_right 1 r) (rep i)
  have hcompat : ∀ i₁ i₂ : Fin r, a i₁ = a i₂ → x i₁ = x i₂ :=
    fun i₁ i₂ hij => congr_arg (Fin.castLE (le_max_right 1 r)) (hrep_congr (ha hij))
  obtain ⟨j₀, hj₀⟩ := (isCoveringMatrix_iff r M₀).mp hM₀ a x hcompat
  let j : Fin (coveringMatrixCols (max 1 r) r n) := Fin.cast (by simp) j₀
  refine ⟨j, fun i => ?_⟩
  have hM₀_eq : M₀' (a i) j = x i := by
    dsimp [M₀', j]
    exact hj₀ i
  dsimp [M]
  rw [hM₀_eq]
  dsimp [decode, x]
  rw [ite_eq_left_iff.mpr fun h => (h (rep i).2).elim]
  exact hrep_eq i

/-- The total column count
$k = \sum_{R \in \sigma} |\mathrm{ptn}(\mathbf{Y})_R| \cdot
\mathrm{coveringMatrixCols}(\max 1\,\mathrm{ar}(R), \mathrm{ar}(R), n)$
used to embed $\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})}$ into $\mathbf{Y}^{\to k}$. -/
@[expose] noncomputable def aliceCliqueBound (σ : RelSignature) [Fintype σ.Symbol]
    (Y : RelStructure σ) (n : ℕ) : ℕ := by
  classical
  exact ∑ R : σ.Symbol,
    (structurePattern Y R).toFinset.card *
      coveringMatrixCols (max 1 (σ.arity R)) (σ.arity R) n

/-- If at least one relation $R^{\mathbf{Y}}$ of $\mathbf{Y}$ is nonempty, then
$1 \le \mathrm{aliceCliqueBound}(\sigma, \mathbf{Y}, n)$. -/
theorem aliceCliqueBound_pos_of_exists_nonempty (σ : RelSignature) [Fintype σ.Symbol]
    (Y : RelStructure σ) (n : ℕ) (hne : ∃ R : σ.Symbol, (Y.rel R).Nonempty) :
    1 ≤ aliceCliqueBound σ Y n := by
  classical
  rcases hne with ⟨R₀, y₀, hy₀⟩
  unfold aliceCliqueBound
  have hmem : tuplePartition y₀ ∈ (structurePattern Y R₀).toFinset :=
    Set.mem_toFinset.mpr (tuplePartition_mem_structurePattern hy₀)
  have hcard_pos : 1 ≤ (structurePattern Y R₀).toFinset.card :=
    Finset.card_pos.mpr ⟨tuplePartition y₀, hmem⟩
  have hcols_pos : 1 ≤ coveringMatrixCols (max 1 (σ.arity R₀)) (σ.arity R₀) n :=
    coveringMatrixCols_pos _ _ _
  let f (R : σ.Symbol) : ℕ :=
    (structurePattern Y R).toFinset.card *
      coveringMatrixCols (max 1 (σ.arity R)) (σ.arity R) n
  have hterm_pos : 1 ≤ f R₀ := Nat.mul_pos hcard_pos hcols_pos
  exact le_trans hterm_pos (Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ R₀))

/-- Exact form of **Proposition 26**: for any $\sigma$-structure $\mathbf{Y}$ with nonempty carrier
over a finite signature $\sigma$ and any $n \in \mathbb{N}$,
$\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})} \to \mathbf{Y}^{\to k}$ holds with
$k = \mathrm{aliceCliqueBound}(\sigma, \mathbf{Y}, n)$ whenever $\mathbf{Y}$ has at least one
nonempty relation (and with $k = \max 1\,(\mathrm{aliceCliqueBound}(\sigma, \mathbf{Y}, n))$
unconditionally). -/
theorem prop_any_cliques_in_Alice_exact (σ : RelSignature) [Fintype σ.Symbol]
    (Y : RelStructure σ) [Nonempty Y.Carrier] (n : ℕ) :
    Homomorphic (completePatternStructure n (structurePattern Y))
      (alicePower (max 1 (aliceCliqueBound σ Y n)) Y) := by
  classical
  by_cases hne : ∃ R : σ.Symbol, (Y.rel R).Nonempty
  · have hk_pos : 1 ≤ aliceCliqueBound σ Y n :=
      aliceCliqueBound_pos_of_exists_nonempty σ Y n hne
    have hmax_eq : max 1 (aliceCliqueBound σ Y n) = aliceCliqueBound σ Y n :=
      Nat.max_eq_right hk_pos
    rw [hmax_eq]
    let P_fin (R : σ.Symbol) : Finset (Setoid (Fin (σ.arity R))) := (structurePattern Y R).toFinset
    let m_R (R : σ.Symbol) : ℕ := coveringMatrixCols (max 1 (σ.arity R)) (σ.arity R) n
    let ColIdx := Σ R : σ.Symbol, P_fin R × Fin (m_R R)
    have hcard_col : Fintype.card ColIdx = aliceCliqueBound σ Y n := by
      dsimp [ColIdx, aliceCliqueBound, P_fin, m_R]
      rw [Fintype.card_sigma]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    let eCol : ColIdx ≃ Fin (aliceCliqueBound σ Y n) :=
      (Fintype.equivFin ColIdx).trans (finCongr hcard_col)
    have hex_wit (R : σ.Symbol) (π : P_fin R) :
        ∃ y ∈ Y.rel R, π.1 ≤ tuplePartition y :=
      (mem_structurePattern_iff Y R π.1).mp (Set.mem_toFinset.mp π.2)
    let y_wit (R : σ.Symbol) (π : P_fin R) : Fin (σ.arity R) → Y.Carrier :=
      Classical.choose (hex_wit R π)
    have hy_wit_rel (R : σ.Symbol) (π : P_fin R) : y_wit R π ∈ Y.rel R :=
      (Classical.choose_spec (hex_wit R π)).1
    have hy_wit_le (R : σ.Symbol) (π : P_fin R) : π.1 ≤ tuplePartition (y_wit R π) :=
      (Classical.choose_spec (hex_wit R π)).2
    let M_wit (R : σ.Symbol) (π : P_fin R) : Fin n → Fin (m_R R) → Y.Carrier :=
      Classical.choose (exists_tuple_covering_matrix n (y_wit R π))
    have hM_wit (R : σ.Symbol) (π : P_fin R) (a : Fin (σ.arity R) → Fin n)
        (ha : tuplePartition a ≤ tuplePartition (y_wit R π)) :
        ∃ j : Fin (m_R R), ∀ i : Fin (σ.arity R), M_wit R π (a i) j = y_wit R π i :=
      Classical.choose_spec (exists_tuple_covering_matrix n (y_wit R π)) a ha
    refine ⟨⟨fun (row : Fin n) (col : Fin (aliceCliqueBound σ Y n)) =>
      let idx := eCol.symm col
      M_wit idx.1 idx.2.1 row idx.2.2, fun R a ha => ?_⟩⟩
    rw [mem_completePatternStructure_rel_iff] at ha
    rcases ha with ⟨π, hπ, haπ⟩
    let π_sub : P_fin R := ⟨π, Set.mem_toFinset.mpr hπ⟩
    obtain ⟨j, hj⟩ := hM_wit R π_sub a (haπ.trans (hy_wit_le R π_sub))
    refine ⟨eCol ⟨R, π_sub, j⟩, ?_⟩
    have heq : (fun i : Fin (σ.arity R) =>
        (let idx := eCol.symm (eCol ⟨R, π_sub, j⟩); M_wit idx.1 idx.2.1 (a i) idx.2.2)) =
        y_wit R π_sub := by
      funext i
      dsimp only
      rw [eCol.symm_apply_apply]
      exact hj i
    change (fun i : Fin (σ.arity R) =>
      (let idx := eCol.symm (eCol ⟨R, π_sub, j⟩); M_wit idx.1 idx.2.1 (a i) idx.2.2)) ∈ Y.rel R
    rw [heq]
    exact hy_wit_rel R π_sub
  · push Not at hne
    refine ⟨⟨fun _ _ => Classical.arbitrary Y.Carrier, fun R a ha => ?_⟩⟩
    rw [mem_completePatternStructure_structurePattern_iff] at ha
    rcases ha with ⟨y, hy, _⟩
    exact ((Set.eq_empty_iff_forall_notMem.mp (hne R)) y hy).elim

/-- **Embedding complete pattern structures in Alice powers**: for any $\sigma$-structure
$\mathbf{Y}$ with nonempty carrier over a finite signature $\sigma$ and any $n \in \mathbb{N}$,
there exists $k \in \mathbb{N}$ with
$1 \le k \le \max 1\,(\mathrm{aliceCliqueBound}(\sigma, \mathbf{Y}, n))$
such that $\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})} \to \mathbf{Y}^{\to k}$. -/
theorem prop_any_cliques_in_Alice (σ : RelSignature) [Fintype σ.Symbol]
    (Y : RelStructure σ) [Nonempty Y.Carrier] (n : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ k ≤ max 1 (aliceCliqueBound σ Y n) ∧
      Homomorphic (completePatternStructure n (structurePattern Y)) (alicePower k Y) :=
  ⟨max 1 (aliceCliqueBound σ Y n), le_max_left 1 _, le_rfl, prop_any_cliques_in_Alice_exact σ Y n⟩

/-! ## Section 5: Theorems 3 & 5 — Classical Simulation of General Quantum CSP Strategies -/

/-- When $Y$ is empty and $H$ is nontrivial, $\mathrm{PVM}_{\mathbb{H}}(Y)$ is empty. -/
lemma isEmpty_pvm_of_isEmpty (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H] (U : Type*) [Fintype U] [IsEmpty U] :
    IsEmpty (PVM H U) := by
  refine ⟨fun P => ?_⟩
  have h := P.exists_ne_zero
  rcases h with ⟨u, _⟩
  exact IsEmpty.false u

/-- Explicit bound form of **Theorem 3** (matching Remark 27): for any finite
$\sigma$-structure $\mathbf{Y}$ over a finite signature $\sigma$ and any nontrivial
finite-dimensional complex Hilbert space $H$ of dimension $d = \dim_{\mathbb{C}}(H)$, setting
$m = \chi(\mathbf{Y})^d \cdot f(d)$ and $k = \max 1\,(\mathrm{aliceCliqueBound}(\mathbf{Y}, m))$,
we have $\mathbf{Y}^{\mathbb{H}} \to \mathbf{Y}^{\to k}$ and
$\mathrm{CSP}^{\mathbb{H}}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\to k}(\mathbf{Y})$. -/
theorem thm_main_alice_general_explicit
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H]
    {σ : RelSignature} [Fintype σ.Symbol]
    (Y : RelStructure σ) [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    let d := Module.finrank ℂ H
    let m := (chromaticNumber Y) ^ d * quColoringFactor d
    let k := max 1 (aliceCliqueBound σ Y m)
    Homomorphic (quantumStructure H Y) (alicePower k Y) ∧
      quantumCSP H Y ⊆ GameAB k Y := by
  dsimp only
  let d := Module.finrank ℂ H
  let m := (chromaticNumber Y) ^ d * quColoringFactor d
  let k := max 1 (aliceCliqueBound σ Y m)
  have hk_ne : NeZero k := ⟨Nat.ne_of_gt (le_max_left 1 (aliceCliqueBound σ Y m))⟩
  have hhom : Homomorphic (quantumStructure H Y) (alicePower k Y) := by
    by_cases hY : Nonempty Y.Carrier
    · let K_chi := completePatternStructure (chromaticNumber Y) (structurePattern Y)
      have h1 : Homomorphic (quantumStructure H Y) (quantumStructure H K_chi) :=
        prop_YH_monadic H (homomorphic_completePatternStructure_chromaticNumber Y)
      have hcard_chi : Fintype.card K_chi.Carrier = chromaticNumber Y :=
        Fintype.card_fin (chromaticNumber Y)
      have h2 : Homomorphic (quantumStructure H K_chi)
          (completePatternStructure m (structurePattern K_chi)) := by
        have h2' := homomorphic_quantumStructure_completePatternStructure_hilbert H K_chi
        rwa [hcard_chi] at h2'
      have h3 : Homomorphic (completePatternStructure m (structurePattern K_chi))
          (completePatternStructure m (structurePattern Y)) :=
        ⟨hom_completePatternStructure_of_completePatternStructure m (chromaticNumber Y) Y⟩
      have h4 : Homomorphic (completePatternStructure m (structurePattern Y)) (alicePower k Y) :=
        prop_any_cliques_in_Alice_exact σ Y m
      exact ((h1.trans h2).trans h3).trans h4
    · rw [not_nonempty_iff] at hY
      have : IsEmpty (quantumStructure H Y).Carrier := isEmpty_pvm_of_isEmpty H Y.Carrier
      refine ⟨⟨isEmptyElim, fun R E_tuple hE => ?_⟩⟩
      rcases hE with ⟨F, hsupp, _⟩
      obtain ⟨y, hy_ne⟩ := F.exists_ne_zero
      have hy_rel : y ∈ Y.rel R := by
        by_contra hnot
        exact hy_ne (hsupp y hnot)
      refine ⟨⟨0, NeZero.pos k⟩, ?_⟩
      convert hy_rel using 1
  refine ⟨hhom, ?_⟩
  rw [quantumCSP_eq_CSP_quantumStructure, thm_algebraic_characterisation_alice_to_bob k Y]
  exact CSP_mono hhom

/-- **Theorem 3 (Alice-to-Bob Simulation of Quantum CSP Strategies)**: for every finite
$\sigma$-structure $\mathbf{Y}$ over a finite signature $\sigma$ and every nontrivial
finite-dimensional complex Hilbert space $H$, there exists $k \in \mathbb{N}$ ($1 \le k$) such that
$\mathbf{Y}^{\mathbb{H}} \to \mathbf{Y}^{\to k}$ and
$\mathrm{CSP}^{\mathbb{H}}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\to k}(\mathbf{Y})$. -/
theorem thm_main_alice_general
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H]
    {σ : RelSignature} [Finite σ.Symbol]
    (Y : RelStructure σ) [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    ∃ k : ℕ, 1 ≤ k ∧
      Homomorphic (quantumStructure H Y) (alicePower k Y) ∧
      quantumCSP H Y ⊆ GameAB k Y := by
  cases nonempty_fintype σ.Symbol
  let d := Module.finrank ℂ H
  let m := (chromaticNumber Y) ^ d * quColoringFactor d
  let k := max 1 (aliceCliqueBound σ Y m)
  exact ⟨k, le_max_left 1 _, thm_main_alice_general_explicit H Y⟩

/-- **Theorem 5 (Bob-to-Alice Simulation of Quantum CSP Strategies)**: for every finite
$\sigma$-structure $\mathbf{Y}$ and every nontrivial finite-dimensional complex Hilbert space $H$
of dimension $d = \dim_{\mathbb{C}}(H)$, there exists $k \in \mathbb{N}$ with
$k \le |Y|^{d + 1} \cdot f(d)$ such that $\mathbf{Y}^{\mathbb{H}} \to \mathbf{Y}^{\leftarrow k}$
and $\mathrm{CSP}^{\mathbb{H}}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\leftarrow k}(\mathbf{Y})$. -/
theorem thm_main_bob_general
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H]
    {σ : RelSignature} (Y : RelStructure σ) [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    ∃ k : ℕ, k ≤ (Fintype.card Y.Carrier) ^ (Module.finrank ℂ H + 1) *
        quColoringFactor (Module.finrank ℂ H) ∧
      Homomorphic (quantumStructure H Y) (bobPower k Y) ∧
      quantumCSP H Y ⊆ GameBA k Y := by
  classical
  let d := Module.finrank ℂ H
  let m := (Fintype.card Y.Carrier) ^ d * quColoringFactor d
  let k := (Fintype.card Y.Carrier) ^ (d + 1) * quColoringFactor d
  refine ⟨k, le_rfl, ?_⟩
  have hhom : Homomorphic (quantumStructure H Y) (bobPower k Y) := by
    obtain ⟨c, hc_ptn⟩ := hom_quantumStructure_to_completePatternStructure_hilbert H Y
    have hcard : Fintype.card (Fin m × Y.Carrier) = Fintype.card (Fin k) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      dsimp [m, k]
      ring
    let enc : (Fin m × Y.Carrier) ≃ Fin k := Fintype.equivOfCardEq hcard
    let sel (P : PVM H Y.Carrier) : Y.Carrier := Classical.choose P.exists_ne_zero
    have hsel_ne (P : PVM H Y.Carrier) : P.E (sel P) ≠ 0 :=
      Classical.choose_spec P.exists_ne_zero
    let hFun (P : PVM H Y.Carrier) : Fin k × Y.Carrier := (enc (c P, sel P), sel P)
    refine ⟨⟨hFun, fun R E_tuple hE msg => ?_⟩⟩
    by_cases hex : ∃ i₀ : Fin (σ.arity R), (hFun (E_tuple i₀)).1 = msg
    · rcases hex with ⟨i₀, hi₀⟩
      have hne_i₀ : (E_tuple i₀).E (sel (E_tuple i₀)) ≠ 0 := hsel_ne (E_tuple i₀)
      obtain ⟨y, hy_rel, hy_i₀, hEy⟩ :=
        exists_rel_tuple_of_quantumStructure_projector_ne_zero hE i₀ (sel (E_tuple i₀)) hne_i₀
      refine ⟨y, hy_rel, fun j hj => ?_⟩
      have hpair_eq : (c (E_tuple j), sel (E_tuple j)) = (c (E_tuple i₀), sel (E_tuple i₀)) :=
        enc.injective (hj.trans hi₀.symm)
      have hc_eq : c (E_tuple j) = c (E_tuple i₀) := congr_arg Prod.fst hpair_eq
      have hsel_eq : sel (E_tuple j) = sel (E_tuple i₀) := congr_arg Prod.snd hpair_eq
      have hE_eq : E_tuple j = E_tuple i₀ := by
        have hptn := hc_ptn R E_tuple hE
        exact (Setoid.ext_iff.mp hptn j i₀).mp hc_eq
      have hy_eq : y j = y i₀ := hEy hE_eq
      change sel (E_tuple j) = y j
      rw [hsel_eq, hy_eq, hy_i₀]
    · push Not at hex
      rcases hE with ⟨F, hsupp, _⟩
      obtain ⟨y, hy_ne⟩ := F.exists_ne_zero
      have hy_rel : y ∈ Y.rel R := by
        by_contra hnot
        exact hy_ne (hsupp y hnot)
      exact ⟨y, hy_rel, fun j hj => (hex j hj).elim⟩
  refine ⟨hhom, ?_⟩
  rw [quantumCSP_eq_CSP_quantumStructure, thm_algebraic_characterisation_bob_to_alice k Y]
  exact CSP_mono hhom

/-! ## Section 6: Appendix A — Large Complete Structures in Bob Powers -/

/-- A vertex $v \in Y$ is central in a $\sigma$-structure $\mathbf{Y}$ if for every $R \in \sigma$,
every partition $\pi \in \mathrm{ptn}(\mathbf{Y})_R$, and every equivalence class $V$ of $\pi$
(represented by $p_0 \in [\mathrm{ar}(R)]$), there exists a tuple $\mathbf{y} \in R^{\mathbf{Y}}$
such that $y_p = v$ for all $p \in V$ ($\pi.r\,p\,p_0$). -/
@[expose] def IsCentralVertex {σ : RelSignature} (Y : RelStructure σ) (v : Y.Carrier) : Prop :=
  ∀ (R : σ.Symbol) (π : Setoid (Fin (σ.arity R))),
    π ∈ structurePattern Y R →
    ∀ p₀ : Fin (σ.arity R), ∃ y ∈ Y.rel R, ∀ p : Fin (σ.arity R), π.r p p₀ → y p = v

lemma isCentralVertex_def {σ : RelSignature} (Y : RelStructure σ) (v : Y.Carrier) :
    IsCentralVertex Y v =
      ∀ (R : σ.Symbol) (π : Setoid (Fin (σ.arity R))),
        π ∈ structurePattern Y R →
        ∀ p₀ : Fin (σ.arity R), ∃ y ∈ Y.rel R, ∀ p : Fin (σ.arity R), π.r p p₀ → y p = v := rfl

@[simp, grind =]
lemma isCentralVertex_iff {σ : RelSignature} (Y : RelStructure σ) (v : Y.Carrier) :
    IsCentralVertex Y v ↔
      ∀ (R : σ.Symbol) (π : Setoid (Fin (σ.arity R))),
        π ∈ structurePattern Y R →
        ∀ p₀ : Fin (σ.arity R), ∃ y ∈ Y.rel R, ∀ p : Fin (σ.arity R), π.r p p₀ → y p = v :=
  Iff.rfl

/-- Characterization of `IsCentralVertex` directly in terms of the equality-kernel blocks of tuples
$\mathbf{y}_0 \in R^{\mathbf{Y}}$. -/
theorem isCentralVertex_iff_forall_rel {σ : RelSignature} (Y : RelStructure σ) (v : Y.Carrier) :
    IsCentralVertex Y v ↔
      ∀ (R : σ.Symbol) (y₀ : Fin (σ.arity R) → Y.Carrier), y₀ ∈ Y.rel R →
        ∀ p₀ : Fin (σ.arity R), ∃ y ∈ Y.rel R,
          ∀ p : Fin (σ.arity R), y₀ p = y₀ p₀ → y p = v := by
  refine ⟨fun h R y₀ hy₀ p₀ => h R (tuplePartition y₀)
    (tuplePartition_mem_structurePattern hy₀) p₀, fun h R π hπ p₀ => ?_⟩
  rcases hπ with ⟨y₀, hy₀, hle⟩
  obtain ⟨y, hy, hblock⟩ := h R y₀ hy₀ p₀
  exact ⟨y, hy, fun p hp => hblock p (hle hp)⟩

/-! ### Example 33: Central Vertex Not Appearing in Any Constraint of Maximal Pattern -/

/-- First constraint tuple $(0, 0, 1, 2)$ (representing $(1, 1, 2, 3)$ on $[7]$). -/
@[expose] def example33Tuple1 : Fin 4 → Fin 7 := ![0, 0, 1, 2]

/-- Second constraint tuple $(3, 4, 0, 0)$ (representing $(4, 5, 1, 1)$ on $[7]$). -/
@[expose] def example33Tuple2 : Fin 4 → Fin 7 := ![3, 4, 0, 0]

/-- Third constraint tuple $(5, 5, 6, 6)$ (representing $(6, 6, 7, 7)$ on $[7]$). -/
@[expose] def example33Tuple3 : Fin 4 → Fin 7 := ![5, 5, 6, 6]

/-- The $4$-ary relational structure on `Fin 7` with relation
$\{(0, 0, 1, 2), (3, 4, 0, 0), (5, 5, 6, 6)\}$ illustrating that a central vertex need not appear
in any constraint tuple realizing a maximal equality pattern. -/
@[expose] def example33Structure : RelStructure (nArySig 4) where
  Carrier := Fin 7
  rel _ := {example33Tuple1, example33Tuple2, example33Tuple3}

/-- Vertex `0` (representing $1 \in [7]$) is central in `example33Structure`. -/
theorem isCentralVertex_example33_zero :
    IsCentralVertex example33Structure (0 : Fin 7) := by
  refine (isCentralVertex_iff_forall_rel example33Structure (0 : Fin 7)).mpr ?_
  rintro ⟨⟩ (y₀ : Fin 4 → Fin 7) hy₀ (p₀ : Fin 4)
  have h1 : ∀ p₀ : Fin 4,
      (∀ p : Fin 4, example33Tuple1 p = example33Tuple1 p₀ → example33Tuple1 p = (0 : Fin 7)) ∨
      (∀ p : Fin 4, example33Tuple1 p = example33Tuple1 p₀ → example33Tuple2 p = (0 : Fin 7)) := by
    decide
  have h2 : ∀ p₀ : Fin 4,
      (∀ p : Fin 4, example33Tuple2 p = example33Tuple2 p₀ → example33Tuple1 p = (0 : Fin 7)) ∨
      (∀ p : Fin 4, example33Tuple2 p = example33Tuple2 p₀ → example33Tuple2 p = (0 : Fin 7)) := by
    decide
  have h3 : ∀ p₀ : Fin 4,
      (∀ p : Fin 4, example33Tuple3 p = example33Tuple3 p₀ → example33Tuple1 p = (0 : Fin 7)) ∨
      (∀ p : Fin 4, example33Tuple3 p = example33Tuple3 p₀ → example33Tuple2 p = (0 : Fin 7)) := by
    decide
  rcases hy₀ with rfl | rfl | rfl
  · rcases h1 p₀ with h | h
    · exact ⟨example33Tuple1, Or.inl rfl, h⟩
    · exact ⟨example33Tuple2, Or.inr (Or.inl rfl), h⟩
  · rcases h2 p₀ with h | h
    · exact ⟨example33Tuple1, Or.inl rfl, h⟩
    · exact ⟨example33Tuple2, Or.inr (Or.inl rfl), h⟩
  · rcases h3 p₀ with h | h
    · exact ⟨example33Tuple1, Or.inl rfl, h⟩
    · exact ⟨example33Tuple2, Or.inr (Or.inl rfl), h⟩

/-- The maximal pattern $\pi = \{\{0, 1\}, \{2, 3\}\}$ (`tuplePartition example33Tuple3`) belongs
to $\mathrm{ptn}(\mathtt{example33Structure})$, yet no constraint tuple with pattern at least as
coarse as $\pi$ contains the central vertex `0`. -/
theorem example33_zero_not_in_maximal_pattern :
    tuplePartition example33Tuple3 ∈
        structurePattern example33Structure (() : (nArySig 4).Symbol) ∧
      ¬ ∃ y ∈ example33Structure.rel (() : (nArySig 4).Symbol),
        tuplePartition example33Tuple3 ≤ tuplePartition y ∧
        ∃ p : Fin 4, y p = (0 : Fin 7) := by
  refine ⟨tuplePartition_mem_structurePattern (Or.inr (Or.inr rfl)), ?_⟩
  rintro ⟨y : Fin 4 → Fin 7, hy, hle, p : Fin 4, hp⟩
  have hle' : ∀ i j : Fin 4, example33Tuple3 i = example33Tuple3 j → y i = y j :=
    fun _ _ h => hle h
  rcases hy with rfl | rfl | rfl
  · have h23 : example33Tuple1 2 = example33Tuple1 3 := hle' 2 3 rfl
    revert h23; decide
  · have h01 : example33Tuple2 0 = example33Tuple2 1 := hle' 0 1 rfl
    revert h01; decide
  · have hno : ∀ q : Fin 4, example33Tuple3 q ≠ (0 : Fin 7) := by decide
    exact hno p hp

/-! ### Proposition 34: Forward Direction, $n = 1$ Counterexample,
    and Sharp Repaired Equivalences -/

/-- If $v \in Y$ is central in $\mathbf{Y}$, then for every $n \in \mathbb{N}$ the map
$i \mapsto (i, v)$ defines a homomorphism
$\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})} \to \mathbf{Y}^{\leftarrow n}$. -/
def hom_completePatternStructure_to_bobPower_of_isCentralVertex
    {σ : RelSignature} {Y : RelStructure σ} {v : Y.Carrier}
    (hv : IsCentralVertex Y v) (n : ℕ) :
    Hom (completePatternStructure n (structurePattern Y)) (bobPower n Y) where
  toFun i := (i, v)
  map_rel' R a ha s := by
    rw [mem_completePatternStructure_rel_iff] at ha
    rcases ha with ⟨π, hπ, haπ⟩
    by_cases hex : ∃ p₀ : Fin (σ.arity R), a p₀ = s
    · rcases hex with ⟨p₀, hp₀⟩
      obtain ⟨y, hy_rel, hy_block⟩ := hv R π hπ p₀
      refine ⟨y, hy_rel, fun j hj => ?_⟩
      have h_eq : a j = a p₀ := hj.trans hp₀.symm
      exact (hy_block j (haπ h_eq)).symm
    · push Not at hex
      rcases hπ with ⟨y₀, hy₀, _⟩
      exact ⟨y₀, hy₀, fun j hj => (hex j hj).elim⟩

/-- If $\mathbf{Y}$ has a central vertex, then for every $n \in \mathbb{N}$,
$\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})} \to \mathbf{Y}^{\leftarrow n}$. -/
theorem homomorphic_completePatternStructure_bobPower_of_isCentralVertex
    {σ : RelSignature} {Y : RelStructure σ} {v : Y.Carrier}
    (hv : IsCentralVertex Y v) (n : ℕ) :
    Homomorphic (completePatternStructure n (structurePattern Y)) (bobPower n Y) :=
  ⟨hom_completePatternStructure_to_bobPower_of_isCentralVertex hv n⟩

/-- The directed edge $\mathbf{D}_2$ (`directedEdge`) has no central vertex. -/
theorem not_exists_isCentralVertex_directedEdge :
    ¬ ∃ v : directedEdge.Carrier, IsCentralVertex directedEdge v := by
  rintro ⟨v, hv⟩
  have hv' := (isCentralVertex_iff_forall_rel directedEdge v).mp hv
  have h01 : (![0, 1] : Fin 2 → Fin 2) ∈ directedEdge.rel (() : binarySig.Symbol) := ⟨rfl, rfl⟩
  obtain ⟨y₀ : Fin 2 → Fin 2, hy₀, h₀⟩ :=
    hv' (() : binarySig.Symbol) (![0, 1] : Fin 2 → Fin 2) h01 (0 : Fin 2)
  obtain ⟨y₁ : Fin 2 → Fin 2, hy₁, h₁⟩ :=
    hv' (() : binarySig.Symbol) (![0, 1] : Fin 2 → Fin 2) h01 (1 : Fin 2)
  have hv0 : v = (0 : Fin 2) := (h₀ (0 : Fin 2) rfl).symm.trans hy₀.1
  have hv1 : v = (1 : Fin 2) := (h₁ (1 : Fin 2) rfl).symm.trans hy₁.2
  have hne : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  exact hne (hv0.symm.trans hv1)

/-- For $n = 1$, $\mathbf{K}_{1, \mathrm{ptn}(\mathbf{D}_2)} \to \mathbf{D}_2^{\leftarrow 1}$
because every binary tuple over `Fin 1` is constant while $\mathbf{D}_2$ is loopless, so
$R^{\mathbf{K}_{1, \mathrm{ptn}(\mathbf{D}_2)}} = \emptyset$. -/
theorem homomorphic_completePatternStructure_one_bobPower_directedEdge :
    Homomorphic (completePatternStructure 1 (structurePattern directedEdge))
      (bobPower 1 directedEdge) := by
  refine ⟨⟨fun i => (i, (0 : Fin 2)), fun u a ha => ?_⟩⟩
  rw [mem_completePatternStructure_structurePattern_iff] at ha
  rcases ha with ⟨y : Fin 2 → Fin 2, ⟨hy0, hy1⟩, hay⟩
  have ha01 : a (0 : Fin 2) = a (1 : Fin 2) :=
    @Subsingleton.elim (Fin 1) inferInstance (a (0 : Fin 2)) (a (1 : Fin 2))
  have hEq : y (0 : Fin 2) = y (1 : Fin 2) := hay ha01
  have hne : (0 : Fin 2) ≠ (1 : Fin 2) := by decide
  exact (hne (hy0.symm.trans (hEq.trans hy1))).elim

/-- **Counterexample to the unguarded $n = 1$ case of Proposition 34**: for $n = 1$ and
$\mathbf{Y} = \mathbf{D}_2$, there exists $k \ge 1$ ($k = 1$) such that
$\mathbf{K}_{1, \mathrm{ptn}(\mathbf{D}_2)} \to \mathbf{D}_2^{\leftarrow k}$, yet $\mathbf{D}_2$
has no central vertex. -/
theorem prop34_counterexample_n_eq_one :
    (∃ k : ℕ, 1 ≤ k ∧
      Homomorphic (completePatternStructure 1 (structurePattern directedEdge))
        (bobPower k directedEdge)) ∧
    ¬ ∃ v : directedEdge.Carrier, IsCentralVertex directedEdge v :=
  ⟨⟨1, le_rfl, homomorphic_completePatternStructure_one_bobPower_directedEdge⟩,
    not_exists_isCentralVertex_directedEdge⟩

/-- Helper lemma for the converse direction of Proposition 34 under the arity bound
$\mathrm{ar}(R) \le n$: if $h : \mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})} \to
\mathbf{Y}^{\leftarrow k}$ is a homomorphism ($n \ge 1$), then $(h(0)).2 \in Y$ is central in
$\mathbf{Y}$. -/
theorem isCentralVertex_of_hom_completePatternStructure_bobPower_of_arity_le
    {σ : RelSignature} {Y : RelStructure σ} {n k : ℕ} (hn : 1 ≤ n)
    (har : ∀ R : σ.Symbol, σ.arity R ≤ n)
    (h : Hom (completePatternStructure n (structurePattern Y)) (bobPower k Y)) :
    IsCentralVertex Y (h ⟨0, hn⟩).2 := by
  intro R π hπ p₀
  have hr : σ.arity R ≤ n := har R
  let z₀ : Fin n := ⟨0, hn⟩
  let cls (p : Fin (σ.arity R)) : Fin (σ.arity R) → Prop := π.r p
  have hcls_ne (p : Fin (σ.arity R)) : ∃ q : Fin (σ.arity R), cls p q :=
    ⟨p, π.iseqv.refl p⟩
  let chooseRep (S : Fin (σ.arity R) → Prop) (hS : ∃ q, S q) : Fin (σ.arity R) :=
    Classical.choose hS
  let rep (p : Fin (σ.arity R)) : Fin (σ.arity R) := chooseRep (cls p) (hcls_ne p)
  have hrep_rel (p : Fin (σ.arity R)) : π.r p (rep p) :=
    Classical.choose_spec (hcls_ne p)
  have hrep_congr {i j : Fin (σ.arity R)} (hij : π.r i j) : rep i = rep j := by
    have hcls_eq : cls i = cls j := funext fun q =>
      propext ⟨fun h => π.iseqv.trans (π.iseqv.symm hij) h, fun h => π.iseqv.trans hij h⟩
    dsimp [rep]
    congr 1
  let ι : Fin (σ.arity R) → Fin n := fun p =>
    Equiv.swap (Fin.castLE hr (rep p₀)) z₀ (Fin.castLE hr p)
  have hι_inj : Function.Injective ι :=
    (Equiv.swap _ _).injective.comp (Fin.castLE_injective hr)
  let a : Fin (σ.arity R) → Fin n := fun p => ι (rep p)
  have ha_le : tuplePartition a ≤ π := by
    intro i j hij
    have hrep_eq : rep i = rep j := hι_inj hij
    exact π.iseqv.trans (hrep_rel i) (hrep_eq ▸ π.iseqv.symm (hrep_rel j))
  have ha_mem : a ∈ (completePatternStructure n (structurePattern Y)).rel R :=
    ⟨π, hπ, ha_le⟩
  obtain ⟨y, hy_rel, hy_cons⟩ := h.map_rel R ha_mem (h z₀).1
  refine ⟨y, hy_rel, fun p hp => ?_⟩
  have hap : a p = z₀ := by
    dsimp [a, ι]
    rw [hrep_congr hp, Equiv.swap_apply_left]
  have hfst : ((h ∘ a) p).1 = (h z₀).1 := congr_arg (fun x : Fin n => (h x).1) hap
  have hsnd : ((h ∘ a) p).2 = y p := hy_cons p hfst
  exact hsnd.symm.trans (congr_arg (fun x : Fin n => (h x).2) hap)

/-- Helper lemma for the converse direction of Proposition 34 under the domain-size bound
$|Y| \le n$: if $h : \mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})} \to \mathbf{Y}^{\leftarrow k}$ is a
homomorphism ($n \ge 1$ and $|Y| \le n$), then $(h(0)).2 \in Y$ is central in $\mathbf{Y}$
(without any bound on the arities in $\sigma$). -/
theorem isCentralVertex_of_hom_completePatternStructure_bobPower_of_card_le
    {σ : RelSignature} {Y : RelStructure σ} [Fintype Y.Carrier]
    {n k : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card Y.Carrier ≤ n)
    (h : Hom (completePatternStructure n (structurePattern Y)) (bobPower k Y)) :
    IsCentralVertex Y (h ⟨0, hn⟩).2 := by
  rw [isCentralVertex_iff_forall_rel]
  intro R y₀ hy₀ p₀
  let z₀ : Fin n := ⟨0, hn⟩
  let ι₀ : Y.Carrier → Fin n := Fin.castLE hcard ∘ Fintype.equivFin Y.Carrier
  have hι₀_inj : Function.Injective ι₀ :=
    (Fin.castLE_injective hcard).comp (Fintype.equivFin Y.Carrier).injective
  let ι : Y.Carrier → Fin n := fun y => Equiv.swap (ι₀ (y₀ p₀)) z₀ (ι₀ y)
  have hι_inj : Function.Injective ι := (Equiv.swap _ _).injective.comp hι₀_inj
  let a : Fin (σ.arity R) → Fin n := ι ∘ y₀
  have ha_mem : a ∈ (completePatternStructure n (structurePattern Y)).rel R :=
    ⟨tuplePartition y₀, tuplePartition_mem_structurePattern hy₀,
      (tuplePartition_comp_of_injective hι_inj y₀).le⟩
  obtain ⟨y, hy_rel, hy_cons⟩ := h.map_rel R ha_mem (h z₀).1
  refine ⟨y, hy_rel, fun p hp => ?_⟩
  have hap : a p = z₀ := by
    dsimp [a, ι]
    rw [hp, Equiv.swap_apply_left]
  have hfst : ((h ∘ a) p).1 = (h z₀).1 := congr_arg (fun x : Fin n => (h x).1) hap
  have hsnd : ((h ∘ a) p).2 = y p := hy_cons p hfst
  exact hsnd.symm.trans (congr_arg (fun x : Fin n => (h x).2) hap)

/-- **Sharp Repaired Proposition 34 (Fixed $n$ with $\mathrm{ar}(R) \le n$)**: for any
$\sigma$-structure $\mathbf{Y}$ and any $n \ge 1$ satisfying $\mathrm{ar}(R) \le n$ for all
$R \in \sigma$, there exists $k \ge 1$ with
$\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})} \to \mathbf{Y}^{\leftarrow k}$ if and only if
$\mathbf{Y}$ has a central vertex. -/
theorem prop34_repaired_fixed_n {σ : RelSignature} (Y : RelStructure σ)
    {n : ℕ} (hn : 1 ≤ n) (har : ∀ R : σ.Symbol, σ.arity R ≤ n) :
    (∃ k : ℕ, 1 ≤ k ∧
      Homomorphic (completePatternStructure n (structurePattern Y)) (bobPower k Y)) ↔
    ∃ v : Y.Carrier, IsCentralVertex Y v := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, _, ⟨h⟩⟩
    exact ⟨(h ⟨0, hn⟩).2,
      isCentralVertex_of_hom_completePatternStructure_bobPower_of_arity_le hn har h⟩
  · rintro ⟨v, hv⟩
    exact ⟨n, hn, homomorphic_completePatternStructure_bobPower_of_isCentralVertex hv n⟩

/-- **Sharp Repaired Proposition 34 (Fixed $n \ge |Y|$, Arbitrary Arities)**: for any finite
$\sigma$-structure $\mathbf{Y}$ and any $n \ge \max 1 |Y|$, there exists $k \ge 1$ with
$\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})} \to \mathbf{Y}^{\leftarrow k}$ if and only if
$\mathbf{Y}$ has a central vertex. -/
theorem prop34_repaired_card_le {σ : RelSignature} (Y : RelStructure σ) [Fintype Y.Carrier]
    {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card Y.Carrier ≤ n) :
    (∃ k : ℕ, 1 ≤ k ∧
      Homomorphic (completePatternStructure n (structurePattern Y)) (bobPower k Y)) ↔
    ∃ v : Y.Carrier, IsCentralVertex Y v := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, _, ⟨h⟩⟩
    exact ⟨(h ⟨0, hn⟩).2,
      isCentralVertex_of_hom_completePatternStructure_bobPower_of_card_le hn hcard h⟩
  · rintro ⟨v, hv⟩
    exact ⟨n, hn, homomorphic_completePatternStructure_bobPower_of_isCentralVertex hv n⟩

/-- **Sharp Repaired Proposition 34 (Arbitrarily Large Complete Pattern Structures in Bob
Powers)**: for any finite $\sigma$-structure $\mathbf{Y}$, the Bob powers
$\mathbf{Y}^{\leftarrow k}$ contain arbitrarily large complete pattern structures
$\mathbf{K}_{n, \mathrm{ptn}(\mathbf{Y})}$ (for all $n \ge 1$) if and only if $\mathbf{Y}$ has a
central vertex. -/
theorem prop34_repaired_forall_n {σ : RelSignature} (Y : RelStructure σ) [Finite Y.Carrier] :
    (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧
      Homomorphic (completePatternStructure n (structurePattern Y)) (bobPower k Y)) ↔
    ∃ v : Y.Carrier, IsCentralVertex Y v := by
  cases nonempty_fintype Y.Carrier
  refine ⟨fun hall => ?_, fun ⟨v, hv⟩ n hn =>
    ⟨n, hn, homomorphic_completePatternStructure_bobPower_of_isCentralVertex hv n⟩⟩
  let n₀ := max 1 (Fintype.card Y.Carrier)
  exact (prop34_repaired_card_le Y (le_max_left 1 _) (le_max_right 1 _)).mp
    (hall n₀ (le_max_left 1 _))

end Papers.arxiv_2503_23206
