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

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2503_23206.RealStrategies

/-!
# Canonical Carrier Bridges, Unary CSP Characterization, and Remark 27 Asymptotic Bound

This module connects the relational CSP carriers and simulation theorems of Banakh, Ciardo, Kozik,
and Tułowiecki, *Classical Simulation of Quantum CSP Strategies* (`arXiv:2503.23206v1`), to shared
combinatorial and operator-algebraic carriers and establishes the explicit logarithmic asymptotic
bound of Remark 27:

1. **Canonical carrier bridges**:
   - Equivalence `PVM.equivIsProjectiveMeasurement` between `PVM H U` and bundled
     `QuantumInformation.IsProjectiveMeasurement` families on `U →₀ (H →ₗ[ℂ] H)`.
   - Bridges `digraphToRelStructure`, `relStructureToDigraph`, `digraphEquivBinaryRelStructure`,
     and `simpleGraphToRelStructure` connecting `Digraph V` and `SimpleGraph V` to
     `RelStructure binarySig`, together with `simpleGraphColoringEquivHom`,
     `simpleGraph_colorable_iff_homomorphic`, `simpleGraph_chromaticNumber_eq`, and the
     `SimpleGraph` form of Theorem 29 (`thm_upper_bound_qcn_simpleGraph`).
2. **Unary-CSP characterization of Cartesian-product relations (`Section 3.2`)**:
   - Equivalence between `HasCartesianProductRelations Y` and existence of a unary relational
     structure on the same domain whose unary constraints define the exact same homomorphisms
     (`hasCartesianProductRelations_iff_exists_unary_csp_eq`).
3. **Remark 27 explicit logarithmic message bound (`thm_main_alice_general_remark28_bound`)**:
   - Proves that for every finite $\sigma$-structure $\mathbf{Y}$ over a finite signature $\sigma$,
     there exists $C_{\mathbf{Y}} > 0$ depending only on $\sigma$ and $\mathrm{ptn}(\mathbf{Y})$
     such that the Alice-to-Bob message count $k$ in `thm_main_alice_general_explicit` satisfies
     $k \le C_{\mathbf{Y}} \cdot (d \log_2 (\max 2\,\chi(\mathbf{Y})) +
     \log_2 (\max 2\,f(d)))$.

## Main declarations

- `Papers.arxiv_2503_23206.PVM.equivIsProjectiveMeasurement`
- `Papers.arxiv_2503_23206.digraphToRelStructure`,
  `Papers.arxiv_2503_23206.simpleGraphToRelStructure`,
  `Papers.arxiv_2503_23206.simpleGraphColoringEquivHom`,
  `Papers.arxiv_2503_23206.simpleGraph_chromaticNumber_eq`,
  `Papers.arxiv_2503_23206.thm_upper_bound_qcn_simpleGraph`
- `Papers.arxiv_2503_23206.IsUnarySignature`,
  `Papers.arxiv_2503_23206.hasCartesianProductRelations_iff_exists_unary_csp_eq`
- `Papers.arxiv_2503_23206.aliceRemark28Const`,
  `Papers.arxiv_2503_23206.thm_main_alice_general_remark28_bound`
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2503_23206

/-! ## Section 1: Canonical Carrier Bridges (`PVM`, `Digraph`, and `SimpleGraph`) -/

/-- Canonical equivalence between `PVM H U` and bundled projective measurements
`{P : U →₀ (H →ₗ[ℂ] H) // QuantumInformation.IsProjectiveMeasurement P}` on a finite outcome
type `U`. -/
noncomputable def PVM.equivIsProjectiveMeasurement
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    (U : Type*) [Fintype U] :
    PVM H U ≃ {P : U →₀ (H →ₗ[ℂ] H) // QuantumInformation.IsProjectiveMeasurement P} where
  toFun P := ⟨P.toFinsupp, P.isProjectiveMeasurement_toFinsupp⟩
  invFun P := PVM.ofIsProjectiveMeasurement P.2
  left_inv P := by ext u; rfl
  right_inv P := by ext u; rfl

@[simp]
lemma PVM.equivIsProjectiveMeasurement_apply_coe
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {U : Type*} [Fintype U] (P : PVM H U) (u : U) :
    ((PVM.equivIsProjectiveMeasurement H U P).1 : U → (H →ₗ[ℂ] H)) u = P.E u := by
  rfl

@[simp]
lemma PVM.equivIsProjectiveMeasurement_symm_apply_E
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {U : Type*} [Fintype U]
    (P : {P : U →₀ (H →ₗ[ℂ] H) // QuantumInformation.IsProjectiveMeasurement P}) (u : U) :
    ((PVM.equivIsProjectiveMeasurement H U).symm P).E u = P.1 u := by
  rfl

/-- View a `Digraph V` as a binary relational structure `RelStructure binarySig`. -/
@[expose]
def digraphToRelStructure {V : Type*} (D : Digraph V) : RelStructure binarySig where
  Carrier := V
  rel _ := {x : Fin 2 → V | D.Adj (x 0) (x 1)}

@[simp]
lemma digraphToRelStructure_carrier {V : Type*} (D : Digraph V) :
    (digraphToRelStructure D).Carrier = V := rfl

@[simp, grind =]
lemma mem_digraphToRelStructure_rel_iff {V : Type*} (D : Digraph V) (u : binarySig.Symbol)
    (x : Fin 2 → V) :
    x ∈ (digraphToRelStructure D).rel u ↔ D.Adj (x 0) (x 1) := Iff.rfl

/-- Recover a `Digraph X.Carrier` from a binary relational structure
`X : RelStructure binarySig`. -/
@[expose]
def relStructureToDigraph (X : RelStructure binarySig) : Digraph X.Carrier where
  Adj u v := ![u, v] ∈ X.rel ()

@[simp, grind =]
lemma relStructureToDigraph_adj (X : RelStructure binarySig) (u v : X.Carrier) :
    (relStructureToDigraph X).Adj u v ↔ ![u, v] ∈ X.rel () := Iff.rfl

/-- Round-trip identity `relStructureToDigraph (digraphToRelStructure D) = D`. -/
@[simp]
theorem relStructureToDigraph_digraphToRelStructure {V : Type*} (D : Digraph V) :
    relStructureToDigraph (digraphToRelStructure D) = D := by
  cases D
  rfl

/-- Equivalence between `Digraph V` and binary structures `RelStructure binarySig` with carrier
`V`. -/
def digraphEquivBinaryRelStructure (V : Type*) :
    Digraph V ≃ {X : RelStructure binarySig // X.Carrier = V} where
  toFun D := ⟨digraphToRelStructure D, rfl⟩
  invFun X := X.2 ▸ relStructureToDigraph X.1
  left_inv D := relStructureToDigraph_digraphToRelStructure D
  right_inv := by
    rintro ⟨⟨V', rel'⟩, rfl⟩
    refine Subtype.ext ?_
    dsimp [digraphToRelStructure, relStructureToDigraph]
    congr 1
    funext u
    cases u
    ext x
    have hx : (![x 0, x 1] : Fin 2 → V') = x := by
      funext i
      fin_cases i <;> rfl
    simp [hx]
    rfl

/-- A `Digraph V` is loopless (`D.IsLoopless`) if and only if `digraphToRelStructure D` satisfies
`IsLooplessDigraph`. -/
theorem digraph_isLoopless_iff {V : Type*} (D : Digraph V) :
    D.IsLoopless ↔ IsLooplessDigraph (digraphToRelStructure D) := by
  rw [Digraph.isLoopless_iff, isLooplessDigraph_iff]
  refine ⟨fun h _ v hvv => h v hvv, fun h v hvv => h () v hvv⟩

/-- View a `SimpleGraph V` as a loopless symmetric binary relational structure via
`SimpleGraph.toDigraph`. -/
@[expose]
def simpleGraphToRelStructure {V : Type*} (G : SimpleGraph V) : RelStructure binarySig :=
  digraphToRelStructure G.toDigraph

@[simp]
lemma simpleGraphToRelStructure_carrier {V : Type*} (G : SimpleGraph V) :
    (simpleGraphToRelStructure G).Carrier = V := rfl

@[simp, grind =]
lemma mem_simpleGraphToRelStructure_rel_iff {V : Type*} (G : SimpleGraph V)
    (u : binarySig.Symbol) (x : Fin 2 → V) :
    x ∈ (simpleGraphToRelStructure G).rel u ↔ G.Adj (x 0) (x 1) := Iff.rfl

/-- Every `simpleGraphToRelStructure G` is loopless (`IsLooplessDigraph`). -/
theorem isLooplessDigraph_simpleGraphToRelStructure {V : Type*} (G : SimpleGraph V) :
    IsLooplessDigraph (simpleGraphToRelStructure G) := by
  rw [isLooplessDigraph_iff]
  intro _ v hvv
  exact G.loopless.irrefl v hvv

/-- Canonical equivalence between `SimpleGraph.Coloring G (Fin n)` and relational homomorphisms
`Hom (simpleGraphToRelStructure G) (completeGraph n)`. -/
def simpleGraphColoringEquivHom {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    G.Coloring (Fin n) ≃ Hom (simpleGraphToRelStructure G) (completeGraph n) where
  toFun C :=
    { toFun := C
      map_rel' := fun _ x hx => C.valid hx }
  invFun f := SimpleGraph.Coloring.mk f fun {u v} huv => f.map_rel () (x := ![u, v]) huv
  left_inv C := by ext v; rfl
  right_inv f := by ext v; rfl

/-- A simple graph $G$ is $n$-colorable (`G.Colorable n`) if and only if
`simpleGraphToRelStructure G` maps homomorphically into `completeGraph n`. -/
theorem simpleGraph_colorable_iff_homomorphic {V : Type*} (G : SimpleGraph V) (n : ℕ) :
    G.Colorable n ↔ Homomorphic (simpleGraphToRelStructure G) (completeGraph n) :=
  ⟨fun ⟨C⟩ => ⟨simpleGraphColoringEquivHom G n C⟩,
    fun ⟨f⟩ => ⟨(simpleGraphColoringEquivHom G n).symm f⟩⟩

/-- For any colorable simple graph $G$ (in particular every finite simple graph), Mathlib's
`G.chromaticNumber : ℕ∞` equals
`(graphChromaticNumber (simpleGraphToRelStructure G) : ℕ∞)`. -/
theorem simpleGraph_chromaticNumber_eq {V : Type*} (G : SimpleGraph V)
    (hcol : ∃ n : ℕ, G.Colorable n) :
    G.chromaticNumber = (graphChromaticNumber (simpleGraphToRelStructure G) : ℕ∞) := by
  rcases hcol with ⟨n₀, hn₀⟩
  rw [hn₀.chromaticNumber_eq_sInf, graphChromaticNumber_def]
  congr 2
  ext n
  exact simpleGraph_colorable_iff_homomorphic G n

/-- `SimpleGraph` formulation of **Theorem 29 (`thm_upper_bound_qcn`)**: there exists a sequence
$\alpha : \mathbb{N} \to \mathbb{N}$ satisfying $\alpha_d \le (2 + \varepsilon)^{d - 1}$
eventually for every $\varepsilon > 0$ such that for every $d \ge 1$ and every finite-chromatic
simple graph $G$, $G.\mathrm{chromaticNumber} \le \alpha_d \cdot \chi_d(G)$. -/
theorem thm_upper_bound_qcn_simpleGraph :
    ∃ α : ℕ → ℕ,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ d : ℕ in Filter.atTop, (α d : ℝ) ≤ (2 + ε) ^ (d - 1)) ∧
      ∀ (d : ℕ), 1 ≤ d → ∀ {V : Type*} (G : SimpleGraph V),
        (∃ n : ℕ, G.Colorable n) →
        G.chromaticNumber ≤
          ((α d * quantumChromaticNumber d (simpleGraphToRelStructure G) : ℕ) : ℕ∞) := by
  obtain ⟨α, hα_ev, hα_bound⟩ := thm_upper_bound_qcn
  refine ⟨α, hα_ev, fun d hd _ G hcol => ?_⟩
  rw [simpleGraph_chromaticNumber_eq G hcol]
  exact Nat.cast_le.mpr (hα_bound d hd (simpleGraphToRelStructure G))

/-! ## Section 2: Unary-Signature CSP Characterization of Cartesian-Product Relations -/

/-- A relational signature $\sigma$ is unary if every symbol $R \in \sigma$ has arity $1$. -/
def IsUnarySignature (σ : RelSignature) : Prop :=
  ∀ R : σ.Symbol, σ.arity R = 1

lemma isUnarySignature_def (σ : RelSignature) :
    IsUnarySignature σ ↔ ∀ R : σ.Symbol, σ.arity R = 1 := Iff.rfl

@[simp, grind =]
lemma isUnarySignature_iff (σ : RelSignature) :
    IsUnarySignature σ ↔ ∀ R : σ.Symbol, σ.arity R = 1 := Iff.rfl

/-- Associated unary signature $\sigma_{\mathrm{un}}$ indexing each coordinate $(R, i)$ of each
relation symbol $R \in \sigma$. -/
@[expose]
def unaryProjectionSig (σ : RelSignature) : RelSignature where
  Symbol := Σ R : σ.Symbol, Fin (σ.arity R)
  arity _ := 1

theorem isUnarySignature_unaryProjectionSig (σ : RelSignature) :
    IsUnarySignature (unaryProjectionSig σ) := fun _ => rfl

/-- Given coordinate-wise subsets $P_R : \mathrm{Fin}(\mathrm{ar}(R)) \to \mathrm{Set}\,D$, the
associated unary structure on domain $D$ over `unaryProjectionSig σ`. -/
@[expose]
def unaryStructureOfSubsets {σ : RelSignature} (D : Type*)
    (P : (R : σ.Symbol) → Fin (σ.arity R) → Set D) :
    RelStructure (unaryProjectionSig σ) where
  Carrier := D
  rel idx := {x : Fin 1 → D | x 0 ∈ P idx.1 idx.2}

/-- Pullback of any $\sigma$-structure $\mathbf{X}$ to `unaryProjectionSig σ` recording which domain
elements appear at position $i$ of some tuple in $R^{\mathbf{X}}$. -/
@[expose]
def unaryInstanceOfRelStructure {σ : RelSignature} (X : RelStructure σ) :
    RelStructure (unaryProjectionSig σ) where
  Carrier := X.Carrier
  rel idx := {x : Fin 1 → X.Carrier | ∃ t ∈ X.rel idx.1, t idx.2 = x 0}

/-- **Section 3.2 Observation (`arXiv:2503.23206v1`, p. 13)**: a
$\sigma$-structure $\mathbf{C}$ satisfies `HasCartesianProductRelations C` if and only if there
exist unary predicates $P_{R, i} \subseteq C$ such that for every $\sigma$-structure $\mathbf{X}$
(at the same carrier universe level) and every map $f : X \to C$, $f$ is a $\sigma$-homomorphism
$\mathbf{X} \to \mathbf{C}$ if and only if $f$ is a unary homomorphism
`unaryInstanceOfRelStructure X → unaryStructureOfSubsets C.Carrier P`. -/
theorem hasCartesianProductRelations_iff_exists_unary_csp_eq.{u, v} {σ : RelSignature.{v}}
    (C : RelStructure.{u, v} σ) :
    HasCartesianProductRelations C ↔
      ∃ P : (R : σ.Symbol) → Fin (σ.arity R) → Set C.Carrier,
        ∀ (X : RelStructure.{u, v} σ) (f : X.Carrier → C.Carrier),
          (∀ R (x : Fin (σ.arity R) → X.Carrier), x ∈ X.rel R → (f ∘ x) ∈ C.rel R) ↔
            (∀ idx (u : Fin 1 → X.Carrier),
              u ∈ (unaryInstanceOfRelStructure X).rel idx →
                (f ∘ u) ∈ (unaryStructureOfSubsets C.Carrier P).rel idx) := by
  classical
  refine ⟨fun hcart => ?_, fun ⟨P, hP⟩ R => ?_⟩
  · choose P hP using hcart
    refine ⟨P, fun X f => ⟨fun hf ⟨R, i⟩ u ⟨t, ht, hti⟩ => ?_, fun hf R x hx => ?_⟩⟩
    · change f (u 0) ∈ P R i
      rw [← hti]
      have hmem := hf R t ht
      rw [hP R] at hmem
      exact hmem i
    · rw [hP R]
      intro i
      exact hf ⟨R, i⟩ (fun _ => x i) ⟨x, hx, rfl⟩
  · refine ⟨P R, Set.Subset.antisymm (fun y hy i => ?_) (fun y hy => ?_)⟩
    · let Xsingle : RelStructure.{u, v} σ :=
        { Carrier := C.Carrier
          rel := fun R' => if h : R' = R then h ▸ {y} else ∅ }
      have hid : ∀ R' (x : Fin (σ.arity R') → C.Carrier),
          x ∈ Xsingle.rel R' → (_root_.id ∘ x) ∈ C.rel R' := by
        intro R' x hx
        by_cases hEq : R' = R
        · subst hEq
          have hx' : x = y := by simpa [Xsingle] using hx
          rw [hx']
          exact hy
        · simp [Xsingle, hEq] at hx
      have hun := (hP Xsingle _root_.id).mp hid ⟨R, i⟩ (fun _ => y i)
      exact hun ⟨y, by simp [Xsingle], rfl⟩
    · let Xprod : RelStructure.{u, v} σ :=
        { Carrier := C.Carrier
          rel := fun R' => if h : R' = R then h ▸ {z : Fin (σ.arity R) → C.Carrier |
            ∀ j, z j ∈ P R j} else ∅ }
      have hun : ∀ idx (u : Fin 1 → C.Carrier),
          u ∈ (unaryInstanceOfRelStructure Xprod).rel idx →
            (_root_.id ∘ u) ∈ (unaryStructureOfSubsets C.Carrier P).rel idx := by
        rintro ⟨R', j⟩ u ⟨t, ht, htj⟩
        by_cases hEq : R' = R
        · subst hEq
          have ht' : ∀ j', t j' ∈ P R' j' := by simpa [Xprod] using ht
          change u 0 ∈ P R' j
          rw [← htj]
          exact ht' j
        · simp [Xprod, hEq] at ht
      have hhom := (hP Xprod _root_.id).mpr hun R y
      exact hhom (by simpa [Xprod] using hy)

/-! ## Section 3: Remark 27 Explicit Asymptotic $O_{\mathrm{ptn}(\mathbf{Y})}$ Bound -/

/-- Pattern-dependent constant $C_{\mathbf{Y}} > 0$ from Remark 27 (`arXiv:2503.23206v1`, p. 22),
depending only on $\sigma$ and the equality-pattern sizes $|\mathrm{ptn}(\mathbf{Y})_R|$ and arities
$\mathrm{ar}(R)$ for $R \in \sigma$. -/
noncomputable def aliceRemark28Const (σ : RelSignature) [Fintype σ.Symbol]
    (Y : RelStructure σ) : ℝ := by
  classical
  exact 1 + ∑ R : σ.Symbol,
    ((structurePattern Y R).toFinset.card : ℝ) *
      (((max 1 (σ.arity R) : ℕ) : ℝ) ^ (σ.arity R) * (σ.arity R : ℝ) *
        (Real.log 2 + Real.log (2 * ((max 1 (σ.arity R) : ℕ) : ℝ))) + 1)

theorem aliceRemark28Const_pos (σ : RelSignature) [Fintype σ.Symbol] (Y : RelStructure σ) :
    0 < aliceRemark28Const σ Y := by
  classical
  unfold aliceRemark28Const
  have hnn : 0 ≤ ∑ R : σ.Symbol,
      ((structurePattern Y R).toFinset.card : ℝ) *
        (((max 1 (σ.arity R) : ℕ) : ℝ) ^ (σ.arity R) * (σ.arity R : ℝ) *
          (Real.log 2 + Real.log (2 * ((max 1 (σ.arity R) : ℕ) : ℝ))) + 1) := by
    refine Finset.sum_nonneg fun R _ => mul_nonneg (Nat.cast_nonneg _) ?_
    have hq1 : (1 : ℝ) ≤ ((max 1 (σ.arity R) : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 _
    have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    have hlog2q : 0 ≤ Real.log (2 * ((max 1 (σ.arity R) : ℕ) : ℝ)) :=
      Real.log_nonneg (by linarith)
    positivity
  linarith

/-- Explicit logarithmic upper bound on `max 1 (aliceCliqueBound σ Y m)` for $m \ge 2$ using
`coveringMatrixCols_le_const_mul_logb_two`. -/
theorem exists_aliceCliqueBound_const_pos (σ : RelSignature) [Fintype σ.Symbol]
    (Y : RelStructure σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m →
      ((max 1 (aliceCliqueBound σ Y m) : ℕ) : ℝ) ≤ C * Real.logb 2 m := by
  classical
  have hC_R : ∀ R : σ.Symbol, ∃ C_R : ℝ, 0 < C_R ∧ ∀ m : ℕ, 2 ≤ m →
      (coveringMatrixCols (max 1 (σ.arity R)) (σ.arity R) m : ℝ) ≤ C_R * Real.logb 2 m :=
    fun R => coveringMatrixCols_le_const_mul_logb_two (max 1 (σ.arity R)) (σ.arity R)
      (le_max_left 1 _)
  choose cR hcR_pos hcR_le using hC_R
  let C : ℝ := 1 + ∑ R : σ.Symbol, ((structurePattern Y R).toFinset.card : ℝ) * cR R
  have hC_pos : 0 < C := by
    dsimp [C]
    have hnn : 0 ≤ ∑ R : σ.Symbol, ((structurePattern Y R).toFinset.card : ℝ) * cR R :=
      Finset.sum_nonneg fun R _ => mul_nonneg (Nat.cast_nonneg _) (hcR_pos R).le
    linarith
  refine ⟨C, hC_pos, fun m hm => ?_⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hlogb_ge1 : 1 ≤ Real.logb 2 m := by
    rw [Real.logb, le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log zero_lt_two hm_ge2
  have hmax_le :
      ((max 1 (aliceCliqueBound σ Y m) : ℕ) : ℝ) ≤ 1 + (aliceCliqueBound σ Y m : ℝ) := by
    have : max 1 (aliceCliqueBound σ Y m) ≤ 1 + aliceCliqueBound σ Y m := by omega
    exact_mod_cast this
  have hsum_le : (aliceCliqueBound σ Y m : ℝ) ≤
      (∑ R : σ.Symbol, ((structurePattern Y R).toFinset.card : ℝ) * cR R) * Real.logb 2 m := by
    have hdef : aliceCliqueBound σ Y m = ∑ R : σ.Symbol,
        (structurePattern Y R).toFinset.card *
          coveringMatrixCols (max 1 (σ.arity R)) (σ.arity R) m := rfl
    rw [hdef, Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_le_sum fun R _ => ?_
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcR_le R m hm) (Nat.cast_nonneg _)
  dsimp [C]
  nlinarith [hlogb_ge1, hmax_le, hsum_le]

/-- **Remark 27 (`arXiv:2503.23206v1`, p. 22)**: for every finite $\sigma$-structure $\mathbf{Y}$
over a finite signature $\sigma$, there exists a constant $C_{\mathbf{Y}} > 0$ such that for every
nontrivial finite-dimensional complex Hilbert space $H$ of dimension $d = \dim_{\mathbb{C}}(H)$,
there exists $k \ge 1$ bounded by
$C_{\mathbf{Y}} \cdot (d \log_2(\max 2\,\chi(\mathbf{Y})) + \log_2(\max 2\,f(d)))$ satisfying
$\mathbf{Y}^{\mathbb{H}} \to \mathbf{Y}^{\to k}$ and
$\mathrm{CSP}^{\mathbb{H}}(\mathbf{Y}) \subseteq \mathrm{CSP}^{\to k}(\mathbf{Y})$. -/
theorem thm_main_alice_general_remark28_bound
    (σ : RelSignature) [Finite σ.Symbol]
    (Y : RelStructure σ) [Fintype Y.Carrier] [DecidableEq Y.Carrier] :
    ∃ C : ℝ, 0 < C ∧
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        [FiniteDimensional ℂ H] [Nontrivial H],
        let d := Module.finrank ℂ H
        ∃ k : ℕ, 1 ≤ k ∧
          (k : ℝ) ≤ C *
            ((d : ℝ) * Real.logb 2 (max 2 (chromaticNumber Y) : ℕ) +
              Real.logb 2 (max 2 (quColoringFactor d) : ℕ)) ∧
          Homomorphic (quantumStructure H Y) (alicePower k Y) ∧
          quantumCSP H Y ⊆ GameAB k Y := by
  let _ : Fintype σ.Symbol := Fintype.ofFinite σ.Symbol
  obtain ⟨C, hC_pos, hC_bound⟩ := exists_aliceCliqueBound_const_pos σ Y
  refine ⟨C, hC_pos, fun H _ _ _ _ => ?_⟩
  dsimp only
  let d := Module.finrank ℂ H
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Module.finrank_pos (R := ℂ) (M := H))
  let A : ℕ := max 2 (chromaticNumber Y)
  let B : ℕ := max 2 (quColoringFactor d)
  let m : ℕ := A ^ d * B
  have hA_ge2 : 2 ≤ A := le_max_left 2 _
  have hB_ge2 : 2 ≤ B := le_max_left 2 _
  have hm_ge2 : 2 ≤ m := by
    have h1 : 2 ≤ A ^ d := le_trans hA_ge2 (Nat.le_self_pow (by omega) _)
    dsimp [m]
    nlinarith
  let k := max 1 (aliceCliqueBound σ Y m)
  have hhom : Homomorphic (quantumStructure H Y) (alicePower k Y) := by
    by_cases hY : Nonempty Y.Carrier
    · let K_chi := completePatternStructure (chromaticNumber Y) (structurePattern Y)
      have h1 : Homomorphic (quantumStructure H Y) (quantumStructure H K_chi) :=
        prop_YH_monadic H (homomorphic_completePatternStructure_chromaticNumber Y)
      have hcard_chi : Fintype.card K_chi.Carrier = chromaticNumber Y :=
        Fintype.card_fin (chromaticNumber Y)
      let m₀ := (chromaticNumber Y) ^ d * quColoringFactor d
      have hm₀_le_m : m₀ ≤ m :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_right 2 _) d) (le_max_right 2 _)
      have h2 : Homomorphic (quantumStructure H K_chi)
          (completePatternStructure m₀ (structurePattern K_chi)) := by
        have h2' := homomorphic_quantumStructure_completePatternStructure_hilbert H K_chi
        rwa [hcard_chi] at h2'
      have h2_mono : Homomorphic (completePatternStructure m₀ (structurePattern K_chi))
          (completePatternStructure m (structurePattern K_chi)) :=
        ⟨{ toFun := Fin.castLE hm₀_le_m
           map_rel' := fun R a ⟨π, hπ, ha⟩ => ⟨π, hπ, fun i j hij =>
             ha ((Fin.castLE_injective hm₀_le_m) hij)⟩ }⟩
      have h3 : Homomorphic (completePatternStructure m (structurePattern K_chi))
          (completePatternStructure m (structurePattern Y)) :=
        ⟨hom_completePatternStructure_of_completePatternStructure m (chromaticNumber Y) Y⟩
      have h4 : Homomorphic (completePatternStructure m (structurePattern Y)) (alicePower k Y) :=
        prop_any_cliques_in_Alice_exact σ Y m
      exact (((h1.trans h2).trans h2_mono).trans h3).trans h4
    · rw [not_nonempty_iff] at hY
      have : IsEmpty (quantumStructure H Y).Carrier := isEmpty_pvm_of_isEmpty H Y.Carrier
      refine ⟨⟨isEmptyElim, fun R E_tuple hE => ?_⟩⟩
      rcases hE with ⟨F, hsupp, _⟩
      obtain ⟨y, hy_ne⟩ := F.exists_ne_zero
      have hy_rel : y ∈ Y.rel R := by
        by_contra hnot
        exact hy_ne (hsupp y hnot)
      refine ⟨⟨0, Nat.pos_of_ne_zero (by dsimp [k]; omega)⟩, ?_⟩
      convert hy_rel using 1
  have hk_ne : NeZero k := ⟨Nat.ne_of_gt (le_max_left 1 _)⟩
  have hgame : quantumCSP H Y ⊆ GameAB k Y := by
    rw [quantumCSP_eq_CSP_quantumStructure, thm_algebraic_characterisation_alice_to_bob k Y]
    exact CSP_mono hhom
  refine ⟨k, le_max_left 1 _, ?_, hhom, hgame⟩
  have hbound := hC_bound m hm_ge2
  have hA_pos : (0 : ℝ) < (A : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hA_ge2)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (lt_of_lt_of_le zero_lt_two hB_ge2)
  have hlog_eq : Real.logb 2 (m : ℝ) =
      (d : ℝ) * Real.logb 2 (A : ℝ) + Real.logb 2 (B : ℝ) := by
    have hm_cast : (m : ℝ) = (A : ℝ) ^ d * (B : ℝ) := by dsimp [m]; push_cast; rfl
    rw [hm_cast, Real.logb_mul (pow_pos hA_pos d).ne' hB_pos.ne', Real.logb_pow]
  rwa [hlog_eq] at hbound

end Papers.arxiv_2503_23206
