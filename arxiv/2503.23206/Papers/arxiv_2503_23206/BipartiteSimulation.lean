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

public import Papers.arxiv_2503_23206.BipartiteReduction
public import Papers.arxiv_2503_23206.GeneralSimulation
public import Papers.arxiv_2503_23206.BinaryDigraphs

/-!
# Classical Simulation of Arbitrary-State Bipartite Quantum CSP Strategies

This module combines the Schmidt-subspace reduction (`thm_quantum_csp_is_csp_repaired` in
`BipartiteReduction`) with the maximally entangled simulation theorems (`GeneralSimulation` and
`BinaryDigraphs`) to obtain classical simulation bounds for arbitrary-state bipartite quantum CSP
strategies $\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{H}}(\mathbf{Y})$ over any nontrivial
finite-dimensional complex Hilbert space $H$:

1. **General structures — Alice-to-Bob simulation (`thm_main_alice_general_bipartite`)**:
   For every finite $\sigma$-structure $\mathbf{Y}$ over a finite signature $\sigma$ and every
   nontrivial finite-dimensional complex Hilbert space $H$, there exists $k \ge 1$ such that
   $\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{H}}(\mathbf{Y}) \subseteq
   \mathrm{CSP}^{\to k}(\mathbf{Y})$.
2. **General structures — Bob-to-Alice simulation (`thm_main_bob_general_bipartite`)**:
   For every finite $\sigma$-structure $\mathbf{Y}$ and every nontrivial finite-dimensional complex
   Hilbert space $H$ of dimension $d = \dim_{\mathbb{C}}(H)$, there exists
   $k \le \sup_{1 \le r \le d} |Y|^{r + 1} \cdot f(r)$ (with $k = 0$ when $Y = \emptyset$) such
   that $\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{H}}(\mathbf{Y}) \subseteq
   \mathrm{CSP}^{\leftarrow k}(\mathbf{Y})$.
3. **Binary digraphs — exact and asymptotic bounds
   (`thm_main_digraphs_alice_exact_bipartite`, `thm_main_digraphs_bob_exact_bipartite`,
   `thm_main_digraphs_bipartite`)**:
   For every $\varepsilon > 0$ and all sufficiently large $d = \dim_{\mathbb{C}}(H)$, every finite
   digraph $\mathbf{Y}$ satisfies both
   $\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{H}}(\mathbf{Y}) \subseteq
   \mathrm{CSP}^{\to k_A}(\mathbf{Y})$
   with $k_A \le (1 + \varepsilon)(d + \log_2 \chi(\mathbf{Y}))$ (when $\mathbf{Y}$ is loopless,
   and $k_A = 1$ otherwise) and
   $\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{H}}(\mathbf{Y}) \subseteq
   \mathrm{CSP}^{\leftarrow k_B}(\mathbf{Y})$
   with $k_B \le \chi(\mathbf{Y}) \cdot (2 + \varepsilon)^{d - 1}$ (when $\mathbf{Y}$ is loopless,
   and $k_B = 1$ otherwise).

## Main declarations

- `Papers.arxiv_2503_23206.thm_main_alice_general_bipartite_explicit`
- `Papers.arxiv_2503_23206.thm_main_alice_general_bipartite`
- `Papers.arxiv_2503_23206.thm_main_bob_general_bipartite`
- `Papers.arxiv_2503_23206.thm_main_digraphs_alice_exact_bipartite`
- `Papers.arxiv_2503_23206.thm_main_digraphs_bob_exact_bipartite`
- `Papers.arxiv_2503_23206.thm_main_digraphs_bipartite`

## Source correspondence

- Section 2.2, Theorem 2 (`\label{thm_quantum_csp_is_csp}` — repaired arbitrary-state extension):
  combined with Theorem 3, Theorem 5, and Theorem 17.
-/

namespace Papers.arxiv_2503_23206

public section

/-! ## Helpers for Message-Count Monotonicity and Asymptotic Bounds -/

private lemma aliceDigraphMessages_mono {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    aliceDigraphMessages m₁ ≤ aliceDigraphMessages m₂ := by
  rw [aliceDigraphMessages_def, aliceDigraphMessages_def]
  have hc₁ : Nat.clog 2 m₁ ≤ Nat.clog 2 m₂ := Nat.clog_mono_right 2 h
  have hc₂ : Nat.clog 2 (Nat.clog 2 m₁ + 2) ≤ Nat.clog 2 (Nat.clog 2 m₂ + 2) :=
    Nat.clog_mono_right 2 (by omega)
  omega

private lemma sq_div_two_le_exp_aux {y : ℝ} (hy : 0 ≤ y) : (y / 2) ^ 2 ≤ Real.exp y := by
  have h1 : y / 2 ≤ Real.exp (y / 2) :=
    (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (y / 2))
  calc
    (y / 2) ^ 2 ≤ (Real.exp (y / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    _ = Real.exp y := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring

private lemma eventually_aliceDigraphMessages_mul_two_pow_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop, ∀ n : ℕ, 2 ≤ n →
      (aliceDigraphMessages (n * 2 ^ d) : ℝ) ≤
        (1 + ε) * ((d : ℝ) + Real.logb 2 n) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let ε₁ : ℝ := min (ε / 4) (1 / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by norm_num)
  have hε₁_le_half : ε₁ ≤ 1 / 2 := min_le_right _ _
  have hε₁_le_ε4 : ε₁ ≤ ε / 4 := min_le_left _ _
  let c₁ : ℝ := ε₁ * Real.log 2 / 2
  have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
  let D₁ : ℕ := ⌈3 / c₁ ^ 2 + 5 / ε₁⌉₊ + 5
  rw [Filter.eventually_atTop]
  refine ⟨D₁, fun d hd n hn => ?_⟩
  have hd_ge5 : 5 ≤ d := le_trans (by dsimp [D₁]; omega) hd
  let m := n * 2 ^ d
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
    have h1 : (D₁ : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2 : 3 / c₁ ^ 2 + 5 / ε₁ ≤ (D₁ : ℝ) := by
      dsimp [D₁]
      push_cast
      linarith [Nat.le_ceil (3 / c₁ ^ 2 + 5 / ε₁)]
    linarith
  let r₀ : ℕ := ⌈(1 + ε₁) * X⌉₊
  have hr₀_ge : (1 + ε₁) * X ≤ (r₀ : ℝ) := Nat.le_ceil _
  have hr₀_le : (r₀ : ℝ) ≤ (1 + ε₁) * X + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hm_le_pow : m ≤ 2 ^ r₀ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn_eq : (n : ℝ) = (2 : ℝ) ^ (Real.logb 2 n) :=
      (Real.rpow_logb zero_lt_two one_lt_two.ne' hn_pos).symm
    have hm_real : (m : ℝ) ≤ ((2 ^ r₀ : ℕ) : ℝ) := by
      calc
        (m : ℝ) = (n : ℝ) * (2 : ℝ) ^ (d : ℝ) := by
          dsimp [m]; rw [Real.rpow_natCast]; push_cast; rfl
        _ = (2 : ℝ) ^ (Real.logb 2 n + (d : ℝ)) := by
          nth_rw 1 [hn_eq]
          rw [← Real.rpow_add zero_lt_two]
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
      have h3 : (c₁ * X) ^ 2 ≤ ((2 ^ s₀ : ℕ) : ℝ) := by
        have hy_nn : 0 ≤ ε₁ * Real.log 2 * X :=
          mul_nonneg (mul_nonneg hε₁_pos.le hlog2_pos.le) hX_pos.le
        have hsq := sq_div_two_le_exp_aux hy_nn
        have hdiv_eq : (ε₁ * Real.log 2 * X) / 2 = c₁ * X := by dsimp [c₁]; ring
        rw [hdiv_eq] at hsq
        have hexp_le : Real.exp (ε₁ * Real.log 2 * X) ≤ ((2 ^ s₀ : ℕ) : ℝ) := by
          have hpow2 : Real.exp (ε₁ * Real.log 2 * X) = (2 : ℝ) ^ (ε₁ * X) := by
            rw [show ε₁ * Real.log 2 * X = Real.log 2 * (ε₁ * X) by ring,
              Real.rpow_def_of_pos zero_lt_two]
          rw [hpow2]
          push_cast
          rw [← Real.rpow_natCast (2 : ℝ) s₀]
          exact Real.rpow_le_rpow_of_exponent_le one_le_two hs₀_ge
        exact hsq.trans hexp_le
      exact h1.trans (h2.trans h3)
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

private lemma alicePower_mem_GameAB_of_bipartite
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {σ : RelSignature} {X : RelStructure.{_, _} σ} {Y : RelStructure σ} [Fintype Y.Carrier]
    (hX : X ∈ bipartiteQuantumCSP H Y) (kFn : ℕ → ℕ) (k : ℕ)
    (hkFn : ∀ r, 1 ≤ r → r ≤ Module.finrank ℂ H →
      1 ≤ kFn r ∧ kFn r ≤ k ∧
        ∀ [DecidableEq Y.Carrier] [Nontrivial (EuclideanSpace ℂ (Fin r))],
          Homomorphic (quantumStructure (EuclideanSpace ℂ (Fin r)) Y)
            (alicePower (kFn r) Y)) :
    X ∈ GameAB k Y := by
  classical
  obtain ⟨r, hr1, hrd, hhom⟩ := (thm_quantum_csp_is_csp_repaired H X Y).mp hX
  have hnt_r : Nontrivial (EuclideanSpace ℂ (Fin r)) := by
    have : Nonempty (Fin r) := ⟨⟨0, hr1⟩⟩
    infer_instance
  obtain ⟨hkFn_pos, hkr_le, hsim⟩ := hkFn r hr1 hrd
  have hkFn_ne : NeZero (kFn r) := ⟨Nat.ne_of_gt hkFn_pos⟩
  have hX_mem : X ∈ GameAB (kFn r) Y := by
    rw [thm_algebraic_characterisation_alice_to_bob]
    exact hhom.trans hsim
  exact GameAB_mono hkr_le Y hX_mem

private lemma bobPower_mem_GameBA_of_bipartite
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {σ : RelSignature} {X : RelStructure.{_, _} σ} {Y : RelStructure σ} [Fintype Y.Carrier]
    (hX : X ∈ bipartiteQuantumCSP H Y) (kFn : ℕ → ℕ) (k : ℕ)
    (hkFn : ∀ r, 1 ≤ r → r ≤ Module.finrank ℂ H →
      1 ≤ kFn r ∧ kFn r ≤ k ∧
        ∀ [DecidableEq Y.Carrier] [Nontrivial (EuclideanSpace ℂ (Fin r))],
          Homomorphic (quantumStructure (EuclideanSpace ℂ (Fin r)) Y)
            (bobPower (kFn r) Y)) :
    X ∈ GameBA k Y := by
  classical
  obtain ⟨r, hr1, hrd, hhom⟩ := (thm_quantum_csp_is_csp_repaired H X Y).mp hX
  have hnt_r : Nontrivial (EuclideanSpace ℂ (Fin r)) := by
    have : Nonempty (Fin r) := ⟨⟨0, hr1⟩⟩
    infer_instance
  obtain ⟨hkFn_pos, hkr_le, hsim⟩ := hkFn r hr1 hrd
  have hkFn_ne : NeZero (kFn r) := ⟨Nat.ne_of_gt hkFn_pos⟩
  have hX_mem : X ∈ GameBA (kFn r) Y := by
    rw [thm_algebraic_characterisation_bob_to_alice]
    exact hhom.trans hsim
  exact GameBA_mono hkr_le Y hX_mem

/-! ## General Structures: Arbitrary-State Alice-to-Bob and Bob-to-Alice Simulation -/

/-- Explicit message bound for arbitrary-state bipartite Alice-to-Bob simulation over a
nontrivial finite-dimensional complex Hilbert space $H$ of dimension $d = \dim_{\mathbb{C}}(H)$:
taking $k = \sup_{1 \le r \le d} \max 1\,(\mathrm{aliceCliqueBound}(
  \mathbf{Y}, \chi(\mathbf{Y})^r \cdot f(r)))$,
we have $1 \le k$ and
$\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{H}}(\mathbf{Y}) \subseteq
\mathrm{CSP}^{\to k}(\mathbf{Y})$. -/
theorem thm_main_alice_general_bipartite_explicit
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H]
    {σ : RelSignature} [Fintype σ.Symbol]
    (Y : RelStructure σ) [Fintype Y.Carrier] :
    let d := Module.finrank ℂ H
    let k := (Finset.Icc 1 d).sup fun r =>
      max 1 (aliceCliqueBound σ Y ((chromaticNumber Y) ^ r * quColoringFactor r))
    1 ≤ k ∧ bipartiteQuantumCSP H Y ⊆ GameAB k Y := by
  classical
  dsimp only
  let d := Module.finrank ℂ H
  let kFn : ℕ → ℕ := fun r =>
    max 1 (aliceCliqueBound σ Y ((chromaticNumber Y) ^ r * quColoringFactor r))
  let k := (Finset.Icc 1 d).sup kFn
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Module.finrank_pos (R := ℂ) (M := H))
  have hk_pos : 1 ≤ k :=
    le_trans (le_max_left 1 _) (Finset.le_sup (f := kFn) (Finset.mem_Icc.mpr ⟨le_rfl, hd_pos⟩))
  refine ⟨hk_pos, fun X hX => alicePower_mem_GameAB_of_bipartite H hX kFn k fun r hr1 hrd => ?_⟩
  refine ⟨le_max_left 1 _, Finset.le_sup (f := kFn) (Finset.mem_Icc.mpr ⟨hr1, hrd⟩), ?_⟩
  intro _ _
  have hfin_r : Module.finrank ℂ (EuclideanSpace ℂ (Fin r)) = r := by simp
  have hsim := (thm_main_alice_general_explicit.{0, _, _, 0} (EuclideanSpace ℂ (Fin r)) Y).1
  rwa [hfin_r] at hsim

/-- **Arbitrary-State Theorem 3 (Alice-to-Bob Simulation)**: for every finite
$\sigma$-structure $\mathbf{Y}$ over a finite signature $\sigma$ and every nontrivial
finite-dimensional complex Hilbert space $H$, there exists $k \ge 1$ such that
$\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{H}}(\mathbf{Y}) \subseteq
\mathrm{CSP}^{\to k}(\mathbf{Y})$. -/
theorem thm_main_alice_general_bipartite
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H]
    {σ : RelSignature} [Finite σ.Symbol]
    (Y : RelStructure σ) [Fintype Y.Carrier] :
    ∃ k : ℕ, 1 ≤ k ∧ bipartiteQuantumCSP H Y ⊆ GameAB k Y := by
  cases nonempty_fintype σ.Symbol
  exact ⟨_, thm_main_alice_general_bipartite_explicit H Y⟩

/-- **Arbitrary-State Theorem 5 (Bob-to-Alice Simulation)**: for every finite
$\sigma$-structure $\mathbf{Y}$ and every finite-dimensional complex Hilbert space $H$
of dimension $d = \dim_{\mathbb{C}}(H)$, there exists
$k \le \sup_{1 \le r \le d} |Y|^{r + 1} \cdot f(r)$ (with $k = 0$ when $Y = \emptyset$) such that
$\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{H}}(\mathbf{Y}) \subseteq
\mathrm{CSP}^{\leftarrow k}(\mathbf{Y})$. -/
theorem thm_main_bob_general_bipartite
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H]
    {σ : RelSignature} (Y : RelStructure σ) [Fintype Y.Carrier] :
    let d := Module.finrank ℂ H
    let k := (Finset.Icc 1 d).sup fun r =>
      (Fintype.card Y.Carrier) ^ (r + 1) * quColoringFactor r
    bipartiteQuantumCSP H Y ⊆ GameBA k Y := by
  classical
  dsimp only
  let d := Module.finrank ℂ H
  let kFn : ℕ → ℕ := fun r => (Fintype.card Y.Carrier) ^ (r + 1) * quColoringFactor r
  let k := (Finset.Icc 1 d).sup kFn
  intro X hX
  obtain ⟨r, hr1, hrd, hhom⟩ := (thm_quantum_csp_is_csp_repaired H X Y).mp hX
  have hnt_r : Nontrivial (EuclideanSpace ℂ (Fin r)) := by
    have : Nonempty (Fin r) := ⟨⟨0, hr1⟩⟩
    infer_instance
  have hfin_r : Module.finrank ℂ (EuclideanSpace ℂ (Fin r)) = r := by simp
  obtain ⟨k', hk'_le, hsim, _⟩ := thm_main_bob_general.{0, _, _, 0} (EuclideanSpace ℂ (Fin r)) Y
  rw [hfin_r] at hk'_le
  have hX_to_bob : Homomorphic X (bobPower k' Y) := hhom.trans hsim
  have hk'_le_k : k' ≤ k :=
    hk'_le.trans (Finset.le_sup (f := kFn) (Finset.mem_Icc.mpr ⟨hr1, hrd⟩))
  by_cases hk0 : k' = 0
  · subst hk0
    rcases hX_to_bob with ⟨f⟩
    rcases hhom with ⟨g⟩
    have hempX : IsEmpty X.Carrier := ⟨fun x => Fin.elim0 (f x).1⟩
    refine ⟨fun x => IsEmpty.elim hempX x, fun x => IsEmpty.elim hempX x,
      fun _ x _ i => IsEmpty.elim hempX (x i), fun R x hx => ?_⟩
    obtain ⟨F, hsupp, _⟩ := g.map_rel R hx
    obtain ⟨z, hz_ne⟩ := F.exists_ne_zero
    have hz_rel : z ∈ Y.rel R := by
      by_contra hnot
      exact hz_ne (hsupp z hnot)
    exact ⟨fun _ => by convert hz_rel; exact funext fun i => IsEmpty.elim hempX (x i),
      fun i => IsEmpty.elim hempX (x i)⟩
  · have hk'_ne : NeZero k' := ⟨hk0⟩
    have hX_mem : X ∈ GameBA k' Y := by
      rw [thm_algebraic_characterisation_bob_to_alice]
      exact hX_to_bob
    exact GameBA_mono hk'_le_k Y hX_mem

/-! ## Binary Digraphs: Arbitrary-State Exact and Asymptotic Bounds -/

/-- Exact finite-dimension version of Theorem 17(i) for arbitrary-state bipartite quantum
strategies: for any finite digraph $\mathbf{Y}$ and any nontrivial finite-dimensional complex
Hilbert space $H$ of dimension $d = \dim_{\mathbb{C}}(H)$, setting
$k_A = \sup_{1 \le r \le d} \mathrm{aliceDigraphMessages}(
  \chi(\mathbf{Y}) \cdot \mathrm{rogersColorCount}(1/\sqrt{2}, 2r))$,
we have $1 \le k_A$ and
$\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{H}}(\mathbf{Y}) \subseteq
\mathrm{CSP}^{\to k_A}(\mathbf{Y})$. -/
theorem thm_main_digraphs_alice_exact_bipartite
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H]
    (Y : RelStructure binarySig) [Fintype Y.Carrier] :
    let d := Module.finrank ℂ H
    let kA := (Finset.Icc 1 d).sup fun r =>
      aliceDigraphMessages
        (digraphChromaticNumber Y * rogersColorCount (1 / Real.sqrt 2) (2 * r))
    1 ≤ kA ∧ bipartiteQuantumCSP H Y ⊆ GameAB kA Y := by
  classical
  dsimp only
  let d := Module.finrank ℂ H
  let mFn : ℕ → ℕ := fun r =>
    aliceDigraphMessages (digraphChromaticNumber Y * rogersColorCount (1 / Real.sqrt 2) (2 * r))
  let kA := (Finset.Icc 1 d).sup mFn
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Module.finrank_pos (R := ℂ) (M := H))
  have hkA_pos : 1 ≤ kA :=
    le_trans (NeZero.pos (mFn 1)) (Finset.le_sup (f := mFn) (Finset.mem_Icc.mpr ⟨le_rfl, hd_pos⟩))
  refine ⟨hkA_pos, fun X hX => alicePower_mem_GameAB_of_bipartite H hX mFn kA fun r hr1 hrd => ?_⟩
  refine ⟨NeZero.pos (mFn r), Finset.le_sup (f := mFn) (Finset.mem_Icc.mpr ⟨hr1, hrd⟩), ?_⟩
  intro _ _
  have hfin_r : Module.finrank ℂ (EuclideanSpace ℂ (Fin r)) = r := by simp
  exact (thm_main_digraphs_alice_exact.{0, _, 0} (EuclideanSpace ℂ (Fin r)) hfin_r Y).1

/-- Exact finite-dimension version of Theorem 17(ii) for arbitrary-state bipartite quantum
strategies: for any finite loopless digraph $\mathbf{Y}$ and any nontrivial finite-dimensional
complex Hilbert space $H$ of dimension $d = \dim_{\mathbb{C}}(H)$, setting
$k_B = \sup_{1 \le r \le d} (\chi(\mathbf{Y}) \cdot \mathrm{rogersColorCount}(1/\sqrt{2}, 2r))$,
we have $1 \le k_B$ and
$\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{H}}(\mathbf{Y}) \subseteq
\mathrm{CSP}^{\leftarrow k_B}(\mathbf{Y})$. -/
theorem thm_main_digraphs_bob_exact_bipartite
    (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Nontrivial H]
    (Y : RelStructure binarySig) [Fintype Y.Carrier]
    (hloop : IsLooplessDigraph Y) :
    let d := Module.finrank ℂ H
    let kB := (Finset.Icc 1 d).sup fun r =>
      digraphChromaticNumber Y * rogersColorCount (1 / Real.sqrt 2) (2 * r)
    1 ≤ kB ∧ bipartiteQuantumCSP H Y ⊆ GameBA kB Y := by
  classical
  dsimp only
  let d := Module.finrank ℂ H
  let mFn : ℕ → ℕ := fun r =>
    digraphChromaticNumber Y * rogersColorCount (1 / Real.sqrt 2) (2 * r)
  let kB := (Finset.Icc 1 d).sup mFn
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Module.finrank_pos (R := ℂ) (M := H))
  have hmFn_pos : ∀ s : ℕ, 1 ≤ mFn s := fun s => by
    have h1 : 2 ≤ digraphChromaticNumber Y := (digraphChromaticNumber_spec hloop).1
    have h2 : 1 ≤ rogersColorCount (1 / Real.sqrt 2) (2 * s) :=
      rogersColorCount_pos (1 / Real.sqrt 2) (2 * s)
    dsimp [mFn]
    nlinarith
  have hkB_pos : 1 ≤ kB :=
    (hmFn_pos 1).trans (Finset.le_sup (f := mFn) (Finset.mem_Icc.mpr ⟨le_rfl, hd_pos⟩))
  refine ⟨hkB_pos, fun X hX => bobPower_mem_GameBA_of_bipartite H hX mFn kB fun r hr1 hrd => ?_⟩
  refine ⟨hmFn_pos r, Finset.le_sup (f := mFn) (Finset.mem_Icc.mpr ⟨hr1, hrd⟩), ?_⟩
  intro _ _
  have hfin_r : Module.finrank ℂ (EuclideanSpace ℂ (Fin r)) = r := by simp
  exact (thm_main_digraphs_bob_exact.{0, _, 0} (EuclideanSpace ℂ (Fin r)) hfin_r Y hloop).1

/-- **Arbitrary-State Theorem 17 (Binary Digraph Simulation)**: for every $\varepsilon > 0$,
for all sufficiently large Hilbert-space dimensions $d = \dim_{\mathbb{C}}(H)$ and every finite
digraph $\mathbf{Y}$, there exist $k_A, k_B \ge 1$ with
$k_A \le (1 + \varepsilon)(d + \log_2 \chi(\mathbf{Y}))$ and
$k_B \le \chi(\mathbf{Y}) \cdot (2 + \varepsilon)^{d - 1}$ (when $\mathbf{Y}$ is loopless, and
$k_A = k_B = 1$ when $\mathbf{Y}$ has a loop) such that
$\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{H}}(\mathbf{Y}) \subseteq
\mathrm{CSP}^{\to k_A}(\mathbf{Y})$
and
$\mathrm{CSP}_{\mathrm{bip}}^{\mathbb{H}}(\mathbf{Y}) \subseteq
\mathrm{CSP}^{\leftarrow k_B}(\mathbf{Y})$. -/
theorem thm_main_digraphs_bipartite {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in Filter.atTop,
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
        [Nontrivial H], Module.finrank ℂ H = d →
        ∀ (Y : RelStructure binarySig) [Fintype Y.Carrier] [DecidableEq Y.Carrier],
          (∃ kA : ℕ, 1 ≤ kA ∧
            (IsLooplessDigraph Y →
              (kA : ℝ) ≤ (1 + ε) * ((d : ℝ) + Real.logb 2 (digraphChromaticNumber Y))) ∧
            bipartiteQuantumCSP H Y ⊆ GameAB kA Y) ∧
          (∃ kB : ℕ, 1 ≤ kB ∧
            (IsLooplessDigraph Y →
              (kB : ℝ) ≤ (digraphChromaticNumber Y : ℝ) * (2 + ε) ^ (d - 1)) ∧
            bipartiteQuantumCSP H Y ⊆ GameBA kB Y) := by
  obtain ⟨D_A1, hD_A1⟩ := Filter.eventually_atTop.mp (eventually_aliceDigraphMessages_le hε)
  obtain ⟨D_A2, hD_A2⟩ :=
    Filter.eventually_atTop.mp (eventually_aliceDigraphMessages_mul_two_pow_le hε)
  obtain ⟨D_B, hD_B⟩ := Filter.eventually_atTop.mp (eventually_rogersColorCount_two_mul_le hε)
  let rogFn : ℕ → ℕ := fun r => rogersColorCount (1 / Real.sqrt 2) (2 * r)
  let R_A : ℕ := (Finset.Icc 1 D_A1).sup rogFn
  let R_B : ℕ := (Finset.Icc 1 D_B).sup rogFn
  let D_all := max (max D_A1 D_A2) (max (max D_B 1) (max R_A (R_B + 1)))
  rw [Filter.eventually_atTop]
  refine ⟨D_all, fun d hd H _ _ _ _ hfin Y _ _ => ?_⟩
  have hd_A1 : D_A1 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd
  have hd_A2 : D_A2 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd
  have hd_B : D_B ≤ d :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hd
  have hd_1 : 1 ≤ d :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hd
  have hd_RA : R_A ≤ d :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hd
  have hd_RB : R_B + 1 ≤ d :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hd
  by_cases hloop : IsLooplessDigraph Y
  · have hchi_ge2 : 2 ≤ digraphChromaticNumber Y := (digraphChromaticNumber_spec hloop).1
    obtain ⟨hkA_pos, hsubA⟩ := thm_main_digraphs_alice_exact_bipartite H Y
    obtain ⟨hkB_pos, hsubB⟩ := thm_main_digraphs_bob_exact_bipartite H Y hloop
    rw [hfin] at hkA_pos hsubA hkB_pos hsubB
    let mAFn : ℕ → ℕ := fun r => aliceDigraphMessages (digraphChromaticNumber Y * rogFn r)
    let mBFn : ℕ → ℕ := fun r => digraphChromaticNumber Y * rogFn r
    let kA := (Finset.Icc 1 d).sup mAFn
    let kB := (Finset.Icc 1 d).sup mBFn
    refine ⟨⟨kA, hkA_pos, fun _ => ?_, hsubA⟩, ⟨kB, hkB_pos, fun _ => ?_, hsubB⟩⟩
    · have hnat : kA ≤ ⌊(1 + ε) * ((d : ℝ) + Real.logb 2 (digraphChromaticNumber Y))⌋₊ := by
        refine Finset.sup_le fun r hr => Nat.le_floor ?_
        rw [Finset.mem_Icc] at hr
        by_cases hrD : D_A1 ≤ r
        · refine (hD_A1 r hrD (digraphChromaticNumber Y) hchi_ge2).trans ?_
          have hrd_real : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr.2
          nlinarith
        · have hr_le_D : r ≤ D_A1 := by omega
          have hrog_le : rogFn r ≤ 2 ^ d := by
            have h1 : rogFn r ≤ R_A :=
              Finset.le_sup (f := rogFn) (Finset.mem_Icc.mpr ⟨hr.1, hr_le_D⟩)
            have h2 : R_A ≤ 2 ^ R_A := Nat.lt_two_pow_self.le
            exact (h1.trans h2).trans (Nat.pow_le_pow_right zero_lt_two hd_RA)
          have hmsg_le : mAFn r ≤ aliceDigraphMessages (digraphChromaticNumber Y * 2 ^ d) :=
            aliceDigraphMessages_mono (Nat.mul_le_mul_left _ hrog_le)
          have hcast :
              (mAFn r : ℝ) ≤ (aliceDigraphMessages (digraphChromaticNumber Y * 2 ^ d) : ℝ) := by
            exact_mod_cast hmsg_le
          exact hcast.trans (hD_A2 d hd_A2 (digraphChromaticNumber Y) hchi_ge2)
      have hcast : (kA : ℝ) ≤
          (⌊(1 + ε) * ((d : ℝ) + Real.logb 2 (digraphChromaticNumber Y))⌋₊ : ℝ) := by
        exact_mod_cast hnat
      have hnn : 0 ≤ (1 + ε) * ((d : ℝ) + Real.logb 2 (digraphChromaticNumber Y)) := by
        have : (2 : ℝ) ≤ (digraphChromaticNumber Y : ℝ) := by exact_mod_cast hchi_ge2
        have : 0 ≤ Real.logb 2 (digraphChromaticNumber Y) :=
          Real.logb_nonneg one_lt_two (by linarith)
        positivity
      exact hcast.trans (Nat.floor_le hnn)
    · have hnat : kB ≤ ⌊(digraphChromaticNumber Y : ℝ) * (2 + ε) ^ (d - 1)⌋₊ := by
        refine Finset.sup_le fun r hr => Nat.le_floor ?_
        rw [Finset.mem_Icc] at hr
        have hchi_nn : (0 : ℝ) ≤ (digraphChromaticNumber Y : ℝ) := Nat.cast_nonneg _
        by_cases hrD : D_B ≤ r
        · have h1 := hD_B r hrD
          have h2 : (2 + ε) ^ (r - 1) ≤ (2 + ε) ^ (d - 1) :=
            pow_le_pow_right₀ (by linarith) (by omega)
          dsimp [mBFn, rogFn]
          push_cast
          exact mul_le_mul_of_nonneg_left (h1.trans h2) hchi_nn
        · have hr_le_D : r ≤ D_B := by omega
          have h1 : rogFn r ≤ R_B :=
            Finset.le_sup (f := rogFn) (Finset.mem_Icc.mpr ⟨hr.1, hr_le_D⟩)
          have h1_real : (rogFn r : ℝ) ≤ (d - 1 : ℝ) := by
            have : (rogFn r : ℝ) ≤ (R_B : ℝ) := by exact_mod_cast h1
            have : (R_B : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast hd_RB
            linarith
          have h2 : (d - 1 : ℝ) ≤ (2 + ε) ^ (d - 1) := by
            have hnat_pow : d - 1 ≤ 2 ^ (d - 1) := Nat.lt_two_pow_self.le
            have hreal_pow : ((d - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by exact_mod_cast hnat_pow
            rw [Nat.cast_sub hd_1, Nat.cast_one] at hreal_pow
            have hbase : (2 : ℝ) ≤ 2 + ε := by linarith
            exact hreal_pow.trans (pow_le_pow_left₀ zero_le_two hbase (d - 1))
          dsimp [mBFn]
          push_cast
          exact mul_le_mul_of_nonneg_left (h1_real.trans h2) hchi_nn
      have hcast : (kB : ℝ) ≤
          (⌊(digraphChromaticNumber Y : ℝ) * (2 + ε) ^ (d - 1)⌋₊ : ℝ) := by
        exact_mod_cast hnat
      have hnn : 0 ≤ (digraphChromaticNumber Y : ℝ) * (2 + ε) ^ (d - 1) := by positivity
      exact hcast.trans (Nat.floor_le hnn)
  · refine ⟨⟨1, le_rfl, fun h => (hloop h).elim, fun X hX => ?_⟩,
            ⟨1, le_rfl, fun h => (hloop h).elim, fun X hX => ?_⟩⟩
    · obtain ⟨r, _, _, hhom⟩ := (thm_quantum_csp_is_csp_repaired H X Y).mp hX
      rw [thm_algebraic_characterisation_alice_to_bob]
      exact hhom.trans
        (homomorphic_alicePower_of_hasLoop 1 (quantumStructure (EuclideanSpace ℂ (Fin r)) Y) hloop)
    · obtain ⟨r, _, _, hhom⟩ := (thm_quantum_csp_is_csp_repaired H X Y).mp hX
      rw [thm_algebraic_characterisation_bob_to_alice]
      exact hhom.trans
        (homomorphic_bobPower_of_hasLoop 1 (quantumStructure (EuclideanSpace ℂ (Fin r)) Y) hloop)

end

end Papers.arxiv_2503_23206
