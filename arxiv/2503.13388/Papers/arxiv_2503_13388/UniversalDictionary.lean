module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Antonio Falcó, Daniela Falcó--Pomares, and Hermann G. Matthies, "A mathematical model for a
universal digital quantum computer with an application to the Grover-Rudolph algorithm",
arXiv:2503.13388 (v5), https://arxiv.org/abs/2503.13388. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2503_13388.UnitaryEmbeddings

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Data.List.Chain

/-!
# Universal Quantum Dictionaries and Quantum Circuits

Formalization of the universality theorems and quantum circuit decomposition from Section 3.3 and
Appendix B of Falcó, Falcó--Pomares, and Matthies (`arXiv:2503.13388v5`),
proved under standard Lean axioms.

## Main declarations

- `reduction_to_first_axis_of_two_le`, `reduction_to_first_axis`: reduction of nonzero `ψ ∈ ℂ^N`
  (`2 ≤ N`, and in particular `3 ≤ N`) to `(‖ψ‖, 0, …, 0)^T` via `N - 1` two-level unitary gates.
- `universal_dictionary_extended_step`, `universal_dictionary_extended`, `universal_dictionary`,
  `general_universal_dictionary`, `isUniversalDictionary_elementaryQuantumGates`: universality of
  `QG(N)` in `U(N)` for `2 ≤ N` using `N * (N - 1) / 2` gates.
- `IsQuantumCircuit`, `exists_isQuantumCircuit_of_subset_elementaryQuantumGates`,
  `exists_isQuantumCircuit`, `pauliXUnitary`, `circuitGateOneThree`, `circuitGateTwoThree`,
  `isQuantumCircuit_length_two_witness`.

## Source correspondence

- Section 3.3 (`arXiv:2503.13388v5`, lines 1005–1039):
  `isUniversalDictionary_elementaryQuantumGates`, `IsQuantumCircuit`,
  `exists_isQuantumCircuit_of_subset_elementaryQuantumGates`, `exists_isQuantumCircuit`.
- Appendix B (`\label{Appendix_A}`, lines 1961–2226): `reduction_to_first_axis`,
  `universal_dictionary_extended`, `general_universal_dictionary`, and `universal_dictionary`.

## Formalization Notes

None (`universal_dictionary_extended` holds as stated via spectral diagonalization; left reduction
`Z U = down_N(U')` yields `U = Z^⋆ down_N(U')` in `universal_dictionary_extended_step`).
-/

public section

open scoped Matrix

namespace Papers.arxiv_2503_13388

/-! ### Reduction lemma and universality of elementary quantum gates -/

private lemma sqrt_norm_sq_add_sq_props {a b : ℂ} (hab : ¬(a = 0 ∧ b = 0)) :
    (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : ℂ) ≠ 0 ∧
      star a * a + star b * b = (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : ℂ) ^ 2 := by
  refine ⟨Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 ?_).ne', ?_⟩
  · rcases not_and_or.1 hab with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.2 ha)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.2 hb))
  · rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
      RCLike.star_def, RCLike.conj_mul, RCLike.conj_mul]; norm_cast

private noncomputable def elimSecondUnitary (a b : ℂ) (hab : ¬(a = 0 ∧ b = 0)) :
    Matrix.unitaryGroup (Fin 2) ℂ := by
  let r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
  obtain ⟨hr0, hr_sq⟩ := sqrt_norm_sq_add_sq_props hab
  have hr_star : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  refine ⟨Matrix.of fun i j : Fin 2 => match i.val, j.val with
    | 0, 0 => star a / (r : ℂ) | 0, 1 => star b / (r : ℂ)
    | 1, 0 => b / (r : ℂ) | _, _ => -a / (r : ℂ), ?_⟩
  rw [Matrix.mem_unitaryGroup_iff]; ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.of_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, star_div₀, star_star, star_neg, hr_star,
      zero_ne_one, one_ne_zero, ↓reduceIte]
  · rw [show star a / (r : ℂ) * (a / (r : ℂ)) + star b / (r : ℂ) * (b / (r : ℂ)) =
        (star a * a + star b * b) / (r : ℂ) ^ 2 by ring, hr_sq, div_self (pow_ne_zero 2 hr0)]
  · ring
  · ring
  · rw [show b / (r : ℂ) * (star b / (r : ℂ)) + -a / (r : ℂ) * (-star a / (r : ℂ)) =
        (star a * a + star b * b) / (r : ℂ) ^ 2 by ring, hr_sq, div_self (pow_ne_zero 2 hr0)]

private lemma elimSecondUnitary_mulVec_zero (a b : ℂ) (hab : ¬(a = 0 ∧ b = 0)) :
    (elimSecondUnitary a b hab).1 0 0 * a + (elimSecondUnitary a b hab).1 0 1 * b =
      (Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2) : ℂ) := by
  set r : ℝ := Real.sqrt (‖a‖ ^ 2 + ‖b‖ ^ 2)
  obtain ⟨hr0, hr_sq⟩ := sqrt_norm_sq_add_sq_props hab
  simp only [elimSecondUnitary, Matrix.of_apply, Fin.val_zero, Fin.val_one]
  calc star a / (r : ℂ) * a + star b / (r : ℂ) * b = (star a * a + star b * b) / (r : ℂ) := by ring
    _ = (r : ℂ) := by rw [hr_sq, sq, mul_div_cancel_right₀ (r : ℂ) hr0]
private lemma elimSecondUnitary_mulVec_one (a b : ℂ) (hab : ¬(a = 0 ∧ b = 0)) :
    (elimSecondUnitary a b hab).1 1 0 * a + (elimSecondUnitary a b hab).1 1 1 * b = 0 := by
  simp only [elimSecondUnitary, Matrix.of_apply, Fin.val_zero, Fin.val_one]; ring

private lemma val_list_prod_unitary {N : ℕ} (L : List (Matrix.unitaryGroup (Fin N) ℂ)) :
    (L.map Subtype.val).prod = (L.prod : Matrix (Fin N) (Fin N) ℂ) := by
  induction L with | nil => rfl | cons _ _ _ => simp
private lemma prod_map_val_emb {N : ℕ}
    (L : List (Matrix.unitaryGroup (Fin 2) ℂ × UnitaryEmbedding 2 N)) :
    (L.map fun p => (p.2 p.1).1).prod =
      (L.map fun p : Matrix.unitaryGroup (Fin 2) ℂ × UnitaryEmbedding 2 N => p.2 p.1).prod.1 := by
  rw [← val_list_prod_unitary]; simp [Function.comp_def]
private lemma prod_map_emb {M K : ℕ} (emb : UnitaryEmbedding M K)
    (L : List (Matrix.unitaryGroup (Fin 2) ℂ × UnitaryEmbedding 2 M)) :
    ((L.map fun p => (p.1, emb.comp p.2)).map fun p => p.2 p.1).prod =
      emb (L.map fun p => p.2 p.1).prod := by
  induction L with
  | nil => simp
  | cons p ps ih => simp only [List.map_cons, List.prod_cons, ih, UnitaryEmbedding.comp_apply,
      UnitaryEmbedding.map_mul]

private lemma reduction_aux : ∀ (N : ℕ) (hN : 2 ≤ N) (ψ : Fin N → ℂ), ψ ≠ 0 →
    ∃ L : List (Matrix.unitaryGroup (Fin 2) ℂ × UnitaryEmbedding 2 N), L.length = N - 1 ∧
      (L.map fun p => (p.2 p.1).1).prod *ᵥ ψ =
        (‖WithLp.toLp 2 ψ‖ : ℂ) • Pi.single ⟨0, by omega⟩ (1 : ℂ)
  | 0, hN, _, _ | 1, hN, _, _ => by omega
  | 2, _, ψ, hψ => by
    let i₀ : Fin 2 := ⟨0, by omega⟩; let i₁ : Fin 2 := ⟨1, by omega⟩
    have hab : ¬(ψ i₀ = 0 ∧ ψ i₁ = 0) := fun ⟨h0, h1⟩ =>
      hψ (funext fun i => by fin_cases i; exacts [h0, h1])
    refine ⟨[(elimSecondUnitary (ψ i₀) (ψ i₁) hab,
      twoLevelEmbedding 2 i₀ i₁ (Fin.mk_lt_mk.2 Nat.zero_lt_one))], rfl, ?_⟩
    have hnorm : ‖WithLp.toLp 2 ψ‖ = Real.sqrt (‖ψ i₀‖ ^ 2 + ‖ψ i₁‖ ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; rfl
    ext i; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    fin_cases i
    · change ((twoLevelEmbedding 2 i₀ i₁ _ _).1 *ᵥ ψ) i₀ = _
      rw [twoLevelEmbedding_mulVec_fst, elimSecondUnitary_mulVec_zero, hnorm]; simp [i₀]
    · change ((twoLevelEmbedding 2 i₀ i₁ _ _).1 *ᵥ ψ) i₁ = _
      rw [twoLevelEmbedding_mulVec_snd, elimSecondUnitary_mulVec_one]; simp
  | m + 3, _, ψ, hψ => by
    let ψ' : Fin (m + 2) → ℂ := Fin.init ψ; let a : ℂ := ψ (Fin.last (m + 2))
    let zeroFin : Fin (m + 3) := ⟨0, by omega⟩; let zeroFin' : Fin (m + 2) := ⟨0, by omega⟩
    obtain ⟨L', hL'_len, hL'_vec⟩ :
        ∃ L' : List (Matrix.unitaryGroup (Fin 2) ℂ × UnitaryEmbedding 2 (m + 2)),
          L'.length = m + 1 ∧ (L'.map fun p => (p.2 p.1).1).prod *ᵥ ψ' =
            (‖WithLp.toLp 2 ψ'‖ : ℂ) • Pi.single zeroFin' (1 : ℂ) := by
      by_cases hψ' : ψ' = 0
      · exact ⟨List.replicate (m + 1) (1, twoLevelEmbedding (m + 2) ⟨0, by omega⟩ ⟨1, by omega⟩
          (Fin.mk_lt_mk.2 Nat.zero_lt_one)), by simp,
          by rw [List.prod_eq_one (by simp), Matrix.one_mulVec, hψ']; simp⟩
      · exact reduction_aux (m + 2) (by omega) ψ' hψ'
    let L₁ := L'.map fun p => (p.1, (upEmbSucc (m + 2)).comp p.2)
    let r' : ℝ := ‖WithLp.toLp 2 ψ'‖
    have hab : ¬((r' : ℂ) = 0 ∧ a = 0) := fun ⟨hr0, ha0⟩ =>
      have hr'0 : ψ' = 0 := congrArg WithLp.ofLp (norm_eq_zero.1 (Complex.ofReal_eq_zero.1 hr0))
      hψ (funext fun i => Fin.lastCases ha0 (congrFun hr'0) i)
    let V := elimSecondUnitary (r' : ℂ) a hab
    have hij : zeroFin < Fin.last (m + 2) := by simp [zeroFin, Fin.lt_def]
    refine ⟨(V, twoLevelEmbedding (m + 3) zeroFin (Fin.last (m + 2)) hij) :: L₁,
      by simp [L₁, hL'_len], ?_⟩
    have hstep1 : (L₁.map fun p => (p.2 p.1).1).prod *ᵥ ψ =
        (Fin.snoc ((r' : ℂ) • Pi.single zeroFin' (1 : ℂ)) a : Fin (m + 3) → ℂ) := by
      rw [prod_map_val_emb, prod_map_emb, ← Fin.snoc_init_self ψ, upEmbSucc_mulVec_snoc,
        ← prod_map_val_emb, hL'_vec]
    simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec, hstep1]
    have hnorm : ‖WithLp.toLp 2 ψ‖ = Real.sqrt (‖(r' : ℂ)‖ ^ 2 + ‖a‖ ^ 2) := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc, Complex.norm_real, Real.norm_eq_abs,
        sq_abs, show r' ^ 2 = ∑ k : Fin (m + 2), ‖ψ k.castSucc‖ ^ 2 by
          simpa [r', ψ', Fin.init] using EuclideanSpace.norm_sq_eq (WithLp.toLp 2 ψ')]
    have h0c : zeroFin'.castSucc = zeroFin := rfl
    have h0 : (Fin.snoc ((r' : ℂ) • Pi.single zeroFin' (1 : ℂ)) a : Fin (m + 3) → ℂ) zeroFin =
        (r' : ℂ) := by rw [← h0c, Fin.snoc_castSucc]; simp [zeroFin']
    ext i; refine Fin.lastCases ?_ (fun k => ?_) i
    · have hne : Fin.last (m + 2) ≠ zeroFin := Fin.ne_of_val_ne (Nat.succ_ne_zero _)
      rw [twoLevelEmbedding_mulVec_snd, h0, Fin.snoc_last, elimSecondUnitary_mulVec_one,
        Pi.smul_apply, Pi.single_eq_of_ne hne, smul_zero]
    · by_cases hk : k = zeroFin'
      · subst hk; rw [h0c, twoLevelEmbedding_mulVec_fst, h0, Fin.snoc_last,
          elimSecondUnitary_mulVec_zero, hnorm, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one]
      · have hk0 : k.castSucc ≠ zeroFin := fun h =>
          hk (Fin.ext (by simpa [zeroFin, zeroFin'] using congrArg Fin.val h))
        rw [twoLevelEmbedding_mulVec_of_ne hij V _ hk0 (Fin.castSucc_ne_last k),
          Fin.snoc_castSucc, Pi.smul_apply, Pi.single_eq_of_ne hk, smul_zero,
          Pi.smul_apply, Pi.single_eq_of_ne hk0, smul_zero]

/-- Given a nonzero vector `ψ ∈ ℂ^N` (`2 ≤ N`), there exist `N - 1` elementary two-level
unitary gates whose product sends `ψ` to `(‖ψ‖, 0, …, 0)^T`. -/
theorem reduction_to_first_axis_of_two_le {N : ℕ} (hN : 2 ≤ N) (ψ : Fin N → ℂ) (hψ : ψ ≠ 0) :
    ∃ L : List (Matrix.unitaryGroup (Fin 2) ℂ × UnitaryEmbedding 2 N), L.length = N - 1 ∧
      (L.map fun p => (p.2 p.1).1).prod *ᵥ ψ =
        (‖WithLp.toLp 2 ψ‖ : ℂ) • Pi.single ⟨0, by omega⟩ 1 := by
  exact reduction_aux N hN ψ hψ

/-- Given a nonzero vector `ψ ∈ ℂ^N` (`3 ≤ N`), there exist `N - 1` elementary two-level
unitary gates whose product sends `ψ` to `(‖ψ‖, 0, …, 0)^T`. -/
theorem reduction_to_first_axis {N : ℕ} (hN : 3 ≤ N) (ψ : Fin N → ℂ) (hψ : ψ ≠ 0) :
    ∃ L : List (Matrix.unitaryGroup (Fin 2) ℂ × UnitaryEmbedding 2 N), L.length = N - 1 ∧
      (L.map fun p => (p.2 p.1).1).prod *ᵥ ψ =
        (‖WithLp.toLp 2 ψ‖ : ℂ) • Pi.single ⟨0, by omega⟩ 1 := by
  exact reduction_to_first_axis_of_two_le (by omega) ψ hψ

private lemma list_star_prod {G : Type*} [Monoid G] [StarMul G] (L : List G) :
    star L.prod = (L.reverse.map star).prod := by
  induction L with
  | nil => simp
  | cons g gs ih => simp [List.prod_cons, star_mul, ih, List.reverse_cons]

/-- Constructive inductive step for `U ∈ U(N)` (`3 ≤ N`): `N - 1` elementary gates reduce `U` on
the left to `down_N(U')` for some `U' ∈ U(N - 1)`, yielding `U` as the reversed adjoint product
followed by `down_N(U')`. -/
theorem universal_dictionary_extended_step {N : ℕ} (hN : 3 ≤ N)
    (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ (L : List (Matrix.unitaryGroup (Fin 2) ℂ × UnitaryEmbedding 2 N))
      (U' : Matrix.unitaryGroup (Fin (N - 1)) ℂ), L.length = N - 1 ∧
      (L.map fun p => p.2 p.1).prod * U = downEmbedding N (by omega) U' ∧
      U = (L.reverse.map fun p => p.2 (star p.1)).prod * downEmbedding N (by omega) U' := by
  let zeroFin : Fin N := ⟨0, by omega⟩; let ψ : Fin N → ℂ := fun i => U.1 i zeroFin
  have hcol_norm : ∑ i : Fin N, ‖ψ i‖ ^ 2 = 1 := by
    have hu := congrFun (congrFun U.2.1 zeroFin) zeroFin
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hu; simp only [Matrix.star_apply] at hu
    exact Complex.ofReal_inj.1 (by push_cast; simpa [ψ, RCLike.conj_mul] using hu)
  have hnorm1 : ‖WithLp.toLp 2 ψ‖ = 1 := by rw [EuclideanSpace.norm_eq, hcol_norm, Real.sqrt_one]
  obtain ⟨L, hL_len, hL_vec⟩ :=
    reduction_to_first_axis hN ψ (fun h0 => absurd hnorm1 (by simp [h0]))
  let Z : Matrix.unitaryGroup (Fin N) ℂ := (L.map fun p => p.2 p.1).prod
  have hZU_col : ∀ i : Fin N, (Z * U).1 i zeroFin = (Pi.single zeroFin 1 : Fin N → ℂ) i := by
    intro i; have h1 : (Z * U).1 i zeroFin = ((Z.1 * U.1) *ᵥ Pi.single zeroFin 1) i := by simp
    rw [h1, ← Matrix.mulVec_mulVec, show U.1 *ᵥ Pi.single zeroFin 1 = ψ by ext k; simp [ψ],
      ← prod_map_val_emb, hL_vec, hnorm1, Complex.ofReal_one, one_smul]
  have h00 : (Z * U).1 ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
    simpa [zeroFin] using hZU_col ⟨0, by omega⟩
  have hcol : ∀ k : Fin (N - 1), (Z * U).1 ⟨k.val + 1, by omega⟩ ⟨0, by omega⟩ = 0 := fun k => by
    have hne : (⟨k.val + 1, by omega⟩ : Fin N) ≠ zeroFin :=
      Fin.ne_of_val_ne (Nat.succ_ne_zero k.val)
    simpa [zeroFin, hne] using hZU_col ⟨k.val + 1, by omega⟩
  obtain ⟨U', hU'⟩ := exists_downEmbedding_eq_of_col_zero (by omega) h00 hcol
  refine ⟨L, U', hL_len, hU'.symm, ?_⟩
  rw [show U = star Z * (Z * U) by rw [← mul_assoc, Unitary.star_mul_self, one_mul], ← hU',
    list_star_prod, ← List.map_reverse, List.map_map]
  simp only [Function.comp_def, UnitaryEmbedding.map_star]

private lemma exp_ofReal_mul_I_mem_unitary (t : ℝ) :
    Complex.exp ((t : ℂ) * Complex.I) ∈ unitary ℂ := by
  rw [Unitary.mem_iff, RCLike.star_def, RCLike.conj_mul, RCLike.mul_conj,
    Complex.norm_exp_ofReal_mul_I]; norm_num

open scoped Matrix.Norms.L2Operator in
private lemma exists_unitary_diagonalization {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ (W : Matrix.unitaryGroup (Fin N) ℂ) (d : Fin N → unitary ℂ),
      U = W * ⟨Matrix.diagonal (fun k => (d k).1),
        Matrix.diagonal_mem_unitary.2 (Pi.mem_unitary_iff.2 fun k => (d k).2)⟩ * star W := by
  classical
  let M_N := Matrix (Fin N) (Fin N) ℂ
  have hinj : Set.InjOn (fun θ : ℝ => -Complex.exp (θ * Complex.I)) (Set.Ioo 0 1) := by
    intro θ₁ hθ₁ θ₂ hθ₂ h_eq
    have h_exp : Circle.exp θ₁ = Circle.exp θ₂ :=
      Subtype.ext (by simpa [Circle.coe_exp] using neg_inj.1 h_eq)
    rw [← Circle.arg_exp (x := θ₁) (by linarith [hθ₁.1, Real.pi_pos])
      (by linarith [hθ₁.2, Real.two_le_pi]), ← Circle.arg_exp (x := θ₂)
      (by linarith [hθ₂.1, Real.pi_pos]) (by linarith [hθ₂.2, Real.two_le_pi]), h_exp]
  obtain ⟨_, ⟨θ, _, rfl⟩, hθ⟩ :=
    (((Set.Ioo_infinite zero_lt_one).image hinj).sdiff U.1.finite_spectrum).nonempty
  let c : ℂ := Complex.exp ((-θ : ℝ) * Complex.I)
  have hc0 : c ≠ 0 := Complex.exp_ne_zero _
  let U₁ : unitary M_N := ⟨c • U.1, by
    obtain ⟨h1, h2⟩ := Unitary.mem_iff.1 U.2
    obtain ⟨hc1, hc2⟩ := Unitary.mem_iff.1 (exp_ofReal_mul_I_mem_unitary (-θ))
    rw [Unitary.mem_iff, star_smul, smul_mul_smul_comm, smul_mul_smul_comm,
      h1, h2, hc1, hc2, one_smul]; exact ⟨rfl, rfl⟩⟩
  have hspec1 : -1 ∉ spectrum ℂ U₁.1 := fun hmem => spectrum.mem_iff.1 hmem (by
    rw [show algebraMap ℂ M_N (-1) - U₁.1 =
        algebraMap ℂ M_N c * (algebraMap ℂ M_N (-c⁻¹) - U.1) by
      dsimp only [U₁]; rw [mul_sub, ← map_mul, mul_neg, mul_inv_cancel₀ hc0, Algebra.smul_def]]
    refine ((Units.mk0 c hc0).isUnit.map (algebraMap ℂ M_N)).mul ?_
    rw [show c⁻¹ = Complex.exp (θ * Complex.I) by simp [c, Complex.exp_neg]]
    rwa [spectrum.mem_iff, not_not] at hθ)
  let H : M_N := (Unitary.argSelfAdjoint U₁).1
  have hH : H.IsHermitian := by
    rw [Matrix.IsHermitian, ← Matrix.star_eq_conjTranspose]; exact (Unitary.argSelfAdjoint U₁).2
  let W : Matrix.unitaryGroup (Fin N) ℂ := hH.eigenvectorUnitary
  have hsmul_diag (z : ℂ) (f : Fin N → ℂ) :
      z • Matrix.diagonal f = Matrix.diagonal (fun k => z * f k) := by
    ext i j; simp [Matrix.diagonal_apply, mul_ite]
  have hexp_diag : NormedSpace.exp (Complex.I • H) =
      W.1 * Matrix.diagonal (fun k => Complex.exp ((hH.eigenvalues k : ℂ) * Complex.I)) *
        (star W).1 := by
    have hIH : Complex.I • H = (Unitary.toUnits W : M_N) *
        Matrix.diagonal (fun k => Complex.I * (hH.eigenvalues k : ℂ)) *
        (↑((Unitary.toUnits W)⁻¹) : M_N) := by
      calc Complex.I • H = Complex.I • ((Unitary.toUnits W : M_N) *
              Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) *
              (↑((Unitary.toUnits W)⁻¹) : M_N)) := congrArg (Complex.I • ·) hH.spectral_theorem
        _ = _ := by rw [← smul_mul_assoc, ← mul_smul_comm, hsmul_diag]; rfl
    rw [hIH, Matrix.exp_units_conj, Matrix.exp_diagonal,
      show (NormedSpace.exp fun k => Complex.I * (hH.eigenvalues k : ℂ)) =
        fun k => Complex.exp ((hH.eigenvalues k : ℂ) * Complex.I) from funext fun k => by
          rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, mul_comm]]; rfl
  let d : Fin N → unitary ℂ := fun k => ⟨Complex.exp ((θ + hH.eigenvalues k : ℝ) * Complex.I),
    exp_ofReal_mul_I_mem_unitary (θ + hH.eigenvalues k)⟩
  refine ⟨W, d, Subtype.ext ?_⟩
  have hexp_eq : NormedSpace.exp (Complex.I • H) = c • U.1 := by
    simpa [H, selfAdjoint.expUnitary_coe] using congrArg Subtype.val
      (expUnitary_argSelfAdjoint ((Unitary.norm_sub_one_lt_two_iff U₁.2).2 hspec1))
  simp only [Submonoid.coe_mul]
  rw [show U.1 = Complex.exp (θ * Complex.I) • NormedSpace.exp (Complex.I • H) by
    rw [hexp_eq, smul_smul, show Complex.exp (θ * Complex.I) * c = 1 by
      simp only [c, ← Complex.exp_add]; norm_num, one_smul],
    hexp_diag, ← smul_mul_assoc, ← mul_smul_comm, hsmul_diag]
  congr 2; ext k; dsimp only [d]; simp only [← Complex.exp_add, Complex.ofReal_add, add_mul]

private lemma unitary_conj_mul' {N : ℕ} (W A B : Matrix.unitaryGroup (Fin N) ℂ) :
    (W * A * star W) * (W * B * star W) = W * (A * B) * star W := by
  calc (W * A * star W) * (W * B * star W)
      = W * A * (star W * W) * B * star W := by simp only [mul_assoc]
    _ = W * (A * B) * star W := by rw [Unitary.star_mul_self, mul_one]; simp only [mul_assoc]

private def diagonalTwoUnitary (a b : unitary ℂ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![a.1, b.1], by
    rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]; intro i; fin_cases i; exacts [a.2, b.2]⟩
private lemma twoLevelEmbedding_diagonal {N : ℕ} {i j : Fin N} (hij : i < j) (a b : unitary ℂ) :
    (twoLevelEmbedding N i j hij (diagonalTwoUnitary a b)).1 =
      Matrix.diagonal fun p => if p = i then a.1 else if p = j then b.1 else 1 := by
  ext p q; by_cases hp : p = i ∨ p = j
  · by_cases hq : q = i ∨ q = j
    · rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
        simp [diagonalTwoUnitary, hij.ne, hij.ne']
    · push Not at hq; rw [twoLevelEmbedding_apply_of_ne hij _ (Or.inr hq)]
      simp [show p ≠ q by rintro rfl; exact hp.elim hq.1 hq.2]
  · push Not at hp; rw [twoLevelEmbedding_apply_of_ne hij _ (Or.inl hp)]
    simp [Matrix.diagonal_apply, hp.1, hp.2]

private lemma prod_list_single_mul {m : ℕ} (k₀ : Fin m) (f : Fin m → ℂ)
    (hf : ∀ k, k ≠ k₀ → f k = 1) (ks : List (Fin m)) (hmem : k₀ ∈ ks) (hnodup : ks.Nodup) :
    (ks.map f).prod = f k₀ := by
  induction ks with
  | nil => simp at hmem
  | cons k ks ih =>
    rw [List.nodup_cons] at hnodup; rw [List.mem_cons] at hmem; rw [List.map_cons, List.prod_cons]
    rcases hmem with rfl | hmem'
    · rw [List.prod_eq_one (by simpa using fun x hx => hf x (fun h => hnodup.1 (h ▸ hx))),
        mul_one]
    · rw [hf k (fun h => hnodup.1 (h ▸ hmem')), one_mul, ih hmem' hnodup.2]
private lemma unitary_list_prod_diagonal {N : ℕ} (L : List (Matrix.unitaryGroup (Fin N) ℂ))
    (vs : List (Fin N → ℂ)) (hv : L.map Subtype.val = vs.map Matrix.diagonal) :
    L.prod.1 = Matrix.diagonal (fun p : Fin N => (vs.map fun v => v p).prod) := by
  have hdiag : ∀ ws : List (Fin N → ℂ),
      (ws.map Matrix.diagonal).prod = Matrix.diagonal (fun p => (ws.map fun v => v p).prod) := by
    intro ws; induction ws with
    | nil => ext i j; simp [Matrix.one_apply, Matrix.diagonal_apply]
    | cons w ws ih => rw [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]; rfl
  rw [← val_list_prod_unitary, hv, hdiag]
private lemma list_prod_conj_unitary {N : ℕ} (W : Matrix.unitaryGroup (Fin N) ℂ)
    (L : List (Matrix.unitaryGroup (Fin N) ℂ)) :
    (L.map fun U => W * U * star W).prod = W * L.prod * star W := by
  induction L with
  | nil => simp
  | cons U Us ih => rw [List.map_cons, List.prod_cons, ih, List.prod_cons, unitary_conj_mul']

/-- For `3 ≤ N`, every `U ∈ U(N)` admits `N - 1` elementary quantum gates `(V_k, i_k)` and
`U' ∈ U(N - 1)` satisfying both `i_{N-1}(V_{N-1}) ⋯ i_1(V_1) U = down_N(U')` and
`U = down_N(U') i_{N-1}(V_{N-1}^⋆) ⋯ i_1(V_1^⋆)`. -/
theorem universal_dictionary_extended {N : ℕ} (hN : 3 ≤ N) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ (L : List (Matrix.unitaryGroup (Fin 2) ℂ × UnitaryEmbedding 2 N))
      (U' : Matrix.unitaryGroup (Fin (N - 1)) ℂ), L.length = N - 1 ∧
      (L.map fun p => p.2 p.1).prod * U = downEmbedding N (by omega) U' ∧
      U = downEmbedding N (by omega) U' * (L.map fun p => p.2 (star p.1)).prod := by
  classical
  obtain ⟨W, d, hU_diag⟩ := exists_unitary_diagonalization U
  let D : Matrix.unitaryGroup (Fin N) ℂ := ⟨Matrix.diagonal (fun p => (d p).1),
    Matrix.diagonal_mem_unitary.2 (Pi.mem_unitary_iff.2 fun p => (d p).2)⟩
  let zeroFin : Fin N := ⟨0, by omega⟩
  let K_of : Fin (N - 1) → UnitaryEmbedding 2 N := fun k =>
    twoLevelEmbedding N zeroFin ⟨k.val + 1, by omega⟩ (by simp [zeroFin, Fin.lt_def])
  let V_of : Fin (N - 1) → Matrix.unitaryGroup (Fin 2) ℂ := fun k =>
    if k.val = 0 then diagonalTwoUnitary (star (d zeroFin)) (star (d ⟨k.val + 1, by omega⟩))
    else diagonalTwoUnitary 1 (star (d ⟨k.val + 1, by omega⟩))
  let D_of : Fin (N - 1) → Matrix.unitaryGroup (Fin N) ℂ := fun k => K_of k (V_of k)
  let L : List (Matrix.unitaryGroup (Fin 2) ℂ × UnitaryEmbedding 2 N) :=
    (List.finRange (N - 1)).map fun k => (V_of k, (UnitaryEmbedding.conj W).comp (K_of k))
  let diagVec : Fin (N - 1) → Fin N → ℂ := fun k p =>
    if p = ⟨k.val + 1, by omega⟩ then (star (d p)).1
    else if p = zeroFin ∧ k.val = 0 then (star (d p)).1 else 1
  have hgate_diag : ∀ k : Fin (N - 1), (D_of k).1 = Matrix.diagonal (diagVec k) := fun k => by
    have hne : (⟨k.val + 1, by omega⟩ : Fin N) ≠ zeroFin :=
      Fin.ne_of_val_ne (Nat.succ_ne_zero k.val)
    dsimp only [D_of, K_of, V_of]; split_ifs with hk0 <;>
    · rw [twoLevelEmbedding_diagonal]; congr 1; ext p
      by_cases hp1 : p = ⟨k.val + 1, by omega⟩
      · rw [hp1]; simp [diagVec, hne]
      · by_cases hp0 : p = zeroFin
        · rw [hp0]; simp [diagVec, hne.symm, hk0]
        · simp [diagVec, hp1, hp0]
  have hprod_diagVec : ∀ p : Fin N,
      ((List.finRange (N - 1)).map fun k => diagVec k p).prod = (star (d p)).1 := fun p => by
    have hp_lt : p.val < N := p.isLt
    let k₀ : Fin (N - 1) := ⟨p.val - 1, by omega⟩
    rw [prod_list_single_mul k₀ _ _ _ (List.mem_finRange _) (List.nodup_finRange _)]
    · by_cases hp0 : p.val = 0
      · obtain rfl : p = zeroFin := Fin.ext hp0
        have hk0 : k₀.val = 0 := by simp [k₀, zeroFin]
        simp [diagVec, hk0]
      · have hp_eq : p = ⟨k₀.val + 1, by omega⟩ := by ext; dsimp [k₀]; omega
        simp [diagVec, hp_eq]
    · intro k hk
      have hk_lt : k.val < N - 1 := k.isLt
      have hne1 : p ≠ (⟨k.val + 1, by omega⟩ : Fin N) := fun h =>
        have hval : p.val = k.val + 1 := congrArg Fin.val h
        hk (Fin.ext (show k.val = p.val - 1 by omega))
      have hne0 : ¬(p = zeroFin ∧ k.val = 0) := fun ⟨hp0, hk0⟩ =>
        hk (Fin.ext (by simp [k₀, hk0, hp0, zeroFin]))
      simp [diagVec, hne1, hne0]
  have hD_prod : ((List.finRange (N - 1)).map D_of).prod = star D := by
    apply Subtype.ext
    rw [unitary_list_prod_diagonal _ ((List.finRange (N - 1)).map diagVec) (by
      rw [List.map_map, List.map_map]; exact List.map_congr_left fun k _ => hgate_diag k)]
    change Matrix.diagonal _ = (Matrix.diagonal (fun p => (d p).1))ᴴ
    rw [Matrix.diagonal_conjTranspose]; congr 1; ext p; rw [List.map_map]; exact hprod_diagVec p
  have hD_star_prod : ((List.finRange (N - 1)).map fun k => star (D_of k)).prod = D := by
    apply Subtype.ext
    rw [unitary_list_prod_diagonal _ ((List.finRange (N - 1)).map fun k p => star (diagVec k p)) (by
      rw [List.map_map, List.map_map]; refine List.map_congr_left fun k _ => ?_
      change (star (D_of k)).1 = _; rw [Unitary.coe_star, hgate_diag k]
      exact Matrix.diagonal_conjTranspose _)]
    change Matrix.diagonal _ = Matrix.diagonal (fun p => (d p).1); congr 1; ext p; rw [List.map_map]
    simpa [Function.comp_def, hprod_diagVec p] using
      (map_list_prod (starRingEnd ℂ) ((List.finRange (N - 1)).map fun k => diagVec k p)).symm
  have hL_eq : (L.map fun p => p.2 p.1).prod = W * star D * star W := by
    have hmap : L.map (fun p => p.2 p.1) =
        ((List.finRange (N - 1)).map D_of).map (fun X => W * X * star W) := by
      simp [L, D_of, Function.comp_def]
    rw [hmap, list_prod_conj_unitary, hD_prod]
  have hL_star_eq : (L.map fun p => p.2 (star p.1)).prod = W * D * star W := by
    have hmap : L.map (fun p => p.2 (star p.1)) =
        ((List.finRange (N - 1)).map fun k => star (D_of k)).map (fun X => W * X * star W) := by
      simp [L, D_of, Function.comp_def, mul_assoc]
    rw [hmap, list_prod_conj_unitary, hD_star_prod]
  refine ⟨L, 1, by simp [L], ?_, ?_⟩
  · rw [map_one, hL_eq, hU_diag, unitary_conj_mul', Unitary.star_mul_self, mul_one,
      Unitary.mul_star_self]
  · rw [map_one, one_mul, hL_star_eq, hU_diag]

/-- Every unitary matrix `U ∈ U(N)` for `2 ≤ N` can be expressed as a product of
`N * (N - 1) / 2` elementary quantum gates. -/
theorem universal_dictionary {N : ℕ} (hN : 2 ≤ N) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ L : List (Matrix.unitaryGroup (Fin 2) ℂ × UnitaryEmbedding 2 N),
      L.length = N * (N - 1) / 2 ∧ (L.map fun p => p.2 p.1).prod = U := by
  induction N, hN using Nat.le_induction with
  | base => exact ⟨[(U, UnitaryEmbedding.id 2)], rfl, by simp⟩
  | succ m hm ih =>
    obtain ⟨L₁, U', hL₁_len, _, hU⟩ := universal_dictionary_extended_step (by omega) U
    obtain ⟨L₂, hL₂_len, hU'⟩ := ih U'
    let L₂' := L₂.map fun p => (p.1, (downEmbedding (m + 1) (by omega)).comp p.2)
    refine ⟨L₁.reverse.map (fun p => (star p.1, p.2)) ++ L₂', ?_, ?_⟩
    · simp only [List.length_append, List.length_map, List.length_reverse, hL₁_len, L₂', hL₂_len]
      rw [show (m + 1) * (m + 1 - 1) / 2 = (2 * m + m * (m - 1)) / 2 by
        congr 1; cases m with | zero => omega | succ k => simp only [Nat.add_sub_cancel]; ring,
        Nat.mul_add_div zero_lt_two, Nat.add_sub_cancel]
    · rw [List.map_append, List.prod_append, hU,
        show (L₂'.map fun p => p.2 p.1).prod = downEmbedding (m + 1) (by omega) U' by
          rw [← hU']; exact prod_map_emb (downEmbedding (m + 1) (by omega)) L₂]
      simp [Function.comp_def]

/-- Every unitary matrix `U ∈ U(N)` for `3 ≤ N` can be expressed as a product of
`N * (N - 1) / 2` elementary quantum gates. -/
theorem general_universal_dictionary {N : ℕ} (hN : 3 ≤ N) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ L : List (Matrix.unitaryGroup (Fin 2) ℂ × UnitaryEmbedding 2 N),
      L.length = N * (N - 1) / 2 ∧ (L.map fun p => p.2 p.1).prod = U := by
  exact universal_dictionary (by omega) U

/-- `QG(N)` forms a universal dictionary for `U(N)` whenever `2 ≤ N`. -/
theorem isUniversalDictionary_elementaryQuantumGates {N : ℕ} (hN : 2 ≤ N) :
    IsUniversalDictionary (elementaryQuantumGates N) := by
  rw [isUniversalDictionary_iff]
  refine ⟨isQuantumDictionary_elementaryQuantumGates hN, eq_top_iff.2 fun U _ => ?_⟩
  obtain ⟨L, _, rfl⟩ := universal_dictionary hN U
  exact Subgroup.list_prod_mem _ fun g hg =>
    let ⟨p, _, hp⟩ := List.mem_map.1 hg
    Subgroup.subset_closure (mem_elementaryQuantumGates_iff.2 ⟨p.1, p.2, hp⟩)

/-! ### Quantum circuits -/

/-- A list of unitary matrices `gates = [U_ℓ, …, U_1]` forms a quantum circuit for `U ∈ U(N)` if
`gates = [] ↔ U = 1`, each gate is a non-identity elementary quantum gate, consecutive gates do
not cancel (`U_{i+1} U_i ≠ 1`), and `U_ℓ ⋯ U_1 = U`. -/
def IsQuantumCircuit {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (gates : List (Matrix.unitaryGroup (Fin N) ℂ)) : Prop :=
  (gates = [] ↔ U = 1) ∧ (∀ g ∈ gates, g ∈ elementaryQuantumGates N ∧ g ≠ 1) ∧
  List.IsChain (fun g₂ g₁ => g₂ * g₁ ≠ 1) gates ∧ gates.prod = U
@[simp] theorem isQuantumCircuit_iff {N : ℕ} (U : Matrix.unitaryGroup (Fin N) ℂ)
    (gates : List (Matrix.unitaryGroup (Fin N) ℂ)) : IsQuantumCircuit U gates ↔
      (gates = [] ↔ U = 1) ∧ (∀ g ∈ gates, g ∈ elementaryQuantumGates N ∧ g ≠ 1) ∧
      List.IsChain (fun g₂ g₁ => g₂ * g₁ ≠ 1) gates ∧ gates.prod = U := by exact Iff.rfl

/-- The empty gate list is a quantum circuit for the identity matrix `1 ∈ U(N)`. -/
theorem isQuantumCircuit_nil (N : ℕ) : IsQuantumCircuit (1 : Matrix.unitaryGroup (Fin N) ℂ) [] := by
  rw [isQuantumCircuit_iff]; exact ⟨by simp, by simp, List.IsChain.nil, List.prod_nil⟩

private lemma isChain_tail {α : Type*} {R : α → α → Prop} {a : α} {l : List α}
    (h : List.IsChain R (a :: l)) : List.IsChain R l := by
  cases h with | singleton => exact .nil | cons_cons _ htl => exact htl

private lemma reduce_to_quantum_circuit {N : ℕ}
    (gates : List (Matrix.unitaryGroup (Fin N) ℂ))
    (hgates : ∀ g ∈ gates, g ∈ elementaryQuantumGates N) :
    ∃ gates' : List (Matrix.unitaryGroup (Fin N) ℂ),
      IsQuantumCircuit gates.prod gates' ∧ gates'.length ≤ gates.length := by
  classical
  by_cases hprod : gates.prod = 1
  · exact ⟨[], ⟨iff_of_true rfl hprod, by simp, List.IsChain.nil, hprod.symm⟩, Nat.zero_le _⟩
  · cases gates with
    | nil => exact absurd List.prod_nil hprod
    | cons g gs =>
      obtain ⟨gs', hcirc, hlen⟩ :=
        reduce_to_quantum_circuit gs (fun x hx => hgates x (List.mem_cons_of_mem _ hx))
      by_cases hg1 : g = 1
      · subst hg1; rw [show (1 :: gs).prod = gs.prod by simp]
        exact ⟨gs', hcirc, hlen.trans (Nat.le_succ _)⟩
      · rcases hcirc with ⟨h_nil, h_mem, h_chain, h_prod⟩
        have hg_ok : g ∈ elementaryQuantumGates N ∧ g ≠ 1 :=
          ⟨hgates g (List.mem_cons_self ..), hg1⟩
        cases gs' with
        | nil =>
          refine ⟨[g], ⟨iff_of_false (List.cons_ne_nil _ _) hprod, by simpa using hg_ok,
            List.IsChain.singleton g, by simp [h_nil.1 rfl]⟩, by simp⟩
        | cons h hs =>
          by_cases hgh : g * h = 1
          · have h_eq_hs : (g :: gs).prod = hs.prod := by
              rw [List.prod_cons, ← h_prod, List.prod_cons, ← mul_assoc, hgh, one_mul]
            refine ⟨hs, ⟨⟨fun hhs => absurd (h_eq_hs.trans (hhs ▸ List.prod_nil)) hprod,
              fun h1 => absurd h1 hprod⟩, fun x hx => h_mem x (List.mem_cons_of_mem _ hx),
              isChain_tail h_chain, h_eq_hs.symm⟩,
              (Nat.le_succ _).trans (hlen.trans (Nat.le_succ _))⟩
          · refine ⟨g :: h :: hs, ⟨iff_of_false (List.cons_ne_nil _ _) hprod,
              fun x hx => (List.mem_cons.1 hx).elim (fun h => h ▸ hg_ok) (h_mem x),
              List.IsChain.cons_cons hgh h_chain, by simp [h_prod]⟩, Nat.succ_le_succ hlen⟩
termination_by gates.length

/-- Every finite list of elementary quantum gates in `U(N)` reduces to a quantum circuit with the
same product and no greater length. -/
theorem exists_isQuantumCircuit_of_subset_elementaryQuantumGates {N : ℕ}
    (gates : List (Matrix.unitaryGroup (Fin N) ℂ))
    (hgates : ∀ g ∈ gates, g ∈ elementaryQuantumGates N) :
    ∃ gates' : List (Matrix.unitaryGroup (Fin N) ℂ),
      IsQuantumCircuit gates.prod gates' ∧ gates'.length ≤ gates.length := by
  exact reduce_to_quantum_circuit gates hgates

/-- Every unitary matrix `U ∈ U(N)` (`2 ≤ N`) admits a quantum circuit of length at most
`N * (N - 1) / 2`. -/
theorem exists_isQuantumCircuit {N : ℕ} (hN : 2 ≤ N) (U : Matrix.unitaryGroup (Fin N) ℂ) :
    ∃ gates : List (Matrix.unitaryGroup (Fin N) ℂ),
      IsQuantumCircuit U gates ∧ gates.length ≤ N * (N - 1) / 2 := by
  obtain ⟨L, hL_len, rfl⟩ := universal_dictionary hN U
  obtain ⟨gates, hcirc, hlen⟩ :=
    exists_isQuantumCircuit_of_subset_elementaryQuantumGates (L.map fun p => p.2 p.1) fun g hg =>
      let ⟨p, _, hp⟩ := List.mem_map.1 hg; mem_elementaryQuantumGates_iff.2 ⟨p.1, p.2, hp⟩
  exact ⟨gates, hcirc, hlen.trans (by simp [hL_len])⟩

/-- The `2 × 2` Pauli-X swap matrix in `U(2)`. -/
def pauliXUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.of fun i j : Fin 2 => if i = j then (0 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_eq_conjTranspose]
    fin_cases i <;> fin_cases j <;> simp⟩
@[simp] theorem pauliXUnitary_apply (i j : Fin 2) :
    pauliXUnitary.1 i j = if i = j then 0 else 1 := by rfl

/-- First concrete elementary gate in `U(3)`, swapping basis coordinates `0` and `1`. -/
noncomputable def circuitGateOneThree : Matrix.unitaryGroup (Fin 3) ℂ :=
  twoLevelEmbeddingThreeZeroOne pauliXUnitary
theorem circuitGateOneThree_def :
    circuitGateOneThree = twoLevelEmbeddingThreeZeroOne pauliXUnitary := by rfl

/-- Second concrete elementary gate in `U(3)`, swapping basis coordinates `1` and `2`. -/
noncomputable def circuitGateTwoThree : Matrix.unitaryGroup (Fin 3) ℂ :=
  twoLevelEmbedding 3 ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.2 Nat.one_lt_two) pauliXUnitary
theorem circuitGateTwoThree_def : circuitGateTwoThree =
    twoLevelEmbedding 3 ⟨1, by omega⟩ ⟨2, by omega⟩ (Fin.mk_lt_mk.2 Nat.one_lt_two)
      pauliXUnitary := by rfl

/-- Concrete witness of a quantum circuit of length `2` in `U(3)`. -/
theorem isQuantumCircuit_length_two_witness :
    IsQuantumCircuit (circuitGateTwoThree * circuitGateOneThree)
      [circuitGateTwoThree, circuitGateOneThree] ∧
    [circuitGateTwoThree, circuitGateOneThree].length = 2 := by
  let i₀ : Fin 3 := ⟨0, by omega⟩; let i₁ : Fin 3 := ⟨1, by omega⟩
  let i₂ : Fin 3 := ⟨2, by omega⟩
  have hne_of : ∀ {i j : Fin 3} (hij : i < j),
      twoLevelEmbedding 3 i j hij pauliXUnitary ≠ 1 := fun {i j} hij h => by
    have hii := congrFun (congrFun (congrArg Subtype.val h) i) i
    rw [twoLevelEmbedding_apply_fst_fst] at hii; simp at hii
  have hg1_ne : circuitGateOneThree ≠ 1 := by
    rw [circuitGateOneThree, twoLevelEmbeddingThreeZeroOne_def]
    exact hne_of (Fin.mk_lt_mk.2 Nat.zero_lt_one)
  have hg2_ne : circuitGateTwoThree ≠ 1 := hne_of (Fin.mk_lt_mk.2 Nat.one_lt_two)
  have hgate2 : ∀ q : Fin 3, circuitGateTwoThree.1 i₀ q = if i₀ = q then 1 else 0 := fun q =>
    twoLevelEmbedding_apply_of_ne (i := i₁) (j := i₂) (Fin.mk_lt_mk.2 Nat.one_lt_two)
      pauliXUnitary (p := i₀) (q := q) (Or.inl ⟨by simp [i₀, i₁], by simp [i₀, i₂]⟩)
  have hprod_ne : circuitGateTwoThree * circuitGateOneThree ≠ 1 := fun h => by
    have h01 := congrFun (congrFun (congrArg Subtype.val h) i₀) i₁
    rw [Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_eq_single_of_mem i₀ (Finset.mem_univ _)]
      at h01
    · rw [hgate2 i₀, circuitGateOneThree, twoLevelEmbeddingThreeZeroOne_def,
        twoLevelEmbedding_apply_fst_snd] at h01; simp [i₀, i₁] at h01
    · intro k _ hk; rw [hgate2 k]; simp [hk.symm]
  refine ⟨(isQuantumCircuit_iff _ _).2 ⟨iff_of_false (List.cons_ne_nil _ _) hprod_ne,
    fun x hx => ?_, List.IsChain.cons_cons hprod_ne (List.IsChain.singleton _), by simp⟩, rfl⟩
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨mem_elementaryQuantumGates_iff.2 ⟨pauliXUnitary, twoLevelEmbedding 3 ⟨1, _⟩ ⟨2, _⟩ _,
      rfl⟩, hg2_ne⟩
  · obtain rfl := List.mem_singleton.1 hx
    exact ⟨mem_elementaryQuantumGates_iff.2 ⟨pauliXUnitary, twoLevelEmbeddingThreeZeroOne, rfl⟩,
      hg1_ne⟩

end Papers.arxiv_2503_13388
