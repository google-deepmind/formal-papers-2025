module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Türkü Özlüm Çelik, Pierre A. Haas,
   Georgy Scholten, Kexin Wang, Giulio Zucal, "Strata of Ecological Coexistence via
   Grassmannians", arXiv:2509.00165, https://arxiv.org/abs/2509.00165. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00165.MaskGP3

import Mathlib.Data.Nat.Bitwise

/-!
# Section 5 Sign-Completion Counts for Dimension 4 (`L845`)

This module formalizes the combinatorial completion-count engine and theorems for Section 5
(`main_update.tex` L845) in dimension `n = 4`:
1. Exact valid sign completion counts (`64` each) for both unboxed symmetric `n = 4` networks
   (`fig2Unboxed1`, `fig2Unboxed2`).
2. `IsDetPosChirotopeCompletion` (chirotope completions with `det(B) > 0`, disabling feasibility
   and higher stability checks) and `MaskEnumTree` / `CubeCert` kernel verifiers.
-/

public section

namespace Papers.arxiv_2509_00165

/-! ### 1. Chirotope Completions (`det(B) > 0`) and Fast `n = 4` Checkers -/

/-- A complete sign assignment `χ : PluckerBasis n → ℤˣ` is a `det(B) > 0`-oriented chirotope
completion of `σ` if it extends `partialSignAssignment σ`, satisfies `χ([n+1..2n]) = 1`
(`det(B) > 0`, stability condition `i = 0`), and satisfies all 3-term Grassmann–Plücker relations
(with feasibility and higher stability checks disabled). -/
@[expose] def IsDetPosChirotopeCompletion {n : ℕ} (σ : EcologySignPattern n)
    (χ : PluckerBasis n → ℤˣ) : Prop :=
  (∀ S s, partialSignAssignment σ S = some s → χ S = s) ∧
  χ (rightBasis n) = 1 ∧
  SatisfiesGrassmannPlucker3 χ

/-- Every valid sign completion of `σ` is in particular a `det(B) > 0`-oriented chirotope
completion (since the `i = 0` stability condition forces `χ(rightBasis n) = 1`). -/
theorem isDetPosChirotopeCompletion_of_isValidSignCompletion {n : ℕ} (hn : 0 < n)
    {σ : EcologySignPattern n} {χ : PluckerBasis n → ℤˣ} (hχ : IsValidSignCompletion σ χ) :
    IsDetPosChirotopeCompletion σ χ := by
  refine ⟨hχ.1, ?_, hχ.2.2.2⟩
  obtain ⟨I, hI_mem, hI_eq⟩ := hχ.2.2.1 ⟨0, hn⟩
  have hI_empty : I = ∅ := Finset.card_eq_zero.mp (Finset.mem_powersetCard.mp hI_mem).2
  subst hI_empty
  have hsh0 : shuffleSign (∅ : Finset (Fin n)) = 1 := rfl
  have hsh : Equiv.Perm.sign (shufflePerm (∅ : Finset (Fin n))) = 1 := by
    rw [← shuffleSign_eq_sign_shufflePerm, hsh0]
  have hcompl : (∅ : Finset (Fin n))ᶜ = Finset.univ := Finset.compl_empty
  have hmixed : mixedBasis (∅ : Finset (Fin n)) = rightBasis n := by
    ext x; simp [mixedBasis_val, rightBasis_val]
  have hleft : χ (leftBasis n) = ∏ i : Fin n, σ.a i :=
    hχ.1 (leftBasis n) _ (partialSignAssignment_leftBasis σ)
  have hsq : ∀ u : ℤˣ, u * u = 1 := fun u ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  rw [hsh, hcompl, hmixed, hleft, one_mul, mul_right_comm, hsq, one_mul] at hI_eq
  exact hI_eq

/-- Compact `Bool`-encoded 3-term Grassmann–Plücker triple
`(b₁, b₂, s₁₂, b₃, b₄, s₃₄, b₅, b₆, s₅₆)` on bitmasks. -/
abbrev GP3MaskTuple := ℕ × ℕ × Bool × ℕ × ℕ × Bool × ℕ × ℕ × Bool

/-- Precomputed `28 × 15 = 420` canonical 3-term GP triples for `n = 4`. -/
@[expose] def gp3Chunks4 : List (List GP3MaskTuple) := [
  [(228,216,true,240,204,true,212,232,false), (226,216,true,240,202,true,210,232,false),
   (226,212,true,240,198,true,210,228,false), (226,204,true,232,198,true,202,228,false),
   (210,204,true,216,198,true,202,212,false), (225,216,true,240,201,true,209,232,false),
   (225,212,true,240,197,true,209,228,false), (225,204,true,232,197,true,201,228,false),
   (209,204,true,216,197,true,201,212,false), (225,210,true,240,195,true,209,226,false),
   (225,202,true,232,195,true,201,226,false), (209,202,true,216,195,true,201,210,false),
   (225,198,true,228,195,true,197,226,false), (209,198,true,212,195,true,197,210,false),
   (201,198,true,204,195,true,197,202,false)],
  [(228,184,false,240,172,false,180,232,true), (226,184,false,240,170,false,178,232,true),
   (226,180,false,240,166,false,178,228,true), (226,172,false,232,166,false,170,228,true),
   (178,172,true,184,166,true,170,180,false), (225,184,false,240,169,false,177,232,true),
   (225,180,false,240,165,false,177,228,true), (225,172,false,232,165,false,169,228,true),
   (177,172,true,184,165,true,169,180,false), (225,178,false,240,163,false,177,226,true),
   (225,170,false,232,163,false,169,226,true), (177,170,true,184,163,true,169,178,false),
   (225,166,false,228,163,false,165,226,true), (177,166,true,180,163,true,165,178,false),
   (169,166,true,172,163,true,165,170,false)],
  [(228,120,true,240,108,true,116,232,false), (226,120,true,240,106,true,114,232,false),
   (226,116,true,240,102,true,114,228,false), (226,108,true,232,102,true,106,228,false),
   (114,108,true,120,102,true,106,116,false), (225,120,true,240,105,true,113,232,false),
   (225,116,true,240,101,true,113,228,false), (225,108,true,232,101,true,105,228,false),
   (113,108,true,120,101,true,105,116,false), (225,114,true,240,99,true,113,226,false),
   (225,106,true,232,99,true,105,226,false), (113,106,true,120,99,true,105,114,false),
   (225,102,true,228,99,true,101,226,false), (113,102,true,116,99,true,101,114,false),
   (105,102,true,108,99,true,101,106,false)],
  [(212,184,true,240,156,true,180,216,false), (210,184,true,240,154,true,178,216,false),
   (210,180,true,240,150,true,178,212,false), (210,156,false,216,150,false,154,212,true),
   (178,156,false,184,150,false,154,180,true), (209,184,true,240,153,true,177,216,false),
   (209,180,true,240,149,true,177,212,false), (209,156,false,216,149,false,153,212,true),
   (177,156,false,184,149,false,153,180,true), (209,178,true,240,147,true,177,210,false),
   (209,154,false,216,147,false,153,210,true), (177,154,false,184,147,false,153,178,true),
   (209,150,false,212,147,false,149,210,true), (177,150,false,180,147,false,149,178,true),
   (153,150,true,156,147,true,149,154,false)],
  [(212,120,false,240,92,false,116,216,true), (210,120,false,240,90,false,114,216,true),
   (210,116,false,240,86,false,114,212,true), (210,92,true,216,86,true,90,212,false),
   (114,92,false,120,86,false,90,116,true), (209,120,false,240,89,false,113,216,true),
   (209,116,false,240,85,false,113,212,true), (209,92,true,216,85,true,89,212,false),
   (113,92,false,120,85,false,89,116,true), (209,114,false,240,83,false,113,210,true),
   (209,90,true,216,83,true,89,210,false), (113,90,false,120,83,false,89,114,true),
   (209,86,true,212,83,true,85,210,false), (113,86,false,116,83,false,85,114,true),
   (89,86,true,92,83,true,85,90,false)],
  [(180,120,true,240,60,true,116,184,false), (178,120,true,240,58,true,114,184,false),
   (178,116,true,240,54,true,114,180,false), (178,60,true,184,54,true,58,180,false),
   (114,60,true,120,54,true,58,116,false), (177,120,true,240,57,true,113,184,false),
   (177,116,true,240,53,true,113,180,false), (177,60,true,184,53,true,57,180,false),
   (113,60,true,120,53,true,57,116,false), (177,114,true,240,51,true,113,178,false),
   (177,58,true,184,51,true,57,178,false), (113,58,true,120,51,true,57,114,false),
   (177,54,true,180,51,true,53,178,false), (113,54,true,116,51,true,53,114,false),
   (57,54,true,60,51,true,53,58,false)],
  [(204,184,false,232,156,false,172,216,true), (202,184,false,232,154,false,170,216,true),
   (202,172,true,232,142,true,170,204,false), (202,156,true,216,142,true,154,204,false),
   (170,156,true,184,142,true,154,172,false), (201,184,false,232,153,false,169,216,true),
   (201,172,true,232,141,true,169,204,false), (201,156,true,216,141,true,153,204,false),
   (169,156,true,184,141,true,153,172,false), (201,170,true,232,139,true,169,202,false),
   (201,154,true,216,139,true,153,202,false), (169,154,true,184,139,true,153,170,false),
   (201,142,false,204,139,false,141,202,true), (169,142,false,172,139,false,141,170,true),
   (153,142,false,156,139,false,141,154,true)],
  [(204,120,true,232,92,true,108,216,false), (202,120,true,232,90,true,106,216,false),
   (202,108,false,232,78,false,106,204,true), (202,92,false,216,78,false,90,204,true),
   (106,92,true,120,78,true,90,108,false), (201,120,true,232,89,true,105,216,false),
   (201,108,false,232,77,false,105,204,true), (201,92,false,216,77,false,89,204,true),
   (105,92,true,120,77,true,89,108,false), (201,106,false,232,75,false,105,202,true),
   (201,90,false,216,75,false,89,202,true), (105,90,true,120,75,true,89,106,false),
   (201,78,true,204,75,true,77,202,false), (105,78,false,108,75,false,77,106,true),
   (89,78,false,92,75,false,77,90,true)],
  [(172,120,false,232,60,false,108,184,true), (170,120,false,232,58,false,106,184,true),
   (170,108,true,232,46,true,106,172,false), (170,60,false,184,46,false,58,172,true),
   (106,60,false,120,46,false,58,108,true), (169,120,false,232,57,false,105,184,true),
   (169,108,true,232,45,true,105,172,false), (169,60,false,184,45,false,57,172,true),
   (105,60,false,120,45,false,57,108,true), (169,106,true,232,43,true,105,170,false),
   (169,58,false,184,43,false,57,170,true), (105,58,false,120,43,false,57,106,true),
   (169,46,true,172,43,true,45,170,false), (105,46,true,108,43,true,45,106,false),
   (57,46,false,60,43,false,45,58,true)],
  [(156,120,true,216,60,true,92,184,false), (154,120,true,216,58,true,90,184,false),
   (154,92,true,216,30,true,90,156,false), (154,60,true,184,30,true,58,156,false),
   (90,60,true,120,30,true,58,92,false), (153,120,true,216,57,true,89,184,false),
   (153,92,true,216,29,true,89,156,false), (153,60,true,184,29,true,57,156,false),
   (89,60,true,120,29,true,57,92,false), (153,90,true,216,27,true,89,154,false),
   (153,58,true,184,27,true,57,154,false), (89,58,true,120,27,true,57,90,false),
   (153,30,true,156,27,true,29,154,false), (89,30,true,92,27,true,29,90,false),
   (57,30,true,60,27,true,29,58,false)],
  [(204,180,true,228,156,true,172,212,false), (198,180,false,228,150,false,166,212,true),
   (198,172,false,228,142,false,166,204,true), (198,156,false,212,142,false,150,204,true),
   (166,156,false,180,142,false,150,172,true), (197,180,false,228,149,false,165,212,true),
   (197,172,false,228,141,false,165,204,true), (197,156,false,212,141,false,149,204,true),
   (165,156,false,180,141,false,149,172,true), (197,166,true,228,135,true,165,198,false),
   (197,150,true,212,135,true,149,198,false), (165,150,true,180,135,true,149,166,false),
   (197,142,true,204,135,true,141,198,false), (165,142,true,172,135,true,141,166,false),
   (149,142,true,156,135,true,141,150,false)],
  [(204,116,false,228,92,false,108,212,true), (198,116,true,228,86,true,102,212,false),
   (198,108,true,228,78,true,102,204,false), (198,92,true,212,78,true,86,204,false),
   (102,92,false,116,78,false,86,108,true), (197,116,true,228,85,true,101,212,false),
   (197,108,true,228,77,true,101,204,false), (197,92,true,212,77,true,85,204,false),
   (101,92,false,116,77,false,85,108,true), (197,102,false,228,71,false,101,198,true),
   (197,86,false,212,71,false,85,198,true), (101,86,true,116,71,true,85,102,false),
   (197,78,false,204,71,false,77,198,true), (101,78,true,108,71,true,77,102,false),
   (85,78,true,92,71,true,77,86,false)],
  [(172,116,true,228,60,true,108,180,false), (166,116,false,228,54,false,102,180,true),
   (166,108,false,228,46,false,102,172,true), (166,60,true,180,46,true,54,172,false),
   (102,60,true,116,46,true,54,108,false), (165,116,false,228,53,false,101,180,true),
   (165,108,false,228,45,false,101,172,true), (165,60,true,180,45,true,53,172,false),
   (101,60,true,116,45,true,53,108,false), (165,102,true,228,39,true,101,166,false),
   (165,54,false,180,39,false,53,166,true), (101,54,false,116,39,false,53,102,true),
   (165,46,false,172,39,false,45,166,true), (101,46,false,108,39,false,45,102,true),
   (53,46,true,60,39,true,45,54,false)],
  [(156,116,false,212,60,false,92,180,true), (150,116,true,212,54,true,86,180,false),
   (150,92,false,212,30,false,86,156,true), (150,60,false,180,30,false,54,156,true),
   (86,60,false,116,30,false,54,92,true), (149,116,true,212,53,true,85,180,false),
   (149,92,false,212,29,false,85,156,true), (149,60,false,180,29,false,53,156,true),
   (85,60,false,116,29,false,53,92,true), (149,86,true,212,23,true,85,150,false),
   (149,54,true,180,23,true,53,150,false), (85,54,true,116,23,true,53,86,false),
   (149,30,false,156,23,false,29,150,true), (85,30,false,92,23,false,29,86,true),
   (53,30,false,60,23,false,29,54,true)],
  [(156,108,true,204,60,true,92,172,false), (142,108,true,204,46,true,78,172,false),
   (142,92,true,204,30,true,78,156,false), (142,60,true,172,30,true,46,156,false),
   (78,60,true,108,30,true,46,92,false), (141,108,true,204,45,true,77,172,false),
   (141,92,true,204,29,true,77,156,false), (141,60,true,172,29,true,45,156,false),
   (77,60,true,108,29,true,45,92,false), (141,78,true,204,15,true,77,142,false),
   (141,46,true,172,15,true,45,142,false), (77,46,true,108,15,true,45,78,false),
   (141,30,true,156,15,true,29,142,false), (77,30,true,92,15,true,29,78,false),
   (45,30,true,60,15,true,29,46,false)],
  [(202,178,true,226,154,true,170,210,false), (198,178,true,226,150,true,166,210,false),
   (198,170,true,226,142,true,166,202,false), (198,154,true,210,142,true,150,202,false),
   (166,154,true,178,142,true,150,170,false), (195,178,false,226,147,false,163,210,true),
   (195,170,false,226,139,false,163,202,true), (195,154,false,210,139,false,147,202,true),
   (163,154,false,178,139,false,147,170,true), (195,166,false,226,135,false,163,198,true),
   (195,150,false,210,135,false,147,198,true), (163,150,false,178,135,false,147,166,true),
   (195,142,false,202,135,false,139,198,true), (163,142,false,170,135,false,139,166,true),
   (147,142,false,154,135,false,139,150,true)],
  [(202,114,false,226,90,false,106,210,true), (198,114,false,226,86,false,102,210,true),
   (198,106,false,226,78,false,102,202,true), (198,90,false,210,78,false,86,202,true),
   (102,90,true,114,78,true,86,106,false), (195,114,true,226,83,true,99,210,false),
   (195,106,true,226,75,true,99,202,false), (195,90,true,210,75,true,83,202,false),
   (99,90,false,114,75,false,83,106,true), (195,102,true,226,71,true,99,198,false),
   (195,86,true,210,71,true,83,198,false), (99,86,false,114,71,false,83,102,true),
   (195,78,true,202,71,true,75,198,false), (99,78,false,106,71,false,75,102,true),
   (83,78,false,90,71,false,75,86,true)],
  [(170,114,true,226,58,true,106,178,false), (166,114,true,226,54,true,102,178,false),
   (166,106,true,226,46,true,102,170,false), (166,58,false,178,46,false,54,170,true),
   (102,58,false,114,46,false,54,106,true), (163,114,false,226,51,false,99,178,true),
   (163,106,false,226,43,false,99,170,true), (163,58,true,178,43,true,51,170,false),
   (99,58,true,114,43,true,51,106,false), (163,102,false,226,39,false,99,166,true),
   (163,54,true,178,39,true,51,166,false), (99,54,true,114,39,true,51,102,false),
   (163,46,true,170,39,true,43,166,false), (99,46,true,106,39,true,43,102,false),
   (51,46,false,58,39,false,43,54,true)],
  [(154,114,false,210,58,false,90,178,true), (150,114,false,210,54,false,86,178,true),
   (150,90,true,210,30,true,86,154,false), (150,58,true,178,30,true,54,154,false),
   (86,58,true,114,30,true,54,90,false), (147,114,true,210,51,true,83,178,false),
   (147,90,false,210,27,false,83,154,true), (147,58,false,178,27,false,51,154,true),
   (83,58,false,114,27,false,51,90,true), (147,86,false,210,23,false,83,150,true),
   (147,54,false,178,23,false,51,150,true), (83,54,false,114,23,false,51,86,true),
   (147,30,true,154,23,true,27,150,false), (83,30,true,90,23,true,27,86,false),
   (51,30,true,58,23,true,27,54,false)],
  [(154,106,true,202,58,true,90,170,false), (142,106,false,202,46,false,78,170,true),
   (142,90,false,202,30,false,78,154,true), (142,58,false,170,30,false,46,154,true),
   (78,58,false,106,30,false,46,90,true), (139,106,true,202,43,true,75,170,false),
   (139,90,true,202,27,true,75,154,false), (139,58,true,170,27,true,43,154,false),
   (75,58,true,106,27,true,43,90,false), (139,78,false,202,15,false,75,142,true),
   (139,46,false,170,15,false,43,142,true), (75,46,false,106,15,false,43,78,true),
   (139,30,false,154,15,false,27,142,true), (75,30,false,90,15,false,27,78,true),
   (43,30,false,58,15,false,27,46,true)],
  [(150,102,true,198,54,true,86,166,false), (142,102,true,198,46,true,78,166,false),
   (142,86,true,198,30,true,78,150,false), (142,54,true,166,30,true,46,150,false),
   (78,54,true,102,30,true,46,86,false), (135,102,true,198,39,true,71,166,false),
   (135,86,true,198,23,true,71,150,false), (135,54,true,166,23,true,39,150,false),
   (71,54,true,102,23,true,39,86,false), (135,78,true,198,15,true,71,142,false),
   (135,46,true,166,15,true,39,142,false), (71,46,true,102,15,true,39,78,false),
   (135,30,true,150,15,true,23,142,false), (71,30,true,86,15,true,23,78,false),
   (39,30,true,54,15,true,23,46,false)],
  [(201,177,true,225,153,true,169,209,false), (197,177,true,225,149,true,165,209,false),
   (197,169,true,225,141,true,165,201,false), (197,153,true,209,141,true,149,201,false),
   (165,153,true,177,141,true,149,169,false), (195,177,true,225,147,true,163,209,false),
   (195,169,true,225,139,true,163,201,false), (195,153,true,209,139,true,147,201,false),
   (163,153,true,177,139,true,147,169,false), (195,165,true,225,135,true,163,197,false),
   (195,149,true,209,135,true,147,197,false), (163,149,true,177,135,true,147,165,false),
   (195,141,true,201,135,true,139,197,false), (163,141,true,169,135,true,139,165,false),
   (147,141,true,153,135,true,139,149,false)],
  [(201,113,false,225,89,false,105,209,true), (197,113,false,225,85,false,101,209,true),
   (197,105,false,225,77,false,101,201,true), (197,89,false,209,77,false,85,201,true),
   (101,89,true,113,77,true,85,105,false), (195,113,false,225,83,false,99,209,true),
   (195,105,false,225,75,false,99,201,true), (195,89,false,209,75,false,83,201,true),
   (99,89,true,113,75,true,83,105,false), (195,101,false,225,71,false,99,197,true),
   (195,85,false,209,71,false,83,197,true), (99,85,true,113,71,true,83,101,false),
   (195,77,false,201,71,false,75,197,true), (99,77,true,105,71,true,75,101,false),
   (83,77,true,89,71,true,75,85,false)],
  [(169,113,true,225,57,true,105,177,false), (165,113,true,225,53,true,101,177,false),
   (165,105,true,225,45,true,101,169,false), (165,57,false,177,45,false,53,169,true),
   (101,57,false,113,45,false,53,105,true), (163,113,true,225,51,true,99,177,false),
   (163,105,true,225,43,true,99,169,false), (163,57,false,177,43,false,51,169,true),
   (99,57,false,113,43,false,51,105,true), (163,101,true,225,39,true,99,165,false),
   (163,53,false,177,39,false,51,165,true), (99,53,false,113,39,false,51,101,true),
   (163,45,false,169,39,false,43,165,true), (99,45,false,105,39,false,43,101,true),
   (51,45,true,57,39,true,43,53,false)],
  [(153,113,false,209,57,false,89,177,true), (149,113,false,209,53,false,85,177,true),
   (149,89,true,209,29,true,85,153,false), (149,57,true,177,29,true,53,153,false),
   (85,57,true,113,29,true,53,89,false), (147,113,false,209,51,false,83,177,true),
   (147,89,true,209,27,true,83,153,false), (147,57,true,177,27,true,51,153,false),
   (83,57,true,113,27,true,51,89,false), (147,85,true,209,23,true,83,149,false),
   (147,53,true,177,23,true,51,149,false), (83,53,true,113,23,true,51,85,false),
   (147,29,false,153,23,false,27,149,true), (83,29,false,89,23,false,27,85,true),
   (51,29,false,57,23,false,27,53,true)],
  [(153,105,true,201,57,true,89,169,false), (141,105,false,201,45,false,77,169,true),
   (141,89,false,201,29,false,77,153,true), (141,57,false,169,29,false,45,153,true),
   (77,57,false,105,29,false,45,89,true), (139,105,false,201,43,false,75,169,true),
   (139,89,false,201,27,false,75,153,true), (139,57,false,169,27,false,43,153,true),
   (75,57,false,105,27,false,43,89,true), (139,77,true,201,15,true,75,141,false),
   (139,45,true,169,15,true,43,141,false), (75,45,true,105,15,true,43,77,false),
   (139,29,true,153,15,true,27,141,false), (75,29,true,89,15,true,27,77,false),
   (43,29,true,57,15,true,27,45,false)],
  [(149,101,true,197,53,true,85,165,false), (141,101,true,197,45,true,77,165,false),
   (141,85,true,197,29,true,77,149,false), (141,53,true,165,29,true,45,149,false),
   (77,53,true,101,29,true,45,85,false), (135,101,false,197,39,false,71,165,true),
   (135,85,false,197,23,false,71,149,true), (135,53,false,165,23,false,39,149,true),
   (71,53,false,101,23,false,39,85,true), (135,77,false,197,15,false,71,141,true),
   (135,45,false,165,15,false,39,141,true), (71,45,false,101,15,false,39,77,true),
   (135,29,false,149,15,false,23,141,true), (71,29,false,85,15,false,23,77,true),
   (39,29,false,53,15,false,23,45,true)],
  [(147,99,true,195,51,true,83,163,false), (139,99,true,195,43,true,75,163,false),
   (139,83,true,195,27,true,75,147,false), (139,51,true,163,27,true,43,147,false),
   (75,51,true,99,27,true,43,83,false), (135,99,true,195,39,true,71,163,false),
   (135,83,true,195,23,true,71,147,false), (135,51,true,163,23,true,39,147,false),
   (71,51,true,99,23,true,39,83,false), (135,75,true,195,15,true,71,139,false),
   (135,43,true,163,15,true,39,139,false), (71,43,true,99,15,true,39,75,false),
   (135,27,true,147,15,true,23,139,false), (71,27,true,83,15,true,23,75,false),
   (39,27,true,51,15,true,23,43,false)]
]

/-- Pure `Bool` constructor of a canonical GP3 mask tuple from `(a, b, c, d, g)`. -/
@[expose] def gp3TripleBoolGen (a b c d : ℕ) (g : List ℕ) : Option GP3MaskTuple :=
  let l1 := a :: d :: g; let l2 := b :: c :: g
  let l3 := c :: d :: g; let l4 := a :: b :: g
  let l5 := a :: c :: g; let l6 := b :: d :: g
  if l1.Nodup && l2.Nodup && l3.Nodup && l4.Nodup && l5.Nodup && l6.Nodup then
    let s12 := (listInvCount l1 + listInvCount l2) % 2 == 0
    let s34 := (listInvCount l3 + listInvCount l4) % 2 == 0
    let s56 := (listInvCount l5 + listInvCount l6 + 1) % 2 == 0
    some (listMask l1, listMask l2, s12, listMask l3, listMask l4, s34,
      listMask l5, listMask l6, s56)
  else none

/-- Raw generated `28 × 15` canonical GP3 triples for `n = 4`. -/
@[expose] def gp3RawChunks4 : List (List GP3MaskTuple) :=
  (List.sublistsLen 2 (List.range 8)).map fun g ↦
    (List.sublistsLen 4 ((List.range 8).filter (· ∉ g))).filterMap fun q ↦
      match q with
      | [a, b, c, d] => gp3TripleBoolGen a b c d g
      | _ => none

theorem gp3Chunks4_eq_raw : gp3Chunks4 = gp3RawChunks4 := by rfl

/-- Fast `Bool`-only check of a precomputed GP3 triple against `posMask`. -/
@[expose, inline] def gp3TripleOKFast (m : ℕ) (t : GP3MaskTuple) : Bool :=
  let (b1, b2, s1, b3, b4, s2, b5, b6, s3) := t
  let v1 := (m.testBit b1 == m.testBit b2) == s1
  let v2 := (m.testBit b3 == m.testBit b4) == s2
  let v3 := (m.testBit b5 == m.testBit b6) == s3
  !(v1 == v2 && v1 == v3)

/-- Fast `n = 4` canonical GP3 checker using precomputed `gp3Chunks4`. -/
@[expose] def checkGP3Fast4 (posMask : ℕ) : Bool :=
  gp3Chunks4.all fun ch ↦ ch.all (gp3TripleOKFast posMask)

private lemma neg_one_pow_add_eq_if (i j : ℕ) (b₁ b₂ : Bool) :
    ((-1 : ℤˣ) ^ i * (-1 : ℤˣ) ^ j * (if b₁ then 1 else -1) * (if b₂ then 1 else -1)) =
      if ((b₁ == b₂) == ((i + j) % 2 == 0)) then (1 : ℤˣ) else -1 := by
  have hpow : ∀ k : ℕ, (-1 : ℤˣ) ^ k = if k % 2 == 0 then 1 else -1 := fun k ↦ by
    rw [← Nat.div_add_mod k 2, pow_add, pow_mul]
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk]
  rw [hpow i, hpow j]
  rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;>
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
  cases b₁ <;> cases b₂ <;> simp [hi, hj, Nat.add_mod]

private lemma gp3MaskTripleOK_eq (posMask a b c d : ℕ) (g : List ℕ) :
    gp3MaskTripleOK posMask a b c d g =
      match gp3MaskTerms a b c d g with
      | some (t₁, t₂, t₃) =>
        let s (m : ℕ) : ℤˣ := if posMask.testBit m then 1 else -1
        let v₁ := t₁.2.2 * s t₁.1 * s t₁.2.1
        let v₂ := t₂.2.2 * s t₂.1 * s t₂.2.1
        let v₃ := t₃.2.2 * s t₃.1 * s t₃.2.1
        !(decide (v₁ = v₂ ∧ v₁ = v₃))
      | none => false := rfl

private lemma listMaskSign_eq (l : List ℕ) :
    listMaskSign l =
      if l.Nodup then some (listMask l, (-1 : ℤˣ) ^ listInvCount l) else none := rfl

private lemma checkGP3Mask_four (posMask : ℕ) :
    checkGP3Mask 4 posMask =
      (List.sublistsLen 2 (List.range 8)).all (fun g ↦
        (List.sublistsLen 4 ((List.range 8).filter (· ∉ g))).all fun q ↦
          match q with | [a, b, c, d] => gp3MaskTripleOK posMask a b c d g | _ => false) := rfl

private lemma checkValidCompletionMask_four (σ : EcologySignPattern 4) (posMask : ℕ) :
    checkValidCompletionMask 4 σ posMask =
      let s (m : ℕ) : ℤˣ := if posMask.testBit m then 1 else -1
      let hpart :=
        decide (s (listMask (List.range 4)) = ∏ i : Fin 4, σ.a i) &&
        (List.finRange 4).all fun i ↦ (List.finRange 4).all fun k ↦
          let m := listMask (((List.range 4).filter (· ≠ i.val)) ++ [4 + k.val])
          decide (s m = (-1 : ℤˣ) ^ (3 - i.val) * σ.B i k * ∏ r ∈ Finset.univ.erase i, σ.a r)
      let hfeas := (List.finRange 4).all fun i ↦ (List.finRange 4).any fun j ↦
        decide ((-1 : ℤˣ) ^ i.val *
          s (listMask (j.val :: ((List.range 4).filter (· ≠ i.val)).map (· + 4))) = 1)
      let hstab := (List.finRange 4).all fun i ↦ (List.sublistsLen i.val (List.range 4)).any fun l ↦
        let m := listMask (l ++ ((List.range 4).filter (· ∉ l)).map (· + 4))
        let prodI : ℤˣ := (List.finRange 4).foldl
          (fun acc r ↦ if r.val ∈ l then acc * σ.a r else acc) 1
        let shuf : ℤˣ := (-1 : ℤˣ) ^ (l.sum + l.length.choose 2)
        decide (shuf * prodI * s m = 1)
      hpart && hfeas && hstab && checkGP3Mask 4 posMask := rfl

private lemma chiOfPosMask_eq {n : ℕ} (posMask : ℕ) (S : PluckerBasis n) :
    chiOfPosMask posMask S = if posMask.testBit (basisMask S) then 1 else -1 := rfl

private lemma listMask_nil : listMask [] = 0 := rfl

private lemma listMask_cons (x : ℕ) (xs : List ℕ) :
    listMask (x :: xs) = listMask xs ||| (1 <<< x) := rfl

private lemma gp3TripleBoolGen_bridge (posMask a b c d : ℕ) (g : List ℕ)
    {t : GP3MaskTuple} (ht : gp3TripleBoolGen a b c d g = some t) :
    gp3TripleOKFast posMask t = gp3MaskTripleOK posMask a b c d g := by
  simp only [gp3TripleBoolGen, Bool.and_eq_true, decide_eq_true_eq] at ht
  split_ifs at ht with hnd
  rcases hnd with ⟨⟨⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩, hn5⟩, hn6⟩
  simp only [Option.some.injEq] at ht
  subst ht
  rw [gp3MaskTripleOK_eq, gp3MaskTerms_def]
  simp only [listMaskSign_eq, hn1, hn2, hn3, hn4, hn5, hn6, ↓reduceIte, gp3TripleOKFast]
  have h1 := neg_one_pow_add_eq_if (listInvCount (a :: d :: g)) (listInvCount (b :: c :: g))
    (posMask.testBit (listMask (a :: d :: g))) (posMask.testBit (listMask (b :: c :: g)))
  have h2 := neg_one_pow_add_eq_if (listInvCount (c :: d :: g)) (listInvCount (a :: b :: g))
    (posMask.testBit (listMask (c :: d :: g))) (posMask.testBit (listMask (a :: b :: g)))
  have h3 := neg_one_pow_add_eq_if (listInvCount (a :: c :: g)) (listInvCount (b :: d :: g) + 1)
    (posMask.testBit (listMask (a :: c :: g))) (posMask.testBit (listMask (b :: d :: g)))
  have hneg : -((-1 : ℤˣ) ^ listInvCount (a :: c :: g) *
      (-1 : ℤˣ) ^ listInvCount (b :: d :: g)) *
      (if posMask.testBit (listMask (a :: c :: g)) then 1 else -1) *
      (if posMask.testBit (listMask (b :: d :: g)) then 1 else -1) =
      (-1 : ℤˣ) ^ listInvCount (a :: c :: g) *
      (-1 : ℤˣ) ^ (listInvCount (b :: d :: g) + 1) *
      (if posMask.testBit (listMask (a :: c :: g)) then 1 else -1) *
      (if posMask.testBit (listMask (b :: d :: g)) then 1 else -1) := by
    rw [neg_eq_neg_one_mul, pow_add, pow_one]; simp only [mul_assoc, mul_left_comm, mul_comm]
  rw [hneg, h1, h2, h3]
  have hadd : listInvCount (a :: c :: g) + (listInvCount (b :: d :: g) + 1) =
      listInvCount (a :: c :: g) + listInvCount (b :: d :: g) + 1 := by omega
  rw [hadd]
  cases (posMask.testBit (listMask (a :: d :: g)) == posMask.testBit (listMask (b :: c :: g))) ==
      ((listInvCount (a :: d :: g) + listInvCount (b :: c :: g)) % 2 == 0) <;>
  cases (posMask.testBit (listMask (c :: d :: g)) == posMask.testBit (listMask (a :: b :: g))) ==
      ((listInvCount (c :: d :: g) + listInvCount (a :: b :: g)) % 2 == 0) <;>
  cases (posMask.testBit (listMask (a :: c :: g)) == posMask.testBit (listMask (b :: d :: g))) ==
      ((listInvCount (a :: c :: g) + listInvCount (b :: d :: g) + 1) % 2 == 0) <;>
  decide

private lemma gp3_raw_valid_all :
    (List.sublistsLen 2 (List.range 8)).all (fun g ↦
      (List.sublistsLen 4 ((List.range 8).filter (· ∉ g))).all fun q ↦
        match q with
        | [a, b, c, d] => (gp3TripleBoolGen a b c d g).isSome
        | _ => false) = true := by decide

theorem checkGP3Fast4_imp_checkGP3Mask4 (posMask : ℕ)
    (h : checkGP3Fast4 posMask = true) : checkGP3Mask 4 posMask = true := by
  have hraw : gp3RawChunks4.all (fun ch ↦ ch.all (gp3TripleOKFast posMask)) = true := by
    rwa [← gp3Chunks4_eq_raw]
  have hval := gp3_raw_valid_all
  simp only [gp3RawChunks4, List.all_map, List.all_eq_true, Function.comp_apply] at hraw hval
  rw [checkGP3Mask_four]
  simp only [List.all_eq_true]
  intro g hg q hq
  have hgq := hval g hg q hq
  have hch := hraw g hg
  rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩
  · simp at hgq
  · simp at hgq
  · simp at hgq
  · simp at hgq
  · simp only [Option.isSome_iff_exists] at hgq
    rcases hgq with ⟨t, ht⟩
    have hmem : t ∈ ((List.sublistsLen 4 ((List.range 8).filter (· ∉ g))).filterMap fun q ↦
        match q with
        | [a, b, c, d] => gp3TripleBoolGen a b c d g
        | _ => none) :=
      List.mem_filterMap.mpr ⟨[a, b, c, d], hq, ht⟩
    dsimp only
    rw [← gp3TripleBoolGen_bridge posMask a b c d g ht]
    exact hch t hmem
  · simp at hgq

theorem checkGP3Fast4_sound (posMask : ℕ) (h : checkGP3Fast4 posMask = true) :
    SatisfiesGrassmannPlucker3 (chiOfPosMask (n := 4) posMask) :=
  checkGP3Mask_sound posMask (checkGP3Fast4_imp_checkGP3Mask4 posMask h)

/-- Fast bitmask validator for `IsValidSignCompletion σ (chiOfPosMask (n := 4) posMask)`. -/
@[expose] def checkValidCompletionMaskFast4 (σ : EcologySignPattern 4) (posMask : ℕ) : Bool :=
  let s (m : ℕ) : ℤˣ := if posMask.testBit m then 1 else -1
  let hpart :=
    decide (s (listMask (List.range 4)) = ∏ i : Fin 4, σ.a i) &&
    (List.finRange 4).all fun i ↦
      (List.finRange 4).all fun k ↦
        let m := listMask (((List.range 4).filter (· ≠ i.val)) ++ [4 + k.val])
        decide (s m = (-1 : ℤˣ) ^ (3 - i.val) * σ.B i k * ∏ r ∈ Finset.univ.erase i, σ.a r)
  let hfeas :=
    (List.finRange 4).all fun i ↦
      (List.finRange 4).any fun j ↦
        decide ((-1 : ℤˣ) ^ i.val * s (listMask (j.val :: ((List.range 4).filter (· ≠ i.val)).map
          (· + 4))) = 1)
  let hstab :=
    (List.finRange 4).all fun i ↦
      (List.sublistsLen i.val (List.range 4)).any fun l ↦
        let m := listMask (l ++ ((List.range 4).filter (· ∉ l)).map (· + 4))
        let prodI : ℤˣ := (List.finRange 4).foldl
          (fun acc r ↦ if r.val ∈ l then acc * σ.a r else acc) 1
        let shuf : ℤˣ := (-1 : ℤˣ) ^ (l.sum + l.length.choose 2)
        decide (shuf * prodI * s m = 1)
  hpart && hfeas && hstab && checkGP3Fast4 posMask

theorem checkValidCompletionMaskFast4_sound (σ : EcologySignPattern 4) (posMask : ℕ)
    (h : checkValidCompletionMaskFast4 σ posMask = true) :
    IsValidSignCompletion σ (chiOfPosMask (n := 4) posMask) := by
  simp only [checkValidCompletionMaskFast4, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  refine checkValidCompletionMask_sound σ posMask ?_
  rw [checkValidCompletionMask_four]
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨h1, h2⟩, h3⟩, checkGP3Fast4_imp_checkGP3Mask4 posMask h4⟩

/-- Fast bitmask validator for
`IsDetPosChirotopeCompletion σ (chiOfPosMask (n := 4) posMask)`. -/
@[expose] def checkDetPosChirotopeMask4 (σ : EcologySignPattern 4) (posMask : ℕ) : Bool :=
  let s (m : ℕ) : ℤˣ := if posMask.testBit m then 1 else -1
  let hpart :=
    decide (s (listMask (List.range 4)) = ∏ i : Fin 4, σ.a i) &&
    (List.finRange 4).all fun i ↦
      (List.finRange 4).all fun k ↦
        let m := listMask (((List.range 4).filter (· ≠ i.val)) ++ [4 + k.val])
        decide (s m = (-1 : ℤˣ) ^ (3 - i.val) * σ.B i k * ∏ r ∈ Finset.univ.erase i, σ.a r)
  hpart && posMask.testBit (listMask [4, 5, 6, 7]) && checkGP3Fast4 posMask

private lemma basisMask_rightBasis4 :
    basisMask (rightBasis 4) = listMask [4, 5, 6, 7] := by
  have h : rightBasis 4 = mixedBasis (∅ : Finset (Fin 4)) := by
    ext x; simp [rightBasis_val, mixedBasis_val]
  rw [h, basisMask_mixedBasis]
  rfl

theorem checkDetPosChirotopeMask4_sound (σ : EcologySignPattern 4) (posMask : ℕ)
    (h : checkDetPosChirotopeMask4 σ posMask = true) :
    IsDetPosChirotopeCompletion σ (chiOfPosMask (n := 4) posMask) := by
  simp only [checkDetPosChirotopeMask4, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_const] at h
  rcases h with ⟨⟨⟨hleft, hsr⟩, hright⟩, hgp⟩
  refine ⟨?_, ?_, checkGP3Fast4_sound posMask hgp⟩
  · intro S u hu
    rcases (partialSignAssignment_eq_some_iff σ S u).mp hu with ⟨rfl, rfl⟩ | ⟨i, k, rfl, rfl⟩
    · simpa [chiOfPosMask_eq, basisMask_leftBasis] using hleft
    · simpa [chiOfPosMask_eq, basisMask_singleReplaceBasis] using hsr i k
  · simp [chiOfPosMask_eq, basisMask_rightBasis4, hright]

/-! ### 2. Basis Masks of `PluckerBasis 4` -/

/-- Canonical list of all `70` basis bitmasks `basisMask S` for `S : PluckerBasis 4`. -/
@[expose] def allBasesList4 : List ℕ :=
  (List.sublistsLen 4 (List.range 8)).map listMask

/-- Bitmask whose set bits are precisely the `70` basis bitmasks `m ∈ allBasesList4`. -/
@[expose] def allBasesMask4 : ℕ :=
  0x1011601161668011616681668688001161668166868801668688068808000

theorem allBasesMask4_eq_listMask : allBasesMask4 = listMask allBasesList4 := by rfl

private lemma testBit_one_shiftLeft' (x k : ℕ) : (1 <<< x).testBit k = decide (x = k) := by
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]

private lemma testBit_listMask' (l : List ℕ) (k : ℕ) :
    (listMask l).testBit k = decide (k ∈ l) := by
  induction l with
  | nil => simp [listMask_nil]
  | cons x xs ih =>
    simp only [listMask_cons, Nat.testBit_lor, ih, testBit_one_shiftLeft', List.mem_cons]
    by_cases hkx : k = x
    · subst hkx; simp
    · have hxk : x ≠ k := Ne.symm hkx
      by_cases hxs : k ∈ xs <;> simp [hkx, hxk, hxs]

private lemma testBit_allBasesMask4 (k : ℕ) :
    allBasesMask4.testBit k = decide (k ∈ allBasesList4) := by
  rw [allBasesMask4_eq_listMask, testBit_listMask']

private lemma strictly_increasing_sublist_range' :
    ∀ (t s : ℕ) (l : List ℕ), l.Pairwise (· < ·) → (∀ x ∈ l, s ≤ x ∧ x < s + t) →
      List.Sublist l (List.range' s t)
  | 0, s, l, _, h => by
    cases l with
    | nil => exact List.Sublist.refl _
    | cons x _ => have := h x List.mem_cons_self; omega
  | t + 1, s, l, hp, h => by
    rw [List.range'_succ]
    cases l with
    | nil => exact List.nil_sublist _
    | cons x xs =>
      rw [List.pairwise_cons] at hp
      have hx := h x List.mem_cons_self
      by_cases hxs : x = s
      · subst hxs
        exact List.Sublist.cons_cons x (strictly_increasing_sublist_range' t (x + 1) xs hp.2
          fun y hy ↦ ⟨Nat.succ_le_of_lt (hp.1 y hy),
            by have := h y (List.mem_cons_of_mem _ hy); omega⟩)
      · exact List.Sublist.cons s (strictly_increasing_sublist_range' t (s + 1) (x :: xs)
          (List.pairwise_cons.mpr hp) fun y hy ↦ by
            have hyb := h y hy
            rcases List.mem_cons.mp hy with rfl | hy'
            · omega
            · have := hp.1 y hy'; omega)

private lemma list_ofFn_mem_sublistsLen_range {k m : ℕ} {g : Fin k → Fin m} (hg : StrictMono g) :
    (List.ofFn fun r ↦ (g r).val) ∈ List.sublistsLen k (List.range m) := by
  rw [List.mem_sublistsLen]
  refine ⟨?_, by simp⟩
  rw [List.range_eq_range']
  refine strictly_increasing_sublist_range' m 0 _ ?_ fun x hx ↦ ?_
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn]
    exact hg (Fin.mk_lt_mk.mpr hij)
  · rw [List.mem_ofFn] at hx; rcases hx with ⟨r, rfl⟩
    exact ⟨Nat.zero_le _, by simp⟩

private lemma basisMask_mem_allBasesList4 (S : PluckerBasis 4) :
    basisMask S ∈ allBasesList4 := by
  let f : Fin 4 → Fin 8 := S.1.orderEmbOfFin S.2
  have hmem := list_ofFn_mem_sublistsLen_range (S.1.orderEmbOfFin S.2).strictMono
  have hImg : Finset.univ.image f = S.1 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, rfl⟩; exact S.1.orderEmbOfFin_mem S.2 r
    · intro hx
      refine ⟨(S.1.orderIsoOfFin S.2).symm ⟨x, hx⟩, ?_⟩
      exact congrArg Subtype.val ((S.1.orderIsoOfFin S.2).apply_symm_apply ⟨x, hx⟩)
  have hmask : listMask (List.ofFn fun r ↦ (f r).val) = basisMask S := by
    rw [listMask_ofFn_eq_basisMask (S.1.orderEmbOfFin S.2).injective]
    congr 1; exact Subtype.ext hImg
  rw [← hmask]
  exact List.mem_map.mpr ⟨_, hmem, rfl⟩

private lemma exists_basisMask_eq_of_mem_allBasesList4 {m : ℕ} (hm : m ∈ allBasesList4) :
    ∃ S : PluckerBasis 4, basisMask S = m := by
  rcases List.mem_map.mp hm with ⟨l, hl, rfl⟩
  rcases List.mem_sublistsLen.mp hl with ⟨hsub, hlen⟩
  have hnd : l.Nodup := List.nodup_range.sublist hsub
  have hlt : ∀ x ∈ l, x < 8 := fun x hx ↦ List.mem_range.mp (hsub.subset hx)
  let fins : List (Fin 8) := l.pmap (fun x hx ↦ ⟨x, hx⟩) hlt
  have hnd_fins : fins.Nodup := hnd.pmap fun a _ b _ hab ↦ congrArg Fin.val hab
  have hcard : fins.toFinset.card = 4 := by
    rw [List.toFinset_card_of_nodup hnd_fins, List.length_pmap, hlen]
  let S : PluckerBasis 4 := ⟨fins.toFinset, hcard⟩
  refine ⟨S, ?_⟩
  apply Nat.eq_of_testBit_eq
  intro k
  rw [testBit_listMask']
  by_cases hk : k < 8
  · rw [show (basisMask S).testBit k = decide ((⟨k, hk⟩ : Fin 8) ∈ S.1)
      from testBit_basisMask S ⟨k, hk⟩]
    apply decide_eq_decide.mpr
    simp only [S, fins, List.mem_toFinset, List.mem_pmap]
    exact ⟨fun ⟨a, ha, heq⟩ ↦ (by simpa using congrArg Fin.val heq) ▸ ha, fun hkl ↦ ⟨k, hkl, rfl⟩⟩
  · have hf1 : (basisMask S).testBit k = false := by
      have hm_lt : ∀ x : Fin 8, x.val ≠ k := fun x h ↦ hk (h ▸ x.isLt)
      have hfold : ∀ (xs : List (Fin 8)) (acc : ℕ), acc.testBit k = false →
          (xs.foldr (fun x a ↦ a ||| (1 <<< x.val)) acc).testBit k = false := by
        intro xs
        induction xs with
        | nil => intro acc hacc; exact hacc
        | cons x xs ih =>
          intro acc hacc
          simp only [List.foldr_cons, Nat.testBit_lor, ih acc hacc, testBit_one_shiftLeft',
            Bool.false_or, decide_eq_false_iff_not]
          exact hm_lt x
      exact hfold ((List.finRange 8).filter (· ∈ fins.toFinset)) 0 (by simp)
    have hf2 : decide (k ∈ l) = false := by
      rw [decide_eq_false_iff_not]
      intro hmem; exact hk (hlt k hmem)
    rw [hf1, hf2]

/-! ### 3. Exact Enumeration Trees (`MaskEnumTree`) -/

/-- Binary enumeration and refutation tree operating on `Nat` bitmasks. -/
inductive MaskEnumTree where
  /-- Propagate `steps`, assert all `70` bases are assigned, and check the target predicate. -/
  | done (steps : List MaskStep)
  /-- Propagate `steps` and refute the branch with `conflict`. -/
  | fail (steps : List MaskStep) (conflict : MaskConflict)
  /-- Propagate `steps`, then partition remaining completions on `χ(bMask) = +1` vs. `-1`. -/
  | branch (steps : List MaskStep) (bMask : ℕ) (posBranch negBranch : MaskEnumTree)

/-- Predicate checking that a `MaskConflict` is a pure 3-term Grassmann–Plücker conflict. -/
@[expose] def MaskConflict.isGPConflict : MaskConflict → Bool
  | .gpConflict _ _ _ _ _ => true
  | _ => false

/-- Extract the positive-sign bitmask over the `70` canonical `n = 4` bases from `e : MaskEnv`. -/
@[expose] def projBasisMask (e : MaskEnv) : ℕ :=
  allBasesList4.foldl (fun acc m ↦ if e.1.testBit m then acc ||| (1 <<< m) else acc) 0

/-- Exact completion counter over `MaskEnumTree`. When `onlyGP = false`, verifies against full
`IsValidSignCompletion`; when `onlyGP = true`, verifies against `IsDetPosChirotopeCompletion`. -/
@[expose] def verifyMaskEnumCount (onlyGP : Bool) (σ : EcologySignPattern 4) (e : MaskEnv) :
    MaskEnumTree → Option ℕ
  | .done steps =>
    if (if onlyGP then steps.all MaskStep.isGPInfer else true) then
      match verifyMaskSteps 4 σ e steps with
      | some e' =>
        let posMask := projBasisMask e'
        let chk := if onlyGP then checkDetPosChirotopeMask4 σ posMask
                   else checkValidCompletionMaskFast4 σ posMask
        if (allBasesList4.all fun m ↦ (lookupMask e' m).isSome) &&
            (e.1 &&& allBasesMask4 == e.1) &&
            (e.2 &&& allBasesMask4 == e.2) &&
            (e.1 &&& posMask == e.1) &&
            (e.2 &&& posMask == 0) && chk then
          some 1
        else none
      | none => none
    else none
  | .fail steps conflict =>
    if (if onlyGP then steps.all MaskStep.isGPInfer && conflict.isGPConflict else true) then
      match verifyMaskSteps 4 σ e steps with
      | some e' => if verifyMaskConflict 4 σ e' conflict then some 0 else none
      | none => none
    else none
  | .branch steps bMask posBranch negBranch =>
    if (if onlyGP then steps.all MaskStep.isGPInfer else true) then
      match verifyMaskSteps 4 σ e steps with
      | some e' =>
        if (e'.1 &&& e'.2 == 0) && (e.1 &&& e'.1 == e.1) && (e.2 &&& e'.2 == e.2) &&
            (lookupMask e' bMask).isNone then
          match verifyMaskEnumCount onlyGP σ (updateMask e' bMask 1) posBranch,
                verifyMaskEnumCount onlyGP σ (updateMask e' bMask (-1)) negBranch with
          | some c₁, some c₂ => some (c₁ + c₂)
          | _, _ => none
        else none
      | none => none
    else none

private lemma testBit_land_eq_self {a b : ℕ} (h : a &&& b = a) {k : ℕ}
    (ha : a.testBit k = true) : b.testBit k = true := by
  have hbit := congrArg (fun x ↦ x.testBit k) h
  rw [Nat.testBit_land, ha, Bool.true_and] at hbit
  exact hbit

private lemma testBit_land_eq_zero {a b : ℕ} (h : a &&& b = 0) {k : ℕ}
    (ha : a.testBit k = true) : b.testBit k = false := by
  have hbit := congrArg (fun x ↦ x.testBit k) h
  rw [Nat.testBit_land, ha, Bool.true_and] at hbit
  simpa using hbit

private lemma testBit_foldl_setBits (g : ℕ → Bool) : ∀ (ls : List ℕ) (acc k : ℕ),
    (ls.foldl (fun a m ↦ if g m then a ||| (1 <<< m) else a) acc).testBit k =
      (acc.testBit k || (decide (k ∈ ls) && g k))
  | [], acc, k => by simp
  | m :: ms, acc, k => by
    dsimp only [List.foldl_cons]
    rw [testBit_foldl_setBits g ms _ k]
    by_cases hk : k = m
    · subst hk
      have hmem : decide (k ∈ k :: ms) = true := decide_eq_true (by simp)
      rw [hmem]
      cases hg : g k with
      | false => simp
      | true => simp only [↓reduceIte]; rw [Nat.testBit_lor, testBit_one_shiftLeft']; simp
    · have hmk : m ≠ k := Ne.symm hk
      have hmem : decide (k ∈ m :: ms) = decide (k ∈ ms) :=
        decide_eq_decide.mpr (by simp [List.mem_cons, hk])
      rw [hmem]
      cases hg : g m with
      | false => simp
      | true => simp only [↓reduceIte]; rw [Nat.testBit_lor, testBit_one_shiftLeft']; simp [hmk]

private lemma testBit_projBasisMask (e : MaskEnv) (k : ℕ) :
    (projBasisMask e).testBit k = (decide (k ∈ allBasesList4) && e.1.testBit k) := by
  unfold projBasisMask
  rw [testBit_foldl_setBits (fun m ↦ e.1.testBit m) allBasesList4 0 k]
  simp

private lemma lookupMask_eq (e : MaskEnv) (m : ℕ) :
    lookupMask e m =
      if e.1.testBit m then some 1 else if e.2.testBit m then some (-1) else none := rfl

private lemma extendsMask_of_land {e e' : MaskEnv} (he' : e'.Disjoint)
    (h1 : e.1 &&& e'.1 = e.1) (h2 : e.2 &&& e'.2 = e.2) {f : ℕ → ℤˣ}
    (hf : ExtendsMask e' f) : ExtendsMask e f := by
  intro m s hm
  rw [lookupMask_eq] at hm
  split_ifs at hm with h1m h2m
  · simp only [Option.some.injEq] at hm; subst hm
    exact hf m 1 (by simp [lookupMask_eq, testBit_land_eq_self h1 h1m])
  · simp only [Option.some.injEq] at hm; subst hm
    have h2' := testBit_land_eq_self h2 h2m
    have h1' : e'.1.testBit m = false := by
      have hbit := congrArg (fun x ↦ x.testBit m) he'
      rw [Nat.testBit_land, h2', Bool.and_true] at hbit; simpa using hbit
    exact hf m (-1) (by simp [lookupMask_eq, h1', h2'])

private lemma extendsMask_projBasisMask_of_land {e : MaskEnv} (posMask : ℕ)
    (hb1 : e.1 &&& allBasesMask4 = e.1) (hb2 : e.2 &&& allBasesMask4 = e.2)
    (hp1 : e.1 &&& posMask = e.1) (hp2 : e.2 &&& posMask = 0) :
    ExtendsMask e (evalMask (chiOfPosMask (n := 4) posMask)) := by
  intro m s hm
  rw [lookupMask_eq] at hm
  split_ifs at hm with h1m h2m
  · simp only [Option.some.injEq] at hm; subst hm
    have hm_base : m ∈ allBasesList4 := by
      simpa [testBit_allBasesMask4] using testBit_land_eq_self hb1 h1m
    obtain ⟨S, rfl⟩ := exists_basisMask_eq_of_mem_allBasesList4 hm_base
    rw [evalMask_basisMask, chiOfPosMask_eq, testBit_land_eq_self hp1 h1m]; rfl
  · simp only [Option.some.injEq] at hm; subst hm
    have hm_base : m ∈ allBasesList4 := by
      simpa [testBit_allBasesMask4] using testBit_land_eq_self hb2 h2m
    obtain ⟨S, rfl⟩ := exists_basisMask_eq_of_mem_allBasesList4 hm_base
    rw [evalMask_basisMask, chiOfPosMask_eq, testBit_land_eq_zero hp2 h2m]; rfl

private abbrev TargetPred (onlyGP : Bool) (σ : EcologySignPattern 4)
    (χ : PluckerBasis 4 → ℤˣ) : Prop :=
  if onlyGP then IsDetPosChirotopeCompletion σ χ else IsValidSignCompletion σ χ

private lemma verifyMaskSteps_target_sound {onlyGP : Bool} {σ : EcologySignPattern 4}
    {χ : PluckerBasis 4 → ℤˣ} (hχ : TargetPred onlyGP σ χ)
    {steps : List MaskStep} {e e' : MaskEnv}
    (hsteps : (if onlyGP then steps.all MaskStep.isGPInfer else true) = true)
    (hd : e.Disjoint) (he : ExtendsMask e (evalMask χ))
    (hv : verifyMaskSteps 4 σ e steps = some e') :
    e'.Disjoint ∧ ExtendsMask e' (evalMask χ) := by
  cases onlyGP with
  | false => exact verifyMaskSteps_sound (by decide) hχ steps e e' hd he hv
  | true =>
    simp only [TargetPred, ↓reduceIte] at hχ
    simp only [↓reduceIte] at hsteps
    exact verifyMaskSteps_gp_sound (by decide) σ hχ.2.2 steps e e' hsteps hd he hv

private lemma verifyMaskConflict_target_sound {onlyGP : Bool} {σ : EcologySignPattern 4}
    {χ : PluckerBasis 4 → ℤˣ} (hχ : TargetPred onlyGP σ χ)
    {e : MaskEnv} {c : MaskConflict}
    (hc_gp : (if onlyGP then c.isGPConflict else true) = true)
    (he : ExtendsMask e (evalMask χ))
    (hc : verifyMaskConflict 4 σ e c = true) : False := by
  cases onlyGP with
  | false => exact verifyMaskConflict_sound (by decide) hχ he hc
  | true =>
    simp only [TargetPred, ↓reduceIte] at hχ
    simp only [↓reduceIte] at hc_gp
    cases c with
    | gpConflict a b c d g => exact verifyMaskConflict_gp_sound (by decide) σ hχ.2.2 he hc
    | feasConflict _ => simp [MaskConflict.isGPConflict] at hc_gp
    | stabConflict _ => simp [MaskConflict.isGPConflict] at hc_gp

private lemma ite_opt_none_eq_some {α : Type*} {b : Bool} {ox : Option α} {y : α} :
    (if b = true then ox else none) = some y ↔ b = true ∧ ox = some y := by
  cases b <;> simp

private lemma verifyMaskEnumCount_card (onlyGP : Bool) (σ : EcologySignPattern 4) :
    ∀ (t : MaskEnumTree) (e : MaskEnv) (c : ℕ),
      e.Disjoint →
      verifyMaskEnumCount onlyGP σ e t = some c →
      Nat.card {χ : PluckerBasis 4 → ℤˣ //
        TargetPred onlyGP σ χ ∧ ExtendsMask e (evalMask χ)} = c
  | .done steps, e, c, hd, h => by
    classical
    simp only [verifyMaskEnumCount, ite_opt_none_eq_some] at h
    rcases h with ⟨hsteps, h⟩
    cases hv : verifyMaskSteps 4 σ e steps with
    | none => simp [hv] at h
    | some e' =>
      simp only [hv, ite_opt_none_eq_some] at h
      rcases h with ⟨hchk, h⟩
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Option.isSome_iff_exists] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨hall, hb1⟩, hb2⟩, hp1⟩, hp2⟩, hpred⟩
      let posMask := projBasisMask e'
      let χ₀ : PluckerBasis 4 → ℤˣ := chiOfPosMask (n := 4) posMask
      have hχ₀_target : TargetPred onlyGP σ χ₀ := by
        cases onlyGP with
        | false =>
          simpa [TargetPred, χ₀, posMask] using
            checkValidCompletionMaskFast4_sound σ posMask hpred
        | true =>
          simpa [TargetPred, χ₀, posMask] using
            checkDetPosChirotopeMask4_sound σ posMask hpred
      have hχ₀_ext : ExtendsMask e (evalMask χ₀) :=
        extendsMask_projBasisMask_of_land posMask hb1 hb2 hp1 hp2
      have huniq : ∀ χ : PluckerBasis 4 → ℤˣ,
          TargetPred onlyGP σ χ → ExtendsMask e (evalMask χ) → χ = χ₀ := by
        intro χ hχ he
        obtain ⟨hd', he'⟩ := verifyMaskSteps_target_sound hχ hsteps hd he hv
        funext S
        obtain ⟨s, hs⟩ := hall (basisMask S) (basisMask_mem_allBasesList4 S)
        have hχS : χ S = s := by
          simpa [evalMask_basisMask] using he' (basisMask S) s hs
        have he1 : e'.1.testBit (basisMask S) = decide (s = 1) := by
          rw [lookupMask_eq] at hs
          split_ifs at hs with h1 h2
          · simp only [Option.some.injEq] at hs; subst hs; simp [h1]
          · simp only [Option.some.injEq] at hs; subst hs; simp [h1]
        have hpos : posMask.testBit (basisMask S) = decide (s = 1) := by
          rw [show posMask = projBasisMask e' from rfl, testBit_projBasisMask,
            decide_eq_true (basisMask_mem_allBasesList4 S), Bool.true_and, he1]
        rw [hχS]
        change _ = chiOfPosMask posMask S
        rw [chiOfPosMask_eq, hpos]
        rcases Int.units_eq_one_or s with rfl | rfl <;> rfl
      have : Unique {χ : PluckerBasis 4 → ℤˣ //
          TargetPred onlyGP σ χ ∧ ExtendsMask e (evalMask χ)} :=
        ⟨⟨⟨χ₀, hχ₀_target, hχ₀_ext⟩⟩, fun ⟨χ, h1, h2⟩ ↦ Subtype.ext (huniq χ h1 h2)⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_unique]
  | .fail steps conflict, e, c, hd, h => by
    classical
    simp only [verifyMaskEnumCount, ite_opt_none_eq_some] at h
    rcases h with ⟨hsf, h⟩
    cases hv : verifyMaskSteps 4 σ e steps with
    | none => simp [hv] at h
    | some e' =>
      simp only [hv, ite_opt_none_eq_some] at h
      rcases h with ⟨hconf, h⟩
      simp only [Option.some.injEq] at h; subst h
      have hst : (if onlyGP then steps.all MaskStep.isGPInfer else true) = true := by
        cases onlyGP <;> simp_all
      have hcf : (if onlyGP then conflict.isGPConflict else true) = true := by
        cases onlyGP <;> simp_all
      have : IsEmpty {χ : PluckerBasis 4 → ℤˣ //
          TargetPred onlyGP σ χ ∧ ExtendsMask e (evalMask χ)} :=
        ⟨fun ⟨χ, hχ, he⟩ ↦
          verifyMaskConflict_target_sound hχ hcf
            (verifyMaskSteps_target_sound hχ hst hd he hv).2 hconf⟩
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero]
  | .branch steps bMask posBranch negBranch, e, c, hd, h => by
    classical
    simp only [verifyMaskEnumCount, ite_opt_none_eq_some] at h
    rcases h with ⟨hsteps, h⟩
    cases hv : verifyMaskSteps 4 σ e steps with
    | none => simp [hv] at h
    | some e' =>
      simp only [hv, ite_opt_none_eq_some] at h
      rcases h with ⟨hcond, h⟩
      cases hp : verifyMaskEnumCount onlyGP σ (updateMask e' bMask 1) posBranch with
      | none => simp [hp] at h
      | some c₁ =>
        cases hn : verifyMaskEnumCount onlyGP σ (updateMask e' bMask (-1)) negBranch with
        | none => simp [hp, hn] at h
        | some c₂ =>
          simp only [hp, hn, Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          rcases hcond with ⟨⟨⟨hd', he1⟩, he2⟩, hnone⟩
          have hd'p : MaskEnv.Disjoint (updateMask e' bMask 1) :=
            maskEnv_disjoint_updateMask hd' _ _
          have hd'n : MaskEnv.Disjoint (updateMask e' bMask (-1)) :=
            maskEnv_disjoint_updateMask hd' _ _
          have ih₁ := verifyMaskEnumCount_card onlyGP σ posBranch _ c₁ hd'p hp
          have ih₂ := verifyMaskEnumCount_card onlyGP σ negBranch _ c₂ hd'n hn
          have hb_ext : ∀ {f : ℕ → ℤˣ} {s : ℤˣ},
              ExtendsMask (updateMask e' bMask s) f → ExtendsMask e f := fun {f s} hf ↦ by
            refine extendsMask_of_land hd' he1 he2 ?_
            intro m v hm
            apply hf m v
            rw [lookupMask_updateMask hd']
            split_ifs with hmb
            · subst hmb
              have hne : lookupMask e' m ≠ none := by simp [hm]
              exact False.elim (hne (Option.isNone_iff_eq_none.mp hnone))
            · exact hm
          let equiv :
              {χ : PluckerBasis 4 → ℤˣ //
                TargetPred onlyGP σ χ ∧ ExtendsMask e (evalMask χ)} ≃
              {χ : PluckerBasis 4 → ℤˣ //
                TargetPred onlyGP σ χ ∧ ExtendsMask (updateMask e' bMask 1) (evalMask χ)} ⊕
              {χ : PluckerBasis 4 → ℤˣ //
                TargetPred onlyGP σ χ ∧ ExtendsMask (updateMask e' bMask (-1)) (evalMask χ)} :=
            { toFun := fun ⟨χ, hχ, he⟩ ↦
                let _hd'he' := verifyMaskSteps_target_sound hχ hsteps hd he hv
                if hb : evalMask χ bMask = 1 then
                  Sum.inl ⟨χ, hχ, extendsMask_updateMask hd' _hd'he'.2 hb⟩
                else
                  have hneg : evalMask χ bMask = -1 := by
                    rcases Int.units_eq_one_or (evalMask χ bMask) with h1 | h1
                    · exact False.elim (hb h1)
                    · exact h1
                  Sum.inr ⟨χ, hχ, extendsMask_updateMask hd' _hd'he'.2 hneg⟩
              invFun := Sum.elim
                (fun ⟨χ, hχ, he⟩ ↦ ⟨χ, hχ, hb_ext he⟩)
                (fun ⟨χ, hχ, he⟩ ↦ ⟨χ, hχ, hb_ext he⟩)
              left_inv := fun ⟨χ, hχ, he⟩ ↦ by
                dsimp only; split_ifs <;> rfl
              right_inv := fun s ↦ by
                cases s with
                | inl x =>
                  rcases x with ⟨χ, hχ, he⟩
                  have hval : evalMask χ bMask = 1 := by
                    apply he bMask 1
                    rw [lookupMask_updateMask hd']; simp
                  dsimp only; simp [hval]
                | inr x =>
                  rcases x with ⟨χ, hχ, he⟩
                  have hval : evalMask χ bMask = -1 := by
                    apply he bMask (-1)
                    rw [lookupMask_updateMask hd']; simp
                  have hne : (-1 : ℤˣ) ≠ 1 := by decide
                  dsimp only; simp [hval, hne] }
          rw [Nat.card_eq_fintype_card, Fintype.card_congr equiv, Fintype.card_sum,
            ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ih₁, ih₂]

/-- Root verifier for exact counting of `IsValidSignCompletion σ χ` (`n = 4`). -/
@[expose] def verifyValidEnumCount (σ : EcologySignPattern 4) (t : MaskEnumTree) : Option ℕ :=
  let e₀ := initMaskEnv 4 σ
  if e₀.1 &&& e₀.2 == 0 then verifyMaskEnumCount false σ e₀ t else none

/-- Root verifier for exact counting of `IsDetPosChirotopeCompletion σ χ` (`n = 4`). -/
@[expose] def verifyDetPosEnumCount (σ : EcologySignPattern 4) (t : MaskEnumTree) : Option ℕ :=
  let e₀ := updateMask (initMaskEnv 4 σ) 240 1
  if e₀.1 &&& e₀.2 == 0 then verifyMaskEnumCount true σ e₀ t else none

theorem natCard_validSignCompletion_eq_of_verifyValidEnumCount
    (σ : EcologySignPattern 4) (t : MaskEnumTree) {c : ℕ}
    (h : verifyValidEnumCount σ t = some c) :
    Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion σ χ} = c := by
  classical
  simp only [verifyValidEnumCount, beq_iff_eq] at h
  split_ifs at h with hd
  have hcard := verifyMaskEnumCount_card false σ t (initMaskEnv 4 σ) c hd h
  have equiv :
      {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion σ χ} ≃
      {χ : PluckerBasis 4 → ℤˣ //
        TargetPred false σ χ ∧ ExtendsMask (initMaskEnv 4 σ) (evalMask χ)} :=
    { toFun := fun ⟨χ, hχ⟩ ↦ ⟨χ, hχ, (initMaskEnv_spec_partial σ hχ.1).2⟩
      invFun := fun ⟨χ, hχ, _⟩ ↦ ⟨χ, hχ⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr equiv, ← Nat.card_eq_fintype_card]
  exact hcard

theorem natCard_detPosChirotopeCompletion_eq_of_verifyDetPosEnumCount
    (σ : EcologySignPattern 4) (t : MaskEnumTree) {c : ℕ}
    (h : verifyDetPosEnumCount σ t = some c) :
    Nat.card {χ : PluckerBasis 4 → ℤˣ // IsDetPosChirotopeCompletion σ χ} = c := by
  classical
  simp only [verifyDetPosEnumCount, beq_iff_eq] at h
  split_ifs at h with hd
  let e₀ := updateMask (initMaskEnv 4 σ) 240 1
  have hcard := verifyMaskEnumCount_card true σ t e₀ c hd h
  have hext : ∀ χ : PluckerBasis 4 → ℤˣ, IsDetPosChirotopeCompletion σ χ →
      ExtendsMask e₀ (evalMask χ) := fun χ hχ ↦ by
    have hspec := initMaskEnv_spec_partial σ hχ.1
    have h240 : evalMask χ 240 = 1 := by
      have hm : (240 : ℕ) = basisMask (rightBasis 4) := by
        rw [basisMask_rightBasis4]; rfl
      rw [hm, evalMask_basisMask, hχ.2.1]
    exact extendsMask_updateMask hspec.1 hspec.2 h240
  have equiv :
      {χ : PluckerBasis 4 → ℤˣ // IsDetPosChirotopeCompletion σ χ} ≃
      {χ : PluckerBasis 4 → ℤˣ //
        TargetPred true σ χ ∧ ExtendsMask e₀ (evalMask χ)} :=
    { toFun := fun ⟨χ, hχ⟩ ↦ ⟨χ, hχ, hext χ hχ⟩
      invFun := fun ⟨χ, hχ, _⟩ ↦ ⟨χ, hχ⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr equiv, ← Nat.card_eq_fintype_card]
  exact hcard

/-! ### 4. Safe-Cube Certificates (`CubeCert`) for Lower Bounds (`> 1000`) -/

/-- Binary cube-partition certificate for lower-bounding
`Nat.card {χ // IsValidSignCompletion σ χ}`: each `.done` leaf fixes a list of `(bMask, sign)`
pairs leaving `rem'` unconstrained, so it contributes `2 ^ rem'.length` valid completions. -/
inductive CubeCert where
  /-- Fix `steps`, verify all constraints are permanently satisfied, and count `2 ^ rem'.length`. -/
  | done (steps : List (ℕ × Bool))
  /-- Fix `steps`, then partition on `χ(bMask) = +1` vs. `-1`. -/
  | branch (steps : List (ℕ × Bool)) (bMask : ℕ) (posBranch negBranch : CubeCert)

/-- Check whether `e : MaskEnv` assigns bitmask `m` to `b` (`true ↦ 1`, `false ↦ -1`). -/
@[expose, inline] def maskHasSign (e : MaskEnv) (m : ℕ) (b : Bool) : Bool :=
  if b then e.1.testBit m else e.2.testBit m

/-- Check whether `e` fixes all `17` partial-assignment bases of `σ` (`n = 4`). -/
@[expose] def checkPartialPart4 (σ : EcologySignPattern 4) (e : MaskEnv) : Bool :=
  maskHasSign e (listMask (List.range 4)) (decide ((∏ i : Fin 4, σ.a i) = 1)) &&
  (List.finRange 4).all fun i ↦
    (List.finRange 4).all fun k ↦
      let m := listMask (((List.range 4).filter (· ≠ i.val)) ++ [4 + k.val])
      let s := (-1 : ℤˣ) ^ (3 - i.val) * σ.B i k * ∏ r ∈ Finset.univ.erase i, σ.a r
      maskHasSign e m (decide (s = 1))

/-- Check whether `e` satisfies all feasibility clauses (`n = 4`). -/
@[expose] def checkFeasPart4 (e : MaskEnv) : Bool :=
  (List.finRange 4).all fun i ↦
    (List.finRange 4).any fun j ↦
      let m := listMask (j.val :: ((List.range 4).filter (· ≠ i.val)).map (· + 4))
      maskHasSign e m (i.val % 2 == 0)

/-- Check whether `e` satisfies all stability clauses (`n = 4`). -/
@[expose] def checkStabPart4 (σ : EcologySignPattern 4) (e : MaskEnv) : Bool :=
  (List.finRange 4).all fun i ↦
    (List.sublistsLen i.val (List.range 4)).any fun l ↦
      let m := listMask (l ++ ((List.range 4).filter (· ∉ l)).map (· + 4))
      let prodI : ℤˣ := (List.finRange 4).foldl
        (fun acc r ↦ if r.val ∈ l then acc * σ.a r else acc) 1
      let shuf : ℤˣ := (-1 : ℤˣ) ^ (l.sum + l.length.choose 2)
      maskHasSign e m (decide (shuf * prodI = 1))

/-- Signed pair evaluation under `e : MaskEnv`: returns `some b` if both `b₁, b₂` are fixed. -/
@[expose, inline] def pairSignOpt (e : MaskEnv) (b₁ b₂ : ℕ) (s : Bool) : Option Bool :=
  let o₁ := if e.1.testBit b₁ then some true else if e.2.testBit b₁ then some false else none
  let o₂ := if e.1.testBit b₂ then some true else if e.2.testBit b₂ then some false else none
  match o₁, o₂ with
  | some v₁, some v₂ => some ((v₁ == v₂) == s)
  | _, _ => none

/-- Check that every GP3 triple has at least one fixed `+1` pair and one fixed `-1` pair in `e`. -/
@[expose] def checkGP3Safe4 (e : MaskEnv) : Bool :=
  gp3Chunks4.all fun ch ↦
    ch.all fun t ↦
      let (b₁, b₂, s₁, b₃, b₄, s₂, b₅, b₆, s₃) := t
      let p₁ := pairSignOpt e b₁ b₂ s₁
      let p₂ := pairSignOpt e b₃ b₄ s₂
      let p₃ := pairSignOpt e b₅ b₆ s₃
      (p₁ == some true || p₂ == some true || p₃ == some true) &&
        (p₁ == some false || p₂ == some false || p₃ == some false)

/-- Check that `e` forces every complete extension `posMask` to satisfy
`IsValidSignCompletion σ`. -/
@[expose] def isPartialSafeFast4 (σ : EcologySignPattern 4) (e : MaskEnv) : Bool :=
  checkPartialPart4 σ e && checkFeasPart4 e && checkStabPart4 σ e && checkGP3Safe4 e

private lemma testBit_posMask_of_maskHasSign {e : MaskEnv} {posMask : ℕ}
    (h1 : ∀ m, e.1.testBit m = true → posMask.testBit m = true)
    (h2 : ∀ m, e.2.testBit m = true → posMask.testBit m = false)
    {m : ℕ} {b : Bool} (hm : maskHasSign e m b = true) :
    posMask.testBit m = b := by
  cases b with
  | true => exact h1 m (by simpa [maskHasSign] using hm)
  | false => exact h2 m (by simpa [maskHasSign] using hm)

private lemma pairSignOpt_sound {e : MaskEnv} {posMask : ℕ}
    (h1 : ∀ m, e.1.testBit m = true → posMask.testBit m = true)
    (h2 : ∀ m, e.2.testBit m = true → posMask.testBit m = false)
    {b₁ b₂ : ℕ} {s v : Bool} (hp : pairSignOpt e b₁ b₂ s = some v) :
    ((posMask.testBit b₁ == posMask.testBit b₂) == s) = v := by
  unfold pairSignOpt at hp
  have hv : ∀ b,
      (if e.1.testBit b then some true else if e.2.testBit b then some false else none) =
        some (posMask.testBit b) ∨
      (if e.1.testBit b then some true else if e.2.testBit b then some false else none) = none := by
    intro b
    split_ifs with hb1 hb2
    · left; congr 1; exact (h1 b hb1).symm
    · left; congr 1; exact (h2 b hb2).symm
    · right; rfl
  rcases hv b₁ with hb1 | hb1 <;> rcases hv b₂ with hb2 | hb2 <;>
    simp only [hb1, hb2] at hp
  · simp only [Option.some.injEq] at hp; exact hp
  · cases hp
  · cases hp
  · cases hp

private lemma isValidSignCompletion_of_isPartialSafeFast4 {σ : EcologySignPattern 4}
    {e : MaskEnv} (hsafe : isPartialSafeFast4 σ e = true) {posMask : ℕ}
    (h1 : ∀ m, e.1.testBit m = true → posMask.testBit m = true)
    (h2 : ∀ m, e.2.testBit m = true → posMask.testBit m = false) :
    IsValidSignCompletion σ (chiOfPosMask (n := 4) posMask) := by
  apply checkValidCompletionMaskFast4_sound
  simp only [isPartialSafeFast4, Bool.and_eq_true] at hsafe
  rcases hsafe with ⟨⟨⟨hpart, hfeas⟩, hstab⟩, hgp⟩
  simp only [checkValidCompletionMaskFast4, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · simp only [checkPartialPart4, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
      forall_const] at hpart
    rcases hpart with ⟨hleft, hsr⟩
    simp only [decide_eq_true_eq, List.all_eq_true, List.mem_finRange, forall_const]
    have hunit : ∀ (u : ℤˣ) (b : Bool), b = decide (u = 1) →
        (if b then (1 : ℤˣ) else -1) = u := fun u b hb ↦ by
      rcases Int.units_eq_one_or u with rfl | rfl <;> subst hb <;> rfl
    refine ⟨?_, fun i k ↦ ?_⟩
    · exact (congrArg (if · then (1 : ℤˣ) else -1)
        (testBit_posMask_of_maskHasSign h1 h2 hleft)).trans (hunit _ _ rfl)
    · exact (congrArg (if · then (1 : ℤˣ) else -1)
        (testBit_posMask_of_maskHasSign h1 h2 (hsr i k))).trans (hunit _ _ rfl)
  · simp only [checkFeasPart4, List.all_eq_true, List.any_eq_true, List.mem_finRange,
      forall_const, true_and] at hfeas
    simp only [List.all_eq_true, List.any_eq_true, List.mem_finRange,
      forall_const, true_and, decide_eq_true_eq]
    intro i
    obtain ⟨j, hj⟩ := hfeas i
    refine ⟨j, ?_⟩
    have ht := testBit_posMask_of_maskHasSign h1 h2 hj
    have hpow : (-1 : ℤˣ) ^ i.val = if (i.val % 2 == 0) then 1 else -1 := by
      rw [← Nat.div_add_mod i.val 2, pow_add, pow_mul]
      rcases Nat.mod_two_eq_zero_or_one i.val with hk | hk <;> simp [hk]
    rw [ht, hpow]
    cases i.val % 2 == 0 <;> decide
  · simp only [checkStabPart4, List.all_eq_true, List.any_eq_true, List.mem_finRange,
      forall_const] at hstab
    simp only [List.all_eq_true, List.any_eq_true, List.mem_finRange,
      forall_const, decide_eq_true_eq]
    intro i
    obtain ⟨l, hl, hml⟩ := hstab i
    refine ⟨l, hl, ?_⟩
    rw [testBit_posMask_of_maskHasSign h1 h2 hml]
    set u : ℤˣ := (-1 : ℤˣ) ^ (l.sum + l.length.choose 2) *
      (List.finRange 4).foldl (fun acc r ↦ if r.val ∈ l then acc * σ.a r else acc) 1
    rcases Int.units_eq_one_or u with hu | hu <;> simp [hu]
  · simp only [checkGP3Safe4, checkGP3Fast4, List.all_eq_true] at hgp ⊢
    intro ch hch t ht
    have hsafe_t := hgp ch hch t ht
    rcases t with ⟨b₁, b₂, s₁, b₃, b₄, s₂, b₅, b₆, s₃⟩
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hsafe_t
    rcases hsafe_t with ⟨hp_t, hp_f⟩
    dsimp only [gp3TripleOKFast]
    have hnot : ∀ v1 v2 v3 : Bool, (v1 = true ∨ v2 = true ∨ v3 = true) →
        (v1 = false ∨ v2 = false ∨ v3 = false) → !((v1 == v2) && (v1 == v3)) = true := by decide
    refine hnot _ _ _ ?_ ?_
    · rcases hp_t with (hp1 | hp2) | hp3
      · exact Or.inl (pairSignOpt_sound h1 h2 hp1)
      · exact Or.inr (Or.inl (pairSignOpt_sound h1 h2 hp2))
      · exact Or.inr (Or.inr (pairSignOpt_sound h1 h2 hp3))
    · rcases hp_f with (hf1 | hf2) | hf3
      · exact Or.inl (pairSignOpt_sound h1 h2 hf1)
      · exact Or.inr (Or.inl (pairSignOpt_sound h1 h2 hf2))
      · exact Or.inr (Or.inr (pairSignOpt_sound h1 h2 hf3))

/-- Apply `CubeCert` bit assignments `(m, b)` removing `m` from `rem`. -/
@[expose] def applyCubeSteps (e : MaskEnv) (rem : List ℕ) :
    List (ℕ × Bool) → Option (MaskEnv × List ℕ)
  | [] => some (e, rem)
  | (m, b) :: rest =>
    if m ∈ rem then
      applyCubeSteps (updateMask e m (if b then 1 else -1)) (rem.erase m) rest
    else none

/-- Verifier returning the exact count of valid completions certified by `CubeCert`. -/
@[expose] def verifyCubeCert (σ : EcologySignPattern 4) (e : MaskEnv) (rem : List ℕ) :
    CubeCert → Option ℕ
  | .done steps =>
    match applyCubeSteps e rem steps with
    | some (e', rem') =>
      if isPartialSafeFast4 σ e' then some (2 ^ rem'.length) else none
    | none => none
  | .branch steps bMask posBranch negBranch =>
    match applyCubeSteps e rem steps with
    | some (e', rem') =>
      if bMask ∈ rem' then
        match verifyCubeCert σ (updateMask e' bMask 1) (rem'.erase bMask) posBranch,
              verifyCubeCert σ (updateMask e' bMask (-1)) (rem'.erase bMask) negBranch with
        | some c₁, some c₂ => some (c₁ + c₂)
        | _, _ => none
      else none
    | none => none

/-- Root `CubeCert` verifier starting from `initMaskEnv 4 σ`. -/
@[expose] def verifyCubeCertCount (σ : EcologySignPattern 4) (t : CubeCert) : Option ℕ :=
  let e₀ := initMaskEnv 4 σ
  let rem₀ := allBasesList4.filter fun m ↦ (lookupMask e₀ m).isNone
  if (e₀.1 &&& e₀.2 == 0) && (e₀.1 &&& allBasesMask4 == e₀.1) &&
      (e₀.2 &&& allBasesMask4 == e₀.2) then
    verifyCubeCert σ e₀ rem₀ t
  else none

private structure CubeInv (e : MaskEnv) (rem : List ℕ) : Prop where
  disj : e.Disjoint
  bits1 : e.1 &&& allBasesMask4 = e.1
  bits2 : e.2 &&& allBasesMask4 = e.2
  nodup : rem.Nodup
  sub : ∀ m ∈ rem, m ∈ allBasesList4
  unassigned : ∀ m ∈ rem, lookupMask e m = none

private lemma clearBit_eq (x m : ℕ) :
    clearBit x m = if x.testBit m then x ^^^ (1 <<< m) else x := rfl

private lemma updateMask_eq (e : MaskEnv) (m : ℕ) (s : ℤˣ) :
    updateMask e m s =
      if s = 1 then (e.1 ||| (1 <<< m), clearBit e.2 m)
      else (clearBit e.1 m, e.2 ||| (1 <<< m)) := rfl

private lemma cubeInv_updateMask {e : MaskEnv} {rem : List ℕ} (hinv : CubeInv e rem)
    {m : ℕ} (hm : m ∈ rem) (s : ℤˣ) :
    CubeInv (updateMask e m s) (rem.erase m) := by
  have hm_bit : allBasesMask4.testBit m = true := by
    rw [testBit_allBasesMask4, decide_eq_true (hinv.sub m hm)]
  have hclear_land : ∀ x : ℕ, x &&& allBasesMask4 = x →
      clearBit x m &&& allBasesMask4 = clearBit x m := fun x hx ↦ by
    apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_land]
    by_cases hk : (clearBit x m).testBit k = true
    · have hxk : x.testBit k = true := by
        rw [clearBit_eq] at hk; split_ifs at hk with hxm
        · rw [Nat.testBit_xor, testBit_one_shiftLeft'] at hk
          by_cases hmk : m = k
          · subst hmk; simp [hxm] at hk
          · simpa [hmk] using hk
        · exact hk
      simp [hk, testBit_land_eq_self hx hxk]
    · simp [Bool.eq_false_iff.mpr hk]
  have hlor_land : ∀ x : ℕ, x &&& allBasesMask4 = x →
      (x ||| (1 <<< m)) &&& allBasesMask4 = (x ||| (1 <<< m)) := fun x hx ↦ by
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_land, Nat.testBit_lor, testBit_one_shiftLeft']
    by_cases hmk : m = k
    · subst hmk; simp [hm_bit]
    · have hbit : (x &&& allBasesMask4).testBit k = x.testBit k := congrArg (·.testBit k) hx
      rw [Nat.testBit_land] at hbit; cases hx : x.testBit k <;> simp_all
  refine ⟨maskEnv_disjoint_updateMask hinv.disj m s, ?_, ?_, hinv.nodup.erase m,
    fun k hk ↦ hinv.sub k (List.mem_of_mem_erase hk), fun k hk ↦ ?_⟩
  · rw [updateMask_eq]; split_ifs
    · exact hlor_land e.1 hinv.bits1
    · exact hclear_land e.1 hinv.bits1
  · rw [updateMask_eq]; split_ifs
    · exact hclear_land e.2 hinv.bits2
    · exact hlor_land e.2 hinv.bits2
  · have hne : k ≠ m := (List.Nodup.mem_erase_iff hinv.nodup).mp hk |>.1
    rw [lookupMask_updateMask hinv.disj]
    simp [hne, hinv.unassigned k (List.mem_of_mem_erase hk)]

private lemma extendsMask_updateMask_of_unassigned {e : MaskEnv} (hd : e.Disjoint)
    {m : ℕ} (hun : lookupMask e m = none) (s : ℤˣ) {f : ℕ → ℤˣ}
    (hf : ExtendsMask (updateMask e m s) f) : ExtendsMask e f := by
  intro k v hk
  apply hf k v
  rw [lookupMask_updateMask hd]
  split_ifs with hkm
  · subst hkm; rw [hk] at hun; cases hun
  · exact hk

private lemma applyCubeSteps_spec :
    ∀ (steps : List (ℕ × Bool)) (e : MaskEnv) (rem : List ℕ) (e' : MaskEnv) (rem' : List ℕ),
      CubeInv e rem →
      applyCubeSteps e rem steps = some (e', rem') →
      CubeInv e' rem' ∧ ∀ f : ℕ → ℤˣ, ExtendsMask e' f → ExtendsMask e f
  | [], e, rem, e', rem', hinv, h => by
    simp only [applyCubeSteps, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨hinv, fun _ hf ↦ hf⟩
  | (m, b) :: rest, e, rem, e', rem', hinv, h => by
    simp only [applyCubeSteps] at h
    by_cases hm : m ∈ rem
    · simp only [hm, ↓reduceIte] at h
      obtain ⟨hinv', hext⟩ := applyCubeSteps_spec rest _ _ e' rem'
        (cubeInv_updateMask hinv hm (if b then 1 else -1)) h
      exact ⟨hinv', fun f hf ↦
        extendsMask_updateMask_of_unassigned hinv.disj (hinv.unassigned m hm) _ (hext f hf)⟩
    · simp only [hm, ↓reduceIte] at h; cases h

private def buildCubePosMask (e1 : ℕ) (rem : List ℕ) (f : {m : ℕ // m ∈ rem} → Bool) : ℕ :=
  allBasesList4.foldl (fun acc m ↦
    let b := if h : m ∈ rem then f ⟨m, h⟩ else e1.testBit m
    if b then acc ||| (1 <<< m) else acc) 0

private lemma testBit_buildCubePosMask (e1 : ℕ) (rem : List ℕ)
    (f : {m : ℕ // m ∈ rem} → Bool) (k : ℕ) :
    (buildCubePosMask e1 rem f).testBit k =
      (decide (k ∈ allBasesList4) && if h : k ∈ rem then f ⟨k, h⟩ else e1.testBit k) := by
  unfold buildCubePosMask
  rw [testBit_foldl_setBits (fun m ↦ if h : m ∈ rem then f ⟨m, h⟩ else e1.testBit m)
    allBasesList4 0 k]
  simp

private lemma verifyCubeCert_card (σ : EcologySignPattern 4) :
    ∀ (t : CubeCert) (e : MaskEnv) (rem : List ℕ) (c : ℕ),
      CubeInv e rem →
      verifyCubeCert σ e rem t = some c →
      c ≤ Nat.card {χ : PluckerBasis 4 → ℤˣ //
        IsValidSignCompletion σ χ ∧ ExtendsMask e (evalMask χ)}
  | .done steps, e, rem, c, hinv, h => by
    classical
    simp only [verifyCubeCert] at h
    cases ha : applyCubeSteps e rem steps with
    | none => simp [ha] at h
    | some p =>
      rcases p with ⟨e', rem'⟩
      simp only [ha] at h
      split_ifs at h with hsafe
      simp only [Option.some.injEq] at h; subst h
      obtain ⟨hinv', hext⟩ := applyCubeSteps_spec steps e rem e' rem' hinv ha
      let g : ({m : ℕ // m ∈ rem'} → Bool) →
          {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion σ χ ∧ ExtendsMask e (evalMask χ)} :=
        fun f ↦
          let posMask := buildCubePosMask e'.1 rem' f
          have h1 : ∀ m, e'.1.testBit m = true → posMask.testBit m = true := fun m hm ↦ by
            have hm_base : m ∈ allBasesList4 := by
              simpa [testBit_allBasesMask4] using testBit_land_eq_self hinv'.bits1 hm
            have hm_nrem : m ∉ rem' := fun hr ↦ by
              have hl := hinv'.unassigned m hr; simp [lookupMask_eq, hm] at hl
            simp [posMask, testBit_buildCubePosMask, hm_base, hm_nrem, hm]
          have h2 : ∀ m, e'.2.testBit m = true → posMask.testBit m = false := fun m hm ↦ by
            have h1f : e'.1.testBit m = false := by
              have hbit := congrArg (·.testBit m) hinv'.disj
              rw [Nat.testBit_land, hm, Bool.and_true] at hbit; simpa using hbit
            have hm_nrem : m ∉ rem' := fun hr ↦ by
              have hl := hinv'.unassigned m hr; simp [lookupMask_eq, h1f, hm] at hl
            simp [posMask, testBit_buildCubePosMask, hm_nrem, h1f]
          have hval : IsValidSignCompletion σ (chiOfPosMask (n := 4) posMask) :=
            isValidSignCompletion_of_isPartialSafeFast4 hsafe h1 h2
          have he'_ext : ExtendsMask e' (evalMask (chiOfPosMask (n := 4) posMask)) := by
            intro m s hs
            rw [lookupMask_eq] at hs
            split_ifs at hs with hm1 hm2
            · simp only [Option.some.injEq] at hs; subst hs
              have hm_base : m ∈ allBasesList4 := by
                simpa [testBit_allBasesMask4] using testBit_land_eq_self hinv'.bits1 hm1
              obtain ⟨S, rfl⟩ := exists_basisMask_eq_of_mem_allBasesList4 hm_base
              rw [evalMask_basisMask, chiOfPosMask_eq, h1 _ hm1]; rfl
            · simp only [Option.some.injEq] at hs; subst hs
              have hm_base : m ∈ allBasesList4 := by
                simpa [testBit_allBasesMask4] using testBit_land_eq_self hinv'.bits2 hm2
              obtain ⟨S, rfl⟩ := exists_basisMask_eq_of_mem_allBasesList4 hm_base
              rw [evalMask_basisMask, chiOfPosMask_eq, h2 _ hm2]; rfl
          ⟨chiOfPosMask (n := 4) posMask, hval, hext _ he'_ext⟩
      have hginj : Function.Injective g := by
        intro f₁ f₂ hfg; funext ⟨m, hm⟩
        obtain ⟨S, hS⟩ := exists_basisMask_eq_of_mem_allBasesList4 (hinv'.sub m hm)
        have hpt := congrFun (congrArg Subtype.val hfg) S
        dsimp only [g] at hpt
        rw [chiOfPosMask_eq, chiOfPosMask_eq, hS, testBit_buildCubePosMask,
          testBit_buildCubePosMask, decide_eq_true (hinv'.sub m hm), Bool.true_and,
          Bool.true_and] at hpt
        simp only [hm, ↓reduceDIte] at hpt
        cases hf1 : f₁ ⟨m, hm⟩ <;> cases hf2 : f₂ ⟨m, hm⟩ <;> simp_all
      have hle := Fintype.card_le_of_injective g hginj
      have heq_sub : {m : ℕ // m ∈ rem'} ≃ {m : ℕ // m ∈ rem'.toFinset} :=
        Equiv.subtypeEquivRight fun _ ↦ List.mem_toFinset.symm
      have hpow : Fintype.card ({m : ℕ // m ∈ rem'} → Bool) = 2 ^ rem'.length := by
        rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_congr heq_sub, Fintype.card_coe,
          List.toFinset_card_of_nodup hinv'.nodup]
      rw [Nat.card_eq_fintype_card, ← hpow]; exact hle
  | .branch steps bMask posBranch negBranch, e, rem, c, hinv, h => by
    classical
    simp only [verifyCubeCert] at h
    cases ha : applyCubeSteps e rem steps with
    | none => simp [ha] at h
    | some p =>
      rcases p with ⟨e', rem'⟩
      simp only [ha] at h
      split_ifs at h with hb
      cases hp : verifyCubeCert σ (updateMask e' bMask 1) (rem'.erase bMask) posBranch with
      | none => simp [hp] at h
      | some c₁ =>
        cases hn : verifyCubeCert σ (updateMask e' bMask (-1)) (rem'.erase bMask) negBranch with
        | none => simp [hp, hn] at h
        | some c₂ =>
          simp only [hp, hn, Option.some.injEq] at h; subst h
          obtain ⟨hinv', hext⟩ := applyCubeSteps_spec steps e rem e' rem' hinv ha
          have ih₁ := verifyCubeCert_card σ posBranch _ _ c₁ (cubeInv_updateMask hinv' hb 1) hp
          have ih₂ := verifyCubeCert_card σ negBranch _ _ c₂
            (cubeInv_updateMask hinv' hb (-1)) hn
          let emb :
              ({χ : PluckerBasis 4 → ℤˣ //
                  IsValidSignCompletion σ χ ∧
                    ExtendsMask (updateMask e' bMask 1) (evalMask χ)} ⊕
               {χ : PluckerBasis 4 → ℤˣ //
                  IsValidSignCompletion σ χ ∧
                    ExtendsMask (updateMask e' bMask (-1)) (evalMask χ)}) →
              {χ : PluckerBasis 4 → ℤˣ //
                IsValidSignCompletion σ χ ∧ ExtendsMask e (evalMask χ)} :=
            Sum.elim
              (fun ⟨χ, hχ, he⟩ ↦ ⟨χ, hχ, hext _
                (extendsMask_updateMask_of_unassigned hinv'.disj (hinv'.unassigned bMask hb)
                  1 he)⟩)
              (fun ⟨χ, hχ, he⟩ ↦ ⟨χ, hχ, hext _
                (extendsMask_updateMask_of_unassigned hinv'.disj (hinv'.unassigned bMask hb)
                  (-1) he)⟩)
          have hemb_inj : Function.Injective emb := by
            intro x y hxy
            cases x with
            | inl x =>
              cases y with
              | inl y => exact congrArg Sum.inl (Subtype.ext (congrArg (·.1) hxy))
              | inr y =>
                have hx1 := x.2.2 bMask 1 (by rw [lookupMask_updateMask hinv'.disj]; simp)
                have hy1 := y.2.2 bMask (-1) (by rw [lookupMask_updateMask hinv'.disj]; simp)
                have hval : x.1 = y.1 := congrArg (·.1) hxy
                rw [hval, hy1] at hx1; exact absurd hx1 (by decide)
            | inr x =>
              cases y with
              | inl y =>
                have hx1 := x.2.2 bMask (-1) (by rw [lookupMask_updateMask hinv'.disj]; simp)
                have hy1 := y.2.2 bMask 1 (by rw [lookupMask_updateMask hinv'.disj]; simp)
                have hval : x.1 = y.1 := congrArg (·.1) hxy
                rw [hval, hy1] at hx1; exact absurd hx1 (by decide)
              | inr y => exact congrArg Sum.inr (Subtype.ext (congrArg (·.1) hxy))
          have hle := Fintype.card_le_of_injective emb hemb_inj
          rw [Fintype.card_sum, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
            ← Nat.card_eq_fintype_card] at hle
          omega

private lemma allBasesList4_nodup : allBasesList4.Nodup := by decide

theorem le_natCard_validSignCompletion_of_verifyCubeCertCount
    (σ : EcologySignPattern 4) (t : CubeCert) {c : ℕ}
    (h : verifyCubeCertCount σ t = some c) :
    c ≤ Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion σ χ} := by
  classical
  simp only [verifyCubeCertCount, Bool.and_eq_true, beq_iff_eq] at h
  split_ifs at h with hcond
  rcases hcond with ⟨⟨hd, hb1⟩, hb2⟩
  let e₀ := initMaskEnv 4 σ
  let rem₀ := allBasesList4.filter fun m ↦ (lookupMask e₀ m).isNone
  have hinv : CubeInv e₀ rem₀ :=
    ⟨hd, hb1, hb2, allBasesList4_nodup.filter _,
      fun _ hm ↦ (List.mem_filter.mp hm).1,
      fun _ hm ↦ Option.isNone_iff_eq_none.mp (List.mem_filter.mp hm).2⟩
  have hle := verifyCubeCert_card σ t e₀ rem₀ c hinv h
  have equiv :
      {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion σ χ} ≃
      {χ : PluckerBasis 4 → ℤˣ //
        IsValidSignCompletion σ χ ∧ ExtendsMask e₀ (evalMask χ)} :=
    { toFun := fun ⟨χ, hχ⟩ ↦ ⟨χ, hχ, (initMaskEnv_spec_partial σ hχ.1).2⟩
      invFun := fun ⟨χ, hχ, _⟩ ↦ ⟨χ, hχ⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_congr equiv, ← Nat.card_eq_fintype_card]
  exact hle

end Papers.arxiv_2509_00165

