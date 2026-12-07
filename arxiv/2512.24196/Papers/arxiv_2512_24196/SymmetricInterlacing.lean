module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yijie Lin, "On the 1-leg Donaldson-Thomas
   $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex", arXiv:2512.24196, https://arxiv.org/abs/2512.24196.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_24196.RestrictedConfigs
public import PaperLib.AlgebraicGeometry.DonaldsonThomas.InterlacingMaya

/-!
# Symmetric Interlacing Uniqueness for Staircase Partitions

Formalization of Sections 3.2 and 3.3 (together with Remark 4.9) of Yijie Lin, *On the 1-leg
Donaldson-Thomas $\mathbb{Z}_2\times\mathbb{Z}_2$-vertex* (`arXiv:2512.24196v2`), proved under
standard Lean axioms.

We compute the shift counters $\varepsilon_1,\varepsilon_2,\varepsilon_3,\varepsilon_4$, their
asymptotic limits $\varepsilon_k(\nu;+\infty)$, and the corner bounds $\rho_1(\nu),\rho_2(\nu)$ on
staircase Young diagrams $\nu = (m, m-1, \dots, 2, 1)$; establish the even-slice, odd-slice, and
full $l$-shifted grid-complement symmetry identities for staircase partitions and uniform grids
$\widetilde{\mathcal{T}}_k(l), \mathcal{T}_k(l)$ (together with the asymmetric counterexample
$\widetilde{\mathcal{R}}_k(l_1, l_2) \neq \mathcal{R}_k(l_1, l_2)$ when $l_1 \neq l_2$); and prove
the four-step converse showing that $\widetilde{\bm{\wp}}_\pi(\nu, l) = \bm{\wp}_\pi(\nu, l)$ for
all pyramid partitions $\pi \in \mathfrak{P}$ (or equality of the configuration classes
$\mathfrak{RP}_+(\nu, l) = \mathfrak{RP}_-(\nu, l)$) holds if and only if $\nu$ is a staircase
partition $(m, m-1, \dots, 2, 1)$.

## Source correspondence

- `\label{even-symmetry}` (Lemma 3.18): `iUnion_antiDiagGridCompl_two_mul_staircase`,
  `iUnion_antiDiagGridComplL_two_mul_staircase`.
- `\label{odd-symmetry}` (Lemma 3.19): `iUnion_antiDiagGridCompl_two_mul_sub_one_staircase`,
  `iUnion_antiDiagGridComplL_two_mul_sub_one_staircase`.
- `\label{even-odd-symmetry}` (Lemma 3.20): `iUnion_antiDiagGridCompl_staircase`.
- `\label{symmetric-interlacing}` (Lemma 3.21): `antiDiagRPC_staircase_eq_diagRPC`,
  `rpcClassPlus_staircase_eq_rpcClassMinus`,
  `hasSymmetricInterlacing_of_mem_rpcClassPlus_staircase`.
- `\label{symmetric-step1}` (Lemma 3.22): `rho1_eq_rho2_and_pos_of_even_compl_eq`.
- `\label{symmetric-step2}` (Lemma 3.23): `epsInf_dichotomy_of_even_compl_eq`.
- `\label{symmetric-step3}` (Lemma 3.24): `eps_initial_dichotomy_of_even_compl_eq`.
- `\label{symmetric-step4}` (Lemma 3.25) & Remark 3.26: `eps_step_dichotomy_of_even_compl_eq`,
  `eps_step_dichotomy_at_of_even_compl_eq`, `iUnion_antiDiagGridCompl_two_mul_sub_one_of_two_mul`.
- `\label{odd-symmetry1}` & `\label{even-symmetry1}` (Eqs. (24)–(25)):
  `odd_staircase_characterization_tfae`, `even_staircase_characterization_tfae`.
- `\label{unique symmetric interlacing}` (Proposition 3.27) & Remark 3.28:
  `forall_antiDiagRPC_eq_diagRPC_iff_staircase_pos`, `forall_antiDiagRPC_eq_diagRPC_iff_staircase`.
- `\label{l-even-odd-symmetry}` (Lemma 3.29) & Remark 3.30: `antiDiagGridT`, `diagGridT`,
  `iUnion_antiDiagGridComplT`, `antiDiagGridR`, `diagGridR`, `iUnion_antiDiagGridComplR_ne`.
- `\label{generalized-even-odd-symmetry}` (Lemma 3.35): `iUnion_antiDiagGridComplL_staircase`.
- `\label{generalized-unique symmetric interlacing}` (Proposition 3.36) &
  `\label{generalize-uniqueness}` (Remark 3.37):
  `forall_antiDiagRPCL_eq_diagRPCL_iff_staircase`, `rpcClassPlusL_eq_rpcClassMinusL_iff_staircase`,
  `symmetricInterlacing_staircase_tfae`.
- `\label{RPC+---RPC-}` (Remark 4.9): `rpcClassPlus_ne_rpcClassMinus_of_forall_ne_staircase`,
  `rpcClassPlusL_ne_rpcClassMinusL_of_forall_ne_staircase`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2512_24196

open scoped BigOperators

/-! ### 1. Explicit shift counters on staircase Young diagrams -/

/-- The height-$0$ staircase Young diagram coincides with $\emptyset$ (`⊥`). -/
theorem staircase_zero_eq_bot : YoungDiagram.staircase 0 = ⊥ :=
  YoungDiagram.rowLen_injective (funext fun i ↦ by
    rw [YoungDiagram.rowLen_staircase, YoungDiagram.rowLen_bot]; omega)

/-- A staircase Young diagram `YoungDiagram.staircase m` is empty if and only if `m = 0`. -/
theorem staircase_eq_bot_iff (m : ℕ) : YoungDiagram.staircase m = ⊥ ↔ m = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ staircase_zero_eq_bot⟩
  have hrow := congrArg (fun ν : YoungDiagram ↦ ν.rowLen 0) h
  rw [YoungDiagram.rowLen_staircase, YoungDiagram.rowLen_bot] at hrow; omega

/-- A staircase Young diagram `YoungDiagram.staircase m` is nonempty if and only if `1 ≤ m`. -/
theorem staircase_ne_bot_iff (m : ℕ) : YoungDiagram.staircase m ≠ ⊥ ↔ 1 ≤ m := by
  rw [ne_eq, staircase_eq_bot_iff]; omega

private lemma sum_Icc_zero_boole_lt (r : ℕ) (i : ℤ) :
    (∑ t ∈ Finset.Icc (0 : ℤ) i, if t < (r : ℤ) then (1 : ℕ) else 0) = min r (i + 1).toNat := by
  rw [Finset.sum_boole, Nat.cast_id]
  have hset : (Finset.Icc (0 : ℤ) i).filter (· < (r : ℤ)) =
      Finset.Ico (0 : ℤ) (min (i + 1) (r : ℤ)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hset, Int.card_Ico]; omega

private lemma sum_Icc_one_boole_le (r : ℕ) (j : ℤ) :
    (∑ t ∈ Finset.Icc (1 : ℤ) j, if t ≤ (r : ℤ) then (1 : ℕ) else 0) = min r j.toNat := by
  rw [Finset.sum_boole, Nat.cast_id]
  have hset : (Finset.Icc (1 : ℤ) j).filter (· ≤ (r : ℤ)) =
      Finset.Ico (1 : ℤ) (min (j + 1) ((r : ℤ) + 1)) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hset, Int.card_Ico]; omega

private lemma varrho_eq (ν : YoungDiagram) :
    varrho ν = max (ν.transpose.rowLen 0) (ν.transpose.colLen 0) + 1 := rfl
private lemma eps1_eq_sum (ν : YoungDiagram) (i : ℤ) :
    eps1 ν i = ∑ t ∈ Finset.Icc 0 i, ((ν.transpose.edgeSeq (2 * t) + 1) / 2).toNat := rfl
private lemma eps2_eq_sum (ν : YoungDiagram) (i : ℤ) :
    eps2 ν i = ∑ t ∈ Finset.Icc 0 i, ((ν.transpose.edgeSeq (2 * t + 1) + 1) / 2).toNat := rfl
private lemma eps3_eq_sum (ν : YoungDiagram) (j : ℤ) :
    eps3 ν j = ∑ t ∈ Finset.Icc 1 j, ((1 - ν.transpose.edgeSeq (-2 * t)) / 2).toNat := rfl
private lemma eps4_eq_sum (ν : YoungDiagram) (j : ℤ) :
    eps4 ν j = ∑ t ∈ Finset.Icc 1 j, ((1 - ν.transpose.edgeSeq (-2 * t + 1)) / 2).toNat := rfl
private lemma eps1Inf_eq (ν : YoungDiagram) : eps1Inf ν = eps1 ν (varrho ν) := rfl
private lemma eps2Inf_eq (ν : YoungDiagram) : eps2Inf ν = eps2 ν (varrho ν) := rfl
private lemma eps3Inf_eq (ν : YoungDiagram) : eps3Inf ν = eps3 ν (varrho ν) := rfl
private lemma eps4Inf_eq (ν : YoungDiagram) : eps4Inf ν = eps4 ν (varrho ν) := rfl
private lemma rho1_eq (ν : YoungDiagram) : rho1 ν = max (eps2Inf ν) (eps4Inf ν) := rfl
private lemma rho2_eq (ν : YoungDiagram) : rho2 ν = max (eps1Inf ν) (eps3Inf ν) := rfl
private lemma le_varrho_staircase (m : ℕ) : m ≤ varrho (YoungDiagram.staircase m) := by
  have hrow : (YoungDiagram.staircase m).transpose.rowLen 0 = m := by
    rw [YoungDiagram.staircase_transpose, YoungDiagram.rowLen_staircase]; omega
  rw [varrho_eq, hrow]; have := le_max_left m ((YoungDiagram.staircase m).transpose.colLen 0); omega
/-- Evaluation of $\varepsilon_1(\nu; i)$ on an even staircase $\nu = (2r, \dots, 1)$. -/
theorem eps1_staircase_two_mul (r : ℕ) (i : ℤ) : eps1 (YoungDiagram.staircase (2 * r)) i = 0 :=
  Finset.sum_eq_zero fun _ ht ↦ by
    have := (Finset.mem_Icc.mp ht).1; rw [YoungDiagram.staircase_transpose]
    rw [YoungDiagram.edgeSeq_staircase]; split_ifs <;> push_cast at * <;> omega
/-- Evaluation of $\varepsilon_2(\nu; i)$ on an even staircase $\nu = (2r, \dots, 1)$. -/
theorem eps2_staircase_two_mul (r : ℕ) (i : ℤ) :
    eps2 (YoungDiagram.staircase (2 * r)) i = min r (i + 1).toNat := by
  rw [eps2_eq_sum, YoungDiagram.staircase_transpose, ← sum_Icc_zero_boole_lt r i]
  refine Finset.sum_congr rfl fun _ ht ↦ ?_
  have := (Finset.mem_Icc.mp ht).1; rw [YoungDiagram.edgeSeq_staircase]
  split_ifs <;> push_cast at * <;> omega
/-- Evaluation of $\varepsilon_3(\nu; j)$ on an even staircase $\nu = (2r, \dots, 1)$. -/
theorem eps3_staircase_two_mul (r : ℕ) (j : ℤ) :
    eps3 (YoungDiagram.staircase (2 * r)) j = min r j.toNat := by
  rw [eps3_eq_sum, YoungDiagram.staircase_transpose, ← sum_Icc_one_boole_le r j]
  refine Finset.sum_congr rfl fun _ ht ↦ ?_
  have := (Finset.mem_Icc.mp ht).1; rw [YoungDiagram.edgeSeq_staircase]
  split_ifs <;> push_cast at * <;> omega
/-- Evaluation of $\varepsilon_4(\nu; j)$ on an even staircase $\nu = (2r, \dots, 1)$. -/
theorem eps4_staircase_two_mul (r : ℕ) (j : ℤ) : eps4 (YoungDiagram.staircase (2 * r)) j = 0 :=
  Finset.sum_eq_zero fun _ ht ↦ by
    have := (Finset.mem_Icc.mp ht).1; rw [YoungDiagram.staircase_transpose]
    rw [YoungDiagram.edgeSeq_staircase]; split_ifs <;> push_cast at * <;> omega
/-- Asymptotic counter $\varepsilon_1(\nu; +\infty) = 0$ for $\nu = (2r, \dots, 1)$. -/
theorem eps1Inf_staircase_two_mul (r : ℕ) : eps1Inf (YoungDiagram.staircase (2 * r)) = 0 :=
  eps1_staircase_two_mul r _
/-- Asymptotic counter $\varepsilon_2(\nu; +\infty) = r$ for $\nu = (2r, \dots, 1)$. -/
theorem eps2Inf_staircase_two_mul (r : ℕ) : eps2Inf (YoungDiagram.staircase (2 * r)) = r := by
  rw [eps2Inf_eq, eps2_staircase_two_mul]; have := le_varrho_staircase (2 * r); omega
/-- Asymptotic counter $\varepsilon_3(\nu; +\infty) = r$ for $\nu = (2r, \dots, 1)$. -/
theorem eps3Inf_staircase_two_mul (r : ℕ) : eps3Inf (YoungDiagram.staircase (2 * r)) = r := by
  rw [eps3Inf_eq, eps3_staircase_two_mul]; have := le_varrho_staircase (2 * r); omega
/-- Asymptotic counter $\varepsilon_4(\nu; +\infty) = 0$ for $\nu = (2r, \dots, 1)$. -/
theorem eps4Inf_staircase_two_mul (r : ℕ) : eps4Inf (YoungDiagram.staircase (2 * r)) = 0 :=
  eps4_staircase_two_mul r _
/-- Row-shift bound $\rho_1(\nu) = r$ for an even staircase $\nu = (2r, \dots, 1)$. -/
theorem rho1_staircase_two_mul (r : ℕ) : rho1 (YoungDiagram.staircase (2 * r)) = r := by
  rw [rho1_eq, eps2Inf_staircase_two_mul, eps4Inf_staircase_two_mul]; omega
/-- Column-shift bound $\rho_2(\nu) = r$ for an even staircase $\nu = (2r, \dots, 1)$. -/
theorem rho2_staircase_two_mul (r : ℕ) : rho2 (YoungDiagram.staircase (2 * r)) = r := by
  rw [rho2_eq, eps1Inf_staircase_two_mul, eps3Inf_staircase_two_mul]; omega
/-- Evaluation of $\varepsilon_1(\nu; i)$ on an odd staircase $\nu = (2r + 1, \dots, 1)$. -/
theorem eps1_staircase_two_mul_add_one (r : ℕ) (i : ℤ) :
    eps1 (YoungDiagram.staircase (2 * r + 1)) i = min (r + 1) (i + 1).toNat := by
  rw [eps1_eq_sum, YoungDiagram.staircase_transpose, ← sum_Icc_zero_boole_lt (r + 1) i]
  refine Finset.sum_congr rfl fun _ ht ↦ ?_
  have := (Finset.mem_Icc.mp ht).1; rw [YoungDiagram.edgeSeq_staircase]
  split_ifs <;> push_cast at * <;> omega
/-- Evaluation of $\varepsilon_2(\nu; i)$ on an odd staircase $\nu = (2r + 1, \dots, 1)$. -/
theorem eps2_staircase_two_mul_add_one (r : ℕ) (i : ℤ) :
    eps2 (YoungDiagram.staircase (2 * r + 1)) i = 0 :=
  Finset.sum_eq_zero fun _ ht ↦ by
    have := (Finset.mem_Icc.mp ht).1; rw [YoungDiagram.staircase_transpose]
    rw [YoungDiagram.edgeSeq_staircase]; split_ifs <;> push_cast at * <;> omega
/-- Evaluation of $\varepsilon_3(\nu; j)$ on an odd staircase $\nu = (2r + 1, \dots, 1)$. -/
theorem eps3_staircase_two_mul_add_one (r : ℕ) (j : ℤ) :
    eps3 (YoungDiagram.staircase (2 * r + 1)) j = 0 :=
  Finset.sum_eq_zero fun _ ht ↦ by
    have := (Finset.mem_Icc.mp ht).1; rw [YoungDiagram.staircase_transpose]
    rw [YoungDiagram.edgeSeq_staircase]; split_ifs <;> push_cast at * <;> omega
/-- Evaluation of $\varepsilon_4(\nu; j)$ on an odd staircase $\nu = (2r + 1, \dots, 1)$. -/
theorem eps4_staircase_two_mul_add_one (r : ℕ) (j : ℤ) :
    eps4 (YoungDiagram.staircase (2 * r + 1)) j = min (r + 1) j.toNat := by
  rw [eps4_eq_sum, YoungDiagram.staircase_transpose, ← sum_Icc_one_boole_le (r + 1) j]
  refine Finset.sum_congr rfl fun _ ht ↦ ?_
  have := (Finset.mem_Icc.mp ht).1; rw [YoungDiagram.edgeSeq_staircase]
  split_ifs <;> push_cast at * <;> omega
/-- Asymptotic counter $\varepsilon_1(\nu; +\infty) = r + 1$ for $\nu = (2r + 1, \dots, 1)$. -/
theorem eps1Inf_staircase_two_mul_add_one (r : ℕ) :
    eps1Inf (YoungDiagram.staircase (2 * r + 1)) = r + 1 := by
  rw [eps1Inf_eq, eps1_staircase_two_mul_add_one]; have := le_varrho_staircase (2 * r + 1); omega
/-- Asymptotic counter $\varepsilon_2(\nu; +\infty) = 0$ for $\nu = (2r + 1, \dots, 1)$. -/
theorem eps2Inf_staircase_two_mul_add_one (r : ℕ) :
    eps2Inf (YoungDiagram.staircase (2 * r + 1)) = 0 := eps2_staircase_two_mul_add_one r _
/-- Asymptotic counter $\varepsilon_3(\nu; +\infty) = 0$ for $\nu = (2r + 1, \dots, 1)$. -/
theorem eps3Inf_staircase_two_mul_add_one (r : ℕ) :
    eps3Inf (YoungDiagram.staircase (2 * r + 1)) = 0 := eps3_staircase_two_mul_add_one r _
/-- Asymptotic counter $\varepsilon_4(\nu; +\infty) = r + 1$ for $\nu = (2r + 1, \dots, 1)$. -/
theorem eps4Inf_staircase_two_mul_add_one (r : ℕ) :
    eps4Inf (YoungDiagram.staircase (2 * r + 1)) = r + 1 := by
  rw [eps4Inf_eq, eps4_staircase_two_mul_add_one]; have := le_varrho_staircase (2 * r + 1); omega
/-- Row-shift bound $\rho_1(\nu) = r + 1$ for an odd staircase $\nu = (2r + 1, \dots, 1)$. -/
theorem rho1_staircase_two_mul_add_one (r : ℕ) :
    rho1 (YoungDiagram.staircase (2 * r + 1)) = r + 1 := by
  rw [rho1_eq, eps2Inf_staircase_two_mul_add_one, eps4Inf_staircase_two_mul_add_one]; omega
/-- Column-shift bound $\rho_2(\nu) = r + 1$ for an odd staircase $\nu = (2r + 1, \dots, 1)$. -/
theorem rho2_staircase_two_mul_add_one (r : ℕ) :
    rho2 (YoungDiagram.staircase (2 * r + 1)) = r + 1 := by
  rw [rho2_eq, eps1Inf_staircase_two_mul_add_one, eps3Inf_staircase_two_mul_add_one]; omega

/-- Unified closed formula for $\varepsilon_1(\nu; i)$ on any staircase $\nu = (m, \dots, 1)$. -/
theorem eps1_staircase (m : ℕ) (i : ℤ) : eps1 (YoungDiagram.staircase m) i =
    if m % 2 = 0 then 0 else min ((m + 1) / 2) (i + 1).toNat := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩ <;>
    [rw [eps1_staircase_two_mul]; rw [eps1_staircase_two_mul_add_one]] <;> (split_ifs <;> omega)
/-- Unified closed formula for $\varepsilon_2(\nu; i)$ on any staircase $\nu = (m, \dots, 1)$. -/
theorem eps2_staircase (m : ℕ) (i : ℤ) : eps2 (YoungDiagram.staircase m) i =
    if m % 2 = 0 then min (m / 2) (i + 1).toNat else 0 := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩ <;>
    [rw [eps2_staircase_two_mul]; rw [eps2_staircase_two_mul_add_one]] <;> (split_ifs <;> omega)
/-- Unified closed formula for $\varepsilon_3(\nu; j)$ on any staircase $\nu = (m, \dots, 1)$. -/
theorem eps3_staircase (m : ℕ) (j : ℤ) : eps3 (YoungDiagram.staircase m) j =
    if m % 2 = 0 then min (m / 2) j.toNat else 0 := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩ <;>
    [rw [eps3_staircase_two_mul]; rw [eps3_staircase_two_mul_add_one]] <;> (split_ifs <;> omega)
/-- Unified closed formula for $\varepsilon_4(\nu; j)$ on any staircase $\nu = (m, \dots, 1)$. -/
theorem eps4_staircase (m : ℕ) (j : ℤ) : eps4 (YoungDiagram.staircase m) j =
    if m % 2 = 0 then 0 else min ((m + 1) / 2) j.toNat := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩ <;>
    [rw [eps4_staircase_two_mul]; rw [eps4_staircase_two_mul_add_one]] <;> (split_ifs <;> omega)
/-- Unified closed formula for $\varepsilon_1(\nu; +\infty)$ on $\nu = (m, \dots, 1)$. -/
theorem eps1Inf_staircase (m : ℕ) :
    eps1Inf (YoungDiagram.staircase m) = if m % 2 = 0 then 0 else (m + 1) / 2 := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩ <;>
    [rw [eps1Inf_staircase_two_mul]; rw [eps1Inf_staircase_two_mul_add_one]] <;> (split_ifs<;>omega)
/-- Unified closed formula for $\varepsilon_2(\nu; +\infty)$ on $\nu = (m, \dots, 1)$. -/
theorem eps2Inf_staircase (m : ℕ) :
    eps2Inf (YoungDiagram.staircase m) = if m % 2 = 0 then m / 2 else 0 := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩ <;>
    [rw [eps2Inf_staircase_two_mul]; rw [eps2Inf_staircase_two_mul_add_one]] <;> (split_ifs<;>omega)
/-- Unified closed formula for $\varepsilon_3(\nu; +\infty)$ on $\nu = (m, \dots, 1)$. -/
theorem eps3Inf_staircase (m : ℕ) :
    eps3Inf (YoungDiagram.staircase m) = if m % 2 = 0 then m / 2 else 0 := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩ <;>
    [rw [eps3Inf_staircase_two_mul]; rw [eps3Inf_staircase_two_mul_add_one]] <;> (split_ifs<;>omega)
/-- Unified closed formula for $\varepsilon_4(\nu; +\infty)$ on $\nu = (m, \dots, 1)$. -/
theorem eps4Inf_staircase (m : ℕ) :
    eps4Inf (YoungDiagram.staircase m) = if m % 2 = 0 then 0 else (m + 1) / 2 := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩ <;>
    [rw [eps4Inf_staircase_two_mul]; rw [eps4Inf_staircase_two_mul_add_one]] <;> (split_ifs<;>omega)
/-- Row-shift bound $\rho_1(\nu) = \lfloor (m + 1) / 2 \rfloor$ for $\nu = (m, \dots, 1)$. -/
theorem rho1_staircase (m : ℕ) : rho1 (YoungDiagram.staircase m) = (m + 1) / 2 := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩ <;>
    [rw [rho1_staircase_two_mul]; rw [rho1_staircase_two_mul_add_one]] <;> omega
/-- Column-shift bound $\rho_2(\nu) = \lfloor (m + 1) / 2 \rfloor$ for $\nu = (m, \dots, 1)$. -/
theorem rho2_staircase (m : ℕ) : rho2 (YoungDiagram.staircase m) = (m + 1) / 2 := by
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩ <;>
    [rw [rho2_staircase_two_mul]; rw [rho2_staircase_two_mul_add_one]] <;> omega
/-- Equality $\rho_1(\nu) = \rho_2(\nu)$ for every staircase Young diagram $\nu$. -/
theorem rho1_staircase_eq_rho2 (m : ℕ) :
    rho1 (YoungDiagram.staircase m) = rho2 (YoungDiagram.staircase m) := by
  rw [rho1_staircase, rho2_staircase]

/-! ### 2. Coordinate transformations, $l$-shift reduction, and staircase symmetry -/

/-- Additive separation of the $l$-shift in `sliceOffsetI`. -/
theorem sliceOffsetI_eq_add (ν : YoungDiagram) (l : ℕ) (k : ℤ) :
    sliceOffsetI ν l k = l + sliceOffsetI ν 0 k := by
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have := eps2_le_rho1 ν (-m - 1); have := eps4_le_rho1 ν m
    rw [sliceOffsetI_two_mul, sliceOffsetI_two_mul]; split_ifs <;> omega
  · have := eps2_le_rho1 ν (-(m + 1) - 1); have := eps4_le_rho1 ν (m + 1)
    rw [show 2 * m + 1 = 2 * (m + 1) - 1 by ring, sliceOffsetI_two_mul_sub_one,
      sliceOffsetI_two_mul_sub_one]; split_ifs <;> omega

/-- Additive separation of the $l$-shift in `sliceOffsetJ`. -/
theorem sliceOffsetJ_eq_add (ν : YoungDiagram) (l : ℕ) (k : ℤ) :
    sliceOffsetJ ν l k = l + sliceOffsetJ ν 0 k := by
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · have := eps1_le_rho2 ν (-m - 1); have := eps3_le_rho2 ν m
    rw [sliceOffsetJ_two_mul, sliceOffsetJ_two_mul]; split_ifs <;> omega
  · have := eps1_le_rho2 ν (-(m + 1)); have := eps3_le_rho2 ν (m + 1 - 1)
    rw [show 2 * m + 1 = 2 * (m + 1) - 1 by ring, sliceOffsetJ_two_mul_sub_one,
      sliceOffsetJ_two_mul_sub_one]; split_ifs <;> omega

private lemma sliceParitySign_eq (m : ℤ) :
    sliceParitySign m = if m % 2 = 0 then 0 else if 0 < m then 1 else -1 := rfl
private lemma diagBrick_two_mul_eq_antiDiagBrick (d : ℤ) (p q : ℕ) :
    diagBrick (2 * d) p q =
      antiDiagBrick (2 * ((p : ℤ) - q)) (min p q + d.toNat) (min p q + (-d).toNat) := by
  apply brickPos_injective
  rw [brickPos_diagBrick, brickPos_antiDiagBrick, Prod.ext_iff, Prod.ext_iff,
    sliceParitySign_eq, sliceParitySign_eq]
  rw [ite_eq_left (by omega : 2 * ((p : ℤ) - q) % 2 = 0), ite_eq_left (by omega : (2 * d) % 2 = 0)]
  dsimp only; simp only [add_zero, sub_zero, zero_sub]
  exact ⟨by omega, by omega, by omega⟩
private def oddK (d : ℤ) (p q : ℕ) : ℤ := if 0 < d then (p : ℤ) - q + 1 else (p : ℤ) - q
private def oddI (d : ℤ) (p q : ℕ) : ℕ :=
  min p q + if 0 < d then (if p < q then d.toNat else (d - 1).toNat) else 0
private def oddJ (d : ℤ) (p q : ℕ) : ℕ :=
  min p q + if 0 < d then 0 else (-d).toNat + if q < p then 1 else 0
private lemma diagBrick_two_mul_sub_one_eq_antiDiagBrick (d : ℤ) (p q : ℕ) :
    diagBrick (2 * d - 1) p q =
      antiDiagBrick (2 * oddK d p q - 1) (oddI d p q) (oddJ d p q) := by
  apply brickPos_injective
  rw [brickPos_diagBrick, brickPos_antiDiagBrick, Prod.ext_iff, Prod.ext_iff,
    sliceParitySign_eq, sliceParitySign_eq]
  dsimp only [oddK, oddI, oddJ]; split_ifs <;> exact ⟨by omega, by omega, by omega⟩
private lemma exists_diagBrick_parity (b : Brick) :
    (∃ d : ℤ, ∃ p q : ℕ, b = diagBrick (2 * d) p q) ∨
      (∃ d : ℤ, ∃ p q : ℕ, b = diagBrick (2 * d - 1) p q) := by
  obtain ⟨⟨m, p, q⟩, rfl⟩ := diagBrickEquiv.surjective b; rw [diagBrickEquiv_apply]
  by_cases hm : m % 2 = 0
  · exact Or.inl ⟨m / 2, p, q, by congr 1; omega⟩
  · exact Or.inr ⟨(m + 1) / 2, p, q, by congr 1; omega⟩
private lemma diagBrick_two_mul_notMem_odd_antiDiagComplL (ν : YoungDiagram) (l : ℕ)
    (d : ℤ) (p q : ℕ) :
    diagBrick (2 * d) p q ∉ ⋃ k : ℤ, antiDiagGridComplL ν l (2 * k - 1) := by
  rintro ⟨_, ⟨k, rfl⟩, i, j, _, heq⟩
  have hadd := congrArg (fun b ↦ (brickPos b).1 + (brickPos b).2.1) heq
  rw [brickPos_diagBrick_add, brickPos_antiDiagBrick_add, sliceParitySign_eq] at hadd
  split_ifs at hadd <;> omega
private lemma diagBrick_two_mul_notMem_odd_diagComplL (ν : YoungDiagram) (l : ℕ)
    (d : ℤ) (p q : ℕ) :
    diagBrick (2 * d) p q ∉ ⋃ k : ℤ, diagGridComplL ν l (2 * k - 1) := by
  rintro ⟨_, ⟨k, rfl⟩, i, j, _, heq⟩
  have hsub := congrArg (fun b ↦ (brickPos b).1 - (brickPos b).2.1) heq
  rw [brickPos_diagBrick_sub, brickPos_diagBrick_sub] at hsub; omega
private lemma diagBrick_two_mul_sub_one_notMem_even_antiDiagComplL (ν : YoungDiagram) (l : ℕ)
    (d : ℤ) (p q : ℕ) :
    diagBrick (2 * d - 1) p q ∉ ⋃ k : ℤ, antiDiagGridComplL ν l (2 * k) := by
  rintro ⟨_, ⟨k, rfl⟩, i, j, _, heq⟩
  have hadd := congrArg (fun b ↦ (brickPos b).1 + (brickPos b).2.1) heq
  rw [brickPos_diagBrick_add, brickPos_antiDiagBrick_add, sliceParitySign_eq] at hadd
  split_ifs at hadd <;> omega
private lemma diagBrick_two_mul_sub_one_notMem_even_diagComplL (ν : YoungDiagram) (l : ℕ)
    (d : ℤ) (p q : ℕ) :
    diagBrick (2 * d - 1) p q ∉ ⋃ k : ℤ, diagGridComplL ν l (2 * k) := by
  rintro ⟨_, ⟨k, rfl⟩, i, j, _, heq⟩
  have hsub := congrArg (fun b ↦ (brickPos b).1 - (brickPos b).2.1) heq
  rw [brickPos_diagBrick_sub, brickPos_diagBrick_sub] at hsub; omega
private lemma antiDiagBrick_eq_inj {k m : ℤ} {i j i' j' : ℕ}
    (h : antiDiagBrick m i j = antiDiagBrick k i' j') : m = k ∧ i = i' ∧ j = j' := by
  have hi := antiDiagBrickEquiv.injective (a₁ := (m, i, j)) (a₂ := (k, i', j'))
    (by simpa [antiDiagBrickEquiv_apply] using h)
  exact ⟨(Prod.mk.inj hi).1, (Prod.mk.inj (Prod.mk.inj hi).2).1,
    (Prod.mk.inj (Prod.mk.inj hi).2).2⟩
private lemma diagBrick_eq_inj {k m : ℤ} {i j i' j' : ℕ}
    (h : diagBrick m i j = diagBrick k i' j') : m = k ∧ i = i' ∧ j = j' := by
  have hi := diagBrickEquiv.injective (a₁ := (m, i, j)) (a₂ := (k, i', j')) h
  exact ⟨(Prod.mk.inj hi).1, (Prod.mk.inj (Prod.mk.inj hi).2).1,
    (Prod.mk.inj (Prod.mk.inj hi).2).2⟩
private lemma antiDiagBrick_mem_iUnion_two_mul_complL {ν : YoungDiagram} {l : ℕ}
    {k : ℤ} {i j : ℕ} :
    antiDiagBrick (2 * k) i j ∈ (⋃ k' : ℤ, antiDiagGridComplL ν l (2 * k')) ↔
      ¬(sliceOffsetI ν l (2 * k) ≤ i ∧ sliceOffsetJ ν l (2 * k) ≤ j) := by
  rw [Set.mem_iUnion]; refine ⟨fun ⟨k', i', j', hnot, heq⟩ ↦ ?_, fun hnot ↦ ⟨k, i, j, hnot, rfl⟩⟩
  obtain ⟨hk, rfl, rfl⟩ := antiDiagBrick_eq_inj heq
  obtain rfl : k = k' := by omega
  exact hnot
private lemma diagBrick_mem_iUnion_two_mul_complL {ν : YoungDiagram} {l : ℕ}
    {d : ℤ} {p q : ℕ} :
    diagBrick (2 * d) p q ∈ (⋃ k' : ℤ, diagGridComplL ν l (2 * k')) ↔
      ¬(sliceOffsetI ν l (2 * d) ≤ p ∧ sliceOffsetJ ν l (2 * d) ≤ q) := by
  rw [Set.mem_iUnion]; refine ⟨fun ⟨k', p', q', hnot, heq⟩ ↦ ?_, fun hnot ↦ ⟨d, p, q, hnot, rfl⟩⟩
  obtain ⟨hd, rfl, rfl⟩ := diagBrick_eq_inj heq
  obtain rfl : d = k' := by omega
  exact hnot
private lemma antiDiagBrick_mem_iUnion_two_mul_sub_one_complL {ν : YoungDiagram} {l : ℕ}
    {k : ℤ} {i j : ℕ} :
    antiDiagBrick (2 * k - 1) i j ∈ (⋃ k' : ℤ, antiDiagGridComplL ν l (2 * k' - 1)) ↔
      ¬(sliceOffsetI ν l (2 * k - 1) ≤ i ∧ sliceOffsetJ ν l (2 * k - 1) ≤ j) := by
  rw [Set.mem_iUnion]; refine ⟨fun ⟨k', i', j', hnot, heq⟩ ↦ ?_, fun hnot ↦ ⟨k, i, j, hnot, rfl⟩⟩
  obtain ⟨hk, rfl, rfl⟩ := antiDiagBrick_eq_inj heq
  obtain rfl : k = k' := by omega
  exact hnot
private lemma diagBrick_mem_iUnion_two_mul_sub_one_complL {ν : YoungDiagram} {l : ℕ}
    {d : ℤ} {p q : ℕ} :
    diagBrick (2 * d - 1) p q ∈ (⋃ k' : ℤ, diagGridComplL ν l (2 * k' - 1)) ↔
      ¬(sliceOffsetI ν l (2 * d - 1) ≤ p ∧ sliceOffsetJ ν l (2 * d - 1) ≤ q) := by
  rw [Set.mem_iUnion]; refine ⟨fun ⟨k', p', q', hnot, heq⟩ ↦ ?_, fun hnot ↦ ⟨d, p, q, hnot, rfl⟩⟩
  obtain ⟨hd, rfl, rfl⟩ := diagBrick_eq_inj heq
  obtain rfl : d = k' := by omega
  exact hnot
private lemma even_complL_iff_grid (ν : YoungDiagram) (l : ℕ) :
    (⋃ k : ℤ, antiDiagGridComplL ν l (2 * k)) = (⋃ k : ℤ, diagGridComplL ν l (2 * k)) ↔
      ∀ (d : ℤ) (p q : ℕ),
        (sliceOffsetI ν l (2 * ((p : ℤ) - q)) ≤ min p q + d.toNat ∧
          sliceOffsetJ ν l (2 * ((p : ℤ) - q)) ≤ min p q + (-d).toNat) ↔
        (sliceOffsetI ν l (2 * d) ≤ p ∧ sliceOffsetJ ν l (2 * d) ≤ q) := by
  rw [Set.ext_iff]; refine ⟨fun h d p q ↦ ?_, fun h b ↦ ?_⟩
  · have hb := h (diagBrick (2 * d) p q)
    rw [diagBrick_mem_iUnion_two_mul_complL, diagBrick_two_mul_eq_antiDiagBrick,
      antiDiagBrick_mem_iUnion_two_mul_complL] at hb
    exact not_iff_not.mp hb
  · rcases exists_diagBrick_parity b with ⟨d, p, q, rfl⟩ | ⟨d, p, q, rfl⟩
    · rw [diagBrick_mem_iUnion_two_mul_complL, diagBrick_two_mul_eq_antiDiagBrick,
        antiDiagBrick_mem_iUnion_two_mul_complL]; exact not_iff_not.mpr (h d p q)
    · exact iff_of_false (diagBrick_two_mul_sub_one_notMem_even_antiDiagComplL ν l d p q)
        (diagBrick_two_mul_sub_one_notMem_even_diagComplL ν l d p q)
private lemma odd_complL_iff_grid (ν : YoungDiagram) (l : ℕ) :
    (⋃ k : ℤ, antiDiagGridComplL ν l (2 * k - 1)) =
        (⋃ k : ℤ, diagGridComplL ν l (2 * k - 1)) ↔
      ∀ (d : ℤ) (p q : ℕ),
        (sliceOffsetI ν l (2 * oddK d p q - 1) ≤ oddI d p q ∧
          sliceOffsetJ ν l (2 * oddK d p q - 1) ≤ oddJ d p q) ↔
        (sliceOffsetI ν l (2 * d - 1) ≤ p ∧ sliceOffsetJ ν l (2 * d - 1) ≤ q) := by
  rw [Set.ext_iff]; refine ⟨fun h d p q ↦ ?_, fun h b ↦ ?_⟩
  · have hb := h (diagBrick (2 * d - 1) p q)
    rw [diagBrick_mem_iUnion_two_mul_sub_one_complL, diagBrick_two_mul_sub_one_eq_antiDiagBrick,
      antiDiagBrick_mem_iUnion_two_mul_sub_one_complL] at hb
    exact not_iff_not.mp hb
  · rcases exists_diagBrick_parity b with ⟨d, p, q, rfl⟩ | ⟨d, p, q, rfl⟩
    · exact iff_of_false (diagBrick_two_mul_notMem_odd_antiDiagComplL ν l d p q)
        (diagBrick_two_mul_notMem_odd_diagComplL ν l d p q)
    · rw [diagBrick_mem_iUnion_two_mul_sub_one_complL, diagBrick_two_mul_sub_one_eq_antiDiagBrick,
        antiDiagBrick_mem_iUnion_two_mul_sub_one_complL]; exact not_iff_not.mpr (h d p q)

/-- Shift-invariance equivalence on even-slice grid complements: equality at shift `l` is
equivalent to equality at shift `0`. -/
theorem iUnion_antiDiagGridComplL_two_mul_eq_iff (ν : YoungDiagram) (l : ℕ) :
    (⋃ k : ℤ, antiDiagGridComplL ν l (2 * k)) = (⋃ k : ℤ, diagGridComplL ν l (2 * k)) ↔
      (⋃ k : ℤ, antiDiagGridCompl ν (2 * k)) = (⋃ k : ℤ, diagGridCompl ν (2 * k)) := by
  rw [even_complL_iff_grid, even_complL_iff_grid]
  refine ⟨fun h d p q ↦ ?_, fun h d p q ↦ ?_⟩
  · have hl := h d (p + l) (q + l)
    have hsub : ((p + l : ℕ) : ℤ) - ((q + l : ℕ) : ℤ) = (p : ℤ) - q := by omega
    have hmin : min (p + l) (q + l) = min p q + l := by omega
    rw [hsub, hmin, sliceOffsetI_eq_add ν l, sliceOffsetJ_eq_add ν l,
      sliceOffsetI_eq_add ν l, sliceOffsetJ_eq_add ν l] at hl; omega
  · rw [sliceOffsetI_eq_add ν l, sliceOffsetJ_eq_add ν l,
      sliceOffsetI_eq_add ν l, sliceOffsetJ_eq_add ν l]
    by_cases hlpq : l ≤ p ∧ l ≤ q
    · have h0 := h d (p - l) (q - l)
      have hsub : ((p - l : ℕ) : ℤ) - ((q - l : ℕ) : ℤ) = (p : ℤ) - q := by omega
      have hmin : min (p - l) (q - l) = min p q - l := by omega
      rw [hsub, hmin] at h0; omega
    · exact iff_of_false (by omega) (by omega)

/-- Shift-invariance equivalence on odd-slice grid complements: equality at shift `l` is
equivalent to equality at shift `0`. -/
theorem iUnion_antiDiagGridComplL_two_mul_sub_one_eq_iff (ν : YoungDiagram) (l : ℕ) :
    (⋃ k : ℤ, antiDiagGridComplL ν l (2 * k - 1)) =
        (⋃ k : ℤ, diagGridComplL ν l (2 * k - 1)) ↔
      (⋃ k : ℤ, antiDiagGridCompl ν (2 * k - 1)) =
        (⋃ k : ℤ, diagGridCompl ν (2 * k - 1)) := by
  rw [odd_complL_iff_grid, odd_complL_iff_grid]
  refine ⟨fun h d p q ↦ ?_, fun h d p q ↦ ?_⟩
  · have hl := h d (p + l) (q + l)
    have hk : oddK d (p + l) (q + l) = oddK d p q := by dsimp only [oddK]; split_ifs <;> omega
    have hi : oddI d (p + l) (q + l) = l + oddI d p q := by dsimp only [oddI]; split_ifs <;> omega
    have hj : oddJ d (p + l) (q + l) = l + oddJ d p q := by dsimp only [oddJ]; split_ifs <;> omega
    rw [hk, hi, hj, sliceOffsetI_eq_add ν l, sliceOffsetJ_eq_add ν l,
      sliceOffsetI_eq_add ν l, sliceOffsetJ_eq_add ν l] at hl; omega
  · rw [sliceOffsetI_eq_add ν l, sliceOffsetJ_eq_add ν l,
      sliceOffsetI_eq_add ν l, sliceOffsetJ_eq_add ν l]
    by_cases hlpq : l ≤ p ∧ l ≤ q
    · have h0 := h d (p - l) (q - l)
      have hk : oddK d (p - l) (q - l) = oddK d p q := by dsimp only [oddK]; split_ifs <;> omega
      have hi : oddI d p q = l + oddI d (p - l) (q - l) := by
        dsimp only [oddI]; split_ifs <;> omega
      have hj : oddJ d p q = l + oddJ d (p - l) (q - l) := by
        dsimp only [oddJ]; split_ifs <;> omega
      rw [hk] at h0; rw [hi, hj]; omega
    · exact iff_of_false (by dsimp only [oddI, oddJ]; split_ifs <;> omega) (by omega)

private lemma iUnion_split_parity (F : ℤ → Set Brick) :
    (⋃ k : ℤ, F k) = (⋃ k : ℤ, F (2 * k)) ∪ (⋃ k : ℤ, F (2 * k - 1)) := by
  ext b; simp only [Set.mem_iUnion, Set.mem_union]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hp : m % 2 = 0
    · exact Or.inl ⟨m / 2, by convert hm using 2; omega⟩
    · exact Or.inr ⟨(m + 1) / 2, by convert hm using 2; omega⟩
  · rcases h with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨2 * k, hk⟩
    · exact ⟨2 * k - 1, hk⟩

/-- Parity decomposition of full grid-complement equality into even-slice and odd-slice
complement equalities. -/
theorem iUnion_antiDiagGridComplL_eq_iff_even_and_odd (ν : YoungDiagram) (l : ℕ) :
    (⋃ k : ℤ, antiDiagGridComplL ν l k) = (⋃ k : ℤ, diagGridComplL ν l k) ↔
      (⋃ k : ℤ, antiDiagGridComplL ν l (2 * k)) = (⋃ k : ℤ, diagGridComplL ν l (2 * k)) ∧
      (⋃ k : ℤ, antiDiagGridComplL ν l (2 * k - 1)) =
        (⋃ k : ℤ, diagGridComplL ν l (2 * k - 1)) := by
  rw [iUnion_split_parity (antiDiagGridComplL ν l), iUnion_split_parity (diagGridComplL ν l)]
  refine ⟨fun h ↦ ⟨Set.ext fun b ↦ ?_, Set.ext fun b ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  · have hb := Set.ext_iff.mp h b
    rcases exists_diagBrick_parity b with ⟨d, p, q, rfl⟩ | ⟨d, p, q, rfl⟩
    · simpa only [Set.mem_union, diagBrick_two_mul_notMem_odd_antiDiagComplL,
        diagBrick_two_mul_notMem_odd_diagComplL, or_false] using hb
    · exact iff_of_false (diagBrick_two_mul_sub_one_notMem_even_antiDiagComplL ν l d p q)
        (diagBrick_two_mul_sub_one_notMem_even_diagComplL ν l d p q)
  · have hb := Set.ext_iff.mp h b
    rcases exists_diagBrick_parity b with ⟨d, p, q, rfl⟩ | ⟨d, p, q, rfl⟩
    · exact iff_of_false (diagBrick_two_mul_notMem_odd_antiDiagComplL ν l d p q)
        (diagBrick_two_mul_notMem_odd_diagComplL ν l d p q)
    · simpa only [Set.mem_union, diagBrick_two_mul_sub_one_notMem_even_antiDiagComplL,
        diagBrick_two_mul_sub_one_notMem_even_diagComplL, false_or] using hb

/-- Shift-invariance equivalence for full grid-complement equality at `l` vs `0`. -/
theorem iUnion_antiDiagGridComplL_eq_iff (ν : YoungDiagram) (l : ℕ) :
    (⋃ k : ℤ, antiDiagGridComplL ν l k) = (⋃ k : ℤ, diagGridComplL ν l k) ↔
      (⋃ k : ℤ, antiDiagGridCompl ν k) = (⋃ k : ℤ, diagGridCompl ν k) := by
  rw [iUnion_antiDiagGridComplL_eq_iff_even_and_odd,
    iUnion_antiDiagGridComplL_eq_iff_even_and_odd ν 0,
    iUnion_antiDiagGridComplL_two_mul_eq_iff,
    iUnion_antiDiagGridComplL_two_mul_sub_one_eq_iff]

/-- Generalized even-slice grid-complement symmetry for $\nu = (m, m-1, \dots, 1)$ and $l \ge 0$
(generalizing Lemma 3.18 `\label{even-symmetry}`). -/
theorem iUnion_antiDiagGridComplL_two_mul_staircase (m l : ℕ) :
    (⋃ k : ℤ, antiDiagGridComplL (YoungDiagram.staircase m) l (2 * k)) =
      ⋃ k : ℤ, diagGridComplL (YoungDiagram.staircase m) l (2 * k) := by
  rw [iUnion_antiDiagGridComplL_two_mul_eq_iff, even_complL_iff_grid]; intro d p q
  rw [sliceOffsetI_two_mul, sliceOffsetJ_two_mul, sliceOffsetI_two_mul, sliceOffsetJ_two_mul]
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · simp only [rho1_staircase_two_mul, rho2_staircase_two_mul, eps1_staircase_two_mul,
      eps2_staircase_two_mul, eps3_staircase_two_mul, eps4_staircase_two_mul]
    split_ifs <;> omega
  · simp only [rho1_staircase_two_mul_add_one, rho2_staircase_two_mul_add_one,
      eps1_staircase_two_mul_add_one, eps2_staircase_two_mul_add_one,
      eps3_staircase_two_mul_add_one, eps4_staircase_two_mul_add_one]
    split_ifs <;> omega

/-- Generalized odd-slice grid-complement symmetry for $\nu = (m, m-1, \dots, 1)$ and $l \ge 0$
(generalizing Lemma 3.19 `\label{odd-symmetry}`). -/
theorem iUnion_antiDiagGridComplL_two_mul_sub_one_staircase (m l : ℕ) :
    (⋃ k : ℤ, antiDiagGridComplL (YoungDiagram.staircase m) l (2 * k - 1)) =
      ⋃ k : ℤ, diagGridComplL (YoungDiagram.staircase m) l (2 * k - 1) := by
  rw [iUnion_antiDiagGridComplL_two_mul_sub_one_eq_iff, odd_complL_iff_grid]; intro d p q
  rw [sliceOffsetI_two_mul_sub_one, sliceOffsetJ_two_mul_sub_one,
    sliceOffsetI_two_mul_sub_one, sliceOffsetJ_two_mul_sub_one]
  dsimp only [oddK, oddI, oddJ]
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · simp only [rho1_staircase_two_mul, rho2_staircase_two_mul, eps1_staircase_two_mul,
      eps2_staircase_two_mul, eps3_staircase_two_mul, eps4_staircase_two_mul]
    split_ifs <;> omega
  · simp only [rho1_staircase_two_mul_add_one, rho2_staircase_two_mul_add_one,
      eps1_staircase_two_mul_add_one, eps2_staircase_two_mul_add_one,
      eps3_staircase_two_mul_add_one, eps4_staircase_two_mul_add_one]
    split_ifs <;> omega

/-- **Lemma 3.18**: for any staircase partition
$\nu = (m, m-1, \dots, 2, 1)$ (including $m = 0$),
$\bigcup_{k \in \mathbb{Z}} (\widetilde{\mathcal{S}}_{2k}(\nu))^c =
\bigcup_{k \in \mathbb{Z}} (\mathcal{S}_{2k}(\nu))^c$. -/
theorem iUnion_antiDiagGridCompl_two_mul_staircase (m : ℕ) :
    (⋃ k : ℤ, antiDiagGridCompl (YoungDiagram.staircase m) (2 * k)) =
      ⋃ k : ℤ, diagGridCompl (YoungDiagram.staircase m) (2 * k) :=
  iUnion_antiDiagGridComplL_two_mul_staircase m 0

/-- **Lemma 3.19**: for any staircase partition
$\nu = (m, m-1, \dots, 2, 1)$ (including $m = 0$),
$\bigcup_{k \in \mathbb{Z}} (\widetilde{\mathcal{S}}_{2k-1}(\nu))^c =
\bigcup_{k \in \mathbb{Z}} (\mathcal{S}_{2k-1}(\nu))^c$. -/
theorem iUnion_antiDiagGridCompl_two_mul_sub_one_staircase (m : ℕ) :
    (⋃ k : ℤ, antiDiagGridCompl (YoungDiagram.staircase m) (2 * k - 1)) =
      ⋃ k : ℤ, diagGridCompl (YoungDiagram.staircase m) (2 * k - 1) :=
  iUnion_antiDiagGridComplL_two_mul_sub_one_staircase m 0

/-- **Lemma 3.35**: for any staircase partition
$\nu = (m, m-1, \dots, 2, 1)$ ($m \ge 0$) and $l \ge 0$,
$\bigcup_{k \in \mathbb{Z}} (\widetilde{\mathcal{S}}_k(\nu, l))^c =
\bigcup_{k \in \mathbb{Z}} (\mathcal{S}_k(\nu, l))^c$. -/
theorem iUnion_antiDiagGridComplL_staircase (m l : ℕ) :
    (⋃ k : ℤ, antiDiagGridComplL (YoungDiagram.staircase m) l k) =
      ⋃ k : ℤ, diagGridComplL (YoungDiagram.staircase m) l k :=
  (iUnion_antiDiagGridComplL_eq_iff_even_and_odd _ l).mpr
    ⟨iUnion_antiDiagGridComplL_two_mul_staircase m l,
     iUnion_antiDiagGridComplL_two_mul_sub_one_staircase m l⟩

/-- **Lemma 3.20**: for any staircase partition
$\nu = (m, m-1, \dots, 2, 1)$,
$\bigcup_{k \in \mathbb{Z}} (\widetilde{\mathcal{S}}_k(\nu))^c =
\bigcup_{k \in \mathbb{Z}} (\mathcal{S}_k(\nu))^c$. -/
theorem iUnion_antiDiagGridCompl_staircase (m : ℕ) :
    (⋃ k : ℤ, antiDiagGridCompl (YoungDiagram.staircase m) k) =
      ⋃ k : ℤ, diagGridCompl (YoungDiagram.staircase m) k :=
  iUnion_antiDiagGridComplL_staircase m 0

/-- Uniform $l$-shifted antidiagonal grid $\widetilde{\mathcal{T}}_k(l) =
\widetilde{\mathcal{S}}_k(\emptyset, l)$ (Section 3.3). -/
abbrev antiDiagGridT (l : ℕ) (k : ℤ) : Set Brick := antiDiagGridSetL ⊥ l k
/-- Uniform $l$-shifted diagonal grid $\mathcal{T}_k(l) = \mathcal{S}_k(\emptyset, l)$ (§3.3). -/
abbrev diagGridT (l : ℕ) (k : ℤ) : Set Brick := diagGridSetL ⊥ l k
/-- Slice-relative complement $(\widetilde{\mathcal{T}}_k(l))^c$ in slice $k$. -/
abbrev antiDiagGridComplT (l : ℕ) (k : ℤ) : Set Brick := antiDiagGridComplL ⊥ l k
/-- Slice-relative complement $(\mathcal{T}_k(l))^c$ in slice $k$. -/
abbrev diagGridComplT (l : ℕ) (k : ℤ) : Set Brick := diagGridComplL ⊥ l k

/-- Explicit coordinate description of $\widetilde{\mathcal{T}}_k(l)$. -/
theorem antiDiagGridT_eq (l : ℕ) (k : ℤ) :
    antiDiagGridT l k = {b : Brick | ∃ i j : ℕ, l ≤ i ∧ l ≤ j ∧ b = antiDiagBrick k i j} :=
  antiDiagGridSetL_bot l k
/-- Explicit coordinate description of $\mathcal{T}_k(l)$. -/
theorem diagGridT_eq (l : ℕ) (k : ℤ) :
    diagGridT l k = {b : Brick | ∃ i j : ℕ, l ≤ i ∧ l ≤ j ∧ b = diagBrick k i j} :=
  diagGridSetL_bot l k
/-- Explicit coordinate description of $(\widetilde{\mathcal{T}}_k(l))^c$. -/
theorem antiDiagGridComplT_eq (l : ℕ) (k : ℤ) :
    antiDiagGridComplT l k =
      {b : Brick | ∃ i j : ℕ, ¬(l ≤ i ∧ l ≤ j) ∧ b = antiDiagBrick k i j} := by
  ext b; obtain ⟨⟨m, i, j⟩, h⟩ := antiDiagBrickEquiv.surjective b
  have hb : b = antiDiagBrick m i j := h.symm.trans (antiDiagBrickEquiv_apply (m, i, j))
  subst hb; by_cases hm : m = k
  · subst hm; rw [antiDiagGridComplT, antiDiagBrick_mem_antiDiagGridComplL, sliceOffsetI_bot,
      sliceOffsetJ_bot, Set.mem_ofPred_eq]
    exact ⟨fun hn ↦ ⟨i, j, hn, rfl⟩, fun ⟨_, _, hn, heq⟩ ↦ by
      obtain ⟨_, rfl, rfl⟩ := antiDiagBrick_eq_inj heq; exact hn⟩
  · refine iff_of_false ?_ ?_
    · rw [antiDiagGridComplT]
      rintro ⟨i', j', _, heq⟩; exact hm (antiDiagBrick_eq_inj heq).1
    · rintro ⟨i', j', _, heq⟩; exact hm (antiDiagBrick_eq_inj heq).1
/-- Explicit coordinate description of $(\mathcal{T}_k(l))^c$. -/
theorem diagGridComplT_eq (l : ℕ) (k : ℤ) :
    diagGridComplT l k = {b : Brick | ∃ i j : ℕ, ¬(l ≤ i ∧ l ≤ j) ∧ b = diagBrick k i j} := by
  ext b; obtain ⟨⟨m, i, j⟩, rfl⟩ := diagBrickEquiv.surjective b; rw [diagBrickEquiv_apply]
  by_cases hm : m = k
  · subst hm; rw [diagGridComplT, diagBrick_mem_diagGridComplL, sliceOffsetI_bot, sliceOffsetJ_bot,
      Set.mem_ofPred_eq]
    exact ⟨fun hn ↦ ⟨i, j, hn, rfl⟩, fun ⟨_, _, hn, heq⟩ ↦ by
      obtain ⟨_, rfl, rfl⟩ := diagBrick_eq_inj heq; exact hn⟩
  · refine iff_of_false ?_ ?_
    · rw [diagGridComplT]
      rintro ⟨i', j', _, heq⟩; exact hm (diagBrick_eq_inj heq).1
    · rintro ⟨i', j', _, heq⟩; exact hm (diagBrick_eq_inj heq).1

/-- **Lemma 3.29**: for every $l \ge 0$,
$\bigcup_{k \in \mathbb{Z}} (\widetilde{\mathcal{T}}_k(l))^c =
\bigcup_{k \in \mathbb{Z}} (\mathcal{T}_k(l))^c$. -/
theorem iUnion_antiDiagGridComplT (l : ℕ) :
    (⋃ k : ℤ, antiDiagGridComplT l k) = ⋃ k : ℤ, diagGridComplT l k := by
  simpa only [antiDiagGridComplT, diagGridComplT, ← staircase_zero_eq_bot] using
    iUnion_antiDiagGridComplL_staircase 0 l

/-- Asymmetric $(l_1, l_2)$-shifted antidiagonal grid $\widetilde{\mathcal{R}}_k(l_1, l_2)$
(Remark 3.30). -/
@[expose] def antiDiagGridR (l₁ l₂ : ℕ) (k : ℤ) : Set Brick :=
  {b : Brick | ∃ i j : ℕ, l₁ ≤ i ∧ l₂ ≤ j ∧ b = antiDiagBrick k i j}
/-- Asymmetric $(l_1, l_2)$-shifted diagonal grid $\mathcal{R}_k(l_1, l_2)$ (Remark 3.30). -/
@[expose] def diagGridR (l₁ l₂ : ℕ) (k : ℤ) : Set Brick :=
  {b : Brick | ∃ i j : ℕ, l₁ ≤ i ∧ l₂ ≤ j ∧ b = diagBrick k i j}
/-- Slice-relative complement $(\widetilde{\mathcal{R}}_k(l_1, l_2))^c$ (Remark 3.30). -/
@[expose] def antiDiagGridComplR (l₁ l₂ : ℕ) (k : ℤ) : Set Brick :=
  {b : Brick | ∃ i j : ℕ, ¬(l₁ ≤ i ∧ l₂ ≤ j) ∧ b = antiDiagBrick k i j}
/-- Slice-relative complement $(\mathcal{R}_k(l_1, l_2))^c$ (Remark 3.30). -/
@[expose] def diagGridComplR (l₁ l₂ : ℕ) (k : ℤ) : Set Brick :=
  {b : Brick | ∃ i j : ℕ, ¬(l₁ ≤ i ∧ l₂ ≤ j) ∧ b = diagBrick k i j}

/-- **Remark 3.30**: when $l_1 \neq l_2$, the asymmetric slice complements satisfy
$\bigcup_{k \in \mathbb{Z}} (\widetilde{\mathcal{R}}_k(l_1, l_2))^c \neq
\bigcup_{k \in \mathbb{Z}} (\mathcal{R}_k(l_1, l_2))^c$. -/
theorem iUnion_antiDiagGridComplR_ne {l₁ l₂ : ℕ} (hne : l₁ ≠ l₂) :
    (⋃ k : ℤ, antiDiagGridComplR l₁ l₂ k) ≠ ⋃ k : ℤ, diagGridComplR l₁ l₂ k := by
  intro heq
  have hout : ∀ d : ℤ, diagBrick d l₁ l₂ ∉ ⋃ k : ℤ, diagGridComplR l₁ l₂ k := by
    rintro d ⟨_, ⟨k, rfl⟩, i, j, hnot, hb⟩
    obtain ⟨_, rfl, rfl⟩ := diagBrick_eq_inj hb; exact hnot ⟨le_rfl, le_rfl⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · refine hout 2 (heq ▸ Set.mem_iUnion.mpr ⟨2 * ((l₁ : ℤ) - l₂), l₁ + 1, l₁, by omega, ?_⟩)
    simpa [show min l₁ l₂ = l₁ by omega] using diagBrick_two_mul_eq_antiDiagBrick 1 l₁ l₂
  · refine hout (-2) (heq ▸ Set.mem_iUnion.mpr ⟨2 * ((l₁ : ℤ) - l₂), l₂, l₂ + 1, by omega, ?_⟩)
    simpa [show min l₁ l₂ = l₂ by omega] using diagBrick_two_mul_eq_antiDiagBrick (-1) l₁ l₂

/-- Exact characterization of symmetry for $\mathcal{R}_k(l_1, l_2)$ (Lemma 3.29 & Remark 3.30):
$\bigcup_k (\widetilde{\mathcal{R}}_k(l_1, l_2))^c = \bigcup_k (\mathcal{R}_k(l_1, l_2))^c$ holds
if and only if $l_1 = l_2$. -/
theorem iUnion_antiDiagGridComplR_eq_iff (l₁ l₂ : ℕ) :
    (⋃ k : ℤ, antiDiagGridComplR l₁ l₂ k) = (⋃ k : ℤ, diagGridComplR l₁ l₂ k) ↔ l₁ = l₂ := by
  refine ⟨fun h ↦ by_contra fun hne ↦ iUnion_antiDiagGridComplR_ne hne h, fun h ↦ ?_⟩
  subst h
  have h1 (k : ℤ) : antiDiagGridComplR l₁ l₁ k = antiDiagGridComplT l₁ k :=
    (antiDiagGridComplT_eq l₁ k).symm
  have h2 (k : ℤ) : diagGridComplR l₁ l₁ k = diagGridComplT l₁ k := (diagGridComplT_eq l₁ k).symm
  simp_rw [h1, h2]; exact iUnion_antiDiagGridComplT l₁

/-- Characterization of membership in `antiDiagRPCL` via the union of antidiagonal slice
complements. -/
theorem mem_antiDiagRPCL_iff_notMem_iUnion_compl {π : PyramidPartition} {ν : YoungDiagram}
    {l : ℕ} {b : Brick} :
    b ∈ antiDiagRPCL π ν l ↔ b ∈ π ∧ b ∉ ⋃ k : ℤ, antiDiagGridComplL ν l k := by
  obtain ⟨⟨m, i, j⟩, rfl⟩ := antiDiagBrickEquiv.surjective b
  rw [antiDiagBrickEquiv_apply, antiDiagBrick_mem_antiDiagRPCL, Set.mem_iUnion]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hi, hj⟩ ⟨k, i', j', hnot, heq⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := antiDiagBrick_eq_inj heq; exact hnot ⟨hi, hj⟩
  · by_contra hc; exact hnot ⟨m, i, j, hc, rfl⟩

/-- Characterization of membership in `diagRPCL` via the union of diagonal slice complements. -/
theorem mem_diagRPCL_iff_notMem_iUnion_compl {π : PyramidPartition} {ν : YoungDiagram}
    {l : ℕ} {b : Brick} :
    b ∈ diagRPCL π ν l ↔ b ∈ π ∧ b ∉ ⋃ k : ℤ, diagGridComplL ν l k := by
  obtain ⟨⟨m, i, j⟩, rfl⟩ := diagBrickEquiv.surjective b
  rw [diagBrickEquiv_apply, diagBrick_mem_diagRPCL, Set.mem_iUnion]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hi, hj⟩ ⟨k, i', j', hnot, heq⟩ ↦ ?_, fun hnot ↦ ?_⟩
  · obtain ⟨rfl, rfl, rfl⟩ := diagBrick_eq_inj heq; exact hnot ⟨hi, hj⟩
  · by_contra hc; exact hnot ⟨m, i, j, hc, rfl⟩

/-- Generalized forward identity $\widetilde{\bm{\wp}}_\pi(\nu, l) = \bm{\wp}_\pi(\nu, l)$ for
staircase partitions $\nu = (m, m-1, \dots, 2, 1)$ (Lemma 3.21 & Proposition 3.36). -/
theorem antiDiagRPCL_staircase_eq_diagRPCL (π : PyramidPartition) (m l : ℕ) :
    antiDiagRPCL π (YoungDiagram.staircase m) l = diagRPCL π (YoungDiagram.staircase m) l := by
  ext b; rw [mem_antiDiagRPCL_iff_notMem_iUnion_compl, mem_diagRPCL_iff_notMem_iUnion_compl,
    iUnion_antiDiagGridComplL_staircase]
/-- Equality of restricted configuration classes $\mathfrak{RP}_+(\nu, l) =
\mathfrak{RP}_-(\nu, l)$ for staircase partitions $\nu = (m, m-1, \dots, 2, 1)$. -/
theorem rpcClassPlusL_staircase_eq_rpcClassMinusL (m l : ℕ) :
    rpcClassPlusL (YoungDiagram.staircase m) l = rpcClassMinusL (YoungDiagram.staircase m) l := by
  ext ℘; constructor <;> rintro ⟨π, rfl⟩
  · exact ⟨π, (antiDiagRPCL_staircase_eq_diagRPCL π m l).symm⟩
  · exact ⟨π, antiDiagRPCL_staircase_eq_diagRPCL π m l⟩
/-- Every configuration in $\mathfrak{RP}_+(\nu, l)$ for $\nu = (m, m-1, \dots, 2, 1)$ enjoys the
symmetric interlacing property of type $\nu$. -/
theorem hasSymmetricInterlacing_of_mem_rpcClassPlusL_staircase {m l : ℕ} {℘ : Finset Brick}
    (h℘ : ℘ ∈ rpcClassPlusL (YoungDiagram.staircase m) l) :
    HasSymmetricInterlacing (YoungDiagram.staircase m) ℘ := by
  obtain ⟨π, rfl⟩ := h℘; dsimp only; refine ⟨isAntiDiagType_antiDiagRPCL π _ l, ?_⟩
  rw [antiDiagRPCL_staircase_eq_diagRPCL]; exact isDiagType_diagRPCL π _ l
/-- **Lemma 3.21**: for $\nu = (m, m-1, \dots, 2, 1)$ and any
pyramid partition $\pi \in \mathfrak{P}$, $\widetilde{\bm{\wp}}_\pi(\nu) = \bm{\wp}_\pi(\nu)$. -/
theorem antiDiagRPC_staircase_eq_diagRPC (π : PyramidPartition) (m : ℕ) :
    antiDiagRPC π (YoungDiagram.staircase m) = diagRPC π (YoungDiagram.staircase m) :=
  antiDiagRPCL_staircase_eq_diagRPCL π m 0
/-- **Lemma 3.21**: for $\nu = (m, m-1, \dots, 2, 1)$,
$\mathfrak{RP}_+(\nu) = \mathfrak{RP}_-(\nu)$. -/
theorem rpcClassPlus_staircase_eq_rpcClassMinus (m : ℕ) :
    rpcClassPlus (YoungDiagram.staircase m) = rpcClassMinus (YoungDiagram.staircase m) :=
  rpcClassPlusL_staircase_eq_rpcClassMinusL m 0
/-- **Lemma 3.21**: every restricted configuration in
$\mathfrak{RP}_+(\nu)$ for $\nu = (m, m-1, \dots, 2, 1)$ satisfies `HasSymmetricInterlacing ν`. -/
theorem hasSymmetricInterlacing_of_mem_rpcClassPlus_staircase {m : ℕ} {℘ : Finset Brick}
    (h℘ : ℘ ∈ rpcClassPlus (YoungDiagram.staircase m)) :
    HasSymmetricInterlacing (YoungDiagram.staircase m) ℘ :=
  hasSymmetricInterlacing_of_mem_rpcClassPlusL_staircase h℘

/-! ### 3. Brick containment in pyramid partitions and Converse Steps 1–4 -/

private def pyramidBallBricks (Z : ℕ) : Finset Brick :=
  ((Finset.Icc (-(Z : ℤ)) (Z : ℤ) ×ˢ
    (Finset.range (Z + 1) ×ˢ Finset.range (Z + 1))).image
      fun x : ℤ × ℕ × ℕ ↦ diagBrick x.1 x.2.1 x.2.2).filter
    fun b ↦ (brickPos b).2.2 ≤ (Z : ℤ)
private lemma mem_pyramidBallBricks {Z : ℕ} {b : Brick} :
    b ∈ pyramidBallBricks Z ↔ (brickPos b).2.2 ≤ (Z : ℤ) := by
  dsimp only [pyramidBallBricks]; rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨fun h ↦ h.2, fun hZ ↦ ⟨?_, hZ⟩⟩
  obtain ⟨⟨m, i, j⟩, rfl⟩ := diagBrickEquiv.surjective b
  rw [diagBrickEquiv_apply, brickPos_diagBrick_z] at hZ
  refine ⟨(m, i, j), ?_, rfl⟩
  simp only [Finset.mem_product, Finset.mem_Icc, Finset.mem_range]; dsimp only at *
  exact ⟨⟨by omega, by omega⟩, by omega, by omega⟩
private def pyramidBall (Z : ℕ) : PyramidPartition :=
  PyramidPartition.ofConsClosed (pyramidBallBricks Z) fun _ _ p e hp ↦ by
    rw [mem_pyramidBallBricks, brickPos_mkBrick, pathPos_cons] at hp
    rw [mem_pyramidBallBricks, brickPos_mkBrick]
    have he : (e.label.vec3).2.2 = 1 := by cases e.label <;> rfl
    dsimp only [Prod.snd_add] at hp; omega
/-- Every brick $b \in \mathfrak{B}$ belongs to at least one pyramid partition
$\pi \in \mathfrak{P}$. -/
theorem exists_pyramidPartition_mem (b : Brick) : ∃ π : PyramidPartition, b ∈ π := by
  obtain ⟨⟨m, i, j⟩, heq⟩ := diagBrickEquiv.surjective b
  have hz : 0 ≤ (brickPos b).2.2 := by rw [← heq, diagBrickEquiv_apply, brickPos_diagBrick_z]; omega
  refine ⟨pyramidBall (brickPos b).2.2.toNat, ?_⟩
  change b ∈ pyramidBallBricks (brickPos b).2.2.toNat; rw [mem_pyramidBallBricks]; omega
/-- Equality of $\widetilde{\bm{\wp}}_\pi(\nu, l) = \bm{\wp}_\pi(\nu, l)$ for all
$\pi \in \mathfrak{P}$ implies $\bigcup_k (\widetilde{\mathcal{S}}_k(\nu, l))^c =
\bigcup_k (\mathcal{S}_k(\nu, l))^c$. -/
theorem iUnion_antiDiagGridComplL_eq_of_forall_rpc_eq {ν : YoungDiagram} {l : ℕ}
    (h : ∀ π : PyramidPartition, antiDiagRPCL π ν l = diagRPCL π ν l) :
    (⋃ k : ℤ, antiDiagGridComplL ν l k) = ⋃ k : ℤ, diagGridComplL ν l k := by
  ext b; obtain ⟨π, hbπ⟩ := exists_pyramidPartition_mem b
  have hmem := Finset.ext_iff.mp (h π) b
  rw [mem_antiDiagRPCL_iff_notMem_iUnion_compl, mem_diagRPCL_iff_notMem_iUnion_compl] at hmem
  exact not_iff_not.mp ((and_iff_right hbπ).symm.trans (hmem.trans (and_iff_right hbπ)))
/-- Equality of restricted configuration classes $\mathfrak{RP}_+(\nu, l) =
\mathfrak{RP}_-(\nu, l)$ implies $\bigcup_k (\widetilde{\mathcal{S}}_k(\nu, l))^c =
\bigcup_k (\mathcal{S}_k(\nu, l))^c$ (core step of Remark 4.9 `\label{RPC+---RPC-}`). -/
theorem iUnion_antiDiagGridComplL_eq_of_rpcClass_eq {ν : YoungDiagram} {l : ℕ}
    (h : rpcClassPlusL ν l = rpcClassMinusL ν l) :
    (⋃ k : ℤ, antiDiagGridComplL ν l k) = ⋃ k : ℤ, diagGridComplL ν l k := by
  ext b; obtain ⟨π, hbπ⟩ := exists_pyramidPartition_mem b
  refine ⟨fun hanti ↦ by_contra fun hdiag ↦ ?_, fun hdiag ↦ by_contra fun hanti ↦ ?_⟩
  · have hb_diag : b ∈ diagRPCL π ν l := mem_diagRPCL_iff_notMem_iUnion_compl.mpr ⟨hbπ, hdiag⟩
    have hmem_minus : diagRPCL π ν l ∈ rpcClassMinusL ν l := ⟨π, rfl⟩
    rw [← h] at hmem_minus; obtain ⟨π', hπ'⟩ := hmem_minus; rw [← hπ'] at hb_diag
    exact (mem_antiDiagRPCL_iff_notMem_iUnion_compl.mp hb_diag).2 hanti
  · have hb_anti : b ∈ antiDiagRPCL π ν l :=
      mem_antiDiagRPCL_iff_notMem_iUnion_compl.mpr ⟨hbπ, hanti⟩
    have hmem_plus : antiDiagRPCL π ν l ∈ rpcClassPlusL ν l := ⟨π, rfl⟩
    rw [h] at hmem_plus; obtain ⟨π', hπ'⟩ := hmem_plus; rw [← hπ'] at hb_anti
    exact (mem_diagRPCL_iff_notMem_iUnion_compl.mp hb_anti).2 hdiag
private lemma rowLen_le_varrho (ν : YoungDiagram) : (ν.transpose.rowLen 0 : ℤ) ≤ varrho ν := by
  rw [varrho_eq]; have := le_max_left (ν.transpose.rowLen 0) (ν.transpose.colLen 0); omega
private lemma colLen_le_varrho (ν : YoungDiagram) : (ν.transpose.colLen 0 : ℤ) ≤ varrho ν := by
  rw [varrho_eq]; have := le_max_right (ν.transpose.rowLen 0) (ν.transpose.colLen 0); omega

private lemma card_mayaPosBeads_transpose_aux (ν : YoungDiagram) :
    ν.transpose.mayaPosBeads.card = eps1Inf ν + eps2Inf ν := by
  have hrowR := rowLen_le_varrho ν
  let A₀ := (Finset.Icc (0 : ℤ) (varrho ν)).filter (fun t ↦ 2 * t ∈ ν.transpose.mayaBeadSet)
  let A₁ := (Finset.Icc (0 : ℤ) (varrho ν)).filter (fun t ↦ 2 * t + 1 ∈ ν.transpose.mayaBeadSet)
  have heps1 : eps1Inf ν = A₀.card := by
    rw [eps1Inf_eq, eps1_eq_sum]; dsimp only [A₀]; rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : 2 * t ∈ ν.transpose.mayaBeadSet <;> simp [YoungDiagram.edgeSeq_def, h]
  have heps2 : eps2Inf ν = A₁.card := by
    rw [eps2Inf_eq, eps2_eq_sum]; dsimp only [A₁]; rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases h : 2 * t + 1 ∈ ν.transpose.mayaBeadSet <;> simp [YoungDiagram.edgeSeq_def, h]
  have hunion : ν.transpose.mayaPosBeads =
      A₀.image (fun t ↦ 2 * t) ∪ A₁.image (fun t ↦ 2 * t + 1) := by
    ext s; simp only [YoungDiagram.mem_mayaPosBeads, Finset.mem_union, Finset.mem_image, A₀, A₁,
      Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hs0, hs⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hslt : s < (ν.transpose.rowLen 0 : ℤ) :=
        not_le.mp fun hge ↦ ν.transpose.notMem_mayaBeadSet_of_ge hge hs
      by_cases hpar : s % 2 = 0
      · exact Or.inl ⟨s / 2, ⟨⟨by omega, by omega⟩, by convert hs using 1; omega⟩, by omega⟩
      · exact Or.inr ⟨s / 2, ⟨⟨by omega, by omega⟩, by convert hs using 1; omega⟩, by omega⟩
    · rcases h with ⟨t, ⟨⟨ht0, _⟩, ht⟩, rfl⟩ | ⟨t, ⟨⟨ht0, _⟩, ht⟩, rfl⟩ <;> exact ⟨by omega, ht⟩
  have hdisj : Disjoint (A₀.image (fun t ↦ 2 * t)) (A₁.image (fun t ↦ 2 * t + 1)) :=
    Finset.disjoint_left.mpr fun s hs0 hs1 ↦ by
      rcases Finset.mem_image.mp hs0 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hs1 with ⟨_, _, heq⟩; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), heps1, heps2]

/-- Parity decomposition of $|S(\nu')_+|$ into $\varepsilon_1(\nu; +\infty) +
\varepsilon_2(\nu; +\infty)$. -/
theorem card_mayaPosBeads_transpose_eq_epsInf_add (ν : YoungDiagram) :
    ν.transpose.mayaPosBeads.card = eps1Inf ν + eps2Inf ν :=
  card_mayaPosBeads_transpose_aux ν

/-- Parity decomposition of $|S(\nu')_-|$ into $\varepsilon_3(\nu; +\infty) +
\varepsilon_4(\nu; +\infty)$. -/
theorem card_mayaNegHoles_transpose_eq_epsInf_add (ν : YoungDiagram) :
    ν.transpose.mayaNegHoles.card = eps3Inf ν + eps4Inf ν := by
  have hcolR := colLen_le_varrho ν
  let B₀ := (Finset.Icc (1 : ℤ) (varrho ν)).filter (fun t ↦ -(2 * t) ∉ ν.transpose.mayaBeadSet)
  let B₁ := (Finset.Icc (1 : ℤ) (varrho ν)).filter (fun t ↦ -(2 * t) + 1 ∉ ν.transpose.mayaBeadSet)
  have heps3 : eps3Inf ν = B₀.card := by
    rw [eps3Inf_eq, eps3_eq_sum]; dsimp only [B₀]; rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [YoungDiagram.edgeSeq_def, show -2 * t = -(2 * t) by ring]
    by_cases h : -(2 * t) ∈ ν.transpose.mayaBeadSet <;> simp [h]
  have heps4 : eps4Inf ν = B₁.card := by
    rw [eps4Inf_eq, eps4_eq_sum]; dsimp only [B₁]; rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [YoungDiagram.edgeSeq_def, show -2 * t = -(2 * t) by ring]
    by_cases h : -(2 * t) + 1 ∈ ν.transpose.mayaBeadSet <;> simp [h]
  have hunion : ν.transpose.mayaNegHoles =
      B₀.image (fun t ↦ -(2 * t)) ∪ B₁.image (fun t ↦ -(2 * t) + 1) := by
    ext s; simp only [YoungDiagram.mem_mayaNegHoles, Finset.mem_union, Finset.mem_image, B₀, B₁,
      Finset.mem_filter, Finset.mem_Icc]
    refine ⟨fun ⟨hs0, hs⟩ ↦ ?_, fun h ↦ ?_⟩
    · have hsge : -(ν.transpose.colLen 0 : ℤ) ≤ s :=
        not_lt.mp fun hlt ↦ hs (ν.transpose.mem_mayaBeadSet_of_lt hlt)
      by_cases hpar : s % 2 = 0
      · exact Or.inl ⟨(-s) / 2,
          ⟨⟨by omega, by omega⟩, by rwa [show -(2 * ((-s) / 2)) = s by omega]⟩, by omega⟩
      · exact Or.inr ⟨(1 - s) / 2,
          ⟨⟨by omega, by omega⟩, by rwa [show -(2 * ((1 - s) / 2)) + 1 = s by omega]⟩, by omega⟩
    · rcases h with ⟨t, ⟨⟨ht1, _⟩, ht⟩, rfl⟩ | ⟨t, ⟨⟨ht1, _⟩, ht⟩, rfl⟩ <;> exact ⟨by omega, ht⟩
  have hdisj : Disjoint (B₀.image (fun t ↦ -(2 * t))) (B₁.image (fun t ↦ -(2 * t) + 1)) :=
    Finset.disjoint_left.mpr fun s hs0 hs1 ↦ by
      rcases Finset.mem_image.mp hs0 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hs1 with ⟨_, _, heq⟩; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega),
    Finset.card_image_of_injective _ (fun _ _ h ↦ by omega), heps3, heps4]

/-- Charge-zero balance relation $\varepsilon_1(\nu;+\infty) + \varepsilon_2(\nu;+\infty) =
\varepsilon_3(\nu;+\infty) + \varepsilon_4(\nu;+\infty)$ from Remark 3.2
(`mayaEdgeSeq_charge_zero`). -/
theorem eps1Inf_add_eps2Inf_eq_eps3Inf_add_eps4Inf (ν : YoungDiagram) :
    eps1Inf ν + eps2Inf ν = eps3Inf ν + eps4Inf ν := by
  rw [← card_mayaPosBeads_transpose_eq_epsInf_add, ← card_mayaNegHoles_transpose_eq_epsInf_add]
  exact (mayaEdgeSeq_charge_zero ν.transpose).2.2

private lemma nat_eq_of_forall_le_iff {a b : ℕ} (h : ∀ j : ℕ, a ≤ j ↔ b ≤ j) : a = b :=
  le_antisymm ((h b).mpr le_rfl) ((h a).mp le_rfl)
private lemma even_compl_max_neg {ν : YoungDiagram}
    (heven : (⋃ k : ℤ, antiDiagGridCompl ν (2 * k)) = ⋃ k : ℤ, diagGridCompl ν (2 * k))
    (d : ℤ) (m : ℕ) :
    max (rho1 ν - eps2 ν ((m : ℤ) - 1) - d.toNat)
        (rho2 ν - eps1 ν ((m : ℤ) - 1) - (-d).toNat) =
      max (sliceOffsetI ν 0 (2 * d)) (sliceOffsetJ ν 0 (2 * d) - m) := by
  have hgrid := (even_complL_iff_grid ν 0).mp heven
  refine nat_eq_of_forall_le_iff fun j ↦ ?_
  have hj := hgrid d j (j + m)
  have hsub : (j : ℤ) - ((j + m : ℕ) : ℤ) = -(m : ℤ) := by omega
  have hmin : min j (j + m) = j := by omega
  have hn : -(m : ℤ) ≤ 0 := by omega
  rw [hsub, hmin, sliceOffsetI_two_mul, sliceOffsetJ_two_mul, ite_eq_left hn, ite_eq_left hn,
    zero_add, zero_add, show - -(m : ℤ) - 1 = (m : ℤ) - 1 by ring] at hj; omega
private lemma even_compl_max_pos {ν : YoungDiagram}
    (heven : (⋃ k : ℤ, antiDiagGridCompl ν (2 * k)) = ⋃ k : ℤ, diagGridCompl ν (2 * k))
    (d : ℤ) {m : ℕ} (hm : 1 ≤ m) :
    max (rho1 ν - eps4 ν m - d.toNat) (rho2 ν - eps3 ν m - (-d).toNat) =
      max (sliceOffsetI ν 0 (2 * d) - m) (sliceOffsetJ ν 0 (2 * d)) := by
  have hgrid := (even_complL_iff_grid ν 0).mp heven
  refine nat_eq_of_forall_le_iff fun j ↦ ?_
  have hj := hgrid d (j + m) j
  have hsub : ((j + m : ℕ) : ℤ) - (j : ℤ) = (m : ℤ) := by omega
  have hmin : min (j + m) j = j := by omega
  have hp : ¬((m : ℤ) ≤ 0) := by omega
  rw [hsub, hmin, sliceOffsetI_two_mul, sliceOffsetJ_two_mul, ite_eq_right hp, ite_eq_right hp,
    zero_add, zero_add] at hj; omega
private lemma sliceOffset_zero_zero (ν : YoungDiagram) :
    sliceOffsetI ν 0 (2 * (0 : ℤ)) = rho1 ν ∧ sliceOffsetJ ν 0 (2 * (0 : ℤ)) = rho2 ν := by
  rw [sliceOffsetI_two_mul, sliceOffsetJ_two_mul, ite_eq_left (le_refl 0), ite_eq_left (le_refl 0),
    show -(0 : ℤ) - 1 = -1 by rfl, eps2_of_lt_zero _ (by decide), eps1_of_lt_zero _ (by decide)]
  omega
private lemma even_compl_at_zero_asymp {ν : YoungDiagram}
    (heven : (⋃ k : ℤ, antiDiagGridCompl ν (2 * k)) = ⋃ k : ℤ, diagGridCompl ν (2 * k)) :
    max (rho1 ν - eps2Inf ν) (rho2 ν - eps1Inf ν) = rho1 ν ∧
      max (rho1 ν - eps4Inf ν) (rho2 ν - eps3Inf ν) = rho2 ν := by
  obtain ⟨hI0, hJ0⟩ := sliceOffset_zero_zero ν
  let M : ℕ := rho1 ν + rho2 ν + varrho ν + 1
  have hM1 : 1 ≤ M := by dsimp only [M]; omega
  have hrowR := rowLen_le_varrho ν; have hcolR := colLen_le_varrho ν
  have hA := even_compl_max_neg heven 0 M; have hB := even_compl_max_pos heven 0 hM1
  have hsubA : rho2 ν - M = 0 := Nat.sub_eq_zero_of_le (by dsimp only [M]; omega)
  have hsubB : rho1 ν - M = 0 := Nat.sub_eq_zero_of_le (by dsimp only [M]; omega)
  rw [hI0, hJ0, eps2_eq_eps2Inf_of_ge ν (by dsimp only [M]; omega),
    eps1_eq_eps1Inf_of_ge ν (by dsimp only [M]; omega), Int.toNat_zero, neg_zero, Int.toNat_zero,
    Nat.sub_zero, Nat.sub_zero, hsubA] at hA
  rw [hI0, hJ0, eps4_eq_eps4Inf_of_ge ν (by dsimp only [M]; omega),
    eps3_eq_eps3Inf_of_ge ν (by dsimp only [M]; omega), Int.toNat_zero, neg_zero, Int.toNat_zero,
    Nat.sub_zero, Nat.sub_zero, hsubB] at hB
  exact ⟨by omega, by omega⟩

/-- **Lemma 3.22**: if $\nu \neq \emptyset$ and
$\bigcup_{k \in \mathbb{Z}} (\widetilde{\mathcal{S}}_{2k}(\nu))^c =
\bigcup_{k \in \mathbb{Z}} (\mathcal{S}_{2k}(\nu))^c$, then $\rho_1(\nu) = \rho_2(\nu) \ge 1$. -/
theorem rho1_eq_rho2_and_pos_of_even_compl_eq {ν : YoungDiagram} (hν : ν ≠ ⊥)
    (heven : (⋃ k : ℤ, antiDiagGridCompl ν (2 * k)) = ⋃ k : ℤ, diagGridCompl ν (2 * k)) :
    rho1 ν = rho2 ν ∧ 1 ≤ rho1 ν := by
  have hbal := eps1Inf_add_eps2Inf_eq_eps3Inf_add_eps4Inf ν
  have hr1 : rho1 ν = max (eps2Inf ν) (eps4Inf ν) := rfl
  have hr2 : rho2 ν = max (eps1Inf ν) (eps3Inf ν) := rfl
  obtain ⟨hA, hB⟩ := even_compl_at_zero_asymp heven
  obtain ⟨hI0, hJ0⟩ := sliceOffset_zero_zero ν
  have hrowR := rowLen_le_varrho ν; have hcolR := colLen_le_varrho ν
  have heq : rho1 ν = rho2 ν := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hB1 := even_compl_max_pos heven 0 (varrho_pos ν)
      rw [hI0, hJ0, eps4_eq_eps4Inf_of_ge ν (by omega), eps3_eq_eps3Inf_of_ge ν (by omega),
        Int.toNat_zero, neg_zero, Int.toNat_zero, Nat.sub_zero, Nat.sub_zero] at hB1
      have := varrho_pos ν; omega
    · have hA1 := even_compl_max_neg heven 0 (varrho ν + 1)
      rw [hI0, hJ0, eps2_eq_eps2Inf_of_ge ν (by omega), eps1_eq_eps1Inf_of_ge ν (by omega),
        Int.toNat_zero, neg_zero, Int.toNat_zero, Nat.sub_zero, Nat.sub_zero] at hA1; omega
  exact ⟨heq, by_contra fun h0 ↦ hν ((eq_bot_iff_rho_eq_zero ν).mpr ⟨by omega, by omega⟩)⟩

/-- **Lemma 3.23**: if $\nu \neq \emptyset$ and
$\bigcup_{k \in \mathbb{Z}} (\widetilde{\mathcal{S}}_{2k}(\nu))^c =
\bigcup_{k \in \mathbb{Z}} (\mathcal{S}_{2k}(\nu))^c$, then either
$\varepsilon_1(\nu;+\infty) \ge 1, \varepsilon_2(\nu;+\infty) = \varepsilon_3(\nu;+\infty) = 0,
\varepsilon_4(\nu;+\infty) \ge 1$ or
$\varepsilon_1(\nu;+\infty) = \varepsilon_4(\nu;+\infty) = 0,
\varepsilon_2(\nu;+\infty) \ge 1, \varepsilon_3(\nu;+\infty) \ge 1$. -/
theorem epsInf_dichotomy_of_even_compl_eq {ν : YoungDiagram} (hν : ν ≠ ⊥)
    (heven : (⋃ k : ℤ, antiDiagGridCompl ν (2 * k)) = ⋃ k : ℤ, diagGridCompl ν (2 * k)) :
    (1 ≤ eps1Inf ν ∧ eps2Inf ν = 0 ∧ eps3Inf ν = 0 ∧ 1 ≤ eps4Inf ν) ∨
      (eps1Inf ν = 0 ∧ 1 ≤ eps2Inf ν ∧ 1 ≤ eps3Inf ν ∧ eps4Inf ν = 0) := by
  obtain ⟨hρ, hpos⟩ := rho1_eq_rho2_and_pos_of_even_compl_eq hν heven
  obtain ⟨hA, hB⟩ := even_compl_at_zero_asymp heven
  have hr1 : rho1 ν = max (eps2Inf ν) (eps4Inf ν) := rfl
  have hr2 : rho2 ν = max (eps1Inf ν) (eps3Inf ν) := rfl
  omega

/-- **Lemma 3.25**: if $\nu \neq \emptyset$ and
$\bigcup_{k \in \mathbb{Z}} (\widetilde{\mathcal{S}}_{2k}(\nu))^c =
\bigcup_{k \in \mathbb{Z}} (\mathcal{S}_{2k}(\nu))^c$, then uniformly across all
$1 \le b \le \rho_1(\nu) = \rho_2(\nu)$ either the odd-staircase branch $(*)$ or the
even-staircase branch $(**)$ holds. -/
theorem eps_step_dichotomy_of_even_compl_eq {ν : YoungDiagram} (hν : ν ≠ ⊥)
    (heven : (⋃ k : ℤ, antiDiagGridCompl ν (2 * k)) = ⋃ k : ℤ, diagGridCompl ν (2 * k)) :
    (∀ b : ℕ, 1 ≤ b → b ≤ rho1 ν →
      eps1 ν ((b : ℤ) - 1) = b ∧ eps2Inf ν = 0 ∧ eps3Inf ν = 0 ∧ eps4 ν b = b) ∨
    (∀ b : ℕ, 1 ≤ b → b ≤ rho1 ν →
      eps1Inf ν = 0 ∧ eps2 ν ((b : ℤ) - 1) = b ∧ eps3 ν b = b ∧ eps4Inf ν = 0) := by
  obtain ⟨hρ, _⟩ := rho1_eq_rho2_and_pos_of_even_compl_eq hν heven
  have hr1 : rho1 ν = max (eps2Inf ν) (eps4Inf ν) := rfl
  have hr2 : rho2 ν = max (eps1Inf ν) (eps3Inf ν) := rfl
  let M : ℕ := rho1 ν + varrho ν + 1
  have hM : 1 ≤ M := by dsimp only [M]; omega
  have hrowR := rowLen_le_varrho ν; have hcolR := colLen_le_varrho ν
  have he1M : eps1 ν ((M : ℤ) - 1) = eps1Inf ν :=
    eps1_eq_eps1Inf_of_ge ν (by dsimp only [M]; omega)
  have he2M : eps2 ν ((M : ℤ) - 1) = eps2Inf ν :=
    eps2_eq_eps2Inf_of_ge ν (by dsimp only [M]; omega)
  have he3M : eps3 ν M = eps3Inf ν := eps3_eq_eps3Inf_of_ge ν (by dsimp only [M]; omega)
  have he4M : eps4 ν M = eps4Inf ν := eps4_eq_eps4Inf_of_ge ν (by dsimp only [M]; omega)
  rcases epsInf_dichotomy_of_even_compl_eq hν heven with ⟨_, he2, he3, _⟩ | ⟨he1, _, _, he4⟩
  · refine Or.inl fun b hb1 hb2 ↦ ?_
    have hpb : ¬((b : ℤ) ≤ 0) := by omega
    have hnb : -(b : ℤ) ≤ 0 := by omega
    have hpos_neg := even_compl_max_neg heven b M
    have hneg_pos := even_compl_max_pos heven (-(b : ℤ)) hM
    rw [he1M, he2M, sliceOffsetI_two_mul, sliceOffsetJ_two_mul, ite_eq_right hpb, ite_eq_right hpb,
      Int.toNat_natCast, Int.toNat_of_nonpos hnb] at hpos_neg
    rw [he3M, he4M, sliceOffsetI_two_mul, sliceOffsetJ_two_mul, ite_eq_left hnb, ite_eq_left hnb,
      show - -(b : ℤ) - 1 = (b : ℤ) - 1 by ring, Int.toNat_of_nonpos hnb, neg_neg,
      Int.toNat_natCast] at hneg_pos
    simp only [zero_add, Nat.sub_zero] at hpos_neg hneg_pos
    have := eps2_le_eps2Inf ν ((b : ℤ) - 1); have := eps3_le_eps3Inf ν b
    have := eps1_le_rho2 ν ((b : ℤ) - 1); have := eps4_le_rho1 ν b
    have : rho1 ν - eps2 ν ((b : ℤ) - 1) - M = 0 := Nat.sub_eq_zero_of_le (by dsimp only [M]; omega)
    have : rho2 ν - eps3 ν b - M = 0 := Nat.sub_eq_zero_of_le (by dsimp only [M]; omega); omega
  · refine Or.inr fun b hb1 hb2 ↦ ?_
    have hpb : ¬((b : ℤ) ≤ 0) := by omega
    have hnb : -(b : ℤ) ≤ 0 := by omega
    have hpos_pos := even_compl_max_pos heven b hM
    have hneg_neg := even_compl_max_neg heven (-(b : ℤ)) M
    rw [he3M, he4M, sliceOffsetI_two_mul, sliceOffsetJ_two_mul, ite_eq_right hpb, ite_eq_right hpb,
      Int.toNat_natCast, Int.toNat_of_nonpos hnb] at hpos_pos
    rw [he1M, he2M, sliceOffsetI_two_mul, sliceOffsetJ_two_mul, ite_eq_left hnb, ite_eq_left hnb,
      show - -(b : ℤ) - 1 = (b : ℤ) - 1 by ring, Int.toNat_of_nonpos hnb, neg_neg,
      Int.toNat_natCast] at hneg_neg
    simp only [zero_add, Nat.sub_zero] at hpos_pos hneg_neg
    have := eps1_le_eps1Inf ν ((b : ℤ) - 1); have := eps4_le_eps4Inf ν b
    have := eps2_le_rho1 ν ((b : ℤ) - 1); have := eps3_le_rho2 ν b
    have : rho1 ν - eps4 ν b - M = 0 := Nat.sub_eq_zero_of_le (by dsimp only [M]; omega)
    have : rho2 ν - eps1 ν ((b : ℤ) - 1) - M = 0 := Nat.sub_eq_zero_of_le (by dsimp only [M]; omega)
    omega

/-- Pointwise specialization of **Lemma 3.25** at a given
$1 \le b \le \rho_1(\nu)$. -/
theorem eps_step_dichotomy_at_of_even_compl_eq {ν : YoungDiagram} (hν : ν ≠ ⊥)
    (heven : (⋃ k : ℤ, antiDiagGridCompl ν (2 * k)) = ⋃ k : ℤ, diagGridCompl ν (2 * k))
    {b : ℕ} (hb1 : 1 ≤ b) (hb2 : b ≤ rho1 ν) :
    (eps1 ν ((b : ℤ) - 1) = b ∧ eps2Inf ν = 0 ∧ eps3Inf ν = 0 ∧ eps4 ν b = b) ∨
      (eps1Inf ν = 0 ∧ eps2 ν ((b : ℤ) - 1) = b ∧ eps3 ν b = b ∧ eps4Inf ν = 0) :=
  (eps_step_dichotomy_of_even_compl_eq hν heven).imp (fun h ↦ h b hb1 hb2) (fun h ↦ h b hb1 hb2)
/-- **Lemma 3.24**: initial $b = 1$ dichotomy for $\nu \neq \emptyset$
under $\bigcup_{k \in \mathbb{Z}} (\widetilde{\mathcal{S}}_{2k}(\nu))^c =
\bigcup_{k \in \mathbb{Z}} (\mathcal{S}_{2k}(\nu))^c$. -/
theorem eps_initial_dichotomy_of_even_compl_eq {ν : YoungDiagram} (hν : ν ≠ ⊥)
    (heven : (⋃ k : ℤ, antiDiagGridCompl ν (2 * k)) = ⋃ k : ℤ, diagGridCompl ν (2 * k)) :
    (eps1 ν 0 = 1 ∧ eps2Inf ν = 0 ∧ eps3Inf ν = 0 ∧ eps4 ν 1 = 1) ∨
      (eps1Inf ν = 0 ∧ eps2 ν 0 = 1 ∧ eps3 ν 1 = 1 ∧ eps4Inf ν = 0) := by
  obtain ⟨_, hpos⟩ := rho1_eq_rho2_and_pos_of_even_compl_eq hν heven
  simpa using eps_step_dichotomy_at_of_even_compl_eq hν heven le_rfl hpos

/-! ### 4. Maya edge-sequence characterizations (Eqs. (24)–(25)) and staircase uniqueness -/

private lemma eq_of_transpose_edgeSeq_eq {ν μ : YoungDiagram}
    (h : ∀ s : ℤ, ν.transpose.edgeSeq s = μ.transpose.edgeSeq s) : ν = μ := by
  have ht : ν.transpose = μ.transpose := by
    rw [← YoungDiagram.mayaBeadSet_inj]; ext s
    rw [← YoungDiagram.edgeSeq_eq_one_iff, ← YoungDiagram.edgeSeq_eq_one_iff, h s]
  simpa using congrArg YoungDiagram.transpose ht
private lemma step_zero_one_of_prefix_sum {F : ℤ → ℕ} {Finf ρ : ℕ} {a : ℤ} {g : ℤ → ℤ}
    (hF_lt : F (a - 1) = 0)
    (hstep : ∀ i, (F (i + 1) : ℤ) - F i = if a ≤ i + 1 then g (i + 1) else 0)
    (hmono : Monotone F) (hle : ∀ i, F i ≤ Finf) (hInf : Finf = ρ)
    (hb : ∀ b : ℕ, 1 ≤ b → b ≤ ρ → F (a + (b : ℤ) - 1) = b) :
    (∀ k : ℕ, k < ρ → g (a + (k : ℤ)) = 1) ∧ (∀ k : ℕ, ρ ≤ k → g (a + (k : ℤ)) = 0) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · have h1 : F (a + (k : ℤ)) = k + 1 := by
      convert hb (k + 1) (by omega) (by omega) using 2; push_cast; ring
    have h0 : F (a + (k : ℤ) - 1) = k := by
      rcases eq_or_ne k 0 with rfl | hne
      · simpa using hF_lt
      · simpa [Nat.cast_sub (Nat.pos_of_ne_zero hne), add_sub_assoc] using
          hb k (by omega) (by omega)
    have hs := hstep (a + (k : ℤ) - 1)
    rw [show a + (k : ℤ) - 1 + 1 = a + (k : ℤ) by ring, h1, h0,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h] at hs; omega
  · have hlow : ρ ≤ F (a + (k : ℤ) - 1) := by
      rcases eq_or_ne ρ 0 with rfl | hpos
      · exact Nat.zero_le _
      · rw [← hb ρ (by omega) le_rfl]; exact hmono (by omega)
    have hhigh1 := (hle (a + (k : ℤ) - 1)).trans hInf.le
    have hlow2 := hlow.trans (hmono (by omega : a + (k : ℤ) - 1 ≤ a + (k : ℤ)))
    have hhigh2 := (hle (a + (k : ℤ))).trans hInf.le
    have hs := hstep (a + (k : ℤ) - 1)
    rw [show a + (k : ℤ) - 1 + 1 = a + (k : ℤ) by ring,
      ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h] at hs; omega
private lemma edgeSeq_two_mul_of_eps1 {ν : YoungDiagram} {ρ : ℕ}
    (hInf : eps1Inf ν = ρ) (hb : ∀ b : ℕ, 1 ≤ b → b ≤ ρ → eps1 ν ((b : ℤ) - 1) = b) :
    (∀ t : ℕ, t < ρ → ν.transpose.edgeSeq (2 * (t : ℤ)) = 1) ∧
      (∀ t : ℕ, ρ ≤ t → ν.transpose.edgeSeq (2 * (t : ℤ)) = -1) := by
  obtain ⟨h1, h0⟩ := step_zero_one_of_prefix_sum (a := 0)
    (g := fun t ↦ (ν.transpose.edgeSeq (2 * t) + 1) / 2)
    (eps1_of_lt_zero ν (by omega)) (eps1_add_one ν) (eps1_mono ν) (eps1_le_eps1Inf ν) hInf
    (fun b hb1 hb2 ↦ by simpa using hb b hb1 hb2)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht' := h1 t ht; rw [zero_add] at ht'
    rcases ν.transpose.edgeSeq_mem_pair (2 * (t : ℤ)) with hp | hp <;>
      [exact hp; (rw [hp] at ht'; omega)]
  · have ht' := h0 t ht; rw [zero_add] at ht'
    rcases ν.transpose.edgeSeq_mem_pair (2 * (t : ℤ)) with hp | hp <;>
      [(rw [hp] at ht'; omega); exact hp]
private lemma edgeSeq_two_mul_add_one_of_eps2 {ν : YoungDiagram} {ρ : ℕ}
    (hInf : eps2Inf ν = ρ) (hb : ∀ b : ℕ, 1 ≤ b → b ≤ ρ → eps2 ν ((b : ℤ) - 1) = b) :
    (∀ t : ℕ, t < ρ → ν.transpose.edgeSeq (2 * (t : ℤ) + 1) = 1) ∧
      (∀ t : ℕ, ρ ≤ t → ν.transpose.edgeSeq (2 * (t : ℤ) + 1) = -1) := by
  obtain ⟨h1, h0⟩ := step_zero_one_of_prefix_sum (a := 0)
    (g := fun t ↦ (ν.transpose.edgeSeq (2 * t + 1) + 1) / 2)
    (eps2_of_lt_zero ν (by omega)) (eps2_add_one ν) (eps2_mono ν) (eps2_le_eps2Inf ν) hInf
    (fun b hb1 hb2 ↦ by simpa using hb b hb1 hb2)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have ht' := h1 t ht; rw [zero_add] at ht'
    rcases ν.transpose.edgeSeq_mem_pair (2 * (t : ℤ) + 1) with hp | hp <;>
      [exact hp; (rw [hp] at ht'; omega)]
  · have ht' := h0 t ht; rw [zero_add] at ht'
    rcases ν.transpose.edgeSeq_mem_pair (2 * (t : ℤ) + 1) with hp | hp <;>
      [(rw [hp] at ht'; omega); exact hp]
private lemma edgeSeq_neg_two_mul_of_eps3 {ν : YoungDiagram} {ρ : ℕ}
    (hInf : eps3Inf ν = ρ) (hb : ∀ b : ℕ, 1 ≤ b → b ≤ ρ → eps3 ν b = b) :
    (∀ t : ℕ, 1 ≤ t → t ≤ ρ → ν.transpose.edgeSeq (-2 * (t : ℤ)) = -1) ∧
      (∀ t : ℕ, 1 ≤ t → ρ + 1 ≤ t → ν.transpose.edgeSeq (-2 * (t : ℤ)) = 1) := by
  obtain ⟨h1, h0⟩ := step_zero_one_of_prefix_sum (a := 1)
    (g := fun t ↦ (1 - ν.transpose.edgeSeq (-2 * t)) / 2)
    (eps3_of_lt_one ν (by omega)) (eps3_add_one ν) (eps3_mono ν) (eps3_le_eps3Inf ν) hInf
    (fun b hb1 hb2 ↦ by simpa [add_sub_cancel_left] using hb b hb1 hb2)
  refine ⟨fun t ht1 ht2 ↦ ?_, fun t ht1 ht2 ↦ ?_⟩
  · have ht' := h1 (t - 1) (by omega)
    rw [show (1 : ℤ) + ((t - 1 : ℕ) : ℤ) = (t : ℤ) by omega] at ht'
    rcases ν.transpose.edgeSeq_mem_pair (-2 * (t : ℤ)) with hp | hp <;>
      [(rw [hp] at ht'; omega); exact hp]
  · have ht' := h0 (t - 1) (by omega)
    rw [show (1 : ℤ) + ((t - 1 : ℕ) : ℤ) = (t : ℤ) by omega] at ht'
    rcases ν.transpose.edgeSeq_mem_pair (-2 * (t : ℤ)) with hp | hp <;>
      [exact hp; (rw [hp] at ht'; omega)]
private lemma edgeSeq_neg_two_mul_add_one_of_eps4 {ν : YoungDiagram} {ρ : ℕ}
    (hInf : eps4Inf ν = ρ) (hb : ∀ b : ℕ, 1 ≤ b → b ≤ ρ → eps4 ν b = b) :
    (∀ t : ℕ, 1 ≤ t → t ≤ ρ → ν.transpose.edgeSeq (-2 * (t : ℤ) + 1) = -1) ∧
      (∀ t : ℕ, 1 ≤ t → ρ + 1 ≤ t → ν.transpose.edgeSeq (-2 * (t : ℤ) + 1) = 1) := by
  obtain ⟨h1, h0⟩ := step_zero_one_of_prefix_sum (a := 1)
    (g := fun t ↦ (1 - ν.transpose.edgeSeq (-2 * t + 1)) / 2)
    (eps4_of_lt_one ν (by omega)) (eps4_add_one ν) (eps4_mono ν) (eps4_le_eps4Inf ν) hInf
    (fun b hb1 hb2 ↦ by simpa [add_sub_cancel_left] using hb b hb1 hb2)
  refine ⟨fun t ht1 ht2 ↦ ?_, fun t ht1 ht2 ↦ ?_⟩
  · have ht' := h1 (t - 1) (by omega)
    rw [show (1 : ℤ) + ((t - 1 : ℕ) : ℤ) = (t : ℤ) by omega] at ht'
    rcases ν.transpose.edgeSeq_mem_pair (-2 * (t : ℤ) + 1) with hp | hp <;>
      [(rw [hp] at ht'; omega); exact hp]
  · have ht' := h0 (t - 1) (by omega)
    rw [show (1 : ℤ) + ((t - 1 : ℕ) : ℤ) = (t : ℤ) by omega] at ht'
    rcases ν.transpose.edgeSeq_mem_pair (-2 * (t : ℤ) + 1) with hp | hp <;>
      [exact hp; (rw [hp] at ht'; omega)]
private lemma int_four_ray_cases (s : ℤ) :
    (∃ t : ℕ, s = 2 * (t : ℤ)) ∨ (∃ t : ℕ, s = 2 * (t : ℤ) + 1) ∨
      (∃ t : ℕ, 1 ≤ t ∧ s = -2 * (t : ℤ)) ∨ (∃ t : ℕ, 1 ≤ t ∧ s = -2 * (t : ℤ) + 1) := by
  by_cases hs : 0 ≤ s
  · by_cases hp : s % 2 = 0
    · exact Or.inl ⟨(s / 2).toNat, by omega⟩
    · exact Or.inr (Or.inl ⟨(s / 2).toNat, by omega⟩)
  · by_cases hp : s % 2 = 0
    · exact Or.inr (Or.inr (Or.inl ⟨((-s) / 2).toNat, by omega, by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨((1 - s) / 2).toNat, by omega, by omega⟩))

/-- **Equation (24)**: under $\rho_1(\nu) = \rho_2(\nu) \ge 1$, the
odd-staircase shift-counter equations, the six-clause piecewise formula for $\nu'(s)$, and
$\nu = (2\rho_1(\nu) - 1, \dots, 2, 1)$ are equivalent. -/
theorem odd_staircase_characterization_tfae {ν : YoungDiagram}
    (hρ : rho1 ν = rho2 ν) (hpos : 1 ≤ rho1 ν) :
    List.TFAE
      [∀ b : ℕ, 1 ≤ b → b ≤ rho1 ν →
        eps1 ν ((b : ℤ) - 1) = b ∧ eps2Inf ν = 0 ∧ eps3Inf ν = 0 ∧ eps4 ν b = b,
       (∀ t : ℕ, t ≤ rho1 ν - 1 → ν.transpose.edgeSeq (2 * (t : ℤ)) = 1) ∧
        (∀ t : ℕ, rho1 ν ≤ t → ν.transpose.edgeSeq (2 * (t : ℤ)) = -1) ∧
        (∀ t : ℕ, ν.transpose.edgeSeq (2 * (t : ℤ) + 1) = -1) ∧
        (∀ t : ℕ, 1 ≤ t → ν.transpose.edgeSeq (-2 * (t : ℤ)) = 1) ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ rho1 ν → ν.transpose.edgeSeq (-2 * (t : ℤ) + 1) = -1) ∧
        (∀ t : ℕ, rho1 ν + 1 ≤ t → ν.transpose.edgeSeq (-2 * (t : ℤ) + 1) = 1),
       ν = YoungDiagram.staircase (2 * rho1 ν - 1)] := by
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨_, he2, he3, _⟩ := h 1 le_rfl hpos
    have hr1 : rho1 ν = max (eps2Inf ν) (eps4Inf ν) := rfl
    have hr2 : rho2 ν = max (eps1Inf ν) (eps3Inf ν) := rfl
    have he4 : eps4Inf ν = rho1 ν := by omega
    have he1 : eps1Inf ν = rho1 ν := by omega
    obtain ⟨h1a, h1b⟩ := edgeSeq_two_mul_of_eps1 he1 fun b hb1 hb2 ↦ (h b hb1 hb2).1
    obtain ⟨_, h2b⟩ := edgeSeq_two_mul_add_one_of_eps2 he2 fun _ hb1 _ ↦ absurd hb1 (by omega)
    obtain ⟨_, h3b⟩ := edgeSeq_neg_two_mul_of_eps3 he3 fun _ hb1 _ ↦ absurd hb1 (by omega)
    obtain ⟨h4a, h4b⟩ := edgeSeq_neg_two_mul_add_one_of_eps4 he4 fun b hb1 hb2 ↦ (h b hb1 hb2).2.2.2
    exact ⟨fun t ht ↦ h1a t (by omega), h1b, fun t ↦ h2b t (Nat.zero_le t),
      fun t ht ↦ h3b t ht ht, h4a, fun t ht ↦ h4b t (by omega) ht⟩
  tfae_have 2 → 3 := fun ⟨c1, c2, c3, c4, c5, c6⟩ ↦
    eq_of_transpose_edgeSeq_eq fun s ↦ by
      rw [YoungDiagram.staircase_transpose, YoungDiagram.edgeSeq_staircase]
      rcases int_four_ray_cases s with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, ht1, rfl⟩ | ⟨t, ht1, rfl⟩
      · by_cases ht : t ≤ rho1 ν - 1 <;>
          [rw [c1 t ht]; rw [c2 t (by omega)]] <;> (split_ifs <;> omega)
      · rw [c3 t]; split_ifs <;> omega
      · rw [c4 t ht1]; split_ifs <;> omega
      · by_cases ht : t ≤ rho1 ν <;>
          [rw [c5 t ht1 ht]; rw [c6 t (by omega)]] <;> (split_ifs <;> omega)
  tfae_have 3 → 1 := fun hν b hb1 hb2 ↦ by
    obtain ⟨r, hr⟩ : ∃ r : ℕ, rho1 ν = r + 1 := ⟨rho1 ν - 1, by omega⟩
    rw [show 2 * rho1 ν - 1 = 2 * r + 1 by omega] at hν
    rw [hν, eps1_staircase_two_mul_add_one, eps2Inf_staircase_two_mul_add_one,
      eps3Inf_staircase_two_mul_add_one, eps4_staircase_two_mul_add_one]
    exact ⟨by omega, rfl, rfl, by omega⟩
  tfae_finish

/-- **Equation (25)**: under $\rho_1(\nu) = \rho_2(\nu) \ge 1$, the
even-staircase shift-counter equations, the six-clause piecewise formula for $\nu'(s)$, and
$\nu = (2\rho_1(\nu), \dots, 2, 1)$ are equivalent. -/
theorem even_staircase_characterization_tfae {ν : YoungDiagram}
    (hρ : rho1 ν = rho2 ν) (hpos : 1 ≤ rho1 ν) :
    List.TFAE
      [∀ b : ℕ, 1 ≤ b → b ≤ rho1 ν →
        eps1Inf ν = 0 ∧ eps2 ν ((b : ℤ) - 1) = b ∧ eps3 ν b = b ∧ eps4Inf ν = 0,
       (∀ t : ℕ, ν.transpose.edgeSeq (2 * (t : ℤ)) = -1) ∧
        (∀ t : ℕ, t ≤ rho1 ν - 1 → ν.transpose.edgeSeq (2 * (t : ℤ) + 1) = 1) ∧
        (∀ t : ℕ, rho1 ν ≤ t → ν.transpose.edgeSeq (2 * (t : ℤ) + 1) = -1) ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ rho1 ν → ν.transpose.edgeSeq (-2 * (t : ℤ)) = -1) ∧
        (∀ t : ℕ, rho1 ν + 1 ≤ t → ν.transpose.edgeSeq (-2 * (t : ℤ)) = 1) ∧
        (∀ t : ℕ, 1 ≤ t → ν.transpose.edgeSeq (-2 * (t : ℤ) + 1) = 1),
       ν = YoungDiagram.staircase (2 * rho1 ν)] := by
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨he1, _, _, he4⟩ := h 1 le_rfl hpos
    have hr1 : rho1 ν = max (eps2Inf ν) (eps4Inf ν) := rfl
    have hr2 : rho2 ν = max (eps1Inf ν) (eps3Inf ν) := rfl
    have he2 : eps2Inf ν = rho1 ν := by omega
    have he3 : eps3Inf ν = rho1 ν := by omega
    obtain ⟨_, h1b⟩ := edgeSeq_two_mul_of_eps1 he1 fun _ hb1 _ ↦ absurd hb1 (by omega)
    obtain ⟨h2a, h2b⟩ := edgeSeq_two_mul_add_one_of_eps2 he2 fun b hb1 hb2 ↦ (h b hb1 hb2).2.1
    obtain ⟨h3a, h3b⟩ := edgeSeq_neg_two_mul_of_eps3 he3 fun b hb1 hb2 ↦ (h b hb1 hb2).2.2.1
    obtain ⟨_, h4b⟩ := edgeSeq_neg_two_mul_add_one_of_eps4 he4 fun _ hb1 _ ↦ absurd hb1 (by omega)
    exact ⟨fun t ↦ h1b t (Nat.zero_le t), fun t ht ↦ h2a t (by omega), h2b,
      h3a, fun t ht ↦ h3b t (by omega) ht, fun t ht ↦ h4b t ht ht⟩
  tfae_have 2 → 3 := fun ⟨c1, c2, c3, c4, c5, c6⟩ ↦
    eq_of_transpose_edgeSeq_eq fun s ↦ by
      rw [YoungDiagram.staircase_transpose, YoungDiagram.edgeSeq_staircase]
      rcases int_four_ray_cases s with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, ht1, rfl⟩ | ⟨t, ht1, rfl⟩
      · rw [c1 t]; split_ifs <;> push_cast at * <;> omega
      · by_cases ht : t ≤ rho1 ν - 1 <;> [rw [c2 t ht]; rw [c3 t (by omega)]] <;>
          (split_ifs <;> push_cast at * <;> omega)
      · by_cases ht : t ≤ rho1 ν <;> [rw [c4 t ht1 ht]; rw [c5 t (by omega)]] <;>
          (split_ifs <;> push_cast at * <;> omega)
      · rw [c6 t ht1]; split_ifs <;> push_cast at * <;> omega
  tfae_have 3 → 1 := fun hν b hb1 hb2 ↦ by
    set r := rho1 ν
    rw [hν, eps1Inf_staircase_two_mul, eps2_staircase_two_mul, eps3_staircase_two_mul,
      eps4Inf_staircase_two_mul]
    exact ⟨rfl, by omega, by omega, rfl⟩
  tfae_finish

private lemma exists_staircase_pos_of_even_compl_eq {ν : YoungDiagram} (hν : ν ≠ ⊥)
    (heven : (⋃ k : ℤ, antiDiagGridCompl ν (2 * k)) = ⋃ k : ℤ, diagGridCompl ν (2 * k)) :
    ∃ m : ℕ, 1 ≤ m ∧ ν = YoungDiagram.staircase m := by
  obtain ⟨hρ, hpos⟩ := rho1_eq_rho2_and_pos_of_even_compl_eq hν heven
  rcases eps_step_dichotomy_of_even_compl_eq hν heven with hodd | hev
  · exact ⟨2 * rho1 ν - 1, by omega,
      ((odd_staircase_characterization_tfae hρ hpos).out 1 3).mp hodd⟩
  · exact ⟨2 * rho1 ν, by omega, ((even_staircase_characterization_tfae hρ hpos).out 1 3).mp hev⟩

/-- **Remark 3.26**: compatibility of Lemma 3.25 with the odd-slice complement condition —
even-slice grid-complement symmetry already forces odd-slice grid-complement symmetry. -/
theorem iUnion_antiDiagGridCompl_two_mul_sub_one_of_two_mul {ν : YoungDiagram}
    (heven : (⋃ k : ℤ, antiDiagGridCompl ν (2 * k)) = ⋃ k : ℤ, diagGridCompl ν (2 * k)) :
    (⋃ k : ℤ, antiDiagGridCompl ν (2 * k - 1)) = ⋃ k : ℤ, diagGridCompl ν (2 * k - 1) := by
  by_cases hν : ν = ⊥
  · subst hν; rw [← staircase_zero_eq_bot]
    exact iUnion_antiDiagGridCompl_two_mul_sub_one_staircase 0
  · obtain ⟨m, _, rfl⟩ := exists_staircase_pos_of_even_compl_eq hν heven
    exact iUnion_antiDiagGridCompl_two_mul_sub_one_staircase m
/-- **Proposition 3.27**: for a nonempty partition
$\nu \neq \emptyset$, $\widetilde{\bm{\wp}}_\pi(\nu) = \bm{\wp}_\pi(\nu)$ holds for every pyramid
partition $\pi \in \mathfrak{P}$ if and only if $\nu = (m, m-1, \dots, 2, 1)$ for some $m \ge 1$.
-/
theorem forall_antiDiagRPC_eq_diagRPC_iff_staircase_pos {ν : YoungDiagram} (hν : ν ≠ ⊥) :
    (∀ π : PyramidPartition, antiDiagRPC π ν = diagRPC π ν) ↔
      ∃ m : ℕ, 1 ≤ m ∧ ν = YoungDiagram.staircase m := by
  refine ⟨fun h ↦ ?_, fun ⟨m, _, hm⟩ π ↦ hm ▸ antiDiagRPC_staircase_eq_diagRPC π m⟩
  have hcompl := iUnion_antiDiagGridComplL_eq_of_forall_rpc_eq (l := 0) h
  exact exists_staircase_pos_of_even_compl_eq hν
    ((iUnion_antiDiagGridComplL_eq_iff_even_and_odd ν 0).mp hcompl).1
/-- **Remark 3.28**: unconditional version of Proposition 3.27 including $\nu = \emptyset$
($m = 0$). -/
theorem forall_antiDiagRPC_eq_diagRPC_iff_staircase (ν : YoungDiagram) :
    (∀ π : PyramidPartition, antiDiagRPC π ν = diagRPC π ν) ↔
      ∃ m : ℕ, ν = YoungDiagram.staircase m := by
  by_cases hν : ν = ⊥
  · subst hν
    exact ⟨fun _ ↦ ⟨0, staircase_zero_eq_bot.symm⟩,
      fun ⟨m, hm⟩ π ↦ hm ▸ antiDiagRPC_staircase_eq_diagRPC π m⟩
  · rw [forall_antiDiagRPC_eq_diagRPC_iff_staircase_pos hν]
    exact ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm⟩, fun ⟨m, hm⟩ ↦ ⟨m, (staircase_ne_bot_iff m).mp (hm ▸ hν), hm⟩⟩
/-- **Proposition 3.36**: for any partition
$\nu$ and any fixed $l \in \mathbb{N}$, $\widetilde{\bm{\wp}}_\pi(\nu, l) = \bm{\wp}_\pi(\nu, l)$
holds for every pyramid partition $\pi \in \mathfrak{P}$ if and only if
$\nu = (m, m-1, \dots, 2, 1)$ for some $m \in \mathbb{N}$. -/
theorem forall_antiDiagRPCL_eq_diagRPCL_iff_staircase (ν : YoungDiagram) (l : ℕ) :
    (∀ π : PyramidPartition, antiDiagRPCL π ν l = diagRPCL π ν l) ↔
      ∃ m : ℕ, ν = YoungDiagram.staircase m := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ π ↦ hm ▸ antiDiagRPCL_staircase_eq_diagRPCL π m l⟩
  have hcompl := (iUnion_antiDiagGridComplL_eq_iff ν l).mp
    (iUnion_antiDiagGridComplL_eq_of_forall_rpc_eq h)
  by_cases hν : ν = ⊥
  · exact ⟨0, hν.trans staircase_zero_eq_bot.symm⟩
  · obtain ⟨m, _, hm⟩ := exists_staircase_pos_of_even_compl_eq hν
      ((iUnion_antiDiagGridComplL_eq_iff_even_and_odd ν 0).mp hcompl).1
    exact ⟨m, hm⟩
/-- **Remark 3.37 & Remark 4.9**: for
any partition $\nu$ and $l \in \mathbb{N}$, the antidiagonal and diagonal classes coincide
($\mathfrak{RP}_+(\nu, l) = \mathfrak{RP}_-(\nu, l)$) if and only if
$\nu = (m, m-1, \dots, 2, 1)$ for some $m \in \mathbb{N}$. -/
theorem rpcClassPlusL_eq_rpcClassMinusL_iff_staircase (ν : YoungDiagram) (l : ℕ) :
    rpcClassPlusL ν l = rpcClassMinusL ν l ↔ ∃ m : ℕ, ν = YoungDiagram.staircase m := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ rpcClassPlusL_staircase_eq_rpcClassMinusL m l⟩
  have hcompl := (iUnion_antiDiagGridComplL_eq_iff ν l).mp
    (iUnion_antiDiagGridComplL_eq_of_rpcClass_eq h)
  by_cases hν : ν = ⊥
  · exact ⟨0, hν.trans staircase_zero_eq_bot.symm⟩
  · obtain ⟨m, _, hm⟩ := exists_staircase_pos_of_even_compl_eq hν
      ((iUnion_antiDiagGridComplL_eq_iff_even_and_odd ν 0).mp hcompl).1
    exact ⟨m, hm⟩
/-- Specialization of `rpcClassPlusL_eq_rpcClassMinusL_iff_staircase` at $l = 0$:
$\mathfrak{RP}_+(\nu) = \mathfrak{RP}_-(\nu)$ if and only if $\nu = (m, m-1, \dots, 2, 1)$ for
some $m \in \mathbb{N}$. -/
theorem rpcClassPlus_eq_rpcClassMinus_iff_staircase (ν : YoungDiagram) :
    rpcClassPlus ν = rpcClassMinus ν ↔ ∃ m : ℕ, ν = YoungDiagram.staircase m :=
  rpcClassPlusL_eq_rpcClassMinusL_iff_staircase ν 0
/-- **Four-way equivalence of staircase symmetric interlacing** (Propositions 3.27 & 3.36,
Remark 3.37, and Remark 4.9): configuration-wise equality, class equality, grid-complement
equality, and staircase form are equivalent for every $\nu$ and $l \in \mathbb{N}$. -/
theorem symmetricInterlacing_staircase_tfae (ν : YoungDiagram) (l : ℕ) :
    List.TFAE
      [∀ π : PyramidPartition, antiDiagRPCL π ν l = diagRPCL π ν l,
       rpcClassPlusL ν l = rpcClassMinusL ν l,
       (⋃ k : ℤ, antiDiagGridComplL ν l k) = ⋃ k : ℤ, diagGridComplL ν l k,
       ∃ m : ℕ, ν = YoungDiagram.staircase m] := by
  tfae_have 1 ↔ 4 := forall_antiDiagRPCL_eq_diagRPCL_iff_staircase ν l
  tfae_have 2 ↔ 4 := rpcClassPlusL_eq_rpcClassMinusL_iff_staircase ν l
  tfae_have 2 → 3 := iUnion_antiDiagGridComplL_eq_of_rpcClass_eq
  tfae_have 3 → 1 := fun hcompl π ↦ by
    ext b
    rw [mem_antiDiagRPCL_iff_notMem_iUnion_compl, mem_diagRPCL_iff_notMem_iUnion_compl, hcompl]
  tfae_finish
/-- **Remark 4.9**: if $\nu$ is not a staircase partition
($\nu \neq (m, m-1, \dots, 2, 1)$ for all $m \in \mathbb{N}$), then
$\mathfrak{RP}_+(\nu, l) \neq \mathfrak{RP}_-(\nu, l)$ for every $l \in \mathbb{N}$. -/
theorem rpcClassPlusL_ne_rpcClassMinusL_of_forall_ne_staircase {ν : YoungDiagram} (l : ℕ)
    (h : ∀ m : ℕ, ν ≠ YoungDiagram.staircase m) :
    rpcClassPlusL ν l ≠ rpcClassMinusL ν l := by
  rw [ne_eq, rpcClassPlusL_eq_rpcClassMinusL_iff_staircase]; rintro ⟨m, hm⟩; exact h m hm
/-- **Remark 4.9**: if $\nu$ is not a staircase partition
($\nu \neq (m, m-1, \dots, 2, 1)$ for all $m \in \mathbb{N}$), then
$\mathfrak{RP}_+(\nu) \neq \mathfrak{RP}_-(\nu)$. -/
theorem rpcClassPlus_ne_rpcClassMinus_of_forall_ne_staircase {ν : YoungDiagram}
    (h : ∀ m : ℕ, ν ≠ YoungDiagram.staircase m) :
    rpcClassPlus ν ≠ rpcClassMinus ν :=
  rpcClassPlusL_ne_rpcClassMinusL_of_forall_ne_staircase 0 h

end Papers.arxiv_2512_24196
