/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Agler, Connor Evans, Zinaida Lykova, N.
   J. Young, "Boundary behavior of functions in the Schur-Agler class of the polydisc",
   arXiv:2508.13742, https://arxiv.org/abs/2508.13742. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorDilation.PolydiscModel

import PaperLib.Analysis.OperatorDilation.RationalInner
import PaperLib.Analysis.OperatorDilation.SchurAglerRealization

/-!
# Knese's Rational Inner Sum-of-Squares and Unitary Realization Theorem

Formalizes Theorem 11.1 (`\label{kneseresultunitary}`, Knese's Theorem 2.9) from Section 11
(`model.tex`) of Agler--Evans--Lykova--Young, *Boundary behavior of
functions in the Schur-Agler class of the polydisc* (`arXiv:2508.13742v2`): every rational inner
Schur--Agler function `f = p / q` on `polydisc d` (`0 < d`) satisfies a polynomial sum-of-squares
identity and admits a finite-dimensional unitary colligation realization.

## Source correspondence

* `\label{kneseresultunitary}` (Theorem 11.1, Knese Theorem 2.9):
  `knese_rationalInner_sos_and_unitary`.
-/

public section

noncomputable section

open Complex OperatorDilation

namespace Papers.arxiv_2508_13742

universe u

/-- **Knese's Theorem 2.9 for rational inner functions** (Theorem 11.1, `model.tex:6-14`): a
Schur--Agler rational inner function `f = p / q`
satisfies a polynomial sum-of-squares identity and admits a finite-dimensional unitary colligation
realization. -/
theorem knese_rationalInner_sos_and_unitary {d : ℕ} (hd : 0 < d) {f : (Fin d → ℂ) → ℂ}
    (hSA : IsSchurAgler.{u} f) {p q : MvPolynomial (Fin d) ℂ}
    (hq : ∀ z ∈ polydisc d, MvPolynomial.eval z q ≠ 0)
    (hf : ∀ z ∈ polydisc d, f z = MvPolynomial.eval z p / MvPolynomial.eval z q)
    (hinner : IsPolydiscInner f) :
    (∃ (N : Fin d → ℕ) (A : (j : Fin d) → Fin (N j) → MvPolynomial (Fin d) ℂ),
      ∀ z : Fin d → ℂ,
        ‖MvPolynomial.eval z q‖ ^ 2 - ‖MvPolynomial.eval z p‖ ^ 2 =
          ∑ j : Fin d, (1 - ‖z j‖ ^ 2) * ∑ k : Fin (N j), ‖MvPolynomial.eval z (A j k)‖ ^ 2) ∧
    ∃ (N : Fin d → ℕ)
      (m' : PolydiscAglerDecomp f (PiLp 2 fun j : Fin d ↦ EuclideanSpace ℂ (Fin (N j)))),
      Nonempty (PolydiscUnitaryRealization m') := by
  obtain ⟨_, _, _, _, _, ⟨m⟩⟩ := hSA.exists_separable_polydiscAglerDecomp hd
  exact ⟨m.exists_sum_of_squares_of_rationalInner hq hf hinner,
    m.exists_finiteDimensional_unitaryRealization_of_rationalInner hq hf hinner⟩

end Papers.arxiv_2508_13742
