/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Haslegrave, "Lonely passengers: a
   short proof", arXiv:2503.05363 (v2), https://arxiv.org/abs/2503.05363, DOI:
   https://doi.org/10.1214/25-ECP722. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_05363.Definitions
public import Papers.arxiv_2503_05363.Theorem1
public import Papers.arxiv_2503_05363.Theorem2

/-!
# Lonely Passengers: Main Entry Point

Summary module for John Haslegrave's *Lonely passengers: a short proof* (`arXiv:2503.05363v2`).
Re-exports the headline theorems and provides concrete non-vacuity witnesses confirming that the
hypotheses and definitions are non-degenerate.
-/

namespace Papers.arxiv_2503_05363

public section

/-- Non-vacuity witness for `theorem_one` and `theorem_two` at `n = 2, k = 1`:
`p_{2,1,1} = 0 < 1/2 = p_{2,2,1}` and `L_2^(2) ≻ L_2^(1)`. -/
example : lonelyProb 2 1 1 < lonelyProb 2 2 1 ∧ StochasticallyDominates 2 2 1 :=
  ⟨theorem_one (by decide) (by decide), theorem_two (by decide) (by decide)⟩

end

end Papers.arxiv_2503_05363
