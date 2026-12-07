module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masato Kimura, Hisanori Miyata, "Mass
   conservation and gelation for the Smoluchowski coagulation equation: a generalized moment
   approach", arXiv:2506.08017, https://arxiv.org/abs/2506.08017. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08017.GelationCriteria
public import Papers.arxiv_2506_08017.GelationKernels
public import Papers.arxiv_2506_08017.GelationExamples

/-!
# Criteria and Examples for Gelation in the Smoluchowski Coagulation Equation

Umbrella module re-exporting Section 6 ("Criteria for gelation") of Kimura and Miyata
(`arXiv:2506.08017v1`):

* `Papers.«arxiv-2506.08017».GelationCriteria`: Theorems 6.1 and 6.2 (`gelation_of_A3` and
  `gelation_of_A3_mu_zero`).
* `Papers.«arxiv-2506.08017».GelationKernels`: Proposition 6.3
  (`gelationKernel_satisfies_A3_and_pos`, `gelationKernel_exhibits_gelation`), local-integrability
  counterexample, concave repair, and rational $\mu = 0$ witness.
* `Papers.«arxiv-2506.08017».GelationExamples`: Examples 6.4 and 6.5 (power-law and logarithmic
  gelation kernels, admissibility, gelation, and ray asymptotics).
-/
