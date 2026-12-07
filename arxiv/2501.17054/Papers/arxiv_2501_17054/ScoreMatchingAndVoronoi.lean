module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Cao, Kimball Johnston, Thomas Laurent,
   Justin Le, Sébastien Motsch, "Generative diffusion models from a PDE perspective",
   arXiv:2501.17054, https://arxiv.org/abs/2501.17054. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17054.ScoreMatchingAndVoronoi.LossesAndOptimality
public import Papers.arxiv_2501_17054.ScoreMatchingAndVoronoi.NoisePredictionAndErratum
public import Papers.arxiv_2501_17054.ScoreMatchingAndVoronoi.EmpiricalKernelAndVoronoi

/-!
# Score-Matching Losses, Noise Prediction, and Voronoi Asymptotics

Formalization in Lean 4 under standard Lean axioms of Sections 4.4--4.5 of
`reverse_diff.tex`:

* `Papers.arxiv_2501_17054.ScoreMatchingAndVoronoi.LossesAndOptimality`: score-matching ansatz
  Eq. (4.27), loss equivalence Eq. (4.26) = Eq. (4.28)
  (`pointwiseScoreLoss_scoreAnsatz`, `intervalScoreLoss_scoreAnsatz`), conditional bias--variance
  decomposition (`pointwiseOriginLoss_eq_pointwiseTotalLoss_sub`,
  `intervalOriginLoss_eq_intervalTotalLoss_sub`), and MSE optimality and uniqueness of
  $\overline{\mathbf{x}}_0$ (`pointwiseTotalLoss_ouExpectedOrigin_le`,
  `pointwiseTotalLoss_eq_ouExpectedOrigin_iff`, `intervalTotalLoss_ouExpectedOrigin_le`,
  `intervalTotalLoss_eq_ouExpectedOrigin_iff`).
* `Papers.arxiv_2501_17054.ScoreMatchingAndVoronoi.NoisePredictionAndErratum`: counterexamples
  (`erratum1_interval_loss_counterexample`, `erratum1_pointwise_stdGaussian_counterexample`)
  refuting the unconditional-variance form of Eq. (4.29) (`reverse_diff.tex`, lines 1024 and 1032),
  noise-prediction ansatz Eq. (4.31)--Eq. (4.34)
  (`pointwiseTotalLoss_originFromNoiseAnsatz_eq`, `discreteNoiseLoss_ouExpectedNoise_le`,
  `discreteNoiseLoss_eq_ouExpectedNoise_iff`), and three-step score reconstruction
  (`threeStepScoreReconstruction_eq`).
* `Papers.arxiv_2501_17054.ScoreMatchingAndVoronoi.EmpiricalKernelAndVoronoi`: empirical
  uniform sample measure Eq. (4.35), kernel weights Eq. (4.37),
  Proposition 4.4 (`ouExpectedOrigin_empiricalMeasureOfFintype`),
  `Finset.softmax` representation Eq. (4.39), large-$t$ uniform weight
  and barycenter limits Eq. (4.40), and small-$t$ Voronoi interior convergence
  Eq. (4.42)--Eq. (4.43)
  (`tendsto_ouExpectedOrigin_empiricalMeasureOfFintype_nhdsWithin_zero`).
-/
