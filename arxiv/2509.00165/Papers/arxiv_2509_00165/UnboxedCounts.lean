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

public import Papers.arxiv_2509_00165.CompletionCounts

/-!
# Exact Valid Sign Completion Counts for Unboxed Symmetric `n = 4` Networks (Section 5, L845)

This module proves that each of the two unboxed symmetric four-species networks from Figure 2
(`fig2Unboxed1`, `fig2Unboxed2`) admits **exactly 64** valid sign completions
(`IsValidSignCompletion`).
-/

public section

namespace Papers.arxiv_2509_00165

/-- Exact enumeration tree certifying `64` valid sign completions for `fig2Unboxed1`. -/
@[expose] def fig2Unboxed1ValidTree : MaskEnumTree :=
  .branch [
    .stabUnit 0 [] 1, .gpInfer 2 3 4 6 [0, 1] 83 1, .gpInfer 2 3 4 7 [0, 1] 147 (-1),
    .gpInfer 2 3 5 6 [0, 1] 99 1, .gpInfer 2 3 5 7 [0, 1] 163 (-1),
    .gpInfer 1 3 4 5 [0, 2] 53 (-1), .gpInfer 1 3 4 7 [0, 2] 149 (-1),
    .gpInfer 1 3 5 6 [0, 2] 101 (-1), .gpInfer 1 3 6 7 [0, 2] 197 1, .gpInfer 1 2 4 5 [0, 3] 57 1,
    .gpInfer 1 2 4 6 [0, 3] 89 1, .gpInfer 1 2 5 7 [0, 3] 169 1, .gpInfer 1 2 6 7 [0, 3] 201 1,
    .gpInfer 0 3 4 5 [1, 2] 54 1, .gpInfer 0 3 4 6 [1, 2] 86 (-1),
    .gpInfer 0 3 5 7 [1, 2] 166 (-1), .gpInfer 0 3 6 7 [1, 2] 198 1,
    .gpInfer 0 2 4 5 [1, 3] 58 (-1), .gpInfer 0 2 4 7 [1, 3] 154 1, .gpInfer 0 2 5 6 [1, 3] 106 1,
    .gpInfer 0 2 6 7 [1, 3] 202 1, .gpInfer 0 1 4 6 [2, 3] 92 1, .gpInfer 0 1 4 7 [2, 3] 156 1,
    .gpInfer 0 1 5 6 [2, 3] 108 (-1), .gpInfer 0 1 5 7 [2, 3] 172 (-1)
  ] 195
    (.branch [.gpInfer 1 2 5 7 [0, 6] 225 (-1), .gpInfer 0 2 4 7 [1, 6] 210 (-1)] 165
      (.fail [
        .gpInfer 2 3 4 7 [0, 5] 177 (-1), .gpInfer 0 3 6 7 [2, 5] 228 1,
        .gpInfer 0 2 4 6 [5, 7] 180 1, .stabUnit 1 [3] 1, .gpInfer 0 1 5 6 [3, 4] 90 (-1),
        .gpInfer 2 3 5 6 [1, 4] 114 (-1), .gpInfer 0 2 5 6 [3, 4] 60 1,
        .gpInfer 1 3 5 6 [2, 4] 116 1, .gpInfer 1 2 5 7 [3, 4] 184 (-1),
        .gpInfer 1 2 6 7 [3, 4] 216 (-1), .gpInfer 0 1 4 6 [3, 5] 105 (-1),
        .gpInfer 2 3 4 6 [0, 5] 113 1, .gpInfer 0 2 6 7 [3, 5] 232 1
      ] (.gpConflict 0 2 6 7 [4, 5]))
      (.fail [
        .gpInfer 0 1 4 7 [2, 5] 180 1, .stabUnit 1 [3] 1, .gpInfer 0 1 5 6 [3, 4] 90 (-1),
        .gpInfer 2 3 5 6 [1, 4] 114 (-1), .gpInfer 0 2 5 6 [3, 4] 60 1,
        .gpInfer 1 3 5 6 [2, 4] 116 1, .gpInfer 1 2 5 7 [3, 4] 184 (-1),
        .gpInfer 1 2 6 7 [3, 4] 216 (-1), .gpInfer 0 1 4 6 [3, 5] 105 (-1),
        .gpInfer 2 3 4 6 [0, 5] 113 1, .gpInfer 0 2 6 7 [3, 5] 232 1,
        .gpInfer 0 2 6 7 [4, 5] 177 1, .gpInfer 1 2 5 7 [0, 4] 51 (-1),
        .gpInfer 1 3 5 7 [0, 4] 153 1, .gpInfer 1 3 6 7 [0, 4] 209 (-1),
        .gpInfer 0 3 5 7 [1, 4] 178 1
      ] (.gpConflict 0 1 6 7 [4, 5])))
    (.branch [.gpInfer 1 3 4 7 [0, 6] 209 (-1), .gpInfer 0 3 5 7 [1, 6] 226 (-1)] 85
      (.branch [
        .gpInfer 2 3 5 6 [0, 4] 113 1, .gpInfer 0 3 6 7 [2, 4] 212 (-1),
        .gpInfer 0 2 5 7 [4, 6] 116 1
      ] 102
        (.branch [
          .gpInfer 2 3 4 6 [1, 5] 114 (-1), .gpInfer 1 3 6 7 [2, 5] 228 1,
          .gpInfer 0 1 5 7 [4, 6] 210 1, .gpInfer 0 2 6 7 [1, 4] 150 1,
          .gpInfer 0 3 6 7 [1, 4] 90 (-1), .gpInfer 2 3 5 7 [1, 4] 178 1,
          .gpInfer 1 2 6 7 [3, 4] 216 (-1), .gpInfer 1 2 6 7 [4, 5] 180 (-1),
          .gpInfer 0 3 5 7 [2, 4] 60 1, .gpInfer 0 1 4 7 [2, 5] 165 1,
          .gpInfer 2 3 4 7 [0, 5] 177 (-1), .gpInfer 1 2 5 7 [3, 4] 184 (-1),
          .gpInfer 0 3 6 7 [4, 5] 120 1, .gpInfer 0 1 4 6 [3, 5] 105 (-1),
          .gpInfer 0 2 6 7 [3, 5] 232 1, .gpInfer 0 1 4 7 [5, 6] 225 1
        ] 51
          (.branch [] 153
            (.branch [] 170
              (.branch [] 204
                (.done [])
                (.done []))
              (.branch [] 204
                (.done [])
                (.done [])))
            (.branch [] 170
              (.branch [] 204
                (.done [])
                (.done []))
              (.branch [] 204
                (.done [])
                (.done []))))
          (.branch [] 153
            (.branch [] 170
              (.branch [] 204
                (.done [])
                (.done []))
              (.branch [] 204
                (.done [])
                (.done [])))
            (.branch [] 170
              (.branch [] 204
                (.done [])
                (.done []))
              (.branch [] 204
                (.done [])
                (.done [])))))
        (.branch [] 105
          (.fail [
            .gpInfer 1 3 6 7 [0, 5] 225 (-1), .gpInfer 0 1 4 6 [3, 5] 120 (-1),
            .gpInfer 0 3 5 7 [4, 6] 216 1, .gpInfer 0 2 6 7 [3, 4] 153 1,
            .gpInfer 0 1 5 7 [3, 4] 184 (-1), .gpInfer 0 1 6 7 [3, 4] 90 1,
            .gpInfer 0 3 6 7 [1, 4] 210 (-1), .stabUnit 1 [2] (-1), .gpInfer 0 1 5 7 [2, 4] 150 1,
            .gpInfer 2 3 5 7 [1, 4] 178 1, .gpInfer 0 3 5 7 [2, 4] 60 1,
            .gpInfer 0 1 4 7 [2, 5] 165 1, .gpInfer 2 3 4 7 [0, 5] 177 (-1),
            .gpInfer 0 1 6 7 [2, 5] 228 1, .gpInfer 0 2 4 7 [3, 6] 204 1,
            .gpInfer 0 2 5 7 [3, 6] 232 1
          ] (.gpConflict 0 3 6 7 [4, 5]))
          (.branch [.gpInfer 0 2 6 7 [3, 5] 232 1] 204
            (.branch [] 225
              (.branch [
                .gpInfer 1 2 6 7 [0, 5] 165 1, .gpInfer 2 3 4 7 [0, 5] 177 (-1),
                .gpInfer 0 1 6 7 [2, 5] 228 1, .gpInfer 0 2 6 7 [4, 5] 180 (-1),
                .gpInfer 0 1 5 7 [2, 4] 150 1, .gpInfer 2 3 5 7 [1, 4] 178 1,
                .gpInfer 0 3 5 7 [2, 4] 60 1, .gpInfer 1 2 5 7 [3, 4] 184 (-1),
                .gpInfer 0 3 6 7 [4, 5] 120 1, .feasUnit 3 1 (-1), .gpInfer 0 1 5 6 [3, 4] 90 (-1),
                .gpInfer 1 2 6 7 [3, 4] 216 (-1), .gpInfer 0 1 5 7 [4, 6] 210 1
              ] 51
                (.branch [] 153
                  (.branch [] 170
                    (.done [])
                    (.done []))
                  (.branch [] 170
                    (.done [])
                    (.done [])))
                (.branch [] 153
                  (.branch [] 170
                    (.done [])
                    (.done []))
                  (.branch [] 170
                    (.done [])
                    (.done []))))
              (.fail [
                .gpInfer 0 1 4 7 [5, 6] 114 1, .feasUnit 3 3 (-1), .gpInfer 0 2 5 6 [1, 4] 51 (-1),
                .gpInfer 0 3 5 6 [1, 4] 90 1, .gpInfer 0 3 5 7 [1, 4] 178 1,
                .gpInfer 0 3 6 7 [1, 4] 210 (-1), .stabUnit 1 [2] (-1),
                .gpInfer 0 1 5 7 [2, 4] 150 1, .gpInfer 0 3 5 7 [2, 4] 60 1,
                .gpInfer 0 1 4 7 [2, 5] 165 1, .gpInfer 1 2 4 7 [0, 5] 177 (-1),
                .gpInfer 0 1 6 7 [2, 5] 228 1, .gpInfer 1 2 5 7 [3, 4] 184 (-1)
              ] (.gpConflict 0 1 6 7 [4, 5])))
            (.branch [
              .gpInfer 0 3 5 7 [2, 6] 228 1, .gpInfer 0 2 4 7 [3, 6] 216 (-1),
              .gpInfer 0 3 5 7 [4, 6] 120 1, .feasUnit 3 1 (-1), .gpInfer 0 1 5 6 [3, 4] 90 (-1),
              .gpInfer 0 2 5 6 [3, 4] 60 1, .gpInfer 1 2 5 7 [3, 4] 184 (-1),
              .gpInfer 0 3 6 7 [4, 5] 177 (-1), .gpInfer 0 2 6 7 [4, 5] 180 (-1), .feasUnit 2 1 1,
              .gpInfer 0 1 5 7 [2, 4] 150 1, .gpInfer 0 1 4 7 [2, 5] 165 1,
              .gpInfer 0 1 5 7 [4, 6] 210 1, .gpInfer 0 1 4 7 [5, 6] 225 1
            ] 51
              (.branch [] 153
                (.branch [] 170
                  (.done [])
                  (.done []))
                (.branch [] 170
                  (.done [])
                  (.done [])))
              (.branch [] 153
                (.branch [] 170
                  (.done [])
                  (.done []))
                (.branch [] 170
                  (.done [])
                  (.done [])))))))
      (.branch [.gpInfer 0 1 5 6 [2, 4] 116 1] 102
        (.branch [.gpInfer 2 3 4 6 [1, 5] 114 (-1), .gpInfer 1 3 6 7 [2, 5] 228 1] 165
          (.branch [.gpInfer 2 3 4 7 [0, 5] 177 (-1)] 51
            (.branch [] 225
              (.branch [
                .gpInfer 1 3 6 7 [0, 5] 105 (-1), .gpInfer 1 3 4 6 [0, 5] 113 1,
                .gpInfer 0 2 6 7 [3, 5] 232 1, .gpInfer 0 1 6 7 [4, 5] 178 1,
                .gpInfer 0 2 6 7 [4, 5] 180 (-1), .gpInfer 0 1 5 7 [2, 4] 150 1,
                .gpInfer 0 1 6 7 [2, 4] 212 (-1), .gpInfer 0 3 5 7 [2, 4] 60 1,
                .gpInfer 1 2 5 7 [3, 4] 184 (-1), .gpInfer 0 3 6 7 [4, 5] 120 1,
                .gpInfer 0 1 5 6 [3, 4] 90 (-1), .gpInfer 1 2 6 7 [3, 4] 216 (-1),
                .gpInfer 0 1 5 7 [4, 6] 210 1
              ] 153
                (.branch [] 170
                  (.branch [] 204
                    (.done [])
                    (.done []))
                  (.branch [] 204
                    (.done [])
                    (.done [])))
                (.branch [] 170
                  (.branch [] 204
                    (.done [])
                    (.done []))
                  (.branch [] 204
                    (.done [])
                    (.done []))))
              (.fail [
                .gpInfer 0 1 4 7 [5, 6] 113 (-1), .gpInfer 1 3 4 6 [0, 5] 105 1,
                .gpInfer 0 1 4 6 [3, 5] 120 (-1), .gpInfer 0 1 6 7 [4, 5] 178 (-1),
                .gpInfer 0 2 5 7 [1, 4] 150 (-1), .gpInfer 0 2 6 7 [1, 4] 210 (-1),
                .stabUnit 1 [2] (-1), .feasUnit 2 3 1, .gpInfer 0 3 4 7 [1, 5] 170 1
              ] (.gpConflict 0 1 5 7 [2, 4])))
            (.branch [
              .gpInfer 1 2 5 6 [0, 4] 113 1, .gpInfer 0 3 5 7 [1, 4] 178 1,
              .gpInfer 0 2 6 7 [4, 5] 180 (-1), .gpInfer 0 1 5 7 [2, 4] 150 1,
              .gpInfer 0 1 6 7 [2, 4] 212 (-1), .gpInfer 0 3 5 7 [2, 4] 60 1,
              .gpInfer 1 2 5 7 [3, 4] 184 (-1), .gpInfer 0 3 6 7 [4, 5] 120 1,
              .gpInfer 0 1 5 6 [3, 4] 90 (-1), .gpInfer 1 2 6 7 [3, 4] 216 (-1),
              .gpInfer 0 1 4 6 [3, 5] 105 (-1), .gpInfer 0 2 6 7 [3, 5] 232 1,
              .gpInfer 0 1 5 7 [4, 6] 210 1, .gpInfer 0 1 4 7 [5, 6] 225 1
            ] 153
              (.branch [] 170
                (.branch [] 204
                  (.done [])
                  (.done []))
                (.branch [] 204
                  (.done [])
                  (.done [])))
              (.branch [] 170
                (.branch [] 204
                  (.done [])
                  (.done []))
                (.branch [] 204
                  (.done [])
                  (.done [])))))
          (.fail [
            .gpInfer 1 2 6 7 [0, 5] 225 (-1), .gpInfer 0 1 4 7 [2, 5] 180 1,
            .gpInfer 1 2 6 7 [4, 5] 178 (-1), .gpInfer 0 3 5 7 [1, 4] 51 1,
            .gpInfer 1 2 5 7 [0, 4] 177 (-1), .gpInfer 0 2 5 7 [1, 4] 150 (-1),
            .gpInfer 0 2 6 7 [1, 4] 210 (-1), .stabUnit 1 [3] 1, .gpInfer 0 3 4 7 [1, 5] 170 1,
            .gpInfer 0 1 5 6 [3, 4] 90 (-1), .gpInfer 0 2 5 6 [3, 4] 60 1,
            .gpInfer 1 2 5 7 [3, 4] 184 (-1), .gpInfer 1 2 6 7 [3, 4] 216 (-1),
            .gpInfer 0 1 4 6 [3, 5] 105 (-1), .gpInfer 1 3 4 6 [0, 5] 113 1,
            .gpInfer 0 1 6 7 [3, 5] 232 1
          ] (.gpConflict 0 1 6 7 [4, 5])))
        (.branch [] 60
          (.branch [.gpInfer 1 2 5 7 [3, 4] 184 (-1)] 153
            (.branch [] 165
              (.branch [
                .gpInfer 2 3 4 7 [0, 5] 177 (-1), .gpInfer 0 1 6 7 [2, 5] 228 1,
                .gpInfer 0 3 5 6 [4, 7] 216 (-1), .gpInfer 1 2 4 7 [5, 6] 114 (-1)
              ] 90
                (.fail [
                  .gpInfer 0 3 6 7 [1, 4] 210 (-1), .gpInfer 0 1 5 6 [3, 4] 120 (-1),
                  .gpInfer 0 3 6 7 [4, 5] 113 (-1), .gpInfer 1 2 5 6 [0, 4] 51 1,
                  .gpInfer 1 3 4 6 [0, 5] 105 1, .gpInfer 1 3 6 7 [0, 5] 225 (-1),
                  .stabUnit 1 [2] (-1), .feasUnit 2 1 1, .gpInfer 0 1 5 7 [2, 4] 150 1,
                  .gpInfer 0 1 6 7 [2, 4] 212 (-1)
                ] (.gpConflict 0 1 6 7 [4, 5]))
                (.branch [] 225
                  (.branch [
                    .gpInfer 1 3 6 7 [0, 5] 105 (-1), .gpInfer 2 3 4 6 [0, 5] 113 1,
                    .gpInfer 0 2 6 7 [3, 5] 232 1, .gpInfer 0 2 6 7 [4, 5] 180 (-1),
                    .feasUnit 2 1 1, .gpInfer 0 1 5 7 [2, 4] 150 1,
                    .gpInfer 0 1 6 7 [2, 4] 212 (-1), .gpInfer 0 3 6 7 [4, 5] 120 1,
                    .gpInfer 0 1 5 7 [4, 6] 210 1
                  ] 51
                    (.branch [] 170
                      (.branch [] 204
                        (.done [])
                        (.done []))
                      (.branch [] 204
                        (.done [])
                        (.done [])))
                    (.branch [] 170
                      (.branch [] 204
                        (.done [])
                        (.done []))
                      (.branch [] 204
                        (.done [])
                        (.done []))))
                  (.fail [
                    .gpInfer 0 1 4 7 [5, 6] 113 (-1), .gpInfer 1 2 5 6 [0, 4] 51 1,
                    .gpInfer 1 3 4 6 [0, 5] 105 1, .gpInfer 0 1 4 6 [3, 5] 120 (-1),
                    .gpInfer 0 1 6 7 [4, 5] 178 (-1), .feasUnit 2 2 1, .stabUnit 1 [1] 1,
                    .gpInfer 0 2 5 7 [1, 4] 150 (-1)
                  ] (.gpConflict 0 2 6 7 [1, 4]))))
              (.fail [
                .gpInfer 1 2 6 7 [0, 5] 225 (-1), .gpInfer 0 1 4 7 [2, 5] 180 1,
                .gpInfer 2 3 6 7 [4, 5] 120 (-1), .stabUnit 1 [1] 1, .gpInfer 0 2 6 7 [1, 4] 150 1,
                .gpInfer 0 3 6 7 [1, 4] 90 (-1), .gpInfer 2 3 5 6 [1, 4] 114 (-1),
                .gpInfer 2 3 5 7 [1, 4] 178 1, .gpInfer 0 1 6 7 [2, 4] 212 (-1),
                .gpInfer 0 1 6 7 [3, 4] 216 (-1)
              ] (.gpConflict 1 2 6 7 [4, 5])))
            (.branch [.gpInfer 2 3 5 7 [0, 4] 177 (-1), .gpInfer 0 2 6 7 [3, 4] 216 (-1)] 165
              (.branch [.gpInfer 0 1 6 7 [2, 5] 228 1, .gpInfer 1 2 4 7 [5, 6] 114 (-1)] 90
                (.fail [
                  .gpInfer 0 3 6 7 [1, 4] 210 (-1), .gpInfer 0 1 5 6 [3, 4] 120 (-1),
                  .gpInfer 0 3 6 7 [4, 5] 113 (-1), .gpInfer 1 2 5 6 [0, 4] 51 1,
                  .gpInfer 1 3 4 6 [0, 5] 105 1, .gpInfer 1 3 6 7 [0, 5] 225 (-1),
                  .stabUnit 1 [2] (-1), .feasUnit 2 1 1, .gpInfer 0 1 5 7 [2, 4] 150 1,
                  .gpInfer 0 1 6 7 [2, 4] 212 (-1)
                ] (.gpConflict 0 1 6 7 [4, 5]))
                (.branch [] 225
                  (.branch [
                    .gpInfer 1 3 6 7 [0, 5] 105 (-1), .gpInfer 2 3 4 6 [0, 5] 113 1,
                    .gpInfer 0 2 6 7 [3, 5] 232 1, .gpInfer 0 2 6 7 [4, 5] 180 (-1),
                    .feasUnit 2 1 1, .gpInfer 0 1 5 7 [2, 4] 150 1,
                    .gpInfer 0 1 6 7 [2, 4] 212 (-1), .gpInfer 0 3 6 7 [4, 5] 120 1,
                    .gpInfer 0 1 5 7 [4, 6] 210 1
                  ] 51
                    (.branch [] 170
                      (.branch [] 204
                        (.done [])
                        (.done []))
                      (.branch [] 204
                        (.done [])
                        (.done [])))
                    (.branch [] 170
                      (.branch [] 204
                        (.done [])
                        (.done []))
                      (.branch [] 204
                        (.done [])
                        (.done []))))
                  (.fail [
                    .gpInfer 0 1 4 7 [5, 6] 113 (-1), .gpInfer 1 2 5 6 [0, 4] 51 1,
                    .gpInfer 1 3 4 6 [0, 5] 105 1, .gpInfer 0 1 4 6 [3, 5] 120 (-1),
                    .gpInfer 0 1 6 7 [4, 5] 178 (-1), .feasUnit 2 2 1, .stabUnit 1 [1] 1,
                    .gpInfer 0 2 5 7 [1, 4] 150 (-1)
                  ] (.gpConflict 0 2 6 7 [1, 4]))))
              (.fail [
                .gpInfer 1 2 6 7 [0, 5] 225 (-1), .gpInfer 0 1 4 7 [2, 5] 180 1,
                .gpInfer 0 2 6 7 [4, 5] 113 (-1), .gpInfer 1 2 5 6 [0, 4] 51 1,
                .gpInfer 1 3 4 6 [0, 5] 105 1, .gpInfer 0 2 5 6 [1, 4] 114 (-1),
                .gpInfer 0 1 4 6 [3, 5] 120 (-1), .stabUnit 1 [1] 1, .gpInfer 0 2 6 7 [1, 4] 150 1,
                .gpInfer 0 2 5 7 [1, 4] 178 1, .gpInfer 0 3 6 7 [1, 4] 90 (-1),
                .gpInfer 0 1 6 7 [2, 4] 212 (-1)
              ] (.gpConflict 0 1 6 7 [4, 5]))))
          (.branch [
            .gpInfer 0 3 5 7 [2, 4] 180 1, .gpInfer 0 2 5 6 [3, 4] 120 (-1),
            .gpInfer 2 3 6 7 [4, 5] 184 (-1)
          ] 165
            (.fail [
              .gpInfer 2 3 4 7 [0, 5] 177 (-1), .gpInfer 0 1 6 7 [2, 5] 228 1,
              .gpInfer 0 2 6 7 [4, 5] 113 (-1), .gpInfer 1 2 5 6 [0, 4] 51 1,
              .gpInfer 1 3 4 6 [0, 5] 105 1, .gpInfer 1 3 6 7 [0, 5] 225 (-1), .stabUnit 1 [1] 1,
              .gpInfer 0 2 5 6 [1, 4] 114 (-1), .gpInfer 0 2 6 7 [1, 4] 150 1,
              .gpInfer 0 2 5 7 [1, 4] 178 1, .gpInfer 0 3 6 7 [1, 4] 90 (-1),
              .gpInfer 0 1 6 7 [2, 4] 212 (-1), .gpInfer 1 2 6 7 [3, 4] 216 (-1)
            ] (.gpConflict 0 1 6 7 [4, 5]))
            (.fail [
              .gpInfer 1 2 6 7 [0, 5] 225 (-1), .stabUnit 1 [1] 1, .gpInfer 0 2 6 7 [1, 4] 150 1,
              .gpInfer 0 3 6 7 [1, 4] 90 (-1), .gpInfer 2 3 5 6 [1, 4] 114 (-1),
              .gpInfer 2 3 5 7 [1, 4] 178 1, .gpInfer 0 1 6 7 [2, 4] 212 (-1),
              .gpInfer 1 2 6 7 [3, 4] 216 (-1)
            ] (.gpConflict 1 2 6 7 [4, 5]))))))

/-- Exact enumeration tree certifying `64` valid sign completions for `fig2Unboxed2`. -/
@[expose] def fig2Unboxed2ValidTree : MaskEnumTree :=
  .branch [
    .stabUnit 0 [] 1, .gpInfer 2 3 4 6 [0, 1] 83 (-1), .gpInfer 2 3 4 7 [0, 1] 147 1,
    .gpInfer 2 3 5 6 [0, 1] 99 (-1), .gpInfer 2 3 5 7 [0, 1] 163 1, .gpInfer 1 3 4 5 [0, 2] 53 1,
    .gpInfer 1 3 4 7 [0, 2] 149 1, .gpInfer 1 3 5 6 [0, 2] 101 1, .gpInfer 1 3 6 7 [0, 2] 197 (-1),
    .gpInfer 1 2 4 5 [0, 3] 57 (-1), .gpInfer 1 2 4 6 [0, 3] 89 (-1),
    .gpInfer 1 2 5 7 [0, 3] 169 (-1), .gpInfer 1 2 6 7 [0, 3] 201 (-1),
    .gpInfer 0 3 4 5 [1, 2] 54 1, .gpInfer 0 3 4 6 [1, 2] 86 (-1),
    .gpInfer 0 3 5 7 [1, 2] 166 (-1), .gpInfer 0 3 6 7 [1, 2] 198 1,
    .gpInfer 0 2 4 5 [1, 3] 58 (-1), .gpInfer 0 2 4 7 [1, 3] 154 1, .gpInfer 0 2 5 6 [1, 3] 106 1,
    .gpInfer 0 2 6 7 [1, 3] 202 1, .gpInfer 0 1 4 6 [2, 3] 92 1, .gpInfer 0 1 4 7 [2, 3] 156 1,
    .gpInfer 0 1 5 6 [2, 3] 108 (-1), .gpInfer 0 1 5 7 [2, 3] 172 (-1)
  ] 195
    (.branch [.gpInfer 1 3 4 7 [0, 6] 209 1, .gpInfer 0 3 5 7 [1, 6] 226 (-1)] 85
      (.branch [.gpInfer 0 1 5 6 [2, 4] 116 1] 102
        (.branch [.gpInfer 2 3 4 6 [1, 5] 114 (-1), .gpInfer 1 3 6 7 [2, 5] 228 1] 165
          (.fail [
            .gpInfer 1 2 6 7 [0, 5] 225 1, .gpInfer 0 1 4 7 [2, 5] 180 1,
            .gpInfer 1 2 6 7 [4, 5] 178 (-1), .gpInfer 0 3 5 7 [1, 4] 51 (-1),
            .gpInfer 1 2 5 7 [0, 4] 177 1, .gpInfer 0 2 5 7 [1, 4] 150 (-1),
            .gpInfer 0 2 6 7 [1, 4] 210 (-1), .stabUnit 1 [3] 1, .gpInfer 0 3 4 7 [1, 5] 170 1,
            .gpInfer 0 1 5 6 [3, 4] 90 (-1), .gpInfer 0 2 5 6 [3, 4] 60 1,
            .gpInfer 1 2 5 7 [3, 4] 184 (-1), .gpInfer 1 2 6 7 [3, 4] 216 (-1),
            .gpInfer 0 1 4 6 [3, 5] 105 1, .gpInfer 1 3 4 6 [0, 5] 113 (-1),
            .gpInfer 0 1 6 7 [3, 5] 232 1
          ] (.gpConflict 0 1 6 7 [4, 5]))
          (.branch [.gpInfer 2 3 4 7 [0, 5] 177 1] 51
            (.branch [
              .gpInfer 1 2 5 6 [0, 4] 113 (-1), .gpInfer 0 3 5 7 [1, 4] 178 1,
              .gpInfer 0 2 6 7 [4, 5] 180 (-1), .gpInfer 0 1 5 7 [2, 4] 150 1,
              .gpInfer 0 1 6 7 [2, 4] 212 (-1), .gpInfer 0 3 5 7 [2, 4] 60 1,
              .gpInfer 1 2 5 7 [3, 4] 184 (-1), .gpInfer 0 3 6 7 [4, 5] 120 1,
              .gpInfer 0 1 5 6 [3, 4] 90 (-1), .gpInfer 1 2 6 7 [3, 4] 216 (-1),
              .gpInfer 0 1 4 6 [3, 5] 105 1, .gpInfer 0 2 6 7 [3, 5] 232 1,
              .gpInfer 0 1 5 7 [4, 6] 210 1, .gpInfer 0 1 4 7 [5, 6] 225 (-1)
            ] 153
              (.branch [] 170
                (.branch [] 204
                  (.done [])
                  (.done []))
                (.branch [] 204
                  (.done [])
                  (.done [])))
              (.branch [] 170
                (.branch [] 204
                  (.done [])
                  (.done []))
                (.branch [] 204
                  (.done [])
                  (.done []))))
            (.branch [] 225
              (.fail [
                .gpInfer 0 1 4 7 [5, 6] 113 1, .gpInfer 1 3 4 6 [0, 5] 105 (-1),
                .gpInfer 0 1 4 6 [3, 5] 120 (-1), .gpInfer 0 1 6 7 [4, 5] 178 (-1),
                .gpInfer 0 2 5 7 [1, 4] 150 (-1), .gpInfer 0 2 6 7 [1, 4] 210 (-1),
                .stabUnit 1 [2] (-1), .gpInfer 0 3 4 7 [1, 5] 170 1
              ] (.gpConflict 0 1 5 7 [2, 4]))
              (.branch [
                .gpInfer 1 3 6 7 [0, 5] 105 1, .gpInfer 1 3 4 6 [0, 5] 113 (-1),
                .gpInfer 0 2 6 7 [3, 5] 232 1, .gpInfer 0 1 6 7 [4, 5] 178 1,
                .gpInfer 0 2 6 7 [4, 5] 180 (-1), .gpInfer 0 1 5 7 [2, 4] 150 1,
                .gpInfer 0 1 6 7 [2, 4] 212 (-1), .gpInfer 0 3 5 7 [2, 4] 60 1,
                .gpInfer 1 2 5 7 [3, 4] 184 (-1), .gpInfer 0 3 6 7 [4, 5] 120 1,
                .gpInfer 0 1 5 6 [3, 4] 90 (-1), .gpInfer 1 2 6 7 [3, 4] 216 (-1),
                .gpInfer 0 1 5 7 [4, 6] 210 1
              ] 153
                (.branch [] 170
                  (.branch [] 204
                    (.done [])
                    (.done []))
                  (.branch [] 204
                    (.done [])
                    (.done [])))
                (.branch [] 170
                  (.branch [] 204
                    (.done [])
                    (.done []))
                  (.branch [] 204
                    (.done [])
                    (.done [])))))))
        (.branch [] 60
          (.branch [.gpInfer 1 2 5 7 [3, 4] 184 (-1)] 153
            (.branch [.gpInfer 2 3 5 7 [0, 4] 177 1, .gpInfer 0 2 6 7 [3, 4] 216 (-1)] 165
              (.fail [
                .gpInfer 1 2 6 7 [0, 5] 225 1, .gpInfer 0 1 4 7 [2, 5] 180 1,
                .gpInfer 0 2 6 7 [4, 5] 113 1, .gpInfer 1 2 5 6 [0, 4] 51 (-1),
                .gpInfer 1 3 4 6 [0, 5] 105 (-1), .gpInfer 0 2 5 6 [1, 4] 114 (-1),
                .gpInfer 0 1 4 6 [3, 5] 120 (-1), .stabUnit 1 [1] 1, .gpInfer 0 2 6 7 [1, 4] 150 1,
                .gpInfer 0 2 5 7 [1, 4] 178 1, .gpInfer 0 3 6 7 [1, 4] 90 (-1),
                .gpInfer 0 1 6 7 [2, 4] 212 (-1)
              ] (.gpConflict 0 1 6 7 [4, 5]))
              (.branch [.gpInfer 0 1 6 7 [2, 5] 228 1, .gpInfer 1 2 4 7 [5, 6] 114 (-1)] 90
                (.fail [
                  .gpInfer 0 3 6 7 [1, 4] 210 (-1), .gpInfer 0 1 5 6 [3, 4] 120 (-1),
                  .gpInfer 0 3 6 7 [4, 5] 113 1, .gpInfer 1 2 5 6 [0, 4] 51 (-1),
                  .gpInfer 1 3 4 6 [0, 5] 105 (-1), .gpInfer 1 3 6 7 [0, 5] 225 1,
                  .stabUnit 1 [2] (-1), .gpInfer 0 1 5 7 [2, 4] 150 1,
                  .gpInfer 0 2 5 7 [1, 4] 178 1, .gpInfer 0 1 6 7 [2, 4] 212 (-1)
                ] (.gpConflict 0 1 6 7 [4, 5]))
                (.branch [] 225
                  (.fail [
                    .gpInfer 0 1 4 7 [5, 6] 113 1, .gpInfer 1 2 5 6 [0, 4] 51 (-1),
                    .gpInfer 1 3 4 6 [0, 5] 105 (-1), .gpInfer 0 1 4 6 [3, 5] 120 (-1),
                    .gpInfer 0 1 6 7 [4, 5] 178 (-1), .gpInfer 0 2 5 7 [1, 4] 150 (-1),
                    .gpInfer 0 2 6 7 [1, 4] 210 (-1), .stabUnit 1 [2] (-1),
                    .gpInfer 0 3 4 7 [1, 5] 170 1
                  ] (.gpConflict 0 1 5 7 [2, 4]))
                  (.branch [
                    .gpInfer 1 3 6 7 [0, 5] 105 1, .gpInfer 2 3 4 6 [0, 5] 113 (-1),
                    .gpInfer 0 2 6 7 [3, 5] 232 1, .gpInfer 0 2 6 7 [4, 5] 180 (-1),
                    .gpInfer 0 1 5 7 [2, 4] 150 1, .gpInfer 2 3 5 7 [1, 4] 178 1,
                    .gpInfer 0 1 6 7 [2, 4] 212 (-1), .gpInfer 0 3 6 7 [4, 5] 120 1,
                    .gpInfer 0 1 5 7 [4, 6] 210 1
                  ] 51
                    (.branch [] 170
                      (.branch [] 204
                        (.done [])
                        (.done []))
                      (.branch [] 204
                        (.done [])
                        (.done [])))
                    (.branch [] 170
                      (.branch [] 204
                        (.done [])
                        (.done []))
                      (.branch [] 204
                        (.done [])
                        (.done [])))))))
            (.branch [] 165
              (.fail [
                .gpInfer 1 2 6 7 [0, 5] 225 1, .gpInfer 0 1 4 7 [2, 5] 180 1,
                .gpInfer 2 3 6 7 [4, 5] 120 (-1), .stabUnit 1 [1] 1, .gpInfer 0 2 6 7 [1, 4] 150 1,
                .gpInfer 0 3 6 7 [1, 4] 90 (-1), .gpInfer 2 3 5 6 [1, 4] 114 (-1),
                .gpInfer 2 3 5 7 [1, 4] 178 1, .gpInfer 0 1 6 7 [2, 4] 212 (-1),
                .gpInfer 0 1 6 7 [3, 4] 216 (-1)
              ] (.gpConflict 1 2 6 7 [4, 5]))
              (.branch [
                .gpInfer 2 3 4 7 [0, 5] 177 1, .gpInfer 0 1 6 7 [2, 5] 228 1,
                .gpInfer 0 3 5 6 [4, 7] 216 (-1), .gpInfer 1 2 4 7 [5, 6] 114 (-1)
              ] 90
                (.fail [
                  .gpInfer 0 3 6 7 [1, 4] 210 (-1), .gpInfer 0 1 5 6 [3, 4] 120 (-1),
                  .gpInfer 0 3 6 7 [4, 5] 113 1, .gpInfer 1 2 5 6 [0, 4] 51 (-1),
                  .gpInfer 1 3 4 6 [0, 5] 105 (-1), .gpInfer 1 3 6 7 [0, 5] 225 1,
                  .stabUnit 1 [2] (-1), .gpInfer 0 1 5 7 [2, 4] 150 1,
                  .gpInfer 0 2 5 7 [1, 4] 178 1, .gpInfer 0 1 6 7 [2, 4] 212 (-1)
                ] (.gpConflict 0 1 6 7 [4, 5]))
                (.branch [] 225
                  (.fail [
                    .gpInfer 0 1 4 7 [5, 6] 113 1, .gpInfer 1 2 5 6 [0, 4] 51 (-1),
                    .gpInfer 1 3 4 6 [0, 5] 105 (-1), .gpInfer 0 1 4 6 [3, 5] 120 (-1),
                    .gpInfer 0 1 6 7 [4, 5] 178 (-1), .gpInfer 0 2 5 7 [1, 4] 150 (-1),
                    .gpInfer 0 2 6 7 [1, 4] 210 (-1), .stabUnit 1 [2] (-1),
                    .gpInfer 0 3 4 7 [1, 5] 170 1
                  ] (.gpConflict 0 1 5 7 [2, 4]))
                  (.branch [
                    .gpInfer 1 3 6 7 [0, 5] 105 1, .gpInfer 2 3 4 6 [0, 5] 113 (-1),
                    .gpInfer 0 2 6 7 [3, 5] 232 1, .gpInfer 0 2 6 7 [4, 5] 180 (-1),
                    .gpInfer 0 1 5 7 [2, 4] 150 1, .gpInfer 2 3 5 7 [1, 4] 178 1,
                    .gpInfer 0 1 6 7 [2, 4] 212 (-1), .gpInfer 0 3 6 7 [4, 5] 120 1,
                    .gpInfer 0 1 5 7 [4, 6] 210 1
                  ] 51
                    (.branch [] 170
                      (.branch [] 204
                        (.done [])
                        (.done []))
                      (.branch [] 204
                        (.done [])
                        (.done [])))
                    (.branch [] 170
                      (.branch [] 204
                        (.done [])
                        (.done []))
                      (.branch [] 204
                        (.done [])
                        (.done []))))))))
          (.branch [
            .gpInfer 0 3 5 7 [2, 4] 180 1, .gpInfer 0 2 5 6 [3, 4] 120 (-1),
            .gpInfer 2 3 6 7 [4, 5] 184 (-1)
          ] 165
            (.fail [
              .gpInfer 1 2 6 7 [0, 5] 225 1, .stabUnit 1 [1] 1, .gpInfer 0 2 6 7 [1, 4] 150 1,
              .gpInfer 0 3 6 7 [1, 4] 90 (-1), .gpInfer 2 3 5 6 [1, 4] 114 (-1),
              .gpInfer 2 3 5 7 [1, 4] 178 1, .gpInfer 0 1 6 7 [2, 4] 212 (-1),
              .gpInfer 1 2 6 7 [3, 4] 216 (-1)
            ] (.gpConflict 1 2 6 7 [4, 5]))
            (.fail [
              .gpInfer 2 3 4 7 [0, 5] 177 1, .gpInfer 0 1 6 7 [2, 5] 228 1,
              .gpInfer 0 2 6 7 [4, 5] 113 1, .gpInfer 1 2 5 6 [0, 4] 51 (-1),
              .gpInfer 1 3 4 6 [0, 5] 105 (-1), .gpInfer 1 3 6 7 [0, 5] 225 1, .stabUnit 1 [1] 1,
              .gpInfer 0 2 5 6 [1, 4] 114 (-1), .gpInfer 0 2 6 7 [1, 4] 150 1,
              .gpInfer 0 2 5 7 [1, 4] 178 1, .gpInfer 0 3 6 7 [1, 4] 90 (-1),
              .gpInfer 0 1 6 7 [2, 4] 212 (-1), .gpInfer 1 2 6 7 [3, 4] 216 (-1)
            ] (.gpConflict 0 1 6 7 [4, 5])))))
      (.branch [
        .gpInfer 2 3 5 6 [0, 4] 113 (-1), .gpInfer 0 3 6 7 [2, 4] 212 (-1),
        .gpInfer 0 2 5 7 [4, 6] 116 1
      ] 102
        (.branch [
          .gpInfer 2 3 4 6 [1, 5] 114 (-1), .gpInfer 1 3 6 7 [2, 5] 228 1,
          .gpInfer 0 1 5 7 [4, 6] 210 1, .gpInfer 0 2 6 7 [1, 4] 150 1,
          .gpInfer 0 3 6 7 [1, 4] 90 (-1), .gpInfer 2 3 5 7 [1, 4] 178 1,
          .gpInfer 1 2 6 7 [3, 4] 216 (-1), .gpInfer 1 2 6 7 [4, 5] 180 (-1),
          .gpInfer 0 3 5 7 [2, 4] 60 1, .gpInfer 0 1 4 7 [2, 5] 165 (-1),
          .gpInfer 2 3 4 7 [0, 5] 177 1, .gpInfer 1 2 5 7 [3, 4] 184 (-1),
          .gpInfer 0 3 6 7 [4, 5] 120 1, .gpInfer 0 1 4 6 [3, 5] 105 1,
          .gpInfer 0 2 6 7 [3, 5] 232 1, .gpInfer 0 1 4 7 [5, 6] 225 (-1)
        ] 51
          (.branch [] 153
            (.branch [] 170
              (.branch [] 204
                (.done [])
                (.done []))
              (.branch [] 204
                (.done [])
                (.done [])))
            (.branch [] 170
              (.branch [] 204
                (.done [])
                (.done []))
              (.branch [] 204
                (.done [])
                (.done []))))
          (.branch [] 153
            (.branch [] 170
              (.branch [] 204
                (.done [])
                (.done []))
              (.branch [] 204
                (.done [])
                (.done [])))
            (.branch [] 170
              (.branch [] 204
                (.done [])
                (.done []))
              (.branch [] 204
                (.done [])
                (.done [])))))
        (.branch [] 105
          (.branch [.gpInfer 0 2 6 7 [3, 5] 232 1] 204
            (.branch [] 225
              (.fail [
                .gpInfer 0 1 4 7 [5, 6] 114 1, .gpInfer 0 2 5 6 [1, 4] 51 1,
                .gpInfer 0 3 5 6 [1, 4] 90 1, .gpInfer 0 3 5 7 [1, 4] 178 1,
                .gpInfer 0 3 6 7 [1, 4] 210 (-1), .gpInfer 0 1 5 6 [3, 4] 120 (-1),
                .stabUnit 1 [2] (-1), .gpInfer 0 1 5 7 [2, 4] 150 1, .gpInfer 0 3 5 7 [2, 4] 60 1,
                .gpInfer 0 1 4 7 [2, 5] 165 (-1), .gpInfer 1 2 4 7 [0, 5] 177 1,
                .gpInfer 0 1 6 7 [2, 5] 228 1, .gpInfer 1 2 5 7 [3, 4] 184 (-1)
              ] (.gpConflict 0 1 6 7 [4, 5]))
              (.branch [
                .gpInfer 1 2 6 7 [0, 5] 165 (-1), .gpInfer 2 3 4 7 [0, 5] 177 1,
                .gpInfer 0 1 6 7 [2, 5] 228 1, .gpInfer 0 2 6 7 [4, 5] 180 (-1),
                .gpInfer 0 1 5 7 [2, 4] 150 1, .gpInfer 2 3 5 7 [1, 4] 178 1,
                .gpInfer 0 3 5 7 [2, 4] 60 1, .gpInfer 1 2 5 7 [3, 4] 184 (-1),
                .gpInfer 0 3 6 7 [4, 5] 120 1, .gpInfer 0 1 5 6 [3, 4] 90 (-1),
                .gpInfer 2 3 5 6 [1, 4] 114 (-1), .gpInfer 1 2 6 7 [3, 4] 216 (-1),
                .gpInfer 0 1 5 7 [4, 6] 210 1
              ] 51
                (.branch [] 153
                  (.branch [] 170
                    (.done [])
                    (.done []))
                  (.branch [] 170
                    (.done [])
                    (.done [])))
                (.branch [] 153
                  (.branch [] 170
                    (.done [])
                    (.done []))
                  (.branch [] 170
                    (.done [])
                    (.done [])))))
            (.branch [
              .gpInfer 0 3 5 7 [2, 6] 228 1, .gpInfer 0 2 4 7 [3, 6] 216 (-1),
              .gpInfer 0 3 5 7 [4, 6] 120 1, .gpInfer 0 1 5 6 [3, 4] 90 (-1),
              .gpInfer 2 3 5 6 [1, 4] 114 (-1), .gpInfer 0 2 5 6 [3, 4] 60 1,
              .gpInfer 1 2 5 7 [3, 4] 184 (-1), .gpInfer 0 3 6 7 [4, 5] 177 1,
              .gpInfer 0 2 6 7 [4, 5] 180 (-1), .gpInfer 0 1 5 7 [2, 4] 150 1,
              .gpInfer 2 3 5 7 [1, 4] 178 1, .gpInfer 0 1 4 7 [2, 5] 165 (-1),
              .gpInfer 0 1 5 7 [4, 6] 210 1, .gpInfer 0 1 4 7 [5, 6] 225 (-1)
            ] 51
              (.branch [] 153
                (.branch [] 170
                  (.done [])
                  (.done []))
                (.branch [] 170
                  (.done [])
                  (.done [])))
              (.branch [] 153
                (.branch [] 170
                  (.done [])
                  (.done []))
                (.branch [] 170
                  (.done [])
                  (.done [])))))
          (.fail [
            .gpInfer 1 3 6 7 [0, 5] 225 1, .gpInfer 0 1 4 6 [3, 5] 120 (-1),
            .gpInfer 0 3 5 7 [4, 6] 216 1, .gpInfer 0 2 6 7 [3, 4] 153 (-1),
            .gpInfer 0 1 5 7 [3, 4] 184 (-1), .gpInfer 0 1 6 7 [3, 4] 90 1,
            .gpInfer 0 3 6 7 [1, 4] 210 (-1), .stabUnit 1 [2] (-1), .gpInfer 0 1 5 7 [2, 4] 150 1,
            .gpInfer 2 3 5 7 [1, 4] 178 1, .gpInfer 0 3 5 7 [2, 4] 60 1,
            .gpInfer 0 1 4 7 [2, 5] 165 (-1), .gpInfer 2 3 4 7 [0, 5] 177 1,
            .gpInfer 0 1 6 7 [2, 5] 228 1, .gpInfer 0 2 4 7 [3, 6] 204 1,
            .gpInfer 0 2 5 7 [3, 6] 232 1
          ] (.gpConflict 0 3 6 7 [4, 5])))))
    (.branch [.gpInfer 1 2 5 7 [0, 6] 225 1, .gpInfer 0 2 4 7 [1, 6] 210 (-1)] 165
      (.fail [
        .gpInfer 0 1 4 7 [2, 5] 180 1, .stabUnit 1 [3] 1, .gpInfer 0 1 5 6 [3, 4] 90 (-1),
        .gpInfer 2 3 5 6 [1, 4] 114 (-1), .gpInfer 0 2 5 6 [3, 4] 60 1,
        .gpInfer 1 3 5 6 [2, 4] 116 1, .gpInfer 1 2 5 7 [3, 4] 184 (-1),
        .gpInfer 1 2 6 7 [3, 4] 216 (-1), .gpInfer 0 1 4 6 [3, 5] 105 1,
        .gpInfer 2 3 4 6 [0, 5] 113 (-1), .gpInfer 0 2 6 7 [3, 5] 232 1,
        .gpInfer 0 2 6 7 [4, 5] 177 (-1), .gpInfer 1 2 5 7 [0, 4] 51 1,
        .gpInfer 1 3 5 7 [0, 4] 153 (-1), .gpInfer 1 3 6 7 [0, 4] 209 1,
        .gpInfer 0 3 5 7 [1, 4] 178 1
      ] (.gpConflict 0 1 6 7 [4, 5]))
      (.fail [
        .gpInfer 2 3 4 7 [0, 5] 177 1, .gpInfer 0 3 6 7 [2, 5] 228 1,
        .gpInfer 0 2 4 6 [5, 7] 180 1, .stabUnit 1 [3] 1, .gpInfer 0 1 5 6 [3, 4] 90 (-1),
        .gpInfer 2 3 5 6 [1, 4] 114 (-1), .gpInfer 0 2 5 6 [3, 4] 60 1,
        .gpInfer 1 3 5 6 [2, 4] 116 1, .gpInfer 1 2 5 7 [3, 4] 184 (-1),
        .gpInfer 1 2 6 7 [3, 4] 216 (-1), .gpInfer 0 1 4 6 [3, 5] 105 1,
        .gpInfer 2 3 4 6 [0, 5] 113 (-1), .gpInfer 0 2 6 7 [3, 5] 232 1
      ] (.gpConflict 0 2 6 7 [4, 5])))

/-- `fig2Unboxed1` admits exactly `64` valid sign completions. -/
theorem fig2Unboxed1_validSignCompletion_card :
    Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion fig2Unboxed1.toSignPattern χ} =
      64 :=
  natCard_validSignCompletion_eq_of_verifyValidEnumCount
    fig2Unboxed1.toSignPattern fig2Unboxed1ValidTree (by decide)

/-- `fig2Unboxed2` admits exactly `64` valid sign completions. -/
theorem fig2Unboxed2_validSignCompletion_card :
    Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion fig2Unboxed2.toSignPattern χ} =
      64 :=
  natCard_validSignCompletion_eq_of_verifyValidEnumCount
    fig2Unboxed2.toSignPattern fig2Unboxed2ValidTree (by decide)

end Papers.arxiv_2509_00165
