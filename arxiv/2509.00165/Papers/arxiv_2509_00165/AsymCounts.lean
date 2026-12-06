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
# Valid Sign Completion Lower Bounds (`> 1000`) for Asymmetric `n = 4` Networks (Section 5, L845)

This module proves via safe-cube partition certificates (`CubeCert`) that all six asymmetric
four-species networks from Figure 2 (`fig2Asym0`–`fig2Asym5`) admit strictly more than `1000`
valid sign completions (`IsValidSignCompletion`).
-/

public section

namespace Papers.arxiv_2509_00165

/-- Safe-cube partition certificate witnessing `1008 > 1000` valid sign completions
for `fig2Asym0`. -/
@[expose] def fig2Asym0CubeCert : CubeCert :=
  .branch [
    (240, true), (83, false), (147, true), (99, false), (163, true), (53, false), (85, true),
    (165, true), (197, false), (57, true), (153, false), (105, false), (201, false), (86, true),
    (102, true), (198, false), (154, false), (170, false), (202, false), (60, true), (108, false),
    (172, false), (210, true), (225, true), (209, true)
  ] 113
    (.branch [(114, true), (226, true)] 116
      (.branch [
        (120, false), (212, true), (216, false), (228, true), (106, false), (232, false),
        (169, false), (204, false)
      ] 177
        (.branch [(51, false), (149, true)] 58
          (.branch [] 156
            (.branch [(92, true), (150, true), (180, true), (184, false), (178, true)] 54
              (.branch [] 89
                (.done [])
                (.done [(90, false)]))
              (.branch [(166, true)] 89
                (.done [])
                (.done [(90, false)])))
            (.branch [] 89
              (.branch [(92, true)] 184
                (.branch [] 54
                  (.branch [] 150
                    (.done [(178, true), (180, true)])
                    (.branch [(166, false)] 178
                      (.done [(180, true)])
                      (.done [])))
                  (.branch [] 150
                    (.branch [(166, true)] 178
                      (.done [])
                      (.done [(180, false)]))
                    (.done [(178, false), (180, false)])))
                (.branch [(178, true), (180, true)] 54
                  (.branch [] 150
                    (.done [])
                    (.done [(166, false)]))
                  (.done [(150, true), (166, true)])))
              (.branch [(90, false)] 184
                (.branch [] 54
                  (.branch [] 150
                    (.done [(178, true), (180, true)])
                    (.branch [(166, false)] 178
                      (.done [(180, true)])
                      (.done [])))
                  (.branch [] 150
                    (.branch [(166, true)] 178
                      (.done [])
                      (.done [(180, false)]))
                    (.done [(178, false), (180, false)])))
                (.branch [(178, true), (180, true)] 54
                  (.branch [] 150
                    (.done [])
                    (.done [(166, false)]))
                  (.done [(150, true), (166, true)])))))
          (.branch [(90, false), (54, true), (178, true), (184, false), (180, true)] 92
            (.branch [] 150
              (.done [])
              (.done [(166, false), (156, false)]))
            (.branch [(156, false), (89, false)] 150
              (.done [])
              (.done [(166, false)]))))
        (.branch [(180, false), (156, false), (184, true), (58, true), (178, false)] 54
          (.branch [(51, false), (150, false), (166, false)] 89
            (.done [(92, true)])
            (.done [(90, false)]))
          (.branch [] 150
            (.branch [(166, true), (149, true)] 89
              (.done [(92, true)])
              (.done [(90, false)]))
            (.branch [] 89
              (.done [(92, true)])
              (.done [(90, false)])))))
      (.branch [(54, false), (92, false), (101, true), (120, true)] 177
        (.branch [
          (51, false), (149, true), (169, false), (58, true), (180, false), (156, false),
          (184, true)
        ] 216
          (.branch [(212, false), (150, true), (166, true), (204, true), (228, false), (232, true)]
            90
            (.done [])
            (.done [(106, false), (89, false)]))
          (.branch [
            (89, false), (90, false), (106, false), (204, false), (212, true), (228, true),
            (232, false)
          ] 150
            (.done [(166, true)])
            (.done [(178, false)])))
        (.branch [(178, false)] 184
          (.branch [(58, true), (156, false), (169, false), (180, false)] 212
            (.branch [
              (216, false), (89, false), (90, false), (106, false), (204, false), (228, true),
              (232, false)
            ] 150
              (.done [(166, true), (149, true)])
              (.done []))
            (.branch [
              (149, true), (150, true), (166, true), (204, true), (228, false), (232, true),
              (216, true)
            ] 90
              (.done [])
              (.done [(106, false), (89, false)])))
          (.branch [
            (180, true), (166, true), (228, false), (204, true), (232, true), (216, true),
            (212, false)
          ] 58
            (.branch [] 90
              (.branch [] 149
                (.done [(150, true)])
                (.done [(156, true)]))
              (.branch [(106, false), (89, false)] 149
                (.done [(150, true)])
                (.done [(156, true)])))
            (.branch [(51, true), (90, true), (106, true)] 149
              (.done [(150, true)])
              (.done [(156, true)]))))))
    (.branch [(51, true), (89, false), (177, false), (101, true), (178, false), (226, true)] 184
      (.branch [
        (58, true), (54, false), (156, false), (169, false), (180, false), (116, false),
        (92, false), (120, true)
      ] 212
        (.branch [(216, false), (90, false), (106, false), (204, false), (228, true), (232, false)]
          150
          (.done [(166, true), (149, true)])
          (.done []))
        (.branch [
          (149, true), (150, true), (166, true), (204, true), (228, false), (216, true),
          (232, true)
        ] 90
          (.done [(114, true)])
          (.done [(106, false)])))
      (.branch [
        (180, true), (216, true), (212, false), (232, true), (166, true), (228, false), (204, true)
      ] 54
        (.branch [(150, true), (58, false), (114, false), (116, true), (120, false)] 90
          (.branch [(106, true), (92, false)] 149
            (.done [])
            (.done [(156, true)]))
          (.branch [] 156
            (.done [])
            (.done [(92, false), (149, true)])))
        (.branch [] 92
          (.branch [(156, true), (116, true), (90, false), (120, false), (114, false)] 58
            (.branch [(106, false)] 149
              (.done [(150, true)])
              (.done []))
            (.branch [] 149
              (.done [(150, true)])
              (.done [])))
          (.branch [] 116
            (.branch [(114, false), (120, false)] 58
              (.branch [(90, false), (106, false)] 149
                (.done [(150, true)])
                (.done [(156, true)]))
              (.branch [] 149
                (.branch [(150, true)] 90
                  (.done [(106, true)])
                  (.done []))
                (.branch [(156, true)] 90
                  (.done [(106, true)])
                  (.done []))))
            (.branch [(149, true), (150, true)] 58
              (.branch [] 90
                (.done [(114, true), (120, true)])
                (.branch [(106, false)] 114
                  (.done [(120, true)])
                  (.done [])))
              (.branch [(90, true), (106, true)] 114
                (.done [])
                (.done [(120, false)])))))))

/-- Safe-cube partition certificate witnessing `1064 > 1000` valid sign completions
for `fig2Asym1`. -/
@[expose] def fig2Asym1CubeCert : CubeCert :=
  .branch [
    (240, true), (83, false), (147, true), (99, false), (163, true), (53, false), (85, true),
    (165, true), (197, false), (57, true), (153, false), (105, false), (201, false), (54, false),
    (150, false), (102, false), (198, true), (58, true), (90, true), (170, true), (202, true),
    (92, false), (156, false), (108, true), (172, true), (120, true), (113, true), (114, true),
    (116, false), (177, true), (51, false), (149, true), (209, true), (169, false), (225, true),
    (178, false), (180, false), (184, true)
  ] 216
    (.branch [(210, false)] 228
      (.done [(101, true), (166, false), (226, false), (204, false), (212, true), (232, false)])
      (.branch [] 226
        (.branch [(166, true), (106, false), (195, true), (232, false)] 212
          (.done [])
          (.done [(86, false), (204, true)]))
        (.branch [] 204
          (.branch [] 86
            (.branch [(212, true)] 106
              (.done [])
              (.done [(232, false)]))
            (.branch [] 106
              (.done [])
              (.done [(232, false)])))
          (.done [(212, true), (232, false)]))))
    (.branch [(89, false), (154, true), (210, false), (204, false), (212, true), (232, false)] 226
      (.done [(166, true), (106, false), (195, true), (228, false)])
      (.branch [] 228
        (.done [(101, true), (166, false)])
        (.done [])))

/-- Safe-cube partition certificate witnessing `1008 > 1000` valid sign completions
for `fig2Asym2`. -/
@[expose] def fig2Asym2CubeCert : CubeCert :=
  .branch [
    (240, true), (83, true), (147, true), (99, false), (163, false), (53, false), (149, true),
    (101, true), (197, true), (57, false), (89, false), (169, false), (201, false), (54, false),
    (102, true), (166, true), (58, false), (90, false), (154, false), (156, false), (172, false),
    (204, false)
  ] 180
    (.branch [] 225
      (.branch [
        (165, true), (105, false), (113, true), (177, true), (195, false), (209, true),
        (116, true), (212, true), (228, true), (108, false), (198, true)
      ] 114
        (.branch [
          (120, false), (106, false), (60, false), (92, false), (184, false), (153, false),
          (170, false), (178, true), (210, true), (216, false), (202, false), (232, false)
        ] 86
          (.done [(150, true), (85, true)])
          (.done []))
        (.branch [(51, true), (86, false), (106, true), (120, true), (226, false)] 216
          (.branch [
            (210, false), (150, false), (178, false), (170, true), (202, true), (184, true)
          ] 92
            (.done [(60, true), (85, false)])
            (.done []))
          (.branch [(153, false), (92, false), (202, false), (210, true), (232, false)] 178
            (.branch [] 184
              (.done [])
              (.done [(60, false), (170, false)]))
            (.done [(150, false), (170, true), (184, true)]))))
      (.branch [] 228
        (.branch [
          (165, true), (177, true), (108, false), (116, true), (198, true), (212, true),
          (226, false), (232, false)
        ] 113
          (.branch [] 120
            (.branch [(114, false), (51, true), (86, false), (106, true)] 216
              (.branch [
                (184, true), (209, true), (210, false), (150, false), (178, false), (170, true),
                (195, false), (202, true)
              ] 92
                (.done [(60, true), (85, false)])
                (.done []))
              (.branch [(153, false), (92, false), (202, false), (210, true)] 178
                (.branch [] 184
                  (.branch [] 209
                    (.done [])
                    (.done [(85, true), (195, true)]))
                  (.branch [(60, false), (170, false)] 209
                    (.done [])
                    (.done [(85, true), (195, true)])))
                (.branch [(150, false), (170, true), (184, true)] 209
                  (.done [])
                  (.done [(85, true), (195, true)]))))
            (.branch [
              (210, true), (60, false), (92, false), (105, false), (106, false), (170, false),
              (114, true), (178, true), (202, false), (184, false), (153, false), (216, false)
            ] 85
              (.branch [] 86
                (.branch [(150, true)] 195
                  (.done [])
                  (.done [(209, true)]))
                (.branch [] 195
                  (.done [])
                  (.done [(209, true)])))
              (.done [(209, true), (86, false)])))
          (.branch [
            (51, true), (85, false), (209, true), (105, true), (86, false), (106, true),
            (114, false)
          ] 210
            (.branch [(216, false), (153, false), (92, false), (202, false), (120, true)] 178
              (.branch [] 184
                (.done [])
                (.done [(60, false), (170, false)]))
              (.done [(150, false), (170, true), (184, true)]))
            (.branch [
              (120, true), (150, false), (178, false), (170, true), (195, false), (202, true),
              (184, true), (216, true)
            ] 60
              (.done [])
              (.done [(92, false)]))))
        (.branch [] 113
          (.branch [(116, true), (177, true)] 114
            (.branch [
              (120, false), (210, true), (178, true), (60, false), (184, false), (153, false),
              (170, false), (216, false), (92, false), (202, false), (226, false), (232, true)
            ] 209
              (.branch [(212, true)] 86
                (.branch [(150, true), (198, true), (85, true)] 105
                  (.done [(108, true)])
                  (.done [(106, false)]))
                (.branch [] 198
                  (.branch [] 105
                    (.done [(108, true)])
                    (.done [(106, false)]))
                  (.branch [(150, false), (195, true)] 105
                    (.done [(108, true)])
                    (.done [(106, false)]))))
              (.branch [(85, true), (195, true)] 105
                (.branch [(108, true)] 86
                  (.done [(150, true), (198, true), (212, true)])
                  (.branch [] 150
                    (.done [(198, true), (212, true)])
                    (.branch [] 198
                      (.done [(212, true)])
                      (.done []))))
                (.branch [(106, false)] 86
                  (.done [(150, true), (198, true), (212, true)])
                  (.branch [] 150
                    (.done [(198, true), (212, true)])
                    (.branch [] 198
                      (.done [(212, true)])
                      (.done []))))))
            (.branch [(51, true), (86, false), (106, true), (120, true)] 209
              (.branch [(212, true)] 216
                (.branch [
                  (210, false), (150, false), (178, false), (170, true), (184, true), (232, false),
                  (226, true)
                ] 92
                  (.branch [(85, false), (60, true), (108, false)] 195
                    (.done [(198, false)])
                    (.done [(202, true)]))
                  (.branch [] 108
                    (.branch [(60, false), (105, true)] 195
                      (.done [(198, false)])
                      (.done [(202, true)]))
                    (.branch [] 195
                      (.done [(198, false)])
                      (.done [(202, true)]))))
                (.branch [(153, false), (92, false), (202, false), (210, true)] 226
                  (.branch [
                    (170, true), (178, false), (150, false), (195, true), (198, false),
                    (184, true), (232, false)
                  ] 108
                    (.done [(60, false), (105, true)])
                    (.done []))
                  (.branch [
                    (232, true), (105, true), (170, false), (178, true), (108, true), (60, false),
                    (184, false)
                  ] 198
                    (.done [])
                    (.done [(150, false), (195, true)]))))
              (.branch [
                (85, true), (153, false), (195, true), (92, false), (210, true), (202, false),
                (216, false)
              ] 232
                (.branch [
                  (105, true), (170, false), (178, true), (226, false), (108, true), (60, false),
                  (184, false)
                ] 150
                  (.done [(198, true), (212, true)])
                  (.branch [] 198
                    (.done [(212, true)])
                    (.done [])))
                (.branch [
                  (226, true), (170, true), (178, false), (150, false), (198, false), (184, true)
                ] 108
                  (.done [(60, false), (105, true)])
                  (.done [])))))
          (.branch [(51, true), (85, false), (177, true), (209, true), (105, true), (212, true)]
            216
            (.branch [
              (210, false), (120, true), (184, true), (106, true), (232, false), (226, true),
              (170, true), (114, false), (86, false), (150, false), (178, false)
            ] 195
              (.branch [(198, false)] 60
                (.done [(108, false), (116, true)])
                (.branch [(92, false)] 108
                  (.done [])
                  (.done [(116, true)])))
              (.branch [(202, true)] 60
                (.done [(108, false), (116, true)])
                (.branch [(92, false)] 108
                  (.done [])
                  (.done [(116, true)]))))
            (.branch [
              (153, false), (92, false), (86, false), (202, false), (210, true), (114, false),
              (106, true), (120, true)
            ] 226
              (.branch [
                (170, true), (178, false), (150, false), (195, true), (198, false), (184, true),
                (232, false)
              ] 60
                (.done [(108, false), (116, true)])
                (.branch [] 108
                  (.done [])
                  (.done [(116, true)])))
              (.branch [
                (232, true), (170, false), (178, true), (108, true), (60, false), (184, false)
              ] 198
                (.done [])
                (.done [(150, false), (195, true)])))))))
    (.branch [
      (150, true), (178, true), (60, true), (165, true), (177, true), (184, true), (113, true),
      (120, true), (114, true), (116, false), (209, true), (210, true), (216, true), (212, false),
      (225, true), (105, false), (195, false)
    ] 108
      (.branch [(92, true), (228, false), (106, false), (232, true), (226, true)] 86
        (.branch [] 202
          (.done [])
          (.done [(170, false), (198, true)]))
        (.branch [(198, true), (85, false)] 170
          (.done [(202, true)])
          (.done [])))
      (.branch [(198, true), (85, true), (86, true), (228, true)] 106
        (.branch [] 170
          (.branch [] 202
            (.branch [] 226
              (.done [(232, true)])
              (.done []))
            (.done [(226, false), (232, false)]))
          (.done [(202, false), (226, false), (232, false)]))
        (.branch [] 170
          (.done [(202, true), (226, true), (232, true)])
          (.done [(202, true), (226, true), (232, true)]))))

/-- Safe-cube partition certificate witnessing `1036 > 1000` valid sign completions
for `fig2Asym3`. -/
@[expose] def fig2Asym3CubeCert : CubeCert :=
  .branch [
    (240, true), (51, false), (83, true), (163, true), (195, false), (85, false), (149, true),
    (101, false), (165, true), (57, true), (153, false), (105, false), (201, false), (86, false),
    (102, false), (198, true), (58, true), (106, false), (170, false), (156, false), (172, false),
    (204, false), (225, true), (113, true)
  ] 177
    (.branch [(147, true), (53, false), (209, true), (169, false)] 114
      (.branch [(210, true), (226, true)] 212
        (.branch [
          (216, false), (116, true), (120, false), (228, true), (108, false), (232, false),
          (202, false)
        ] 60
          (.branch [] 154
            (.branch [(90, true), (150, false), (178, true), (184, false), (180, true)] 54
              (.branch [(166, false)] 89
                (.done [])
                (.done [(92, false)]))
              (.branch [] 89
                (.done [])
                (.done [(92, false)])))
            (.branch [] 89
              (.branch [(90, true)] 184
                (.branch [] 54
                  (.branch [] 150
                    (.done [(178, false), (180, false)])
                    (.branch [(166, false)] 178
                      (.done [(180, true)])
                      (.done [])))
                  (.branch [] 150
                    (.branch [(166, true)] 178
                      (.done [])
                      (.done [(180, false)]))
                    (.done [(178, true), (180, true)])))
                (.branch [(178, true), (180, true)] 54
                  (.done [(150, false), (166, false)])
                  (.branch [] 150
                    (.done [(166, true)])
                    (.done []))))
              (.branch [(92, false)] 184
                (.branch [] 54
                  (.branch [] 150
                    (.done [(178, false), (180, false)])
                    (.branch [(166, false)] 178
                      (.done [(180, true)])
                      (.done [])))
                  (.branch [] 150
                    (.branch [(166, true)] 178
                      (.done [])
                      (.done [(180, false)]))
                    (.done [(178, true), (180, true)])))
                (.branch [(178, true), (180, true)] 54
                  (.done [(150, false), (166, false)])
                  (.branch [] 150
                    (.done [(166, true)])
                    (.done []))))))
          (.branch [(92, false), (54, false), (180, true), (184, false), (178, true)] 90
            (.branch [] 150
              (.done [(166, true), (154, false)])
              (.done []))
            (.branch [(154, false), (89, false)] 150
              (.done [(166, true)])
              (.done []))))
        (.branch [
          (150, true), (154, false), (92, true), (197, true), (216, true), (180, false),
          (60, true), (184, true)
        ] 120
          (.branch [(116, false), (54, false), (166, true), (108, true), (228, false), (232, true)]
            90
            (.done [(202, false), (89, true)])
            (.done []))
          (.branch [
            (89, true), (90, true), (202, false), (108, false), (116, true), (228, true),
            (232, false)
          ] 54
            (.done [(178, false)])
            (.done [(166, true)]))))
      (.branch [
        (54, true), (90, false), (99, true), (60, true), (116, true), (120, true), (178, false),
        (154, false), (184, true)
      ] 212
        (.branch [(228, true)] 216
          (.branch [
            (210, false), (150, false), (166, false), (202, true), (226, false), (232, true)
          ] 92
            (.done [])
            (.done [(108, false), (89, false)]))
          (.branch [
            (89, false), (92, false), (108, false), (202, false), (210, true), (226, true),
            (232, false)
          ] 150
            (.done [(180, false)])
            (.done [(166, false)])))
        (.branch [(150, true), (210, true), (180, false), (92, true), (197, true), (216, true)] 226
          (.branch [] 228
            (.branch [] 232
              (.done [])
              (.done [(108, false), (202, false)]))
            (.done [(166, true), (108, true), (232, true)]))
          (.done [(166, false), (202, true), (228, true), (232, true)]))))
    (.branch [(209, true)] 114
      (.branch [(178, false), (226, true), (210, true)] 184
        (.branch [(154, false), (60, true), (169, false), (180, false)] 212
          (.branch [
            (216, false), (228, true), (202, false), (232, false), (108, false), (116, true),
            (120, false)
          ] 54
            (.branch [] 150
              (.branch [] 89
                (.done [(90, true)])
                (.done [(92, false)]))
              (.branch [(166, false), (147, true)] 89
                (.done [(90, true)])
                (.done [(92, false)])))
            (.branch [(150, true), (166, true), (53, false)] 89
              (.done [(90, true)])
              (.done [(92, false)])))
          (.branch [(150, true), (92, true), (197, true), (216, true)] 116
            (.branch [
              (120, false), (89, true), (90, true), (202, false), (108, false), (228, true),
              (232, false)
            ] 54
              (.done [])
              (.done [(166, true), (53, false)]))
            (.branch [
              (53, false), (54, false), (166, true), (108, true), (228, false), (120, true),
              (232, true)
            ] 90
              (.done [(202, false), (89, true)])
              (.done []))))
        (.branch [
          (180, true), (120, true), (116, false), (232, true), (212, false), (150, true),
          (92, true), (197, true), (108, true), (228, false), (166, true), (216, true)
        ] 90
          (.branch [(154, false), (202, false), (89, true)] 53
            (.done [(60, false)])
            (.done [(54, false)]))
          (.branch [] 154
            (.branch [(202, true), (147, false)] 53
              (.done [(60, false)])
              (.done [(54, false)]))
            (.branch [] 53
              (.done [(60, false)])
              (.done [(54, false)])))))
      (.branch [(54, true), (90, false), (99, true), (120, true), (116, true)] 184
        (.branch [(154, false), (60, true), (169, false), (178, false), (180, false)] 212
          (.branch [(228, true)] 210
            (.branch [
              (216, false), (89, false), (92, false), (108, false), (202, false), (226, true),
              (232, false)
            ] 150
              (.done [])
              (.done [(166, false), (147, true)]))
            (.branch [
              (147, true), (150, false), (166, false), (202, true), (226, false), (232, true),
              (216, true)
            ] 92
              (.done [])
              (.done [(108, false), (89, false)])))
          (.branch [(150, true), (210, true), (92, true), (197, true), (216, true)] 226
            (.branch [] 228
              (.branch [] 232
                (.done [])
                (.done [(108, false), (202, false)]))
              (.done [(166, true), (108, true), (232, true)]))
            (.done [(166, false), (202, true), (228, true), (232, true)])))
        (.done [
          (232, true), (216, true), (212, true), (210, false), (202, true), (226, false),
          (166, false), (228, true), (180, false), (178, true), (60, true), (92, true),
          (147, true), (150, false)
        ])))

/-- Safe-cube partition certificate witnessing `1056 > 1000` valid sign completions
for `fig2Asym4`. -/
@[expose] def fig2Asym4CubeCert : CubeCert :=
  .branch [
    (240, true), (51, false), (83, true), (163, true), (195, false), (85, false), (149, true),
    (101, false), (165, true), (57, true), (153, false), (105, false), (201, false), (54, true),
    (150, true), (102, true), (198, false), (90, false), (154, false), (106, true), (170, true),
    (60, true), (92, true), (172, true), (204, true), (120, true), (113, true), (114, false),
    (177, true), (147, true), (53, false), (209, true), (169, false), (225, true), (178, false),
    (180, false), (184, true), (216, true), (212, false)
  ] 226
    (.branch [(99, true), (166, true), (202, false), (210, true), (228, false), (232, false)] 116
      (.done [])
      (.done [(86, true), (108, true)]))
    (.branch [] 228
      (.branch [(166, false), (108, false), (116, true), (197, true), (232, false)] 210
        (.done [])
        (.done [(86, true), (202, true)]))
      (.branch [] 86
        (.branch [] 108
          (.branch [] 202
            (.done [])
            (.done [(210, true), (232, false)]))
          (.branch [(116, true), (232, false)] 202
            (.done [])
            (.done [(210, true)])))
        (.done [(210, true), (116, true), (232, true), (108, true), (202, true)])))

/-- Safe-cube partition certificate witnessing `1260 > 1000` valid sign completions
for `fig2Asym5`. -/
@[expose] def fig2Asym5CubeCert : CubeCert :=
  .branch [
    (240, true), (51, false), (147, false), (99, false), (195, true), (85, true), (149, false),
    (101, true), (165, false), (57, true), (89, true), (169, true), (201, true), (54, true),
    (86, false), (166, false), (198, true), (90, false), (154, false), (106, true), (170, true),
    (60, true), (156, false), (108, false), (204, false), (120, true), (113, true), (114, false),
    (177, true), (53, false), (153, true), (209, false), (163, false), (225, false), (178, false),
    (180, false), (184, true)
  ] 232
    (.branch [(105, true), (172, false), (228, true), (202, true), (226, false), (216, true)] 212
      (.branch [] 116
        (.branch [] 210
          (.done [])
          (.done [(83, false), (150, false)]))
        (.branch [(92, false), (102, false)] 210
          (.done [])
          (.done [(83, false), (150, false)])))
      (.done [(150, true), (210, true), (92, true), (116, true), (197, false)]))
    (.branch [(228, true), (210, true), (212, true)] 92
      (.branch [(116, true), (216, true)] 226
        (.done [(102, false), (202, false)])
        (.done []))
      (.branch [] 102
        (.branch [(226, false), (116, true)] 202
          (.done [(216, true)])
          (.done []))
        (.branch [] 202
          (.done [(226, false), (216, true)])
          (.done []))))

/-- `fig2Asym0` admits strictly more than `1000` valid sign completions (at least `1008`). -/
theorem fig2Asym0_gt_thousand_completions :
    1000 < Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion fig2Asym0.toSignPattern χ} :=
  lt_of_lt_of_le (by decide : 1000 < 1008)
    (le_natCard_validSignCompletion_of_verifyCubeCertCount fig2Asym0.toSignPattern fig2Asym0CubeCert
      (by decide +kernel))

/-- `fig2Asym1` admits strictly more than `1000` valid sign completions (at least `1064`). -/
theorem fig2Asym1_gt_thousand_completions :
    1000 < Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion fig2Asym1.toSignPattern χ} :=
  lt_of_lt_of_le (by decide : 1000 < 1064)
    (le_natCard_validSignCompletion_of_verifyCubeCertCount fig2Asym1.toSignPattern fig2Asym1CubeCert
      (by decide +kernel))

/-- `fig2Asym2` admits strictly more than `1000` valid sign completions (at least `1008`). -/
theorem fig2Asym2_gt_thousand_completions :
    1000 < Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion fig2Asym2.toSignPattern χ} :=
  lt_of_lt_of_le (by decide : 1000 < 1008)
    (le_natCard_validSignCompletion_of_verifyCubeCertCount fig2Asym2.toSignPattern fig2Asym2CubeCert
      (by decide +kernel))

/-- `fig2Asym3` admits strictly more than `1000` valid sign completions (at least `1036`). -/
theorem fig2Asym3_gt_thousand_completions :
    1000 < Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion fig2Asym3.toSignPattern χ} :=
  lt_of_lt_of_le (by decide : 1000 < 1036)
    (le_natCard_validSignCompletion_of_verifyCubeCertCount fig2Asym3.toSignPattern fig2Asym3CubeCert
      (by decide +kernel))

/-- `fig2Asym4` admits strictly more than `1000` valid sign completions (at least `1056`). -/
theorem fig2Asym4_gt_thousand_completions :
    1000 < Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion fig2Asym4.toSignPattern χ} :=
  lt_of_lt_of_le (by decide : 1000 < 1056)
    (le_natCard_validSignCompletion_of_verifyCubeCertCount fig2Asym4.toSignPattern fig2Asym4CubeCert
      (by decide +kernel))

/-- `fig2Asym5` admits strictly more than `1000` valid sign completions (at least `1260`). -/
theorem fig2Asym5_gt_thousand_completions :
    1000 < Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion fig2Asym5.toSignPattern χ} :=
  lt_of_lt_of_le (by decide : 1000 < 1260)
    (le_natCard_validSignCompletion_of_verifyCubeCertCount fig2Asym5.toSignPattern fig2Asym5CubeCert
      (by decide +kernel))

/-- All six asymmetric four-species networks in Figure 2 admit strictly more than `1000` valid sign
completions. -/
theorem fig2Asym_gt_thousand_completions :
    1000 < Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion fig2Asym0.toSignPattern χ} ∧
    1000 < Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion fig2Asym1.toSignPattern χ} ∧
    1000 < Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion fig2Asym2.toSignPattern χ} ∧
    1000 < Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion fig2Asym3.toSignPattern χ} ∧
    1000 < Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion fig2Asym4.toSignPattern χ} ∧
    1000 < Nat.card {χ : PluckerBasis 4 → ℤˣ // IsValidSignCompletion fig2Asym5.toSignPattern χ} :=
  ⟨fig2Asym0_gt_thousand_completions, fig2Asym1_gt_thousand_completions,
   fig2Asym2_gt_thousand_completions, fig2Asym3_gt_thousand_completions,
   fig2Asym4_gt_thousand_completions, fig2Asym5_gt_thousand_completions⟩

end Papers.arxiv_2509_00165
