module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On the Largest Prime factor
   of the $k$-generalized Pell numbers", arXiv:2504.19052 (v1), https://arxiv.org/abs/2504.19052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Int.KPell

import Papers.arxiv_2504_19052.KPellIdentities
import Papers.arxiv_2504_19052.LogCertConstants
import Papers.arxiv_2504_19052.Section4Bounds
import Papers.arxiv_2504_19052.SmallKReductionBase
import Papers.arxiv_2504_19052.SmoothFibonacci

/-!
# Small-$k$ Linear-Form Reduction, Part 1 ($2 \le k \le 100$)

Certifies the Round-1 ($n \le 480$) and Round-2 ($n \le 60$) $\tau_1(k) / \log \alpha(k)$
LLL-multiplier reductions for $2 \le k \le 100$ of Herbert Batte, *"On the Largest Prime factor
of the $k$-generalized Pell numbers"* (`arXiv:2504.19052v1`).

## Main declarations

- `le_60_of_sevenSmooth_2_100`: if $2 \le k \le 100$, $4 \le n$, and
  $P_n^{(k)} = 2^a 3^b 5^c 7^d$, then $n \le 60$.

## Source correspondence

Supports Section 4.2.1 (`main.tex` lines 654–694) of `arXiv:2504.19052v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_19052

open Int

private def r1Entries2_20 : List (ℕ × ℕ) := [
  (2, natOfWords [0x00000016fd165843, 0x4cd249090424d0a9, 0xd288f94a0184e9f3, 0xebf9ecc74dcda24e,
    0x57c8aed562d2c0b0, 0x3330be3f8c1a3d35, 0x6e50e9b7eec0e9d5]),
  (3, natOfWords [0x00000003255b684b, 0xf013a0bf7c6edb90, 0x5ab3b4b33a2ff567, 0xf31db6c58c6794a4,
    0xcdac857ada6b114a, 0x6cad2d630535cc03, 0xc26805f4e4734202]),
  (4, natOfWords [0x000000955f6db3ac, 0x9814abba6a8158ee, 0x3b9c0a0a6be70399, 0x71891594363a5d53,
    0xc953fa3ceae7e715, 0xd06fa0c4264cff45, 0x0e722124092124b4]),
  (5, natOfWords [0x0000011bb446a443, 0x1bd8789fe2cb9d23, 0x9e596ba608e31ad2, 0x2b5d71d7dce084d7,
    0x1df893a231923066, 0x362a80ac631b8430, 0xd035cdfb2218429e]),
  (6, natOfWords [0x000000e596a06f5a, 0x396080f6a53b00d1, 0xef0d744f31502fbe, 0x2d549aab46c2de7a,
    0x4959807e0eb7848d, 0x18a3cf6776e336a5, 0xcba5872ed163adde]),
  (7, natOfWords [0x000000c473c6e2b6, 0xfbfabda10e3bd9b5, 0x7be0e5d0862cfd7a, 0xcb5f78dd58c83e1f,
    0x86b401f9d3ca741b, 0x763123207e668405, 0x2512ac6370eb8a30]),
  (8, natOfWords [0x00000079dabbbd54, 0x02b19a55481f57cb, 0x2ba7a32e99492be3, 0x52f5f6490dc514ae,
    0x59be3d6826542036, 0xddce3c319897c4c4, 0x4c594f025cd2fe7a]),
  (9, natOfWords [0x0000004ad98e3994, 0x33753e996625f408, 0x8af6fb14afa25fea, 0x5b6301f549f104f1,
    0xb4568f35bdc6199c, 0x74c91feae446fdb6, 0x5253f0d6ec48c55f]),
  (10, natOfWords [0x0000006e1dce970c, 0x7922b0d847226cf4, 0x4bf665f5af9bfaa8, 0xebfa1afab7e2c93e,
    0x2ee504fabb197111, 0xe2c82f3e18bafd01, 0xe902c71d2fdf7da1]),
  (11, natOfWords [0x00000001eedbb361, 0x581094b0b771b749, 0x56223068c01c9d94, 0xfb4a1812d38638b4,
    0xdf3aa5a6ddf5eeb6, 0x22d2dc9660f00ffd, 0x8592307214726c92]),
  (12, natOfWords [0x000000ffe4e35930, 0x90b36cf0ee3441a8, 0x6e230c898d9baee6, 0x9c6c650bbc9efb5e,
    0x7ab0bdf0ba0cfeac, 0x8762869a4668ecbe, 0x6228cbfd3c5cf717]),
  (13, natOfWords [0x000001187cb594d3, 0x6d791de04fe0482e, 0x0aa7bfb9a4a9b86c, 0xeb1e546d8fb6f9d2,
    0xfcf3eee0319e5e75, 0xa332e2152918ee9f, 0x644036516ecc2a54]),
  (14, natOfWords [0x0000014bbb0b3906, 0xb43f66b80a1d94a7, 0x5f30a26e8144eccc, 0x4bb050df1c4a40bc,
    0x8643ba826729cce8, 0x7ec93fec2d839baa, 0xaf6c73690ea9249e]),
  (15, natOfWords [0x000000553c8640fd, 0x9348ceb39d91741a, 0x7b4c9839e4f19897, 0x795c669c209795c0,
    0xdbf97c31d3698c4a, 0x890875e35430bc5a, 0x51495938c296a761]),
  (16, natOfWords [0x0000003804cfc906, 0xed9376abe1bcecc2, 0xd69f845561beefe5, 0x0d9538771dd1c5ea,
    0x1839c7b34e918115, 0xb96f781dacd1eb42, 0xe00a98460f1c910f]),
  (17, natOfWords [0x000000066b9995e3, 0x97ba8b3e0a5a6bed, 0x65b7ddc34e7cfa29, 0xa32e7086d47c6758,
    0xda421037dbb83720, 0x6f243f75b90e3ebf, 0x195bc8a32cf75d89]),
  (18, natOfWords [0x000000d430bdf55c, 0xd0cb4fa4c10749e7, 0x81752cdbdc8495fd, 0x076bafc243f71386,
    0xb03efe42c862029a, 0x1d242ee8a8e53639, 0x08b1a0222a4fe714]),
  (19, natOfWords [0x0000004715b8c362, 0xed71c31f0ba20e7b, 0x34915b79db657ea8, 0x18e107eb61fd84a3,
    0xd21f08ecfabf9a41, 0xa34bf7b0cdad7fd8, 0xd4fa8dfc9e927627]),
  (20, natOfWords [0x000000b992af8aea, 0x52f4ce8a6136114a, 0xa700fdb2432607fe, 0xcd295d1cffb42737,
    0x415158fcc268b4d7, 0x2113e8c465edeff4, 0xcd4e70c0385b2af9])]

private def r1Entries21_100 : List (ℕ × ℕ) := [
  (21, natOfWords [0x00024e8afe3af287, 0x6a100deb3a6effab, 0x0a6c6fd0cf3105a7, 0x98fdfb1f5f31bea4,
    0xd1fb65ce687faa35, 0x7ecb4d8fec701a09, 0xb5ae3f03e2cffd7c, 0x14e6bdeeded8c5a2]),
  (22, natOfWords [0x0000242b123c6998, 0xcc7eefb3a3cfdfd0, 0xbb4c8ebf41b6782d, 0x2c482961ff18b213,
    0x5228c10f2d989d2d, 0x7f7bd9b6aedb4131, 0xa5c9b1c124cfb3f5, 0xc5d6c42017effc91]),
  (23, natOfWords [0x00009864cb13ac89, 0xfd343de6ebb3b6eb, 0xac102288ca8f60f1, 0xf431a66be5b916ef,
    0x613ecfa3ef5ced16, 0xdf095bddc5007c52, 0x34e93ad4e9526d7b, 0xc01d0aa3dfde669c]),
  (24, natOfWords [0x000044987c5115b4, 0xaa37764a6359e2b8, 0xa4d40cabd2bf0c76, 0xde26304d6265a4ff,
    0xb65341fd543f7441, 0x59a37c79c1799fad, 0x028ba959856ace5b, 0xf5f3c53563ab6445]),
  (25, natOfWords [0x0000dc02d36939b2, 0xba2c1ee9f5a4621e, 0xaea71c1dfa1210a2, 0x65f90bb574a79499,
    0x0af4aac1c1355857, 0x1a448012f60e15b7, 0xa19a8fd100cf9b98, 0x246afee3d5075491]),
  (26, natOfWords [0x000004973885c2e5, 0x10e5ee5f5913adc9, 0x0bc0862d6c949485, 0xfb6b1e0f76c577c7,
    0xfe7b395216be39ce, 0x4572ab9f86f37d95, 0x60a08e1b27a73c43, 0xfbdc6697220972a3]),
  (27, natOfWords [0x0000934b2c7169a6, 0x9189ffb6b28a3c00, 0x025056ec54018d4d, 0x6c2ec8f03387c536,
    0x8fd10cbbd059847f, 0xdf6f9fc1690224b6, 0xd854cb9d7695c195, 0xec5d010d2e65bdc1]),
  (28, natOfWords [0x0001aa4f482ec6e9, 0x891a109a362f75f7, 0x473c87c195a00bd9, 0x765b408720e2f8b1,
    0xcb3869b91db5caa0, 0x595af4affe4d7041, 0x25c9ca94a18f76e1, 0x2bf15b9c17c61eaf]),
  (29, natOfWords [0x0000183afb675d76, 0x1548b41b8df71ce0, 0xec37e04ce6e02f4a, 0x912ec7c409a76131,
    0xfc860b122daf32f8, 0x1ae3bbb0c0bec911, 0x0400924bbcc32dbd, 0x18bb4bea1027db7c]),
  (30, natOfWords [0x0001221dd0215c80, 0x55a6f49c7229f76a, 0xdf94ee4f17944505, 0x18d19cfdb133daae,
    0x341b5f8f30f958b7, 0x112eafbef6475fad, 0xaaf6989eff92f1fe, 0x0f27697fe9456357]),
  (31, natOfWords [0x00002e246f0a78bd, 0x5506fd1f7f3ef370, 0x6b179aa3bfb37013, 0x0631010b284d14cd,
    0xb25b82ec93054f09, 0xe9cfcc1d8de672b5, 0x91d40b28a57f9e11, 0x5ae5785a833d61aa]),
  (32, natOfWords [0x000022b9ef61619a, 0x7ddcbcf471ca9c68, 0xd6b8c703f8397771, 0xd2ce61baa525868a,
    0x4b780e3bf5651f3c, 0x0ca3783104e635b6, 0x83d9a51da76a7d20, 0xc1b832fe729ebc47]),
  (33, natOfWords [0x0000142dcc9fba78, 0x13316c5474ccf0d6, 0xa735905d9e894ddd, 0x8f18fc2d3ae1ef87,
    0x21725f85ba49166e, 0x8766a66fc9b4eb32, 0x05b8b465a36e8f62, 0x057146a51341c94b]),
  (34, natOfWords [0x0000a6c497202faf, 0xb0b821baff6d92ba, 0xa2294d844f13a210, 0x2ac202b811d5db75,
    0x3e2e7f492ae15c32, 0xbc6509600338ee32, 0x1095ccd25e0a16f1, 0x2a5473973e0fcc4f]),
  (35, natOfWords [0x00001209d3d2f242, 0x9dac2e95a72449d1, 0xd9964b86fe9023c5, 0x9ceb7a590eff9b04,
    0x017b9fe5cef1a21b, 0xdd5f00ab02996a55, 0x599eb371fcd9a6b6, 0x8cabe46f964ac6bd]),
  (36, natOfWords [0x00008ec8cb62e51a, 0x094872704d9e7639, 0x662f77fd8225cf3a, 0x6a35fbceefd1963f,
    0xc36fccb338a6cb22, 0x649715d97204d1c8, 0x194310b91a3089bc, 0x436be13ba1fde803]),
  (37, natOfWords [0x00001f40cce74fad, 0x129ee20b5fe223d9, 0xe72cf62134499432, 0xbdf3c7c6cf5daf90,
    0x50754c1c1d2560de, 0x701c137ac74292d6, 0xb1cf4bd0a212ada6, 0x39e71a1b1b8b32bc]),
  (38, natOfWords [0x00003bec610e0cfc, 0xfbbad65a13e7e9a0, 0x49d5b8d1af170537, 0x4e747913e968a024,
    0x2ef900f1364f7763, 0xa5bda541282e9e17, 0xaa18bc576b3cbdfb, 0x516d23509219ebec]),
  (39, natOfWords [0x00000232b65343f1, 0x74b7d5975ab4908c, 0x67474f52532de100, 0xd4278818e317d717,
    0x4b414dd85818fbfb, 0xce1da5d1e40f5217, 0x44c479553286200d, 0x7d4987df8a864514]),
  (40, natOfWords [0x000005e2f96c194c, 0x17f57f4ca1afe805, 0x5e7a9423a53c3fff, 0x051c36596fb037f8,
    0x6bf01257851d5ddf, 0xa8f32f8c05e47fe1, 0x04f32deb8ec629f3, 0x09aaa72ddf508304]),
  (41, natOfWords [0x0000862c3017f0db, 0xd55f93431333931e, 0x66b6707a7651fc2c, 0x33cf29f364feefeb,
    0x9c6c013dae0cc37b, 0xd9a8a15619cb4af8, 0x817290badf332519, 0x191735887178313b]),
  (42, natOfWords [0x00004e9c4e7ad934, 0x7921ba00194060a9, 0xaa295c15b1644c6e, 0xe7fd240c76e5bce0,
    0x513f5963f1067b22, 0xb7b30bb7316b5cd5, 0x3d26d37998051649, 0xc6902cdb9d74356e]),
  (43, natOfWords [0x0001791d78b76259, 0x94b09f5ab86c37e5, 0xa7e6fe6913c8b36d, 0x40b64753d58dcfc3,
    0x757a27e3bec91309, 0x9f2a7bfb2ef4c25c, 0x0d0610a13a663cb4, 0x4e8a404d784c9286]),
  (44, natOfWords [0x000057ddf2b50b8b, 0x39200f79ce463f15, 0xa9abd42453de06c2, 0xd4e8f1ab23196875,
    0xa87ae62133d2eda2, 0x51654237f2ff581a, 0xa42d7066fb4e4e7f, 0x4d4ddf09a1b7b727]),
  (45, natOfWords [0x00000e15b820239b, 0xbde661be60e1ab0a, 0x064cb0640a38af3c, 0x5caf4d2c67740858,
    0xc14e26ff9efa4c49, 0xa2417016fdf17619, 0x0b1470e589226755, 0x31b4590f5e0d62be]),
  (46, natOfWords [0x00008a90d78e91ce, 0x9e3c07491b3221fe, 0x9a7d503501357dd7, 0xa9889b44015d7596,
    0x3f6005f7f05aeaf7, 0xa487c6b6ac5552a1, 0x94ac3cd2c098837c, 0x471e528cf375a78b]),
  (47, natOfWords [0x000050f77ba05f34, 0xa946dd7f0f844c4b, 0x0ba77e9a4f4528b3, 0xcaeeb9afe4571697,
    0x17ef4553fa3a8120, 0x8f130ee8d249be08, 0x171a6a4548c03785, 0x8f4fe132ad5b833e]),
  (48, natOfWords [0x000070c1f4dae686, 0x26d88b6f735bd5f5, 0x1ef045180044fb06, 0xfc775766e0897013,
    0xd72dca996cc46275, 0x6d655d61f57a715c, 0x22b47b46f865460a, 0x9cc1aefb2d1dda3c]),
  (49, natOfWords [0x0000a78d66178edf, 0x7f60468fdfd81bee, 0x02144b6aa2fcd9b9, 0x639b30fad6fa62c3,
    0x0e6e36ce6c93b9f2, 0xabb501e3e8f3e67f, 0x24d63bb443c3b8f9, 0xa6e7adf36c1b8227]),
  (50, natOfWords [0x00000ac326e4b59f, 0x8d768500a975b0b5, 0xd9b561600caacf2f, 0x4d610385456756a6,
    0x93e27edc0b6c405a, 0x0da1a3e1b8db3449, 0xddfaeea465c053ec, 0x57378d7b16f66ad3]),
  (51, natOfWords [0x0000d077489fb9ad, 0x8c706bcac6714755, 0x3d4d596653c55f5f, 0x1f2a50162e3e5c95,
    0x67fef2b437bb5725, 0x75b8828f3b4f8ec0, 0x90cb8226da31c989, 0xfc8fdb64c14cde97]),
  (52, natOfWords [0x00003aa3b648e084, 0xa44a6454e1af9d76, 0x20c09f225603b207, 0x193675071b67b334,
    0xffe08207b4eacb1d, 0xd1dc693840492bbc, 0x5a7c2f050a95bfd7, 0x31b2c8b830af337f]),
  (53, natOfWords [0x000088a98b24860b, 0x868f19c5613ee1ec, 0x75c3986ed14166cd, 0xcd8058b61340850b,
    0x5a0faa6f2e2b12ce, 0x81a6faaea549341b, 0x513d23c52483b313, 0x68002a5950029624]),
  (54, natOfWords [0x00009592d3d3c0de, 0x2d88f7959eb2d7ed, 0xaa4b91083eef6496, 0x2d30879b60633999,
    0xb96e2e7fdbb1e555, 0xeaec8e848cec3b7b, 0x5951e29780930de6, 0xde2d40931e1b2044]),
  (55, natOfWords [0x000092a622e4af94, 0xb7f812f24dd8c8bb, 0x1818db9f2e0f73d2, 0xfb4dec5927b11c02,
    0x71459e865c1bd3fe, 0xc6fbd516c8a87ac7, 0x675da0e7adee0fa1, 0x353e5e17953fb4fe]),
  (56, natOfWords [0x000024101ad74c9a, 0x3fb504fde629aefd, 0xf60416c0584f361e, 0x05420533a8c55ca9,
    0xe84786f710246551, 0x037aaa356f3b9f5f, 0xc4c37a23cf6004d1, 0x88d0ad1f4bcfc111]),
  (57, natOfWords [0x000008466899b9b6, 0xd981834274f178d4, 0xb7c0ede64c3a79a0, 0x6f4ef56330a5820d,
    0xc4ee52bb9f3a779b, 0xc8ab5d7fb09b7ae6, 0x8db948b4f445e2c7, 0x8026a389d4270d47]),
  (58, natOfWords [0x0000c2c4aefeec72, 0xafee0f8f94953980, 0x0833e14aa54f1ccf, 0x86a5b97d781f807c,
    0xe2e5894174299343, 0xe0fd359104eee1fe, 0x46cd45d45035a8ac, 0xd764ce2ac2d9beee]),
  (59, natOfWords [0x000053deb96e2ec7, 0x086300bd8dc53b0f, 0xd2eeca1d90ef7ce4, 0x401d2a41dd0b7eb1,
    0xf7466e660e030576, 0x303b1c7d3b69c309, 0xcdf9465ca12ebd3b, 0x3f286fb9df60ae39]),
  (60, natOfWords [0x0000ac7e0b780fce, 0x0ec3da3d39786ee7, 0x70ddc1d0b5faf3dd, 0x52eed713d25ccf06,
    0x794c6d13397c7fb4, 0x73e3c3ae5e41cf05, 0x75116236be793521, 0x7bc58568d6d01904]),
  (61, natOfWords [0x0000521dc22a9666, 0x7eec896c6afcb4f1, 0x86b5f86fd44c461b, 0xd2ce7928ae12d1cd,
    0xb4896f9ed99bd56e, 0x7107d218a28d4c9d, 0x4fb32daad0ea0299, 0xe27fb9cc1be00534]),
  (62, natOfWords [0x0000e249bc7cddb5, 0x3e99dd0bd0c110a7, 0xf00f7ed27c51eaca, 0xf52d6e97f2e955fb,
    0x75100c4c3034fd64, 0xcf65315842053a5b, 0x403809ab2239543e, 0x345520457ff06991]),
  (63, natOfWords [0x000054792052d637, 0x58c80865c552f1cd, 0x65afe0249335ea32, 0x91f23ffcb184f907,
    0x8e809a12c5bce462, 0x05d364496f8d9209, 0xc69c6d76a24880f8, 0xf6aa8619d440d1ec]),
  (64, natOfWords [0x000016b14eafb6ea, 0x08c3a99ac2ef95b5, 0x10c50f680db254d1, 0xcedc4e06bc2b6afc,
    0xa511e97b797f7537, 0x4f057cd82ece1865, 0x7f6b96b0200b0499, 0x5dc478702fa551e2]),
  (65, natOfWords [0x000034d483e941bc, 0xa63a38c6c75ff61f, 0xc987809b2287acdb, 0x379409ae8c885226,
    0xc06e0abb7f44e4b6, 0x7ab8918a173134d7, 0xccf828a3de96d932, 0x1efc49505c98545d]),
  (66, natOfWords [0x00001c1be9d5926f, 0xea48ca2446929654, 0x0de35b9780f1fd0c, 0xf549b7f1ac6a723c,
    0x28d09410fe8f8153, 0xdc537ec987204798, 0x06eb11b7f0150ebe, 0x6851ca4dece69a3b]),
  (67, natOfWords [0x0000f0c8862dff58, 0x6beaa1bc3e886626, 0x43c03cf276eabeec, 0xe83d5100273f95d4,
    0xc16d952f574aee5b, 0xc325cd17e26735cb, 0xf3299d7c622d594e, 0xf8b05087feabbd2e]),
  (68, natOfWords [0x0000ad6feb363296, 0xab21f05019c5932a, 0xf8a87f8af6acfd83, 0x731da19c7f4174cd,
    0xceee5784ccfda307, 0x5ba95cfe2fa4b70a, 0xbfdaba8c1662eec4, 0x2b463280054fb6ba]),
  (69, natOfWords [0x00001bd84f943ce4, 0x2d80bb4c3238dfef, 0x7307d76cfb71012e, 0x4f301ac6a683add3,
    0xdb3188c337c2fcdd, 0xcf2dd2cf4c4f4807, 0x125baa56a00eb741, 0x2868087bd260b351]),
  (70, natOfWords [0x0000465376ecd856, 0x1e697d9c8a04af3d, 0xc4fa459f6b578b8d, 0xc2eec8854bf78016,
    0x715202373b4b55be, 0x547f9e624f321db0, 0xcc23c37f76acc1b6, 0xc59adfc12237cf3c]),
  (71, natOfWords [0x000079ffecfd1ae7, 0x8c4671d86b0429cd, 0xf25bc8b22a98cae5, 0x69f9eb2e86cfdaa3,
    0x692ae6154a5f943b, 0xe5b722a7a3bb9bd5, 0xe240509fa19ac159, 0x75ffd41fcbbe12c8]),
  (72, natOfWords [0x000038b028c70841, 0x3080eeaeb8dd99c8, 0xd5eefd00fa6ed007, 0x315f4df5576d7f32,
    0xe4bc23b704323edd, 0xdc96bfd9e700eda6, 0x9abf1d80d38bf058, 0x27220f629e812f2c]),
  (73, natOfWords [0x000012b3d4f62a15, 0xce5db7b167f7ea74, 0x527dfc8ff5515a8e, 0xd2b8818573fe713f,
    0x67f2ec099cd7054d, 0xecec27164b729b67, 0x340613bd4940e2df, 0xffac333e592d7fb5]),
  (74, natOfWords [0x000070f335c70cc7, 0x6e441e7963020264, 0x5dea45b3ec461970, 0x4f03b18042af59e7,
    0x910d44ccfe2a89ce, 0x0411eae4f8f63b98, 0x1cc1d4bce7475c7f, 0x8c871c6fce43f1ac]),
  (75, natOfWords [0x0000f94bece5f596, 0x8115eac057a6a499, 0x528d7f59656f6460, 0x3f69ee7ecbf472e5,
    0x205075a8e721b2fe, 0xfde85c8f72b72897, 0x3b8b6c61b5c08226, 0x88770033b989f98c]),
  (76, natOfWords [0x00013bd6e2fc5a0a, 0x8892463b8c62c511, 0x412aaf948973d6d0, 0x84ab0383d0e4aa52,
    0x6396884d3b451d75, 0xb4aeca59d26b7762, 0x90200c21c035e61e, 0x7acf3957f9c13541]),
  (77, natOfWords [0x000036f6fa45f514, 0x60543ad37e0a9559, 0x4581b60c440723d0, 0xe2b55f19bc70428d,
    0x25a4912a4a53d1e1, 0xcfa8ee17e6840053, 0xfd00eebd5be4188c, 0x00991b2ff9e05687]),
  (78, natOfWords [0x0000581fda31986a, 0xf9a2b7283f5ac376, 0x8e98960dac04f892, 0x664b98420fe2513a,
    0x4857ce6f01506419, 0xd6e8c73df68a5c99, 0xfda6169fe4d80ce2, 0x892cfd21359000dd]),
  (79, natOfWords [0x000051608966a758, 0x78fb15794faf9e6e, 0xc1cc3b716c114038, 0x4125680ba60614e2,
    0x12d7e9212d24d3ed, 0xc54628f7cad0f674, 0xf65e167b3cbd46c8, 0x055b1b83bd970a25]),
  (80, natOfWords [0x0000520d639c8c6a, 0xec6e63e8da850de6, 0x7c936d44be314168, 0xfdba7816a452e2e7,
    0x74c01e18b7609c3d, 0xee9f76179b09dbdf, 0x53ebb510373217ac, 0xb2bb39f82a0b0650]),
  (81, natOfWords [0x00002523be837931, 0x67534c8e97fde33d, 0x5882ffdcb20e6bf7, 0xc8883cdad908bb20,
    0x94f3cb98408c8205, 0x56d20cc6990b5ca6, 0xf3eaa894bce7c0b9, 0x041df9757e1921d1]),
  (82, natOfWords [0x00002a2f6293da88, 0x3e4636a436b2e681, 0x7369b9cff4c10adf, 0xec1dbe4219d290e0,
    0xe32c9a8021506367, 0xc247891b20d2a6dc, 0xc1095ea0d7f134e1, 0x617baa7066593b79]),
  (83, natOfWords [0x00031bab7659023d, 0x62940f3641706e06, 0x0619dc69a58d0eff, 0xe84eb1ce00467b99,
    0x1f33187da71cd869, 0x5aab1d1c63941e11, 0x90b93d702d5c0117, 0x4430e3a6a858fb05]),
  (84, natOfWords [0x000000df65f45a9c, 0x28ec87dbc25066c5, 0x99d5006a9ea18a1b, 0x51110c4e5d6d1f42,
    0x6c4e4b1e09a30752, 0x0c7905b530764b75, 0xba242d8cd58253b3, 0xbb545ddcbbd3d404]),
  (85, natOfWords [0x0001565999e79ed8, 0x4e2d025160ebd121, 0xd45fa350e1903661, 0xfc2382e3880cb362,
    0xcdf556e4b80c470e, 0xf59e5baf18d4eca0, 0x2cb93960ce3fcb9d, 0x95a20009f32182af]),
  (86, natOfWords [0x000156d6a0d82993, 0x2b1b12a854b10472, 0x476263a93372a2b5, 0xd1e96c61813abc65,
    0xfe8791dc03aaf32c, 0x071edc3e3cbc1d28, 0x1ac69323225860e5, 0xfcc42e6c36a532ea]),
  (87, natOfWords [0x000010138c30a694, 0xdadb6e85485e66e0, 0x836a0353ca8f2675, 0xec94dbe7c35bf700,
    0xaee90a4ade15dee2, 0x1fb1b9753c7aad4f, 0xb95503abd482c0fb, 0xf6136507ee06c42d]),
  (88, natOfWords [0x00008a185581064c, 0x485d7de904e86eb7, 0xa5cfe7a021a56a98, 0x7354ac35540b1a03,
    0xdc1642a441c7f282, 0x334c53d04371c44a, 0xb2a5415bb0ac4173, 0xbb64baaa3f534b77]),
  (89, natOfWords [0x0000414b93940da4, 0x192fa0adf9791eee, 0x9e42c4ffffdb2589, 0x6cb4ef300dcf6079,
    0x34d450284317278e, 0x49cb19b4f52ebce8, 0x427b93b1f33db1bf, 0xa532acd180a19572]),
  (90, natOfWords [0x000000293a45125f, 0xd6cb9cd087b2140d, 0xbfb16013ab0a2167, 0x389cd0af2354abea,
    0xb5085fafb2bc1dee, 0x9a91f5fa1708c5a4, 0xb0652373980cbda1, 0xe291e575a54ee5a4]),
  (91, natOfWords [0x00004851ff16be15, 0xaa4c5af55b8f1897, 0x6c0d236274554fa2, 0x81cbe26046f94438,
    0xd978e9dfd7685ced, 0x03f5d4b342c62943, 0xab555ac79d450ef2, 0xdf14c9cd6eea5170]),
  (92, natOfWords [0x00003d911870507d, 0xdf1370b2480ced62, 0x56322d450a0e79c3, 0xc8c9aae646c78b91,
    0xa39f224f9aa4b01f, 0x65126646d9e65a6e, 0x99f583984c4b1c32, 0xcfe685139e00b7cf]),
  (93, natOfWords [0x00000fb56bc196f9, 0x247c4120f3d633cc, 0x8d3085cb3c9f8953, 0x2e9b36ed596120c5,
    0x2d9cee8ebb0356ab, 0x5e8d3e58eca50b4c, 0xd951c4e3c40700f6, 0x3ca8a76be308dbb9]),
  (94, natOfWords [0x000002b6c9187b0a, 0xedf595f89c91908b, 0x3085a0e4506be255, 0xd03e73fd702b536a,
    0xc463b2b710866342, 0xfb691f06cd5e5f83, 0xf4c225900ea4491e, 0xbbb7f434a8d1b979]),
  (95, natOfWords [0x00005cd490f5b3fb, 0xb9f1bc770ab8da83, 0x62ce236f8f5b839b, 0xb34893fe3b119fc8,
    0xe64164330362f7da, 0x4f1baf61bd2a03bd, 0x3972a91315704af4, 0x0de50c788da9bed5]),
  (96, natOfWords [0x000033d5fed8a14c, 0xcdb21970fb986ba0, 0x1d443cd0098e85cd, 0xb39fb4c11b5cbac8,
    0xda921f18c592a933, 0xacb581e7c7148c3d, 0x582b52ff033cb5a9, 0xad4e4e54bab3d757]),
  (97, natOfWords [0x00018833c2751257, 0x8ef65428845d4ce0, 0xaad3b16cffec6bb9, 0x73bac7cb6f4c601d,
    0x39a1cec50d6f6ec5, 0xce201cdf396960f8, 0x745c4d9a4e0189ca, 0x38121d32f8ff26f0]),
  (98, natOfWords [0x0000a3c71f946b98, 0x3af910cd34f189d9, 0xdda3f2bd06ed6c46, 0x4e5319d5196fe9e9,
    0x5a3deabc9386676a, 0x723f28d3c4cc62be, 0xf914e8e57488b447, 0x756539cce79aa699]),
  (99, natOfWords [0x00000e7391ae8c48, 0xbc7fa67c5469ef8e, 0x9a595c9453103952, 0xf3fe7ac9ea3f49dd,
    0x368ac56564b4381f, 0x8da4ad338278f532, 0xa0d7c5467a8bd0fb, 0x88e76d09a6800ce6]),
  (100, natOfWords [0x00010643c8c65975, 0x6ab9d979514a76ff, 0xfa9daf17ac97b405,
    0x36bf1f6eddac5279, 0xce94d4f5b5849c19, 0x05aa1b83280dda15, 0xef703e0e33214011,
    0x3c47d1f6c950c3e1])]

private def r2Entries2_100 : List (ℕ × ℕ) := [
  (2, 243737749425822), (3, 63551785308073), (4, 37380436663023), (5, 528839798580970),
  (6, 231905797591589), (7, 34913879789843), (8, 254797951113976), (9, 46725318431107),
  (10, 176750795404502), (11, 59959173546997), (12, 7002117831499), (13, 15756888894326),
  (14, 133315081232134), (15, 58696665223983), (16, 51691708694419), (17, 11864362359880),
  (18, 70092952138234), (19, 864893336234355), (20, 365964165726071), (21, 344591584935607),
  (22, 325523832245473), (23, 69553825199537), (24, 99106023402494), (25, 153409861162969),
  (26, 125004140078901), (27, 258536449440742), (28, 73312426453853), (29, 30986854614215),
  (30, 32594578321676), (31, 194039162688840), (32, 77245303874909), (33, 63236906512136),
  (34, 203011070299869), (35, 32434993368760), (36, 39528506235890), (37, 191937992901077),
  (38, 276632001363259), (39, 305209181580243), (40, 417468121580843), (41, 6785008257661),
  (42, 6785008257661), (43, 6785008257661), (44, 6785008257661), (45, 407782809888928),
  (46, 407782809888928), (47, 407782809888928), (48, 407782809888928), (49, 407782809888928),
  (50, 407782809888928), (51, 407782809888928), (52, 407782809888928), (53, 407782809888928),
  (54, 407782809888928), (55, 407782809888928), (56, 407782809888928), (57, 407782809888928),
  (58, 407782809888928), (59, 407782809888928), (60, 407782809888928), (61, 407782809888928),
  (62, 407782809888928), (63, 407782809888928), (64, 407782809888928), (65, 407782809888928),
  (66, 407782809888928), (67, 407782809888928), (68, 407782809888928), (69, 407782809888928),
  (70, 407782809888928), (71, 407782809888928), (72, 407782809888928), (73, 407782809888928),
  (74, 407782809888928), (75, 407782809888928), (76, 407782809888928), (77, 407782809888928),
  (78, 407782809888928), (79, 407782809888928), (80, 407782809888928), (81, 407782809888928),
  (82, 407782809888928), (83, 407782809888928), (84, 407782809888928), (85, 407782809888928),
  (86, 407782809888928), (87, 407782809888928), (88, 407782809888928), (89, 407782809888928),
  (90, 407782809888928), (91, 407782809888928), (92, 407782809888928), (93, 407782809888928),
  (94, 407782809888928), (95, 407782809888928), (96, 407782809888928), (97, 407782809888928),
  (98, 407782809888928), (99, 407782809888928), (100, 407782809888928)]

private theorem r1_cert_2_20 :
    checkKPellTau1Batch 576 104 1 460
      (log2Lo 576 6) (log2Hi 576 6) (log3Lo 576 6) (log3Hi 576 6)
      (log5Lo 576 6) (log5Hi 576 6) (log7Lo 576 6) (log7Hi 576 6)
      (logPhiLo 576 6) (logPhiHi 576 6)
      (logTenDivLo 576 6) (logTenDivHi 576 6)
      (rPhiLo 576) (rPhiHi 576) r1Entries2_20 = true := by
  decide +kernel

private theorem r1_cert_21_100 :
    checkKPellTau1Batch 672 122 1 530
      (log2Lo 672 6) (log2Hi 672 6) (log3Lo 672 6) (log3Hi 672 6)
      (log5Lo 672 6) (log5Hi 672 6) (log7Lo 672 6) (log7Hi 672 6)
      (logPhiLo 672 6) (logPhiHi 672 6)
      (logTenDivLo 672 6) (logTenDivHi 672 6)
      (rPhiLo 672) (rPhiHi 672) r1Entries21_100 = true := by
  decide +kernel

private theorem r2_cert_2_100 :
    checkKPellTau1Batch 128 10 1 62
      (log2Lo 128 4) (log2Hi 128 4) (log3Lo 128 4) (log3Hi 128 4)
      (log5Lo 128 4) (log5Hi 128 4) (log7Lo 128 4) (log7Hi 128 4)
      (logPhiLo 128 4) (logPhiHi 128 4)
      (logTenDivLo 128 4) (logTenDivHi 128 4)
      (rPhiLo 128) (rPhiHi 128) r2Entries2_100 = true := by
  decide +kernel

private theorem r1_map_2_20 :
    r1Entries2_20.map Prod.fst = List.range' 2 19 := by
  decide +kernel

private theorem r1_map_21_100 :
    r1Entries21_100.map Prod.fst = List.range' 21 80 := by
  decide +kernel

private theorem r2_map_2_100 :
    r2Entries2_100.map Prod.fst = List.range' 2 99 := by
  decide +kernel

/-- For `2 ≤ k ≤ 100` and `4 ≤ n`, every `{2, 3, 5, 7}`-smooth $k$-Pell number satisfies
`n ≤ 60`. -/
theorem le_60_of_sevenSmooth_2_100 {k n a b c d : ℕ} (hk2 : 2 ≤ k) (hk100 : k ≤ 100)
    (hn4 : 4 ≤ n) (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    n ≤ 60 := by
  have hn480 : n ≤ 480 := by
    by_cases hk20 : k ≤ 20
    · obtain ⟨q, hmem⟩ := exists_snd_mem_of_map_fst_eq_range' (k := k) r1_map_2_20 hk2 (by omega)
      have hlb := tau1_lb_of_batch (n := n) (by decide) r1_cert_2_20 hmem
        (sum_exponents_le_two_pow_104_of_le_20 hk2 hk20 hn4 hprod)
      exact n_le_480_of_tau1_lb_le_20 hk2 hn4 hprod hlb
    · obtain ⟨q, hmem⟩ := exists_snd_mem_of_map_fst_eq_range' (k := k) r1_map_21_100
        (by omega) (by omega)
      have hlb := tau1_lb_of_batch (n := n) (by decide) r1_cert_21_100 hmem
        (sum_exponents_le_two_pow_122_of_le_100 hk2 hk100 hn4 hprod)
      exact n_le_480_of_tau1_lb_gt_20 (by omega) hn4 (by decide) hprod hlb
  obtain ⟨q, hmem⟩ := exists_snd_mem_of_map_fst_eq_range' (k := k) r2_map_2_100 hk2 (by omega)
  have hlb := tau1_lb_of_batch (n := n) (by decide) r2_cert_2_100 hmem
    (sum_exponents_le_two_pow_10_of_n_le_480 hk2 hn4 hn480 hprod)
  exact n_le_60_of_tau1_lb hk2 hn4 hprod hlb

end Papers.arxiv_2504_19052
