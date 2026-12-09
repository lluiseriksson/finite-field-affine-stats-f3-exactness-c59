import FiniteFieldAffineStatsF3ExactnessC59.PartitionAndBernstein

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

namespace C59

def pieces_4_2 : List CoupledPiece := [
  ⟨⟨283, 100⟩, ⟨883, 200⟩, ⟨7383, 10000⟩, ⟨(-100), 359⟩, ⟨17, 372⟩, ⟨1, 443⟩, ⟨61, 430⟩, ⟨23, 200⟩⟩,
  ⟨⟨883, 200⟩, ⟨7381, 1600⟩, ⟨3, 4⟩, ⟨(-389), 1344⟩, ⟨52, 1065⟩, ⟨2, 801⟩, ⟨41, 315⟩, ⟨1, 8⟩⟩,
  ⟨⟨7381, 1600⟩, ⟨3849, 800⟩, ⟨117, 320⟩, ⟨(-1425), 8729⟩, ⟨195, 5777⟩, ⟨26, 14169⟩, ⟨2253, 26335⟩, ⟨27, 200⟩⟩,
  ⟨⟨3849, 800⟩, ⟨2083, 400⟩, ⟨(-393), 1250⟩, ⟨47, 666⟩, ⟨8, 1863⟩, ⟨1, 2000⟩, ⟨37, 1915⟩, ⟨51, 250⟩⟩,
  ⟨⟨2083, 400⟩, ⟨6, 1⟩, ⟨(-23961), 50000⟩, ⟨4901, 37443⟩, ⟨(-185), 43611⟩, ⟨1, 44610⟩, ⟨193, 40093⟩, ⟨177, 1000⟩⟩
]
theorem thm_cert_4_2 : checkBranchCert 4 2 64 20 true false true ⟨2499, 10000⟩ ⟨283, 100⟩ ⟨2, 1⟩ ⟨79, 2000⟩ lmaxFn_4_2 dualUb_4_2 pieces_4_2 = true := by decide

def pieces_4_3 : List CoupledPiece := [
  ⟨⟨281, 100⟩, ⟨881, 200⟩, ⟨36893, 50000⟩, ⟨(-59), 214⟩, ⟨14, 303⟩, ⟨1, 405⟩, ⟨69, 475⟩, ⟨13, 100⟩⟩,
  ⟨⟨881, 200⟩, ⟨7367, 1600⟩, ⟨3, 4⟩, ⟨(-23), 83⟩, ⟨2, 43⟩, ⟨1, 403⟩, ⟨57, 398⟩, ⟨13, 100⟩⟩,
  ⟨⟨7367, 1600⟩, ⟨3843, 800⟩, ⟨15999, 50000⟩, ⟨(-51), 379⟩, ⟨43, 1471⟩, ⟨2, 1175⟩, ⟨7, 74⟩, ⟨7, 50⟩⟩,
  ⟨⟨3843, 800⟩, ⟨2081, 400⟩, ⟨(-7227), 50000⟩, ⟨8, 449⟩, ⟨7, 622⟩, ⟨1, 1046⟩, ⟨78, 1867⟩, ⟨39, 200⟩⟩,
  ⟨⟨2081, 400⟩, ⟨6, 1⟩, ⟨(-35207), 100000⟩, ⟨15, 157⟩, ⟨0, 1⟩, ⟨169, 486000⟩, ⟨2, 81⟩, ⟨169, 1000⟩⟩
]
theorem thm_cert_4_3 : checkBranchCert 4 3 120 20 true false false ⟨2499, 10000⟩ ⟨281, 100⟩ ⟨2, 1⟩ ⟨23, 500⟩ lmaxFn_4_3 dualUb_4_3 pieces_4_3 = true := by decide

def pieces_4_4p : List CoupledPiece := [
  ⟨⟨14, 5⟩, ⟨22, 5⟩, ⟨74543, 100000⟩, ⟨(-97), 352⟩, ⟨22, 477⟩, ⟨1, 407⟩, ⟨1, 7⟩, ⟨13, 100⟩⟩,
  ⟨⟨22, 5⟩, ⟨23, 5⟩, ⟨3, 4⟩, ⟨(-469), 1697⟩, ⟨37, 799⟩, ⟨4, 1623⟩, ⟨96, 677⟩, ⟨13, 100⟩⟩,
  ⟨⟨23, 5⟩, ⟨47, 10⟩, ⟨8049, 25000⟩, ⟨(-41), 305⟩, ⟨57, 1960⟩, ⟨3, 1777⟩, ⟨177, 1894⟩, ⟨7, 50⟩⟩,
  ⟨⟨47, 10⟩, ⟨24, 5⟩, ⟨(-2441), 50000⟩, ⟨(-85), 6606⟩, ⟨67, 4590⟩, ⟨10, 9479⟩, ⟨491, 9763⟩, ⟨17, 100⟩⟩,
  ⟨⟨24, 5⟩, ⟨26, 5⟩, ⟨(-1281), 10000⟩, ⟨11, 833⟩, ⟨6, 515⟩, ⟨1, 1040⟩, ⟨17, 403⟩, ⟨24, 125⟩⟩,
  ⟨⟨26, 5⟩, ⟨6, 1⟩, ⟨(-17263), 50000⟩, ⟨13, 138⟩, ⟨0, 1⟩, ⟨83, 247500⟩, ⟨4, 165⟩, ⟨83, 500⟩⟩
]
theorem thm_cert_4_4p : checkBranchCert 4 4 120 20 false false false ⟨2499, 10000⟩ ⟨14, 5⟩ ⟨2, 1⟩ ⟨19, 400⟩ lmaxFn_4_4p dualUb_4_4p pieces_4_4p = true := by decide

/-! ### 4. All-Dimension F_3 Exactness Inequalities & Universal Normalized Drop Corollaries -/

def checkExactnessAndUniversals : Bool :=
  -- F_3 exactness across ALL d >= 2: (2/3 - targ) < c_3(d, 0) for d=2,3,4,5 and < 56012/100000 < c_3(inf,0) for d>=6
  qLt (qNorm 2 3 - qNorm 3 40) (qNorm 16 27) &&
  qLt (qNorm 2 3 - qNorm 97 1000) (qNorm 416 729) &&
  qLt (qNorm 2 3 - qNorm 207 2000) (qNorm 33280 59049) &&
  qLt (qNorm 2 3 - qNorm 529 5000) (qNorm 8053760 14348907) &&
  qLt (qNorm 2 3 - qNorm 2131 20000) (qNorm 56012 100000) &&
  -- F_4 records: 1421/2000 (d=2), 88/125 (d=3), 281/400 (d>=4)
  (qNorm 3 4 - qNorm 79 2000 == qNorm 1421 2000) &&
  (qNorm 3 4 - qNorm 23 500 == qNorm 88 125) &&
  (qNorm 3 4 - qNorm 19 400 == qNorm 281 400) &&
  -- Universal normalized drops q^2 * ((q-1)/q - lam*_q(d, 1)):
  -- d >= 2: 79/125 > 5/8, beating F_4(2), F_3(2)=2/3, F_5(2)=4/5, q>=7 >= 6/7
  qLt (qNorm 5 8) (qNorm 79 125) &&
  qLt (qNorm 79 125) (qNorm 2 3) &&
  qLt (qNorm 2 3) (qNorm 4 5) &&
  qLt (qNorm 4 5) (qNorm 6 7) &&
  -- d >= 3: 92/125, beating F_4(3), q>=7 >= 6/7, F_3(3)=70/81, F_5(3)=596/625
  qLt (qNorm 92 125) (qNorm 6 7) &&
  qLt (qNorm 6 7) (qNorm 70 81) &&
  qLt (qNorm 70 81) (qNorm 596 625) &&
  -- d >= 4: 19/25 > 3/4, beating F_4(>=4), q>=7 >= 6/7, F_3(>=4)>=6086/6561, F_5(>=4)>=596/625
  qLt (qNorm 3 4) (qNorm 19 25) &&
  qLt (qNorm 19 25) (qNorm 6 7) &&
  qLt (qNorm 6 7) (qNorm 6086 6561) &&
  qLt (qNorm 6086 6561) (qNorm 596 625)

theorem thm_exactness_and_universals : checkExactnessAndUniversals = true := by decide

end C59
