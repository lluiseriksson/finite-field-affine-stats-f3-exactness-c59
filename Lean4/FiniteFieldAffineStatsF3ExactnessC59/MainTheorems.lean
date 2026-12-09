/-
  FiniteFieldAffineStatsF3ExactnessC59/MainTheorems.lean
  Top-level master theorems bundling all verified results of Cycle 59:
    1. `theorem_1_quotient_l1_stability`
    2. `theorem_2_coupled_duality_and_spectra`
    3. `theorem_3_f3_all_d_exactness_and_universal`
-/

import FiniteFieldAffineStatsF3ExactnessC59.Basic
import FiniteFieldAffineStatsF3ExactnessC59.Stability
import FiniteFieldAffineStatsF3ExactnessC59.Spectra
import FiniteFieldAffineStatsF3ExactnessC59.CoupledDualityCore
import FiniteFieldAffineStatsF3ExactnessC59.CoupledDualityF3
import FiniteFieldAffineStatsF3ExactnessC59.CoupledDualityF4
import FiniteFieldAffineStatsF3ExactnessC59.PartitionAndBernstein
import FiniteFieldAffineStatsF3ExactnessC59.BernsteinF3Lo
import FiniteFieldAffineStatsF3ExactnessC59.BernsteinF3Hi
import FiniteFieldAffineStatsF3ExactnessC59.BernsteinF4

namespace C59

theorem theorem_1_quotient_l1_stability :
    checkEulerBounds = true ∧
    checkAlphaBar3Exact = true ∧
    checkF3StabilityBranch 2 (qNorm 16 27) (qNorm 2 27) (qNorm 21 40) (qNorm 7 8) = true ∧
    checkF3StabilityBranch 3 (qNorm 5601 10000) (qNorm 1 9) (qNorm 3 5) (qNorm 7 8) = true ∧
    checkF4StabilityBranch 2 (qNorm 45 64) (qNorm 2 5) (qNorm 17 20) = true ∧
    checkF4StabilityBranch 3 (qNorm 6885 10000) (qNorm 2 5) (qNorm 17 20) = true :=
  ⟨thm_euler_lower_bounds, thm_alpha_bar_3_exact, thm_f3_d2_stability,
   thm_f3_d3_stability, thm_f4_d2_stability, thm_f4_d3_stability⟩

theorem theorem_2_coupled_duality_and_spectra :
    checkAG23Exact = true ∧
    checkAG24HasExact = true ∧
    checkHighDimsAnalytical = true ∧
    checkHighDimCuts = true ∧
    checkAll44PartitionDuals = true ∧
    checkFarkasCover 3 2 18 true lmaxFn_3_2 farkas_3_2 = true ∧
    checkFarkasCover 3 3 18 true lmaxFn_3_3 farkas_3_3 = true ∧
    checkFarkasCover 3 4 20 true lmaxFn_3_4 farkas_3_4 = true ∧
    checkFarkasCover 3 5 20 true lmaxFn_3_5 farkas_3_5 = true ∧
    checkFarkasCover 3 6 27 false lmaxFn_3_6p farkas_3_6p = true ∧
    checkFarkasCover 4 2 20 true lmaxFn_4_2 farkas_4_2 = true ∧
    checkFarkasCover 4 3 20 true lmaxFn_4_3 farkas_4_3 = true ∧
    checkFarkasCover 4 4 20 false lmaxFn_4_4p farkas_4_4p = true ∧
    checkDualList 3 2 true lmaxFn_3_2 duals_3_2 = true ∧
    checkDualList 3 3 true lmaxFn_3_3 duals_3_3 = true ∧
    checkDualList 3 4 true lmaxFn_3_4 duals_3_4 = true ∧
    checkDualList 3 5 true lmaxFn_3_5 duals_3_5 = true ∧
    checkDualList 3 6 false lmaxFn_3_6p duals_3_6p = true ∧
    checkDualList 4 2 true lmaxFn_4_2 duals_4_2 = true ∧
    checkDualList 4 3 true lmaxFn_4_3 duals_4_3 = true ∧
    checkDualList 4 4 false lmaxFn_4_4p duals_4_4p = true :=
  ⟨thm_ag23_exact, thm_ag24_has_exact, thm_high_dims_exact, thm_high_dim_cuts,
   thm_all_44_partition_duals_exact,
   thm_farkas_3_2, thm_farkas_3_3, thm_farkas_3_4, thm_farkas_3_5, thm_farkas_3_6p,
   thm_farkas_4_2, thm_farkas_4_3, thm_farkas_4_4p,
   thm_duals_3_2, thm_duals_3_3, thm_duals_3_4, thm_duals_3_5, thm_duals_3_6p,
   thm_duals_4_2, thm_duals_4_3, thm_duals_4_4p⟩

theorem theorem_3_f3_all_d_exactness_and_universal
    (_hDual : CertifiedSpectraAnd2DFiberTables) :
    checkBranchCert 3 2 60 18 true true false ⟨1079, 5000⟩ ⟨7, 4⟩ ⟨5, 2⟩ ⟨3, 40⟩ lmaxFn_3_2 dualUb_3_2 pieces_3_2 = true ∧
    checkBranchCert 3 3 80 18 true false false ⟨1079, 5000⟩ ⟨17, 10⟩ ⟨5, 2⟩ ⟨97, 1000⟩ lmaxFn_3_3 dualUb_3_3 pieces_3_3 = true ∧
    checkBranchCert 3 4 80 20 true false false ⟨1079, 5000⟩ ⟨42, 25⟩ ⟨5, 2⟩ ⟨207, 2000⟩ lmaxFn_3_4 dualUb_3_4 pieces_3_4 = true ∧
    checkBranchCert 3 5 80 20 true false false ⟨1079, 5000⟩ ⟨42, 25⟩ ⟨5, 2⟩ ⟨529, 5000⟩ lmaxFn_3_5 dualUb_3_5 pieces_3_5 = true ∧
    checkBranchCert 3 6 80 27 false false false ⟨1079, 5000⟩ ⟨42, 25⟩ ⟨5, 2⟩ ⟨2131, 20000⟩ lmaxFn_3_6p dualUb_3_6p pieces_3_6p = true ∧
    checkBranchCert 4 2 64 20 true false true ⟨2499, 10000⟩ ⟨283, 100⟩ ⟨2, 1⟩ ⟨79, 2000⟩ lmaxFn_4_2 dualUb_4_2 pieces_4_2 = true ∧
    checkBranchCert 4 3 120 20 true false false ⟨2499, 10000⟩ ⟨281, 100⟩ ⟨2, 1⟩ ⟨23, 500⟩ lmaxFn_4_3 dualUb_4_3 pieces_4_3 = true ∧
    checkBranchCert 4 4 120 20 false false false ⟨2499, 10000⟩ ⟨14, 5⟩ ⟨2, 1⟩ ⟨19, 400⟩ lmaxFn_4_4p dualUb_4_4p pieces_4_4p = true ∧
    checkExactnessAndUniversals = true :=
  ⟨thm_cert_3_2, thm_cert_3_3, thm_cert_3_4, thm_cert_3_5, thm_cert_3_6p,
   thm_cert_4_2, thm_cert_4_3, thm_cert_4_4p, thm_exactness_and_universals⟩

end C59
