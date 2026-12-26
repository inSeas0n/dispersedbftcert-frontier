/-
  VerifyAxioms — Exhaustive Machine-Checked Axiom Audit for DispersedBftCert (arXiv:2611.24833)
  Pure-Init Lean 4.37.0 (0 Mathlib, 0 sorryAx, 0 native_decide, 0 Classical.choice, 0 Quot.sound).
  Audits all 125 project-owned public theorems (76 [], 49 [propext]).
-/
import DispersedBftCert

/-- info: 'DispersedBftCert.BugInjection.db_all_eight_bug_slots_verified' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.db_all_eight_bug_slots_verified

/-- info: 'DispersedBftCert.BugInjection.db_all_eight_bugs_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.db_all_eight_bugs_disproved

/-- info: 'DispersedBftCert.BugInjection.db_all_eight_nonvacuous_separated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.db_all_eight_nonvacuous_separated

/-- info: 'DispersedBftCert.BugInjection.B01.b01_clean_safe_on_wB01' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B01.b01_clean_safe_on_wB01

/-- info: 'DispersedBftCert.BugInjection.B01.b01_buggy_unsafe_on_wB01' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B01.b01_buggy_unsafe_on_wB01

/-- info: 'DispersedBftCert.BugInjection.B01.b01_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B01.b01_nonvacuous_clean_ne_buggy

/-- info: 'DispersedBftCert.BugInjection.B01.b01_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B01.b01_buggy_not_safe

/-- info: 'DispersedBftCert.BugInjection.B01.b01_buggy_refutes_bft_quorum_safety' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B01.b01_buggy_refutes_bft_quorum_safety

/-- info: 'DispersedBftCert.BugInjection.B02.b02_clean_safe_on_wB02' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B02.b02_clean_safe_on_wB02

/-- info: 'DispersedBftCert.BugInjection.B02.b02_buggy_unsafe_on_wB02' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B02.b02_buggy_unsafe_on_wB02

/-- info: 'DispersedBftCert.BugInjection.B02.b02_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B02.b02_nonvacuous_clean_ne_buggy

/-- info: 'DispersedBftCert.BugInjection.B02.b02_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B02.b02_buggy_not_safe

/-- info: 'DispersedBftCert.BugInjection.B02.b02_buggy_refutes_commit_inv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B02.b02_buggy_refutes_commit_inv

/-- info: 'DispersedBftCert.BugInjection.B03.b03_clean_safe_on_wB03' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B03.b03_clean_safe_on_wB03

/-- info: 'DispersedBftCert.BugInjection.B03.b03_buggy_unsafe_on_wB03' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B03.b03_buggy_unsafe_on_wB03

/-- info: 'DispersedBftCert.BugInjection.B03.b03_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B03.b03_nonvacuous_clean_ne_buggy

/-- info: 'DispersedBftCert.BugInjection.B03.b03_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B03.b03_buggy_not_safe

/-- info: 'DispersedBftCert.BugInjection.B03.b03_buggy_refutes_client_confirm' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B03.b03_buggy_refutes_client_confirm

/-- info: 'DispersedBftCert.BugInjection.B04.b04_clean_safe_on_wB04' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B04.b04_clean_safe_on_wB04

/-- info: 'DispersedBftCert.BugInjection.B04.b04_buggy_unsafe_on_wB04' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B04.b04_buggy_unsafe_on_wB04

/-- info: 'DispersedBftCert.BugInjection.B04.b04_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B04.b04_nonvacuous_clean_ne_buggy

/-- info: 'DispersedBftCert.BugInjection.B04.b04_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B04.b04_buggy_not_safe

/-- info: 'DispersedBftCert.BugInjection.B04.b04_buggy_refutes_checkpoint_safety' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B04.b04_buggy_refutes_checkpoint_safety

/-- info: 'DispersedBftCert.BugInjection.B05.b05_clean_safe_on_wB05' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B05.b05_clean_safe_on_wB05

/-- info: 'DispersedBftCert.BugInjection.B05.b05_buggy_unsafe_on_wB05' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B05.b05_buggy_unsafe_on_wB05

/-- info: 'DispersedBftCert.BugInjection.B05.b05_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B05.b05_nonvacuous_clean_ne_buggy

/-- info: 'DispersedBftCert.BugInjection.B05.b05_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B05.b05_buggy_not_safe

/-- info: 'DispersedBftCert.BugInjection.B05.b05_buggy_refutes_rs_fairness' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B05.b05_buggy_refutes_rs_fairness

/-- info: 'DispersedBftCert.BugInjection.B06.b06_clean_safe_on_wB06' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B06.b06_clean_safe_on_wB06

/-- info: 'DispersedBftCert.BugInjection.B06.b06_buggy_unsafe_on_wB06' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B06.b06_buggy_unsafe_on_wB06

/-- info: 'DispersedBftCert.BugInjection.B06.b06_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B06.b06_nonvacuous_clean_ne_buggy

/-- info: 'DispersedBftCert.BugInjection.B06.b06_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B06.b06_buggy_not_safe

/-- info: 'DispersedBftCert.BugInjection.B06.b06_buggy_refutes_vc_corroboration' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B06.b06_buggy_refutes_vc_corroboration

/-- info: 'DispersedBftCert.BugInjection.B07.b07_clean_safe_on_wB07' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B07.b07_clean_safe_on_wB07

/-- info: 'DispersedBftCert.BugInjection.B07.b07_buggy_unsafe_on_wB07' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B07.b07_buggy_unsafe_on_wB07

/-- info: 'DispersedBftCert.BugInjection.B07.b07_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B07.b07_nonvacuous_clean_ne_buggy

/-- info: 'DispersedBftCert.BugInjection.B07.b07_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B07.b07_buggy_not_safe

/-- info: 'DispersedBftCert.BugInjection.B07.b07_buggy_refutes_inv6_selection' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B07.b07_buggy_refutes_inv6_selection

/-- info: 'DispersedBftCert.BugInjection.B08.b08_clean_safe_on_wB08' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B08.b08_clean_safe_on_wB08

/-- info: 'DispersedBftCert.BugInjection.B08.b08_buggy_unsafe_on_wB08' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B08.b08_buggy_unsafe_on_wB08

/-- info: 'DispersedBftCert.BugInjection.B08.b08_nonvacuous_clean_ne_buggy' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B08.b08_nonvacuous_clean_ne_buggy

/-- info: 'DispersedBftCert.BugInjection.B08.b08_buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B08.b08_buggy_not_safe

/-- info: 'DispersedBftCert.BugInjection.B08.b08_buggy_refutes_float_gate' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.BugInjection.B08.b08_buggy_refutes_float_gate

/-- info: 'DispersedBftCert.Core.dbCeilDiv_eq_of_pos' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbCeilDiv_eq_of_pos

/-- info: 'DispersedBftCert.Core.dbCeilDiv_mul_ge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbCeilDiv_mul_ge

/-- info: 'DispersedBftCert.Core.dbCeilDiv_mul_le' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbCeilDiv_mul_le

/-- info: 'DispersedBftCert.Core.dbCeilDiv_mul_exact' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbCeilDiv_mul_exact

/-- info: 'DispersedBftCert.Core.dbCeilDiv_le_self' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbCeilDiv_le_self

/-- info: 'DispersedBftCert.Core.dbBoolBit_le_of_imp' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbBoolBit_le_of_imp

/-- info: 'DispersedBftCert.Core.dbCountFin_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbCountFin_mono

/-- info: 'DispersedBftCert.Core.dbCountFin_congr' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbCountFin_congr

/-- info: 'DispersedBftCert.Core.dbCountFin_add_not' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbCountFin_add_not

/-- info: 'DispersedBftCert.Core.dbCountFin_split' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbCountFin_split

/-- info: 'DispersedBftCert.Core.dbCountFin_inter_ge' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbCountFin_inter_ge

/-- info: 'DispersedBftCert.Core.dbCountFin_honest_sub' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbCountFin_honest_sub

/-- info: 'DispersedBftCert.Core.dbCountFin_inter_ge_in_carrier' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbCountFin_inter_ge_in_carrier

/-- info: 'DispersedBftCert.Core.dbExists_honest_in_f_plus_one' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbExists_honest_in_f_plus_one

/-- info: 'DispersedBftCert.Core.dbCountFin_honest_diff_dark' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbCountFin_honest_diff_dark

/-- info: 'DispersedBftCert.Core.dbOfNat_pos' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbOfNat_pos

/-- info: 'DispersedBftCert.Core.dbOfNat_nonneg' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbOfNat_nonneg

/-- info: 'DispersedBftCert.Core.dbOfNat_add_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbOfNat_add_eqv

/-- info: 'DispersedBftCert.Core.dbLe_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbLe_congr

/-- info: 'DispersedBftCert.Core.dbAdd_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbAdd_eqv_congr

/-- info: 'DispersedBftCert.Core.dbMul_eqv_congr' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbMul_eqv_congr

/-- info: 'DispersedBftCert.Core.dbZero_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbZero_mul_eqv

/-- info: 'DispersedBftCert.Core.dbOne_mul_eqv' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbOne_mul_eqv

/-- info: 'DispersedBftCert.Core.dbAdd_mul_eqv' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbAdd_mul_eqv

/-- info: 'DispersedBftCert.Core.dbSumFinRatQ_const' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbSumFinRatQ_const

/-- info: 'DispersedBftCert.Core.dbftOutwardLeGate_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Core.dbftOutwardLeGate_sound

/-- info: 'DispersedBftCert.Proofs.ex2_undetectable_dark_replicas' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.ex2_undetectable_dark_replicas

/-- info: 'DispersedBftCert.Proofs.thm5_checkpoint_recovery_honest_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm5_checkpoint_recovery_honest_witness

/-- info: 'DispersedBftCert.Proofs.p3_checkpoint_recovery_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.p3_checkpoint_recovery_spec

/-- info: 'DispersedBftCert.Proofs.client_inform_quorum_honest_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.client_inform_quorum_honest_witness

/-- info: 'DispersedBftCert.Proofs.checkFPlusOneQuorum_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.checkFPlusOneQuorum_sound

/-- info: 'DispersedBftCert.Proofs.w3_client_f_informs_zero_honest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w3_client_f_informs_zero_honest

/-- info: 'DispersedBftCert.Proofs.w4_checkpoint_f_poisoned_zero_honest' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w4_checkpoint_f_poisoned_zero_honest

/-- info: 'DispersedBftCert.Proofs.thm8_consistency_all_views' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm8_consistency_all_views

/-- info: 'DispersedBftCert.Proofs.thm8_sys_consistency_across_views' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm8_sys_consistency_across_views

/-- info: 'DispersedBftCert.Proofs.thm8_ledger_prefix_consistency' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm8_ledger_prefix_consistency

/-- info: 'DispersedBftCert.Proofs.thm9_dispersedbft_consensus' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm9_dispersedbft_consensus

/-- info: 'DispersedBftCert.Proofs.dbCheckAllUpperBounds_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.dbCheckAllUpperBounds_sound

/-- info: 'DispersedBftCert.Proofs.dbCheckAllMarginSeparations_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.dbCheckAllMarginSeparations_sound

/-- info: 'DispersedBftCert.Proofs.db09_compositional_five_pillar_safety' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.db09_compositional_five_pillar_safety

/-- info: 'DispersedBftCert.Proofs.db10_dual_tcb_dominance' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.db10_dual_tcb_dominance

/-- info: 'DispersedBftCert.Proofs.db10_anti_goodhart_gaming_detected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.db10_anti_goodhart_gaming_detected

/-- info: 'DispersedBftCert.Proofs.pairwise_w1_to_w8_cert_ok' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.pairwise_w1_to_w8_cert_ok

/-- info: 'DispersedBftCert.Proofs.pairwise_w1_to_w8_strictly_distinct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.pairwise_w1_to_w8_strictly_distinct

/-- info: 'DispersedBftCert.Proofs.dbft_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.dbft_wire_json_lf_hygiene

/-- info: 'DispersedBftCert.Proofs.ida_bft_params_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.ida_bft_params_bounds

/-- info: 'DispersedBftCert.Proofs.ida_three_halves_iff_bft' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.ida_three_halves_iff_bft

/-- info: 'DispersedBftCert.Proofs.ida_unrounded_sum_le_three_halves' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.ida_unrounded_sum_le_three_halves

/-- info: 'DispersedBftCert.Proofs.ida_ceiling_dispersal_bound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.ida_ceiling_dispersal_bound

/-- info: 'DispersedBftCert.Proofs.ida_divisible_exact_three_halves_and_pbft_ratio' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.ida_divisible_exact_three_halves_and_pbft_ratio

/-- info: 'DispersedBftCert.Proofs.ida_primary_egress_le_pbft' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.ida_primary_egress_le_pbft

/-- info: 'DispersedBftCert.Proofs.p1_ida_dispersal_bandwidth_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.p1_ida_dispersal_bandwidth_spec

/-- info: 'DispersedBftCert.Proofs.rem1_rs_rotate_bijection' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.rem1_rs_rotate_bijection

/-- info: 'DispersedBftCert.Proofs.rem1_rs_rotate_iter_val' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.rem1_rs_rotate_iter_val

/-- info: 'DispersedBftCert.Proofs.rem1_rs_rotate_period' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.rem1_rs_rotate_period

/-- info: 'DispersedBftCert.Proofs.rem1_rs_every_backup_hits_parity' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.rem1_rs_every_backup_hits_parity

/-- info: 'DispersedBftCert.Proofs.w5_unrotated_rs_starvation_vs_rotated' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w5_unrotated_rs_starvation_vs_rotated

/-- info: 'DispersedBftCert.Proofs.w8_float64_bandwidth_mirage_caught' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w8_float64_bandwidth_mirage_caught

/-- info: 'DispersedBftCert.Proofs.bft_quorum_honest_intersection_count' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.bft_quorum_honest_intersection_count

/-- info: 'DispersedBftCert.Proofs.p2_bft_quorum_intersection_spec' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.p2_bft_quorum_intersection_spec

/-- info: 'DispersedBftCert.Proofs.p2_consensus_election_safety_bridge' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.p2_consensus_election_safety_bridge

/-- info: 'DispersedBftCert.Proofs.thm2_proposal_consistency' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm2_proposal_consistency

/-- info: 'DispersedBftCert.Proofs.thm3_normal_case_good_primary' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm3_normal_case_good_primary

/-- info: 'DispersedBftCert.Proofs.thm4_commit_invariant' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm4_commit_invariant

/-- info: 'DispersedBftCert.Proofs.w1_n3f_split_brain_zero_honest_overlap' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w1_n3f_split_brain_zero_honest_overlap

/-- info: 'DispersedBftCert.Proofs.w2_subquorum_commit_breaks_thm4' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w2_subquorum_commit_breaks_thm4

/-- info: 'DispersedBftCert.Proofs.vc_failure_amplification_honest' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.vc_failure_amplification_honest

/-- info: 'DispersedBftCert.Proofs.vc_failure_sync_amplifies_all' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.vc_failure_sync_amplifies_all

/-- info: 'DispersedBftCert.Proofs.vcReq1Payload_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.vcReq1Payload_sound

/-- info: 'DispersedBftCert.Proofs.vcReq2Corr_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.vcReq2Corr_sound

/-- info: 'DispersedBftCert.Proofs.vcReq3NoOver_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.vcReq3NoOver_sound

/-- info: 'DispersedBftCert.Proofs.vcReq4Recon_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.vcReq4Recon_sound

/-- info: 'DispersedBftCert.Proofs.cor1_vc_inv_quorum_witness' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.cor1_vc_inv_quorum_witness

/-- info: 'DispersedBftCert.Proofs.cor2_vc_newview_preserves_executed' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.cor2_vc_newview_preserves_executed

/-- info: 'DispersedBftCert.Proofs.dbftTransSys_view_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.dbftTransSys_view_mono

/-- info: 'DispersedBftCert.Proofs.dbftTransSys_inv6_preserved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.dbftTransSys_inv6_preserved

/-- info: 'DispersedBftCert.Proofs.thm7_inv_commit_preserved' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm7_inv_commit_preserved

/-- info: 'DispersedBftCert.Proofs.thm7_executed_persists_across_views' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.thm7_executed_persists_across_views

/-- info: 'DispersedBftCert.Proofs.w6_dropped_corroboration_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w6_dropped_corroboration_rejected

/-- info: 'DispersedBftCert.Proofs.w7_stale_view_choice_violates_inv6' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.Proofs.w7_stale_view_choice_violates_inv6

/-- info: 'DispersedBftCert.dispersedbftcert_wire_json_lf_hygiene' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.dispersedbftcert_wire_json_lf_hygiene

/-- info: 'DispersedBftCert.dispersedbftcert_frontier_complete_pack' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms DispersedBftCert.dispersedbftcert_frontier_complete_pack
