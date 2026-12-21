import PtolCAT0

/-!
# Axioms and statement checks for the formalized results of the PtolCAT0 paper
-/

#print axioms PtolCAT0.lem_hierarchy_core
#print axioms PtolCAT0.lem_hierarchy_cat
#print axioms PtolCAT0.cat0_ptolemaic
#print axioms PtolCAT0.thm_sqrt2_ptol
#print axioms PtolCAT0.thm_sqrt2_sharp
#print axioms PtolCAT0.thm_sqrt2_sharp_cat
#print axioms PtolCAT0.thm_sqrt2_contrast
#print axioms PtolCAT0.thm_sixpt
#print axioms PtolCAT0.lem_ks_kkt
#print axioms PtolCAT0.thm_diam1
#print axioms PtolCAT0.thm_sntks_1
#print axioms PtolCAT0.thm_sntks_L
#print axioms PtolCAT0.thm_s4_conv_P
#print axioms PtolCAT0.thm_s4_conv
#print axioms PtolCAT0.thm_dichotomy_small
#print axioms PtolCAT0.prop_counterex5_P
#print axioms PtolCAT0.thm_dichotomy_fail56
#print axioms PtolCAT0.thm_bowtie
#print axioms PtolCAT0.thm_apx_1
#print axioms PtolCAT0.lem_deg2
#print axioms PtolCAT0.thm_divisibility_1
#print axioms PtolCAT0.thm_divisibility_3
#print axioms PtolCAT0.thm_polytabloid_1
#print axioms PtolCAT0.thm_polytabloid_2_P
#print axioms PtolCAT0.lem_kjnk_kkt_P
#print axioms PtolCAT0.thm_divisibility_2_LP
#print axioms PtolCAT0.thm_twoprime_LP
#print axioms PtolCAT0.prop_j104_j114
#print axioms PtolCAT0.cor_j94_LP
#print axioms PtolCAT0.lem_oddeven
#print axioms PtolCAT0.thm_jn3_small
#print axioms PtolCAT0.thm_jn3_main
#print axioms PtolCAT0.thm_jn3_eight
#print axioms PtolCAT0.thm_all_jnk_P
#print axioms PtolCAT0.lem_girth4_P
#print axioms PtolCAT0.thm_sixpt_half
#print axioms PtolCAT0.thm_sixpt_c3
#print axioms PtolCAT0.thm_sixpt_endpoints
#print axioms PtolCAT0.thm_sixpt_pmin0
#print axioms PtolCAT0.thm_sixpt_rot
#print axioms PtolCAT0.thm_sixpt_asym
#print axioms PtolCAT0.thm_sixpt_asym_lim
#print axioms PtolCAT0.thm_dichotomy_fail_ge7
#print axioms PtolCAT0.thm_dichotomy_13
#print axioms PtolCAT0.thm_min_t7_2
#print axioms PtolCAT0.thm_min_t7_2_asymp
#print axioms PtolCAT0.thm_uniform_witness
#print axioms PtolCAT0.prop_counterex_ge7_P
#print axioms PtolCAT0.lem_snt_hilb
#print axioms PtolCAT0.thm_sntks_hilb
#print axioms PtolCAT0.prop_counterex5_hilb
#print axioms PtolCAT0.prop_counterex_ge7_hilb
#print axioms PtolCAT0.thm_divisibility_2_hilb
#print axioms PtolCAT0.thm_twoprime_hilb
#print axioms PtolCAT0.prop_j104_j114_hilb
#print axioms PtolCAT0.thm_jn3_main_hilb
#print axioms PtolCAT0.thm_jn3_eight_hilb
#print axioms PtolCAT0.cor_j94_hilb
#print axioms PtolCAT0.thm_uniform_main
#print axioms PtolCAT0.thm_uniform_packing
#print axioms PtolCAT0.lem_lk6_quant
#print axioms PtolCAT0.j73_sts
#print axioms PtolCAT0.thm_j73_gap
#print axioms PtolCAT0.rem_jk4
#print axioms PtolCAT0.thm_all_jnk_onlyif
#print axioms PtolCAT0.thm_all_jnk_iff_P
#print axioms PtolCAT0.thm_jn3_seven
#print axioms PtolCAT0.thm_apx_2
#print axioms PtolCAT0.cor_j94_Pneg

example : PtolCAT0.stmt_lem_hierarchy_core := PtolCAT0.lem_hierarchy_core
example : PtolCAT0.stmt_lem_hierarchy_cat := PtolCAT0.lem_hierarchy_cat
example : PtolCAT0.stmt_cat0_ptolemaic := PtolCAT0.cat0_ptolemaic
example : PtolCAT0.stmt_thm_sqrt2_ptol := PtolCAT0.thm_sqrt2_ptol
example : PtolCAT0.stmt_thm_sqrt2_sharp := PtolCAT0.thm_sqrt2_sharp
example : PtolCAT0.stmt_thm_sqrt2_sharp_cat := PtolCAT0.thm_sqrt2_sharp_cat
example : PtolCAT0.stmt_thm_sqrt2_contrast := PtolCAT0.thm_sqrt2_contrast
example : PtolCAT0.stmt_thm_sixpt := PtolCAT0.thm_sixpt
example : PtolCAT0.stmt_lem_ks_kkt := PtolCAT0.lem_ks_kkt
example : PtolCAT0.stmt_thm_diam1 := PtolCAT0.thm_diam1
example : PtolCAT0.stmt_thm_sntks_1 := PtolCAT0.thm_sntks_1
example : PtolCAT0.stmt_thm_sntks_L := PtolCAT0.thm_sntks_L
example : PtolCAT0.stmt_thm_s4_conv_P := PtolCAT0.thm_s4_conv_P
example : PtolCAT0.stmt_thm_s4_conv := PtolCAT0.thm_s4_conv
example : PtolCAT0.stmt_thm_dichotomy_small := PtolCAT0.thm_dichotomy_small
example : PtolCAT0.stmt_prop_counterex5_P := PtolCAT0.prop_counterex5_P
example : PtolCAT0.stmt_thm_dichotomy_fail56 := PtolCAT0.thm_dichotomy_fail56
example : PtolCAT0.stmt_thm_bowtie := PtolCAT0.thm_bowtie
example : PtolCAT0.stmt_thm_apx_1 := PtolCAT0.thm_apx_1
example : PtolCAT0.stmt_lem_deg2 := PtolCAT0.lem_deg2
example : PtolCAT0.stmt_thm_divisibility_1 := PtolCAT0.thm_divisibility_1
example : PtolCAT0.stmt_thm_divisibility_3 := PtolCAT0.thm_divisibility_3
example : PtolCAT0.stmt_thm_polytabloid_1 := PtolCAT0.thm_polytabloid_1
example : PtolCAT0.stmt_thm_polytabloid_2_P := PtolCAT0.thm_polytabloid_2_P
example : PtolCAT0.stmt_lem_kjnk_kkt_P := PtolCAT0.lem_kjnk_kkt_P
example : PtolCAT0.stmt_thm_divisibility_2_LP := PtolCAT0.thm_divisibility_2_LP
example : PtolCAT0.stmt_thm_twoprime_LP := PtolCAT0.thm_twoprime_LP
example : PtolCAT0.stmt_prop_j104_j114 := PtolCAT0.prop_j104_j114
example : PtolCAT0.stmt_cor_j94_LP := PtolCAT0.cor_j94_LP
example : PtolCAT0.stmt_lem_oddeven := PtolCAT0.lem_oddeven
example : PtolCAT0.stmt_thm_jn3_small := PtolCAT0.thm_jn3_small
example : PtolCAT0.stmt_thm_jn3_main := PtolCAT0.thm_jn3_main
example : PtolCAT0.stmt_thm_jn3_eight := PtolCAT0.thm_jn3_eight
example : PtolCAT0.stmt_thm_all_jnk_P := PtolCAT0.thm_all_jnk_P
example : PtolCAT0.stmt_lem_girth4_P := PtolCAT0.lem_girth4_P
example : PtolCAT0.stmt_thm_sixpt_half := PtolCAT0.thm_sixpt_half
example : PtolCAT0.stmt_thm_sixpt_c3 := PtolCAT0.thm_sixpt_c3
example : PtolCAT0.stmt_thm_sixpt_endpoints := PtolCAT0.thm_sixpt_endpoints
example : PtolCAT0.stmt_thm_sixpt_pmin0 := PtolCAT0.thm_sixpt_pmin0
example : PtolCAT0.stmt_thm_sixpt_rot := PtolCAT0.thm_sixpt_rot
example : PtolCAT0.stmt_thm_sixpt_asym := PtolCAT0.thm_sixpt_asym
example : PtolCAT0.stmt_thm_sixpt_asym_lim := PtolCAT0.thm_sixpt_asym_lim
example : PtolCAT0.stmt_thm_dichotomy_fail_ge7 := PtolCAT0.thm_dichotomy_fail_ge7
example : PtolCAT0.stmt_thm_dichotomy_13 := PtolCAT0.thm_dichotomy_13
example : PtolCAT0.stmt_thm_min_t7_2 := PtolCAT0.thm_min_t7_2
example : PtolCAT0.stmt_thm_min_t7_2_asymp := PtolCAT0.thm_min_t7_2_asymp
example : PtolCAT0.stmt_thm_uniform_witness := PtolCAT0.thm_uniform_witness
example : PtolCAT0.stmt_prop_counterex_ge7_P := PtolCAT0.prop_counterex_ge7_P
example : PtolCAT0.stmt_lem_snt_hilb := PtolCAT0.lem_snt_hilb
example : PtolCAT0.stmt_thm_sntks_hilb := PtolCAT0.thm_sntks_hilb
example : PtolCAT0.stmt_prop_counterex5_hilb := PtolCAT0.prop_counterex5_hilb
example : PtolCAT0.stmt_prop_counterex_ge7_hilb := PtolCAT0.prop_counterex_ge7_hilb
example : PtolCAT0.stmt_thm_divisibility_2_hilb := PtolCAT0.thm_divisibility_2_hilb
example : PtolCAT0.stmt_thm_twoprime_hilb := PtolCAT0.thm_twoprime_hilb
example : PtolCAT0.stmt_prop_j104_j114_hilb := PtolCAT0.prop_j104_j114_hilb
example : PtolCAT0.stmt_thm_jn3_main_hilb := PtolCAT0.thm_jn3_main_hilb
example : PtolCAT0.stmt_thm_jn3_eight_hilb := PtolCAT0.thm_jn3_eight_hilb
example : PtolCAT0.stmt_cor_j94_hilb := PtolCAT0.cor_j94_hilb
example : PtolCAT0.stmt_thm_uniform_main := PtolCAT0.thm_uniform_main
example : PtolCAT0.stmt_thm_uniform_packing := PtolCAT0.thm_uniform_packing
example : PtolCAT0.stmt_lem_lk6_quant := PtolCAT0.lem_lk6_quant
example : PtolCAT0.stmt_j73_sts := PtolCAT0.j73_sts
example : PtolCAT0.stmt_thm_j73_gap := PtolCAT0.thm_j73_gap
example : PtolCAT0.stmt_rem_jk4 := PtolCAT0.rem_jk4
example : PtolCAT0.stmt_thm_all_jnk_onlyif := PtolCAT0.thm_all_jnk_onlyif
example : PtolCAT0.stmt_thm_all_jnk_iff_P := PtolCAT0.thm_all_jnk_iff_P
example : PtolCAT0.stmt_thm_jn3_seven := PtolCAT0.thm_jn3_seven
example : PtolCAT0.stmt_thm_apx_2 := PtolCAT0.thm_apx_2
example : PtolCAT0.stmt_cor_j94_Pneg := PtolCAT0.cor_j94_Pneg
