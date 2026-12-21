module

public import WalrasianAllOrNothing

/-!
# Verification Harness (`WalrasianAllOrNothing`)

Explicit `#check` and `#print axioms` audit covering all 8 compared declarations (6 principal theorems and 2 supporting corollaries) (`C1`–`C8`)
plus 126 supporting library declarations (134 explicitly listed declarations in total).
-/

#check @WalrasianAllOrNothing.strictImprove_is_strictBestResponse
#print axioms WalrasianAllOrNothing.strictImprove_is_strictBestResponse

#check @WalrasianAllOrNothing.threshold_crossings_le
#print axioms WalrasianAllOrNothing.threshold_crossings_le

#check @WalrasianAllOrNothing.total_crossings_le
#print axioms WalrasianAllOrNothing.total_crossings_le

#check @WalrasianAllOrNothing.buyer_runs_le
#print axioms WalrasianAllOrNothing.buyer_runs_le

#check @WalrasianAllOrNothing.path_length_le_and_nash_termination
#print axioms WalrasianAllOrNothing.path_length_le_and_nash_termination

#check @WalrasianAllOrNothing.simultaneous_sharpness_construction
#print axioms WalrasianAllOrNothing.simultaneous_sharpness_construction

#check @WalrasianAllOrNothing.maxDownwardCrossings_amgm_upper
#print axioms WalrasianAllOrNothing.maxDownwardCrossings_amgm_upper

#check @WalrasianAllOrNothing.maxDownwardCrossings_asymptotic_lower
#print axioms WalrasianAllOrNothing.maxDownwardCrossings_asymptotic_lower

#check @WalrasianAllOrNothing.activateList_cons
#print axioms WalrasianAllOrNothing.activateList_cons

#check @WalrasianAllOrNothing.activateList_nil
#print axioms WalrasianAllOrNothing.activateList_nil

#check @WalrasianAllOrNothing.activeBid_nonneg
#print axioms WalrasianAllOrNothing.activeBid_nonneg

#check @WalrasianAllOrNothing.activeWeight_balMask
#print axioms WalrasianAllOrNothing.activeWeight_balMask

#check @WalrasianAllOrNothing.activeWeight_initMask
#print axioms WalrasianAllOrNothing.activeWeight_initMask

#check @WalrasianAllOrNothing.activeWeight_le_total
#print axioms WalrasianAllOrNothing.activeWeight_le_total

#check @WalrasianAllOrNothing.aonAlloc_affordable
#print axioms WalrasianAllOrNothing.aonAlloc_affordable

#check @WalrasianAllOrNothing.aonAlloc_eq_demand_of_gt
#print axioms WalrasianAllOrNothing.aonAlloc_eq_demand_of_gt

#check @WalrasianAllOrNothing.aonAlloc_eq_demand_of_pos
#print axioms WalrasianAllOrNothing.aonAlloc_eq_demand_of_pos

#check @WalrasianAllOrNothing.aonAlloc_eq_zero_of_lt
#print axioms WalrasianAllOrNothing.aonAlloc_eq_zero_of_lt

#check @WalrasianAllOrNothing.aonAlloc_sum_le
#print axioms WalrasianAllOrNothing.aonAlloc_sum_le

#check @WalrasianAllOrNothing.aonAlloc_zero_or_demand
#print axioms WalrasianAllOrNothing.aonAlloc_zero_or_demand

#check @WalrasianAllOrNothing.aonPrice_le_bid_of_pos
#print axioms WalrasianAllOrNothing.aonPrice_le_bid_of_pos

#check @WalrasianAllOrNothing.aonPrice_le_of_winner
#print axioms WalrasianAllOrNothing.aonPrice_le_of_winner

#check @WalrasianAllOrNothing.aonPrice_pos
#print axioms WalrasianAllOrNothing.aonPrice_pos

#check @WalrasianAllOrNothing.attainable_le_amgm
#print axioms WalrasianAllOrNothing.attainable_le_amgm

#check @WalrasianAllOrNothing.attainable_zero
#print axioms WalrasianAllOrNothing.attainable_zero

#check @WalrasianAllOrNothing.bidCode_le_two
#print axioms WalrasianAllOrNothing.bidCode_le_two

#check @WalrasianAllOrNothing.bidCode_mono
#print axioms WalrasianAllOrNothing.bidCode_mono

#check @WalrasianAllOrNothing.bidCode_strict_of_straddle
#print axioms WalrasianAllOrNothing.bidCode_strict_of_straddle

#check @WalrasianAllOrNothing.bid_ge_of_no_inc_between
#print axioms WalrasianAllOrNothing.bid_ge_of_no_inc_between

#check @WalrasianAllOrNothing.bid_le_of_no_dec_between
#print axioms WalrasianAllOrNothing.bid_le_of_no_dec_between

#check @WalrasianAllOrNothing.buyerWeight_pos
#print axioms WalrasianAllOrNothing.buyerWeight_pos

#check @WalrasianAllOrNothing.buyer_decMoves_le
#print axioms WalrasianAllOrNothing.buyer_decMoves_le

#check @WalrasianAllOrNothing.buyer_incMoves_le
#print axioms WalrasianAllOrNothing.buyer_incMoves_le

#check @WalrasianAllOrNothing.buyer_upCrossings_le
#print axioms WalrasianAllOrNothing.buyer_upCrossings_le

#check @WalrasianAllOrNothing.cPref_eq_sum_lt
#print axioms WalrasianAllOrNothing.cPref_eq_sum_lt

#check @WalrasianAllOrNothing.cPref_mono
#print axioms WalrasianAllOrNothing.cPref_mono

#check @WalrasianAllOrNothing.card_le_succ_of_between
#print axioms WalrasianAllOrNothing.card_le_succ_of_between

#check @WalrasianAllOrNothing.deactivateList_cons
#print axioms WalrasianAllOrNothing.deactivateList_cons

#check @WalrasianAllOrNothing.deactivateList_nil
#print axioms WalrasianAllOrNothing.deactivateList_nil

#check @WalrasianAllOrNothing.demand_antitone
#print axioms WalrasianAllOrNothing.demand_antitone

#check @WalrasianAllOrNothing.demand_le_raw
#print axioms WalrasianAllOrNothing.demand_le_raw

#check @WalrasianAllOrNothing.demand_le_supply
#print axioms WalrasianAllOrNothing.demand_le_supply

#check @WalrasianAllOrNothing.downCrossings_le_succ_upCrossings
#print axioms WalrasianAllOrNothing.downCrossings_le_succ_upCrossings

#check @WalrasianAllOrNothing.exists_bid_drop_between
#print axioms WalrasianAllOrNothing.exists_bid_drop_between

#check @WalrasianAllOrNothing.exists_ef_index
#print axioms WalrasianAllOrNothing.exists_ef_index

#check @WalrasianAllOrNothing.exists_imm_prev_move
#print axioms WalrasianAllOrNothing.exists_imm_prev_move

#check @WalrasianAllOrNothing.exists_maxGridIndex_mem
#print axioms WalrasianAllOrNothing.exists_maxGridIndex_mem

#check @WalrasianAllOrNothing.exists_split_offsets
#print axioms WalrasianAllOrNothing.exists_split_offsets

#check @WalrasianAllOrNothing.exists_upCrossing_between
#print axioms WalrasianAllOrNothing.exists_upCrossing_between

#check @WalrasianAllOrNothing.flipDecs_activateList
#print axioms WalrasianAllOrNothing.flipDecs_activateList

#check @WalrasianAllOrNothing.flipDecs_append
#print axioms WalrasianAllOrNothing.flipDecs_append

#check @WalrasianAllOrNothing.flipDecs_deactivateList
#print axioms WalrasianAllOrNothing.flipDecs_deactivateList

#check @WalrasianAllOrNothing.flipDown_append
#print axioms WalrasianAllOrNothing.flipDown_append

#check @WalrasianAllOrNothing.flipUp_append
#print axioms WalrasianAllOrNothing.flipUp_append

#check @WalrasianAllOrNothing.flipsAllMasks_append
#print axioms WalrasianAllOrNothing.flipsAllMasks_append

#check @WalrasianAllOrNothing.fullSharpSteps_spec
#print axioms WalrasianAllOrNothing.fullSharpSteps_spec

#check @WalrasianAllOrNothing.gridPrice_le_iff
#print axioms WalrasianAllOrNothing.gridPrice_le_iff

#check @WalrasianAllOrNothing.gridPrice_mono
#print axioms WalrasianAllOrNothing.gridPrice_mono

#check @WalrasianAllOrNothing.gridPrice_pos
#print axioms WalrasianAllOrNothing.gridPrice_pos

#check @WalrasianAllOrNothing.gridPrice_strictMono
#print axioms WalrasianAllOrNothing.gridPrice_strictMono

#check @WalrasianAllOrNothing.initSteps_spec
#print axioms WalrasianAllOrNothing.initSteps_spec

#check @WalrasianAllOrNothing.isEnvyFreePrice_iff
#print axioms WalrasianAllOrNothing.isEnvyFreePrice_iff

#check @WalrasianAllOrNothing.log_one_add_div_eight
#print axioms WalrasianAllOrNothing.log_one_add_div_eight

#check @WalrasianAllOrNothing.losing_vs_winning_ineq
#print axioms WalrasianAllOrNothing.losing_vs_winning_ineq

#check @WalrasianAllOrNothing.maxGridIndex_spec
#print axioms WalrasianAllOrNothing.maxGridIndex_spec

#check @WalrasianAllOrNothing.mem_botList_iff
#print axioms WalrasianAllOrNothing.mem_botList_iff

#check @WalrasianAllOrNothing.mem_lowerLeftList_iff
#print axioms WalrasianAllOrNothing.mem_lowerLeftList_iff

#check @WalrasianAllOrNothing.mem_lowerRightList_iff
#print axioms WalrasianAllOrNothing.mem_lowerRightList_iff

#check @WalrasianAllOrNothing.minEFIndex_le
#print axioms WalrasianAllOrNothing.minEFIndex_le

#check @WalrasianAllOrNothing.minEFIndex_le_maxGridIndex
#print axioms WalrasianAllOrNothing.minEFIndex_le_maxGridIndex

#check @WalrasianAllOrNothing.minEFIndex_le_of_winner
#print axioms WalrasianAllOrNothing.minEFIndex_le_of_winner

#check @WalrasianAllOrNothing.minEFIndex_spec
#print axioms WalrasianAllOrNothing.minEFIndex_spec

#check @WalrasianAllOrNothing.move_bid_ne
#print axioms WalrasianAllOrNothing.move_bid_ne

#check @WalrasianAllOrNothing.nodup_step2List
#print axioms WalrasianAllOrNothing.nodup_step2List

#check @WalrasianAllOrNothing.nodup_step4List
#print axioms WalrasianAllOrNothing.nodup_step4List

#check @WalrasianAllOrNothing.one_add_sum_mul_suffix_prod
#print axioms WalrasianAllOrNothing.one_add_sum_mul_suffix_prod

#check @WalrasianAllOrNothing.orderSteps_spec
#print axioms WalrasianAllOrNothing.orderSteps_spec

#check @WalrasianAllOrNothing.pairTier_eq_iff
#print axioms WalrasianAllOrNothing.pairTier_eq_iff

#check @WalrasianAllOrNothing.pairTier_spec
#print axioms WalrasianAllOrNothing.pairTier_spec

#check @WalrasianAllOrNothing.pair_weights_sum
#print axioms WalrasianAllOrNothing.pair_weights_sum

#check @WalrasianAllOrNothing.path_length_le
#print axioms WalrasianAllOrNothing.path_length_le

#check @WalrasianAllOrNothing.prod_one_add_le_amgm
#print axioms WalrasianAllOrNothing.prod_one_add_le_amgm

#check @WalrasianAllOrNothing.rawDemand_antitone
#print axioms WalrasianAllOrNothing.rawDemand_antitone

#check @WalrasianAllOrNothing.rawDemand_eq_zero_of_lt
#print axioms WalrasianAllOrNothing.rawDemand_eq_zero_of_lt

#check @WalrasianAllOrNothing.rawDemand_mul_le
#print axioms WalrasianAllOrNothing.rawDemand_mul_le

#check @WalrasianAllOrNothing.rawDemand_nat_div
#print axioms WalrasianAllOrNothing.rawDemand_nat_div

#check @WalrasianAllOrNothing.runFlips_activateList
#print axioms WalrasianAllOrNothing.runFlips_activateList

#check @WalrasianAllOrNothing.runFlips_append
#print axioms WalrasianAllOrNothing.runFlips_append

#check @WalrasianAllOrNothing.runFlips_cons
#print axioms WalrasianAllOrNothing.runFlips_cons

#check @WalrasianAllOrNothing.runFlips_deactivateList
#print axioms WalrasianAllOrNothing.runFlips_deactivateList

#check @WalrasianAllOrNothing.runFlips_nil
#print axioms WalrasianAllOrNothing.runFlips_nil

#check @WalrasianAllOrNothing.scanTies_invariants
#print axioms WalrasianAllOrNothing.scanTies_invariants

#check @WalrasianAllOrNothing.setSideBelow_zero
#print axioms WalrasianAllOrNothing.setSideBelow_zero

#check @WalrasianAllOrNothing.sharpMarket_value_facts
#print axioms WalrasianAllOrNothing.sharpMarket_value_facts

#check @WalrasianAllOrNothing.sufProd_of_ge
#print axioms WalrasianAllOrNothing.sufProd_of_ge

#check @WalrasianAllOrNothing.sufProd_pos
#print axioms WalrasianAllOrNothing.sufProd_pos

#check @WalrasianAllOrNothing.sufProd_self
#print axioms WalrasianAllOrNothing.sufProd_self

#check @WalrasianAllOrNothing.sufProd_succ_right
#print axioms WalrasianAllOrNothing.sufProd_succ_right

#check @WalrasianAllOrNothing.sum_valueMult_eq_n
#print axioms WalrasianAllOrNothing.sum_valueMult_eq_n

#check @WalrasianAllOrNothing.sum_weights_activate_nodup
#print axioms WalrasianAllOrNothing.sum_weights_activate_nodup

#check @WalrasianAllOrNothing.sum_weights_botList
#print axioms WalrasianAllOrNothing.sum_weights_botList

#check @WalrasianAllOrNothing.sum_weights_lowerLeftList
#print axioms WalrasianAllOrNothing.sum_weights_lowerLeftList

#check @WalrasianAllOrNothing.sum_weights_lowerRightList
#print axioms WalrasianAllOrNothing.sum_weights_lowerRightList

#check @WalrasianAllOrNothing.sum_weights_nodup
#print axioms WalrasianAllOrNothing.sum_weights_nodup

#check @WalrasianAllOrNothing.sum_weights_step2List
#print axioms WalrasianAllOrNothing.sum_weights_step2List

#check @WalrasianAllOrNothing.sum_weights_step4List
#print axioms WalrasianAllOrNothing.sum_weights_step4List

#check @WalrasianAllOrNothing.tieRequest_eq_demand_of_le_supply
#print axioms WalrasianAllOrNothing.tieRequest_eq_demand_of_le_supply

#check @WalrasianAllOrNothing.tierS_ge_b
#print axioms WalrasianAllOrNothing.tierS_ge_b

#check @WalrasianAllOrNothing.tierS_succ
#print axioms WalrasianAllOrNothing.tierS_succ

#check @WalrasianAllOrNothing.tierS_zero
#print axioms WalrasianAllOrNothing.tierS_zero

#check @WalrasianAllOrNothing.tierValNat_strictMono
#print axioms WalrasianAllOrNothing.tierValNat_strictMono

#check @WalrasianAllOrNothing.tierW_pos
#print axioms WalrasianAllOrNothing.tierW_pos

#check @WalrasianAllOrNothing.tierW_strictMono
#print axioms WalrasianAllOrNothing.tierW_strictMono

#check @WalrasianAllOrNothing.tierW_succ
#print axioms WalrasianAllOrNothing.tierW_succ

#check @WalrasianAllOrNothing.tierW_zero
#print axioms WalrasianAllOrNothing.tierW_zero

#check @WalrasianAllOrNothing.totalPairs_eq_sum
#print axioms WalrasianAllOrNothing.totalPairs_eq_sum

#check @WalrasianAllOrNothing.totalProd_eq_one_add_sum
#print axioms WalrasianAllOrNothing.totalProd_eq_one_add_sum

#check @WalrasianAllOrNothing.two_le_activeWeight
#print axioms WalrasianAllOrNothing.two_le_activeWeight

#check @WalrasianAllOrNothing.two_le_totalProd
#print axioms WalrasianAllOrNothing.two_le_totalProd

#check @WalrasianAllOrNothing.upCrossing_step_is_entry
#print axioms WalrasianAllOrNothing.upCrossing_step_is_entry

#check @WalrasianAllOrNothing.upCrossings_le_sum_buyers
#print axioms WalrasianAllOrNothing.upCrossings_le_sum_buyers

#check @WalrasianAllOrNothing.validFlips_activateList
#print axioms WalrasianAllOrNothing.validFlips_activateList

#check @WalrasianAllOrNothing.validFlips_append
#print axioms WalrasianAllOrNothing.validFlips_append

#check @WalrasianAllOrNothing.validFlips_deactivateList
#print axioms WalrasianAllOrNothing.validFlips_deactivateList

#check @WalrasianAllOrNothing.validFlips_end_perm
#print axioms WalrasianAllOrNothing.validFlips_end_perm

#check @WalrasianAllOrNothing.validFlips_scale_invariance
#print axioms WalrasianAllOrNothing.validFlips_scale_invariance

#check @WalrasianAllOrNothing.validFlips_to_improvePath
#print axioms WalrasianAllOrNothing.validFlips_to_improvePath

#check @WalrasianAllOrNothing.weightMarket_activate_step
#print axioms WalrasianAllOrNothing.weightMarket_activate_step

#check @WalrasianAllOrNothing.weightMarket_deactivate_step
#print axioms WalrasianAllOrNothing.weightMarket_deactivate_step

#check @WalrasianAllOrNothing.weightMarket_isUnitTickInt
#print axioms WalrasianAllOrNothing.weightMarket_isUnitTickInt

#check @WalrasianAllOrNothing.weightMarket_outcome
#print axioms WalrasianAllOrNothing.weightMarket_outcome

#check @WalrasianAllOrNothing.weightMarket_valid
#print axioms WalrasianAllOrNothing.weightMarket_valid

#check @WalrasianAllOrNothing.weight_lt_activeWeight_of_two_active
#print axioms WalrasianAllOrNothing.weight_lt_activeWeight_of_two_active

#check @WalrasianAllOrNothing.winning_bids_same_outcome
#print axioms WalrasianAllOrNothing.winning_bids_same_outcome
