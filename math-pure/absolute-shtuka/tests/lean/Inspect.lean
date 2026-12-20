import AbsoluteShtuka

/-! Elaboration record for the article, including implicit arguments and universes. -/
set_option pp.universes true
set_option pp.funBinderTypes true

#print propext
#print Classical.choice
#print Quot.sound
#print ArithmeticProofFramework.AlgebraicClosureZMod
#print ArithmeticProofFramework.ArithmeticGaussianGeometry
#print AbsoluteShtuka.Laws.Data
#print AbsoluteShtuka.Laws.forget
#print AbsoluteShtuka.Laws.Arithmetic
#print AbsoluteShtuka.Laws.Dimension
#print AbsoluteShtuka.Laws.On
#print AbsoluteShtuka.Laws.Gaussian
#print AbsoluteShtuka.Laws.Scaled
#print AbsoluteShtuka.Laws.Place
#print AbsoluteShtuka.Laws.Special
#print AbsoluteShtuka.Laws.Transport
#print AbsoluteShtuka.Laws.entropyCost
#print AbsoluteShtuka.Laws.globalCost
#print AbsoluteShtuka.Laws.ProductLaw
#print AbsoluteShtuka.Ranks.FixedRanks
#print AbsoluteShtuka.ImageRanks
#print AbsoluteShtuka.Existence
#print AbsoluteShtuka.Readings
#print AbsoluteShtuka.UniformMass
#print AbsoluteShtuka.HalfStep
#print AbsoluteShtuka.FieldControl.rank
#check @AbsoluteShtuka.Construction.coordinates
#check @AbsoluteShtuka.Construction.seed
#check @AbsoluteShtuka.Construction.assemble
#check @AbsoluteShtuka.Construction.prime_frobenius
#check @AbsoluteShtuka.Construction.raw_frobenius
#check @AbsoluteShtuka.Construction.omega
#check @AbsoluteShtuka.Construction.frobenius
#check @AbsoluteShtuka.Laws.check_laws
#check @AbsoluteShtuka.exists_arithmetic_shtuka
#check @AbsoluteShtuka.uniform_mass
#check @AbsoluteShtuka.half_step
#check @AbsoluteShtuka.simultaneous
#check @AbsoluteShtuka.FieldControl.four_element_control
#check @AbsoluteShtuka.FieldControl.fixed_line
#check @AbsoluteShtuka.path_variance
#check @AbsoluteShtuka.finite_indices
#check @AbsoluteShtuka.Transport.empty_column
#check @AbsoluteShtuka.Transport.full_row
#check @AbsoluteShtuka.Transport.no_columns
#check @AbsoluteShtuka.Transport.zero_entropy

#print axioms AbsoluteShtuka.exists_arithmetic_shtuka
#print axioms AbsoluteShtuka.uniform_mass
#print axioms AbsoluteShtuka.half_step
#print axioms AbsoluteShtuka.simultaneous
#print axioms AbsoluteShtuka.FieldControl.four_element_control
#print axioms AbsoluteShtuka.FieldControl.fixed_line
#print axioms AbsoluteShtuka.path_variance
#print axioms AbsoluteShtuka.finite_indices
#print axioms AbsoluteShtuka.Transport.empty_column
#print axioms AbsoluteShtuka.Transport.full_row
#print axioms AbsoluteShtuka.Transport.no_columns
#print axioms AbsoluteShtuka.Transport.zero_entropy

#print AbsoluteShtuka.Correspondence.ImageTest
#print AbsoluteShtuka.Correspondence.Values
#check @AbsoluteShtuka.Correspondence.restore_identity
#print axioms AbsoluteShtuka.Correspondence.restore_identity
#check @AbsoluteShtuka.Correspondence.recover
#print axioms AbsoluteShtuka.Correspondence.recover
#check @AbsoluteShtuka.Correspondence.correspondence
#print axioms AbsoluteShtuka.Correspondence.correspondence
#check @AbsoluteShtuka.Correspondence.marked_correspondence
#print axioms AbsoluteShtuka.Correspondence.marked_correspondence
#check @AbsoluteShtuka.Correspondence.readable_existence
#print axioms AbsoluteShtuka.Correspondence.readable_existence
#check @AbsoluteShtuka.Correspondence.uniform_values
#print axioms AbsoluteShtuka.Correspondence.uniform_values
#check @AbsoluteShtuka.Correspondence.half_values
#print axioms AbsoluteShtuka.Correspondence.half_values

#print AbsoluteShtuka.Allowance.chain
#print AbsoluteShtuka.Allowance.column
#print AbsoluteShtuka.Allowance.weights
#check @AbsoluteShtuka.Allowance.eligible_chain
#print axioms AbsoluteShtuka.Allowance.eligible_chain
#check @AbsoluteShtuka.Allowance.cost
#print axioms AbsoluteShtuka.Allowance.cost
#check @AbsoluteShtuka.Allowance.local_zero
#print axioms AbsoluteShtuka.Allowance.local_zero
#check @AbsoluteShtuka.Allowance.global_zero
#print axioms AbsoluteShtuka.Allowance.global_zero

#print AbsoluteShtuka.ImageGap.matrix
#check @AbsoluteShtuka.ImageGap.over_rationals
#print axioms AbsoluteShtuka.ImageGap.over_rationals
#check @AbsoluteShtuka.ImageGap.over_residue
#print axioms AbsoluteShtuka.ImageGap.over_residue
#check @AbsoluteShtuka.ImageGap.full_gap
#print axioms AbsoluteShtuka.ImageGap.full_gap
#check @AbsoluteShtuka.ImageGap.half_gap
#print axioms AbsoluteShtuka.ImageGap.half_gap
#check @AbsoluteShtuka.ImageGap.sharp
#print axioms AbsoluteShtuka.ImageGap.sharp

#check AbsoluteShtuka.Allowance.cost
#check AbsoluteShtuka.Allowance.eligible_chain
#check AbsoluteShtuka.Allowance.global_zero
#check AbsoluteShtuka.Allowance.local_zero
#check AbsoluteShtuka.Allowance.unit_column
#print axioms AbsoluteShtuka.Allowance.unit_column
#check AbsoluteShtuka.Construction.assemble
#check AbsoluteShtuka.Construction.base
#check AbsoluteShtuka.Construction.change
#check AbsoluteShtuka.Construction.chart
#check AbsoluteShtuka.Construction.coordinates
#check AbsoluteShtuka.Construction.expand
#check AbsoluteShtuka.Construction.extend
#check AbsoluteShtuka.Construction.frobenius
#print axioms AbsoluteShtuka.Construction.frobenius
#check AbsoluteShtuka.Construction.gaussian
#check AbsoluteShtuka.Construction.generated
#print axioms AbsoluteShtuka.Construction.generated
#check AbsoluteShtuka.Construction.geometric
#check AbsoluteShtuka.Construction.initial
#check AbsoluteShtuka.Construction.liftLimit
#check AbsoluteShtuka.Construction.normalLimit
#check AbsoluteShtuka.Construction.normalize
#check AbsoluteShtuka.Construction.omega
#check AbsoluteShtuka.Construction.place
#check AbsoluteShtuka.Construction.primeModel
#check AbsoluteShtuka.Construction.prime_frobenius
#print axioms AbsoluteShtuka.Construction.prime_frobenius
#check AbsoluteShtuka.Construction.rank_extension
#print axioms AbsoluteShtuka.Construction.rank_extension
#check AbsoluteShtuka.Construction.raw
#check AbsoluteShtuka.Construction.raw_frobenius
#print axioms AbsoluteShtuka.Construction.raw_frobenius
#check AbsoluteShtuka.Construction.seed
#check AbsoluteShtuka.Correspondence.correspondence
#check AbsoluteShtuka.Correspondence.field
#check AbsoluteShtuka.Correspondence.half_values
#check AbsoluteShtuka.Correspondence.marked_correspondence
#check AbsoluteShtuka.Correspondence.pack
#check AbsoluteShtuka.Correspondence.place
#check AbsoluteShtuka.Correspondence.readable_existence
#check AbsoluteShtuka.Correspondence.recover
#check AbsoluteShtuka.Correspondence.restore_identity
#check AbsoluteShtuka.Correspondence.uniform_values
#check AbsoluteShtuka.FieldControl.exists_slope
#print axioms AbsoluteShtuka.FieldControl.exists_slope
#check AbsoluteShtuka.FieldControl.fixed_line
#check AbsoluteShtuka.FieldControl.four_element_control
#check AbsoluteShtuka.FieldControl.moving_line
#print axioms AbsoluteShtuka.FieldControl.moving_line
#check AbsoluteShtuka.FieldControl.rank_formula
#print axioms AbsoluteShtuka.FieldControl.rank_formula
#check AbsoluteShtuka.FieldControl.test
#check AbsoluteShtuka.ImageGap.full_gap
#check AbsoluteShtuka.ImageGap.half_gap
#check AbsoluteShtuka.ImageGap.over_rationals
#check AbsoluteShtuka.ImageGap.over_residue
#check AbsoluteShtuka.ImageGap.sharp
#check AbsoluteShtuka.Laws.Admissible
#check AbsoluteShtuka.Laws.FieldData
#check AbsoluteShtuka.Laws.Independent
#check AbsoluteShtuka.Laws.RationalDensity
#check AbsoluteShtuka.Laws.check_laws
#print axioms AbsoluteShtuka.Laws.check_laws
#check AbsoluteShtuka.Laws.covariance
#check AbsoluteShtuka.Laws.dataOf
#check AbsoluteShtuka.Laws.dimension
#print axioms AbsoluteShtuka.Laws.dimension
#check AbsoluteShtuka.Laws.eligible
#print axioms AbsoluteShtuka.Laws.eligible
#check AbsoluteShtuka.Laws.factor
#print axioms AbsoluteShtuka.Laws.factor
#check AbsoluteShtuka.Laws.gaussianTail
#check AbsoluteShtuka.Laws.gaussian_verified
#print axioms AbsoluteShtuka.Laws.gaussian_verified
#check AbsoluteShtuka.Laws.on_iff
#print axioms AbsoluteShtuka.Laws.on_iff
#check AbsoluteShtuka.Laws.product_verified
#print axioms AbsoluteShtuka.Laws.product_verified
#check AbsoluteShtuka.Laws.quantile
#check AbsoluteShtuka.Laws.remove_identity
#print axioms AbsoluteShtuka.Laws.remove_identity
#check AbsoluteShtuka.Laws.scaled
#print axioms AbsoluteShtuka.Laws.scaled
#check AbsoluteShtuka.Ranks.Hull.minimal
#check AbsoluteShtuka.Ranks.Hull.minimal_frob
#print axioms AbsoluteShtuka.Ranks.Hull.minimal_frob
#check AbsoluteShtuka.Ranks.Hull.profile
#print axioms AbsoluteShtuka.Ranks.Hull.profile
#check AbsoluteShtuka.Transport.empty_column
#check AbsoluteShtuka.Transport.full_row
#check AbsoluteShtuka.Transport.no_columns
#check AbsoluteShtuka.Transport.zero_entropy
#check AbsoluteShtuka.all_sizes
#print axioms AbsoluteShtuka.all_sizes
#check AbsoluteShtuka.arithmetic
#print axioms AbsoluteShtuka.arithmetic
#check AbsoluteShtuka.calibrate
#print axioms AbsoluteShtuka.calibrate
#check AbsoluteShtuka.continuous_cdf
#print axioms AbsoluteShtuka.continuous_cdf
#check AbsoluteShtuka.coordinate
#check AbsoluteShtuka.existence
#print axioms AbsoluteShtuka.existence
#check AbsoluteShtuka.exists_arithmetic_shtuka
#check AbsoluteShtuka.finite_indices
#check AbsoluteShtuka.fixed_ranks_iff
#print axioms AbsoluteShtuka.fixed_ranks_iff
#check AbsoluteShtuka.half
#print axioms AbsoluteShtuka.half
#check AbsoluteShtuka.half_step
#check AbsoluteShtuka.image_ranks
#print axioms AbsoluteShtuka.image_ranks
#check AbsoluteShtuka.infinite_half
#print axioms AbsoluteShtuka.infinite_half
#check AbsoluteShtuka.infinite_step
#print axioms AbsoluteShtuka.infinite_step
#check AbsoluteShtuka.path
#check AbsoluteShtuka.path_variance
#check AbsoluteShtuka.positive
#print axioms AbsoluteShtuka.positive
#check AbsoluteShtuka.same_half
#print axioms AbsoluteShtuka.same_half
#check AbsoluteShtuka.simultaneous
#check AbsoluteShtuka.step
#check AbsoluteShtuka.uniform_mass
#check AbsoluteShtuka.valid
#print axioms AbsoluteShtuka.valid
#check AbsoluteShtuka.witness
#check Arithmetic.AllDegreesForm.app_card
#print axioms Arithmetic.AllDegreesForm.app_card
#check ArithmeticProofFramework.BlockCopies.norm_eq_of_fn
#print axioms ArithmeticProofFramework.BlockCopies.norm_eq_of_fn
#check ArithmeticProofFramework.ClosedSubUZeroData.exists_integral_model
#print axioms ArithmeticProofFramework.ClosedSubUZeroData.exists_integral_model
#check ArithmeticProofFramework.ClosedSubUZeroData.mvPolynomialEqLam
#check ArithmeticProofFramework.ClosedSubUZeroData.range_gt_antitone_scaling
#print axioms ArithmeticProofFramework.ClosedSubUZeroData.range_gt_antitone_scaling
#check ArithmeticProofFramework.ClosedSubUZeroData.subSubUZero
#check ArithmeticProofFramework.ClosedSubmoduleSystem.DepSubalgebraEndDegreeDepData.rel_identity_dep_subalgebra_end_degree_dep_data
#print axioms ArithmeticProofFramework.ClosedSubmoduleSystem.DepSubalgebraEndDegreeDepData.rel_identity_dep_subalgebra_end_degree_dep_data
#check ArithmeticProofFramework.ClosedSubmoduleSystem.IsPure.rel_eq_enn_real
#print axioms ArithmeticProofFramework.ClosedSubmoduleSystem.IsPure.rel_eq_enn_real
#check ArithmeticProofFramework.CongrDistLimUnderTheory.hx_law
#print axioms ArithmeticProofFramework.CongrDistLimUnderTheory.hx_law
#check ArithmeticProofFramework.CongrDistLimUnderTheory.lim_prime_gt
#print axioms ArithmeticProofFramework.CongrDistLimUnderTheory.lim_prime_gt
#check ArithmeticProofFramework.CongrDistLimUnderTheory.step_pull
#print axioms ArithmeticProofFramework.CongrDistLimUnderTheory.step_pull
#check ArithmeticProofFramework.DyadicCycleBound.dyadic_cycle_lower_bound
#print axioms ArithmeticProofFramework.DyadicCycleBound.dyadic_cycle_lower_bound
#check ArithmeticProofFramework.DyadicCycleLowerBound.nonempty_liouville_flat_certificate
#print axioms ArithmeticProofFramework.DyadicCycleLowerBound.nonempty_liouville_flat_certificate
#check ArithmeticProofFramework.FiniteMassSubmoduleSystem.BaseChange
#check ArithmeticProofFramework.FiniteMassSubmoduleSystem.BaseChange.app_identity_base_change
#print axioms ArithmeticProofFramework.FiniteMassSubmoduleSystem.BaseChange.app_identity_base_change
#check ArithmeticProofFramework.FiniteMassSubmoduleSystem.Indep.rank_inf_pow
#print axioms ArithmeticProofFramework.FiniteMassSubmoduleSystem.Indep.rank_inf_pow
#check ArithmeticProofFramework.FiniteMassSubmoduleSystem.exists_base_change
#print axioms ArithmeticProofFramework.FiniteMassSubmoduleSystem.exists_base_change
#check ArithmeticProofFramework.FlatRealization.FlatMassMoveMoveData
#check ArithmeticProofFramework.FlatRealization.exists_prime_functionals_of_flat_realization
#print axioms ArithmeticProofFramework.FlatRealization.exists_prime_functionals_of_flat_realization
#check ArithmeticProofFramework.FlatRealization.move_hcols_matrix
#print axioms ArithmeticProofFramework.FlatRealization.move_hcols_matrix
#check ArithmeticProofFramework.GaussianFunctionalAxioms.exists_integral_model
#print axioms ArithmeticProofFramework.GaussianFunctionalAxioms.exists_integral_model
#check ArithmeticProofFramework.GaussianGeometry.SubSubgroupEquivTopPairData
#check ArithmeticProofFramework.GaussianSeedModel.IsAdmissibleSubringCondition.inl_mem_inr
#print axioms ArithmeticProofFramework.GaussianSeedModel.IsAdmissibleSubringCondition.inl_mem_inr
#check ArithmeticProofFramework.GaussianSeedModel.IsAdmissibleSubringCondition.lift
#print axioms ArithmeticProofFramework.GaussianSeedModel.IsAdmissibleSubringCondition.lift
#check ArithmeticProofFramework.GaussianSeedModel.cauchy_seq_gt_pull
#print axioms ArithmeticProofFramework.GaussianSeedModel.cauchy_seq_gt_pull
#check ArithmeticProofFramework.GeometryPlace.placeOfRealization
#check ArithmeticProofFramework.LatticeSystem.GeneralPositionImpl
#check ArithmeticProofFramework.LiouvilleFlatCertificate
#check ArithmeticProofFramework.MatrixOfFnCondition
#check ArithmeticProofFramework.MixedAlphabetIndex.approx
#check ArithmeticProofFramework.PosMoveAddData
#check ArithmeticProofFramework.PowerInvariantGaussianModel.LocalImpl.nonempty_residue_data_zmod
#print axioms ArithmeticProofFramework.PowerInvariantGaussianModel.LocalImpl.nonempty_residue_data_zmod
#check ArithmeticProofFramework.PowerInvariantGaussianModel.massRep
#check ArithmeticProofFramework.PowerInvariantGaussianModel.matrix_le_enn_real
#print axioms ArithmeticProofFramework.PowerInvariantGaussianModel.matrix_le_enn_real
#check ArithmeticProofFramework.PowerInvariantGaussianModel.power_series_eq_mv_polynomial
#print axioms ArithmeticProofFramework.PowerInvariantGaussianModel.power_series_eq_mv_polynomial
#check ArithmeticProofFramework.RepresentedGaussianModel.IsAdmissibleTendstoCondition.inl_mem_inr
#print axioms ArithmeticProofFramework.RepresentedGaussianModel.IsAdmissibleTendstoCondition.inl_mem_inr
#check ArithmeticProofFramework.RepresentsColumnFunctional.app_identity_finite_mass_systems
#print axioms ArithmeticProofFramework.RepresentsColumnFunctional.app_identity_finite_mass_systems
#check ArithmeticProofFramework.RepresentsColumnFunctional.sub_eq_app
#print axioms ArithmeticProofFramework.RepresentsColumnFunctional.sub_eq_app
#check ArithmeticProofFramework.RepresentsColumnFunctional.submodule_system_sub_sub_eq_app
#print axioms ArithmeticProofFramework.RepresentsColumnFunctional.submodule_system_sub_sub_eq_app
#check ArithmeticProofFramework.SupCommLeSupOfLeLeftTheory.e_nn_real_bound_matrix
#print axioms ArithmeticProofFramework.SupCommLeSupOfLeLeftTheory.e_nn_real_bound_matrix
#check ArithmeticProofFramework.SupCommLeSupOfLeLeftTheory.e_nn_real_bound_step_rank_integrals
#print axioms ArithmeticProofFramework.SupCommLeSupOfLeLeftTheory.e_nn_real_bound_step_rank_integrals
#check ArithmeticProofFramework.SupCommLeSupOfLeLeftTheory.tendsto_gt_hpure_pure
#print axioms ArithmeticProofFramework.SupCommLeSupOfLeLeftTheory.tendsto_gt_hpure_pure
#check ArithmeticProofFramework.exists_ultrafilter_filter
#print axioms ArithmeticProofFramework.exists_ultrafilter_filter
#check ArithmeticProofFramework.intMatrixCast
#check ArithmeticProofFramework.law_linear_combination_eq
#print axioms ArithmeticProofFramework.law_linear_combination_eq

-- Supplementary checks for the worked examples and inputs.
#check ArithmeticProofFramework.ClosedSubUZeroData.antitone_in_proof_step_rank_integrals
#print axioms ArithmeticProofFramework.ClosedSubUZeroData.antitone_in_proof_step_rank_integrals
#check ArithmeticProofFramework.ClosedSubUZeroData.subGrpOver
#check ArithmeticProofFramework.ClosedSubmoduleSystem.range_gt_rel
#print axioms ArithmeticProofFramework.ClosedSubmoduleSystem.range_gt_rel
#check ArithmeticProofFramework.GaussianSeedModel.IsAdmissibleSubringCondition.add
#print axioms ArithmeticProofFramework.GaussianSeedModel.IsAdmissibleSubringCondition.add
#check ArithmeticProofFramework.GaussianSeedModel.IsAdmissibleSubringCondition.distance_of_lift
#print axioms ArithmeticProofFramework.GaussianSeedModel.IsAdmissibleSubringCondition.distance_of_lift
#check ArithmeticProofFramework.GaussianSeedModel.exists_at_top_tendsto
#print axioms ArithmeticProofFramework.GaussianSeedModel.exists_at_top_tendsto
#check ArithmeticProofFramework.PlusAevalIffScaleMoveAddData
#check ArithmeticProofFramework.RepresentedGaussianModel.IsAdmissibleTendstoCondition.add
#print axioms ArithmeticProofFramework.RepresentedGaussianModel.IsAdmissibleTendstoCondition.add
#check ArithmeticProofFramework.RepresentedGaussianModel.IsAdmissibleTendstoCondition.distance_of_lift
#print axioms ArithmeticProofFramework.RepresentedGaussianModel.IsAdmissibleTendstoCondition.distance_of_lift
#check ArithmeticProofFramework.RepresentedGaussianModel.IsAdmissibleTendstoCondition.lift
#print axioms ArithmeticProofFramework.RepresentedGaussianModel.IsAdmissibleTendstoCondition.lift
#check ArithmeticProofFramework.RepresentedGaussianModel.IsAdmissibleTendstoCondition.sub_eq_submodule_system
#print axioms ArithmeticProofFramework.RepresentedGaussianModel.IsAdmissibleTendstoCondition.sub_eq_submodule_system
#check ArithmeticProofFramework.RepresentedGaussianModel.IsAdmissibleTendstoCondition.uniform_mordell_count_sharp_iff_root
#print axioms ArithmeticProofFramework.RepresentedGaussianModel.IsAdmissibleTendstoCondition.uniform_mordell_count_sharp_iff_root
#check ArithmeticProofFramework.RepresentedGaussianModel.exists_matrix_model
#print axioms ArithmeticProofFramework.RepresentedGaussianModel.exists_matrix_model
#check ArithmeticProofFramework.aeval_iff_imp_map
#print axioms ArithmeticProofFramework.aeval_iff_imp_map

-- Foundational dependencies of the indexed data and predicates.
#print axioms AbsoluteShtuka.Construction.assemble
#print axioms AbsoluteShtuka.Construction.base
#print axioms AbsoluteShtuka.Construction.change
#print axioms AbsoluteShtuka.Construction.chart
#print axioms AbsoluteShtuka.Construction.coordinates
#print axioms AbsoluteShtuka.Construction.expand
#print axioms AbsoluteShtuka.Construction.extend
#print axioms AbsoluteShtuka.Construction.gaussian
#print axioms AbsoluteShtuka.Construction.geometric
#print axioms AbsoluteShtuka.Construction.initial
#print axioms AbsoluteShtuka.Construction.liftLimit
#print axioms AbsoluteShtuka.Construction.normalLimit
#print axioms AbsoluteShtuka.Construction.normalize
#print axioms AbsoluteShtuka.Construction.omega
#print axioms AbsoluteShtuka.Construction.place
#print axioms AbsoluteShtuka.Construction.primeModel
#print axioms AbsoluteShtuka.Construction.raw
#print axioms AbsoluteShtuka.Construction.seed
#print axioms AbsoluteShtuka.Correspondence.ImageTest
#print axioms AbsoluteShtuka.Correspondence.Values
#print axioms AbsoluteShtuka.Correspondence.field
#print axioms AbsoluteShtuka.Correspondence.pack
#print axioms AbsoluteShtuka.Correspondence.place
#print axioms AbsoluteShtuka.Existence
#print axioms AbsoluteShtuka.FieldControl.rank
#print axioms AbsoluteShtuka.FieldControl.test
#print axioms AbsoluteShtuka.HalfStep
#print axioms AbsoluteShtuka.ImageGap.matrix
#print axioms AbsoluteShtuka.ImageRanks
#print axioms AbsoluteShtuka.Laws.Admissible
#print axioms AbsoluteShtuka.Laws.Arithmetic
#print axioms AbsoluteShtuka.Laws.Data
#print axioms AbsoluteShtuka.Laws.Dimension
#print axioms AbsoluteShtuka.Laws.FieldData
#print axioms AbsoluteShtuka.Laws.Gaussian
#print axioms AbsoluteShtuka.Laws.Independent
#print axioms AbsoluteShtuka.Laws.On
#print axioms AbsoluteShtuka.Laws.Place
#print axioms AbsoluteShtuka.Laws.ProductLaw
#print axioms AbsoluteShtuka.Laws.RationalDensity
#print axioms AbsoluteShtuka.Laws.Scaled
#print axioms AbsoluteShtuka.Laws.Special
#print axioms AbsoluteShtuka.Laws.Transport
#print axioms AbsoluteShtuka.Laws.covariance
#print axioms AbsoluteShtuka.Laws.dataOf
#print axioms AbsoluteShtuka.Laws.entropyCost
#print axioms AbsoluteShtuka.Laws.forget
#print axioms AbsoluteShtuka.Laws.gaussianTail
#print axioms AbsoluteShtuka.Laws.globalCost
#print axioms AbsoluteShtuka.Laws.quantile
#print axioms AbsoluteShtuka.Ranks.FixedRanks
#print axioms AbsoluteShtuka.Ranks.Hull.minimal
#print axioms AbsoluteShtuka.Readings
#print axioms AbsoluteShtuka.UniformMass
#print axioms AbsoluteShtuka.coordinate
#print axioms AbsoluteShtuka.path
#print axioms AbsoluteShtuka.step
#print axioms AbsoluteShtuka.witness
#print axioms ArithmeticProofFramework.ClosedSubUZeroData.mvPolynomialEqLam
#print axioms ArithmeticProofFramework.ClosedSubUZeroData.subGrpOver
#print axioms ArithmeticProofFramework.ClosedSubUZeroData.subSubUZero
#print axioms ArithmeticProofFramework.FiniteMassSubmoduleSystem.BaseChange
#print axioms ArithmeticProofFramework.FlatRealization.FlatMassMoveMoveData
#print axioms ArithmeticProofFramework.GaussianGeometry.SubSubgroupEquivTopPairData
#print axioms ArithmeticProofFramework.GeometryPlace.placeOfRealization
#print axioms ArithmeticProofFramework.LatticeSystem.GeneralPositionImpl
#print axioms ArithmeticProofFramework.LiouvilleFlatCertificate
#print axioms ArithmeticProofFramework.MatrixOfFnCondition
#print axioms ArithmeticProofFramework.MixedAlphabetIndex.approx
#print axioms ArithmeticProofFramework.PlusAevalIffScaleMoveAddData
#print axioms ArithmeticProofFramework.PosMoveAddData
#print axioms ArithmeticProofFramework.PowerInvariantGaussianModel.massRep
#print axioms ArithmeticProofFramework.intMatrixCast
#check AbsoluteShtuka.Correspondence.table_equivalence
#print axioms AbsoluteShtuka.Correspondence.table_equivalence

-- Density argument of Proposition D.1
#check ArithmeticProofFramework.IntegrableSqMeasureTheory.inl_bound_eq_integral
#print axioms ArithmeticProofFramework.IntegrableSqMeasureTheory.inl_bound_eq_integral
#check ArithmeticProofFramework.IntegrableSqMeasureTheory.tendsto_gt_at_top_norm_le_pow
#print axioms ArithmeticProofFramework.IntegrableSqMeasureTheory.tendsto_gt_at_top_norm_le_pow
#check ArithmeticProofFramework.L2Filtration.dense_range_in_proof
#print axioms ArithmeticProofFramework.L2Filtration.dense_range_in_proof
