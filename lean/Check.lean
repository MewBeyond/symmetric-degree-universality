import Conventions

/-! Definitions, public statements and their complete dependency reports. -/

#print Degree.dim
#print Degree.charE
#print Degree.cis
#print Degree.Curve
#print Degree.Curve.Good
#print Degree.Curve.Ord
#print Degree.Curve.SS
#print Degree.Curve.disc
#print Degree.dy
#print Degree.logCost
#print Degree.carrier
#print Degree.tri
#print Degree.block
#print Degree.goodBlock
#print Degree.ordBlock
#print Degree.CM.Form
#print Degree.CM.reduced
#print Degree.CM.Points
#print Degree.CM.stock
#print Degree.Fejer.packet
#print Degree.Fejer.energy
#print Degree.lucas
#print Degree.side
#print Degree.W
#print Degree.Places.Integers
#print Degree.splitAt
#print Degree.leftEdge
#print Degree.WindowRate
#print Degree.fieldW
#print Degree.CM.mass
#print Degree.cutoff
#print Degree.weight
#print Degree.Angles.Tests
#print Degree.half
#print Degree.atom
#print Degree.Angles.testSum
#print Degree.costSeq
#print Degree.eTerm
#print Degree.anchorMass
#print Degree.Normal
#print Degree.Panel
#print Degree.Panel.body
#print Degree.Panel.instCompact
#print Degree.Panel.safe
#print Degree.Panel.door
#print Degree.Panel.closedDoor
#print Degree.Completion
#print Degree.P3
#print Degree.shift
#print Degree.Completion.arch
#print Degree.Completion.ld
#print Degree.Completion.euler
#print Degree.Ramification
#print Degree.ClassicalData
#print Degree.Angles.envelope
#print Degree.Angles.freq
#print Degree.Angles.signs
#print Degree.Angles.dominant
#print Degree.Pair
#print Degree.weakCost
#print Degree.strongCost
#print Degree.Panel.zone
#print Degree.height
#print Degree.CM.nearEdge
#print Degree.Angles.coeff
#print Degree.Angles.sample
#print Degree.higher
#print Degree.discard
#print Degree.logCell
#print Degree.tailChar
#print Degree.fullCell
#print Degree.driftCell
#print Degree.oddCell
#print Degree.ordCell
#print Degree.drift
#print Degree.line
#print Degree.window
#print Degree.HasSpike
#print Degree.Inverts
#print Degree.MellinInput
#print Degree.smooth
#print Degree.Scalar.L
#print Degree.Scalar.bump
#print Degree.Scalar.safeLog
#print Degree.Scalar.profile
#print Degree.first
#print Degree.Scalar.base
#print Degree.Scalar.factor
#print Degree.Scalar.loc
#print Degree.SmoothPrime
#print Degree.Scalar.Param
#print Degree.Scalar.test
#print Degree.massSS
#print Degree.ThinSS
#print Degree.Scalar.box
#print Degree.Scalar.osc
#print Degree.MassInv
#print Degree.Scalar.twoPi
#print Degree.ordinary
#print Degree.spikeSum
#print Degree.farCoeff
#print Degree.Scalar.transform
#print Degree.Scalar.pairKernel
#print Degree.spikeCost
#print Degree.bodyCost
#print Degree.off
#print Degree.offCost
#print Degree.Scalar.front
#print Degree.primary
#print Degree.angularTests
#print Degree.budget
#print Degree.errors
#print Degree.TraceInterval
#print Degree.primeWave
#print Degree.angular
#print Degree.zLog
#print Degree.Represents
#print Degree.deleted
#print Degree.raw
#print Degree.center
#print Degree.fixedPart
#print Degree.scaleBound
#print Degree.BlockRMS
#print Degree.ordWave
#print Degree.limitAt
#print Degree.localSeries
#print Degree.lagCos
#print Degree.pathWeight
#print Degree.Line
#print Degree.Line.eval
#print Degree.Line.index
#print Degree.Line.prev
#print Degree.path
#print Degree.lag
#print Degree.row
#print Degree.neighbor
#print Degree.costRatio
#print Degree.zetaReg
#print Degree.prefixSum
#print Degree.Panel.Reaches
#print Degree.pathMap
#print Degree.gridSize
#print Degree.root
#print Degree.mesh
#print Degree.step
#print Degree.Line.mark
#print Degree.Line.ceiling
#print Degree.Run
#print Degree.probeCost
#print Degree.Panel.stepSum
#print Degree.hits
#print Degree.Length
#print Degree.Frequent
#print Degree.leastRatio
#print Degree.Law
#print Degree.Law.fair
#print Degree.Law.sure
#print Degree.Law.blend
#print Degree.Law.avg
#print Degree.choices
#print Degree.slot
#print Degree.gain
#print Degree.expansion
#print Degree.Panel.Screen
#print Degree.Panel.view
#print Degree.rim
#print Degree.amplitudes
#print Degree.Law.weight
#print Degree.kernel
#print Degree.Panel.Dual
#print Degree.Panel.cauchy
#print Degree.Panel.numerator
#print Degree.Panel.sweep
#print Degree.Arena
#print Degree.Arena.Tag
#print Degree.Arena.Jets
#print Degree.Arena.Space
#print Degree.Arena.Obs
#print Degree.Arena.visible
#print Degree.Arena.region
#print Degree.Arena.jets
#print Degree.Arena.read
#print Degree.Arena.legal
#print Degree.Arena.shiftRead
#print Degree.Arena.front
#print Degree.Arena.back
#print Degree.Arena.frontNull
#print Degree.RealGerm
#print Degree.Arena.flip
#print Degree.Arena.reflect
#print Degree.Arena.Rims
#print Degree.Arena.basisWave
#print Degree.Arena.Rims.cost
#print Degree.lead
#print Degree.approach
#print Degree.Quiet
#print Degree.Arena.high
#print Degree.Arena.slotWeight
#print Degree.Arena.jetTest
#print Degree.abel
#print Degree.Arena.rowObs
#print Degree.Arena.signal
#print Degree.Arena.errorSum
#print Degree.Boundary.Pulse
#print Degree.Boundary.term
#print Degree.Boundary.Direction
#print Degree.Boundary.oscillate
#print Degree.Boundary.Direction.projection
#print Degree.Boundary.Direction.wave
#print Degree.Boundary.Direction.leading
#print Degree.Boundary.pairCost
#print Degree.Arena.Vectors
#print Degree.Arena.Test
#print Degree.Arena.aim
#print Degree.Arena.part
#print Degree.Arena.extend
#print Degree.Arena.polar
#print Degree.offset
#print Degree.phase
#print Degree.turn
#print Degree.response
#print Degree.phasor
#print Degree.Rotation.Board
#print Degree.Rotation.tone
#print Degree.Rotation.mode
#print Degree.Arena.beam
#print Degree.Arena.grid
#print Degree.Arena.pick
#print Degree.Arena.liftTest
#print Degree.Rotation.waves
#print Degree.Rotation.trig
#print Degree.band
#print Degree.Arena.admissible
#print Degree.spin
#print Degree.Rotation.free
#print Degree.Rotation.pathSum
#print Degree.Arena.Rims.fee
#print Degree.Rotation.count
#print Degree.Rotation.mBoard
#print Degree.Rotation.bBoard
#print Degree.Rotation.whole
#print Degree.Rotation.haar
#print Degree.Rotation.haar_prob
#print Degree.Rotation.haar_group
#print Degree.Rotation.mean
#print Degree.patch
#print Degree.Arena.Rims.small
#print Degree.Dials
#print Degree.Depends
#print Degree.Depends.restrictTo
#print Degree.visits
#print Degree.Arena.chosen
#print Degree.Arena.harmonic
#print Degree.scatter
#print Degree.uniformMesh
#print Degree.Arena.middle
#print Degree.Random.dialMeasurable
#print Degree.Random.dialBorel
#print Degree.Random.allDials
#print Degree.Random.law
#print Degree.Random.prob
#print Degree.Random.groupLaw
#print Degree.Arena.mainVector
#print Degree.Arena.farPart
#print Degree.Random.adjust
#print Degree.Random.lapse
#print Degree.Random.returns
#print Degree.score
#print Degree.Random.beyond
#print Degree.Arena.frame
#print Degree.Arena.randomBlock
#print Degree.Holds
#print Degree.Arena.regular
#print Degree.Arena.Head
#print Degree.tiles
#print Degree.Arena.remainder
#print Degree.Arena.centered
#print Degree.Arena.preview
#print Degree.Arena.pitch
#print Degree.Arena.chord
#print Degree.Arena.model
#print Degree.Arena.near
#print Degree.OnRuns
#print Degree.Arena.expense
#print Degree.origin
#print Degree.extended
#print Degree.frontIndex
#print Degree.backIndex
#print Degree.Arena.along
#print Degree.Arena.increments
#print Degree.Arena.penalty
#print Degree.ratio
#print Degree.Arena.correction
#print Degree.Prescription
#print Degree.reflectTimes
#print Degree.Prescription.extendedSlot
#print Degree.Prescription.vector
#print Degree.Arena.Sight
#print Degree.Arena.glass
#print Degree.Arena.gauge
#print Degree.Prescription.matchesAt
#print Degree.Prescription.success
#print Degree.Random.flick
#print Degree.Arena.Channel
#print Degree.Arena.Channel.factor
#print Degree.Arena.Channel.quarter
#print Degree.Arena.coordinate
#print Degree.Arena.differences
#print Degree.Arena.consecutive
#print Degree.Arena.listen
#print Degree.Arena.deviation
#print Degree.Random.gate
#print Degree.Arena.chance
#print Degree.WindowLimit
#print Degree.Prescription.shifted
#print Degree.Prescription.proportion
#print Degree.Prescription.ratioProportion
#print Degree.Profile
#print Degree.fraction
#print Degree.UniformLaw
#print Degree.Prescription.move
#print Degree.FullLaw

#check Degree.dim_ge
#check Degree.dim_pos
#check Degree.charE_zero
#check Degree.charE_succ
#check Degree.charE_bound
#check Degree.charE_sin
#check Degree.charE_inv
#check Degree.cis_zero
#check Degree.norm_cis
#check Degree.cis_ne
#check Degree.cis_re
#check Degree.cis_im
#check Degree.cis_add
#check Degree.cis_neg
#check Degree.cis_inv
#check Degree.cis_sub
#check Degree.cis_pow
#check Degree.cis_zpow
#check Degree.Curve.Good.large
#check Degree.Curve.Good.pp
#check Degree.Curve.Good.sine
#check Degree.Curve.Good.trace
#check Degree.Curve.Good.hasse
#check Degree.Curve.abs_trace
#check Degree.Curve.Good.lt
#check Degree.Curve.Good.disc_pos
#check Degree.Curve.Good.disc_re
#check Degree.Curve.Ord.unit
#check Degree.Curve.Good.inv_sin
#check Degree.Curve.SS.angle
#check Degree.lc_ge
#check Degree.lc_pos
#check Degree.dy_pos
#check Degree.dy_ne
#check Degree.dy_zero
#check Degree.dy_one
#check Degree.dy_scale
#check Degree.dy_geom
#check Degree.dy_mono
#check Degree.dy_ge
#check Degree.dy_mul
#check Degree.dy_pow
#check Degree.dy_div
#check Degree.dy_inv
#check Degree.dy_sqrt
#check Degree.dy_log
#check Degree.dy_summable
#check Degree.dy_bounded
#check Degree.carrier_mul
#check Degree.norm_carrier
#check Degree.carrier_ge_one
#check Degree.tone_char
#check Degree.tone_split
#check Degree.tri_pos
#check Degree.tri_complex
#check Degree.tri_cos
#check Degree.tri_step
#check Degree.tri_char
#check Degree.tri_sine
#check Degree.block_size
#check Degree.block_le
#check Degree.block_log
#check Degree.ord_subset
#check Degree.dy_root
#check Degree.dy_third
#check Degree.dy_fourth
#check Degree.CM.Points.nonzero
#check Degree.CM.Points.disjoint
#check Degree.CM.fits
#check Degree.Fejer.expansion
#check Degree.Fejer.gram
#check Degree.Fejer.enlarge
#check Degree.Fejer.dominate
#check Degree.lucas_zero
#check Degree.lucas_one
#check Degree.lucas_step
#check Degree.lucas_nonzero
#check Degree.lucas_value
#check Degree.Curve.Ord.harmonic
#check Degree.Curve.Ord.second
#check Degree.charE_modulate
#check Degree.gap_cos
#check Degree.shift_cos
#check Degree.W_nonneg
#check Degree.W_one
#check Degree.W_sin
#check Degree.Places.above
#check Degree.Places.integral
#check Degree.Places.integral_pair
#check Degree.charE_traceZero
#check Degree.Curve.SS.character
#check Degree.Curve.SS.first
#check Degree.WindowRate.edge
#check Degree.WindowRate.eq
#check Degree.WindowRate.split_lo
#check Degree.WindowRate.split_hi
#check Degree.WindowRate.edge_lo
#check Degree.WindowRate.edge_hi
#check Degree.WindowRate.cost
#check Degree.WindowRate.length
#check Degree.WindowRate.cost_square
#check Degree.sine_mul_nat
#check Degree.W_small
#check Degree.fieldW_nonneg
#check Degree.W_cover
#check Degree.CM.stock_size
#check Degree.CM.stock_charge
#check Degree.CM.stock_total
#check Degree.CM.Points.total
#check Degree.cutoff_one
#check Degree.cutoff_zero
#check Degree.cutoff_init
#check Degree.cutoff_nonneg
#check Degree.cutoff_le
#check Degree.weight_nonneg
#check Degree.weight_le
#check Degree.weight_low
#check Degree.weight_high
#check Degree.weight_mem
#check Degree.weight_sum
#check Degree.weight_hasSum
#check Degree.Angles.Tests.shift
#check Degree.Angles.exact_cost
#check Degree.Angles.Tests.triangle
#check Degree.Places.distinguish
#check Degree.Places.roots
#check Degree.rotation_independent
#check Degree.open_half
#check Degree.convex_half
#check Degree.atom_entire
#check Degree.atom_add
#check Degree.atom_power
#check Degree.atom_conj
#check Degree.atom_exp_norm
#check Degree.atom_norm
#check Degree.atom_at
#check Degree.atom_dy
#check Degree.atom_deriv
#check Degree.CM.Points.entry
#check Degree.CM.log_dvd
#check Degree.CM.Points.dvd
#check Degree.CM.Points.logs
#check Degree.Angles.even_cos
#check Degree.Angles.Tests.mode
#check Degree.Angles.Tests.spike
#check Degree.Angles.Tests.supersingular
#check Degree.tile_zero
#check Degree.bands_sum
#check Degree.bands_eq
#check Degree.Angles.Tests.pair
#check Degree.Angles.Tests.window
#check Degree.Angles.Tests.line
#check Degree.Angles.slice_cost
#check Degree.Angles.Tests.row
#check Degree.cost_nonneg
#check Degree.cost_sum
#check Degree.eTerm_bound
#check Degree.anchorMass_nonneg
#check Degree.anchor_bound
#check Degree.CM.Points.weight
#check Degree.compact_margin
#check Degree.Normal.sum
#check Degree.Normal.compact
#check Degree.Normal.locally
#check Degree.Normal.hol
#check Degree.Panel.mem
#check Degree.Panel.compact
#check Degree.Panel.body_half
#check Degree.Panel.conj_mem
#check Degree.Panel.door_compact
#check Degree.Panel.door_mem
#check Degree.Panel.door_closed
#check Degree.Panel.door_open
#check Degree.Panel.safe_open
#check Degree.Panel.safe_iff
#check Degree.Panel.far
#check Degree.Panel.door_covers
#check Degree.Panel.door_convex
#check Degree.sq_sum
#check Degree.Angles.fold_signs
#check Degree.Angles.Tests.field_row
#check Degree.grid_sum
#check Degree.weak_nn
#check Degree.weak_sum
#check Degree.strong_nn
#check Degree.Panel.zone_open
#check Degree.Panel.zone_mem
#check Degree.Panel.way_in
#check Degree.Panel.passage
#check Degree.CM.Points.real_cost
#check Degree.CM.Points.thin
#check Degree.CM.CurveCharge
#check Degree.level_linear
#check Degree.height_ge
#check Degree.height_pos
#check Degree.gamma_scale
#check Degree.arch_bound
#check Degree.CM.near_small
#check Degree.CM.log_pay
#check Degree.CM.pay
#check Degree.CM.Points.close
#check Degree.Angles.Tests.packet
#check Degree.Angles.Tests.major
#check Degree.Angles.Tests.piece
#check Degree.strong_sum
#check Degree.harmonic_cut
#check Degree.atom_weak
#check Degree.atom_strong
#check Degree.higher_pair
#check Degree.higher_size
#check Degree.discard_size
#check Degree.cell_entire
#check Degree.logCell_cost
#check Degree.full_cost
#check Degree.drift_cost
#check Degree.odd_cost
#check Degree.ord_cost
#check Degree.pieces
#check Degree.Angles.Tests.translated
#check Degree.positive_kernel
#check Degree.resolvent
#check Degree.P3.away
#check Degree.P3.spectral
#check Degree.full_normal
#check Degree.drift_normal
#check Degree.odd_normal
#check Degree.ord_normal
#check Degree.cell_identity
#check Degree.drift_hol
#check Degree.cell_series
#check Degree.regular_euler
#check Degree.spectral_cost
#check Degree.strip_bound
#check Degree.window_pos
#check Degree.window_int
#check Degree.window_lim
#check Degree.line_int
#check Degree.line_cost
#check Degree.move_line
#check Degree.atom_small
#check Degree.drift_local
#check Degree.drift_formula
#check Degree.cell_real
#check Degree.drift_pos
#check Degree.Inverts.major
#check Degree.Inverts.scalar
#check Degree.Inverts.transfer
#check Degree.Scalar.posL
#check Degree.Scalar.bump_support
#check Degree.Scalar.safe_pos
#check Degree.Scalar.safe_exact
#check Degree.Scalar.bump_smooth
#check Degree.Scalar.safe_smooth
#check Degree.Scalar.profile_smooth
#check Degree.dy_slide
#check Degree.smooth_all
#check Degree.atom_uniform
#check Degree.remove_pp
#check Degree.remove_cost
#check Degree.Scalar.factor_pos
#check Degree.Scalar.factor_le
#check Degree.Scalar.dilation
#check Degree.Scalar.sample_bump
#check Degree.Scalar.denominator
#check Degree.Scalar.log_scale
#check Degree.Scalar.sample
#check Degree.smooth_prime
#check Degree.height_bound
#check Degree.dim_bound
#check Degree.SmoothPrime.capped
#check Degree.Scalar.smooth_test
#check Degree.Scalar.deriv_uncurry
#check Degree.Scalar.smooth_iter
#check Degree.Scalar.smooth_single
#check Degree.Scalar.away
#check Degree.Scalar.iter_support
#check Degree.Scalar.test_int
#check Degree.good_mass
#check Degree.first_zero
#check Degree.SmoothPrime.tests
#check Degree.SmoothPrime.spike
#check Degree.Scalar.box_compact
#check Degree.Scalar.fourier_bound
#check Degree.Scalar.osc_eval
#check Degree.Scalar.osc_five
#check Degree.field_sum
#check Degree.SmoothPrime.field
#check Degree.env_pos
#check Degree.SmoothPrime.mass
#check Degree.Scalar.twoPi_pos
#check Degree.Scalar.test_ft_int
#check Degree.Scalar.inversion
#check Degree.first_split
#check Degree.spike_bound
#check Degree.far_major
#check Degree.near_bound
#check Degree.Scalar.transform_diff
#check Degree.Scalar.vertical
#check Degree.Scalar.entire
#check Degree.tile_bound
#check Degree.block_sqrt
#check Degree.spike_sum
#check Degree.body_nn
#check Degree.body_square
#check Degree.body_sum
#check Degree.off_bound
#check Degree.off_sum
#check Degree.Scalar.shift_exp
#check Degree.Scalar.integrand
#check Degree.Scalar.unshift
#check Degree.Scalar.formula
#check Degree.SmoothPrime.normal
#check Degree.ThinSS.normal
#check Degree.first_entire
#check Degree.ord_entire
#check Degree.SmoothPrime.hol
#check Degree.ThinSS.hol
#check Degree.SmoothPrime.ord_sum
#check Degree.SmoothPrime.split
#check Degree.SmoothPrime.angular
#check Degree.norm_add_sq
#check Degree.budget_pos
#check Degree.errors_nn
#check Degree.root_cost
#check Degree.far_cost
#check Degree.Scalar.two_ranges
#check Degree.Scalar.osc_bound
#check Degree.Scalar.kernel_norm
#check Degree.mellin
#check Degree.trace_interval
#check Degree.errors_scaled
#check Degree.prime_wave_norm
#check Degree.primary_germ
#check Degree.deleted_normal
#check Degree.Represents.restrict
#check Degree.finite_zeros
#check Degree.extract_factor
#check Degree.raw_hol
#check Degree.center_hol
#check Degree.fixed_hol
#check Degree.drift_symm
#check Degree.fixed_symm
#check Degree.raw_symm
#check Degree.center_symm
#check Degree.center_repr
#check Degree.L_atom
#check Degree.trivial_row
#check Degree.regular_row
#check Degree.scale_pos
#check Degree.scale_sum
#check Degree.scale_compare
#check Degree.SmoothPrime.low
#check Degree.block_rms
#check Degree.ordWave_cost
#check Degree.ord_to_cutoff
#check Degree.ord_normal_main
#check Degree.dim_top
#check Degree.tannery
#check Degree.norm_over
#check Degree.first_crude
#check Degree.prime_summable
#check Degree.raw_germ
#check Degree.raw_unique
#check Degree.lag_nat
#check Degree.Represents.step
#check Degree.cosine_column
#check Degree.subtract_factors
#check Degree.mem_path
#check Degree.same_lag
#check Degree.lag_unique
#check Degree.row_formula
#check Degree.first_tiny
#check Degree.costRatio_ge
#check Degree.cell_crude
#check Degree.higher_tiny
#check Degree.reg_one
#check Degree.reg_germ
#check Degree.reg_ne
#check Degree.reg_entire
#check Degree.pole_identity
#check Degree.reg_analytic
#check Degree.zLog_analytic
#check Degree.poles_on
#check Degree.compact_error
#check Degree.right_bound
#check Degree.analytic_sum
#check Degree.analytic_glue
#check Degree.Panel.agree
#check Degree.Panel.start
#check Degree.neighbor_cases
#check Degree.path_null
#check Degree.path_invertible
#check Degree.drift_limit
#check Degree.raw_escapes
#check Degree.grid_pos
#check Degree.grid_lt
#check Degree.pair_lt
#check Degree.circle_pow
#check Degree.circle_conj
#check Degree.root_pow
#check Degree.root_primitive
#check Degree.mesh_mode
#check Degree.Line.ceiling_ge
#check Degree.Line.step_sign
#check Degree.Line.index_pos
#check Degree.Line.eval_pos
#check Degree.Line.step_pos
#check Degree.Line.step_formula
#check Degree.Line.index_cap
#check Degree.probe_nn
#check Degree.log_saving
#check Degree.probe_sum
#check Degree.Panel.widen
#check Degree.Panel.finite_gap
#check Degree.Panel.continue_transform
#check Degree.mesh_cross
#check Degree.mesh_re
#check Degree.mesh_extract
#check Degree.Length.pos
#check Degree.WindowRate.full
#check Degree.least_bounds
#check Degree.Frequent.liminf_pos
#check Degree.Frequent.mono
#check Degree.Law.sure_eval
#check Degree.Law.fair_zero
#check Degree.Law.blend_avg
#check Degree.pad
#check Degree.choices_convex
#check Degree.evaluate_circle
#check Degree.lift_hol
#check Degree.slot_re
#check Degree.slot_im
#check Degree.continuous_slot
#check Degree.gain_bound
#check Degree.expansion_shift
#check Degree.expansion_close
#check Degree.Panel.view_at
#check Degree.Panel.view_const
#check Degree.Panel.view_congr
#check Degree.Panel.view_add
#check Degree.Panel.view_sub
#check Degree.Panel.view_mul
#check Degree.Panel.view_sum
#check Degree.Panel.view_hol
#check Degree.rim_nn
#check Degree.rim_int
#check Degree.half_circle
#check Degree.inner_bound
#check Degree.prefix_expansion
#check Degree.prefix_probe
#check Degree.segment_obstruction
#check Degree.Law.weight_nn
#check Degree.Law.total
#check Degree.Law.factor
#check Degree.Law.cross
#check Degree.Law.choose_lt
#check Degree.Law.bound
#check Degree.Law.center
#check Degree.separation
#check Degree.dd_same
#check Degree.dd_cont
#check Degree.dd_hol
#check Degree.Law.expand_square
#check Degree.Law.diagonal
#check Degree.Law.variance
#check Degree.Panel.away
#check Degree.Panel.kernel_cont
#check Degree.Panel.num_hol
#check Degree.Panel.cauchy_hol
#check Degree.Panel.dd_view
#check Degree.Panel.num_identity
#check Degree.Panel.num_entire
#check Degree.Panel.num_rescale
#check Degree.Panel.eventually_away
#check Degree.Panel.num_zero
#check Degree.Panel.annihilate
#check Degree.Panel.sweep_hol
#check Degree.Panel.sweep_cont
#check Degree.Panel.far_re
#check Degree.Panel.sweep_poles
#check Degree.Panel.interior
#check Degree.iter_analytic
#check Degree.Arena.compact
#check Degree.Arena.inside
#check Degree.Arena.visible_iff
#check Degree.Arena.seen
#check Degree.Arena.all_seen
#check Degree.Arena.visible.add
#check Degree.Arena.visible.sub
#check Degree.Arena.visible.mul
#check Degree.Arena.visible.sum
#check Degree.Arena.read_germ
#check Degree.Arena.read_add
#check Degree.Arena.read_sub
#check Degree.Arena.read_mul
#check Degree.Arena.read_zero
#check Degree.Arena.read_sum
#check Degree.Arena.legal_read
#check Degree.Arena.legal.add
#check Degree.Arena.legal.sub
#check Degree.Arena.legal_zero
#check Degree.shrink_step
#check Degree.shrink_all
#check Degree.Arena.shift_hol
#check Degree.Arena.pair_eval
#check Degree.Arena.jets_hol
#check Degree.Arena.front_test
#check Degree.locally_order
#check Degree.Arena.read_limit
#check Degree.Arena.read_series
#check Degree.RealGerm.reflect
#check Degree.RealGerm.derivative
#check Degree.RealGerm.iterated
#check Degree.Arena.reflect_cont
#check Degree.Arena.reflect_add
#check Degree.Arena.reflect_scale
#check Degree.Arena.reflect_read
#check Degree.Arena.read_sq
#check Degree.Arena.rims_exist
#check Degree.Arena.column_normal
#check Degree.Arena.column
#check Degree.Arena.Rims.cost_pos
#check Degree.Arena.Rims.rim_expect
#check Degree.Arena.Rims.energy
#check Degree.Arena.Rims.single
#check Degree.lead_ne
#check Degree.reciprocals
#check Degree.pole_kernel
#check Degree.approach_re
#check Degree.approach_lim
#check Degree.zeta_derivs
#check Degree.u_limit
#check Degree.place_limit
#check Degree.power_limit
#check Degree.test_residue
#check Degree.test_jet
#check Degree.Arena.cell_diff
#check Degree.Arena.high_sum
#check Degree.Arena.high_truncate
#check Degree.Arena.slot_sum
#check Degree.Arena.highest
#check Degree.Arena.eliminate
#check Degree.quiet_hol
#check Degree.Quiet.sub
#check Degree.Arena.support_test
#check Degree.abel_bound
#check Degree.eTerm_cost
#check Degree.abel_normal
#check Degree.abel_hol
#check Degree.quiet_abel
#check Degree.Arena.error_hol
#check Degree.Arena.row_sum
#check Degree.Boundary.Pulse.add
#check Degree.Boundary.Pulse.mul
#check Degree.Boundary.Pulse.force
#check Degree.Boundary.ordinary_pulse
#check Degree.Arena.row_null
#check Degree.Arena.null_observers
#check Degree.Boundary.unit_osc
#check Degree.Boundary.slot_atom
#check Degree.Boundary.unit_add
#check Degree.Boundary.Direction.proj_le
#check Degree.Boundary.Direction.wave_id
#check Degree.Boundary.Direction.wave_size
#check Degree.Boundary.Direction.leading_ne
#check Degree.Boundary.zero_mode
#check Degree.Boundary.term_shift
#check Degree.Boundary.single_wave
#check Degree.Boundary.two_waves
#check Degree.Boundary.pair_nn
#check Degree.Boundary.divergent
#check Degree.Arena.aim_read
#check Degree.Arena.aim_zero
#check Degree.Arena.aim.add
#check Degree.Arena.aim.sub
#check Degree.Arena.polar_agree
#check Degree.Arena.parts
#check Degree.phase_cont
#check Degree.offset_norm
#check Degree.phase_bound
#check Degree.offset_lag
#check Degree.phase_zero
#check Degree.turn_char
#check Degree.response_zero
#check Degree.response_mode
#check Degree.response_bound
#check Degree.Rotation.mode_norm
#check Degree.Rotation.mode_add
#check Degree.Rotation.mode_neg
#check Degree.Rotation.mode_zero
#check Degree.Rotation.mode_mul
#check Degree.Rotation.mode_pow
#check Degree.Rotation.mode_coord
#check Degree.Arena.grid_mean
#check Degree.Arena.pick_value
#check Degree.Arena.pick_re
#check Degree.Arena.pick_summable
#check Degree.Rotation.mode_mem
#check Degree.Rotation.waves_star
#check Degree.Rotation.waves_mul
#check Degree.Rotation.separates
#check Degree.Rotation.approx
#check Degree.band_mem
#check Degree.band_join
#check Degree.band_disjoint
#check Degree.Arena.convex_density
#check Degree.Arena.prescribed_band
#check Degree.Rotation.independent
#check Degree.Rotation.mode_sum
#check Degree.Rotation.ripple
#check Degree.Rotation.oscillation
#check Degree.Arena.all_parts
#check Degree.Arena.Rims.fee_pos
#check Degree.Arena.Rims.batch
#check Degree.Arena.basis_read
#check Degree.Rotation.path_error
#check Degree.Rotation.translation
#check Degree.Rotation.translated_count
#check Degree.Arena.Rims.packet_cost
#check Degree.Rotation.mean_pos
#check Degree.Rotation.count_cont
#check Degree.Rotation.path_mean
#check Degree.Rotation.weyl
#check Degree.sum_tail
#check Degree.patch_on
#check Degree.patch_off
#check Degree.Arena.Rims.eventually_small
#check Degree.Arena.Rims.small.mono
#check Degree.Depends.extend
#check Degree.Depends.map
#check Degree.Depends.pair
#check Degree.Depends.sample
#check Degree.Depends.continuous_restrict
#check Degree.Depends.restrict_eq
#check Degree.Depends.restrict_count
#check Degree.Depends.stable
#check Degree.Depends.positive
#check Degree.weighted_sum_sq
#check Degree.pool
#check Degree.pool_tail
#check Degree.Arena.grid_diff
#check Degree.Arena.rounding
#check Degree.Arena.rounded_band
#check Degree.turn_harmonic
#check Degree.Arena.harmonic_dep
#check Degree.Arena.harmonic_eq
#check Degree.centered_mesh
#check Degree.Arena.middle_cost
#check Degree.Random.int
#check Degree.Random.constant
#check Degree.Random.visits_cont
#check Degree.Random.visits_mean
#check Degree.Random.cylinder_weyl
#check Degree.Random.mesh_bound
#check Degree.Random.cs
#check Degree.Arena.series_run
#check Degree.Arena.run_energy
#check Degree.Arena.far_one
#check Degree.Arena.far_energy
#check Degree.Random.overlap
#check Degree.Random.recurrent
#check Degree.Random.adjust_zero
#check Degree.Random.adjust_cont
#check Degree.Random.lapse_pos
#check Degree.Random.lapse_zero
#check Degree.Random.returns_ae
#check Degree.visit_average
#check Degree.visit_lower
#check Degree.score_lower
#check Degree.lift_score
#check Degree.score_cap
#check Degree.score_test
#check Degree.count_score
#check Degree.Random.beyond_lim
#check Degree.Random.paired
#check Degree.Arena.beam_cont
#check Degree.Arena.middle_dep
#check Degree.Arena.chosen_dep
#check Degree.Arena.band_score
#check Degree.Arena.aim.scale
#check Degree.Arena.aim.real
#check Degree.Arena.aim.sum
#check Degree.Arena.harmonic_aim
#check Degree.Arena.chosen_aim
#check Degree.Arena.frame_aim
#check Degree.Arena.block_cont
#check Degree.Arena.random_square
#check Degree.Arena.block_gain
#check Degree.Holds.mono
#check Degree.holds_above
#check Degree.Arena.frame_dep
#check Degree.Arena.fill
#check Degree.Arena.fill_close
#check Degree.Arena.random_norm_sum
#check Degree.ae_series
#check Degree.series_set
#check Degree.Arena.regular_meas
#check Degree.Arena.regular_full
#check Degree.Arena.fix_head
#check Degree.prefix_band
#check Degree.Arena.prefix_sample
#check Degree.Arena.middle_split
#check Degree.tiles_hold
#check Degree.tiles_tend
#check Degree.Arena.block_prefix
#check Degree.Arena.read_center
#check Degree.Arena.decompose
#check Degree.Arena.Head.higher
#check Degree.Arena.preview_dep
#check Degree.Arena.preview_eq
#check Degree.Arena.harmonic_cost
#check Degree.Arena.chord_sum
#check Degree.Arena.preview_limit
#check Degree.Arena.high_uniform
#check Degree.Arena.preview_hit
#check Degree.Arena.empirical_energy
#check Degree.cis_displacement
#check Degree.turn_displacement
#check Degree.Arena.small_add
#check Degree.Arena.Head.hit
#check Degree.Arena.two_cutoffs
#check Degree.Arena.uniform_run
#check Degree.sum_error
#check Degree.Arena.model_integrals
#check Degree.Arena.expense_nn
#check Degree.Arena.turn_expense
#check Degree.start_step
#check Degree.fits_step
#check Degree.room
#check Degree.start_run
#check Degree.step_count
#check Degree.reach
#check Degree.full_windows
#check Degree.Arena.attain
#check Degree.Arena.empirical
#check Degree.prev_index
#check Degree.prev_big
#check Degree.all_large
#check Degree.Arena.along_step
#check Degree.Arena.increment_diff
#check Degree.Arena.inc_admissible
#check Degree.Arena.separated
#check Degree.Arena.penalty_nn
#check Degree.Arena.penalty_sum
#check Degree.Arena.higher_change
#check Degree.Arena.lower_change
#check Degree.Arena.model_change
#check Degree.ratio_id
#check Degree.ratio_hol
#check Degree.Arena.correction_aim
#check Degree.Arena.ratio_diff
#check Degree.Arena.ratio_all
#check Degree.Prescription.zero_slot
#check Degree.Prescription.slot_conjugate
#check Degree.Prescription.allowed
#check Degree.atom_jet
#check Degree.Panel.inhabited
#check Degree.Prescription.translate
#check Degree.Arena.peak
#check Degree.Arena.reflect_sub
#check Degree.Arena.preview_aim
#check Degree.Arena.model_reflect
#check Degree.Prescription.joint
#check Degree.Prescription.ratios
#check Degree.Boundary.backing
#check Degree.Boundary.orient
#check Degree.Boundary.atom_cartesian
#check Degree.Boundary.scalar_amplitude
#check Degree.Arena.Sight.emission
#check Degree.Arena.norming
#check Degree.Random.squeeze_slope
#check Degree.Random.flick_deriv
#check Degree.Arena.Channel.substantial_factor
#check Degree.Arena.Channel.flick_eq
#check Degree.Arena.Channel.quarter_shift
#check Degree.Arena.Channel.supporting
#check Degree.Arena.Channel.one_site
#check Degree.Arena.Channel.sparse
#check Degree.Arena.Channel.diffuse
#check Degree.carrier_jump
#check Degree.offset_jump
#check Degree.Arena.deviation_lip
#check Degree.Arena.diffuse_tuple
#check Degree.Random.gate_lip
#check Degree.Random.gate_range
#check Degree.Random.gate_bound
#check Degree.Random.gate_bracket
#check Degree.Random.gate_limit
#check Degree.Random.probability
#check Degree.Random.speed
#check Degree.exact_runs
#check Degree.Arena.deviation_ae
#check Degree.Arena.chance_runs
#check Degree.count_step
#check Degree.error_step
#check Degree.exact_windows
#check Degree.WindowLimit.transport
#check Degree.WindowLimit.positive
#check Degree.Prescription.matches_iff
#check Degree.Prescription.center_iff
#check Degree.Prescription.shifted_aim
#check Degree.Prescription.ratio_iff
#check Degree.Prescription.center_limit
#check Degree.Prescription.ratio_limit
#check Degree.Prescription.joint_exact
#check Degree.Prescription.ratio_exact
#check Degree.Random.measure_limit
#check Degree.Random.measure_continuous
#check Degree.Random.measure_all
#check Degree.Arena.profile
#check Degree.fraction_mono
#check Degree.endpoints
#check Degree.uniform_compact
#check Degree.total_parity
#check Degree.hits_mono
#check Degree.law_all
#check Degree.UniformLaw.at_radius
#check Degree.Prescription.success_mono
#check Degree.Prescription.nonpositive
#check Degree.Prescription.uniform_law
#check Degree.Prescription.center_profile
#check Degree.Prescription.ratio_profile
#check Degree.Prescription.shifted_length
#check Degree.Prescription.shifted_bracket
#check Degree.insert_hits
#check Degree.shell
#check Degree.Prescription.strict
#check Degree.FullLaw.range
#check Degree.Prescription.centered_law
#check Degree.Prescription.ratios_law
#check Degree.WindowLimit.least
#check Degree.FullLaw.quantile
#check Degree.FullLaw.bracket
#check Degree.Article.zero_statement
#check Degree.Article.zero_shift
#check Degree.Article.omitted
#check Degree.Article.degrees
#check Degree.Article.event
#check Degree.Article.normalization
#check Degree.Article.branch
#check Degree.Article.joint
#check Degree.Article.joint_frequency
#check Degree.Article.differences
#check Degree.Article.difference_frequency
#check Degree.Article.quantiles
#check Degree.Article.drift_law
#check Degree.Article.divergence
#check Degree.Article.vertical
#check Degree.Article.right

#print axioms Degree.dim_ge
#print axioms Degree.dim_pos
#print axioms Degree.charE_zero
#print axioms Degree.charE_succ
#print axioms Degree.charE_bound
#print axioms Degree.charE_sin
#print axioms Degree.charE_inv
#print axioms Degree.cis_zero
#print axioms Degree.norm_cis
#print axioms Degree.cis_ne
#print axioms Degree.cis_re
#print axioms Degree.cis_im
#print axioms Degree.cis_add
#print axioms Degree.cis_neg
#print axioms Degree.cis_inv
#print axioms Degree.cis_sub
#print axioms Degree.cis_pow
#print axioms Degree.cis_zpow
#print axioms Degree.Curve.Good.large
#print axioms Degree.Curve.Good.pp
#print axioms Degree.Curve.Good.sine
#print axioms Degree.Curve.Good.trace
#print axioms Degree.Curve.Good.hasse
#print axioms Degree.Curve.abs_trace
#print axioms Degree.Curve.Good.lt
#print axioms Degree.Curve.Good.disc_pos
#print axioms Degree.Curve.Good.disc_re
#print axioms Degree.Curve.Ord.unit
#print axioms Degree.Curve.Good.inv_sin
#print axioms Degree.Curve.SS.angle
#print axioms Degree.lc_ge
#print axioms Degree.lc_pos
#print axioms Degree.dy_pos
#print axioms Degree.dy_ne
#print axioms Degree.dy_zero
#print axioms Degree.dy_one
#print axioms Degree.dy_scale
#print axioms Degree.dy_geom
#print axioms Degree.dy_mono
#print axioms Degree.dy_ge
#print axioms Degree.dy_mul
#print axioms Degree.dy_pow
#print axioms Degree.dy_div
#print axioms Degree.dy_inv
#print axioms Degree.dy_sqrt
#print axioms Degree.dy_log
#print axioms Degree.dy_summable
#print axioms Degree.dy_bounded
#print axioms Degree.carrier_mul
#print axioms Degree.norm_carrier
#print axioms Degree.carrier_ge_one
#print axioms Degree.tone_char
#print axioms Degree.tone_split
#print axioms Degree.tri_pos
#print axioms Degree.tri_complex
#print axioms Degree.tri_cos
#print axioms Degree.tri_step
#print axioms Degree.tri_char
#print axioms Degree.tri_sine
#print axioms Degree.block_size
#print axioms Degree.block_le
#print axioms Degree.block_log
#print axioms Degree.ord_subset
#print axioms Degree.dy_root
#print axioms Degree.dy_third
#print axioms Degree.dy_fourth
#print axioms Degree.CM.Points.nonzero
#print axioms Degree.CM.Points.disjoint
#print axioms Degree.CM.fits
#print axioms Degree.Fejer.expansion
#print axioms Degree.Fejer.gram
#print axioms Degree.Fejer.enlarge
#print axioms Degree.Fejer.dominate
#print axioms Degree.lucas_zero
#print axioms Degree.lucas_one
#print axioms Degree.lucas_step
#print axioms Degree.lucas_nonzero
#print axioms Degree.lucas_value
#print axioms Degree.Curve.Ord.harmonic
#print axioms Degree.Curve.Ord.second
#print axioms Degree.charE_modulate
#print axioms Degree.gap_cos
#print axioms Degree.shift_cos
#print axioms Degree.W_nonneg
#print axioms Degree.W_one
#print axioms Degree.W_sin
#print axioms Degree.Places.above
#print axioms Degree.Places.integral
#print axioms Degree.Places.integral_pair
#print axioms Degree.charE_traceZero
#print axioms Degree.Curve.SS.character
#print axioms Degree.Curve.SS.first
#print axioms Degree.WindowRate.edge
#print axioms Degree.WindowRate.eq
#print axioms Degree.WindowRate.split_lo
#print axioms Degree.WindowRate.split_hi
#print axioms Degree.WindowRate.edge_lo
#print axioms Degree.WindowRate.edge_hi
#print axioms Degree.WindowRate.cost
#print axioms Degree.WindowRate.length
#print axioms Degree.WindowRate.cost_square
#print axioms Degree.sine_mul_nat
#print axioms Degree.W_small
#print axioms Degree.fieldW_nonneg
#print axioms Degree.W_cover
#print axioms Degree.CM.stock_size
#print axioms Degree.CM.stock_charge
#print axioms Degree.CM.stock_total
#print axioms Degree.CM.Points.total
#print axioms Degree.cutoff_one
#print axioms Degree.cutoff_zero
#print axioms Degree.cutoff_init
#print axioms Degree.cutoff_nonneg
#print axioms Degree.cutoff_le
#print axioms Degree.weight_nonneg
#print axioms Degree.weight_le
#print axioms Degree.weight_low
#print axioms Degree.weight_high
#print axioms Degree.weight_mem
#print axioms Degree.weight_sum
#print axioms Degree.weight_hasSum
#print axioms Degree.Angles.Tests.shift
#print axioms Degree.Angles.exact_cost
#print axioms Degree.Angles.Tests.triangle
#print axioms Degree.Places.distinguish
#print axioms Degree.Places.roots
#print axioms Degree.rotation_independent
#print axioms Degree.open_half
#print axioms Degree.convex_half
#print axioms Degree.atom_entire
#print axioms Degree.atom_add
#print axioms Degree.atom_power
#print axioms Degree.atom_conj
#print axioms Degree.atom_exp_norm
#print axioms Degree.atom_norm
#print axioms Degree.atom_at
#print axioms Degree.atom_dy
#print axioms Degree.atom_deriv
#print axioms Degree.CM.Points.entry
#print axioms Degree.CM.log_dvd
#print axioms Degree.CM.Points.dvd
#print axioms Degree.CM.Points.logs
#print axioms Degree.Angles.even_cos
#print axioms Degree.Angles.Tests.mode
#print axioms Degree.Angles.Tests.spike
#print axioms Degree.Angles.Tests.supersingular
#print axioms Degree.tile_zero
#print axioms Degree.bands_sum
#print axioms Degree.bands_eq
#print axioms Degree.Angles.Tests.pair
#print axioms Degree.Angles.Tests.window
#print axioms Degree.Angles.Tests.line
#print axioms Degree.Angles.slice_cost
#print axioms Degree.Angles.Tests.row
#print axioms Degree.cost_nonneg
#print axioms Degree.cost_sum
#print axioms Degree.eTerm_bound
#print axioms Degree.anchorMass_nonneg
#print axioms Degree.anchor_bound
#print axioms Degree.CM.Points.weight
#print axioms Degree.compact_margin
#print axioms Degree.Normal.sum
#print axioms Degree.Normal.compact
#print axioms Degree.Normal.locally
#print axioms Degree.Normal.hol
#print axioms Degree.Panel.mem
#print axioms Degree.Panel.compact
#print axioms Degree.Panel.body_half
#print axioms Degree.Panel.conj_mem
#print axioms Degree.Panel.door_compact
#print axioms Degree.Panel.door_mem
#print axioms Degree.Panel.door_closed
#print axioms Degree.Panel.door_open
#print axioms Degree.Panel.safe_open
#print axioms Degree.Panel.safe_iff
#print axioms Degree.Panel.far
#print axioms Degree.Panel.door_covers
#print axioms Degree.Panel.door_convex
#print axioms Degree.sq_sum
#print axioms Degree.Angles.fold_signs
#print axioms Degree.Angles.Tests.field_row
#print axioms Degree.grid_sum
#print axioms Degree.weak_nn
#print axioms Degree.weak_sum
#print axioms Degree.strong_nn
#print axioms Degree.Panel.zone_open
#print axioms Degree.Panel.zone_mem
#print axioms Degree.Panel.way_in
#print axioms Degree.Panel.passage
#print axioms Degree.CM.Points.real_cost
#print axioms Degree.CM.Points.thin
#print axioms Degree.CM.CurveCharge
#print axioms Degree.level_linear
#print axioms Degree.height_ge
#print axioms Degree.height_pos
#print axioms Degree.gamma_scale
#print axioms Degree.arch_bound
#print axioms Degree.CM.near_small
#print axioms Degree.CM.log_pay
#print axioms Degree.CM.pay
#print axioms Degree.CM.Points.close
#print axioms Degree.Angles.Tests.packet
#print axioms Degree.Angles.Tests.major
#print axioms Degree.Angles.Tests.piece
#print axioms Degree.strong_sum
#print axioms Degree.harmonic_cut
#print axioms Degree.atom_weak
#print axioms Degree.atom_strong
#print axioms Degree.higher_pair
#print axioms Degree.higher_size
#print axioms Degree.discard_size
#print axioms Degree.cell_entire
#print axioms Degree.logCell_cost
#print axioms Degree.full_cost
#print axioms Degree.drift_cost
#print axioms Degree.odd_cost
#print axioms Degree.ord_cost
#print axioms Degree.pieces
#print axioms Degree.Angles.Tests.translated
#print axioms Degree.positive_kernel
#print axioms Degree.resolvent
#print axioms Degree.P3.away
#print axioms Degree.P3.spectral
#print axioms Degree.full_normal
#print axioms Degree.drift_normal
#print axioms Degree.odd_normal
#print axioms Degree.ord_normal
#print axioms Degree.cell_identity
#print axioms Degree.drift_hol
#print axioms Degree.cell_series
#print axioms Degree.regular_euler
#print axioms Degree.spectral_cost
#print axioms Degree.strip_bound
#print axioms Degree.window_pos
#print axioms Degree.window_int
#print axioms Degree.window_lim
#print axioms Degree.line_int
#print axioms Degree.line_cost
#print axioms Degree.move_line
#print axioms Degree.atom_small
#print axioms Degree.drift_local
#print axioms Degree.drift_formula
#print axioms Degree.cell_real
#print axioms Degree.drift_pos
#print axioms Degree.Inverts.major
#print axioms Degree.Inverts.scalar
#print axioms Degree.Inverts.transfer
#print axioms Degree.Scalar.posL
#print axioms Degree.Scalar.bump_support
#print axioms Degree.Scalar.safe_pos
#print axioms Degree.Scalar.safe_exact
#print axioms Degree.Scalar.bump_smooth
#print axioms Degree.Scalar.safe_smooth
#print axioms Degree.Scalar.profile_smooth
#print axioms Degree.dy_slide
#print axioms Degree.smooth_all
#print axioms Degree.atom_uniform
#print axioms Degree.remove_pp
#print axioms Degree.remove_cost
#print axioms Degree.Scalar.factor_pos
#print axioms Degree.Scalar.factor_le
#print axioms Degree.Scalar.dilation
#print axioms Degree.Scalar.sample_bump
#print axioms Degree.Scalar.denominator
#print axioms Degree.Scalar.log_scale
#print axioms Degree.Scalar.sample
#print axioms Degree.smooth_prime
#print axioms Degree.height_bound
#print axioms Degree.dim_bound
#print axioms Degree.SmoothPrime.capped
#print axioms Degree.Scalar.smooth_test
#print axioms Degree.Scalar.deriv_uncurry
#print axioms Degree.Scalar.smooth_iter
#print axioms Degree.Scalar.smooth_single
#print axioms Degree.Scalar.away
#print axioms Degree.Scalar.iter_support
#print axioms Degree.Scalar.test_int
#print axioms Degree.good_mass
#print axioms Degree.first_zero
#print axioms Degree.SmoothPrime.tests
#print axioms Degree.SmoothPrime.spike
#print axioms Degree.Scalar.box_compact
#print axioms Degree.Scalar.fourier_bound
#print axioms Degree.Scalar.osc_eval
#print axioms Degree.Scalar.osc_five
#print axioms Degree.field_sum
#print axioms Degree.SmoothPrime.field
#print axioms Degree.env_pos
#print axioms Degree.SmoothPrime.mass
#print axioms Degree.Scalar.twoPi_pos
#print axioms Degree.Scalar.test_ft_int
#print axioms Degree.Scalar.inversion
#print axioms Degree.first_split
#print axioms Degree.spike_bound
#print axioms Degree.far_major
#print axioms Degree.near_bound
#print axioms Degree.Scalar.transform_diff
#print axioms Degree.Scalar.vertical
#print axioms Degree.Scalar.entire
#print axioms Degree.tile_bound
#print axioms Degree.block_sqrt
#print axioms Degree.spike_sum
#print axioms Degree.body_nn
#print axioms Degree.body_square
#print axioms Degree.body_sum
#print axioms Degree.off_bound
#print axioms Degree.off_sum
#print axioms Degree.Scalar.shift_exp
#print axioms Degree.Scalar.integrand
#print axioms Degree.Scalar.unshift
#print axioms Degree.Scalar.formula
#print axioms Degree.SmoothPrime.normal
#print axioms Degree.ThinSS.normal
#print axioms Degree.first_entire
#print axioms Degree.ord_entire
#print axioms Degree.SmoothPrime.hol
#print axioms Degree.ThinSS.hol
#print axioms Degree.SmoothPrime.ord_sum
#print axioms Degree.SmoothPrime.split
#print axioms Degree.SmoothPrime.angular
#print axioms Degree.norm_add_sq
#print axioms Degree.budget_pos
#print axioms Degree.errors_nn
#print axioms Degree.root_cost
#print axioms Degree.far_cost
#print axioms Degree.Scalar.two_ranges
#print axioms Degree.Scalar.osc_bound
#print axioms Degree.Scalar.kernel_norm
#print axioms Degree.mellin
#print axioms Degree.trace_interval
#print axioms Degree.errors_scaled
#print axioms Degree.prime_wave_norm
#print axioms Degree.primary_germ
#print axioms Degree.deleted_normal
#print axioms Degree.Represents.restrict
#print axioms Degree.finite_zeros
#print axioms Degree.extract_factor
#print axioms Degree.raw_hol
#print axioms Degree.center_hol
#print axioms Degree.fixed_hol
#print axioms Degree.drift_symm
#print axioms Degree.fixed_symm
#print axioms Degree.raw_symm
#print axioms Degree.center_symm
#print axioms Degree.center_repr
#print axioms Degree.L_atom
#print axioms Degree.trivial_row
#print axioms Degree.regular_row
#print axioms Degree.scale_pos
#print axioms Degree.scale_sum
#print axioms Degree.scale_compare
#print axioms Degree.SmoothPrime.low
#print axioms Degree.block_rms
#print axioms Degree.ordWave_cost
#print axioms Degree.ord_to_cutoff
#print axioms Degree.ord_normal_main
#print axioms Degree.dim_top
#print axioms Degree.tannery
#print axioms Degree.norm_over
#print axioms Degree.first_crude
#print axioms Degree.prime_summable
#print axioms Degree.raw_germ
#print axioms Degree.raw_unique
#print axioms Degree.lag_nat
#print axioms Degree.Represents.step
#print axioms Degree.cosine_column
#print axioms Degree.subtract_factors
#print axioms Degree.mem_path
#print axioms Degree.same_lag
#print axioms Degree.lag_unique
#print axioms Degree.row_formula
#print axioms Degree.first_tiny
#print axioms Degree.costRatio_ge
#print axioms Degree.cell_crude
#print axioms Degree.higher_tiny
#print axioms Degree.reg_one
#print axioms Degree.reg_germ
#print axioms Degree.reg_ne
#print axioms Degree.reg_entire
#print axioms Degree.pole_identity
#print axioms Degree.reg_analytic
#print axioms Degree.zLog_analytic
#print axioms Degree.poles_on
#print axioms Degree.compact_error
#print axioms Degree.right_bound
#print axioms Degree.analytic_sum
#print axioms Degree.analytic_glue
#print axioms Degree.Panel.agree
#print axioms Degree.Panel.start
#print axioms Degree.neighbor_cases
#print axioms Degree.path_null
#print axioms Degree.path_invertible
#print axioms Degree.drift_limit
#print axioms Degree.raw_escapes
#print axioms Degree.grid_pos
#print axioms Degree.grid_lt
#print axioms Degree.pair_lt
#print axioms Degree.circle_pow
#print axioms Degree.circle_conj
#print axioms Degree.root_pow
#print axioms Degree.root_primitive
#print axioms Degree.mesh_mode
#print axioms Degree.Line.ceiling_ge
#print axioms Degree.Line.step_sign
#print axioms Degree.Line.index_pos
#print axioms Degree.Line.eval_pos
#print axioms Degree.Line.step_pos
#print axioms Degree.Line.step_formula
#print axioms Degree.Line.index_cap
#print axioms Degree.probe_nn
#print axioms Degree.log_saving
#print axioms Degree.probe_sum
#print axioms Degree.Panel.widen
#print axioms Degree.Panel.finite_gap
#print axioms Degree.Panel.continue_transform
#print axioms Degree.mesh_cross
#print axioms Degree.mesh_re
#print axioms Degree.mesh_extract
#print axioms Degree.Length.pos
#print axioms Degree.WindowRate.full
#print axioms Degree.least_bounds
#print axioms Degree.Frequent.liminf_pos
#print axioms Degree.Frequent.mono
#print axioms Degree.Law.sure_eval
#print axioms Degree.Law.fair_zero
#print axioms Degree.Law.blend_avg
#print axioms Degree.pad
#print axioms Degree.choices_convex
#print axioms Degree.evaluate_circle
#print axioms Degree.lift_hol
#print axioms Degree.slot_re
#print axioms Degree.slot_im
#print axioms Degree.continuous_slot
#print axioms Degree.gain_bound
#print axioms Degree.expansion_shift
#print axioms Degree.expansion_close
#print axioms Degree.Panel.view_at
#print axioms Degree.Panel.view_const
#print axioms Degree.Panel.view_congr
#print axioms Degree.Panel.view_add
#print axioms Degree.Panel.view_sub
#print axioms Degree.Panel.view_mul
#print axioms Degree.Panel.view_sum
#print axioms Degree.Panel.view_hol
#print axioms Degree.rim_nn
#print axioms Degree.rim_int
#print axioms Degree.half_circle
#print axioms Degree.inner_bound
#print axioms Degree.prefix_expansion
#print axioms Degree.prefix_probe
#print axioms Degree.segment_obstruction
#print axioms Degree.Law.weight_nn
#print axioms Degree.Law.total
#print axioms Degree.Law.factor
#print axioms Degree.Law.cross
#print axioms Degree.Law.choose_lt
#print axioms Degree.Law.bound
#print axioms Degree.Law.center
#print axioms Degree.separation
#print axioms Degree.dd_same
#print axioms Degree.dd_cont
#print axioms Degree.dd_hol
#print axioms Degree.Law.expand_square
#print axioms Degree.Law.diagonal
#print axioms Degree.Law.variance
#print axioms Degree.Panel.away
#print axioms Degree.Panel.kernel_cont
#print axioms Degree.Panel.num_hol
#print axioms Degree.Panel.cauchy_hol
#print axioms Degree.Panel.dd_view
#print axioms Degree.Panel.num_identity
#print axioms Degree.Panel.num_entire
#print axioms Degree.Panel.num_rescale
#print axioms Degree.Panel.eventually_away
#print axioms Degree.Panel.num_zero
#print axioms Degree.Panel.annihilate
#print axioms Degree.Panel.sweep_hol
#print axioms Degree.Panel.sweep_cont
#print axioms Degree.Panel.far_re
#print axioms Degree.Panel.sweep_poles
#print axioms Degree.Panel.interior
#print axioms Degree.iter_analytic
#print axioms Degree.Arena.compact
#print axioms Degree.Arena.inside
#print axioms Degree.Arena.visible_iff
#print axioms Degree.Arena.seen
#print axioms Degree.Arena.all_seen
#print axioms Degree.Arena.visible.add
#print axioms Degree.Arena.visible.sub
#print axioms Degree.Arena.visible.mul
#print axioms Degree.Arena.visible.sum
#print axioms Degree.Arena.read_germ
#print axioms Degree.Arena.read_add
#print axioms Degree.Arena.read_sub
#print axioms Degree.Arena.read_mul
#print axioms Degree.Arena.read_zero
#print axioms Degree.Arena.read_sum
#print axioms Degree.Arena.legal_read
#print axioms Degree.Arena.legal.add
#print axioms Degree.Arena.legal.sub
#print axioms Degree.Arena.legal_zero
#print axioms Degree.shrink_step
#print axioms Degree.shrink_all
#print axioms Degree.Arena.shift_hol
#print axioms Degree.Arena.pair_eval
#print axioms Degree.Arena.jets_hol
#print axioms Degree.Arena.front_test
#print axioms Degree.locally_order
#print axioms Degree.Arena.read_limit
#print axioms Degree.Arena.read_series
#print axioms Degree.RealGerm.reflect
#print axioms Degree.RealGerm.derivative
#print axioms Degree.RealGerm.iterated
#print axioms Degree.Arena.reflect_cont
#print axioms Degree.Arena.reflect_add
#print axioms Degree.Arena.reflect_scale
#print axioms Degree.Arena.reflect_read
#print axioms Degree.Arena.read_sq
#print axioms Degree.Arena.rims_exist
#print axioms Degree.Arena.column_normal
#print axioms Degree.Arena.column
#print axioms Degree.Arena.Rims.cost_pos
#print axioms Degree.Arena.Rims.rim_expect
#print axioms Degree.Arena.Rims.energy
#print axioms Degree.Arena.Rims.single
#print axioms Degree.lead_ne
#print axioms Degree.reciprocals
#print axioms Degree.pole_kernel
#print axioms Degree.approach_re
#print axioms Degree.approach_lim
#print axioms Degree.zeta_derivs
#print axioms Degree.u_limit
#print axioms Degree.place_limit
#print axioms Degree.power_limit
#print axioms Degree.test_residue
#print axioms Degree.test_jet
#print axioms Degree.Arena.cell_diff
#print axioms Degree.Arena.high_sum
#print axioms Degree.Arena.high_truncate
#print axioms Degree.Arena.slot_sum
#print axioms Degree.Arena.highest
#print axioms Degree.Arena.eliminate
#print axioms Degree.quiet_hol
#print axioms Degree.Quiet.sub
#print axioms Degree.Arena.support_test
#print axioms Degree.abel_bound
#print axioms Degree.eTerm_cost
#print axioms Degree.abel_normal
#print axioms Degree.abel_hol
#print axioms Degree.quiet_abel
#print axioms Degree.Arena.error_hol
#print axioms Degree.Arena.row_sum
#print axioms Degree.Boundary.Pulse.add
#print axioms Degree.Boundary.Pulse.mul
#print axioms Degree.Boundary.Pulse.force
#print axioms Degree.Boundary.ordinary_pulse
#print axioms Degree.Arena.row_null
#print axioms Degree.Arena.null_observers
#print axioms Degree.Boundary.unit_osc
#print axioms Degree.Boundary.slot_atom
#print axioms Degree.Boundary.unit_add
#print axioms Degree.Boundary.Direction.proj_le
#print axioms Degree.Boundary.Direction.wave_id
#print axioms Degree.Boundary.Direction.wave_size
#print axioms Degree.Boundary.Direction.leading_ne
#print axioms Degree.Boundary.zero_mode
#print axioms Degree.Boundary.term_shift
#print axioms Degree.Boundary.single_wave
#print axioms Degree.Boundary.two_waves
#print axioms Degree.Boundary.pair_nn
#print axioms Degree.Boundary.divergent
#print axioms Degree.Arena.aim_read
#print axioms Degree.Arena.aim_zero
#print axioms Degree.Arena.aim.add
#print axioms Degree.Arena.aim.sub
#print axioms Degree.Arena.polar_agree
#print axioms Degree.Arena.parts
#print axioms Degree.phase_cont
#print axioms Degree.offset_norm
#print axioms Degree.phase_bound
#print axioms Degree.offset_lag
#print axioms Degree.phase_zero
#print axioms Degree.turn_char
#print axioms Degree.response_zero
#print axioms Degree.response_mode
#print axioms Degree.response_bound
#print axioms Degree.Rotation.mode_norm
#print axioms Degree.Rotation.mode_add
#print axioms Degree.Rotation.mode_neg
#print axioms Degree.Rotation.mode_zero
#print axioms Degree.Rotation.mode_mul
#print axioms Degree.Rotation.mode_pow
#print axioms Degree.Rotation.mode_coord
#print axioms Degree.Arena.grid_mean
#print axioms Degree.Arena.pick_value
#print axioms Degree.Arena.pick_re
#print axioms Degree.Arena.pick_summable
#print axioms Degree.Rotation.mode_mem
#print axioms Degree.Rotation.waves_star
#print axioms Degree.Rotation.waves_mul
#print axioms Degree.Rotation.separates
#print axioms Degree.Rotation.approx
#print axioms Degree.band_mem
#print axioms Degree.band_join
#print axioms Degree.band_disjoint
#print axioms Degree.Arena.convex_density
#print axioms Degree.Arena.prescribed_band
#print axioms Degree.Rotation.independent
#print axioms Degree.Rotation.mode_sum
#print axioms Degree.Rotation.ripple
#print axioms Degree.Rotation.oscillation
#print axioms Degree.Arena.all_parts
#print axioms Degree.Arena.Rims.fee_pos
#print axioms Degree.Arena.Rims.batch
#print axioms Degree.Arena.basis_read
#print axioms Degree.Rotation.path_error
#print axioms Degree.Rotation.translation
#print axioms Degree.Rotation.translated_count
#print axioms Degree.Arena.Rims.packet_cost
#print axioms Degree.Rotation.mean_pos
#print axioms Degree.Rotation.count_cont
#print axioms Degree.Rotation.path_mean
#print axioms Degree.Rotation.weyl
#print axioms Degree.sum_tail
#print axioms Degree.patch_on
#print axioms Degree.patch_off
#print axioms Degree.Arena.Rims.eventually_small
#print axioms Degree.Arena.Rims.small.mono
#print axioms Degree.Depends.extend
#print axioms Degree.Depends.map
#print axioms Degree.Depends.pair
#print axioms Degree.Depends.sample
#print axioms Degree.Depends.continuous_restrict
#print axioms Degree.Depends.restrict_eq
#print axioms Degree.Depends.restrict_count
#print axioms Degree.Depends.stable
#print axioms Degree.Depends.positive
#print axioms Degree.weighted_sum_sq
#print axioms Degree.pool
#print axioms Degree.pool_tail
#print axioms Degree.Arena.grid_diff
#print axioms Degree.Arena.rounding
#print axioms Degree.Arena.rounded_band
#print axioms Degree.turn_harmonic
#print axioms Degree.Arena.harmonic_dep
#print axioms Degree.Arena.harmonic_eq
#print axioms Degree.centered_mesh
#print axioms Degree.Arena.middle_cost
#print axioms Degree.Random.int
#print axioms Degree.Random.constant
#print axioms Degree.Random.visits_cont
#print axioms Degree.Random.visits_mean
#print axioms Degree.Random.cylinder_weyl
#print axioms Degree.Random.mesh_bound
#print axioms Degree.Random.cs
#print axioms Degree.Arena.series_run
#print axioms Degree.Arena.run_energy
#print axioms Degree.Arena.far_one
#print axioms Degree.Arena.far_energy
#print axioms Degree.Random.overlap
#print axioms Degree.Random.recurrent
#print axioms Degree.Random.adjust_zero
#print axioms Degree.Random.adjust_cont
#print axioms Degree.Random.lapse_pos
#print axioms Degree.Random.lapse_zero
#print axioms Degree.Random.returns_ae
#print axioms Degree.visit_average
#print axioms Degree.visit_lower
#print axioms Degree.score_lower
#print axioms Degree.lift_score
#print axioms Degree.score_cap
#print axioms Degree.score_test
#print axioms Degree.count_score
#print axioms Degree.Random.beyond_lim
#print axioms Degree.Random.paired
#print axioms Degree.Arena.beam_cont
#print axioms Degree.Arena.middle_dep
#print axioms Degree.Arena.chosen_dep
#print axioms Degree.Arena.band_score
#print axioms Degree.Arena.aim.scale
#print axioms Degree.Arena.aim.real
#print axioms Degree.Arena.aim.sum
#print axioms Degree.Arena.harmonic_aim
#print axioms Degree.Arena.chosen_aim
#print axioms Degree.Arena.frame_aim
#print axioms Degree.Arena.block_cont
#print axioms Degree.Arena.random_square
#print axioms Degree.Arena.block_gain
#print axioms Degree.Holds.mono
#print axioms Degree.holds_above
#print axioms Degree.Arena.frame_dep
#print axioms Degree.Arena.fill
#print axioms Degree.Arena.fill_close
#print axioms Degree.Arena.random_norm_sum
#print axioms Degree.ae_series
#print axioms Degree.series_set
#print axioms Degree.Arena.regular_meas
#print axioms Degree.Arena.regular_full
#print axioms Degree.Arena.fix_head
#print axioms Degree.prefix_band
#print axioms Degree.Arena.prefix_sample
#print axioms Degree.Arena.middle_split
#print axioms Degree.tiles_hold
#print axioms Degree.tiles_tend
#print axioms Degree.Arena.block_prefix
#print axioms Degree.Arena.read_center
#print axioms Degree.Arena.decompose
#print axioms Degree.Arena.Head.higher
#print axioms Degree.Arena.preview_dep
#print axioms Degree.Arena.preview_eq
#print axioms Degree.Arena.harmonic_cost
#print axioms Degree.Arena.chord_sum
#print axioms Degree.Arena.preview_limit
#print axioms Degree.Arena.high_uniform
#print axioms Degree.Arena.preview_hit
#print axioms Degree.Arena.empirical_energy
#print axioms Degree.cis_displacement
#print axioms Degree.turn_displacement
#print axioms Degree.Arena.small_add
#print axioms Degree.Arena.Head.hit
#print axioms Degree.Arena.two_cutoffs
#print axioms Degree.Arena.uniform_run
#print axioms Degree.sum_error
#print axioms Degree.Arena.model_integrals
#print axioms Degree.Arena.expense_nn
#print axioms Degree.Arena.turn_expense
#print axioms Degree.start_step
#print axioms Degree.fits_step
#print axioms Degree.room
#print axioms Degree.start_run
#print axioms Degree.step_count
#print axioms Degree.reach
#print axioms Degree.full_windows
#print axioms Degree.Arena.attain
#print axioms Degree.Arena.empirical
#print axioms Degree.prev_index
#print axioms Degree.prev_big
#print axioms Degree.all_large
#print axioms Degree.Arena.along_step
#print axioms Degree.Arena.increment_diff
#print axioms Degree.Arena.inc_admissible
#print axioms Degree.Arena.separated
#print axioms Degree.Arena.penalty_nn
#print axioms Degree.Arena.penalty_sum
#print axioms Degree.Arena.higher_change
#print axioms Degree.Arena.lower_change
#print axioms Degree.Arena.model_change
#print axioms Degree.ratio_id
#print axioms Degree.ratio_hol
#print axioms Degree.Arena.correction_aim
#print axioms Degree.Arena.ratio_diff
#print axioms Degree.Arena.ratio_all
#print axioms Degree.Prescription.zero_slot
#print axioms Degree.Prescription.slot_conjugate
#print axioms Degree.Prescription.allowed
#print axioms Degree.atom_jet
#print axioms Degree.Panel.inhabited
#print axioms Degree.Prescription.translate
#print axioms Degree.Arena.peak
#print axioms Degree.Arena.reflect_sub
#print axioms Degree.Arena.preview_aim
#print axioms Degree.Arena.model_reflect
#print axioms Degree.Prescription.joint
#print axioms Degree.Prescription.ratios
#print axioms Degree.Boundary.backing
#print axioms Degree.Boundary.orient
#print axioms Degree.Boundary.atom_cartesian
#print axioms Degree.Boundary.scalar_amplitude
#print axioms Degree.Arena.Sight.emission
#print axioms Degree.Arena.norming
#print axioms Degree.Random.squeeze_slope
#print axioms Degree.Random.flick_deriv
#print axioms Degree.Arena.Channel.substantial_factor
#print axioms Degree.Arena.Channel.flick_eq
#print axioms Degree.Arena.Channel.quarter_shift
#print axioms Degree.Arena.Channel.supporting
#print axioms Degree.Arena.Channel.one_site
#print axioms Degree.Arena.Channel.sparse
#print axioms Degree.Arena.Channel.diffuse
#print axioms Degree.carrier_jump
#print axioms Degree.offset_jump
#print axioms Degree.Arena.deviation_lip
#print axioms Degree.Arena.diffuse_tuple
#print axioms Degree.Random.gate_lip
#print axioms Degree.Random.gate_range
#print axioms Degree.Random.gate_bound
#print axioms Degree.Random.gate_bracket
#print axioms Degree.Random.gate_limit
#print axioms Degree.Random.probability
#print axioms Degree.Random.speed
#print axioms Degree.exact_runs
#print axioms Degree.Arena.deviation_ae
#print axioms Degree.Arena.chance_runs
#print axioms Degree.count_step
#print axioms Degree.error_step
#print axioms Degree.exact_windows
#print axioms Degree.WindowLimit.transport
#print axioms Degree.WindowLimit.positive
#print axioms Degree.Prescription.matches_iff
#print axioms Degree.Prescription.center_iff
#print axioms Degree.Prescription.shifted_aim
#print axioms Degree.Prescription.ratio_iff
#print axioms Degree.Prescription.center_limit
#print axioms Degree.Prescription.ratio_limit
#print axioms Degree.Prescription.joint_exact
#print axioms Degree.Prescription.ratio_exact
#print axioms Degree.Random.measure_limit
#print axioms Degree.Random.measure_continuous
#print axioms Degree.Random.measure_all
#print axioms Degree.Arena.profile
#print axioms Degree.fraction_mono
#print axioms Degree.endpoints
#print axioms Degree.uniform_compact
#print axioms Degree.total_parity
#print axioms Degree.hits_mono
#print axioms Degree.law_all
#print axioms Degree.UniformLaw.at_radius
#print axioms Degree.Prescription.success_mono
#print axioms Degree.Prescription.nonpositive
#print axioms Degree.Prescription.uniform_law
#print axioms Degree.Prescription.center_profile
#print axioms Degree.Prescription.ratio_profile
#print axioms Degree.Prescription.shifted_length
#print axioms Degree.Prescription.shifted_bracket
#print axioms Degree.insert_hits
#print axioms Degree.shell
#print axioms Degree.Prescription.strict
#print axioms Degree.FullLaw.range
#print axioms Degree.Prescription.centered_law
#print axioms Degree.Prescription.ratios_law
#print axioms Degree.WindowLimit.least
#print axioms Degree.FullLaw.quantile
#print axioms Degree.FullLaw.bracket
#print axioms Degree.Article.zero_statement
#print axioms Degree.Article.zero_shift
#print axioms Degree.Article.omitted
#print axioms Degree.Article.degrees
#print axioms Degree.Article.event
#print axioms Degree.Article.normalization
#print axioms Degree.Article.branch
#print axioms Degree.Article.joint
#print axioms Degree.Article.joint_frequency
#print axioms Degree.Article.differences
#print axioms Degree.Article.difference_frequency
#print axioms Degree.Article.quantiles
#print axioms Degree.Article.drift_law
#print axioms Degree.Article.divergence
#print axioms Degree.Article.vertical
#print axioms Degree.Article.right
