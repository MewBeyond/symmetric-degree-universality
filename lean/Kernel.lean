import Lean.Replay
import Lean.Util.CollectAxioms

/-! Replay the project declarations in a fresh environment with only library imports.
The command takes the empty-start build directory as its sole argument. -/

open Lean

private def localModule (n : Name) : Bool :=
  (`Degree).isPrefixOf n || n == `Conventions

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "expected a build directory"
  initSearchPath (← findSysroot)
  let mut libs : Array Import := #[]
  let mut modules : NameSet := {}
  let mut required : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut proofs := 0
  let mut repeats := 0
  let root := System.FilePath.mk dir
  let files ← (root / "Degree").readDir
  let mut entries : Array (Name × System.FilePath) := #[]
  for fn in (files.qsort fun a b => a.fileName < b.fileName) do
    unless fn.path.extension == some "olean" do continue
    let mod := ("Degree." ++ fn.fileName.dropRight 6).toName
    entries := entries.push (mod, fn.path)
  entries := entries.push (`Conventions, root / "Conventions.olean")
  for (mod, path) in entries do
    if modules.contains mod then throw <| IO.userError s!"repeated module {mod}"
    modules := modules.insert mod
    let (data, _) ← readModuleData path
    for dep in data.imports do
      if localModule dep.module then
        required := required.insert dep.module
      else if !libs.any (fun i => i.module == dep.module) then
        libs := libs.push dep
    for c in data.constants do
      match c with
      | .thmInfo _ => proofs := proofs+1
      | .defnInfo a =>
        unless a.safety == .safe do throw <| IO.userError s!"unexpected safety flag {c.name}"
      | .inductInfo _ | .ctorInfo _ | .recInfo _ => pure ()
      | _ => throw <| IO.userError s!"unexpected declaration {c.name}"
      if let some prev := decls[c.name]? then
        let .thmInfo a := c | throw <| IO.userError s!"repeated non-theorem {c.name}"
        let .thmInfo b := prev | throw <| IO.userError s!"type conflict for {c.name}"
        unless a.type.equal b.type && a.levelParams == b.levelParams && a.value.equal b.value do
          throw <| IO.userError s!"inconsistent theorems {c.name}"
        repeats := repeats+1
        continue
      decls := decls.insert c.name c
  for m in required do
    unless modules.contains m do throw <| IO.userError s!"missing dependency {m}"
  let base ← importModules libs {} (trustLevel := 0)
  for name in base.header.moduleNames do
    if localModule name then throw <| IO.userError s!"library contains {name}"
  for (name, _) in decls do
    if base.contains name then throw <| IO.userError s!"name already present {name}"
  let verified ← Lean.Environment.replay decls base
  for (name, _) in decls do
    unless verified.contains name do throw <| IO.userError s!"missing declaration {name}"
  unless modules.toList.length == 200 do throw <| IO.userError "module count mismatch"
  for key in [`Degree.dim_ge, `Degree.dim_pos, `Degree.charE_zero,
      `Degree.charE_succ, `Degree.charE_bound, `Degree.charE_sin,
      `Degree.charE_inv, `Degree.cis_zero, `Degree.norm_cis,
      `Degree.cis_ne, `Degree.cis_re, `Degree.cis_im,
      `Degree.cis_add, `Degree.cis_neg, `Degree.cis_inv,
      `Degree.cis_sub, `Degree.cis_pow, `Degree.cis_zpow,
      `Degree.Curve.Good.large, `Degree.Curve.Good.pp, `Degree.Curve.Good.sine,
      `Degree.Curve.Good.trace, `Degree.Curve.Good.hasse, `Degree.Curve.abs_trace,
      `Degree.Curve.Good.lt, `Degree.Curve.Good.disc_pos, `Degree.Curve.Good.disc_re,
      `Degree.Curve.Ord.unit, `Degree.Curve.Good.inv_sin, `Degree.Curve.SS.angle,
      `Degree.lc_ge, `Degree.lc_pos, `Degree.dy_pos,
      `Degree.dy_ne, `Degree.dy_zero, `Degree.dy_one,
      `Degree.dy_scale, `Degree.dy_geom, `Degree.dy_mono,
      `Degree.dy_ge, `Degree.dy_mul, `Degree.dy_pow,
      `Degree.dy_div, `Degree.dy_inv, `Degree.dy_sqrt,
      `Degree.dy_log, `Degree.dy_summable, `Degree.dy_bounded,
      `Degree.carrier_mul, `Degree.norm_carrier, `Degree.carrier_ge_one,
      `Degree.tone_char, `Degree.tone_split, `Degree.tri_pos,
      `Degree.tri_complex, `Degree.tri_cos, `Degree.tri_step,
      `Degree.tri_char, `Degree.tri_sine, `Degree.block_size,
      `Degree.block_le, `Degree.block_log, `Degree.ord_subset,
      `Degree.dy_root, `Degree.dy_third, `Degree.dy_fourth,
      `Degree.CM.Points.nonzero, `Degree.CM.Points.disjoint, `Degree.CM.fits,
      `Degree.Fejer.expansion, `Degree.Fejer.gram, `Degree.Fejer.enlarge] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Degree.Fejer.dominate, `Degree.lucas_zero, `Degree.lucas_one,
      `Degree.lucas_step, `Degree.lucas_nonzero, `Degree.lucas_value,
      `Degree.Curve.Ord.harmonic, `Degree.Curve.Ord.second, `Degree.charE_modulate,
      `Degree.gap_cos, `Degree.shift_cos, `Degree.W_nonneg,
      `Degree.W_one, `Degree.W_sin, `Degree.Places.above,
      `Degree.Places.integral, `Degree.Places.integral_pair, `Degree.charE_traceZero,
      `Degree.Curve.SS.character, `Degree.Curve.SS.first, `Degree.WindowRate.edge,
      `Degree.WindowRate.eq, `Degree.WindowRate.split_lo, `Degree.WindowRate.split_hi,
      `Degree.WindowRate.edge_lo, `Degree.WindowRate.edge_hi, `Degree.WindowRate.cost,
      `Degree.WindowRate.length, `Degree.WindowRate.cost_square, `Degree.sine_mul_nat,
      `Degree.W_small, `Degree.fieldW_nonneg, `Degree.W_cover,
      `Degree.CM.stock_size, `Degree.CM.stock_charge, `Degree.CM.stock_total,
      `Degree.CM.Points.total, `Degree.cutoff_one, `Degree.cutoff_zero,
      `Degree.cutoff_init, `Degree.cutoff_nonneg, `Degree.cutoff_le,
      `Degree.weight_nonneg, `Degree.weight_le, `Degree.weight_low,
      `Degree.weight_high, `Degree.weight_mem, `Degree.weight_sum,
      `Degree.weight_hasSum, `Degree.Angles.Tests.shift, `Degree.Angles.exact_cost,
      `Degree.Angles.Tests.triangle, `Degree.Places.distinguish, `Degree.Places.roots,
      `Degree.rotation_independent, `Degree.open_half, `Degree.convex_half,
      `Degree.atom_entire, `Degree.atom_add, `Degree.atom_power,
      `Degree.atom_conj, `Degree.atom_exp_norm, `Degree.atom_norm,
      `Degree.atom_at, `Degree.atom_dy, `Degree.atom_deriv,
      `Degree.CM.Points.entry, `Degree.CM.log_dvd, `Degree.CM.Points.dvd,
      `Degree.CM.Points.logs, `Degree.Angles.even_cos, `Degree.Angles.Tests.mode] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Degree.Angles.Tests.spike, `Degree.Angles.Tests.supersingular, `Degree.tile_zero,
      `Degree.bands_sum, `Degree.bands_eq, `Degree.Angles.Tests.pair,
      `Degree.Angles.Tests.window, `Degree.Angles.Tests.line, `Degree.Angles.slice_cost,
      `Degree.Angles.Tests.row, `Degree.cost_nonneg, `Degree.cost_sum,
      `Degree.eTerm_bound, `Degree.anchorMass_nonneg, `Degree.anchor_bound,
      `Degree.CM.Points.weight, `Degree.compact_margin, `Degree.Normal.sum,
      `Degree.Normal.compact, `Degree.Normal.locally, `Degree.Normal.hol,
      `Degree.Panel.mem, `Degree.Panel.compact, `Degree.Panel.body_half,
      `Degree.Panel.conj_mem, `Degree.Panel.door_compact, `Degree.Panel.door_mem,
      `Degree.Panel.door_closed, `Degree.Panel.door_open, `Degree.Panel.safe_open,
      `Degree.Panel.safe_iff, `Degree.Panel.far, `Degree.Panel.door_covers,
      `Degree.Panel.door_convex, `Degree.sq_sum, `Degree.Angles.fold_signs,
      `Degree.Angles.Tests.field_row, `Degree.grid_sum, `Degree.weak_nn,
      `Degree.weak_sum, `Degree.strong_nn, `Degree.Panel.zone_open,
      `Degree.Panel.zone_mem, `Degree.Panel.way_in, `Degree.Panel.passage,
      `Degree.CM.Points.real_cost, `Degree.CM.Points.thin, `Degree.CM.CurveCharge,
      `Degree.level_linear, `Degree.height_ge, `Degree.height_pos,
      `Degree.gamma_scale, `Degree.arch_bound, `Degree.CM.near_small,
      `Degree.CM.log_pay, `Degree.CM.pay, `Degree.CM.Points.close,
      `Degree.Angles.Tests.packet, `Degree.Angles.Tests.major, `Degree.Angles.Tests.piece,
      `Degree.strong_sum, `Degree.harmonic_cut, `Degree.atom_weak,
      `Degree.atom_strong, `Degree.higher_pair, `Degree.higher_size,
      `Degree.discard_size, `Degree.cell_entire, `Degree.logCell_cost,
      `Degree.full_cost, `Degree.drift_cost, `Degree.odd_cost] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Degree.ord_cost, `Degree.pieces, `Degree.Angles.Tests.translated,
      `Degree.positive_kernel, `Degree.resolvent, `Degree.P3.away,
      `Degree.P3.spectral, `Degree.full_normal, `Degree.drift_normal,
      `Degree.odd_normal, `Degree.ord_normal, `Degree.cell_identity,
      `Degree.drift_hol, `Degree.cell_series, `Degree.regular_euler,
      `Degree.spectral_cost, `Degree.strip_bound, `Degree.window_pos,
      `Degree.window_int, `Degree.window_lim, `Degree.line_int,
      `Degree.line_cost, `Degree.move_line, `Degree.atom_small,
      `Degree.drift_local, `Degree.drift_formula, `Degree.cell_real,
      `Degree.drift_pos, `Degree.Inverts.major, `Degree.Inverts.scalar,
      `Degree.Inverts.transfer, `Degree.Scalar.posL, `Degree.Scalar.bump_support,
      `Degree.Scalar.safe_pos, `Degree.Scalar.safe_exact, `Degree.Scalar.bump_smooth,
      `Degree.Scalar.safe_smooth, `Degree.Scalar.profile_smooth, `Degree.dy_slide,
      `Degree.smooth_all, `Degree.atom_uniform, `Degree.remove_pp,
      `Degree.remove_cost, `Degree.Scalar.factor_pos, `Degree.Scalar.factor_le,
      `Degree.Scalar.dilation, `Degree.Scalar.sample_bump, `Degree.Scalar.denominator,
      `Degree.Scalar.log_scale, `Degree.Scalar.sample, `Degree.smooth_prime,
      `Degree.height_bound, `Degree.dim_bound, `Degree.SmoothPrime.capped,
      `Degree.Scalar.smooth_test, `Degree.Scalar.deriv_uncurry, `Degree.Scalar.smooth_iter,
      `Degree.Scalar.smooth_single, `Degree.Scalar.away, `Degree.Scalar.iter_support,
      `Degree.Scalar.test_int, `Degree.good_mass, `Degree.first_zero,
      `Degree.SmoothPrime.tests, `Degree.SmoothPrime.spike, `Degree.Scalar.box_compact,
      `Degree.Scalar.fourier_bound, `Degree.Scalar.osc_eval, `Degree.Scalar.osc_five,
      `Degree.field_sum, `Degree.SmoothPrime.field, `Degree.env_pos] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Degree.SmoothPrime.mass, `Degree.Scalar.twoPi_pos, `Degree.Scalar.test_ft_int,
      `Degree.Scalar.inversion, `Degree.first_split, `Degree.spike_bound,
      `Degree.far_major, `Degree.near_bound, `Degree.Scalar.transform_diff,
      `Degree.Scalar.vertical, `Degree.Scalar.entire, `Degree.tile_bound,
      `Degree.block_sqrt, `Degree.spike_sum, `Degree.body_nn,
      `Degree.body_square, `Degree.body_sum, `Degree.off_bound,
      `Degree.off_sum, `Degree.Scalar.shift_exp, `Degree.Scalar.integrand,
      `Degree.Scalar.unshift, `Degree.Scalar.formula, `Degree.SmoothPrime.normal,
      `Degree.ThinSS.normal, `Degree.first_entire, `Degree.ord_entire,
      `Degree.SmoothPrime.hol, `Degree.ThinSS.hol, `Degree.SmoothPrime.ord_sum,
      `Degree.SmoothPrime.split, `Degree.SmoothPrime.angular, `Degree.norm_add_sq,
      `Degree.budget_pos, `Degree.errors_nn, `Degree.root_cost,
      `Degree.far_cost, `Degree.Scalar.two_ranges, `Degree.Scalar.osc_bound,
      `Degree.Scalar.kernel_norm, `Degree.mellin, `Degree.trace_interval,
      `Degree.errors_scaled, `Degree.prime_wave_norm, `Degree.primary_germ,
      `Degree.deleted_normal, `Degree.Represents.restrict, `Degree.finite_zeros,
      `Degree.extract_factor, `Degree.raw_hol, `Degree.center_hol,
      `Degree.fixed_hol, `Degree.drift_symm, `Degree.fixed_symm,
      `Degree.raw_symm, `Degree.center_symm, `Degree.center_repr,
      `Degree.L_atom, `Degree.trivial_row, `Degree.regular_row,
      `Degree.scale_pos, `Degree.scale_sum, `Degree.scale_compare,
      `Degree.SmoothPrime.low, `Degree.block_rms, `Degree.ordWave_cost,
      `Degree.ord_to_cutoff, `Degree.ord_normal_main, `Degree.dim_top,
      `Degree.tannery, `Degree.norm_over, `Degree.first_crude] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Degree.prime_summable, `Degree.raw_germ, `Degree.raw_unique,
      `Degree.lag_nat, `Degree.Represents.step, `Degree.cosine_column,
      `Degree.subtract_factors, `Degree.mem_path, `Degree.same_lag,
      `Degree.lag_unique, `Degree.row_formula, `Degree.first_tiny,
      `Degree.costRatio_ge, `Degree.cell_crude, `Degree.higher_tiny,
      `Degree.reg_one, `Degree.reg_germ, `Degree.reg_ne,
      `Degree.reg_entire, `Degree.pole_identity, `Degree.reg_analytic,
      `Degree.zLog_analytic, `Degree.poles_on, `Degree.compact_error,
      `Degree.right_bound, `Degree.analytic_sum, `Degree.analytic_glue,
      `Degree.Panel.agree, `Degree.Panel.start, `Degree.neighbor_cases,
      `Degree.path_null, `Degree.path_invertible, `Degree.drift_limit,
      `Degree.raw_escapes, `Degree.grid_pos, `Degree.grid_lt,
      `Degree.pair_lt, `Degree.circle_pow, `Degree.circle_conj,
      `Degree.root_pow, `Degree.root_primitive, `Degree.mesh_mode,
      `Degree.Line.ceiling_ge, `Degree.Line.step_sign, `Degree.Line.index_pos,
      `Degree.Line.eval_pos, `Degree.Line.step_pos, `Degree.Line.step_formula,
      `Degree.Line.index_cap, `Degree.probe_nn, `Degree.log_saving,
      `Degree.probe_sum, `Degree.Panel.widen, `Degree.Panel.finite_gap,
      `Degree.Panel.continue_transform, `Degree.mesh_cross, `Degree.mesh_re,
      `Degree.mesh_extract, `Degree.Length.pos, `Degree.WindowRate.full,
      `Degree.least_bounds, `Degree.Frequent.liminf_pos, `Degree.Frequent.mono,
      `Degree.Law.sure_eval, `Degree.Law.fair_zero, `Degree.Law.blend_avg,
      `Degree.pad, `Degree.choices_convex, `Degree.evaluate_circle,
      `Degree.lift_hol, `Degree.slot_re, `Degree.slot_im] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Degree.continuous_slot, `Degree.gain_bound, `Degree.expansion_shift,
      `Degree.expansion_close, `Degree.Panel.view_at, `Degree.Panel.view_const,
      `Degree.Panel.view_congr, `Degree.Panel.view_add, `Degree.Panel.view_sub,
      `Degree.Panel.view_mul, `Degree.Panel.view_sum, `Degree.Panel.view_hol,
      `Degree.rim_nn, `Degree.rim_int, `Degree.half_circle,
      `Degree.inner_bound, `Degree.prefix_expansion, `Degree.prefix_probe,
      `Degree.segment_obstruction, `Degree.Law.weight_nn, `Degree.Law.total,
      `Degree.Law.factor, `Degree.Law.cross, `Degree.Law.choose_lt,
      `Degree.Law.bound, `Degree.Law.center, `Degree.separation,
      `Degree.dd_same, `Degree.dd_cont, `Degree.dd_hol,
      `Degree.Law.expand_square, `Degree.Law.diagonal, `Degree.Law.variance,
      `Degree.Panel.away, `Degree.Panel.kernel_cont, `Degree.Panel.num_hol,
      `Degree.Panel.cauchy_hol, `Degree.Panel.dd_view, `Degree.Panel.num_identity,
      `Degree.Panel.num_entire, `Degree.Panel.num_rescale, `Degree.Panel.eventually_away,
      `Degree.Panel.num_zero, `Degree.Panel.annihilate, `Degree.Panel.sweep_hol,
      `Degree.Panel.sweep_cont, `Degree.Panel.far_re, `Degree.Panel.sweep_poles,
      `Degree.Panel.interior, `Degree.iter_analytic, `Degree.Arena.compact,
      `Degree.Arena.inside, `Degree.Arena.visible_iff, `Degree.Arena.seen,
      `Degree.Arena.all_seen, `Degree.Arena.visible.add, `Degree.Arena.visible.sub,
      `Degree.Arena.visible.mul, `Degree.Arena.visible.sum, `Degree.Arena.read_germ,
      `Degree.Arena.read_add, `Degree.Arena.read_sub, `Degree.Arena.read_mul,
      `Degree.Arena.read_zero, `Degree.Arena.read_sum, `Degree.Arena.legal_read,
      `Degree.Arena.legal.add, `Degree.Arena.legal.sub, `Degree.Arena.legal_zero,
      `Degree.shrink_step, `Degree.shrink_all, `Degree.Arena.shift_hol] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Degree.Arena.pair_eval, `Degree.Arena.jets_hol, `Degree.Arena.front_test,
      `Degree.locally_order, `Degree.Arena.read_limit, `Degree.Arena.read_series,
      `Degree.RealGerm.reflect, `Degree.RealGerm.derivative, `Degree.RealGerm.iterated,
      `Degree.Arena.reflect_cont, `Degree.Arena.reflect_add, `Degree.Arena.reflect_scale,
      `Degree.Arena.reflect_read, `Degree.Arena.read_sq, `Degree.Arena.rims_exist,
      `Degree.Arena.column_normal, `Degree.Arena.column, `Degree.Arena.Rims.cost_pos,
      `Degree.Arena.Rims.rim_expect, `Degree.Arena.Rims.energy, `Degree.Arena.Rims.single,
      `Degree.lead_ne, `Degree.reciprocals, `Degree.pole_kernel,
      `Degree.approach_re, `Degree.approach_lim, `Degree.zeta_derivs,
      `Degree.u_limit, `Degree.place_limit, `Degree.power_limit,
      `Degree.test_residue, `Degree.test_jet, `Degree.Arena.cell_diff,
      `Degree.Arena.high_sum, `Degree.Arena.high_truncate, `Degree.Arena.slot_sum,
      `Degree.Arena.highest, `Degree.Arena.eliminate, `Degree.quiet_hol,
      `Degree.Quiet.sub, `Degree.Arena.support_test, `Degree.abel_bound,
      `Degree.eTerm_cost, `Degree.abel_normal, `Degree.abel_hol,
      `Degree.quiet_abel, `Degree.Arena.error_hol, `Degree.Arena.row_sum,
      `Degree.Boundary.Pulse.add, `Degree.Boundary.Pulse.mul, `Degree.Boundary.Pulse.force,
      `Degree.Boundary.ordinary_pulse, `Degree.Arena.row_null, `Degree.Arena.null_observers,
      `Degree.Boundary.unit_osc, `Degree.Boundary.slot_atom, `Degree.Boundary.unit_add,
      `Degree.Boundary.Direction.proj_le, `Degree.Boundary.Direction.wave_id, `Degree.Boundary.Direction.wave_size,
      `Degree.Boundary.Direction.leading_ne, `Degree.Boundary.zero_mode, `Degree.Boundary.term_shift,
      `Degree.Boundary.single_wave, `Degree.Boundary.two_waves, `Degree.Boundary.pair_nn,
      `Degree.Boundary.divergent, `Degree.Arena.aim_read, `Degree.Arena.aim_zero,
      `Degree.Arena.aim.add, `Degree.Arena.aim.sub, `Degree.Arena.polar_agree] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Degree.Arena.parts, `Degree.phase_cont, `Degree.offset_norm,
      `Degree.phase_bound, `Degree.offset_lag, `Degree.phase_zero,
      `Degree.turn_char, `Degree.response_zero, `Degree.response_mode,
      `Degree.response_bound, `Degree.Rotation.mode_norm, `Degree.Rotation.mode_add,
      `Degree.Rotation.mode_neg, `Degree.Rotation.mode_zero, `Degree.Rotation.mode_mul,
      `Degree.Rotation.mode_pow, `Degree.Rotation.mode_coord, `Degree.Arena.grid_mean,
      `Degree.Arena.pick_value, `Degree.Arena.pick_re, `Degree.Arena.pick_summable,
      `Degree.Rotation.mode_mem, `Degree.Rotation.waves_star, `Degree.Rotation.waves_mul,
      `Degree.Rotation.separates, `Degree.Rotation.approx, `Degree.band_mem,
      `Degree.band_join, `Degree.band_disjoint, `Degree.Arena.convex_density,
      `Degree.Arena.prescribed_band, `Degree.Rotation.independent, `Degree.Rotation.mode_sum,
      `Degree.Rotation.ripple, `Degree.Rotation.oscillation, `Degree.Arena.all_parts,
      `Degree.Arena.Rims.fee_pos, `Degree.Arena.Rims.batch, `Degree.Arena.basis_read,
      `Degree.Rotation.path_error, `Degree.Rotation.translation, `Degree.Rotation.translated_count,
      `Degree.Arena.Rims.packet_cost, `Degree.Rotation.mean_pos, `Degree.Rotation.count_cont,
      `Degree.Rotation.path_mean, `Degree.Rotation.weyl, `Degree.sum_tail,
      `Degree.patch_on, `Degree.patch_off, `Degree.Arena.Rims.eventually_small,
      `Degree.Arena.Rims.small.mono, `Degree.Depends.extend, `Degree.Depends.map,
      `Degree.Depends.pair, `Degree.Depends.sample, `Degree.Depends.continuous_restrict,
      `Degree.Depends.restrict_eq, `Degree.Depends.restrict_count, `Degree.Depends.stable,
      `Degree.Depends.positive, `Degree.weighted_sum_sq, `Degree.pool,
      `Degree.pool_tail, `Degree.Arena.grid_diff, `Degree.Arena.rounding,
      `Degree.Arena.rounded_band, `Degree.turn_harmonic, `Degree.Arena.harmonic_dep,
      `Degree.Arena.harmonic_eq, `Degree.centered_mesh, `Degree.Arena.middle_cost] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Degree.Random.int, `Degree.Random.constant, `Degree.Random.visits_cont,
      `Degree.Random.visits_mean, `Degree.Random.cylinder_weyl, `Degree.Random.mesh_bound,
      `Degree.Random.cs, `Degree.Arena.series_run, `Degree.Arena.run_energy,
      `Degree.Arena.far_one, `Degree.Arena.far_energy, `Degree.Random.overlap,
      `Degree.Random.recurrent, `Degree.Random.adjust_zero, `Degree.Random.adjust_cont,
      `Degree.Random.lapse_pos, `Degree.Random.lapse_zero, `Degree.Random.returns_ae,
      `Degree.visit_average, `Degree.visit_lower, `Degree.score_lower,
      `Degree.lift_score, `Degree.score_cap, `Degree.score_test,
      `Degree.count_score, `Degree.Random.beyond_lim, `Degree.Random.paired,
      `Degree.Arena.beam_cont, `Degree.Arena.middle_dep, `Degree.Arena.chosen_dep,
      `Degree.Arena.band_score, `Degree.Arena.aim.scale, `Degree.Arena.aim.real,
      `Degree.Arena.aim.sum, `Degree.Arena.harmonic_aim, `Degree.Arena.chosen_aim,
      `Degree.Arena.frame_aim, `Degree.Arena.block_cont, `Degree.Arena.random_square,
      `Degree.Arena.block_gain, `Degree.Holds.mono, `Degree.holds_above,
      `Degree.Arena.frame_dep, `Degree.Arena.fill, `Degree.Arena.fill_close,
      `Degree.Arena.random_norm_sum, `Degree.ae_series, `Degree.series_set,
      `Degree.Arena.regular_meas, `Degree.Arena.regular_full, `Degree.Arena.fix_head,
      `Degree.prefix_band, `Degree.Arena.prefix_sample, `Degree.Arena.middle_split,
      `Degree.tiles_hold, `Degree.tiles_tend, `Degree.Arena.block_prefix,
      `Degree.Arena.read_center, `Degree.Arena.decompose, `Degree.Arena.Head.higher,
      `Degree.Arena.preview_dep, `Degree.Arena.preview_eq, `Degree.Arena.harmonic_cost,
      `Degree.Arena.chord_sum, `Degree.Arena.preview_limit, `Degree.Arena.high_uniform,
      `Degree.Arena.preview_hit, `Degree.Arena.empirical_energy, `Degree.cis_displacement,
      `Degree.turn_displacement, `Degree.Arena.small_add, `Degree.Arena.Head.hit] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Degree.Arena.two_cutoffs, `Degree.Arena.uniform_run, `Degree.sum_error,
      `Degree.Arena.model_integrals, `Degree.Arena.expense_nn, `Degree.Arena.turn_expense,
      `Degree.start_step, `Degree.fits_step, `Degree.room,
      `Degree.start_run, `Degree.step_count, `Degree.reach,
      `Degree.full_windows, `Degree.Arena.attain, `Degree.Arena.empirical,
      `Degree.prev_index, `Degree.prev_big, `Degree.all_large,
      `Degree.Arena.along_step, `Degree.Arena.increment_diff, `Degree.Arena.inc_admissible,
      `Degree.Arena.separated, `Degree.Arena.penalty_nn, `Degree.Arena.penalty_sum,
      `Degree.Arena.higher_change, `Degree.Arena.lower_change, `Degree.Arena.model_change,
      `Degree.ratio_id, `Degree.ratio_hol, `Degree.Arena.correction_aim,
      `Degree.Arena.ratio_diff, `Degree.Arena.ratio_all, `Degree.Prescription.zero_slot,
      `Degree.Prescription.slot_conjugate, `Degree.Prescription.allowed, `Degree.atom_jet,
      `Degree.Panel.inhabited, `Degree.Prescription.translate, `Degree.Arena.peak,
      `Degree.Arena.reflect_sub, `Degree.Arena.preview_aim, `Degree.Arena.model_reflect,
      `Degree.Prescription.joint, `Degree.Prescription.ratios, `Degree.Boundary.backing,
      `Degree.Boundary.orient, `Degree.Boundary.atom_cartesian, `Degree.Boundary.scalar_amplitude,
      `Degree.Arena.Sight.emission, `Degree.Arena.norming, `Degree.Random.squeeze_slope,
      `Degree.Random.flick_deriv, `Degree.Arena.Channel.substantial_factor, `Degree.Arena.Channel.flick_eq,
      `Degree.Arena.Channel.quarter_shift, `Degree.Arena.Channel.supporting, `Degree.Arena.Channel.one_site,
      `Degree.Arena.Channel.sparse, `Degree.Arena.Channel.diffuse, `Degree.carrier_jump,
      `Degree.offset_jump, `Degree.Arena.deviation_lip, `Degree.Arena.diffuse_tuple,
      `Degree.Random.gate_lip, `Degree.Random.gate_range, `Degree.Random.gate_bound,
      `Degree.Random.gate_bracket, `Degree.Random.gate_limit, `Degree.Random.probability,
      `Degree.Random.speed, `Degree.exact_runs, `Degree.Arena.deviation_ae] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  for key in [`Degree.Arena.chance_runs, `Degree.count_step, `Degree.error_step,
      `Degree.exact_windows, `Degree.WindowLimit.transport, `Degree.WindowLimit.positive,
      `Degree.Prescription.matches_iff, `Degree.Prescription.center_iff, `Degree.Prescription.shifted_aim,
      `Degree.Prescription.ratio_iff, `Degree.Prescription.center_limit, `Degree.Prescription.ratio_limit,
      `Degree.Prescription.joint_exact, `Degree.Prescription.ratio_exact, `Degree.Random.measure_limit,
      `Degree.Random.measure_continuous, `Degree.Random.measure_all, `Degree.Arena.profile,
      `Degree.fraction_mono, `Degree.endpoints, `Degree.uniform_compact,
      `Degree.total_parity, `Degree.hits_mono, `Degree.law_all,
      `Degree.UniformLaw.at_radius, `Degree.Prescription.success_mono, `Degree.Prescription.nonpositive,
      `Degree.Prescription.uniform_law, `Degree.Prescription.center_profile, `Degree.Prescription.ratio_profile,
      `Degree.Prescription.shifted_length, `Degree.Prescription.shifted_bracket, `Degree.insert_hits,
      `Degree.shell, `Degree.Prescription.strict, `Degree.FullLaw.range,
      `Degree.Prescription.centered_law, `Degree.Prescription.ratios_law, `Degree.WindowLimit.least,
      `Degree.FullLaw.quantile, `Degree.FullLaw.bracket, `Degree.Article.zero_statement,
      `Degree.Article.zero_shift, `Degree.Article.omitted, `Degree.Article.degrees,
      `Degree.Article.event, `Degree.Article.normalization, `Degree.Article.branch,
      `Degree.Article.joint, `Degree.Article.joint_frequency, `Degree.Article.differences,
      `Degree.Article.difference_frequency, `Degree.Article.quantiles, `Degree.Article.drift_law,
      `Degree.Article.divergence, `Degree.Article.vertical, `Degree.Article.right] do
    let some (.thmInfo _) := decls[key]? | throw <| IO.userError s!"missing proof {key}"
    pure ()
  let task : Lean.CollectAxioms.M Unit := do
    for (name, _) in decls do
      Lean.CollectAxioms.collect name
  let (_, s) := (task.run verified).run {}
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  unless s.axioms.size == allowed.size && allowed.all s.axioms.contains do
    throw <| IO.userError s!"unexpected foundation list {s.axioms}"
  IO.println s!"Kernel replay OK for {modules.toList.length} modules, {decls.size} distinct declarations and {proofs} theorem entries. Exact repeats = {repeats}."
  IO.println "All replayed declarations together use [propext, Classical.choice, Quot.sound]."
