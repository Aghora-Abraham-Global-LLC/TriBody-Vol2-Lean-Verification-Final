import Lean

open Lean

private def targets : List (String × Name) :=
  [ ("IVV-TB2-06", `TriBodyVol2.absRat_lt_of_bounds)
  , ("IVV-TB2-06", `TriBodyVol2.absRat_gt_of_lt_neg)
  , ("IVV-TB2-06", `TriBodyVol2.absRat_gt_of_gt)
  , ("IVV-TB2-06", `TriBodyVol2.twoSum_algebraic)
  , ("IVV-TB2-06", `TriBodyVol2.twoProd_algebraic)
  , ("IVV-TB2-06", `TriBodyVol2.rat_div_le_of_mul_le)
  , ("IVV-TB2-06", `TriBodyVol2.rat_mul_le_mul)
  , ("IVV-TB2-06", `TriBodyVol2.field_mul_ne_zero)
  , ("IVV-PNT-TB2-02", `TriBodyVol2.kij_symmetric_all_masses)
  , ("IVV-PNT-TB2-02", `TriBodyVol2.pairwise_force_15pn_2pn_antisymmetric)
  , ("IVV-PNT-TB2-02", `TriBodyVol2.sumRange_add)
  , ("IVV-PNT-TB2-02", `TriBodyVol2.sumRange_neg)
  , ("IVV-PNT-TB2-02", `TriBodyVol2.sumRange_congr)
  , ("IVV-PNT-TB2-02", `TriBodyVol2.sumPairs1_antisym)
  , ("IVV-PNT-TB2-02", `TriBodyVol2.momentum_conservation_all_n)
  , ("IVV-PNT-TB2-02", `TriBodyVol2.momentum_conservation_3body_unequal_mass)
  , ("IVV-TB2-05", `TriBodyVol2.fl_001_003_rounding_opposition)
  , ("IVV-PNT-TB2-01", `TriBodyVol2.si_darboux_canonical_equivalence)
  , ("IVV-TB2-03", `TriBodyVol2.tao_diagonal_projection_2h)
  , ("IVV-TB2-03", `TriBodyVol2.midpoint_involution)
  , ("IVV-TB2-02", `TriBodyVol2.omega_rotation_mat2_det_and_inv)
  , ("IVV-TB2-02", `TriBodyVol2.phiC_com_invariant)
  , ("IVV-TB2-02", `TriBodyVol2.phiC_transverse_norm_invariant)
  , ("IVV-TB2-02", `TriBodyVol2.phiC_reversible)
  , ("IVV-TB2-03", `TriBodyVol2.phiC_diag_fixed)
  , ("IVV-TB2-03", `TriBodyVol2.strang2Step_reversible)
  , ("IVV-TB2-03", `TriBodyVol2.composeSym_append)
  , ("IVV-TB2-03", `TriBodyVol2.composeSym_reverse_cancel)
  , ("IVV-TB2-03", `TriBodyVol2.composeSym_palindromic_reversible)
  , ("IVV-TB2-03", `TriBodyVol2.tao_extended_midpoint_reversibility)
  , ("IVV-TB2-03", `TriBodyVol2.strang2Picard_preserves_diag)
  , ("IVV-TB2-03", `TriBodyVol2.composeSym_preserves_diag)
  , ("IVV-TB2-03", `TriBodyVol2.manifold_projection_parity_contract)
  , ("IVV-TB2-04", `TriBodyVol2.eq33_5factor_bch_exact)
  , ("IVV-TB2-04", `TriBodyVol2.ternary_bch_gamma5_factor)
  , ("IVV-TB2-04", `TriBodyVol2.nyquist_substep_bound)
  , ("IVV-TB2-04", `TriBodyVol2.cfl_omega_bound)
  , ("IVV-TB2-04", `TriBodyVol2.permutation_invariance_power_sums)
  , ("IVV-TB2-04", `TriBodyVol2.gamma5_nested_accumulation)
  , ("IVV-TB2-01", `TriBodyVol2.intCast_lt_cast)
  , ("IVV-TB2-01", `TriBodyVol2.rat_div_lt_of_int_lt)
  , ("IVV-TB2-01", `TriBodyVol2.rat_lt_div_of_int_lt)
  , ("IVV-TB2-01", `TriBodyVol2.rat_abs_lt_of_int_bounds)
  , ("IVV-TB2-01", `TriBodyVol2.solA_d106_certified_power_sums_and_gamma5)
  , ("IVV-TB2-01", `TriBodyVol2.solA_lit_d106_certified)
  , ("IVV-TB2-04", `TriBodyVol2.bch_substep_commutator_decay)
  , ("IVV-TB2-04", `TriBodyVol2.mul5_assoc)
  , ("IVV-TB2-04", `TriBodyVol2.mul5_7_reassoc)
  , ("IVV-TB2-04", `TriBodyVol2.exp5_gen5b_eq)
  , ("IVV-TB2-04", `TriBodyVol2.log5_exp5Gen_eq)
  , ("IVV-TB2-04", `TriBodyVol2.mul5_exp5Gen_sym3)
  , ("IVV-TB2-04", `TriBodyVol2.sym3_bch_deg5)
  , ("IVV-TB2-04", `TriBodyVol2.yoshida6_7factor_bch_deg5)
  , ("IVV-TB2-04", `TriBodyVol2.yoshida6_order5_residual_iff_gamma5)
  , ("IVV-TB2-03", `TriBodyVol2.spinOrbit_velocity_orthogonal_and_nonseparable)
  , ("IVV-TB2-05", `TriBodyVol2.hso_euler_p_homogeneous)
  , ("IVV-TB2-05", `TriBodyVol2.hso_euler_r_virial)
  , ("IVV-TB2-05", `TriBodyVol2.hss_euler_r_virial)
  , ("IVV-TB2-05", `TriBodyVol2.exact_canonical_gradient_15pn_2pn)
  , ("IVV-PNT-TB2-02", `TriBodyVol2.pair_angular_momentum_torque)
  , ("IVV-TB2-04", `TriBodyVol2.smooth_radial_floor_bound)
  , ("IVV-TB2-04", `TriBodyVol2.adaptive_omega_cfl_bounds)
  , ("IVV-TB2-04", `TriBodyVol2.substep_nyquist_guarantee)
  , ("IVV-TB2-05", `TriBodyVol2.production_50step_omega_and_nsub_certified)
  , ("IVV-TB2-01", `TriBodyVol2.yoshida4_exact_order_and_5th_nonvanishing)
  , ("IVV-TB2-01", `TriBodyVol2.cbrt2_106bit_yoshida4_certified)
  , ("IVV-TB2-02", `TriBodyVol2.double_angle_preserves_circle)
  , ("IVV-TB2-02", `TriBodyVol2.sincos_normalize_unit_circle)
  , ("IVV-TB2-02", `TriBodyVol2.quadrant_maps_preserve_unit_circle)
  , ("IVV-TB2-02", `TriBodyVol2.sincos_taylor_deg15_remainder_certified)
  , ("IVV-TB2-02", `TriBodyVol2.pythagorean_rational_rotation_exact)
  , ("IVV-TB2-06", `TriBodyVol2.veltkamp_eft_check10_certified)
  , ("IVV-PNT-TB2-01", `TriBodyVol2.pnt_bcrs_87sr_chronometric_audit)
  , ("IVV-TB2-05", `TriBodyVol2.bch_step_collapse_gains_certified)
  , ("IVV-TB2-06", `TriBodyVol2.equal_mass_k_fac_7_over_80)
  , ("IVV-TB2-05", `TriBodyVol2.q_to_d106_coupling_parity)
  , ("IVV-TB2-03", `TriBodyVol2.relSeq_append)
  , ("IVV-TB2-03", `TriBodyVol2.relSeq_reverse_involution)
  , ("IVV-TB2-03", `TriBodyVol2.tao_s6_relational_midpoint_involution)
  , ("IVV-TB2-05", `TriBodyVol2.bch_5point_regression_exact_slopes)
  ]

private def jsonRow (gate : String) (nm : Name) (axs : List Name) : String :=
  let axStr := String.intercalate ", " (axs.map fun a => "\"" ++ a.toString ++ "\"")
  "    {\"gate\": \"" ++ gate ++ "\", \"theorem\": \"" ++ nm.toString ++
  "\", \"status\": \"KERNEL_ONLY\", \"axioms\": [" ++ axStr ++ "]}"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `TriBodyVol2 }] {}
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut rows : List String := []
  let mut passed : Nat := 0
  for (gate, nm) in targets do
    let some _ := env.find? nm
      | throw <| IO.userError ("MISSING THEOREM: " ++ nm.toString)
    let (axioms, _) ← ((Lean.collectAxioms nm : CoreM (Array Name))).toIO
      { fileName := "TriBodyVol2Audit.lean", fileMap := FileMap.ofString "" } { env := env }
    for ax in axioms do
      if !(ax ∈ allowed) then
        throw <| IO.userError ("FORBIDDEN AXIOM " ++ ax.toString ++ " in " ++ nm.toString)
    rows := rows ++ [jsonRow gate nm axioms.toList]
    passed := passed + 1
    IO.println s!"PASS [{gate}] {nm} : axioms = {axioms.toList}"
  IO.FS.createDirAll "generated"
  let body := String.intercalate ",\n" rows
  let manifest :=
    "{\n" ++
    "  \"archive\": \"TriBody-Vol2-Lean-Verification-Final\",\n" ++
    "  \"lean_version\": \"4.36.0\",\n" ++
    "  \"preprint_doi\": \"10.5281/zenodo.24913121\",\n" ++
    "  \"software_doi\": \"10.5281/zenodo.24934921\",\n" ++
    "  \"audited_count\": " ++ toString passed ++ ",\n" ++
    "  \"total_targets\": " ++ toString targets.length ++ ",\n" ++
    "  \"kernel_only\": true,\n" ++
    "  \"theorems\": [\n" ++ body ++ "\n  ]\n}\n"
  IO.FS.writeFile "generated/proof-manifest.json" manifest
  IO.println ("VERIFIED " ++ toString passed ++ "/" ++ toString targets.length ++ " TriBodyVol2 KERNEL_ONLY -> generated/proof-manifest.json")
