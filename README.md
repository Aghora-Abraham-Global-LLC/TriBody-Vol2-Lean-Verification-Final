# TriBody Special Series Vol. II - Lean 4.36.0 Formal Verification Archive

Mathlib-free Lean 4.36.0 / Lake 5.0 (`TriBodyVol2` + `TriBodyVol2Audit`) 100% standalone formal verification archive for *TriBody Celestial Mechanics Special Series - Volume II: Extended Phase-Space BCH Shadow Hamiltonians and Step-Collapse Scaling* (`v1.5-Quad-Ratified-Final`):

- **Preprint DOI:** https://doi.org/10.5281/zenodo.24913121
- **Companion Software DOI:** https://doi.org/10.5281/zenodo.24934921
- **Upstream Vol. I Lean Archive:** https://doi.org/10.5281/zenodo.24915900
- **Archive Role:** 100% standalone Lean 4.36.0 verification repository (zero Mathlib and zero cross-volume dependencies).
- **Kernel Audit:** **80 / 80 audited `TriBodyVol2` theorems (`KERNEL_ONLY`, 0 `sorry`, 0 `SAT_LRAT_CERT`, 0 `native_decide`).**

## Three Core Paper Contracts (Table 6.2)

1. `TriBodyVol2.tao_extended_midpoint_reversibility` (`TriBodyVol2.MidpointAndManifold`)
2. `TriBodyVol2.bch_substep_commutator_decay` (`TriBodyVol2.Yoshida6AndPermutation`)
3. `TriBodyVol2.manifold_projection_parity_contract` (`TriBodyVol2.MidpointAndManifold`)

## Modules (9 Submodules + Audit)

- `TriBodyVol2.Core`: `Vec3`, `Mat2`, `DD`, `absRat`, algebraic Knuth `twoSum_algebraic` and Dekker `twoProd_algebraic`, rational and field core helpers.
- `TriBodyVol2.CanonicalAndMomentum`: `spinOrbitK`, `kij_symmetric_all_masses`, `pairForce15PN2PN`, `pairwise_force_15pn_2pn_antisymmetric`, `momentum_conservation_all_n`, `momentum_conservation_3body_unequal_mass`, `fl_001_003_rounding_opposition` (`3*fl(0.01) - fl(0.03) = 2^-49`), `si_darboux_canonical_equivalence`, `tao_diagonal_projection_2h` (`Hbar|_{M_diag} = 2H`).
- `TriBodyVol2.MidpointAndManifold`: `midpoint_involution`, `omega_rotation_mat2_det_and_inv`, `phiC_com_invariant`, `phiC_transverse_norm_invariant`, `phiC_reversible`, `phiC_diag_fixed`, `strang2Step_reversible`, `composeSym_palindromic_reversible`, `tao_extended_midpoint_reversibility`, `strang2Picard_preserves_diag`, `composeSym_preserves_diag`, `manifold_projection_parity_contract`.
- `TriBodyVol2.BCHShadowAndNyquist`: 96-scaled degree-3 tensor free algebra `Q<A,B,C>` (`eq33_5factor_bch_exact` verifying Eq. 3.3 and refuting legacy sign defect), `ternary_bch_gamma5_factor`, `nyquist_substep_bound` (`r <= 2/25 => r^2 <= 4/625`), `cfl_omega_bound` (`omega * dt <= 1.89999 < 2`).
- `TriBodyVol2.Yoshida6AndPermutation`: `permutation_invariance_power_sums` across `S_3`, `gamma5_nested_accumulation`, kernel-certified 106-bit Solution A bounds `solA_d106_certified_power_sums_and_gamma5` (`sum1 = 1`, `|sum3| < 9e-33`, `|sum5| < 4e-32`, `|Gamma_5| < 9e-34` canonical vs sharp nonzero intervals across all 5 non-canonical permutations), `solA_lit_d106_certified`, `bch_substep_commutator_decay`.
- `TriBodyVol2.Degree5BCHFreeAlgebra`: graded free associative algebra `Q<L,C3,C5>` (`WAlg5`), `mul5_assoc`, `sym3_bch_deg5`, universal symbolic 7-factor proof `yoshida6_7factor_bch_deg5` and `yoshida6_order5_residual_iff_gamma5`.
- `TriBodyVol2.HamiltonianAndAdaptiveCoupling`: `spinOrbit_velocity_orthogonal_and_nonseparable`, `hso_euler_p_homogeneous`, `hso_euler_r_virial`, `hss_euler_r_virial`, `exact_canonical_gradient_15pn_2pn`, `pair_angular_momentum_torque`, `smooth_radial_floor_bound`, `adaptive_omega_cfl_bounds`, `substep_nyquist_guarantee`, `production_50step_omega_and_nsub_certified` (`omega = 94.9995`, minimal `n_sub = 24`).
- `TriBodyVol2.Yoshida4TrigEFTAndPNT`: `yoshida4_exact_order_and_5th_nonvanishing`, `cbrt2_106bit_yoshida4_certified`, `double_angle_preserves_circle`, `sincos_normalize_unit_circle`, `quadrant_maps_preserve_unit_circle`, `sincos_taylor_deg15_remainder_certified` (`< 2^-110 < 2^-106`), `pythagorean_rational_rotation_exact`, Check 10 IEEE-754 EFT exactness `veltkamp_eft_check10_certified`, Table 6.3 BCRS/`87Sr` margins `pnt_bcrs_87sr_chronometric_audit`, `bch_step_collapse_gains_certified`.
- `TriBodyVol2.RelationalSymplecticAndParity`: `equal_mass_k_fac_7_over_80`, `q_to_d106_coupling_parity`, relational midpoint involution `tao_s6_relational_midpoint_involution`, and `bch_5point_regression_exact_slopes`.
- `TriBodyVol2Audit` (`tribody_vol2_audit`): Lake executable auditing all 80 `TriBodyVol2` theorems via `Lean.collectAxioms` into `generated/proof-manifest.json`.

## Formal Scope (Strict Scope Boundary)

- **Proven in Mathlib-Free Lean 4.36.0 (`KERNEL_ONLY`):** Non-separable 1.5PN/2PN canonical gradient & Euler virials, arbitrary-N and N=3 unequal-mass linear momentum conservation (`dP/dt = 0`), orbital spin-torque identity, SI Darboux equivalence, `Hbar|_{M_diag} = 2H`, finite-`m` diagonal manifold parity, functional & relational implicit-midpoint `S_6` reversibility, `SO(2)` `sinCosDD` unitarity & degree-15/14 Taylor remainder bounds, Eq. (3.3) 5-factor BCH free algebra, universal symbolic degree-5 non-commutative Theorem 4.1 (`Q<L,C3,C5>`), 106-bit `DD_CBRT2` Yoshida-4 & Solution A Yoshida-6 `S_3` permutation certification, `3*fl(0.01) - fl(0.03)` vs `Q->D106` parity, Check 10 IEEE-754 EFT exactness, adaptive CFL & `n_sub = 24` Nyquist bounds, and Table 6.3 BCRS/`87Sr` clock margins.
- **Outside Lean Scope (Verified Classically & Numerically):** Continuous Banach fixed-point convergence of implicit midpoint collocation on `T*R^{6N}`, continuous 5-point and 50-step `Float64x2` ODE trajectory propagation (`verify_tb_vol2.py` and Companion Software DOI `10.5281/zenodo.24934921`), continuous Floquet convergence near `omega * dt_sub = pi/2`, and full runtime `Float64x2` execution.
- **OPSEC / IP Governance:** Public CC-BY-4.0 formal verification artifacts only; proprietary production applets and internal operational scripts remain excluded.

## Build & Verify

    lake build && lake exe tribody_vol2_audit && lake env leanchecker -v TriBodyVol2
    sha256sum -c SHA256SUMS
# TriBody-Vol2-Lean-Verification-Final
