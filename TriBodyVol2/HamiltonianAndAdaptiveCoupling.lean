import TriBodyVol2.Core
import TriBodyVol2.CanonicalAndMomentum
import TriBodyVol2.BCHShadowAndNyquist
import TriBodyVol2.Yoshida6AndPermutation

namespace TriBodyVol2

/-- Eq. (1.4): Non-separable 1.5PN canonical velocity dq_i/dt = p_i/m_i + (K_ij x r_ij)/(m_i r_ij^3). -/
@[simp] def dqdt15PN {K : Type u} [Add K] [Sub K] [Mul K] [Inv K]
    (mi : K) (Kij rij pi : Vec3 K) (ir3 : K) : Vec3 K :=
  add3 (smul3 mi⁻¹ pi) (smul3 (mi⁻¹ * ir3) (cross3 Kij rij))

theorem spinOrbit_velocity_orthogonal_and_nonseparable {K : Type u} [Lean.Grind.Field K]
    (mi : K) (Kij rij pi : Vec3 K) (ir3 : K) :
    let shift := sub3 (dqdt15PN mi Kij rij pi ir3) (smul3 mi⁻¹ pi)
    dot3 rij shift = 0 ∧
    dot3 Kij shift = 0 ∧
    (mi ≠ 0 → ir3 ≠ 0 → cross3 Kij rij ≠ zero3 → shift ≠ zero3) := by
  refine ⟨by simp [dqdt15PN]; grind, by simp [dqdt15PN]; grind, ?_⟩
  intro hmi hir hcr hzero
  apply hcr
  have hfac : mi⁻¹ * ir3 ≠ 0 := by
    have hi : mi⁻¹ ≠ 0 := by grind
    exact field_mul_ne_zero hi hir
  have hx := congrArg Vec3.x hzero
  have hy := congrArg Vec3.y hzero
  have hz := congrArg Vec3.z hzero
  simp [dqdt15PN] at hx hy hz
  ext <;> simp <;> grind

@[simp] def hSOPair {R : Type u} [Add R] [Sub R] [Mul R]
    (Kij rij vij : Vec3 R) (ir3 : R) : R :=
  ir3 * dot3 Kij (cross3 rij vij)

@[simp] def hSSPair {R : Type u} [Add R] [Sub R] [Mul R] [OfNat R 3]
    (Si Sj rij : Vec3 R) (ir2 ir3 lss : R) : R :=
  lss * ir3 * ((3 : R) * (dot3 Si rij) * (dot3 Sj rij) * ir2 - dot3 Si Sj)

@[simp] def fSOPair {R : Type u} [Add R] [Sub R] [Mul R] [Neg R] [OfNat R 3]
    (Kij rij vij : Vec3 R) (ir3 ir5 : R) : Vec3 R :=
  add3 (neg3 (smul3 ir3 (cross3 vij Kij)))
    (smul3 ((3 : R) * dot3 Kij (cross3 rij vij) * ir5) rij)

@[simp] def fSSPair {R : Type u} [Add R] [Sub R] [Mul R] [OfNat R 3] [OfNat R 5]
    (Si Sj rij : Vec3 R) (ir2 ir5 lss : R) : Vec3 R :=
  let s1r := dot3 Si rij
  let s2r := dot3 Sj rij
  let s12 := dot3 Si Sj
  let rad := smul3 ((5 : R) * s1r * s2r * ir2 - s12) rij
  let crs := add3 (smul3 s2r Si) (smul3 s1r Sj)
  smul3 ((3 : R) * lss * ir5) (sub3 rad crs)

theorem hso_euler_p_homogeneous {K : Type u} [Lean.Grind.Field K]
    (m1 m2 : K) (K12 r p1 p2 : Vec3 K) (ir3 : K) :
    let dqso1 := smul3 (m1⁻¹ * ir3) (cross3 K12 r)
    let dqso2 := smul3 (-(m2⁻¹ * ir3)) (cross3 K12 r)
    let v12 := sub3 (smul3 m1⁻¹ p1) (smul3 m2⁻¹ p2)
    dot3 p1 dqso1 + dot3 p2 dqso2 = hSOPair K12 r v12 ir3 := by
  simp [hSOPair]; grind

theorem hso_euler_r_virial {R : Type u} [Lean.Grind.CommRing R]
    (K12 r v : Vec3 R) (ir3 ir5 : R) (hr : dot3 r r * ir5 = ir3) :
    dot3 r (fSOPair K12 r v ir3 ir5) = 2 * hSOPair K12 r v ir3 := by
  simp only [fSOPair, hSOPair, dot3, cross3, add3, neg3, smul3] at hr ⊢
  grind

theorem hss_euler_r_virial {R : Type u} [Lean.Grind.CommRing R]
    (S1 S2 r : Vec3 R) (ir2 ir3 ir5 lss : R)
    (hr2 : dot3 r r * ir2 = 1) (hir : ir3 * ir2 = ir5) :
    dot3 r (fSSPair S1 S2 r ir2 ir5 lss) = 3 * hSSPair S1 S2 r ir2 ir3 lss := by
  have hr5 : dot3 r r * ir5 = ir3 := by
    calc
      dot3 r r * ir5 = dot3 r r * (ir3 * ir2) := by rw [hir]
      _ = (dot3 r r * ir2) * ir3 := by grind
      _ = ir3 := by rw [hr2]; grind
  simp only [fSSPair, hSSPair, dot3, add3, sub3, smul3] at hr2 hr5 ⊢
  grind

theorem exact_canonical_gradient_15pn_2pn {R : Type u} [Lean.Grind.CommRing R]
    (G m1 m2 lss : R) (K12 S1 S2 r v dr dv : Vec3 R)
    (ir2 ir3 ir5 ir7 : R)
    (hr2 : dot3 r r * ir2 = 1) (hir5 : ir3 * ir2 = ir5) (hir7 : ir5 * ir2 = ir7) :
    let dHNewt := (G * m1 * m2) * (dot3 r dr * ir3)
    let dHSO_r := (-(3 : R) * dot3 r dr * ir5) * dot3 K12 (cross3 r v) +
        ir3 * dot3 K12 (cross3 dr v)
    let dHSO_v := ir3 * dot3 K12 (cross3 r dv)
    let s1r := dot3 S1 r; let s2r := dot3 S2 r; let s12 := dot3 S1 S2
    let dHSS := lss * (-(5 : R) * dot3 r dr * ir7) * ((3 : R) * s1r * s2r - s12 * dot3 r r) +
        lss * ir5 * ((3 : R) * (dot3 S1 dr * s2r + s1r * dot3 S2 dr) -
          (2 : R) * s12 * dot3 r dr)
    let F12 := pairForce15PN2PN G m1 m2 K12 S1 S2 r v ir2 ir3 ir5 lss
    dHNewt + dHSO_r + dHSS = dot3 dr (neg3 F12) ∧
    dHSO_v = dot3 dv (smul3 ir3 (cross3 K12 r)) := by
  have hr7 : dot3 r r * ir7 = ir5 := by
    calc
      dot3 r r * ir7 = dot3 r r * (ir5 * ir2) := by rw [hir7]
      _ = (dot3 r r * ir2) * ir5 := by grind
      _ = ir5 := by rw [hr2]; grind
  refine ⟨?_, by simp [dot3, cross3, smul3]; grind⟩
  simp only [pairForce15PN2PN, dot3, cross3, add3, sub3, neg3, smul3] at hr2 hir5 hir7 hr7 ⊢
  grind

private theorem cross3_pair_diff {R : Type u} [Lean.Grind.CommRing R] (q1 q2 F : Vec3 R) :
    add3 (cross3 q1 F) (cross3 q2 (neg3 F)) = cross3 (sub3 q1 q2) F := by
  ext <;> simp <;> grind

private theorem cross3_add_smul_self {R : Type u} [Lean.Grind.CommRing R] (a p : Vec3 R) (c : R) :
    cross3 (add3 (smul3 c p) a) p = cross3 a p := by
  ext <;> simp <;> grind

private theorem cross3_pair_force_cancel {R : Type u} [Lean.Grind.CommRing R]
    (G m1 m2 lss : R) (K12 S1 S2 r v : Vec3 R) (ir2 ir3 ir5 : R) :
    cross3 r (pairForce15PN2PN G m1 m2 K12 S1 S2 r v ir2 ir3 ir5 lss) =
      cross3 r (add3 (neg3 (smul3 ir3 (cross3 v K12)))
        (smul3 (-(3 : R) * lss * ir5) (add3 (smul3 (dot3 S2 r) S1) (smul3 (dot3 S1 r) S2)))) := by
  simp only [pairForce15PN2PN]
  ext <;> simp <;> grind

theorem pair_angular_momentum_torque {K : Type u} [Lean.Grind.Field K]
    (G m1 m2 lss : K) (K12 S1 S2 q1 q2 p1 p2 : Vec3 K) (ir2 ir3 ir5 : K) :
    let r := sub3 q1 q2
    let v := sub3 (smul3 m1⁻¹ p1) (smul3 m2⁻¹ p2)
    let F12 := pairForce15PN2PN G m1 m2 K12 S1 S2 r v ir2 ir3 ir5 lss
    let dq1 := dqdt15PN m1 K12 r p1 ir3
    let dq2 := dqdt15PN m2 K12 (neg3 r) p2 ir3
    let torque := add3 (add3 (cross3 dq1 p1) (cross3 dq2 p2))
      (add3 (cross3 q1 F12) (cross3 q2 (neg3 F12)))
    let soForceT := neg3 (smul3 ir3 (cross3 v K12))
    let ssForceT := smul3 (-(3 : K) * lss * ir5)
      (add3 (smul3 (dot3 S2 r) S1) (smul3 (dot3 S1 r) S2))
    torque = add3 (add3 (cross3 (smul3 (m1⁻¹ * ir3) (cross3 K12 r)) p1)
                        (cross3 (smul3 (-(m2⁻¹ * ir3)) (cross3 K12 r)) p2))
                  (cross3 r (add3 soForceT ssForceT)) := by
  dsimp only [dqdt15PN]
  rw [cross3_pair_diff, cross3_add_smul_self, cross3_add_smul_self]
  have hneg : cross3 K12 (neg3 (sub3 q1 q2)) = neg3 (cross3 K12 (sub3 q1 q2)) := by
    ext <;> simp <;> grind
  have hsmul : smul3 (m2⁻¹ * ir3) (neg3 (cross3 K12 (sub3 q1 q2))) =
      smul3 (-(m2⁻¹ * ir3)) (cross3 K12 (sub3 q1 q2)) := by
    ext <;> simp <;> grind
  rw [hneg, hsmul, cross3_pair_force_cancel]

@[simp] def rFloor (s : Rat) : Rat := if (1 / 100 : Rat) ≤ s then s else (1 / 100 : Rat)
@[simp] def minRat (a b : Rat) : Rat := if a ≤ b then a else b
@[simp] def maxRat (a b : Rat) : Rat := if a ≤ b then b else a

theorem smooth_radial_floor_bound (s : Rat) :
    (1 / 100 : Rat) ≤ rFloor s ∧ (1 / 2 : Rat) < rFloor s + (1 / 2 : Rat) := by
  by_cases h : (1 / 100 : Rat) ≤ s <;> simp [rFloor, h] <;> grind

@[simp] def adaptiveOmega (omRaw dt : Rat) : Rat :=
  minRat 2500 (minRat ((189999 / 100000 : Rat) / maxRat (1 / 100000 : Rat) dt) omRaw)

private theorem minRat_le_left (a b : Rat) : minRat a b ≤ a := by
  by_cases h : a ≤ b <;> simp [minRat, h] <;> grind

private theorem minRat_le_right (a b : Rat) : minRat a b ≤ b := by
  by_cases h : a ≤ b <;> simp [minRat, h] <;> grind

theorem adaptive_omega_cfl_bounds (omRaw dt : Rat) (hdt : (1 / 100000 : Rat) ≤ dt) :
    adaptiveOmega omRaw dt ≤ 2500 ∧
    adaptiveOmega omRaw dt * dt ≤ (189999 / 100000 : Rat) ∧
    adaptiveOmega omRaw dt * dt < 2 := by
  have hmax : maxRat (1 / 100000 : Rat) dt = dt := by simp [maxRat, hdt]
  have hcap : adaptiveOmega omRaw dt ≤ 2500 := by
    dsimp only [adaptiveOmega]; exact minRat_le_left _ _
  have hcfl_om : adaptiveOmega omRaw dt ≤ (189999 / 100000 : Rat) / dt := by
    dsimp only [adaptiveOmega]
    rw [hmax]
    have h1 := minRat_le_right (2500 : Rat) (minRat ((189999 / 100000 : Rat) / dt) omRaw)
    have h2 := minRat_le_left ((189999 / 100000 : Rat) / dt) omRaw
    grind
  have hdt_nn : (0 : Rat) ≤ dt := by grind
  have hne : dt ≠ 0 := by grind
  have hm := Rat.mul_le_mul_of_nonneg_right hcfl_om hdt_nn
  have hcancel : ((189999 / 100000 : Rat) / dt) * dt = (189999 / 100000 : Rat) := by grind
  rw [hcancel] at hm
  exact ⟨hcap, hm, by grind⟩

theorem substep_nyquist_guarantee (om dt : Rat) (n : Int)
    (hom : 0 ≤ om) (hdt : 0 < dt) (hn : 1 ≤ n)
    (hceil : om * dt ≤ (2 / 25 : Rat) * (n : Rat)) :
    om * (dt / (n : Rat)) ≤ (2 / 25 : Rat) ∧
    (om * (dt / (n : Rat))) * (om * (dt / (n : Rat))) ≤ (4 / 625 : Rat) := by
  have hn_pos : (0 : Rat) < (n : Rat) := intCast_lt_cast (by grind : 0 < n)
  have hn_ne : (n : Rat) ≠ 0 := by grind
  have hdiv : om * (dt / (n : Rat)) ≤ (2 / 25 : Rat) := by
    have hm := Rat.mul_le_mul_of_nonneg_right hceil (by have := Rat.inv_pos.mpr hn_pos; grind : 0 ≤ (n : Rat)⁻¹)
    have hl : (om * dt) * (n : Rat)⁻¹ = om * (dt / (n : Rat)) := by grind
    have hr : ((2 / 25 : Rat) * (n : Rat)) * (n : Rat)⁻¹ = (2 / 25 : Rat) := by grind
    rw [hl, hr] at hm
    exact hm
  have hnn : 0 ≤ om * (dt / (n : Rat)) :=
    Rat.mul_nonneg hom (Rat.mul_nonneg (by grind : 0 ≤ dt) (by have := Rat.inv_pos.mpr hn_pos; grind : 0 ≤ (n : Rat)⁻¹))
  exact ⟨hdiv, (nyquist_substep_bound _ hnn hdiv).1⟩

theorem production_50step_omega_and_nsub_certified :
    let omRaw : Rat := 100 * (1 + (5 / 2) * ((12 : Rat) / (3 + 1 / 2)) * ((12 : Rat) / (3 + 1 / 2)))
    3038 < omRaw ∧
    adaptiveOmega omRaw (1 / 50) = (189999 / 2000 : Rat) ∧
    (189999 / 2000 : Rat) * ((1 / 50 : Rat) / 24) ≤ (2 / 25 : Rat) ∧
    (2 / 25 : Rat) < (189999 / 2000 : Rat) * ((1 / 50 : Rat) / 23) := by
  decide +kernel

end TriBodyVol2
