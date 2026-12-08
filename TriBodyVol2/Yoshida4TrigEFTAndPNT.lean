import TriBodyVol2.Core
import TriBodyVol2.CanonicalAndMomentum
import TriBodyVol2.Yoshida6AndPermutation

namespace TriBodyVol2

/-- Algebraic Yoshida-4 order annihilation and 5th-order non-vanishing over any field. -/
theorem yoshida4_exact_order_and_5th_nonvanishing {K : Type u} [Lean.Grind.Field K]
    (a : K) (ha3 : a * a * a = 2) (h2a : (2 : K) - a ≠ 0)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    let w1 := ((2 : K) - a)⁻¹
    let w0 := (1 : K) - (2 : K) * w1
    w0 = -a * w1 ∧
    (2 : K) * w1 + w0 = 1 ∧
    (2 : K) * (w1 * w1 * w1) + w0 * w0 * w0 = 0 ∧
    (2 : K) * p5 w1 + p5 w0 = (2 : K) * p5 w1 * ((1 : K) - a * a) ∧
    (2 : K) * p5 w1 + p5 w0 ≠ 0 := by
  dsimp only
  have hw1_inv : ((2 : K) - a) * ((2 : K) - a)⁻¹ = 1 := by grind
  have hw1_ne : ((2 : K) - a)⁻¹ ≠ 0 := by
    intro h; rw [h] at hw1_inv; grind
  have hw0 : (1 : K) - (2 : K) * ((2 : K) - a)⁻¹ = -a * ((2 : K) - a)⁻¹ := by grind
  have h1 : (2 : K) * ((2 : K) - a)⁻¹ + ((1 : K) - (2 : K) * ((2 : K) - a)⁻¹) = 1 := by grind
  have h3rd : (2 : K) * (((2 : K) - a)⁻¹ * ((2 : K) - a)⁻¹ * ((2 : K) - a)⁻¹) +
      ((1 : K) - (2 : K) * ((2 : K) - a)⁻¹) * ((1 : K) - (2 : K) * ((2 : K) - a)⁻¹) *
        ((1 : K) - (2 : K) * ((2 : K) - a)⁻¹) = 0 := by
    rw [hw0]
    have ha3' : a * a * a = 2 := ha3
    grind
  have h5th : (2 : K) * p5 ((2 : K) - a)⁻¹ + p5 ((1 : K) - (2 : K) * ((2 : K) - a)⁻¹) =
      (2 : K) * p5 ((2 : K) - a)⁻¹ * ((1 : K) - a * a) := by
    rw [hw0]
    simp only [p5]
    have ha5 : a * a * a * a * a = 2 * (a * a) := by
      calc a * a * a * a * a = (a * a * a) * (a * a) := by grind
        _ = 2 * (a * a) := by rw [ha3]
    grind
  have hp5_ne : p5 ((2 : K) - a)⁻¹ ≠ 0 := by
    simp only [p5]
    exact field_mul_ne_zero (field_mul_ne_zero (field_mul_ne_zero
      (field_mul_ne_zero hw1_ne hw1_ne) hw1_ne) hw1_ne) hw1_ne
  have h1a2_ne : (1 : K) - a * a ≠ 0 := by
    intro h0
    have ha2 : a * a = 1 := by grind
    have ha_eq : a = 2 := by
      calc a = a * (a * a) := by grind
        _ = a * a * a := by grind
        _ = 2 := ha3
    have h3zero : (3 : K) = 0 := by grind
    exact h3 h3zero
  have h5_ne : (2 : K) * p5 ((2 : K) - a)⁻¹ + p5 ((1 : K) - (2 : K) * ((2 : K) - a)⁻¹) ≠ 0 := by
    rw [h5th]
    exact field_mul_ne_zero (field_mul_ne_zero h2 hp5_ne) h1a2_ne
  exact ⟨hw0, h1, h3rd, h5th, h5_ne⟩

/-- Concrete 106-bit Newton-Halley DD_CBRT2 Yoshida-4 weights certified (< 1e-31). -/
def cbrt2Seed53 : Rat := (5674179970822795 : Rat) / 4503599627370496
def nr2Rat (y : Rat) : Rat := (2 * y * y * y + 2) / (3 * y * y)
def y1Cbrt2 : Rat := nr2Rat cbrt2Seed53
def w1Y4 : Rat := (1 : Rat) / (2 - y1Cbrt2)
def w0Y4 : Rat := (1 : Rat) - 2 * w1Y4

theorem cbrt2_106bit_yoshida4_certified :
    2 * w1Y4 + w0Y4 = 1 ∧
    0 ≤ y1Cbrt2 * y1Cbrt2 * y1Cbrt2 - 2 ∧
    y1Cbrt2 * y1Cbrt2 * y1Cbrt2 - 2 < (1 : Rat) / (2 ^ 106 : Rat) ∧
    absRat (2 * (w1Y4 * w1Y4 * w1Y4) + w0Y4 * w0Y4 * w0Y4) < (1 : Rat) / (10 ^ 31 : Rat) := by
  decide +kernel

/-- sinCosDD algebraic double-angle, normalization, quadrant SO(2), and Taylor remainder. -/
theorem double_angle_preserves_circle {R : Type u} [Lean.Grind.CommRing R] (s c : R) :
    (2 * s * c) * (2 * s * c) + (c * c - s * s) * (c * c - s * s) =
      (s * s + c * c) * (s * s + c * c) := by
  grind

theorem sincos_normalize_unit_circle {K : Type u} [Lean.Grind.Field K]
    (s c n : K) (hn : n ≠ 0) (hnorm : s * s + c * c = n * n) :
    (s / n) * (s / n) + (c / n) * (c / n) = 1 := by
  have hn2 : n * n ≠ 0 := field_mul_ne_zero hn hn
  grind

theorem quadrant_maps_preserve_unit_circle {R : Type u} [Lean.Grind.CommRing R]
    (s c : R) (h : s * s + c * c = 1) :
    let q0 : R × R := (s, c)
    let q1 : R × R := (c, -s)
    let q2 : R × R := (-s, -c)
    let q3 : R × R := (-c, s)
    (q0.1 * q0.1 + q0.2 * q0.2 = 1 ∧ det2 ⟨q0.2, q0.1, -q0.1, q0.2⟩ = 1) ∧
    (q1.1 * q1.1 + q1.2 * q1.2 = 1 ∧ det2 ⟨q1.2, q1.1, -q1.1, q1.2⟩ = 1) ∧
    (q2.1 * q2.1 + q2.2 * q2.2 = 1 ∧ det2 ⟨q2.2, q2.1, -q2.1, q2.2⟩ = 1) ∧
    (q3.1 * q3.1 + q3.2 * q3.2 = 1 ∧ det2 ⟨q3.2, q3.1, -q3.1, q3.2⟩ = 1) := by
  simp only [det2]; grind

def factNat : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factNat n

theorem sincos_taylor_deg15_remainder_certified :
    (2 : Rat) * ((1 / 20 : Rat) ^ 16) / (factNat 16 : Rat) < (1 : Rat) / (2 ^ 110 : Rat) ∧
    (2 : Rat) * ((1 / 20 : Rat) ^ 17) / (factNat 17 : Rat) < (1 : Rat) / (2 ^ 115 : Rat) ∧
    (1 : Rat) / (2 ^ 110 : Rat) < (1 : Rat) / (2 ^ 106 : Rat) := by
  decide +kernel

theorem pythagorean_rational_rotation_exact {K : Type u} [Lean.Grind.Field K]
    (t : K) (ht : (1 : K) + t * t ≠ 0) (dq dp : Vec3 K) :
    let sn := (2 : K) * t / ((1 : K) + t * t)
    let cs := ((1 : K) - t * t) / ((1 : K) + t * t)
    let dq' := add3 (smul3 cs dq) (smul3 sn dp)
    let dp' := sub3 (smul3 cs dp) (smul3 sn dq)
    sn * sn + cs * cs = 1 ∧ sqNorm3 dq' + sqNorm3 dp' = sqNorm3 dq + sqNorm3 dp := by
  refine ⟨by grind, ?_⟩
  simp only [sqNorm3, dot3, add3, sub3, smul3]
  grind

/-- Check 10: Concrete IEEE-754 exact EFT (twoSum & twoProd) on HALF_PI, (w1.hi, w3.hi), and (1e16, 1e-16). -/
theorem veltkamp_eft_check10_certified :
    let hpi_a : Rat := 884279719003555 / 562949953421312
    let hpi_b : Rat := 4967757600021511 / 81129638414606681695789005144064
    let hpi_s : Rat := 884279719003555 / 562949953421312
    let hpi_es : Rat := 4967757600021511 / 81129638414606681695789005144064
    let hpi_p : Rat := 1950833847630305 / 20282409603651670423947251286016
    let hpi_ep : Rat := 234749549230965 / 45671926166590716193865151022383844364247891968
    let w_a : Rat := 7066270407627619 / 9007199254740992
    let w_b : Rat := -5303799137909655 / 4503599627370496
    let w_s : Rat := -3541327868191691 / 9007199254740992
    let w_es : Rat := 0
    let w_p : Rat := -8321805221858519 / 9007199254740992
    let w_ep : Rat := 1885434802093979 / 40564819207303340847894502572032
    let e_a : Rat := 10000000000000000
    let e_b : Rat := 2028240960365167 / 20282409603651670423947251286016
    let e_s : Rat := 10000000000000000
    let e_es : Rat := 2028240960365167 / 20282409603651670423947251286016
    let e_p : Rat := 1
    let e_ep : Rat := -6468921681 / 309485009821345068724781056
    (hpi_a + hpi_b = hpi_s + hpi_es ∧ hpi_a * hpi_b = hpi_p + hpi_ep) ∧
    (w_a + w_b = w_s + w_es ∧ w_a * w_b = w_p + w_ep) ∧
    (e_a + e_b = e_s + e_es ∧ e_a * e_b = e_p + e_ep) := by
  decide +kernel

/-- Table 6.3 / IVV-PNT-TB2-01: Relativistic PNT BCRS (1 AU) & 87Sr Clock Margin Audit. -/
def phiSun1AU : Rat :=
  (132712440018000000000 : Rat) / (149597870700 * 299792458 * 299792458)
def phiStrong : Rat := (1 : Rat) / 20
def sr87Floor : Rat := (3842 : Rat) / (10 ^ 22 : Rat)
def ltcl2024 : Rat := (64839 : Rat) / (10 ^ 14 : Rat)

theorem pnt_bcrs_87sr_chronometric_audit :
    let dF64Raw : Rat := 677 / (10 ^ 5 : Rat)
    let dF64Sub : Rat := 283 / (10 ^ 6 : Rat)
    let dPermY6 : Rat := 498 / (10 ^ 16 : Rat)
    let dD106Y4 : Rat := 101 / (10 ^ 20 : Rat)
    let dCanY6_02 : Rat := 372 / (10 ^ 23 : Rat)
    let dCanY6_01 : Rat := 582 / (10 ^ 25 : Rat)
    let dCanY6_005 : Rat := 909 / (10 ^ 27 : Rat)
    let nsPerDay : Rat := 86400 * (10 ^ 9 : Rat)
    ((1 : Rat) / 10 * ltcl2024 < phiSun1AU * dF64Raw ∧
      (8 : Rat) * (10 ^ 14 : Rat) * sr87Floor < phiStrong * dF64Raw) ∧
    ((3 : Rat) * (10 ^ 13 : Rat) * sr87Floor < phiStrong * dF64Sub) ∧
    ((6000 : Rat) * sr87Floor < phiStrong * dPermY6) ∧
    (phiStrong * dD106Y4 < (14 : Rat) / 100 * sr87Floor ∧
      phiStrong * dD106Y4 < sr87Floor) ∧
    (phiSun1AU * dCanY6_02 < (37 : Rat) / (10 ^ 30 : Rat) ∧
      (316 : Rat) / (10 ^ 17 : Rat) < phiSun1AU * dCanY6_02 * nsPerDay ∧
      phiSun1AU * dCanY6_02 * nsPerDay < (318 : Rat) / (10 ^ 17 : Rat) ∧
      phiStrong * dCanY6_02 < (1 : Rat) / 2000 * sr87Floor ∧
      (483 : Rat) / (10 ^ 6 : Rat) < (phiStrong * dCanY6_02) / sr87Floor ∧
      (phiStrong * dCanY6_02) / sr87Floor < (485 : Rat) / (10 ^ 6 : Rat)) ∧
    (phiSun1AU * dCanY6_01 < (58 : Rat) / (10 ^ 32 : Rat) ∧
      phiStrong * dCanY6_01 < (1 : Rat) / 100000 * sr87Floor) ∧
    (phiStrong * dCanY6_005 < (1 : Rat) / 8000000 * sr87Floor) := by
  decide +kernel

/-- IVV-TB2-05: Certified BCH step-collapse & 50-step production gain ratios. -/
theorem bch_step_collapse_gains_certified :
    let dPerm02 : Rat := 498 / (10 ^ 16 : Rat)
    let dCan02 : Rat := 372 / (10 ^ 23 : Rat)
    let dPerm005 : Rat := 194 / (10 ^ 18 : Rat)
    let dLit005 : Rat := 600 / (10 ^ 25 : Rat)
    let dCan005 : Rat := 909 / (10 ^ 27 : Rat)
    let dD106Prod : Rat := 101 / (10 ^ 20 : Rat)
    let dF64Sub : Rat := 283 / (10 ^ 6 : Rat)
    let dF64Raw : Rat := 677 / (10 ^ 5 : Rat)
    (13300000 : Rat) < dPerm02 / dCan02 ∧
    (213000000 : Rat) < dPerm005 / dCan005 ∧
    (65 : Rat) < dLit005 / dCan005 ∧
    (280 : Rat) * (10 ^ 12 : Rat) < dF64Sub / dD106Prod ∧
    (670 : Rat) * (10 ^ 13 : Rat) < dF64Raw / dD106Prod := by
  decide +kernel

end TriBodyVol2
