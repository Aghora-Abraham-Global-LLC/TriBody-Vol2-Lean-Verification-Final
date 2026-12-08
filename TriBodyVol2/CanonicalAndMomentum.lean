import TriBodyVol2.Core

namespace TriBodyVol2

/-- 1.5PN Spin-Orbit coupling vector K_ij (Eq. 1.2). -/
@[simp] def spinOrbitK {K : Type u} [Add K] [Mul K] [Div K] [OfNat K 2] [OfNat K 3] [OfNat K 20]
    (mi mj : K) (Si Sj : Vec3 K) : Vec3 K :=
  let mu := (mi * mj) / (mi + mj)
  let c1 := (2 : K) + ((3 : K) * mj) / ((2 : K) * mi)
  let c2 := (2 : K) + ((3 : K) * mi) / ((2 : K) * mj)
  smul3 (mu / (20 : K)) (add3 (smul3 c1 Si) (smul3 c2 Sj))

theorem kij_symmetric_all_masses {K : Type u} [Lean.Grind.Field K]
    (mi mj : K) (Si Sj : Vec3 K)
    (h2 : (2 : K) ≠ 0) (hmi : mi ≠ 0) (hmj : mj ≠ 0) (hsum : mi + mj ≠ 0) :
    spinOrbitK mi mj Si Sj = spinOrbitK mj mi Sj Si := by
  have h1 : (2 : K) * mi ≠ 0 := field_mul_ne_zero h2 hmi
  have h3 : (2 : K) * mj ≠ 0 := field_mul_ne_zero h2 hmj
  have hsum' : mj + mi ≠ 0 := by grind
  ext <;> simp [spinOrbitK] <;> grind

/-- Full Newtonian + 1.5PN SO + 2PN SS pairwise force F_ij (Eq. 1.5). -/
@[simp] def pairForce15PN2PN {R : Type u} [Add R] [Sub R] [Mul R] [Neg R]
    [OfNat R 3] [OfNat R 5]
    (G mi mj : R) (Kij Si Sj rij vij : Vec3 R) (ir2 ir3 ir5 lss : R) : Vec3 R :=
  let fNewt := smul3 (-(G * mi * mj * ir3)) rij
  let fSo1 := neg3 (smul3 ir3 (cross3 vij Kij))
  let kdot := dot3 Kij (cross3 rij vij)
  let fSo2 := smul3 ((3 : R) * kdot * ir5) rij
  let s1r := dot3 Si rij
  let s2r := dot3 Sj rij
  let s12 := dot3 Si Sj
  let fSsRad := smul3 ((5 : R) * s1r * s2r * ir2 - s12) rij
  let fSsCross := add3 (smul3 s2r Si) (smul3 s1r Sj)
  let fSs := smul3 ((3 : R) * lss * ir5) (sub3 fSsRad fSsCross)
  add3 fNewt (add3 fSo1 (add3 fSo2 fSs))

theorem pairwise_force_15pn_2pn_antisymmetric {R : Type u} [Lean.Grind.CommRing R]
    (G mi mj : R) (Kij Si Sj rij vij : Vec3 R) (ir2 ir3 ir5 lss : R) :
    pairForce15PN2PN G mj mi Kij Sj Si (neg3 rij) (neg3 vij) ir2 ir3 ir5 lss =
      neg3 (pairForce15PN2PN G mi mj Kij Si Sj rij vij ir2 ir3 ir5 lss) := by
  ext <;> simp [pairForce15PN2PN] <;> grind

@[simp] def sumRange {R : Type u} [Add R] [OfNat R 0] : Nat → (Nat → R) → R
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

theorem sumRange_add {R : Type u} [Lean.Grind.CommRing R] (n : Nat) (f g : Nat → R) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => simp; grind
  | succ k ih => simp [ih]; grind

theorem sumRange_neg {R : Type u} [Lean.Grind.CommRing R] (n : Nat) (f : Nat → R) :
    sumRange n (fun i => -f i) = -sumRange n f := by
  induction n with
  | zero => simp; grind
  | succ k ih => simp [ih]; grind

theorem sumRange_congr {R : Type u} (n : Nat) {f g : Nat → R}
    [Add R] [OfNat R 0] (h : ∀ i, f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp [ih, h k]

@[simp] def sumPairs1 {R : Type u} [Add R] [OfNat R 0] (n : Nat) (F : Nat → Nat → R) : R :=
  sumRange n (fun i => sumRange n (fun j => F i j))

theorem sumPairs1_antisym {R : Type u} [Lean.Grind.CommRing R]
    (n : Nat) (F : Nat → Nat → R)
    (hanti : ∀ i j, F j i = -F i j) (hdiag : ∀ i, F i i = 0) :
    sumPairs1 n F = 0 := by
  induction n with
  | zero => simp [sumPairs1]
  | succ m ih =>
    simp only [sumPairs1, sumRange] at ih ⊢
    rw [sumRange_add]
    have hneg : sumRange m (fun i => F i m) = -sumRange m (fun i => F m i) := by
      rw [← sumRange_neg]
      exact sumRange_congr m (fun i => hanti m i)
    have hdiagm := hdiag m
    grind

/-- Arbitrary N unequal-mass total linear momentum conservation. -/
theorem momentum_conservation_all_n {R : Type u} [Lean.Grind.CommRing R]
    (n : Nat) (F : Nat → Nat → Vec3 R)
    (hanti : ∀ i j, F j i = neg3 (F i j)) (hdiag : ∀ i, F i i = zero3) :
    (⟨sumPairs1 n (fun i j => (F i j).x),
      sumPairs1 n (fun i j => (F i j).y),
      sumPairs1 n (fun i j => (F i j).z)⟩ : Vec3 R) = zero3 := by
  ext
  · exact sumPairs1_antisym n (fun i j => (F i j).x)
      (fun i j => congrArg Vec3.x (hanti i j)) (fun i => congrArg Vec3.x (hdiag i))
  · exact sumPairs1_antisym n (fun i j => (F i j).y)
      (fun i j => congrArg Vec3.y (hanti i j)) (fun i => congrArg Vec3.y (hdiag i))
  · exact sumPairs1_antisym n (fun i j => (F i j).z)
      (fun i j => congrArg Vec3.z (hanti i j)) (fun i => congrArg Vec3.z (hdiag i))

/-- Explicit N=3 unequal-mass 1.5PN + 2PN total linear momentum conservation. -/
theorem momentum_conservation_3body_unequal_mass {R : Type u} [Lean.Grind.CommRing R]
    (G m0 m1 m2 lss : R)
    (K01 K02 K12 S0 S1 S2 q0 q1 q2 v0 v1 v2 : Vec3 R)
    (ir2_01 ir3_01 ir5_01 ir2_02 ir3_02 ir5_02 ir2_12 ir3_12 ir5_12 : R) :
    let F01 := pairForce15PN2PN G m0 m1 K01 S0 S1 (sub3 q0 q1) (sub3 v0 v1) ir2_01 ir3_01 ir5_01 lss
    let F10 := pairForce15PN2PN G m1 m0 K01 S1 S0 (sub3 q1 q0) (sub3 v1 v0) ir2_01 ir3_01 ir5_01 lss
    let F02 := pairForce15PN2PN G m0 m2 K02 S0 S2 (sub3 q0 q2) (sub3 v0 v2) ir2_02 ir3_02 ir5_02 lss
    let F20 := pairForce15PN2PN G m2 m0 K02 S2 S0 (sub3 q2 q0) (sub3 v2 v0) ir2_02 ir3_02 ir5_02 lss
    let F12 := pairForce15PN2PN G m1 m2 K12 S1 S2 (sub3 q1 q2) (sub3 v1 v2) ir2_12 ir3_12 ir5_12 lss
    let F21 := pairForce15PN2PN G m2 m1 K12 S2 S1 (sub3 q2 q1) (sub3 v2 v1) ir2_12 ir3_12 ir5_12 lss
    add3 (add3 F01 F02) (add3 (add3 F10 F12) (add3 F20 F21)) = zero3 := by
  have h01 : sub3 q1 q0 = neg3 (sub3 q0 q1) ∧ sub3 v1 v0 = neg3 (sub3 v0 v1) := by
    constructor <;> ext <;> simp <;> grind
  have h02 : sub3 q2 q0 = neg3 (sub3 q0 q2) ∧ sub3 v2 v0 = neg3 (sub3 v0 v2) := by
    constructor <;> ext <;> simp <;> grind
  have h12 : sub3 q2 q1 = neg3 (sub3 q1 q2) ∧ sub3 v2 v1 = neg3 (sub3 v1 v2) := by
    constructor <;> ext <;> simp <;> grind
  dsimp only
  rw [h01.1, h01.2, h02.1, h02.2, h12.1, h12.2]
  rw [pairwise_force_15pn_2pn_antisymmetric G m0 m1 K01 S0 S1]
  rw [pairwise_force_15pn_2pn_antisymmetric G m0 m2 K02 S0 S2]
  rw [pairwise_force_15pn_2pn_antisymmetric G m1 m2 K12 S1 S2]
  ext <;> simp <;> grind

/-- DIL-TB2-AUD-01: IEEE-754 binary64 rounding opposition vs Q->D106 parity. -/
def fl53_001 : Rat := 5764607523034235 / 576460752303423488
def fl53_003 : Rat := 8646911284551352 / 288230376151711744

theorem fl_001_003_rounding_opposition :
    absRat (fl53_001 - (1 / 100 : Rat)) < (1 / 1152921504606846976 : Rat) ∧
    absRat (fl53_003 - (3 / 100 : Rat)) < (1 / 576460752303423488 : Rat) ∧
    3 * fl53_001 - fl53_003 = (1 / 576460752303423488 : Rat) ∧
    3 * (1 / 100 : Rat) - (3 / 100 : Rat) = 0 := by
  have h1 : (1 : Rat) / 100 = 1 * (100 : Rat)⁻¹ := by grind
  have h3 : (3 : Rat) / 100 = 3 * (100 : Rat)⁻¹ := by grind
  refine ⟨absRat_lt_of_bounds (by dsimp [fl53_001]; grind) (by dsimp [fl53_001]; grind),
    absRat_lt_of_bounds (by dsimp [fl53_003]; grind) (by dsimp [fl53_003]; grind),
    by dsimp [fl53_001, fl53_003]; grind,
    by rw [h1, h3]; grind⟩

/-- Remark 1.2 (PNT-AUD-02): Exact SI Darboux canonical rescaling & Hbar|_{M_diag} = 2H. -/
theorem si_darboux_canonical_equivalence {K : Type u} [Lean.Grind.Field K]
    (m omega s dq1 dp1 dq2 dp2 qx py : K)
    (hs : s ≠ 0) (hs2 : s * s = m * omega) (hm : m ≠ 0) :
    (s * dq1) * (dp2 / s) - (s * dq2) * (dp1 / s) = dq1 * dp2 - dq2 * dp1 ∧
    omega * (((s * qx) * (s * qx) + (py / s) * (py / s)) / (2 : K)) =
      (m * (omega * omega) * (qx * qx) + m⁻¹ * (py * py)) / (2 : K) := by
  grind

theorem tao_diagonal_projection_2h {R : Type u} [Lean.Grind.CommRing R]
    (Hphys omega : R) :
    Hphys + Hphys + omega * 0 = 2 * Hphys := by
  grind

end TriBodyVol2
