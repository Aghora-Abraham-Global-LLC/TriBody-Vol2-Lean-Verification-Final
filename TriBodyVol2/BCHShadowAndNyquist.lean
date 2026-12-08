import TriBodyVol2.Core

namespace TriBodyVol2

/-- Degree <= 3 tensor algebra over Q<A, B, C> scaled by 96 (exact Int coefficients). -/
abbrev Mat3 (R : Type u) := Vec3 (Vec3 R)
abbrev Ten3 (R : Type u) := Vec3 (Mat3 R)

@[simp] def addM3 (a b : Mat3 Int) : Mat3 Int :=
  ⟨add3 a.x b.x, add3 a.y b.y, add3 a.z b.z⟩

@[simp] def subM3 (a b : Mat3 Int) : Mat3 Int :=
  ⟨sub3 a.x b.x, sub3 a.y b.y, sub3 a.z b.z⟩

@[simp] def smulM3 (c : Int) (a : Mat3 Int) : Mat3 Int :=
  ⟨smul3 c a.x, smul3 c a.y, smul3 c a.z⟩

@[simp] def divM3 (a : Mat3 Int) (d : Int) : Mat3 Int :=
  ⟨⟨a.x.x / d, a.x.y / d, a.x.z / d⟩,
   ⟨a.y.x / d, a.y.y / d, a.y.z / d⟩,
   ⟨a.z.x / d, a.z.y / d, a.z.z / d⟩⟩

@[simp] def addT3 (a b : Ten3 Int) : Ten3 Int :=
  ⟨addM3 a.x b.x, addM3 a.y b.y, addM3 a.z b.z⟩

@[simp] def subT3 (a b : Ten3 Int) : Ten3 Int :=
  ⟨subM3 a.x b.x, subM3 a.y b.y, subM3 a.z b.z⟩

@[simp] def smulT3 (c : Int) (a : Ten3 Int) : Ten3 Int :=
  ⟨smulM3 c a.x, smulM3 c a.y, smulM3 c a.z⟩

@[simp] def divT3 (a : Ten3 Int) (d : Int) : Ten3 Int :=
  ⟨divM3 a.x d, divM3 a.y d, divM3 a.z d⟩

@[simp] def zeroM3 : Mat3 Int := ⟨zero3, zero3, zero3⟩
@[simp] def zeroT3 : Ten3 Int := ⟨zeroM3, zeroM3, zeroM3⟩

@[simp] def outer11 (a b : Vec3 Int) : Mat3 Int :=
  ⟨smul3 a.x b, smul3 a.y b, smul3 a.z b⟩

@[simp] def outer12 (a : Vec3 Int) (m : Mat3 Int) : Ten3 Int :=
  ⟨smulM3 a.x m, smulM3 a.y m, smulM3 a.z m⟩

@[simp] def outer21 (m : Mat3 Int) (b : Vec3 Int) : Ten3 Int :=
  ⟨outer11 m.x b, outer11 m.y b, outer11 m.z b⟩

@[ext]
structure Poly3 where
  d0 : Int
  d1 : Vec3 Int
  d2 : Mat3 Int
  d3 : Ten3 Int
  deriving DecidableEq, Repr

def addP (p q : Poly3) : Poly3 :=
  ⟨p.d0 + q.d0, add3 p.d1 q.d1, addM3 p.d2 q.d2, addT3 p.d3 q.d3⟩

def subP (p q : Poly3) : Poly3 :=
  ⟨p.d0 - q.d0, sub3 p.d1 q.d1, subM3 p.d2 q.d2, subT3 p.d3 q.d3⟩

def smulP (c : Int) (p : Poly3) : Poly3 :=
  ⟨c * p.d0, smul3 c p.d1, smulM3 c p.d2, smulT3 c p.d3⟩

/-- Multiply two 96-scaled Poly3 values modulo degree >= 4. -/
def mul96 (p q : Poly3) : Poly3 :=
  let d0 := (p.d0 * q.d0) / 96
  let d1 := ⟨(p.d0 * q.d1.x + q.d0 * p.d1.x) / 96,
             (p.d0 * q.d1.y + q.d0 * p.d1.y) / 96,
             (p.d0 * q.d1.z + q.d0 * p.d1.z) / 96⟩
  let d2raw := addM3 (smulM3 p.d0 q.d2) (addM3 (smulM3 q.d0 p.d2) (outer11 p.d1 q.d1))
  let d3raw := addT3 (smulT3 p.d0 q.d3)
    (addT3 (smulT3 q.d0 p.d3) (addT3 (outer12 p.d1 q.d2) (outer21 p.d2 q.d1)))
  ⟨d0, d1, divM3 d2raw 96, divT3 d3raw 96⟩

def comm96 (p q : Poly3) : Poly3 := subP (mul96 p q) (mul96 q p)

def genA : Poly3 := ⟨0, ⟨1, 0, 0⟩, zeroM3, zeroT3⟩
def genB : Poly3 := ⟨0, ⟨0, 1, 0⟩, zeroM3, zeroT3⟩
def genC : Poly3 := ⟨0, ⟨0, 0, 1⟩, zeroM3, zeroT3⟩

def expA2 : Poly3 := ⟨96, ⟨48, 0, 0⟩, ⟨⟨12, 0, 0⟩, zero3, zero3⟩,
  ⟨⟨⟨2, 0, 0⟩, zero3, zero3⟩, zeroM3, zeroM3⟩⟩
def expB2 : Poly3 := ⟨96, ⟨0, 48, 0⟩, ⟨zero3, ⟨0, 12, 0⟩, zero3⟩,
  ⟨zeroM3, ⟨zero3, ⟨0, 2, 0⟩, zero3⟩, zeroM3⟩⟩
def expC1 : Poly3 := ⟨96, ⟨0, 0, 96⟩, ⟨zero3, zero3, ⟨0, 0, 48⟩⟩,
  ⟨zeroM3, zeroM3, ⟨zero3, zero3, ⟨0, 0, 16⟩⟩⟩⟩

def s2FiveFactor : Poly3 :=
  mul96 expA2 (mul96 expB2 (mul96 expC1 (mul96 expB2 expA2)))

def log3ExactDeg3 (s : Poly3) : Ten3 Int :=
  let u1 := s.d1
  let u2 := s.d2
  let u3 := s.d3
  let u2_d3 := divT3 (addT3 (outer12 u1 u2) (outer21 u2 u1)) (2 * 96)
  let u1_sq := divM3 (outer11 u1 u1) 96
  let u3_d3 := divT3 (outer12 u1 u1_sq) (3 * 96)
  addT3 (subT3 u3 u2_d3) u3_d3

/-- Exact Eq. (3.3) C3 operator in 96-scaled degree-3 free algebra:
    -1/24([A,[A,B+C]] + [B,[B,C]]) + 1/12([B+C,[B+C,A]] + [C,[C,B]]). -/
def c3Eq33Scaled96 : Ten3 Int :=
  let A := smulP 96 genA
  let B := smulP 96 genB
  let C := smulP 96 genC
  let BC := addP B C
  let t1 := addP (comm96 A (comm96 A BC)) (comm96 B (comm96 B C))
  let t2 := addP (comm96 BC (comm96 BC A)) (comm96 C (comm96 C B))
  subT3 (divT3 t2.d3 12) (divT3 t1.d3 24)

/-- Legacy buggy Eq. (3.3) with wrong sign on [C,[C,A+B]] & false (A+B) symmetry. -/
def c3LegacyBuggy96 : Ten3 Int :=
  let A := smulP 96 genA
  let B := smulP 96 genB
  let C := smulP 96 genC
  let AB := addP A B
  let t1 := addP (comm96 AB (comm96 AB C)) (comm96 A (comm96 A B))
  let t2 := subP (comm96 C (comm96 C AB)) (comm96 B (comm96 B A))
  smulT3 (-1) (addT3 (divT3 t1.d3 24) (divT3 t2.d3 12))

/-- Exact kernel-checked BCH verification of corrected Eq. (3.3) vs legacy defect. -/
theorem eq33_5factor_bch_exact :
    log3ExactDeg3 s2FiveFactor = c3Eq33Scaled96 ∧
    log3ExactDeg3 s2FiveFactor ≠ c3LegacyBuggy96 := by
  decide +kernel

/-- Ternary symmetric BCH scalar factor (Proof of Thm. 4.1):
    1/6 * ([Y,[Y,X]] - [X,[X,Y]]) for X = w*L + w^3*C3, Y = U*L + V*C3
    collapses onto -1/6 * (U + w) * (w*V - w^3*U) * [L,[L,C3]]. -/
theorem ternary_bch_gamma5_factor {K : Type u} [Lean.Grind.Field K] (w U V : K) :
    (U * (-(w * V - (w * w * w) * U)) - w * (w * V - (w * w * w) * U)) / (6 : K) =
      -((U + w) * (w * V - (w * w * w) * U)) / (6 : K) := by
  grind

/-- Lemma 3.1: BCH phase-locked sub-stepping & CFL ceiling bounds. -/
theorem nyquist_substep_bound (r : Rat) (h0 : 0 ≤ r) (hr : r ≤ (2 / 25 : Rat)) :
    r * r ≤ (4 / 625 : Rat) ∧ r * r < 1 ∧ 2 * r ≤ (4 / 25 : Rat) ∧ 2 * r < 3 := by
  have hsq : r * r ≤ (2 / 25 : Rat) * (2 / 25 : Rat) :=
    rat_mul_le_mul h0 hr (by grind) hr
  grind

theorem cfl_omega_bound (dt om : Rat) (hdt : 0 < dt)
    (hom : om ≤ (189999 / 100000 : Rat) / dt) :
    om * dt ≤ (189999 / 100000 : Rat) ∧ om * dt < 2 := by
  have hm := Rat.mul_le_mul_of_nonneg_right hom (by grind : 0 ≤ dt)
  have hcancel : ((189999 / 100000 : Rat) / dt) * dt = (189999 / 100000 : Rat) := by
    have hne : dt ≠ 0 := by grind
    grind
  rw [hcancel] at hm
  grind

end TriBodyVol2
