import Init.Data.Rat.Lemmas

namespace TriBodyVol2

@[ext]
structure Vec3 (R : Type u) where
  x : R
  y : R
  z : R
  deriving DecidableEq, Repr

@[simp] def zero3 {R : Type u} [OfNat R 0] : Vec3 R := ⟨0, 0, 0⟩
@[simp] def add3 {R : Type u} [Add R] (a b : Vec3 R) : Vec3 R := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩
@[simp] def sub3 {R : Type u} [Sub R] (a b : Vec3 R) : Vec3 R := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
@[simp] def neg3 {R : Type u} [Neg R] (a : Vec3 R) : Vec3 R := ⟨-a.x, -a.y, -a.z⟩
@[simp] def smul3 {R : Type u} [Mul R] (c : R) (a : Vec3 R) : Vec3 R := ⟨c * a.x, c * a.y, c * a.z⟩
@[simp] def dot3 {R : Type u} [Add R] [Mul R] (a b : Vec3 R) : R := a.x * b.x + a.y * b.y + a.z * b.z
@[simp] def sqNorm3 {R : Type u} [Add R] [Mul R] (a : Vec3 R) : R := dot3 a a
@[simp] def cross3 {R : Type u} [Sub R] [Mul R] (a b : Vec3 R) : Vec3 R :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

@[ext]
structure Mat2 (R : Type u) where
  a11 : R
  a12 : R
  a21 : R
  a22 : R
  deriving DecidableEq, Repr

@[simp] def eye2 {R : Type u} [OfNat R 0] [OfNat R 1] : Mat2 R := ⟨1, 0, 0, 1⟩
@[simp] def det2 {R : Type u} [Sub R] [Mul R] (m : Mat2 R) : R := m.a11 * m.a22 - m.a12 * m.a21
@[simp] def mul2 {R : Type u} [Add R] [Mul R] (m n : Mat2 R) : Mat2 R :=
  ⟨m.a11 * n.a11 + m.a12 * n.a21, m.a11 * n.a12 + m.a12 * n.a22,
   m.a21 * n.a11 + m.a22 * n.a21, m.a21 * n.a12 + m.a22 * n.a22⟩

@[ext]
structure DD where
  hi : Rat
  lo : Rat
  deriving DecidableEq, Repr

@[simp] def DD.val (x : DD) : Rat := x.hi + x.lo
@[simp] def DD.ofRat (q : Rat) : DD := ⟨q, 0⟩

@[simp] def absRat (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem absRat_lt_of_bounds {x b : Rat} (hlo : -b < x) (hhi : x < b) :
    absRat x < b := by
  by_cases h : 0 ≤ x <;> simp [absRat, h] <;> grind

theorem absRat_gt_of_lt_neg {x b : Rat} (h : x < -b) : b < absRat x := by
  by_cases h0 : 0 ≤ x <;> simp [absRat, h0] <;> grind

theorem absRat_gt_of_gt {x b : Rat} (h : b < x) (hb : 0 ≤ b) : b < absRat x := by
  by_cases h0 : 0 ≤ x <;> simp [absRat, h0] <;> grind

theorem twoSum_algebraic {K : Type u} [Lean.Grind.CommRing K] (a b s v e : K)
    (hv : v = s - a) (he : e = (a - (s - v)) + (b - v)) :
    s + e = a + b := by
  grind

theorem twoProd_algebraic {K : Type u} [Lean.Grind.CommRing K]
    (a b ah al bh bl p e : K)
    (ha : a = ah + al) (hb : b = bh + bl)
    (he : e = ((ah * bh - p) + ah * bl + al * bh) + al * bl) :
    p + e = a * b := by
  grind

theorem rat_div_le_of_mul_le {a b c d : Rat} (hb : 0 < b) (hd : 0 < d) (h : a * d ≤ c * b) :
    a / b ≤ c / d := by
  have hinv : 0 < b⁻¹ * d⁻¹ := Rat.mul_pos (Rat.inv_pos.mpr hb) (Rat.inv_pos.mpr hd)
  have hm := Rat.mul_le_mul_of_nonneg_left h (by grind : 0 ≤ b⁻¹ * d⁻¹)
  have hl : (b⁻¹ * d⁻¹) * (a * d) = a / b := by grind
  have hr : (b⁻¹ * d⁻¹) * (c * b) = c / d := by grind
  rw [hl, hr] at hm
  exact hm

theorem rat_mul_le_mul {a a' b b' : Rat}
    (ha : 0 ≤ a) (haa : a ≤ a') (hb' : 0 ≤ b') (hbb : b ≤ b') :
    a * b ≤ a' * b' := by
  have t1 := Rat.mul_nonneg (by grind : 0 ≤ a' - a) hb'
  have t2 := Rat.mul_nonneg ha (by grind : 0 ≤ b' - b)
  grind

theorem field_mul_ne_zero {K : Type u} [Lean.Grind.Field K] {a b : K}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have hinv : (a * b) * (a⁻¹ * b⁻¹) = 1 := by grind
  rw [h] at hinv; grind

end TriBodyVol2
