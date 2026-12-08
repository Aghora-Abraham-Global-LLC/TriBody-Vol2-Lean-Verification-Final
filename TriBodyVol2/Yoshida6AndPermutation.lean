import TriBodyVol2.Core
import TriBodyVol2.BCHShadowAndNyquist

namespace TriBodyVol2

@[simp] def sum1Sym {R : Type u} [Add R] [Mul R] [OfNat R 2] (w0 w1 w2 w3 : R) : R :=
  w0 + (2 : R) * w1 + (2 : R) * w2 + (2 : R) * w3

@[simp] def sum3Sym {R : Type u} [Add R] [Mul R] [OfNat R 2] (w0 w1 w2 w3 : R) : R :=
  w0 * w0 * w0 + (2 : R) * (w1 * w1 * w1 + w2 * w2 * w2 + w3 * w3 * w3)

@[simp] def p5 {R : Type u} [Mul R] (x : R) : R := x * x * x * x * x

@[simp] def sum5Sym {R : Type u} [Add R] [Mul R] [OfNat R 2] (w0 w1 w2 w3 : R) : R :=
  p5 w0 + (2 : R) * (p5 w1 + p5 w2 + p5 w3)

@[simp] def gamma5 {K : Type u} [Add K] [Sub K] [Mul K] [Div K] [Neg K] [OfNat K 2] [OfNat K 6]
    (w0 w1 w2 w3 : K) : K :=
  let u3 := w0
  let v3 := w0 * w0 * w0
  let u2 := w0 + (2 : K) * w3
  let v2 := v3 + (2 : K) * (w3 * w3 * w3)
  let u1 := u2 + (2 : K) * w2
  let v1 := v2 + (2 : K) * (w2 * w2 * w2)
  let t3 := (u3 + w3) * (w3 * v3 - (w3 * w3 * w3) * u3)
  let t2 := (u2 + w2) * (w2 * v2 - (w2 * w2 * w2) * u2)
  let t1 := (u1 + w1) * (w1 * v1 - (w1 * w1 * w1) * u1);
  (-(t1 + t2 + t3)) / (6 : K)

theorem permutation_invariance_power_sums {R : Type u} [Lean.Grind.CommRing R]
    (w0 w1 w2 w3 : R) :
    (sum1Sym w0 w1 w3 w2 = sum1Sym w0 w1 w2 w3 ∧
     sum1Sym w0 w2 w1 w3 = sum1Sym w0 w1 w2 w3 ∧
     sum1Sym w0 w2 w3 w1 = sum1Sym w0 w1 w2 w3 ∧
     sum1Sym w0 w3 w1 w2 = sum1Sym w0 w1 w2 w3 ∧
     sum1Sym w0 w3 w2 w1 = sum1Sym w0 w1 w2 w3) ∧
    (sum3Sym w0 w1 w3 w2 = sum3Sym w0 w1 w2 w3 ∧
     sum3Sym w0 w2 w1 w3 = sum3Sym w0 w1 w2 w3 ∧
     sum3Sym w0 w2 w3 w1 = sum3Sym w0 w1 w2 w3 ∧
     sum3Sym w0 w3 w1 w2 = sum3Sym w0 w1 w2 w3 ∧
     sum3Sym w0 w3 w2 w1 = sum3Sym w0 w1 w2 w3) ∧
    (sum5Sym w0 w1 w3 w2 = sum5Sym w0 w1 w2 w3 ∧
     sum5Sym w0 w2 w1 w3 = sum5Sym w0 w1 w2 w3 ∧
     sum5Sym w0 w2 w3 w1 = sum5Sym w0 w1 w2 w3 ∧
     sum5Sym w0 w3 w1 w2 = sum5Sym w0 w1 w2 w3 ∧
     sum5Sym w0 w3 w2 w1 = sum5Sym w0 w1 w2 w3) := by
  simp only [sum1Sym, sum3Sym, sum5Sym, p5]
  refine ⟨⟨by grind, by grind, by grind, by grind, by grind⟩,
          ⟨by grind, by grind, by grind, by grind, by grind⟩,
          ⟨by grind, by grind, by grind, by grind, by grind⟩⟩

theorem gamma5_nested_accumulation {K : Type u} [Lean.Grind.Field K]
    (w0 w1 w2 w3 : K) :
    let u3 := w0; let v3 := w0 * w0 * w0
    let u2 := w0 + (2 : K) * w3; let v2 := v3 + (2 : K) * (w3 * w3 * w3)
    let u1 := u2 + (2 : K) * w2; let v1 := v2 + (2 : K) * (w2 * w2 * w2);
    (-((u3 + w3) * (w3 * v3 - (w3 * w3 * w3) * u3))) / (6 : K) +
    -((u2 + w2) * (w2 * v2 - (w2 * w2 * w2) * u2)) / (6 : K) +
    -((u1 + w1) * (w1 * v1 - (w1 * w1 * w1) * u1)) / (6 : K) =
      gamma5 w0 w1 w2 w3 := by
  simp only [gamma5]; grind

def d110 : Int := 1298074214633706907132624082305024
def w1Int : Int := 32 * 31823652774690906361614563536617
def w2Int : Int := 305791513920187481368647438387533
def w3Int : Int := 8 * (-191089502569103044764418385362467)
def w0Int : Int := 2 * 853604725159381326741345652492971
def w0LitInt : Int := 16 * 106700590644922665842668206561621

def w1SolA : Rat := (w1Int : Rat) / (d110 : Rat)
def w2SolA : Rat := (w2Int : Rat) / (d110 : Rat)
def w3SolA : Rat := (w3Int : Rat) / (d110 : Rat)
def w0SolA : Rat := (w0Int : Rat) / (d110 : Rat)
def w0LitSolA : Rat := (w0LitInt : Rat) / (d110 : Rat)

def pow10_32 : Int := 100000000000000000000000000000000
def pow10_33 : Int := 10 * pow10_32
def pow10_34 : Int := 10 * pow10_33

def sum1Num (a b c d : Int) : Int := a + 2 * (b + c + d)
def sum3Num (a b c d : Int) : Int := a * a * a + 2 * (b * b * b + c * c * c + d * d * d)
def sum5Num (a b c d : Int) : Int := p5 a + 2 * (p5 b + p5 c + p5 d)

def gamma5Num (w0 wa wb wc : Int) : Int :=
  let u3 := w0; let v3 := w0 * w0 * w0
  let u2 := w0 + 2 * wc; let v2 := v3 + 2 * (wc * wc * wc)
  let u1 := u2 + 2 * wb; let v1 := v2 + 2 * (wb * wb * wb)
  let t3 := (u3 + wc) * (wc * v3 - (wc * wc * wc) * u3)
  let t2 := (u2 + wb) * (wb * v2 - (wb * wb * wb) * u2)
  let t1 := (u1 + wa) * (wa * v1 - (wa * wa * wa) * u1);
  (-(t1 + t2 + t3))

private theorem int_sum1_eq : sum1Num w0Int w1Int w2Int w3Int = d110 := by decide +kernel

private theorem int_sum3_exact_bound :
    (-(9 : Int)) * (d110 * d110 * d110) < pow10_33 * sum3Num w0Int w1Int w2Int w3Int ∧
    pow10_33 * sum3Num w0Int w1Int w2Int w3Int < (9 : Int) * (d110 * d110 * d110) := by
  decide +kernel

private theorem int_sum5_exact_bound :
    (-(4 : Int)) * p5 d110 < pow10_32 * sum5Num w0Int w1Int w2Int w3Int ∧
    pow10_32 * sum5Num w0Int w1Int w2Int w3Int < (4 : Int) * p5 d110 := by
  decide +kernel

private theorem int_gamma5_canon_bound :
    (-(9 : Int)) * (6 * p5 d110) < pow10_34 * gamma5Num w0Int w1Int w2Int w3Int ∧
    pow10_34 * gamma5Num w0Int w1Int w2Int w3Int < (9 : Int) * (6 * p5 d110) := by
  decide +kernel

private theorem int_gamma5_canon_bound_33 :
    (-(2 : Int)) * (6 * p5 d110) < pow10_33 * gamma5Num w0Int w1Int w2Int w3Int ∧
    pow10_33 * gamma5Num w0Int w1Int w2Int w3Int < (2 : Int) * (6 * p5 d110) := by
  decide +kernel

private theorem int_gamma5_perm_w132 :
    1000 * gamma5Num w0Int w1Int w3Int w2Int < (-(1 : Int)) * (6 * p5 d110) ∧
    (-(13781 : Int)) * (6 * p5 d110) < 100000 * gamma5Num w0Int w1Int w3Int w2Int ∧
    100000 * gamma5Num w0Int w1Int w3Int w2Int < (-(13780 : Int)) * (6 * p5 d110) := by
  decide +kernel

private theorem int_gamma5_perm_w213 :
    (1 : Int) * (6 * p5 d110) < 1000 * gamma5Num w0Int w2Int w1Int w3Int ∧
    (207 : Int) * (6 * p5 d110) < 100000 * gamma5Num w0Int w2Int w1Int w3Int ∧
    100000 * gamma5Num w0Int w2Int w1Int w3Int < (209 : Int) * (6 * p5 d110) := by
  decide +kernel

private theorem int_gamma5_perm_w231 :
    1000 * gamma5Num w0Int w2Int w3Int w1Int < (-(1 : Int)) * (6 * p5 d110) ∧
    (-(65511 : Int)) * (6 * p5 d110) < 100000 * gamma5Num w0Int w2Int w3Int w1Int ∧
    100000 * gamma5Num w0Int w2Int w3Int w1Int < (-(65510 : Int)) * (6 * p5 d110) := by
  decide +kernel

private theorem int_gamma5_perm_w312 :
    1000 * gamma5Num w0Int w3Int w1Int w2Int < (-(1 : Int)) * (6 * p5 d110) ∧
    (-(113081 : Int)) * (6 * p5 d110) < 100000 * gamma5Num w0Int w3Int w1Int w2Int ∧
    100000 * gamma5Num w0Int w3Int w1Int w2Int < (-(113080 : Int)) * (6 * p5 d110) := by
  decide +kernel

private theorem int_gamma5_perm_w321 :
    1000 * gamma5Num w0Int w3Int w2Int w1Int < (-(1 : Int)) * (6 * p5 d110) ∧
    (-(137249 : Int)) * (6 * p5 d110) < 100000 * gamma5Num w0Int w3Int w2Int w1Int ∧
    100000 * gamma5Num w0Int w3Int w2Int w1Int < (-(137247 : Int)) * (6 * p5 d110) := by
  decide +kernel

private theorem int_w0lit_bounds :
    (-(5 : Int)) * d110 < pow10_33 * (sum1Num w0LitInt w1Int w2Int w3Int - d110) ∧
    pow10_33 * (sum1Num w0LitInt w1Int w2Int w3Int - d110) < (5 : Int) * d110 ∧
    (-(16 : Int)) * (d110 * d110 * d110) < pow10_33 * sum3Num w0LitInt w1Int w2Int w3Int ∧
    pow10_33 * sum3Num w0LitInt w1Int w2Int w3Int < (16 : Int) * (d110 * d110 * d110) ∧
    (-(33 : Int)) * p5 d110 < pow10_33 * sum5Num w0LitInt w1Int w2Int w3Int ∧
    pow10_33 * sum5Num w0LitInt w1Int w2Int w3Int < (33 : Int) * p5 d110 ∧
    (-(8 : Int)) * (6 * p5 d110) < pow10_34 * gamma5Num w0LitInt w1Int w2Int w3Int ∧
    pow10_34 * gamma5Num w0LitInt w1Int w2Int w3Int < (8 : Int) * (6 * p5 d110) := by
  decide +kernel

private theorem rat_add_pos {x y : Rat} (hx : 0 < x) (hy : 0 < y) : 0 < x + y := by grind

theorem intCast_lt_cast {a b : Int} (h : a < b) : (a : Rat) < (b : Rat) := by
  have ⟨m, hm⟩ : ∃ m : Nat, b - a = Int.ofNat (m + 1) := ⟨Int.toNat (b - a - 1), by grind⟩
  have hpos : ∀ n : Nat, (0 : Rat) < ((Int.ofNat (n + 1) : Int) : Rat) := by
    intro n
    induction n with
    | zero => decide +kernel
    | succ k ih =>
      have hk : Int.ofNat (k + 2) = Int.ofNat (k + 1) + (1 : Int) := by grind
      have h1 : (0 : Rat) < ((1 : Int) : Rat) := by decide +kernel
      rw [hk, Rat.intCast_add]
      exact rat_add_pos ih h1
  have hsub : ((b - a : Int) : Rat) = (b : Rat) - (a : Rat) := Rat.intCast_sub b a
  rw [hm] at hsub
  have hp := hpos m
  grind

theorem rat_div_lt_of_int_lt {num den k bound : Int}
    (hden : 0 < den) (hk : 0 < k) (hlt : k * num < bound * den) :
    (num : Rat) / (den : Rat) < (bound : Rat) / (k : Rat) := by
  have hdenR : (0 : Rat) < (den : Rat) := intCast_lt_cast hden
  have hkR : (0 : Rat) < (k : Rat) := intCast_lt_cast hk
  have hmul : (k : Rat) * (num : Rat) < (bound : Rat) * (den : Rat) := by
    rw [← Rat.intCast_mul, ← Rat.intCast_mul]; exact intCast_lt_cast hlt
  have hinv : 0 < (den : Rat)⁻¹ * (k : Rat)⁻¹ :=
    Rat.mul_pos (Rat.inv_pos.mpr hdenR) (Rat.inv_pos.mpr hkR)
  have hm := Rat.mul_lt_mul_of_pos_right hmul hinv
  have hl : ((k : Rat) * (num : Rat)) * ((den : Rat)⁻¹ * (k : Rat)⁻¹) = (num : Rat) / (den : Rat) := by
    have hk0 : (k : Rat) ≠ 0 := by grind
    have hd0 : (den : Rat) ≠ 0 := by grind
    grind
  have hr : ((bound : Rat) * (den : Rat)) * ((den : Rat)⁻¹ * (k : Rat)⁻¹) = (bound : Rat) / (k : Rat) := by
    have hk0 : (k : Rat) ≠ 0 := by grind
    have hd0 : (den : Rat) ≠ 0 := by grind
    grind
  rw [hl, hr] at hm
  exact hm

theorem rat_lt_div_of_int_lt {num den k bound : Int}
    (hden : 0 < den) (hk : 0 < k) (hlt : bound * den < k * num) :
    (bound : Rat) / (k : Rat) < (num : Rat) / (den : Rat) := by
  have hdenR : (0 : Rat) < (den : Rat) := intCast_lt_cast hden
  have hkR : (0 : Rat) < (k : Rat) := intCast_lt_cast hk
  have hmul : (bound : Rat) * (den : Rat) < (k : Rat) * (num : Rat) := by
    rw [← Rat.intCast_mul, ← Rat.intCast_mul]; exact intCast_lt_cast hlt
  have hinv : 0 < (den : Rat)⁻¹ * (k : Rat)⁻¹ :=
    Rat.mul_pos (Rat.inv_pos.mpr hdenR) (Rat.inv_pos.mpr hkR)
  have hm := Rat.mul_lt_mul_of_pos_right hmul hinv
  have hl : ((bound : Rat) * (den : Rat)) * ((den : Rat)⁻¹ * (k : Rat)⁻¹) = (bound : Rat) / (k : Rat) := by
    have hk0 : (k : Rat) ≠ 0 := by grind
    have hd0 : (den : Rat) ≠ 0 := by grind
    grind
  have hr : ((k : Rat) * (num : Rat)) * ((den : Rat)⁻¹ * (k : Rat)⁻¹) = (num : Rat) / (den : Rat) := by
    have hk0 : (k : Rat) ≠ 0 := by grind
    have hd0 : (den : Rat) ≠ 0 := by grind
    grind
  rw [hl, hr] at hm
  exact hm

theorem rat_abs_lt_of_int_bounds {num den k bound : Int}
    (hden : 0 < den) (hk : 0 < k)
    (hlo : (-bound) * den < k * num) (hhi : k * num < bound * den) :
    absRat ((num : Rat) / (den : Rat)) < (bound : Rat) / (k : Rat) := by
  have h1 := rat_lt_div_of_int_lt hden hk hlo
  have h2 := rat_div_lt_of_int_lt hden hk hhi
  have hneg : ((-bound : Int) : Rat) = -(bound : Rat) := Rat.intCast_neg bound
  rw [hneg] at h1
  have hk0 : (k : Rat) ≠ 0 := by
    have := intCast_lt_cast hk; grind
  have h1' : -((bound : Rat) / (k : Rat)) < (num : Rat) / (den : Rat) := by grind
  exact absRat_lt_of_bounds h1' h2

private theorem rat_div_add2 {a b d : Rat} :
    a / d + (2 : Rat) * (b / d) = (a + 2 * b) / d := by grind

private theorem rat_div3_add2 {a b d : Rat} (hd3 : d * d * d ≠ 0) (hd : d ≠ 0) :
    a / (d * d * d) + (2 : Rat) * ((b / d) * (b / d) * (b / d)) =
      (a + 2 * (b * b * b)) / (d * d * d) := by grind

private theorem rat_homog_term {u v w d : Rat} (hd : d ≠ 0) (hd3 : d * d * d ≠ 0)
    (hd5 : d * d * d * d * d ≠ 0) :
    (u / d + w / d) * ((w / d) * (v / (d * d * d)) - (w / d) * (w / d) * (w / d) * (u / d)) =
      ((u + w) * (w * v - (w * w * w) * u)) / (d * d * d * d * d) := by grind

private theorem gamma5_homog_rat (w0 wa wb wc d : Rat) (hd : d ≠ 0) :
    gamma5 (w0 / d) (wa / d) (wb / d) (wc / d) =
      (let u3 := w0; let v3 := w0 * w0 * w0
       let u2 := w0 + 2 * wc; let v2 := v3 + 2 * (wc * wc * wc)
       let u1 := u2 + 2 * wb; let v1 := v2 + 2 * (wb * wb * wb)
       let t3 := (u3 + wc) * (wc * v3 - (wc * wc * wc) * u3)
       let t2 := (u2 + wb) * (wb * v2 - (wb * wb * wb) * u2)
       let t1 := (u1 + wa) * (wa * v1 - (wa * wa * wa) * u1)
       (-(t1 + t2 + t3))) / (6 * (d * d * d * d * d)) := by
  have hd3 : d * d * d ≠ 0 := field_mul_ne_zero (field_mul_ne_zero hd hd) hd
  have hd5 : d * d * d * d * d ≠ 0 := field_mul_ne_zero (field_mul_ne_zero hd3 hd) hd
  have h6 : (6 : Rat) ≠ 0 := by decide +kernel
  have h6d5 : 6 * (d * d * d * d * d) ≠ 0 := field_mul_ne_zero h6 hd5
  have hv3 : (w0 / d) * (w0 / d) * (w0 / d) = (w0 * w0 * w0) / (d * d * d) := by grind
  have hu2 : w0 / d + 2 * (wc / d) = (w0 + 2 * wc) / d := rat_div_add2
  have hv2 : (w0 / d) * (w0 / d) * (w0 / d) + 2 * ((wc / d) * (wc / d) * (wc / d)) =
      (w0 * w0 * w0 + 2 * (wc * wc * wc)) / (d * d * d) := by
    rw [hv3]; exact rat_div3_add2 hd3 hd
  have hu1 : (w0 / d + 2 * (wc / d)) + 2 * (wb / d) = ((w0 + 2 * wc) + 2 * wb) / d := by
    rw [hu2]; exact rat_div_add2
  have hv1 : ((w0 / d) * (w0 / d) * (w0 / d) + 2 * ((wc / d) * (wc / d) * (wc / d))) +
      2 * ((wb / d) * (wb / d) * (wb / d)) =
      ((w0 * w0 * w0 + 2 * (wc * wc * wc)) + 2 * (wb * wb * wb)) / (d * d * d) := by
    rw [hv2]; exact rat_div3_add2 hd3 hd
  dsimp only [gamma5]
  rw [hu1, hv1, hu2, hv2, hv3]
  rw [rat_homog_term hd hd3 hd5, rat_homog_term hd hd3 hd5, rat_homog_term hd hd3 hd5]
  grind

private theorem gamma5_solA_eq (w0a wa wb wc : Int) :
    gamma5 ((w0a : Rat) / (d110 : Rat)) ((wa : Rat) / (d110 : Rat))
      ((wb : Rat) / (d110 : Rat)) ((wc : Rat) / (d110 : Rat)) =
      (gamma5Num w0a wa wb wc : Rat) / ((6 * p5 d110 : Int) : Rat) := by
  have hd : (d110 : Rat) ≠ 0 := by
    intro h; exact absurd (congrArg Rat.num h) (by decide +kernel)
  have h2R : ((2 : Int) : Rat) = (2 : Rat) := by decide +kernel
  have h6R : ((6 : Int) : Rat) = (6 : Rat) := by decide +kernel
  rw [gamma5_homog_rat _ _ _ _ _ hd]
  simp only [gamma5Num, p5, Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_neg, h2R, h6R]

private theorem g5_neg1k (wa wb wc : Int)
    (h : 1000 * gamma5Num w0Int wa wb wc < (-(1 : Int)) * (6 * p5 d110)) :
    (1 / 1000 : Rat) < absRat (gamma5 w0SolA ((wa : Rat) / (d110 : Rat))
      ((wb : Rat) / (d110 : Rat)) ((wc : Rat) / (d110 : Rat))) := by
  have hden : 0 < 6 * p5 d110 := by decide +kernel
  have hk : (0 : Int) < 1000 := by decide +kernel
  have hm := rat_div_lt_of_int_lt hden hk h
  have heq : ((-1 : Int) : Rat) / ((1000 : Int) : Rat) = -(1 / 1000 : Rat) := by decide +kernel
  rw [heq, ← gamma5_solA_eq w0Int wa wb wc] at hm
  exact absRat_gt_of_lt_neg hm

private theorem g5_pos1k (wa wb wc : Int)
    (h : (1 : Int) * (6 * p5 d110) < 1000 * gamma5Num w0Int wa wb wc) :
    (1 / 1000 : Rat) < absRat (gamma5 w0SolA ((wa : Rat) / (d110 : Rat))
      ((wb : Rat) / (d110 : Rat)) ((wc : Rat) / (d110 : Rat))) := by
  have hden : 0 < 6 * p5 d110 := by decide +kernel
  have hk : (0 : Int) < 1000 := by decide +kernel
  have hm := rat_lt_div_of_int_lt hden hk h
  have heq : ((1 : Int) : Rat) / ((1000 : Int) : Rat) = (1 / 1000 : Rat) := by decide +kernel
  rw [heq, ← gamma5_solA_eq w0Int wa wb wc] at hm
  exact absRat_gt_of_gt hm (by decide +kernel)

private theorem g5_band (wa wb wc lo hi : Int) (loR hiR : Rat)
    (elo : (lo : Rat) / ((100000 : Int) : Rat) = loR)
    (ehi : (hi : Rat) / ((100000 : Int) : Rat) = hiR)
    (hlo : lo * (6 * p5 d110) < 100000 * gamma5Num w0Int wa wb wc)
    (hhi : 100000 * gamma5Num w0Int wa wb wc < hi * (6 * p5 d110)) :
    loR < gamma5 w0SolA ((wa : Rat) / (d110 : Rat)) ((wb : Rat) / (d110 : Rat)) ((wc : Rat) / (d110 : Rat)) ∧
    gamma5 w0SolA ((wa : Rat) / (d110 : Rat)) ((wb : Rat) / (d110 : Rat)) ((wc : Rat) / (d110 : Rat)) < hiR := by
  have hden : 0 < 6 * p5 d110 := by decide +kernel
  have hk : (0 : Int) < 100000 := by decide +kernel
  have a := rat_lt_div_of_int_lt hden hk hlo
  have b := rat_div_lt_of_int_lt hden hk hhi
  rw [elo, ← gamma5_solA_eq w0Int wa wb wc] at a
  rw [ehi, ← gamma5_solA_eq w0Int wa wb wc] at b
  exact ⟨a, b⟩

theorem solA_d106_certified_power_sums_and_gamma5 :
    sum1Sym w0SolA w1SolA w2SolA w3SolA = 1 ∧
    absRat (sum3Sym w0SolA w1SolA w2SolA w3SolA) < (9 : Rat) / (pow10_33 : Rat) ∧
    absRat (sum5Sym w0SolA w1SolA w2SolA w3SolA) < (4 : Rat) / (pow10_32 : Rat) ∧
    absRat (gamma5 w0SolA w1SolA w2SolA w3SolA) < (9 : Rat) / (pow10_34 : Rat) ∧
    absRat (gamma5 w0SolA w1SolA w2SolA w3SolA) < (2 : Rat) / (pow10_33 : Rat) ∧
    (1 / 1000 : Rat) < absRat (gamma5 w0SolA w1SolA w3SolA w2SolA) ∧
    (1 / 1000 : Rat) < absRat (gamma5 w0SolA w2SolA w1SolA w3SolA) ∧
    (1 / 1000 : Rat) < absRat (gamma5 w0SolA w2SolA w3SolA w1SolA) ∧
    (1 / 1000 : Rat) < absRat (gamma5 w0SolA w3SolA w1SolA w2SolA) ∧
    (1 / 1000 : Rat) < absRat (gamma5 w0SolA w3SolA w2SolA w1SolA) ∧
    (-(13781 / 100000 : Rat) < gamma5 w0SolA w1SolA w3SolA w2SolA ∧
     gamma5 w0SolA w1SolA w3SolA w2SolA < -(13780 / 100000 : Rat)) ∧
    ((207 / 100000 : Rat) < gamma5 w0SolA w2SolA w1SolA w3SolA ∧
     gamma5 w0SolA w2SolA w1SolA w3SolA < (209 / 100000 : Rat)) ∧
    (-(65511 / 100000 : Rat) < gamma5 w0SolA w2SolA w3SolA w1SolA ∧
     gamma5 w0SolA w2SolA w3SolA w1SolA < -(65510 / 100000 : Rat)) ∧
    (-(113081 / 100000 : Rat) < gamma5 w0SolA w3SolA w1SolA w2SolA ∧
     gamma5 w0SolA w3SolA w1SolA w2SolA < -(113080 / 100000 : Rat)) ∧
    (-(137249 / 100000 : Rat) < gamma5 w0SolA w3SolA w2SolA w1SolA ∧
     gamma5 w0SolA w3SolA w2SolA w1SolA < -(137247 / 100000 : Rat)) := by
  have hd3 : 0 < d110 * d110 * d110 := by decide +kernel
  have hd5 : 0 < p5 d110 := by decide +kernel
  have h6d4 : 0 < 6 * p5 d110 := by decide +kernel
  have hk34 : (0 : Int) < pow10_34 := by decide +kernel
  have hk33 : (0 : Int) < pow10_33 := by decide +kernel
  have hk32 : (0 : Int) < pow10_32 := by decide +kernel
  have hdR : (d110 : Rat) ≠ 0 := by intro h; exact absurd (congrArg Rat.num h) (by decide +kernel)
  have h2R : ((2 : Int) : Rat) = (2 : Rat) := by decide +kernel
  have h4R : ((4 : Int) : Rat) = (4 : Rat) := by decide +kernel
  have h9R : ((9 : Int) : Rat) = (9 : Rat) := by decide +kernel
  have hs1 : sum1Sym w0SolA w1SolA w2SolA w3SolA = 1 := by
    simp only [sum1Sym, w0SolA, w1SolA, w2SolA, w3SolA]
    have hsumI : ((sum1Num w0Int w1Int w2Int w3Int : Int) : Rat) = (d110 : Rat) :=
      congrArg (fun z : Int => (z : Rat)) int_sum1_eq
    simp only [sum1Num, Rat.intCast_add, Rat.intCast_mul, h2R] at hsumI
    grind
  have hs3 : sum3Sym w0SolA w1SolA w2SolA w3SolA =
      (sum3Num w0Int w1Int w2Int w3Int : Rat) / ((d110 * d110 * d110 : Int) : Rat) := by
    simp only [sum3Sym, sum3Num, w0SolA, w1SolA, w2SolA, w3SolA, Rat.intCast_add, Rat.intCast_mul, h2R]; grind
  have hs5 : sum5Sym w0SolA w1SolA w2SolA w3SolA =
      (sum5Num w0Int w1Int w2Int w3Int : Rat) / ((p5 d110 : Int) : Rat) := by
    simp only [sum5Sym, sum5Num, p5, w0SolA, w1SolA, w2SolA, w3SolA, Rat.intCast_add, Rat.intCast_mul, h2R]; grind
  have hb3 := rat_abs_lt_of_int_bounds hd3 hk33 int_sum3_exact_bound.1 int_sum3_exact_bound.2
  rw [← hs3, h9R] at hb3
  have hb5 := rat_abs_lt_of_int_bounds hd5 hk32 int_sum5_exact_bound.1 int_sum5_exact_bound.2
  rw [← hs5, h4R] at hb5
  have hg34 := rat_abs_lt_of_int_bounds h6d4 hk34 int_gamma5_canon_bound.1 int_gamma5_canon_bound.2
  rw [← gamma5_solA_eq w0Int w1Int w2Int w3Int, h9R] at hg34
  have hg33 := rat_abs_lt_of_int_bounds h6d4 hk33 int_gamma5_canon_bound_33.1 int_gamma5_canon_bound_33.2
  rw [← gamma5_solA_eq w0Int w1Int w2Int w3Int, h2R] at hg33
  exact ⟨hs1, hb3, hb5, hg34, hg33,
    g5_neg1k w1Int w3Int w2Int int_gamma5_perm_w132.1,
    g5_pos1k w2Int w1Int w3Int int_gamma5_perm_w213.1,
    g5_neg1k w2Int w3Int w1Int int_gamma5_perm_w231.1,
    g5_neg1k w3Int w1Int w2Int int_gamma5_perm_w312.1,
    g5_neg1k w3Int w2Int w1Int int_gamma5_perm_w321.1,
    g5_band w1Int w3Int w2Int (-13781) (-13780) _ _ (by decide +kernel) (by decide +kernel)
      int_gamma5_perm_w132.2.1 int_gamma5_perm_w132.2.2,
    g5_band w2Int w1Int w3Int 207 209 _ _ (by decide +kernel) (by decide +kernel)
      int_gamma5_perm_w213.2.1 int_gamma5_perm_w213.2.2,
    g5_band w2Int w3Int w1Int (-65511) (-65510) _ _ (by decide +kernel) (by decide +kernel)
      int_gamma5_perm_w231.2.1 int_gamma5_perm_w231.2.2,
    g5_band w3Int w1Int w2Int (-113081) (-113080) _ _ (by decide +kernel) (by decide +kernel)
      int_gamma5_perm_w312.2.1 int_gamma5_perm_w312.2.2,
    g5_band w3Int w2Int w1Int (-137249) (-137247) _ _ (by decide +kernel) (by decide +kernel)
      int_gamma5_perm_w321.2.1 int_gamma5_perm_w321.2.2⟩

theorem solA_lit_d106_certified :
    absRat (sum1Sym w0LitSolA w1SolA w2SolA w3SolA - 1) < (5 : Rat) / (pow10_33 : Rat) ∧
    absRat (sum3Sym w0LitSolA w1SolA w2SolA w3SolA) < (16 : Rat) / (pow10_33 : Rat) ∧
    absRat (sum5Sym w0LitSolA w1SolA w2SolA w3SolA) < (33 : Rat) / (pow10_33 : Rat) ∧
    absRat (gamma5 w0LitSolA w1SolA w2SolA w3SolA) < (8 : Rat) / (pow10_34 : Rat) := by
  have hd : 0 < d110 := by decide +kernel
  have hd3 : 0 < d110 * d110 * d110 := by decide +kernel
  have hd5 : 0 < p5 d110 := by decide +kernel
  have h6d4 : 0 < 6 * p5 d110 := by decide +kernel
  have hk34 : (0 : Int) < pow10_34 := by decide +kernel
  have hk33 : (0 : Int) < pow10_33 := by decide +kernel
  have hdR : (d110 : Rat) ≠ 0 := by intro h; exact absurd (congrArg Rat.num h) (by decide +kernel)
  have h2R : ((2 : Int) : Rat) = (2 : Rat) := by decide +kernel
  have h5R : ((5 : Int) : Rat) = (5 : Rat) := by decide +kernel
  have h8R : ((8 : Int) : Rat) = (8 : Rat) := by decide +kernel
  have h16R : ((16 : Int) : Rat) = (16 : Rat) := by decide +kernel
  have h33R : ((33 : Int) : Rat) = (33 : Rat) := by decide +kernel
  have hs1 : sum1Sym w0LitSolA w1SolA w2SolA w3SolA - 1 =
      ((sum1Num w0LitInt w1Int w2Int w3Int - d110 : Int) : Rat) / (d110 : Rat) := by
    simp only [sum1Sym, sum1Num, w0LitSolA, w1SolA, w2SolA, w3SolA,
      Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, h2R]; grind
  have hs3 : sum3Sym w0LitSolA w1SolA w2SolA w3SolA =
      (sum3Num w0LitInt w1Int w2Int w3Int : Rat) / ((d110 * d110 * d110 : Int) : Rat) := by
    simp only [sum3Sym, sum3Num, w0LitSolA, w1SolA, w2SolA, w3SolA, Rat.intCast_add, Rat.intCast_mul, h2R]; grind
  have hs5 : sum5Sym w0LitSolA w1SolA w2SolA w3SolA =
      (sum5Num w0LitInt w1Int w2Int w3Int : Rat) / ((p5 d110 : Int) : Rat) := by
    simp only [sum5Sym, sum5Num, p5, w0LitSolA, w1SolA, w2SolA, w3SolA, Rat.intCast_add, Rat.intCast_mul, h2R]; grind
  have hb1 := rat_abs_lt_of_int_bounds hd hk33 int_w0lit_bounds.1 int_w0lit_bounds.2.1
  rw [← hs1, h5R] at hb1
  have hb3 := rat_abs_lt_of_int_bounds hd3 hk33 int_w0lit_bounds.2.2.1 int_w0lit_bounds.2.2.2.1
  rw [← hs3, h16R] at hb3
  have hb5 := rat_abs_lt_of_int_bounds hd5 hk33 int_w0lit_bounds.2.2.2.2.1 int_w0lit_bounds.2.2.2.2.2.1
  rw [← hs5, h33R] at hb5
  have hg := rat_abs_lt_of_int_bounds h6d4 hk34 int_w0lit_bounds.2.2.2.2.2.2.1 int_w0lit_bounds.2.2.2.2.2.2.2
  rw [← gamma5_solA_eq w0LitInt w1Int w2Int w3Int, h8R] at hg
  exact ⟨hb1, hb3, hb5, hg⟩

theorem bch_substep_commutator_decay (r : Rat) (h0 : 0 ≤ r) (hr : r ≤ (2 / 25 : Rat)) :
    (r * r ≤ (4 / 625 : Rat) ∧ r * r < 1) ∧
    (sum1Sym w0SolA w1SolA w2SolA w3SolA = 1 ∧
     absRat (sum3Sym w0SolA w1SolA w2SolA w3SolA) < (9 : Rat) / (pow10_33 : Rat) ∧
     absRat (sum5Sym w0SolA w1SolA w2SolA w3SolA) < (4 : Rat) / (pow10_32 : Rat) ∧
     absRat (gamma5 w0SolA w1SolA w2SolA w3SolA) < (9 : Rat) / (pow10_34 : Rat) ∧
     (1 / 1000 : Rat) < absRat (gamma5 w0SolA w3SolA w2SolA w1SolA)) := by
  have hn := nyquist_substep_bound r h0 hr
  rcases solA_d106_certified_power_sums_and_gamma5 with ⟨hs1, hs3, hs5, hgc34, _, _, _, _, _, hperm321, _⟩
  exact ⟨⟨hn.1, hn.2.1⟩, hs1, hs3, hs5, hgc34, hperm321⟩

end TriBodyVol2
