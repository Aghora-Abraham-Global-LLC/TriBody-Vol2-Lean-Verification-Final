import TriBodyVol2.Core
import TriBodyVol2.Yoshida6AndPermutation

namespace TriBodyVol2

/-- Graded free associative algebra Q<L, C3, C5> truncated modulo weight >= 6
    (deg(L)=1, deg(C3)=3, deg(C5)=5), with 13 basis monomials. -/
@[ext]
structure WAlg5 where
  c0 : Rat
  c1L : Rat
  c2LL : Rat
  c3LLL : Rat
  c3C3 : Rat
  c4LLLL : Rat
  c4LC3 : Rat
  c4C3L : Rat
  c5LLLLL : Rat
  c5LLC3 : Rat
  c5LC3L : Rat
  c5C3LL : Rat
  c5C5 : Rat
  deriving DecidableEq, Repr

@[simp] def one5 : WAlg5 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

@[simp] def add5 (a b : WAlg5) : WAlg5 :=
  ⟨a.c0 + b.c0, a.c1L + b.c1L, a.c2LL + b.c2LL,
   a.c3LLL + b.c3LLL, a.c3C3 + b.c3C3,
   a.c4LLLL + b.c4LLLL, a.c4LC3 + b.c4LC3, a.c4C3L + b.c4C3L,
   a.c5LLLLL + b.c5LLLLL, a.c5LLC3 + b.c5LLC3, a.c5LC3L + b.c5LC3L,
   a.c5C3LL + b.c5C3LL, a.c5C5 + b.c5C5⟩

@[simp] def sub5 (a b : WAlg5) : WAlg5 :=
  ⟨a.c0 - b.c0, a.c1L - b.c1L, a.c2LL - b.c2LL,
   a.c3LLL - b.c3LLL, a.c3C3 - b.c3C3,
   a.c4LLLL - b.c4LLLL, a.c4LC3 - b.c4LC3, a.c4C3L - b.c4C3L,
   a.c5LLLLL - b.c5LLLLL, a.c5LLC3 - b.c5LLC3, a.c5LC3L - b.c5LC3L,
   a.c5C3LL - b.c5C3LL, a.c5C5 - b.c5C5⟩

@[simp] def smul5 (s : Rat) (a : WAlg5) : WAlg5 :=
  ⟨s * a.c0, s * a.c1L, s * a.c2LL, s * a.c3LLL, s * a.c3C3,
   s * a.c4LLLL, s * a.c4LC3, s * a.c4C3L,
   s * a.c5LLLLL, s * a.c5LLC3, s * a.c5LC3L, s * a.c5C3LL, s * a.c5C5⟩

@[simp] def mul5 (a b : WAlg5) : WAlg5 :=
  { c0 := a.c0 * b.c0
  , c1L := a.c0 * b.c1L + a.c1L * b.c0
  , c2LL := a.c0 * b.c2LL + a.c1L * b.c1L + a.c2LL * b.c0
  , c3LLL := a.c0 * b.c3LLL + a.c1L * b.c2LL + a.c2LL * b.c1L + a.c3LLL * b.c0
  , c3C3 := a.c0 * b.c3C3 + a.c3C3 * b.c0
  , c4LLLL := a.c0 * b.c4LLLL + a.c1L * b.c3LLL + a.c2LL * b.c2LL + a.c3LLL * b.c1L + a.c4LLLL * b.c0
  , c4LC3 := a.c0 * b.c4LC3 + a.c1L * b.c3C3 + a.c4LC3 * b.c0
  , c4C3L := a.c0 * b.c4C3L + a.c3C3 * b.c1L + a.c4C3L * b.c0
  , c5LLLLL := a.c0 * b.c5LLLLL + a.c1L * b.c4LLLL + a.c2LL * b.c3LLL +
      a.c3LLL * b.c2LL + a.c4LLLL * b.c1L + a.c5LLLLL * b.c0
  , c5LLC3 := a.c0 * b.c5LLC3 + a.c1L * b.c4LC3 + a.c2LL * b.c3C3 + a.c5LLC3 * b.c0
  , c5LC3L := a.c0 * b.c5LC3L + a.c1L * b.c4C3L + a.c4LC3 * b.c1L + a.c5LC3L * b.c0
  , c5C3LL := a.c0 * b.c5C3LL + a.c3C3 * b.c2LL + a.c4C3L * b.c1L + a.c5C3LL * b.c0
  , c5C5 := a.c0 * b.c5C5 + a.c5C5 * b.c0 }

theorem mul5_assoc (a b c : WAlg5) : mul5 (mul5 a b) c = mul5 a (mul5 b c) := by
  ext <;> simp only [mul5] <;> grind

theorem mul5_7_reassoc (a b c d : WAlg5) :
    mul5 a (mul5 b (mul5 c (mul5 d (mul5 c (mul5 b a))))) =
      mul5 a (mul5 (mul5 b (mul5 (mul5 c (mul5 d c)) b)) a) := by
  simp only [mul5_assoc]

@[simp] def gen5b (a1 a3 a5 g : Rat) : WAlg5 :=
  ⟨0, a1, 0, 0, a3, 0, 0, 0, 0, g, -(2 : Rat) * g, g, a5⟩

@[simp] def exp5Gen (a1 a3 a5 g : Rat) : WAlg5 :=
  ⟨1, a1, (a1 * a1) / 2, (a1 * a1 * a1) / 6, a3,
   (a1 * a1 * a1 * a1) / 24, (a1 * a3) / 2, (a1 * a3) / 2,
   (a1 * a1 * a1 * a1 * a1) / 120,
   (a1 * a1 * a3) / 6 + g, (a1 * a1 * a3) / 6 - 2 * g, (a1 * a1 * a3) / 6 + g, a5⟩

@[simp] def exp5 (x : WAlg5) : WAlg5 :=
  let x2 := mul5 x x
  let x3 := mul5 x2 x
  let x4 := mul5 x3 x
  let x5 := mul5 x4 x
  add5 one5 (add5 x (add5 (smul5 (1 / 2 : Rat) x2)
    (add5 (smul5 (1 / 6 : Rat) x3) (add5 (smul5 (1 / 24 : Rat) x4) (smul5 (1 / 120 : Rat) x5)))))

@[simp] def log5 (e : WAlg5) : WAlg5 :=
  let u := sub5 e one5
  let u2 := mul5 u u
  let u3 := mul5 u2 u
  let u4 := mul5 u3 u
  let u5 := mul5 u4 u
  add5 u (add5 (smul5 (-(1 / 2 : Rat)) u2)
    (add5 (smul5 (1 / 3 : Rat) u3) (add5 (smul5 (-(1 / 4 : Rat)) u4) (smul5 (1 / 5 : Rat) u5))))

theorem exp5_gen5b_eq (a1 a3 a5 g : Rat) :
    exp5 (gen5b a1 a3 a5 g) = exp5Gen a1 a3 a5 g := by
  ext <;> simp only [exp5, gen5b, exp5Gen, one5, add5, smul5, mul5] <;> grind

theorem log5_exp5Gen_eq (a1 a3 a5 g : Rat) :
    log5 (exp5Gen a1 a3 a5 g) = gen5b a1 a3 a5 g := by
  ext <;> simp only [log5, exp5Gen, gen5b, one5, add5, sub5, smul5, mul5] <;> grind

theorem mul5_exp5Gen_sym3 (x1 x3 x5 y1 y3 y5 g : Rat) :
    mul5 (exp5Gen x1 x3 x5 0) (mul5 (exp5Gen y1 y3 y5 g) (exp5Gen x1 x3 x5 0)) =
      exp5Gen (2 * x1 + y1) (2 * x3 + y3) (2 * x5 + y5)
        (g - ((y1 + x1) * (x1 * y3 - x3 * y1)) / 6) := by
  ext <;> simp only [exp5Gen, mul5] <;> grind

theorem sym3_bch_deg5 (x1 x3 x5 y1 y3 y5 g : Rat) :
    log5 (mul5 (exp5 (gen5b x1 x3 x5 0))
      (mul5 (exp5 (gen5b y1 y3 y5 g)) (exp5 (gen5b x1 x3 x5 0)))) =
      gen5b (2 * x1 + y1) (2 * x3 + y3) (2 * x5 + y5)
        (g - ((y1 + x1) * (x1 * y3 - x3 * y1)) / 6) := by
  rw [exp5_gen5b_eq, exp5_gen5b_eq, mul5_exp5Gen_sym3, log5_exp5Gen_eq]

/-- Universal symbolic non-commutative proof of Theorem 4.1 (DIL-TB2-AUD-02):
    log(prod_{i=1}^7 exp(w_i L + w_i^3 C3 + w_i^5 C5)) in Q<L,C3,C5> mod deg >= 6. -/
theorem yoshida6_7factor_bch_deg5 (w0 w1 w2 w3 : Rat) :
    let f := fun w : Rat => exp5 (gen5b w (w * w * w) (p5 w) 0)
    log5 (mul5 (f w1) (mul5 (f w2) (mul5 (f w3) (mul5 (f w0)
      (mul5 (f w3) (mul5 (f w2) (f w1))))))) =
      gen5b (sum1Sym w0 w1 w2 w3) (sum3Sym w0 w1 w2 w3) (sum5Sym w0 w1 w2 w3)
        (gamma5 w0 w1 w2 w3) := by
  dsimp only
  rw [mul5_7_reassoc]
  simp only [exp5_gen5b_eq]
  rw [mul5_exp5Gen_sym3, mul5_exp5Gen_sym3, mul5_exp5Gen_sym3, log5_exp5Gen_eq]
  ext <;> simp only [gen5b, sum1Sym, sum3Sym, sum5Sym, p5, gamma5] <;> grind

theorem yoshida6_order5_residual_iff_gamma5 (w0 w1 w2 w3 : Rat)
    (hs1 : sum1Sym w0 w1 w2 w3 = 1) (hs3 : sum3Sym w0 w1 w2 w3 = 0)
    (hs5 : sum5Sym w0 w1 w2 w3 = 0) :
    let f := fun w : Rat => exp5 (gen5b w (w * w * w) (p5 w) 0)
    let lg := log5 (mul5 (f w1) (mul5 (f w2) (mul5 (f w3) (mul5 (f w0)
      (mul5 (f w3) (mul5 (f w2) (f w1)))))))
    lg = gen5b 1 0 0 (gamma5 w0 w1 w2 w3) ∧
    (lg.c5LLC3 = 0 ↔ gamma5 w0 w1 w2 w3 = 0) := by
  dsimp only
  rw [yoshida6_7factor_bch_deg5, hs1, hs3, hs5]
  exact ⟨rfl, Iff.rfl⟩

end TriBodyVol2
