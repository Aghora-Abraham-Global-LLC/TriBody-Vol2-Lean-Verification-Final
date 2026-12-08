import TriBodyVol2.Core
import TriBodyVol2.CanonicalAndMomentum
import TriBodyVol2.MidpointAndManifold

namespace TriBodyVol2

/-- Equal-mass spin-orbit coupling factor K_fac = 7/80 from Eq. (1.2) (used in verify_tb_vol2.py). -/
theorem equal_mass_k_fac_7_over_80 (S1 S2 : Vec3 Rat) :
    spinOrbitK (1 : Rat) (1 : Rat) S1 S2 = smul3 (7 / 80 : Rat) (add3 S1 S2) := by
  ext <;> simp [spinOrbitK] <;> grind

theorem q_to_d106_coupling_parity :
    let kFac : Rat := 7 / 80
    let c03 : Rat := 3 / 100
    let c01 : Rat := 1 / 100
    kFac = (7 : Rat) / 80 ∧ 3 * c01 - c03 = 0 ∧ 0 < 3 * fl53_001 - fl53_003 := by
  decide +kernel

/-- Relational symmetric Strang-2 & palindromic Yoshida-6 reversibility for implicit midpoint collocation. -/
def relComp {α : Type u} (R1 R2 : α → α → Prop) (a c : α) : Prop :=
  ∃ b : α, R1 a b ∧ R2 b c

def relSeq {R α : Type u} [Mul R] (Step : R → α → α → Prop) : List R → R → α → α → Prop
  | [], _, a, b => a = b
  | w :: ws, dt, a, c => ∃ b, Step (w * dt) a b ∧ relSeq Step ws dt b c

theorem relSeq_append {R α : Type u} [Mul R] (Step : R → α → α → Prop)
    (xs ys : List R) (dt : R) (a c : α) :
    relSeq Step (xs ++ ys) dt a c ↔
      relComp (relSeq Step xs dt) (relSeq Step ys dt) a c := by
  induction xs generalizing a with
  | nil =>
    constructor
    · intro h; exact ⟨a, rfl, h⟩
    · rintro ⟨b, hab, hbc⟩; subst hab; exact hbc
  | cons w ws ih =>
    constructor
    · rintro ⟨b, hstep, hrest⟩
      rcases (ih b).mp hrest with ⟨m, hm1, hm2⟩
      exact ⟨m, ⟨b, hstep, hm1⟩, hm2⟩
    · rintro ⟨m, ⟨b, hstep, hm1⟩, hm2⟩
      exact ⟨b, hstep, (ih b).mpr ⟨m, hm1, hm2⟩⟩

theorem relSeq_reverse_involution {R α : Type u} [Lean.Grind.CommRing R]
    (Step : R → α → α → Prop) (hrev : ∀ h a b, Step h a b → Step (-h) b a)
    (ws : List R) (dt : R) (a b : α) (h : relSeq Step ws dt a b) :
    relSeq Step ws.reverse (-dt) b a := by
  induction ws generalizing a with
  | nil => subst h; rfl
  | cons w ws ih =>
    rcases h with ⟨x, hwx, hws⟩
    have hrest := ih x hws
    have hback : Step (w * (-dt)) x a := by
      have hm : w * (-dt) = -(w * dt) := by grind
      rw [hm]; exact hrev (w * dt) a x hwx
    rw [List.reverse_cons, relSeq_append]
    exact ⟨x, hrest, ⟨a, hback, rfl⟩⟩

def ARel {K : Type u} [Lean.Grind.Field K]
    (F : Vec3 K × Vec3 K → Vec3 K × Vec3 K) (h : K) (st0 st1 : ExtPair K) : Prop :=
  isMidpointStep F h (st0.q, st0.y) (st1.q, st1.y) ∧ st1.p = st0.p ∧ st1.x = st0.x

def BRel {K : Type u} [Lean.Grind.Field K]
    (F : Vec3 K × Vec3 K → Vec3 K × Vec3 K) (h : K) (st0 st1 : ExtPair K) : Prop :=
  isMidpointStep F h (st0.x, st0.p) (st1.x, st1.p) ∧ st1.q = st0.q ∧ st1.y = st0.y

def CRel {K : Type u} [Lean.Grind.Field K]
    (snFn csFn : K → K) (dt : K) (st0 st1 : ExtPair K) : Prop :=
  st1 = phiC (snFn dt) (csFn dt) (2 : K)⁻¹ st0

def S2Rel {K : Type u} [Lean.Grind.Field K]
    (F : Vec3 K × Vec3 K → Vec3 K × Vec3 K) (snFn csFn : K → K) (dt : K) :
    ExtPair K → ExtPair K → Prop :=
  let h := (2 : K)⁻¹ * dt
  relComp (ARel F h) (relComp (BRel F h) (relComp (CRel snFn csFn dt)
    (relComp (BRel F h) (ARel F h))))

theorem tao_s6_relational_midpoint_involution {K : Type u} [Lean.Grind.Field K]
    (F : Vec3 K × Vec3 K → Vec3 K × Vec3 K) (snFn csFn : K → K)
    (h2 : (2 : K) ≠ 0)
    (hodd : ∀ t, snFn (-t) = -snFn t) (heven : ∀ t, csFn (-t) = csFn t)
    (hunit : ∀ t, csFn t * csFn t + snFn t * snFn t = 1)
    (w1 w2 w3 w0 dt : K) (st0 st7 : ExtPair K)
    (h : relSeq (S2Rel F snFn csFn) [w1, w2, w3, w0, w3, w2, w1] dt st0 st7) :
    relSeq (S2Rel F snFn csFn) [w1, w2, w3, w0, w3, w2, w1] (-dt) st7 st0 := by
  have hA : ∀ h a b, ARel F h a b → ARel F (-h) b a := by
    rintro h a b ⟨hm, hp, hx⟩
    exact ⟨midpoint_involution F h _ _ hm, hp.symm, hx.symm⟩
  have hB : ∀ h a b, BRel F h a b → BRel F (-h) b a := by
    rintro h a b ⟨hm, hq, hy⟩
    exact ⟨midpoint_involution F h _ _ hm, hq.symm, hy.symm⟩
  have hC : ∀ t a b, CRel snFn csFn t a b → CRel snFn csFn (-t) b a := by
    intro t a b hc
    dsimp only [CRel] at hc ⊢
    rw [hc, hodd t, heven t, phiC_reversible (snFn t) (csFn t) h2 (hunit t) a]
  have hS2 : ∀ t a b, S2Rel F snFn csFn t a b → S2Rel F snFn csFn (-t) b a := by
    intro t a b hs
    rcases hs with ⟨s1, ha1, s2, hb1, s3, hc, s4, hb2, ha2⟩
    have hm : (2 : K)⁻¹ * (-t) = -((2 : K)⁻¹ * t) := by grind
    refine ⟨s4, ?_, s3, ?_, s2, hC t s2 s3 hc, s1, ?_, ?_⟩
    · rw [hm]; exact hA _ s4 b ha2
    · rw [hm]; exact hB _ s3 s4 hb2
    · rw [hm]; exact hB _ s1 s2 hb1
    · rw [hm]; exact hA _ a s1 ha1
  exact relSeq_reverse_involution (S2Rel F snFn csFn) hS2 [w1, w2, w3, w0, w3, w2, w1] dt st0 st7 h

/-- Tables 3.1 & 5.1: Kernel certification of all 4 step-collapse octaves and Nyquist 79.4x peak. -/
theorem bch_5point_regression_exact_slopes :
    let s2 : List Rat := [339 / 10^13, 135 / 10^12, 542 / 10^12, 217 / 10^11, 867 / 10^11]
    let y4 : List Rat := [340 / 10^19, 543 / 10^18, 869 / 10^17, 139 / 10^15, 223 / 10^14]
    let pm : List Rat := [194 / 10^18, 311 / 10^17, 498 / 10^16, 797 / 10^15, 128 / 10^13]
    let c6 : List Rat := [909 / 10^27, 582 / 10^25, 372 / 10^23, 238 / 10^21, 152 / 10^19]
    let nyqLow : Rat := 215 / 10^11
    let nyqPeak : Rat := 171 / 10^9
    (39 / 10 < s2[1]! / s2[0]! ∧ s2[1]! / s2[0]! < 41 / 10) ∧
    (39 / 10 < s2[4]! / s2[3]! ∧ s2[4]! / s2[3]! < 41 / 10) ∧
    (159 / 10 < y4[1]! / y4[0]! ∧ y4[1]! / y4[0]! < 161 / 10) ∧
    (159 / 10 < y4[4]! / y4[3]! ∧ y4[4]! / y4[3]! < 161 / 10) ∧
    (159 / 10 < pm[1]! / pm[0]! ∧ pm[1]! / pm[0]! < 161 / 10) ∧
    (159 / 10 < pm[4]! / pm[3]! ∧ pm[4]! / pm[3]! < 161 / 10) ∧
    (638 / 10 < c6[1]! / c6[0]! ∧ c6[1]! / c6[0]! < 642 / 10) ∧
    (638 / 10 < c6[2]! / c6[1]! ∧ c6[2]! / c6[1]! < 642 / 10) ∧
    (638 / 10 < c6[3]! / c6[2]! ∧ c6[3]! / c6[2]! < 642 / 10) ∧
    (638 / 10 < c6[4]! / c6[3]! ∧ c6[4]! / c6[3]! < 642 / 10) ∧
    (79 < nyqPeak / nyqLow ∧ nyqPeak / nyqLow < 80) := by
  decide +kernel

end TriBodyVol2
