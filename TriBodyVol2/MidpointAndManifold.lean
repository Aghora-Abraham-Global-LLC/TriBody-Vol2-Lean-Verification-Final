import TriBodyVol2.Core

namespace TriBodyVol2

/-- Extended 6N phase-space state per body: (q, p, x, y). -/
@[ext]
structure ExtPair (R : Type u) where
  q : Vec3 R
  p : Vec3 R
  x : Vec3 R
  y : Vec3 R
  deriving DecidableEq, Repr

@[simp] def isDiag {R : Type u} (st : ExtPair R) : Prop :=
  st.q = st.x ∧ st.p = st.y

/-- Implicit midpoint fixed-point relation (Prop. 2.1a). -/
@[simp] def isMidpointStep {K : Type u} [Lean.Grind.Field K]
    (F : Vec3 K × Vec3 K → Vec3 K × Vec3 K) (h : K) (z0 z1 : Vec3 K × Vec3 K) : Prop :=
  let half := (2 : K)⁻¹
  let zmid := (smul3 half (add3 z0.1 z1.1), smul3 half (add3 z0.2 z1.2))
  let d := F zmid
  z1.1 = add3 z0.1 (smul3 h d.1) ∧ z1.2 = add3 z0.2 (smul3 h d.2)

theorem midpoint_involution {K : Type u} [Lean.Grind.Field K]
    (F : Vec3 K × Vec3 K → Vec3 K × Vec3 K) (h : K) (z0 z1 : Vec3 K × Vec3 K)
    (hm : isMidpointStep F h z0 z1) :
    isMidpointStep F (-h) z1 z0 := by
  have hmid : (smul3 ((2 : K)⁻¹) (add3 z1.1 z0.1), smul3 ((2 : K)⁻¹) (add3 z1.2 z0.2)) =
      (smul3 ((2 : K)⁻¹) (add3 z0.1 z1.1), smul3 ((2 : K)⁻¹) (add3 z0.2 z1.2)) := by
    ext <;> simp <;> grind
  simp only [isMidpointStep] at hm ⊢
  rw [hmid]
  rcases hm with ⟨h1, h2⟩
  have hx1 := congrArg Vec3.x h1; have hy1 := congrArg Vec3.y h1; have hz1 := congrArg Vec3.z h1
  have hx2 := congrArg Vec3.x h2; have hy2 := congrArg Vec3.y h2; have hz2 := congrArg Vec3.z h2
  simp only [add3, smul3] at hx1 hy1 hz1 hx2 hy2 hz2
  constructor <;> ext <;> simp only [add3, smul3] <;> grind

/-- Exact m-iteration Picard midpoint flow (Eq. 2.1). -/
@[simp] def picardMid {R : Type u} [Add R] [Mul R]
    (F : Vec3 R × Vec3 R → Vec3 R × Vec3 R) (h2 : R) (z0 : Vec3 R × Vec3 R) :
    Nat → Vec3 R × Vec3 R
  | 0 => z0
  | m + 1 =>
    let d := F (picardMid F h2 z0 m)
    (add3 z0.1 (smul3 h2 d.1), add3 z0.2 (smul3 h2 d.2))

@[simp] def phiMid {R : Type u} [Add R] [Mul R]
    (F : Vec3 R × Vec3 R → Vec3 R × Vec3 R) (h h2 : R) (m : Nat) (z0 : Vec3 R × Vec3 R) :
    Vec3 R × Vec3 R :=
  let d := F (picardMid F h2 z0 m)
  (add3 z0.1 (smul3 h d.1), add3 z0.2 (smul3 h d.2))

@[simp] def phiA {R : Type u} [Add R] [Mul R]
    (F : Vec3 R × Vec3 R → Vec3 R × Vec3 R) (h h2 : R) (m : Nat) (st : ExtPair R) : ExtPair R :=
  let r := phiMid F h h2 m (st.q, st.y)
  ⟨r.1, st.p, st.x, r.2⟩

@[simp] def phiB {R : Type u} [Add R] [Mul R]
    (F : Vec3 R × Vec3 R → Vec3 R × Vec3 R) (h h2 : R) (m : Nat) (st : ExtPair R) : ExtPair R :=
  let r := phiMid F h h2 m (st.x, st.p)
  ⟨st.q, r.2, r.1, st.y⟩

/-- Exact sinCosDD omega-coupling rotation phi_C^h (Eq. 2.3). -/
@[simp] def phiC {R : Type u} [Add R] [Sub R] [Mul R]
    (sn cs half : R) (st : ExtPair R) : ExtPair R :=
  let dq := sub3 st.q st.x
  let dp := sub3 st.p st.y
  let cq := smul3 half (add3 st.q st.x)
  let cp := smul3 half (add3 st.p st.y)
  let rdq := add3 (smul3 cs dq) (smul3 sn dp)
  let rdp := sub3 (smul3 cs dp) (smul3 sn dq)
  let hrq := smul3 half rdq
  let hrp := smul3 half rdp
  ⟨add3 cq hrq, add3 cp hrp, sub3 cq hrq, sub3 cp hrp⟩

theorem omega_rotation_mat2_det_and_inv {R : Type u} [Lean.Grind.CommRing R]
    (sn cs : R) (hrot : cs * cs + sn * sn = 1) :
    let rot : Mat2 R := ⟨cs, sn, -sn, cs⟩
    let rotInv : Mat2 R := ⟨cs, -sn, sn, cs⟩
    det2 rot = 1 ∧ mul2 rotInv rot = eye2 := by
  refine ⟨by simp; grind, by ext <;> simp <;> grind⟩

theorem phiC_com_invariant {K : Type u} [Lean.Grind.Field K]
    (sn cs : K) (h2 : (2 : K) ≠ 0) (st : ExtPair K) :
    let st' := phiC sn cs (2 : K)⁻¹ st
    add3 st'.q st'.x = add3 st.q st.x ∧ add3 st'.p st'.y = add3 st.p st.y := by
  constructor <;> ext <;> simp <;> grind

theorem phiC_transverse_norm_invariant {K : Type u} [Lean.Grind.Field K]
    (sn cs : K) (h2 : (2 : K) ≠ 0) (hrot : cs * cs + sn * sn = 1) (st : ExtPair K) :
    let st' := phiC sn cs (2 : K)⁻¹ st
    sqNorm3 (sub3 st'.q st'.x) + sqNorm3 (sub3 st'.p st'.y) =
      sqNorm3 (sub3 st.q st.x) + sqNorm3 (sub3 st.p st.y) := by
  simp only [phiC, sqNorm3, dot3, sub3, add3, smul3]
  grind

theorem phiC_reversible {K : Type u} [Lean.Grind.Field K]
    (sn cs : K) (h2 : (2 : K) ≠ 0) (hrot : cs * cs + sn * sn = 1) (st : ExtPair K) :
    phiC (-sn) cs (2 : K)⁻¹ (phiC sn cs (2 : K)⁻¹ st) = st := by
  ext <;> simp <;> grind

theorem phiC_diag_fixed {K : Type u} [Lean.Grind.Field K]
    (sn cs : K) (h2 : (2 : K) ≠ 0) (st : ExtPair K) (hd : isDiag st) :
    phiC sn cs (2 : K)⁻¹ st = st := by
  rcases hd with ⟨hqx, hpy⟩
  ext <;> simp [hqx, hpy] <;> grind

/-- Abstract symmetric Strang-2 & palindromic composition reversibility. -/
@[simp] def strang2Step {R α : Type u} [Mul R]
    (phiAStep phiBStep phiCStep : R → α → α) (half : R) (dt : R) (z : α) : α :=
  phiAStep (half * dt) (phiBStep (half * dt) (phiCStep dt
    (phiBStep (half * dt) (phiAStep (half * dt) z))))

theorem strang2Step_reversible {R α : Type u} [Lean.Grind.CommRing R]
    (phiAStep phiBStep phiCStep : R → α → α) (half : R)
    (hA : ∀ h z, phiAStep (-h) (phiAStep h z) = z)
    (hB : ∀ h z, phiBStep (-h) (phiBStep h z) = z)
    (hC : ∀ h z, phiCStep (-h) (phiCStep h z) = z)
    (dt : R) (z : α) :
    strang2Step phiAStep phiBStep phiCStep half (-dt)
      (strang2Step phiAStep phiBStep phiCStep half dt z) = z := by
  have hm : half * (-dt) = -(half * dt) := by grind
  simp only [strang2Step, hm, hA, hB, hC]

@[simp] def composeSym {R α : Type u} [Mul R]
    (step : R → α → α) : List R → R → α → α
  | [], _, z => z
  | w :: ws, dt, z => composeSym step ws dt (step (w * dt) z)

theorem composeSym_append {R α : Type u} [Mul R]
    (step : R → α → α) (a b : List R) (dt : R) (z : α) :
    composeSym step (a ++ b) dt z = composeSym step b dt (composeSym step a dt z) := by
  induction a generalizing z with
  | nil => rfl
  | cons w ws ih => simp [composeSym, ih]

theorem composeSym_reverse_cancel {R α : Type u} [Lean.Grind.CommRing R]
    (step : R → α → α) (hrev : ∀ h z, step (-h) (step h z) = z)
    (ws : List R) (dt : R) (z : α) :
    composeSym step ws.reverse (-dt) (composeSym step ws dt z) = z := by
  induction ws generalizing z with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.reverse_cons, composeSym, composeSym_append]
    rw [ih]
    have hm : w * (-dt) = -(w * dt) := by grind
    rw [hm, hrev]

theorem composeSym_palindromic_reversible {R α : Type u} [Lean.Grind.CommRing R]
    (step : R → α → α) (hrev : ∀ h z, step (-h) (step h z) = z)
    (ws : List R) (hpal : ws.reverse = ws) (dt : R) (z : α) :
    composeSym step ws (-dt) (composeSym step ws dt z) = z := by
  have hc := composeSym_reverse_cancel step hrev ws dt z
  rw [hpal] at hc
  exact hc

/-- Core Paper Contract #1: Tao extended midpoint & palindromic S6 reversibility. -/
theorem tao_extended_midpoint_reversibility {K α : Type u} [Lean.Grind.Field K]
    (F : Vec3 K × Vec3 K → Vec3 K × Vec3 K) (h : K) (z0 z1 : Vec3 K × Vec3 K)
    (sn cs : K) (h2 : (2 : K) ≠ 0) (hrot : cs * cs + sn * sn = 1) (st : ExtPair K)
    (step : K → α → α) (hrev : ∀ t a, step (-t) (step t a) = a)
    (w1 w2 w3 w0 dt : K) (a : α) :
    (isMidpointStep F h z0 z1 → isMidpointStep F (-h) z1 z0) ∧
    (phiC (-sn) cs (2 : K)⁻¹ (phiC sn cs (2 : K)⁻¹ st) = st) ∧
    (composeSym step [w1, w2, w3, w0, w3, w2, w1] (-dt)
      (composeSym step [w1, w2, w3, w0, w3, w2, w1] dt a) = a) := by
  refine ⟨midpoint_involution F h z0 z1, phiC_reversible sn cs h2 hrot st, ?_⟩
  exact composeSym_palindromic_reversible step hrev [w1, w2, w3, w0, w3, w2, w1] rfl dt a

/-- Finite-m Strang-2 Picard step on ExtPair and exact diagonal preservation. -/
@[simp] def strang2Picard {K : Type u} [Lean.Grind.Field K]
    (F : Vec3 K × Vec3 K → Vec3 K × Vec3 K) (rotFor : K → K × K)
    (m : Nat) (dt : K) (st : ExtPair K) : ExtPair K :=
  let half := (2 : K)⁻¹
  let h := half * dt
  let h2 := half * h
  let sc := rotFor dt
  let s1 := phiA F h h2 m st
  let s2 := phiB F h h2 m s1
  let s3 := phiC sc.1 sc.2 half s2
  let s4 := phiB F h h2 m s3
  phiA F h h2 m s4

theorem strang2Picard_preserves_diag {K : Type u} [Lean.Grind.Field K]
    (F : Vec3 K × Vec3 K → Vec3 K × Vec3 K) (rotFor : K → K × K)
    (m : Nat) (dt : K) (st : ExtPair K) (h2 : (2 : K) ≠ 0) (hd : isDiag st) :
    isDiag (strang2Picard F rotFor m dt st) := by
  rcases hd with ⟨hqx, hpy⟩
  have h12 : ∀ (s : ExtPair K) (h hh : K), isDiag s → isDiag (phiB F h hh m (phiA F h hh m s)) := by
    intro s h hh hs
    rcases hs with ⟨hsx, hsy⟩
    simp [isDiag, phiA, phiB, hsx, hsy]
  have hL : isDiag (phiB F ((2 : K)⁻¹ * dt) ((2 : K)⁻¹ * ((2 : K)⁻¹ * dt)) m
      (phiA F ((2 : K)⁻¹ * dt) ((2 : K)⁻¹ * ((2 : K)⁻¹ * dt)) m st)) :=
    h12 st _ _ ⟨hqx, hpy⟩
  have hC : isDiag (phiC (rotFor dt).1 (rotFor dt).2 (2 : K)⁻¹
      (phiB F ((2 : K)⁻¹ * dt) ((2 : K)⁻¹ * ((2 : K)⁻¹ * dt)) m
        (phiA F ((2 : K)⁻¹ * dt) ((2 : K)⁻¹ * ((2 : K)⁻¹ * dt)) m st))) := by
    rw [phiC_diag_fixed _ _ h2 _ hL]
    exact hL
  exact h12 _ _ _ hC

theorem composeSym_preserves_diag {K : Type u} [Lean.Grind.Field K]
    (F : Vec3 K × Vec3 K → Vec3 K × Vec3 K) (rotFor : K → K × K)
    (m : Nat) (ws : List K) (dt : K) (st : ExtPair K) (h2 : (2 : K) ≠ 0) (hd : isDiag st) :
    isDiag (composeSym (strang2Picard F rotFor m) ws dt st) := by
  induction ws generalizing st with
  | nil => exact hd
  | cons w ws ih =>
    simp only [composeSym]
    exact ih _ (strang2Picard_preserves_diag F rotFor m (w * dt) st h2 hd)

/-- Core Paper Contract #3: Finite-m M_diag parity & zero transverse norm defect. -/
theorem manifold_projection_parity_contract {K : Type u} [Lean.Grind.Field K]
    (F : Vec3 K × Vec3 K → Vec3 K × Vec3 K) (rotFor : K → K × K)
    (m : Nat) (ws : List K) (dt : K) (st : ExtPair K) (h2 : (2 : K) ≠ 0) (hd : isDiag st) :
    let st' := composeSym (strang2Picard F rotFor m) ws dt st
    isDiag st' ∧ sqNorm3 (sub3 st'.q st'.x) + sqNorm3 (sub3 st'.p st'.y) = 0 := by
  have hd' := composeSym_preserves_diag F rotFor m ws dt st h2 hd
  refine ⟨hd', ?_⟩
  rcases hd' with ⟨hqx, hpy⟩
  simp [sqNorm3, dot3, sub3, hqx, hpy]; grind

end TriBodyVol2
