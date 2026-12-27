import Jasmine41Pairs

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- One row encodes its price, five label charges, two capacity floors
and the inclusion, binary suffix and joint suffix factors. -/
structure JbrRow where
  w : ℕ
  wd : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ
  t : ℕ
  c : ℕ
  cd : ℕ
  z : ℕ
  zd : ℕ
  a0 : ℕ
  ad0 : ℕ
  l0 : ℕ
  ld0 : ℕ
  u0 : ℕ
  ud0 : ℕ

structure JbrRowOk (x : JbrRow) (k : ℕ) (L : List ℕ) : Prop where
  outside : jbrRep x.wd x.w (1/hbwW k)
  p : x.p = (k+1).factorization 11
  q : x.q = (k+1).factorization 17
  r : x.r = (k+1).factorization 19
  s : x.s = (k+1).factorization 41
  t : x.t = (k+1).factorization 79
  c : jbrRep x.c x.cd (ixbFloor L (ixbExtra 41 ixb41))
  z : jbrRep x.z x.zd (ixbFloor L (ixbExtra 79 ixb79))
  a0 : jbrRep x.a0 x.ad0 (hlpCredit k)
  l0 : jbrRep x.l0 x.ld0 (ixbFloor L hlpCredit)
  u0 : jbrRep x.u0 x.ud0 (ixbFloor L ixbJoint)

def jbrValid : List JbrRow → List ℕ → Prop
  | [], [] => True
  | x::xs, k::L => JbrRowOk x k (k::L) ∧ jbrValid xs L
  | _, _ => False

def jbrOver (x : JbrRow) (p q r s t : ℕ) : Bool :=
  p.blt x.p || q.blt x.q || r.blt x.r || s.blt x.s || t.blt x.t

variable {x : JbrRow} {k : ℕ} {L : List ℕ} {h : ChvVector}
    {o od b0 d0 : ℕ} {u : ℚ} {v : ℚ}

theorem jbr_fits (row : JbrRowOk x k L) (fit : ixbFits h k) :
    jbrOver x h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 = false := by
  obtain ⟨a,b,c,d,e⟩ := fit
  simp only [jbrOver, row.p, row.q, row.r, row.s, row.t, jbr_blt a, jbr_blt b,
    jbr_blt c, jbr_blt d, jbr_blt e, Bool.false_or]

theorem jbr_update (row : JbrRowOk x k L) (I : JbrInputs o od b0 d0 u v) :
    JbrInputs (o*x.wd) (od*x.w) (b0*x.a0) (d0*x.ad0) (u * (1/hbwW k)) (v * hlpCredit k) :=
  ⟨jbr_mul I.outside row.outside, jbr_mul I.primary row.a0⟩

#print axioms jbr_fits
#print axioms jbr_update

end FiveSeedForest
