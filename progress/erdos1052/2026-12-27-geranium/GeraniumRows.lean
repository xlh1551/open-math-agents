import GeraniumPairs

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

open FiveNoFive FiveSuccessorCatalog

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- One row encodes its price, five label charges, two capacity floors
and three sets of inclusion, binary suffix and joint suffix factors. -/
structure GerRow where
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
  a1 : ℕ
  ad1 : ℕ
  l1 : ℕ
  ld1 : ℕ
  u1 : ℕ
  ud1 : ℕ
  a2 : ℕ
  ad2 : ℕ
  l2 : ℕ
  ld2 : ℕ
  u2 : ℕ
  ud2 : ℕ

structure GerRowOk (x : GerRow) (k : ℕ) (L : List ℕ) : Prop where
  outside : gerRep x.wd x.w (1/flbW k)
  p : x.p = (k+1).factorization 11
  q : x.q = (k+1).factorization 17
  r : x.r = (k+1).factorization 19
  s : x.s = (k+1).factorization 53
  t : x.t = (k+1).factorization 79
  c : gerRep x.c x.cd (gznFloor L (gznExtra .primary 53 gzn53))
  z : gerRep x.z x.zd (gznFloor L (gznExtra .primary 79 gzn79))
  a0 : gerRep x.a0 x.ad0 (ffwCredit .primary k)
  l0 : gerRep x.l0 x.ld0 (gznFloor L (ffwCredit .primary))
  u0 : gerRep x.u0 x.ud0 (gznFloor L (gznJoint .primary))
  a1 : gerRep x.a1 x.ad1 (ffwCredit .secondary k)
  l1 : gerRep x.l1 x.ld1 (gznFloor L (ffwCredit .secondary))
  u1 : gerRep x.u1 x.ud1 (gznFloor L (gznJoint .secondary))
  a2 : gerRep x.a2 x.ad2 (ffwCredit .tertiary k)
  l2 : gerRep x.l2 x.ld2 (gznFloor L (ffwCredit .tertiary))
  u2 : gerRep x.u2 x.ud2 (gznFloor L (gznJoint .tertiary))

def gerValid : List GerRow → List ℕ → Prop
  | [], [] => True
  | x::xs, k::L => GerRowOk x k (k::L) ∧ gerValid xs L
  | _, _ => False

def gerOver (x : GerRow) (p q r s t : ℕ) : Bool :=
  p.blt x.p || q.blt x.q || r.blt x.r || s.blt x.s || t.blt x.t

variable {x : GerRow} {k : ℕ} {L : List ℕ} {h : ChvVector}
    {o od b0 d0 b1 d1 b2 d2 : ℕ} {u : ℚ} {v : EybMode → ℚ}

theorem ger_fits (row : GerRowOk x k L) (fit : gznFits h k) :
    gerOver x h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 = false := by
  obtain ⟨a,b,c,d,e⟩ := fit
  simp only [gerOver, row.p, row.q, row.r, row.s, row.t, ger_blt a, ger_blt b,
    ger_blt c, ger_blt d, ger_blt e, Bool.false_or]

theorem ger_update (row : GerRowOk x k L) (I : GerInputs o od b0 d0 b1 d1 b2 d2 u v) :
    GerInputs (o*x.wd) (od*x.w) (b0*x.a0) (d0*x.ad0) (b1*x.a1) (d1*x.ad1)
      (b2*x.a2) (d2*x.ad2) (u * (1/flbW k)) (fun j => v j * ffwCredit j k) :=
  ⟨ger_mul I.outside row.outside, ger_mul I.primary row.a0,
   ger_mul I.secondary row.a1, ger_mul I.tertiary row.a2⟩

#print axioms ger_fits
#print axioms ger_update

end FiveSeedForest
