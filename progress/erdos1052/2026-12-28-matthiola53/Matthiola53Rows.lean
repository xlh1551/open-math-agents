import Marigold53Complete

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

/-- A row carries the selected key, its weight and five charges, followed by
the binary factor and the binary and joint floors including this key. -/
structure MttRow where
  k : ℕ
  w : ℕ
  wd : ℕ
  p : ℕ
  q : ℕ
  r : ℕ
  s : ℕ
  t : ℕ
  a : ℕ
  ad : ℕ
  l : ℕ
  ld : ℕ
  u : ℕ
  ud : ℕ

structure MttRowOk (x : MttRow) (k : ℕ) (L : List ℕ) : Prop where
  key : x.k = k
  outside : gerRep x.wd x.w (1/lrwW k)
  p : x.p = (k+1).factorization 11
  q : x.q = (k+1).factorization 17
  r : x.r = (k+1).factorization 19
  s : x.s = (k+1).factorization 53
  t : x.t = (k+1).factorization 79
  a : gerRep x.a x.ad (llpCredit k)
  l : gerRep x.l x.ld (gznFloor L llpCredit)
  u : gerRep x.u x.ud (gznFloor L mrgJoint)

def mttValid : List MttRow → List ℕ → Prop
  | [], [] => True
  | x::xs, k::L => MttRowOk x k (k::L) ∧ mttValid xs L
  | _, _ => False

def mttOver (x : MttRow) (p q r s t : ℕ) : Bool :=
  p.blt x.p || q.blt x.q || r.blt x.r || s.blt x.s || t.blt x.t

structure MttInputs (o od a ad : ℕ) (u v : ℚ) : Prop where
  outside : gerRep o od u
  binary : gerRep a ad v

variable {x : MttRow} {k : ℕ} {L : List ℕ} {h : ChvVector}
    {o od a ad : ℕ} {u v : ℚ}

theorem mtt_fits (row : MttRowOk x k L) (fit : gznFits h k) :
    mttOver x h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 = false := by
  obtain ⟨hp,hq,hr,hs,ht⟩ := fit
  simp only [mttOver, row.p, row.q, row.r, row.s, row.t, ger_blt hp, ger_blt hq,
    ger_blt hr, ger_blt hs, ger_blt ht, Bool.false_or]

theorem mtt_update (row : MttRowOk x k L) (I : MttInputs o od a ad u v) :
    MttInputs (o*x.wd) (od*x.w) (a*x.a) (ad*x.ad) (u * (1/lrwW k)) (v * llpCredit k) :=
  ⟨ger_mul I.outside row.outside, ger_mul I.binary row.a⟩

#print axioms mtt_fits
#print axioms mtt_update

end FiveSeedForest
