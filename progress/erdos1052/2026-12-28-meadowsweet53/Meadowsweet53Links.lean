import Meadowsweet53Base

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 60000000
set_option maxRecDepth 16000

def mswLink (x y : MttRow) : Prop :=
  glxExtend x.l x.ld x.a x.ad y.l y.ld ∧
  glxExtend x.u x.ud (x.wd*x.a) (x.w*x.ad) y.u y.ud

instance mswLinkDec (x y : MttRow) : Decidable (mswLink x y) := by
  unfold mswLink
  infer_instance

def mswOne : MttRow := ⟨0,1,1,0,0,0,0,0,1,1,1,1,1,1⟩
def mswTop (R : List MttRow) : MttRow := R.headD mswOne
def mswPairs (R : List MttRow) := R.zip (R.tail ++ [mswOne])

theorem msw_links (b : Bool) :
    ∀ z ∈ mswPairs (mswRows b), mswLink z.1 z.2 := by
  cases b <;> decide +kernel

theorem msw_pairs (x : MttRow) (R : List MttRow) :
    mswPairs (x::R) = (x,mswTop R) :: mswPairs R := by
  cases R <;> rfl

structure MswFloor (x : MttRow) (L : List ℕ) : Prop where
  l : gerRep x.l x.ld (gznFloor L llpCredit)
  u : gerRep x.u x.ud (gznFloor L mrgJoint)

theorem msw_nil : MswFloor mswOne [] := by
  constructor <;> simp [gerRep, mswOne, gznFloor]

theorem msw_step {x y : MttRow} {k : ℕ} {L : List ℕ}
    (nd : (k::L).Nodup) (head : MswHead x k) (step : mswLink x y) (tail : MswFloor y L) :
    MswFloor x (k::L) := by
  have joint : gerRep (x.wd*x.a) (x.w*x.ad) (mrgJoint k) := ger_mul head.outside head.a
  exact ⟨glx_cons nd step.1 head.a tail.l, glx_cons nd step.2 joint tail.u⟩

#print axioms msw_links
#print axioms msw_pairs
#print axioms msw_nil
#print axioms msw_step

end FiveSeedForest
