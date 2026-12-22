import MeadowsweetGrowth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def MeadowStrong (e : ℕ) : Prop :=
  ∀ {n d : ℕ} {S : Finset ℕ}, Data n S → CamelliaFree n S d → padicValNat 2 n=e →
    4*bayHeight d+3*Nat.log 2 e+4≤e

theorem meadow_estimate {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (c : MeadowCenter y A q) (lo : 4*A+3*y≤padicValNat 2 n)
    (hi : padicValNat 2 n≤4*A+4*y) :
    let e := padicValNat 2 n
    let h := bayHeight d
    4*h+7*y+4≤e ∧ 4*h+3*Nat.log 2 e+y/4+5≤e := by
  have ht := meadow_height D free c hi
  have lg := meadow_bits c hi
  dsimp only
  omega

theorem meadow_interval (c : MeadowCenter y A q) (lo : 4*A+3*y≤e) (hi : e≤4*A+4*y) :
    MeadowStrong e := by
  intro n d S D free eq
  subst e
  have := meadow_estimate D free c lo hi
  dsimp only at this
  omega

theorem meadow_runs (B L : ℕ) :
    ∃ t : ℕ, B<t ∧ ∀ i : ℕ, i≤L → MeadowStrong (t+i) := by
  obtain ⟨y,A,q,big,c⟩ := meadow_unbounded (B+L)
  refine ⟨4*A+3*y,by omega,?_⟩
  intro i le
  exact meadow_interval c (by omega) (by omega)

#print axioms meadow_estimate
#print axioms meadow_interval
#print axioms meadow_runs

end FiveSeedForest
