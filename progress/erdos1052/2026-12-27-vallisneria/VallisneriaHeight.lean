import VallisneriaJoint
import VallisneriaWord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll tclZeros tclAll uroAll uroShiftAll vlsAll

def VlsConclusion (T U V k G K B e j h : ℕ) : Prop :=
  (UroShiftRange T U V k G K B e j → 4*h+Nat.log 2 e≤e+15) ∧
  ∀ p W L : ℕ, VlsFamily B e j p W L →
    4*h+min (Nat.log 2 e+W) (2*Nat.log 2 p+2*L+19)≤e+W+15

theorem vls_height {S W : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (h : TClBudget R T U G X Y f) (hb : UroBudget R B f) (width : U≤2*R) (pos : 1≤R) (size : 4*U≤T) (wide : 2*R≤V)
    (budget : 3*K+4≤2*A) (ub : U≤2*K) (gmax : G≤A+K) (cap : 2*A≤T)
    (base : 8≤A)
    (sq : ∀ p : ℕ, p.Prime → padicValNat 2 n=p^2 →
      elmDistance (padicValNat 2 n) (2*bayWidth d)≤U → p%2^R∉W →
      4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15)
    (clear : padicValNat 2 n%2^R∉vlsJoint R T U V k W A K X Y B) :
    VlsConclusion T U V k G K B (padicValNat 2 n) (bayWidth d) (bayHeight d) := by
  have avoid : padicValNat 2 n%2^R∉uroShiftJoint R T U V k W A K X Y B :=
    fun hit => clear (mem_union_left _ hit)
  constructor
  · intro win
    exact uro_shift_height D free h hb width pos size wide budget ub gmax cap base sq win avoid
  intro p w l fam
  by_contra! bad
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,by omega⟩
  by_cases large : 64*R≤padicValNat 2 n
  · rcases vls_mem fail fam pos (by have := hb.2.1;omega) large (by omega) with hit|hit
    · exact avoid (mem_union_right _ hit)
    exact clear (mem_union_right _ hit)
  exact avoid (mem_union_left _ (mem_union_right _ (mem_range.mpr
    ((Nat.mod_le _ _).trans_lt (lt_of_not_ge large)))))

#print axioms vls_height

end FiveSeedForest
