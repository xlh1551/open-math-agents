import TagetesBudget

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

def TgtRange (T U V k G K e j : ℕ) : Prop :=
  SldRange T U V k G K e j ∨ TgtMany U G e j

theorem tgt_extends (h : SldRange T U V k G K e j) : TgtRange T U V k G K e j :=
  Or.inl h

theorem tgt_height {S W : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (pos : 1≤R) (size : 4*U≤T) (wide : 2*R≤V)
    (budget : 3*K+4≤2*A) (ub : U≤2*K) (gmax : G≤A+K) (cap : 2*A≤T)
    (base : 9≤A)
    (sq : ∀ p : ℕ, p.Prime → padicValNat 2 n=p^2 →
      elmDistance (padicValNat 2 n) (2*bayWidth d)≤U → p%2^R∉W →
      4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15)
    (win : TgtRange T U V k G K (padicValNat 2 n) (bayWidth d))
    (clear : padicValNat 2 n%2^R∉tgtJoint R T U V k W A K) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have avoid : padicValNat 2 n%2^R∉sldJoint R T U V k W A K :=
    fun h => clear (mem_union_left _ h)
  have block (old : SldRange T U V k G K (padicValNat 2 n) (bayWidth d)) : False :=
    bad.not_ge (sld_height D free pos size wide budget ub gmax cap (by omega) sq old avoid)
  rcases win with old|off
  · exact block old
  rcases tgt_many (A:=A-2) (K:=K+2) fail off (by omega) (by omega) (by omega) (by omega)
      with small|tail
  · obtain ⟨i,hi,h⟩ := off
    exact block (Or.inl (Or.inl (Or.inl (Or.inl ⟨by omega,h.1⟩))))
  exact clear (mem_union_right _ (mem_image_of_mem _ tail))

#print axioms tgt_extends
#print axioms tgt_height

end FiveSeedForest
