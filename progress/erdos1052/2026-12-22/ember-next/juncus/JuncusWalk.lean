import JuncusOrders

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def jncNode (i c v : ℕ) : Bool :=
  decide (2^i≤c+v+1) && decide (c+v≤2^i) &&
  endiveDigit (c%15) && endiveDigit (v%15) &&
  ((v+1)%11 != 0) && ((v+1)%13 != 0) &&
  ((c+1)%11 != 0) && ((c+1)%13 != 0)

def jncEnd (c v : ℕ) : Prop :=
  c/2=0 ∧ v/2=2^60-1 ∨ c/2=2^60-1 ∧ v/2=0

def jncWalk : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,c,v => !jncNode i c v ||
      ((c/2 == 0 && v/2 == 2^60-1) || (c/2 == 2^60-1 && v/2 == 0))
  | s+1,i,c,v => !jncNode i c v || [0,1].all fun x => [0,1].all fun y =>
      jncWalk s (i+1) (2*c+x) (2*v+y)

theorem jnc_walk : jncWalk 61 0 0 0=true := by decide +kernel

def JncAt (d q m a b : ℕ) : Prop :=
  (2^60-1)∣urtX d a b ∧ (2^60-1)∣rdoV q m a b ∧ urtX d a b+rdoV q m a b+1=2^b

theorem jnc_suffix (dv : (2^60-1)∣X) (eq : Y=X*2^i+c)
    (dig : endiveDigit (Y%15)=true) (n11 : ¬11∣Y+1) (n13 : ¬13∣Y+1) :
    endiveDigit (c%15)=true ∧ ¬11∣c+1 ∧ ¬13∣c+1 := by
  have dvd := dvd_mul_of_dvd_left dv (2^i)
  have dm := (by decide : 15∣(2:ℕ)^60-1).trans dvd
  rw [eq,Nat.add_mod,Nat.mod_eq_zero_of_dvd dm,zero_add,Nat.mod_mod] at dig
  rw [eq,add_assoc] at n11 n13
  exact ⟨dig,fun h => n11 (dvd_add ((by decide : 11∣(2:ℕ)^60-1).trans dvd) h),
    fun h => n13 (dvd_add ((by decide : 13∣(2:ℕ)^60-1).trans dvd) h)⟩

theorem jnc_node (H : DorRun e d u g m t f x q a) (start : JncAt d q m a b)
    (deep : b+i<a) (cx : urtX d a (b+i)=urtX d a b*2^i+c)
    (vx : rdoV q m a (b+i)=rdoV q m a b*2^i+v) : jncNode i c v=true := by
  obtain ⟨cd,vd,se⟩ := start
  obtain ⟨lo,hi,_⟩ := dor_urt_bound H deep
  have rel := congrArg (fun z => z*2^i) se
  rw [add_mul,add_mul,one_mul,←pow_add] at rel
  obtain ⟨ld,rd⟩ := dor_ste_digits H deep
  obtain ⟨dc,c11,c13⟩ := jnc_suffix cd cx ld
    (dor_urt_avoid H deep (by decide : 11∈[7,11,13,31,41]))
    (dor_urt_avoid H deep (by decide : 13∈[7,11,13,31,41]))
  obtain ⟨dv,v11,v13⟩ := jnc_suffix vd vx rd
    (dor_ste_avoid H deep (by decide) (by decide) (by decide) (dor_ste_one H).2.2)
    (dor_ste_avoid H deep (by decide) (by decide) (by decide) (dor_vac_thirteen H))
  simp only [jncNode,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,ne_eq,←Nat.dvd_iff_mod_eq_zero]
  exact ⟨⟨⟨⟨⟨⟨⟨by omega,by omega⟩,dc⟩,dv⟩,v11⟩,v13⟩,c11⟩,c13⟩

#print axioms jnc_walk
#print axioms jnc_suffix
#print axioms jnc_node

end FiveSeedForest
