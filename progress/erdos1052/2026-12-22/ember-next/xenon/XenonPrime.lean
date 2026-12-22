import XenonWitness

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem xenon_prime {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    4*h+Nat.log 2 e≤e+15 ∨
      (2*j<e ∧ 16*(e*xenonK e u)≤17*2^u ∧ (e+1≠4*h → e*xenonK e u<2^u)) := by
  intro e j h u
  rcases xenon_witness D free ep with ok|⟨side,q,k,W⟩
  · exact Or.inl ok
  have cmp : xenonK e u≤k := W.exactK ▸ Nat.mod_le k 120
  have le := Nat.mul_le_mul_left e cmp
  exact Or.inr ⟨side,(Nat.mul_le_mul_left _ le).trans W.bound,fun ne => le.trans_lt (W.gain ne)⟩

theorem xenon_limit (W : XenonWitness e d j h u q k) (pos : 0<e)
    (short : u≤Nat.log 2 e+a) : 16*k≤17*2^a := by
  have le : 2^u≤e*2^a := (Nat.pow_le_pow_right (by decide : 0<2) short).trans (by
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 pos.ne'))
  apply Nat.le_of_mul_le_mul_left _ pos
  rw [mul_left_comm e 16,mul_left_comm e 17]
  exact W.bound.trans (Nat.mul_le_mul_left _ le)

theorem xenon_unique (W : XenonWitness e d j h u q k) (pos : 0<e)
    (short : u≤Nat.log 2 e+6) : k=xenonK e u ∧ k≤68 := by
  have cap := xenon_limit W pos short
  exact ⟨(Nat.mod_eq_of_lt (by omega : k<120)).symm.trans W.exactK,by omega⟩

#print axioms xenon_prime
#print axioms xenon_limit
#print axioms xenon_unique

end FiveSeedForest
