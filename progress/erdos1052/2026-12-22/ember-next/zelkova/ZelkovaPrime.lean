import ZelkovaFiber

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def zelkR (e d : ℕ) := e-2*bayWidth d-Nat.log 2 e

def ZelkBad (e A : ℕ) : Prop :=
  e.Prime ∧ ∃ d, PoppyBad e d ∧ zelkR e d ≤ A ∧
    3*zelkR e d + (e+4-4*bayHeight d) ≤ Nat.log 2 e+2*A

theorem zelk_weaken (bad : ZelkBad e A) : YlangBad e A := by
  obtain ⟨ep,d,fail,le,_⟩ := bad
  unfold zelkR at le
  exact ⟨ep,d,fail,by omega⟩

theorem zelk_prime (bad : ZelkBad e A) :
    ∃ d s r q k z, ZelkRow e d s r q k z A := by
  obtain ⟨ep,d,fail,le,weight⟩ := bad
  unfold zelkR at le weight
  have path := quinoa_path fail
  have pos := (quill_facts fail).1.pos
  obtain ⟨n,S,D,free,rfl,hf⟩ := fail
  let e := padicValNat 2 n
  let s := Nat.log 2 e
  let u := e-2*bayWidth d
  obtain ⟨m,q,k,H⟩ := ginger_data D free ep hf
  have odd : Odd e := Nat.odd_iff.mpr (by have : e%6=1 := D.residue; omega)
  have far : s+3 ≤ u := H.dist
  have hit : s+(u-s)=u := by omega
  have cap := xenon_limit (a:=u-s) H.witness ep.pos hit.ge
  have size : k < 2^(u-s+1) := by
    have : 0 < 2^(u-s) := by positivity
    rw [pow_succ]; omega
  have inv : q*d ≡ 1 [MOD 2^(s+(u-s))] := hit.symm ▸ iris_inverse H.witness.lower
  have short : u-s ≤ A := by dsimp [u,s]; exact le
  change 3*(u-s)+(e+4-4*bayHeight d) ≤ s+2*A at weight
  have sc : 2*m=u+(e+4-4*bayHeight d) := H.scale
  have ht : e+4-4*bayHeight d+12≤s := H.cap
  have near : q < 2^(s+(u-s)) := H.upper.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have small : q < 2^(s+A-(u-s)) := H.upper.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have eq : XenonEq e u q k := H.witness.eq
  rcases eq with ⟨_,eq⟩ | ⟨_,eq⟩
  · refine ⟨d,s,u-s,q,k,1,⟨odd,pos,path,rfl,by omega,ylang_mod4 odd H.ek,size,by decide,inv,?_⟩,short,near,small⟩
    rw [hit,one_mul,Nat.sub_self,zero_mul,add_zero,add_comm (q+_),←add_assoc]
    exact eq
  · refine ⟨d,s,u-s,q,k,0,⟨odd,pos,path,rfl,by omega,ylang_mod4 odd H.ek,size,by decide,inv,?_⟩,short,near,small⟩
    rw [hit,zero_mul,Nat.sub_zero,one_mul,add_zero]
    exact eq

#print axioms zelk_weaken
#print axioms zelk_prime

end FiveSeedForest
