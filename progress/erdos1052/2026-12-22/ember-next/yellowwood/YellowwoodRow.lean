import YellowwoodKey

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yellow_row (bad : YlangBad e (2*w)) :
    ∃ d s r q k z, r≤2*w ∧ YlangRow e d s r q k z ∧
      ∃t : ℕ, t≤w-yellowK (2*w) ∧ ∃X∈quillSamples t, YellowTop (s+yellowK r) t X q := by
  obtain ⟨ep,d,fail,le⟩ := bad
  have path := quinoa_path fail
  have pos := (quill_facts fail).1.pos
  have saved := fail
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
  have short : u-s ≤ 2*w := by change e ≤ 2*bayWidth d+s+2*w at le; unfold u; omega
  let B := s+yellowK (u-s)
  have top := yellow_band saved H B
  have limit : m-B≤w-yellowK (2*w) := by
    have sc : 2*m=u+(e+4-4*bayHeight d) := H.scale
    have ht : e+4-4*bayHeight d+12≤s := H.cap
    have := yellow_params short
    unfold B;omega
  have eq : XenonEq e u q k := H.witness.eq
  rcases eq with ⟨_,eq⟩ | ⟨_,eq⟩
  · refine ⟨d,s,u-s,q,k,1,short,⟨odd,pos,path,rfl,by omega,ylang_mod4 odd H.ek,size,by decide,inv,?_⟩,m-B,limit,top⟩
    rw [hit,one_mul,Nat.sub_self,zero_mul,add_zero,add_comm (q+_),←add_assoc]
    exact eq
  · refine ⟨d,s,u-s,q,k,0,short,⟨odd,pos,path,rfl,by omega,ylang_mod4 odd H.ek,size,by decide,inv,?_⟩,m-B,limit,top⟩
    rw [hit,zero_mul,Nat.sub_zero,one_mul,add_zero]
    exact eq

#print axioms yellow_row

end FiveSeedForest
