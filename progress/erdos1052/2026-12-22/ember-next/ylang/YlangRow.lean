import XanthiumPolynomial

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

structure YlangRow (e d s r q k z : ℕ) : Prop where
  odd : Odd e
  pos : 0 < d
  path : QuillPath d
  scale : s = Nat.log 2 e
  far : 3 ≤ r
  mod4 : k % 4 = 2
  size : k < 2^(r+1)
  sign : z < 2
  inv : q*d ≡ 1 [MOD 2^(s+r)]
  eq : q+e*k+z*2^((s+r+3)/2) = 3+2^(s+r)+(1-z)*2^((s+r+3)/2)

def YlangBad (e b : ℕ) : Prop :=
  e.Prime ∧ ∃ d, PoppyBad e d ∧ e ≤ 2*bayWidth d+Nat.log 2 e+b

theorem ylang_mod4 (odd : Odd e) (ek : e*k%8=2) : k%4=2 := by
  have eq : e*k ≡ e*2 [MOD 2^2] := by
    have := Nat.odd_iff.mp odd
    change e*k%4=e*2%4
    omega
  have := Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_right.mpr odd).pow_right 2).symm eq
  exact this

theorem ylang_row (bad : YlangBad e b) :
    ∃ d s r q k z, r ≤ b ∧ YlangRow e d s r q k z := by
  obtain ⟨ep,d,fail,le⟩ := bad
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
  have short : u-s ≤ b := by change e ≤ 2*bayWidth d+s+b at le; unfold u; omega
  have eq : XenonEq e u q k := H.witness.eq
  rcases eq with ⟨_,eq⟩ | ⟨_,eq⟩
  · refine ⟨d,s,u-s,q,k,1,short,odd,pos,path,rfl,by omega,ylang_mod4 odd H.ek,size,by decide,inv,?_⟩
    rw [hit,one_mul,Nat.sub_self,zero_mul,add_zero,add_comm (q+_),←add_assoc]
    exact eq
  · refine ⟨d,s,u-s,q,k,0,short,odd,pos,path,rfl,by omega,ylang_mod4 odd H.ek,size,by decide,inv,?_⟩
    rw [hit,zero_mul,Nat.sub_zero,one_mul,add_zero]
    exact eq

#print axioms ylang_mod4
#print axioms ylang_row

end FiveSeedForest
