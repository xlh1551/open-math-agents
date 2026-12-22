import DaffodilWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem daffodil_internal {S : Finset ℕ} (data : Data n S) (free : CamelliaFree n S d)
    (fail : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (pm : p∈forest (ordinary n S) d) (ne : p≠2^bayHeight d-1) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    5*bayCost p≤j-h+6*(elmDistance e (2*j)+Nat.log 2 e)+43 ∧
    125*bayCost p<7*e+125 := by
  intro e j h
  have bad : PoppyBad e d := ⟨n,S,data,free,rfl,fail⟩
  obtain ⟨F,m,nodes,val,cost,mm,least,_,_,ht,meq⟩ := camellia_decode data free
  rw [←nodes] at pm
  rw [←meq] at ne
  have res : e%6=1 := data.residue
  have odd : Odd e := Nat.odd_iff.mpr (by omega)
  have dvd : F.value∣2^e+1 := by rw [val];exact free.2.1
  have large : 361≤e := by
    by_contra! lt
    exact (Nat.not_le.mpr fail) (jasmine_pointwise data free (by unfold e at lt;omega))
  rw [ht] at fail
  have single := nerine_single F mm least odd dvd large (by unfold e;omega)
  have path := (nettle_path F mm single (by rw [val];exact free.1)).2
  obtain ⟨a,L,eq,lt,_⟩ := yarrow_prefix F mm single path pm
  obtain ⟨x,kid⟩ := nonempty_iff_ne_empty.mpr
    (show F.kids p≠∅ from fun nil => ne (single p (mem_filter.mpr ⟨pm,nil⟩)))
  have step := yarrow_parent F path pm kid
  have lx := least x (F.inside p pm kid)
  have pos := F.positive p pm
  have id : d+(L+2^a)=2^(a+F.cost p)*x := by
    rw [←val,←add_assoc,eq,pow_add,mul_assoc,←step,mul_add,mul_one]
  have small : L+2^a<2^(a+1) := by rw [pow_succ];omega
  have sm := small.trans_le (Nat.pow_le_pow_right (by decide : 0<2)
    (show a+1≤a+F.cost p by omega))
  obtain ⟨leaf,high,_⟩ := nettle_leaf F (nettle_least F mm least)
  have cap : d<2^j := Nat.lt_pow_succ_log_self (by decide) _
  have stop := daffodil_width high (show 2^F.cost m≤x+1 by omega) cap sm id
  rw [←ht] at stop
  rw [←cost]
  exact daffodil_cost bad pos stop small id

theorem daffodil_height {S : Finset ℕ} (data : Data n S) (free : CamelliaFree n S d)
    (pm : p∈forest (ordinary n S) d) (ne : p≠2^bayHeight d-1)
    (large : 7*padicValNat 2 n+125≤125*bayCost p) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! fail
  exact large.not_gt (daffodil_internal data free fail pm ne).2

#print axioms daffodil_internal
#print axioms daffodil_height

end FiveSeedForest
