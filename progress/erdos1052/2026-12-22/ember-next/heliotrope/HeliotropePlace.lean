import HeliotropeCut

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure Helio (d k v r x : ℕ) : Prop where
  vp : 4≤v
  vr : v%4=0
  kp : 0<k
  rp : 0<r
  rv : r<v
  br : (k+r)%4=0
  mult : ∃ c, k+r=v*(2*c+1)
  low : k<v → k+r=v ∧ d=1+2^k*x
  high : v<k → 2*v<k
  ix : Ivy x
  ox : x%2=1
  eq : (1+2^v)*(d:ℤ)-1=2^k*((1+2^v)*(x:ℤ)+2^r)

theorem helio_place (ix : Ivy D) (vp : 4≤v) (vr : v%4=0) (kr : k%4≠0)
    (ord : GalVal k ((1+2^v)*((D:ℤ)+1)-1)) :
    ∃ r x, Helio (D+1) k v r x := by
  have kp : 1≤k := by omega
  have root := helio_base ord
  obtain ⟨a,ar,ak,kb,par⟩ := helio_multiple vp vr kr
  rcases par with ⟨va,H,sum⟩|⟨c,H,ac,sum⟩
  · exact False.elim (helio_odd ix vp kr va ar ak kb root sum)
  obtain ⟨R,x,id,legal,eq⟩ := helio_even ix vp kp ak kb sum root
  let r := a+v-k
  have rv : k+r=a+v := by unfold r;omega
  have rp : 0<r := by omega
  have rel : (1+2^v)*(D+1)=1+2^k*((1+2^v)*x+2^r) := by
    rw [eq,mul_add,id,←rv,pow_add];ring
  rw [rel] at root
  have digit := Nat.ModEq.add_left_cancel' 1 root
  rw [pow_succ] at digit
  have bit : (1+2^v)*x+2^r ≡ 1 [MOD 2] :=
    Nat.ModEq.mul_left_cancel' (by positivity : 2^k≠0) (by simpa only [mul_one] using digit)
  have ox : x%2=1 := by
    have hv := dvd_pow_self 2 (show v≠0 by omega)
    have hr := dvd_pow_self 2 (show r≠0 by omega)
    rw [Nat.ModEq,Nat.add_mod,Nat.mul_mod] at bit
    rw [show (1+2^v)%2=1 by omega,one_mul] at bit
    omega
  have large : c≠0 → 2*v≤a := by
    intro ne
    rw [ac,mul_comm 2 v]
    exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨r,x,vp,vr,kp,rp,by omega,by omega,⟨c,by rw [rv,ac];ring⟩,?_,?_,legal,ox,?_⟩
  · intro lt
    have cz : c=0 := by omega
    have az : a=0 := by rw [ac,cz,mul_zero,mul_zero]
    rw [az,zero_add] at id
    have one : R=1 := Nat.eq_of_mul_eq_mul_left (by positivity : 0<1+2^v)
      (by rwa [mul_one])
    exact ⟨by omega,by rwa [one] at eq⟩
  · intro lt
    by_cases z : c=0
    · rw [z,mul_zero,mul_zero] at ac;omega
    omega
  have cast : (1+2^v)*((D:ℤ)+1)=1+2^k*((1+2^v)*(x:ℤ)+2^r) := by exact_mod_cast rel
  push_cast
  omega

#print axioms helio_place

end FiveSeedForest
