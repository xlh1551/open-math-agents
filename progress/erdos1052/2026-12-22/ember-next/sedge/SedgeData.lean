import SedgeShift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

set_option maxHeartbeats 4000000

theorem sedge_raw (bad : PoppyBad e d) (gt : 1<p) (index : e=p*v) (len : p=2*n+1) :
    let w := max (elmDistance e (2*bayWidth d)) (Nat.log 2 e)
    v≤(10+w*4)*(9*((n+1)/2+1)) ∧ e≤14*p^2*w := by
  dsimp only
  have dvd : p∣e := ⟨v,index⟩
  obtain ⟨p13,op,pe⟩ := sedge_index bad gt dvd
  obtain ⟨dp,_,large,width,fail,_⟩ := quill_facts bad
  obtain ⟨b,m,z,u,q,x,_,_,block,record⟩ := poppy_data bad
  have sc := record.scale
  have ht := record.ht
  unfold poppyWidth at block
  have distance : u=elmDistance e (2*bayWidth d) := by omega
  rw [←distance] at width ⊢
  have odd : Odd e := Nat.odd_iff.mpr (by have := record.ou;omega)
  have vp : 0<v := by by_contra! hz;rw [show v=0 by omega,mul_zero] at index;omega
  have big : 2^v+1<d := by
    have le := (Nat.mul_le_mul_right v p13).trans_eq index.symm
    have ld := Nat.pow_log_le_self 2 dp.ne_zero
    have step : 2^(v+2)≤2^(Nat.log 2 d) := by
      unfold elmDistance bayWidth at distance
      exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at step
    have pos : 0<2^v := by positivity
    omega
  obtain ⟨P,choice,link⟩ := record.link
  let Y := (x+q)/2
  have sum : 2*Y=x+q := by
    have := record.ox
    have := record.oq
    unfold Y
    omega
  obtain ⟨sq,shift,prod⟩ := sedge_powers_shift index odd record.ou len
  have dv := sedge_divisor index ⟨n,len⟩ (reed_square record.eq link sum).2 prod
    (reed_coprime choice dp big vp) sum shift
  have eq := record.eq
  rw [shift,←mul_assoc (4*q)] at eq
  have qp : 0<q := by have := record.oq;omega
  let w := max u (Nat.log 2 e)
  obtain ⟨nh,done⟩ := sedge_log large p13 pe (le_max_right u _) index len
  apply done
  refine sedge_numeric (x:=(x:ℤ)) (R:=2^((v+u)/2)) (B:=2^u) (q:=q) (b:=n%2)
    (M:=2^w) (n:=n) (by omega : 2≤p) (by omega) (by positivity)
    (Nat.pow_le_pow_right (by decide) (le_max_left _ _)) qp
    (record.cap.trans (Nat.pow_le_pow_right (by decide) (by unfold w;omega)))
    sq ?_ dv le_rfl nh (by omega) (by omega)
  exact_mod_cast eq

theorem sedge_data (bad : PoppyBad e d) (gt : 1<p) (dvd : p∣e) :
    e≤14*p^2*max (elmDistance e (2*bayWidth d)) (Nat.log 2 e) := by
  obtain ⟨n,len⟩ := (sedge_index bad gt dvd).2.1
  obtain ⟨v,index⟩ := dvd
  exact (sedge_raw bad gt index len).2

#print axioms sedge_raw
#print axioms sedge_data

end FiveSeedForest
