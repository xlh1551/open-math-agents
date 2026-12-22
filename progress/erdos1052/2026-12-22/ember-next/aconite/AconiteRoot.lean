import AconiteSplit

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem aconite_root (H : EustData e d f x j h u a m q)
    (val : q=2^(m-2)+z) (eq : z=1+2^v*t) :
    d*((d-1))+2^u ≡ d*(2^v*t) [MOD 2^(m-2)] := by
  have big := H.high.big
  have main := H.high.main
  rw [←H.hu] at main
  have mj : m-2≤j := by have := H.scale;omega
  have red := main.of_dvd (pow_dvd_pow 2 mj)
  have qr : q ≡ z [MOD 2^(m-2)] := by
    rw [val]
    simp
  apply Nat.ModEq.add_left_cancel' d
  calc
    _ = d^2+2^u := by
      have h : d-1+1=d := by omega
      nlinarith only [congrArg (d*·) h]
    _ ≡ d*q [MOD 2^(m-2)] := red
    _ ≡ d*z [MOD 2^(m-2)] := qr.mul_left d
    _ = _ := by rw [eq];ring

theorem aconite_data (bad : PoppyBad e d)
    (H : EustData e d f x (bayWidth d) (bayHeight d) u a m q)
    (close : (q-2^(m-2))^3≤2*2^(m-2)) :
    ∃ Y p v t n, Aconite (d-1) Y p (m-2) u v t n (q-2^(m-2)) := by
  let z := q-2^(m-2)
  obtain ⟨data,mp,odd⟩ := yam_upper_data bad H
  have low := data.low
  have val : q=2^(m-2)+z := (Nat.add_sub_of_le low.le).symm
  have big : 1<z := by
    by_contra! le
    exact yam_one data (Nat.pow_le_pow_right (by decide : 0<2) (show 2≤m-2 by omega)) (by omega)
  obtain ⟨p,Y,ip,iy,he,sum,_⟩ := yam_second data.toWaterlily val odd close
  obtain ⟨v,t,b,k,vp,av,ot,zv,wv⟩ := aconite_split iy odd big he rfl close
  have tail := yam_tail ip sum av ot zv wv
  obtain ⟨n,lo,hi,size,room⟩ := aconite_size vp tail zv close
  have hd : 2^(m-2)∣Y+1+2^v*t := by
    have dv := dvd_mul_of_dvd_right (dvd_mul_left (2^(m-2)) 2) (2^bayHeight d)
    rw [←he,show Y+2*2^(m-2)+z=2*2^(m-2)+(Y+1+2^v*t) by omega] at dv
    exact (Nat.dvd_add_right (dvd_mul_left _ 2)).mp dv
  have uj : u≤m-2 := by
    have ql : 2^u+9≤q := by
      have := H.hu;have := H.high.split;have := H.high.lt
      have eu : u=2*bayWidth d-e := by omega
      rw [eu] at H ⊢
      exact jon_gap bad (by omega) H
    have zm := hi.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (show n≤m-2 by omega))
    have bound : 2^u<2^(m-2+1) := by rw [pow_succ];omega
    exact Nat.le_of_lt_succ ((Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp bound)
  refine ⟨Y,p,v,t,n,H.legal,?_,iy,ip,vp,aconite_phase iy hd ot (by omega),tail,zv,
    lo,hi,size,room,?_,uj,?_,hd,sum⟩
  · have := H.high.odd;omega
  · have := H.time;omega
  rw [Nat.sub_add_cancel H.high.big.le]
  exact aconite_root H val zv

#print axioms aconite_root
#print axioms aconite_data

end FiveSeedForest
