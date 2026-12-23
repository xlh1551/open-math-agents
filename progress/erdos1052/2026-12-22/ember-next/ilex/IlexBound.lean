import IlexMany

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ile_phase (H : DorRun e d u g m t f x q a) :
    bayHeight d%180907720578360790312020801119059258081204921958400=1 ∧
    180907720578360790312020801119059258081204921958400∣a ∧
    361815441156721580624041602238118516162409843916811+t≤Nat.log 2 e := by
  have ap := H.ap
  have rm := H.room
  have sz := H.size
  have lim := (dor_scale H.bad H.main (by omega) (by omega) H.before).2
  obtain ⟨b,pos,deep,_,_,pre,zeros⟩ := ile_zeros H
  have ij : b-1<a := by omega
  have big := Nat.le_of_dvd pos (ile_many H deep zeros)
  have fit : 2^130≤b-1+1 := by
    rw [Nat.sub_add_cancel pos]
    exact le_trans (by decide +kernel : (2:ℕ)^130≤2528760948139150268710991174144187693300) big
  obtain ⟨ad,hd⟩ := ile_power H ij pre fit
  obtain ⟨hs,az,_⟩ := heb_phase H
  have initial : 1 ≡ bayHeight d [MOD 68049921139200] := hs.symm
  have odd : 132910002225∣68049921139200 := by decide +kernel
  have cop := (show Nat.Coprime 132910002225 2 by decide +kernel).pow_right 130
  have equal : 132910002225 * 2^130 = 180907720578360790312020801119059258081204921958400 := by decide +kernel
  have ha := cop.mul_dvd_of_dvd_of_dvd (odd.trans az) ad
  have hh := cop.mul_dvd_of_dvd_of_dvd (odd.trans initial.dvd') hd
  rw [equal] at ha hh
  have hp : 1≤bayHeight d := hs ▸ Nat.mod_le (bayHeight d) 68049921139200
  have eq : 1 ≡ bayHeight d [MOD 180907720578360790312020801119059258081204921958400] := (Nat.modEq_iff_dvd' hp).mpr hh
  have lb := Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0<24) ap) ha
  have est := Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 lb) t) 11
  rw [Nat.add_right_comm (2*180907720578360790312020801119059258081204921958400) t 11] at est
  exact ⟨eq.symm,ha,est.trans lim⟩

open FiveNoFive FiveSuccessorCatalog

theorem ile_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d)
    (gap : 2*padicValNat 2 n<4*bayHeight d+2*bayWidth d+24) :
    let e := padicValNat 2 n
    let r := 4*bayHeight d+2*bayWidth d
    bayHeight d%180907720578360790312020801119059258081204921958400=1 ∧
      361815441156721580624041602238118516162409843916814≤Nat.log 2 e ∧
      723630882313443161248083204476237032324819687833628+2*e≤2*Nat.log 2 e+r := by
  intro e r
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad e d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  obtain ⟨a,run⟩ := heb_from fail H (by omega)
  obtain ⟨phase,_,lim⟩ := ile_phase run
  have lo := run.floor
  refine ⟨phase,?_,?_⟩ <;> clear phase run H <;> omega

#print axioms ile_phase
#print axioms ile_width

end FiveSeedForest
