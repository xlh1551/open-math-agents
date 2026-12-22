import DillTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem dill_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (fail : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let u := elmDistance e (2*j)
    let g := e+4-4*h
    ∃ q C k, KalmiaSide e d j h u q C ∧ d%8=1 ∧ Ivy (d-1) ∧
      u%2=1 ∧ 2*k=u+g ∧ q<2^k := by
  let E := padicValNat 2 n
  have no : ¬4*bayHeight d+Nat.log 2 E≤E+15 := Nat.not_le_of_gt fail
  have odd : Odd E := Nat.odd_iff.mpr (by have : E%6=1 := D.residue;omega)
  obtain ⟨large,width,_,_,low,cap,_⟩ := (gardenia_data D free).resolve_left no
  obtain ⟨dp,path,dv⟩ := (camellia_residue D free).resolve_left no
  obtain ⟨F,m,_,val,_,mm,least,prime,w,cost,_⟩ := camellia_decode D free
  have dvd : F.value∣2^E+1 := by rw [val];exact free.2.1
  rw [cost] at fail
  have single := nerine_single F mm least odd dvd (by omega) (by omega)
  have edt := edel_path F prime mm single (nettle_value_large F mm least) odd dvd
  rw [val] at edt
  rw [←cost] at fail
  obtain ⟨q,C,H⟩ := kalmia_index F mm least odd dvd
  rw [val,←w,←cost] at H
  obtain ⟨b,k,z,x,hb,hz,scale,record⟩ := poppy_build H large odd path edt
    (jade_small_mod dv dp.pos).2.2 (lantana_near D free fail)
    (fern_candidate D free) (by omega) width rfl
  have hk : k≠0 := by omega
  have ev := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hk)
  have lt := record.cap
  have oq := record.oq
  exact ⟨q,C,k,H,(jade_small_mod dv dp.pos).2.2,wattle_ivy path,
    record.ou,scale,by omega⟩

theorem dill_gap {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (fail : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let g := e+4-4*bayHeight d
    27≤g ∨ 2*j+29≤e := by
  intro e j g
  let u := elmDistance e (2*j)
  obtain ⟨large,width,_,_,low,_,_,upper,_⟩ :=
    (gardenia_data D free).resolve_left (Nat.not_le.mpr fail)
  obtain ⟨q,C,k,H,eight,ivy,ou,scale,lt⟩ := dill_data D free fail
  change 104*u<e at width
  change e<2*j → u≤g+2 at upper
  change u%2=1 at ou
  change 2*k=u+g at scale
  have dist : u=e-2*j+(2*j-e) := rfl
  by_contra! small
  have size : u≤27 := by omega
  have cap : q<2^((u+25)/2) := lt_of_lt_of_le lt
    (Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega))
  exact dill_exclude H eight ivy ou (by omega) size cap

#print axioms dill_data
#print axioms dill_gap

end FiveSeedForest
