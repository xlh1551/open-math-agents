import PoppyBuild

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def PoppyBad (e d : ℕ) : Prop := ∃ (n : ℕ) (S : Finset ℕ), Data n S ∧
  CamelliaFree n S d ∧ padicValNat 2 n=e ∧ e+15<4*bayHeight d+Nat.log 2 e

def poppyWidth (e d : ℕ) := elmDistance e (2*bayWidth d)+(e+4-4*bayHeight d)

theorem poppy_data (bad : PoppyBad e d) :
    ∃ b m z u q x : ℕ, b<2 ∧ z∈poppySamples m ∧ 2*m=poppyWidth e d ∧
      PoppyRecord e d b (Nat.log 2 e) m z (bayHeight d) u q x := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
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
  exact ⟨b,k,z,_,q,x,hb,hz,scale,record⟩

#print axioms poppy_data

end FiveSeedForest
