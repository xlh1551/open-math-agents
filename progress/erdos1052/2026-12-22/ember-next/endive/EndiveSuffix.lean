import EndiveLift

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem endive_inv (H : NettleUpper e d f x j h q) (legal : Ivy (d-1))
    (res : d%8=1) (large : 15≤e) :
    yuccaQ 32768 (d%32768)=f%32768 := by
  have ev : 2^e%32768=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 large)
  have inv : d*(f%32768) ≡ 1 [MOD 32768] := by
    unfold Nat.ModEq
    rw [Nat.mul_mod_mod,H.df,Nat.add_mod,ev]
  exact yucca_inverse (w:=15) (by decide) (Nat.odd_iff.mpr (by omega))
    (Nat.mod_lt _ (by decide)) (Nat.mod_mod _ _).symm inv (endive_rows res legal).1

theorem endive_suffix (legal : Ivy (d-1)) (v : Y=(d-1)/2^u)
    (hit : (Y+1)%8=N%8) : endiveSuffix N (Y%15)=true := by
  have a := nerine_prefix legal u
  have b := nerine_prefix legal (u+1)
  have c := nerine_prefix legal (u+2)
  have f := nerine_prefix legal (u+3)
  rw [←v] at a
  rw [pow_add,←Nat.div_div_eq_div_mul,←v] at b c f
  simp only [endiveSuffix,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq]
  omega

theorem endive_bottom (H : NettleUpper e d f x j h q) (legal : Ivy (d-1))
    (res : d%8=1) (large : 15≤e) (deep : 15≤x+1) (v : Y=(d-1)/2^u)
    (hit : Y+f=2^(x+1)+N) : endiveSuffix N (Y%15)=true ∧
    (N=8 → Y%15≠3) ∧ (N=113 → Y%15≠0) ∧
    (N=120 → Y%15≠7) ∧ (N=248 → Y%15≠1) := by
  have ev : 2^(x+1)%32768=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 deep)
  have dm := H.df
  have ee : 2^e%32768=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 large)
  have fm := congrArg (· % 8) dm
  rw [Nat.mul_mod,res,one_mul,Nat.mod_mod] at fm
  have bot : (Y+yuccaQ 32768 (d%32768))%32768=N%32768 := by
    rw [endive_inv H legal res large,Nat.add_mod_mod,hit,Nat.add_mod,ev,zero_add,Nat.mod_mod]
  obtain ⟨_,a,b,c,g⟩ := endive_rows res legal
  refine ⟨endive_suffix legal v (by omega),?_,?_,?_,?_⟩
  · rintro rfl;exact endive_lift legal v bot a
  · rintro rfl;exact endive_lift legal v bot b
  · rintro rfl;exact endive_lift legal v bot c
  · rintro rfl;exact endive_lift legal v bot g

#print axioms endive_inv
#print axioms endive_suffix
#print axioms endive_bottom

end FiveSeedForest
