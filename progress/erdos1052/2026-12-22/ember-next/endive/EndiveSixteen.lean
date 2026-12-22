import EndiveWidth

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem endive_sixteen (H : EndiveRecord e d j h u g m t f x q)
    (phase : e%4=1) (nine : t=9)
    (pair : (q-1)/2^(m-8)=241 ∨ (q-1)/2^(m-8)=248) : q%16=1 := by
  have lt := H.main.lt
  have off := H.offset
  have sc := H.scale
  have gap := H.gap
  have ux := H.ux
  have lg := H.large
  have rm := H.room
  have eq : m-8=u := by omega
  rw [eq] at pair
  let Y := (d-1)/2^u
  let N := (q-1)/2^u
  have sh := nerine_shift H.main (by omega : j-x=u+0)
  rw [pow_zero,one_mul,one_mul] at sh
  change Y+f=2^(x+1)+N at sh
  have sp := H.main.split
  have oh := H.odd
  have grade := H.grade
  have cy := nerine_cycle (x+1)
  rw [show (x+1)%4=1 by omega] at cy
  have legal := H.band.legal
  have dp := H.main.big
  have dd := nerine_fifteen legal
  have fm := congrArg (· % 15) H.main.df
  rw [Nat.mul_mod,show d%15=1 by omega,one_mul,Nat.mod_mod,Nat.add_mod,nerine_cycle e,phase] at fm
  have dig := nerine_prefix legal (u+5)
  rw [pow_add,←Nat.div_div_eq_div_mul] at dig
  change Y/32%15=0 ∨ Y/32%15=1 ∨ Y/32%15=3 ∨ Y/32%15=7 at dig
  have dm : d%16=1 := by
    obtain ⟨z,ok,dz⟩ := yucca_strip legal H.eight
    rcases yucca_split ok with ⟨r,even,_⟩|⟨r,ones,_⟩
    · omega
    have mf := congrArg (· % 32) H.main.df
    have ev : 2^e%32=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 5≤e))
    have xv : 2^(x+1)%32=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 5≤x+1))
    rw [Nat.mul_mod,show d%32=25 by omega,Nat.add_mod,ev] at mf
    change N=241 ∨ N=248 at pair
    have ninef : f%32=9 := by omega
    clear mf
    omega
  have ex := H.main.ex
  have v : 2^(j-x)%16=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 4≤j-x))
  have r : 2^j%16=0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (by omega : 4≤j))
  have more := congrArg (· % 16) ex
  rw [Nat.add_mod,Nat.mul_mod,v,zero_mul,Nat.zero_mod,dm,Nat.add_mod (2*2^j),
    Nat.mul_mod 2 (2^j),r] at more
  omega

#print axioms endive_sixteen

end FiveSeedForest
