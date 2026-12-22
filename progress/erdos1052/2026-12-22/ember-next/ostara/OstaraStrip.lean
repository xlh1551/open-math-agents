import OstaraScale

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ostara_strip (H : Ostara x z T n k F b r y l a E) : ∃ C, T=2^k*C+(y+F) := by
  have gap := H.gap
  have rp := H.rp
  have D := pow_dvd_pow 2 (by omega : k≤n-1)
  obtain ⟨c,hc⟩ := D
  have pos : 0<c := by
    by_contra! no
    rw [show c=0 by omega,mul_zero] at hc
    exact (by positivity : 0<2^(n-1)).ne hc.symm
  have yk := H.yk
  have sum := H.sumF
  have big := Nat.le_mul_of_pos_right (2^k) pos
  refine ⟨c-1,?_⟩
  rw [Nat.mul_sub,mul_one]
  omega

theorem ostara_eight (ht : Lilac T n) (le : i+4≤n) (ik : i+3≤k)
    (eq : T=2^k*C+B) (lo : 2*2^i≤B) (hi : B<3*2^i) : False := by
  have p : 0<2^i := by positivity
  obtain ⟨a,h⟩ := pow_dvd_pow 2 ik
  rw [pow_add] at h
  have cut : T/2^i=B/2^i+8*(a*C) := by
    rw [eq,h,show (2^i*2^3*a)*C+B=B+2^i*(8*(a*C)) by ring,Nat.add_mul_div_left _ _ p]
  have two := (Nat.le_div_iff_mul_le p).mpr lo
  have three := (Nat.div_lt_iff_lt_mul p).mpr hi
  have := lilac_forbid _ (ht.crop i le)
  omega

theorem ostara_wide (H : Ostara x z T n k F b r y l a E) : b+2≤l := by
  have ar := H.ar
  have rr := H.rr
  have gap := H.gap
  have rp := H.rp
  have kb := H.kb
  have kl := H.kl
  have bp := H.bp
  by_contra! no
  have small := Nat.pow_le_pow_right (by decide : 0<2) (by omega : l+2≤b)
  rw [pow_add] at small
  have qb : 2^b=2^(b-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel bp]
  have ef := H.ef
  have yh := H.yh
  have coarse := ostara_coarse H
  obtain ⟨C,eq⟩ := ostara_strip H
  exact ostara_eight H.ht (by omega : b-1+4≤n) (by omega) eq (by omega) (by omega)

#print axioms ostara_strip
#print axioms ostara_eight
#print axioms ostara_wide

end FiveSeedForest
