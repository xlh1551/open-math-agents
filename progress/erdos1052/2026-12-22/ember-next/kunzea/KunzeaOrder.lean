import KunzeaLow

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kunzea_size (H : Kunzea d Y w u v L s i f x t) : 3*v≤u+1 ∧ u+1≠4*v := by
  have lt := kunzea_high H
  obtain ⟨c,eq⟩ := H.cut.mult
  have pos : 0<c := by
    by_contra! no
    rw [show c=0 by omega,mul_zero,zero_add,mul_one] at eq
    omega
  constructor
  · rw [eq,mul_comm 3 v]
    exact Nat.mul_le_mul_left _ (by omega)
  intro ne
  rw [eq,mul_comm 4 v] at ne
  have := Nat.eq_of_mul_eq_mul_left (show 0<v by have := H.vp;omega) ne
  omega

theorem kunzea_order (H : Kunzea d Y w u v L s i f x t) :
    v<t ∧ GalVal v ((x:ℤ)+1) := by
  have tr := H.tr
  have vr := H.vr
  have lt := kunzea_high H
  have room := H.room
  have dm := ixia_dmod H.ord lt.le
  have hh := (joyweed_delta H.od dm).2
  have lo := gal_mul (gal_scale_unit (gal_unit _ H.os) t) (gal_unit _ H.od)
  have hit : (1+2^v)*((x:ℤ)+1) ≡ (d:ℤ)^2-1+2^v-2^t*s*d [ZMOD 2^(w-u)] := by
    convert H.hit.add_right (2^v-1) using 1 <;> ring
  have ord := gal_down (gal_sub hh lo (by omega)) hit (by omega)
  have val := gal_odd_left (joyweed_mul H.vp) ord
  have := gal_word H.cut.ix val
  have vt : v<t := by omega
  exact ⟨vt,by simpa only [add_zero,min_eq_left vt.le] using val⟩

theorem kunzea_word (ix : Ivy x) (_vp : 4≤v) (vr : v%4=0)
    (ord : GalVal v ((x:ℤ)+1)) :
    ∃ k, k%4=1 ∧ GalVal k ((x:ℤ)+1+2^v) := by
  have nx : x+1 ≡ 2^v [MOD 2^(v+1)] := by
    apply (gal_nat _ v).mp
    push_cast
    exact ord
  obtain ⟨b,eq⟩ := euphorbia_exact nx
  have pp : 0<2^v := by positivity
  have div : x/2^v=2*b := by
    have val : x=2^v-1+2^v*(2*b) := by rw [mul_add,mul_one] at eq;omega
    rw [val,Nat.add_mul_div_left _ _ pp,Nat.div_eq_of_lt (by omega : 2^v-1<2^v),zero_add]
  obtain ⟨j,hj⟩ := gal_exists (by positivity : (↑(x/2^v):ℤ)+2≠0)
  have jr := gal_run ix (by omega : x/2^v%2=0) hj
  have val : (x:ℤ)+1=2^v*((2:ℤ)*b+1) := by exact_mod_cast eq
  rw [div] at hj
  push_cast at hj
  refine ⟨v+j,by omega,?_⟩
  rw [val]
  convert gal_scale hj v using 1
  ring

#print axioms kunzea_size
#print axioms kunzea_order
#print axioms kunzea_word

end FiveSeedForest
