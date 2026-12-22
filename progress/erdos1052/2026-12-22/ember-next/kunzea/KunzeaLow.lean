import KunzeaSetup

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kunzea_low (H : Kunzea d Y w u v L s i f x t) (lt : u<v) :
    ((1-2^(2*u)*((x:ℤ)-1))+2^(t+u)*s)*((x:ℤ)+1) ≡
      2^(2*u)-2^t*(s:ℤ)*(1-2^u) [ZMOD 2^(w-u)] := by
  obtain ⟨uv,id⟩ := H.cut.low lt
  have eq : (d:ℤ)=1+2^u*(x:ℤ) := by exact_mod_cast id
  have md := H.hit
  rw [eq,←uv,pow_succ] at md
  rw [two_mul u,pow_add,pow_add]
  convert md.add_right (2^u*(s:ℤ)*2^t*((x:ℤ)+1)-2^(u:ℕ)*2^u*((x:ℤ)-1)*((x:ℤ)+1)
    -1-2*2^u*x) using 1 <;> ring

theorem kunzea_odd (H : Kunzea d Y w u v L s i f x t) :
    GalVal 0 ((1-2^(2*u)*((x:ℤ)-1))+2^(t+u)*s) := by
  have ur := H.ur
  have lo := (gal_zero (gal_pow (2*u)) (by omega : 1≤2*u)).mul_right ((x:ℤ)-1)
  have hi := (gal_zero (gal_pow (t+u)) (by omega : 1≤t+u)).mul_right (s:ℤ)
  have md := (lo.sub_left 1).add hi
  simp only [zero_mul,sub_zero,add_zero] at md
  exact md

theorem kunzea_short (H : Kunzea d Y w u v L s i f x t) :
    ∃ k, k<w-u ∧ k%4≠0 ∧ GalVal k
      (2^(2*u)-2^t*(s:ℤ)*(1-2^u)) := by
  have tr := H.tr
  have ur := H.ur
  have room := H.room
  by_cases tie : t=2*u
  · have ir := H.ir
    have ord := gal_sub (gal_scale_unit (gal_unit _ H.os) u)
      (gal_scale_unit (gal_unit _ H.of') i) (by omega)
    refine ⟨2*u+min u i,by omega,by omega,?_⟩
    rw [tie]
    have eq : 2^i*(f:ℤ)=(s:ℤ)-1 := by rw [H.sv];ring
    rw [eq] at ord
    convert gal_scale ord (2*u) using 1
    ring
  have unit : GalVal 0 ((1:ℤ)-2^u) := by
    have md := (gal_zero (gal_pow u) (by omega : 1≤u)).sub_left 1
    rw [sub_zero] at md
    exact md
  have ord := gal_mul (gal_scale_unit (gal_unit _ H.os) t) unit
  exact ⟨min (2*u) t,by omega,by omega,gal_sub (gal_pow (2*u)) ord (by omega)⟩

theorem kunzea_high (H : Kunzea d Y w u v L s i f x t) : v<u := by
  have vp := H.vr
  have ur := H.ur
  by_contra! no
  obtain ⟨k,lt,ne,ord⟩ := kunzea_short H
  have hit := gal_down ord (kunzea_low H (by omega)) lt
  exact ne (gal_word H.cut.ix (gal_odd_left (kunzea_odd H) hit))

#print axioms kunzea_low
#print axioms kunzea_odd
#print axioms kunzea_short
#print axioms kunzea_high

end FiveSeedForest
