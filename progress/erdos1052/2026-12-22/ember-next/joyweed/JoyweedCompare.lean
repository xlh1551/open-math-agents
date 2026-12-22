import JoyweedExpand

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem joyweed_compare (H : Joyweed d Y w u v L s i f r x p) (pm : p%4=0) :
    ∃ t, t≤v+p ∧ t%4≠3 ∧ GalVal t
      (1-(s:ℤ)+2^(v+1)+2^p*(1+2^v)*((d:ℤ)^2-(1+2^v))) := by
  have pp := H.pp
  have vr := H.vr
  have ir := H.ir
  have h := gal_mul (gal_scale_unit (joyweed_mul H.vp) p) (joyweed_delta H.od H.dm).1
  by_cases tie : i=v+1
  · have eq : 1-(s:ℤ)+2^(v+1)=2^(v+1)*(1-(f:ℤ)) := by rw [H.sv,tie];ring
    rw [eq]
    rcases H.more with one|⟨j,c,jr,co,fv⟩
    · rw [one]
      simp only [Nat.cast_one,sub_self,mul_zero,zero_add]
      exact ⟨p+v,by omega,by omega,h⟩
    have ord := gal_scale (gal_neg (gal_scale_unit (gal_unit _ co) j)) (v+1)
    rw [show 1-(f:ℤ)=-(2^j*(c:ℤ)) by rw [fv];ring]
    exact ⟨min (v+1+j) (p+v),by omega,by omega,gal_add ord h (by omega)⟩
  have ord : GalVal (min (v+1) i) (1-(s:ℤ)+2^(v+1)) := by
    rw [H.sv]
    convert gal_sub (gal_pow (v+1)) (gal_scale_unit (gal_unit _ H.of') i) (Ne.symm tie) using 1
    ring
  exact ⟨min (v+1) i,by omega,by omega,gal_add_of_lt ord h (by omega)⟩

theorem joyweed_large (H : Joyweed d Y w u v L s i f r x p) (lt : r < i) : False := by
  obtain ⟨pm,_,pr⟩ := joyweed_first H
  obtain ⟨y,iy,eq⟩ := joyweed_split H pr lt.le le_rfl
  obtain ⟨t,le,ne,ord⟩ := joyweed_compare H pm
  have aux := gal_down ord (joyweed_expand H pr) (by omega)
  have ha := joyweed_mul H.vp
  have h2 : GalVal 0 (((1:ℤ)+2^v)^2) := by rw [sq];exact gal_mul ha ha
  have hJ := gal_odd_left h2 aux
  rw [eq,show (2:ℤ)^p+2^r*y-2^p+2^r=2^r*((y:ℤ)+1) by ring] at hJ
  obtain ⟨le',hy⟩ := gal_cancel hJ (gal_pow r)
  have := gal_word iy hy
  have rr := H.rr
  omega

theorem joyweed_early (H : Ixia d Y w u v L s i f) : u<L := by
  have ne := ixia_no_equal H
  by_contra! le
  obtain ⟨r,x,p,h⟩ := joyweed_setup H (by omega)
  have ir := h.ir
  have rr := h.rr
  rcases (by omega : i < r ∨ r < i) with lt|lt
  · exact joyweed_small h lt
  exact joyweed_large h lt

#print axioms joyweed_compare
#print axioms joyweed_large
#print axioms joyweed_early

end FiveSeedForest
