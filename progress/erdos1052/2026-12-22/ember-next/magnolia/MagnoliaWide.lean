import MagnoliaGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem magnolia_wide_error (size : 3≤M) (cap : q≤2^M) (small : u<M) :
    q^2+4*2^u≤2^(3*M) := by
  have first := Nat.pow_le_pow_left cap 2
  rw [←pow_mul] at first
  have next := Nat.pow_le_pow_right (by decide : 0<2) (show u+2≤M*2 by omega)
  rw [pow_add] at next
  have total := Nat.pow_le_pow_right (by decide : 0<2) (show M*2+1≤3*M by omega)
  rw [pow_succ] at total
  omega

theorem magnolia_wide_collision (size : 3≤M) (cap : q≤2^M) (sm1 : u<M) (sm2 : v<M)
    (low : 2^c≤x^2) (odd : Odd y) (apart : 2*k+6*M+2<c)
    (first : x^2+4*2^u=4*2^c*q+q^2)
    (second : y^2+4*2^v=4*2^(c+2*k)*q+q^2) : k=0 ∧ u=v := by
  have step : 4*2^(c+2*k)*q=(2^k)^2*(4*2^c*q) := by
    rw [pow_add,mul_comm 2 k,pow_mul];ring
  rw [step] at second
  have same : 2^k*x=y := by
    by_contra ne
    have one := magnolia_wide_error size cap sm1
    have two := magnolia_wide_error size cap sm2
    have bound := laurel_compare (by positivity : 0<2^k) first second
      (show 4*2^u+q^2≤2^(3*M) by omega) (by omega) ne
    have exp : 2*2^k*2^(3*M)=2^(k+3*M+1) := by rw [pow_succ',pow_add,mul_assoc]
    rw [exp] at bound
    have hit := low.trans (Nat.pow_le_pow_left bound 2)
    rw [←pow_mul] at hit
    have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp hit
    omega
  have zero : k=0 := by
    by_contra pos
    have := dvd_mul_of_dvd_left (dvd_pow_self 2 pos) x
    rw [same] at this
    have := Nat.odd_iff.mp odd
    omega
  subst k
  simp only [pow_zero,one_mul,one_pow] at same second
  subst y
  have uv : 2^u=2^v := by omega
  exact ⟨rfl,le_antisymm ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp uv.le)
    ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp uv.ge)⟩

theorem magnolia_wide_ordered (size : 3≤M) (cap : q≤2^M) (left : LaurelSample M q e c)
    (right : LaurelSample M q E C) (parity : c%2=C%2) (le : c≤C)
    (close : E≤e+50*M) : e=E := by
  obtain ⟨lo,u,x,sm,eq,_,low,first⟩ := left
  obtain ⟨_,v,y,sm',eq',odd,_,second⟩ := right
  let k := (C-c)/2
  have cc : C=c+2*k := by unfold k;omega
  rw [cc] at second
  obtain ⟨zero,uv⟩ := magnolia_wide_collision size cap sm sm' low odd (by omega) first second
  omega

theorem magnolia_wide_fiber (size : 3≤M) (cap : q≤2^M) (a b : ℕ) :
    (laurelFiber M q a b).card≤1 := by
  apply card_le_one.mpr
  intro e he E hE
  obtain ⟨hi,fl,c,hc,left⟩ := mem_filter.mp he
  obtain ⟨hi',fl',C,hC,right⟩ := mem_filter.mp hE
  have := mem_range.mp hi
  have := mem_range.mp hi'
  have l := left.1
  have r := right.1
  have close : E≤e+50*M ∧ e≤E+50*M := by split_ifs at fl fl' <;> omega
  rcases le_total c C with le|le
  · exact magnolia_wide_ordered size cap left right (hc.trans hC.symm) le close.1
  exact (magnolia_wide_ordered size cap right left (hC.trans hc.symm) le close.2).symm

#print axioms magnolia_wide_error
#print axioms magnolia_wide_collision
#print axioms magnolia_wide_ordered
#print axioms magnolia_wide_fiber

end FiveSeedForest
