import KaempferiaTree

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem lcd_size (H : EndiveRecord e d j h u g m t f x q) :
    27≤j-h ∧ m+t=g+1 := by
  have sc := H.scale
  have off := H.offset
  have lg := H.large
  have grade := H.grade
  have lt := H.main.lt
  have split := H.main.split
  omega

theorem lcd_nine (H : EndiveRecord e d j h u g m 9 f x q) : False := by
  have gap := H.gap
  obtain ⟨room,eq⟩ := lcd_size H
  have z := H.cases le_rfl
  unfold EndiveCases at z
  have em : 1=e%4 := by omega
  have hit := kmp_apply H em le_rfl (by omega) (by omega) (by simp) kmp_nine
  apply hit
  simp only [jsnBottom,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem lcd_three (H : EndiveRecord e d j h u g m 3 f x q) :
    (q-1)/2^(m-8)=64 := by
  have gap := H.gap
  have grade := H.grade
  obtain ⟨room,eq⟩ := lcd_size H
  have z := H.cases (by decide)
  unfold EndiveCases at z
  have em : 3=e%4 := by omega
  have hit : jsnBottom q m 8 ∉ [71] := by
    by_cases stop : m=25
    · exact kmp_apply H em (by decide) (by omega) (by omega) (by omega) kmp_short
    exact kmp_apply H em (by decide) (by omega) (by omega) (by simp) kmp_three
  simp only [jsnBottom,List.mem_singleton] at hit
  omega

theorem lcd_table (H : EndiveRecord e d j h u g m t f x q) (small : t≤9) :
    (q-1)/2^(m-8)=64 ∧ ((e%4=1 ∧ t=8) ∨ (e%4=3 ∧ (t=3 ∨ t=7))) := by
  have z := H.cases small
  unfold EndiveCases at z
  have ex : t≠9 := by intro ht;subst t;exact lcd_nine H
  have tr : t=3 → (q-1)/2^(m-8)=64 := by intro ht;subst t;exact lcd_three H
  omega

theorem lcd_tight (H : EndiveRecord e d j h u g m t f x q) (small : t≤9) :
    q≤65*2^(m-8) ∧ 64*(2^j-d)<65*2^(j-h) := by
  have hv := (lcd_table H small).1
  have limit := (nerine_floor (q-1) (by positivity : 0<2^(m-8))).2
  rw [hv] at limit
  have deep := H.deep
  have qb : q≤65*2^(m-8) := by omega
  have raw := H.band.below
  rw [show 2^(m-2)=64*2^(m-8) by
    rw [show (64:ℕ)=2^6 by decide,←pow_add,show 6+(m-8)=m-2 by omega]] at raw
  have aux : 64*(2^j-d)^2<65*(2^(j-h))^2 := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^(m-8))
    nlinarith only [raw,Nat.mul_le_mul_right ((2^(j-h))^2) qb]
  refine ⟨qb,?_⟩
  apply (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ)≠0)).mp
  nlinarith only [aux,Nat.zero_le ((2^(j-h))^2)]

theorem lcd_gap (H : EndiveRecord e d j h u g m t f x q) :
    (e%4=1 ∧ g=u+14) ∨ (e%4=3 ∧ (g=u+4 ∨ g=u+12)) ∨ u+18≤g := by
  have sc := H.scale
  have off := H.offset
  by_cases small : t≤9
  · have := (lcd_table H small).2
    omega
  omega

theorem lcd_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    (e%4=1 → 4*h+2*j+10=2*e ∨ 4*h+2*j+14≤2*e) ∧
    (e%4=3 → 4*h+2*j=2*e ∨ 4*h+2*j+8=2*e ∨ 4*h+2*j+14≤2*e) ∧
    (2*e<4*h+2*j+14 → 64*(2^j-d)<65*2^(j-h)) := by
  intro e j h
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have step := lcd_gap H
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at step sc off
  refine ⟨by omega,by omega,?_⟩
  intro narrow
  exact (lcd_tight H (by omega)).2

#print axioms lcd_size
#print axioms lcd_nine
#print axioms lcd_three
#print axioms lcd_table
#print axioms lcd_tight
#print axioms lcd_gap
#print axioms lcd_width

end FiveSeedForest
