import XanthosomaPeriod

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem yus_end (H : EndiveRecord e d j h u g m t f x q) (hl : l=h%60)
    (em : w=e%4) : xanEnd l w t m (jsnBottom q m m)=true := by
  have off := H.offset
  have sc := H.scale
  have grade := H.grade
  have gap := H.gap
  have ux := H.ux
  have ex := H.main.ex
  have eight := H.eight
  have odd := H.main.oq
  have a : 27≤m+t-1 := by omega
  have b : (m+t-1)%4=w := by omega
  have c : (q-1)%2=0 := by omega
  have e8 : m<t+2 ∨ (q-1)%8=0 := by
    by_cases sm : m<t+2
    · exact Or.inl sm
    have dv : 8∣2^(j-x)*f := dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3≤j-x)) _
    have dj : 8∣2^j := pow_dvd_pow 2 (by omega : 3≤j)
    omega
  simp only [xanEnd,jsnBottom,Nat.sub_self,pow_zero,Nat.div_one,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq]
  refine ⟨⟨⟨⟨a,b⟩,c⟩,e8⟩,List.all_eq_true.mpr ?_⟩
  intro r rr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at rr
  rcases rr with rfl|rfl|rfl|rfl|rfl <;> exact nym_square H hl (by decide) (by decide)

theorem yus_node (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : l=bayHeight d%60) (em : w=e%4) (start : 2≤k) (deep : k≤m) :
    xanNode l w t k (jsnTop d (bayWidth d) (bayHeight d) k) (jsnBottom q m k)=true := by
  have size := deep.trans (nym_data bad H).2.1
  have sc := H.scale
  have off := H.offset
  have ux := H.ux
  have split := H.main.split
  have lt := H.main.lt
  have grade := H.grade
  have oh := H.odd
  have xm : (x+1)%4=t%4 := by omega
  have b := jsn_band H.band start size deep (by omega)
    (rfl : jsnTop d (bayWidth d) (bayHeight d) k=_)
    (rfl : jsnBottom q m k=_)
  have a := jsn_high H.band (by omega : bayWidth d=bayWidth d-bayHeight d+bayHeight d)
    H.odd size (rfl : jsnTop d (bayWidth d) (bayHeight d) k=_)
  rw [xanNode,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,decide_eq_true_eq,Bool.or_eq_true,decide_eq_true_eq]
  refine ⟨⟨⟨b,a⟩,?_⟩,nym_high bad H hl deep⟩
  by_cases sm : k+1<t
  · exact Or.inl sm
  have cut : bayWidth d-x=m-k+(k+1-t) := by omega
  exact Or.inr (jsn_low H em xm cut rfl)

theorem yus_walk (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : l=bayHeight d%60) (em : w=e%4) (start : 2≤k) (deep : k≤m) (r : ℕ) :
    xanWalk l w t r k (jsnTop d (bayWidth d) (bayHeight d) k) (jsnBottom q m k)=true := by
  induction r generalizing k with
  | zero =>
    rw [xanWalk]
    exact yus_node bad H hl em start deep
  | succ r ih =>
    rw [xanWalk,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨yus_node bad H hl em start deep,?_⟩
    by_cases ke : k=m
    · subst k
      exact Or.inl (yus_end H hl em)
    have fit := (nym_data bad H).2.1
    obtain ⟨i,ii,pi⟩ := jsn_child (y:=2^bayWidth d-d)
      (show k+1≤bayWidth d-bayHeight d by omega)
    obtain ⟨b,bb,nb⟩ := jsn_child (y:=q-1) (show k+1≤m by omega)
    refine Or.inr (List.any_eq_true.mpr ⟨i,ii,List.any_eq_true.mpr ⟨b,bb,?_⟩⟩)
    have step := ih (k:=k+1) (by omega) (by omega)
    unfold jsnTop jsnBottom at *
    rwa [pi,nb] at step

theorem yus_seed (H : EndiveRecord e d j h u g m t f x q) :
    4≤jsnTop d j h 2 ∧ jsnTop d j h 2<8 ∧ jsnBottom q m 2<4 := by
  have sz := (lcd_size H).1
  have lo := H.band.low
  have hi := H.band.high
  have deep := H.deep
  have qq := (lantana_bound H.band).2
  have hp : 0<2^(j-h-2) := by positivity
  have mp : 0<2^(m-2) := by positivity
  have eq : 2^(j-h)=4*2^(j-h-2) := by
    rw [show 4=(2:ℕ)^2 by decide,←pow_add,show 2+(j-h-2)=j-h by omega]
  rw [eq] at lo hi
  rw [add_comm (m-2) 2,pow_add] at qq
  unfold jsnTop jsnBottom
  exact ⟨(Nat.le_div_iff_mul_le hp).mpr lo,(Nat.div_lt_iff_lt_mul hp).mpr (by omega),
    (Nat.div_lt_iff_lt_mul mp).mpr (by omega)⟩

theorem yus_no (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (check : xanAll (e%4) t=true) : False := by
  obtain ⟨lo,hi,nb⟩ := yus_seed H
  have phase := (nym_data bad H).2.2
  let b := bayHeight d%60/4
  let i := jsnTop d (bayWidth d) (bayHeight d) 2-4
  have lt : b<15 := by unfold b;omega
  have hl : 4*b+1=bayHeight d%60 := by unfold b;omega
  have il : i<4 := by unfold i;omega
  have eq : 4+i=jsnTop d (bayWidth d) (bayHeight d) 2 := by unfold i;omega
  have deep := H.deep
  have path := yus_walk bad H hl (rfl : e%4=e%4) (le_refl 2) (by omega) 42
  rw [xanAll,List.all_eq_true] at check
  have row := check b (List.mem_range.mpr lt)
  have col := List.all_eq_true.mp row i (List.mem_range.mpr il)
  have hit := List.all_eq_true.mp col _ (List.mem_range.mpr nb)
  rw [eq,path] at hit
  contradiction

theorem yus_cases (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) :
    (e%4=1 → t=8 ∨ t=12 ∨ t=13 ∨ 15≤t) ∧
    (e%4=3 → t=3 ∨ t=7 ∨ t=11 ∨ t=12 ∨ 15≤t) := by
  by_cases sm : t≤9
  · have := (lcd_table H sm).2
    omega
  constructor
  · intro w
    by_contra! no
    apply yus_no bad H
    rw [w]
    rcases (show t=10 ∨ t=11 ∨ t=14 by omega) with rfl|rfl|rfl
    · exact xan_ten_one
    · exact xan_eleven_one
    exact xan_fourteen_one
  intro w
  by_contra! no
  apply yus_no bad H
  rw [w]
  rcases (show t=10 ∨ t=13 ∨ t=14 by omega) with rfl|rfl|rfl
  · exact xan_ten_three
  · exact xan_thirteen_three
  exact xan_fourteen_three

open FiveNoFive FiveSuccessorCatalog

theorem yus_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let e := padicValNat 2 n
    let j := bayWidth d
    let h := bayHeight d
    let r := 4*h+2*j
    (e%4=1 → r+10=2*e ∨ r+18=2*e ∨ r+20=2*e ∨ r+24≤2*e) ∧
    (e%4=3 → r=2*e ∨ r+8=2*e ∨ r+16=2*e ∨ r+18=2*e ∨ r+24≤2*e) ∧
    (2*e<r+16 → h%1260=1 ∧ 2^2534≤e) := by
  intro e j h r
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad e d := ⟨n,S,D,free,rfl,bad⟩
  have cases := yus_cases fail H
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  have phase := H.main.split
  have ou := H.ou
  unfold elmDistance at sc off ou
  refine ⟨by omega,by omega,?_⟩
  intro sm
  exact wei_limit D free bad upper (by omega)

#print axioms yus_end
#print axioms yus_node
#print axioms yus_walk
#print axioms yus_seed
#print axioms yus_no
#print axioms yus_cases
#print axioms yus_width

end FiveSeedForest
