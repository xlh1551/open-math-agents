import OleariaSuffix

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem ole_square (H : EndiveRecord e d j h u g m t f x q) (hl : l=h%60)
    (phase : h%4=1) :
    nymSquare l t m (q-1) 17=true := by
  let z := 2*(2^j-d)+q
  have off := H.offset
  have qp : 0<q := by have := H.main.oq;omega
  have eq := nym_identity H
  rw [nymSquare,List.any_eq_true]
  refine ⟨z%17,List.mem_range.mpr (Nat.mod_lt _ (by decide : 0<17)),?_⟩
  rw [beq_iff_eq,Nat.sub_add_cancel qp,show m+1-t=u by omega]
  change (z%17)^2+2^(u+2) ≡ q^2+2^(m+2*l)*q [MOD 17]
  refine (((Nat.mod_modEq z 17).pow 2).add_right _).trans ?_
  unfold z
  rw [eq]
  have md := ((wei_reduce (by decide : 2^8 ≡ 1 [MOD 17]) (by omega : 2=(2*h)%8)).trans
    (wei_reduce (by decide : 2^8 ≡ 1 [MOD 17]) (by omega : 2=(2*l)%8)).symm).mul_left (2^m)
  rw [←pow_add,←pow_add] at md
  exact (md.mul_right q).add_left _

theorem ole_end (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (hl : l=bayHeight d%60) (em : w=e%4) :
    oleEnd l w t m (jsnBottom q m m)=true := by
  simp only [oleEnd,Bool.and_eq_true]
  refine ⟨⟨⟨cms_end bad H hl em,?_⟩,?_⟩,?_⟩ <;>
    simp only [jsnBottom,Nat.sub_self,pow_zero,Nat.div_one]
  · exact ole_square H hl (nym_data bad H).2.2
  · exact nym_square H hl (by decide +kernel) (by decide)
  exact nym_square H hl (by decide +kernel) (by decide)

theorem ole_walk (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (hl : l=bayHeight d%60) (em : w=e%4) (avoid : ∀ i, 2 ≤ i → i ≤ m →
      oleHit l w t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false)
    (start : 2≤k) (deep : k≤m) (r : ℕ) :
    oleWalk l w t r k (jsnTop d (bayWidth d) (bayHeight d) k) (jsnBottom q m k)=true := by
  induction r generalizing k with
  | zero =>
    rw [oleWalk]
    rw [cms_node bad H hl em start deep,avoid _ start deep]
    rfl
  | succ r ih =>
    rw [oleWalk,Bool.and_eq_true,Bool.or_eq_true]
    rw [cms_node bad H hl em start deep,avoid _ start deep]
    refine ⟨rfl,?_⟩
    by_cases ke : k=m
    · subst k
      have off := H.offset
      have ou := H.ou
      left
      rw [Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨by omega,ole_end bad H hl em⟩
    have fit := (nym_data bad H).2.1
    obtain ⟨i,ii,pi⟩ := jsn_child (y:=2^bayWidth d-d)
      (show k+1≤bayWidth d-bayHeight d by omega)
    obtain ⟨b,bb,nb⟩ := jsn_child (y:=q-1) (show k+1≤m by omega)
    refine Or.inr (List.any_eq_true.mpr ⟨i,ii,List.any_eq_true.mpr ⟨b,bb,?_⟩⟩)
    have step := ih (k:=k+1) (by omega) (by omega)
    unfold jsnTop jsnBottom at *
    rwa [pi,nb] at step

theorem ole_close (size : p<2^(k+1))
    (lo : p^2<2^(k+2)*(n+1)) (hi : 2^(k+2)*n<(p+1)^2) :
    n=p^2/2^(k+2) ∨ n=p^2/2^(k+2)+1 := by
  have pos : 0<(2:ℕ)^(k+2) := by positivity
  obtain ⟨_,b⟩ := nerine_floor (p^2) pos
  rw [mul_comm (2^(k+2))] at lo
  rw [add_sq,mul_one,one_pow] at hi
  have db : (2:ℕ)^(k+2)=2*2^(k+1) := pow_succ' 2 (k+1)
  have low : p^2/2^(k+2)<n+1 := (Nat.div_lt_iff_lt_mul pos).mpr lo
  have up : n<p^2/2^(k+2)+2 := by
    suffices 2^(k+2)*n<2^(k+2)*(p^2/2^(k+2)+2) from Nat.lt_of_mul_lt_mul_left this
    apply hi.trans_le
    rw [show p^2/2^(k+2)+2=p^2/2^(k+2)+1+1 by omega,Nat.mul_succ,
      mul_comm (2^(k+2)) (p^2/2^(k+2)+1)]
    omega
  omega

theorem ole_pair (H : EndiveRecord e d j h u g m t f x q) (start : 2≤k)
    (fit : k≤j-h) (deep : k≤m) : ∃ b ∈ [0,1],
    jsnBottom q m k=(jsnTop d j h k)^2/2^(k+2)+b := by
  have big := H.deep
  obtain ⟨lo,hi⟩ := jsn_band H.band start fit deep (by omega)
    (rfl : jsnTop d j h k=_) (rfl : jsnBottom q m k=_)
  have cap : jsnTop d j h k<2^(k+1) := by
    unfold jsnTop
    rw [Nat.div_lt_iff_lt_mul (by positivity),pow_succ',mul_assoc,←pow_add,Nat.add_sub_of_le fit]
    exact H.band.high
  rcases ole_close cap lo hi with h|h
  · exact ⟨0,by simp,by omega⟩
  exact ⟨1,by simp,h⟩

theorem ole_start (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (hl : l=bayHeight d%60)
    (avoid : ∀ i, 2 ≤ i → i ≤ m →
      oleHit l (e%4) t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false) (tp : 18≤t) (eq : k+1=t) :
    oleStart l k (jsnTop d (bayWidth d) (bayHeight d) k)=true := by
  have res : e%6=1 := by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    exact D.residue
  have off := H.offset
  have deep : k≤m := by omega
  have ew : e%4∈[1,3] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    omega
  obtain ⟨b,hb,bot⟩ := ole_pair H (by omega : 2≤k) (deep.trans (nym_data bad H).2.1) deep
  rw [oleStart,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨by omega,List.any_eq_true.mpr ⟨e%4,ew,List.any_eq_true.mpr ⟨b,hb,?_⟩⟩⟩
  rw [eq,←bot]
  exact ole_walk bad H hl rfl avoid (by omega) deep 95

theorem ole_high (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (hl : l=bayHeight d%60)
    (start : 2≤k) (deep : k≤m) :
    oleHigh l k (jsnTop d (bayWidth d) (bayHeight d) k)=true := by
  have a := yus_node bad H hl rfl start deep
  simp only [xanNode,Bool.and_eq_true] at a
  rw [oleHigh,Bool.and_eq_true]
  exact ⟨a.1.1.2,a.2⟩

theorem ole_tree (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (hl : l=bayHeight d%60)
    (avoid : ∀ i, 2 ≤ i → i ≤ m →
      oleHit l (e%4) t i (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false) (tp : 18≤t)
    (start : 2≤k) (lt : k<t) (s : ℕ) (le : t≤k+s+1) :
    oleTree l s k (jsnTop d (bayWidth d) (bayHeight d) k)=true := by
  have off := H.offset
  induction s generalizing k with
  | zero =>
    rw [oleTree,Bool.and_eq_true]
    exact ⟨ole_high bad H hl start (by omega),ole_start bad H hl avoid tp (by omega)⟩
  | succ s ih =>
    rw [oleTree,Bool.and_eq_true,Bool.or_eq_true]
    refine ⟨ole_high bad H hl start (by omega),?_⟩
    by_cases eq : k+1=t
    · exact Or.inl (ole_start bad H hl avoid tp eq)
    have fit := (nym_data bad H).2.1
    obtain ⟨i,ii,pi⟩ := jsn_child (y:=2^bayWidth d-d)
      (show k+1≤bayWidth d-bayHeight d by omega)
    refine Or.inr (List.any_eq_true.mpr ⟨i,ii,?_⟩)
    have step := ih (k:=k+1) (by omega) (by omega) (by omega)
    unfold jsnTop at *
    rwa [pi] at step

theorem ole_table (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) : oleAll (bayHeight d%60)=true := by
  obtain ⟨big,_,phase⟩ := nym_data bad H
  have hp : 5<bayHeight d := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) h
    omega
  have prime : (bayHeight d).Prime := by
    obtain ⟨n,S,D,free,rfl,_⟩ := bad
    exact (camellia_leaf D free).2.1
  have three : ¬3∣bayHeight d := by
    intro dv
    rcases (Nat.dvd_prime prime).mp dv with a|a <;> omega
  have five : ¬5∣bayHeight d := by
    intro dv
    rcases (Nat.dvd_prime prime).mp dv with a|a <;> omega
  have table : ∀ i : Fin 60, i.val%4=1 → ¬3∣i.val → ¬5∣i.val →
      i.val=1 ∨ i.val=13 ∨ i.val=17 ∨ i.val=29 ∨ i.val=37 ∨ i.val=41 ∨ i.val=49 ∨ i.val=53 := by decide +kernel
  have h := table ⟨bayHeight d%60,by omega⟩
    (show bayHeight d%60%4=1 by omega) (show ¬3∣bayHeight d%60 by omega)
    (show ¬5∣bayHeight d%60 by omega)
  simp only at h
  rcases h with r|r|r|r|r|r|r|r <;> rw [r]
  · exact ole_search_1
  · exact ole_search_13
  · exact ole_search_17
  · exact ole_search_29
  · exact ole_search_37
  · exact ole_search_41
  · exact ole_search_49
  · exact ole_search_53

theorem ole_hit (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 18≤t) (tu : t≤24) :
    ∃ i, 2 ≤ i ∧ i ≤ m ∧ oleHit (bayHeight d%60) (e%4) t i
      (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=true := by
  by_contra! avoid
  have no : ∀ i, 2 ≤ i → i ≤ m → oleHit (bayHeight d%60) (e%4) t i
      (jsnTop d (bayWidth d) (bayHeight d) i) (jsnBottom q m i)=false := by
    intro i lo hi
    simpa using avoid i lo hi
  obtain ⟨lo,hi,_⟩ := yus_seed H
  let i := jsnTop d (bayWidth d) (bayHeight d) 2-4
  have il : i<4 := by unfold i;omega
  have eq : 4+i=jsnTop d (bayWidth d) (bayHeight d) 2 := by unfold i;omega
  have path := ole_tree bad H rfl no tp (le_refl 2) (by omega) 21 (by omega)
  have check := ole_table bad H
  rw [oleAll,List.all_eq_true] at check
  have hit := check i (List.mem_range.mpr il)
  rw [eq,path] at hit
  contradiction

theorem ole_exception (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (ht : t=19) (hw : e%4=3) (hl : bayHeight d%60%12=1) (deep : t+10≤m)
    (bot : jsnBottom q m (t+10)=2^11*261121) : False := by
  obtain ⟨low,_,div⟩ := nem_zero bad H deep bot
  have z := Nat.mod_eq_zero_of_dvd (dvd_trans (show 13∣143 by decide) div)
  have res : e%6=1 := by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    exact D.residue
  have off := H.offset
  have ux := H.ux
  have gr := H.grade
  have sc := H.scale
  have sp := H.main.split
  have lt := H.main.lt
  have cyc : 2^12 ≡ 1 [MOD 13] := by decide
  have xp := wei_reduce cyc (by omega : 7=(x+1)%12)
  have ep := wei_reduce cyc (by omega : 7=e%12)
  have rel := cms_shift H
  rw [low] at rel
  have fm : f ≡ 1 [MOD 13] := by
    unfold Nat.ModEq at xp ⊢
    omega
  have eq : d*1 ≡ 2^7+1 [MOD 13] := (fm.symm.mul_left d).trans (by rw [H.main.df];exact ep.add_right 1)
  have size := (nym_data bad H).1
  have no := saffron_avoid bad (by decide : Nat.Prime 13) (by decide) (by omega) 1
  have eight := H.eight
  unfold Nat.ModEq at eq
  rw [mul_one] at eq
  apply no
  omega

theorem ole_gap (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 18≤t) : 25≤t := by
  by_contra! small
  obtain ⟨i,_,deep,hit⟩ := ole_hit bad H tp (by omega)
  simp only [oleHit,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at hit
  rcases hit with ⟨rfl,head⟩|⟨⟨rfl,dv⟩,ok⟩
  · exact mlv_bound bad H (by omega) deep head
  rcases ok with lst|⟨⟨⟨eq,ht⟩,hw⟩,hl⟩
  · apply nem_no bad H (by omega) deep _ (ole_clear lst)
    change jsnBottom q m (t+10)=2048*(jsnBottom q m (t+10)/2048)
    omega
  apply ole_exception bad H ht hw hl deep
  omega

open FiveNoFive FiveSuccessorCatalog

theorem ole_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    4*bayHeight d+2*bayWidth d+44≤2*padicValNat 2 n := by
  have gap := nem_width D free bad upper
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  have nt := ole_gap fail H (by omega)
  omega

#print axioms ole_square
#print axioms ole_end
#print axioms ole_walk
#print axioms ole_close
#print axioms ole_pair
#print axioms ole_start
#print axioms ole_high
#print axioms ole_tree
#print axioms ole_table
#print axioms ole_hit
#print axioms ole_exception
#print axioms ole_gap
#print axioms ole_width

end FiveSeedForest
