import LavateraTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure MlvRun (e d u g m t f x q a : ℕ) : Prop where
  bad : PoppyBad e d
  main : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q
  floor : 3≤t
  small : t+8≤a
  low : (q-1)/2^u=2^(t-3)
  residue : (d-1)/2^u%15=0
  ap : 24≤a
  dv : 4∣a
  room : 2*a≤m
  size : m≤bayWidth d-bayHeight d
  before : jsnTop d (bayWidth d) (bayHeight d) a=2^a
  after : jsnTop d (bayWidth d) (bayHeight d) (a+1)=2^(a+1)+1

theorem mlv_rdo_top (H : MlvRun e d u g m t f x q a) (ip : i<a) :
    jsnTop d (bayWidth d) (bayHeight d) (a+i)=2^(a+i)+rdoU d a i ∧ rdoU d a i<2^i := by
  have rm := H.room
  have sz := H.size
  have pre := H.before
  have eq : jsnTop d (bayWidth d) (bayHeight d) (a+i)/2^i=2^a := by
    unfold jsnTop at pre ⊢
    rw [Nat.div_div_eq_div_mul,←pow_add,
      show bayWidth d-bayHeight d-(a+i)+i=bayWidth d-bayHeight d-a by omega, pre]
  obtain ⟨lo,hi⟩ := nerine_floor (jsnTop d (bayWidth d) (bayHeight d) (a+i))
    (by positivity : 0<2^i)
  rw [eq] at lo hi
  rw [add_mul,one_mul] at hi
  unfold rdoU
  rw [pow_add]
  omega


theorem mlv_rdo_pair (H : MlvRun e d u g m t f x q a) (ip : i<a) :
    jsnBottom q m (a+i+1)=2^(a+i-1)+rdoV q m a i ∧
    rdoU d a i≤rdoV q m a i ∧ rdoV q m a i≤rdoU d a i+1 := by
  have rm := H.room
  have sz := H.size
  have ap := H.ap
  have km : a+i+1≤m := by omega
  have kj : a+i+1≤bayWidth d-bayHeight d := by omega
  obtain ⟨top,ub⟩ := mlv_rdo_top H ip
  obtain ⟨b,bm,step⟩ := jsn_child (y:=2^bayWidth d-d) kj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at bm
  change jsnTop d (bayWidth d) (bayHeight d) (a+i+1)=
    2*jsnTop d (bayWidth d) (bayHeight d) (a+i)+b at step
  rw [top,mul_add,←pow_succ'] at step
  obtain ⟨lo,hi⟩ := jsn_band H.main.band (by omega : 2≤a+i+1) kj km (by omega)
    (rfl : jsnTop d (bayWidth d) (bayHeight d) (a+i+1)=_)
    (rfl : jsnBottom q m (a+i+1)=_)
  let T := 2^(a+i-1)
  have two : 2^(a+i+1)=4*T := by
    unfold T
    rw [show 4=(2:ℕ)^2 by decide,←pow_add,show 2+(a+i-1)=a+i+1 by omega]
  have four : 2^(a+i+1+2)=16*T := by rw [pow_add,two];ring
  rw [four] at lo hi
  have sq : (rdoU d a i+1)^2≤4*T := by
    apply (Nat.pow_le_pow_left (show rdoU d a i+1≤2^i by omega) 2).trans
    rw [←two,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hit := rdo_round (p:=jsnTop d (bayWidth d) (bayHeight d) (a+i+1))
    (by omega) (by omega) sq lo hi
  unfold T at hit
  unfold rdoV
  omega

theorem mlv_ste_cut (lo : i≤k) (hi : k<a) (H : MlvRun e d u g m t f x q a) :
    rdoU d a k/2^(k-i)=rdoU d a i ∧ rdoV q m a k/2^(k-i)=rdoV q m a i := by
  have rm := H.room
  have sz := H.size
  have ap := H.ap
  have p : 0<2^(k-i) := by positivity
  have top : jsnTop d (bayWidth d) (bayHeight d) (a+k)/2^(k-i)=
      jsnTop d (bayWidth d) (bayHeight d) (a+i) := by
    unfold jsnTop
    rw [Nat.div_div_eq_div_mul,←pow_add,
      show bayWidth d-bayHeight d-(a+k)+(k-i)=bayWidth d-bayHeight d-(a+i) by omega]
  have bot : jsnBottom q m (a+k+1)/2^(k-i)=jsnBottom q m (a+i+1) := by
    unfold jsnBottom
    rw [Nat.div_div_eq_div_mul,←pow_add,show m-(a+k+1)+(k-i)=m-(a+i+1) by omega]
  rw [(mlv_rdo_top H hi).1,(mlv_rdo_top H (lo.trans_lt hi)).1,
    show 2^(a+k)=2^(k-i)*2^(a+i) by rw [←pow_add,show k-i+(a+i)=a+k by omega],
    add_comm _ (rdoU d a k),Nat.add_mul_div_left _ _ p] at top
  rw [(mlv_rdo_pair H hi).1,(mlv_rdo_pair H (lo.trans_lt hi)).1,
    show 2^(a+k-1)=2^(k-i)*2^(a+i-1) by rw [←pow_add,show k-i+(a+i-1)=a+k-1 by omega],
    add_comm _ (rdoV q m a k),Nat.add_mul_div_left _ _ p] at bot
  omega


theorem mlv_ste_low (H : MlvRun e d u g m t f x q a) (ip : i<a) :
    (d-1)/2^(m-(a+i+1))=2^i*steBase d u a t+rdoV q m a i := by
  have rm := H.room
  have ap := H.ap
  have ux := H.main.ux
  have off := H.main.offset
  have table := H.floor
  have sm := H.small
  have quot := H.low
  have base := nerine_shift H.main.main (show bayWidth d-x=u+0 by omega)
  rw [pow_zero,one_mul,one_mul,quot] at base
  have lift := congrArg (2^(a+2-t+i)*·) base
  rw [mul_add,mul_add,←pow_add 2 _ (t-3),show a+2-t+i+(t-3)=a+i-1 by omega] at lift
  have low := nerine_shift H.main.main (show bayWidth d-x=m-(a+i+1)+(a+2-t+i) by omega)
  have bot := (mlv_rdo_pair H ip).1
  unfold jsnBottom at bot
  rw [bot] at low
  unfold steBase
  rw [←mul_assoc,←pow_add,add_comm i (a+2-t)]
  omega


theorem mlv_ste_digits (H : MlvRun e d u g m t f x q a) (ip : i<a) :
    endiveDigit ((2^i-1-rdoU d a i)%15)=true ∧ endiveDigit (rdoV q m a i%15)=true := by
  have rm := H.room
  have sz := H.size
  have hc := H.main.main.hc
  have dv := H.dv
  obtain ⟨top,bound⟩ := mlv_rdo_top H ip
  have high := jsn_high H.main.band (by omega : bayWidth d=bayWidth d-bayHeight d+bayHeight d)
    H.main.odd (by omega : a+i≤bayWidth d-bayHeight d)
    (rfl : jsnTop d (bayWidth d) (bayHeight d) (a+i)=_)
  have cycle : 2^(a+i) ≡ 2^i [MOD 15] := by
    unfold Nat.ModEq
    rw [nerine_cycle (a+i),nerine_cycle i,show (a+i)%4=i%4 by omega]
  have eq : 2^i-1-rdoU d a i+(jsnTop d (bayWidth d) (bayHeight d) (a+i)+1) ≡
      2^(a+i+1) [MOD 15] := by
    rw [top,pow_succ]
    unfold Nat.ModEq at cycle ⊢
    omega
  rw [endive_diff eq] at high
  have low := endive_digit H.main.band.legal (m-(a+i+1))
  rw [mlv_ste_low H ip] at low
  have ym := H.residue
  have zm : steBase d u a t ≡ 0 [MOD 15] := by
    unfold steBase
    simpa only [mul_zero] using
      (show (d-1)/2^u ≡ 0 [MOD 15] from ym).mul_left (2^(a+2-t))
  have lm := (zm.mul_left (2^i)).add_right (rdoV q m a i)
  rw [mul_zero,zero_add] at lm
  unfold Nat.ModEq at lm
  rw [lm] at low
  exact ⟨high,low⟩


theorem mlv_ste_one (H : MlvRun e d u g m t f x q a) :
    rdoV q m a 1=1 ∧ (d-1)/2^(m-(a+1))=steBase d u a t ∧ 11∣steBase d u a t := by
  have ap := H.ap
  have sm := H.small
  have ip : 1<a := by omega
  have after := H.after
  have top := (mlv_rdo_top H ip).1
  have pair := (mlv_rdo_pair H ip).2
  have digit := (mlv_ste_digits H ip).2
  have one : rdoV q m a 1=1 := by
    simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at digit
    omega
  have cut := (mlv_ste_cut (by decide : 0≤1) ip H).2
  rw [one] at cut
  have low := mlv_ste_low H (by omega : 0<a)
  rw [add_zero,pow_zero,one_mul,←cut] at low
  have eq : (d-1)/2^(m-(a+1))=steBase d u a t := by simpa using low
  have dv : 2^9∣steBase d u a t :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 9≤a+2-t)) _
  exact ⟨one,eq,ursinia_eleven H.bad eq dv⟩


theorem mlv_ste_avoid (H : MlvRun e d u g m t f x q a) (ip : i<a) (pp : p.Prime)
    (oddp : p≠2) (small : p≤41) (dv : p∣steBase d u a t) : ¬p∣rdoV q m a i+1 := by
  have height := (nym_data H.bad H.main).1
  have no := saffron_avoid H.bad pp oddp (by omega : p<2^bayHeight d-1) (m-(a+i+1))
  rw [mlv_ste_low H ip,add_assoc] at no
  exact fun hit => no (dvd_add (dvd_mul_of_dvd_right dv _) hit)

theorem mlv_tri_nine (H : MlvRun e d u g m t f x q a) : rdoU d a 9=511 := by
  have ap := H.ap
  obtain ⟨first,_,eleven⟩ := mlv_ste_one H
  have four : rdoV q m a 4=15 := by
    have lower := (mlv_ste_cut (by decide : 1≤4) (by omega) H).2
    have digit := (mlv_ste_digits H (by omega : 4<a)).2
    simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at digit
    omega
  have eight : rdoV q m a 8=255 := by
    obtain ⟨_,u8,v8⟩ := mlv_rdo_pair H (by omega : 8<a)
    have c := mlv_ste_cut (by decide : 7≤8) (by omega) H
    have high := (mlv_ste_digits H (by omega : 7<a)).1
    have prime := mlv_ste_avoid H (by omega : 7<a) (by decide) (by decide) (by decide) eleven
    rw [←c.1] at high
    rw [←c.2] at prime
    exact tri_eight (((mlv_ste_cut (by decide : 4≤8) (by omega) H).2).trans four)
      u8 v8 high (mlv_ste_digits H (by omega : 8<a)).2 prime
  obtain ⟨_,u13,v13⟩ := mlv_rdo_pair H (by omega : 13<a)
  have c := mlv_ste_cut (by decide : 12≤13) (by omega) H
  have high := (mlv_ste_digits H (by omega : 12<a)).1
  have prime := mlv_ste_avoid H (by omega : 12<a) (by decide) (by decide) (by decide) eleven
  rw [←c.1] at high
  rw [←c.2] at prime
  rw [←(mlv_ste_cut (by decide : 9≤13) (by omega) H).1]
  exact tri_thirteen (((mlv_ste_cut (by decide : 8≤13) (by omega) H).2).trans eight)
    u13 v13 high (mlv_ste_digits H (by omega : 13<a)).2 prime


theorem mlv_tri_ones (H : MlvRun e d u g m t f x q a) (deep : k<a) (hit : rdoU d a k=2^k-1) (le : i≤k) :
    rdoU d a i=2^i-1 := by
  rw [←(mlv_ste_cut le deep H).1,hit]
  have eq : 2^i*2^(k-i)=2^k := by rw [←pow_add,Nat.add_sub_of_le le]
  have pos : 0<2^(k-i) := by positivity
  have pp : 0<2^i := by positivity
  apply le_antisymm
  swap
  · apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.sub_mul,one_mul,eq]
    omega
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul pos).mpr
  rw [Nat.succ_eq_add_one,Nat.sub_add_cancel pp,eq]
  have : 0<2^k := by positivity
  omega


theorem mlv_tri_test (H : MlvRun e d u g m t f x q a) (ip : i≤9) (hl : l=bayHeight d%60)
    (ba : b=a%60) : nymHigh l (b+i) (2^(b+i)+(2^i-1))=true := by
  have ap := H.ap
  have rm := H.room
  have high := nym_high H.bad H.main hl (by omega : a+i≤m)
  rw [(mlv_rdo_top H (by omega : i<a)).1,
    mlv_tri_ones H (by omega : 9<a) (mlv_tri_nine H) ip] at high
  rw [nymHigh,List.all_eq_true] at high ⊢
  intro r rr
  specialize high r rr
  have cycle : 2^60 ≡ 1 [MOD r] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at rr
    rcases rr with rfl|rfl|rfl|rfl|rfl <;> decide
  have md := (nym_reduce cycle ba).mul_right (2^i)
  rw [←pow_add,←pow_add] at md
  have left := md.add_right (2^i-1)
  have right := md.mul_left (2^l)
  rw [←pow_add,←pow_add] at right
  unfold Nat.ModEq at left right
  rwa [left,right] at high


theorem mlv_tri_phase (H : MlvRun e d u g m t f x q a) :
    bayHeight d%60=1 ∧ 60∣a ∧ 134≤Nat.log 2 e := by
  have phase := (nym_data H.bad H.main).2.2
  have dv := H.dv
  have ap := H.ap
  have sz := H.size
  have rm := H.room
  let X : Fin 15 := ⟨bayHeight d%60/4,by omega⟩
  let Y : Fin 15 := ⟨a%60/4,by omega⟩
  have good : triGood (4*X.val+1) (4*Y.val)=true := by
    rw [triGood,List.all_eq_true]
    intro j hj
    rw [List.mem_range] at hj
    exact mlv_tri_test H (by omega : j+1≤9) (by unfold X;dsimp;omega) (by unfold Y;dsimp;omega)
  have out := tri_table X Y good
  dsimp only [X,Y] at out
  have ht := H.floor
  have lim := (dor_scale H.bad H.main (by omega) (by omega) H.before).2
  omega

theorem mlv_cut (head : jsnTop d j h k=2^k) (fit : k≤j-h) (le : i≤k) :
    jsnTop d j h i=2^i := by
  have eq := congrArg (· / 2^(k-i)) head
  unfold jsnTop at *
  rw [Nat.div_div_eq_div_mul,←pow_add,show j-h-k+(k-i)=j-h-i by omega,
    show (2:ℕ)^k=2^i*2^(k-i) by rw [←pow_add];congr 1;omega,
    Nat.mul_div_cancel _ (by positivity : 0<(2:ℕ)^(k-i))] at eq
  exact eq

theorem mlv_band (st : 2≤k) (lo : (2^k)^2<2^(k+2)*(n+1))
    (hi : 2^(k+2)*n<(2^k+1)^2) : n=2^(k-2) := by
  have prod : 2^(k+2)*2^(k-2)=((2:ℕ)^k)^2 := by
    rw [←pow_add,←pow_mul,show k+2+(k-2)=k*2 by omega]
  have le : 2^(k-2)≤n := by
    rw [←prod] at lo
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left lo)
  have up : n<2^(k-2)+1 := by
    apply Nat.lt_of_mul_lt_mul_left
    apply hi.trans_le
    rw [Nat.mul_succ,prod,add_sq,mul_one,one_pow,pow_add 2 k 2]
    have : 0<(2:ℕ)^k := by positivity
    omega
  omega

theorem mlv_bottom (H : EndiveRecord e d j h u g m t f x q) (tp : 15≤t)
    (deep : t+6≤m) (fit : t+6≤j-h) (head : jsnTop d j h (t+6)=2^(t+6)) :
    (q-1)/2^u=2^(t-3) ∧ (d-1)/2^(u-7)=2^7*((d-1)/2^u) := by
  have off := H.offset
  have ux := H.ux
  obtain ⟨lo,hi⟩ := jsn_band H.band (by omega : 2≤t+6) fit deep (by omega) head.symm
    (rfl : (q-1)/2^(m-(t+6))=_)
  have bot := mlv_band (by omega : 2≤t+6) lo hi
  rw [show m-(t+6)=u-7 by omega,show t+6-2=7+(t-3) by omega,pow_add] at bot
  have base := congrArg (· / 2^7) bot
  rw [Nat.div_div_eq_div_mul,←pow_add,show u-7+7=u by omega,
    Nat.mul_div_cancel_left _ (by decide : 0<(2:ℕ)^7)] at base
  have shifted := nerine_shift H.main (show j-x=u-7+7 by omega)
  rw [bot] at shifted
  have origin := cms_shift H
  rw [base] at origin
  have eq := congrArg ((2:ℕ)^7*·) origin
  rw [mul_add,mul_add] at eq
  exact ⟨base,by omega⟩

theorem mlv_step (H : EndiveRecord e d j h u g m t f x q)
    (head : jsnTop d j h a=2^a) (room : a+1≤j-h) (skip : ¬4∣a) :
    jsnTop d j h (a+1)=2^(a+1) := by
  have nxt : ∃ i∈[0,1], jsnTop d j h (a+1)=2*jsnTop d j h a+i := jsn_child room
  obtain ⟨i,hi,eq⟩ := nxt
  rw [head,←pow_succ'] at eq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl
  · exact eq
  have hit := jsn_high H.band (by have := H.main.hc;omega : j=j-h+h)
    H.odd room (rfl : jsnTop d j h (a+1)=(2^j-d)/2^(j-h-(a+1)))
  rw [eq] at hit
  exact (skip (mnd_phase hit)).elim

theorem mlv_extend (H : EndiveRecord e d j h u g m t f x q)
    (head : jsnTop d j h a=2^a) (room : k≤j-h) (le : a≤k)
    (skip : ∀ b, a≤b → b<k → ¬4∣b) : jsnTop d j h k=2^k := by
  induction k with
  | zero =>
    have : a=0 := by omega
    rwa [this] at head
  | succ k ih =>
    by_cases last : a=k+1
    · rwa [last] at head
    have prev := ih (by omega) (by omega) (fun b lb ub => skip b lb (by omega))
    exact mlv_step H prev room (skip k (by omega) (by omega))

theorem mlv_scale (fit : k≤j-h) (base : 2^(j-h)≤2^j-d)
    (miss : jsnTop d j h k≠2^k) : (2^k+1)*2^(j-h)≤2^k*(2^j-d) := by
  have mult : 2^k*2^(j-h-k)=2^(j-h) := by
    rw [←pow_add,Nat.add_sub_of_le fit]
  have pos : 0<(2:ℕ)^(j-h-k) := by positivity
  have lb : 2^k≤jsnTop d j h k := (Nat.le_div_iff_mul_le pos).mpr (mult.trans_le base)
  have next := (Nat.le_div_iff_mul_le pos).mp
    (show 2^k+1≤(2^j-d)/2^(j-h-k) from Nat.lt_of_le_of_ne lb (Ne.symm miss))
  have final := Nat.mul_le_mul_left (2^k) next
  rwa [←mul_assoc,mul_comm (2^k) (2^k+1),mul_assoc,mult] at final

theorem mlv_cases (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 3≤t) (low : (q-1)/2^u=2^(t-3)) (residue : (d-1)/2^u%15=0) :
    t%4=3 ∧ e%4=3 ∨ t%4=0 ∧ e%4=1 := by
  have res : e%6=1 := by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    exact D.residue
  have diff := cms_low H (rfl : e%4=e%4)
  rw [low,residue,endiveDiff,Nat.add_mod (2^t),nerine_cycle t,nerine_cycle (t-3)] at diff
  have rows : e%4=3 ∨ e%4=1 := by omega
  have rem : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
  rcases rows with we|we <;> rcases rem with ht|ht|ht|ht <;>
    rw [ht, we, show (t-3)%4=(t%4+1)%4 by omega,ht] at diff <;> norm_num at diff <;> omega

theorem mlv_residue (bad : PoppyBad e d) (lg : 65536≤e)
    (eq : (d-1)/2^(u-7)=2^7*((d-1)/2^u)) : (d-1)/2^u%15=0 := by
  have gap := dvd_mul_right (2^7) ((d-1)/2^u)
  have three := ursinia_gap (p:=3) (k:=7) bad (by decide) (by decide)
    (by omega) (by decide +kernel) eq gap
  have five := ursinia_gap (p:=5) (k:=7) bad (by decide) (by decide)
    (by omega) (by decide +kernel) eq gap
  exact Nat.mod_eq_zero_of_dvd ((show Nat.Coprime 3 5 by decide).mul_dvd_of_dvd_of_dvd
    ((show Nat.Coprime 3 (2^7) by decide).dvd_of_dvd_mul_left three)
    ((show Nat.Coprime 5 (2^7) by decide).dvd_of_dvd_mul_left five))

theorem mlv_start (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 15≤t) (deep : t+6≤m)
    (head : jsnTop d (bayWidth d) (bayHeight d) (t+6)=2^(t+6)) :
    ∃ a : ℕ, MlvRun e d u g m t f x q a := by
  have size := (nym_data bad H).2.1
  have fit := deep.trans size
  obtain ⟨low,eq⟩ := mlv_bottom H tp deep fit head
  have sc := H.scale
  have gap := H.gap
  have off := H.offset
  have room24 : 24≤bayWidth d-bayHeight d := by
    have gr := H.grade
    have sp := H.main.split
    have lt := H.main.lt
    have ux := H.ux
    have eqs : 2*m+4*bayHeight d=e+elmDistance e (2*bayWidth d)+4 := by
      unfold elmDistance
      omega
    have width := (waterlily_room bad eqs).2.2.1
    omega
  have start : jsnTop d (bayWidth d) (bayHeight d) 24=2^24 := by
    by_cases h : 24≤t+6
    · exact mlv_cut head fit h
    exact mlv_extend H head room24 (by omega) (by intros;omega)
  obtain ⟨a,ap,room,dv,pre,post⟩ := dor_first H start
  have small : t+6≤a := by
    by_contra! no
    have hi := mlv_cut head fit (by omega : a+1≤t+6)
    rw [hi] at post
    omega
  have residue := mlv_residue bad H.large eq
  have rows := mlv_cases bad H (by omega) low residue
  exact ⟨a,bad,H,by omega,by omega,low,residue,
    ap,dv,(dor_scale bad H (by omega) room pre).1,size,pre,post⟩



theorem mlv_rows (H : MlvRun e d u g m t f x q a) :
    t%4=3 ∧ e%4=3 ∨ t%4=0 ∧ e%4=1 := mlv_cases H.bad H.main H.floor H.low H.residue

#print axioms mlv_rdo_top
#print axioms mlv_rdo_pair
#print axioms mlv_ste_cut
#print axioms mlv_ste_low
#print axioms mlv_ste_digits
#print axioms mlv_ste_one
#print axioms mlv_ste_avoid
#print axioms mlv_tri_nine
#print axioms mlv_tri_ones
#print axioms mlv_tri_test
#print axioms mlv_tri_phase
#print axioms mlv_cut
#print axioms mlv_band
#print axioms mlv_bottom
#print axioms mlv_step
#print axioms mlv_extend
#print axioms mlv_scale
#print axioms mlv_cases
#print axioms mlv_residue
#print axioms mlv_start
#print axioms mlv_rows

end FiveSeedForest
