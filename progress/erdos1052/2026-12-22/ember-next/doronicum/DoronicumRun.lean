import CamassiaCentres

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dor_first (H : EndiveRecord e d j h u g m t f x q) (head : jsnTop d j h 24=2^24) :
    ∃ a, 24≤a ∧ a+1≤j-h ∧ 4∣a ∧ jsnTop d j h a=2^a ∧
      jsnTop d j h (a+1)=2^(a+1)+1 := by
  have sz := (lcd_size H).1
  have bd := H.band.low
  have strict : 2^(j-h)<2^j-d := by
    have ev := dvd_pow_self 2 (by omega : j-h≠0)
    have ep := dvd_pow_self 2 (by omega : j≠0)
    have od := H.main.odd
    have below := H.main.below
    omega
  have ex : ∃ k, 24≤k ∧ k≤j-h ∧ 2^k<jsnTop d j h k := by
    refine ⟨j-h,by omega,le_rfl,?_⟩
    simpa only [jsnTop,Nat.sub_self,pow_zero,Nat.div_one] using strict
  let a := Nat.find ex - 1
  obtain ⟨first,last,more⟩ := Nat.find_spec ex
  have start : 24<Nat.find ex := by
    by_contra! no
    rw [show Nat.find ex=24 by omega,head] at more
    exact (by decide : ¬(2:ℕ)^24<2^24) more
  have step : Nat.find ex=a+1 := by unfold a;omega
  rw [step] at last more
  have ap : 24≤a := by omega
  have pre : jsnTop d j h a≤2^a := by
    by_contra! no
    exact Nat.find_min ex (show a<Nat.find ex by omega) ⟨ap,by omega,no⟩
  have nxt : ∃ i∈[0,1],jsnTop d j h (a+1)=2*jsnTop d j h a+i := jsn_child last
  obtain ⟨i,ii,eq⟩ := nxt
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ii
  rw [pow_succ'] at more
  have pe : jsnTop d j h a=2^a := by omega
  have ne : jsnTop d j h (a+1)=2^(a+1)+1 := by rw [pow_succ'];omega
  have hi := jsn_high H.band (by have := H.main.hc;omega : j=j-h+h)
    H.odd last (rfl : jsnTop d j h (a+1)=(2^j-d)/2^(j-h-(a+1)))
  rw [ne] at hi
  exact ⟨a,ap,last,mnd_phase hi,pe,ne⟩

theorem dor_scale (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (ap : 16≤a) (room : a+1≤bayWidth d-bayHeight d)
    (before : jsnTop d (bayWidth d) (bayHeight d) a=2^a) :
    2*a≤m ∧ 2*a+t+11≤Nat.log 2 e := by
  have bound := (qja_floor (by omega : a≤bayWidth d-bayHeight d)
    (show (2^bayWidth d-d)/2^(bayWidth d-bayHeight d-a)=2^a from before)).2
  have gap := H.gap
  have sc := H.scale
  have mt := (lcd_size H).2
  have large : 128≤2^(m-2) := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 7≤m-2)
  have fp : 4≤2^a := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 2≤a)
  have qw := (lantana_bound H.band).1
  have up := H.band.above
  have hi : (q-2^(m-2)+2^(m-2))*(2^(bayWidth d-bayHeight d))^2 <
      2^(m-2)*(2^bayWidth d-d)^2+(2^(bayWidth d-bayHeight d))^2 := by
    rwa [Nat.sub_add_cancel qw.le]
  have size := qja_error fp large bound hi (qja_power bad H)
  rw [←pow_mul,show 8=(2:ℕ)^3 by decide,←pow_add] at size
  have dep : 2*a≤m := by
    have : a*2<3+(m-2) := by
      by_contra! no
      exact size.not_ge (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) no)
    omega
  have grade := H.grade
  have sp := H.main.split
  have lt := H.main.lt
  have ux := H.ux
  have dist : u=elmDistance e (2*bayWidth d) := by unfold elmDistance;omega
  have lim := (hb_data bad dist (show g=e+4-4*bayHeight d by omega)).2.1
  exact ⟨dep, by omega⟩

structure DorRun (e d u g m t f x q a : ℕ) : Prop where
  bad : PoppyBad e d
  main : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q
  floor : 3≤t
  small : t≤12
  low : (q-1)/2^u=2^(t-3)
  residue : (d-1)/2^u%15=0
  ap : 24≤a
  dv : 4∣a
  room : 2*a≤m
  size : m≤bayWidth d-bayHeight d
  before : jsnTop d (bayWidth d) (bayHeight d) a=2^a
  after : jsnTop d (bayWidth d) (bayHeight d) (a+1)=2^(a+1)+1

theorem dor_run (bad : PoppyBad e d) (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (row : t=11 ∧ e%4=3 ∨ t=12 ∧ e%4=1)
    (head : jsnTop d (bayWidth d) (bayHeight d) 24=2^24)
    (low : (q-1)/2^u=2^(t-3)) : ∃ a, DorRun e d u g m t f x q a := by
  obtain ⟨a,ap,room,dv,pre,post⟩ := dor_first H head
  have residue : (d-1)/2^u%15=0 := by
    rw [←cms_low H (rfl : e%4=e%4),low]
    rcases row with ⟨ht,hw⟩|⟨ht,hw⟩ <;> rw [ht,hw] <;> decide
  exact ⟨a,bad,H,by omega,by omega,low,residue,ap,dv,(dor_scale bad H (by omega) room pre).1,
    (nym_data bad H).2.1,pre,post⟩

theorem dor_rdo_top (H : DorRun e d u g m t f x q a) (ip : i<a) :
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


theorem dor_rdo_pair (H : DorRun e d u g m t f x q a) (ip : i<a) :
    jsnBottom q m (a+i+1)=2^(a+i-1)+rdoV q m a i ∧
    rdoU d a i≤rdoV q m a i ∧ rdoV q m a i≤rdoU d a i+1 := by
  have rm := H.room
  have sz := H.size
  have ap := H.ap
  have km : a+i+1≤m := by omega
  have kj : a+i+1≤bayWidth d-bayHeight d := by omega
  obtain ⟨top,ub⟩ := dor_rdo_top H ip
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

theorem dor_ste_cut (lo : i≤k) (hi : k<a) (H : DorRun e d u g m t f x q a) :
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
  rw [(dor_rdo_top H hi).1,(dor_rdo_top H (lo.trans_lt hi)).1,
    show 2^(a+k)=2^(k-i)*2^(a+i) by rw [←pow_add,show k-i+(a+i)=a+k by omega],
    add_comm _ (rdoU d a k),Nat.add_mul_div_left _ _ p] at top
  rw [(dor_rdo_pair H hi).1,(dor_rdo_pair H (lo.trans_lt hi)).1,
    show 2^(a+k-1)=2^(k-i)*2^(a+i-1) by rw [←pow_add,show k-i+(a+i-1)=a+k-1 by omega],
    add_comm _ (rdoV q m a k),Nat.add_mul_div_left _ _ p] at bot
  omega


theorem dor_ste_low (H : DorRun e d u g m t f x q a) (ip : i<a) :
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
  have bot := (dor_rdo_pair H ip).1
  unfold jsnBottom at bot
  rw [bot] at low
  unfold steBase
  rw [←mul_assoc,←pow_add,add_comm i (a+2-t)]
  omega


theorem dor_ste_digits (H : DorRun e d u g m t f x q a) (ip : i<a) :
    endiveDigit ((2^i-1-rdoU d a i)%15)=true ∧ endiveDigit (rdoV q m a i%15)=true := by
  have rm := H.room
  have sz := H.size
  have hc := H.main.main.hc
  have dv := H.dv
  obtain ⟨top,bound⟩ := dor_rdo_top H ip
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
  rw [dor_ste_low H ip] at low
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


theorem dor_ste_one (H : DorRun e d u g m t f x q a) :
    rdoV q m a 1=1 ∧ (d-1)/2^(m-(a+1))=steBase d u a t ∧ 11∣steBase d u a t := by
  have ap := H.ap
  have sm := H.small
  have ip : 1<a := by omega
  have after := H.after
  have top := (dor_rdo_top H ip).1
  have pair := (dor_rdo_pair H ip).2
  have digit := (dor_ste_digits H ip).2
  have one : rdoV q m a 1=1 := by
    simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at digit
    omega
  have cut := (dor_ste_cut (by decide : 0≤1) ip H).2
  rw [one] at cut
  have low := dor_ste_low H (by omega : 0<a)
  rw [add_zero,pow_zero,one_mul,←cut] at low
  have eq : (d-1)/2^(m-(a+1))=steBase d u a t := by simpa using low
  have dv : 2^9∣steBase d u a t :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 9≤a+2-t)) _
  exact ⟨one,eq,ursinia_eleven H.bad eq dv⟩


theorem dor_ste_avoid (H : DorRun e d u g m t f x q a) (ip : i<a) (pp : p.Prime)
    (oddp : p≠2) (small : p≤41) (dv : p∣steBase d u a t) : ¬p∣rdoV q m a i+1 := by
  have height := (nym_data H.bad H.main).1
  have no := saffron_avoid H.bad pp oddp (by omega : p<2^bayHeight d-1) (m-(a+i+1))
  rw [dor_ste_low H ip,add_assoc] at no
  exact fun hit => no (dvd_add (dvd_mul_of_dvd_right dv _) hit)

theorem dor_tri_nine (H : DorRun e d u g m t f x q a) : rdoU d a 9=511 := by
  have ap := H.ap
  obtain ⟨first,_,eleven⟩ := dor_ste_one H
  have four : rdoV q m a 4=15 := by
    have lower := (dor_ste_cut (by decide : 1≤4) (by omega) H).2
    have digit := (dor_ste_digits H (by omega : 4<a)).2
    simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at digit
    omega
  have eight : rdoV q m a 8=255 := by
    obtain ⟨_,u8,v8⟩ := dor_rdo_pair H (by omega : 8<a)
    have c := dor_ste_cut (by decide : 7≤8) (by omega) H
    have high := (dor_ste_digits H (by omega : 7<a)).1
    have prime := dor_ste_avoid H (by omega : 7<a) (by decide) (by decide) (by decide) eleven
    rw [←c.1] at high
    rw [←c.2] at prime
    exact tri_eight (((dor_ste_cut (by decide : 4≤8) (by omega) H).2).trans four)
      u8 v8 high (dor_ste_digits H (by omega : 8<a)).2 prime
  obtain ⟨_,u13,v13⟩ := dor_rdo_pair H (by omega : 13<a)
  have c := dor_ste_cut (by decide : 12≤13) (by omega) H
  have high := (dor_ste_digits H (by omega : 12<a)).1
  have prime := dor_ste_avoid H (by omega : 12<a) (by decide) (by decide) (by decide) eleven
  rw [←c.1] at high
  rw [←c.2] at prime
  rw [←(dor_ste_cut (by decide : 9≤13) (by omega) H).1]
  exact tri_thirteen (((dor_ste_cut (by decide : 8≤13) (by omega) H).2).trans eight)
    u13 v13 high (dor_ste_digits H (by omega : 13<a)).2 prime


theorem dor_tri_ones (H : DorRun e d u g m t f x q a) (deep : k<a) (hit : rdoU d a k=2^k-1) (le : i≤k) :
    rdoU d a i=2^i-1 := by
  rw [←(dor_ste_cut le deep H).1,hit]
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


theorem dor_tri_test (H : DorRun e d u g m t f x q a) (ip : i≤9) (hl : l=bayHeight d%60)
    (ba : b=a%60) : nymHigh l (b+i) (2^(b+i)+(2^i-1))=true := by
  have ap := H.ap
  have rm := H.room
  have high := nym_high H.bad H.main hl (by omega : a+i≤m)
  rw [(dor_rdo_top H (by omega : i<a)).1,
    dor_tri_ones H (by omega : 9<a) (dor_tri_nine H) ip] at high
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


theorem dor_tri_phase (H : DorRun e d u g m t f x q a) :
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
    exact dor_tri_test H (by omega : j+1≤9) (by unfold X;dsimp;omega) (by unfold Y;dsimp;omega)
  have out := tri_table X Y good
  dsimp only [X,Y] at out
  have ht := H.floor
  have lim := (dor_scale H.bad H.main (by omega) (by omega) H.before).2
  omega

theorem dor_urt_cut (H : DorRun e d u g m t f x q a) (le : i≤k) (hi : k<a) :
    urtX d a k/2^(k-i)=urtX d a i := by
  have km := (dor_rdo_top H hi).2
  have im := (dor_rdo_top H (le.trans_lt hi)).2
  have ep : 2^i*2^(k-i)=2^k := by rw [←pow_add,Nat.add_sub_of_le le]
  have pos : 0<2^(k-i) := by positivity
  obtain ⟨lo,up⟩ := nerine_floor (rdoU d a k) pos
  rw [(dor_ste_cut le hi H).1] at lo up
  have eq : urtX d a i*2^(k-i)+(rdoU d a i+1)*2^(k-i)=2^k := by
    rw [←add_mul,show urtX d a i+(rdoU d a i+1)=2^i by unfold urtX;omega,ep]
  rw [add_mul,one_mul] at eq up
  have h : urtX d a k+rdoU d a k+1=2^k := by unfold urtX;omega
  apply le_antisymm
  · apply Nat.le_of_lt_succ
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.succ_eq_add_one,add_mul,one_mul]
    omega
  exact (Nat.le_div_iff_mul_le pos).mpr (by omega)


theorem dor_urt_avoid (H : DorRun e d u g m t f x q a) (ip : i<a) (mem : p∈[7,11,13,31,41]) :
    ¬p∣urtX d a i+1 := by
  have rm := H.room
  obtain ⟨hl,dv,_⟩ := dor_tri_phase H
  have high := nym_high H.bad H.main hl.symm (by omega : a+i≤m)
  obtain ⟨eq,bound⟩ := dor_rdo_top H ip
  rw [eq,nymHigh,List.all_eq_true] at high
  specialize high p mem
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne] at high
  have cycle : 2^60 ≡ 1 [MOD p] := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> decide
  have md := (nym_reduce cycle (show 0=a%60 by omega)).mul_right (2^i)
  rw [pow_zero,one_mul,←pow_add] at md
  intro hit
  have z : urtX d a i+1 ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hit
  have s := z.add_left (rdoU d a i)
  rw [show rdoU d a i+(urtX d a i+1)=2^i by unfold urtX;omega,add_zero] at s
  rw [pow_add 2 1,pow_one,two_mul] at high
  exact high ((md.trans s).symm.add_left (2^(a+i)))


theorem dor_urt_bound (H : DorRun e d u g m t f x q a) (ip : i<a) :
    rdoV q m a i+urtX d a i+1≥2^i ∧ rdoV q m a i+urtX d a i≤2^i ∧
    rdoV q m a i<2^i := by
  have ub := (dor_rdo_top H ip).2
  have pair := (dor_rdo_pair H ip).2
  have ap := H.ap
  have z := (dor_ste_cut (by decide : 0≤1) (by omega) H).2
  rw [(dor_ste_one H).1] at z
  have k := (dor_ste_cut (Nat.zero_le i) ip H).2
  rw [Nat.sub_zero] at k
  have lo : rdoV q m a i<2^i :=
    (Nat.div_lt_iff_lt_mul (by positivity : 0<2^i)).mp (by omega : rdoV q m a i/2^i<1) |>.trans_le
      (by rw [one_mul])
  unfold urtX
  omega


theorem dor_urt_block (H : DorRun e d u g m t f x q a) (deep : b+9<a) (dv : 4∣b)
    (start : rdoV q m a b+1=2^b) :
    rdoV q m a (b+4)+1=2^(b+4) ∨ rdoV q m a (b+8)+256=2^(b+8) := by
  have cap : urtX d a (b+9)≤512 := by
    have low := (dor_ste_cut (by omega : b≤b+9) deep H).2
    have hi := (dor_urt_bound H deep).2.1
    rw [pow_add] at hi
    rw [show b+9-b=9 by omega] at low
    omega
  have get : ∀ i, i≤9 → endiveDigit (urtX d a (b+9)/2^(9-i)%15)=true := by
    intro i ie
    rw [show 9-i=b+9-(b+i) by omega,dor_urt_cut H (by omega) deep]
    exact (dor_ste_digits H (by omega : b+i<a)).1
  have prime := dor_urt_avoid H (by omega : b+5<a) (by decide : 31∈[7,11,13,31,41])
  rw [←dor_urt_cut H (by omega : b+5≤b+9) deep,show b+9-(b+5)=4 by omega] at prime
  have last := dor_urt_avoid H deep (by decide : 7∈[7,11,13,31,41])
  rcases urt_table cap (get 3 (by decide)) (get 4 (by decide)) (get 8 (by decide)) prime last with h|h
  · left
    have four := dor_urt_bound H (by omega : b+4<a)
    have cut := dor_urt_cut H (by omega : b+4≤b+9) deep
    rw [show b+9-(b+4)=5 by omega] at cut
    have phase := nerine_cycle (b+4)
    rw [show (b+4)%4=0 by omega] at phase
    have digit := (dor_ste_digits H (by omega : b+4<a)).2
    simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at digit
    omega
  right
  have last := dor_urt_bound H deep
  have cut := (dor_ste_cut (by omega : b+8≤b+9) deep H).2
  rw [show b+9-(b+8)=1 by omega] at cut
  rw [show 2^(b+9)=2^(b+8)*2 by rw [←pow_succ]] at last
  omega

theorem dor_vac_thirteen (H : DorRun e d u g m t f x q a) : 13∣steBase d u a t := by
  have dv := (dor_tri_phase H).2.1
  have ap := H.ap
  have sm := H.small
  have lg := H.main.large
  have gap : 2^11∣steBase d u a t :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 11≤a+2-t)) _
  exact ursinia_gap H.bad (by decide) (by decide) (by omega) (by decide +kernel)
    (dor_ste_one H).2.1 gap


theorem dor_vac_shift (H : DorRun e d u g m t f x q a) (deep : b+8<a)
    (zero : rdoV q m a (b+8)+256=2^(b+8)) (ie : i≤8) :
    rdoV q m a (b+i)=(2^b-1)*2^i := by
  have cut := (dor_ste_cut (by omega : b+i≤b+8) deep H).2
  rw [show b+8-(b+i)=8-i by omega] at cut
  have eq : rdoV q m a (b+8)=(2^b-1)*2^i*2^(8-i) := by
    rw [mul_assoc,←pow_add,Nat.add_sub_of_le ie,Nat.sub_mul,one_mul,←pow_add]
    omega
  rw [eq,Nat.mul_div_cancel _ (by positivity : 0<2^(8-i))] at cut
  exact cut.symm


theorem dor_vac_step (H : DorRun e d u g m t f x q a) (deep : b+9<a) (dv : 4∣b)
    (bp : 0<b) (bl : b<60) (start : rdoV q m a b+1=2^b) :
    rdoV q m a (b+4)+1=2^(b+4) := by
  rcases dor_urt_block H deep dv start with hit|zero
  · exact hit
  obtain ⟨i,pr⟩ := vac_table ⟨b,bl⟩ dv bp
  have ie : i.val≤8 := by have := i.isLt;omega
  have eq := dor_vac_shift H (by omega : b+8<a) zero ie
  change 11∣(2^b-1)*2^i.val+1 ∨ 13∣(2^b-1)*2^i.val+1 at pr
  rw [←eq] at pr
  have ip : b+i.val<a := by omega
  rcases pr with pr|pr
  · exact (dor_ste_avoid H ip (by decide) (by decide) (by decide) (dor_ste_one H).2.2 pr).elim
  exact (dor_ste_avoid H ip (by decide) (by decide) (by decide) (dor_vac_thirteen H) pr).elim


theorem dor_vac_extend (H : DorRun e d u g m t f x q a) (endp : 4*k+5<a) (bound : k≤15) :
    rdoV q m a (4*k)+1=2^(4*k) := by
  have ap := H.ap
  induction k with
  | zero =>
    have cut := (dor_ste_cut (by decide : 0≤1) (by omega) H).2
    rw [(dor_ste_one H).1] at cut
    norm_num at cut ⊢
    omega
  | succ k ih =>
    rw [Nat.mul_succ]
    by_cases pos : 0<k
    · exact dor_vac_step H (by omega) (dvd_mul_right _ _) (by omega) (by omega)
        (ih (by omega) (by omega))
    have z : k=0 := by omega
    subst k
    have lo := (dor_ste_cut (by decide : 1≤4) (by omega) H).2
    rw [(dor_ste_one H).1] at lo
    have digit := (dor_ste_digits H (by omega : 4<a)).2
    simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at digit
    norm_num
    omega


theorem dor_vac_ones (H : DorRun e d u g m t f x q a) : rdoU d a 27=2^27-1 := by
  have dv := (dor_tri_phase H).2.1
  have ap := H.ap
  have full := dor_vac_extend H (by omega : 4*7+5<a) (by decide)
  have pair := (dor_rdo_pair H (by omega : 28<a)).2
  have top := (dor_rdo_top H (by omega : 28<a)).2
  have cut := (dor_ste_cut (by decide : 27≤28) (by omega) H).1
  norm_num at full cut ⊢
  omega

theorem dor_wei_tests (H : DorRun e d u g m t f x q a) (pp : p.Prime) (oddp : p≠2) (sp : p≤127)
    (cycle : 2^N ≡ 1 [MOD p]) (lh : l=bayHeight d%N) (ba : b=a%N) :
    weiTests p l b=true := by
  have lg := H.main.large
  have rm := H.room
  have sz := H.size
  have ap := H.ap
  have dv := (dor_tri_phase H).2.1
  have hc := H.main.main.hc
  have small := ulmus_small H.bad (by omega : 8*p≤e)
  rw [weiTests,List.all_eq_true]
  intro j hj
  rw [List.mem_range] at hj
  let i := j+1
  have ip : i≤27 := by unfold i;omega
  have top := (dor_rdo_top H (by omega : i<a)).1
  rw [dor_tri_ones H (by omega : 27<a) (dor_vac_ones H) ip] at top
  have eq := H.main.band.sum
  generalize hx : 2^bayWidth d-d=D at eq
  rw [show bayWidth d=bayHeight d+(a+i)+(bayWidth d-bayHeight d-(a+i)) by omega,
    pow_add] at eq
  have fl := endive_floor H.main.band.pos eq (by positivity)
  unfold jsnTop at top
  rw [hx] at top
  rw [top] at fl
  simp only [Bool.not_eq_true',beq_eq_false_iff_ne]
  intro hit
  have md := (wei_reduce cycle ba).mul_right (2^i)
  rw [←pow_add,←pow_add] at md
  have rt := (wei_reduce cycle lh).mul md
  rw [←pow_add,←pow_add] at rt
  have aux := ((md.add_right (2^i-1)).trans
    (show 2^(b+i)+(2^i-1) ≡ 2^(l+(b+i)) [MOD p] from hit)).trans rt.symm
  have fl' : (d-1)/2^(bayWidth d-bayHeight d-(a+i))+1+(2^(a+i)+(2^i-1))=
      2^(bayHeight d+(a+i)) := by omega
  rw [←fl'] at aux
  exact saffron_avoid H.bad pp oddp small _ (Nat.add_modEq_right_iff.mp aux.symm)


theorem dor_wei_phase (H : DorRun e d u g m t f x q a) :
    bayHeight d%1260=1 ∧ 1260∣a ∧ 2531+t≤Nat.log 2 e := by
  obtain ⟨phase,dv,_⟩ := dor_tri_phase H
  have ap := H.ap
  have sz := H.size
  have rm := H.room
  let X : Fin 3 := ⟨bayHeight d%18/6,by omega⟩
  let Y : Fin 3 := ⟨a%18/6,by omega⟩
  have s := wei_small X Y (dor_wei_tests H (by decide) (by decide) (by decide)
    (by decide : 2^18 ≡ 1 [MOD 19]) (by dsimp [X];omega) (by dsimp [Y];omega))
  dsimp only [X,Y] at s
  let U : Fin 7 := ⟨bayHeight d%28/4,by omega⟩
  let V : Fin 7 := ⟨a%28/4,by omega⟩
  have l := wei_large U V (dor_wei_tests H (by decide) (by decide) (by decide)
    (by decide : 2^28 ≡ 1 [MOD 29]) (by dsimp [U];omega) (by dsimp [V];omega))
    (dor_wei_tests H (by decide) (by decide) (by decide)
    (by decide : 2^28 ≡ 1 [MOD 127]) (by dsimp [U];omega) (by dsimp [V];omega))
  dsimp only [U,V] at l
  have ht := H.floor
  have lim := (dor_scale H.bad H.main (by omega) (by omega) H.before).2
  have a18 : 18∣a := by omega
  have a28 : 28∣a := by omega
  have h18 : 18∣bayHeight d-1 := by omega
  have h28 : 28∣bayHeight d-1 := by omega
  have join : ∀ z : ℕ, 60∣z → 18∣z → 28∣z → 1260∣z := by
    intro z x y w
    exact (show Nat.lcm (Nat.lcm 60 18) 28=1260 by decide) ▸ Nat.lcm_dvd (Nat.lcm_dvd x y) w
  have aa := join a dv a18 a28
  have hh := join (bayHeight d-1) (by omega) h18 h28
  exact ⟨by omega,aa,by omega⟩

theorem dor_limit (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (row : t=11 ∧ e%4=3 ∨ t=12 ∧ e%4=1) :
    (bayHeight d%1260=1 ∧ 2^(2531+t)≤e) ∨
    (t=11 ∧ 56≤m ∧ jsnTop d (bayWidth d) (bayHeight d) 56=31*2^52 ∧ (q-1)/2^u=961) := by
  rcases cms_centres bad H row with ⟨_,head,low⟩|alt
  · obtain ⟨a,run⟩ := dor_run bad H row head low
    obtain ⟨phase,_,lim⟩ := dor_wei_phase run
    exact Or.inl ⟨phase,(Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) lim).trans
      (Nat.pow_log_le_self _ (by have := H.large;omega))⟩
  exact Or.inr alt

open FiveNoFive FiveSuccessorCatalog

theorem dor_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let e := padicValNat 2 n
    let r := 4*bayHeight d+2*bayWidth d
    (r+18=2*e → bayHeight d%1260=1 ∧ 2^2543≤e) ∧
    (e%4=1 → 2*e<r+24 → bayHeight d%1260=1 ∧ 2^2534≤e) := by
  intro e r
  have bh := bor_width D free bad upper
  dsimp only at bh
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad e d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  have odd : e%6=1 := D.residue
  have gap : r+18=2*e → bayHeight d%1260=1 ∧ 2^2543≤e := by
    intro eq
    have ht : t=12 := by omega
    have row : t=11 ∧ e%4=3 ∨ t=12 ∧ e%4=1 := by omega
    rcases dor_limit fail H row with res|alt
    · rw [ht] at res
      exact res
    omega
  refine ⟨gap,?_⟩
  intro w sm
  by_cases hi : r+18=2*e
  · exact ⟨(gap hi).1,(Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by decide : 2534≤2543)).trans (gap hi).2⟩
  exact bh.2.2 (by omega)

#print axioms dor_first
#print axioms dor_scale
#print axioms dor_run
#print axioms dor_rdo_top
#print axioms dor_rdo_pair
#print axioms dor_ste_cut
#print axioms dor_ste_low
#print axioms dor_ste_digits
#print axioms dor_ste_one
#print axioms dor_ste_avoid
#print axioms dor_tri_nine
#print axioms dor_tri_ones
#print axioms dor_tri_test
#print axioms dor_tri_phase
#print axioms dor_urt_cut
#print axioms dor_urt_avoid
#print axioms dor_urt_bound
#print axioms dor_urt_block
#print axioms dor_vac_thirteen
#print axioms dor_vac_shift
#print axioms dor_vac_step
#print axioms dor_vac_extend
#print axioms dor_vac_ones
#print axioms dor_wei_tests
#print axioms dor_wei_phase
#print axioms dor_limit
#print axioms dor_width

end FiveSeedForest
