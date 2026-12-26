import ArbutusPrimes

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

structure BtlRun (e d u g m t f x q a : ℕ) : Prop where
  bad : PoppyBad e d
  main : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q
  tp : 68≤t
  head : jsnTop d (bayWidth d) (bayHeight d) (t-1)=2^(t-1)
  late : spnLate t e
  low : (q-1)/2^u=2^(t-3)
  residue : ((d-1)/2^u)%15=0
  primes : 2717∣d-1
  lb : t≤a
  ub : a≤t+5
  dv : 4∣a
  room : 2*a≤m
  size : m≤bayWidth d-bayHeight d
  before : jsnTop d (bayWidth d) (bayHeight d) a=2^a
  after : jsnTop d (bayWidth d) (bayHeight d) (a+1)=2^(a+1)+1

theorem btl_run (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 68≤t)
    (head : jsnTop d (bayWidth d) (bayHeight d) (t-1)=2^(t-1)) :
    ∃ a, BtlRun e d u g m t f x q a := by
  have size := (nym_data bad H).2.1
  have off := H.offset
  have ou := H.ou
  have fit : t-1≤bayWidth d-bayHeight d := by omega
  obtain ⟨a,ap,room,dv,pre,post⟩ := dor_first H (mlv_cut head fit (by omega))
  have late := spn_late bad H (by omega) head
  have lb : t≤a := by
    have step : t-1≤a := by
      by_contra! no
      have hit := mlv_cut head fit (by omega : a+1≤t-1)
      omega
    unfold spnLate at late
    omega
  have deep := (dor_scale bad H (by omega) room pre).1
  have ub : a≤t+5 := by
    by_contra! no
    exact mlv_bound bad H (by omega) (by omega) (mlv_cut pre (by omega) (by omega))
  obtain ⟨low,res⟩ := arb_low bad H (by omega) head
  exact ⟨a,bad,H,tp,head,late,low,res,(arb_primes bad H tp head).2,lb,ub,dv,deep,size,pre,post⟩

theorem btl_top (R : BtlRun e d u g m t f x q a) (ip : i≤32) :
    jsnTop d (bayWidth d) (bayHeight d) (a+i)=2^(a+i)+rdoU d a i ∧ rdoU d a i<2^i := by
  have tp := R.tp
  have lb := R.lb
  have rm := R.room
  have sz := R.size
  obtain ⟨r,eq,lt⟩ := spn_above
    (show (2^bayWidth d-d)/2^(bayWidth d-bayHeight d-a)=2^a from R.before)
    (by omega : a≤a+i) (by omega)
  change jsnTop d (bayWidth d) (bayHeight d) (a+i)=2^(a+i)+r at eq
  rw [show a+i-a=i by omega] at lt
  unfold rdoU
  omega

theorem btl_cut (R : BtlRun e d u g m t f x q a) (le : i≤k) (hi : k≤32) :
    rdoU d a k/2^(k-i)=rdoU d a i := by
  have tp := R.tp
  have lb := R.lb
  have rm := R.room
  have sz := R.size
  have p : 0<2^(k-i) := by positivity
  have top : jsnTop d (bayWidth d) (bayHeight d) (a+k)/2^(k-i)=
      jsnTop d (bayWidth d) (bayHeight d) (a+i) := by
    unfold jsnTop
    rw [Nat.div_div_eq_div_mul,←pow_add,
      show bayWidth d-bayHeight d-(a+k)+(k-i)=bayWidth d-bayHeight d-(a+i) by omega]
  rw [(btl_top R hi).1,(btl_top R (le.trans hi)).1,
    show 2^(a+k)=2^(k-i)*2^(a+i) by rw [←pow_add,show k-i+(a+i)=a+k by omega],
    add_comm _ (rdoU d a k),Nat.add_mul_div_left _ _ p] at top
  omega

theorem btl_ones (R : BtlRun e d u g m t f x q a) (hi : k≤32)
    (hit : rdoU d a k=2^k-1) (le : i≤k) : rdoU d a i=2^i-1 := by
  rw [←btl_cut R le hi,hit]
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

#print axioms btl_run
#print axioms btl_top
#print axioms btl_cut
#print axioms btl_ones

end FiveSeedForest
