import KolkwitziaDescent

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem kol_origin (H : DorRun e d u g m t f x q a) :
    kolLow d u a t q m 0=steBase d u a t ∧ kolHigh d a 0=kolLead d a := by
  have ap := H.ap
  have z := (dor_urt_bound H (by omega : 0<a)).2.2
  rw [pow_zero] at z
  unfold kolLow kolHigh urtX
  simp only [pow_zero,mul_one]
  omega

theorem kol_first (H : DorRun e d u g m t f x q a) (large : 1260<a) :
    KolStep (kolLow d u a t q m) (kolHigh d a) 0 := by
  rcases (kol_words H).blocks 0 (dvd_zero _) (by omega) with low|high
  · exact low
  have h := high.2
  rw [(kol_origin H).1,zero_add,kolLow] at h
  have cut := (dor_ste_cut (by decide : 1≤60) (by omega) H).2
  have z : rdoV q m a 60=0 := Nat.add_left_cancel (h.trans (Nat.add_zero _).symm)
  rw [(dor_ste_one H).1,z,Nat.zero_div] at cut
  exact (Nat.zero_ne_one cut).elim

theorem kol_initial (H : DorRun e d u g m t f x q a) (rp : 0<r) (deep : r<a)
    (ones : rdoU d a (r-1)=2^(r-1)-1) : KolInv (kolHigh d a 0) r := by
  rw [(kol_origin H).2]
  have hp : 1≤bayHeight d := (dor_wei_phase H).1 ▸ Nat.mod_le (bayHeight d) 1260
  have big : 2^1≤2^bayHeight d := Nat.pow_le_pow_right (by decide) hp
  have pos : 0<(2:ℕ)^a*(2^bayHeight d-1) := Nat.mul_pos (by positivity) (by omega)
  intro k le
  obtain ⟨ad,hd⟩ := ile_power (k:=k+1) H (by omega) ones (by rw [pow_succ',Nat.sub_add_cancel rp];exact le)
  rw [pow_succ'] at ad hd
  have ha := kol_cycle ad
  have hh := (kol_cycle hd).mul_left 2
  rw [←pow_succ',Nat.sub_add_cancel hp,mul_one] at hh
  have sub : 2^bayHeight d-1 ≡ 1 [MOD 2^(2^k)+1] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (by omega : 1≤2^bayHeight d)]
    exact hh
  apply Nat.modEq_zero_iff_dvd.mp
  apply Nat.ModEq.add_right_cancel' 1
  rw [kolLead,Nat.sub_add_cancel pos,zero_add]
  simpa only [one_mul] using ha.mul sub

theorem kol_prepare (H : DorRun e d u g m t f x q a) (rp : 0<r) (deep : r<a)
    (lo : KolSpan (kolLow d u a t q m) (kolHigh d a) 0 r) :
    65000000000*r≤a-1260 ∧ 2^(60000000000*r)∣kolLow d u a t q m 0 ∧
    KolInv (kolHigh d a 0) r := by
  have eq := lo.1
  rw [zero_add,(kol_origin H).1,kolLow,mul_comm (2^r)] at eq
  have pos : 0<(2:ℕ)^r := by positivity
  have val : rdoV q m a r=2^r-1 := Nat.add_left_cancel eq
  have ones := ile_high H rp deep (by rw [val,Nat.sub_add_cancel pos])
  have bound := ile_short H (by omega) ones
  rw [Nat.sub_add_cancel rp] at bound
  refine ⟨by omega,?_,kol_initial H rp deep ones⟩
  have sm := H.small
  rw [(kol_origin H).1,steBase]
  exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 60000000000*r≤a+2-t)) _

#print axioms kol_origin
#print axioms kol_first
#print axioms kol_initial
#print axioms kol_prepare

end FiveSeedForest
