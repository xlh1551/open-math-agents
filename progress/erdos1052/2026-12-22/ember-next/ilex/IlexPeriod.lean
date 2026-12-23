import IlexZeros

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def ileTest (p : ℕ) : Prop :=
  p.Prime ∧ p≠2 ∧ p≤509 ∧ 2^(p-1) ≡ 1 [MOD p] ∧
    ∀ j : Fin (p-1), 2^j.val ≡ 1 [MOD p] → j.val=0

theorem ile_cycle (test : ileTest p) :
    ∀ x : Fin p, x.val=0 ∨ ∃ i : Fin (p-2+1), (x.val+2^i.val)%p=0 := by
  obtain ⟨pr,oddp,_,_,period⟩ := test
  have pp := pr.pos
  have lo := pr.two_le
  have prime : ¬p∣2 := fun h => oddp ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
  have distinct : ∀ i j : ℕ, i<j → j<p-1 → 2^i ≡ 2^j [MOD p] → False := by
    intro i j lt hi eq
    have hh : 2^i*2^(j-i) ≡ 2^i*1 [MOD p] := by
      rw [←pow_add,Nat.add_sub_of_le lt.le,mul_one]
      exact eq.symm
    have diff := Nat.ModEq.cancel_left_of_coprime
      ((pr.coprime_iff_not_dvd.mpr prime).pow_right i) hh
    have zero : j-i=0 := period ⟨j-i,by omega⟩ diff
    omega
  let F : Fin p → Fin p := fun k =>
    if k.val=0 then ⟨0,pp⟩ else ⟨2^(k.val-1)%p,Nat.mod_lt _ pp⟩
  have mono : ∀ i j : Fin p, i.val<j.val → F i=F j → False := by
    intro i j lt eq
    have ie := i.isLt
    have je := j.isLt
    have nz : j.val≠0 := by omega
    have out := congrArg Fin.val eq
    dsimp only [F] at out
    rw [if_neg nz] at out
    by_cases z : i.val=0
    · rw [if_pos z] at out
      exact prime (pr.dvd_of_dvd_pow (Nat.dvd_of_mod_eq_zero out.symm : p∣2^(j.val-1)))
    rw [if_neg z] at out
    exact distinct (i.val-1) (j.val-1) (by omega) (by omega) out
  have inj : Function.Injective F := by
    intro i j eq
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (mono i j h eq).elim
    · exact Fin.ext h
    exact (mono j i h eq.symm).elim
  intro x
  by_cases z : x.val=0
  · exact Or.inl z
  have xe := x.isLt
  obtain ⟨i,hi⟩ := Finite.surjective_of_injective inj (⟨p-x.val,by omega⟩ : Fin p)
  have eq := congrArg Fin.val hi
  dsimp only [F] at eq
  have ip : i.val≠0 := by
    intro no
    rw [if_pos no] at eq
    exact (show 0≠p-x.val by omega) eq
  rw [if_neg ip] at eq
  have val : 2^(i.val-1)%p=p-x.val := eq
  refine Or.inr ⟨⟨i.val-1,by have := i.isLt;omega⟩,?_⟩
  dsimp only
  rw [Nat.add_mod,val,Nat.mod_eq_of_lt xe,Nat.add_sub_of_le xe.le,Nat.mod_self]

theorem ile_divisor (H : DorRun e d u g m t f x q a) (test : ileTest p)
    (deep : b+528<a) (zeros : rdoV q m a (b+527)=(2^b-1)*2^527) : p-1∣b := by
  have cycle := ile_cycle test
  obtain ⟨pr,oddp,small,exp,order⟩ := test
  have le := H.small
  have lg := H.main.large
  have size : 8*p≤e := by omega
  have gap : 2^(p-2)∣steBase d u a t :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : p-2≤a+2-t)) _
  have base := ursinia_gap H.bad pr oddp size cycle (dor_ste_one H).2.1 gap
  have eq := dor_ste_low H (by omega : b+527<a)
  rw [zeros,pow_add,show 2^b*2^527*steBase d u a t+(2^b-1)*2^527=
    2^527*(2^b*steBase d u a t+(2^b-1)) by ring] at eq
  have tail := ursinia_gap H.bad pr oddp size cycle eq
    (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : p-2≤527)) _)
  have pp := pr.two_le
  rcases pr.dvd_mul.mp tail with tw|div
  · exact (oddp ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow tw))).elim
  have part : p∣2^b-1 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right base (2^b))).mpr div
  have md : 1 ≡ 2^b [MOD p] := (Nat.modEq_iff_dvd' (by exact Nat.succ_le_of_lt (by positivity))).mpr part
  have red := wei_reduce exp (rfl : b%(p-1)=b%(p-1))
  exact Nat.dvd_of_mod_eq_zero (order ⟨b%(p-1),Nat.mod_lt _ (by omega)⟩ (md.trans red).symm)

#print axioms ile_cycle
#print axioms ile_divisor

end FiveSeedForest
