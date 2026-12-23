import IlexBound

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def jncPrimitive (p : ℕ) : Prop :=
  p.Prime ∧ p≠2 ∧ 2^(p-1) ≡ 1 [MOD p] ∧
    ∀ j : Fin (p-1), 2^j.val ≡ 1 [MOD p] → j.val=0

theorem jnc_cycle (test : jncPrimitive p) :
    ∀ x : Fin p, x.val=0 ∨ ∃ i : Fin (p-2+1), (x.val+2^i.val)%p=0 := by
  obtain ⟨pr,oddp,_,period⟩ := test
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

structure JncRun (e d W k n l : ℕ) : Prop where
  bad : PoppyBad e d
  prior : ∃ j : ℕ, (d-1)/2^j=W
  gap : 2^k∣W
  post : ∃ j : ℕ, (d-1)/2^j=2^l*(2^n*W+(2^n-1))

theorem jnc_period {W : ℕ} (H : JncRun e d W k n l) (test : jncPrimitive p)
    (size : 8*p≤e) (left : p-2≤k) (right : p-2≤l) : p-1∣n := by
  have cycle := jnc_cycle test
  obtain ⟨pr,oddp,exp,order⟩ := test
  obtain ⟨j,eq⟩ := H.prior
  have base := ursinia_gap H.bad pr oddp size cycle eq ((pow_dvd_pow 2 left).trans H.gap)
  obtain ⟨s,out⟩ := H.post
  have tail := ursinia_gap H.bad pr oddp size cycle out
    (dvd_mul_of_dvd_left (pow_dvd_pow 2 right) _)
  have pp := pr.two_le
  rcases pr.dvd_mul.mp tail with tw|div
  · exact (oddp ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow tw))).elim
  have part : p∣2^n-1 := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_right base (2^n))).mpr div
  have md : 1 ≡ 2^n [MOD p] := (Nat.modEq_iff_dvd' (by exact Nat.succ_le_of_lt (by positivity))).mpr part
  have red := wei_reduce exp (rfl : n%(p-1)=n%(p-1))
  exact Nat.dvd_of_mod_eq_zero (order ⟨n%(p-1),Nat.mod_lt _ (by omega)⟩ (md.trans red).symm)

theorem jnc_interval {W : ℕ} (H : JncRun e d W k n l) (np : 0<n)
    (size : 8*(g+2)≤e) (left : g≤k) (right : g≤l)
    (lo : n+1<p) (hi : p≤g+2) : ¬jncPrimitive p := by
  intro hit
  have dvd := jnc_period H hit (by omega) (by omega) (by omega)
  have le := Nat.le_of_dvd np dvd
  omega

theorem jnc_tile {W : ℕ} (H : JncRun e d W k n l)
    (lg : 65536≤e) (left : 60≤k) (right : 60≤l) (dv : 60∣n) : 1260∣n := by
  have p19 := jnc_period (p:=19) H (by unfold jncPrimitive;decide +kernel)
    (by omega) (by omega) (by omega)
  have p29 := jnc_period (p:=29) H (by unfold jncPrimitive;decide +kernel)
    (by omega) (by omega) (by omega)
  exact (by decide : 1260∣Nat.lcm (Nat.lcm 60 (19-1)) (29-1)).trans
    (Nat.lcm_dvd (Nat.lcm_dvd dv p19) p29)

#print axioms jnc_cycle
#print axioms jnc_period
#print axioms jnc_interval
#print axioms jnc_tile

end FiveSeedForest
