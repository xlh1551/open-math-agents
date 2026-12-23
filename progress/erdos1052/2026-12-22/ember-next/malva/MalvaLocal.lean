import MalvaRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem mlv_left (H : MlvRun e d u g m t f x q a) (test : jncPrimitive p)
    (room : p≤a+4-t) (sz : 8*p≤e) : p∣(d-1)/2^u := by
  have cycle := jnc_cycle test
  obtain ⟨pr,oddp,_,_⟩ := test
  have gap : 2^(p-2)∣steBase d u a t :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : p-2≤a+2-t)) _
  have hit := ursinia_gap H.bad pr oddp sz cycle (mlv_ste_one H).2.1 gap
  rcases pr.dvd_mul.mp hit with two|div
  · exact (oddp ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow two))).elim
  exact div

theorem mlv_ex (H : MlvRun e d u g m t f x q a) :
    x+1=2*(bayHeight d-1)+3+(t-3) := by
  have ux := H.main.ux
  have off := H.main.offset
  have sc := H.main.scale
  have grade := H.main.grade
  have sp := H.main.main.split
  have lt := H.main.main.lt
  have tp := H.floor
  have hp := H.main.main.high
  omega

theorem mlv_factor (H : MlvRun e d u g m t f x q a) (div : p∣(d-1)/2^u)
    (phase : 2^(2*(bayHeight d-1)) ≡ 1 [MOD p]) :
    f ≡ 9*2^(t-3) [MOD p] := by
  have shift := cms_shift H.main
  rw [H.low,mlv_ex H,pow_add,pow_add] at shift
  have eq := ((phase.mul_right (2^3)).mul_right (2^(t-3))).add_right (2^(t-3))
  rw [←shift,show 1*2^3*2^(t-3)+2^(t-3)=9*2^(t-3) by ring] at eq
  have sub := div.zero_modEq_nat.add_right f
  rw [zero_add] at sub
  exact sub.trans eq

theorem mlv_missing : ∀ y : Fin 13, y.val=0 ∨ y.val=11 ∨
    ∃ i : Fin 11, (2^i.val*y.val+1)%13=0 := by decide +kernel

theorem mlv_last (H : MlvRun e d u g m t f x q a) (last : a=t+8) :
    13∣(d-1)/2^u := by
  have sh := (mlv_ste_one H).2.1
  rw [steBase,show a+2-t=10 by omega] at sh
  have big := (nym_data H.bad H.main).1
  have pr : Nat.Prime 13 := by decide
  have size : 13<2^bayHeight d-1 := by omega
  let Y := (d-1)/2^u
  rcases mlv_missing ⟨Y%13,by omega⟩ with yes|hit|⟨i,kill⟩
  · exact Nat.dvd_of_mod_eq_zero yes
  · change Y%13=11 at hit
    have ht := mlv_rows H
    obtain ⟨hp,ad,_⟩ := mlv_tri_phase H
    have odd : e%6=1 := by
      obtain ⟨n,S,D,_,rfl,_⟩ := H.bad
      exact D.residue
    have xp := mlv_ex H
    have cyc : 2^12 ≡ 1 [MOD 13] := by decide
    have ex := wei_reduce cyc (by omega : 4=(x+1)%12)
    have nt := wei_reduce cyc (by omega : 1=(t-3)%12)
    have ep := wei_reduce cyc (by omega : 1=e%12)
    have rel := cms_shift H.main
    rw [H.low] at rel
    change Y+f=_ at rel
    have f7 : f ≡ 7 [MOD 13] := by
      unfold Nat.ModEq at ex nt ⊢
      omega
    have eq : d*7 ≡ 3 [MOD 13] := (f7.symm.mul_left d).trans (by rw [H.main.main.df];exact ep.add_right 1)
    have no := saffron_avoid H.bad pr (by decide) size 3
    have ei := H.main.eight
    unfold Nat.ModEq at eq
    exfalso
    apply no
    omega
  have lower := saffron_tail H.bad pr (by decide) size (m-(a+1)) (10-i.val)
  have le : i.val≤10 := by have := i.isLt;omega
  rw [sh,show (2:ℕ)^10=2^(10-i.val)*2^i.val by rw [←pow_add,Nat.sub_add_cancel le],
    mul_assoc,Nat.mul_div_cancel_left _ (by positivity : 0<(2:ℕ)^(10-i.val))] at lower
  have eq := ((Nat.mod_modEq Y 13).mul_left (2^i.val)).add_right 1
  unfold Nat.ModEq at eq
  exact (lower (Nat.dvd_of_mod_eq_zero (eq.symm.trans kill))).elim

theorem mlv_thirteen (H : MlvRun e d u g m t f x q a) :
    13∣(d-1)/2^u := by
  have sm := H.small
  have lg := H.main.large
  by_cases last : a=t+8
  · exact mlv_last H last
  exact mlv_left H (by unfold jncPrimitive;decide +kernel) (by omega) (by omega)

theorem mlv_both (H : MlvRun e d u g m t f x q a) :
    143∣(d-1)/2^u ∧ d*(9*2^(t-3)) ≡ 2^e+1 [MOD 143] := by
  have ap := H.ap
  have sm := H.small
  have lg := H.main.large
  have hp := (mlv_tri_phase H).1
  have dv := (show Nat.Coprime 11 13 by decide).mul_dvd_of_dvd_of_dvd
    (mlv_left (p:=11) H (by unfold jncPrimitive;decide +kernel) (by omega) (by omega))
    (mlv_thirteen H)
  have phase := wei_reduce (by decide +kernel : 2^60 ≡ 1 [MOD 143])
    (by omega : 0=2*(bayHeight d-1)%60)
  rw [pow_zero] at phase
  have eq := (mlv_factor (p:=143) H dv phase).symm.mul_left d
  rw [H.main.main.df] at eq
  exact ⟨dv,eq⟩


theorem mlv_mod (H : MlvRun e d u g m t f x q a) (le : i≤66) :
    ((d-1)%2^i+1)*(2^i+2^(t-3)-((d-1)/2^u)%2^i) ≡ 1 [MOD 2^i] := by
  have big := H.main.main.big
  have lg := H.main.large
  have shift := cms_shift H.main
  rw [H.low] at shift
  have ht := (mlv_tri_phase H).1
  have xp := mlv_ex H
  have low := H.main.main.high
  have rm := H.room
  have bigH : 60<bayHeight d := by omega
  have dv := pow_dvd_pow 2 (by omega : i≤x+1)
  have pre := (Nat.mod_modEq (d-1) (2^i)).add_right 1
  rw [Nat.sub_add_cancel (by omega : 1≤d)] at pre
  have tiny := Nat.mod_lt ((d-1)/2^u) (by positivity : 0<(2:ℕ)^i)
  have sub : 2^i+2^(t-3)-((d-1)/2^u)%2^i ≡ f [MOD 2^i] := by
    apply Nat.ModEq.add_right_cancel' (((d-1)/2^u)%2^i)
    rw [Nat.sub_add_cancel (tiny.le.trans (Nat.le_add_right _ (2^(t-3)))),add_comm f]
    have z := (Nat.mod_modEq ((d-1)/2^u) (2^i)).add_right f
    rw [shift] at z
    exact (((dvd_refl (2^i)).modEq_zero_nat.trans dv.zero_modEq_nat).add_right _).trans z.symm
  have eq := pre.mul sub
  rw [H.main.main.df] at eq
  exact eq.trans (by simpa only [zero_add] using
    ((pow_dvd_pow 2 (by omega : i≤e)).modEq_zero_nat.add_right 1))


theorem mlv_avoid (H : MlvRun e d u g m t f x q a) (pr : p.Prime)
    (oddp : p≠2) (small : p≤13) (n9 : ¬p∣9) (dvd : p∣143) (i : ℕ) :
    (¬p∣2^i-((d-1)/2^u)%2^i) ∧
    ¬p∣(2^i-1-(d-1)%2^i)*(9*2^(t-3))+(2^(e%60)+1) := by
  obtain ⟨dv,phase⟩ := mlv_both H
  have ht := (mlv_tri_phase H).1
  have low := H.main.main.high
  have rm := H.room
  have bigH : 60<bayHeight d := by omega
  have pow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 4≤bayHeight d)
  have size : p<2^bayHeight d-1 := by omega
  have pos : 0<(2:ℕ)^i := by positivity
  constructor
  · intro div
    have total := dvd_add (dvd.trans dv) div
    have mod := Nat.mod_add_div ((d-1)/2^u) (2^i)
    have lt := Nat.mod_lt ((d-1)/2^u) pos
    rw [show (d-1)/2^u+(2^i-((d-1)/2^u)%2^i)=2^i*(((d-1)/2^u)/2^i+1) by
      rw [Nat.mul_succ];omega] at total
    exact saffron_tail H.bad pr oddp size u i ((pr.dvd_mul.mp total).resolve_left (lav_nopow pr oddp i))
  intro div
  have cyc := wei_reduce (by decide +kernel : 2^60 ≡ 1 [MOD 143]) (rfl : e%60=e%60)
  have eq := ((phase.trans (cyc.add_right 1)).of_dvd dvd).add_left
    ((2^i-1-(d-1)%2^i)*(9*2^(t-3)))
  have big := H.main.main.big
  have mod := Nat.mod_add_div (d-1) (2^i)
  have lt := Nat.mod_lt (d-1) pos
  have hit := Nat.modEq_zero_iff_dvd.mp (eq.trans div.modEq_zero_nat)
  rw [←add_mul,show 2^i-1-(d-1)%2^i+d=2^i*((d-1)/2^i+1) by rw [Nat.mul_succ];omega] at hit
  have no : ¬p∣9*2^(t-3) := fun h => (pr.dvd_mul.mp h).elim n9 (lav_nopow pr oddp _)
  have left := (pr.dvd_mul.mp hit).resolve_right no
  exact saffron_avoid H.bad pr oddp size i ((pr.dvd_mul.mp left).resolve_left (lav_nopow pr oddp i))


theorem mlv_node (H : MlvRun e d u g m t f x q a) (le : i≤66) :
    lavNode t (e%60) i ((d-1)%2^i) (((d-1)/2^u)%2^i)=true := by
  have legal := H.main.band.legal
  have digit := nerine_prefix legal (u+i)
  rw [pow_add,←Nat.div_div_eq_div_mul] at digit
  have dv := lav_digit (M:=2^i) (nerine_fifteen legal) (nerine_prefix legal i)
  have dy := lav_digit (M:=2^i) H.residue digit
  have base : 3 < i ∨ (d-1)%2^i=0 := by
    by_cases hi : 3 < i
    · exact Or.inl hi
    have eight := H.main.eight
    have div : 2^3∣d-1 := by omega
    exact Or.inr (Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (by omega : i≤3)).trans div))
  obtain ⟨y11,x11⟩ := mlv_avoid (p:=11) H (by decide) (by decide) (by decide)
    (by decide) (by decide) i
  obtain ⟨y13,x13⟩ := mlv_avoid (p:=13) H (by decide) (by decide) (by decide)
    (by decide) (by decide) i
  simp only [lavNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,
    bne_iff_ne,ne_eq]
  simp only [Nat.dvd_iff_mod_eq_zero] at y11 y13 x11 x13
  exact ⟨⟨⟨⟨⟨⟨⟨mlv_mod H le,base⟩,dv⟩,dy⟩,y11⟩,y13⟩,x11⟩,x13⟩

#print axioms mlv_left
#print axioms mlv_ex
#print axioms mlv_factor
#print axioms mlv_missing
#print axioms mlv_last
#print axioms mlv_thirteen
#print axioms mlv_both
#print axioms mlv_mod
#print axioms mlv_avoid
#print axioms mlv_node

end FiveSeedForest
