import MalvaLocal

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def mlvRep (t : ℕ) : ℕ := if t<69 then t else 69+(t-69)%60

theorem mlv_rep (tp : 15≤t) :
    15≤mlvRep t ∧ mlvRep t<129 ∧ mlvRep t%4=t%4 ∧
    2^(mlvRep t-3) ≡ 2^(t-3) [MOD 143] ∧
    ∀ i : ℕ, i≤66 → 2^(mlvRep t-3) ≡ 2^(t-3) [MOD 2^i] := by
  unfold mlvRep
  split
  · exact ⟨by omega,by omega,rfl,Nat.ModEq.refl _,fun _ _ => Nat.ModEq.refl _⟩
  have cyc : 2^60 ≡ 1 [MOD 143] := by decide +kernel
  refine ⟨by omega,by omega,by omega,?_,?_⟩
  · exact (wei_reduce cyc (rfl : (69+(t-69)%60-3)%60=_)).trans
      (wei_reduce cyc (by omega : (69+(t-69)%60-3)%60=(t-3)%60)).symm
  intro i le
  exact (pow_dvd_pow 2 (by omega : i≤69+(t-69)%60-3)).modEq_zero_nat.trans
    (pow_dvd_pow 2 (by omega : i≤t-3)).zero_modEq_nat

theorem mlv_transfer (tp : 15≤t) (le : i≤66) (lt : B<2^i)
    (ok : lavNode t E i A B=true) : lavNode (mlvRep t) E i A B=true := by
  obtain ⟨_,_,_,eq,all⟩ := mlv_rep tp
  have sub : 2^i+2^(mlvRep t-3)-B ≡ 2^i+2^(t-3)-B [MOD 2^i] := by
    apply Nat.ModEq.add_right_cancel' B
    rw [Nat.sub_add_cancel (lt.le.trans (Nat.le_add_right _ _)),
      Nat.sub_add_cancel (lt.le.trans (Nat.le_add_right _ _))]
    exact (all i le).add_left _
  have mul := sub.mul_left (A+1)
  have r := ((eq.mul_left 9).mul_left (2^i-1-A)).add_right (2^E+1)
  have eq11 := r.of_dvd (by decide : 11∣143)
  have eq13 := r.of_dvd (by decide : 13∣143)
  unfold Nat.ModEq at mul eq11 eq13
  simp only [lavNode,mul,eq11,eq13]
  exact ok

def mlvWalk (t E : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,i,A,B => !lavNode t E i A B || (A%2^65 == 17361641481138401520)
  | s+1,i,A,B => !lavNode t E i A B || [0,1].all fun b => [0,1].all fun c =>
      mlvWalk t E s (i+1) (A+2^i*b) (B+2^i*c)

theorem mlv_reach (H : MlvRun e d u g m t f x q a) (tp : 15≤t) (le : i+s=66)
    (ok : mlvWalk (mlvRep t) (e%60) s i ((d-1)%2^i) (((d-1)/2^u)%2^i)=true) :
    (d-1)%2^65=17361641481138401520 := by
  induction s generalizing i with
  | zero =>
    rw [mlvWalk,mlv_transfer tp (by omega) (Nat.mod_lt _ (by positivity)) (mlv_node H (by omega))] at ok
    simpa only [Bool.not_true,Bool.false_or,beq_iff_eq,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : 65 ≤ i))] using ok
  | succ s ih =>
    rw [mlvWalk,mlv_transfer tp (by omega) (Nat.mod_lt _ (by positivity)) (mlv_node H (by omega))] at ok
    simp only [Bool.not_true,Bool.false_or,List.all_eq_true] at ok
    obtain ⟨b,hb,eb⟩ := lav_child (d-1) i
    obtain ⟨c,hc,ec⟩ := lav_child ((d-1)/2^u) i
    apply ih (i:=i+1) (by omega)
    rw [eb,ec]
    exact ok b hb c hc

theorem mlv_cover : ∀ r : Fin 17, ∃ i : Fin 66,
    17∣2^i.val-1-17361641481138401520%2^i.val+r.val := by decide +kernel

theorem mlv_terminal (H : MlvRun e d u g m t f x q a)
    (last : (d-1)%2^65=17361641481138401520) : False := by
  obtain ⟨i,dv⟩ := mlv_cover ⟨d%17,by omega⟩
  have le : i.val≤65 := by have := i.isLt;omega
  change 17∣2^i.val-1-17361641481138401520%2^i.val+d%17 at dv
  rw [←last,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 le)] at dv
  have md := (Nat.mod_modEq d 17).symm.add_left (2^i.val-1-(d-1)%2^i.val)
  have hit := Nat.modEq_zero_iff_dvd.mp (md.trans dv.modEq_zero_nat)
  have big := H.main.main.big
  have mod := Nat.mod_add_div (d-1) (2^i.val)
  have lt := Nat.mod_lt (d-1) (by positivity : 0<(2:ℕ)^i.val)
  rw [show 2^i.val-1-(d-1)%2^i.val+d=2^i.val*((d-1)/2^i.val+1) by rw [Nat.mul_succ];omega] at hit
  have size := (nym_data H.bad H.main).1
  have pr : Nat.Prime 17 := by decide
  exact saffron_avoid H.bad pr (by decide) (by omega) i.val
    ((pr.dvd_mul.mp hit).resolve_left (lav_nopow pr (by decide) _))

def mlvAll (t : ℕ) : Bool :=
  (List.range 60).all fun E =>
    if E%6=1 ∧ (t%4=3 ∧ E%4=3 ∨ t%4=0 ∧ E%4=1) then mlvWalk t E 66 0 0 0 else true

#print axioms mlv_rep
#print axioms mlv_transfer
#print axioms mlv_reach
#print axioms mlv_cover
#print axioms mlv_terminal

end FiveSeedForest
