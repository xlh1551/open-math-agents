import AbutilonNorm

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M P W Z N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem abt_seq_tight {L : ℤ} (bound : W+L.natAbs≤J) (i : ℕ) :
    (sldSeq J W L i).natAbs≤2*J^i := by
  induction i using sld_induct with
  | zero =>
    rw [sldSeq,pow_zero,mul_one]
    exact le_rfl
  | one =>
    rw [sldSeq,pow_one,Int.natAbs_natCast]
    omega
  | step i ih ih' =>
    rw [sld_seq_step]
    apply (Int.natAbs_add_le _ _).trans
    simp only [Int.natAbs_mul,Int.natAbs_natCast]
    apply (Nat.add_le_add (Nat.mul_le_mul_left W ih')
      (Nat.mul_le_mul_left (J*L.natAbs) ih)).trans
    calc
      _ = (W+L.natAbs)*(2*J^(i+1)) := by rw [pow_succ];ring
      _ ≤ J*(2*J^(i+1)) := Nat.mul_le_mul_right _ bound
      _ = _ := by rw [pow_succ J (i+1)];ring

theorem abt_dominance {L : ℤ} (om : Odd m) (jp : 0 < J) (dp : 4≤D)
    (bound : W+L.natAbs≤J) :
    0<abtY m D J W L ∧ (0≤L → (abtY m D J W L).natAbs≤D^2*J^m) := by
  have seq : |sldSeq J W L m|≤2*(J:ℤ)^m := by
    rw [←Int.natCast_natAbs]
    exact_mod_cast abt_seq_tight bound m
  have tail : |(-L)^m|≤(J:ℤ)^m := by
    rw [←Int.natCast_natAbs,Int.natAbs_pow,Int.natAbs_neg]
    exact_mod_cast Nat.pow_le_pow_left (show L.natAbs≤J by omega) m
  have strict : (2*(D:ℤ)+1)*(J:ℤ)^m < (D:ℤ)^2*(J:ℤ)^m := by
    apply mul_lt_mul_of_pos_right _ (by positivity)
    have hd : (4:ℤ)≤D := by omega
    nlinarith
  have middle := mul_le_mul_of_nonneg_left (abs_le.mp seq).2 (show (0:ℤ)≤D by positivity)
  have pos : 0<abtY m D J W L := by
    unfold abtY
    linarith only [strict,middle,(abs_le.mp tail).1]
  refine ⟨pos,?_⟩
  intro lp
  have nn := sld_seq_nonneg (J:=(J:ℤ)) (W:=(W:ℤ)) (by positivity) (by positivity) lp m
  have cap : ((abtY m D J W L).natAbs:ℤ)≤(D:ℤ)^2*(J:ℤ)^m := by
    rw [Int.natCast_natAbs,abs_of_pos pos]
    unfold abtY
    rw [om.neg_pow]
    linarith only [mul_nonneg (show (0:ℤ)≤D by positivity) nn,pow_nonneg lp m]
  exact_mod_cast cap

#print axioms abt_seq_tight
#print axioms abt_dominance

end FiveSeedForest
