import QuisqualisPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def qisOK (c : ℕ) : Bool :=
  pavOK c && (c+1)%11 != 0 && (c+1)%13 != 0 && (c+1)%19 != 0

theorem qis_ok (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (tp : 25≤t)
    (floor : t/2≤a) (cap : a≤t-1) (zero : pavC d a=0)
    (right : t+17≤2*a+2) (start : 2 ≤ i) (deep : i≤m) :
    qisOK (pavC d i)=true := by
  have off := H.offset
  have ph := pav_phase bad H zero (by omega) (by omega)
  have lg := H.large
  have base := (qis_prime (p:=19) bad H tp floor cap zero
    (by unfold jncPrimitive;decide +kernel) (by omega) (by omega) right).1
  simp only [qisOK,Bool.and_eq_true,bne_iff_ne]
  exact ⟨⟨⟨pav_ok bad H ph start deep,qis_high bad H ph deep (by simp)⟩,
    qis_high bad H ph deep (by simp)⟩,qis_avoid bad H (by decide) (by decide) (by omega) base deep⟩

theorem qis_block (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q) (deep : i+r≤m) :
    2^r*pavC d i≤pavC d (i+r) ∧ pavC d (i+r)<2^r*(pavC d i+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨lo,hi⟩ := ih (by omega)
    obtain ⟨b,bb,step⟩ := pav_child (k:=i+r) bad H deep
    simp only [List.mem_cons,List.not_mem_nil,or_false] at bb
    rw [←Nat.add_assoc,pow_succ',mul_assoc,mul_assoc]
    omega

def qisFits (M r c : ℕ) : Bool :=
  decide (((2^r*c+M-1)/M)*M<2^r*(c+1))

theorem qis_fits (mp : 0<M) (dv : M∣z)
    (block : 2^r*c≤z ∧ z<2^r*(c+1)) : qisFits M r c=true := by
  obtain ⟨v,rfl⟩ := dv
  have le : (2^r*c+M-1)/M<v+1 := by
    rw [Nat.div_lt_iff_lt_mul mp,add_mul,one_mul,mul_comm v M]
    omega
  rw [qisFits,decide_eq_true_eq]
  apply lt_of_le_of_lt (Nat.mul_le_mul_right M (Nat.le_of_lt_succ le))
  rw [mul_comm v M]
  exact block.2

def qisWalk (M : ℕ) : ℕ → ℕ → Bool
  | 0,c => qisOK c && (c != 0 && c%M == 0)
  | r+1,c => qisOK c && qisFits M (r+1) c &&
      [0,1].any fun b => qisWalk M r (2*c+b)

theorem qis_walk (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (mp : 0<M) (deep : t≤m) (ok : ∀ i, 2 ≤ i → i≤t → qisOK (pavC d i)=true)
    (pos : 0<pavC d t) (dvd : M∣pavC d t) (start : 2 ≤ i) (sum : i+r=t) :
    qisWalk M r (pavC d i)=true := by
  induction r generalizing i with
  | zero =>
    rw [Nat.add_zero] at sum
    subst i
    simp only [qisWalk,ok t start le_rfl,Bool.true_and,Bool.and_eq_true,bne_iff_ne,beq_iff_eq]
    exact ⟨by omega,Nat.mod_eq_zero_of_dvd dvd⟩
  | succ r ih =>
    have block := qis_block (i:=i) (r:=r+1) bad H (by omega)
    rw [sum] at block
    rw [qisWalk,Bool.and_eq_true,Bool.and_eq_true]
    refine ⟨⟨ok i start (by omega),qis_fits mp dvd block⟩,?_⟩
    obtain ⟨b,hb,eq⟩ := pav_child (k:=i) bad H (by omega)
    refine List.any_eq_true.mpr ⟨b,hb,?_⟩
    rw [←eq]
    exact ih (by omega) (by omega)

#print axioms qis_ok
#print axioms qis_block
#print axioms qis_fits
#print axioms qis_walk

end FiveSeedForest
