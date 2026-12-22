import VervainPower

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem vervain_global (N : ℕ) (kp : 2≤k) :
    ∃ E : Finset ℕ, E⊆Icc 1 N ∧ Nat.log 2 N*E.card≤(1+8*k*2^(8*k))*N ∧
      ∀ {e m : ℕ} (F : NettleForest), m∈F.nodes → (∀p∈F.nodes,m≤p) →
        Odd e → F.value∣2^e+1 → VervainAdmissible F e e.minFac →
        e≤N → e∉E → e^(k-1)<(e+4-4*F.cost m)^k := by
  refine ⟨vervainSet N k,filter_subset _ _,vervain_count N kp,?_⟩
  intro e m F mm least odd dvd adm
  exact vervain_outside F mm least odd dvd adm kp

theorem vervain_zero (kp : 2≤k) (a : ℕ) :
    ∀ N≥2^((1+8*k*2^(8*k))*a), a*(vervainSet N k).card≤N := by
  intro N le
  let c := 1+8*k*2^(8*k)
  have pos := lt_of_lt_of_le (show 0<2^(c*a) by positivity) le
  have lg := (Nat.le_log_iff_pow_le (by decide : 1<2) pos.ne').mpr le
  apply Nat.le_of_mul_le_mul_left _ (show 0<c by unfold c;omega)
  rw [←mul_assoc]
  exact (Nat.mul_le_mul_right _ lg).trans (vervain_count N kp)

open FiveNoFive FiveSuccessorCatalog

theorem vervain_data {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (kp : 2≤k) (le : padicValNat 2 n≤N) (out : padicValNat 2 n∉vervainSet N k) :
    let e := padicValNat 2 n
    e^(k-1)<(e+4-4*bayHeight d)^k := by
  obtain ⟨F,m,_,val,_,mm,least,prime,_,ht,_⟩ := camellia_decode D free
  have res := D.residue
  have odd : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  dsimp only
  rw [ht]
  exact vervain_outside F mm least odd (by rw [val];exact free.2.1) (Or.inl prime) kp le out

theorem vervain_root (N : ℕ) :
    ∃ E : Finset ℕ, E⊆Icc 1 N ∧ Nat.log 2 N*E.card≤1048577*N ∧
      ∀ {n d : ℕ} {S : Finset ℕ}, Data n S → CamelliaFree n S d →
        let e := padicValNat 2 n
        e≤N → e∉E → e<(e+4-4*bayHeight d)^2 := by
  refine ⟨vervainSet N 2,filter_subset _ _,vervain_count N (k:=2) le_rfl,?_⟩
  intro n d S D free e le out
  simpa only [show 2-1=1 by decide,pow_one] using vervain_data D free (k:=2) le_rfl le out

#print axioms vervain_global
#print axioms vervain_zero
#print axioms vervain_data
#print axioms vervain_root

end FiveSeedForest
