import NandinaWitness
import NandinaLevel

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

attribute [local irreducible] mhnPrior_quillAll

theorem ndn_signed_factors (ep : e.Prime) (W : istPrior_XenonWitness e d j h u q k)
    (pos : 0<k) (le : u≤U) (big : 2^((U+4)/4)≤e) :
    e∈ndnFactors U (3+2^u-(2^((u+3)/2)+q)) ∪ ndnFactors U (3+2^u+2^((u+3)/2)-q) := by
  have hit : e∈ndnFactors U (e*k) := by
    apply ndn_mem_factors ep big (dvd_mul_right _ _) (Nat.mul_pos ep.pos pos)
    have cap := W.bound
    have ge := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) le
    have nz : 0<2^U := by positivity
    rw [pow_succ]
    omega
  rcases W.eq with ⟨_,eq⟩|⟨_,eq⟩
  · apply mem_union_left
    rw [show 3+2^u-(2^((u+3)/2)+q)=e*k by omega]
    exact hit
  apply mem_union_right
  rw [show 3+2^u+2^((u+3)/2)-q=e*k by omega]
  exact hit

theorem ndn_small_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (le : padicValNat 2 n-2*bayWidth d≤U) (big : 2^((U+4)/4)≤padicValNat 2 n) :
    ∃ i : ℕ, i<(U-7)/2 ∧ padicValNat 2 n∈ndnLevel U i := by
  obtain ⟨q,k,W,pos,small,eight,odd⟩ := ndn_witness D free ep bad
  have far := W.far
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  obtain ⟨i,eq⟩ : ∃ i : ℕ, padicValNat 2 n-2*bayWidth d=9+2*i :=
    ⟨(padicValNat 2 n-2*bayWidth d-9)/2,by omega⟩
  obtain ⟨word,parity,inv⟩ := ndn_word fail W eight (a:=1+2*i) (by omega) (by omega)
  have lt : q<2^(1+2*i) := small.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hit := ndn_signed_factors ep W pos le big
  rw [eq] at hit
  refine ⟨i,by omega,?_⟩
  unfold ndnLevel
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨word,parity⟩,mem_biUnion.mpr
    ⟨q,mem_filter.mpr ⟨mem_range.mpr lt,inv⟩,hit⟩⟩

theorem ndn_large_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (rpos : 1≤R) (wide : 2*R≤padicValNat 2 n-2*bayWidth d)
    (short : padicValNat 2 n-2*bayWidth d≤Nat.log 2 (padicValNat 2 n)+K) :
    padicValNat 2 n%2^R∈ndnLarge R K := by
  obtain ⟨q,k,W,pos,_,eight,_⟩ := ndn_witness D free ep bad
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  obtain ⟨word,parity,inv⟩ := ndn_word fail W eight rpos (by omega)
  have cap := istPrior_xenon_limit W ep.pos short
  have lt : k<2^(K+1) := by rw [pow_succ];omega
  have res : padicValNat 2 n%6=1 := D.residue
  have odd : Odd (padicValNat 2 n%2^R) := by
    have md : padicValNat 2 n%2^R%2=padicValNat 2 n%2 :=
      (Nat.mod_modEq _ _).of_dvd (pow_dvd_pow 2 rpos)
    exact Nat.odd_iff.mpr (by omega)
  unfold ndnLarge
  exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨word,parity⟩,mem_filter.mpr
    ⟨mem_range.mpr (Nat.mod_lt _ (by positivity)),odd,k,pos,lt,ndn_collapse W wide inv⟩⟩

#print axioms ndn_signed_factors
#print axioms ndn_small_failure
#print axioms ndn_large_failure

end FiveSeedForest
