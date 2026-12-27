import IsatisPrime

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem ist_wide_bound {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d) :
    let e := padicValNat 2 n
    4*bayHeight d+min (e+Nat.log 2 e) (min (e+90) (2*bayWidth d+99))≤2*e+15 := by
  intro e
  rcases lt_or_ge (padicValNat 2 n) (2*bayWidth d) with high|low
  · have := hls_bound D free high
    unfold e
    omega
  by_cases good : 4*bayHeight d+Nat.log 2 e≤e+15
  · omega
  have := ist_lower ⟨n,S,D,free,rfl,Nat.lt_of_not_ge good⟩ low
  unfold e
  omega

theorem ist_wide_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (side : 2*bayWidth d≤padicValNat 2 n ∨ padicValNat 2 n<2^91)
    (near : padicValNat 2 n+Nat.log 2 (padicValNat 2 n)≤2*bayWidth d+99) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  by_cases low : 2*bayWidth d≤padicValNat 2 n
  · have := ist_lower ⟨n,S,D,free,rfl,bad⟩ low
    omega
  exact bad.not_ge (hls_height D free (by omega) (side.resolve_left low))

theorem ist_residue_gap {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (res : (padicValNat 2 n-2*bayWidth d)%3=2) :
    4*bayHeight d+2*bayWidth d+86≤2*padicValNat 2 n := by
  have low : 2*bayWidth d≤padicValNat 2 n := by omega
  have dist := ist_lower ⟨n,S,D,free,rfl,bad⟩ low
  obtain ⟨_,_,_,_,_,_,phase,_⟩ := (gardenia_data D free).resolve_left bad.not_ge
  omega

theorem ist_residue_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (res : (padicValNat 2 n-2*bayWidth d)%3=2)
    (near : padicValNat 2 n+Nat.log 2 (padicValNat 2 n)≤2*bayWidth d+101) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  have := ist_residue_gap D free bad res
  omega

theorem ist_near {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (small : padicValNat 2 n<2^91) (near : padicValNat 2 n≤2*bayWidth d+12) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  have res : padicValNat 2 n%6=1 := D.residue
  have cap := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    ((Nat.pow_log_le_self 2 (show padicValNat 2 n≠0 by omega)).trans_lt small)
  by_cases narrow : padicValNat 2 n≤2*bayWidth d+10
  · exact ist_wide_height D free (Or.inr small) (by omega)
  exact ist_residue_height D free (by omega) (by omega)

theorem ist_wide_edge {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (edge : padicValNat 2 n+1=4*bayHeight d ∨ padicValNat 2 n<524288)
    (near : padicValNat 2 n≤2*bayWidth d+84) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  have eq := edge.elim id ((iris_candidate D free).resolve_left bad.not_ge).2.2.2.2.2.1
  have := ist_distance D free bad
  have low : 2*bayWidth d≤padicValNat 2 n := by omega
  have := ist_lower ⟨n,S,D,free,rfl,bad⟩ low
  omega

theorem ist_wide_prime_failure {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n)) :
    2*bayWidth d+55≤padicValNat 2 n := by
  have far : 2*bayWidth d+Nat.log 2 (padicValNat 2 n)+3≤padicValNat 2 n := by
    by_contra! close
    exact bad.not_ge (istPrior_jade_range D free ep (Or.inl (by omega)))
  have low : 2*bayWidth d≤padicValNat 2 n := by omega
  have dist := ist_lower ⟨n,S,D,free,rfl,bad⟩ low
  have res : padicValNat 2 n%6=1 := D.residue
  by_contra! small
  have eq : padicValNat 2 n-2*bayWidth d=53 := by omega
  obtain ⟨_,_,_,_,_,_,phase,_⟩ := (gardenia_data D free).resolve_left bad.not_ge
  have grade : padicValNat 2 n=4*bayHeight d+33 := by omega
  have shift := jasmine_height D free bad
  have short : padicValNat 2 n-2*bayWidth d≤Nat.log 2 (padicValNat 2 n)+4 := by omega
  have table := ((istPrior_xenon_range D free ep short).resolve_left bad.not_ge).2
  omega

theorem ist_wide_prime {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (ep : (padicValNat 2 n).Prime) (near : padicValNat 2 n≤2*bayWidth d+54) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  have := ist_wide_prime_failure D free ep bad
  omega

#print axioms ist_wide_bound
#print axioms ist_wide_height
#print axioms ist_residue_gap
#print axioms ist_residue_height
#print axioms ist_near
#print axioms ist_wide_edge
#print axioms ist_wide_prime_failure
#print axioms ist_wide_prime

end FiveSeedForest
