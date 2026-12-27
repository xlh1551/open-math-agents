import HalesiaPrior

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem hls_floor {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) :
    let e := padicValNat 2 n
    4*bayHeight d+75≤e ∧ 91≤Nat.log 2 e ∧ 2^91≤e := by
  intro e
  obtain ⟨large,_,_,_,_,cap,phase,_⟩ :=
    (gardenia_data D free).resolve_left (Nat.not_le.mpr bad)
  have distance := hls_distance D free bad upper
  have res : padicValNat 2 n%6=1 := D.residue
  unfold e
  have ht : 4*bayHeight d+75≤padicValNat 2 n := by omega
  have size : 91≤Nat.log 2 (padicValNat 2 n) := by omega
  exact ⟨ht,size,(Nat.pow_le_pow_right (by decide : 0<2) size).trans
    (Nat.pow_log_le_self 2 (by omega))⟩

theorem hls_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (upper : padicValNat 2 n<2*bayWidth d) (small : padicValNat 2 n<2^91) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  exact small.not_ge (hls_floor D free bad upper).2.2

theorem hls_bound {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (upper : padicValNat 2 n<2*bayWidth d) :
    4*bayHeight d+min (Nat.log 2 (padicValNat 2 n)) 90≤padicValNat 2 n+15 := by
  by_cases good : 4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15
  · omega
  have ht := (hls_floor D free (Nat.lt_of_not_ge good) upper).1
  omega

theorem hls_square {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) (pp : p.Prime) (fac : padicValNat 2 n=p^2) :
    let e := padicValNat 2 n
    let h := bayHeight d
    let s := Nat.log 2 e
    8*h+s+82≤2*e ∧ 105≤e+4-4*h ∧ 117≤s ∧ 2^117≤e := by
  intro e h s
  obtain ⟨_,_,lo,_,gain⟩ :=
    ((hlsPrior_nerine_failure D free pp fac).resolve_left (Nat.not_le.mpr bad)).2 upper
  obtain ⟨large,_,_,_,_,cap,_⟩ :=
    (gardenia_data D free).resolve_left (Nat.not_le.mpr bad)
  have op : Odd p := pp.odd_of_ne_two (by intro eq;rw [eq] at fac;omega)
  have ee : padicValNat 2 n%8=1 := by rw [fac];exact hlsPrior_nerine_eight op
  have oh : bayHeight d%2=1 := Nat.odd_iff.mp (camellia_leaf D free).2.2
  have distance := hls_distance D free bad upper
  unfold elmDistance at lo gain
  unfold s h e
  have ht : 8*bayHeight d+Nat.log 2 (padicValNat 2 n)+82≤2*padicValNat 2 n := by omega
  have gap : 105≤padicValNat 2 n+4-4*bayHeight d := by omega
  have size : 117≤Nat.log 2 (padicValNat 2 n) := by omega
  exact ⟨ht,gap,size,(Nat.pow_le_pow_right (by decide : 0<2) size).trans
    (Nat.pow_log_le_self 2 (by omega))⟩

theorem hls_square_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (upper : padicValNat 2 n<2*bayWidth d) (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (small : padicValNat 2 n<2^117) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  exact small.not_ge (hls_square D free bad upper pp fac).2.2.2

theorem hls_square_bound {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (upper : padicValNat 2 n<2*bayWidth d) (pp : p.Prime) (fac : padicValNat 2 n=p^2) :
    let e := padicValNat 2 n
    let s := Nat.log 2 e
    8*bayHeight d+min (2*s) (s+112)≤2*e+30 := by
  intro e s
  by_cases good : 4*bayHeight d+Nat.log 2 e≤e+15
  · unfold s
    omega
  have ht := (hls_square D free (Nat.lt_of_not_ge good) upper pp fac).1
  unfold s e
  omega

#print axioms hls_floor
#print axioms hls_height
#print axioms hls_bound
#print axioms hls_square
#print axioms hls_square_height
#print axioms hls_square_bound

end FiveSeedForest
