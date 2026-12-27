import HalesiaEndpoint

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem hls_phase105 {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (H : EndiveRecord (padicValNat 2 n) d (bayWidth d) (bayHeight d) u g m t f x q)
    (eqg : g=105) :
    bayHeight d%60=17 ∧ padicValNat 2 n%4=1 ∧
      (t=40 ∨ t=39) := by
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have phase := (nym_data fail H).2.2
  have grade := H.grade
  have large := H.large
  have res : padicValNat 2 n%6=1 := D.residue
  have hprime := (camellia_leaf D free).2.1
  have h5 : ¬5∣bayHeight d := by
    intro dv
    rcases (Nat.dvd_prime hprime).mp dv with a|a <;> omega
  have p5 : ¬5∣p := by
    intro dv
    rcases (Nat.dvd_prime pp).mp dv with a|a
    · omega
    rw [←a] at fac
    omega
  have e5 : padicValNat 2 n%5=1 ∨ padicValNat 2 n%5=4 := by
    have alts : p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
    rw [fac,Nat.pow_mod]
    rcases alts with a|a|a|a <;> rw [a] <;> decide
  have op : Odd p := pp.odd_of_ne_two (by intro eq;rw [eq] at fac;omega)
  have ee : padicValNat 2 n%8=1 := by rw [fac];exact hlsPrior_nerine_eight op
  refine ⟨by omega,by omega,?_⟩
  obtain ⟨_,_,lo,_⟩ :=
    ((hlsPrior_nerine_failure D free pp fac).resolve_left (Nat.not_le.mpr bad)).2 upper
  have distance := hls_distance D free bad upper
  have split := H.main.split
  have ux := H.ux
  have off := H.offset
  have sc := H.scale
  unfold elmDistance at lo
  omega

theorem hls_sharp {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) (pp : p.Prime) (fac : padicValNat 2 n=p^2) :
    let e := padicValNat 2 n
    121≤e+4-4*bayHeight d ∧ 133≤Nat.log 2 e ∧ 2^133≤e := by
  intro e
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad (padicValNat 2 n) d := ⟨n,S,D,free,rfl,bad⟩
  have miss : padicValNat 2 n+4-4*bayHeight d≠105 := by
    intro eq
    obtain ⟨hl,em,pair⟩ := hls_phase105 D free bad upper pp fac H eq
    exact hls_no105 fail H hl em pair
  have low := (hls_square D free bad upper pp fac).2.1
  obtain ⟨large,_,_,_,_,cap,phase,_⟩ :=
    (gardenia_data D free).resolve_left (Nat.not_le.mpr bad)
  have op : Odd p := pp.odd_of_ne_two (by intro eq;rw [eq] at fac;omega)
  have ee : padicValNat 2 n%8=1 := by rw [fac];exact hlsPrior_nerine_eight op
  have odd := H.odd
  unfold e
  have gap : 121≤padicValNat 2 n+4-4*bayHeight d := by omega
  have size : 133≤Nat.log 2 (padicValNat 2 n) := by omega
  exact ⟨gap,size,(Nat.pow_le_pow_right (by decide : 0<2) size).trans
    (Nat.pow_log_le_self 2 (by omega))⟩

theorem hls_sharp_height {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (upper : padicValNat 2 n<2*bayWidth d) (pp : p.Prime) (fac : padicValNat 2 n=p^2)
    (small : padicValNat 2 n<2^133) :
    4*bayHeight d+Nat.log 2 (padicValNat 2 n)≤padicValNat 2 n+15 := by
  by_contra! bad
  exact small.not_ge (hls_sharp D free bad upper pp fac).2.2

#print axioms hls_phase105
#print axioms hls_sharp
#print axioms hls_sharp_height

end FiveSeedForest
