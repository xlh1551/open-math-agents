import HawthornOrder

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {R : ℤ}

theorem haw_lower_small (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (time : u=2*t+1) (sm : R.natAbs≤180) : (q:ℤ)≠1+2*(2^t-R)^2 := by
  intro eq
  have big : 524599≤e := by
    obtain ⟨n,S,D,free,rfl,fail⟩ := bad
    by_contra! small
    exact (Nat.not_le.mpr fail) (jasmine_pointwise D free small)
  have room := H.room
  have sp := H.lower.split
  have oh : bayHeight d%2=1 := by
    obtain ⟨n,S,D,free,_,_⟩ := bad
    exact Nat.odd_iff.mp (camellia_leaf D free).2.2
  have no := (glad_phase H oh).2.2.1
  apply freesia_false (d:=d) (j:=bayWidth d) (v:=t) (q:=q) (r:=R)
  exact ⟨by omega,by rw [←time];exact H.lower.main,H.eight,H.legal,by rw [←time];exact no,
    eq,by rw [←Int.natCast_natAbs];omega⟩

theorem haw_lower_data (bad : PoppyBad e d)
    (H : Sweetpea e d (bayWidth d) (bayHeight d) u g m q)
    (time : u=2*t+1) (rp : 0<R.natAbs) (eq : (q:ℤ)=1+2*(2^t-R)^2) :
    m%2=0 ∧ q<723*R.natAbs^2 ∧ ∃ T, q=1+2*T^2 ∧ T≤2^t+R.natAbs ∧ R.natAbs≤T+2^t := by
  let T := ((2:ℤ)^t-R).natAbs
  have cast : ((2^t:ℕ):ℤ)=2^t := by norm_cast
  have left : 2^t≤T+R.natAbs := by unfold T;omega
  have right : T≤2^t+R.natAbs := by
    apply Int.ofNat_le.mp
    unfold T
    rw [Int.natCast_natAbs,Nat.cast_add,cast,Int.natCast_natAbs]
    have hi := abs_sub ((2:ℤ)^t) R
    rwa [abs_of_nonneg (by positivity : (0:ℤ)≤2^t)] at hi
  have close : R.natAbs≤T+2^t := by
    apply Int.ofNat_le.mp
    unfold T
    rw [Int.natCast_natAbs,Nat.cast_add,cast,Int.natCast_natAbs,abs_sub_comm]
    have hi := abs_add_le (R-(2:ℤ)^t) (2^t)
    rwa [sub_add_cancel,abs_of_nonneg (by positivity : (0:ℤ)≤2^t)] at hi
  have sq : q=1+2*T^2 := by
    apply Int.ofNat_inj.mp
    unfold T
    push_cast
    rwa [sq_abs]
  have ne : bayWidth d%2≠0 := fun ev => bell_square bad H ev T sq
  have sc := H.scale
  have gr := H.grade
  have sp := H.lower.split
  have size : 2^t<18*R.natAbs := by
    by_contra! large
    obtain ⟨lo,hi⟩ := bell_large rp large left right
    have pow : 2^u=2*(2^t)^2 := by rw [time,pow_succ',mul_comm 2 t,pow_mul]
    rw [←pow,←sq] at lo hi
    exact bell_middle bad H lo hi T sq
  exact ⟨by omega,(bell_small size right sq.le).2,T,sq,right,close⟩

#print axioms haw_lower_small
#print axioms haw_lower_data

end FiveSeedForest
