import EndiveGain

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem endive_small (H : EndiveRecord e d j h u g m t f x q)
    (pp : p.Prime) (op : Odd p) (fac : e=p^2) (dv : 120*e∣d-1)
    (lo : 8≤t) (value : (q-1)/2^(m-8)=64) :
    Nat.log 2 e+18≤2*m := by
  have lg := H.large
  have ux := H.ux
  have lt := H.main.lt
  have sc := H.scale
  have off := H.offset
  have gap := H.gap
  have rm := H.room
  have deep := H.deep
  have grade := H.grade
  obtain ⟨low,hi⟩ := lantana_bound H.band
  have hit := nerine_gain H.main pp op fac (by omega) dv H.band.legal H.odd H.ou ux
    (by omega) (by omega) low hi
  rcases hit with hq|hu
  · have limit := (nerine_floor (q-1) (by positivity : 0<2^(m-8))).2
    rw [value] at limit
    have bound : 472*p≤2^m := by
      rw [show 2^m=2^(m-8)*256 by
        rw [show (256:ℕ)=2^8 by decide,←pow_add,Nat.sub_add_cancel deep]]
      omega
    exact nerine_power fac (by omega) bound (by decide : 2^17<472^2)
  have := nerine_power fac (by omega) hu (by decide : 2^10<40^2)
  omega

theorem endive_square {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d) (pp : p.Prime) (fac : padicValNat 2 n=p^2) :
    8*bayHeight d+Nat.log 2 (padicValNat 2 n)+24≤2*padicValNat 2 n := by
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have large := H.large
  have sc := H.scale
  have off := H.offset
  have grade := H.grade
  have dv := ((camellia_residue D free).resolve_left (Nat.not_le.mpr bad)).2.2
  have op : Odd p := pp.odd_of_ne_two (by intro eq;rw [eq] at fac;omega)
  have ee : padicValNat 2 n%8=1 := by rw [fac];exact nerine_eight op
  by_cases small : t≤9
  · have cases := (H.cases small).resolve_left (by rintro ⟨e3,_⟩;omega)
    rcases cases.2 with ⟨a,z⟩|⟨a,z|z⟩
    · have := endive_small H pp op fac dv (by omega) z
      omega
    · have := endive_small H pp op fac dv (by omega) z
      omega
    have := endive_gain H pp op fac dv a z
    omega
  have := (((nerine_failure D free pp fac).resolve_left (Nat.not_le.mpr bad)).2 upper).2.2.2.2
  omega

#print axioms endive_small
#print axioms endive_square

end FiveSeedForest
