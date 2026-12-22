import DogwoodExtend

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem dog_width (bad : PoppyBad e d) (side : 2*bayWidth d≤e)
    (ap : 0<A) (size : A≤2^p) (md : d ≡ A [MOD 2^w]) :
    let j := bayWidth d
    let h := bayHeight d
    let u := e-2*j
    let g := e+4-4*h
    u+g+4*p≤4*w → 4*p+g≤u →
      42≤p ∧ 121*2^35<A ∧ 181≤u ∧ 17*w+3≤10*u ∧ j%4=1 ∧
      7≤g ∧ 2*(2^j-d)<3*2^(j-h) ∧
      ∃ k, 7≤k ∧ k≤p ∧ A≤2^k ∧ 121*2^k<128*A ∧ k%2=0 ∧ 4*k+g+6≤u := by
  intro j h u g room cap
  obtain ⟨m,q,H⟩ := sweetpea_data bad side
  let t := min u (max (u/2+1) w)
  have gp : 3≤g := H.gap
  have lo : u<2*t := by unfold t;omega
  have hi : t≤u := min_le_left _ _
  have more : d ≡ A [MOD 2^(u/2+1)] := dog_extend H ap size cap md room
  have hit : d ≡ A [MOD 2^t] := by
    by_cases le : t≤w
    · exact md.of_dvd (pow_dvd_pow _ le)
    exact more.of_dvd (pow_dvd_pow _ (by unfold t at *;omega))
  have res : d ≡ A [MOD 2^t] ∨ 2^t∣d+A := Or.inl hit
  obtain ⟨lp,la,lu⟩ := wall_width bad side ap size res lo hi cap
  have phase := (tamarisk_width bad side ap size res lo hi).resolve_left cap.not_gt
  have len : 17*t+3≤10*u := tulip_width bad side ap size res lo hi cap
  exact ⟨lp,la,lu,by unfold t at len;omega,phase,ursinia_width bad side ap size res lo hi cap⟩

theorem dog_unit (bad : PoppyBad e d) (side : 2*bayWidth d≤e)
    (gap : e+4-4*bayHeight d ≤ e-2*bayWidth d) (md : d ≡ 1 [MOD 2^w]) :
    4*w < (e-2*bayWidth d)+(e+4-4*bayHeight d) := by
  by_contra! room
  have cut := dog_width bad side (by decide) (p:=0) (by decide) md (by omega) (by omega)
  have := cut.1
  omega

#print axioms dog_width
#print axioms dog_unit

end FiveSeedForest
