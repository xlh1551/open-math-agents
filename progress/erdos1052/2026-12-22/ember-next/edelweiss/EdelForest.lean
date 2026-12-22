import EdelFailure

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem edel_forest (size : 32≤M) (lo : 100*M<e) (hi : e≤200*M)
    (away : e∉edelBand M t) (room : 2*t≤M) (wide : 3*Nat.log 2 M≤t) (F : NettleForest) (prime : ∀x∈F.nodes,Nat.Prime x)
    (mm : m∈F.nodes) (least : ∀p∈F.nodes,m≤p) (odd : Odd e) (dvd : F.value∣2^e+1) :
    4*F.cost m+Nat.log 2 e≤e+15 ∨
    (2*F.width+2*t+4≤e+Nat.log 2 M ∧
      (e-2*F.width)^2<(2*e-(e-2*F.width))*(Nat.log 2 e-10) ∧
      4*e<9*F.nodes.card^2 ∧
      e<32*Nat.log 2 e*(F.width-F.cost m+2-F.nodes.card)^2 ∧
      ∀p∈F.nodes,p≠m → 20*F.cost p≤e+14*(e-2*F.width)+Nat.log 2 e+4) := by
  by_cases ok : 4*F.cost m+Nat.log 2 e≤e+15
  · exact Or.inl ok
  obtain ⟨single,u,q,H,low,bottom,_,_,gap,range⟩ :=
    edel_failure size lo hi away room wide F prime mm least odd dvd (by omega)
  have near := sage_single F mm least single
  have mem := (nettle_path F mm single H.big).1
  have gain := xyris_gain H (xyris_deficit F mm least single) (nettle_seven F mm least mem) near
  have se := Nat.pow_log_le_self 2 (show e≠0 by omega)
  have many := (xyris_size gap se gain (by omega)).2.2
  have split := H.split
  right
  rw [show e-2*F.width=u by omega]
  refine ⟨by omega,gap,many,?_,?_⟩
  · let l := F.width-F.cost m+1
    have fields := aralia_fields H low near (nettle_odd F mem) range (show l=F.width-F.cost m+1 from rfl)
    have cnt := aralia_nodes F mm single H.big
    have lj : l≤F.width := by unfold l;have := H.high;have := H.ha;omega
    have bridge := aralia_complement fields lj H.below cnt
    have raw := aralia_raw fields
    have bd := aralia_scale range gap rfl fields.width raw
    have link : F.width-F.cost m+2-F.nodes.card=xyrisBits (2^l-(2^F.width-F.value)) := by
      unfold l at *
      omega
    rw [link];exact bd
  · intro p pm ne
    obtain ⟨a,b,T,C,cut⟩ := yarrow_cut F mm single H pm ne
    exact zinnia_cost H cut near low range

theorem edel_uniform (size : 32≤M) (wide : 3*Nat.log 2 M≤t) (room : 2*t≤M) :
    13^t*(edelBand M t).card≤2^23*16^t ∧
    ∀e,100*M<e → e≤200*M → e∉edelBand M t → Odd e →
    ∀(F : NettleForest), (∀x∈F.nodes,Nat.Prime x) → F.value∣2^e+1 →
    ∀m∈F.nodes,(∀p∈F.nodes,m≤p) → e+Nat.log 2 M≤2*F.width+2*t+3 →
      4*F.cost m+Nat.log 2 e≤e+15 := by
  refine ⟨edel_estimate size wide (by omega),?_⟩
  intro e lo hi away odd F prime dvd m mm least band
  exact (edel_forest size lo hi away room wide F prime mm least odd dvd).resolve_right
    (fun bad => by have := bad.1;omega)

#print axioms edel_forest
#print axioms edel_uniform

end FiveSeedForest
