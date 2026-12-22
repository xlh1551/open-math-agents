import YellowwoodVariation

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

theorem yellow_band (bad : PoppyBad e d) (G : GingerRecord e d (bayWidth d)
    (bayHeight d) (e-2*bayWidth d) (e+4-4*bayHeight d) m q k) (b : ℕ) :
    ∃z∈quillSamples (m-b), YellowTop b (m-b) z q := by
  have path := quinoa_path bad
  obtain ⟨_,_,large,width,_,near⟩ := quill_facts bad
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  let E := padicValNat 2 n
  let u := E-2*bayWidth d
  let r := (E+u)/2-2*bayHeight d
  obtain ⟨dp,word,dv⟩ := (camellia_residue D free).resolve_left (Nat.not_le.mpr fail)
  have eight := (jade_small_mod dv dp.pos).2.2
  have low := G.witness.lower
  have side : KalmiaSide E d (bayWidth d) (bayHeight d) u q 1 := Or.inl ⟨rfl,low⟩
  have split := low.split
  have ht := fern_candidate D free
  have grow := (nerine_growth (show 361≤E by unfold E;omega)).2
  have grade := G.grade
  have scale := G.scale
  have up := G.cap
  unfold elmDistance at width
  dsimp only [E] at grow
  have sc : 2*r+4*bayHeight d=E+u := by dsimp only [r,u,E] at *;omega
  have lim := nerine_limit side sc (show r≤u+Nat.log 2 E+4 by dsimp only [r,u,E] at *;omega)
  have band := (lantana_frame (r:=7) (s:=u+Nat.log 2 E+11) side sc
    (wattle_ivy word) eight near (by dsimp only [u,E] at *;omega) (by dsimp only [r,u,E] at *;omega)
    (by dsimp only [r,u,E] at *;omega) lim le_rfl).1
  have id : m=r+2 := by dsimp only [r,u,E] at *;omega
  have ma : r+2≤bayWidth d-bayHeight d := by dsimp only [r,u,E] at *;omega
  rw [id]
  exact yellow_top band path ma (by rw [←id];exact G.upper) b

#print axioms yellow_band

end FiveSeedForest
