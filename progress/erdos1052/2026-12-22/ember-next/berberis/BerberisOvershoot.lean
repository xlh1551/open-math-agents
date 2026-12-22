import BerberisResult

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

def berberisEdge (w s : ℕ) : Finset ℕ := (range w).image fun a => s-12-a

theorem berberis_edge (w s : ℕ) : (berberisEdge w s).card ≤ w :=
  card_image_le.trans (card_range _).le

theorem berberis_hit {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (w : ℕ → ℕ) (le : padicValNat 2 n ≤ N)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (cap : 4*bayHeight d+Nat.log 2 (padicValNat 2 n) ≤
      padicValNat 2 n+15+w (Nat.log 2 (padicValNat 2 n))) :
    padicValNat 2 n ∈ berberisMoving N (fun s => berberisEdge (w s) s) := by
  let e := padicValNat 2 n
  let g := e+4-4*bayHeight d
  let s := Nat.log 2 e
  have hit : AsterAt e g := ⟨d,⟨n,S,D,free,rfl,bad⟩,rfl⟩
  have gs : g+12≤s := (aster_gap hit).2.2.2.2.1
  have pe : e%6=1 := D.residue
  have gp : 3≤g := (aster_gap hit).1
  change 4*bayHeight d+s ≤ e+15+w s at cap
  have eq : 4*bayHeight d+g=e+4 := by unfold g at gp ⊢;omega
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨show 1≤e by omega,le⟩,g,?_,hit⟩
  exact mem_image.mpr ⟨s-12-g,mem_range.mpr (show s-12-g<w s by omega),show s-12-(s-12-g)=g by omega⟩

theorem berberis_overshoot (w : ℕ → ℕ)
    (small : ∀ c : ℕ, ∃ B, ∀ s≥B,c*w s ≤ s) (k : ℕ) :
    ∃ B, ∀ N≥B,∃ V : Finset ℕ,V ⊆ Icc 1 N ∧ k*V.card ≤ Nat.count Nat.Prime (N+1) ∧
      ∀ {n d : ℕ} {S : Finset ℕ},Data n S → CamelliaFree n S d →
        let e := padicValNat 2 n
        let s := Nat.log 2 e
        e≤N → e∉V → 4*bayHeight d+s≤e+15 ∨ e+15+w s<4*bayHeight d+s := by
  let G := fun s => berberisEdge (w s) s
  have thin : ∀ c : ℕ, ∃ B, ∀ s≥B,c*(G s).card ≤ s := by
    intro c
    obtain ⟨B,bound⟩ := small c
    exact ⟨B,fun s hs => (Nat.mul_le_mul_left _ (berberis_edge _ _)).trans (bound s hs)⟩
  obtain ⟨B,le⟩ := berberis_moving_zero G thin k
  refine ⟨B,fun N hn => ⟨berberisMoving N G,filter_subset _ _,le N hn,?_⟩⟩
  intro n d S D free e s hi no
  by_contra! fail
  exact no (berberis_hit D free w hi fail.1 fail.2)

#print axioms berberis_edge
#print axioms berberis_hit
#print axioms berberis_overshoot

end FiveSeedForest
