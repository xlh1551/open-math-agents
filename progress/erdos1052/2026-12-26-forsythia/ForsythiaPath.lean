import ForsythiaTables

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem frs_path (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 68≤t) (tr : t%4=3) (low : jsnBottom q m t=2^(t-2)+r)
    (sum : pavC d (t-1)+(r+1)=2^(t-1))
    (dep : w+2≤t-1) (lo : 0<r) (hi : r<2^w) (le : i+s≤302) :
    frsWalk w (r%15) (pavC d (t-1)%15) (pavY d m t%15) s
      i ((d-1)%2^i) (pavY d m t%2^i) (jsnBottom q m t%2^i)=true := by
  induction s generalizing i with
  | zero =>
    rw [frsWalk]
    exact frs_node bad H tp low sum dep lo hi le
  | succ s ih =>
    rw [frsWalk,Bool.and_eq_true]
    obtain ⟨c,hc,ec⟩ := lav_child (d-1) i
    obtain ⟨b,hb,eb⟩ := lav_child (pavY d m t) i
    obtain ⟨z,hz,ez⟩ := frs_child tp tr low dep hi i
    refine ⟨frs_node bad H tp low sum dep lo hi (by omega),
      List.any_eq_true.mpr ⟨z,hz,List.any_eq_true.mpr ⟨c,hc,List.any_eq_true.mpr ⟨b,hb,?_⟩⟩⟩⟩
    have step := ih (i:=i+1) (by omega)
    rwa [ec,eb,ez] at step

theorem frs_miss (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (tp : 68≤t) (tr : t%4=3) (er : e%4=1 ∨ e%4=3) :
    jsnTop d (bayWidth d) (bayHeight d) (t-15)≠2^(t-15) := by
  intro head
  obtain ⟨r,lo,hi,low,sum,res⟩ := erc_start (w:=14) bad H tp head
    (by omega) (by omega) (by omega)
  rcases er with one|three
  · obtain ⟨rr,cc,bb⟩ := res.2.2 tr one
    have path := frs_path (i:=0) (s:=130) bad H tp tr low sum (by omega) lo hi (by decide)
    simp only [pow_zero,Nat.mod_one,rr,cc,bb] at path
    exact Bool.noConfusion (path.symm.trans frs_mixed)
  have path := frs_path (i:=0) (s:=134) bad H tp tr low sum (by omega) lo hi (by decide)
  simp only [pow_zero,Nat.mod_one] at path
  rcases res.1 tr three with ⟨rr,cc,bb⟩|⟨rr,cc,bb⟩ <;> rw [rr,cc,bb] at path
  · exact Bool.noConfusion (path.symm.trans frs_left)
  exact Bool.noConfusion (path.symm.trans frs_right)

#print axioms frs_path
#print axioms frs_miss

end FiveSeedForest
