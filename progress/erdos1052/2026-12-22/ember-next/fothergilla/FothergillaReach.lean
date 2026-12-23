import FothergillaWalk

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem fot_node (H : FotRun e d u g m f x q b) (km : b+i≤m) (ip : i+3≤b)
    (hl : l=bayHeight d%60) (rb : r=(b-4)%60) :
    fotNode l r i (fotX d b i) (fotZ q m b i)=true := by
  obtain ⟨lo,hi⟩ := fot_bounds H km ip
  obtain ⟨high,low⟩ := fot_digits H km
  obtain ⟨a,c⟩ := fot_primes H
  have na := fot_avoid H km (by decide) (by decide) (by decide) a
  have nc := fot_avoid H km (by decide) (by decide) (by decide) c
  have one : i≠1 ∨ fotX d b i=1 := by
    by_cases h : i=1
    · right
      rw [h,fotX,H.after,Nat.add_sub_cancel_left]
    exact Or.inl h
  simp only [fotNode,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    bne_iff_ne,beq_iff_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨one,lo⟩,hi⟩,high⟩,low⟩,fun h => na (Nat.dvd_of_mod_eq_zero h)⟩,
    fun h => nc (Nat.dvd_of_mod_eq_zero h)⟩,fot_high H km hl rb⟩

theorem fot_child (H : FotRun e d u g m f x q b) (km : b+(i+1)≤m) :
    (∃ a∈[0,1], fotX d b (i+1)=2*fotX d b i+a) ∧
    (∃ c∈[0,1], fotZ q m b (i+1)=2*fotZ q m b i+c) := by
  have start := H.start
  have sz := (nym_data H.bad H.main).2.1
  have prev : b+i≤m := by omega
  constructor
  · have step : ∃ a∈[0,1], jsnTop d (bayWidth d) (bayHeight d) (b+(i+1))=
        2*jsnTop d (bayWidth d) (bayHeight d) (b+i)+a := by
      rw [←add_assoc]
      exact jsn_child (by omega)
    obtain ⟨a,ha,eq⟩ := step
    rw [(fot_top H km).1,(fot_top H prev).1,show b+(i+1)-4=b+i-4+1 by omega,pow_succ'] at eq
    exact ⟨a,ha,by omega⟩
  have step : ∃ c∈[0,1], jsnBottom q m (b+(i+1))=2*jsnBottom q m (b+i)+c := by
    rw [←add_assoc]
    exact jsn_child (by omega)
  obtain ⟨c,hc,eq⟩ := step
  rw [(fot_bottom H km).1,(fot_bottom H prev).1,show b+(i+1)-10=b+i-10+1 by omega,pow_succ'] at eq
  exact ⟨c,hc,by omega⟩

theorem fot_reach (H : FotRun e d u g m f x q b)
    (hl : l=bayHeight d%60) (rb : r=(b-4)%60) (km : b+i≤m) (ip : i+s+3≤b)
    (ok : fotWalk l r j s i (fotX d b i) (fotZ q m b i)=true) :
    b+(i+s)≤m ∧ fotTarget l r=true ∧ fotX d b (i+s)/2^(i+s-j)=2^j-1 := by
  induction s generalizing i with
  | zero =>
    rw [fotWalk,fot_node H km (by omega) hl rb] at ok
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨km,ok⟩
  | succ s ih =>
    rw [fotWalk,fot_node H km (by omega) hl rb] at ok
    simp only [Bool.not_true,Bool.false_or,Bool.and_eq_true,Bool.not_eq_true',
      List.all_eq_true] at ok
    have deeper : b+(i+1)≤m := by
      by_contra! no
      obtain ⟨res,ev,seven⟩ := fot_end H (show b+i=m by omega)
      have start := H.start
      have hit : fotEnd r i (fotZ q m b i)=true := by
        rw [fotEnd,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,decide_eq_true_eq]
        exact ⟨⟨by omega,ev⟩,seven⟩
      rw [hit] at ok
      exact Bool.noConfusion ok.1
    obtain ⟨⟨a,ha,ea⟩,⟨c,hc,ec⟩⟩ := fot_child H deeper
    have child := ok.2 a ha c hc
    rw [←ea,←ec] at child
    have out := ih deeper (by omega) child
    rwa [show i+1+s=i+(s+1) by omega] at out

theorem fot_start (H : FotRun e d u g m f x q b)
    (hl : l=bayHeight d%60) (rb : r=(b-4)%60) (ip : s+3≤b)
    (ok : fotWalk l r j s 0 0 0=true) :
    b+s≤m ∧ fotTarget l r=true ∧ fotX d b s/2^(s-j)=2^j-1 := by
  have first : fotX d b 0=0 := by simp only [fotX,add_zero,H.before,Nat.sub_self]
  have bot : fotZ q m b 0=0 := by simp only [fotZ,add_zero,H.bottom,Nat.sub_self]
  have km := H.depth
  simpa only [zero_add] using fot_reach (i:=0) (s:=s) (j:=j) H hl rb (by omega)
    (by omega) (by rw [first,bot];exact ok)

theorem fot_first (H : FotRun e d u g m f x q b) :
    b+52≤m ∧ ((bayHeight d%60=1 ∧ (b-4)%60=0) ∨
      (bayHeight d%60=13 ∧ (b-4)%60=24)) ∧ fotX d b 52/2^3=2^49-1 := by
  have start := H.start
  have phase := H.phase
  have hs := H.heights
  have check := List.all_eq_true.mp fot_short (bayHeight d%60) (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    exact hs)
  have hit := List.all_eq_true.mp check ((b-4)%60/4) (List.mem_range.mpr (by omega))
  have out := fot_start H rfl (by omega : 4*((b-4)%60/4)=(b-4)%60) (by omega) hit
  rw [show 4*((b-4)%60/4)=(b-4)%60 by omega] at out
  simp only [fotTarget,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at out
  exact out

theorem fot_second (H : FotRun e d u g m f x q b)
    (hl : bayHeight d%60=1) (rb : (b-4)%60=0) (room : 301≤b) :
    b+298≤m ∧ fotX d b 298/2=2^297-1 := by
  have out := fot_start H hl.symm rb.symm room fot_long
  exact ⟨out.1,out.2.2⟩

#print axioms fot_node
#print axioms fot_child
#print axioms fot_reach
#print axioms fot_start
#print axioms fot_first
#print axioms fot_second

end FiveSeedForest
