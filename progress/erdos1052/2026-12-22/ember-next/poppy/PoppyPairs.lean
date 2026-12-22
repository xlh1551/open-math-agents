import PoppyCount

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

noncomputable def poppyPairs (N a b : ℕ) :=
  (range (N+1) ×ˢ range (2^N+2)).filter fun x =>
    PoppyBad x.1 x.2 ∧ a*x.1≤2*a*bayWidth x.2+b*Nat.log 2 x.1+12*a

theorem poppy_mem : (e,d)∈poppyPairs N a b ↔
    e≤N ∧ PoppyBad e d ∧ a*e≤2*a*bayWidth d+b*Nat.log 2 e+12*a := by
  simp only [poppyPairs,mem_filter,mem_product,mem_range]
  constructor
  · exact fun ⟨⟨le,_⟩,w⟩ => ⟨by omega,w⟩
  rintro ⟨le,bad,win⟩
  refine ⟨⟨by omega,?_⟩,bad,win⟩
  obtain ⟨n,S,_,free,rfl,_⟩ := bad
  have := Nat.le_of_dvd (Nat.succ_pos _) free.2.1
  have := Nat.pow_le_pow_right (by decide : 0<2) le
  omega

theorem poppy_width (bad : PoppyBad e d) :
    e+4-4*bayHeight d+12≤Nat.log 2 e ∧
    (e<2*bayWidth d → elmDistance e (2*bayWidth d)≤e+4-4*bayHeight d+2) := by
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  obtain ⟨_,_,_,_,low,cap,_,up,_⟩ := (gardenia_data D free).resolve_left (Nat.not_le_of_gt fail)
  exact ⟨by omega,up⟩

theorem poppy_band (le : a≤b) (mem : (e,d)∈poppyPairs N a b) :
    a*poppyWidth e d≤(a+b)*Nat.log 2 e := by
  obtain ⟨_,bad,win⟩ := poppy_mem.mp mem
  obtain ⟨gap,upper⟩ := poppy_width bad
  unfold poppyWidth
  rw [mul_add,add_mul]
  have cap := Nat.mul_le_mul_left a gap
  rw [mul_add,mul_comm a 12] at cap
  rcases le_or_gt (2*bayWidth d) e with low|high
  · have eq : elmDistance e (2*bayWidth d)+2*bayWidth d=e := by unfold elmDistance;omega
    have hit := congrArg (a*·) eq
    rw [mul_add,←mul_assoc a 2,mul_comm a 2] at hit
    omega
  have h := Nat.mul_le_mul_left a (upper high)
  have step := Nat.mul_le_mul_right (Nat.log 2 e) le
  rw [mul_add,mul_comm a 2] at h
  omega

#print axioms poppy_mem
#print axioms poppy_width
#print axioms poppy_band

end FiveSeedForest
