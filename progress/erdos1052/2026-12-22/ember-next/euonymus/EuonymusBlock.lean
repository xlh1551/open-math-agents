import DoronicumRun

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem euo_pin (tp : 0<T)
    (lo : (1984*T)^2<4096*T*(n+1)) (hi : 4096*T*n<(1984*T+1)^2) :
    n=961*T := by
  have a : 961*T<n+1 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (4096*T))
    nlinarith only [lo]
  have b : n<961*T+1 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (4096*T))
    nlinarith only [hi,tp]
  omega

theorem euo_exact (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (start : 10≤k) (km : k≤m)
    (top : jsnTop d (bayWidth d) (bayHeight d) k=31*2^(k-4)) :
    jsnBottom q m k=961*2^(k-10) := by
  have sz := (nym_data bad H).2.1
  have band := jsn_band H.band (by omega : 2≤k) (by omega) km (by omega)
    top.symm (rfl : jsnBottom q m k=_)
  have a : 31*2^(k-4)=1984*2^(k-10) := by
    rw [show k-4=6+(k-10) by omega,pow_add,←mul_assoc]
    rfl
  have b : 2^(k+2)=4096*2^(k-10) := by
    rw [show k+2=12+(k-10) by omega,pow_add]
    rfl
  rw [a,b] at band
  exact euo_pin (by positivity) band.1 band.2

theorem euo_reduce (z : ℕ) : 2^z ≡ 2^(z%12) [MOD 13] :=
  wei_reduce (by decide : 2^12 ≡ 1 [MOD 13]) rfl

theorem euo_square (m0 : 10≤m) (res : m%4=1) (phase : l%4=1)
    (last : (4*l+m+11)%6=0) :
    nymSquare l 11 m (961*2^(m-10)) 13≠true := by
  intro hit
  rw [nymSquare,List.any_eq_true] at hit
  obtain ⟨z,hz,eq⟩ := hit
  rw [List.mem_range] at hz
  rw [beq_iff_eq] at eq
  have low := ((euo_reduce (m-10)).mul_left 961).add_right 1
  have high := euo_reduce (m+2*l)
  have r := (low.pow 2).add (high.mul low)
  have s := (euo_reduce (m+1-11+2)).add_left (z^2)
  have con := s.symm.trans ((show _ ≡ _ [MOD 13] from eq).trans r)
  have cuts : ((m-10)%12=11 ∧ (m+1-11+2)%12=1 ∧ (m+2*l)%12=11) ∨
      ((m-10)%12=7 ∧ (m+1-11+2)%12=9 ∧ (m+2*l)%12=3) ∨
      ((m-10)%12=3 ∧ (m+1-11+2)%12=5 ∧ (m+2*l)%12=7) := by omega
  rcases cuts with ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c] at con <;>
    interval_cases z <;> revert con <;> decide

theorem euo_end (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m 11 f x q)
    (w : e%4=3) (start : 56≤m)
    (top : jsnTop d (bayWidth d) (bayHeight d) m=31*2^(m-4)) : False := by
  have last := cms_end bad H (rfl : bayHeight d%60=_) w.symm
  have bot := euo_exact bad H (by omega : 10≤m) le_rfl top
  rw [bot,cmsEnd,Bool.and_eq_true,beq_iff_eq] at last
  have phase := (nym_data bad H).2.2
  rcases last with ⟨test,res⟩
  simp only [xanEnd,Bool.and_eq_true,beq_iff_eq] at test
  exact euo_square (by omega) (by omega) (by omega) res
    (List.all_eq_true.mp test.2 13 (by decide))

theorem euo_four (start : 56≤b)
    (hi : endiveDigit (endiveDiff (2^(b+1+1)) (31*2^(b+1-4)+1+1))=true) : 4∣b := by
  have phase : (31*2^(b+1-4)+1+1)%15=(31*2^((b+1-4)%4)+1+1)%15 := by
    have c : 2^(b+1-4) ≡ 2^((b+1-4)%4) [MOD 15] := nerine_cycle _
    exact ((c.mul_left 31).add_right 1).add_right 1
  unfold endiveDiff at hi
  rw [nerine_cycle,phase] at hi
  by_contra no
  rcases (show b%4=1 ∨ b%4=2 ∨ b%4=3 by omega) with h|h|h
  · rw [show (b+1+1)%4=3 by omega,show (b+1-4)%4=2 by omega] at hi
    revert hi;decide
  · rw [show (b+1+1)%4=0 by omega,show (b+1-4)%4=3 by omega] at hi
    revert hi;decide
  rw [show (b+1+1)%4=1 by omega,show (b+1-4)%4=0 by omega] at hi
  revert hi;decide

theorem euo_exit (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m 11 f x q)
    (w : e%4=3) (start : 56≤m)
    (top : jsnTop d (bayWidth d) (bayHeight d) 56=31*2^52) :
    ∃ b, 56≤b ∧ b<m ∧ 4∣b ∧
      jsnTop d (bayWidth d) (bayHeight d) b=31*2^(b-4) ∧
      jsnBottom q m b=961*2^(b-10) ∧
      jsnTop d (bayWidth d) (bayHeight d) (b+1)=31*2^(b+1-4)+1 := by
  by_contra! no
  apply euo_end bad H w start
  suffices eq : ∀ b, 56≤b → b≤m → jsnTop d (bayWidth d) (bayHeight d) b=31*2^(b-4) from
    eq m start le_rfl
  intro b sb bm
  induction b, sb using Nat.le_induction with
  | base => exact top
  | succ b sb ih =>
    have prev := ih (by omega)
    have sz := (nym_data bad H).2.1
    have room : b+1≤bayWidth d-bayHeight d := by omega
    have child : ∃ i∈[0,1], jsnTop d (bayWidth d) (bayHeight d) (b+1)=
        2*jsnTop d (bayWidth d) (bayHeight d) b+i := jsn_child room
    obtain ⟨i,ii,eq⟩ := child
    rw [prev,mul_left_comm 2 31,←pow_succ',show b-4+1=b+1-4 by omega] at eq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ii
    rcases ii with rfl|rfl
    · simpa using eq
    have hi := jsn_high H.band (by omega : bayWidth d=bayWidth d-bayHeight d+bayHeight d)
      H.odd room (rfl : jsnTop d (bayWidth d) (bayHeight d) (b+1)=_)
    rw [eq] at hi
    exact (no b sb bm (euo_four sb hi) prev (euo_exact bad H (by omega) (by omega) prev) eq).elim


theorem euo_heights : ∀ r : Fin 15, nymHigh (4*r.val+1) 2 7=true →
    nymHigh (4*r.val+1) 3 15=true → nymHigh (4*r.val+1) 4 31=true →
    4*r.val+1=1 ∨ 4*r.val+1=13 ∨ 4*r.val+1=37 := by decide +kernel

theorem euo_height (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (start : 56≤m)
    (top : jsnTop d (bayWidth d) (bayHeight d) 56=31*2^52) :
    bayHeight d%60=1 ∨ bayHeight d%60=13 ∨ bayHeight d%60=37 := by
  obtain ⟨_,sz,phase⟩ := nym_data bad H
  have get : ∀ k, k≤56 → nymHigh (bayHeight d%60) k (31*2^52/2^(56-k))=true := by
    intro k hk
    rw [←top,jsnTop,Nat.div_div_eq_div_mul,←pow_add,
      show bayWidth d-bayHeight d-56+(56-k)=bayWidth d-bayHeight d-k by omega]
    exact nym_high bad H rfl (by omega)
  let r : Fin 15 := ⟨bayHeight d%60/4,by omega⟩
  have test := euo_heights r
  rw [show 4*r.val+1=bayHeight d%60 by dsimp [r];omega] at test
  exact test (get 2 (by decide)) (get 3 (by decide)) (get 4 (by decide))

#print axioms euo_pin
#print axioms euo_exact
#print axioms euo_reduce
#print axioms euo_square
#print axioms euo_end
#print axioms euo_four
#print axioms euo_exit
#print axioms euo_heights
#print axioms euo_height

end FiveSeedForest
