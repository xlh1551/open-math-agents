import RoseCases

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rose_upper (df : d*f=2^e+1) (split : e=a+c) (lt : a<c)
    (big : 1<d) (other : 1<f) (high : 2≤h) (near : elmDistance d (2^c)*2^h≤2^c) :
    (2*h-1)^2<a*c ∨ RoseException e d c h := by
  obtain ⟨q,ex,one,two⟩ := yew_identity df split lt
  rcases acacia_pair other df split lt two with reg|pair
  · have off := acacia_offset other lt ex two
    obtain ⟨od,dl⟩ := (rose_parity df (by omega)).resolve_right (by omega)
    have even := dvd_pow_self 2 (show c≠0 by omega)
    have odd : elmDistance d (2^c)%2=1 := by unfold elmDistance;omega
    by_cases tiny : elmDistance d (2^c)=1
    · rw [tiny] at one off
      rw [one_pow] at one
      have oq := Nat.odd_iff.mp (acacia_odd two (by omega))
      have := Nat.mul_le_mul_right q dl
      have uno : q=1 := by omega
      rw [uno,one_pow,mul_one] at reg
      have := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
        (show 2^(c-a)≤2^1 from reg)
      have step : c-a=1 := by omega
      rw [step,uno,mul_one] at one
      have d3 : d=3 := by omega
      have ⟨c2,_⟩ := rose_small_power near high tiny (by unfold elmDistance at tiny;omega)
      exact Or.inr (Or.inl ⟨1,le_rfl,by omega,Or.inr ⟨c2,by omega⟩⟩)
    have lo := rose_close near high
    have lower : 3*elmDistance d (2^c)≤d := by unfold elmDistance at lo ⊢;omega
    have link : 2^c≤d+elmDistance d (2^c) := by unfold elmDistance;omega
    obtain ⟨bd,small⟩ := rose_up_cap odd (by omega) lower link off one
    have upper := rose_scale (u:=0) near (by simpa only [pow_zero,mul_one] using bd)
    rw [Nat.add_zero] at upper
    exact Or.inl (rose_regular (by omega) split lt two reg upper
      (rose_transfer lt ex small near))
  exact Or.inr (rose_pair pair.1)

theorem rose_middle (df : d*f=2^e+1) (half : e=2*c) (big : 1<d)
    (high : 2≤h) (near : elmDistance d (2^c)*2^h≤2^c) : (2*h-1)^2<c*c := by
  have ep : 0<e := by
    by_contra! no
    rw [show e=0 by omega,pow_zero] at df
    have dd := rose_close near high
    rw [show c=0 by omega,pow_zero] at dd
    unfold elmDistance at dd
    omega
  have dl := ((rose_parity df ep).resolve_right (by omega)).2
  have gt : 3<d := by
    have md : 2^e ≡ 1 [MOD 3] := by
      rw [half,pow_mul]
      simpa only [one_pow] using (show 2^2 ≡ 1 [MOD 3] by decide).pow c
    by_contra! bad
    rw [show d=3 by omega] at df
    change 2^e%3=1%3 at md
    omega
  rw [half,mul_comm 2 c,pow_mul] at df
  have sum : 2*2^c≤d+f := by
    by_contra! lt
    have sq := Nat.pow_le_pow_left lt.le 2
    nlinarith only [sq,df,yew_square d f,Nat.zero_le (elmDistance d f^2)]
  obtain ⟨q,link⟩ := Nat.exists_eq_add_of_le sum
  have eq : 2^0*elmDistance d (2^c)^2+1=d*q := by
    rw [pow_zero,one_mul]
    nlinarith only [df,yew_square d (2^c),congrArg (fun x => d*x) link]
  have qp : 0<q := by by_contra! h;rw [show q=0 by omega,mul_zero] at eq;omega
  have bd := rose_low_cap eq near high (by
    have := Nat.le_mul_of_pos_right d qp
    omega)
  rw [Nat.add_zero] at bd
  have le : 2*h≤c := by
    have cmp := (Nat.le_mul_of_pos_left (2^(2*h)) qp).trans_lt bd
    have := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp cmp
    omega
  rw [←sq c]
  exact Nat.pow_lt_pow_left (by omega) (by decide)

#print axioms rose_upper
#print axioms rose_middle

end FiveSeedForest
