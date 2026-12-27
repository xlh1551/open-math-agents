import ProteaDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M N P R S T U V W X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem qsn_lower (j8 : 8∣J) (w8 : ∃ w : ℕ, W=8*w+4)
    (four : 4∣V) : J^2+W^2 ≠ 2*J*W+4*T*V^2 := by
  obtain ⟨j,jh⟩ := j8
  obtain ⟨w,wh⟩ := w8
  obtain ⟨v,vh⟩ := four
  have low : J^2+W^2=32*(2*j^2+2*w^2+2*w)+16 := by rw [jh,wh];ring
  have high : 2*J*W+4*T*V^2=32*(4*j*w+2*j+2*T*v^2) := by rw [jh,wh,vh];ring
  omega

theorem qsn_small_index (rt : r≤3*p) (bp : 0<B) (tp : 2≤T)
    (vl : V≤2*B) (el : E≤V*T) (small : 16*q^2<B*(p*r))
    (zero : a=0 ∨ b=0) (eq : q+E+8*p*b=1+B+2*B*T^2+F+8*p*a) : 8*a<B := by
  rcases zero with ha|hb
  · rwa [ha,mul_zero]
  have qlt : q<p*B := by
    have h := Nat.mul_le_mul_left B (Nat.mul_le_mul_left p rt)
    have sq : B≤B^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right B bp
    by_contra! no
    nlinarith only [h,small,Nat.mul_le_mul_left (p^2) sq,Nat.pow_le_pow_left no 2,
      Nat.zero_le (q^2)]
  have et : E≤2*B*T^2 := by
    have tt : T≤T^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right T (by omega)
    exact el.trans (Nat.mul_le_mul vl tt)
  rw [hb,mul_zero] at eq
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  rw [←mul_assoc,mul_comm p 8]
  omega

theorem qsn_upper (tp : 2≤T) (gt : g≤T) (vl : V≤2*B) (el : E≤V*T) (cap : 8*a<B) :
    2*T*E+8*g*T*a+4*B+2*V*T < 4*B*T^3+2*T*F+8*g*T*b := by
  have poly : 5*T^2+4*T+4≤4*T^3 := by
    nlinarith only [Nat.mul_le_mul_right (4*T^2+3*T+2) tp]
  have power := Nat.mul_le_mul_left B poly
  have e := Nat.mul_le_mul_left (2*T) (el.trans (Nat.mul_le_mul_right T vl))
  have v := Nat.mul_le_mul_right T vl
  have pt : 0<T := by omega
  have t2 : 0<T^2 := by positivity
  have a' := Nat.mul_lt_mul_of_pos_right cap t2
  have g' := Nat.mul_le_mul_right (8*T*a) gt
  nlinarith only [power,e,v,a',g',Nat.zero_le (2*T*F),Nat.zero_le (8*g*T*b)]

theorem qsn_above (tp : 2≤T) (hi : W+2*V*T<J) :
    2*J*W+4*T*V^2<J^2+W^2 := by
  have tt : T≤T^2 := by rw [pow_two];exact Nat.le_mul_of_pos_right T (by omega)
  have le : 2*V*T<J-W := by omega
  have sq := Nat.pow_lt_pow_left le (by decide : (2:ℕ)≠0)
  have h : J-W+W=J := Nat.sub_add_cancel (by omega)
  nlinarith only [sq,Nat.mul_le_mul_right (4*V^2) tt,congrArg (· ^ 2) h,
    congrArg (fun z => 2*z*W) h]

theorem qsn_positive (rt : r≤3*p) (bp : 0<B) (tp : 2≤T) (vp : 0<V)
    (gt : g≤T) (even : 2∣T) (four : 4∣V) (vl : V≤2*B) (alt : C=1 ∨ C=B)
    (side : (E=V*T ∧ F=0) ∨ (E=0 ∧ F=V*T))
    (sign : (P=1 ∧ N=0) ∨ (P=0 ∧ N=1))
    (small : 16*q^2<B*(p*r)) (zero : a=0 ∨ b=0)
    (eq : q+E+8*p*b=1+B+2*C*T^2+F+8*p*a) :
    let J := 4*C*T^3+2*T*F+8*g*T*b+4*C*N
    let W := 2*T*E+8*g*T*a+4*C*P
    0<elmDistance (J^2+W^2+4*T*V^2*N) (2*J*W+4*T*V^2*P) := by
  intro J W
  suffices J^2+W^2+4*T*V^2*N ≠ 2*J*W+4*T*V^2*P by unfold elmDistance;omega
  rcases sign with ⟨hp,hn⟩|⟨hp,hn⟩
  · rw [hp,hn,mul_zero,mul_one,add_zero]
    rcases alt with low|high
    · have h : 4∣E ∧ 4∣F := by
        rcases side with ⟨he,hf⟩|⟨he,hf⟩ <;> rw [he,hf]
        · exact ⟨dvd_mul_of_dvd_left four _,dvd_zero _⟩
        exact ⟨dvd_zero _,dvd_mul_of_dvd_left four _⟩
      obtain ⟨e,he⟩ := h.1
      obtain ⟨f,hf⟩ := h.2
      obtain ⟨t,ht⟩ := even
      apply qsn_lower _ _ four
      · exact ⟨4*t^3+2*t*f+g*T*b,by unfold J;rw [low,hn,hf,ht];ring⟩
      exact ⟨T*e+g*T*a,by unfold W;rw [low,hp,he];ring⟩
    have el : E≤V*T := by omega
    rw [high] at eq
    have cap := qsn_small_index rt bp tp vl el small zero eq
    apply (qsn_above tp _).ne'
    unfold W J
    rw [high,hp,hn,mul_one,mul_zero,add_zero]
    exact qsn_upper tp gt vl el cap
  rw [hp,hn,mul_zero,mul_one,add_zero]
  have pt : 0<T := by omega
  have h : 0<4*T*V^2 := by positivity
  exact (show 2*J*W<J^2+W^2+4*T*V^2 by nlinarith only [sq_nonneg ((J:ℤ)-W),h]).ne'

#print axioms qsn_lower
#print axioms qsn_small_index
#print axioms qsn_upper
#print axioms qsn_above
#print axioms qsn_positive

end FiveSeedForest
