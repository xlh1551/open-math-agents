import QuesneliaDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H J K L M N P R S T U V W X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem rdk_lower_residue (op : Odd p) (og : g%2=1) (four : 4∣V)
    (eight : q ≡ 1+B [MOD 8])
    (side : (E=V*T ∧ F=0) ∨ (E=0 ∧ F=V*T))
    (eq : T^2*q+E+p*b=T^2*(1+B)+2*1+F+p*a) :
    (4*1*T^3*1+2*E+g*b)%4=(4*1*T^3*0+4*1+2*F+g*a+2)%4 := by
  have h : 4∣E ∧ 4∣F := by
    rcases side with ⟨he,hf⟩|⟨he,hf⟩ <;> rw [he,hf]
    · exact ⟨dvd_mul_of_dvd_left four _,dvd_zero _⟩
    exact ⟨dvd_zero _,dvd_mul_of_dvd_left four _⟩
  have md : p*b ≡ p*(a+2) [MOD 4] := by
    have po := Nat.odd_iff.mp op
    have part : T^2*q%4=T^2*(1+B)%4 := (eight.mul_left (T^2)).of_dvd (by decide : 4∣8)
    rw [Nat.ModEq,mul_add]
    omega
  have cut := Nat.ModEq.cancel_left_of_coprime ((Nat.coprime_two_left.mpr op).pow_left 2) md
  have hit : g*b%4=g*(a+2)%4 := cut.mul_left g
  rw [mul_add] at hit
  rw [show 4*1*T^3*1=4*T^3 by ring,mul_zero]
  omega

theorem rdk_lower (res : J%4=(W+2)%4) (four : 4∣V) :
    J^2+W^2 ≠ 2*J*W+4*T^5*V^2 := by
  have tab : ∀ j<8,∀ w<8,j%4=(w+2)%4 → (j^2+w^2)%8≠(2*j*w)%8 := by decide +kernel
  intro eq
  apply tab (J%8) (by omega) (W%8) (by omega) (by omega)
  have h : 8∣4*T^5*V^2 := by
    obtain ⟨v,hv⟩ := four
    exact ⟨8*T^5*v^2,by rw [hv];ring⟩
  have md : J^2+W^2 ≡ 2*J*W [MOD 8] := by
    rw [eq]
    simpa only [add_zero] using h.modEq_zero_nat.add_left (2*J*W)
  have j := Nat.mod_modEq J 8
  have w := Nat.mod_modEq W 8
  exact ((j.pow 2).add (w.pow 2)).trans (md.trans ((j.mul_left 2).mul w).symm)

theorem rdk_index (tp : 0<T) (bp : 0<B) (vl : V≤2*B)
    (el : E≤V*T) (fl : F≤V*T) (strict : 8*B<q) (ql : 8*q<p*V)
    (zero : a=0 ∨ b=0) (eq : T^2*q+E+p*b=T^2*(1+B)+2*B+F+p*a) :
    0<a ∧ b=0 ∧ 8*a<V*T^2 := by
  have sq : 2*T≤T^2+1 := by nlinarith only [sq_nonneg ((T:ℤ)-1)]
  have le : V*T≤B*T^2+B := by
    nlinarith only [Nat.mul_le_mul_left B sq,Nat.mul_le_mul_right T vl]
  have t2 : 0<T^2 := by positivity
  have big : T^2*(1+B)+2*B+F<T^2*q := by
    have b1 : 1≤B := bp
    have ht : 1≤T^2 := t2
    nlinarith only [fl,le,Nat.mul_le_mul_left B ht,Nat.mul_le_mul_right (T^2) b1,
      Nat.mul_lt_mul_of_pos_left strict t2,Nat.zero_le B]
  have ap : 0<a := by
    by_contra! no
    rw [show a=0 by omega,mul_zero] at eq
    omega
  have hb : b=0 := zero.resolve_left ap.ne'
  rw [hb,mul_zero] at eq
  have h : p*a≤T^2*q := by nlinarith only [eq,le,el,Nat.zero_le F,Nat.zero_le B,Nat.zero_le (T^2)]
  refine ⟨ap,hb,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a:=p)
  nlinarith only [h,Nat.mul_lt_mul_of_pos_right ql t2]

theorem rdk_at_one (side : (E=V*1 ∧ F=0) ∨ (E=0 ∧ F=V*1))
    (ap : 0<a) (cap : 8*a<V*1^2) :
    let J := 4*B*1^3*1+2*E+1*0
    let W := 4*B*1^3*0+4*B+2*F+1*a
    J^2+W^2 ≠ 2*J*W+4*1^5*V^2 := by
  intro J W
  have av : a<V := by simp only [one_pow,mul_one] at cap;omega
  have vp : 0<V := by omega
  have avp : 0<a*V := by positivity
  unfold J W
  rcases side with ⟨he,hf⟩|⟨he,hf⟩ <;> rw [he,hf]
  · apply ne_of_lt
    nlinarith only [Nat.mul_lt_mul_of_pos_left av ap,avp]
  apply ne_of_gt
  nlinarith only [avp,Nat.zero_le (a^2)]

theorem rdk_upper (tp : 4≤T) (gt : g≤2*T) (vl : V≤2*B) (fl : F≤V*T)
    (cap : 8*a<V*T^2) :
    4*B*T^3*0+4*B+2*F+g*a+V*T^3 < 4*B*T^3*1+2*E+g*b := by
  have poly : 4+4*T≤T^3 := by
    nlinarith only [Nat.mul_le_mul_right (T^2+4*T+4) tp,Nat.zero_le T]
  have power := Nat.mul_le_mul_left B poly
  have f := fl.trans (Nat.mul_le_mul_right T vl)
  have v := Nat.mul_le_mul_right (T^3) vl
  have a' := Nat.mul_lt_mul_of_pos_right cap (show 0<T by omega)
  have g' := Nat.mul_le_mul_right a gt
  nlinarith only [power,f,v,a',g',Nat.zero_le E,Nat.zero_le (g*b),Nat.zero_le (B*T^3)]

theorem rdk_above (tp : 4≤T) (hi : W+V*T^3<J) :
    2*J*W+4*T^5*V^2<J^2+W^2 := by
  have le : V*T^3<J-W := by omega
  have sq := Nat.pow_lt_pow_left le (by decide : (2:ℕ)≠0)
  have h : J-W+W=J := Nat.sub_add_cancel (by omega)
  nlinarith only [sq,Nat.mul_le_mul_right (T^5*V^2) tp,congrArg (· ^ 2) h,
    congrArg (fun z => 2*z*W) h]

theorem rdk_positive (op : Odd p) (og : g%2=1) (no : g≠3)
    (bp : 0<B) (vp : 0<V) (tt : T=2^(g/2)) (four : 4∣V) (vl : V≤2*B)
    (alt : C=1 ∨ C=B) (eight : q ≡ 1+B [MOD 8]) (strict : C=B → 8*B<q)
    (side : (E=V*T ∧ F=0) ∨ (E=0 ∧ F=V*T))
    (sign : (P=1 ∧ N=0) ∨ (P=0 ∧ N=1)) (ql : 8*q<p*V)
    (zero : a=0 ∨ b=0) (eq : T^2*q+E+p*b=T^2*(1+B)+2*C+F+p*a) :
    let J := 4*C*T^3*P+2*E+g*b
    let W := 4*C*T^3*N+4*C+2*F+g*a
    0<elmDistance (J^2+W^2+4*T^5*V^2*N) (2*J*W+4*T^5*V^2*P) := by
  intro J W
  have pt : 0<T := by rw [tt];positivity
  suffices J^2+W^2+4*T^5*V^2*N ≠ 2*J*W+4*T^5*V^2*P by unfold elmDistance;omega
  rcases sign with ⟨hp,hn⟩|⟨hp,hn⟩
  · rw [hp,hn,mul_zero,mul_one,add_zero]
    rcases alt with low|high
    · rw [low] at eq
      apply rdk_lower _ four
      unfold J W
      rw [low,hp,hn]
      exact rdk_lower_residue op og four eight side eq
    have el : E≤V*T := by omega
    have fl : F≤V*T := by omega
    rw [high] at eq
    obtain ⟨ap,hb,cap⟩ := rdk_index pt bp vl el fl (strict high) ql zero eq
    by_cases one : g=1
    · have unit : T=1 := by rw [tt,one];decide
      unfold J W
      rw [high,hp,hn,hb,unit,one]
      rw [unit] at side cap
      exact rdk_at_one side ap cap
    have tp : 4≤T := by
      rw [tt]
      exact Nat.pow_le_pow_right (by decide : 0<2) (show 2≤g/2 by omega)
    have gt : g≤2*T := by rw [tt];have := Nat.lt_two_pow_self (n:=g/2);omega
    apply (rdk_above tp _).ne'
    unfold W J
    rw [high,hp,hn]
    exact rdk_upper tp gt vl fl cap
  rw [hp,hn,mul_zero,mul_one,add_zero]
  have h : 0<4*T^5*V^2 := by positivity
  exact (show 2*J*W<J^2+W^2+4*T^5*V^2 by nlinarith only [sq_nonneg ((J:ℤ)-W),h]).ne'

#print axioms rdk_lower_residue
#print axioms rdk_lower
#print axioms rdk_index
#print axioms rdk_at_one
#print axioms rdk_upper
#print axioms rdk_above
#print axioms rdk_positive

end FiveSeedForest
