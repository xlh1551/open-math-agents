import OncidiumDensity

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H K L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem prt_signed (md : x ≡ y [MOD p]) :
    ∃ a b : ℕ, (a=0 ∨ b=0) ∧ x+p*b=y+p*a := by
  rcases le_total x y with le|ge
  · obtain ⟨b,hb⟩ := (Nat.modEq_iff_dvd' le).mp md
    exact ⟨0,b,Or.inl rfl,by rw [mul_zero];omega⟩
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' ge).mp md.symm
  exact ⟨a,0,Or.inr rfl,by rw [mul_zero];omega⟩

theorem prt_nonzero (near : p<r) (op : Odd p) (gg : 6≤g) (eg : g%2=0) (ou : u%2=1)
    (alt : C=1 ∨ C=2^u) (small : 16*q^2<2^u*(p*r)) :
    let B := 2^u
    let T := 2^g
    let X := 2^(g/2+(u+3)/2)
    g*T*q+X*r*T+2*C*p ≠ g*T*(1+B)+2*C*r*T^2+p*X := by
  intro B T X
  rcases alt with low|high
  · rw [low]
    exact oncPrior_myrtle_lower (pow_dvd_pow 2 (show 2≤g by omega))
      (pow_dvd_pow 2 (show 2≤g/2+(u+3)/2 by omega)) op
  change C=B at high
  rw [high]
  have tp : 4≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤g by omega)
  have xt : X≤B*T := by
    unfold X B T
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have sq : X^2=8*B*T := by
    unfold X B T
    rw [←pow_mul,show (8:ℕ)=2^3 by decide,←pow_add,←pow_add]
    congr 1
    omega
  have qt : 4*g*q≤X*r := by
    have cap : p*r≤r^2 := by nlinarith only [Nat.mul_le_mul_right r near.le]
    have gs : g^2≤T := oncPrior_myrtle_g eg
    change 16*q^2<B*(p*r) at small
    have cmp := Nat.mul_le_mul gs small.le
    have second := Nat.mul_le_mul_left (T*B) cap
    have ref := congrArg (· * r^2) sq
    by_contra! no
    nlinarith only [cmp,second,ref,Nat.pow_lt_pow_left no (by decide : (2:ℕ)≠0),
      Nat.zero_le (T*B*r^2)]
  exact (oncPrior_myrtle_upper near.le (show 0<B by unfold B;positivity)
    (Nat.zero_lt_of_lt near) tp qt xt).ne

theorem prt_cancel (pp : 0<p) (md : L ≡ R [MOD p*r]) (ne : L≠R)
    (eq : L+p*w=R+p*l) : 0<elmDistance l w ∧ r∣elmDistance l w := by
  have cut := md.add_right (p*w)
  rw [eq] at cut
  have rel := Nat.ModEq.mul_left_cancel' pp.ne' (Nat.ModEq.add_left_cancel' R cut)
  have diff : l≠w := by
    intro h
    rw [h] at eq
    exact ne (Nat.add_right_cancel eq)
  exact ⟨by unfold elmDistance;omega,dvd_add rel.symm.dvd' rel.dvd'⟩

theorem prt_eliminate (pp : 0<p) (gap : r=p+g)
    (one : q+X ≡ 1+B+2*C*T [MOD p]) (two : T*q+X ≡ T*(1+B)+2*C [MOD r])
    (ne : g*T*q+X*r*T+2*C*p ≠ g*T*(1+B)+2*C*r*T^2+p*X)
    (eq : q+X+p*b=1+B+2*C*T+p*a) :
    let l := g*T*a+X*T+2*C
    let w := g*T*b+2*C*T^2+X
    0<elmDistance l w ∧ r∣elmDistance l w := by
  intro l w
  apply prt_cancel pp (oncPrior_myrtle_combine gap one two) ne
  unfold l w
  rw [gap]
  nlinarith only [congrArg (fun z => g*T*z) eq]

#print axioms prt_signed
#print axioms prt_nonzero
#print axioms prt_cancel
#print axioms prt_eliminate

end FiveSeedForest
