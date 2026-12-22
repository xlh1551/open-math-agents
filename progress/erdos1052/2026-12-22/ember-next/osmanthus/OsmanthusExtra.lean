import OsmanthusReduction

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ θ δ ξ η : ℤ}

theorem osmanthus_extra (dp : 0<D) (no : ¬D∣L) (yes : D∣L*C) :
    ∃ G T H : ℕ, 0<G ∧ 1<T ∧ D=G*T ∧ L=G*H ∧ T.Coprime H ∧ T∣C := by
  obtain ⟨G,T,H,gp,shape,eq,cop⟩ := osmanthus_ratio dp L
  have ne : T≠1 := by
    intro h
    apply no
    rw [shape,h,mul_one,eq]
    exact dvd_mul_right _ _
  have tp : 0<T := Nat.pos_of_mul_pos_left (shape ▸ dp : 0<G*T)
  rw [mul_comm L] at yes
  exact ⟨G,T,H,gp,by omega,shape,eq,cop,(osmanthus_scale gp shape eq cop C).mp yes⟩

theorem osmanthus_no (pp : p.Prime) (tp : p∣T) (cop : T.Coprime H) :
    ¬p∣H := by
  intro hit
  exact pp.not_dvd_one (by rw [←cop.gcd_eq_one];exact Nat.dvd_gcd tp hit)

theorem osmanthus_power (odd : Odd Q) (lp : 0<l) (base : Q∣2^l-1)
    (div : D∣Q^n) (shape : D=G*T) (gp : 0<G) (tp : 0<T) (dv : G∣2^l-1)
    (ip : 0 < i) (mul : T∣i) : D∣2^(l*i)-1 := by
  have src : D≠0 := by rw [shape];positivity
  have x0 : 2^l-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) lp.ne')
  have y0 : 2^(l*i)-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) (Nat.mul_pos lp ip).ne')
  have first := (Nat.factorization_le_iff_dvd gp.ne' x0).mpr dv
  have second := (Nat.factorization_le_iff_dvd tp.ne' ip.ne').mpr mul
  apply (Nat.factorization_le_iff_dvd src y0).mp
  intro r
  by_cases pr : r.Prime
  · by_cases hit : r∣D
    · let _ : Fact r.Prime := ⟨pr⟩
      have qr := pr.dvd_of_dvd_pow (hit.trans div)
      have aux := first r
      have more := second r
      rw [Nat.factorization_def _ pr,Nat.factorization_def _ pr] at aux more
      rw [Nat.factorization_def _ pr,Nat.factorization_def _ pr,
        tarragon_lift pr (tarragon_odd odd pr qr) lp (qr.trans base) ip,shape,
        padicValNat.mul gp.ne' tp.ne']
      exact Nat.add_le_add aux more
    rw [Nat.factorization_eq_zero_of_not_dvd hit]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ pr]
  exact Nat.zero_le _

#print axioms osmanthus_extra
#print axioms osmanthus_no
#print axioms osmanthus_power

end FiveSeedForest
