import OsmanthusExtra

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {P α β γ θ δ ξ η : ℤ}

theorem osmanthus_val (odd : Odd Q) (lp : 0<l) (base : Q∣2^l-1)
    (div : D∣Q^n) (shape : D=G*T) (eq : 2^l-1=G*H) (cop : T.Coprime H)
    (pp : p.Prime) (hit : p∣T) (ip : 0 < i) :
    padicValNat p (2^(l*i)-1)=padicValNat p G+padicValNat p i := by
  let _ : Fact p.Prime := ⟨pp⟩
  have pd : p∣D := shape.symm ▸ (dvd_mul_of_dvd_right hit G)
  have pq := pp.dvd_of_dvd_pow (pd.trans div)
  have high := one_lt_pow₀ (by decide : (1:ℕ)<2) lp.ne'
  have pos : 0<G*H := by omega
  rw [tarragon_lift pp (tarragon_odd odd pp pq) lp (pq.trans base) ip,eq,
    padicValNat.mul (Nat.pos_of_mul_pos_right pos).ne' (Nat.pos_of_mul_pos_left pos).ne',
    padicValNat.eq_zero_of_not_dvd (osmanthus_no pp hit cop),add_zero]

theorem osmanthus_order (odd : Odd Q) (lp : 0<l) (base : Q∣2^l-1)
    (div : D∣Q^n) (shape : D=G*T) (gp : 0<G) (tp : 0<T)
    (eq : 2^l-1=G*H) (cop : T.Coprime H) (ip : 0 < i) :
    D∣2^(l*i)-1 ↔ T∣i := by
  refine ⟨?_,osmanthus_power odd lp base div shape gp tp ⟨H,eq⟩ ip⟩
  intro dv
  have dp : D≠0 := by rw [shape];positivity
  have y0 : 2^(l*i)-1≠0 := Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide) (Nat.mul_pos lp ip).ne')
  have vals := (Nat.factorization_le_iff_dvd dp y0).mpr dv
  apply (Nat.factorization_le_iff_dvd tp.ne' ip.ne').mp
  intro p
  by_cases pp : p.Prime
  · by_cases hit : p∣T
    · let _ : Fact p.Prime := ⟨pp⟩
      have le := vals p
      rw [Nat.factorization_def _ pp,Nat.factorization_def _ pp,
        osmanthus_val odd lp base div shape eq cop pp hit ip,shape,
        padicValNat.mul gp.ne' tp.ne'] at le
      rw [Nat.factorization_def _ pp,Nat.factorization_def _ pp]
      omega
    rw [Nat.factorization_eq_zero_of_not_dvd hit]
    exact Nat.zero_le _
  rw [Nat.factorization_eq_zero_of_not_prime _ pp]
  exact Nat.zero_le _

#print axioms osmanthus_val
#print axioms osmanthus_order

end FiveSeedForest
