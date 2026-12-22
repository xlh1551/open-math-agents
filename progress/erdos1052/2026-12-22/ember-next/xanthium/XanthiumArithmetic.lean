import XanthiumRecord

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ} {α β γ δ ξ η : ℤ} {f g' : ℕ → ℤ}

theorem xanthium_rearrange (le : a≤u) (low : a≤D*(u-a)+C) (short : u≤s+b) :
    (D+1)*a≤D*s+(D*b+C) := by
  have step := Nat.mul_le_mul_left D short
  rw [mul_add] at step
  have link : D*(u-a)+D*a=D*u := by rw [←mul_add,Nat.sub_add_cancel le]
  rw [Nat.succ_mul]
  omega

theorem xanthium_below (B b : ℕ) :
    ∃ D C : ℕ, ∀ (e d a c : ℕ), PoppyBad e d → e.Prime → e≤2*bayWidth d+Nat.log 2 e+b →
      c≤B → 2^a∣e+c → (D+1)*a≤D*Nat.log 2 e+C := by
  let P := (B+1)*2^(b+1)+3
  obtain ⟨D,K,uniform⟩ := wisteria_uniform P
  let T := B+1+8*P+6*(D+1)
  let R := 2*D+1
  let C := R*b+(2*D*(P+3)+2*K+3)
  refine ⟨R,(R+1)*T+C,?_⟩
  intro e d a c bad ep narrow cm dv
  by_cases large : T≤a
  · obtain ⟨A,f⟩ := dv
    have amp : 1≤A := by
      by_contra! h
      rw [show A=0 by omega,mul_zero] at f
      have := ep.pos
      omega
    rw [mul_comm] at f
    have short : e-2*bayWidth d≤Nat.log 2 e+b := by omega
    have save := bad
    obtain ⟨n,S,E,free,rfl,fail⟩ := bad
    obtain ⟨m,q,k,H⟩ := ginger_data E free ep fail
    obtain ⟨lo,le⟩ := xanthium_record save H E.residue short f cm amp rfl large uniform
    have hit := xanthium_rearrange le lo short
    apply hit.trans
    exact Nat.add_le_add_left (Nat.le_add_left _ _) _
  have := Nat.mul_le_mul_left (R+1) (show a≤T by omega)
  exact this.trans (by omega)

#print axioms xanthium_rearrange
#print axioms xanthium_below

end FiveSeedForest
