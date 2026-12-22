import OxalisTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

def OxalPair (C G P Q J : ℕ) : Prop :=
  if C=0 then Q=P+G*J else P+Q=G*J

structure OxalMod (C G : ℕ) : Prop where
  pos : 0<G
  even : 2∣G
  cop : Nat.Coprime 15 G
  row : C∈[0,16,32,64,128]
  reduce : C≠0 → G*C ≡ 2 [MOD 15]

theorem oxal_motion {P Q Z W J : ℕ} (h : OxalMod C G)
    (left : OxalNode G P Z) (right : OxalNode G Q W) (eq : OxalPair C G P Q J) :
    W/G%240=oxalNext C (Z/G%240) (J%16) := by
  unfold OxalPair at eq
  unfold oxalNext
  split at eq
  · rename_i zero
    rw [if_pos zero]
    have m := oxal_plus left right h.pos h.cop eq
    unfold Nat.ModEq at m
    omega
  rename_i nz
  rw [if_neg nz]
  obtain ⟨a,b⟩ := oxal_minus left right h.pos h.even eq
  have md := Nat.ModEq.cancel_left_of_coprime h.cop (a.trans (h.reduce nz).symm)
  have c : C%16=0 := by
    have := h.row
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this
    omega
  change W/G ≡ C+239-Z/G%240+15*(J%16) [MOD 240]
  apply (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 15 16)).mp
  unfold Nat.ModEq at md b ⊢
  constructor <;> omega

theorem oxal_path {P Q Z W J : ℕ} (h : OxalMod C G)
    (left : OxalNode G P Z) (right : OxalNode G Q W) (eq : OxalPair C G P Q J) :
    oxalNext C (Z/G%240) (J%16)∈oxalList := by
  rw [←oxal_motion h left right eq]
  exact right.bits

#print axioms oxal_motion
#print axioms oxal_path

end FiveSeedForest
