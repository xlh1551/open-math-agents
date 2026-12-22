import AsterInitial

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog

noncomputable def asterWitnesses (E N Z : ℕ) : Finset ℕ :=
  (Ico E (E+N)).filter fun e => ∃ n S d, Data n S ∧ CamelliaFree n S d ∧
    e=padicValNat 2 n ∧ e+4-4*bayHeight d ≤ Z

theorem aster_force {Z : ℕ} (high : 252≤t) (cap : 2*Z≤t)
    (lo : 9*((2^(t/9))^2)^4*t≤e)
    (gap : e+4-4*h ≤ Z) : e+15 < 4*h+Nat.log 2 e := by
  have le : 2^((t/9)*2*4) ≤ e := by
    rw [pow_mul,pow_mul]
    have p : 0<t := by omega
    exact ((Nat.le_mul_of_pos_left _ (by decide : 0<9)).trans
      (Nat.le_mul_of_pos_right _ p)).trans lo
  have := Nat.le_log_of_pow_le (by decide : 1<2) le
  omega

theorem aster_witnesses {Z : ℕ} (E : ℕ) (high : 252≤t) (low : 2^t≤N)
    (zp : 0<Z) (cap : 2*Z≤t) :
    t^2*(asterWitnesses E N Z).card ≤ 6145*N*Z := by
  apply aster_factor (G:=Icc 0 Z) (fun _ h => (mem_Icc.mp h).2) zp
  apply aster_counted E (Icc 0 Z) high low (filter_subset _ _)
  intro e he lo
  obtain ⟨_,n,S,d,D,free,eq,small⟩ := mem_filter.mp he
  exact ⟨_,mem_Icc.mpr ⟨Nat.zero_le _,small⟩,d,⟨n,S,D,free,eq.symm,
    aster_force high cap lo small⟩,rfl⟩

theorem aster_witness_bound {Z : ℕ} (E : ℕ) (high : 252≤Nat.log 2 N)
    (zp : 0<Z) (cap : 2*Z≤Nat.log 2 N) :
    ∃ V : Finset ℕ, V ⊆ Ico E (E+N) ∧ (Nat.log 2 N)^2*V.card ≤ 6145*N*Z ∧
      ∀ {n d : ℕ} {S : Finset ℕ}, Data n S → CamelliaFree n S d →
        let e := padicValNat 2 n
        e∈Ico E (E+N) → e∉V → 4*bayHeight d+Z<e+4 := by
  have pos : N≠0 := by intro eq; simp [eq] at high
  refine ⟨asterWitnesses E N Z,filter_subset _ _,
    aster_witnesses E high (Nat.pow_log_le_self 2 pos) zp cap,?_⟩
  intro n d S D free e mem no
  by_contra! fail
  exact no (mem_filter.mpr ⟨mem,n,S,d,D,free,rfl,by omega⟩)

#print axioms aster_force
#print axioms aster_witnesses
#print axioms aster_witness_bound

end FiveSeedForest
