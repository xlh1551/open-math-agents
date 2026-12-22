import LantanaCutoff

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem lantana_positive (H : LantanaBand d j a D k q)
    (P : LantanaPower t m v b C) (shape : q=C+2^m*(2^v-1)^2)
    (phase : (k+v+2)%4=t%4) :
    (k+2=t ∧ v%4=0 ∧ 1≤v ∧ v<b) ∨
    (k=t ∧ v%4=2 ∧ b<v ∧ m=0) := by
  obtain ⟨lo,hi⟩ := lantana_bound H
  have vp : 1≤v := by
    by_contra! no
    have total := P.total
    have big := P.big
    have bt := P.bt
    have side := P.side
    rw [P.cc,show t-b=0 by omega,show v=0 by omega] at shape
    simp at shape
    have p : 0<2^k := by positivity
    omega
  obtain ⟨lb,ub,two,three,one⟩ := lantana_plus P shape vp
  obtain ⟨more,less⟩ := lantana_cutoff P shape vp
  have kt : k<t+1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_succ'];omega
  have tk : t<k+4 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add 2 k 4]
    rw [pow_add] at hi
    omega
  rcases (show k=t ∨ k+1=t ∨ k+2=t ∨ k+3=t by omega) with rfl|eq|eq|eq
  · exact Or.inr ⟨rfl,by omega,more lo⟩
  · have l := three (by omega)
    rw [←eq,pow_succ'] at l ub
    exact False.elim (lantana_middle H (by omega) (by omega))
  · have comp := less (by rwa [←eq])
    have := P.odd
    exact Or.inl ⟨eq,by omega,by omega,by omega⟩
  have v1 : v=1 := by
    by_contra no
    have l := two (by omega)
    rw [←eq,pow_add] at l
    rw [pow_add] at hi
    omega
  have top := one v1
  rw [←eq,pow_add] at top lb
  exact False.elim (lantana_middle H (by omega) (by omega))

#print axioms lantana_positive

end FiveSeedForest
