import ImpatiensUpper

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem imp_gap {Q : ℤ} (op : Odd p) (qp : 0<q) (pos : 0<Q)
    (eight : q ≡ 1+2^u [MOD 8])
    (qm : Q ≡ 1+2^u [ZMOD 8]) (hit : (q:ℤ) ≡ Q [ZMOD p])
    (ne : (q:ℤ)≠Q) : 8*p<q ∨ (8:ℤ)*p<Q := by
  lift Q to ℕ using pos.le
  have cp : Nat.Coprime 8 p := (Nat.coprime_two_right.mpr op).symm.pow_left 3
  have same : Q ≡ 1+2^u [MOD 8] := Int.natCast_modEq_iff.mp (by push_cast;exact qm)
  have cmp := (Nat.modEq_and_modEq_iff_modEq_mul cp).mp
    ⟨eight.trans same.symm,Int.natCast_modEq_iff.mp hit⟩
  rcases lt_or_gt_of_ne (show q≠Q by omega) with lt|gt
  · right
    have le := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) cmp.dvd'
    omega
  have le := Nat.le_of_dvd (Nat.sub_pos_of_lt gt) cmp.symm.dvd'
  exact Or.inl (by omega)

theorem imp_data (bad : PoppyBad e d) (dv : p∣e) :
    Odd e ∧ Odd p ∧ 6≤e ∧ d ≡ 1 [MOD p] := by
  have big := (quill_facts bad).2.2.1
  obtain ⟨n,S,D,free,rfl,fail⟩ := bad
  have oe : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by
    have : padicValNat 2 n%6=1 := D.residue
    omega)
  obtain ⟨_,_,k⟩ := (camellia_residue D free).resolve_left fail.not_ge
  exact ⟨oe,oe.of_dvd_nat dv,by omega,((Nat.modEq_iff_dvd' free.1.le).mpr
    ((dv.trans (dvd_mul_left _ 120)).trans k)).symm⟩

#print axioms imp_gap
#print axioms imp_data

end FiveSeedForest
