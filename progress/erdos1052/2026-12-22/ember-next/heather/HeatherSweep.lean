import HeatherFinite

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

variable {Q : ℕ}

theorem heather_forbid (bad : PoppyBad e d) (wide : 4112≤w)
    (pp : p.Prime) (op : p≠2) (oq : Q%2=1)
    (base : Q*F+1=2^l) (dvd : p∣Q) (nf : ¬p∣F) (sp : p≤257)
    (large : 1<Q) (fp : 1<F) (size : l*p≤4112)
    (inv : Q*d ≡ 1 [MOD 2^w]) : False := by
  obtain ⟨prime,_,big,_,fail,_⟩ := quill_facts bad
  have lg := crocus_log_le (show 524599≤e by
    by_contra! lt
    obtain ⟨n,S,D,free,rfl,no⟩ := bad
    exact (Nat.not_le.mpr no) (jasmine_pointwise D free lt))
  have bp := Nat.pow_le_pow_right (by decide : 0<2) (show 9≤bayHeight d by omega)
  have md : Q*(d-1+1) ≡ Q*0+1 [MOD 2^w] := by
    rw [Nat.sub_add_cancel prime.pos,mul_zero,zero_add]
    exact inv
  obtain ⟨i,_,hit⟩ := saffron_collision pp op (Nat.odd_iff.mpr oq) base dvd nf pp.not_dvd_one
    large fp (by omega) (size.trans wide) md
  exact saffron_avoid bad pp op (by omega) i hit

theorem heather_inverse (bad : PoppyBad e d) (eight : d%8=1) (legal : Ivy (d-1))
    (wide : 4112≤w) (bound : Q≤64801) (inv : Q*d ≡ 1 [MOD 2^w]) :
    Q=1 := by
  have eq : Q%8=1 := by
    have hit := inv.of_dvd (pow_dvd_pow 2 (by omega : 3≤w))
    change Q*d%8=1 at hit
    rwa [Nat.mul_mod,eight,mul_one,Nat.mod_mod] at hit
  rcases heather_finite eight legal wide eq bound inv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rfl
  · exact (heather_forbid (p:=17) (F:=15) (l:=8) bad wide (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) inv).elim
  · exact (heather_forbid (p:=257) (F:=255) (l:=16) bad wide (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) inv).elim
  · exact (heather_forbid (p:=7) (F:=15) (l:=12) bad wide (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) inv).elim
  · exact (heather_forbid (p:=17) (F:=4095) (l:=24) bad wide (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) inv).elim
  · exact (heather_forbid (p:=19) (F:=63) (l:=18) bad wide (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) inv).elim
  · exact (heather_forbid (p:=17) (F:=15) (l:=16) bad wide (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) inv).elim
  · exact (heather_forbid (p:=7) (F:=3615) (l:=24) bad wide (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) inv).elim
  · exact (heather_forbid (p:=31) (F:=7) (l:=15) bad wide (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) inv).elim

#print axioms heather_forbid
#print axioms heather_inverse

end FiveSeedForest
