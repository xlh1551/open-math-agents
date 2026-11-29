import OddBinaryRootClasses
namespace OddBinaryIndices
open OddBinarySources FermatSquarefree Polynomial

theorem prime_block_divisor {r q : ℕ} (rp : r.Prime) (rl : 2<r) (qp : q.Prime)
    (other : q≠3) (dv : q∣2^r+1) : q∣block r := by
  let : Fact q.Prime := ⟨qp⟩
  have nd : ¬r∣2 := fun d => by have := Nat.le_of_dvd (by decide : 0<2) d;omega
  have ev := congrArg (fun f : (ZMod q)[X] => f.eval 2)
    (cyclotomic_expand_eq_cyclotomic_mul (n:=2) rp nd (ZMod q))
  simp only [expand_eval,eval_mul,cyclotomic_two,eval_add,eval_X,eval_one] at ev
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr dv
  push_cast at z
  have three : (3:ZMod q)≠0 := fun eq => other ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp
    ((ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using eq)))
  have prod : (block r:ZMod q)*(3:ZMod q)=0 := by
    rw [block_cast]
    linear_combination z-ev
  exact (ZMod.natCast_eq_zero_iff _ _).mp ((mul_eq_zero.mp prod).resolve_right three)

private def cofactor : ℕ := (2^80923+1)/(3*1942153)
private theorem cofactor_dvd : cofactor∣2^80923+1 := by
  exact ⟨3*1942153,by decide +kernel⟩
private theorem cofactor_spec : 1<cofactor ∧ ¬3∣cofactor ∧ ¬1942153∣cofactor ∧
    cofactor%8=3 ∧ cofactor%5=1 := by decide +kernel

theorem exceptional_pair {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (mo : Odd (padicValNat 2 n))
    (dv : 80923∣padicValNat 2 n) :
    ∃ p q : ℕ, p≠q ∧ p.Prime ∧ q.Prime ∧ p≠1942153 ∧ q≠1942153 ∧
      p∣2^(padicValNat 2 n)+1 ∧ q∣2^(padicValNat 2 n)+1 ∧
      orderOf (2:ZMod p)=2*80923 ∧ orderOf (2:ZMod q)=2*80923 := by
  have C := odd_core h hs mo
  obtain ⟨big,no3,noEx,eight,five⟩ := cofactor_spec
  have rp : Nat.Prime 80923 := by norm_num
  have inSeed := cofactor_dvd.trans (OddFiveSeeds.odd_divisor_seed (b:=2) mo dv)
  have sq := C.square.squarefree_of_dvd inSeed
  have blockOf {p : ℕ} (pp : p.Prime) (pc : p∣cofactor) : p∣block 80923 :=
    prime_block_divisor rp (by decide) pp (fun eq => no3 (eq ▸ pc)) (pc.trans cofactor_dvd)
  have comp : ¬cofactor.Prime := by
    intro pr
    rcases (C.classes (by decide : 1<80923) dv pr (blockOf pr (dvd_refl _))).2 with one|nineteen
    · omega
    · omega
  obtain ⟨p,pp,pc⟩ := Nat.exists_prime_and_dvd big.ne'
  obtain ⟨t,eq⟩ := pc
  have gt : 1<t := by
    by_contra! bad
    rcases (show t=0 ∨ t=1 by omega) with a|a
    · rw [a,mul_zero] at eq;omega
    · rw [a,mul_one] at eq;exact comp (eq ▸ pp)
  obtain ⟨q,qp,qt⟩ := Nat.exists_prime_and_dvd gt.ne'
  have pc : p∣cofactor := ⟨t,eq⟩
  have qc := qt.trans (eq ▸ dvd_mul_left t p : t∣cofactor)
  have diff : p≠q := by
    rintro rfl
    exact (Nat.squarefree_iff_prime_squarefree.mp sq _ pp) (eq ▸ Nat.mul_dvd_mul_left p qt)
  exact ⟨p,q,diff,pp,qp,fun e => noEx (e ▸ pc),fun e => noEx (e ▸ qc),pc.trans inSeed,qc.trans inSeed,
    block_order pp (blockOf pp pc) dv mo C.square,block_order qp (blockOf qp qc) dv mo C.square⟩
end OddBinaryIndices
