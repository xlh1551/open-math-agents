import UnitaryTwoRows
namespace UnitaryPool.Two

/-- Soundness of the finite search with two arbitrary odd prime powers. -/
theorem test_sound {m B C b c j k X Y : ℕ} (mp : 0<m) (bc : B≤C)
    (bp : b.Prime) (b2 : b≠2) (cp : c.Prime) (c2 : c≠2)
    (jp : 0<j) (kp : 0<k) (bdef : B=b^j) (cdef : C=c^k)
    (bcp : B.Coprime Y) (ccp : C.Coprime (B*Y)) (xp : 0<X) (yp : 0<Y)
    (bal : (2^m+1)*(B+1)*(C+1)*X=2*(2^m*B*C)*Y) (checked : testTriple X Y=true) :
    knownValue (2^m*B*C*Y)=true := by
  let A := 2^m
  let T := (A+1)*X
  let H := 2*A*Y
  let K := H-T
  have ap : 0<A := by dsimp [A];positivity
  have bo : Odd B := bdef ▸ (bp.odd_of_ne_two b2).pow
  have co : Odd C := cdef ▸ (cp.odd_of_ne_two c2).pow
  have b1 : 1<B := bdef ▸ one_lt_pow₀ bp.one_lt jp.ne'
  have c1 := b1.trans_le bc
  have tpos : 0<T := by dsimp [T];positivity
  have eq : (B+1)*(C+1)*T=H*(B*C) := by
    change (A+1)*(B+1)*(C+1)*X=2*(A*B*C)*Y at bal
    simpa only [T,H,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using bal
  obtain ⟨gap,sm,upos,div⟩ := UnitaryFixedSupport.smaller_odd_block (by omega) (by omega) tpos bc eq
  have basegap : X<2*Y := by
    by_contra! bad
    have cap := Nat.mul_le_mul_right A bad
    dsimp [T,H] at gap
    nlinarith only [cap,gap,Nat.zero_le X]
  rw [testTriple,if_neg basegap.not_ge,Bool.and_eq_true] at checked
  have bound := UnitaryFixedSupport.triple_power_bound ap (by omega) (by omega) xp yp bal
  have mx := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (bound.trans_lt (of_decide_eq_true checked.1))
  have row := List.all_eq_true.mp checked.2 (m-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel mp] at row
  have parity : H%(4*X.gcd (2^110))=0 := Nat.mod_eq_zero_of_dvd (parity_gate bo co eq)
  have guard : ¬(K=0 ∨ H%(4*X.gcd (2^110))≠0) := by exact not_or.mpr ⟨(Nat.sub_pos_of_lt gap).ne',fun ne => ne parity⟩
  unfold testAt at row
  try dsimp only at row
  rw [if_neg guard] at row
  apply row_sound co c1 bcp ccp upos div
  have match_prime {p : ℕ} (mem : p∈hints X Y) : p=b ∨ p=c := by
    obtain ⟨pr,pl,pX,nY⟩ := hints_valid mem
    have pT := pX.trans (dvd_mul_left X (A+1))
    have divide := pT.trans (dvd_mul_left T ((B+1)*(C+1)))
    rw [eq] at divide
    rcases pr.dvd_mul.mp divide with ph|rest
    · rcases pr.dvd_mul.mp ph with pa|py
      · rcases pr.dvd_mul.mp pa with p2|pa
        · have := Nat.le_of_dvd (by decide : 0<2) p2;omega
        · have := Nat.le_of_dvd (by decide : 0<2) (pr.dvd_of_dvd_pow pa);omega
      · exact (nY py).elim
    · rcases pr.dvd_mul.mp rest with pb|pc
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq pr bp).mp (pr.dvd_of_dvd_pow (bdef ▸ pb)))
      · exact Or.inr ((Nat.prime_dvd_prime_iff_eq pr cp).mp (pr.dvd_of_dvd_pow (cdef ▸ pc)))
  cases hr : hints X Y with
  | nil => rw [hr] at row;exact short_sound bo b1 sm row
  | cons p ps =>
    cases ps with
    | nil => rw [hr] at row;exact short_sound bo b1 sm row
    | cons q qs =>
      rw [hr] at row
      change (_ && _ && _)=true at row
      rw [Bool.and_eq_true,Bool.and_eq_true] at row
      have pm : p∈hints X Y := hr ▸ List.mem_cons_self ..
      have qm : q∈hints X Y := hr ▸ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have nd : (hints X Y).Nodup := (by decide : availablePrimes.Nodup).filter _
      rw [hr] at nd
      have ne : p≠q := fun a => (List.nodup_cons.mp nd).1 (a ▸ List.mem_cons_self ..)
      have opts := match_prime pm
      have opts' := match_prime qm
      have cases : p=b ∨ q=b := by grind
      rcases cases with rfl|rfl
      · rw [bdef] at sm ⊢
        exact powers_sound (hints_valid pm).2.1 jp (of_decide_eq_true row.1.1) sm row.1.2
      · rw [bdef] at sm ⊢
        exact powers_sound (hints_valid qm).2.1 jp (of_decide_eq_true row.1.1) sm row.2

end UnitaryPool.Two
