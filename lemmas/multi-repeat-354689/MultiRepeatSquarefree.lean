import MultiRepeatMixed
namespace MultiRepeat

theorem half_order_iff {b p h : ℕ} (pp : p.Prime) (hs : 0<h) (ord : orderOf (b:ZMod p)=2*h) :
    p∣b^h+1 := by
  let : Fact p.Prime := ⟨pp⟩
  have sq : ((b:ZMod p)^h)^2=1 := by
    rw [←pow_mul,Nat.mul_comm h 2,←ord,pow_orderOf_eq_one]
  have none : (b:ZMod p)^h≠1 := by
    intro eq
    have d := orderOf_dvd_of_pow_eq_one eq
    rw [ord] at d
    have := Nat.le_of_dvd hs d
    omega
  rw [←ZMod.natCast_eq_zero_iff]
  push_cast
  rw [(sq_eq_one_iff.mp sq).resolve_left none,neg_add_cancel]

private theorem seed_lifts {b E m v : ℕ} (ov : Odd v) :
    b^(E*m)+1∣b^(E*(m*v))+1 := by
  rw [←Nat.mul_assoc,pow_mul (b:ℕ) (E*m) v]
  simpa only [one_pow] using ov.nat_add_dvd_pow_add_pow (b^(E*m)) 1

private theorem member_iff {q N : ℕ} : q∈oddTwos N ↔ q.Prime ∧ q≠2 ∧ q%3=2 ∧ q∣N ∧ N≠0 := by
  simp [oddTwos,Finset.mem_filter,Finset.mem_erase,Nat.mem_primeFactors,and_assoc,and_comm,and_left_comm]

/-- Finite chains use distinct prime factors of the odd multiplier. Thus a
squarefree odd multiplier can force arbitrarily many residue-two primes. -/
theorem squarefree_classes {b E p : ℕ} (hb : 4≤b) (ep : 0<E) (four : 4∣2*E)
    (pp : p.Prime) (p2 : p≠2) (p3 : p%3=2) (ord : orderOf (b:ZMod p)=2*E) (N : ℕ) :
    ∃ m r : ℕ, Odd m ∧ Squarefree m ∧ m.primeFactors.card=N ∧ r.Prime ∧ r≠2 ∧ r%3=2 ∧
      orderOf (b:ZMod r)=2*(E*m) ∧ (p∣m ∨ (N=0 ∧ r=p)) ∧
      m.primeFactors ⊆ oddTwos (b^(E*m)+1) := by
  induction N with
  | zero => exact ⟨1,p,by decide,by simp,by simp,pp,p2,p3,by simpa using ord,Or.inr ⟨rfl,rfl⟩,by simp⟩
  | succ N ih =>
    obtain ⟨m,r,om,sm,cm,rp,r2,r3,orr,anchor,sub⟩ := ih
    have mp : 0<m := by have := Nat.odd_iff.mp om;omega
    have hpos := Nat.mul_pos ep mp
    have kpos : 0<2*(E*m) := by omega
    have f4 : 4∣2*(E*m) := by rw [←Nat.mul_assoc];exact four.trans (dvd_mul_right ..)
    obtain ⟨q,qp,q2,q3,rq,qo,_⟩ := mixed_successor hb kpos f4 rp r2 r3 orr 0
    have qo' : orderOf (b:ZMod q)=2*(E*(m*r)) := by simpa only [Nat.zero_add,pow_one,Nat.mul_assoc] using qo
    have con := pred_multiple rp kpos orr
    have low := Nat.le_of_dvd (by have := rp.two_le;omega : 0<r-1) ((dvd_mul_left m E).trans ((dvd_mul_left ..).trans con))
    have nd : ¬r∣m := fun d => (by omega : ¬r≤m) (Nat.le_of_dvd mp d)
    have nin : r∉m.primeFactors := fun rm => nd (Nat.dvd_of_mem_primeFactors rm)
    have union : (m*r).primeFactors=insert r m.primeFactors := by
      simp [Nat.primeFactors_mul mp.ne' rp.ne_zero,rp.primeFactors]
    have mem : r∈oddTwos (b^(E*m)+1) := member_iff.mpr ⟨rp,r2,r3,half_order_iff rp hpos orr,Nat.succ_ne_zero _⟩
    have oddr := rp.odd_of_ne_two r2
    refine ⟨m*r,q,om.mul oddr,Nat.squarefree_mul_iff.mpr ⟨(rp.coprime_iff_not_dvd.mpr nd).symm,sm,rp.squarefree⟩,
      by rw [union,Finset.card_insert_of_notMem nin,cm],qp,q2,q3,qo',Or.inl (anchor.elim (fun pm => pm.trans (dvd_mul_right ..)) (fun eq => eq.2 ▸ dvd_mul_left ..)),?_⟩
    intro t tm
    rw [union,Finset.mem_insert] at tm
    have old := tm.elim (fun et => et ▸ mem) (fun h => sub h)
    obtain ⟨tp,t2,t3,td,_⟩ := member_iff.mp old
    exact member_iff.mpr ⟨tp,t2,t3,td.trans (seed_lifts oddr),Nat.succ_ne_zero _⟩

/-- Every odd multiple of the chosen squarefree multiplier supplies all N+1
repeat witnesses, even when the odd part has no repeated factor itself. -/
theorem many_repeated_classes {b E p : ℕ} (hb : 4≤b) (ep : 0<E) (four : 4∣2*E)
    (pp : p.Prime) (p2 : p≠2) (p3 : p%3=2) (ord : orderOf (b:ZMod p)=2*E) (N : ℕ) :
    ∃ m : ℕ, Odd m ∧ Squarefree m ∧ m.primeFactors.card=N ∧ (0<N → p∣m) ∧ ∀ v : ℕ, Odd v →
        N+1 ≤ (oddTwos (b^(E*(m*v))+1)).card := by
  obtain ⟨m,r,om,sm,cm,rp,r2,r3,ro,anchor,sub⟩ := squarefree_classes hb ep four pp p2 p3 ord N
  have mp : 0<m := by have := Nat.odd_iff.mp om;omega
  have he := Nat.mul_pos ep mp
  have con := pred_multiple rp (by omega : 0<2*(E*m)) ro
  have ml := Nat.le_of_dvd (by have := rp.two_le;omega : 0<r-1) ((dvd_mul_left m E).trans ((dvd_mul_left ..).trans con))
  have new : r∉m.primeFactors := fun rm => (by omega : ¬r≤m) (Nat.le_of_dvd mp (Nat.dvd_of_mem_primeFactors rm))
  have rm : r∈oddTwos (b^(E*m)+1) := member_iff.mpr ⟨rp,r2,r3,half_order_iff rp he ro,Nat.succ_ne_zero _⟩
  refine ⟨m,om,sm,cm,(fun hn => anchor.resolve_right (fun z => hn.ne' z.1)),?_⟩
  intro v ov
  rw [←cm,←Finset.card_insert_of_notMem new]
  apply Finset.card_le_card
  intro t tm
  have old := (Finset.mem_insert.mp tm).elim (fun et => et ▸ rm) (fun h => sub h)
  obtain ⟨tp,t2,t3,td,_⟩ := member_iff.mp old
  exact member_iff.mpr ⟨tp,t2,t3,td.trans (seed_lifts ov),Nat.succ_ne_zero _⟩

#print axioms squarefree_classes
#print axioms many_repeated_classes
end MultiRepeat
