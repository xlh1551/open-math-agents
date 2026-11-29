import FourEightBinaryBudget
namespace FourEightSupplier

/-- A prime power whose cofactor has two primes by the recursive residue test. -/
def recurring (d : ℕ) : Prop := ∃ r k : ℕ, ∃ u ∈ bonusRows, r.Prime ∧ d=r^(k+1) ∧
  r%u.period=u.residue ∧ u.period.totient∣k

noncomputable def recurringCount (n : ℕ) : ℕ := by
  classical
  let D := (n.factorization 5/4).divisors
  exact D.card+(D.filter recurring).card

theorem full_count {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4) :
    recurringCount n ≤ (oddSeedFactors n).card := by
  classical
  let e := n.factorization 5
  let t := e/4
  let S := oddSeedFactors n
  let f (p : ℕ) := orderOf (5:ZMod p)/8
  let fiber (d : ℕ) := S.filter (fun p => f p=d)
  have rem : e%8=4 := four
  have form : 2^2*t=e := by dsimp [t];norm_num;omega
  have odd : Odd t := Nat.odd_iff.mpr (by dsimp [t];omega)
  have sq : Squarefree (5^(2^2*t)+1) := by rw [form];exact squarefree_quinary h hs
  have inFiber {d p : ℕ} (pp : p.Prime) (p2 : p≠2) (sd : p∣1+5^e) (ord : orderOf (5:ZMod p)=8*d) : p∈fiber d := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_erase.mpr ⟨p2,Nat.mem_primeFactors.mpr ⟨pp,sd,by positivity⟩⟩,by dsimp [f];rw [ord];omega⟩
  have fromWitness {d p : ℕ} (w : dividesWithOrder n d p) (dp : 0<d) : p∈fiber d := by
    obtain ⟨pp,sd,_,ord⟩ := w
    have p2 : p≠2 := by
      intro eq;subst p
      have one : orderOf (5:ZMod 2)=1 := orderOf_eq_one_iff.mpr (by decide)
      omega
    exact inFiber pp p2 sd ord
  have cost (d : ℕ) (hd : d∈t.divisors) : 1+(if recurring d then 1 else 0)≤(fiber d).card := by
    have dt := Nat.dvd_of_mem_divisors hd
    split_ifs with ex
    · obtain ⟨r,k,u,mem,rp,eq,rr,kd⟩ := ex
      subst d
      obtain ⟨p,q,ne,a,b⟩ := totient_pair h hs four rp dt mem rr kd
      exact Finset.one_lt_card.mpr ⟨p,fromWitness a (pow_pos rp.pos _),q,fromWitness b (pow_pos rp.pos _),ne⟩
    · obtain ⟨p,pp,p2,div,ord⟩ := EvenFiveOrders.binomial_orders (b:=5) (r:=2) odd sq (Or.inr (by decide)) d dt
      rw [form,Nat.add_comm] at div
      exact Finset.card_pos.mpr ⟨p,inFiber pp p2 div ord⟩
  calc
    recurringCount n = ∑d∈t.divisors,(1+(if recurring d then 1 else 0)) := by
      change t.divisors.card+(t.divisors.filter recurring).card=_
      rw [Finset.sum_add_distrib,Finset.card_filter]
      simp only [Finset.sum_const,smul_eq_mul,mul_one]
    _ ≤ ∑d∈t.divisors,(fiber d).card := Finset.sum_le_sum cost
    _ = (S.filter (fun p => f p∈t.divisors)).card := Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ S.card := Finset.card_le_card (Finset.filter_subset ..)

theorem binary_exponent_bound {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (four : n.factorization 5%8=4) :
    recurringCount n+5≤padicValNat 2 n :=
  (Nat.add_le_add_right (full_count h hs four) 5).trans (reserve_five h hs four)

end FourEightSupplier
