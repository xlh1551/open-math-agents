import MultiRepeatTowers
import MultiRepeatCatalog
import Mathlib.Data.Nat.Prime.Int
namespace MultiRepeat

def oddTwos (N : ℕ) := (N.primeFactors.erase 2).filter (fun q => q%3=2)

private theorem in_twos {q N : ℕ} : q∈oddTwos N ↔ q.Prime ∧ q≠2 ∧ q%3=2 ∧ q∣N ∧ N≠0 := by
  simp [oddTwos,Finset.mem_filter,Finset.mem_erase,Nat.mem_primeFactors,and_assoc,and_comm,and_left_comm]

private theorem lift_odd {x u d : ℕ} (odd : Odd u) (dv : d∣u) : x^d+1∣x^u+1 := by
  obtain ⟨v,rfl⟩ := dv
  have vo : Odd v := odd.of_dvd_nat (dvd_mul_left ..)
  simpa only [one_pow,←pow_mul] using vo.nat_add_dvd_pow_add_pow (x^d) 1

/-- Count the towers for every odd prime equal to 2 mod 3 in the base seed,
simultaneously. Two different prime powers label disjoint new witnesses. -/
theorem tower_budget {x u : ℕ} (xmod : x%3=1) (ou : Odd u) :
    (oddTwos (x+1)).card + ∑ p∈oddTwos (x+1), u.factorization p ≤ (oddTwos (x^u+1)).card := by
  classical
  let W := oddTwos (x+1)
  let T := oddTwos (x^u+1)
  let I := W.sigma (fun p => Finset.range (u.factorization p))
  have uz : u≠0 := by have := Nat.odd_iff.mp ou;omega
  have sub : W⊆T := by
    intro p pm
    obtain ⟨pp,p2,p3,pd,_⟩ := in_twos.mp pm
    exact in_twos.mpr ⟨pp,p2,p3,pd.trans (by simpa only [one_pow] using ou.nat_add_dvd_pow_add_pow x 1),Nat.succ_ne_zero _⟩
  have pick (v : Σ _ : ℕ, ℕ) (vm : v∈I) :
      ∃ q ∈ T \ W, orderOf (-(x:ZMod q))=v.1^(v.2+1) := by
    obtain ⟨pm,jm⟩ := Finset.mem_sigma.mp vm
    have j := Finset.mem_range.mp jm
    obtain ⟨pp,p2,p3,pd,_⟩ := in_twos.mp pm
    obtain ⟨q,qp,q2,q3,qd,_,ord⟩ := prime_tower xmod pp p2 p3 pd v.2
    have power : v.1^(v.2+1)∣u := (pp.pow_dvd_iff_le_factorization uz).2 j
    have high : 1<v.1^(v.2+1) := one_lt_pow₀ pp.one_lt (Nat.succ_ne_zero _)
    have nin : q∉W := by
      intro qm
      have old := base_order_one (in_twos.mp qm).2.2.2.1
      rw [ord] at old
      omega
    exact ⟨q,Finset.mem_sdiff.mpr ⟨in_twos.mpr ⟨qp,q2,q3,qd.trans (lift_odd ou power),Nat.succ_ne_zero _⟩,nin⟩,ord⟩
  let f (v : Σ _ : ℕ, ℕ) := if h : v∈I then (pick v h).choose else 0
  have spec (v : Σ _ : ℕ, ℕ) (vm : v∈I) : f v∈T \ W ∧ orderOf (-(x:ZMod (f v)))=v.1^(v.2+1) := by
    rw [show f v=(pick v vm).choose from dif_pos vm]
    exact (pick v vm).choose_spec
  have count : I.card ≤ (T \ W).card := by
    apply Finset.card_le_card_of_injOn f (fun v vm => (spec v vm).1)
    rintro ⟨p,i⟩ pi ⟨r,j⟩ rj eq
    have ord := (spec _ pi).2
    rw [eq,(spec _ rj).2] at ord
    have pp := (in_twos.mp (Finset.mem_sigma.mp pi).1).1
    have rp := (in_twos.mp (Finset.mem_sigma.mp rj).1).1
    obtain ⟨rfl,rfl⟩ := rp.pow_inj pp ord
    rfl
  have eq := Finset.card_sdiff_add_card_eq_card sub
  simp only [I,Finset.card_sigma,Finset.card_range] at count
  change W.card + ∑p∈W,u.factorization p ≤ T.card
  omega

/-- Transfer the simultaneous count into the repeated-prime set of the
actual unitary perfect number. -/
theorem repeat_budget {n s u : ℕ} {S : Finset ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (ev : ∀q∈n.primeFactors, q%3=2 → n.factorization q%2=0)
    (mem : 354689∈n.primeFactors) (hs : 0<s) (hu : Odd u) (ex : n.factorization 354689=2^s*u) :
    let x := 354689^(2^s)
    (oddTwos (x+1)).card + ∑p∈oddTwos (x+1),u.factorization p ≤
      (S.filter (fun q => q%3=2 ∧ q∣354689^(n.factorization 354689)+1)).card := by
  dsimp only
  have mod12 := base_mod hs
  refine (tower_budget (by omega : 354689^(2^s)%3=1) hu).trans (Finset.card_le_card ?_)
  intro q qm
  obtain ⟨pp,p2,p3,div,_⟩ := in_twos.mp qm
  rw [←pow_mul,←ex] at div
  exact Finset.mem_filter.mpr ⟨repeated h hS ev (source_mem h mem pp p2 div) p2 p3,p3,div⟩

#print axioms tower_budget
#print axioms repeat_budget
end MultiRepeat
