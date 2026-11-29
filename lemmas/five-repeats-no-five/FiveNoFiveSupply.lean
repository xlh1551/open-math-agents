import FiveNoFiveComponents
import FermatClosureLucas
namespace FiveNoFive
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul)

def ordinary (n : ℕ) (S : Finset ℕ) := n.primeFactors.filter (fun p => p≠2 ∧ p∉S)
def value (n p r : ℕ) := (1+p^n.factorization p).factorization r

theorem valuation_sum {n r : ℕ} {S : Finset ℕ} (D : Data n S) (rp : r.Prime) (r2 : r≠2) :
    ∑p∈n.primeFactors,value n p r=n.factorization r := by
  have F := congrArg (fun x : ℕ => x.factorization r) (prod_eq_two_mul D.perfect)
  rw [Nat.factorization_prod_apply (fun p _ => by positivity),
    Nat.factorization_mul (by decide) D.perfect.2.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (fun h => r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp h)),zero_add] at F
  exact F

theorem ordinary_supply {n r : ℕ} {S : Finset ℕ} (D : Data n S) (rm : r∈S)
    (rr : r%4=3) : ∑p∈ordinary n S,(p+1).factorization r=n.factorization r := by
  have ⟨rp,r2,_⟩ := (D.repeated r).mp rm
  rw [←valuation_sum D rp r2]
  calc ∑p∈ordinary n S,(p+1).factorization r = ∑p∈ordinary n S,value n p r := by
         apply Finset.sum_congr rfl
         intro p pm
         obtain ⟨mem,p2,ns⟩ := Finset.mem_filter.mp pm
         rw [value,simple D (Nat.prime_of_mem_primeFactors mem) p2 (Nat.dvd_of_mem_primeFactors mem) ns,pow_one,add_comm]
       _ = ∑p∈n.primeFactors,value n p r := by
         apply Finset.sum_subset (Finset.filter_subset _ _)
         intro p pm outside
         apply Nat.factorization_eq_zero_of_not_dvd
         intro dv
         by_cases two : p=2
         · subst p
           rw [Nat.factorization_def n Nat.prime_two,Nat.add_comm 1] at dv
           exact repeated_avoids_seed D rm dv
         · have ps : p∈S := by by_contra ns;exact outside (Finset.mem_filter.mpr ⟨pm,two,ns⟩)
           have := repeated_shift_source D ps rp r2 dv
           omega

theorem separated {n b c r : ℕ} {S : Finset ℕ} (D : Data n S)
    (bm : b∈n.primeFactors) (cm : c∈n.primeFactors) (bc : b≠c)
    (rp : r.Prime) (r2 : r≠2) (ns : r∉S) (bd : r∣1+b^n.factorization b)
    (cd : r∣1+c^n.factorization c) : False := by
  have rn := to_n rp r2 (bd.trans (shift D bm))
  have cap := valuation_sum D rp r2
  rw [simple D rp r2 rn ns] at cap
  have sub : ({b,c}:Finset ℕ)⊆n.primeFactors := by
    intro x xm
    rcases Finset.mem_insert.mp xm with rfl|rem
    · exact bm
    · exact (Finset.mem_singleton.mp rem) ▸ cm
  have bound := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p => value n p r) sub (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair bc,cap] at bound
  have bp : 0<value n b r := rp.factorization_pos_of_dvd (by dsimp;positivity) bd
  have cp : 0<value n c r := rp.factorization_pos_of_dvd (by dsimp;positivity) cd
  omega

def outside (p : ℕ) : Prop := p∉({11,17,19,41,53,79}:Finset ℕ)
instance (p : ℕ) : Decidable (outside p) := inferInstanceAs (Decidable (p∉({11,17,19,41,53,79}:Finset ℕ)))

theorem outside_actual {n p : ℕ} {S : Finset ℕ} (D : Data n S) (h : outside p) : p∉S := by
  unfold outside at h
  rcases D.shape with eq|eq <;> rw [eq] <;> simp only [Finset.mem_insert,Finset.mem_singleton] at * <;> tauto

theorem blocked_square {n p r : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime) (p2 : p≠2)
    (np : outside p) (pn : p∣n) (rp : r.Prime) (r2 : r≠2) (nr : outside r) (sq : r^2∣p+1) : False := by
  have pm := Nat.mem_primeFactors.mpr ⟨pp,pn,D.perfect.2.ne'⟩
  have sh := shift D pm
  rw [simple D pp p2 pn (outside_actual D np),pow_one,Nat.add_comm 1] at sh
  have cop := Nat.coprime_two_right.mpr (rp.odd_of_ne_two r2)
  exact outside_actual D nr ((D.repeated r).mpr ⟨rp,r2,(cop.pow_left 2).dvd_of_dvd_mul_left (sq.trans sh)⟩)

theorem fork_blocked {n b c r : ℕ} {S : Finset ℕ} (D : Data n S) (bp : b.Prime) (b2 : b≠2)
    (nb : outside b) (bn : b∣n) (cp : c.Prime) (c2 : c≠2) (nc : outside c) (cn : c∣n)
    (bc : b≠c) (rp : r.Prime) (r2 : r≠2) (nr : outside r) (bd : r∣b+1) (cd : r∣c+1) : False := by
  apply separated D (Nat.mem_primeFactors.mpr ⟨bp,bn,D.perfect.2.ne'⟩)
    (Nat.mem_primeFactors.mpr ⟨cp,cn,D.perfect.2.ne'⟩) bc rp r2 (outside_actual D nr)
  · simpa only [simple D bp b2 bn (outside_actual D nb),pow_one,Nat.add_comm 1] using bd
  · simpa only [simple D cp c2 cn (outside_actual D nc),pow_one,Nat.add_comm 1] using cd

theorem power_div {b k q fuel : ℕ} (qp : 0<q) (bd : k<2^fuel)
    (val : FermatIndexClosure.power b fuel k q=q-1) : q∣b^k+1 := by
  rw [FermatIndexClosure.power_eq bd] at val
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,val]
  by_cases one : q=1
  · simp [one]
  · rw [Nat.mod_eq_of_lt (by omega : 1<q),show q-1+1=q by omega,Nat.mod_self]

theorem binary_divisor_residue {n b : ℕ} {S : Finset ℕ} (D : Data n S)
    (bd : b∣2^(padicValNat 2 n)+1) : b%3≠2 := by
  intro br
  obtain ⟨p,pp,pb,pr⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 b br
  have rd := pb.trans bd
  have p2 : p≠2 := by
    rintro rfl
    have a := D.residue
    have ev := dvd_pow_self 2 (show padicValNat 2 n≠0 by omega)
    omega
  exact bad_residue D pp p2 pr (fun pm => repeated_avoids_seed D pm rd) (to_n pp p2 (rd.trans (seed D)))

theorem binary_lift {n d : ℕ} {S : Finset ℕ} (D : Data n S)
    (dm : d∣padicValNat 2 n) : 2^d+1∣2^(padicValNat 2 n)+1 := by
  obtain ⟨k,ex⟩ := dm
  have res := D.residue
  have odds : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have ok := odds.of_dvd_nat (show k∣padicValNat 2 n by rw [ex]; exact dvd_mul_left _ _)
  simpa only [←pow_mul,one_pow,←ex] using ok.nat_add_dvd_pow_add_pow (2^d) 1

end FiveNoFive
