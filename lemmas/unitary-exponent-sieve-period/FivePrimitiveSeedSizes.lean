import FiveSupplierConsequences
import EvenFiveSeedSlices

namespace FiveLeafProduct
open EvenFiveSource
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5)

theorem squarefree_full_seeds {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) :
    Squarefree ((2^(padicValNat 2 n)+1)*(5^n.factorization 5+1)) := by
  have n5 := binary_divisor_obstruction (d:=5) (q:=41) h hs res big large (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  exact (EvenFiveOrders.squarefree_pair (j:=padicValNat 2 n) (k:=1) h hs (by simp) (by decide) (by omega)).1

private theorem three_off_exponents {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) :
    ¬3∣padicValNat 2 n ∧ ¬3∣n.factorization 5 := by
  obtain ⟨hP,_,E⟩ := setup h hs
  obtain ⟨_,_,s3,_,_,_,s7,_⟩ := facts hP (hK5 _) E
  have root := seed_thirteen res
  have mem := s7 13 (by decide) (by decide) (by decide) root
  constructor
  · intro dm
    have re := binary_residue_unconditional h hs res big large
    have eq : padicValNat 2 n=6*(2*(padicValNat 2 n/12)+1) := by omega
    have bin : 13∣2^(padicValNat 2 n)+1 := by
      rw [eq,pow_mul]
      exact (by decide : 13∣2^6+1).trans (by simpa only [one_pow] using
        (show Odd (2*(padicValNat 2 n/12)+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (2^6) 1)
    exact S_sq hP (hK5 _) E (by decide : Nat.Prime 13) (by decide) (by decide)
      ((Nat.mul_dvd_mul bin root).trans (dvd_mul_right _ _))
  · intro de
    have eq : n.factorization 5=6*(2*(n.factorization 5/12)+1) := by omega
    have seeded : 601∣1+5^n.factorization 5 := by
      rw [eq,pow_mul,Nat.add_comm]
      exact (by decide : 601∣5^6+1).trans (by simpa only [one_pow] using
        (show Odd (2*(n.factorization 5/12)+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (5^6) 1)
    have mem' := s7 601 (by norm_num) (by decide) (by decide) seeded
    have := s3 7 (by decide) (by decide) (by decide) 13 mem 601 mem' (by decide) (by decide)
    omega

private theorem order_size {b d p : ℕ} (pp : p.Prime) (od : orderOf (b:ZMod p)=4*d)
    (clr : p%12=1) (d3 : ¬3∣d) (dp : 1<d) : 12*d∣p-1 := by
  let : Fact p.Prime := ⟨pp⟩
  have nz : (b:ZMod p)≠0 := by intro z;rw [z,orderOf_zero] at od;omega
  have dv := ZMod.orderOf_dvd_card_sub_one nz
  rw [od] at dv
  obtain ⟨k,eq⟩ := dv
  have cp : Nat.Coprime 3 (4*d) := Nat.prime_three.coprime_iff_not_dvd.mpr (fun hd =>
    (Nat.prime_three.dvd_mul.mp hd).elim (by decide : ¬3∣4) d3)
  have kk := cp.dvd_of_dvd_mul_left (show 3∣(4*d)*k by rw [←eq];omega)
  obtain ⟨u,uk⟩ := kk
  exact ⟨u,by rw [eq,uk];ring⟩

/-- Every nontrivial odd-part divisor for either exponent forces a seed
prime at least 12d+1 with exact multiplicative order 4d in its own base. -/
theorem both_primitive_sizes {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5) (res : n.factorization 5%4=2)
    (big : 16≤padicValNat 2 n) (large : 16≤n.factorization 5) :
    ∀ b k : ℕ, ((b=2 ∧ k=padicValNat 2 n) ∨ (b=5 ∧ k=n.factorization 5)) →
      ∀ d : ℕ, 1<d → d∣k/2 → ∃ p : ℕ, p.Prime ∧ p∣b^k+1 ∧
        orderOf (b:ZMod p)=4*d ∧ 12*d∣p-1 ∧ 12*d+1≤p := by
  have mr := binary_residue_unconditional h hs res big large
  have pair := squarefree_full_seeds h hs res big large
  have thr := three_off_exponents h hs res big large
  intro b k cases d dl dv
  have kr : k%4=2 := cases.elim (fun z => z.2 ▸ mr) (fun z => z.2 ▸ res)
  have eq : 2^1*(k/2)=k := by omega
  have sq : Squarefree (b^(2^1*(k/2))+1) := by
    rw [eq]
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pair.squarefree_of_dvd (dvd_mul_right _ _)
    · exact pair.squarefree_of_dvd (dvd_mul_left _ _)
  have base : b^(2^1)=2 ∨ 4≤b^(2^1) := by rcases cases with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  obtain ⟨p,pp,p2,div,od⟩ := EvenFiveOrders.binomial_orders (b:=b) (r:=1) (u:=k/2)
    (Nat.odd_iff.mpr (by omega)) sq base d dv
  rw [eq] at div
  change orderOf (b:ZMod p)=4*d at od
  have p5 : p≠5 := by
    rintro rfl
    let : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    rcases cases with ⟨rfl,_⟩|⟨rfl,_⟩
    · change orderOf (2:ZMod 5)=4*d at od
      have sm := ZMod.orderOf_dvd_card_sub_one (by decide : (2:ZMod 5)≠0)
      rw [od] at sm;have := Nat.le_of_dvd (by decide : 0<5-1) sm;omega
    · change orderOf (5:ZMod 5)=4*d at od
      have eq5 : (5:ZMod 5)=0 := by decide
      rw [eq5,orderOf_zero] at od;omega
  have pr := seed_primes_one_mod_twelve h hs res big large pp p2 p5 (by
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Or.inl div
    · exact Or.inr div)
  have k3 : ¬3∣k := cases.elim (fun z => z.2 ▸ thr.1) (fun z => z.2 ▸ thr.2)
  have hk2 : k/2∣k := ⟨2,by rw [Nat.mul_comm (k/2)];exact eq.symm⟩
  have dk : d∣k := dv.trans hk2
  have witness := order_size pp od pr (fun d3 => k3 (d3.trans dk)) dl
  have ppos : 0<p-1 := by have := pp.two_le;omega
  exact ⟨p,pp,div,od,witness,by have := Nat.le_of_dvd ppos witness;omega⟩

end FiveLeafProduct
