import BasilPointwise

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

open FiveNoFive FiveSuccessorCatalog
variable {S : Finset ℕ}

theorem cassia_index_residue (D : Data n S) (dvd : b∣padicValNat 2 n) : b%3≠2 := by
  intro bad
  obtain ⟨p,pr,pb,pm⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 b bad
  have := index_one_mod_six D pr (pb.trans dvd)
  omega

theorem cassia_seed (D : Data n S) (pp : p.Prime) (odd : p≠2)
    (dvd : p∣2^(padicValNat 2 n)+1) : p∣n :=
  to_n pp odd (dvd.trans (seed D))

theorem cassia_next (D : Data n S) (pp : p.Prime) (big : 79<p) (pn : p∣n)
    (qp : q.Prime) (q2 : q≠2) (dvd : q∣p+1) : q∣n := by
  have ns : p∉S := by
    intro pm
    rcases D.shape with eq|eq <;> rw [eq] at pm <;>
      simp only [mem_insert,mem_singleton] at pm <;> omega
  have sh := shift D (Nat.mem_primeFactors.mpr ⟨pp,pn,D.perfect.2.ne'⟩)
  rw [simple D pp (by omega) pn ns,pow_one,add_comm 1] at sh
  exact to_n qp q2 (dvd.trans sh)

#print axioms cassia_index_residue
#print axioms cassia_seed
#print axioms cassia_next

end FiveSeedForest
