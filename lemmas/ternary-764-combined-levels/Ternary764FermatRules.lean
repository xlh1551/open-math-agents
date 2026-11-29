import Ternary764Support
import FermatIndexClosure
open Finset FermatIndexClosure
namespace Ternary764

structure Forest (r : ℕ) (S : Finset ℕ) : Prop where
  root : ∀ {q : ℕ}, q.Prime → 3<q → q∣residue q r+1 → q∈S
  fixed : 41∈S
  fixed_not_child : ∀ {q : ℕ}, q∈S → ¬41∣q+1
  child : ∀ {p q : ℕ}, p∈S → q.Prime → 3<q → q∣p+1 → q∈S
  square : ∀ {p q : ℕ}, p∈S → q.Prime → 3<q → ¬q*q∣p+1
  unique : ∀ {u v q : ℕ}, u∈S → v∈S → q.Prime → 3<q → q∣u+1 → q∣v+1 → u=v

theorem completion_forest {t d k : ℕ} {S : Finset ℕ} (odd : Odd d)
    (H : Completion (2^(8*2^t*d)+1) k S) : Forest (t+3) S := by
  have f : 41∣3^764+1 := by decide +kernel
  have exp : 2^(t+3)=8*2^t := by rw [pow_add];ring
  have div := odd.nat_add_dvd_pow_add_pow (2^(2^(t+3))) 1
  rw [one_pow,←pow_mul,exp] at div
  constructor
  · intro q qp qb dd
    have root := hits.mpr dd
    rw [exp] at root
    exact binary_member H qp qb (root.trans div)
  · exact seed_member H (by norm_num) (by decide) f
  · intro q qm d
    exact child_not_seed H qm (by norm_num) (by decide) d f
  · exact fun pm qp big dv => child_member H pm qp big dv
  · intro p q pm qp qb dv
    exact no_square H qp qb ((dv.trans (Finset.dvd_prod_of_mem (fun a : ℕ => a+1) pm)).trans (dvd_mul_left ..))
  · exact fun um vm qp qb du dv => child_unique H um vm qp qb du dv
end Ternary764
