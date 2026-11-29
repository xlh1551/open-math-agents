import FiveNoFiveSupply
namespace FiveNoFive

def Forbidden (q : ℕ) := ∀{n S}, Data n S → ¬q∣n
def BadLevel (b j : ℕ) := ∀{n S}, Data n S → b∈S → ∀u : ℕ, Odd u → n.factorization b≠2^j*u
def BadIndex (d : ℕ) := ∀{n S}, Data n S → ¬d∣padicValNat 2 n

theorem block_residue {q : ℕ} (qp : q.Prime) (q2 : q≠2) (r : q%3=2) (ns : outside q) : Forbidden q :=
  fun D => bad_residue D qp q2 r (outside_actual D ns)

theorem block_step {p q : ℕ} (pp : p.Prime) (p2 : p≠2) (ns : outside p)
    (qp : q.Prime) (q2 : q≠2) (dv : q∣p+1) (stop : Forbidden q) : Forbidden p :=
  fun D pn => stop D (ordinary_successor D pp p2 (outside_actual D ns) pn qp q2 dv)

theorem block_square {p r : ℕ} (pp : p.Prime) (p2 : p≠2) (np : outside p)
    (rp : r.Prime) (r2 : r≠2) (nr : outside r) (sq : r^2∣p+1) : Forbidden p :=
  fun D pn => blocked_square D pp p2 np pn rp r2 nr sq

theorem block_fork {p c r : ℕ} (pp : p.Prime) (p2 : p≠2) (np : outside p)
    (cp : c.Prime) (c2 : c≠2) (nc : outside c) (cd : c∣p+1) (pc : p≠c)
    (rp : r.Prime) (r2 : r≠2) (nr : outside r) (left : r∣p+1) (right : r∣c+1) : Forbidden p := by
  intro n S D pn
  exact fork_blocked D pp p2 np pn cp c2 nc (ordinary_successor D pp p2 (outside_actual D np) pn cp c2 cd)
    pc rp r2 nr left right

theorem badLevel {b j q : ℕ} (qp : q.Prime) (q2 : q≠2) (dv : q∣b^(2^j)+1)
    (stop : Forbidden q) : BadLevel b j :=
  fun D bm _u ou ex => stop D (odd_layer D (mem_of_repeated D bm) qp q2 dv ex ou)

theorem badIndex {d q : ℕ} (qp : q.Prime) (q2 : q≠2) (dv : q∣2^d+1)
    (stop : Forbidden q) : BadIndex d :=
  fun D dm => stop D (to_n qp q2 ((dv.trans (binary_lift D dm)).trans (seed D)))

theorem badIndex_divisor {d v : ℕ} (r : v%3=2) (dv : v∣2^d+1) : BadIndex d :=
  fun D dm => binary_divisor_residue D (dv.trans (binary_lift D dm)) r

end FiveNoFive
