import OrdinaryCanonicalSource
/- Exact extract of @tctx’s unique-root and disjoint-fibres theorems from Left to Solve PR #72340. -/
namespace OrdinaryDyadicReference
open Finset
open OriginalSupply (facts)
namespace Fixed257CanonicalFibre
private theorem unique_root {α : Type*} {R : α → α → Prop}
    (one : ∀ {x y z}, R x z → R y z → x=y)
    {r s : α} (rseed : ∀ x, ¬ R x r) (sseed : ∀ x, ¬ R x s)
    {p : α} (A : Relation.ReflTransGen R r p) (B : Relation.ReflTransGen R s p) : r=s := by
  induction A with
  | refl =>
    cases B with
    | refl => rfl
    | tail _ edge => exact (rseed _ edge).elim
  | tail _ edge ih =>
    cases B with
    | refl => exact (sseed _ edge).elim
    | tail prev edge' =>
      obtain rfl := one edge edge'
      exact ih prev

/-- Coprime factors of the binary seed give genuinely disjoint canonical
fibres: an ordinary vertex has a unique parent, and a binary root has none. -/
theorem disjoint {a e F G : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2 ∧ p≠257)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (dF : F∣2^a+1) (dG : G∣2^a+1) (cop : Nat.Coprime F G) :
    Disjoint (descendants P F) (descendants P G) := by
  classical
  let R := fun x y : ℕ => x∈P ∧ y∈P ∧ y∣x+1
  have hz : Nat.Prime 257 := by norm_num
  have core (q : ℕ) (hq : q.Prime) (hd : q∣257^e) : q∈({257}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  have primeP (p : ℕ) (hp : p∈P) : p.Prime ∧ p≠2 := ⟨(hP p hp).1,(hP p hp).2.1⟩
  have excl {p : ℕ} (hp : p∈P) : p∉({257}:Finset ℕ) := by simpa using (hP p hp).2.2
  obtain ⟨_,_,owned,noParent,_,_,_,_⟩ := facts primeP core bal
  have one {x y z : ℕ} (X : R x z) (Y : R y z) : x=y :=
    owned z (hP z X.2.1).1 (hP z X.2.1).2.1 (excl X.2.1) x X.1 y Y.1 X.2.2 Y.2.2
  have noroot {r : ℕ} (inP : r∈P) (root : r∣2^a+1) (x : ℕ) (edge : R x r) : False :=
    noParent r (hP r inP).1 (hP r inP).2.1 (excl inP) root x edge.1 edge.2.2
  apply Finset.disjoint_left.mpr
  intro p hF hG
  obtain ⟨_,r,hr,rf,pathF⟩ := Finset.mem_filter.mp hF
  obtain ⟨_,s,hs,sg,pathG⟩ := Finset.mem_filter.mp hG
  have same : r=s := unique_root (R:=R) one (noroot hr (rf.trans dF))
    (noroot hs (sg.trans dG)) pathF pathG
  subst s
  have common := Nat.dvd_gcd rf sg
  rw [cop.gcd_eq_one] at common
  exact (hP r hr).1.not_dvd_one common


end Fixed257CanonicalFibre
end OrdinaryDyadicReference
