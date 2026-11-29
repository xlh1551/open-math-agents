import UnitaryPoolCheck
import UnitaryDivisorRectangle
namespace UnitaryPool

theorem covered (ps : List ℕ) (x y : ℕ) (all : survey ps x y=true)
    (S : Finset ℕ) (sub : S⊆ps.toFinset) :
    testPair (x*(∏ p∈S,(p+1))) (y*(∏ p∈S,p))=true := by
  induction ps generalizing x y S with
  | nil =>
    have empty : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun p mem => by simpa using sub mem)
    simpa [empty,survey] using all
  | cons q qs ih =>
    rw [survey,Bool.and_eq_true] at all
    by_cases mem : q∈S
    · have smaller : S.erase q⊆qs.toFinset := by
        intro p pm
        obtain ⟨ne,inside⟩ := Finset.mem_erase.mp pm
        simpa [ne] using sub inside
      have cert := ih (x*(q+1)) (y*q) all.2 (S.erase q) smaller
      rw [←Finset.mul_prod_erase S (fun p => p+1) mem,←Finset.mul_prod_erase S (fun p : ℕ => p) mem]
      simpa only [Nat.mul_assoc] using cert
    · apply ih x y all.1 S
      intro p inside
      have ne : p≠q := fun e => mem (e ▸ inside)
      simpa [ne] using sub inside

theorem test_sound {X Y m B : ℕ} (xp : 0<X) (yp : 0<Y) (mp : 0<m)
    (bp : 0<B) (odd : Odd B) (cop : B.Coprime Y)
    (bal : (2^m+1)*(B+1)*X=2*(2^m*B)*Y) (checked : testPair X Y=true) :
    knownValue (2^m*B*Y)=true := by
  let A := 2^m
  let K := 2*Y-X
  let u := K*A-X
  let num := X*(A+1)
  have ap : 0<A := by dsimp [A];positivity
  obtain ⟨_,w,v,wp,vp,uv,ka,kb⟩ := UnitaryFixedSupport.divisor_rectangle ap bp xp yp bal
  change K*A=w+X at ka
  have wu : u=w := by dsimp [u];omega
  have kp : K+X=2*Y := by
    have : 0<K := (UnitaryFixedSupport.divisor_rectangle ap bp xp yp bal).1;dsimp [K] at *;omega
  have bigE : u*B=num := by
    change (A+1)*(B+1)*X=2*(A*B)*Y at bal
    rw [wu]
    dsimp [num]
    nlinarith only [bal,congrArg (fun t : ℕ => t*B) ka,congrArg (fun t : ℕ => t*(A*B)) kp]
  have ud : u∣num := ⟨B,bigE.symm⟩
  have pos : 0<u := wu ▸ wp
  have div : num/u=B := by rw [←bigE,Nat.mul_div_cancel_left _ pos]
  obtain ⟨_,_,_,_,_,_,bound,_⟩ := UnitaryFixedSupport.enumerate_power_pairs ap bp xp yp bal
  rw [testPair,Bool.and_eq_true] at checked
  have maxA : 2^m<2^107 := bound.trans_lt (of_decide_eq_true checked.1)
  have mx : m<107 := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp maxA
  have row := List.all_eq_true.mp checked.2 (m-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel mp] at row
  change (if 0<u ∧ num%u=0 ∧ (num/u)%2=1 ∧ (num/u).gcd Y=1 then knownValue (A*(num/u)*Y) else true)=true at row
  rw [div,if_pos ⟨pos,Nat.mod_eq_zero_of_dvd ud,Nat.odd_iff.mp odd,cop⟩] at row
  exact row

end UnitaryPool
