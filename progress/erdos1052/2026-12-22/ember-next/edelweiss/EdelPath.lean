import EdelTable

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 20000

variable {A B C D E F G H L M N R U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

/-- A shortened step retains a child coprime to 7, 11 and 13. -/
inductive EdelPath : ℕ → Prop
  | base : EdelPath 1
  | step {p v x : ℕ} (link : p+1=2^v*x) (phase : v%4=1)
      (unit : EdelUnit x) (child : EdelPath x) : EdelPath p

theorem edel_unfold (H : EdelPath p) :
    ∃v x : ℕ,p+1=2^v*x ∧ v%4=1 ∧ EdelUnit x ∧ EdelPath x := by
  cases H with
  | base => exact ⟨1,1,rfl,rfl,by decide,EdelPath.base⟩
  | step link phase unit child => exact ⟨_,_,link,phase,unit,child⟩

theorem edel_state (H : EdelPath p) : EdelUnit ((p+1)%1001) := by
  obtain ⟨v,x,link,_,unit,_⟩ := edel_unfold H
  have avoid (r : ℕ) (pr : r.Prime) (ne : ¬r∣2) (nd : x%r≠0) (dv : r∣1001) :
      (p+1)%1001%r≠0 := by
    rw [Nat.mod_mod_of_dvd _ dv,link]
    intro eq
    rcases pr.dvd_mul.mp (Nat.dvd_of_mod_eq_zero eq) with l|r
    · exact ne (pr.dvd_of_dvd_pow l)
    exact nd (Nat.mod_eq_zero_of_dvd r)
  exact ⟨avoid 7 (by decide) (by decide) unit.1 (by decide),
    avoid 11 (by decide) (by decide) unit.2.1 (by decide),
    avoid 13 (by decide) (by decide) unit.2.2 (by decide)⟩

theorem edel_chain (F : NettleForest) (prime : ∀x∈F.nodes,Nat.Prime x)
    (path : ∀p∈F.nodes,(F.kids p).card≤1) (pm : p∈F.nodes) (p5 : p%5=1) :
    EdelPath p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    obtain ⟨v,x,link,lt,hx⟩ := nettle_step F path pm
    have choice : x%5=1 ∨ VioletForced x := by
      rcases hx with rfl|xm
      · exact Or.inl rfl
      exact (violet_phase F prime path xm).imp_left And.left
    obtain ⟨one,phase⟩ := wattle_back link (F.residue p pm) p5
      (hx.elim (fun eq => by rw [eq]) (F.residue x)) choice
    have child : EdelPath x := hx.elim (fun eq => eq.symm ▸ EdelPath.base) (fun xm => ih x lt xm one)
    have unit : EdelUnit x := by
      rcases hx with rfl|xm
      · decide
      have avoid (r : ℕ) (pr : r.Prime) (bad : r%3≠1 ∨ r%5≠1) : x%r≠0 := by
        intro z
        have eq := (Nat.prime_dvd_prime_iff_eq pr (prime x xm)).mp (Nat.dvd_of_mod_eq_zero z)
        subst r
        exact bad.elim (fun h => h (F.residue x xm)) (fun h => h one)
      exact ⟨avoid 7 (by decide) (by decide),avoid 11 (by decide) (by decide),
        avoid 13 (by decide) (by decide)⟩
    exact EdelPath.step link phase unit child

theorem edel_path (F : NettleForest) (prime : ∀x∈F.nodes,Nat.Prime x)
    (mm : m∈F.nodes) (single : ∀p∈F.leaves,p=m) (big : 1<F.value)
    (odd : Odd e) (dvd : F.value∣2^e+1) : EdelPath F.value := by
  obtain ⟨dm,path⟩ := nettle_path F mm single big
  rcases violet_phase F prime path dm with ok|no
  · exact edel_chain F prime path dm ok.1
  have := violet_eight (prime _ dm) (by have := F.residue _ dm;omega) odd dvd
  unfold VioletForced at no
  omega

#print axioms edel_unfold
#print axioms edel_state
#print axioms edel_chain
#print axioms edel_path

end FiveSeedForest
