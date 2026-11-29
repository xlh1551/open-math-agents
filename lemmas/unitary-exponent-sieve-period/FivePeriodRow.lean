import Mathlib.Data.Nat.Prime.Basic
namespace FiveLeafProduct
private def trial (n : ℕ) : Bool :=
  decide (2≤n) && (List.range (n.sqrt-1)).all (fun j => decide (¬j+2∣n))
private theorem trial_sound {n : ℕ} (h : trial n=true) : n.Prime := by
  rw [trial,Bool.and_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true h.1,?_⟩
  intro m lo hi
  have chk := of_decide_eq_true (List.all_eq_true.mp h.2 (m-2) (List.mem_range.mpr (by omega)))
  simpa only [Nat.sub_add_cancel lo] using chk
private def smallMultiple : ℕ := 7128865274665093053166384155714272920668358861885893040452001991154324087581111499476444151913871586911717817019575256512980264067621009251465871004305131072686268143200196609974862745937188343705015434452523739745298963145674982128236956232823794011068809262317708861979540791247754558049326475737829923352751796735248042463638051137034331214781746850878453485678021888075373249921995672056932029099390891687487672697950931603520000
set_option maxRecDepth 8192 in
private theorem divisors_ok : (List.range 999).all (fun j => decide (j+2∣smallMultiple))=true := by decide +kernel
def periodPrime (p : ℕ) : Bool := if p≤1000 then trial p else
  decide (p.sqrt≤1000 ∧ p.Coprime smallMultiple)
theorem periodPrime_sound {p : ℕ} (h : periodPrime p=true) : p.Prime := by
  unfold periodPrime at h
  split at h
  · exact trial_sound h
  · obtain ⟨root,co⟩ := of_decide_eq_true h
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
    intro j lo hi dj
    have cert := of_decide_eq_true (List.all_eq_true.mp divisors_ok (j-2) (List.mem_range.mpr (by omega)))
    have df : j∣smallMultiple := by simpa only [Nat.sub_add_cancel lo] using cert
    have one := Nat.dvd_gcd dj df
    rw [show p.gcd smallMultiple=1 from co] at one
    have := Nat.le_of_dvd (by decide : 0<1) one
    omega
def periodValid (r : ℕ×ℕ) : Bool := periodPrime r.1 && periodPrime r.2 &&
  decide (r.1%2=1 ∧ 5<r.2 ∧ r.2%12≠1 ∧ r.2∣2^(2*r.1)+1)
theorem periodValid_sound {r : ℕ×ℕ} (h : periodValid r=true) :
    r.1.Prime ∧ r.1%2=1 ∧ r.2.Prime ∧ 5<r.2 ∧ r.2%12≠1 ∧ r.2∣2^(2*r.1)+1 := by
  rw [periodValid,Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨odd,large,res,dv⟩ := of_decide_eq_true h.2
  exact ⟨periodPrime_sound h.1.1,odd,periodPrime_sound h.1.2,large,res,dv⟩
end FiveLeafProduct
