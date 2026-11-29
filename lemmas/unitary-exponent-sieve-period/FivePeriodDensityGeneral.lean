import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.GCD.BigOperators
namespace FiveLeafProduct

private theorem totient_product (L : List ℕ) (hd : L.Nodup) (hp : ∀ p∈L, Nat.Prime p) :
    L.prod.totient=(L.map (fun p => p-1)).prod := by
  induction L with
  | nil => simp
  | cons p l ih =>
    obtain ⟨abs,hl⟩ := List.nodup_cons.mp hd
    have pr := hp p (by simp)
    have others (q : ℕ) (qm : q∈l) : q.Prime := hp q (by simp [qm])
    have co : p.Coprime l.prod := Nat.coprime_list_prod_right_iff.mpr (fun q qm =>
      (Nat.coprime_primes pr (others q qm)).mpr (fun eq => abs (eq ▸ qm)))
    simp only [List.prod_cons,List.map_cons,Nat.totient_mul co,Nat.totient_prime pr,ih hl others]

theorem gcd_from_exclusions (L : List ℕ) (m : ℕ) (mr : m%4=2)
    (no : ∀ p∈L, Nat.Prime p ∧ ¬p∣m) : (4*L.prod).gcd m=2 := by
  let u := m/2
  have eu : m=2*u := by dsimp [u];omega
  have odd : Odd u := Nat.odd_iff.mpr (by dsimp [u];omega)
  have co : L.prod.Coprime u := by
    apply Nat.coprime_list_prod_left_iff.mpr
    intro p pin
    obtain ⟨pr,off⟩ := no p pin
    apply pr.coprime_iff_not_dvd.mpr;intro div;apply off
    rw [eu];exact div.trans (dvd_mul_left u 2)
  have allco := (Nat.coprime_two_right.mpr odd).symm.mul_left co
  rw [eu,show 4*L.prod=2*(2*L.prod) by omega,Nat.gcd_mul_left,
    show (2*L.prod).gcd u=1 from allco,mul_one]

theorem period_count (a : ℕ) (L : List ℕ) (hd : (2::L).Nodup) (hp : ∀ p∈(2::L), Nat.Prime p) :
    ((Finset.Ico a (a+4*L.prod)).filter (fun m => (4*L.prod).gcd m=2)).card=
      ((2::L).map (fun p => p-1)).prod := by
  let P := 4*L.prod
  change ((Finset.Ico a (a+P)).filter (fun m => P.gcd m=2)).card=_
  have per : Function.Periodic (fun m => P.gcd m=2) P := by
    intro z;change (P.gcd (z+P)=2)=(P.gcd z=2);rw [Nat.gcd_add_self_right]
  rw [Nat.filter_Ico_card_eq_of_periodic a P _ per,Nat.count_eq_card_filter_range,
    ←Nat.totient_div_of_dvd (by dsimp [P];omega : 2∣P)]
  have eq : P/2=(2::L).prod := by simp only [P,List.prod_cons];omega
  rw [eq,totient_product _ hd hp]

end FiveLeafProduct
