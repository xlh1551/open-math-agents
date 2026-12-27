import AlchemillaPoint
import AlchemillaRecover

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {C J P X Y x m s E : ℕ} {c z w : ℕ×ℕ}

theorem alc_wire (pos : 0<P) (mem : z∈alcPairs P X Y J) (eq : alcNorm P X Y z=E) :
    AlcRep E (alcU P X z.1) (alcV P Y z.2) := by
  have co := (mem_filter.mp mem).2
  have low : 0<z.1 := (mem_Icc.mp (mem_product.mp (mem_filter.mp mem).1).1).1
  exact ⟨by unfold alcU; positivity,by unfold alcV; positivity,co,eq⟩

-- One bit per distinct prime divisor records whether a ratio agrees with a reference pair.
noncomputable def alcCode (E P X Y : ℕ) (c z : ℕ×ℕ) : Finset ℕ :=
  E.primeFactors.filter fun p =>
    alcU P X z.1*alcV P Y c.2 ≡ alcU P X c.1*alcV P Y z.2 [MOD p]

theorem alc_ident (pos : 0<P) (ep : 0<E)
    (rz : AlcRep E (alcU P X z.1) (alcV P Y z.2))
    (rt : AlcRep E (alcU P X w.1) (alcV P Y w.2))
    (rc : AlcRep E (alcU P X c.1) (alcV P Y c.2))
    (big : ∀ p : ℕ, p.Prime → p∣E → 3<p)
    (same : alcCode E P X Y c z=alcCode E P X Y c w) : z=w := by
  obtain ⟨u,v⟩ := alc_recover rz rt big (fun p pp dv => by
    have mem : p∈E.primeFactors := Nat.mem_primeFactors.mpr ⟨pp,dv,ep.ne'⟩
    apply alc_local rz rt rc pp dv
    have samep : p∈alcCode E P X Y c z ↔ p∈alcCode E P X Y c w := by rw [same]
    simpa only [alcCode,mem_filter,mem,true_and] using samep)
  unfold alcU at u
  unfold alcV at v
  apply Prod.ext
  · exact Nat.eq_of_mul_eq_mul_left pos (show P*z.1=P*w.1 by omega)
  · exact Nat.eq_of_mul_eq_mul_left pos (show P*z.2=P*w.2 by omega)

theorem alc_mass (ep : 0<E) (rough : ∀ p : ℕ, p.Prime → p∣E → x<p)
    (mass : 2^(256*(m+1))≤x) (upper : s<256*(m+1)*x) (cap : E≤2^s) :
    E.primeFactors.card≤x := by
  have q : 2^(256*(m+1)*E.primeFactors.card)≤2^s := calc
    _ = ∏ _p∈E.primeFactors, 2^(256*(m+1)) := by rw [prod_const,pow_mul]
    _ ≤ ∏ p∈E.primeFactors,p := prod_le_prod' fun p hp =>
      mass.trans (rough p (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hp).2.1).le
    _ ≤ E := Nat.le_of_dvd ep (Nat.prod_primeFactors_dvd E)
    _ ≤ _ := cap
  have le := (Nat.pow_le_pow_iff_right (by decide : 1<(2:ℕ))).mp q
  by_contra! bad
  have := Nat.mul_le_mul_left (256*(m+1)) bad.le
  omega

theorem alc_fiber (grid : AjgGrid C x P X Y) (large : 16≤x)
    (mass : 2^(256*(m+1))≤x) (upper : s<256*(m+1)*x)
    (cap : E≤2^s) (J : ℕ) :
    ((alcPairs P X Y J).filter fun z => alcNorm P X Y z=E).card≤2^x := by
  let S := (alcPairs P X Y J).filter fun z => alcNorm P X Y z=E
  change S.card≤2^x
  by_cases ex : S.Nonempty
  · obtain ⟨c,hc⟩ := ex
    obtain ⟨cm,ce⟩ := mem_filter.mp hc
    have low := grid.lower
    have pos : 0<P := by omega
    have rc := alc_wire pos cm ce
    have ep : 0<E := by
      rw [←rc.norm]
      have := Nat.mul_pos rc.up rc.vp
      omega
    have allp := (alc_point grid (by omega) cm).2.1
    rw [ce] at allp
    have rough := fun p pp dv => (allp p pp dv).1
    have card := alc_mass ep rough mass upper cap
    have big : ∀ p : ℕ, p.Prime → p∣E → 3<p := fun p pp dv =>
      lt_trans (by omega : 3<x) (rough p pp dv)
    have inj : S.card≤E.primeFactors.powerset.card := by
      apply card_le_card_of_injOn (alcCode E P X Y c)
      · intro z _
        exact mem_powerset.mpr (filter_subset _ _)
      intro z hz w hw same
      obtain ⟨mz,ez⟩ := mem_filter.mp hz
      obtain ⟨mw,ew⟩ := mem_filter.mp hw
      exact alc_ident pos ep (alc_wire pos mz ez) (alc_wire pos mw ew) rc big same
    rw [card_powerset] at inj
    exact inj.trans (Nat.pow_le_pow_right (by decide) card)
  · rw [Finset.not_nonempty_iff_eq_empty.mp ex,card_empty]
    exact Nat.zero_le _

#print axioms alc_wire
#print axioms alc_ident
#print axioms alc_mass
#print axioms alc_fiber

end FiveSeedForest
