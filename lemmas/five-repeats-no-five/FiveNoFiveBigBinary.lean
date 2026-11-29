import FiveNoFiveBillionOrders
namespace FiveNoFive
open Finset FermatSquarefree

private def slotList (t : ℕ) := (List.range 235).filter fun k =>
  let q := 6*t*k+1
  decide ((q%8=1 ∨ q%8=3) ∧ q%5≠0 ∧ q%5≠4)
private def slots (t : ℕ) := (slotList t).toFinset

private def slotPass (t : ℕ) := t%2==0 || t%5==0 || decide ((slotList t).length≤72)

private theorem checkSlot0 : slotPass 0=true := by decide +kernel
private theorem checkSlot1 : slotPass 1=true := by decide +kernel
private theorem checkSlot2 : slotPass 2=true := by decide +kernel
private theorem checkSlot3 : slotPass 3=true := by decide +kernel
private theorem checkSlot4 : slotPass 4=true := by decide +kernel
private theorem checkSlot5 : slotPass 5=true := by decide +kernel
private theorem checkSlot6 : slotPass 6=true := by decide +kernel
private theorem checkSlot7 : slotPass 7=true := by decide +kernel
private theorem checkSlot8 : slotPass 8=true := by decide +kernel
private theorem checkSlot9 : slotPass 9=true := by decide +kernel
private theorem checkSlot10 : slotPass 10=true := by decide +kernel
private theorem checkSlot11 : slotPass 11=true := by decide +kernel
private theorem checkSlot12 : slotPass 12=true := by decide +kernel
private theorem checkSlot13 : slotPass 13=true := by decide +kernel
private theorem checkSlot14 : slotPass 14=true := by decide +kernel
private theorem checkSlot15 : slotPass 15=true := by decide +kernel
private theorem checkSlot16 : slotPass 16=true := by decide +kernel
private theorem checkSlot17 : slotPass 17=true := by decide +kernel
private theorem checkSlot18 : slotPass 18=true := by decide +kernel
private theorem checkSlot19 : slotPass 19=true := by decide +kernel
private theorem checkSlot20 : slotPass 20=true := by decide +kernel
private theorem checkSlot21 : slotPass 21=true := by decide +kernel
private theorem checkSlot22 : slotPass 22=true := by decide +kernel
private theorem checkSlot23 : slotPass 23=true := by decide +kernel
private theorem checkSlot24 : slotPass 24=true := by decide +kernel
private theorem checkSlot25 : slotPass 25=true := by decide +kernel
private theorem checkSlot26 : slotPass 26=true := by decide +kernel
private theorem checkSlot27 : slotPass 27=true := by decide +kernel
private theorem checkSlot28 : slotPass 28=true := by decide +kernel
private theorem checkSlot29 : slotPass 29=true := by decide +kernel
private theorem checkSlot30 : slotPass 30=true := by decide +kernel
private theorem checkSlot31 : slotPass 31=true := by decide +kernel
private theorem checkSlot32 : slotPass 32=true := by decide +kernel
private theorem checkSlot33 : slotPass 33=true := by decide +kernel
private theorem checkSlot34 : slotPass 34=true := by decide +kernel
private theorem checkSlot35 : slotPass 35=true := by decide +kernel
private theorem checkSlot36 : slotPass 36=true := by decide +kernel
private theorem checkSlot37 : slotPass 37=true := by decide +kernel
private theorem checkSlot38 : slotPass 38=true := by decide +kernel
private theorem checkSlot39 : slotPass 39=true := by decide +kernel

private theorem counts (t : Fin 40) (odd : t.val%2=1) (five : t.val%5≠0) : (slots t.val).card≤72 := by
  have ck : (List.range 40).all slotPass = true := by
    rw [show List.range 40=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39] by decide]
    simp only [List.all_cons,List.all_nil,Bool.true_and,checkSlot0,checkSlot1,checkSlot2,checkSlot3,checkSlot4,checkSlot5,checkSlot6,checkSlot7,checkSlot8,checkSlot9,checkSlot10,checkSlot11,checkSlot12,checkSlot13,checkSlot14,checkSlot15,checkSlot16,checkSlot17,checkSlot18,checkSlot19,checkSlot20,checkSlot21,checkSlot22,checkSlot23,checkSlot24,checkSlot25,checkSlot26,checkSlot27,checkSlot28,checkSlot29,checkSlot30,checkSlot31,checkSlot32,checkSlot33,checkSlot34,checkSlot35,checkSlot36,checkSlot37,checkSlot38,checkSlot39]
  have h := List.all_eq_true.mp ck t.val (List.mem_range.mpr t.isLt)
  have bound : (slotList t.val).length≤72 := by simpa [slotPass,odd,five] using h
  exact (List.toFinset_card_le _).trans bound

theorem prime_index_large_binary {n p : ℕ} {S : Finset ℕ} (D : Data n S) (pp : p.Prime)
    (pa : p∣padicValNat 2 n) (p7 : p≠7) :
    ∃q∈ordinary n S, 2500000<q ∧ q∣2^(padicValNat 2 n)+1 ∧ orderOf (2:ZMod q)=2*p := by
  let B := block p
  have p6 := index_one_mod_six D pp pa
  have p0 := pp.two_le
  have hi : 1777≤p := by
    by_contra! lo
    rcases middle_prime_index D pp pa (by omega) with e|e <;> omega
  have res := D.residue
  have od : Odd (padicValNat 2 n) := Nat.odd_iff.mpr (by omega)
  have seedDv : B∣2^(padicValNat 2 n)+1 := (block_dvd pp.pos).trans (binary_lift D pa)
  have props (q : ℕ) (h : q∈B.primeFactors) :
      q∈ordinary n S ∧ q∣2^(padicValNat 2 n)+1 ∧ orderOf (2:ZMod q)=2*p ∧
      6*p∣q-1 ∧ (q%8=1 ∨ q%8=3) ∧ q%5≠0 ∧ q%5≠4 := by
    obtain ⟨qp,div,_⟩ := Nat.mem_primeFactors.mp h
    have hit := div.trans seedDv
    have q2 : q≠2 := by rintro rfl;have := dvd_pow_self 2 (show padicValNat 2 n≠0 by omega);omega
    have ord := block_order qp div pa od (seed_squarefree D)
    have qn := to_n qp q2 (hit.trans (seed D))
    have ns := fun qs => repeated_avoids_seed D qs hit
    have pm := Nat.mem_primeFactors.mpr ⟨qp,qn,D.perfect.2.ne'⟩
    have oq : q∈ordinary n S := mem_filter.mpr ⟨pm,q2,ns⟩
    have pred := MultiRepeat.pred_multiple qp (show 0<2*p by omega) ord
    have q3 : q≠3 := by
      rintro rfl
      have := Nat.le_of_dvd (by decide : 0<3-1) pred
      omega
    have no3 : ¬3∣q := fun d => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp d).symm
    have r3 := D.simpleResidue q pm q2 (simple D qp q2 qn ns)
    have g := qp.two_le
    have d3 : 3∣q-1 := by omega
    have c3p : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three pp).mpr (by omega)
    have joint := ((by decide : Nat.Coprime 3 2).mul_right c3p).mul_dvd_of_dvd_of_dvd d3 pred
    have q5 : q%5≠0 := fun h => D.noFive ((Nat.dvd_of_mod_eq_zero h).trans qn)
    refine ⟨oq,hit,ord,by simpa only [←Nat.mul_assoc] using joint,
      binary_source_mod_eight qp q2 od (by simpa only [Nat.add_comm 1] using hit),q5,?_⟩
    exact fun h => D.noFive (ordinary_successor D qp q2 ns qn Nat.prime_five (by decide) (by omega))
  by_contra! fail
  have upper (q : ℕ) (m : q∈B.primeFactors) : q≤2500000 := by
    obtain ⟨oq,hit,ord,_⟩ := props q m
    by_contra! large
    exact fail q oq large hit ord
  let k (q : ℕ) := (q-1)/(6*p)
  have recover {q : ℕ} (m : q∈B.primeFactors) : q=6*p*k q+1 := by
    have x := Nat.div_mul_cancel (props q m).2.2.2.1
    rw [Nat.mul_comm] at x
    change 6*p*k q=q-1 at x
    have g := (Nat.prime_of_mem_primeFactors m).two_le
    omega
  have count : B.primeFactors.card≤(slots (p%40)).card := by
    apply card_le_card_of_injOn k
    · intro q m
      obtain ⟨_,_,_,_,r8,n0,n4⟩ := props q m
      have eq := recover m
      have bound := upper q m
      have klim : k q<235 := by
        by_contra! big
        have lb := Nat.mul_le_mul (show 10662≤6*p by omega) big
        omega
      have congr (d : ℕ) (dv : d∣40) : (6*(p%40)*k q+1)%d=q%d := by
        have hm := (Nat.mod_modEq p 40).of_dvd dv
        have mix := (((Nat.ModEq.refl 6).mul hm).mul (Nat.ModEq.refl (k q))).add (Nat.ModEq.refl 1)
        exact mix.trans (congrArg (fun x : ℕ => x%d) eq.symm)
      apply List.mem_toFinset.mpr
      apply List.mem_filter.mpr ⟨List.mem_range.mpr klim,?_⟩
      apply decide_eq_true
      rw [congr 8 (by decide),congr 5 (by decide)]
      exact ⟨r8,n0,n4⟩
    · intro x xm y ym eq
      exact (recover xm).trans ((congrArg (fun i => 6*p*i+1) eq).trans (recover ym).symm)
  have n5 : ¬5∣p := fun d => no_five_index D (d.trans pa)
  have cap := counts ⟨p%40,Nat.mod_lt _ (by decide)⟩
    (by dsimp;rw [Nat.mod_mod_of_dvd _ (by decide : 2∣40)];omega)
    (by dsimp;rw [Nat.mod_mod_of_dvd _ (by decide : 5∣40)];omega)
  have cardB : B.primeFactors.card≤72 := count.trans cap
  have sq := (seed_squarefree D).squarefree_of_dvd seedDv
  have bound : B≤2500000^72 := by
    calc B = ∏q∈B.primeFactors,q := (Nat.prod_primeFactors_of_squarefree sq).symm
         _ ≤ ∏_q∈B.primeFactors,2500000 := Finset.prod_le_prod' (fun q m => upper q m)
         _ = 2500000^B.primeFactors.card := by simp
         _ ≤ 2500000^72 := Nat.pow_le_pow_right (by decide) cardB
  have eq := prime_block_formula pp (by omega)
  change 3*B=2^p+1 at eq
  have grow := Nat.pow_le_pow_right (by decide : 0<2) hi
  have numeric : 3*2500000^72 < 2^1777 := by decide +kernel
  omega

theorem binary_over_two_million {n : ℕ} {S : Finset ℕ} (D : Data n S) (big : 25≤padicValNat 2 n) :
    ∃q∈ordinary n S, 2500000<q ∧ q∣2^(padicValNat 2 n)+1 := by
  obtain ⟨p,pp,dv,n7⟩ := other_prime_index D big
  obtain ⟨q,qm,hi,bin,_⟩ := prime_index_large_binary D pp dv n7
  exact ⟨q,qm,hi,bin⟩

end FiveNoFive
#print axioms FiveNoFive.prime_index_large_binary
#print axioms FiveNoFive.binary_over_two_million
