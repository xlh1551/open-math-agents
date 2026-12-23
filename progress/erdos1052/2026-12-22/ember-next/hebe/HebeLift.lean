import GaultheriaGap

open Finset
open scoped Nat BigOperators Classical
namespace FiveSeedForest

set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 600000

variable {A B C D E F G H L M N R T U V X Y a b c d e f g h i j k l m n p q r s t u v w x y z : ℕ}

theorem heb_from (bad : PoppyBad e d)
    (H : EndiveRecord e d (bayWidth d) (bayHeight d) u g m t f x q)
    (small : t<15) : ∃ a, DorRun e d u g m t f x q a := by
  by_cases old : t≤9
  · obtain ⟨a,run⟩ := rdo_run bad H old
    obtain ⟨_,dv,_⟩ := wei_phase run
    have ap := run.ap
    have rows := (lcd_table H old).2
    obtain ⟨low,ym⟩ := mnd_low H old
    exact ⟨a,bad,H,by omega,by omega,low,ym,by omega,run.dv,run.room,
      run.size,run.before,run.after⟩
  have odd : e%6=1 := by
    obtain ⟨n,S,D,_,rfl,_⟩ := bad
    exact D.residue
  have cases := yus_cases bad H
  have no : ¬(t=12 ∧ e%4=3 ∨ t=13 ∧ e%4=1) := fun c => bor_no bad H c
  have row : t=11 ∧ e%4=3 ∨ t=12 ∧ e%4=1 := by omega
  rcases cms_centres bad H row with ⟨_,head,low⟩|⟨ht,start,top,low⟩
  · exact dor_run bad H row head low
  subst t
  obtain ⟨b,run⟩ := fot_run bad H (by omega) start top low
  exact (gau_no run).elim

set_option maxHeartbeats 12000000

theorem heb_table : ∀ k : Fin 134, 0<k.val → ∃ i : Fin 9,
    11∣(2^(4*k.val)-1)*2^i.val+1 ∨ 13∣(2^(4*k.val)-1)*2^i.val+1 ∨
    29∣(2^(4*k.val)-1)*2^i.val+1 ∨ 37∣(2^(4*k.val)-1)*2^i.val+1 := by decide +kernel

theorem heb_primes (H : DorRun e d u g m t f x q a) :
    29∣steBase d u a t ∧ 37∣steBase d u a t := by
  have dv := (dor_wei_phase H).2.1
  have ap := H.ap
  have sm := H.small
  have lg := H.main.large
  have gap : 2^35∣steBase d u a t :=
    dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 35≤a+2-t)) _
  have gp := (pow_dvd_pow 2 (by decide : 27≤35)).trans gap
  exact ⟨ursinia_gap H.bad (by decide) (by decide) (by omega) (by decide +kernel)
    (dor_ste_one H).2.1 gp,ursinia_gap H.bad (by decide) (by decide) (by omega)
      (by decide +kernel) (dor_ste_one H).2.1 gap⟩

theorem heb_step (H : DorRun e d u g m t f x q a) (deep : b+9<a) (dv : 4∣b)
    (bp : 0<b) (bl : b<536) (start : rdoV q m a b+1=2^b) :
    rdoV q m a (b+4)+1=2^(b+4) := by
  rcases dor_urt_block H deep dv start with hit|zero
  · exact hit
  have pos : 0<b/4 := by omega
  obtain ⟨i,pr⟩ := heb_table ⟨b/4,by omega⟩ pos
  have ie : i.val≤8 := by have := i.isLt;omega
  have eq := dor_vac_shift H (by omega : b+8<a) zero ie
  dsimp only at pr
  rw [show 4*(b/4)=b by omega] at pr
  rw [←eq] at pr
  have ip : b+i.val<a := by omega
  rcases pr with pr|pr|pr|pr
  · exact (dor_ste_avoid H ip (by decide) (by decide) (by decide) (dor_ste_one H).2.2 pr).elim
  · exact (dor_ste_avoid H ip (by decide) (by decide) (by decide) (dor_vac_thirteen H) pr).elim
  · exact (dor_ste_avoid H ip (by decide) (by decide) (by decide) (heb_primes H).1 pr).elim
  exact (dor_ste_avoid H ip (by decide) (by decide) (by decide) (heb_primes H).2 pr).elim


theorem heb_extend (H : DorRun e d u g m t f x q a) (endp : 4*k+5<a) (bound : k≤134) :
    rdoV q m a (4*k)+1=2^(4*k) := by
  have ap := H.ap
  induction k with
  | zero =>
    have cut := (dor_ste_cut (by decide : 0≤1) (by omega) H).2
    rw [(dor_ste_one H).1] at cut
    norm_num at cut ⊢
    omega
  | succ k ih =>
    rw [Nat.mul_succ]
    by_cases pos : 0<k
    · exact heb_step H (by omega) (dvd_mul_right _ _) (by omega) (by omega)
        (ih (by omega) (by omega))
    have z : k=0 := by omega
    subst k
    have lo := (dor_ste_cut (by decide : 1≤4) (by omega) H).2
    rw [(dor_ste_one H).1] at lo
    have digit := (dor_ste_digits H (by omega : 4<a)).2
    simp only [endiveDigit,Bool.or_eq_true,beq_iff_eq] at digit
    norm_num
    omega


theorem heb_ones (H : DorRun e d u g m t f x q a) : rdoU d a 535=2^535-1 := by
  have dv := (dor_wei_phase H).2.1
  have ap := H.ap
  have full := heb_extend H (by omega : 4*134+5<a) (by decide)
  have pair := (dor_rdo_pair H (by omega : 536<a)).2
  have top := (dor_rdo_top H (by omega : 536<a)).2
  have cut := (dor_ste_cut (by decide : 535≤536) (by omega) H).1
  norm_num at full cut ⊢
  omega

theorem heb_avoid (H : DorRun e d u g m t f x q a)
    (ip : i≤535) (pp : 1<p) (oddp : p%2=1) (sp : p≤2^256+1)
    (cycle : 2^N ≡ 1 [MOD p]) (lh : l=bayHeight d%N) (ba : b=a%N)
    (hit : (2^(b+i)+(2^i-1))%p=2^(l+(b+i))%p) : False := by
  have rm := H.room
  have sz := H.size
  have ap := H.ap
  obtain ⟨hphase,dv,_⟩ := dor_wei_phase H
  have hc := H.main.main.hc
  have size := (nym_data H.bad H.main).1
  have min : 1<bayHeight d := by
    by_contra! no
    have : 2^bayHeight d≤2^1 := Nat.pow_le_pow_right (by decide) no
    omega
  obtain ⟨z,pr,factor⟩ := Nat.exists_prime_and_dvd pp.ne'
  have bound := Nat.le_of_dvd (by omega : 0<p) factor
  have oddz : z≠2 := by intro eq;subst z;omega
  have big := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 257≤bayHeight d)
  have small : z<2^bayHeight d-1 := by omega
  have top := (dor_rdo_top H (by omega : i<a)).1
  rw [dor_tri_ones H (by omega : 535<a) (heb_ones H) ip] at top
  have eq := H.main.band.sum
  generalize hx : 2^bayWidth d-d=D at eq
  rw [show bayWidth d=bayHeight d+(a+i)+(bayWidth d-bayHeight d-(a+i)) by omega,
    pow_add] at eq
  have fl := endive_floor H.main.band.pos eq (by positivity)
  unfold jsnTop at top
  rw [hx] at top
  rw [top] at fl
  have md := (wei_reduce cycle ba).mul_right (2^i)
  rw [←pow_add,←pow_add] at md
  have rt := (wei_reduce cycle lh).mul md
  rw [←pow_add,←pow_add] at rt
  have aux := ((md.add_right (2^i-1)).trans
    (show 2^(b+i)+(2^i-1) ≡ 2^(l+(b+i)) [MOD p] from hit)).trans rt.symm
  have fl' : (d-1)/2^(bayWidth d-bayHeight d-(a+i))+1+(2^(a+i)+(2^i-1))=
      2^(bayHeight d+(a+i)) := by omega
  rw [←fl'] at aux
  have div : p∣(d-1)/2^(bayWidth d-bayHeight d-(a+i))+1 :=
    Nat.add_modEq_right_iff.mp aux.symm
  exact saffron_avoid H.bad pr oddz small _ (factor.trans div)

def hebIndex (W r X Y : ℕ) : ℕ := W/2^(10*(r*X+Y))%1024

def hebCert (p v r W : ℕ) : Prop :=
  ∀ X Y : Fin r, (X.val=0 ∧ Y.val=0) ∨
    let i := hebIndex W r X.val Y.val
    i≤535 ∧ (2^(v*Y.val+i)+(2^i-1))%p=2^(v*X.val+1+(v*Y.val+i))%p

theorem heb_lift {W : ℕ} (H : DorRun e d u g m t f x q a)
    (pp : 1<p) (oddp : p%2=1) (sp : p≤2^256+1)
    (cycle : 2^N ≡ 1 [MOD p]) (vp : 0<v) (np : 0<N) (factor : r*v=N)
    (cert : hebCert p v r W) (hs : bayHeight d%v=1) (az : a%v=0) :
    bayHeight d%N=1 ∧ a%N=0 := by
  have vd : v∣N := factor ▸ dvd_mul_left v r
  let U : Fin r := ⟨bayHeight d%N/v,(Nat.div_lt_iff_lt_mul vp).mpr
    (by rw [factor];exact Nat.mod_lt _ np)⟩
  let V : Fin r := ⟨a%N/v,(Nat.div_lt_iff_lt_mul vp).mpr
    (by rw [factor];exact Nat.mod_lt _ np)⟩
  have hu : v*U.val+1=bayHeight d%N := by
    have h := Nat.div_add_mod (bayHeight d%N) v
    rw [Nat.mod_mod_of_dvd _ vd,hs] at h
    exact h
  have av : v*V.val=a%N := by
    have h := Nat.div_add_mod (a%N) v
    rw [Nat.mod_mod_of_dvd _ vd,az,add_zero] at h
    exact h
  rcases cert U V with ⟨x0,y0⟩|bad
  · rw [←hu,←av,x0,y0,mul_zero,zero_add]
    exact ⟨rfl,rfl⟩
  exact (heb_avoid H bad.1 pp oddp sp cycle hu av bad.2).elim

set_option maxHeartbeats 20000000

theorem heb_8 : hebCert 17 4 2 0xc0601c00 := by
  unfold hebCert
  decide +kernel

theorem heb_16 : hebCert 257 8 2 0x1c0e03c00 := by
  unfold hebCert
  decide +kernel

theorem heb_32 : hebCert 65537 16 2 0x3c1e07c00 := by
  unfold hebCert
  decide +kernel

theorem heb_64 : hebCert 4294967297 32 2 0x7c3e0fc00 := by
  unfold hebCert
  decide +kernel

theorem heb_128 : hebCert 18446744073709551617 64 2 0xfc7e1fc00 := by
  unfold hebCert
  decide +kernel

theorem heb_256 : hebCert 340282366920938463463374607431768211457 128 2 0x1fcfe3fc00 := by
  unfold hebCert
  decide +kernel

theorem heb_512 : hebCert 115792089237316195423570985008687907853269984665640564039457584007913129639937 256 2 0x3fdfe7fc00 := by
  unfold hebCert
  decide +kernel

theorem heb_66 : hebCert 67 6 11 0xa0b80c03432080410983e07c240881c064030f42f0f0100fc04020030f42f0f0100fc040202207019020220701900c3d0bc3c0403f010300e8230ac210603701c31008350481b09c13054140b41d0582a0e032080410983e07c240282e0300d0cc060ec1702c340041103c2c0a0160a8380481b09c13054140b41d010080881c064030f42f0f0100fc250241a014360e40e0a41e10000 := by
  unfold hebCert
  decide +kernel

theorem heb_100 : hebCert 101 20 5 0x1d180520a43c0883210c09018300e4380381002c160281c1683d01c1116c00 := by
  unfold hebCert
  decide +kernel

theorem heb_130 : hebCert 131 10 13 0x1038761741914c57120691144c19c700f0621cc6d0dc4b1d0470781103c79088160906a19829050680a8810d07c0c8510547b1ac4a1b078034401dc581380c0707a0b85a0e8120fc180b4351541002c5e038761741914c57120691144c19c700047d0b0090ec6510c170143e1341a010060dc4b1d0470781103c790883c188731b4550400b1787a0b85a0e8120fc180b43511c1e0440f1e4220f0621cc6d0dc4b1d008190631185c12403084131587e0f44f0c0600bc271c85406c3307c6f028800947108c520745f008071b8361d45009800 := by
  unfold hebCert
  decide +kernel

theorem heb_162 : hebCert 163 18 9 0x211ec8722002284140281b02c5a1b438060840300f0bc82274580903c1f45726c102188d08054250510d8700e47a12c4522c400dc791d042184531884a248221a4680ac1d204351807e2302713c5c1b438060840300f0bc0b1681c0c0110e8430b05d16c00 := by
  unfold hebCert
  decide +kernel

theorem heb_196 : hebCert 197 28 7 0xe178072d83e07c3a07c3a0385e01cb60f86410c142502600c23084a821877008480c4aa284461f80b01468274762c8841c08e2003b0fc240c86920400 := by
  unfold hebCert
  decide +kernel

theorem heb_418 : hebCert 419 22 19 0x19464b62b15c56d814590d5f18a3541e4450359842084365e4cd5118e3f8532594c4c4e223d092d5133604c4f4035a02c6704a244cc0a16e0945440970138922b4af124ed58c8a1912337d9f471a14c8294857b348732c1514e87428416644ad2bc493b5632282c6704a244cc0a16e0945440970138922149925066679462b895148c45f9594a0ee4d8083dc97025403c0a45ccfa2187031d9b3157a538d724039274831bc45650225d8412792b5b4ce060fc2ece75c45e51c071b52a5a9283b936020f725c092149925066679462b895148c45f959288011f89f499875e0a722447270d4474f50386266112590f45dcde1f03240156268a01ad17260064c11b4d0c22318b0c9005589a2806b45c980193046d343088c62cf45dcde1f1332e4635612036d6f4fc2616cec050020c1520f14b070560386266112590a20047e27d2661d7829c8911c9c3511d3d42f318a33057f4e4e8609574b81734c132e0244508d668682d8ac5715b605164357c628d50791140d66108210d81946517260064c11b4d0c22318b3d1773787c0c9005589a2806b4206e23907074501448808175664bc624b22e861201013c4375a48b64893028465ad5a5958c1f4573d8694686c3c800 := by
  unfold hebCert
  decide +kernel

theorem heb_442 : hebCert 443 26 17 0xde3346d37cad46064239213a4f52682a61412024224b56d16da34f4cf51d5f1ec134a48c18892438c45049c274c024d0c6585117cb10e0283d8a53c49944d3e5ec176246e15c3b3eda83888b6bcfe5381f4e4826d58e2996932dad48cd65c85d1112252077034695840f6dd7e5cca95d9114cc832fc7c2ec2b4ec7267574559566dd7e5cca95d9114cc832fc7c2ec2b4ec72675746b83e36d6b4e885085a435d680cc8a0191b5293c698ba2d10f0c0051941932978244fa63c6349583651b32f979039371706f2603723d555652b10530028a066c901cd95185921e99f52d49114873d10b234802919758193420863b59132581360201d42740cc1514761a8953a0a13651c02cee6c8a21f4da2e1825e83f518704a48c18892438c45052d5b45b68d3d33d4757c7b04c051941932978244fa63c6349583651b32e8b443c30400463810d600044c9533511d6351007853161a5394235093f6d81055d7569db4671981ac710503139800 := by
  unfold hebCert
  decide +kernel

theorem heb_522 : hebCert 523 18 29 0x1706404174cda5442b00d4f310860a9da3b00135caa1dcaf2403313c8103c6b47d5a2b4be69c4624d6c654c859d4e1b9cc4759d7b86c199bc0d12e7c09f18c0a7fc4a8187540d5e499675386e7311d675ee1b0666f0344b9f027c63029ff12a061d5035792669c4624d6c654c88053e76589091fc16143784f0315780f1f741c09645be7b17b8107f349b881c0b08955111f51c8e66c09b4552263c8f471a84bc8528c1b1b4486ccc048cea56d161818b1752a7bcb929c9e524115fdfe0359772918738b3291923f57a418a0388643e41e20c8049038469e33b9322691017d577e4872d99b7cdf21315960dc6691f8359f6630cf38ce54ed8468c4e255602e175605c2265fd250ae685ab5c4ac68067345e70641c52059755b7170c3504b01e9201683d4b53c4480e7010107cf65094a1a4617708a71596670f12957d3a5317516844c762994653cc42182a768ec004d72a8772bc900cc4f2040f1ad1f568ad2f9706404174cda5442b00cf480db17117e2ac8e021822715f3eda57952c3dc5411c10759e6790a94941752d094f50c3e41e20c8049038469e33b8a7279490457f7f80d65dca461ce2cca4648fd5e906280e2190910a5502603672ca17a5361edbb2896a705626b55c15d084fcff6658d0fcca141df39c8c6e20702c22554448053e76589091fc16143784f0315780f1f741c09645be7b17b8107f3490042cdf7b4210a0153c96d71cfe450fa761fa41056824684a026059546017c13405698db279490457f7f80d65dca461ce2cca4648fd5e906280e2190f907883201240e11a78cee29c29540980d9cb285e94d87b6eca25a9c1589ad570574213f3fd996343f3285077ce7230914253d430f480db17117e2ac8e021822715f3eda57952c3dc5411c10759e6790a94941752c47041d6799e42a52505d4b4253d430f480db17117e2ac8e021822715f3eda57952c3dc546788b3040761d0a0c9b5109637d0cd3cd172586f77884734e054c23789d14dc62464356a4e33953b611a313895581322691017d577e4872d99b7cdf21315960dc6691f8359f6630cf0641c52059755b7170c3504b01e920168b85d581708997f4942b9a16ad712b1a019cd179d0a0c9b5109637d0cd3cd172586f77884734e054c23789d14dc62464356a59e22cc101d87748182d5856fced2219304d74598c631d86574bb1c4f5354cb4e96b5158a72505808f85901f3d94252869185dc229c56599c3c4a55f4e94c5d45a1131d8a65183d4b53c4480e7010172918738b3291923f57a418a0388643e41e20c8049038469e33b8a7279490457f7f80d65c0b08955112014f9d9624247f05850de13c0c55e03c7dd07025916f9ec5ee041fcd26e2077117e2ac8e021822715f3eda57952c3dc5411c10759e6790a94941752d094f50c3d2036c4bf49cc9114ba3bd6116d470110d1948d34cdc2a092530556a8d07a18859502662086c800 := by
  unfold hebCert
  decide +kernel

theorem heb_phase (H : DorRun e d u g m t f x q a) :
    bayHeight d%68049921139200=1 ∧ 68049921139200∣a ∧
    136099842278411+t≤Nat.log 2 e := by
  obtain ⟨h1260,a1260,_⟩ := dor_wei_phase H
  have ap := H.ap
  have rm := H.room
  have sz := H.size
  have lim := (dor_scale H.bad H.main (by omega) (by omega) H.before).2
  have aa1260 : a%1260=0 := Nat.mod_eq_zero_of_dvd a1260
  obtain ⟨h8,aa8⟩ := heb_lift (v:=4) (r:=2) H (by decide) (by decide) (by decide)
    (by decide +kernel : 2^8 ≡ 1 [MOD 17]) (by decide) (by decide) (by decide)
    heb_8 (by have z := Nat.mod_mod_of_dvd (bayHeight d) (by decide : 4∣1260);rw [h1260] at z;exact z.symm)
      (by have z := Nat.mod_mod_of_dvd a (by decide : 4∣1260);rw [aa1260] at z;exact z.symm)
  obtain ⟨h16,aa16⟩ := heb_lift (v:=8) (r:=2) H (by decide) (by decide) (by decide)
    (by decide +kernel : 2^16 ≡ 1 [MOD 257]) (by decide) (by decide) (by decide)
    heb_16 h8
      aa8
  obtain ⟨h32,aa32⟩ := heb_lift (v:=16) (r:=2) H (by decide) (by decide) (by decide)
    (by decide +kernel : 2^32 ≡ 1 [MOD 65537]) (by decide) (by decide) (by decide)
    heb_32 h16
      aa16
  obtain ⟨h64,aa64⟩ := heb_lift (v:=32) (r:=2) H (by decide) (by decide) (by decide)
    (by decide +kernel : 2^64 ≡ 1 [MOD 4294967297]) (by decide) (by decide) (by decide)
    heb_64 h32
      aa32
  obtain ⟨h128,aa128⟩ := heb_lift (v:=64) (r:=2) H (by decide) (by decide) (by decide)
    (by decide +kernel : 2^128 ≡ 1 [MOD 18446744073709551617]) (by decide) (by decide) (by decide)
    heb_128 h64
      aa64
  obtain ⟨h256,aa256⟩ := heb_lift (v:=128) (r:=2) H (by decide) (by decide) (by decide)
    (by decide +kernel : 2^256 ≡ 1 [MOD 340282366920938463463374607431768211457]) (by decide) (by decide) (by decide)
    heb_256 h128
      aa128
  obtain ⟨h512,aa512⟩ := heb_lift (v:=256) (r:=2) H (by decide) (by decide) (by decide)
    (by decide +kernel : 2^512 ≡ 1 [MOD 115792089237316195423570985008687907853269984665640564039457584007913129639937]) (by decide) (by decide) (by decide)
    heb_512 h256
      aa256
  obtain ⟨h66,aa66⟩ := heb_lift (v:=6) (r:=11) H (by decide) (by decide) (by decide)
    (by decide +kernel : 2^66 ≡ 1 [MOD 67]) (by decide) (by decide) (by decide)
    heb_66 (by have z := Nat.mod_mod_of_dvd (bayHeight d) (by decide : 6∣1260);rw [h1260] at z;exact z.symm)
      (by have z := Nat.mod_mod_of_dvd a (by decide : 6∣1260);rw [aa1260] at z;exact z.symm)
  obtain ⟨h100,aa100⟩ := heb_lift (v:=20) (r:=5) H (by decide) (by decide) (by decide)
    (by decide +kernel : 2^100 ≡ 1 [MOD 101]) (by decide) (by decide) (by decide)
    heb_100 (by have z := Nat.mod_mod_of_dvd (bayHeight d) (by decide : 20∣1260);rw [h1260] at z;exact z.symm)
      (by have z := Nat.mod_mod_of_dvd a (by decide : 20∣1260);rw [aa1260] at z;exact z.symm)
  obtain ⟨h130,aa130⟩ := heb_lift (v:=10) (r:=13) H (by decide) (by decide) (by decide)
    (by decide +kernel : 2^130 ≡ 1 [MOD 131]) (by decide) (by decide) (by decide)
    heb_130 (by have z := Nat.mod_mod_of_dvd (bayHeight d) (by decide : 10∣1260);rw [h1260] at z;exact z.symm)
      (by have z := Nat.mod_mod_of_dvd a (by decide : 10∣1260);rw [aa1260] at z;exact z.symm)
  obtain ⟨h162,aa162⟩ := heb_lift (v:=18) (r:=9) H (by decide) (by decide) (by decide)
    (by decide +kernel : 2^162 ≡ 1 [MOD 163]) (by decide) (by decide) (by decide)
    heb_162 (by have z := Nat.mod_mod_of_dvd (bayHeight d) (by decide : 18∣1260);rw [h1260] at z;exact z.symm)
      (by have z := Nat.mod_mod_of_dvd a (by decide : 18∣1260);rw [aa1260] at z;exact z.symm)
  obtain ⟨h196,aa196⟩ := heb_lift (v:=28) (r:=7) H (by decide) (by decide) (by decide)
    (by decide +kernel : 2^196 ≡ 1 [MOD 197]) (by decide) (by decide) (by decide)
    heb_196 (by have z := Nat.mod_mod_of_dvd (bayHeight d) (by decide : 28∣1260);rw [h1260] at z;exact z.symm)
      (by have z := Nat.mod_mod_of_dvd a (by decide : 28∣1260);rw [aa1260] at z;exact z.symm)
  obtain ⟨h418,aa418⟩ := heb_lift (v:=22) (r:=19) H (by decide) (by decide) (by decide)
    (by decide +kernel : 2^418 ≡ 1 [MOD 419]) (by decide) (by decide) (by decide)
    heb_418 (by have z := Nat.mod_mod_of_dvd (bayHeight d) (by decide : 22∣66);rw [h66] at z;exact z.symm)
      (by have z := Nat.mod_mod_of_dvd a (by decide : 22∣66);rw [aa66] at z;exact z.symm)
  obtain ⟨h442,aa442⟩ := heb_lift (v:=26) (r:=17) H (by decide) (by decide) (by decide)
    (by decide +kernel : 2^442 ≡ 1 [MOD 443]) (by decide) (by decide) (by decide)
    heb_442 (by have z := Nat.mod_mod_of_dvd (bayHeight d) (by decide : 26∣130);rw [h130] at z;exact z.symm)
      (by have z := Nat.mod_mod_of_dvd a (by decide : 26∣130);rw [aa130] at z;exact z.symm)
  obtain ⟨h522,aa522⟩ := heb_lift (v:=18) (r:=29) H (by decide) (by decide) (by decide)
    (by decide +kernel : 2^522 ≡ 1 [MOD 523]) (by decide) (by decide) (by decide)
    heb_522 (by have z := Nat.mod_mod_of_dvd (bayHeight d) (by decide : 18∣1260);rw [h1260] at z;exact z.symm)
      (by have z := Nat.mod_mod_of_dvd a (by decide : 18∣1260);rw [aa1260] at z;exact z.symm)
  have join : ∀ z : ℕ, 1260∣z → 512∣z → 66∣z → 100∣z → 130∣z → 162∣z → 196∣z → 418∣z → 442∣z → 522∣z → 68049921139200∣z := by
    intro z v1260 v512 v66 v100 v130 v162 v196 v418 v442 v522
    exact (by decide +kernel : 68049921139200∣(Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm (Nat.lcm 1260 512) 66) 100) 130) 162) 196) 418) 442) 522)).trans
      (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd v1260 v512) v66) v100) v130) v162) v196) v418) v442) v522)
  have ha := join a a1260 (Nat.dvd_of_mod_eq_zero aa512)
    (Nat.dvd_of_mod_eq_zero aa66)
    (Nat.dvd_of_mod_eq_zero aa100)
    (Nat.dvd_of_mod_eq_zero aa130)
    (Nat.dvd_of_mod_eq_zero aa162)
    (Nat.dvd_of_mod_eq_zero aa196)
    (Nat.dvd_of_mod_eq_zero aa418)
    (Nat.dvd_of_mod_eq_zero aa442)
    (Nat.dvd_of_mod_eq_zero aa522)
  have hp : 1≤bayHeight d := h1260 ▸ Nat.mod_le (bayHeight d) 1260
  have hh := join (bayHeight d-1)
    ((Nat.modEq_iff_dvd' hp).mp (show 1 ≡ bayHeight d [MOD 1260] from h1260.symm))
    ((Nat.modEq_iff_dvd' hp).mp (show 1 ≡ bayHeight d [MOD 512] from h512.symm))
    ((Nat.modEq_iff_dvd' hp).mp (show 1 ≡ bayHeight d [MOD 66] from h66.symm))
    ((Nat.modEq_iff_dvd' hp).mp (show 1 ≡ bayHeight d [MOD 100] from h100.symm))
    ((Nat.modEq_iff_dvd' hp).mp (show 1 ≡ bayHeight d [MOD 130] from h130.symm))
    ((Nat.modEq_iff_dvd' hp).mp (show 1 ≡ bayHeight d [MOD 162] from h162.symm))
    ((Nat.modEq_iff_dvd' hp).mp (show 1 ≡ bayHeight d [MOD 196] from h196.symm))
    ((Nat.modEq_iff_dvd' hp).mp (show 1 ≡ bayHeight d [MOD 418] from h418.symm))
    ((Nat.modEq_iff_dvd' hp).mp (show 1 ≡ bayHeight d [MOD 442] from h442.symm))
    ((Nat.modEq_iff_dvd' hp).mp (show 1 ≡ bayHeight d [MOD 522] from h522.symm))
  have height : 1 ≡ bayHeight d [MOD 68049921139200] := (Nat.modEq_iff_dvd' hp).mpr hh
  have lb := Nat.le_of_dvd (show 0<a from lt_of_lt_of_le (by decide : 0<24) ap) ha
  refine ⟨height.symm,ha,?_⟩
  have est := Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 lb) t) 11
  rw [Nat.add_right_comm (2*68049921139200) t 11] at est
  exact est.trans lim

open FiveNoFive FiveSuccessorCatalog

theorem heb_width {S : Finset ℕ} (D : Data n S) (free : CamelliaFree n S d)
    (bad : padicValNat 2 n+15<4*bayHeight d+Nat.log 2 (padicValNat 2 n))
    (upper : padicValNat 2 n<2*bayWidth d)
    (gap : 2*padicValNat 2 n<4*bayHeight d+2*bayWidth d+24) :
    let e := padicValNat 2 n
    let r := 4*bayHeight d+2*bayWidth d
    bayHeight d%68049921139200=1 ∧
      136099842278414≤Nat.log 2 e ∧
      272199684556828+2*e≤2*Nat.log 2 e+r := by
  intro e r
  obtain ⟨m,t,f,x,q,H⟩ := endive_data D free bad upper
  have fail : PoppyBad e d := ⟨n,S,D,free,rfl,bad⟩
  have grade := H.grade
  have sc := H.scale
  have off := H.offset
  unfold elmDistance at sc off
  obtain ⟨a,run⟩ := heb_from fail H (by omega)
  obtain ⟨phase,_,lim⟩ := heb_phase run
  have lo := run.floor
  exact ⟨phase,by omega,by omega⟩

#print axioms heb_from
#print axioms heb_table
#print axioms heb_primes
#print axioms heb_step
#print axioms heb_extend
#print axioms heb_ones
#print axioms heb_avoid
#print axioms heb_lift
#print axioms heb_8
#print axioms heb_16
#print axioms heb_32
#print axioms heb_64
#print axioms heb_128
#print axioms heb_256
#print axioms heb_512
#print axioms heb_66
#print axioms heb_100
#print axioms heb_130
#print axioms heb_162
#print axioms heb_196
#print axioms heb_418
#print axioms heb_442
#print axioms heb_522
#print axioms heb_phase
#print axioms heb_width

end FiveSeedForest
