import Salvia53M008

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t00678 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t00679 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t00681_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00681 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00681_batch.1

theorem psf13_t00687 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00681_batch.2.1

theorem psf13_t00683 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00681_batch.2.2.1

theorem psf13_t00685 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00681_batch.2.2.2.1

theorem psf13_t00689 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00681_batch.2.2.2.2

def psf13_k00674 : PnxKey :=
  (5,46094,17,3233570614335362550471963412060446388765723759476736,3233541470616467072684190031395735914965986413701739,[46093, 9241, 9157, 8053, 6793, 4597, 3343, 3001, 1933, 1291, 1153, 373, 73])

theorem psf13_t00674 : pnxDone false psf13_k00674 = true :=
  by
    apply pyt_done (pnx_cons psf13_t00672 (pnx_cons psf13_t00673 (pnx_nil false)))
    decide +kernel

def psf13_k00675 : PnxKey :=
  (5,57038,17,4853609696233772753103719750573145784826873948365914112,4853545747395317076098969237124999608363945606966310239,[57037, 9241, 9157, 8053, 6793, 4597, 3343, 3001, 1933, 1291, 1213, 1153, 373, 73])

theorem psf13_t00675 : pnxDone false psf13_k00675 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k00676 : PnxKey :=
  (5,49058,17,3233574852869979067754898712504472415404695383703552,3233541470616467072684190031395735914965986413701739,[49057, 9241, 9157, 8053, 6793, 4597, 3343, 3001, 1933, 1213, 1153, 373, 73])

theorem psf13_t00676 : pnxDone false psf13_k00676 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k00677 : PnxKey :=
  (5,42194,17,49184212294108432322999477492724078914216052618428416,49183867632008367579248995740703562075008951239989609,[42193, 9241, 9157, 8053, 6793, 4597, 3343, 3001, 1933, 1291, 1213, 1153, 373])

theorem psf13_t00677 : pnxDone false psf13_k00677 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

theorem psf13_t00680 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00678 psf13_t00679

theorem psf13_t00682 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00680 psf13_t00681

theorem psf13_t00684 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00682 psf13_t00683

theorem psf13_t00686 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00684 psf13_t00685

theorem psf13_t00688 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00686 psf13_t00687

theorem psf13_t00690 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00688 psf13_t00689

#print axioms psf13_t00678
#print axioms psf13_t00679
#print axioms psf13_t00681_batch
#print axioms psf13_t00681
#print axioms psf13_t00687
#print axioms psf13_t00683
#print axioms psf13_t00685
#print axioms psf13_t00689
#print axioms psf13_t00674
#print axioms psf13_t00675
#print axioms psf13_t00676
#print axioms psf13_t00677
#print axioms psf13_t00680
#print axioms psf13_t00682
#print axioms psf13_t00684
#print axioms psf13_t00686
#print axioms psf13_t00688
#print axioms psf13_t00690

end FiveSeedForest
