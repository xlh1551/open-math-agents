import Salvia53M007

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t00666 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t00651 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t00648_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00648 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00648_batch.1

theorem psf13_t00654 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00648_batch.2.1

theorem psf13_t00659 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00648_batch.2.2.1

theorem psf13_t00661 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00648_batch.2.2.2.1

theorem psf13_t00663 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00648_batch.2.2.2.2.1

theorem psf13_t00668 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00648_batch.2.2.2.2.2

theorem psf13_t00665_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00665 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00665_batch.1

theorem psf13_t00650 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00665_batch.2

theorem psf13_t00657_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00657 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00657_batch.1

theorem psf13_t00670 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00657_batch.2

theorem psf13_t00649 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00648 psf13_t00647

theorem psf13_t00652 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00650 psf13_t00651

theorem psf13_t00653 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00652 psf13_t00649

theorem psf13_t00655 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00653 psf13_t00654

theorem psf13_t00656 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00655 psf13_t00592

theorem psf13_t00658 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00656 psf13_t00657

theorem psf13_t00660 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00658 psf13_t00659

theorem psf13_t00662 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00660 psf13_t00661

theorem psf13_t00664 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00662 psf13_t00663

theorem psf13_t00667 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00665 psf13_t00666

theorem psf13_t00669 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00667 psf13_t00668

theorem psf13_t00671 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00670 psf13_t00669

def psf13_k00672 : PnxKey :=
  (4,127034,16,61437358039315601387093169028458672764594105046007808,61437287941712874380999610596518982384353741860333041,[127033, 46093, 9241, 9157, 8053, 6793, 4597, 3001, 1933, 1291, 1153, 373, 73])

theorem psf13_t00672 : pnxDone false psf13_k00672 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k00673 : PnxKey :=
  (4,142358,16,230160705972469603298768647725344483282761068613914853376,230160248337009509766587962244717086691363946940876080281,[142357, 46093, 9241, 9157, 8053, 6793, 4597, 3343, 3001, 1933, 1291, 1153, 373, 73])

theorem psf13_t00673 : pnxDone false psf13_k00673 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

#print axioms psf13_t00666
#print axioms psf13_t00651
#print axioms psf13_t00648_batch
#print axioms psf13_t00648
#print axioms psf13_t00654
#print axioms psf13_t00659
#print axioms psf13_t00661
#print axioms psf13_t00663
#print axioms psf13_t00668
#print axioms psf13_t00665_batch
#print axioms psf13_t00665
#print axioms psf13_t00650
#print axioms psf13_t00657_batch
#print axioms psf13_t00657
#print axioms psf13_t00670
#print axioms psf13_t00649
#print axioms psf13_t00652
#print axioms psf13_t00653
#print axioms psf13_t00655
#print axioms psf13_t00656
#print axioms psf13_t00658
#print axioms psf13_t00660
#print axioms psf13_t00662
#print axioms psf13_t00664
#print axioms psf13_t00667
#print axioms psf13_t00669
#print axioms psf13_t00671
#print axioms psf13_t00672
#print axioms psf13_t00673

end FiveSeedForest
