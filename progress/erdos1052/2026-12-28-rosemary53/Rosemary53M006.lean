import Rosemary53M005

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02646_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02646 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02646_batch.1

theorem psf13_t02681 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02646_batch.2.1

theorem psf13_t02694 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02646_batch.2.2.1

theorem psf13_t02692 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02646_batch.2.2.2.1

theorem psf13_t02654 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02646_batch.2.2.2.2.1

theorem psf13_t02657 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02646_batch.2.2.2.2.2.1

theorem psf13_t02659 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02646_batch.2.2.2.2.2.2.1

theorem psf13_t02670 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02646_batch.2.2.2.2.2.2.2

theorem psf13_t02672_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02672 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02672_batch.1

theorem psf13_t02651 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02672_batch.2.1

theorem psf13_t02674 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02672_batch.2.2.1

theorem psf13_t02676 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02672_batch.2.2.2.1

theorem psf13_t02679 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02672_batch.2.2.2.2.1

theorem psf13_t02685 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02672_batch.2.2.2.2.2.1

theorem psf13_t02687 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02672_batch.2.2.2.2.2.2

theorem psf13_t02690_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02690 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02690_batch.1

theorem psf13_t02666 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02690_batch.2.1

theorem psf13_t02668 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02690_batch.2.2

theorem psf13_t02661_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,true,true,true,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,true,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02661 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02661_batch.1

theorem psf13_t02683 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02661_batch.2.1

theorem psf13_t02649 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02661_batch.2.2.1

theorem psf13_t02664 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02661_batch.2.2.2

theorem psf13_t02696 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t02689_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02689 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02689_batch.1

theorem psf13_t02698 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02689_batch.2

theorem psf13_t02662 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t02647 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02645 psf13_t02646

theorem psf13_t02648 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02647 psf13_t02644

theorem psf13_t02650 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02649 psf13_t02648

theorem psf13_t02652 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02651 psf13_t02650

theorem psf13_t02663 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02661 psf13_t02662

theorem psf13_t02665 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02664 psf13_t02663

theorem psf13_t02667 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02666 psf13_t02665

theorem psf13_t02669 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02668 psf13_t02667

theorem psf13_t02671 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02669 psf13_t02670

theorem psf13_t02673 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02672 psf13_t02671

theorem psf13_t02675 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02673 psf13_t02674

theorem psf13_t02677 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02675 psf13_t02676

theorem psf13_t02691 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02689 psf13_t02690

theorem psf13_t02693 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02691 psf13_t02692

theorem psf13_t02695 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02693 psf13_t02694

theorem psf13_t02697 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02696 psf13_t02695

theorem psf13_t02699 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02697 psf13_t02698

#print axioms psf13_t02646_batch
#print axioms psf13_t02646
#print axioms psf13_t02681
#print axioms psf13_t02694
#print axioms psf13_t02692
#print axioms psf13_t02654
#print axioms psf13_t02657
#print axioms psf13_t02659
#print axioms psf13_t02670
#print axioms psf13_t02672_batch
#print axioms psf13_t02672
#print axioms psf13_t02651
#print axioms psf13_t02674
#print axioms psf13_t02676
#print axioms psf13_t02679
#print axioms psf13_t02685
#print axioms psf13_t02687
#print axioms psf13_t02690_batch
#print axioms psf13_t02690
#print axioms psf13_t02666
#print axioms psf13_t02668
#print axioms psf13_t02661_batch
#print axioms psf13_t02661
#print axioms psf13_t02683
#print axioms psf13_t02649
#print axioms psf13_t02664
#print axioms psf13_t02696
#print axioms psf13_t02689_batch
#print axioms psf13_t02689
#print axioms psf13_t02698
#print axioms psf13_t02662
#print axioms psf13_t02647
#print axioms psf13_t02648
#print axioms psf13_t02650
#print axioms psf13_t02652
#print axioms psf13_t02663
#print axioms psf13_t02665
#print axioms psf13_t02667
#print axioms psf13_t02669
#print axioms psf13_t02671
#print axioms psf13_t02673
#print axioms psf13_t02675
#print axioms psf13_t02677
#print axioms psf13_t02691
#print axioms psf13_t02693
#print axioms psf13_t02695
#print axioms psf13_t02697
#print axioms psf13_t02699

end FiveSeedForest
