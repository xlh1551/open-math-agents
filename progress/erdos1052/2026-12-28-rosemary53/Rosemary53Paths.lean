import Rosemary53M006

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02711_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02711 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02711_batch.1

theorem psf13_t02742 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02711_batch.2

theorem psf13_t02721_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02721 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02721_batch.1

theorem psf13_t02727 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02721_batch.2.1

theorem psf13_t02715 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02721_batch.2.2.1

theorem psf13_t02706 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02721_batch.2.2.2.1

theorem psf13_t02708 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02721_batch.2.2.2.2.1

theorem psf13_t02713 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02721_batch.2.2.2.2.2

theorem psf13_t02722_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02722 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02722_batch.1

theorem psf13_t02702 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02722_batch.2.1

theorem psf13_t02738 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02722_batch.2.2.1

theorem psf13_t02729 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02722_batch.2.2.2.1

theorem psf13_t02731 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02722_batch.2.2.2.2.1

theorem psf13_t02734 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02722_batch.2.2.2.2.2.1

theorem psf13_t02736 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02722_batch.2.2.2.2.2.2

theorem psf13_t02700_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02700 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02700_batch.1

theorem psf13_t02725 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02700_batch.2.1

theorem psf13_t02746 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02700_batch.2.2.1

theorem psf13_t02744 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02700_batch.2.2.2.1

theorem psf13_t02748 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02700_batch.2.2.2.2

theorem psf13_t02740_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02740 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02740_batch.1

theorem psf13_t02704 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02740_batch.2

theorem psf13_t02710_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02710 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02710_batch.1

theorem psf13_t02717 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02710_batch.2

theorem psf13_t02719 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t02701 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02699 psf13_t02700

theorem psf13_t02703 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02702 psf13_t02701

theorem psf13_t02705 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02704 psf13_t02703

theorem psf13_t02707 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02705 psf13_t02706

theorem psf13_t02709 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02707 psf13_t02708

theorem psf13_t02712 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02710 psf13_t02711

theorem psf13_t02714 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02712 psf13_t02713

theorem psf13_t02716 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02714 psf13_t02715

theorem psf13_t02718 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02717 psf13_t02716

theorem psf13_t02720 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02718 psf13_t02719

theorem psf13_t02723 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02721 psf13_t02722

theorem psf13_t02724 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02723 psf13_t02720

theorem psf13_t02726 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02725 psf13_t02724

theorem psf13_t02728 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02727 psf13_t02726

theorem psf13_t02730 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02728 psf13_t02729

theorem psf13_t02732 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02730 psf13_t02731

theorem psf13_t02733 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02732 psf13_t02709

theorem psf13_t02735 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02733 psf13_t02734

theorem psf13_t02737 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02735 psf13_t02736

theorem psf13_t02739 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02738 psf13_t02737

theorem psf13_t02741 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02740 psf13_t02739

theorem psf13_t02743 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02742 psf13_t02741

theorem psf13_t02745 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02744 psf13_t02743

theorem psf13_t02747 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02746 psf13_t02745

theorem psf13_t02749 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02747 psf13_t02748

#print axioms psf13_t02711_batch
#print axioms psf13_t02711
#print axioms psf13_t02742
#print axioms psf13_t02721_batch
#print axioms psf13_t02721
#print axioms psf13_t02727
#print axioms psf13_t02715
#print axioms psf13_t02706
#print axioms psf13_t02708
#print axioms psf13_t02713
#print axioms psf13_t02722_batch
#print axioms psf13_t02722
#print axioms psf13_t02702
#print axioms psf13_t02738
#print axioms psf13_t02729
#print axioms psf13_t02731
#print axioms psf13_t02734
#print axioms psf13_t02736
#print axioms psf13_t02700_batch
#print axioms psf13_t02700
#print axioms psf13_t02725
#print axioms psf13_t02746
#print axioms psf13_t02744
#print axioms psf13_t02748
#print axioms psf13_t02740_batch
#print axioms psf13_t02740
#print axioms psf13_t02704
#print axioms psf13_t02710_batch
#print axioms psf13_t02710
#print axioms psf13_t02717
#print axioms psf13_t02719
#print axioms psf13_t02701
#print axioms psf13_t02703
#print axioms psf13_t02705
#print axioms psf13_t02707
#print axioms psf13_t02709
#print axioms psf13_t02712
#print axioms psf13_t02714
#print axioms psf13_t02716
#print axioms psf13_t02718
#print axioms psf13_t02720
#print axioms psf13_t02723
#print axioms psf13_t02724
#print axioms psf13_t02726
#print axioms psf13_t02728
#print axioms psf13_t02730
#print axioms psf13_t02732
#print axioms psf13_t02733
#print axioms psf13_t02735
#print axioms psf13_t02737
#print axioms psf13_t02739
#print axioms psf13_t02741
#print axioms psf13_t02743
#print axioms psf13_t02745
#print axioms psf13_t02747
#print axioms psf13_t02749

end FiveSeedForest
