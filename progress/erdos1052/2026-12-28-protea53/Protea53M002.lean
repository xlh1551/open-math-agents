import Protea53M001

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02826 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply prm_block (pnx_nil false)
    decide +kernel

theorem psf13_t02844_batch : prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02844 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02844_batch.1

theorem psf13_t02857 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02844_batch.2

theorem psf13_t02837_batch : prmBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02837 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02837_batch.1

theorem psf13_t02876 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02837_batch.2.1

theorem psf13_t02835 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02837_batch.2.2.1

theorem psf13_t02828 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02837_batch.2.2.2.1

theorem psf13_t02830 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02837_batch.2.2.2.2.1

theorem psf13_t02833 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02837_batch.2.2.2.2.2.1

theorem psf13_t02847 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02837_batch.2.2.2.2.2.2.1

theorem psf13_t02849 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02837_batch.2.2.2.2.2.2.2.1

theorem psf13_t02851 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02837_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t02855 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02837_batch.2.2.2.2.2.2.2.2.2.1

theorem psf13_t02863 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02837_batch.2.2.2.2.2.2.2.2.2.2.1

theorem psf13_t02867 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02837_batch.2.2.2.2.2.2.2.2.2.2.2

theorem psf13_t02842_batch : prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02842 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02842_batch.1

theorem psf13_t02839 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02842_batch.2

theorem psf13_t02841_batch : prmBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02841 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02841_batch.1

theorem psf13_t02853 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02841_batch.2.1

theorem psf13_t02859 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02841_batch.2.2.1

theorem psf13_t02869 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02841_batch.2.2.2.1

theorem psf13_t02872 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02841_batch.2.2.2.2.1

theorem psf13_t02874 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02841_batch.2.2.2.2.2

theorem psf13_t02845_batch : prmBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true ∧
    prmBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02845 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02845_batch.1

theorem psf13_t02865 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02845_batch.2.1

theorem psf13_t02825 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  prm_block (pnx_nil false) psf13_t02845_batch.2.2

theorem psf13_t02827 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02825 psf13_t02826

theorem psf13_t02829 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02827 psf13_t02828

theorem psf13_t02831 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02829 psf13_t02830

theorem psf13_t02832 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02831 psf13_t02824

theorem psf13_t02834 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02832 psf13_t02833

theorem psf13_t02836 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02834 psf13_t02835

theorem psf13_t02838 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02837 psf13_t02836

theorem psf13_t02840 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02838 psf13_t02839

theorem psf13_t02843 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02841 psf13_t02842

theorem psf13_t02846 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02844 psf13_t02845

theorem psf13_t02848 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02846 psf13_t02847

theorem psf13_t02850 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02848 psf13_t02849

theorem psf13_t02852 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02850 psf13_t02851

theorem psf13_t02854 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02853 psf13_t02852

theorem psf13_t02856 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02854 psf13_t02855

theorem psf13_t02858 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02856 psf13_t02857

theorem psf13_t02860 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02859 psf13_t02858

theorem psf13_t02861 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02860 psf13_t02843

theorem psf13_t02862 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02861 psf13_t02840

theorem psf13_t02864 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02862 psf13_t02863

theorem psf13_t02866 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02865 psf13_t02864

theorem psf13_t02868 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02866 psf13_t02867

theorem psf13_t02870 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02868 psf13_t02869

theorem psf13_t02871 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02870 psf13_t02809

theorem psf13_t02873 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02871 psf13_t02872

theorem psf13_t02875 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,false,true,false,true,true,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02873 psf13_t02874

#print axioms psf13_t02826
#print axioms psf13_t02844_batch
#print axioms psf13_t02844
#print axioms psf13_t02857
#print axioms psf13_t02837_batch
#print axioms psf13_t02837
#print axioms psf13_t02876
#print axioms psf13_t02835
#print axioms psf13_t02828
#print axioms psf13_t02830
#print axioms psf13_t02833
#print axioms psf13_t02847
#print axioms psf13_t02849
#print axioms psf13_t02851
#print axioms psf13_t02855
#print axioms psf13_t02863
#print axioms psf13_t02867
#print axioms psf13_t02842_batch
#print axioms psf13_t02842
#print axioms psf13_t02839
#print axioms psf13_t02841_batch
#print axioms psf13_t02841
#print axioms psf13_t02853
#print axioms psf13_t02859
#print axioms psf13_t02869
#print axioms psf13_t02872
#print axioms psf13_t02874
#print axioms psf13_t02845_batch
#print axioms psf13_t02845
#print axioms psf13_t02865
#print axioms psf13_t02825
#print axioms psf13_t02827
#print axioms psf13_t02829
#print axioms psf13_t02831
#print axioms psf13_t02832
#print axioms psf13_t02834
#print axioms psf13_t02836
#print axioms psf13_t02838
#print axioms psf13_t02840
#print axioms psf13_t02843
#print axioms psf13_t02846
#print axioms psf13_t02848
#print axioms psf13_t02850
#print axioms psf13_t02852
#print axioms psf13_t02854
#print axioms psf13_t02856
#print axioms psf13_t02858
#print axioms psf13_t02860
#print axioms psf13_t02861
#print axioms psf13_t02862
#print axioms psf13_t02864
#print axioms psf13_t02866
#print axioms psf13_t02868
#print axioms psf13_t02870
#print axioms psf13_t02871
#print axioms psf13_t02873
#print axioms psf13_t02875

end FiveSeedForest
