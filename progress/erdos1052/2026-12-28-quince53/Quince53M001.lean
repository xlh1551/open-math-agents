import Pyrethrum53Complete

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t03881_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03881 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03881_batch.1

theorem psf13_t03905 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03881_batch.2.1

theorem psf13_t03895 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03881_batch.2.2.1

theorem psf13_t03903 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03881_batch.2.2.2.1

theorem psf13_t03885 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03881_batch.2.2.2.2.1

theorem psf13_t03883 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03881_batch.2.2.2.2.2

theorem psf13_t03891 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03898 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03878 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t03892_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03892 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03892_batch.1

theorem psf13_t03899 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03892_batch.2

theorem psf13_t03901_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03901 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03901_batch.1

theorem psf13_t03880 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03901_batch.2

theorem psf13_t03887_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t03887 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03887_batch.1

theorem psf13_t03889 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t03887_batch.2

theorem psf13_t03882 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03880 psf13_t03881

theorem psf13_t03884 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03882 psf13_t03883

theorem psf13_t03886 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03884 psf13_t03885

theorem psf13_t03888 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03887 psf13_t03886

theorem psf13_t03890 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03888 psf13_t03889

theorem psf13_t03893 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03891 psf13_t03892

theorem psf13_t03894 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03893 psf13_t03890

theorem psf13_t03896 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03895 psf13_t03894

theorem psf13_t03900 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03898 psf13_t03899

theorem psf13_t03902 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03901 psf13_t03900

theorem psf13_t03904 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03903 psf13_t03902

theorem psf13_t03906 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,true,true,true,false,true,false,true,false,true,true,false,true,true,true,true,true,true] = true :=
  pnx_join psf13_t03905 psf13_t03904

#print axioms psf13_t03881_batch
#print axioms psf13_t03881
#print axioms psf13_t03905
#print axioms psf13_t03895
#print axioms psf13_t03903
#print axioms psf13_t03885
#print axioms psf13_t03883
#print axioms psf13_t03891
#print axioms psf13_t03898
#print axioms psf13_t03878
#print axioms psf13_t03892_batch
#print axioms psf13_t03892
#print axioms psf13_t03899
#print axioms psf13_t03901_batch
#print axioms psf13_t03901
#print axioms psf13_t03880
#print axioms psf13_t03887_batch
#print axioms psf13_t03887
#print axioms psf13_t03889
#print axioms psf13_t03882
#print axioms psf13_t03884
#print axioms psf13_t03886
#print axioms psf13_t03888
#print axioms psf13_t03890
#print axioms psf13_t03893
#print axioms psf13_t03894
#print axioms psf13_t03896
#print axioms psf13_t03900
#print axioms psf13_t03902
#print axioms psf13_t03904
#print axioms psf13_t03906

end FiveSeedForest
