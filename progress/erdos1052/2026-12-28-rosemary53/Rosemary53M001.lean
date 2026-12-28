import Rosa53Complete

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t00858_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00858 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00858_batch.1

theorem psf13_t00884 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00858_batch.2.1

theorem psf13_t00855 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00858_batch.2.2.1

theorem psf13_t00866 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00858_batch.2.2.2.1

theorem psf13_t00880 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00858_batch.2.2.2.2.1

theorem psf13_t00853 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00858_batch.2.2.2.2.2.1

theorem psf13_t00864 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00858_batch.2.2.2.2.2.2.1

theorem psf13_t00878 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00858_batch.2.2.2.2.2.2.2.1

theorem psf13_t00889 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00858_batch.2.2.2.2.2.2.2.2

theorem psf13_t00862 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t00872 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_nil false)
    decide +kernel

theorem psf13_t00876_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00876 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00876_batch.1

theorem psf13_t00870 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00876_batch.2

theorem psf13_t00887_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00887 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00887_batch.1

theorem psf13_t00868 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00887_batch.2

theorem psf13_t00886_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,true,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,true,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00886 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00886_batch.1

theorem psf13_t00861 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00886_batch.2

theorem psf13_t00875_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t00875 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00875_batch.1

theorem psf13_t00882 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t00875_batch.2

theorem psf13_t00863 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00861 psf13_t00862

theorem psf13_t00865 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00863 psf13_t00864

theorem psf13_t00867 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00865 psf13_t00866

theorem psf13_t00869 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00868 psf13_t00867

theorem psf13_t00871 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00869 psf13_t00870

theorem psf13_t00873 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00871 psf13_t00872

theorem psf13_t00877 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00875 psf13_t00876

theorem psf13_t00879 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00877 psf13_t00878

theorem psf13_t00881 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00879 psf13_t00880

theorem psf13_t00883 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00881 psf13_t00882

theorem psf13_t00885 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00883 psf13_t00884

theorem psf13_t00888 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00886 psf13_t00887

theorem psf13_t00890 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,true,false,false,true,false,true,false,true,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t00888 psf13_t00889

#print axioms psf13_t00858_batch
#print axioms psf13_t00858
#print axioms psf13_t00884
#print axioms psf13_t00855
#print axioms psf13_t00866
#print axioms psf13_t00880
#print axioms psf13_t00853
#print axioms psf13_t00864
#print axioms psf13_t00878
#print axioms psf13_t00889
#print axioms psf13_t00862
#print axioms psf13_t00872
#print axioms psf13_t00876_batch
#print axioms psf13_t00876
#print axioms psf13_t00870
#print axioms psf13_t00887_batch
#print axioms psf13_t00887
#print axioms psf13_t00868
#print axioms psf13_t00886_batch
#print axioms psf13_t00886
#print axioms psf13_t00861
#print axioms psf13_t00875_batch
#print axioms psf13_t00875
#print axioms psf13_t00882
#print axioms psf13_t00863
#print axioms psf13_t00865
#print axioms psf13_t00867
#print axioms psf13_t00869
#print axioms psf13_t00871
#print axioms psf13_t00873
#print axioms psf13_t00877
#print axioms psf13_t00879
#print axioms psf13_t00881
#print axioms psf13_t00883
#print axioms psf13_t00885
#print axioms psf13_t00888
#print axioms psf13_t00890

end FiveSeedForest
