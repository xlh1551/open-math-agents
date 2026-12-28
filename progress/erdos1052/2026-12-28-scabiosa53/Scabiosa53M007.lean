import Scabiosa53M006

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02032_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02032 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02032_batch.1

theorem psf13_t02038 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02032_batch.2.1

theorem psf13_t02034 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02032_batch.2.2.1

theorem psf13_t02036 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02032_batch.2.2.2.1

theorem psf13_t02040 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02032_batch.2.2.2.2

def psf13_k02023 : PnxKey :=
  (3,2166722,16,19804601438436723002027411194589272726653127067755077435392,19804599845332692637755023372683495257424648485459544427417,[2166721, 73453, 22153, 14173, 9241, 9157, 8053, 6277, 5323, 4597, 1291, 1213, 1153])

theorem psf13_t02023 : pnxDone false psf13_k02023 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02024 : PnxKey :=
  (4,73454,17,54860417115769502145485515666264745163485316596214267904,54860387383193054398213361143167576890372987494347768497,[73453, 22153, 14173, 9241, 9157, 8053, 6277, 5323, 4597, 3001, 1291, 1213, 1153])

theorem psf13_t02024 : pnxDone false psf13_k02024 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02022 (pnx_cons psf13_t02023 (pnx_nil false)))
    decide +kernel

def psf13_k02025 : PnxKey :=
  (4,142358,17,205522913753594474013529686238912453984882764788238760542208,205521448081489390474233096463659208183150467203167358623577,[142357, 22153, 14173, 9241, 9157, 8053, 6277, 5323, 4597, 3001, 1933, 1291, 1213, 1153])

theorem psf13_t02025 : pnxDone false psf13_k02025 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02026 : PnxKey :=
  (5,22154,18,2887429683873563983696336481366036850803020080336601088,2887388809641739705169124270693030362651209868123566763,[22153, 14173, 9241, 9157, 8053, 6277, 5323, 4597, 3001, 1933, 1291, 1213, 1153])

theorem psf13_t02026 : pnxDone false psf13_k02026 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02024 (pnx_cons psf13_t02025 (pnx_nil false)))
    decide +kernel

theorem psf13_t02027 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t02026 (pnx_nil false))
    decide +kernel

theorem psf13_t02028 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t02014 (pnx_cons psf13_t02015 (pnx_cons psf13_t02016 (pnx_cons psf13_t02017 (pnx_cons psf13_t02018 (pnx_cons psf13_t02019 (pnx_cons psf13_t02020 (pnx_nil false))))))))
    decide +kernel

theorem psf13_t02029 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02027 psf13_t02028

theorem psf13_t02030 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t01990 (pnx_cons psf13_t01991 (pnx_cons psf13_t01992 (pnx_cons psf13_t01993 (pnx_cons psf13_t01994 (pnx_cons psf13_t01995 (pnx_nil false)))))))
    decide +kernel

theorem psf13_t02031 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02029 psf13_t02030

theorem psf13_t02033 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02031 psf13_t02032

theorem psf13_t02035 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02033 psf13_t02034

theorem psf13_t02037 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02035 psf13_t02036

theorem psf13_t02039 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02037 psf13_t02038

theorem psf13_t02041 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02039 psf13_t02040

#print axioms psf13_t02032_batch
#print axioms psf13_t02032
#print axioms psf13_t02038
#print axioms psf13_t02034
#print axioms psf13_t02036
#print axioms psf13_t02040
#print axioms psf13_t02023
#print axioms psf13_t02024
#print axioms psf13_t02025
#print axioms psf13_t02026
#print axioms psf13_t02027
#print axioms psf13_t02028
#print axioms psf13_t02029
#print axioms psf13_t02030
#print axioms psf13_t02031
#print axioms psf13_t02033
#print axioms psf13_t02035
#print axioms psf13_t02037
#print axioms psf13_t02039
#print axioms psf13_t02041

end FiveSeedForest
