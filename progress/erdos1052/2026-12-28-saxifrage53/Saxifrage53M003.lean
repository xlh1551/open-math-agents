import Saxifrage53M002

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

def psf13_k02310 : PnxKey :=
  (4,42194,17,65922142359952509010652228325647361080326182548496059465728,65921973912930559208716276224192576209689772499129152766053,[42193, 22153, 14173, 9241, 9157, 8053, 6793, 5323, 4597, 3001, 1933, 1291, 1213, 1153])

theorem psf13_t02310 : pnxDone false psf13_k02310 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02306 (pnx_nil false))
    decide +kernel

def psf13_k02311 : PnxKey :=
  (4,46094,17,4333990368586402245478678067989786001473925259736580620288,4333970603272251297458855530310238574339466012053473711263,[46093, 22153, 14173, 9241, 9157, 8053, 6793, 5323, 4597, 3001, 1933, 1291, 1153, 73])

theorem psf13_t02311 : pnxDone false psf13_k02311 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02307 (pnx_cons psf13_t02308 (pnx_nil false)))
    decide +kernel

def psf13_k02312 : PnxKey :=
  (4,57038,17,6505346623048292885553567978852564239980925902480401756061696,6505289875511649197485742150995668100083538484092264040605763,[57037, 22153, 14173, 9241, 9157, 8053, 6793, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 73])

theorem psf13_t02312 : pnxDone false psf13_k02312 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02313 : PnxKey :=
  (4,49058,17,4333996049541110167247509377446257742904846592343818633216,4333970603272251297458855530310238574339466012053473711263,[49057, 22153, 14173, 9241, 9157, 8053, 6793, 5323, 4597, 3001, 1933, 1213, 1153, 73])

theorem psf13_t02313 : pnxDone false psf13_k02313 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02309 (pnx_nil false))
    decide +kernel

def psf13_k02314 : PnxKey :=
  (5,22154,18,228109705035268085122063501897104133807210263600133308416,228103715961697436708360817384749398649445579581761774277,[22153, 14173, 9241, 9157, 8053, 6793, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 73])

theorem psf13_t02314 : pnxDone false psf13_k02314 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02310 (pnx_cons psf13_t02311 (pnx_cons psf13_t02312 (pnx_cons psf13_t02313 (pnx_nil false)))))
    decide +kernel

def psf13_k02315 : PnxKey :=
  (5,42194,18,5951531834058819032244141048674884763266932925427351552,5951247983473012477089128484625131011076083100038742689,[42193, 14173, 9241, 9157, 8053, 6793, 5323, 4597, 3001, 1933, 1291, 1213, 1153])

theorem psf13_t02315 : pnxDone false psf13_k02315 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

theorem psf13_t02316 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,true,true,false,true,false,true,false,false,false,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t02314 (pnx_cons psf13_t02315 (pnx_nil false)))
    decide +kernel

#print axioms psf13_t02310
#print axioms psf13_t02311
#print axioms psf13_t02312
#print axioms psf13_t02313
#print axioms psf13_t02314
#print axioms psf13_t02315
#print axioms psf13_t02316

end FiveSeedForest
