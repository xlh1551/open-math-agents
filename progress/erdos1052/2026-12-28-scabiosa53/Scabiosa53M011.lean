import Scabiosa53M010

open scoped Nat BigOperators
namespace FiveSeedForest

set_option maxHeartbeats 240000000
set_option maxRecDepth 48000
set_option exponentiation.threshold 6200

theorem psf13_t02159_batch : pytBlock (ppvVector false) (ppvMasks false) [] [false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02159 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02159_batch.1

theorem psf13_t02128 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02159_batch.2.1

theorem psf13_t02155 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02159_batch.2.2.1

theorem psf13_t02132 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02159_batch.2.2.2.1

theorem psf13_t02130 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02159_batch.2.2.2.2.1

theorem psf13_t02134 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02159_batch.2.2.2.2.2.1

theorem psf13_t02147 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02159_batch.2.2.2.2.2.2.1

theorem psf13_t02151 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02159_batch.2.2.2.2.2.2.2.1

theorem psf13_t02153 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02159_batch.2.2.2.2.2.2.2.2.1

theorem psf13_t02157 : pnxPiece false (ppvVector false) (ppvMasks false) [true,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02159_batch.2.2.2.2.2.2.2.2.2

theorem psf13_t02126_batch : pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true ∧
    pytBlock (ppvVector false) (ppvMasks false) [] [true,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by decide +kernel

theorem psf13_t02126 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02126_batch.1

theorem psf13_t02149 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pyt_block (pnx_nil false) psf13_t02126_batch.2

theorem psf13_t02127 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02125 psf13_t02126

theorem psf13_t02129 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02127 psf13_t02128

theorem psf13_t02131 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02129 psf13_t02130

theorem psf13_t02133 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02131 psf13_t02132

theorem psf13_t02135 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02133 psf13_t02134

def psf13_k02137 : PnxKey :=
  (3,20578718,15,47342280730498909237937929558905639375460355412547600384,47342280671295694411169226249664969531017007083007160699,[20578717, 58321, 57037, 18481, 14173, 12553, 8053, 4597, 3001, 1291, 1213, 1153])

theorem psf13_t02137 : pnxDone false psf13_k02137 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02138 : PnxKey :=
  (3,21812054,15,8853006520928547144674645853737314715173166269067321933824,8853006485532294854888645308687349302300180324522339050713,[21812053, 57037, 18481, 14173, 12553, 8053, 5323, 4597, 3001, 1933, 1291, 1213, 1153])

theorem psf13_t02138 : pnxDone false psf13_k02138 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02139 : PnxKey :=
  (3,22043054,15,452544862963711587712464853822207504394731995249788629024768,452544860936915542876366633720547443746991570706465449121741,[22043053, 58321, 57037, 18481, 14173, 12553, 8053, 5323, 4597, 3001, 1933, 1291, 1213])

theorem psf13_t02139 : pnxDone false psf13_k02139 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02140 : PnxKey :=
  (4,58322,16,47342283031044697903913035681310139078023900820181876736,47342280671295694411169226249664969531017007083007160699,[58321, 57037, 18481, 14173, 12553, 8053, 5323, 4597, 3001, 1933, 1291, 1213, 1153])

theorem psf13_t02140 : pnxDone false psf13_k02140 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02137 (pnx_cons psf13_t02138 (pnx_cons psf13_t02139 (pnx_nil false))))
    decide +kernel

def psf13_k02141 : PnxKey :=
  (5,57038,17,391265246154276236513195644765890280269671648211238912,391258517944592515794786993798884045710884356057910419,[57037, 18481, 14173, 12553, 8053, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 241])

theorem psf13_t02141 : pnxDone false psf13_k02141 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02140 (pnx_nil false))
    decide +kernel

def psf13_k02142 : PnxKey :=
  (4,46094,17,2887452338785162872738215766806918407584646227703103488,2887388809641739705169124270693030362651209868123566763,[46093, 22153, 14173, 12553, 9241, 8053, 5323, 4597, 3001, 1933, 1291, 1153, 241])

theorem psf13_t02142 : pnxDone false psf13_k02142 = true :=
  by
    apply pyt_done (pnx_nil false)
    decide +kernel

def psf13_k02143 : PnxKey :=
  (5,22154,18,151974472780960343854010618754986311518025551567650816,151967832086407352903638119510159492771116308848608777,[22153, 14173, 12553, 9241, 8053, 5323, 4597, 3001, 1933, 1291, 1213, 1153, 241])

theorem psf13_t02143 : pnxDone false psf13_k02143 = true :=
  by
    apply pyt_done (pnx_cons psf13_t02142 (pnx_nil false))
    decide +kernel

theorem psf13_t02144 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t02143 (pnx_nil false))
    decide +kernel

theorem psf13_t02145 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  by
    apply pyt_block (pnx_cons psf13_t02141 (pnx_nil false))
    decide +kernel

theorem psf13_t02146 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02144 psf13_t02145

theorem psf13_t02148 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02146 psf13_t02147

theorem psf13_t02150 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02148 psf13_t02149

theorem psf13_t02152 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02150 psf13_t02151

theorem psf13_t02154 : pnxPiece false (ppvVector false) (ppvMasks false) [false,false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02152 psf13_t02153

theorem psf13_t02156 : pnxPiece false (ppvVector false) (ppvMasks false) [false,true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02154 psf13_t02155

theorem psf13_t02158 : pnxPiece false (ppvVector false) (ppvMasks false) [true,false,false,false,true,false,false,false,false,false,true,false,false,true,false,false,false,false,true,false,false,true,false,false,true,true,true,false,false,false,false,true,false,true,true,false,false,true,true,true,false,true,false,true,true,true,true,true,true,true] = true :=
  pnx_join psf13_t02156 psf13_t02157

#print axioms psf13_t02159_batch
#print axioms psf13_t02159
#print axioms psf13_t02128
#print axioms psf13_t02155
#print axioms psf13_t02132
#print axioms psf13_t02130
#print axioms psf13_t02134
#print axioms psf13_t02147
#print axioms psf13_t02151
#print axioms psf13_t02153
#print axioms psf13_t02157
#print axioms psf13_t02126_batch
#print axioms psf13_t02126
#print axioms psf13_t02149
#print axioms psf13_t02127
#print axioms psf13_t02129
#print axioms psf13_t02131
#print axioms psf13_t02133
#print axioms psf13_t02135
#print axioms psf13_t02137
#print axioms psf13_t02138
#print axioms psf13_t02139
#print axioms psf13_t02140
#print axioms psf13_t02141
#print axioms psf13_t02142
#print axioms psf13_t02143
#print axioms psf13_t02144
#print axioms psf13_t02145
#print axioms psf13_t02146
#print axioms psf13_t02148
#print axioms psf13_t02150
#print axioms psf13_t02152
#print axioms psf13_t02154
#print axioms psf13_t02156
#print axioms psf13_t02158

end FiveSeedForest
