import SevenBorderData18
import TensorFixedBorderGeometry
namespace TensorFixedBorder.SevenData18

private def newXPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x6cecaca0b
  | 1 => 0x575c59475
  | 2 => 0x2c1a24338
  | 3 => 0x5941d1bd9
  | 4 => 0x507d22598
  | 5 => 0x21239387b
  | 6 => 0x48cea801e
  | _ => 0

def newX (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => newXPart0 i
  | _ => 0

private def newYPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x14ba67cc790b9e105f61c6f2b
  | 1 => 0x5939a332fcc300a059cfbf138
  | 2 => 0x3a230b2f1d95619da9515011b
  | 3 => 0xa195cb534b364d509b7dc96af
  | 4 => 0x2028d534cccdf129886acf954
  | 5 => 0x5439523357c17438c6b509fb6
  | 6 => 0xc0976aed8876de7670eb0bc26
  | _ => 0

def newY (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => newYPart0 i
  | _ => 0

private def newZPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x48471705ba93c4e1e8fccd66b6
  | 1 => 0xb1b9e459572072b79e6770f116
  | 2 => 0x14eb98e4c8b4d468562bb15700e
  | 3 => 0x1a05125bab6ea15d99f2dd9f01b
  | 4 => 0xb46e64f1ee2905194fb7cabfd1
  | 5 => 0x6ac1b3351a6d6493719a81a02c
  | 6 => 0x9d92ebe4b081ceabf0c219a01c
  | _ => 0

def newZ (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => newZPart0 i
  | _ => 0

private def oldXPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x504342400
  | 1 => 0x57cf01799
  | 2 => 0xf32e4d58
  | 3 => 0x23963d329
  | 4 => 0x4cc75316
  | 5 => 0x64ee20fc1
  | 6 => 0x606ae2767
  | 7 => 0x6deea6050
  | 8 => 0x3bb85988c
  | 9 => 0x693cd983c
  | 10 => 0x1d408d00d
  | 11 => 0xcef22fc
  | 12 => 0x9e40bae5
  | 13 => 0x27a321128
  | 14 => 0x583e608c4
  | 15 => 0x792c4fad9
  | _ => 0

private def oldXPart1 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x7b2a4e755
  | 1 => 0x72805546d
  | 2 => 0x398475491
  | 3 => 0x4488eb894
  | 4 => 0x79427da0f
  | 5 => 0x580c43fd3
  | 6 => 0x2842cf973
  | 7 => 0x672bc6f5b
  | 8 => 0x4e90e1131
  | 9 => 0x7ad4a30a8
  | 10 => 0x39263e731
  | 11 => 0x4b0b56562
  | 12 => 0x26671d3b0
  | 13 => 0x72b9909ab
  | 14 => 0x3d6b524c5
  | 15 => 0x5c3e519ec
  | _ => 0

private def oldXPart2 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x6d3639bd7
  | 1 => 0x4138e4662
  | 2 => 0x653521a39
  | 3 => 0x19159ef48
  | 4 => 0x5c55ce296
  | 5 => 0x39b01c40b
  | 6 => 0x64d13dcc2
  | 7 => 0xee3ed770
  | 8 => 0x790ce9df7
  | 9 => 0x758e72928
  | 10 => 0x7305ed309
  | 11 => 0x60989b42f
  | 12 => 0x681dd19bb
  | 13 => 0x32a5d8dd4
  | 14 => 0x7b4ac485b
  | 15 => 0xb4fc8b3e
  | _ => 0

private def oldXPart3 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x48a9e45ac
  | 1 => 0x590d54705
  | 2 => 0x3ce7068f
  | 3 => 0x1f9cae167
  | 4 => 0x3ad702314
  | 5 => 0x5f3cbdcbe
  | 6 => 0x397bf11a
  | 7 => 0x2ea5db833
  | 8 => 0x52e39e950
  | _ => 0

def oldX (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => oldXPart0 i
  | 1 => oldXPart1 i
  | 2 => oldXPart2 i
  | 3 => oldXPart3 i
  | _ => 0

private def oldYPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0xaac047456496368f399a19
  | 1 => 0x16555002c8dd6ac04285642
  | 2 => 0x2593fa70cbf59d0313cab39
  | 3 => 0x2e69cb3d6315095086add60
  | 4 => 0x2048b4dac26c3b017930449
  | 5 => 0xca224f502955c3626c100d
  | 6 => 0x19c80b026e7150d69cc24f1
  | 7 => 0x27cb30ae6d25c49628ab18b
  | 8 => 0x1cc5a8fb76b110db89d8d76
  | 9 => 0x3439f2a7640b747191463b7
  | 10 => 0x1c0b2bcbd4dc70b1af7eb3d
  | 11 => 0x12ed042a92960d1287f6b69
  | 12 => 0x293c97a46ec84507546ecce
  | 13 => 0x1bbf735ba90e7288f5a423c
  | 14 => 0x2209ea736b10264f787a2bd
  | 15 => 0x3473b5b844b5261a2055e80
  | _ => 0

private def oldYPart1 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x229be27673974eb32c34823
  | 1 => 0x2ed1838879ea471a026cdf0
  | 2 => 0x948cb44f2235a73cd236a1
  | 3 => 0xbe8488178f95690f3d4202
  | 4 => 0x180d93c5799f6956dee2185
  | 5 => 0x1cad860abd2b28e3b0f00ed
  | 6 => 0x240709e15e579a8b59150f3
  | 7 => 0x24ad9fb7639b68dcd11251c
  | 8 => 0x2188e7329c95b83c2d1dd65
  | 9 => 0x2d1cc6d3475639e75474f4b
  | 10 => 0x2abac0ad084f68a437c74ce
  | 11 => 0x2b294489e0c9e491dd31fb1
  | 12 => 0x1e3ca505ae68db0bb501ee2
  | 13 => 0x176cf4357ba0a20f77610f3
  | 14 => 0x7094e073a276b83443711a
  | 15 => 0x157ae141b3c086bfa2d4e08
  | _ => 0

private def oldYPart2 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x262c7a4a6d805bc42a49397
  | 1 => 0x3be07c49ed867270c06037
  | 2 => 0x3306cc0625f71e67124dd40
  | 3 => 0x2742ad1241d9377640937a6
  | 4 => 0x27a366a102eec6fa191dcf4
  | 5 => 0x4a85da7d25ebe7000154a8
  | 6 => 0x375261b27e36098db90af89
  | 7 => 0x3a5528de295461132cf54d9
  | 8 => 0x269df44aa9663fa887369b
  | 9 => 0x2f86b45900c9745f7ae8243
  | 10 => 0x1cf845e5945a31e4e3ad3d4
  | 11 => 0xd9ab98a2b70e978144ee1
  | 12 => 0x52f365aae6c039f30e0023
  | 13 => 0xf010c2cc35bb83e6680bab
  | 14 => 0x2dc003065c6bacfcd6b0c
  | 15 => 0x8f7ab110b2c8456a0df5da
  | _ => 0

private def oldYPart3 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x3c1803bc87b33b957dcbfb9
  | 1 => 0x502aa673396b3bf9c921e5
  | 2 => 0x9d33e336490046e85aa892
  | 3 => 0x3603210d961b0b710bb1481
  | 4 => 0xcf80162011414426c5e97a
  | 5 => 0x35e03e579b40a9f93ec3219
  | 6 => 0x2cb95ac46e46bce07d59c49
  | 7 => 0x2e56c8169d2a24f334dde91
  | 8 => 0x285818a7b6ae8bd3c488c1d
  | _ => 0

def oldY (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => oldYPart0 i
  | 1 => oldYPart1 i
  | 2 => oldYPart2 i
  | 3 => oldYPart3 i
  | _ => 0

private def oldZPart0 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0xe8e2534e90b97ea754f4121
  | 1 => 0x25538ce458193c7ad56e9e20
  | 2 => 0x1bd99f6bbb543e5103cb4c7
  | 3 => 0x13d7765f56510f59b7b9b8
  | 4 => 0x5b0923b8fd30c599a8176213
  | 5 => 0x5aa79476e77bd61d3ac68b63
  | 6 => 0x16a1be424124d1b933455396
  | 7 => 0x5137367cc6163eb241c47ac0
  | 8 => 0x14b4bdb6b41cbd70f039c48b
  | 9 => 0x4dbae2a92600064c4951bcae
  | 10 => 0xf436ebb8a2c1dcba1bca952
  | 11 => 0x3be8580dc03d36a0d9aca2b
  | 12 => 0x758c7e97754f8c236b7f635d
  | 13 => 0x5db349dd7bea2aaf7506c867
  | 14 => 0x1f94f52f0b906407c346ee0
  | 15 => 0x392fdc9a0a44a67b9bd6d70a
  | _ => 0

private def oldZPart1 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x2cae34f62b382d4ce8373d22
  | 1 => 0x140a24070b0882aa85312416
  | 2 => 0x59c15a0f333005e37dc32603
  | 3 => 0x52983f680ecb95b8a08c69dd
  | 4 => 0x52ef3ddb78527be835b62695
  | 5 => 0x55a7851c5937b16d952066d1
  | 6 => 0x3f78e032363521b51fde7669
  | 7 => 0x21097078acd2f29e4c63a8e0
  | 8 => 0x77c83194ac695b43d892d0d9
  | 9 => 0x435228ba19f25489f75396ad
  | 10 => 0x40135bf601d95754e889e500
  | 11 => 0x976393ce9390acfaa82b13
  | 12 => 0x632cd849e86025740538270c
  | 13 => 0x450d72713c948550346e2343
  | 14 => 0x1cee7b338df89a2090ae9c8b
  | 15 => 0x31c045c1e3aa0e23369c8aec
  | _ => 0

private def oldZPart2 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x232fd673a948d8d62a321ba0
  | 1 => 0x46c5a0dde500a30ea7897811
  | 2 => 0x38bbed0c9d9e55b3a3c9f84
  | 3 => 0x682a1bf56a8f3582a5e8a43c
  | 4 => 0x2db68496ed202532703e3e2e
  | 5 => 0x4d193edcb366ceeea05521f0
  | 6 => 0x3a187b96d7faf4e6c63c8125
  | 7 => 0x59029f1782a574a6e2348014
  | 8 => 0xe214e1067ed17d23c5669ce
  | 9 => 0x2621a9e65f45241f23129f3a
  | 10 => 0x5561e6a4d0203a122a64b4f7
  | 11 => 0x49aba5d26026d7c25ae4ce7d
  | 12 => 0x2cb7b7b009172608c0cc1e59
  | 13 => 0x1699c2b3ba97b95a6c3be2eb
  | 14 => 0x142416ade8cce1213da46f3b
  | 15 => 0x748522fc713d05d3b207bf30
  | _ => 0

private def oldZPart3 (i : ℕ) : ℕ :=
  match i%16 with
  | 0 => 0x35734b3ae78b413d912210ae
  | 1 => 0x136e32ba2f8f00cea51522
  | 2 => 0x7507c5f6d12bb98963190c8b
  | 3 => 0xb1e6f0a135c8eb25f1dc7d4
  | 4 => 0x393d354ac626bc07662b5312
  | 5 => 0x2197e1c771a5aa26e81dd95e
  | 6 => 0x59799206796d350e5d71b475
  | 7 => 0x67bde827b2ece4ae091bc008
  | 8 => 0x3b407445a1e72c687ab1ae65
  | _ => 0

def oldZ (i : ℕ) : ℕ :=
  match i/16 with
  | 0 => oldZPart0 i
  | 1 => oldZPart1 i
  | 2 => oldZPart2 i
  | 3 => oldZPart3 i
  | _ => 0

def points : Points := ⟨(fun t j => (newX t >>> (5*j))%32),
  (fun t j => (newY t >>> (5*j))%32),
  (fun t j => (newZ t >>> (5*j))%32),
  (fun t j => (oldX t >>> (5*j))%32),
  (fun t j => (oldY t >>> (5*j))%32),
  (fun t j => (oldZ t >>> (5*j))%32)⟩

def productCheck (i : ℕ) : Bool :=
  let s := atRow points 6 18 57 i
  (decide (sparseDot s (fun _ => 1 : _ → ℕ)*32 < 67108864)) &&
    (sparseDot s (fun j => word j.val) == 67108864^i + 31*quotient i)
end TensorFixedBorder.SevenData18
