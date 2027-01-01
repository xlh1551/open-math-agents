#!/usr/bin/env bash
# Run with Lean 4.33.1 in PATH and Mathlib and its packages on LEAN_PATH.
set -euo pipefail
cd "$(dirname "$0")"
here=$PWD
sha256sum -c --quiet SHA256SUMS
python3 -B audit.py
python3 -B check.py | cmp - independent.log
scratch=$(mktemp -d)
scratch=$(cd "$scratch" && pwd)
trap 'rm -rf -- "$scratch"' EXIT
export LEAN_NAT_MAX_SIZE=40000000000
if [[ ${PREBUILT:-0} != 1 ]];then
  if [[ ${PREBUILT_GROUPS:-0} != 1 ]];then
  (
    cd ../2026-12-26
    sha256sum -c --quiet - <<'HASH'
2928ab198f6cb0fe0998e29ebc5a7b50203e395277f1b4a76767abd1d8ccc9d3  dependencies.tar.xz
9d4e2ac9eec361073c63139c066de0d9e91e9a3d9cfdeb7d645cac6dbc7682ca  portable-base.tar.xz
HASH
    mkdir "$scratch/base" "$scratch/dependencies"
    tar -xJf portable-base.tar.xz -C "$scratch/base"
    tar -xJf dependencies.tar.xz -C "$scratch/dependencies"
  )
  if [[ ${CAMELLIA_FULL_UPSTREAM:-0} != 1 ]];then
    (cd "$scratch/base";sha256sum --quiet -c SOURCES;bash build.sh)
    export LEAN_PATH="$scratch/base:$LEAN_PATH"
  fi
  export LEAN_PATH="$scratch/dependencies:$LEAN_PATH"
  (
    cd "$scratch/dependencies"
    for i in {0..9};do
      m="SapDependency00$i"
      echo "Checking $m"
      opts=(-j2 -DElab.async=true)
      if grep -q 'decide +kernel' "$m.lean";then opts=(-j1 -DElab.async=false);fi
      lean "${opts[@]}" -M5300 -o "$m.olean" "$m.lean" >"$m.log" 2>&1 || { tail -30 "$m.log";exit 1; }
      if grep -E 'error:|sorryAx|uses .sorry.' "$m.log";then exit 1;fi
    done
  )
  fi
  (
    cd ../2026-12-27-adonis
    echo '5e5c95964cb0beb4b3246550a1f40781b34372a1a7eb59139f08017f3840258c  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/adonis"
  )
  export LEAN_PATH="$scratch/adonis:$LEAN_PATH"
  (
    cd ../2026-12-27-ageratum
    echo 'a23c33d424eee170aeb8b99e375a470072ef83949bbcff92fa1200131995ab1a  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/ageratum"
  )
  export LEAN_PATH="$scratch/ageratum:$LEAN_PATH"
  (
    cd ../2026-12-27-agrostemma
    echo '2fc69466d14278c2490b5ecf1ade29b0f8086a10b52af72891700613e7b9bd23  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/agrostemma"
  )
  export LEAN_PATH="$scratch/agrostemma:$LEAN_PATH"
  (
    cd ../2026-12-27-ajuga
    echo '582dd21f899834c998f26090e0a7c2d9a8f1223f5b361fc1ffb6fe79220a1938  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/ajuga"
  )
  export LEAN_PATH="$scratch/ajuga:$LEAN_PATH"
  (
    cd ../2026-12-27-alchemilla
    echo '5430c2c07e46a2d870b84160e60651e421fbab2b5e457cd4a71641901f956ac3  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/alchemilla"
  )
  export LEAN_PATH="$scratch/alchemilla:$LEAN_PATH"
  (
    cd ../2026-12-27-alliumnorm
    echo 'ea8233f98c90f31b31cb71575d89ee19788cb30b929db9883cc629620ff6b911  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/alliumnorm"
  )
  export LEAN_PATH="$scratch/alliumnorm:$LEAN_PATH"
  (
    cd ../2026-12-27-alnus
    echo '34984f655f7ff59237db693033edb245bbe53f3d5f4de1e87a3cbc084049cf6d  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/alnus"
  )
  export LEAN_PATH="$scratch/alnus:$LEAN_PATH"
  (
    cd ../2026-12-27-alyssum
    echo 'e1a3c0df9f5928345bcbf4c086471c45a8ce022d79e13aedae9d63b681efffa0  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/alyssum"
  )
  export LEAN_PATH="$scratch/alyssum:$LEAN_PATH"
  (
    cd ../2026-12-27-amaryllis
    echo '32989957bf83f620f0760856546a9c3fc07ea5b9a451b6ead09234673aa11a1f  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/amaryllis"
  )
  export LEAN_PATH="$scratch/amaryllis:$LEAN_PATH"
  (
    cd ../2026-12-27-ambrosia
    echo '4643de456b48bb27ef096ca4291db1293fa6b71e84715e19def327efbbc7869d  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/ambrosia"
  )
  export LEAN_PATH="$scratch/ambrosia:$LEAN_PATH"
  (
    cd ../2026-12-27-anagallis
    echo '58dc21121d43317721a301d148e8ed1e59cde894a6b751a4cb81d98520a7640a  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/anagallis"
  )
  export LEAN_PATH="$scratch/anagallis:$LEAN_PATH"
  (
    cd ../2026-12-27-andromeda
    echo '5e2b45620e342dc5536ff08d97f2c2bea3bd6dda7dd3add5d34507ad81592058  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/andromeda"
  )
  export LEAN_PATH="$scratch/andromeda:$LEAN_PATH"
  (
    cd ../2026-12-27-anemone
    echo '5e438dccc9e72612a24ea2473d79a48506d86b1e96ed1cd6bacc53b967023912  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/anemone"
  )
  export LEAN_PATH="$scratch/anemone:$LEAN_PATH"
  (
    cd ../2026-12-27-angelica
    echo '704f92fdf1e5d7e7391ce679a82144aa7402450542b18bcdc5716c6fbd77611d  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/angelica"
  )
  export LEAN_PATH="$scratch/angelica:$LEAN_PATH"
  (
    cd ../2026-12-27-anthyllis
    echo '98b9ade6a550789d3281c3976be0cc10d0762185f4fbd2ff7b1b4df17cd0393a  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/anthyllis"
  )
  export LEAN_PATH="$scratch/anthyllis:$LEAN_PATH"
  (
    cd ../2026-12-27-antirrhinum
    echo '567e0df59bcb484a1321312edd1cda4813c2bce31733970418df499d722c84ff  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/antirrhinum"
  )
  export LEAN_PATH="$scratch/antirrhinum:$LEAN_PATH"
  (
    cd ../2026-12-27-aphelandra
    echo '6cfebc4aa9fc3f2900900be5e886a08966ca8e05aba6cc240533e8f029c92c0a  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/aphelandra"
  )
  export LEAN_PATH="$scratch/aphelandra:$LEAN_PATH"
  (
    cd ../2026-12-27-arctotis
    echo 'e5ebf951e83109af35e998db98668a14e59ee4232ea44225775a45575bc94d59  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/arctotis"
  )
  export LEAN_PATH="$scratch/arctotis:$LEAN_PATH"
  (
    cd ../2026-12-27-armeria
    echo '181281012ab6dfcee79b4f054cbb9d079579eb1d6d27916b1548dce2494ea0b9  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/armeria"
  )
  export LEAN_PATH="$scratch/armeria:$LEAN_PATH"
  (
    cd ../2026-12-27-arnica
    echo 'f529984f0750f1d278a2fdf7782475aa480411b4db85d46e1df7d19cbd418136  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/arnica"
  )
  export LEAN_PATH="$scratch/arnica:$LEAN_PATH"
  (
    cd ../2026-12-27-asclepias
    echo '31450c4b45c9a96058ef3f2b9fce9dab6aec46abbc92d3af8cbe87493dfb7438  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/asclepias"
  )
  export LEAN_PATH="$scratch/asclepias:$LEAN_PATH"
  (
    cd ../2026-12-27-astrantia
    echo '05a85c34d3e121e871a46ead75aba185e83460c638ef17d934618ba62b7757c4  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/astrantia"
  )
  export LEAN_PATH="$scratch/astrantia:$LEAN_PATH"
  (
    cd ../2026-12-27-aubrieta
    echo '5341325d39c3aefb53c240b54e9c5b8ceabb5776d7d20d5373dd1c2c581c97ed  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/aubrieta"
  )
  export LEAN_PATH="$scratch/aubrieta:$LEAN_PATH"
  (
    cd ../2026-12-27-aurinia
    echo '388efb0d43973ace51cf58d1beb405b2a0a05a34f5f5e29256c05291b2f703ce  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/aurinia"
  )
  export LEAN_PATH="$scratch/aurinia:$LEAN_PATH"
  (
    cd ../2026-12-27-avena
    echo 'c5c967db1ded34f56a5324db3b90b1a07fd7a298046cc68a5eb80679282c53d8  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/avena"
  )
  export LEAN_PATH="$scratch/avena:$LEAN_PATH"
  (
    cd ../2026-12-27-baptisia
    echo 'd19bcde27c3ebebe97a7ca424278a8edeb358ddb5b821c11aacae03419fadbc0  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/baptisia"
  )
  export LEAN_PATH="$scratch/baptisia:$LEAN_PATH"
  (
    cd ../2026-12-27-bartonia
    echo '046929a42a9565e8e46614a8f518136269b8f2cf7b18ef1bfa8d2fd612668d84  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/bartonia"
  )
  export LEAN_PATH="$scratch/bartonia:$LEAN_PATH"
  (
    cd ../2026-12-27-bouvardia
    echo 'ae3cc1f986941db826cbf3d3b81f4c4c3c435be20e912d8ce7e2092118db4fa5  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/bouvardia"
  )
  export LEAN_PATH="$scratch/bouvardia:$LEAN_PATH"
  (
    cd ../2026-12-27-calathea
    echo 'c289c80467235ed3d1f99d9f3817e254a3d2f01f1db60af1bb5b46710fcda0a4  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/calathea"
  )
  export LEAN_PATH="$scratch/calathea:$LEAN_PATH"
  (
    cd ../2026-12-27-calluna
    echo 'd4292b5a6657ccd01f19cef4ee784bd9797fdecb104e54a088a146f68eca591f  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/calluna"
  )
  export LEAN_PATH="$scratch/calluna:$LEAN_PATH"
  (
    cd ../2026-12-27-cananga
    echo 'a802c067e620ddd6be3138ccaab98cfa2398919cde0bc4a5a04e2fde7e4b0d99  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/cananga"
  )
  export LEAN_PATH="$scratch/cananga:$LEAN_PATH"
  (
    cd ../2026-12-27-candytuft
    echo '4e643aee1e6e646aec810837e28b36371a6f32d68dfd0f94e06b68d4c7794394  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/candytuft"
  )
  export LEAN_PATH="$scratch/candytuft:$LEAN_PATH"
  (
    cd ../2026-12-27-canna
    echo 'c4729b01c35a2658bfa8363818f922b9853fa5c3afc16ad8c27f0d850140497d  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/canna"
  )
  export LEAN_PATH="$scratch/canna:$LEAN_PATH"
  (
    cd ../2026-12-27-canterbury
    echo '755a072c214cefd1a57a9ae84e8cf2c2f0c2971e49b71e0eeda43da4ae891307  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/canterbury"
  )
  export LEAN_PATH="$scratch/canterbury:$LEAN_PATH"
  (
    cd ../2026-12-27-cardinal
    echo '66cc11311ad47d72efff9ef8c4e549044636b70d69632e017f2218df3cce493e  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/cardinal"
  )
  export LEAN_PATH="$scratch/cardinal:$LEAN_PATH"
  (
    cd ../2026-12-27-carissa
    echo 'dfe0efb2d215ee79bbc6cf4f62dbf913eb351511dcfcb116e3a42c955deccd82  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/carissa"
  )
  export LEAN_PATH="$scratch/carissa:$LEAN_PATH"
  (
    cd ../2026-12-27-carlina
    echo '6d445275c835b80dc228571758f29d5d7c2f66c18e18c325540bfa734769b928  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/carlina"
  )
  export LEAN_PATH="$scratch/carlina:$LEAN_PATH"
  (
    cd ../2026-12-27-carnation
    echo 'c12fec182ab9503070d6d4b52d341d77d7ac268522186a4b77463be5ee699c31  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/carnation"
  )
  export LEAN_PATH="$scratch/carnation:$LEAN_PATH"
  (
    cd ../2026-12-27-carnelian
    echo '8dedbe4c9c9d04ef5ee19e4d2d1a897e7637bd06c4567ea0c06c492e72967cf0  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/carnelian"
  )
  export LEAN_PATH="$scratch/carnelian:$LEAN_PATH"
  (
    cd ../2026-12-27-caspia
    echo '4bd285c1a765c9d7b0415bbdbc8da963ebac72ddfad7a21fad95efcd8d3b4ba8  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/caspia"
  )
  export LEAN_PATH="$scratch/caspia:$LEAN_PATH"
  (
    cd ../2026-12-27-castanea
    echo '2fe1d409b72e5408b8f9ddb11dc4508cfc8a090ab870ee81212cf758b4f396aa  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/castanea"
  )
  export LEAN_PATH="$scratch/castanea:$LEAN_PATH"
  (
    cd ../2026-12-27-castor
    echo 'fbb7ee57c71bb62d94bbbf3a473d9647a37c573c3cd7119b74e0d9f791ece157  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/castor"
  )
  export LEAN_PATH="$scratch/castor:$LEAN_PATH"
  (
    cd ../2026-12-27-celosia
    echo '72cc6c218218d813b0b3af1f72d35cea7614c2596ce266cad91871d98ad2f008  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/celosia"
  )
  export LEAN_PATH="$scratch/celosia:$LEAN_PATH"
  (
    cd ../2026-12-27-centaurea
    echo '8f356f02a6d8b4b327a0bcc717d2579238911362dc15a867c7ce9eb242d35104  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/centaurea"
  )
  export LEAN_PATH="$scratch/centaurea:$LEAN_PATH"
  (
    cd ../2026-12-27-chervil
    echo 'cabdbb78be51f90bf96475b4d19204b8130fcd94d6285561382a6d6069404324  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/chervil"
  )
  export LEAN_PATH="$scratch/chervil:$LEAN_PATH"
  (
    cd ../2026-12-27-chicory
    echo '4194870f013aefd06b033218b85cbc2b4a0ebb897067455a95e79fdefed453fa  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/chicory"
  )
  export LEAN_PATH="$scratch/chicory:$LEAN_PATH"
  (
    cd ../2026-12-27-chive
    echo '16b7097a000557d9576a3fd84c4f25f90bbc504eb71bb16dee8203155ddd0e80  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/chive"
  )
  export LEAN_PATH="$scratch/chive:$LEAN_PATH"
  (
    cd ../2026-12-27-chrysanthemum
    echo '30c19d690914abad1f305347b22157ad077b68bc61cf687c929868ddbff1e07d  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/chrysanthemum"
  )
  export LEAN_PATH="$scratch/chrysanthemum:$LEAN_PATH"
  (
    cd ../2026-12-27-cineraria
    echo 'd571dd5093a03250eafcc2e56ee963cce52ab221a7dc9b18b71ab2816ec04bca  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/cineraria"
  )
  export LEAN_PATH="$scratch/cineraria:$LEAN_PATH"
  (
    cd ../2026-12-27-cistus
    echo '59e5044fd8f0921b55bf9717268837391cd06933ad94d7fcbd0332f4eace37a2  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/cistus"
  )
  export LEAN_PATH="$scratch/cistus:$LEAN_PATH"
  (
    cd ../2026-12-27-citrus
    echo '807ea997da3b780589347dcdc7170513720dd63ca415cf8bcdd3726a689fc9ee  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/citrus"
  )
  export LEAN_PATH="$scratch/citrus:$LEAN_PATH"
  (
    cd ../2026-12-27-clover
    echo 'a4b6c94f3762de556042e17a83f394c9ed452d1bddba604adf545bd2b62b5c04  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/clover"
  )
  export LEAN_PATH="$scratch/clover:$LEAN_PATH"
  (
    cd ../2026-12-27-coleus
    echo 'b226ce87453393e71f4e9ba9843d78edacf47282552216163bc109847925a847  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/coleus"
  )
  export LEAN_PATH="$scratch/coleus:$LEAN_PATH"
  (
    cd ../2026-12-27-columbine
    echo 'f20b743ba1cb97d627d1c5785a90ea4921e6f49102dc53784103a0da778aae3c  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/columbine"
  )
  export LEAN_PATH="$scratch/columbine:$LEAN_PATH"
  (
    cd ../2026-12-27-comfrey
    echo '2488b16a77ec44c355745e9cbf7669da66fff291fcb5134794ff690b9508b1bc  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/comfrey"
  )
  export LEAN_PATH="$scratch/comfrey:$LEAN_PATH"
  (
    cd ../2026-12-27-coneflower
    echo 'd06f25e1d183cba815ca9b691539b91c6eb58065ee3f2af4a6c0e5100acbc5fd  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/coneflower"
  )
  export LEAN_PATH="$scratch/coneflower:$LEAN_PATH"
  (
    cd ../2026-12-27-coriander
    echo '8f15b8613a7fe286f971cdd30fb149e555b5f2e2e9dffe27766184458dca98f4  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/coriander"
  )
  export LEAN_PATH="$scratch/coriander:$LEAN_PATH"
  (
    cd ../2026-12-27-cornflower
    echo '346fc1066e3fc0a6a281b3c7733f5632f4bc8b6d761bdae3202552e73d5fa99d  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/cornflower"
  )
  export LEAN_PATH="$scratch/cornflower:$LEAN_PATH"
  (
    cd ../2026-12-27-cosmos
    echo '0781eee0436e693271b4f9f0d9df9970a16ef038c9f4be4084c8760c6359e5c2  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/cosmos"
  )
  export LEAN_PATH="$scratch/cosmos:$LEAN_PATH"
  (
    cd ../2026-12-27-cotinus
    echo '7e42e5cc7353c6cca488d72c1d931368400e82fec16c96c841cfd0fd20327813  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/cotinus"
  )
  export LEAN_PATH="$scratch/cotinus:$LEAN_PATH"
  (
    cd ../2026-12-27-crownvetch
    echo 'e72ce67995e051a37fac168d06c16ac8e9288e0d84f2b7769efac5af5ca6d7a2  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/crownvetch"
  )
  export LEAN_PATH="$scratch/crownvetch:$LEAN_PATH"
  (
    cd ../2026-12-27-cryptanthus
    echo '897a559aa86acc341a2f0fbaab521f9f3e6689e3635f2b262346b59bdeed1a59  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/cryptanthus"
  )
  export LEAN_PATH="$scratch/cryptanthus:$LEAN_PATH"
  (
    cd ../2026-12-27-cyclamen
    echo '289e1ff1c65252f8a4561feb21165d5d13748983b2e229a9a1956e34c1a58ff1  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/cyclamen"
  )
  export LEAN_PATH="$scratch/cyclamen:$LEAN_PATH"
  (
    cd ../2026-12-27-cypripedium
    echo '4ac95da5777d73893ff6782bba9a8f1195955f867aa72c817778e876763b89cd  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/cypripedium"
  )
  export LEAN_PATH="$scratch/cypripedium:$LEAN_PATH"
  (
    cd ../2026-12-27-cymbidium
    echo '29d2786af89cda9d0f2fd16dece9db9e76ed7d290cd97ee7ff6bd92a80020dd3  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/cymbidium"
  )
  export LEAN_PATH="$scratch/cymbidium:$LEAN_PATH"
  (
    cd ../2026-12-27-cynara
    echo 'bb2ac43c66a12cf914cfb7e7e7dcebf6ce3e313a956d060de0a0ef9e312599fb  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/cynara"
  )
  export LEAN_PATH="$scratch/cynara:$LEAN_PATH"
  (
    cd ../2026-12-27-deutzia
    echo 'afa54454a217fc93af103a8e303911771283a6f5e25b76d8699120b55fda45c2  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/deutzia"
  )
  export LEAN_PATH="$scratch/deutzia:$LEAN_PATH"
  (
    cd ../2026-12-27-digitalis
    echo '5c59bcf197f647ccfa6e5119663b3c7f3719c2565a6865c47d6fa14a1ed6ef2a  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/digitalis"
  )
  export LEAN_PATH="$scratch/digitalis:$LEAN_PATH"
  (
    cd ../2026-12-27-cytisus
    echo 'af7a8c5c0c78e9f773999a8dd991a24555d3c90978eebf305dd47ef7007796b8  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/cytisus"
  )
  export LEAN_PATH="$scratch/cytisus:$LEAN_PATH"
  (
    cd ../2026-12-27-diascia
    echo 'c64c72705037a2673aee69833c5be745bd5086f8a6be70783fc4e813060661c2  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/diascia"
  )
  export LEAN_PATH="$scratch/diascia:$LEAN_PATH"
  (
    cd ../2026-12-27-dimorphotheca
    echo '7eeac13ca848997add37fe93c288bda7a0cd44cb547a06bd5fe3c2c4cd3319f6  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/dimorphotheca"
  )
  export LEAN_PATH="$scratch/dimorphotheca:$LEAN_PATH"
  (
    cd ../2026-12-27-diphylleia
    echo '28f0ab2cd2e42eec5cacfa2a06f3ca014e40ca036cadfddab4d59167ec03e3b4  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/diphylleia"
  )
  export LEAN_PATH="$scratch/diphylleia:$LEAN_PATH"
  (
    cd ../2026-12-27-dipsacus
    echo '89acd868a9cb15d41b41c069bf4a8dbc4374773ca26f5dc660e34f64b7181b90  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/dipsacus"
  )
  export LEAN_PATH="$scratch/dipsacus:$LEAN_PATH"
  (
    cd ../2026-12-27-drosera
    echo '236331909fb2ceac44b6cc568a040e8f3ef9d64fd6f14c614674bd26a6f00803  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/drosera"
  )
  export LEAN_PATH="$scratch/drosera:$LEAN_PATH"
  (
    cd ../2026-12-27-dryas
    echo '9479abc950f249c2ec405253b31fea39ae3480305a758a171d7070fbbabdacea  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/dryas"
  )
  export LEAN_PATH="$scratch/dryas:$LEAN_PATH"
  (
    cd ../2026-12-27-echinops
    echo 'bea012d9d6155c231b04b49e60d5bd09b925e0863f49495e15edd13cb9e5f4e5  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/echinops"
  )
  export LEAN_PATH="$scratch/echinops:$LEAN_PATH"
  (
    cd ../2026-12-27-eclipta
    echo 'acbc92dd01c5c3122ed4a89e74e3211fcd6c6159ca0b345f73f59c7a7b5b8814  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/eclipta"
  )
  export LEAN_PATH="$scratch/eclipta:$LEAN_PATH"
  (
    cd ../2026-12-27-edraianthus
    echo 'bf6749e83206ad71a1ffc617d6c84f5381ef880fdd6d9a498df110f402770e32  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/edraianthus"
  )
  export LEAN_PATH="$scratch/edraianthus:$LEAN_PATH"
  (
    cd ../2026-12-27-elecampane
    echo '1c87393fba0b04edac1df9048bce52d813a52676ca02b8c5cec6a80d1be4c931  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/elecampane"
  )
  export LEAN_PATH="$scratch/elecampane:$LEAN_PATH"
  (
    cd ../2026-12-27-erysimum
    echo '3e5775df480e2744d4a91e34531602fc33f6cec023d522585cfdd4f482af37cd  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/erysimum"
  )
  export LEAN_PATH="$scratch/erysimum:$LEAN_PATH"
  (
    cd ../2026-12-27-eucalyptus
    echo '8510c6a26814ee359a2548fe6f316dc8c37ff17bcb6bfa727a2b0b69d0d48744  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/eucalyptus"
  )
  export LEAN_PATH="$scratch/eucalyptus:$LEAN_PATH"
  (
    cd ../2026-12-27-eutrema
    echo 'f167481ec34bc28f9d174522367578b5fe03c57303a99c254a920b63095139d9  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/eutrema"
  )
  export LEAN_PATH="$scratch/eutrema:$LEAN_PATH"
  (
    cd ../2026-12-27-evergreen
    echo 'b54635f874a23b995e682bc682fed051b51e920cbaea1f843353dcbe14bf5f00  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/evergreen"
  )
  export LEAN_PATH="$scratch/evergreen:$LEAN_PATH"
  (
    cd ../2026-12-27-eyebright
    echo 'dcb2a7bb01cc78f3e00199b9f8e78857fa0eca6f749c1af90a4c2439877e5e46  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/eyebright"
  )
  export LEAN_PATH="$scratch/eyebright:$LEAN_PATH"
  (
    cd ../2026-12-27-feverfew
    echo '8dd4ba25b449941c0a6a9f37813725dbbc3bc9be39709cc147d44cc07fda4ec4  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/feverfew"
  )
  export LEAN_PATH="$scratch/feverfew:$LEAN_PATH"
  (
    cd ../2026-12-27-flax
    echo '99090bfca9d082145c29b89c75a768a60a425e8517d1024180eb9179628368c5  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/flax"
  )
  export LEAN_PATH="$scratch/flax:$LEAN_PATH"
  (
    cd ../2026-12-27-fleabane
    echo '679d8bbb220d2ccc756ee7ffba19b9f4824ea7cda21e816faec31c0d0cf33987  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/fleabane"
  )
  export LEAN_PATH="$scratch/fleabane:$LEAN_PATH"
  (
    cd ../2026-12-27-frangipani
    echo '7e4156da6da8f2622c9b49de2f233bf7f9485bc52c51d069a15539f240c1d8aa  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/frangipani"
  )
  export LEAN_PATH="$scratch/frangipani:$LEAN_PATH"
  (
    cd ../2026-12-27-fumitory
    echo '17cb540fa4b7d8d22d8c18bb69c98608be7d8cc5daf785cc8a7e08c2121460cc  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/fumitory"
  )
  export LEAN_PATH="$scratch/fumitory:$LEAN_PATH"
  (
    cd ../2026-12-27-gazania
    echo '72d9482efbfd14011ba9706d0d62aa9f2f6f29a4757c7f07f61568247144af18  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/gazania"
  )
  export LEAN_PATH="$scratch/gazania:$LEAN_PATH"
  (
    cd ../2026-12-27-geranium
    echo '4504163472f95b6ccbe2363b5949957c9819835110088a09f1b2e2c0c35e2965  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/geranium"
  )
  export LEAN_PATH="$scratch/geranium:$LEAN_PATH"
  (
    cd ../2026-12-27-gloxinia
    echo 'c99b7cd3aa61d4db705956e7c0acd6ffc3e9578d5eecea8cea01b8964920ddf0  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/gloxinia"
  )
  export LEAN_PATH="$scratch/gloxinia:$LEAN_PATH"
  (
    cd ../2026-12-27-goldenrod
    echo 'f353a2a4e1075298b0aff7bdd0cfa58288c2d645f123e58b8e1aedc46f400b63  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/goldenrod"
  )
  export LEAN_PATH="$scratch/goldenrod:$LEAN_PATH"
  (
    cd ../2026-12-27-gypsophila53
    echo '1e7434615559acab0441640a31dc1bbe675818ef00a9b2eec41861670590e521  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/gypsophila53"
  )
  export LEAN_PATH="$scratch/gypsophila53:$LEAN_PATH"
  (
    cd ../2026-12-27-hawthorn53
    echo 'dc708afbfcdb5bb3ccc1383ca0ba42c183b0d621d52aaf71a1b638f087fe560c  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/hawthorn53"
  )
  export LEAN_PATH="$scratch/hawthorn53:$LEAN_PATH"
  (
    cd ../2026-12-27-hebe41
    echo 'f4ae5da06782e8fa8e743a7502d019162900ae9398d0d5c169b3d8092e698e1b  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/hebe41"
  )
  export LEAN_PATH="$scratch/hebe41:$LEAN_PATH"
  (
    cd ../2026-12-27-heather41
    echo '5608b578e22ede4d7a19fde9b9d7d2eee1603f2e986c2bf3bd91a4eaca780b5e  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/heather41"
  )
  export LEAN_PATH="$scratch/heather41:$LEAN_PATH"
  (
    cd ../2026-12-27-hibiscus41
    echo '7d5f54d31cfbad53a715daf9fa8ab6850e183249101cb1fc0aefd0f2a2975639  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/hibiscus41"
  )
  export LEAN_PATH="$scratch/hibiscus41:$LEAN_PATH"
  (
    cd ../2026-12-27-hellebore41
    echo '64983bfc5a1e7c2e44348b44be4967153d079096c7d6d642dcb55a936474445c  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/hellebore41"
  )
  export LEAN_PATH="$scratch/hellebore41:$LEAN_PATH"
  (
    cd ../2026-12-27-hydrangea41
    echo 'd788868f5be42ee3e01a9ca787f5f343ed17ae17697639d4c340250f9d7f1113  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/hydrangea41"
  )
  export LEAN_PATH="$scratch/hydrangea41:$LEAN_PATH"
  (
    cd ../2026-12-27-iberis41
    echo '9f8fae893d99c03f9d84d77439071011c14affb4a1e901798894a118be54fd55  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/iberis41"
  )
  export LEAN_PATH="$scratch/iberis41:$LEAN_PATH"
  (
    cd ../2026-12-27-ixia41
    echo '5454bc6aa6ab9843caadfb76c4c4b36064d86bd6c03e4cf97294097e07dbc1fb  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/ixia41"
  )
  export LEAN_PATH="$scratch/ixia41:$LEAN_PATH"
  (
    cd ../2026-12-27-jasmine41
    echo '9ae00c977d42884dcbdfa77a15628ef8225382eed31b8540b2f6a2a50b85c76c  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/jasmine41"
  )
  export LEAN_PATH="$scratch/jasmine41:$LEAN_PATH"
  (
    cd ../2026-12-27-jacaranda41
    echo '54c7623708650c800f976a7c87a2f6f88e19acc0de042fb25aab3c6346c60dc1  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/jacaranda41"
  )
  export LEAN_PATH="$scratch/jacaranda41:$LEAN_PATH"
  (
    cd ../2026-12-27-jonquil41
    echo 'b10abef8bc909e202071e46eb2eecdb2ebcb9464e2b97e782e8ac9baa8976bfb  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/jonquil41"
  )
  export LEAN_PATH="$scratch/jonquil41:$LEAN_PATH"
  (
    cd ../2026-12-27-juniper41
    echo '48c77d6884fd53d493285cc90f9e7fbb02ce0406d36e07727c98a5a32cdd3837  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/juniper41"
  )
  export LEAN_PATH="$scratch/juniper41:$LEAN_PATH"
  (
    cd ../2026-12-27-kerria41
    echo 'e2ed0060d2f6906fe44ca5a8bab2c98fb13dcd4076efd6c478193ba98da00d89  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/kerria41"
  )
  export LEAN_PATH="$scratch/kerria41:$LEAN_PATH"
  (
    cd ../2026-12-28-kerria53
    echo '728add514e83a6121e0f5843c4e8c74335b404befee8c14df0693bc0fe08f358  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/kerria53"
  )
  export LEAN_PATH="$scratch/kerria53:$LEAN_PATH"
  (
    cd ../2026-12-28-lavender53
    echo 'dd4b3f67d396aae7ad8ff7dda85266704f81143f2f6ed78726167b064a6d421d  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/lavender53"
  )
  export LEAN_PATH="$scratch/lavender53:$LEAN_PATH"
  (
    cd ../2026-12-28-laurel53
    echo '257c984945de70f2976f11f6eb9313963beaeaffa534722d0c820751e975aa48  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/laurel53"
  )
  export LEAN_PATH="$scratch/laurel53:$LEAN_PATH"
  (
    cd ../2026-12-28-lilac53
    echo '1f5d1eae69af4f88e69f8f6797e6353b46ff4f7925800e7d8bced8141ce25163  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/lilac53"
  )
  export LEAN_PATH="$scratch/lilac53:$LEAN_PATH"
  (
    cd ../2026-12-28-lotus53
    echo '229ad7b557834faee7c23bb7ebf154f0fd01ed6f1ca50cb811a730b98189c081  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/lotus53"
  )
  export LEAN_PATH="$scratch/lotus53:$LEAN_PATH"
  (
    cd ../2026-12-28-mallow53
    echo '4a1db3667fa24e82f52bccf39f73c0465adf96e863298430f80dcbbde56fd07d  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/mallow53"
  )
  export LEAN_PATH="$scratch/mallow53:$LEAN_PATH"
  (
    cd ../2026-12-28-marigold53
    echo 'b08fcdf3eb1059bf8ca82a7ecae7254a1582f52da94b10a5778a6e08255dffd9  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/marigold53"
  )
  export LEAN_PATH="$scratch/marigold53:$LEAN_PATH"
  (
    cd ../2026-12-28-matthiola53
    echo 'e553d6dd52fd18a8bb4e7ac5c101a66b4a0a37177477f64f94357af0d276805f  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/matthiola53"
  )
  export LEAN_PATH="$scratch/matthiola53:$LEAN_PATH"
  (
    cd ../2026-12-28-meadowsweet53
    echo 'a64391fc27e541f0f76d2a5f122a1c5f3ecb25adabb511a6ba9de3e2ab2318ff  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/meadowsweet53"
  )
  export LEAN_PATH="$scratch/meadowsweet53:$LEAN_PATH"
  (
    cd ../2026-12-28-mimosa53
    echo '7796fdc27a7e7dff73f239a6344d51786eb7ad181baf90d2a9126666dac13e8c  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/mimosa53"
  )
  export LEAN_PATH="$scratch/mimosa53:$LEAN_PATH"
  (
    cd ../2026-12-28-monarda53
    echo 'f30b9e87b5607cf35f37561c06525eb65ff705efc797ded6e4dade51eaca56e3  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/monarda53"
  )
  export LEAN_PATH="$scratch/monarda53:$LEAN_PATH"
  (
    cd ../2026-12-28-myrtle53
    echo 'c6bbe7093a5ee7e2843f44f6816263b06d8ed1ae69eba216bc5c27765f40fae3  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/myrtle53"
  )
  export LEAN_PATH="$scratch/myrtle53:$LEAN_PATH"
  (
    cd ../2026-12-28-narcissus53
    echo '48228e323e1598eb78484e02bd6ff02adf970441d378537c3ab5011421261ab0  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/narcissus53"
  )
  export LEAN_PATH="$scratch/narcissus53:$LEAN_PATH"
  (
    cd ../2026-12-28-nerine53
    echo 'dcf9b9bc4dca68e7d1edfff4d1e7ffd3fecaf9a38b9b3e0bbf26bb3a5dd489d2  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/nerine53"
  )
  export LEAN_PATH="$scratch/nerine53:$LEAN_PATH"
  (
    cd ../2026-12-28-nemesia53
    echo 'e04f2f8f0d573bd3cbf705e38ede83e429161003e7be5dc3601d0f41a112c23c  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/nemesia53"
  )
  export LEAN_PATH="$scratch/nemesia53:$LEAN_PATH"
  (
    cd ../2026-12-28-nigella53
    echo '0b3c5eb5d20461d9300e457fc3277b5a431155cedbc7d7bbfae6598952326d92  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/nigella53"
  )
  export LEAN_PATH="$scratch/nigella53:$LEAN_PATH"
  (
    cd ../2026-12-28-olive53
    echo 'ce95cf13222dfe41b46c503077d602edc8bba9096b5afdeb338a3666c125ec0f  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/olive53"
  )
  export LEAN_PATH="$scratch/olive53:$LEAN_PATH"
  (
    cd ../2026-12-28-oleander53
    echo 'cf127e19b7bd76a58182fcffe9d58ded1ae01da6f11f72879319a0e1a682feed  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/oleander53"
  )
  export LEAN_PATH="$scratch/oleander53:$LEAN_PATH"
  (
    cd ../2026-12-28-orris53
    echo '2a5d2eb72d6fc2a985a2e9a7a50f0145dbee7b531f849cbf9a26f0d040b31c28  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/orris53"
  )
  export LEAN_PATH="$scratch/orris53:$LEAN_PATH"
  (
    cd ../2026-12-28-osmanthus53
    echo 'd0155a0e0d40b6ba5b1ec2df0a621890d1e3220fe3e95032a0fb5229d0dbbf68  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/osmanthus53"
  )
  export LEAN_PATH="$scratch/osmanthus53:$LEAN_PATH"
  (
    cd ../2026-12-28-oxalis53
    echo '42024f5d4d8ff48332f965c2abf9504dfdbde65a70952853c2d0c4ae10857ca1  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/oxalis53"
  )
  export LEAN_PATH="$scratch/oxalis53:$LEAN_PATH"
  (
    cd ../2026-12-28-paeonia53
    echo 'a819160de9f53ddd10965ded05f88ecdf0157b96abe329b86c3e1e5753e2da70  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/paeonia53"
  )
  export LEAN_PATH="$scratch/paeonia53:$LEAN_PATH"
  (
    cd ../2026-12-28-pandanus53
    echo 'd289c5c61b4b720188a5afab37052b31abbb02e6c242a28d301c3dba5b819c8a  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/pandanus53"
  )
  export LEAN_PATH="$scratch/pandanus53:$LEAN_PATH"
  (
    cd ../2026-12-28-papaver53
    echo '9bb848f4c22872089e539d7de0e09c7453c30b73f699630b7b43ab68b1bf6d4a  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/papaver53"
  )
  export LEAN_PATH="$scratch/papaver53:$LEAN_PATH"
  (
    cd ../2026-12-28-passiflora53
    echo '473395d705671e66c7aeac0c686ca2bdc6b72ac74c012be1db7231d92e5767a4  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/passiflora53"
  )
  export LEAN_PATH="$scratch/passiflora53:$LEAN_PATH"
  (
    cd ../2026-12-28-paulownia53
    echo 'fe08e1828e2ff8748fc2f493e388cb56d2f2604c39e6bba035eee3abcea7d8f7  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/paulownia53"
  )
  export LEAN_PATH="$scratch/paulownia53:$LEAN_PATH"
  (
    cd ../2026-12-28-pelargonium53
    echo '011be1cc1314d878ce6d3166294bed979962ff8585e778cb7568ebab297bfb6d  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/pelargonium53"
  )
  export LEAN_PATH="$scratch/pelargonium53:$LEAN_PATH"
  (
    cd ../2026-12-28-penstemon53
    echo 'b686b136b33bbf6ea9e766137e22efd0f43dbee9af2ba8c92e1ffd1677a6d672  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/penstemon53"
  )
  export LEAN_PATH="$scratch/penstemon53:$LEAN_PATH"
  (
    cd ../2026-12-28-perilla53
    echo '500b4678006bfcad4fd2fa475f7227661a42cfcd61a0dcf7d6a1ab9b247bd9fa  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/perilla53"
  )
  export LEAN_PATH="$scratch/perilla53:$LEAN_PATH"
  (
    cd ../2026-12-28-petunia53
    echo '7ae22e1d691cab0e30eba45481c0b54a14d07895f0d8718c21cfc2177d750971  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/petunia53"
  )
  export LEAN_PATH="$scratch/petunia53:$LEAN_PATH"
  (
    cd ../2026-12-28-phlox53
    echo '57f898fbcc61f8da8aac22b5ad7953f477422e1ce0826dc41c30c894166bb02d  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/phlox53"
  )
  export LEAN_PATH="$scratch/phlox53:$LEAN_PATH"
  (
    cd ../2026-12-28-primrose53
    echo 'd75d01ff25107c8ea1b233ca04622fa121376e9032c1e908a78bcf8eb2e6900f  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/primrose53"
  )
  export LEAN_PATH="$scratch/primrose53:$LEAN_PATH"
  (
    cd ../2026-12-28-poppy53
    echo '9288faea0a797df42753d3f3cfceb5c24acee0822b30b80c148faa7c8126dd1b  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/poppy53"
  )
  export LEAN_PATH="$scratch/poppy53:$LEAN_PATH"
  (
    cd ../2026-12-28-protea53
    echo 'f45c7b89c1238dcadff94a92d5e1ebaba4debec5d396637cfe73e66552ab853e  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/protea53"
  )
  export LEAN_PATH="$scratch/protea53:$LEAN_PATH"
  (
    cd ../2026-12-28-pyrethrum53
    echo 'ffa608d87f35cf6c576e767557515ee3fb0caac1915306e34f4c709960c0bcfe  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/pyrethrum53"
  )
  export LEAN_PATH="$scratch/pyrethrum53:$LEAN_PATH"
  (
    cd ../2026-12-28-quince53
    echo '1daeef2e411ec20c24567ca74635f4fd7525e11c81adb528f1fe677fabb9fbce  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/quince53"
  )
  export LEAN_PATH="$scratch/quince53:$LEAN_PATH"
  (
    cd ../2026-12-28-ranunculus53
    echo 'c754f75069640eaa221d245379d6e3f23c034c0c37285fc41938fe3927f044d0  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/ranunculus53"
  )
  export LEAN_PATH="$scratch/ranunculus53:$LEAN_PATH"
  (
    cd ../2026-12-28-robinia53
    echo '127b62b8d3e9abdbfe7268de6506dedf941b0dfb3c750495495315e2b6ded834  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/robinia53"
  )
  export LEAN_PATH="$scratch/robinia53:$LEAN_PATH"
  (
    cd ../2026-12-28-rosa53
    echo '63c6165726299454dfec037e22adc84760b9db8cbd19cc18d4c1854143c131f2  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/rosa53"
  )
  export LEAN_PATH="$scratch/rosa53:$LEAN_PATH"
  (
    cd ../2026-12-28-rosemary53
    echo 'ffb5e1d96bf64fc0d601cad821740e72f631ace731dab106a157a00f65fcc910  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/rosemary53"
  )
  export LEAN_PATH="$scratch/rosemary53:$LEAN_PATH"
  (
    cd ../2026-12-28-rue53
    echo '3534e6511d8f34c1ffcb891ef33d24d3a3d969c4fbf6cddaec066d49d1df5fba  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/rue53"
  )
  export LEAN_PATH="$scratch/rue53:$LEAN_PATH"
  (
    cd ../2026-12-28-salvia53
    echo '842c8ed92a07bce26afb010cdbe81f19eabccbc8151ce524e77c2f4d9cfa7f7d  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/salvia53"
  )
  export LEAN_PATH="$scratch/salvia53:$LEAN_PATH"
  (
    cd ../2026-12-28-sanguinaria53
    echo '89add2c506dbdacd5bbc9a4e36f5e608de5a3b8fa3f3cc699e1a5cbcd774cab3  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/sanguinaria53"
  )
  export LEAN_PATH="$scratch/sanguinaria53:$LEAN_PATH"
  (
    cd ../2026-12-28-santolina53
    echo '5366d8198a48f902a871afafeda2c025684e6e628763c789a4f9fbc00ecc08c9  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/santolina53"
  )
  export LEAN_PATH="$scratch/santolina53:$LEAN_PATH"
  (
    cd ../2026-12-28-saxifrage53
    echo 'fe9eb2fccefbb20ff7ffd85e611de798f9a91c346a44441b7fc860687b8cc6dd  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/saxifrage53"
  )
  export LEAN_PATH="$scratch/saxifrage53:$LEAN_PATH"
  (
    cd ../2026-12-28-scabiosa53
    echo '0e0c48c0dbb506cc0a998bc47183a607b43e549c372166f5c930b7714a995237  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/scabiosa53"
  )
  export LEAN_PATH="$scratch/scabiosa53:$LEAN_PATH"
  (
    cd ../2026-12-28-scilla53
    echo '46a5dfcc4281146d1183d571b2b63fbddf2540eb5be871676825d23133d9a58e  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/scilla53"
  )
  export LEAN_PATH="$scratch/scilla53:$LEAN_PATH"
  (
    cd ../2026-12-28-seed53
    echo '25652b0451d3cf2fe9f2996edc9ac568d619b02bf84a1aca39531d8d1d5b8d29  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/seed53"
  )
  export LEAN_PATH="$scratch/seed53:$LEAN_PATH"
  (
    cd ../2026-12-28-selago53
    echo '74cc17d11df87dd7592862ffb32153c496bab38e0d099d85f80d00751bd631f7  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/selago53"
  )
  export LEAN_PATH="$scratch/selago53:$LEAN_PATH"
  (
    cd ../2026-12-28-senna53
    echo '89f7acf8625d6c8b9ead4e8337241099251653a2fd1c6f65d5bad2c5e0555a47  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/senna53"
  )
  export LEAN_PATH="$scratch/senna53:$LEAN_PATH"
  (
    cd ../2026-12-28-silene53
    echo 'b89b88866e6978be75cc1b965fe755ff10e6c880673038b123eb3cbf9b7cebe3  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/silene53"
  )
  export LEAN_PATH="$scratch/silene53:$LEAN_PATH"
  (
    cd ../2026-12-28-solidago53
    echo '27d4d924551afd30406f72d3ec1c1947cc59f3b2f95ffe3ce8082998a9414bde  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/solidago53"
  )
  export LEAN_PATH="$scratch/solidago53:$LEAN_PATH"
  (
    cd ../2026-12-28-spiraea53
    echo '158a987f7491305f154b613e5c178f73d7e9635cf462302b49ea2c17a295949b  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/spiraea53"
  )
  export LEAN_PATH="$scratch/spiraea53:$LEAN_PATH"
  (
    cd ../2026-12-28-statice53
    echo '7014446617acae6448b8cc09e03dc778c05d06e33b6c82bfe76a8974b5c00f3f  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/statice53"
  )
  export LEAN_PATH="$scratch/statice53:$LEAN_PATH"
  (
    cd ../2026-12-28-stellaria53
    echo '79f770f1c7a984306d118c4ea96dc8dc0fb80ccd2072f7003d56ac6de660115e  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/stellaria53"
  )
  export LEAN_PATH="$scratch/stellaria53:$LEAN_PATH"
  (
    cd ../2026-12-28-stipa53
    echo '8f1a98ff95e9be1902785e170d8a24e7d253f01e7e3840539121b3fa3af0ea21  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/stipa53"
  )
  export LEAN_PATH="$scratch/stipa53:$LEAN_PATH"
  (
    cd ../2026-12-28-succisa53
    echo '7b2ae096ed912a254d345527327804de59bb2078c122e8e534816efdd16dce58  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/succisa53"
  )
  export LEAN_PATH="$scratch/succisa53:$LEAN_PATH"
  (
    cd ../2026-12-28-swertia53
    echo '0070dce58a95928c3fa84e78376faad3314c8ab80014de4985935ee9407d8bf2  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/swertia53"
  )
  export LEAN_PATH="$scratch/swertia53:$LEAN_PATH"
  (
    cd ../2026-12-28-tanacetum53
    echo '57d40786af331060099c1756fb463b109b3ddd4b122d259a153ddb15f670ba9d  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/tanacetum53"
  )
  export LEAN_PATH="$scratch/tanacetum53:$LEAN_PATH"
  (
    cd ../2026-12-28-teucrium53
    echo '71fda7a0ac8f708b79429ddc6a9b60fcb5d5a0b5fc3a2e20b6140590ad6f98ef  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/teucrium53"
  )
  export LEAN_PATH="$scratch/teucrium53:$LEAN_PATH"
  (
    cd ../2026-12-28-thalictrum53
    echo '7d33358b23ce41d468bcc356bb9aab727815f91aa4bf7bfd1ce39e2eca700cda  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/thalictrum53"
  )
  export LEAN_PATH="$scratch/thalictrum53:$LEAN_PATH"
  (
    cd ../2026-12-28-thymus53
    echo 'c0735e4f076fe0dc8c3b9de9fb9fb5b17e286366ff5a1928e0a7b8a49f755c5f  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/thymus53"
  )
  export LEAN_PATH="$scratch/thymus53:$LEAN_PATH"
  (
    cd ../2026-12-28-tilia53
    echo '8084949d67a844f68d3885a02f5d7039383bd02592d437d25232008e227f303f  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/tilia53"
  )
  export LEAN_PATH="$scratch/tilia53:$LEAN_PATH"
  (
    cd ../2026-12-28-torilis53
    echo 'a7152964ef49bec5c9ad207480aac0f52205e802eec50f5813bae1a5768d1822  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/torilis53"
  )
  export LEAN_PATH="$scratch/torilis53:$LEAN_PATH"
  (
    cd ../2026-12-28-trifolium53
    echo '1fcd98e74336f3964d9c4ef15ebaa894319e2eb7d93666f8df2fadcc87864ef9  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/trifolium53"
  )
  export LEAN_PATH="$scratch/trifolium53:$LEAN_PATH"
  (
    cd ../2026-12-28-trigonella53
    echo 'd890a0956be42575c34fcff16e3e02e95d7a0291e2c004a1e6f1111adcd19f2c  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/trigonella53"
  )
  export LEAN_PATH="$scratch/trigonella53:$LEAN_PATH"
  (
    cd ../2026-12-28-tulipa53
    echo '29d2631bd2131062907efbb467f77dbb4ee4e328c1b227fb6ac4efc107b9f3b6  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/tulipa53"
  )
  export LEAN_PATH="$scratch/tulipa53:$LEAN_PATH"
  (
    cd ../2026-12-28-tussilago53
    echo '0b281cb90a40e6477458178282decac7c69eae01f4e68e14baa2f22e54966813  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/tussilago53"
  )
  export LEAN_PATH="$scratch/tussilago53:$LEAN_PATH"
  (
    cd ../2026-12-28-ulmus53
    echo '5a58726be773934f8bedf91764cdb640e4c088cdb62201def75737606d3c9a29  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/ulmus53"
  )
  export LEAN_PATH="$scratch/ulmus53:$LEAN_PATH"
  (
    cd ../2026-12-28-urtica53
    echo '14725db8cc68c9b33b67e7a79fc9eea92fca72939c2cddd85c1c5d40fedd6554  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/urtica53"
  )
  export LEAN_PATH="$scratch/urtica53:$LEAN_PATH"
  (
    cd ../2026-12-28-vaccinium53
    echo 'ea5ba691babe87df8eba3c5d96ed94e6d2853f1cc9ffa40ae6df4659efefc57d  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/vaccinium53"
  )
  export LEAN_PATH="$scratch/vaccinium53:$LEAN_PATH"
  (
    cd ../2026-12-28-valeriana53
    echo 'f1a5ee995ccb5de33d8e20191e4a3236cda9fda9c7fab123971c4c084f219020  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/valeriana53"
  )
  export LEAN_PATH="$scratch/valeriana53:$LEAN_PATH"
  (
    cd ../2026-12-28-verbena53
    echo '324240f02389e74321088c20f969ee295b097290bf75fdc29a5717be63c9bf1d  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/verbena53"
  )
  export LEAN_PATH="$scratch/verbena53:$LEAN_PATH"
  (
    cd ../2026-12-28-veronica53
    echo '40de1ee13ed86bab40bcf2e321b2b35763ff54ccb60635d5b6c90030ef4a9592  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/veronica53"
  )
  export LEAN_PATH="$scratch/veronica53:$LEAN_PATH"
  (
    cd ../2026-12-28-viola53
    echo '06a61b2bd8ef0794a620ffa74ae9a974138d8ded5ceb4b6397aacb35470c6274  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/viola53"
  )
  export LEAN_PATH="$scratch/viola53:$LEAN_PATH"
  (
    cd ../2026-12-28-vinca53
    echo 'fcd530df61a4b3fc6cd693ea5a426b036de27407a11ce4c4892ee775624ef940  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/vinca53"
  )
  export LEAN_PATH="$scratch/vinca53:$LEAN_PATH"
  (
    cd ../2026-12-28-violet53
    echo '68d664c26d4836f13772472491db3a73ddd10e2431f53174518cc9ffb939e555  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/violet53"
  )
  export LEAN_PATH="$scratch/violet53:$LEAN_PATH"
  (
    cd ../2026-12-28-viscaria53
    echo '937421b470fef164f0bfb52b7bf3da101f5c662ef68ed238d6479ca807175f82  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/viscaria53"
  )
  export LEAN_PATH="$scratch/viscaria53:$LEAN_PATH"
  (
    cd ../2026-12-28-wallflower53
    echo '113fd26885555ac0fb51d345a700d564a36a887d4b93c789157de4bef367c7ca  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/wallflower53"
  )
  export LEAN_PATH="$scratch/wallflower53:$LEAN_PATH"
  (
    cd ../2026-12-28-watercress53
    echo 'b8912e752721225f22b430510348d3624affa3595bbab735d4f28c5085fad966  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/watercress53"
  )
  export LEAN_PATH="$scratch/watercress53:$LEAN_PATH"
  (
    cd ../2026-12-28-wisteria53
    echo 'f1179b518386758d9b7e5eb942e8d0228876104c9d4f181dabaae0439c6fed65  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/wisteria53"
  )
  export LEAN_PATH="$scratch/wisteria53:$LEAN_PATH"
  (
    cd ../2026-12-28-woodruff53
    echo 'e2b371b1377d4d35d016a154b12c0aca0973b01c0e64493f014a381205bc6a76  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/woodruff53"
  )
  export LEAN_PATH="$scratch/woodruff53:$LEAN_PATH"
  (
    cd ../2026-12-28-wormwood53
    echo 'b6794bb208f8577575cebdf45003bdb1f40e16d435d003210d0c3bd8cb667461  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/wormwood53"
  )
  export LEAN_PATH="$scratch/wormwood53:$LEAN_PATH"
  (
    cd ../2026-12-28-xanthium53
    echo 'aff726fb9b47e963fcddad5551e962bf8539b2ad30ce1a6cabd736e4f6069e33  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/xanthium53"
  )
  export LEAN_PATH="$scratch/xanthium53:$LEAN_PATH"
  (
    cd ../2026-12-28-xylosma53
    echo '5f0c5b84699ed28e06c34a533f727ad4d6181608d6885e51fc23a0c465777bf2  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/xylosma53"
  )
  export LEAN_PATH="$scratch/xylosma53:$LEAN_PATH"
  (
    cd ../2026-12-28-yarrow53
    echo '7cdc64d91305bb66b5c11bb2905b4b1bb8db0355387e9dfa819e19eecc1466a0  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/yarrow53"
  )
  export LEAN_PATH="$scratch/yarrow53:$LEAN_PATH"
  (
    cd ../2026-12-28-yellowwood53
    echo 'f878eec9b7152821b8ee01235207dd5a2cc623abaca34ea6ad694b49bee04d6f  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/yellowwood53"
  )
  export LEAN_PATH="$scratch/yellowwood53:$LEAN_PATH"
  (
    cd ../2026-12-28-yew53
    echo 'c72eb2101e804fb56f70018345b7a8add010537b489024a6366c5bfa8361e5fc  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/yew53"
  )
  export LEAN_PATH="$scratch/yew53:$LEAN_PATH"
  (
    cd ../2026-12-28-zinnia53
    echo '7a9de0df8214f839306ca4d7ad2f29db413836509f1be7c325d3a7343dae4311  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/zinnia53"
  )
  export LEAN_PATH="$scratch/zinnia53:$LEAN_PATH"
  (
    cd ../2026-12-28-ziziphus53
    echo '694826e5f464cbae172930215941256737983e02a3a292f4a831d1554799c283  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/ziziphus53"
  )
  export LEAN_PATH="$scratch/ziziphus53:$LEAN_PATH"
  (
    cd ../2026-12-28-abelia53
    echo '9edd513e6b3dd9309f511391d5d55f95aa0d80fc6428547040862b9666564452  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/abelia53"
  )
  export LEAN_PATH="$scratch/abelia53:$LEAN_PATH"
  (
    cd ../2026-12-28-acanthus53
    echo '82735a14bde7ecdd51d29d813c994f2922f404296702c0beb6cc2d1e309155e7  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/acanthus53"
  )
  export LEAN_PATH="$scratch/acanthus53:$LEAN_PATH"
  (
    cd ../2026-12-28-acer53
    echo '4a86c903c8ad80088ca2490bd621177ef1f38c1992b8e5963590838f5be46e1e  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/acer53"
  )
  export LEAN_PATH="$scratch/acer53:$LEAN_PATH"
  (
    cd ../2026-12-28-adonis53
    echo 'f3323f6b992b55c99a788cbcad7a65160c174c5037e77b6d240e1d2de1bb9b0e  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/adonis53"
  )
  export LEAN_PATH="$scratch/adonis53:$LEAN_PATH"
  (
    cd ../2026-12-28-agave53
    echo '07b2007122839d598f4db20b4bc6e4398077259b966fdb0b7f27e10cb6d2ebee  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/agave53"
  )
  export LEAN_PATH="$scratch/agave53:$LEAN_PATH"
  (
    cd ../2026-12-28-ajuga53
    echo '3878c1504a614ba1523649c0a7da97059ac2a979207a1660babde59519e1fac1  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/ajuga53"
  )
  export LEAN_PATH="$scratch/ajuga53:$LEAN_PATH"
  (
    cd ../2026-12-28-alder53
    echo 'd0a9fa44352c361bf03ec1482a6061e64b70b563286c93345350c34e833ecfef  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/alder53"
  )
  export LEAN_PATH="$scratch/alder53:$LEAN_PATH"
  (
    cd ../2026-12-28-alisma53
    echo '7797e6eec422959755af59c7325dfbc0e524db1aeb7da4cf021eca632723a4e0  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/alisma53"
  )
  export LEAN_PATH="$scratch/alisma53:$LEAN_PATH"
  (
    cd ../2026-12-28-alyssum53
    echo '9e4549de54ac429f2e7140967f0c2c50747b6f2fe1a3bfa982a286106dab3ac2  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/alyssum53"
  )
  export LEAN_PATH="$scratch/alyssum53:$LEAN_PATH"
  (
    cd ../2026-12-28-alnus53
    echo '65c4d913a13ce6c50cd538db1a4e97acb43986680de9de42242fe27c3f41fb1b  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/alnus53"
  )
  export LEAN_PATH="$scratch/alnus53:$LEAN_PATH"
  (
    cd ../2026-12-28-amaranth53
    echo 'bc821e6ca775d859a3b2a2b276109607a2e20f495955fa86f2db68586457478c  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/amaranth53"
  )
  export LEAN_PATH="$scratch/amaranth53:$LEAN_PATH"
  (
    cd ../2026-12-28-amaryllis53
    echo '2cb861853b97e3dabc543e2c9e22377ef6c6380846107479ae60a5fb2ce4940e  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/amaryllis53"
  )
  export LEAN_PATH="$scratch/amaryllis53:$LEAN_PATH"
  (
    cd ../2026-12-28-ambrosia53
    echo '60c15485d246b6204bbe19fbb428cd5e860d0d13b33fae38ec3ec715c29b22f5  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/ambrosia53"
  )
  export LEAN_PATH="$scratch/ambrosia53:$LEAN_PATH"
  (
    cd ../2026-12-28-anagallis53
    echo '43d4263fa9ec02061daef4e6165dda33f6f1eac6c86b95c7ed8211423ab10c35  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/anagallis53"
  )
  export LEAN_PATH="$scratch/anagallis53:$LEAN_PATH"
  (
    cd ../2026-12-28-anemone53
    echo '565c06707758d8b10ad1ff263245566d05a4e935740dbc56bb5db3f95b5c714d  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/anemone53"
  )
  export LEAN_PATH="$scratch/anemone53:$LEAN_PATH"
  (
    cd ../2026-12-28-angelica53
    echo 'b8410ca9cd65209f11a57b0cac1be5642dbe2992d3b7888ec8db8b1b115d67ab  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/angelica53"
  )
  export LEAN_PATH="$scratch/angelica53:$LEAN_PATH"
  (
    cd ../2026-12-28-anthemis53
    echo 'bc2986c228b7bc56e30168bd9b2609aa985dfec0466481d6a2c8770e10008166  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/anthemis53"
  )
  export LEAN_PATH="$scratch/anthemis53:$LEAN_PATH"
  (
    cd ../2026-12-28-aster53
    echo '03a68f1d377d3dc58c41b7f2ae387d855a17c0363a15e8109cc3184ecea739d2  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/aster53"
  )
  export LEAN_PATH="$scratch/aster53:$LEAN_PATH"
  (
    cd ../2026-12-28-astilbe53
    echo '829bb8f8c09d984371eee7b550ee3fa4e460a05abf168a8ad09312567684f9db  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/astilbe53"
  )
  export LEAN_PATH="$scratch/astilbe53:$LEAN_PATH"
  (
    cd ../2026-12-28-astrantia53
    echo '9f8216c99a99a7f31a3e282ea5398513156ffaae44646392116120b8ae93fbf8  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/astrantia53"
  )
  export LEAN_PATH="$scratch/astrantia53:$LEAN_PATH"
  (
    cd ../2026-12-28-azalea53
    echo 'edb92d12da2b5a448d10772a72b30b8c8e788f19eea0e7cc89bd9e614342088a  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/azalea53"
  )
  export LEAN_PATH="$scratch/azalea53:$LEAN_PATH"
  (
    cd ../2026-12-28-begonia53
    echo '620778d923977d73bd0a7753992ed101d92dcb0762b52b04e1d83787e3553b95  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/begonia53"
  )
  export LEAN_PATH="$scratch/begonia53:$LEAN_PATH"
  (
    cd ../2026-12-28-bellflower53
    echo '7afe72c2be8d00bc75af0bf7da25d9fdf6180a6152a8432583b305244448caf7  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/bellflower53"
  )
  export LEAN_PATH="$scratch/bellflower53:$LEAN_PATH"
  (
    cd ../2026-12-28-bluebell53
    echo '510f1f0949356d4980aa1a25403191f04fb9b851c890e5e6ba843968a6799f47  SHA256SUMS' | sha256sum --quiet -c -
    sha256sum --quiet -c SHA256SUMS
    bash replay.sh "$scratch/bluebell53"
  )
  export LEAN_PATH="$scratch/bluebell53:$LEAN_PATH"
fi
bash "$here/replay.sh" "$scratch/proofs"
export LEAN_PATH="$scratch/proofs:$LEAN_PATH"
mapfile -t modules <modules.txt
lean -j1 -M6900 --run KernelReplay.lean "${modules[@]}" | tee "$scratch/kernel.log"
cmp kernel.log "$scratch/kernel.log"
