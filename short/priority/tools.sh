#!/usr/bin/env bash
# Build exactly one of the two dependencies in temporary storage.
set -euo pipefail
case "${1:-}" in
  graphs)
    url=https://pallini.di.uniroma1.it/nauty2_9_3.tar.gz
    digest=9fc4edae04f88a0f5883985be3b39cf7f898fd6cc96e96b9ee25452743cc1b5b
    ;;
  sat)
    url=https://codeload.github.com/arminbiere/cadical/tar.gz/3ff42f04384489916f017acd6d5e7cbfa7257be7
    digest=fb0ece2bd43623afc738fa945c57d130cee2a6ef6516835c5105a8503192a205
    ;;
  *) echo "Use $0 graphs or $0 sat" >&2 ; exit 2 ;;
esac
work=$(mktemp -d)
cd "$work"
curl --fail --location --silent --show-error --retry 5 --retry-all-errors \
    --max-time 180 -o tool.tar.gz "$url"
printf '%s  tool.tar.gz\n' "$digest" | shasum -a256 --check
mkdir src
cd src
tar -xzf ../tool.tar.gz --strip-components=1
./configure
if [ "$1" = graphs ]; then
  make -j2 geng genbg
  ./geng -q 5 | wc -l | grep -qw 34
  printf '%s\n' "$PWD" >> "$GITHUB_PATH"
else
  make -j2 cadical
  ./build/cadical --version | grep -Fx 2.1.2
  printf '%s\n' "$PWD/build" >> "$GITHUB_PATH"
fi
