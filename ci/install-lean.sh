#!/usr/bin/env bash
# Ubuntu x86_64. Download the official release without using a host toolchain cache.
set -euo pipefail
version=4.33.1
test "$(cat formal/lean-toolchain)" = "leanprover/lean4:v$version"
cd "$RUNNER_TEMP"
archive="lean-$version-linux.tar.zst"
curl --fail --location --silent --show-error --retry 5 --retry-all-errors --max-time 450 \
  -o "$archive" "https://github.com/leanprover/lean4/releases/download/v$version/$archive"
echo "890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235  $archive" | sha256sum --check
mkdir toolchain
tar --zstd -xf "$archive" --strip-components=1 -C toolchain
rm "$archive"
"$RUNNER_TEMP/toolchain/bin/lean" --version
echo "$RUNNER_TEMP/toolchain/bin" >> "$GITHUB_PATH"
df -h "$RUNNER_TEMP"
