# The prover of this directory: Agda with its cubical library, both of the
# nixpkgs revision that `flake.lock` pins. Not a part of the flake, so nobody
# who builds Flick downloads it.
#
#   nix-shell cubical/shell.nix --run cubical/check.sh
let
  nixpkgs = (builtins.fromJSON (builtins.readFile ../flake.lock)).nodes.nixpkgs.locked;
  pkgs = import (builtins.fetchTarball {
    url = "https://github.com/NixOS/nixpkgs/archive/${nixpkgs.rev}.tar.gz";
    sha256 = nixpkgs.narHash;
  }) { };
in
pkgs.mkShellNoCC {
  packages = [ (pkgs.agda.withPackages (p: [ p.cubical ])) ];
}
