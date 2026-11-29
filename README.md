# Biclique partitions and the Alon–Saks–Seymour conjecture

This Lean 4 project proves the Graham–Pollak formula for all complete graphs, the Huang–Sudakov polynomial separation, and the resulting counterexample to the Alon–Saks–Seymour conjecture.

[Challenge.lean](Challenge.lean) reproduces three definitions and three theorem statements from Formal Conjectures at commit `f606af160664c5a10952e9a957b100a1cd45bbeb`. It has one deliberate `sorry` per theorem. [Solution.lean](Solution.lean) imports the checked proofs. Comparator checks all three statements against the challenge and restricts their axioms to `propext`, `Classical.choice`, and `Quot.sound`.

## Proofs

**Graham–Pollak.** For the upper bound, group each edge by its smaller endpoint. For the lower bound, map a real vector on the vertices to its total sum and the sum on one side of each biclique. The partition identity forces every vector in the kernel to have sum of squares zero. Injectivity gives the dimension bound. The proof also covers the empty graph on zero vertices.

**Polynomial separation.** Take all length-six words over an alphabet of size $m$. A pair of words determines a six-bit mask recording the coordinates where they differ. Group the coordinates into three pairs. Reserve the zero mask, the three unions of two coordinate pairs, and four triples that choose one coordinate from each pair with an even number of second choices. The remaining 56 masks split into fourteen disjoint two-dimensional faces of the Boolean cube. The [face table and its finite certificates](AlonSaksSeymour/Patterns.lean) are checked by Lean.

Two words are adjacent when their mask belongs to one of the fourteen faces. Each face fixes four coordinates, including a required difference. Orient an edge by its smaller letter at that coordinate. Fixing the four letters of its first endpoint selects one biclique, giving at most $14m^4$ bicliques. For the chromatic bound, fix a representative of each color. The seven nonzero reserved masks form an antichain under inclusion. Two distinct words of the same color with the same nonzero mask from the representative must differ at every coordinate of that mask. Recording the mask and one letter therefore distinguishes the words within a color class. There are at most $8m$ words per color, so $m^5 \le 8\chi$ for $m\ge 1$.

The bounds give the requested $6/5$ exponent for every integer budget with the explicit constant $1/8192$. Applying this estimate at a sufficiently large fifth power contradicts the conjectured universal inequality. The [declarations and proof details](AlonSaksSeymour/Defs.lean) include the small-budget cases.

## Verification

Use the Lean/Mathlib toolchain pinned in `lean-toolchain` and `lake-manifest.json`. Run `lake build` and `lake env leanchecker Solution`. On Linux with Bubblewrap, `scripts/verify-comparator.sh` runs Comparator with the bundled NanoDa and con-ron checkers. The local macOS run passed all three kernels using Comparator’s `--inadvisably-no-sandbox` flag because Bubblewrap is unavailable on macOS. The full outputs of all eight checks are in `.lake/verification.txt`.

The source bibliography and authorship information are in [formalization.yaml](formalization.yaml).

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`Codex in Orca (GPT-6)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
