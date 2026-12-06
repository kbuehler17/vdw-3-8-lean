# W(3,8) = 58 in Lean

A Lean 4 proof that the van der Waerden number `W(3,8)` is 58. Colour the numbers `1..N` red or
blue. `W(3,8)` is the least `N` for which every such colouring has a red 3-term arithmetic
progression or a blue 8-term arithmetic progression.

- `Challenge.lean`: the statement (with `sorry`), the same as `Green14.W_3_8` in
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
  (`FormalConjectures/GreensOpenProblems/14.lean`). Source: Ahmed–Kullmann–Snevily 2014
  [AKS14], Table 1.
- `Solution.lean`: the proved statement. Axioms: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`, no `native_decide`.
- `VdW38/`: the proof, adapted from Instinct's W(3,7) = 46 proof
  ([kbuehler17/vdw-3-7-lean](https://github.com/kbuehler17/vdw-3-7-lean), FC PR #9194).
  `Base` is the search procedure and its soundness lemma, `L0`-`L41` hold the 836 leaves of the
  search tree (each closed by `decide +kernel`), `Root` stitches them into the full tree
  (1,023,238 nodes), and `Main` turns that into `W 3 8 = 58`. `AP` is a copy of the
  arithmetic-progression library from formal-conjectures (byte-identical to
  `FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean`).

Lower bound: an explicit 2-colouring of `1..57` with no red 3-term and no blue 8-term progression
(bitmask `139026502031177197`), found by backtracking search and verified independently.

Method: a pruned backtracking search over bitmask colourings. `refute fuel n p` says every
extension of the partial colouring `n` of positions `< p` to `p + fuel` positions contains a
monochromatic AP ending at a new position. Soundness is proved once, generically; the kernel
evaluates `refute 58 0 0 = true` in 836 leaves of at most 2,000 search nodes each (a larger
leaf exhausts the 6 GB of RAM available here — a 29,084-node subtree was OOM-killed).

Build: `lake build` (Lean v4.36.0; mathlib pinned to the v4.36.0 revision). No network fetch is needed if the `mathlib` package checkout from a
formal-conjectures clone is linked into `.lake/packages`.

`Check.lean` prints the axioms of `Green14.W_3_8` (run with `lake env lean Check.lean`).

Written with AI assistance (an AI agent via Muse, operated by @Kbuehler17). Checked by the Lean kernel.
