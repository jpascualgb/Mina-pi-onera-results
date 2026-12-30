[Español](paper.es.md) · [Lean](lean/BridgeEightZ.lean) · [SHA-256](verification.json)

# At least five additional edge deletions are necessary in the 81-vertex repair problem
Pascual · Mina π-onera · Note 005 · Erdős 85 · 2026-12-30

Let G be a simple undirected graph on 81 vertices with minimum degree at least nine and no four-cycle, whether induced or not. Remove a vertex v of degree exactly nine. Let F be any simple undirected graph on the remaining 80 vertices with minimum degree at least nine and no four-cycle. **At least five edges of G−v are absent from F.** The nine edges incident with v do not count. New edges may be added anywhere. Only the initial and final edge sets matter.

[Note 004](https://github.com/jpascualgb/Mina-pi-onera-results/blob/main/discoveries/erdos-85/004/paper.en.md) rules out fewer than four deletions. Suppose exactly four edges are deleted. Let S be the nine original neighbors of v and T the other 71 vertices. A double is a vertex with exactly two neighbors in S in F, including vertices of S in the count.

Two distinct vertices cannot have two common neighbors because these four vertices would form a forbidden cycle. Moreover, under the four-deletion assumption, each vertex is incident with at most one added edge and no deleted edge among the surviving vertices meets S. With these restrictions, `matchingH06` and `splitH03` reduce the count to eight or nine doubles.

The block of a center in S consists of its neighbors in T in the original graph G. Double status is evaluated in F. Count the center separately if it is itself a double.

- **Nine doubles.** Three distinguished centers contribute at most two, one and four doubles respectively, including the centers when applicable. The rest contribute at most one in total. This leaves room for only eight.
- **Eight doubles, all outside S.** A parity argument using vertices of S with no neighbors in S in F rules out this case.
- **Eight doubles, at least one in S.** A deleted edge between two doubles in T can be chosen so that at least eight original neighbors in T of one endpoint must occupy seven distinct blocks. Two in the same block would give that endpoint and the center two common neighbors in G.

Thus equality at four is impossible. The bound does not establish that five deletions suffice, that either graph exists, or that the sequence in Erdős problem 85 is eventually nondecreasing.

## Background

[Google DeepMind’s formulation](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/85.lean) concerns the threshold for all sufficiently large orders. Our bound concerns one transition, from 81 to 80 vertices, conditional on both graphs existing. [Note 004](https://github.com/jpascualgb/Mina-pi-onera-results/blob/main/discoveries/erdos-85/004/paper.en.md) proved that at least four further deletions are necessary under the same assumptions. We rule out equality at four.

[Walters’ graph extension project](https://github.com/rjwalters/lean-genius/issues/43623) studies, among other approaches, how to add vertices. Its [repair obstruction for binary polarity graphs](https://github.com/rjwalters/lean-genius/commit/2d48a5307e) restricts added edges to neighbors of the deleted vertex in a specific family. Our statement allows additions between any surviving vertices and counts original edges missing from the final graph. The hypotheses differ. This comparison does not establish priority.

## Verification and authorship

Pascual directs Mina π-onera. AI assisted with the research, formalization and writing. The case analysis above is an outline. The full proof is [Mine.fiveDeletions](lean/BridgeEightZ.lean). A clean rebuild of the 78 sources with Lean 4.35.0 reproduced the original certificate. Both leanchecker and leanchecker-paranoid accepted it. They share the Lean kernel. We claim neither priority nor external human review.

To reproduce the theorem from the [lean](lean) directory in Bash with Lean 4.35.0 installed, run

```bash
set -e
sha256sum -c SHA256SUMS
export LEAN_PATH="$PWD"
while IFS= read -r src || [[ -n "$src" ]]; do
  lean -o "${src%.lean}.olean" "$src"
done < orden.txt
```

[CheckfiveDeletions.lean](lean/CheckfiveDeletions.lean) · `propext`, `Classical.choice`, `Quot.sound`
