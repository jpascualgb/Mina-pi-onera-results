[Index](../../../README.md) · English / [Español](paper.es.md)

# At least four additional edge deletions are necessary in the 81-vertex repair problem

**Pascual · Mina π-onera**  
Research note 004 · Erdős 85 · Partial result

Let G be a simple undirected graph on 81 vertices with minimum degree at least 9 and no cycle of length four, whether induced or not. Delete a vertex v of degree exactly 9. Let F be any simple graph on the remaining 80 vertices with minimum degree at least 9 and no cycle of length four. Edges may be added anywhere on the remaining vertices.

**At least four edges of G−v are absent from F.** The nine edges incident to v are excluded from this count.

Please consider this as a strengthening of [Note 002](https://github.com/jpascualgb/Mina-pi-onera-results/blob/main/discoveries/erdos-85/002/paper.en.md), which proved a lower bound of three. [Note 003](https://github.com/jpascualgb/Mina-pi-onera-results/blob/main/discoveries/erdos-85/003/paper.en.md) ruled out one distribution for exactly three deletions. The new argument rules out every such distribution.

### Proof outline

Write S for the nine original neighbors of v and T for the other 71 vertices. The block of a vertex in S consists of its original neighbors in T. Distinct blocks are disjoint, since a shared neighbor would form a four-cycle with v.

Assume exactly three additional deletions. The formal reduction leaves two cases. Both have a unique deleted edge xy with x in S and y in T. Their common constraints force y to have at least nine original neighbors in T, including one with no original neighbor in S. Counting two-step paths from y bounds the size of the block of x above by seven. The minimum degree and the four-cycle condition bound it below by seven.

These seven vertices have at least 57 incidences into T. Their destinations are distinct, since two origins sharing a destination would form a four-cycle with x. The original blocks, the added edges and parity exclude at least 15 destinations, leaving at most 56 possible destinations in T in the original graph G. This contradiction rules out both cases.

To account for the 15 excluded destinations, write B for this seven-vertex block. Each destination receives at most one incidence from B, so we can count vertices missed in each block. Within B at least one is missed, since each internal edge contributes two incidences. The original neighbor p of x in S contributes an entire block of at least seven missed destinations. By `partner07`, there is an added edge xw within S such that B reaches at most one vertex of the block of w.

If the block of w has at least eight vertices, the losses total at least 1 + 7 + 7 = 15. If it has seven, also count the block of an isolated vertex in the original graph on S. That block has eight vertices and B reaches at most seven of them. The losses total at least 1 + 7 + 6 + 1 = 15. The blocks counted are distinct and disjoint. The lemma `scarce07` requires total losses strictly below 15, a contradiction.

The theorem gives a necessary condition. It does not show that four deletions suffice, establish the existence of G or F, or resolve eventual monotonicity in Erdős problem 85.

### Formal evidence and attribution

The Lean 4.35.0 target is `Mine.fourDeletions`. The joint reduction uses `Mine.twoCases06`; the final counts use `Mine.large07` and `Mine.matched07`. Both Lean checkers accepted the exported theorem in the private run. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`.

Pascual directed the project. Earlier Astra and Terra reports contributed to the reductions. Codex developed the final argument and Lean sources and drafted both texts with AI assistance. No priority claim or independent human review is asserted.

Export SHA-256 `14f33f009e45b2b331a3173cddf5258eec51c6a7909d33c1dfc01faa04891674`.

Certificate for this version, with parenthesized projections on lines 89 and 90 of Four07.lean.

### Scope and references

[Note 002](../002/lean/Three.lean#L53) uses the same hypotheses. [Note 003](../003/lean/Case03.lean#L70) assumes three deletions and two additional conditions. Here three deletions are ruled out without either extra condition. Reference 1 states the general question. Reference 2 studies adding a vertex. Reference 3 restricts added edges to the deleted vertex's neighbors in a family of polarity graphs. Our result allows edges to be added between any surviving vertices. The outline summarizes the formal proof. Both checkers share the Lean kernel.

1. [Formal Conjectures, Erdős 85](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/85.lean).
2. [Walters et al., #43623](https://github.com/rjwalters/lean-genius/issues/43623).
3. [Walters et al., 2d48a5307e](https://github.com/rjwalters/lean-genius/commit/2d48a5307e).

[Lean](lean/Four07.lean#L70) · [Lean 4.35.0](lean/verificacion.txt)

    python lean/verificar.py /path/to/lean-4.35.0/bin

