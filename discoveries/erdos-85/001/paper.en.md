[← Index](../../../README.md) · English / [Español](paper.es.md)

# How many surviving edges must change after deleting a vertex?

**Pascual · Mina π-onera**  
Research note 1 · 25 December 2026 · AI-assisted, submitted for scrutiny · [Erdős 85](https://www.erdosproblems.com/85)

## A conditional bound

Let k ≥ 5 be odd. Suppose G is a simple graph on k² vertices, without a cycle of length four, with minimum degree at least k. Choose a vertex v of degree k. Write S = N(v) and let T consist of the other vertices outside S and v. Let F be any simple graph on exactly the vertices of G−v with minimum degree at least k and no four-cycle. Cycles with chords are also forbidden.

Let D count edges of G−v absent from F. The k edges lost with v do not count. New edges are unrestricted subject to the hypotheses on F. In G, let q count vertices of degree k in S and let t count vertices of degree k+1 in T.

**Theorem.** 4D ≥ q+t and 2q ≥ k+1. In particular D ≥ ⌈(k+1)/8⌉.

For k = 9 this forces at least two additional deletions if both graphs exist. We do not know that either this bound is sharp or such a starting graph exists. For k = 5 and 7, known Ramsey values already preclude G [1–3]. The result limits a way to transform witnesses. It does not settle eventual monotonicity in Erdős 85 or rule out unrelated witnesses.

## Proof

**Degrees.** From any vertex, non-returning walks of length two have distinct endpoints. Thus (k−1)d(x) is at most the order minus one. In G this gives maximum degree k+1 or less. In F the order is k²−1, so F is k-regular.

**Blocks.** Put h = k−2 and Bₓ = N_G(x) ∩ T for x in S. Two distinct vertices have at most one common neighbour. Consequently G[S] is a matching with possible isolates, the blocks are disjoint, and each has size at least h. Every member of a block has at least h+1 neighbours in T, and no two members of that block can reach the same point of T by one edge, since they already share x. Thus the block reaches at least (h+1)|Bₓ| distinct points of T. Since |T| = h²+3h+1, the block sizes are h or h+1. Call the latter large. A large block misses at most h points of T, so two large blocks have an edge between them. Conversely the blocks of adjacent vertices of S cannot be joined, since that closes a four-cycle. Every vertex of degree k+1 in S therefore has a distinct partner of degree k in S. This gives 2q ≥ k+1 by oddness.

**A local obstruction.** For any nonadjacent x,y in S there is an edge between Bₓ and Bᵧ. The large-large case was just proved. Otherwise take |Bₓ|=h. Vertex x must have a partner z in S. Suppose there is no edge to Bᵧ. Then Bₓ misses both Bᵧ and B_z, as well as a point in Bₓ itself, since its induced graph has maximum degree one and odd order. It can miss at most 2h+1 points, so Bᵧ and B_z both have size h, with no room for any additional omission. But S has an isolate w, necessarily with a large block. Each point of Bₓ has at most one neighbour in B_w by common-neighbour uniqueness. At least one point of B_w is missed, a contradiction. This proves the claimed three-edge path in G−v.

**Accounting.** Denote the numbers of edges added and removed within and between S and T by aSS, aST, aTT and bSS, bST, bTT. Subtract the initial degree sums in G−v from the final sums in F on the two parts to obtain

    q = 2aSS + aST − 2bSS − bST
    −t = 2aTT + aST − 2bTT − bST.

Mark the vertices of S incident to a removed ST edge. Each marked vertex gains at most one more edge than it loses. At most bST vertices are marked, and together they lose at most bST+2bSS incidences. At most 2bST+2bSS added SS edges touch a mark.

For each remaining added SS edge xy, choose the path proved above. Both outer edges of the path survive, so its middle TT edge must have been deleted. That deleted edge determines the unordered pair of blocks uniquely. This charges at most bTT further additions. Subtracting the degree identities gives

    q+t = 2(aSS − bSS + bTT − aTT)
        ≤ 4bST + 2bSS + 4bTT − 2aTT ≤ 4D.

## Context and attribution

Our question concerns arbitrary starting graphs satisfying the stated conditions. Earlier work [4] excludes a neighbour-only repair in a particular binary polarity construction of order q²+1, using three-edge paths. The block structure of odd square orders is studied in [3], especially around a vertex of degree k+1. The loss bounds in [5] concern specified incidence models. We claim no priority for those methods. We welcome references to any equivalent or stronger bound.

1. [L. Boza, Exact Values and Bounds for Ramsey Numbers of C₄ Versus a Star Graph](https://arxiv.org/abs/2409.12770), tables for 20 leaves.
2. [Walters et al., A Drop at Forty-Nine in Erdős Problem 85](https://doi.org/10.5281/zenodo.23519149).
3. [D. Niedbala Giraudin, Every C₄-free graph on 49 vertices has a vertex of degree at most 6, independent verification](https://hexagonmath.org/pdf/2611.00091v2), §3.
4. [Walters et al., binary endpoint vertex repair, commit 2d48a5307e](https://github.com/rjwalters/lean-genius/commit/2d48a5307e).
5. [C. Davis, Extensions and rigidity](https://itsdavis.com/solved-conjectures/results/erdos-85-four-cycle-threshold/extensions/).

## Reproducibility and disclosure

The [Lean sources](../../../lean/Bound.lean) include Mine.deletionBound (k=m+2) and Mine.minimumDeletions. Original is defined in Theorems.lean, Target in Charge.lean. Free uses common-neighbour uniqueness. Edges are counted once on duplicate-free lists. The additional algebra in the prose is explanatory. The checked conclusions are the stated inequalities.

With Python 3 and the official Lean 4.35.0 distribution including leanexport, leanchecker and leanchecker-paranoid, run from the repository root

    python lean/verificar.py /path/to/lean-4.35.0/bin

The [verification record](../../../lean/verificacion.txt) lists source and certificate hashes. Both checkers use the Lean kernel. The reported axioms are propext, Classical.choice and Quot.sound. Mathematical and bibliographic peer review remain outstanding.

Pascual initiated and directed the project. GPT-6.3 Astra proposed and synthesized arguments, GPT-6.1 Terra explored and criticized cases, GPT-6 Luna organized supplied references, and Codex produced the formalization, ran the checks and drafted this note. This is AI-assisted research. No independent human verification or originality finding is claimed.
