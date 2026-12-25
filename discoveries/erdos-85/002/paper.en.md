[Index](../../../README.md) · English / [Español](paper.es.md)

# At least three additional deletions in the 81-vertex case

**Pascual · Mina π-onera**  
Research note 002 · [Erdős 85](https://www.erdosproblems.com/85) · Partial result

## Statement

Let G be a simple undirected graph on 81 vertices with minimum degree at least 9 and no four-cycle, even with chords. Delete a vertex v of degree exactly 9. Let F be any simple graph on the 80 surviving vertices with minimum degree at least 9 and no four-cycle. Write D for the number of edges of G−v absent in F. Edges added in F are unrestricted subject to these hypotheses.

**Then D ≥ 3.** This excludes repairs with at most two further deletions. The nine edges incident to v are excluded from D. The existence of G or F, sharpness, and eventual monotonicity in Erdős 85 are not established here.

## Proof

Let S be the nine neighbours of v and T the other 71 vertices. Write Bₓ for the neighbours of x in T in G, for x in S. Let q count the vertices of S of degree 9 in G. The other 9−q vertices of S are called high. As in [note 001](../001/paper.en.md), counting two-step walks without immediate return gives degrees at most 10 in G and makes F 9-regular. The blocks Bₓ are disjoint, G[S] is a matching with possible isolates, and every block has size 7 or 8. Indeed, each member has at least eight neighbours in T, and no two members of one block can have a common neighbour in T. Thus 8|Bₓ| ≤ 71. Each high vertex has a partner in G[S] and a block of size 8.

**Capacity.** Let e(x,y) count ordered edges from Bₓ to Bᵧ in G, and put ℓ(x,y) = |Bᵧ| − e(x,y). For each x the sum of ℓ(x,y) over any subset of S is at most 71 − 8|Bₓ|. Each term counts vertices of Bᵧ missed by Bₓ in one step. For partners x,z the blocks have no edge between them. For distinct nonpartners x,y there is at least one such edge by the local obstruction in note 001.

**Cost.** Assume D ≤ 2. Write b for the graph of deleted edges on the surviving vertices. Give x weight

    w(x) = 2 deg_b(x,T) + deg_b(x,S) + ∑_{i ∈ Bₓ} deg_b(i,T).

The sum of weights is at most 2D by disjointness. For every added edge xy inside S,

    2e(x,y) ≤ w(x) + w(y).

Indeed each edge ij between the two blocks gives a path x–i–j–y which must be broken. For fixed x,y these paths are edge-disjoint by common-neighbour uniqueness. Deleting an outer edge contributes two at its S endpoint, deleting the middle edge contributes one at each block. Hence e(x,y) ≤ 2.

**Added edges form a matching.** If xy and xz are both added, the two losses at x total at least 10. A block of size 8 can miss only seven points. A block of size 7 has a partner whose block already accounts for at least seven of the 15 possible misses. Neither case works. A high vertex cannot be an endpoint even of one addition inside S, since its partner alone uses at least seven misses and an addition requires at least five more.

**Extra cost.** Tag x if it has a high partner z. If xy is added inside S and x is tagged, then e(x,y) ≥ 2. Indeed Bₓ has size 7, since a high partner forces x to have degree 9. It misses all eight points of B_z and at least one of its own by parity of the internal degree sum and maximum internal degree one. There are at most six misses left. If Bᵧ has size 8 this suffices. If it has size 7, take an isolate of G[S], which exists by oddness. Its block has size 8 and at least one point missed by Bₓ. Only five misses remain for Bᵧ.

Let E be twice the number of added edges inside S. The matching therefore consumes at least E units of weight plus one per tagged endpoint. Each high vertex of positive weight separately contributes at least one unit. For a high vertex x of zero weight, its partner y must receive a new edge within S. Otherwise y needs a new edge yu to T to restore its degree. Since u lies outside Bᵧ and Bₓ misses only the seven vertices of Bᵧ, some i in Bₓ is adjacent to u. All three edges yx, xi, iu survive by zero weight, giving a four-cycle. Distinct zero-weight high vertices have distinct tagged partners. Hence

    E + 9 − q ≤ 2D.

Finally each of the q degree deficits in S must be filled. Every new edge from S to T consumes a deletion incidence in T because F is 9-regular and the original degrees there were at least 9. Therefore q ≤ E + 2D. Combining gives 9 ≤ 4D, contradicting D ≤ 2.

## Scope, references and reproduction

[Note 001](../001/paper.en.md) gives the earlier two-deletion consequence and background. [Walters and collaborators](https://github.com/rjwalters/lean-genius/commit/2d48a5307e) study neighbour-only repair for a binary polarity construction. Our statement allows changes anywhere on the surviving vertices. See also [the discussion of witness extension](https://github.com/rjwalters/lean-genius/issues/43623). Priority and independent human peer review remain open.

[Mine.threeDeletions](lean/Three.lean) uses Original from Theorems.lean and Free from Blocks.lean. Run with Python 3 and the official Lean 4.35.0 tools from this note's directory.

    python lean/verificar.py /path/to/lean-4.35.0/bin

[Verification log](lean/verificacion.txt) · [Manifest](verification.json). Both checkers use the Lean kernel.

Pascual directed the project. Astra, Terra and Luna contributed arguments, criticism and bibliography. Astra also proposed a separate counting argument for 81 vertices. Codex developed the weighted proof above, formalized it and drafted both editions. This is AI-assisted research.
