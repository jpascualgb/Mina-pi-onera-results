[Español](paper.es.md) · [Previous note](../002/paper.en.md)

# An impossible neighborhood pattern after deleting a vertex from an 81-vertex graph

**Pascual · Mina π-onera**  
Note 003 · Partial result related to [Erdős 85](https://www.erdosproblems.com/85)

[Note 002](../002/paper.en.md) proved that repairing a graph under the conditions below requires at least three additional edge deletions. We ask what a repair with exactly three deletions would look like. Counting two-step paths rules out one specific neighborhood pattern.

## Statement

Let $G$ be a simple undirected graph on 81 vertices with minimum degree at least 9 and no four-cycle, even with chords. Let $v$ have degree 9. Write $W=V(G)\setminus\{v\}$, $S=N_G(v)$ and $T=W\setminus S$. Let $F$ be any simple undirected graph on $W$ with no four-cycle and minimum degree at least 9. Edges may be added anywhere in $W$. Assume exactly three edges of $G-v$ are absent from $F$. This count excludes the nine edges incident to $v$.

Write $d_A(x)=|N_F(x)\cap A|$ and $c(x)=d_S(x)$. **The following two equalities cannot hold simultaneously**

$$
|\{x\in W:c(x)=0\}|=7,\qquad |\{x\in S:c(x)=2\}|=3.
$$

The first count ranges over all 80 surviving vertices. The second ranges only over the nine former neighbors of $v$.

## Proof

Assume both equalities. In each graph, two distinct vertices have at most one common neighbor. In particular, comparing each surviving vertex with $v$ shows that it has at most one neighbor in $S$ in $G$. In $F$, a vertex of degree $d$ starts at least $8d$ nonreturning two-step paths with distinct destinations among the other 79 vertices. Thus $F$ is 9-regular.

**1. Neighborhood counts.** Let $R$ be the set of seven zeros of $c$. For $y\in T$, counting two-step paths from $y$ to $S$ gives

$$
\sum_{w\sim_F y}c(w)\le 9.
$$

If $c(z)=k\ge2$, each of the $9-k$ neighbors of $z$ in $T$ has at least $k-1$ neighbors in $R$ to offset the contribution of $z$ to this sum. The zeros reached are distinct, since two routes to the same zero would give a four-cycle. Thus $(9-k)(k-1)\le7$. Each vertex has degree at least 8 in $G-v$. After losing at most three edges, it can gain at most four to finish with degree 9. Hence $k\le5$, ruling out $k=3,4,5$.

Let $P,Q$ be the vertices with $c=2$ in $S,T$ respectively, and put $X=S\setminus P$. Call vertices in $P\cup Q$ doubles. Since $\sum_W c=81$ and there are seven zeros, there are eight doubles. Thus $|P|=3$, $|Q|=5$ and $|X|=6$. Each double reaches every zero exactly once via two-step paths with middle vertex in $T$. Indeed, each of its seven neighbors in $T$ requires at least one zero. No $y\in T$ can have two double neighbors, since it would need two zero neighbors while each double uses exactly one zero per middle vertex.

**2. All three deletions lie in $T$.** Each $q\in Q$ goes from at least eight neighbors in $T$ to seven. The five lost incidences force all three deletions to be internal to $T$. Thus each vertex in $S$ gains at most one edge. Each $p\in P$ needs that edge inside $S$. If some $x\in S$ were a zero, every $p$ would reach it by a path $p,y,x$ with $y\in T$. The edge $py$ is old and $yx$ must be new, since otherwise $v,p,y,x,v$ would form a four-cycle in $G$. The only possible new edge at $x$ would force the same $y$ for all three $p$, which is impossible. Thus $R\subseteq T$.

**3. Two necessary paths.** Let $n$ count paths from $Q$ to $X$ with middle vertex in $S$. Each $q$ needs a new edge to $S$. Choose one per $q$. Their five endpoints in $S$ are distinct. Each endpoint has a neighbor in $S$ because there are no zeros there, and the edge to that neighbor is old because the endpoint has used its one new edge. Since $G[S]$ has maximum degree one, at most three of those neighbors belong to $P$. At least two belong to $X$. Hence $n\ge2$.

**4. Parity contradiction.** Let $H$ count edges between $R$ and $Q$. Each zero has at most one double neighbor, so $H\le7$. If $H=7$, every zero has a neighbor in $Q$ and, as a middle vertex for that double, has exactly one neighbor in $R$. This would give a 1-regular graph on seven vertices, an impossibility since its degree sum would be odd.

Now count paths from $Q$ to $X$ with middle vertex in $T$. There are $5\cdot7=35$ choices for the first step. The middle vertex has no neighbor in $P$ because it already has a neighbor in $Q$. Except for the $H$ choices ending at a zero, it has at least one neighbor in $X$. Including the paths from step 3 gives

$$
35-H+n\le |Q||X|=30.
$$

Indeed, the endpoints belong to disjoint sets and two different middle vertices for the same pair would give a four-cycle. Thus $H\ge7$, a contradiction. $\square$

## Scope, references and verification

This conditional lemma establishes neither existence of $G$ or $F$, nor a general four-deletion bound, nor the eventual monotonicity of the degree threshold in [Erdős 85, formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/85.lean). See the [discussion of witness extension](https://github.com/rjwalters/lean-genius/issues/43623) and [restricted repair in polarity graphs](https://github.com/rjwalters/lean-genius/commit/2d48a5307e). Here edits are allowed throughout the surviving graph. We claim neither priority nor independent human review.

[Mine.case03](lean/Case03.lean) uses [Original](lean/Theorems.lean) and [Free](lean/Blocks.lean). The formalization retains extra terms in the [path count](lean/Paths02.lean) and uses the [parity inequality](lean/Parity85.lean). To reproduce with Python 3 and Lean 4.35.0, run the following from the directory of this note.

    python lean/verificar.py /path/to/lean-4.35.0/bin

[Verification log](lean/verificacion.txt). Both checkers use the Lean kernel.

Pascual leads Mina π-onera. Astra and Terra proposed and challenged the counting arguments. Codex developed the formal proofs and drafted both versions with AI assistance.

Astra and Luna reviewed excerpts of the argument. Luna flagged the need to justify regularity and parity. The full proof derives both facts. The bibliography gives context and does not establish novelty.
