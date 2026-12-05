# Nine vertices for ordered reachability

UnsolvedMath AIM-COMBINATORICS-0177.

**Problem.** Let $G_i$ be the spanning subgraph of a finite simple digraph consisting of edges carrying label $i$, and let $\delta^+(G_i)$ denote its minimum outdegree. Sullivan's Conjecture 6.10, attributed to DeVos, proposes the lower bound $1+\sum_i\delta^+(G_i)$ for the average number of vertices reachable from a fixed vertex by strictly label-increasing paths, including the trivial path, when no increasing rainbow cycle exists. The source leaves the averaging variable implicit. Its definition allows an edge to carry several labels. [Sullivan, Conjectures 6.1 and 6.10](https://arxiv.org/pdf/math/0605646#page=7)

**Counterexample.** Take three vertex classes $A=\{a_0,a_1,a_2\}$, $B=\{b_0,b_1,b_2,b_3\}$ and $C=\{c_0,c_1\}$. Put a directed triangle on $A$, and include all edges along

$$
B\longrightarrow A,\qquad A\longrightarrow C,\qquad C\longrightarrow\{b_0,b_1,b_2\}.
$$

Give each edge both labels. Every outdegree in either layer is three. The graph has neither loops nor oppositely directed edges, so a cycle using distinct labels is impossible with two labels.

For either label order, increasing reachability is ordinary reachability in at most two steps. A start in $B$ reaches itself and all of $A\cup C$. A start in $C$ reaches itself, the first three vertices of $B$, and all of $A$. A start in $A$ reaches all of $A\cup C$ and the first three vertices of $B$. Thus the respective counts are $6,7,8$.

A fixed start in $B$ has mean $6<7$ over label orders. For either order the mean over all starts is $(4\cdot 6+2\cdot 7+3\cdot 8)/9=62/9<7$, so averaging both variables also fails.

Ferudun's six-vertex example treats the average over starts for a fixed label order. [Ferudun, scope and priority note](https://eulersolve.org/papers/aim-combinatorics-0177/)

**Lean.** The finite counterexample, including the no-rainbow-cycle condition, both layer outdegrees and the reachability counts for both orders, is proved in [`DeVos.lean`](DeVos.lean).

Run `lake build` with Lean 4.19.0.
