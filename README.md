# Wire-Shadow Dichotomies, All-Weight Modular Separation, and Arbitrary Laminar Arithmetic Covering for Quantum Functionals

Companion zero-floating-point Python standard-library verifier (`verifiers/verify_laminar_shadows.py`, `0` floating-point literals or references enforced at startup via `ast.parse`, `5` suites + `15/15` negative-control mutants rejected under `--selftest`), zero-import Lean 4 (`leanprover/lean4:v4.37.1` over `Init`, `module` headers, `0 sorry`, `0 native_decide`, `28/28` `#guard_msgs` axiom checks, `7` axiom-free) formalization, and v2 manuscript source (`paper/laminar_quantum_shadows.tex` and `.pdf`).

---

## Main Results

1. **Complete $k$-Leg Laminar Wire-Shadow Dichotomy ($k \ge 4$, Theorems 3.2 and 3.4):**
   - For any nonempty laminar cut family $B \subseteq \mathrm{bipart}(V)$ ($|V| = k \ge 4$) and probability distribution $\theta \in \mathcal{P}(B)$ with $\mathrm{supp}(\theta) = B$, let $T_B$ be the unrooted tree of $B$ and let $K(V)$ be the $k$-leg comparison family of flattening ranks, singleton and grouped-singleton quantum functionals, and Euclidean modular flats. Then
     $$\rho_\infty(\theta) := \inf_{f \in K(V)} \|\alpha_f - \alpha_\theta\|_\infty > 0 \quad \Longleftrightarrow \quad T_B \text{ is neither a star nor a path.}$$
   - **Two-Tour Boundary-Quartet Cancellation:** Reversing the planar DFS contour traversal of one side of an internal cut produces two length-$2$ closed tours whose difference cancels all $k - 2$ internal edges and $2\,\mathrm{width}_u(\mathrm{conv}(y(V)))$, isolating crossing segments on a four-leaf boundary quartet and contradicting an axiom-free division-free Radon elimination theorem (`radon_two_crossing_diagonals_impossible`).
   - **Path-Tree $1\mathrm{D}$ Collision:** Every path laminar tree with $\ge 1$ internal cuts ($12/63$ families on $k = 4$ and $180/831$ families on $k = 5$, including $B_{\mathrm{ch}}$) embeds isometrically onto $[0, 1] \subset \mathbb{R}^1$ with $V_1([0, 1]) = 1$, matching a $1\mathrm{D}$ modular-flat shadow ($\rho_\infty(\theta) = 0$).
   - **Factored Gram Determinant on $B_4^{\max}$ (Proposition 3.5):** For $\theta = (a, b, c, d, e) \in \mathbb{R}_{>0}^5$ ($S = a+b+c+d+e$),
     $$\det G_D(\alpha_\theta) = 4(abcd)^2 \left[ \frac{4 e S}{abcd} + \left(\frac{1}{a} + \frac{1}{b} + \frac{1}{c} + \frac{1}{d}\right)^2 - 2\left(\frac{1}{a^2} + \frac{1}{b^2} + \frac{1}{c^2} + \frac{1}{d^2}\right) \right],$$
     classifying $3\mathrm{D}$ tetrahedral ($> 0$), planar ($= 0$), and non-Euclidean ($< 0$) positive weights.

2. **All-Weight $\preceq_M$-Separation via the $B$-Shifted Integer-Rounded Quadratic Gadget (Section 4, Theorem 4.2):**
   - Resolves Eto's open question (`hexagon:2612.12174v1`, Section 9.3) for **all** strictly positive real weights $\theta \in \mathbb{R}_{>0}^5$ on $B_4^{\max}$ (as well as all $12$ Type-2 four-cut families on $4$ legs and every branched one-internal-cut family in $\mathcal{C}$).
   - Summing over all $e \in E(V)$, replacing $\langle 1 \rangle$ by $\langle B_{\mathrm{shift}} \rangle$ ($B_{\mathrm{shift}} = \lfloor |E_{\mathrm{pos}}|/4 \rfloor + 1$ with $E_{\mathrm{pos}} = \{e \in E(V) : \alpha_\theta(e) > 0\}$, so $B_{\mathrm{shift}} = 2$ on $4$ legs), and rounding $a_e = \lfloor m^{\alpha_\theta(e)} + \frac{1}{2} \rfloor \in \mathbb{Z}_{\ge 1}$ for all $e \in E(V)$ (with $m^{\mu_{\min}(\theta)}(1 - m^{-\rho_\infty(\theta)}) > \sqrt{B_{\mathrm{shift}}} + \frac{1}{2}$, and also $m^{\rho_\infty(\theta)} > \sqrt{B_{\mathrm{shift}}} + 1$ when $E_{\mathrm{pos}} \ne E(V)$) constructs explicit integral separating pairs $(S_\theta, T_\theta)$ ($S_\theta \not\preceq_M T_\theta$ while $f(S_\theta) < f(T_\theta)$ for all $f \in K(V)$) even for irrational weights with transcendental wire values, at wire dimension $m \asymp \rho_\infty(\theta)^{-1/\mu_{\min}(\theta)}$ when $E_{\mathrm{pos}} = E(V)$ (and $m > (\sqrt{B_{\mathrm{shift}}} + 1)^{1/\rho_\infty(\theta)}$ when zero-shadow edges occur).

3. **Arbitrary Laminar Arithmetic Covering on Tight Demands and Strict $\preceq_M$-Separation of $B_{\mathrm{br}}$ Beyond $K(5) \cup \mathcal{C}$ (Section 5, Lemma 5.1, Theorems 5.3 and 5.5, Corollary 5.4 — upgraded in v2):**
   - **Subspace-Adapted Complement Splitting (v2):** Given the current remainder $r$ with $S|S^c$ flattening $F : V_{S^c}^* \to W$ ($X = \mathrm{im}\, F$) and unwanted subspace $Z \subseteq W$, adapting the direct-sum complement $W = Z \oplus K_S$ to $X \cap Z$ guarantees $p(X) \subseteq X$ and $(I_W - p)(X) \subseteq X$, yielding an exact two-sided factorization $AF = FB$ that does not increase flattening ranks across any strict descendant cut $D \subsetneq S$ (including singletons, removing v1's conciseness reduction), any disjoint cut, or any ancestor cut. Postorder peeling proves arithmetic covering on $w_\theta$-tight demands and $\preceq_M$-monotonicity of $F^\theta$ on rational direct sums of graph tensors for **every** laminar family on arbitrary $k \ge 2$ legs (nested or branching), repairing v1's $2 \times 2 \times 3 \times 3$ unadapted projector counter-witness from $R_{AB} = (3, 2)$ to $(1, 2)$.
   - **Separation Beyond Eto's Theorem A Class $\mathcal{C}$:** On $B_{\mathrm{br}} = \{A|BCDE, C|ABDE, E|ABCD, AB|CDE, CD|ABE\}$ with uniform weight $(\frac{1}{5})^5$, $F^\theta$ is provably $\preceq_M$-monotone on all graph-tensor direct sums, has sharp $\ell_\infty$ shadow distance $\frac{1}{10}$ from all $561$ families in $\mathcal{C}$ (at most one internal cut) and certified Cauchy–Schwarz distance $> \frac{1}{320}$ from all five-point Euclidean metrics, and yields an explicit integral five-tensor pair $(S, T)$ ($m = 2^{25} = 33{,}554{,}432$) with $F^\theta(S) = 2{,}207{,}619{,}485{,}697 > 2{,}207{,}619{,}485{,}696 = F^\theta(T)$ ($S \not\preceq_M T$) undetected by any point of $K(5) \cup \{\mathrm{res}\, F^\eta : \mathrm{supp}(\eta) \in \mathcal{C}\}$.

4. **Scope Boundaries and Open Problems (Section 6):**
   - Full modularity of $F^\theta$ on *non-tight* five-tensors on $B_{\mathrm{br}}$ (Eto Section 9.2, e.g. $a = u_{AB}\otimes v_{CDE} + v_{ABE}\otimes u_{CD} \in I_5$, where $F^\theta(a) = g_1(a)^{1-\theta_C} R_C(a)^{\theta_C}$ holds via one-step conditioning onto $B_1 \in \mathcal{C}$) remains open.
   - Explicit quantitative wire-shadow separation certificates for nested $k \ge 6$ laminar families (whose graph-tensor direct-sum $\preceq_M$-monotonicity is now proved by Corollary 5.4) beyond disjoint-internal-cut families remain an open next target.
   - Whether hypergraph unit tensors $u_S$ ($|S| \ge 3$) or $W_{(k)}$ separate internal-cut path laminar functionals ($\rho_\infty(\theta) = 0$) from $1\mathrm{D}$ modular flats under $\preceq_M$ remains open.

---

## Repository Layout

- `paper/laminar_quantum_shadows.tex` & `paper/laminar_quantum_shadows.pdf` — Manuscript source (v2) and compiled PDF.
- `verifiers/verify_laminar_shadows.py` & `verifiers/README.txt` — Pure-stdlib zero-float rational/integer verifier (`5` suites + `15`-mutant `--selftest`) and `anc/` guide.
- `lean/` — Zero-import Lean 4 (`leanprover/lean4:v4.37.1` over `Init`, `module` headers, `0 sorry`, `0 native_decide`) formalization of `28` declarations (`7` axiom-free; `LaminarQuantumShadows.lean`) and `#guard_msgs in #print axioms` audit (`Verify.lean`).

---

## Verification Commands

```powershell
cd lean
lake build LaminarQuantumShadows Verify
cd ..

python -I -B verifiers/verify_laminar_shadows.py --selftest
```

---

## License

All verification code and Lean 4 formalizations are licensed under the Apache License, Version 2.0 (`LICENSE`); the manuscript in `paper/` is distributed under CC BY 4.0.
