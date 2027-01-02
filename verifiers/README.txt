Ancillary Zero-Float Python Verifier and Companion Lean 4 Formalization
=======================================================================

Manuscript:
  Wire-Shadow Dichotomies, All-Weight Modular Separation, and Arbitrary Laminar
  Arithmetic Covering for Quantum Functionals (v3)
  Author: Justin Bronder (Corabo Inc., bronder@corabo.com)
  Date:   January 1, 2027

Requirements:
  - Python 3.10+ standard library ONLY (zero third-party packages; zero
    floating-point literals, calls, or identifiers enforced at startup via
    ast.parse).

Quick Verification Commands (run from repository root or anc/ parent):
  python -I -B verifiers/verify_laminar_shadows.py --selftest

Companion Zero-Import Lean 4 Formalization (lean/, toolchain leanprover/lean4:v4.37.1):
  cd lean
  lake build LaminarQuantumShadows Verify

File Inventory:
  1. verify_laminar_shadows.py
     Pure-stdlib zero-float verifier executing six exact rational/integer
     verification suites plus 18 real validator-call negative-control mutation
     tests (--selftest):
       - Suite 1: Exact polynomial identity verification of the factored
         Schoenberg Gram determinant det G_D(alpha_theta) on B_4^max across
         1,024 rational grid points (strictly exceeding the 3^5 = 243
         Lagrange interpolation threshold for a priori degree <= 2 per
         variable), rational Taylor certificate on arccos(3/4) for Eto's
         uniform shadow, skewed positive non-Euclidean witness, exact
         big-integer interval verification of the B-shifted integer-rounded
         quadratic gadget (B = 2, m = 2^15 = 32,768) on an explicit
         irrational-weight distribution, and non-discrete 5-leg E(V)
         completion against zero-edge flat perturbations.
       - Suite 2: Complete enumeration and Star / Path / Branched-Internal
         wire-shadow dichotomy verification across all 63 nonempty laminar
         families on k = 4 legs (36 stars, 12 paths, 15 branched) and all 831
         nonempty laminar families on k = 5 legs (171 stars, 180 paths, 480
         branched), verifying isometric [0, 1] 1D placements (V_1 = 1) on every
         path family and dual length-2 planar DFS tours, quartet excesses,
         all 12 strict 3-point triangle inequalities in Subcase 1
         (deg(u_R) >= 3), and the exact ray-collinearity contradiction in
         Subcase 2 (deg(u_R) == 2) on every branched-internal family.
       - Suite 3: Exact rational Gaussian-elimination verification of the
         Disjoint-Internal-Cuts Remainder Splitting Lemma on B_br (concise
         2^5 integral demand), alongside the 3x2 non-concise single-leg rank
         blowup witness and the 2x2x3x3 concise k = 6 nested-internal-cut
         (S_1 subsetneq S_2) rank blowup witness.
       - Suite 4: Exhaustive dual-certificate verification that B_br (uniform
         weight 1/5) has L_inf shadow distance >= 1/10 (attained with equality)
         from all 561 one-internal-cut laminar families in Eto's class C on
         5 legs, exact rational Cauchy-Schwarz separation > 1/320
         (198,161,929 / 10,485,760,000 > 153,829,404 / 10,485,760,000) from
         all 5-point Euclidean metrics, verification of the explicit m = 2^25
         integral 5-tensor separating pair (2,207,619,485,697 >
         2,207,619,485,696 and 32^63 < 31^64), and exact flattening ranks of
         Eto Proposition 9.1 (m = 2) and its d = 3 cyclic 3-cycle analogue.
       - Suite 5 (v2): Exact rational verification of the Subspace-Adapted
         Complement Splitting Lemma (Lemma 5.1) and postorder peeling
         (Theorem 5.3): repairs the 2x2x3x3 nested counter-witness onto the
         identical 3D subspace Z with AB ranks dropping from (3, 2) to (1, 2)
         and exact two-sided factorization P F = F B, and verifies full
         postorder subspace-adapted peeling on a 6-leg nested-and-branching
         tree (AB subsetneq ABC, EF, all 6 singletons, dim Y_root = 1,
         6 nonzero peeled pieces, exact zero root remainder, rank non-expansion
         across all 9 cuts).
       - Suite 6 (v3): Exact rational/integer verification of Section 6:
         checks the k >= 6 spine-plus-offshoot internal-path separation witness
         across all 6 <= k <= 100 at base m = 3^k (quartet N=(3,3,5,2,4,2),
         signed form 7, Cauchy-Schwarz sum 105 < 196, rational MVT check
         33^2 * 105 < 7^2 * 64^2, standalone 1/(17k) gap 7*17^2-114*17-21=64,
         and k = 6 explicit certificate m = 729, 163,999 > 163,998),
         exhaustively enumerates all 15,103 nonempty six-label laminar families
         verifying disjoint-orientability <==> max_internal_path <= 2
         (histogram {0: 813, 1: 3940, 2: 7110, 3: 3240}, 11,863 disjoint), and
         checks the exact 0/1 integer restriction sandwiches for Delta_n(r) and
         W_n (n = 3, 4, 5).
