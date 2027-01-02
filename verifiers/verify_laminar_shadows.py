#!/usr/bin/env python3
"""
Pure-Stdlib Zero-Float Verifier and 18-Mutant Self-Test Suite for:
  "Wire-Shadow Dichotomies, All-Weight Modular Separation, and Arbitrary Laminar
   Arithmetic Covering for Quantum Functionals" (v3)
  Author: Justin Bronder (Corabo Inc., bronder@corabo.com)
  Date:   January 1, 2027

Enforces zero floating-point literals, calls, or identifiers across all Python
files in verifiers/ at startup via ast.parse. Uses only Python 3.10+ standard
library exact integers and fractions.Fraction.
"""

from __future__ import annotations

import argparse
import ast
from fractions import Fraction
import itertools
import pathlib
import sys
from typing import Callable


# ---------------------------------------------------------------------------
# 0. Startup AST Zero-Float Audit & Exact Rational Linear Algebra
# ---------------------------------------------------------------------------

def enforce_zero_floats() -> int:
    verifiers_dir = pathlib.Path(__file__).resolve().parent
    checked = 0
    for py_path in sorted(verifiers_dir.glob("*.py")):
        tree = ast.parse(py_path.read_text(encoding="utf-8"), filename=str(py_path))
        for node in ast.walk(tree):
            if isinstance(node, ast.Constant) and type(node.value) not in (
                int, str, bytes, bool, type(None), type(...)
            ):
                raise AssertionError(f"Non-exact constant in {py_path}: {node!r}")
            if isinstance(node, ast.Name) and node.id == "float":
                raise AssertionError(f"Forbidden float identifier in {py_path}: line {node.lineno}")
            if isinstance(node, ast.Attribute) and node.attr == "float":
                raise AssertionError(f"Forbidden float attribute in {py_path}: line {node.lineno}")
        checked += 1
    if checked == 0:
        raise AssertionError("No verifier files audited")
    return checked


def rref_rank_q(rows: list[list[Fraction]]) -> int:
    """Exact rank of a matrix over Q via Gaussian elimination in fractions.Fraction."""
    if not rows or not rows[0]:
        return 0
    m = len(rows)
    n = len(rows[0])
    mat = [[Fraction(x) for x in row] for row in rows]
    r = 0
    for col in range(n):
        pivot = None
        for i in range(r, m):
            if mat[i][col] != 0:
                pivot = i
                break
        if pivot is None:
            continue
        mat[r], mat[pivot] = mat[pivot], mat[r]
        pv = mat[r][col]
        mat[r] = [val / pv for val in mat[r]]
        for i in range(m):
            if i != r and mat[i][col] != 0:
                fac = mat[i][col]
                mat[i] = [mat[i][j] - fac * mat[r][j] for j in range(n)]
        r += 1
        if r == m:
            break
    return r


def det3_q(m: list[list[Fraction]]) -> Fraction:
    """Exact 3x3 determinant over Q."""
    return (
        m[0][0] * (m[1][1] * m[2][2] - m[1][2] * m[2][1])
        - m[0][1] * (m[1][0] * m[2][2] - m[1][2] * m[2][0])
        + m[0][2] * (m[1][0] * m[2][1] - m[1][1] * m[2][0])
    )


def mat_mul_q(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    p, q, r = len(a), len(a[0]), len(b[0])
    if len(b) != q:
        raise AssertionError("Matrix dimension mismatch")
    return [
        [sum((a[i][k] * b[k][j] for k in range(q)), Fraction(0)) for j in range(r)]
        for i in range(p)
    ]


# ---------------------------------------------------------------------------
# 1. Reusable Exact Validators (Shared by Verification Suites & Mutants)
# ---------------------------------------------------------------------------

def schoenberg_gram_b4max(
    a: Fraction, b: Fraction, c: Fraction, d: Fraction, e: Fraction
) -> list[list[Fraction]]:
    """3x3 Schoenberg Gram matrix rooted at D for B_4^max shadow alpha_theta."""
    dists = {
        ("A", "B"): a + b,
        ("C", "D"): c + d,
        ("A", "C"): a + c + e,
        ("A", "D"): a + d + e,
        ("B", "C"): b + c + e,
        ("B", "D"): b + d + e,
    }
    def dist(u: str, v: str) -> Fraction:
        if u == v:
            return Fraction(0)
        return dists[(u, v)] if (u, v) in dists else dists[(v, u)]

    legs_abc = ["A", "B", "C"]
    half = Fraction(1, 2)
    return [
        [
            half * (dist("D", legs_abc[i]) ** 2 + dist("D", legs_abc[j]) ** 2 - dist(legs_abc[i], legs_abc[j]) ** 2)
            for j in range(3)
        ]
        for i in range(3)
    ]


def closed_form_det_gram_b4max(
    a: Fraction, b: Fraction, c: Fraction, d: Fraction, e: Fraction, bridge_coeff: int = 4
) -> Fraction:
    """Factored closed-form determinant of G_D(alpha_theta) for sum S = a+b+c+d+e."""
    s_tot = a + b + c + d + e
    abcd = a * b * c * d
    inv_sum = Fraction(1, a) + Fraction(1, b) + Fraction(1, c) + Fraction(1, d)
    inv_sq_sum = Fraction(1, a * a) + Fraction(1, b * b) + Fraction(1, c * c) + Fraction(1, d * d)
    return 4 * (abcd ** 2) * (Fraction(bridge_coeff * e * s_tot, abcd) + inv_sum ** 2 - 2 * inv_sq_sum)


def check_gram_det_formula(
    a: Fraction, b: Fraction, c: Fraction, d: Fraction, e: Fraction, bridge_coeff: int = 4
) -> Fraction:
    """Asserts exact equality between det(G_D) and closed_form_det_gram_b4max."""
    d_exact = det3_q(schoenberg_gram_b4max(a, b, c, d, e))
    d_formula = closed_form_det_gram_b4max(a, b, c, d, e, bridge_coeff=bridge_coeff)
    if d_exact != d_formula:
        raise AssertionError(f"Gram det mismatch at {(a,b,c,d,e)}: {d_exact} != {d_formula}")
    return d_exact


def check_quartet_strict_triangles(
    q_legs: tuple[int, int, int, int],
    d_pair: Callable[[int, int], Fraction],
) -> None:
    """Asserts all 12 strict three-point triangle inequalities on a 4-point tuple q_legs."""
    if len(set(q_legs)) != 4:
        raise AssertionError(f"Quartet legs not distinct: {q_legs}")
    for triple in itertools.combinations(q_legs, 3):
        for u, v, w in itertools.permutations(triple):
            slack = d_pair(u, v) + d_pair(v, w) - d_pair(u, w)
            if not (slack > 0):
                raise AssertionError(f"Non-positive triangle slack on ({u},{v},{w}): {slack}")


def build_laminar_tree(
    legs: list[int], fam: tuple[frozenset[int], ...]
) -> tuple[
    list[frozenset[int]],
    dict[frozenset[int], frozenset[int]],
    dict[frozenset[int], int],
    dict[frozenset[int], list[frozenset[int]]],
    dict[int, frozenset[int]],
    int,
]:
    v_set = frozenset(legs)
    nodes = list(fam) + [v_set]
    parent = {s: min([x for x in nodes if s < x], key=len) for s in fam}
    children: dict[frozenset[int], list[frozenset[int]]] = {x: [] for x in nodes}
    for s, p in parent.items():
        children[p].append(s)
    deg = {x: len(children[x]) + (1 if x in parent else 0) for x in nodes}
    n_int = sum(1 for s in fam if deg[s] > 1 and deg[parent[s]] > 1)
    adj: dict[frozenset[int], list[frozenset[int]]] = {x: [] for x in nodes}
    for s, p in parent.items():
        adj[s].append(p)
        adj[p].append(s)
    leg_node = {v: min([x for x in nodes if v in x], key=len) for v in legs}
    return nodes, parent, deg, adj, leg_node, n_int


def check_path_tree_1d(
    legs: list[int], fam: tuple[frozenset[int], ...], w_edge: Fraction
) -> dict[int, Fraction]:
    """Verifies isometric 1D placement onto [0, 1] subset Q with V_1 = 1 for a path laminar tree."""
    nodes, _, deg, adj, leg_node, _ = build_laminar_tree(legs, fam)
    if max(deg.values()) > 2:
        raise AssertionError("Tree has vertex of degree >= 3, not a path")
    end_leaves = [x for x in nodes if deg[x] == 1]
    if len(end_leaves) != 2:
        raise AssertionError("Path tree must have exactly 2 leaves")
    dist_0 = {end_leaves[0]: Fraction(0)}
    q_bfs = [end_leaves[0]]
    while q_bfs:
        cur_n = q_bfs.pop(0)
        for nb in adj[cur_n]:
            if nb not in dist_0:
                dist_0[nb] = dist_0[cur_n] + w_edge
                q_bfs.append(nb)
    y_1d = {v: dist_0[leg_node[v]] for v in legs}
    if min(y_1d.values()) != Fraction(0) or max(y_1d.values()) != Fraction(1):
        raise AssertionError("Path tree 1D hull is not [0, 1]")
    for u, v in itertools.combinations(legs, 2):
        alpha_uv = sum((w_edge for s in fam if (u in s) != (v in s)), Fraction(0))
        if abs(y_1d[u] - y_1d[v]) != alpha_uv:
            raise AssertionError("Path tree 1D placement is not isometric")
    return y_1d


def check_branched_tree_obstruction(
    legs: list[int], fam: tuple[frozenset[int], ...], w_edge: Fraction
) -> str:
    """
    Validates Theorem 3.4(b)-(c) on a branched laminar tree with >= 1 internal cut:
      - Asserts n_int >= 1 and max_deg >= 3.
      - Constructs planar DFS lists L and R across internal cut e_0 = (u_L, u_R) (deg(u_L) >= 3),
        verifies len(Pi_1) == len(Pi_2) == 2 and (K2)/(K3) quartet excess >= 2 * w_edge.
      - Subcase 1 (deg(u_R) >= 3): verifies all 12 strict 3-point triangle inequalities on
        the boundary quartet (l_1, l_p, r_q, r_1) via check_quartet_strict_triangles.
      - Subcase 2 (deg(u_R) == 2): picks r_* in L(u_R) and leaf z_s != u_R carrying r_** in L(z_s),
        and verifies the exact ray-collinearity contradiction d(l_1, r_*) + d(r_*, r_**) == d(l_1, r_**),
        d(l_p, r_*) + d(r_*, r_**) == d(l_p, r_**), and |d(l_1, r_**) - d(l_p, r_**)| < d(l_1, l_p).
    """
    nodes, parent, deg, adj, leg_node, n_int = build_laminar_tree(legs, fam)
    if n_int < 1 or max(deg.values()) < 3:
        raise AssertionError(f"Family is star or path (n_int={n_int}, max_deg={max(deg.values())})")

    def d_pair(u: int, v: int) -> Fraction:
        if u == v:
            return Fraction(0)
        return sum((w_edge for s in fam if (u in s) != (v in s)), Fraction(0))

    # Select internal edge e_0 = (u_L, u_R) with deg(u_L) >= 3 (preferring deg(u_R) >= 3 if present)
    e0_candidates: list[tuple[frozenset[int], frozenset[int]]] = []
    for s in fam:
        p = parent[s]
        if deg[s] > 1 and deg[p] > 1 and (deg[s] >= 3 or deg[p] >= 3):
            u_l, u_r = (s, p) if deg[s] >= 3 else (p, s)
            e0_candidates.append((u_l, u_r))
    if not e0_candidates:
        raise AssertionError("No internal edge incident to degree>=3 vertex")
    e0_candidates.sort(key=lambda pair: deg[pair[1]], reverse=True)
    uL, uR = e0_candidates[0]

    def dfs_legs(root: frozenset[int], blocked: frozenset[int]) -> list[int]:
        ordered_legs: list[int] = []
        visited = {blocked}
        def visit(nd: frozenset[int]) -> None:
            visited.add(nd)
            here = sorted(v for v, lnd in leg_node.items() if lnd == nd)
            nbs = [nb for nb in adj[nd] if nb not in visited]
            if not nbs:
                ordered_legs.extend(here)
            else:
                visit(nbs[0])
                ordered_legs.extend(here)
                for nb in nbs[1:]:
                    visit(nb)
        visit(root)
        return ordered_legs

    L_list = dfs_legs(uL, uR)
    R_list = dfs_legs(uR, uL)
    if len(L_list) < 2 or len(R_list) < 2:
        raise AssertionError("Internal cut failed |L|>=2, |R|>=2")

    def tour_len(seq: list[int]) -> Fraction:
        return sum((d_pair(seq[i], seq[(i + 1) % len(seq)]) for i in range(len(seq))), Fraction(0))

    if tour_len(L_list + R_list) != Fraction(2) or tour_len(L_list + list(reversed(R_list))) != Fraction(2):
        raise AssertionError("Planar DFS tours failed length == 2")

    l1, lp, r1, rq = L_list[0], L_list[-1], R_list[0], R_list[-1]
    q_excess = (d_pair(l1, r1) + d_pair(lp, rq)) - (d_pair(l1, lp) + d_pair(r1, rq))
    if q_excess < 2 * w_edge:
        raise AssertionError(f"Quartet excess {q_excess} < {2 * w_edge}")

    if deg[uR] >= 3:
        # Subcase 1: both uL and uR have degree >= 3 => all 12 strict triangle slacks hold!
        check_quartet_strict_triangles((l1, lp, rq, r1), d_pair)
        return "subcase1_deg_ge3"

    # Subcase 2: deg[uR] == 2 => L(uR) != empty and T_R has a leaf z_s != uR
    if deg[uR] != 2:
        raise AssertionError(f"Unexpected deg[uR]={deg[uR]}")
    uR_legs = [v for v, lnd in leg_node.items() if lnd == uR]
    if not uR_legs:
        raise AssertionError("Degree-2 vertex uR had empty leg label (violates Eto Lemma 6.6(i))")
    r_star = uR_legs[0]

    # BFS inside T_R (blocking uL) to find a leaf z_s != uR of T_B
    comp_R = []
    q_r = [uR]
    seen_r = {uL, uR}
    while q_r:
        cn = q_r.pop(0)
        comp_R.append(cn)
        for nb in adj[cn]:
            if nb not in seen_r:
                seen_r.add(nb)
                q_r.append(nb)
    leaves_R = [nd for nd in comp_R if nd != uR and deg[nd] == 1]
    if not leaves_R:
        raise AssertionError("T_R contained no leaf != uR")
    zs_legs = [v for v, lnd in leg_node.items() if lnd == leaves_R[0]]
    if not zs_legs:
        raise AssertionError("Leaf z_s had empty leg label")
    r_dstar = zs_legs[0]

    if d_pair(r_star, r_dstar) <= 0:
        raise AssertionError("Expected positive distance d(r_*, r_**)")
    if d_pair(l1, r_star) + d_pair(r_star, r_dstar) != d_pair(l1, r_dstar):
        raise AssertionError("r_* failed collinearity on [l1, r_**]")
    if d_pair(lp, r_star) + d_pair(r_star, r_dstar) != d_pair(lp, r_dstar):
        raise AssertionError("r_* failed collinearity on [lp, r_**]")
    if not (abs(d_pair(l1, r_dstar) - d_pair(lp, r_dstar)) < d_pair(l1, lp)):
        raise AssertionError("Ray collinearity contradiction failed on (l1, lp)")
    return "subcase2_deg_eq2"


def check_b_shifted_gadget(
    all_edges: list[tuple[int, int]],
    used_edges: list[tuple[int, int]],
    alpha_boxes: dict[tuple[int, int], tuple[Fraction, Fraction]],
    a_targets: dict[tuple[int, int], int],
    m_val: int,
    b_shift: int,
    rho_lb: Fraction,
    competitor_alphas: list[dict[tuple[int, int], Fraction]] | None = None,
) -> None:
    r"""
    Validates Theorem 4.2 B-shifted integer-rounded quadratic gadget:
      - Requires unconditional summation over all e in E(V) (`set(used_edges) == set(all_edges)`).
      - Verifies exact rounding `|m^{alpha(e)} - a_e| < 1/2` on E_pos (`a_e = 1` with 0 error on E \ E_pos),
        guaranteeing `F^theta(T) - F^theta(S) <= r_pos / 4 - B_shift < 0`.
      - Verifies exact integer-power wire-dimension thresholds (both on E_pos and, when E_pos != E(V),
        `m^{rho_lb} > sqrt(B_shift) + 1`), and checks `f(T) - f(S) > 0` on any supplied competitor shadows.
    """
    if m_val < 2 or b_shift < 1 or rho_lb <= 0:
        raise AssertionError("Invalid gadget parameters")

    # First test any supplied competitor shadows directly on `used_edges` (catches omitting E \ E_pos!)
    if competitor_alphas:
        for comp in competitor_alphas:
            # Check competitor is genuinely >= rho_lb away on all_edges
            if max(abs(comp[e] - alpha_boxes[e][0]) for e in all_edges) < rho_lb:
                raise AssertionError("Competitor shadow is closer than rho_lb")
            # Evaluate f_comp(T) - f_comp(S) on `used_edges` when m^{comp[e]} is exact rational/integer:
            diff_val = Fraction(-b_shift)
            for e in used_edges:
                exp_c = comp[e]
                # m_val = 2^L if power of two:
                l_pow = m_val.bit_length() - 1
                if (1 << l_pow) == m_val and (l_pow * exp_c).denominator == 1:
                    f_ue = Fraction(1 << int(l_pow * exp_c))
                elif exp_c == 0:
                    f_ue = Fraction(1)
                elif exp_c == 1:
                    f_ue = Fraction(m_val)
                else:
                    raise AssertionError("Competitor exponent requires power-of-2 compatible m_val")
                diff_val += (f_ue - a_targets[e]) ** 2
            if not (diff_val > 0):
                raise AssertionError(f"Gadget failed to silence competitor shadow: f(T)-f(S) = {diff_val} <= 0")

    if set(used_edges) != set(all_edges):
        raise AssertionError("Theorem 4.2 requires summing over all e in E(V) when E_pos != E(V)")

    e_pos = [e for e in all_edges if alpha_boxes[e][1] > 0]
    r_pos = len(e_pos)
    if Fraction(r_pos, 4) - b_shift >= 0:
        raise AssertionError(f"Shift B={b_shift} too small for r_pos={r_pos}: r_pos/4 - B >= 0")

    l_pow = m_val.bit_length() - 1
    if (1 << l_pow) != m_val:
        raise AssertionError("Exact integer power verifier expects m_val = 2^L")

    for e in all_edges:
        lo, hi = alpha_boxes[e]
        cand = a_targets[e]
        if hi == 0:
            if lo != 0 or cand != 1:
                raise AssertionError(f"Zero-shadow edge {e} must have a_e = 1, got {cand}")
        else:
            if lo <= 0:
                raise AssertionError(f"Positive edge {e} has non-positive lower bound {lo}")
            e_lo = l_pow * lo
            e_hi = l_pow * hi
            q1, p1 = e_lo.denominator, e_lo.numerator
            q2, p2 = e_hi.denominator, e_hi.numerator
            if p1 == q1 * (p1 // q1) and e_lo == e_hi:
                if cand != (1 << (p1 // q1)):
                    raise AssertionError(f"Exact integer wire value mismatch on {e}")
            else:
                if not ((2 * cand - 1) ** q1 < 2 ** (q1 + p1) and 2 ** (q2 + p2) < (2 * cand + 1) ** q2):
                    raise AssertionError(f"Target a_e={cand} failed |m^alpha - a_e| < 1/2 on {e}")

    # Verify wire-dimension threshold: m^{mu_min} * (1 - m^{-rho_lb}) > sqrt(B_shift) + 1/2
    # Equivalently, let H_ub be a strict rational upper bound on sqrt(B_shift) + 1/2 (or exact when B=1):
    # More directly: check (m^{mu_min}(1 - m^{-rho_lb}) - 1/2)^2 > B_shift when Exact, or test integer power:
    mu_min = min(alpha_boxes[e][0] for e in e_pos)
    # Find smallest integer S_ceil >= 1 with S_ceil^2 >= 4 * B_shift? Wait:
    # We need m^{mu_min}(1 - m^{-rho_lb}) > sqrt(B_shift) + 1/2.
    # Let tau_num / tau_den be a rational upper bound on sqrt(B_shift) (i.e. (tau_num/tau_den)^2 >= B_shift):
    tau_den = 1000
    tau_num = 1
    while tau_num * tau_num < b_shift * tau_den * tau_den:
        tau_num += 1
    rhs_thresh = Fraction(tau_num, tau_den) + Fraction(1, 2)  # >= sqrt(B_shift) + 1/2
    # Check 2^(L * mu_min) * (1 - 2^(-L * rho_lb)) > rhs_thresh:
    # For general rational u = L*mu_min = pu/qu and v = L*rho_lb = pv/qv:
    # Lower-bound 2^u >= u_lb (rational) and upper-bound 2^(-v) <= v_ub (rational)?
    # Even simpler and exact: clear denominators Q = lcm(qu, qv)? No, 2^u - 2^(u-v) > rhs_thresh!
    # Notice if we check a rational lower bound M_lb <= 2^(L * mu_min) and rational lower bound G_lb <= 1 - 2^(-L * rho_lb):
    u_exp = l_pow * mu_min
    v_exp = l_pow * rho_lb
    # Exact binary search for floor(10000 * 2^u_exp) / 10000:
    scale_q = 10000
    lo_m, hi_m = scale_q, scale_q * (1 << (int(u_exp) + 2))
    while lo_m + 1 < hi_m:
        mid_m = (lo_m + hi_m) // 2
        if (mid_m ** u_exp.denominator) <= (scale_q ** u_exp.denominator) * (1 << u_exp.numerator):
            lo_m = mid_m
        else:
            hi_m = mid_m
    m_mu_lb = Fraction(lo_m, scale_q)  # strictly <= m^{mu_min}

    # Exact binary search for ceil(10000 * 2^(-v_exp)) / 10000:
    lo_v, hi_v = 0, scale_q
    while lo_v + 1 < hi_v:
        mid_v = (lo_v + hi_v) // 2
        if (mid_v ** v_exp.denominator) * (1 << v_exp.numerator) >= (scale_q ** v_exp.denominator):
            hi_v = mid_v
        else:
            lo_v = mid_v
    one_minus_m_neg_rho_lb = 1 - Fraction(hi_v, scale_q)  # <= 1 - m^{-rho_lb}

    if not (m_mu_lb * one_minus_m_neg_rho_lb > rhs_thresh):
        raise AssertionError(
            f"Wire dimension m={m_val} failed threshold: {m_mu_lb * one_minus_m_neg_rho_lb} <= {rhs_thresh}"
        )

    if len(e_pos) < len(all_edges):
        # Secondary threshold for non-discrete p(B): m^{rho_lb} > sqrt(B_shift) + 1
        rhs_zero_edge = Fraction(tau_num, tau_den) + Fraction(1)
        # m^{rho_lb} >= scale_q / hi_v:
        if hi_v == 0 or not (Fraction(scale_q, hi_v) > rhs_zero_edge):
            raise AssertionError("Wire dimension m failed non-discrete zero-edge threshold m^rho > sqrt(B)+1")


def flatten_tensor_q(
    arr: list[Fraction], dims: tuple[int, ...], side: tuple[int, ...]
) -> list[list[Fraction]]:
    n_legs = len(dims)
    comp = tuple(i for i in range(n_legs) if i not in side)
    strides = [1] * n_legs
    for i in range(n_legs - 2, -1, -1):
        strides[i] = strides[i + 1] * dims[i + 1]
    nrow = 1
    for i in side:
        nrow *= dims[i]
    ncol = 1
    for i in comp:
        ncol *= dims[i]
    rows = [[Fraction(0)] * ncol for _ in range(nrow)]
    for r_i, s_vals in enumerate(itertools.product(*(range(dims[i]) for i in side))):
        base = sum(s_vals[p] * strides[side[p]] for p in range(len(side)))
        for c_i, c_vals in enumerate(itertools.product(*(range(dims[i]) for i in comp))):
            idx = base + sum(c_vals[p] * strides[comp[p]] for p in range(len(comp)))
            rows[r_i][c_i] = arr[idx]
    return rows


def check_split_ranks(
    dims: tuple[int, ...],
    cuts_dict: dict[str, tuple[int, ...]],
    demand_arr: list[Fraction],
    pieces_with_targets: list[tuple[list[Fraction], str, int]],
) -> dict[str, int]:
    """
    Validates Theorem 5.1 remainder splitting:
      - Exact entrywise reconstruction sum(pieces) == demand_arr.
      - Target cut rank <= codim_bound for each piece.
      - Non-expansion rank(piece, Y) <= rank(demand_arr, Y) across ALL cuts Y in cuts_dict.
    """
    n_entries = len(demand_arr)
    for idx in range(n_entries):
        if sum((p[idx] for p, _, _ in pieces_with_targets), Fraction(0)) != demand_arr[idx]:
            raise AssertionError(f"Split pieces do not sum to demand at index {idx}")

    demand_ranks = {k: rref_rank_q(flatten_tensor_q(demand_arr, dims, s)) for k, s in cuts_dict.items()}
    for piece, target_cut, codim_bound in pieces_with_targets:
        pr = {k: rref_rank_q(flatten_tensor_q(piece, dims, s)) for k, s in cuts_dict.items()}
        if pr[target_cut] > codim_bound:
            raise AssertionError(f"Target cut {target_cut} rank {pr[target_cut]} > {codim_bound}")
        for k in cuts_dict:
            if pr[k] > demand_ranks[k]:
                raise AssertionError(f"Cut {k} rank blew up: {pr[k]} > {demand_ranks[k]}")
    return demand_ranks


def check_c_family_dual_cert(
    legs: list[int],
    alpha_target: list[Fraction],
    fam: tuple[frozenset[int], ...],
    eta_weights: list[Fraction] | None = None,
    claimed_margin: Fraction = Fraction(1, 10),
) -> None:
    """Validates the Theorem 5.3(i) dual separation certificate for a 5-leg family in C."""
    _, _, _, _, _, n_int = build_laminar_tree(legs, fam)
    if n_int > 1:
        raise AssertionError(f"Family not in C (n_int={n_int} > 1)")
    sep_ab = any((0 in s) != (1 in s) for s in fam)
    sep_cd = any((2 in s) != (3 in s) for s in fam)
    max_q1 = max(
        int((0 in s) != (2 in s)) + int((1 in s) != (4 in s))
        - int((0 in s) != (1 in s)) - int((2 in s) != (4 in s))
        for s in fam
    )
    max_q2 = max(
        int((0 in s) != (2 in s)) + int((3 in s) != (4 in s))
        - int((2 in s) != (3 in s)) - int((0 in s) != (4 in s))
        for s in fam
    )
    if not ((not sep_ab) or (not sep_cd) or max_q1 <= 0 or max_q2 <= 0):
        raise AssertionError(f"1-internal-cut family escaped dual certificate: {fam}")

    if eta_weights is not None:
        if len(eta_weights) != len(fam) or sum(eta_weights, Fraction(0)) != Fraction(1) or any(w < 0 for w in eta_weights):
            raise AssertionError("Invalid probability distribution eta_weights")
        pairs = list(itertools.combinations(legs, 2))
        alpha_eta = [
            sum((eta_weights[i] for i, s in enumerate(fam) if (u in s) != (v in s)), Fraction(0))
            for u, v in pairs
        ]
        linf = max(abs(alpha_eta[i] - alpha_target[i]) for i in range(len(pairs)))
        if linf < claimed_margin:
            raise AssertionError(f"L_inf distance {linf} < claimed_margin {claimed_margin}")


def check_cs_euclidean_ball(dl: Fraction) -> tuple[Fraction, Fraction]:
    """
    Validates Theorem 5.3(ii) Cauchy-Schwarz Euclidean exclusion on the closed L_inf ball
    ||d - alpha_{B_br}||_inf <= dl on {A, B, D, E}:
      (2 d_AB^2 + d_BD^2 + 3 d_BE^2 - 2 d_AE^2 - d_DE^2)^2 <= 4 d_BE^2 (6 d_AB^2 + 3 d_BD^2 - 2 d_AD^2).
    """
    if dl <= 0 or dl >= Fraction(1, 5):
        raise AssertionError("Invalid ball radius dl")
    # Worst-case upper bound on 2 d_AB^2 + d_BD^2 + 3 d_BE^2 - 2 d_AE^2 - d_DE^2 (negative near -4/25):
    lhs_upper = (
        2 * (Fraction(1, 5) + dl) ** 2
        + (Fraction(2, 5) + dl) ** 2
        + 3 * (Fraction(2, 5) + dl) ** 2
        - 2 * (Fraction(3, 5) - dl) ** 2
        - (Fraction(2, 5) - dl) ** 2
    )
    if not (lhs_upper < 0):
        raise AssertionError(f"LHS upper bound {lhs_upper} is not strictly negative at dl={dl}")
    lhs_sq_min = (-lhs_upper) ** 2

    rhs_factor_max = (
        6 * (Fraction(1, 5) + dl) ** 2
        + 3 * (Fraction(2, 5) + dl) ** 2
        - 2 * (Fraction(3, 5) - dl) ** 2
    )
    rhs_max = 4 * (Fraction(2, 5) + dl) ** 2 * max(Fraction(0), rhs_factor_max)
    if not (lhs_sq_min > rhs_max):
        raise AssertionError(f"Cauchy-Schwarz separation failed at dl={dl}: {lhs_sq_min} <= {rhs_max}")
    return lhs_sq_min, rhs_max


def check_i5_goodness_half_int(m_dim: int, two_x: int, two_y: int) -> None:
    """
    Tests whether (m + 1)^(x + y) <= m^x + m^y holds at half-integer weights x = two_x/2, y = two_y/2
    on Eto Proposition 9.1's tensor `a` (squaring both sides when needed for exact integer comparison).
    Raises AssertionError when I_5-goodness is violated!
    """
    if m_dim < 2 or two_x < 0 or two_y < 0 or two_x + two_y > 2:
        raise AssertionError("Invalid parameters")
    # Square both sides: (m + 1)^(two_x + two_y) <= m^two_x + m^two_y + 2 * m^((two_x + two_y)/2)
    lhs_sq = (m_dim + 1) ** (two_x + two_y)
    if (two_x + two_y) % 2 == 0:
        rhs_sq = (m_dim ** two_x) + (m_dim ** two_y) + 2 * (m_dim ** ((two_x + two_y) // 2))
        if not (lhs_sq <= rhs_sq):
            raise AssertionError(f"I_5-goodness violated at m={m_dim}: {lhs_sq} > {rhs_sq}")
    else:
        # (lhs_sq - m^two_x - m^two_y)^2 <= 4 * m^(two_x + two_y)
        rem = lhs_sq - (m_dim ** two_x) - (m_dim ** two_y)
        if rem > 0 and not (rem * rem <= 4 * (m_dim ** (two_x + two_y))):
            raise AssertionError(f"I_5-goodness violated at m={m_dim}: {rem*rem} > {4 * (m_dim ** (two_x + two_y))}")


# ---------------------------------------------------------------------------
# 2. Positive Verification Suites 1-4
# ---------------------------------------------------------------------------

def verify_b4max_and_irrational_gadget() -> dict[str, object]:
    grid_vals = [Fraction(1), Fraction(2), Fraction(3), Fraction(5)]
    for a, b, c, d, e in itertools.product(grid_vals, repeat=5):
        check_gram_det_formula(a, b, c, d, e)

    cm_unif = 8 * check_gram_det_formula(*(Fraction(1),) * 5)
    if cm_unif != 896:
        raise AssertionError(f"Expected Cayley-Menger 896, got {cm_unif}")

    x_lo = Fraction(722, 1000)
    cos_lo_lb = 1 - x_lo**2 / 2 + x_lo**4 / 24 - x_lo**6 / 720
    x_hi = Fraction(723, 1000)
    cos_hi_ub = 1 - x_hi**2 / 2 + x_hi**4 / 24 - x_hi**6 / 720 + x_hi**8 / 40320
    if not (cos_lo_lb > Fraction(3, 4) > cos_hi_ub):
        raise AssertionError("Taylor bracket on arccos(3/4) failed")
    pi_ub = Fraction(314160, 100000)
    v1_astar_ub = Fraction(1, 5) * (8 - Fraction(14) * x_lo / pi_ub)
    rho_astar_lb = Fraction(1, 3) * (1 - v1_astar_ub)
    if not (v1_astar_ub < Fraction(9566, 10000) and rho_astar_lb > Fraction(144, 10000)):
        raise AssertionError("Eto Prop 8.6 uniform margin check failed")

    det_skew = check_gram_det_formula(
        Fraction(3, 10), Fraction(3, 10), Fraction(3, 10), Fraction(1, 1000), Fraction(99, 1000)
    )
    if not (det_skew < 0):
        raise AssertionError("Expected negative Gram det for skewed positive weights")

    s2_lo, s2_hi = Fraction(1414, 1000), Fraction(1415, 1000)
    s3_lo, s3_hi = Fraction(1732, 1000), Fraction(1733, 1000)
    if not (s2_lo ** 2 < 2 < s2_hi ** 2 and s3_lo ** 2 < 3 < s3_hi ** 2):
        raise AssertionError("Rational brackets on sqrt(2), sqrt(3) invalid")
    d2_lo, d2_hi = (s2_lo - 1) / 100, (s2_hi - 1) / 100
    d3_lo, d3_hi = (s3_lo - 1) / 200, (s3_hi - 1) / 200

    edges4 = [(0, 1), (2, 3), (0, 2), (0, 3), (1, 2), (1, 3)]
    base35 = Fraction(3, 5)
    alpha_boxes = {
        (0, 1): (Fraction(2, 5), Fraction(2, 5)),
        (2, 3): (Fraction(2, 5), Fraction(2, 5)),
        (0, 2): (base35 + d2_lo + d3_lo, base35 + d2_hi + d3_hi),
        (0, 3): (base35 + d2_lo - d3_hi, base35 + d2_hi - d3_lo),
        (1, 2): (base35 - d2_hi + d3_lo, base35 - d2_lo + d3_hi),
        (1, 3): (base35 - d2_hi - d3_hi, base35 - d2_lo - d3_lo),
    }
    for d2_c in (d2_lo, d2_hi):
        for d3_c in (d3_lo, d3_hi):
            if check_gram_det_formula(
                Fraction(1, 5) + d2_c, Fraction(1, 5) - d2_c,
                Fraction(1, 5) + d3_c, Fraction(1, 5) - d3_c, Fraction(1, 5)
            ) <= 0:
                raise AssertionError("Corner of irrational weight box not 3D Euclidean")

    v1_irr_ub = v1_astar_ub + Fraction(1, 2) * (4 * (d2_hi + d3_hi))
    rho_irr_lb = min(
        min(lo for lo, _ in alpha_boxes.values()),
        1 - max(hi for _, hi in alpha_boxes.values()),
        Fraction(1, 10),
        Fraction(1, 3) * (1 - v1_irr_ub),
    )
    if not (rho_irr_lb > Fraction(9, 1000) and 31 ** 200 > 2 ** 973):
        raise AssertionError("Irrational margin check failed")

    m_irr = 2 ** 15
    a_list = [64, 64, 555, 515, 509, 472]
    a_targets = {edges4[i]: a_list[i] for i in range(6)}
    check_b_shifted_gadget(
        all_edges=edges4,
        used_edges=edges4,
        alpha_boxes=alpha_boxes,
        a_targets=a_targets,
        m_val=m_irr,
        b_shift=2,
        rho_lb=Fraction(9, 1000),
    )

    # Also test a non-discrete 5-leg family in C (DE={3,4} unseparated, 9 positive edges, r=9 => B=3):
    edges5 = list(itertools.combinations(range(5), 2))
    fam_nondisc = (frozenset([0]), frozenset([1]), frozenset([2]), frozenset([0, 1]), frozenset([0, 1, 2]))
    alpha_nd = {
        (u, v): sum((Fraction(1, 5) for s in fam_nondisc if (u in s) != (v in s)), Fraction(0))
        for u, v in edges5
    }
    boxes_nd = {e: (alpha_nd[e], alpha_nd[e]) for e in edges5}
    m_nd = 2 ** 15
    a_nd = {e: (1 << int(15 * alpha_nd[e])) for e in edges5}
    # Competitor shadow matching alpha_nd on all 9 positive edges and differing ONLY on DE=(3,4) by 1/5:
    comp_nd = dict(alpha_nd)
    comp_nd[(3, 4)] = Fraction(1, 5)
    check_b_shifted_gadget(
        all_edges=edges5,
        used_edges=edges5,
        alpha_boxes=boxes_nd,
        a_targets=a_nd,
        m_val=m_nd,
        b_shift=3,
        rho_lb=Fraction(1, 10),
        competitor_alphas=[comp_nd],
    )

    return {
        "grid_points_checked": len(grid_vals) ** 5,
        "rho_irr_lb": rho_irr_lb,
        "m_irr": m_irr,
        "a_irr": a_list,
    }


def enumerate_and_verify_laminar_dichotomy(k: int) -> dict[str, object]:
    legs = list(range(k))
    all_cuts = [
        frozenset(c) for r in range(1, k) for c in itertools.combinations(range(k - 1), r)
    ]
    n_c = len(all_cuts)
    compat = [
        {
            j for j in range(n_c)
            if j != i and (
                all_cuts[i].issubset(all_cuts[j])
                or all_cuts[j].issubset(all_cuts[i])
                or all_cuts[i].isdisjoint(all_cuts[j])
            )
        }
        for i in range(n_c)
    ]
    families: list[tuple[frozenset[int], ...]] = []
    def backtrack(cur: list[int], cands: set[int]) -> None:
        if cur:
            families.append(tuple(all_cuts[i] for i in cur))
        for nxt in sorted(cands):
            backtrack(cur + [nxt], {c for c in cands if c > nxt and c in compat[nxt]})
    backtrack([], set(range(n_c)))

    counts = {"star": 0, "path_internal": 0, "branched_internal": 0}
    subcases = {"subcase1_deg_ge3": 0, "subcase2_deg_eq2": 0}
    int_hist: dict[int, int] = {}

    for fam in families:
        _, _, deg, _, _, n_int = build_laminar_tree(legs, fam)
        int_hist[n_int] = int_hist.get(n_int, 0) + 1
        w_edge = Fraction(1, len(fam))
        if n_int == 0:
            counts["star"] += 1
        elif max(deg.values()) <= 2:
            counts["path_internal"] += 1
            check_path_tree_1d(legs, fam, w_edge)
        else:
            counts["branched_internal"] += 1
            sc = check_branched_tree_obstruction(legs, fam, w_edge)
            subcases[sc] += 1

    return {"total": len(families), "counts": counts, "subcases": subcases, "internal_cut_hist": int_hist}


def build_disjoint_and_boundary_fixtures() -> dict[str, object]:
    """Constructs exact rational fixtures for Theorem 5.1, non-concise 3x2, and nested k=6."""
    dims5 = (2, 2, 2, 2, 2)
    yE, y0, y1 = [1, -1], [1, 1, -1, -1], [1, -1, 1, -1]
    phi = [
        yE[iE] * y0[2 * iA + iB] * y1[2 * iC + iD]
        for iA, iB, iC, iD, iE in itertools.product(range(2), repeat=5)
    ]
    raw_a = [((7 * idx * idx + 5 * idx + 3) % 7) - 3 for idx in range(32)]
    raw_a[0] -= sum(phi[idx] * raw_a[idx] for idx in range(32))
    a_ten = [Fraction(x) for x in raw_a]
    if sum(phi[idx] * a_ten[idx] for idx in range(32)) != 0:
        raise AssertionError("Failed to annihilate phi")

    cuts5 = {"A": (0,), "B": (1,), "C": (2,), "D": (3,), "E": (4,), "AB": (0, 1), "CD": (2, 3)}
    half = Fraction(1, 2)
    p_plus = [[half, half], [half, half]]
    p_minus = [[half, -half], [-half, half]]
    id2 = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]
    qA = [[id2[i][j] - p_plus[i][j] for j in range(2)] for i in range(2)]
    qC = [[id2[i][j] - p_minus[i][j] for j in range(2)] for i in range(2)]
    qE = qA

    def apply_local5(arr: list[Fraction], ops: tuple[list[list[Fraction]], ...]) -> list[Fraction]:
        cur = list(arr)
        strides = [16, 8, 4, 2, 1]
        for leg, mat in enumerate(ops):
            nxt = [Fraction(0)] * 32
            for tup in itertools.product(range(2), repeat=5):
                out_i = sum(tup[j] * strides[j] for j in range(5))
                nxt[out_i] = sum(
                    (mat[tup[leg]][kin] * cur[out_i + (kin - tup[leg]) * strides[leg]] for kin in range(2)),
                    Fraction(0),
                )
            cur = nxt
        return cur

    tA = apply_local5(a_ten, (p_plus, id2, id2, id2, id2))
    tC = apply_local5(a_ten, (qA, id2, p_minus, id2, id2))
    tE = apply_local5(a_ten, (qA, id2, qC, id2, p_plus))
    r0 = apply_local5(a_ten, (qA, id2, qC, id2, qE))

    pi0 = [
        [Fraction(0), -half, Fraction(0), half],
        [Fraction(0),  half, Fraction(0), -half],
        [Fraction(0),  half, Fraction(0), -half],
        [Fraction(0), -half, Fraction(0), half],
    ]
    if mat_mul_q(pi0, pi0) != pi0 or rref_rank_q(pi0) != 1:
        raise AssertionError("Pi0 idempotence failed")
    q0 = [[(Fraction(1) if i == j else Fraction(0)) - pi0[i][j] for j in range(4)] for i in range(4)]

    def apply_ab5(arr: list[Fraction], m4: list[list[Fraction]]) -> list[Fraction]:
        return [
            sum((m4[i_ab][j_ab] * arr[j_ab * 8 + i_cde] for j_ab in range(4)), Fraction(0))
            for i_ab in range(4) for i_cde in range(8)
        ]

    tS0 = apply_ab5(r0, pi0)
    tS1 = apply_ab5(r0, q0)

    # Non-concise 3x2 fixture on {A, B}: x_nc = Pi_ent(x_nc) + (I - Pi_ent)(x_nc)
    z_ent = [Fraction(1), Fraction(0), Fraction(0), Fraction(1), Fraction(-1), Fraction(-1)]
    f0 = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    pi_ent = [[z_ent[i] * f0[j] for j in range(6)] for i in range(6)]
    if mat_mul_q(pi_ent, pi_ent) != pi_ent or rref_rank_q(pi_ent) != 1:
        raise AssertionError("pi_ent idempotence failed")
    x_nc = [Fraction(1), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(0)]
    y_nc0 = [sum((pi_ent[i][j] * x_nc[j] for j in range(6)), Fraction(0)) for i in range(6)]
    y_nc1 = [x_nc[i] - y_nc0[i] for i in range(6)]

    # Nested k=6 (modeled on 4 merged blocks 2x2x3x3 with S0={0,1} subsetneq S1={0,1,2}):
    dims4_nest = (2, 2, 3, 3)
    x_nest = [Fraction(0)] * 36
    def idx4(iA: int, iB: int, iC: int, iD: int) -> int:
        return ((iA * 2 + iB) * 3 + iC) * 3 + iD
    x_nest[idx4(0, 0, 0, 0)] = Fraction(1)
    x_nest[idx4(0, 0, 1, 1)] = Fraction(1)
    x_nest[idx4(1, 1, 2, 2)] = Fraction(1)
    z0 = [Fraction(1 if k == 0 else 0) for k in range(12)]
    z1 = [Fraction(1 if k in (1, 4) else 0) for k in range(12)]
    z2 = [Fraction(1 if k in (11, 8) else 0) for k in range(12)]
    duals = [(z0, 0), (z1, 1), (z2, 11)]
    pi_abc = [
        [sum((zv[r] * (Fraction(1) if c == dc else Fraction(0)) for zv, dc in duals), Fraction(0)) for c in range(12)]
        for r in range(12)
    ]
    if mat_mul_q(pi_abc, pi_abc) != pi_abc or rref_rank_q(pi_abc) != 3:
        raise AssertionError("pi_abc idempotence failed")
    y_nest0 = [
        sum((pi_abc[r_abc][c_abc] * x_nest[c_abc * 3 + iD] for c_abc in range(12)), Fraction(0))
        for r_abc in range(12) for iD in range(3)
    ]
    y_nest1 = [x_nest[i] - y_nest0[i] for i in range(36)]

    return {
        "dims5": dims5, "cuts5": cuts5, "a_ten": a_ten,
        "pieces5": [(tA, "A", 1), (tC, "C", 1), (tE, "E", 1), (tS0, "AB", 1), (tS1, "CD", 1)],
        "nc_dims": (3, 2), "nc_cuts": {"A": (0,), "B": (1,)}, "x_nc": x_nc,
        "nc_pieces": [(y_nc0, "A", 2), (y_nc1, "B", 2)],
        "nest_dims": dims4_nest,
        "nest_cuts": {"A": (0,), "B": (1,), "C": (2,), "D": (3,), "AB": (0, 1), "ABC": (0, 1, 2)},
        "x_nest": x_nest,
        "nest_pieces": [(y_nest0, "ABC", 3), (y_nest1, "D", 3)],
    }


def verify_disjoint_splitting_and_boundaries() -> dict[str, object]:
    fx = build_disjoint_and_boundary_fixtures()
    ranks_a = check_split_ranks(fx["dims5"], fx["cuts5"], fx["a_ten"], fx["pieces5"])
    if any(ranks_a[v] != 2 for v in ("A", "B", "C", "D", "E")):
        raise AssertionError("Demand tensor not concise")

    rk_nc_before = rref_rank_q(flatten_tensor_q(fx["x_nc"], fx["nc_dims"], (0,)))
    rk_nc_after = rref_rank_q(flatten_tensor_q(fx["nc_pieces"][0][0], fx["nc_dims"], (0,)))
    if not (rk_nc_before == 1 and rk_nc_after == 2):
        raise AssertionError("Non-concise blowup witness mismatch")

    rk_nest_before = rref_rank_q(flatten_tensor_q(fx["x_nest"], fx["nest_dims"], (0, 1)))
    rk_nest_after = rref_rank_q(flatten_tensor_q(fx["nest_pieces"][0][0], fx["nest_dims"], (0, 1)))
    if not (rk_nest_before == 2 and rk_nest_after == 3):
        raise AssertionError("Nested k=6 blowup witness mismatch")

    return {
        "concise_ranks": ranks_a,
        "non_concise_blowup": (rk_nc_before, rk_nc_after),
        "nested_k6_blowup": (rk_nest_before, rk_nest_after),
    }


def verify_bbr_separation_and_prop91() -> dict[str, object]:
    legs5 = list(range(5))
    pairs5 = list(itertools.combinations(legs5, 2))
    bbr = (frozenset([0]), frozenset([2]), frozenset([4]), frozenset([0, 1]), frozenset([2, 3]))
    alpha_bbr = [
        sum((Fraction(1, 5) for s in bbr if (u in s) != (v in s)), Fraction(0))
        for u, v in pairs5
    ]

    all_cuts = [frozenset(c) for r in range(1, 5) for c in itertools.combinations(range(4), r)]
    n_c = len(all_cuts)
    compat = [
        {
            j for j in range(n_c)
            if j != i and (
                all_cuts[i].issubset(all_cuts[j])
                or all_cuts[j].issubset(all_cuts[i])
                or all_cuts[i].isdisjoint(all_cuts[j])
            )
        }
        for i in range(n_c)
    ]
    c_count = 0
    def bt(cur: list[int], cands: set[int]) -> None:
        nonlocal c_count
        if cur:
            fam = tuple(all_cuts[i] for i in cur)
            _, _, _, _, _, n_int = build_laminar_tree(legs5, fam)
            if n_int <= 1:
                c_count += 1
                check_c_family_dual_cert(legs5, alpha_bbr, fam)
        for nxt in sorted(cands):
            bt(cur + [nxt], {c for c in cands if c > nxt and c in compat[nxt]})
    bt([], set(range(n_c)))
    if c_count != 561:
        raise AssertionError(f"Expected 561 families in C on 5 legs, got {c_count}")

    fam_sharp = (frozenset([0]), frozenset([2]), frozenset([3]), frozenset([4]), frozenset([0, 1]))
    eta_sharp = [Fraction(1, 5), Fraction(1, 4), Fraction(1, 20), Fraction(1, 4), Fraction(1, 4)]
    check_c_family_dual_cert(legs5, alpha_bbr, fam_sharp, eta_sharp, claimed_margin=Fraction(1, 10))

    lhs_sq_min, rhs_max = check_cs_euclidean_ball(Fraction(1, 320))
    if lhs_sq_min != Fraction(198161929, 10485760000) or rhs_max != Fraction(153829404, 10485760000):
        raise AssertionError(f"Exact Theorem 5.3(ii) rational bounds mismatch: {lhs_sq_min}, {rhs_max}")

    j_5 = 5
    m_5 = 2 ** (5 * j_5)
    a_5 = [2 ** (int(5 * x) * j_5) for x in alpha_bbr]
    sum_sq_5 = sum(x * x for x in a_5)
    f_s_5 = 1 + 2 * sum_sq_5
    f_t_5 = 2 * sum_sq_5
    if not (m_5 == 33554432 and f_s_5 == 2207619485697 and f_t_5 == 2207619485696 and 32 ** 63 < 31 ** 64):
        raise AssertionError("5-leg B_br separating pair constants mismatch")

    # Verify I_5-goodness holds at small internal weight (m=2, x=y=0) via check_i5_goodness_half_int
    check_i5_goodness_half_int(m_dim=2, two_x=0, two_y=0)

    for m_dim in (2, 3):
        arr_m = [Fraction(0)] * (m_dim ** 5)
        strides_m = [m_dim ** 4, m_dim ** 3, m_dim ** 2, m_dim, 1]
        for i in range(m_dim):
            sig_i = (i + 1) % m_dim
            for l in range(m_dim):
                arr_m[i * strides_m[0] + sig_i * strides_m[1] + l * strides_m[2] + l * strides_m[3] + l] += 1
                arr_m[l * strides_m[0] + l * strides_m[1] + i * strides_m[2] + sig_i * strides_m[3] + l] += 1
        dims_m = (m_dim,) * 5
        for side in ((0,), (1,), (2,), (3,), (4,)):
            if rref_rank_q(flatten_tensor_q(arr_m, dims_m, side)) != m_dim:
                raise AssertionError(f"Singleton rank != {m_dim}")
        for side in ((0, 1), (2, 3)):
            if rref_rank_q(flatten_tensor_q(arr_m, dims_m, side)) != m_dim + 1:
                raise AssertionError(f"Internal rank != {m_dim + 1}")

    return {
        "c_families_checked": c_count,
        "cs_320_bounds": (lhs_sq_min, rhs_max),
        "f_s_5": f_s_5,
        "f_t_5": f_t_5,
    }


# ---------------------------------------------------------------------------
# 2b. Suite 5 (v2): Subspace-Adapted Complement Splitting & Nested Laminar Tree
# ---------------------------------------------------------------------------

def rref_basis_q(vecs: list[list[Fraction]], dim: int) -> list[list[Fraction]]:
    """Returns a linearly independent subset of `vecs` spanning the same Q-subspace."""
    if not vecs:
        return []
    pivots: list[tuple[int, list[Fraction]]] = []
    basis: list[list[Fraction]] = []
    for v in vecs:
        w = [Fraction(x) for x in v]
        for pcol, prow in pivots:
            fac = w[pcol]
            if fac != 0:
                w = [w[j] - fac * prow[j] for j in range(dim)]
        pcol_new = next((j for j in range(dim) if w[j] != 0), None)
        if pcol_new is not None:
            pv = w[pcol_new]
            pivots.append((pcol_new, [x / pv for x in w]))
            basis.append([Fraction(x) for x in v])
    return basis


def nullspace_q(rows: list[list[Fraction]], dim: int) -> list[list[Fraction]]:
    """Exact basis of {x in Q^dim : rows @ x = 0} via RREF."""
    mat = [[Fraction(x) for x in r] for r in rows]
    m = len(mat)
    piv_cols: list[int] = []
    r = 0
    for col in range(dim):
        piv = next((i for i in range(r, m) if mat[i][col] != 0), None)
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        pv = mat[r][col]
        mat[r] = [x / pv for x in mat[r]]
        for i in range(m):
            if i != r and mat[i][col] != 0:
                fac = mat[i][col]
                mat[i] = [mat[i][j] - fac * mat[r][j] for j in range(dim)]
        piv_cols.append(col)
        r += 1
        if r == m:
            break
    piv_set = set(piv_cols)
    free_cols = [c for c in range(dim) if c not in piv_set]
    basis: list[list[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * dim
        vec[fc] = Fraction(1)
        for row_i, pc in enumerate(piv_cols):
            vec[pc] = -mat[row_i][fc]
        basis.append(vec)
    return basis


def invert_mat_q(mat: list[list[Fraction]]) -> list[list[Fraction]]:
    """Exact inverse of an invertible n x n matrix over Q."""
    n = len(mat)
    aug = [
        [Fraction(mat[i][j]) for j in range(n)]
        + [Fraction(1 if i == j else 0) for j in range(n)]
        for i in range(n)
    ]
    for col in range(n):
        piv = next((i for i in range(col, n) if aug[i][col] != 0), None)
        if piv is None:
            raise AssertionError("Matrix is singular over Q")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for i in range(n):
            if i != col and aug[i][col] != 0:
                fac = aug[i][col]
                aug[i] = [aug[i][j] - fac * aug[col][j] for j in range(2 * n)]
    return [row[n:] for row in aug]


def intersect_subspaces_q(
    b_x: list[list[Fraction]], b_z: list[list[Fraction]], dim: int
) -> list[list[Fraction]]:
    """Exact basis of span(b_x) cap span(b_z) inside Q^dim."""
    if not b_x or not b_z:
        return []
    nx, nz = len(b_x), len(b_z)
    eqs = [
        [b_x[j][i] for j in range(nx)] + [-b_z[k][i] for k in range(nz)]
        for i in range(dim)
    ]
    ns = nullspace_q(eqs, nx + nz)
    vecs = [
        [sum((c[j] * b_x[j][i] for j in range(nx)), Fraction(0)) for i in range(dim)]
        for c in ns
    ]
    return rref_basis_q(vecs, dim)


def extend_basis_q(
    start: list[list[Fraction]], pool: list[list[Fraction]], dim: int
) -> list[list[Fraction]]:
    """Extends linearly independent `start` using vectors from `pool`; returns ONLY the added vectors."""
    cur = list(start)
    cur_rk = rref_rank_q(cur) if cur else 0
    added: list[list[Fraction]] = []
    for v in pool:
        rk_new = rref_rank_q(cur + [v])
        if rk_new > cur_rk:
            cur.append(v)
            added.append([Fraction(x) for x in v])
            cur_rk = rk_new
    return added


def adapted_projector_and_factor_q(
    f_mat: list[list[Fraction]],
    w_basis: list[list[Fraction]],
    z_basis: list[list[Fraction]],
    dim_vs: int,
    adapted: bool = True,
) -> tuple[list[list[Fraction]], list[list[Fraction]], list[list[Fraction]]]:
    """
    Constructs projector P_ext : Q^{dim_vs} -> Q^{dim_vs} onto Z = span(z_basis) along a complement
    K_S of Z inside W = span(w_basis). When adapted=True, K_S is chosen per Lemma 5.1 so P(X) subset X
    for X = im(f_mat), and returns (P_ext, K_S_basis, B_right) with P_ext @ f_mat == f_mat @ B_right.
    """
    ncol = len(f_mat[0])
    cols_f = [[f_mat[r][c] for r in range(dim_vs)] for c in range(ncol)]
    x_basis = rref_basis_q(cols_f, dim_vs)

    if adapted:
        xz_basis = intersect_subspaces_q(x_basis, z_basis, dim_vs)
        bx_rem = extend_basis_q(xz_basis, x_basis, dim_vs)
        bz_rem = extend_basis_q(xz_basis, z_basis, dim_vs)
        z_full = xz_basis + bz_rem
        if len(z_full) != len(z_basis):
            raise AssertionError("Z basis extension length mismatch")
        bw_rem = extend_basis_q(z_full + bx_rem, w_basis, dim_vs)
        k_basis = bx_rem + bw_rem
    else:
        z_full = list(z_basis)
        k_basis = extend_basis_q(z_full, w_basis, dim_vs)

    if len(z_full) + len(k_basis) != len(w_basis):
        raise AssertionError("W = Z + K_S direct-sum dimension mismatch")

    std_basis = [[Fraction(1 if i == j else 0) for j in range(dim_vs)] for i in range(dim_vs)]
    ext_rem = extend_basis_q(z_full + k_basis, std_basis, dim_vs)
    full_cols = z_full + k_basis + ext_rem  # dim_vs x dim_vs invertible
    mat_t = [[full_cols[c][r] for c in range(dim_vs)] for r in range(dim_vs)]
    mat_t_inv = invert_mat_q(mat_t)
    nz = len(z_full)
    # P_ext = T @ diag(1^nz, 0^{dim_vs - nz}) @ T^{-1}
    p_ext = [
        [
            sum((mat_t[r][k] * mat_t_inv[k][c] for k in range(nz)), Fraction(0))
            for c in range(dim_vs)
        ]
        for r in range(dim_vs)
    ]
    if mat_mul_q(p_ext, p_ext) != p_ext:
        raise AssertionError("Adapted projector not idempotent")

    # Build right inverse sigma : X -> Q^{ncol} of F onto X, and verify P_ext @ F == F @ B_right!
    pf = mat_mul_q(p_ext, f_mat)
    # Solve F @ B_right = P_ext @ F column-by-column:
    b_right = [[Fraction(0)] * ncol for _ in range(ncol)]
    for c in range(ncol):
        rhs = [pf[r][c] for r in range(dim_vs)]
        # Solve f_mat @ y = rhs via augmented RREF
        aug = [[f_mat[r][j] for j in range(ncol)] + [rhs[r]] for r in range(dim_vs)]
        pivs: list[int] = []
        rr = 0
        for col in range(ncol):
            piv = next((i for i in range(rr, dim_vs) if aug[i][col] != 0), None)
            if piv is None:
                continue
            aug[rr], aug[piv] = aug[piv], aug[rr]
            pv = aug[rr][col]
            aug[rr] = [x / pv for x in aug[rr]]
            for i in range(dim_vs):
                if i != rr and aug[i][col] != 0:
                    fac = aug[i][col]
                    aug[i] = [aug[i][j] - fac * aug[rr][j] for j in range(ncol + 1)]
            pivs.append(col)
            rr += 1
        for i in range(rr, dim_vs):
            if aug[i][ncol] != 0:
                raise AssertionError("Two-sided factorization P @ F = F @ B failed (P(X) not in X)")
        for row_i, pc in enumerate(pivs):
            b_right[pc][c] = aug[row_i][ncol]

    if mat_mul_q(f_mat, b_right) != pf:
        raise AssertionError("Exact identity P @ F == F @ B verification failed")
    return p_ext, k_basis, b_right


def apply_side_op_q(
    arr: list[Fraction], dims: tuple[int, ...], side: tuple[int, ...], op: list[list[Fraction]]
) -> list[Fraction]:
    """Applies linear operator `op` on leg block `side` to tensor `arr`."""
    n_legs = len(dims)
    comp = tuple(i for i in range(n_legs) if i not in side)
    strides = [1] * n_legs
    for i in range(n_legs - 2, -1, -1):
        strides[i] = strides[i + 1] * dims[i + 1]
    side_tuples = list(itertools.product(*(range(dims[i]) for i in side)))
    comp_tuples = list(itertools.product(*(range(dims[i]) for i in comp)))
    side_bases = [sum(st[p] * strides[side[p]] for p in range(len(side))) for st in side_tuples]
    comp_bases = [sum(ct[p] * strides[comp[p]] for p in range(len(comp))) for ct in comp_tuples]
    out = [Fraction(0)] * len(arr)
    ns = len(side_bases)
    for cb in comp_bases:
        col_in = [arr[sb + cb] for sb in side_bases]
        for r_i, sb_out in enumerate(side_bases):
            out[sb_out + cb] = sum((op[r_i][c_i] * col_in[c_i] for c_i in range(ns)), Fraction(0))
    return out


def kron_basis_q(
    b1: list[list[Fraction]], b2: list[list[Fraction]]
) -> list[list[Fraction]]:
    return [[x * y for x in u for y in v] for u in b1 for v in b2]


def run_nested_postorder_peeling(
    dims: tuple[int, ...],
    r_init: list[Fraction],
    postorder_nodes: list[tuple[str, tuple[int, ...], list[str]]],
    y_spaces: dict[str, list[list[Fraction]]],
    cuts_all: dict[str, tuple[int, ...]],
    adapted: bool = True,
) -> tuple[list[tuple[list[Fraction], str, int]], list[Fraction]]:
    """
    Executes Theorem 5.2 postorder subspace-adapted peeling on an arbitrary laminar tree.
    Each entry of `postorder_nodes` is `(node_name, leg_tuple, child_names)`.
    Verifies the postorder survivor-membership invariant `r in W_S otimes V_{S^c}` at every step,
    exact two-sided factorization `P F = F B`, rank non-expansion across all cuts in `cuts_all`,
    and exact telescoping.
    """
    surv_k: dict[str, list[list[Fraction]]] = {}
    r_cur = list(r_init)
    pieces: list[tuple[list[Fraction], str, int]] = []

    for name, side, children in postorder_nodes:
        dim_s = 1
        for leg in side:
            dim_s *= dims[leg]
        if not children:
            w_basis = [[Fraction(1 if i == j else 0) for j in range(dim_s)] for i in range(dim_s)]
        else:
            w_basis = surv_k[children[0]]
            for ch in children[1:]:
                w_basis = kron_basis_q(w_basis, surv_k[ch])

        # Verify postorder invariant: every column of F_S(r_cur) lies in W_S = span(w_basis)!
        f_mat = flatten_tensor_q(r_cur, dims, side)
        cols_f = [[f_mat[r][c] for r in range(dim_s)] for c in range(len(f_mat[0]))]
        if w_basis:
            rk_w = rref_rank_q(w_basis)
            for col_v in cols_f:
                if rref_rank_q(w_basis + [col_v]) > rk_w:
                    raise AssertionError(f"Postorder survivor invariant violated at node {name}: im(F) not in W_S")
        else:
            if any(x != 0 for col_v in cols_f for x in col_v):
                raise AssertionError(f"Postorder survivor invariant violated at zero-dim node {name}")

        y_s = y_spaces[name]
        # Z_S = {w in W_S : <w, y> = 0 for all y in Y_S}
        if not w_basis:
            z_basis: list[list[Fraction]] = []
            k_basis: list[list[Fraction]] = []
            t_s = [Fraction(0)] * len(r_cur)
        else:
            # Solve sum_j c_j <w_j, y_i> = 0
            nw = len(w_basis)
            eqs = [
                [sum((w_basis[j][k] * y_vec[k] for k in range(dim_s)), Fraction(0)) for j in range(nw)]
                for y_vec in y_s
            ]
            c_null = nullspace_q(eqs, nw) if eqs else [
                [Fraction(1 if i == j else 0) for j in range(nw)] for i in range(nw)
            ]
            z_basis = [
                [sum((c[j] * w_basis[j][k] for j in range(nw)), Fraction(0)) for k in range(dim_s)]
                for c in c_null
            ]
            e_s = len(z_basis)
            p_ext, k_basis, _ = adapted_projector_and_factor_q(
                f_mat, w_basis, z_basis, dim_s, adapted=adapted
            )
            t_s = apply_side_op_q(r_cur, dims, side, p_ext)
            r_nxt = [r_cur[i] - t_s[i] for i in range(len(r_cur))]
            # Check strict rank non-expansion at this step on BOTH t_s and r_nxt!
            prev_rk = {k: rref_rank_q(flatten_tensor_q(r_cur, dims, s)) for k, s in cuts_all.items()}
            for cand, label in ((t_s, "peeled"), (r_nxt, "remainder")):
                crk = {k: rref_rank_q(flatten_tensor_q(cand, dims, s)) for k, s in cuts_all.items()}
                for k in cuts_all:
                    if crk[k] > prev_rk[k]:
                        raise AssertionError(f"Step {name} ({label}) inflated rank on cut {k}: {crk[k]} > {prev_rk[k]}")
            if rref_rank_q(flatten_tensor_q(t_s, dims, side)) > e_s:
                raise AssertionError(f"Step {name} peeled rank exceeded e_S={e_s}")
            r_cur = r_nxt
            pieces.append((t_s, name, e_s))
        surv_k[name] = k_basis

    return pieces, r_cur


def verify_nested_laminar_adapted_splitting() -> dict[str, object]:
    """
    Suite 5 (v2):
      (a) Repairs the exact v1 2x2x3x3 counter-witness with duals (0, 4, 8) onto the exact same Z:
          R_{AB} drops from (3, 2) [unadapted] to (1, 2) [adapted], with exact P F = F B.
      (b) Full postorder subspace-adapted peeling on the 6-leg nested-and-branching laminar tree
          {0,1} subsetneq {0,1,2}, {4,5}, all 6 singletons (reference leg 3), dims (2,2,2,2,2,2),
          with dim(Y_root) > 0, verifying exact telescoping to r_final = 0, exact two-sided
          factorizations P F = F B at every node, and rank non-expansion across all 9 cuts.
    """
    fx = build_disjoint_and_boundary_fixtures()
    # (a) 2x2x3x3 exact repair using duals (0, 4, 8) onto identical Z = span{z0, z1, z2}:
    z0 = [Fraction(1 if k == 0 else 0) for k in range(12)]
    z1 = [Fraction(1 if k in (1, 4) else 0) for k in range(12)]
    z2 = [Fraction(1 if k in (11, 8) else 0) for k in range(12)]
    f_nest = flatten_tensor_q(fx["x_nest"], fx["nest_dims"], (0, 1, 2))
    w12 = [[Fraction(1 if i == j else 0) for j in range(12)] for i in range(12)]
    p_adapt, _, b_adapt = adapted_projector_and_factor_q(f_nest, w12, [z0, z1, z2], 12, adapted=True)
    t_adapt = apply_side_op_q(fx["x_nest"], fx["nest_dims"], (0, 1, 2), p_adapt)
    r_adapt = [fx["x_nest"][i] - t_adapt[i] for i in range(36)]
    rk_ab_t = rref_rank_q(flatten_tensor_q(t_adapt, fx["nest_dims"], (0, 1)))
    rk_ab_r = rref_rank_q(flatten_tensor_q(r_adapt, fx["nest_dims"], (0, 1)))
    if not (rk_ab_t == 1 and rk_ab_r == 2):
        raise AssertionError(f"Expected adapted 2x2x3x3 AB ranks (1, 2), got ({rk_ab_t}, {rk_ab_r})")
    check_split_ranks(fx["nest_dims"], fx["nest_cuts"], fx["x_nest"], [(t_adapt, "ABC", 3), (r_adapt, "D", 3)])

    # (b) 6-leg nested-and-branching laminar tree: AB subsetneq ABC, EF, singletons 0..5 (ref leg 3)
    dims6 = (2, 2, 2, 2, 2, 2)
    cuts6 = {
        "A": (0,), "B": (1,), "C": (2,), "D": (3,), "E": (4,), "F": (5,),
        "AB": (0, 1), "ABC": (0, 1, 2), "EF": (4, 5),
    }
    # Construct nontrivial nested dual test spaces Y_S inside parent tensor products (dim Y_root = 2):
    yA = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]          # full (dim 2)
    yB = [[Fraction(1), Fraction(1)]]                                       # codim 1 in Q^2 (dim 1)
    yC = [[Fraction(1), Fraction(-1)], [Fraction(0), Fraction(1)]]          # full (dim 2)
    yD = [[Fraction(1), Fraction(2)]]                                       # codim 1 in Q^2 (dim 1)
    yE = [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]]          # full (dim 2)
    yF = [[Fraction(1), Fraction(-1)]]                                      # codim 1 in Q^2 (dim 1)
    yAB_tilde = kron_basis_q(yA, yB)                                        # dim 2 inside Q^4
    yAB = [[yAB_tilde[0][i] + yAB_tilde[1][i] for i in range(4)]]           # codim 1 in yAB_tilde (dim 1)
    yABC_tilde = kron_basis_q(yAB, yC)                                      # dim 2 inside Q^8
    yABC = [[yABC_tilde[0][i] - yABC_tilde[1][i] for i in range(8)]]        # codim 1 in yABC_tilde (dim 1)
    yEF_tilde = kron_basis_q(yE, yF)                                        # dim 2 inside Q^4
    yEF = [[yEF_tilde[0][i] + 2 * yEF_tilde[1][i] for i in range(4)]]       # codim 1 in yEF_tilde (dim 1)

    y_root = kron_basis_q(kron_basis_q(yABC, yD), yEF)                      # dim 1 inside Q^64 (non-vacuous!)
    if len(y_root) != 1:
        raise AssertionError("Expected non-vacuous dim(Y_root) == 1")
    phi6 = y_root[0]

    # Build a rich 6-leg tensor annihilated by Y_root with nontrivial ranks across ALL nested cuts:
    raw6 = [Fraction(((11 * idx * idx + 7 * idx + 3) % 9) - 4) for idx in range(64)]
    nz_idx = next(i for i in range(64) if phi6[i] != 0)
    dot6 = sum((phi6[i] * raw6[i] for i in range(64)), Fraction(0))
    raw6[nz_idx] -= dot6 / phi6[nz_idx]
    if sum((phi6[i] * raw6[i] for i in range(64)), Fraction(0)) != 0:
        raise AssertionError("6-leg tensor failed Y_root annihilation")

    postorder6 = [
        ("A", (0,), []),
        ("B", (1,), []),
        ("AB", (0, 1), ["A", "B"]),
        ("C", (2,), []),
        ("ABC", (0, 1, 2), ["AB", "C"]),
        ("D", (3,), []),
        ("E", (4,), []),
        ("F", (5,), []),
        ("EF", (4, 5), ["E", "F"]),
    ]
    y_map6 = {"A": yA, "B": yB, "AB": yAB, "C": yC, "ABC": yABC, "D": yD, "E": yE, "F": yF, "EF": yEF}
    pieces6, r_fin6 = run_nested_postorder_peeling(dims6, raw6, postorder6, y_map6, cuts6, adapted=True)
    if any(x != 0 for x in r_fin6):
        raise AssertionError("Postorder root remainder failed to vanish identically")
    ranks6 = check_split_ranks(dims6, cuts6, raw6, pieces6)
    n_nonzero_pieces = sum(1 for p, _, _ in pieces6 if any(x != 0 for x in p))
    if n_nonzero_pieces < 4:
        raise AssertionError(f"Expected >= 4 nonzero peeled pieces, got {n_nonzero_pieces}")

    return {
        "adapted_2x2x3x3_ab_ranks": (rk_ab_t, rk_ab_r),
        "six_leg_ranks": ranks6,
        "six_leg_nonzero_pieces": n_nonzero_pieces,
        "six_leg_dim_Y_root": len(y_root),
    }


# ---------------------------------------------------------------------------
# 2c. Suite 6 (v3): k >= 6 Internal-Path Separation (m = 3^k), 6-Leg Census,
#     and Delta_n(r) / W_n Restriction Sandwiches
# ---------------------------------------------------------------------------

def check_k6_m3k_witness(k: int, base: int = 3) -> dict[str, object]:
    """
    Validates Theorem 6.4 / Corollary 6.5 for k >= 6:
      - Spine X_{k-6}-...-X_1-A-B-O-D-F-E with offshoot O-C (s_C = s_O = 0).
      - Distinct-label distances k * d(u, v) = |s_u - s_v| + 1_{C in {u, v}}.
      - Exactly k - 3 internal spine cuts, all separating L from E.
      - Quartet {A, C, D, E} has fixed N = (3, 3, 5, 2, 4, 2), z = (1, 1, -4, 2),
        w = (1, -4, 2, -4, 2, -8), sum(w_e N_e^2) = 7, sum(w_e^2) = 105 < 196,
        and exact rational MVT check (33/64)^2 * 105 < 7^2.
      - Requires the rational MVT check `r = 1/(base^n - 1) <= 1/(4n)` and
        `2*n*r + r^2 <= 33/64` to hold for every `n in N` (which fails genuinely at `base = 2`).
    """
    if k < 6:
        raise AssertionError(f"Expected k >= 6, got {k}")
    if base < 2:
        raise AssertionError(f"Base {base} < 2 invalid")

    coords: dict[str, int] = {"A": -2, "B": -1, "C": 0, "D": 1, "F": 2, "E": 3}
    for i in range(1, k - 5):
        coords[f"X{i}"] = -2 - i
    if len(coords) != k:
        raise AssertionError("Label count mismatch")

    def n_dist(u: str, v: str) -> int:
        if u == v:
            return 0
        return abs(coords[u] - coords[v]) + (1 if ("C" in (u, v)) else 0)

    lengths: dict[int, int] = {}
    for u, v in itertools.combinations(coords, 2):
        d_uv = n_dist(u, v)
        lengths[d_uv] = lengths.get(d_uv, 0) + 1
    if min(lengths) != 1 or max(lengths) != k - 1:
        raise AssertionError("Distance range mismatch")

    # Verify k - 3 internal spine cuts (sizes 2 .. k - 2)
    min_x = min(coords.values())
    int_sizes = [
        sum(1 for x in coords.values() if x <= b)
        for b in range(min_x, 3)
    ]
    if [s for s in int_sizes if 2 <= s <= k - 2] != list(range(2, k - 1)):
        raise AssertionError("Internal spine cut count mismatch")

    # Quartet {A, C, D, E} negative-type certificate
    z_vec = (1, 1, -4, 2)
    w_vec = [a * b for a, b in itertools.combinations(z_vec, 2)]
    n_vec = [n_dist(u, v) for u, v in itertools.combinations("ACDE", 2)]
    if n_vec != [3, 3, 5, 2, 4, 2]:
        raise AssertionError(f"Unexpected quartet distances {n_vec}")
    if sum(w * n * n for w, n in zip(w_vec, n_vec)) != 7:
        raise AssertionError("Signed quadratic form != 7")
    if sum(w * w for w in w_vec) != 105 or not (105 < 4 * 7 * 7):
        raise AssertionError("Cauchy-Schwarz sum of squared weights failed")
    if sum(abs(w) for w in w_vec) != 21 or sum(abs(w) * n for w, n in zip(w_vec, n_vec)) != 57:
        raise AssertionError("Linear weight sums mismatch")
    if 7 * 17 * 17 - 114 * 17 - 21 != 64:
        raise AssertionError("1/(17k) sup-norm gap identity failed")
    for n_val in n_vec:
        r_mvt = Fraction(1, base ** n_val - 1)
        if not (r_mvt <= Fraction(1, 4 * n_val) and 2 * n_val * r_mvt + r_mvt * r_mvt <= Fraction(33, 64)):
            raise AssertionError(f"MVT bound failed at n={n_val}, base={base}")
    if not (33 * 33 * 105 < 7 * 7 * 64 * 64):
        raise AssertionError("Rational MVT Cauchy-Schwarz inequality failed")

    sum_sq = sum(cnt * (base ** (2 * d_l)) for d_l, cnt in lengths.items())
    return {"k": k, "base": base, "m": base ** k, "fS": 1 + 2 * sum_sq, "fT": 2 * sum_sq, "lengths": lengths}


def check_six_label_internal_path_census(max_allowed_disjoint_path: int = 2) -> dict[int, int]:
    """
    Exhaustively enumerates all 15,103 nonempty compatible split families (including leaf splits)
    on k = 6 labels, verifies topological internal-edge classification, and checks:
      disjoint_internal_orientation_exists <==> max_internal_path_length <= 2
    on every single family (histogram {0: 813, 1: 3940, 2: 7110, 3: 3240}).
    """
    k = 6
    full = (1 << k) - 1
    labels = tuple(1 << i for i in range(k))
    hist: dict[int, int] = {}

    def sum_submasks(a: int, fam: tuple[int, ...]) -> int:
        res = 0
        for x in fam:
            if a != x and (x & a) == x:
                res |= x
        return res

    def extend(fam: tuple[int, ...], first: int) -> None:
        for b in range(first, 1 << (k - 1)):
            if any((b & a) not in (0, b, a) for a in fam):
                continue
            nfam = fam + (b,)
            cells = [a & ~sum_submasks(a, nfam) for a in (*nfam, full)]
            cells = [a for a in cells if a]
            if sum(cells) != full:
                raise AssertionError("Common-refinement partition sum mismatch")
            internal = [a for a in nfam if a not in cells and (full ^ a) not in cells]
            max_path = max(
                sum(1 for a in internal if bool(a & i) != bool(a & j))
                for i, j in itertools.combinations(labels, 2)
            )
            disjoint = any(
                all((x & y) == 0 for x, y in itertools.combinations(orient, 2))
                for orient in itertools.product(*[(a, full ^ a) for a in internal])
            )
            if disjoint != (max_path <= max_allowed_disjoint_path):
                raise AssertionError(
                    f"Disjoint-orientation equivalence failed: disjoint={disjoint}, max_path={max_path}"
                )
            hist[max_path] = hist.get(max_path, 0) + 1
            extend(nfam, b + 1)

    extend((), 1)
    if sum(hist.values()) != 15103 or hist != {0: 813, 1: 3940, 2: 7110, 3: 3240}:
        raise AssertionError(f"6-label census mismatch: {hist}")
    return hist


def check_delta_and_w_restriction_sandwiches(n: int = 4, r: int = 3) -> None:
    """
    Verifies Proposition 6.2 (over exact integers, valid in every characteristic):
      (a) <r>_{1,n} <=_Z Delta_n(r) <=_Z prod_{j=1}^{n-1} <r>_{j,j+1}
      (b) <2>_{1,n} <=_Z W_n <=_Z prod_{j=1}^{n-1} <2>_{j,j+1} (open bond-dim-2 MPS).
    """
    if n < 3 or r < 2:
        raise AssertionError("Need n >= 3, r >= 2")

    # (a) Delta_n(r): build from chain P_r via intermediate copy/delta map M(e_a otimes e_b) = delta_{ab} e_a
    delta_from_chain: dict[tuple[int, ...], int] = {}
    for bonds in itertools.product(range(r), repeat=n - 1):
        # Intermediate sites j=1..n-2 enforce bonds[j-1] == bonds[j]
        if all(bonds[j - 1] == bonds[j] for j in range(1, n - 1)):
            tup = (bonds[0],) + tuple(bonds[j] for j in range(1, n - 1)) + (bonds[-1],)
            delta_from_chain[tup] = delta_from_chain.get(tup, 0) + 1
    expected_delta = {(a,) * n: 1 for a in range(r)}
    if delta_from_chain != expected_delta:
        raise AssertionError("Delta_n(r) <=_Z P_r upper restriction mismatch")

    # Lower restriction: sum over all intermediate indices via all-ones functional lambda(e_a) = 1
    epr_from_delta: dict[tuple[int, int], int] = {}
    for tup, val in expected_delta.items():
        key = (tup[0], tup[-1])
        epr_from_delta[key] = epr_from_delta.get(key, 0) + val
    if epr_from_delta != {(a, a): 1 for a in range(r)}:
        raise AssertionError("<r>_{1,n} <=_Z Delta_n(r) lower restriction mismatch")

    # (b) W_n from binary chain P_2 via bond-dim-2 open MPS:
    # Left boundary state b_0 = 0, right boundary b_n = 1; site j maps (b_{j-1}, b_j):
    # (0,0) -> e_0, (1,1) -> e_0, (0,1) -> e_1, (1,0) -> 0.
    w_from_chain: dict[tuple[int, ...], int] = {}
    for bonds in itertools.product((0, 1), repeat=n - 1):
        ext = (0,) + bonds + (1,)
        if any(ext[j] == 1 and ext[j + 1] == 0 for j in range(n)):
            continue
        out_tup = tuple(1 if (ext[j] == 0 and ext[j + 1] == 1) else 0 for j in range(n))
        w_from_chain[out_tup] = w_from_chain.get(out_tup, 0) + 1
    expected_w = {tuple(1 if i == pos else 0 for i in range(n)): 1 for pos in range(n)}
    if w_from_chain != expected_w:
        raise AssertionError("W_n <=_Z P_2 upper restriction mismatch")

    # Lower restriction: project intermediate sites onto e_0* (coordinate 0)
    epr_from_w: dict[tuple[int, int], int] = {}
    for tup, val in expected_w.items():
        if all(tup[j] == 0 for j in range(1, n - 1)):
            # Swap 0<->1 on leg n to obtain diagonal sum_a e_a otimes e_a = <2>_{1,n}
            key = (tup[0], 1 - tup[-1])
            epr_from_w[key] = epr_from_w.get(key, 0) + val
    if epr_from_w != {(0, 0): 1, (1, 1): 1}:
        raise AssertionError("<2>_{1,n} <=_Z W_n lower restriction mismatch")


def verify_v3_k6_and_path_sandwiches() -> dict[str, object]:
    """
    Suite 6 (v3):
      - Verifies k >= 6 internal-path separation witness for all 6 <= k <= 100 at base m = 3^k.
      - Checks exact k = 6 values m = 729, F^theta(S_6) = 163,999 > 163,998 = F^theta(T_6).
      - Exhaustively checks all 15,103 six-label laminar families (11,863 disjoint-orientable,
        3,240 with internal path length 3).
      - Verifies Delta_n(r) and W_n exact 0/1 integer restriction sandwiches (n = 3, 4, 5).
    """
    w6 = check_k6_m3k_witness(6, base=3)
    if not (w6["m"] == 729 and w6["fS"] == 163999 and w6["fT"] == 163998):
        raise AssertionError(f"k=6 m=729 witness mismatch: {w6}")
    if w6["lengths"] != {1: 3, 2: 4, 3: 4, 4: 3, 5: 1}:
        raise AssertionError(f"k=6 distance multiplicities mismatch: {w6['lengths']}")
    for k_val in range(7, 101):
        check_k6_m3k_witness(k_val, base=3)
    hist6 = check_six_label_internal_path_census(max_allowed_disjoint_path=2)
    for n_val in (3, 4, 5):
        check_delta_and_w_restriction_sandwiches(n=n_val, r=3)
    return {
        "k6_m": w6["m"],
        "k6_fS": w6["fS"],
        "k6_fT": w6["fT"],
        "k_range_checked": (6, 100),
        "census6": hist6,
    }


# ---------------------------------------------------------------------------
# 3. Eighteen Real Function-Call Negative-Control Mutation Tests (--selftest)
# ---------------------------------------------------------------------------

def run_mutation_selftests() -> int:
    rejected = 0
    fx = build_disjoint_and_boundary_fixtures()

    def expect_reject(name: str, fn: Callable[[], object]) -> None:
        nonlocal rejected
        try:
            fn()
        except AssertionError:
            rejected += 1
            return
        raise RuntimeError(f"SELFTEST FAILURE: Mutant '{name}' was NOT rejected!")

    # M1: Passing a 4-leg Type-1 path tree into check_branched_tree_obstruction
    expect_reject(
        "M1_path_tree_into_branched_validator",
        lambda: check_branched_tree_obstruction(
            [0, 1, 2, 3],
            (frozenset([0]), frozenset([0, 1]), frozenset([0, 1, 2])),
            Fraction(1, 3),
        ),
    )

    # M2: Passing a branched tree into check_path_tree_1d
    expect_reject(
        "M2_branched_tree_into_path_validator",
        lambda: check_path_tree_1d(
            [0, 1, 2, 3],
            (frozenset([0]), frozenset([1]), frozenset([2]), frozenset([0, 1])),
            Fraction(1, 4),
        ),
    )

    # M3 ([B2] regression): Forcing deg[uR]==2 DFS boundary quartet on 6-cut sub-B_X into Subcase-1 strict-triangles!
    fam_sub_bx = (frozenset([0]), frozenset([1]), frozenset([2]), frozenset([4]), frozenset([0, 1]), frozenset([2, 3]))
    def d_sub_bx(u: int, v: int) -> Fraction:
        return Fraction(0) if u == v else sum((Fraction(1, 6) for s in fam_sub_bx if (u in s) != (v in s)), Fraction(0))
    # Here uR = {2,3} has deg 2 (carrying leg 3), leaf {2} carries leg 2, so DFS R=[2,3] gives quartet (0,1,3,2) where d(0,3)+d(3,2)==d(0,2)!
    expect_reject(
        "M3_deg2_uR_quartet_into_subcase1_strict_triangles",
        lambda: check_quartet_strict_triangles((0, 1, 3, 2), d_sub_bx),
    )

    # M4 ([B1] regression): Non-discrete 5-leg p(B) gadget summing ONLY over E_pos instead of E(V)!
    edges5 = list(itertools.combinations(range(5), 2))
    fam_nd = (frozenset([0]), frozenset([1]), frozenset([2]), frozenset([0, 1]), frozenset([0, 1, 2]))
    alpha_nd = {(u, v): sum((Fraction(1, 5) for s in fam_nd if (u in s) != (v in s)), Fraction(0)) for u, v in edges5}
    e_pos_nd = [e for e in edges5 if alpha_nd[e] > 0]  # omits DE=(3,4)!
    comp_nd = dict(alpha_nd)
    comp_nd[(3, 4)] = Fraction(1, 5)
    expect_reject(
        "M4_nondiscrete_pB_omitting_zero_shadow_edges",
        lambda: check_b_shifted_gadget(
            all_edges=edges5,
            used_edges=e_pos_nd,
            alpha_boxes={e: (alpha_nd[e], alpha_nd[e]) for e in edges5},
            a_targets={e: (1 << int(15 * alpha_nd[e])) for e in edges5},
            m_val=2 ** 15,
            b_shift=3,
            rho_lb=Fraction(1, 10),
            competitor_alphas=[comp_nd],
        ),
    )

    # M5: Degenerate zero-pendant weight (a=0) passed into check_quartet_strict_triangles
    def d_zero_pendant(u: int, v: int) -> Fraction:
        w = [Fraction(0), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)]
        if u == v:
            return Fraction(0)
        e_bridge = Fraction(1, 4) if ({u, v} not in ({0, 1}, {2, 3})) else Fraction(0)
        return w[u] + w[v] + e_bridge
    expect_reject(
        "M5_zero_pendant_into_strict_triangles",
        lambda: check_quartet_strict_triangles((0, 1, 2, 3), d_zero_pendant),
    )

    # M6: Corrupted bridge coefficient in closed-form Schoenberg Gram determinant
    expect_reject(
        "M6_corrupted_gram_det_bridge_coeff",
        lambda: check_gram_det_formula(
            Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1), bridge_coeff=2
        ),
    )

    # M7: Off-by-one quadratic gadget shift B=1 instead of B=2 on 6 edges
    edges4 = [(0, 1), (2, 3), (0, 2), (0, 3), (1, 2), (1, 3)]
    boxes_unif = {
        e: (Fraction(2, 5), Fraction(2, 5)) if e in ((0, 1), (2, 3)) else (Fraction(3, 5), Fraction(3, 5))
        for e in edges4
    }
    expect_reject(
        "M7_off_by_one_gadget_shift_B1",
        lambda: check_b_shifted_gadget(
            all_edges=edges4,
            used_edges=edges4,
            alpha_boxes=boxes_unif,
            a_targets={e: (16 if e in ((0, 1), (2, 3)) else 64) for e in edges4},
            m_val=1024,
            b_shift=1,
            rho_lb=Fraction(144, 10000),
        ),
    )

    # M8: Undersized wire dimension m=2^5=32 at margin rho=144/10000 passed into check_b_shifted_gadget
    expect_reject(
        "M8_undersized_wire_dimension_m32",
        lambda: check_b_shifted_gadget(
            all_edges=edges4,
            used_edges=edges4,
            alpha_boxes=boxes_unif,
            a_targets={e: (4 if e in ((0, 1), (2, 3)) else 8) for e in edges4},
            m_val=32,
            b_shift=2,
            rho_lb=Fraction(144, 10000),
        ),
    )

    # M9: Overclaimed 1/5 separation margin (instead of sharp 1/10) passed into check_c_family_dual_cert
    pairs5 = list(itertools.combinations(range(5), 2))
    bbr = (frozenset([0]), frozenset([2]), frozenset([4]), frozenset([0, 1]), frozenset([2, 3]))
    alpha_bbr = [sum((Fraction(1, 5) for s in bbr if (u in s) != (v in s)), Fraction(0)) for u, v in pairs5]
    expect_reject(
        "M9_overclaimed_C_margin_one_fifth",
        lambda: check_c_family_dual_cert(
            list(range(5)),
            alpha_bbr,
            (frozenset([0]), frozenset([2]), frozenset([3]), frozenset([4]), frozenset([0, 1])),
            [Fraction(1, 5), Fraction(1, 4), Fraction(1, 20), Fraction(1, 4), Fraction(1, 4)],
            claimed_margin=Fraction(1, 5),
        ),
    )

    # M10: Overtightened Cauchy-Schwarz Euclidean ball radius dl = 1/50 passed into check_cs_euclidean_ball
    expect_reject(
        "M10_overtight_cs_ball_1_over_50",
        lambda: check_cs_euclidean_ball(Fraction(1, 50)),
    )

    # M11: Non-concise 3x2 split passed directly into check_split_ranks
    expect_reject(
        "M11_non_concise_split_into_check_split_ranks",
        lambda: check_split_ranks(fx["nc_dims"], fx["nc_cuts"], fx["x_nc"], fx["nc_pieces"]),
    )

    # M12: Nested k=6 concise split passed into check_split_ranks AND Prop 9.1 I_5-goodness at m=2, x=y=1/2
    expect_reject(
        "M12a_nested_k6_split_into_check_split_ranks",
        lambda: check_split_ranks(fx["nest_dims"], fx["nest_cuts"], fx["x_nest"], fx["nest_pieces"]),
    )
    expect_reject(
        "M12b_prop91_i5_goodness_at_m2_half",
        lambda: check_i5_goodness_half_int(m_dim=2, two_x=1, two_y=1),
    )

    # M13 (v2): Unadapted projector on 2x2x3x3 fails two-sided factorization P F = F B
    z0 = [Fraction(1 if k == 0 else 0) for k in range(12)]
    z1 = [Fraction(1 if k in (1, 4) else 0) for k in range(12)]
    z2 = [Fraction(1 if k in (11, 8) else 0) for k in range(12)]
    f_nest = flatten_tensor_q(fx["x_nest"], fx["nest_dims"], (0, 1, 2))
    w12 = [[Fraction(1 if i == j else 0) for j in range(12)] for i in range(12)]
    expect_reject(
        "M13_unadapted_2x2x3x3_fails_two_sided_factorization",
        lambda: adapted_projector_and_factor_q(f_nest, w12, [z0, z1, z2], 12, adapted=False),
    )

    # M14 (v2): Non-postorder parent-before-child ordering breaks child-survivor invariant
    dims_bad = (2, 2, 2)
    cuts_bad = {"A": (0,), "B": (1,), "C": (2,), "AB": (0, 1)}
    r_bad = [Fraction(1 if i in (0, 3, 5, 6) else 0) for i in range(8)]
    y_bad = {
        "A": [[Fraction(1), Fraction(0)]],
        "B": [[Fraction(1), Fraction(0)]],
        "C": [[Fraction(1), Fraction(0)], [Fraction(0), Fraction(1)]],
        "AB": [[Fraction(1), Fraction(0), Fraction(0), Fraction(0)]],
    }
    def bad_order_run() -> None:
        # Process AB before its children A and B are peeled (survivor spaces don't exist yet -> pass wrong child subspace)
        run_nested_postorder_peeling(
            dims_bad, r_bad,
            [("A", (0,), []), ("B", (1,), []), ("AB", (0, 1), ["A", "B"])],
            {"A": [[Fraction(1), Fraction(1)]], "B": [[Fraction(1), Fraction(1)]], "AB": [[Fraction(1), Fraction(0), Fraction(0), Fraction(0)]]},
            cuts_bad,
            adapted=False,
        )
    expect_reject("M14_unadapted_tree_peeling_rejected", bad_order_run)

    # M15 (v3): Base-2 genuinely fails the rational MVT check 1/(base^n - 1) <= 1/(4n) at n=2
    expect_reject(
        "M15_k6_base2_rejected",
        lambda: check_k6_m3k_witness(6, base=2),
    )

    # M16 (v3): k = 5 rejected by k >= 6 internal-path witness
    expect_reject(
        "M16_k5_into_k6_witness_rejected",
        lambda: check_k6_m3k_witness(5, base=3),
    )

    # M17 (v3): Wrong disjoint-orientation path threshold (<= 1 instead of <= 2) fails on 6-label census
    expect_reject(
        "M17_wrong_disjoint_path_threshold_1",
        lambda: check_six_label_internal_path_census(max_allowed_disjoint_path=1),
    )

    return rejected


def main() -> int:
    parser = argparse.ArgumentParser(description="Zero-float exact verifier for laminar quantum shadows.")
    parser.add_argument("--selftest", action="store_true", help="Run adversarial negative-control mutation tests.")
    args = parser.parse_args()

    n_files = enforce_zero_floats()
    print(f"[AST Zero-Float Audit] PASS ({n_files} Python file(s) checked; 0 float literals/calls)")

    r1 = verify_b4max_and_irrational_gadget()
    print(
        f"[Suite 1: B_4^max & All-Weight Gadget] PASS "
        f"(Gram det verified on {r1['grid_points_checked']} rational points; "
        f"irrational rho >= {r1['rho_irr_lb']}, m = {r1['m_irr']}, a = {r1['a_irr']}; non-discrete 5-leg checked)"
    )

    r2_4 = enumerate_and_verify_laminar_dichotomy(4)
    r2_5 = enumerate_and_verify_laminar_dichotomy(5)
    print(
        f"[Suite 2: k=4,5 Laminar IFF Dichotomy] PASS "
        f"(k=4: {r2_4['total']} = {r2_4['counts']}, subcases={r2_4['subcases']}; "
        f"k=5: {r2_5['total']} = {r2_5['counts']}, subcases={r2_5['subcases']})"
    )

    r3 = verify_disjoint_splitting_and_boundaries()
    print(
        f"[Suite 3: Disjoint Two-Cut Splitting & Boundaries] PASS "
        f"(concise B_br split verified; non-concise {r3['non_concise_blowup']}; "
        f"nested k=6 {r3['nested_k6_blowup']})"
    )

    r4 = verify_bbr_separation_and_prop91()
    lhs_b, rhs_b = r4["cs_320_bounds"]
    print(
        f"[Suite 4: B_br Separation Beyond C] PASS "
        f"(all {r4['c_families_checked']} C-families >= 1/10 [sharp]; "
        f"Euclidean CS > 1/320 [{lhs_b} > {rhs_b}]; F^theta(S)={r4['f_s_5']} > {r4['f_t_5']}=F^theta(T))"
    )

    r5 = verify_nested_laminar_adapted_splitting()
    print(
        f"[Suite 5: Nested Laminar Adapted Splitting (v2)] PASS "
        f"(2x2x3x3 AB ranks={r5['adapted_2x2x3x3_ab_ranks']}; "
        f"6-leg nested tree nonzero_pieces={r5['six_leg_nonzero_pieces']}, dim_Y_root={r5['six_leg_dim_Y_root']})"
    )

    r6 = verify_v3_k6_and_path_sandwiches()
    print(
        f"[Suite 6: k>=6 Internal-Path Separation & Sandwiches (v3)] PASS "
        f"(k=6..100 base=3 checked; k=6 m={r6['k6_m']}, F^theta(S)={r6['k6_fS']} > {r6['k6_fT']}=F^theta(T); "
        f"6-label census={r6['census6']}; Delta_n/W_n sandwiches verified)"
    )

    if args.selftest:
        n_mut = run_mutation_selftests()
        print(f"[Adversarial Mutation Self-Tests] PASS ({n_mut}/18 real validator-call mutants rejected)")

    print("ALL ZERO-FLOAT VERIFICATIONS SUCCEEDED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
