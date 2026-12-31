#!/usr/bin/env python3
"""
Pure-Stdlib Zero-Float Verifier and 12-Mutant Self-Test Suite for:
  "Wire-Shadow Dichotomies, All-Weight Modular Separation, and Disjoint Two-Cut
   Covering for Laminar Quantum Functionals"
  Author: Justin Bronder (Corabo Inc., bronder@corabo.com)
  Date:   December 31, 2026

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
# 3. Twelve Real Function-Call Negative-Control Mutation Tests (--selftest)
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

    if args.selftest:
        n_mut = run_mutation_selftests()
        print(f"[Adversarial Mutation Self-Tests] PASS ({n_mut}/13 real validator-call mutants rejected)")

    print("ALL ZERO-FLOAT VERIFICATIONS SUCCEEDED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
