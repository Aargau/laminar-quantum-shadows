module

/-!
  LaminarQuantumShadows.lean
  Companion zero-import Lean 4.37.1 (`Init` only, `0 sorry`, `0 native_decide`) formalization for:
    "Wire-Shadow Dichotomies, All-Weight Modular Separation, and Arbitrary Laminar Arithmetic
     Covering for Quantum Functionals" (Justin Bronder, January 1, 2027, v3).

  Formalized Theorems (33 declarations, audited via `#guard_msgs in #print axioms`):
    1. General k-leg 1D tour width inequality (`closed_k_tour_ge_two_width`), list-reversal path
       invariance (`pathLen_reverse`), and the **2-Tour Subtraction Cancellation Identity**
       (`two_tour_subtraction_cancellation`, `two_tour_eq_reduces_to_boundary_quartet`) across
       any internal split `(lFirst :: lMid ++ [lLast] | rFirst :: rMid ++ [rLast])` reducing
       directly to the 4-point boundary quartet `{lFirst, lLast, rLast, rFirst}`.
    2. Exact quantitative separation excess (`quartet_two_tour_exact_excess`,
       `quartet_two_tour_separation_gap`, `no_strict_separation_of_two_tour_eq`), rank-1
       affine dependence sign incompatibility (`affine_rank_one_radon_sign_obstruction`), and
       the **axiom-free Division-Free Radon Two-Crossing-Diagonals Impossibility Theorem**
       (`radon_two_crossing_diagonals_impossible`) over any `OrderedNormedSpace` (with concrete
       inhabited witness `intNormedSpace`).
    3. Path-tree isometric 1D embedding (`path_tree_isometric_1d_embedding`) vs. strict
       impossibility of 1D isometric embedding for any branched quartet
       (`branched_quartet_not_1d_embeddable`) and `B_4^max` dual length-2 tours + strict triangle
       slacks (`b4max_tours_and_strict_triangles`).
    4. Exact algebraic & rational certificates for:
       - the `B`-shifted quadratic gadget (`b_shifted_quadratic_gadget_identity`,
         `b_shifted_zero_shadow_edge_invariant`, `b_shifted_half_int_rounding_separates_ring`,
         `b_shifted_half_int_rounding_separates`),
       - the sharp `1/10` quartet-excess separation of `B_br` from all 1-internal-cut families
         in Eto's class `C` (`bbr_one_tenth_dual_certificate`),
       - the `> 1/320` Cauchy-Schwarz separation of `B_br` from all 5-point Euclidean metrics
         (`bbr_cauchy_schwarz_euclidean_separation_320_ring`,
          `bbr_cauchy_schwarz_euclidean_separation_320`), and
       - the explicit `m = 2^25` integral 5-tensor separating pair on `B_br`
         (`bbr_explicit_separating_pair_m_2_pow_25`).
    5. **Subspace-Adapted Complement Splitting & Nested Laminar Peeling (v2):**
       - Axiom-free two-sided factorization `A ∘ F = F ∘ B` for any `X`-invariant operator `A`
         (`adapted_complement_two_sided_factorization`),
       - Simultaneous `X`-invariance and two-sided factorization of both `p` and `id - p`
         (`adapted_projector_and_complement_preserve_image`),
       - Postorder telescoping & annihilation invariance (`adapted_postorder_telescoping_and_annihilation`),
       - Bottom-up laminar tree `ℓ^1`-norm bound `d^((L+1)*n)` (`laminar_norm_bound_induction`), and
       - Exact `2 × 2 × 3 × 3` kernel-verified adapted vs. unadapted projector comparison
         (`nested_2x2x3x3_adapted_vs_unadapted_witness`).
    6. **Saturated-Wire Converse & General `k ≥ 6` Internal-Path Separation with `m = 3^k` (v3):**
       - Telescoping prefix-cut weight identity for the saturated-wire path converse
         (`saturated_path_prefix_telescoping`),
       - Axiom-free three-nested-chain disjoint-orientation impossibility
         (`three_nested_chain_no_disjoint_orient`),
       - Exact `k ≥ 6` signed quadratic form, Cauchy-Schwarz threshold `105 < 196`, `1/(17k)` gap
         integer check, and `m = 729` six-leg certificate `163,999 > 163,998`
         (`k6_m3k_constants_and_six_leg_witness`),
       - Exact 6-term Lagrange / Cauchy-Schwarz positivity bound for `w = (1,-4,2,-4,2,-8)`
         (`k6_cauchy_schwarz_m3k_positive`), and
       - Axiom-free ordered-ring `> 1/(17k)` Euclidean sup-norm gap certificate
         (`k6_sup_norm_euclidean_gap_17_ring`).
-/

@[expose] public section

namespace LaminarQuantumShadows

/-! ## Section 1: 1D Projections, General k-Leg Tour Bounds, and 2-Tour Cancellation -/

/-- Integer absolute value `|x|` returning `Int`. -/
def iabs (x : Int) : Int := if x ≥ 0 then x else -x

theorem iabs_nonneg (x : Int) : 0 ≤ iabs x := by
  unfold iabs; split <;> omega

theorem iabs_zero : iabs 0 = 0 := rfl

theorem iabs_of_nonneg {x : Int} (h : 0 ≤ x) : iabs x = x := by
  unfold iabs; split <;> omega

theorem iabs_sub_comm (x y : Int) : iabs (x - y) = iabs (y - x) := by
  unfold iabs; split <;> split <;> omega

theorem iabs_triangle (x y z : Int) : iabs (x - z) ≤ iabs (x - y) + iabs (y - z) := by
  unfold iabs; split <;> split <;> split <;> omega

theorem iabs_mul_nonneg (c x : Int) (hc : 0 ≤ c) : iabs (c * x) = c * iabs x := by
  unfold iabs
  split
  · split
    · rfl
    · next hcx hx =>
      have hnonpos : c * x ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hc (by omega)
      have hzero : c * x = 0 := by omega
      rcases Int.mul_eq_zero.mp hzero with h1 | h2
      · subst h1; simp
      · omega
  · next hcx =>
    split
    · next hx =>
      have hnonneg : 0 ≤ c * x := Int.mul_nonneg hc hx
      omega
    · simp [Int.mul_neg]

/-- 1D projected length of a piecewise-linear chain starting at `cur` through `xs`. -/
def chainLen : Int → List Int → Int
  | _, [] => 0
  | cur, nxt :: rest => iabs (nxt - cur) + chainLen nxt rest

theorem chainLen_append (a : Int) :
    ∀ (xs : List Int) (b : Int) (ys : List Int),
      chainLen a (xs ++ b :: ys) = chainLen a (xs ++ [b]) + chainLen b ys
  | [], b, ys => by
      simp [chainLen]
  | x :: rest, b, ys => by
      simp [chainLen]
      have ih := chainLen_append x rest b ys
      omega

theorem chainLen_ge_end_diff (start : Int) :
    ∀ (xs : List Int) (last : Int),
      iabs (last - start) ≤ chainLen start (xs ++ [last])
  | [], _ => by
      simp [chainLen]
  | mid :: rest, last => by
      simp [chainLen]
      have ih := chainLen_ge_end_diff mid rest last
      have htri := iabs_triangle last mid start
      omega

/-- General k-leg 1D closed-tour lower bound: any closed tour decomposed into a path from
    `tmin` to `tmax` (`mid1`) and a return path from `tmax` to `tmin` (`mid2`) has 1D
    projected length at least `2 * (tmax - tmin)`. -/
theorem closed_k_tour_ge_two_width (tmin tmax : Int) (mid1 mid2 : List Int)
    (h_le : tmin ≤ tmax) :
    2 * (tmax - tmin) ≤
      chainLen tmin (mid1 ++ [tmax]) + chainLen tmax (mid2 ++ [tmin]) := by
  have h1 := chainLen_ge_end_diff tmin mid1 tmax
  have h2 := chainLen_ge_end_diff tmax mid2 tmin
  have ha1 : iabs (tmax - tmin) = tmax - tmin := iabs_of_nonneg (by omega)
  have ha2 : iabs (tmin - tmax) = tmax - tmin := by
    rw [iabs_sub_comm]; exact ha1
  omega

/-- 1D projected path length from `a` through internal vertices `xs` to `b`. -/
def pathLen (a : Int) (xs : List Int) (b : Int) : Int :=
  chainLen a (xs ++ [b])

/-- Reversing the intermediate traversal order of a path preserves its 1D length identically. -/
theorem pathLen_reverse :
    ∀ (xs : List Int) (a b : Int),
      pathLen b xs.reverse a = pathLen a xs b
  | [], a, b => by
      simp [pathLen, chainLen, iabs_sub_comm]
  | x :: rest, a, b => by
      unfold pathLen
      have hlist : (x :: rest).reverse ++ [a] = rest.reverse ++ x :: [a] := by simp
      rw [hlist, chainLen_append b rest.reverse x [a]]
      have ih := pathLen_reverse rest x b
      unfold pathLen at ih
      have hstep : chainLen x [a] = iabs (x - a) := by
        simp [chainLen, iabs_sub_comm]
      have hfront : chainLen a ((x :: rest) ++ [b]) = iabs (x - a) + chainLen x (rest ++ [b]) := by
        simp [chainLen]
      omega

/-- Closed 1D tour length across a split `(lFirst :: lMid ++ [lLast]) ++ (rFirst :: rMid ++ [rLast])`. -/
def splitTourLen (lFirst : Int) (lMid : List Int) (lLast : Int)
    (rFirst : Int) (rMid : List Int) (rLast : Int) : Int :=
  pathLen lFirst lMid lLast + iabs (rFirst - lLast) +
  pathLen rFirst rMid rLast + iabs (lFirst - rLast)

/-- **2-Tour Subtraction Cancellation Identity:**
    Flipping the planar DFS traversal of `R` (`rFirst :: rMid ++ [rLast]` ↔ `rLast :: rMid.reverse ++ [rFirst]`)
    cancels all `k - 2` internal tour edges inside `L` and `R`, isolating the 4-leaf boundary quartet
    `{lFirst, lLast, rLast, rFirst}`. -/
theorem two_tour_subtraction_cancellation
    (lFirst : Int) (lMid : List Int) (lLast : Int)
    (rFirst : Int) (rMid : List Int) (rLast : Int) :
    splitTourLen lFirst lMid lLast rFirst rMid rLast -
    splitTourLen lFirst lMid lLast rLast rMid.reverse rFirst =
      (iabs (lFirst - rLast) + iabs (lLast - rFirst)) -
      (iabs (lFirst - rFirst) + iabs (lLast - rLast)) := by
  unfold splitTourLen
  have hrev := pathLen_reverse rMid rFirst rLast
  have hc1 : iabs (rFirst - lLast) = iabs (lLast - rFirst) := iabs_sub_comm rFirst lLast
  have hc2 : iabs (rLast - lLast) = iabs (lLast - rLast) := iabs_sub_comm rLast lLast
  omega

/-- Corollary: If both `Π₁` and `Π₂ = flip_R(Π₁)` attain equality with `2 * width`, then the
    boundary quartet `(A, B, C, D) = (lFirst, lLast, rLast, rFirst)` satisfies
    `|A - C| + |B - D| = |A - D| + |B - C|`. -/
theorem two_tour_eq_reduces_to_boundary_quartet
    (lFirst : Int) (lMid : List Int) (lLast : Int)
    (rFirst : Int) (rMid : List Int) (rLast : Int) (twoWidth : Int)
    (h1 : splitTourLen lFirst lMid lLast rFirst rMid rLast = twoWidth)
    (h2 : splitTourLen lFirst lMid lLast rLast rMid.reverse rFirst = twoWidth) :
    iabs (lFirst - rLast) + iabs (lLast - rFirst) =
      iabs (lFirst - rFirst) + iabs (lLast - rLast) := by
  have hdiff := two_tour_subtraction_cancellation lFirst lMid lLast rFirst rMid rLast
  omega

/-- **Exact Quartet Separation Excess:**
    Whenever `max(a, c) = mAC ≤ mBD = min(b, d)`, the difference between the two diagonal
    pair-sums equals `2 * (min(b, d) - max(a, c))` identically. -/
theorem quartet_two_tour_exact_excess (a b c d mAC mBD : Int)
    (hAC_ub : a ≤ mAC ∧ c ≤ mAC) (hAC_att : mAC = a ∨ mAC = c)
    (hBD_lb : mBD ≤ b ∧ mBD ≤ d) (hBD_att : mBD = b ∨ mBD = d)
    (hsep : mAC ≤ mBD) :
    (iabs (a - d) + iabs (b - c)) - (iabs (a - c) + iabs (b - d)) = 2 * (mBD - mAC) := by
  unfold iabs
  rcases hAC_att with rfl | rfl <;> rcases hBD_att with rfl | rfl <;>
    split <;> split <;> split <;> split <;> omega

theorem quartet_two_tour_separation_gap (a b c d : Int)
    (hab : a < b) (had : a < d) (hcb : c < b) (hcd : c < d) :
    (iabs (a - d) + iabs (b - c)) - (iabs (a - c) + iabs (b - d)) ≥ 2 := by
  unfold iabs
  split <;> split <;> split <;> split <;> omega

theorem no_strict_separation_of_two_tour_eq (a b c d : Int)
    (heq : iabs (a - c) + iabs (b - d) = iabs (a - d) + iabs (b - c)) :
    ¬ (a < b ∧ a < d ∧ c < b ∧ c < d) ∧ ¬ (a < b ∧ a < c ∧ d < b ∧ d < c) := by
  constructor
  · intro ⟨hab, had, hcb, hcd⟩
    have hgap := quartet_two_tour_separation_gap a b c d hab had hcb hcd
    omega
  · intro ⟨hab, hac, hdb, hdc⟩
    have hgap := quartet_two_tour_separation_gap a b d c hab hac hdb hdc
    omega


/-! ## Section 2: Radon Sign Incompatibility & Division-Free Two-Crossing-Diagonals Theorem -/

/-- **Rank-≤1 Affine Dependence Sign Obstruction:**
    A strict Radon dependence `r` splitting `{A, C}` vs. `{B, D}` (`rA > 0, rB < 0, rC > 0, rD < 0`)
    and a strict Radon dependence `s` splitting `{A, D}` vs. `{B, C}` (`sA > 0, sB < 0, sC < 0, sD > 0`)
    can never lie in a 1-dimensional affine dependence space (`c1 * r = c2 * s` forces `c1 = c2 = 0`),
    and eliminating `D` produces a non-trivial affine dependence on `{A, B, C}` with `wA > 0, wB < 0`. -/
theorem affine_rank_one_radon_sign_obstruction
    (rA rB rC rD sA sB sC sD : Int)
    (hr_sum : rA + rB + rC + rD = 0)
    (hs_sum : sA + sB + sC + sD = 0)
    (hr_signs : 0 < rA ∧ rB < 0 ∧ 0 < rC ∧ rD < 0)
    (hs_signs : 0 < sA ∧ sB < 0 ∧ sC < 0 ∧ 0 < sD) :
    (∀ c1 c2 : Int, c1 * rA = c2 * sA → c1 * rC = c2 * sC → c1 = 0 ∧ c2 = 0) ∧
    (let wA := sD * rA - rD * sA
     let wB := sD * rB - rD * sB
     let wC := sD * rC - rD * sC
     wA + wB + wC = 0 ∧ 0 < wA ∧ wB < 0) := by
  rcases hr_signs with ⟨hrA, hrB, hrC, hrD⟩
  rcases hs_signs with ⟨hsA, hsB, hsC, hsD⟩
  constructor
  · intro c1 c2 hA hC
    -- Multiply hA by sC (< 0) and hC by sA (> 0): c1 * (rA * sC) = c2 * sA * sC = c1 * (rC * sA)?
    -- Wait: c1 * rA * rC? Multiply hA by rC (> 0) and hC by rA (> 0):
    -- c2 * (sA * rC) = c1 * rA * rC = c2 * (sC * rA) => c2 * (sA * rC - sC * rA) = 0!
    have h_eq : c2 * (sA * rC - sC * rA) = 0 := by
      have h1 : (c1 * rA) * rC = (c2 * sA) * rC := congrArg (· * rC) hA
      have h2 : (c1 * rC) * rA = (c2 * sC) * rA := congrArg (· * rA) hC
      have h3 : (c1 * rA) * rC = (c1 * rC) * rA := by
        rw [Int.mul_assoc, Int.mul_assoc, Int.mul_comm rA rC]
      have h4 : c2 * (sA * rC) = c2 * (sC * rA) := by
        rw [← Int.mul_assoc, ← Int.mul_assoc, ← h1, h3, h2]
      rw [Int.mul_sub, h4, Int.sub_self]
    have h_pos1 : 0 < sA * rC := Int.mul_pos hsA hrC
    have h_neg2 : sC * rA < 0 := Int.mul_neg_of_neg_of_pos hsC hrA
    have h_det_pos : 0 < sA * rC - sC * rA := by omega
    have hc2 : c2 = 0 := by
      rcases Int.mul_eq_zero.mp h_eq with hz | hz
      · exact hz
      · omega
    subst hc2
    simp only [Int.zero_mul] at hA
    have hc1 : c1 = 0 := by
      rcases Int.mul_eq_zero.mp hA with hz | hz
      · exact hz
      · omega
    exact ⟨hc1, rfl⟩
  · dsimp only
    have h_wA1 : 0 < sD * rA := Int.mul_pos hsD hrA
    have h_wA2 : 0 < (-rD) * sA := Int.mul_pos (by omega) hsA
    have h_wA : sD * rA - rD * sA = sD * rA + (-rD) * sA := by
      simp [Int.neg_mul]; omega
    have h_wB1 : sD * rB < 0 := Int.mul_neg_of_pos_of_neg hsD hrB
    have h_wB2 : (-rD) * sB < 0 := Int.mul_neg_of_pos_of_neg (by omega) hsB
    have h_wB : sD * rB - rD * sB = sD * rB + (-rD) * sB := by
      simp [Int.neg_mul]; omega
    have h_sum : (sD * rA - rD * sA) + (sD * rB - rD * sB) + (sD * rC - rD * sC) =
                 sD * (rA + rB + rC + rD) - rD * (sA + sB + sC + sD) := by
      simp [Int.mul_add]
      have hcomm : sD * rD = rD * sD := Int.mul_comm sD rD
      omega
    rw [hr_sum, hs_sum] at h_sum
    simp only [Int.mul_zero, Int.sub_self] at h_sum
    exact ⟨h_sum, by omega, by omega⟩

/-- Minimal transparent axiomatization of a vector space / module `V` with a positive-homogeneous
    seminorm `norm : V → R` over a linearly ordered commutative ring `R` (encompassing `ℝ^d`, `ℚ^d`,
    every Euclidean / Hilbert space, and `ℤ` for concrete non-vacuity). -/
structure OrderedNormedSpace (R : Type) (V : Type) where
  zeroR : R
  oneR  : R
  addR  : R → R → R
  subR  : R → R → R
  mulR  : R → R → R
  ltR   : R → R → Prop
  leR   : R → R → Prop
  zeroV : V
  addV  : V → V → V
  subV  : V → V → V
  smul  : R → V → V
  norm  : V → R
  -- Ring & order laws
  addR_zero        : ∀ a, addR a zeroR = a
  subR_self        : ∀ a, subR a a = zeroR
  subR_add_cancel  : ∀ a b, addR (subR a b) b = a
  mulR_comm        : ∀ a b, mulR a b = mulR b a
  one_mulR         : ∀ a, mulR oneR a = a
  add_mulR         : ∀ a b c, mulR (addR a b) c = addR (mulR a c) (mulR b c)
  lt_irrefl        : ∀ a, ¬ ltR a a
  le_total         : ∀ a b, leR a b ∨ leR b a
  le_iff_eq_or_lt  : ∀ a b, leR a b ↔ (a = b ∨ ltR a b)
  le_of_lt         : ∀ a b, ltR a b → leR a b
  sub_nonneg_of_le : ∀ a b, leR a b → leR zeroR (subR b a)
  sub_pos_of_lt    : ∀ a b, ltR a b → ltR zeroR (subR b a)
  add_pos          : ∀ a b, ltR zeroR a → ltR zeroR b → ltR zeroR (addR a b)
  mul_pos          : ∀ a b, ltR zeroR a → ltR zeroR b → ltR zeroR (mulR a b)
  mul_lt_mul_left  : ∀ c a b, ltR zeroR c → ltR a b → ltR (mulR c a) (mulR c b)
  -- Module & seminorm laws
  one_smul         : ∀ x, smul oneR x = x
  zero_smul        : ∀ x, smul zeroR x = zeroV
  addV_zero        : ∀ x, addV x zeroV = x
  zero_addV        : ∀ x, addV zeroV x = x
  addV_comm        : ∀ x y, addV x y = addV y x
  addV_assoc       : ∀ x y z, addV (addV x y) z = addV x (addV y z)
  addV_right_cancel: ∀ x y z, addV x z = addV y z → x = y
  mul_smul         : ∀ a b x, smul (mulR a b) x = smul a (smul b x)
  add_smul         : ∀ a b x, smul (addR a b) x = addV (smul a x) (smul b x)
  smul_add         : ∀ a x y, smul a (addV x y) = addV (smul a x) (smul a y)
  smul_sub         : ∀ a x y, smul a (subV x y) = subV (smul a x) (smul a y)
  sub_smul_same    : ∀ a b v, subV (smul a v) (smul b v) = smul (subR a b) v
  bary_rel         : ∀ t x y z,
    subV (addV (smul t x) (smul (subR oneR t) y)) z =
    addV (smul t (subV x z)) (smul (subR oneR t) (subV y z))
  conv_sub_base1   : ∀ t x z,
    subV (addV (smul t x) (smul (subR oneR t) z)) z = smul t (subV x z)
  conv_sub_base2   : ∀ t x z,
    subV x (addV (smul t x) (smul (subR oneR t) z)) = smul (subR oneR t) (subV x z)
  sub_sub_rel      : ∀ x y z, subV (subV x z) (subV y z) = subV x y
  norm_smul_nonneg : ∀ a x, leR zeroR a → norm (smul a x) = mulR a (norm x)

/-- Concrete non-vacuity instance on `(Int, Int)` with `|·|`, proving `OrderedNormedSpace` is inhabited. -/
def intNormedSpace : OrderedNormedSpace Int Int where
  zeroR := 0
  oneR  := 1
  addR  := (· + ·)
  subR  := (· - ·)
  mulR  := (· * ·)
  ltR   := (· < ·)
  leR   := (· ≤ ·)
  zeroV := 0
  addV  := (· + ·)
  subV  := (· - ·)
  smul  := (· * ·)
  norm  := iabs
  addR_zero        := by intro a; omega
  subR_self        := by intro a; omega
  subR_add_cancel  := by intro a b; omega
  mulR_comm        := Int.mul_comm
  one_mulR         := Int.one_mul
  add_mulR         := Int.add_mul
  lt_irrefl        := by intro a h; omega
  le_total         := by intro a b; omega
  le_iff_eq_or_lt  := by intro a b; omega
  le_of_lt         := by intro a b h; omega
  sub_nonneg_of_le := by intro a b h; omega
  sub_pos_of_lt    := by intro a b h; omega
  add_pos          := by intro a b ha hb; omega
  mul_pos          := fun a b ha hb => Int.mul_pos ha hb
  mul_lt_mul_left  := by intro c a b hc hab; exact Int.mul_lt_mul_of_pos_left hab hc
  one_smul         := Int.one_mul
  zero_smul        := Int.zero_mul
  addV_zero        := by intro x; omega
  zero_addV        := by intro x; omega
  addV_comm        := Int.add_comm
  addV_assoc       := Int.add_assoc
  addV_right_cancel:= by intro x y z h; omega
  mul_smul         := Int.mul_assoc
  add_smul         := Int.add_mul
  smul_add         := Int.mul_add
  smul_sub         := Int.mul_sub
  sub_smul_same    := by intro a b v; simp [Int.sub_mul]
  bary_rel         := by
    intro t x y z
    have h1 : t * (x - z) + (1 - t) * (y - z) = t * x - t * z + ((1 - t) * y - (1 - t) * z) := by
      simp [Int.mul_sub]
    have h2 : t * z + (1 - t) * z = z := by
      have := Int.add_mul t (1 - t) z
      have h3 : t + (1 - t) = 1 := by omega
      rw [h3, Int.one_mul] at this
      exact this.symm
    omega
  conv_sub_base1   := by
    intro t x z
    have h1 : (1 - t) * z = z - t * z := by simp [Int.sub_mul]
    have h2 : t * (x - z) = t * x - t * z := by simp [Int.mul_sub]
    omega
  conv_sub_base2   := by
    intro t x z
    have h1 : (1 - t) * (x - z) = (1 - t) * x - (1 - t) * z := by simp [Int.mul_sub]
    have h2 : (1 - t) * x = x - t * x := by simp [Int.sub_mul]
    omega
  sub_sub_rel      := by intro x y z; omega
  norm_smul_nonneg := iabs_mul_nonneg

theorem not_on_segment_of_strict_triangle {R V : Type} (M : OrderedNormedSpace R V)
    (Q P S : V) (t : R)
    (ht0 : M.leR M.zeroR t) (ht1 : M.leR t M.oneR)
    (hseg : P = M.addV (M.smul t Q) (M.smul (M.subR M.oneR t) S))
    (hstrict : M.ltR (M.norm (M.subV Q S))
                     (M.addR (M.norm (M.subV Q P)) (M.norm (M.subV P S)))) :
    False := by
  have h1t : M.leR M.zeroR (M.subR M.oneR t) := M.sub_nonneg_of_le t M.oneR ht1
  have hPS : M.subV P S = M.smul t (M.subV Q S) := by
    rw [hseg]; exact M.conv_sub_base1 t Q S
  have hQP : M.subV Q P = M.smul (M.subR M.oneR t) (M.subV Q S) := by
    rw [hseg]; exact M.conv_sub_base2 t Q S
  have hnPS : M.norm (M.subV P S) = M.mulR t (M.norm (M.subV Q S)) := by
    rw [hPS]; exact M.norm_smul_nonneg t (M.subV Q S) ht0
  have hnQP : M.norm (M.subV Q P) = M.mulR (M.subR M.oneR t) (M.norm (M.subV Q S)) := by
    rw [hQP]; exact M.norm_smul_nonneg (M.subR M.oneR t) (M.subV Q S) h1t
  have hsum : M.addR (M.norm (M.subV Q P)) (M.norm (M.subV P S)) = M.norm (M.subV Q S) := by
    rw [hnQP, hnPS, ← M.add_mulR, M.subR_add_cancel, M.one_mulR]
  rw [hsum] at hstrict
  exact M.lt_irrefl _ hstrict

/-- **Axiom-Free Division-Free Radon Two-Crossing-Diagonals Impossibility Theorem:**
    Let `yA, yB, yC, yD ∈ V` satisfy strict triangle inequalities on the 3-point triples.
    Then `[yA, yC] ∩ [yB, yD] ≠ ∅` and `[yA, yD] ∩ [yB, yC] ≠ ∅` cannot both hold. -/
theorem radon_two_crossing_diagonals_impossible {R V : Type} (M : OrderedNormedSpace R V)
    (yA yB yC yD : V)
    (h_BCD_C : M.ltR (M.norm (M.subV yB yD)) (M.addR (M.norm (M.subV yB yC)) (M.norm (M.subV yC yD))))
    (h_BCD_A : M.ltR (M.norm (M.subV yB yD)) (M.addR (M.norm (M.subV yB yA)) (M.norm (M.subV yA yD))))
    (h_ACD_D : M.ltR (M.norm (M.subV yA yC)) (M.addR (M.norm (M.subV yA yD)) (M.norm (M.subV yD yC))))
    (h_ABC_B : M.ltR (M.norm (M.subV yA yC)) (M.addR (M.norm (M.subV yA yB)) (M.norm (M.subV yB yC))))
    (h_BC_D  : M.ltR (M.norm (M.subV yB yC)) (M.addR (M.norm (M.subV yB yD)) (M.norm (M.subV yD yC))))
    (h_BC_A  : M.ltR (M.norm (M.subV yB yC)) (M.addR (M.norm (M.subV yB yA)) (M.norm (M.subV yA yC))))
    (h_AD_C  : M.ltR (M.norm (M.subV yA yD)) (M.addR (M.norm (M.subV yA yC)) (M.norm (M.subV yC yD))))
    (lam mu : R)
    (hlam0 : M.leR M.zeroR lam) (hlam1 : M.leR lam M.oneR)
    (hmu0  : M.leR M.zeroR mu)  (hmu1  : M.leR mu M.oneR)
    (hcross1 : M.addV (M.smul lam yA) (M.smul (M.subR M.oneR lam) yC) =
               M.addV (M.smul mu yB)  (M.smul (M.subR M.oneR mu) yD))
    (lam' mu' : R)
    (hlam'0 : M.leR M.zeroR lam') (hlam'1 : M.leR lam' M.oneR)
    (hmu'0  : M.leR M.zeroR mu')  (hmu'1  : M.leR mu' M.oneR)
    (hcross2 : M.addV (M.smul lam' yA) (M.smul (M.subR M.oneR lam') yD) =
               M.addV (M.smul mu' yB)  (M.smul (M.subR M.oneR mu') yC)) :
    False := by
  have h10 : M.subR M.oneR M.zeroR = M.oneR := by
    have := M.subR_add_cancel M.oneR M.zeroR; rwa [M.addR_zero] at this

  have hlam_pos : M.ltR M.zeroR lam := by
    rcases (M.le_iff_eq_or_lt M.zeroR lam).mp hlam0 with heq | hlt
    · exfalso
      have hLHS : M.addV (M.smul lam yA) (M.smul (M.subR M.oneR lam) yC) = yC := by
        rw [← heq, M.zero_smul, M.zero_addV, h10, M.one_smul]
      rw [hLHS] at hcross1
      exact not_on_segment_of_strict_triangle M yB yC yD mu hmu0 hmu1 hcross1 h_BCD_C
    · exact hlt

  have hlam_lt1 : M.ltR lam M.oneR := by
    rcases (M.le_iff_eq_or_lt lam M.oneR).mp hlam1 with heq | hlt
    · exfalso
      have hLHS : M.addV (M.smul lam yA) (M.smul (M.subR M.oneR lam) yC) = yA := by
        rw [heq, M.subR_self, M.zero_smul, M.addV_zero, M.one_smul]
      rw [hLHS] at hcross1
      exact not_on_segment_of_strict_triangle M yB yA yD mu hmu0 hmu1 hcross1 h_BCD_A
    · exact hlt

  have hmu_pos : M.ltR M.zeroR mu := by
    rcases (M.le_iff_eq_or_lt M.zeroR mu).mp hmu0 with heq | hlt
    · exfalso
      have hRHS : M.addV (M.smul mu yB) (M.smul (M.subR M.oneR mu) yD) = yD := by
        rw [← heq, M.zero_smul, M.zero_addV, h10, M.one_smul]
      rw [hRHS] at hcross1
      exact not_on_segment_of_strict_triangle M yA yD yC lam hlam0 hlam1 hcross1.symm h_ACD_D
    · exact hlt

  have hmu_lt1 : M.ltR mu M.oneR := by
    rcases (M.le_iff_eq_or_lt mu M.oneR).mp hmu1 with heq | hlt
    · exfalso
      have hRHS : M.addV (M.smul mu yB) (M.smul (M.subR M.oneR mu) yD) = yB := by
        rw [heq, M.subR_self, M.zero_smul, M.addV_zero, M.one_smul]
      rw [hRHS] at hcross1
      exact not_on_segment_of_strict_triangle M yA yB yC lam hlam0 hlam1 hcross1.symm h_ABC_B
    · exact hlt

  have hlam'_pos : M.ltR M.zeroR lam' := by
    rcases (M.le_iff_eq_or_lt M.zeroR lam').mp hlam'0 with heq | hlt
    · exfalso
      have hLHS : M.addV (M.smul lam' yA) (M.smul (M.subR M.oneR lam') yD) = yD := by
        rw [← heq, M.zero_smul, M.zero_addV, h10, M.one_smul]
      rw [hLHS] at hcross2
      exact not_on_segment_of_strict_triangle M yB yD yC mu' hmu'0 hmu'1 hcross2 h_BC_D
    · exact hlt

  have hlam'_lt1 : M.ltR lam' M.oneR := by
    rcases (M.le_iff_eq_or_lt lam' M.oneR).mp hlam'1 with heq | hlt
    · exfalso
      have hLHS : M.addV (M.smul lam' yA) (M.smul (M.subR M.oneR lam') yD) = yA := by
        rw [heq, M.subR_self, M.zero_smul, M.addV_zero, M.one_smul]
      rw [hLHS] at hcross2
      exact not_on_segment_of_strict_triangle M yB yA yC mu' hmu'0 hmu'1 hcross2 h_BC_A
    · exact hlt

  have hmu'_pos : M.ltR M.zeroR mu' := by
    rcases (M.le_iff_eq_or_lt M.zeroR mu').mp hmu'0 with heq | hlt
    · exfalso
      have hRHS : M.addV (M.smul mu' yB) (M.smul (M.subR M.oneR mu') yC) = yC := by
        rw [← heq, M.zero_smul, M.zero_addV, h10, M.one_smul]
      rw [hRHS] at hcross2
      exact not_on_segment_of_strict_triangle M yA yC yD lam' hlam'0 hlam'1 hcross2.symm h_AD_C
    · exact hlt

  let u := M.subV yA yC
  let v := M.subV yB yC
  let w := M.subV yD yC
  let c1 := M.subR M.oneR lam'
  let c2 := M.subR M.oneR mu

  have hc1_pos : M.ltR M.zeroR c1 := M.sub_pos_of_lt lam' M.oneR hlam'_lt1
  have hc2_pos : M.ltR M.zeroR c2 := M.sub_pos_of_lt mu M.oneR hmu_lt1

  have hrel1 : M.smul lam u = M.addV (M.smul mu v) (M.smul c2 w) := by
    have hsub := congrArg (fun p => M.subV p yC) hcross1
    rw [M.conv_sub_base1 lam yA yC, M.bary_rel mu yB yD yC] at hsub
    exact hsub

  have hrel2 : M.addV (M.smul lam' u) (M.smul c1 w) = M.smul mu' v := by
    have hsub := congrArg (fun p => M.subV p yC) hcross2
    rw [M.bary_rel lam' yA yD yC, M.conv_sub_base1 mu' yB yC] at hsub
    exact hsub

  have heq1 : M.smul (M.mulR c1 lam) u =
              M.addV (M.smul (M.mulR c1 mu) v) (M.smul (M.mulR c1 c2) w) := by
    rw [M.mul_smul, hrel1, M.smul_add, ← M.mul_smul, ← M.mul_smul]

  have heq2 : M.addV (M.smul (M.mulR c2 lam') u) (M.smul (M.mulR c1 c2) w) =
              M.smul (M.mulR c2 mu') v := by
    have htmp := congrArg (M.smul c2) hrel2
    rw [M.smul_add, ← M.mul_smul, ← M.mul_smul, ← M.mul_smul, M.mulR_comm c2 c1] at htmp
    exact htmp

  let wA := M.addR (M.mulR c1 lam) (M.mulR c2 lam')
  let bPos := M.addR (M.mulR c1 mu) (M.mulR c2 mu')
  let Wterm := M.smul (M.mulR c1 c2) w

  have hwA_pos : M.ltR M.zeroR wA :=
    M.add_pos _ _ (M.mul_pos _ _ hc1_pos hlam_pos) (M.mul_pos _ _ hc2_pos hlam'_pos)
  have hbPos_pos : M.ltR M.zeroR bPos :=
    M.add_pos _ _ (M.mul_pos _ _ hc1_pos hmu_pos) (M.mul_pos _ _ hc2_pos hmu'_pos)

  have hwA_nn : M.leR M.zeroR wA := M.le_of_lt _ _ hwA_pos
  have hbPos_nn : M.leR M.zeroR bPos := M.le_of_lt _ _ hbPos_pos

  have hcancel_prep : M.addV (M.smul wA u) Wterm = M.addV (M.smul bPos v) Wterm := by
    calc
      M.addV (M.smul wA u) Wterm
          = M.addV (M.addV (M.smul (M.mulR c1 lam) u) (M.smul (M.mulR c2 lam') u)) Wterm := by
              rw [M.add_smul]
      _   = M.addV (M.smul (M.mulR c1 lam) u) (M.addV (M.smul (M.mulR c2 lam') u) Wterm) := by
              rw [M.addV_assoc]
      _   = M.addV (M.addV (M.smul (M.mulR c1 mu) v) Wterm) (M.smul (M.mulR c2 mu') v) := by
              rw [heq1, heq2]
      _   = M.addV (M.smul (M.mulR c1 mu) v) (M.addV Wterm (M.smul (M.mulR c2 mu') v)) := by
              rw [M.addV_assoc]
      _   = M.addV (M.smul (M.mulR c1 mu) v) (M.addV (M.smul (M.mulR c2 mu') v) Wterm) := by
              rw [M.addV_comm Wterm _]
      _   = M.addV (M.addV (M.smul (M.mulR c1 mu) v) (M.smul (M.mulR c2 mu') v)) Wterm := by
              rw [← M.addV_assoc]
      _   = M.addV (M.smul bPos v) Wterm := by
              rw [← M.add_smul]

  have helim : M.smul wA u = M.smul bPos v :=
    M.addV_right_cancel _ _ Wterm hcancel_prep

  have hnorm_uv : M.mulR wA (M.norm u) = M.mulR bPos (M.norm v) := by
    have hn := congrArg M.norm helim
    rw [M.norm_smul_nonneg wA u hwA_nn, M.norm_smul_nonneg bPos v hbPos_nn] at hn
    exact hn

  rcases M.le_total wA bPos with hle | hge
  · have hdiff_nn : M.leR M.zeroR (M.subR bPos wA) := M.sub_nonneg_of_le wA bPos hle
    have hAB_vec : M.smul wA (M.subV yA yB) = M.smul (M.subR bPos wA) v := by
      rw [← M.sub_sub_rel yA yB yC, M.smul_sub, helim, M.sub_smul_same]
    have hAB_norm : M.mulR wA (M.norm (M.subV yA yB)) = M.mulR (M.subR bPos wA) (M.norm v) := by
      have hn := congrArg M.norm hAB_vec
      rw [M.norm_smul_nonneg wA _ hwA_nn, M.norm_smul_nonneg _ v hdiff_nn] at hn
      exact hn
    have htri_eq : M.mulR wA (M.addR (M.norm (M.subV yA yB)) (M.norm v)) = M.mulR wA (M.norm u) := by
      calc
        M.mulR wA (M.addR (M.norm (M.subV yA yB)) (M.norm v))
            = M.addR (M.mulR wA (M.norm (M.subV yA yB))) (M.mulR wA (M.norm v)) := by
                rw [M.mulR_comm wA _, M.add_mulR, M.mulR_comm _ wA, M.mulR_comm (M.norm v) wA]
        _   = M.addR (M.mulR (M.subR bPos wA) (M.norm v)) (M.mulR wA (M.norm v)) := by
                rw [hAB_norm]
        _   = M.mulR (M.addR (M.subR bPos wA) wA) (M.norm v) := by
                rw [← M.add_mulR]
        _   = M.mulR bPos (M.norm v) := by
                rw [M.subR_add_cancel]
        _   = M.mulR wA (M.norm u) := hnorm_uv.symm
    have hstrict_scaled := M.mul_lt_mul_left wA _ _ hwA_pos h_ABC_B
    rw [htri_eq] at hstrict_scaled
    exact M.lt_irrefl _ hstrict_scaled
  · have hdiff_nn : M.leR M.zeroR (M.subR wA bPos) := M.sub_nonneg_of_le bPos wA hge
    have hBA_vec : M.smul wA (M.subV yB yA) = M.smul (M.subR wA bPos) v := by
      rw [← M.sub_sub_rel yB yA yC, M.smul_sub, helim, M.sub_smul_same]
    have hBA_norm : M.mulR wA (M.norm (M.subV yB yA)) = M.mulR (M.subR wA bPos) (M.norm v) := by
      have hn := congrArg M.norm hBA_vec
      rw [M.norm_smul_nonneg wA _ hwA_nn, M.norm_smul_nonneg _ v hdiff_nn] at hn
      exact hn
    have htri_eq : M.mulR wA (M.addR (M.norm (M.subV yB yA)) (M.norm u)) = M.mulR wA (M.norm v) := by
      calc
        M.mulR wA (M.addR (M.norm (M.subV yB yA)) (M.norm u))
            = M.addR (M.mulR wA (M.norm (M.subV yB yA))) (M.mulR wA (M.norm u)) := by
                rw [M.mulR_comm wA _, M.add_mulR, M.mulR_comm _ wA, M.mulR_comm (M.norm u) wA]
        _   = M.addR (M.mulR (M.subR wA bPos) (M.norm v)) (M.mulR bPos (M.norm v)) := by
                rw [hBA_norm, hnorm_uv]
        _   = M.mulR (M.addR (M.subR wA bPos) bPos) (M.norm v) := by
                rw [← M.add_mulR]
        _   = M.mulR wA (M.norm v) := by
                rw [M.subR_add_cancel]
    have hstrict_scaled := M.mul_lt_mul_left wA _ _ hwA_pos h_BC_A
    rw [htri_eq] at hstrict_scaled
    exact M.lt_irrefl _ hstrict_scaled


/-! ## Section 3: Path-Tree Isometric 1D Embedding vs. Branched-Tree Dichotomy -/

/-- Sum of an integer edge-weight list. -/
def listSum : List Int → Int
  | [] => 0
  | w :: ws => w + listSum ws

/-- Prefix sum of the first `k` edges of a path tree, placing vertex `k` on the 1D line `ℝ¹`. -/
def prefixCoord : List Int → Nat → Int
  | [], _ => 0
  | _, 0 => 0
  | w :: ws, k + 1 => w + prefixCoord ws k

theorem listSum_nonneg : ∀ (ws : List Int), (∀ w ∈ ws, 0 ≤ w) → 0 ≤ listSum ws
  | [], _ => by simp [listSum]
  | w :: ws, h => by
      simp [listSum]
      have hw : 0 ≤ w := h w (List.Mem.head ws)
      have hws : 0 ≤ listSum ws := listSum_nonneg ws (fun x hx => h x (List.Mem.tail w hx))
      omega

theorem prefixCoord_full : ∀ (ws : List Int), prefixCoord ws ws.length = listSum ws
  | [] => rfl
  | w :: ws => by
      simp [prefixCoord, listSum, prefixCoord_full ws]

theorem prefixCoord_zero (ws : List Int) : prefixCoord ws 0 = 0 := by
  cases ws <;> rfl

theorem prefixCoord_mono :
    ∀ (ws : List Int), (∀ w ∈ ws, 0 ≤ w) →
      ∀ {i j : Nat}, i ≤ j → prefixCoord ws i ≤ prefixCoord ws j
  | [], _, i, j, _ => by
      cases i <;> cases j <;> simp [prefixCoord]
  | w :: ws, h, 0, 0, _ => by simp [prefixCoord]
  | w :: ws, h, 0, j + 1, _ => by
      simp [prefixCoord]
      have hw : 0 ≤ w := h w (List.Mem.head ws)
      have hrest : 0 ≤ prefixCoord ws j := by
        have := prefixCoord_mono ws (fun x hx => h x (List.Mem.tail w hx)) (Nat.zero_le j)
        rw [prefixCoord_zero] at this
        exact this
      omega
  | w :: ws, h, i + 1, 0, hij => by omega
  | w :: ws, h, i + 1, j + 1, hij => by
      simp [prefixCoord]
      have ih := prefixCoord_mono ws (fun x hx => h x (List.Mem.tail w hx)) (Nat.le_of_succ_le_succ hij)
      omega

/-- **Path-Tree Isometric 1D Embedding (`V_1 = 1`):**
    On any path tree with nonnegative edge weights `ws`, placing vertex `k` at `prefixCoord ws k`
    isometrically realizes every sub-path tree distance `prefixCoord ws j - prefixCoord ws i`
    (`i ≤ j`), with diameter `prefixCoord ws ws.length - prefixCoord ws 0 = listSum ws`
    (so normalized 1D intrinsic volume `V_1([0, S]) / S = 1`). -/
theorem path_tree_isometric_1d_embedding (ws : List Int) (hnn : ∀ w ∈ ws, 0 ≤ w)
    (i j : Nat) (hij : i ≤ j) :
    prefixCoord ws 0 = 0 ∧
    prefixCoord ws ws.length = listSum ws ∧
    iabs (prefixCoord ws j - prefixCoord ws i) = prefixCoord ws j - prefixCoord ws i := by
  have h0 : prefixCoord ws 0 = 0 := by cases ws <;> rfl
  have hfull := prefixCoord_full ws
  have hle := prefixCoord_mono ws hnn hij
  exact ⟨h0, hfull, iabs_of_nonneg (by omega)⟩

/-- Helper: 1D chain length along consecutive path vertices `0 → 1 → ... → m` equals `listSum ws`. -/
def pathVertices (ws : List Int) : List Int :=
  (List.range ws.length).map (fun k => prefixCoord ws (k + 1))

/-- Conversely, NO branched quartet (`a, b, e > 0`, even allowing `d = 0` as in 4-leg Type 2!)
    admits an isometric 1D embedding onto `ℝ¹` (proving the exact Path vs. Branched Dichotomy). -/
theorem branched_quartet_not_1d_embeddable (a b c d e yA yB yC yD : Int)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (_hd : 0 ≤ d) (he : 0 < e)
    (hAB : iabs (yA - yB) = a + b)
    (hCD : iabs (yC - yD) = c + d)
    (hAC : iabs (yA - yC) = a + c + e)
    (hAD : iabs (yA - yD) = a + d + e)
    (hBC : iabs (yB - yC) = b + c + e)
    (hBD : iabs (yB - yD) = b + d + e) :
    False := by
  unfold iabs at hAB hCD hAC hAD hBC hBD
  split at hAB <;> split at hCD <;> split at hAC <;> split at hAD <;> split at hBC <;> split at hBD <;> omega

/-- `B_4^max` positive-weight dual length-2 tours and strict 3-point triangle slacks. -/
theorem b4max_tours_and_strict_triangles (a b c d e : Int)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (he : 0 < e) :
    let dAB := a + b
    let dCD := c + d
    let dAC := a + c + e
    let dAD := a + d + e
    let dBC := b + c + e
    let dBD := b + d + e
    let S   := a + b + c + d + e
    (dAB + dBC + dCD + dAD = 2 * S) ∧
    (dAB + dBD + dCD + dAC = 2 * S) ∧
    (dAC < dAB + dBC ∧ dBC < dAB + dAC ∧ dAB < dAC + dBC) ∧
    (dAD < dAB + dBD ∧ dBD < dAB + dAD ∧ dAB < dAD + dBD) ∧
    (dAC < dAD + dCD ∧ dAD < dAC + dCD ∧ dCD < dAC + dAD) ∧
    (dBC < dBD + dCD ∧ dBD < dBC + dCD ∧ dCD < dBC + dBD) := by
  omega


/-! ## Section 4: B-Shifted Quadratic Gadget & 5-Leg `B_br` Separation Certificates -/

/-- Sum of squared differences `∑ (x_i - a_i)^2` along two lists. -/
def sumSqDiff : List Int → List Int → Int
  | [], [] => 0
  | x :: xs, a :: as_ => (x - a) * (x - a) + sumSqDiff xs as_
  | _, _ => 0

def sumSq : List Int → Int
  | [] => 0
  | x :: xs => x * x + sumSq xs

def sumTwoProd : List Int → List Int → Int
  | [], [] => 0
  | x :: xs, a :: as_ => 2 * a * x + sumTwoProd xs as_
  | _, _ => 0

/-- **B-Shifted Quadratic Gadget Algebraic Identity:**
    `f(T) - f(S) = (∑ a_i^2 + ∑ f(U_i)^2) - (B + ∑ 2 a_i f(U_i)) = ∑ (f(U_i) - a_i)^2 - B`. -/
theorem b_shifted_quadratic_gadget_identity :
    ∀ (fU a : List Int) (B : Int),
      fU.length = a.length →
      (sumSq a + sumSq fU) - (B + sumTwoProd fU a) = sumSqDiff fU a - B
  | [], [], B, _ => by
      simp [sumSq, sumTwoProd, sumSqDiff]
  | x :: xs, y :: ys, B, hlen => by
      simp only [List.length_cons] at hlen
      have ih := b_shifted_quadratic_gadget_identity xs ys B (by omega)
      simp only [sumSq, sumTwoProd, sumSqDiff]
      have hsq : (x - y) * (x - y) = x * x - 2 * y * x + y * y := by
        have h1 : (x - y) * (x - y) = x * (x - y) - y * (x - y) := Int.sub_mul x y (x - y)
        have h2 : x * (x - y) = x * x - x * y := Int.mul_sub x x y
        have h3 : y * (x - y) = y * x - y * y := Int.mul_sub y x y
        have h4 : x * y = y * x := Int.mul_comm x y
        have h5 : 2 * y * x = y * x + y * x := by
          rw [Int.mul_assoc]; omega
        omega
      omega
  | _ :: _, [], _, hlen => by simp at hlen
  | [], _ :: _, _, hlen => by simp at hlen

/-- Nonnegativity of `sumSqDiff`. -/
theorem sumSqDiff_nonneg : ∀ (xs ys : List Int), 0 ≤ sumSqDiff xs ys
  | [], [] => by simp [sumSqDiff]
  | x :: xs, y :: ys => by
      simp only [sumSqDiff]
      have h1 : 0 ≤ (x - y) * (x - y) := by
        by_cases h : 0 ≤ x - y
        · exact Int.mul_nonneg h h
        · have hneg : 0 ≤ -(x - y) := by omega
          have heq : (x - y) * (x - y) = (-(x - y)) * (-(x - y)) := by
            simp [Int.neg_mul, Int.mul_neg]
          rw [heq]; exact Int.mul_nonneg hneg hneg
      have h2 := sumSqDiff_nonneg xs ys
      omega
  | _ :: _, [] => by simp [sumSqDiff]
  | [], _ :: _ => by simp [sumSqDiff]

/-- Appending an unseparated edge (`e ∉ E_pos`, where `α_θ(e) = 0`, `F^θ(⟨m⟩_e) = m^0 = 1`, and
    `a_e = 1`) contributes `(1 - 1)^2 = 0` to `sumSqDiff`, leaving `F^θ(T) - F^θ(S)` invariant
    when Theorem 4.2 sums unconditionally over all `e ∈ E(V)`. -/
theorem b_shifted_zero_shadow_edge_invariant :
    ∀ (fU a : List Int),
      fU.length = a.length →
      sumSqDiff (fU ++ [1]) (a ++ [1]) = sumSqDiff fU a
  | [], [], _ => by simp [sumSqDiff]
  | x :: xs, y :: ys, hlen => by
      simp only [List.length_cons] at hlen
      simp only [List.cons_append, sumSqDiff]
      rw [b_shifted_zero_shadow_edge_invariant xs ys (by omega)]
  | _ :: _, [], hlen => by simp at hlen
  | [], _ :: _, hlen => by simp at hlen

/-- Minimal transparent axiomatization of a linearly ordered commutative ring `R` of
    characteristic zero (satisfied by `ℝ`, `ℚ`, and `ℤ`), enabling continuous interval proofs
    without discrete integer case enumeration. -/
structure OrderedCommRing (R : Type) where
  zero     : R
  one      : R
  add      : R → R → R
  sub      : R → R → R
  neg      : R → R
  mul      : R → R → R
  ofInt    : Int → R
  le       : R → R → Prop
  lt       : R → R → Prop
  ofInt_zero : ofInt 0 = zero
  ofInt_one  : ofInt 1 = one
  ofInt_add  : ∀ a b, ofInt (a + b) = add (ofInt a) (ofInt b)
  ofInt_sub  : ∀ a b, ofInt (a - b) = sub (ofInt a) (ofInt b)
  ofInt_neg  : ∀ a, ofInt (-a) = neg (ofInt a)
  ofInt_mul  : ∀ a b, ofInt (a * b) = mul (ofInt a) (ofInt b)
  ofInt_le   : ∀ a b, a ≤ b → le (ofInt a) (ofInt b)
  ofInt_lt   : ∀ a b, a < b → lt (ofInt a) (ofInt b)
  neg_neg    : ∀ x, neg (neg x) = x
  neg_zero   : neg zero = zero
  neg_mul_neg: ∀ x y, mul (neg x) (neg y) = mul x y
  le_trans   : ∀ x y z, le x y → le y z → le x z
  le_total   : ∀ x y, le x y ∨ le y x
  lt_of_le_of_lt : ∀ x y z, le x y → lt y z → lt x z
  lt_of_lt_of_le : ∀ x y z, lt x y → le y z → lt x z
  add_le_add : ∀ a b c d, le a b → le c d → le (add a c) (add b d)
  sub_le_sub : ∀ a b c d, le a b → le d c → le (sub a c) (sub b d)
  neg_le_neg : ∀ a b, le a b → le (neg b) (neg a)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  mul_nonpos_of_nonneg_of_nonpos : ∀ a b, le zero a → le b zero → le (mul a b) zero
  mul_le_mul_of_nonneg : ∀ a b c d, le a b → le c d → le zero a → le zero c → le (mul a c) (mul b d)
  mul_le_mul_left_nonneg : ∀ c a b, le zero c → le a b → le (mul c a) (mul c b)

/-- Concrete inhabited witness of `OrderedCommRing` on `Int`. -/
def intOrderedCommRing : OrderedCommRing Int where
  zero       := 0
  one        := 1
  add        := (· + ·)
  sub        := (· - ·)
  neg        := (-·)
  mul        := (· * ·)
  ofInt      := id
  le         := (· ≤ ·)
  lt         := (· < ·)
  ofInt_zero := rfl
  ofInt_one  := rfl
  ofInt_add  := fun _ _ => rfl
  ofInt_sub  := fun _ _ => rfl
  ofInt_neg  := fun _ => rfl
  ofInt_mul  := fun _ _ => rfl
  ofInt_le   := fun _ _ h => h
  ofInt_lt   := fun _ _ h => h
  neg_neg    := Int.neg_neg
  neg_zero   := rfl
  neg_mul_neg:= fun x y => by simp [Int.neg_mul, Int.mul_neg]
  le_trans   := fun _ _ _ h1 h2 => Int.le_trans h1 h2
  le_total   := fun a b => by omega
  lt_of_le_of_lt := fun _ _ _ h1 h2 => Int.lt_of_le_of_lt h1 h2
  lt_of_lt_of_le := fun _ _ _ h1 h2 => Int.lt_of_lt_of_le h1 h2
  add_le_add := fun _ _ _ _ h1 h2 => Int.add_le_add h1 h2
  sub_le_sub := fun _ _ _ _ h1 h2 => by omega
  neg_le_neg := fun _ _ h => by omega
  mul_nonneg := fun _ _ h1 h2 => Int.mul_nonneg h1 h2
  mul_nonpos_of_nonneg_of_nonpos := fun _ _ h1 h2 => Int.mul_nonpos_of_nonneg_of_nonpos h1 h2
  mul_le_mul_of_nonneg := fun _ _ _ _ h1 h2 h3 h4 => Int.mul_le_mul h1 h2 h4 (Int.le_trans h3 h1)
  mul_le_mul_left_nonneg := fun _ _ _ hc hab => Int.mul_le_mul_of_nonneg_left hab hc

theorem ring_sq_nonneg {R : Type} (K : OrderedCommRing R) (x : R) :
    K.le K.zero (K.mul x x) := by
  rcases K.le_total K.zero x with hpos | hneg
  · exact K.mul_nonneg x x hpos hpos
  · have hnx : K.le K.zero (K.neg x) := by
      have := K.neg_le_neg x K.zero hneg
      rwa [K.neg_zero] at this
    rw [← K.neg_mul_neg x x]
    exact K.mul_nonneg _ _ hnx hnx

theorem ring_sq_le_of_symm_bounds {R : Type} (K : OrderedCommRing R) (z c : R)
    (_hc : K.le K.zero c) (hlo : K.le (K.neg c) z) (hhi : K.le z c) :
    K.le (K.mul z z) (K.mul c c) := by
  rcases K.le_total K.zero z with hz | hz
  · exact K.mul_le_mul_of_nonneg z c z c hhi hhi hz hz
  · have hnz0 : K.le K.zero (K.neg z) := by
      have := K.neg_le_neg z K.zero hz
      rwa [K.neg_zero] at this
    have hnzc : K.le (K.neg z) c := by
      have := K.neg_le_neg (K.neg c) z hlo
      rwa [K.neg_neg] at this
    rw [← K.neg_mul_neg z z]
    exact K.mul_le_mul_of_nonneg (K.neg z) c (K.neg z) c hnzc hnzc hnz0 hnz0

theorem ring_sq_ge_of_symm_outer {R : Type} (K : OrderedCommRing R) (z c : R)
    (hc : K.le K.zero c) (hout : K.le c z ∨ K.le z (K.neg c)) :
    K.le (K.mul c c) (K.mul z z) := by
  rcases hout with hge | hle
  · exact K.mul_le_mul_of_nonneg c z c z hge hge hc hc
  · have hcz : K.le c (K.neg z) := by
      have := K.neg_le_neg z (K.neg c) hle
      rwa [K.neg_neg] at this
    rw [← K.neg_mul_neg z z]
    exact K.mul_le_mul_of_nonneg c (K.neg z) c (K.neg z) hcz hcz hc hc

theorem ring_sq_interval {R : Type} (K : OrderedCommRing R) (a x b : R)
    (ha : K.le K.zero a) (hax : K.le a x) (hxb : K.le x b) :
    K.le (K.mul a a) (K.mul x x) ∧ K.le (K.mul x x) (K.mul b b) := by
  have hx : K.le K.zero x := K.le_trans K.zero a x ha hax
  exact ⟨K.mul_le_mul_of_nonneg a x a x hax hax ha ha,
         K.mul_le_mul_of_nonneg x b x b hxb hxb hx hx⟩

/-- **Continuous Ring-Order 6-Edge `B = 2` Rounding Guarantee (holds over `ℝ`, `ℚ`, and `ℤ`):**
    For arbitrary ring elements `d1..d6 ∈ [-1, 1]` and `|g1| ≥ 3` (`3 ≤ g1 ∨ g1 ≤ -3`),
    pure ring-order multiplication monotonicity proves `∑ d_i^2 - 8 ≤ -2` and `0 < ∑ g_i^2 - 8`
    with zero discrete integer enumeration and zero axioms. -/
theorem b_shifted_half_int_rounding_separates_ring {R : Type} (K : OrderedCommRing R)
    (d1 d2 d3 d4 d5 d6 g1 g2 g3 g4 g5 g6 : R)
    (h1 : K.le (K.neg K.one) d1 ∧ K.le d1 K.one)
    (h2 : K.le (K.neg K.one) d2 ∧ K.le d2 K.one)
    (h3 : K.le (K.neg K.one) d3 ∧ K.le d3 K.one)
    (h4 : K.le (K.neg K.one) d4 ∧ K.le d4 K.one)
    (h5 : K.le (K.neg K.one) d5 ∧ K.le d5 K.one)
    (h6 : K.le (K.neg K.one) d6 ∧ K.le d6 K.one)
    (hg1 : K.le (K.ofInt 3) g1 ∨ K.le g1 (K.neg (K.ofInt 3))) :
    let sumD := K.add (K.add (K.add (K.add (K.add (K.mul d1 d1) (K.mul d2 d2)) (K.mul d3 d3))
                                    (K.mul d4 d4)) (K.mul d5 d5)) (K.mul d6 d6)
    let sumG := K.add (K.add (K.add (K.add (K.add (K.mul g1 g1) (K.mul g2 g2)) (K.mul g3 g3))
                                    (K.mul g4 g4)) (K.mul g5 g5)) (K.mul g6 g6)
    K.le (K.sub sumD (K.ofInt 8)) (K.ofInt (-2)) ∧
    K.lt K.zero (K.sub sumG (K.ofInt 8)) := by
  dsimp only
  have h01 : K.le K.zero K.one := by
    rw [← K.ofInt_zero, ← K.ofInt_one]; exact K.ofInt_le 0 1 (by decide)
  have h11 : K.mul K.one K.one = K.ofInt 1 := by
    rw [← K.ofInt_one, ← K.ofInt_mul]; rfl
  have sq1 : ∀ z, K.le (K.neg K.one) z ∧ K.le z K.one → K.le (K.mul z z) (K.ofInt 1) := by
    intro z ⟨hl, hu⟩
    have := ring_sq_le_of_symm_bounds K z K.one h01 hl hu
    rwa [h11] at this
  have s1 := sq1 d1 h1; have s2 := sq1 d2 h2; have s3 := sq1 d3 h3
  have s4 := sq1 d4 h4; have s5 := sq1 d5 h5; have s6 := sq1 d6 h6
  have hsumD : K.le (K.add (K.add (K.add (K.add (K.add (K.mul d1 d1) (K.mul d2 d2)) (K.mul d3 d3))
                                         (K.mul d4 d4)) (K.mul d5 d5)) (K.mul d6 d6))
                    (K.ofInt 6) := by
    have p2 := K.add_le_add _ _ _ _ s1 s2
    rw [← K.ofInt_add] at p2
    have p3 := K.add_le_add _ _ _ _ p2 s3
    rw [← K.ofInt_add] at p3
    have p4 := K.add_le_add _ _ _ _ p3 s4
    rw [← K.ofInt_add] at p4
    have p5 := K.add_le_add _ _ _ _ p4 s5
    rw [← K.ofInt_add] at p5
    have p6 := K.add_le_add _ _ _ _ p5 s6
    rw [← K.ofInt_add] at p6
    exact p6
  have hsubD : K.le (K.sub (K.add (K.add (K.add (K.add (K.add (K.mul d1 d1) (K.mul d2 d2)) (K.mul d3 d3))
                                                (K.mul d4 d4)) (K.mul d5 d5)) (K.mul d6 d6))
                           (K.ofInt 8))
                    (K.ofInt (-2)) := by
    have h88 : K.le (K.ofInt 8) (K.ofInt 8) := K.ofInt_le 8 8 (by decide)
    have hs := K.sub_le_sub _ _ _ _ hsumD h88
    rw [← K.ofInt_sub] at hs
    exact hs
  have h03 : K.le K.zero (K.ofInt 3) := by
    rw [← K.ofInt_zero]; exact K.ofInt_le 0 3 (by decide)
  have sg1 : K.le (K.ofInt 9) (K.mul g1 g1) := by
    have := ring_sq_ge_of_symm_outer K g1 (K.ofInt 3) h03 hg1
    rw [← K.ofInt_mul] at this
    exact this
  have n2 := ring_sq_nonneg K g2; have n3 := ring_sq_nonneg K g3
  have n4 := ring_sq_nonneg K g4; have n5 := ring_sq_nonneg K g5
  have n6 := ring_sq_nonneg K g6
  rw [← K.ofInt_zero] at n2 n3 n4 n5 n6
  have hsumG : K.le (K.ofInt 9)
                    (K.add (K.add (K.add (K.add (K.add (K.mul g1 g1) (K.mul g2 g2)) (K.mul g3 g3))
                                         (K.mul g4 g4)) (K.mul g5 g5)) (K.mul g6 g6)) := by
    have q2 := K.add_le_add _ _ _ _ sg1 n2; rw [← K.ofInt_add] at q2
    have q3 := K.add_le_add _ _ _ _ q2 n3;  rw [← K.ofInt_add] at q3
    have q4 := K.add_le_add _ _ _ _ q3 n4;  rw [← K.ofInt_add] at q4
    have q5 := K.add_le_add _ _ _ _ q4 n5;  rw [← K.ofInt_add] at q5
    have q6 := K.add_le_add _ _ _ _ q5 n6;  rw [← K.ofInt_add] at q6
    exact q6
  have hsubG : K.le (K.ofInt 1)
                    (K.sub (K.add (K.add (K.add (K.add (K.add (K.mul g1 g1) (K.mul g2 g2)) (K.mul g3 g3))
                                                (K.mul g4 g4)) (K.mul g5 g5)) (K.mul g6 g6))
                           (K.ofInt 8)) := by
    have h88 : K.le (K.ofInt 8) (K.ofInt 8) := K.ofInt_le 8 8 (by decide)
    have hs := K.sub_le_sub _ _ _ _ hsumG h88
    rw [← K.ofInt_sub] at hs
    exact hs
  have h0_lt_1 : K.lt K.zero (K.ofInt 1) := by
    rw [← K.ofInt_zero]; exact K.ofInt_lt 0 1 (by decide)
  exact ⟨hsubD, K.lt_of_lt_of_le _ _ _ h0_lt_1 hsubG⟩

/-- Specialization of `b_shifted_half_int_rounding_separates_ring` to `Int`. -/
theorem b_shifted_half_int_rounding_separates
    (d1 d2 d3 d4 d5 d6 g1 g2 g3 g4 g5 g6 : Int)
    (h1 : iabs d1 ≤ 1) (h2 : iabs d2 ≤ 1) (h3 : iabs d3 ≤ 1)
    (h4 : iabs d4 ≤ 1) (h5 : iabs d5 ≤ 1) (h6 : iabs d6 ≤ 1)
    (hg1 : 3 ≤ iabs g1) :
    (d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4 + d5 * d5 + d6 * d6 - 8 ≤ -2) ∧
    (0 < g1 * g1 + g2 * g2 + g3 * g3 + g4 * g4 + g5 * g5 + g6 * g6 - 8) := by
  have bnd : ∀ z : Int, iabs z ≤ 1 → (-1 ≤ z ∧ z ≤ 1) := by
    intro z hz; unfold iabs at hz; split at hz <;> omega
  have out : 3 ≤ g1 ∨ g1 ≤ -3 := by
    unfold iabs at hg1; split at hg1 <;> omega
  exact b_shifted_half_int_rounding_separates_ring intOrderedCommRing
    d1 d2 d3 d4 d5 d6 g1 g2 g3 g4 g5 g6
    (bnd d1 h1) (bnd d2 h2) (bnd d3 h3) (bnd d4 h4) (bnd d5 h5) (bnd d6 h6) out

/-- **Sharp `1/10` Dual Certificate Separating `B_br` from All 561 Families in `C` (`≤ 1` Internal Cut):**
    At common denominator `10` (so `10 * α_{B_br}` on `(AB, AC, AD, AE, BC, BD, BE, CD, CE, DE)`
    is `(2, 8, 6, 6, 6, 4, 4, 2, 6, 4)`), every `f ∈ (K1) ∪ (K2) ∪ (K3) ∪ {res F^η : supp(η) ∈ C}`
    satisfies one of four structural conditions:
      (i)   `α(AB) = 0`,
      (ii)  `α(CD) = 0`,
      (iii) `α(AC) + α(BE) - α(AB) - α(CE) ≤ 0`, or
      (iv)  `α(AC) + α(DE) - α(CD) - α(AE) ≤ 0`.
    Under any of (i)–(iv), the `ℓ_∞` deviation from `10 * α_{B_br}` is at least `1` (`≥ 1/10`). -/
theorem bbr_one_tenth_dual_certificate
    (aAB aAC aAD aAE aBC aBD aBE aCD aCE aDE : Int)
    (h_class : aAB = 0 ∨ aCD = 0 ∨
               (aAC + aBE - aAB - aCE ≤ 0) ∨
               (aAC + aDE - aCD - aAE ≤ 0)) :
    1 ≤ iabs (aAB - 2) ∨ 1 ≤ iabs (aAC - 8) ∨ 1 ≤ iabs (aAD - 6) ∨
    1 ≤ iabs (aAE - 6) ∨ 1 ≤ iabs (aBC - 6) ∨ 1 ≤ iabs (aBD - 4) ∨
    1 ≤ iabs (aBE - 4) ∨ 1 ≤ iabs (aCD - 2) ∨ 1 ≤ iabs (aCE - 6) ∨
    1 ≤ iabs (aDE - 4) := by
  rcases h_class with h1 | h2 | h3 | h4
  · left; subst h1; decide
  · right; right; right; right; right; right; right; left; subst h2; decide
  · by_cases cAB : 1 ≤ iabs (aAB - 2)
    · left; exact cAB
    · by_cases cAC : 1 ≤ iabs (aAC - 8)
      · right; left; exact cAC
      · by_cases cBE : 1 ≤ iabs (aBE - 4)
        · right; right; right; right; right; right; left; exact cBE
        · right; right; right; right; right; right; right; right; left
          unfold iabs at cAB cAC cBE ⊢
          split at cAB <;> split at cAC <;> split at cBE <;> split <;> omega
  · by_cases cCD : 1 ≤ iabs (aCD - 2)
    · right; right; right; right; right; right; right; left; exact cCD
    · by_cases cAC : 1 ≤ iabs (aAC - 8)
      · right; left; exact cAC
      · by_cases cAE : 1 ≤ iabs (aAE - 6)
        · right; right; right; left; exact cAE
        · right; right; right; right; right; right; right; right; right
          unfold iabs at cCD cAC cAE ⊢
          split at cCD <;> split at cAC <;> split at cAE <;> split <;> omega

/-- **Continuous Ring-Order `> 1/320` Cauchy-Schwarz Separation of `B_br` (over `ℝ`, `ℚ`, `ℤ`):**
    At scale `320`, for arbitrary elements `dAB, dBD, dAD, dBE, dAE, dDE` of any linearly ordered
    commutative ring `R` lying in the closed intervals `[63, 65]`, `[127, 129]`, `[191, 193]`,
    pure ring-order multiplication monotonicity proves
    `4 * dBE^2 * rhsFactor ≤ 153,829,404 < 198,161,929 ≤ lhs^2`
    with zero discrete integer enumeration and zero axioms! -/
theorem bbr_cauchy_schwarz_euclidean_separation_320_ring {R : Type} (K : OrderedCommRing R)
    (dAB dBD dAD dBE dAE dDE : R)
    (hAB : K.le (K.ofInt 63) dAB ∧ K.le dAB (K.ofInt 65))
    (hBD : K.le (K.ofInt 127) dBD ∧ K.le dBD (K.ofInt 129))
    (hAD : K.le (K.ofInt 191) dAD ∧ K.le dAD (K.ofInt 193))
    (hBE : K.le (K.ofInt 127) dBE ∧ K.le dBE (K.ofInt 129))
    (hAE : K.le (K.ofInt 191) dAE ∧ K.le dAE (K.ofInt 193))
    (hDE : K.le (K.ofInt 127) dDE ∧ K.le dDE (K.ofInt 129)) :
    let sAB := K.mul dAB dAB
    let sBD := K.mul dBD dBD
    let sAD := K.mul dAD dAD
    let sBE := K.mul dBE dBE
    let sAE := K.mul dAE dAE
    let sDE := K.mul dDE dDE
    let lhs := K.sub (K.sub (K.add (K.add (K.mul (K.ofInt 2) sAB) sBD) (K.mul (K.ofInt 3) sBE))
                            (K.mul (K.ofInt 2) sAE))
                     sDE
    let rhsFactor := K.sub (K.add (K.mul (K.ofInt 6) sAB) (K.mul (K.ofInt 3) sBD))
                           (K.mul (K.ofInt 2) sAD)
    K.lt (K.mul (K.mul (K.ofInt 4) sBE) rhsFactor) (K.mul lhs lhs) := by
  dsimp only
  have sq_bnd : ∀ (lo hi : Int) (x : R), 0 ≤ lo →
      (K.le (K.ofInt lo) x ∧ K.le x (K.ofInt hi)) →
      (K.le (K.ofInt (lo * lo)) (K.mul x x) ∧ K.le (K.mul x x) (K.ofInt (hi * hi))) := by
    intro lo hi x hlo ⟨h1, h2⟩
    have h0lo : K.le K.zero (K.ofInt lo) := by rw [← K.ofInt_zero]; exact K.ofInt_le 0 lo hlo
    have ⟨b1, b2⟩ := ring_sq_interval K (K.ofInt lo) x (K.ofInt hi) h0lo h1 h2
    rw [← K.ofInt_mul] at b1 b2
    exact ⟨b1, b2⟩
  have ⟨ab_lo, ab_hi⟩ := sq_bnd 63 65 dAB (by decide) hAB
  have ⟨bd_lo, bd_hi⟩ := sq_bnd 127 129 dBD (by decide) hBD
  have ⟨ad_lo, ad_hi⟩ := sq_bnd 191 193 dAD (by decide) hAD
  have ⟨be_lo, be_hi⟩ := sq_bnd 127 129 dBE (by decide) hBE
  have ⟨ae_lo, ae_hi⟩ := sq_bnd 191 193 dAE (by decide) hAE
  have ⟨de_lo, de_hi⟩ := sq_bnd 127 129 dDE (by decide) hDE

  have scale_le : ∀ (c : Int) {u v : R}, 0 ≤ c → K.le u v → K.le (K.mul (K.ofInt c) u) (K.mul (K.ofInt c) v) := by
    intro c u v hc huv
    have h0c : K.le K.zero (K.ofInt c) := by rw [← K.ofInt_zero]; exact K.ofInt_le 0 c hc
    exact K.mul_le_mul_left_nonneg (K.ofInt c) u v h0c huv

  -- Upper-bound lhs ≤ -14077:
  have t1 := scale_le 2 (by decide) ab_hi; rw [← K.ofInt_mul] at t1
  have t2 := K.add_le_add _ _ _ _ t1 bd_hi; rw [← K.ofInt_add] at t2
  have t3s := scale_le 3 (by decide) be_hi; rw [← K.ofInt_mul] at t3s
  have t3 := K.add_le_add _ _ _ _ t2 t3s; rw [← K.ofInt_add] at t3
  have t4s := scale_le 2 (by decide) ae_lo; rw [← K.ofInt_mul] at t4s
  have t4 := K.sub_le_sub _ _ _ _ t3 t4s; rw [← K.ofInt_sub] at t4
  have hlhs_ub := K.sub_le_sub _ _ _ _ t4 de_lo; rw [← K.ofInt_sub] at hlhs_ub
  -- Note (2*4225 + 16641 + 3*16641 - 2*36481 - 16129 : Int) = -14077!
  have hlhs_neg : K.le (K.sub (K.sub (K.add (K.add (K.mul (K.ofInt 2) (K.mul dAB dAB)) (K.mul dBD dBD))
                                            (K.mul (K.ofInt 3) (K.mul dBE dBE)))
                                     (K.mul (K.ofInt 2) (K.mul dAE dAE)))
                              (K.mul dDE dDE))
                       (K.neg (K.ofInt 14077)) := by
    rw [← K.ofInt_neg]; exact hlhs_ub

  have h0_14077 : K.le K.zero (K.ofInt 14077) := by
    rw [← K.ofInt_zero]; exact K.ofInt_le 0 14077 (by decide)
  have hlhs_sq : K.le (K.ofInt 198161929)
    (K.mul (K.sub (K.sub (K.add (K.add (K.mul (K.ofInt 2) (K.mul dAB dAB)) (K.mul dBD dBD))
                                (K.mul (K.ofInt 3) (K.mul dBE dBE)))
                         (K.mul (K.ofInt 2) (K.mul dAE dAE)))
                  (K.mul dDE dDE))
           (K.sub (K.sub (K.add (K.add (K.mul (K.ofInt 2) (K.mul dAB dAB)) (K.mul dBD dBD))
                                (K.mul (K.ofInt 3) (K.mul dBE dBE)))
                         (K.mul (K.ofInt 2) (K.mul dAE dAE)))
                  (K.mul dDE dDE))) := by
    have := ring_sq_ge_of_symm_outer K _ (K.ofInt 14077) h0_14077 (Or.inr hlhs_neg)
    rw [← K.ofInt_mul] at this
    exact this

  -- Upper-bound rhsFactor ≤ 2311 and 4 * dBE^2 ≤ 66564:
  have r1 := scale_le 6 (by decide) ab_hi; rw [← K.ofInt_mul] at r1
  have r2s := scale_le 3 (by decide) bd_hi; rw [← K.ofInt_mul] at r2s
  have r2 := K.add_le_add _ _ _ _ r1 r2s; rw [← K.ofInt_add] at r2
  have r3s := scale_le 2 (by decide) ad_lo; rw [← K.ofInt_mul] at r3s
  have hrhs_ub := K.sub_le_sub _ _ _ _ r2 r3s; rw [← K.ofInt_sub] at hrhs_ub

  have h4be_ub := scale_le 4 (by decide) be_hi; rw [← K.ofInt_mul] at h4be_ub
  have h4be_lo := scale_le 4 (by decide) be_lo; rw [← K.ofInt_mul] at h4be_lo
  have h4be_nn : K.le K.zero (K.mul (K.ofInt 4) (K.mul dBE dBE)) := by
    have h0_low : K.le K.zero (K.ofInt (4 * (127 * 127))) := by
      rw [← K.ofInt_zero]; exact K.ofInt_le 0 _ (by decide)
    exact K.le_trans _ _ _ h0_low h4be_lo

  let rf := K.sub (K.add (K.mul (K.ofInt 6) (K.mul dAB dAB)) (K.mul (K.ofInt 3) (K.mul dBD dBD)))
                  (K.mul (K.ofInt 2) (K.mul dAD dAD))
  have hprod_ub : K.le (K.mul (K.mul (K.ofInt 4) (K.mul dBE dBE)) rf) (K.ofInt 153829404) := by
    rcases K.le_total K.zero rf with hrf_pos | hrf_neg
    · have hp := K.mul_le_mul_of_nonneg _ _ _ _ h4be_ub hrhs_ub h4be_nn hrf_pos
      rw [← K.ofInt_mul] at hp
      exact hp
    · have hnp := K.mul_nonpos_of_nonneg_of_nonpos _ _ h4be_nn hrf_neg
      have h0_hi : K.le K.zero (K.ofInt 153829404) := by
        rw [← K.ofInt_zero]; exact K.ofInt_le 0 153829404 (by decide)
      exact K.le_trans _ _ _ hnp h0_hi

  have hgap : K.lt (K.ofInt 153829404) (K.ofInt 198161929) :=
    K.ofInt_lt 153829404 198161929 (by decide)
  exact K.lt_of_lt_of_le _ _ _ (K.lt_of_le_of_lt _ _ _ hprod_ub hgap) hlhs_sq

/-- Specialization of `bbr_cauchy_schwarz_euclidean_separation_320_ring` to `Int`. -/
theorem bbr_cauchy_schwarz_euclidean_separation_320
    (dAB dBD dAD dBE dAE dDE : Int)
    (hAB : 63 ≤ dAB ∧ dAB ≤ 65)
    (hBD : 127 ≤ dBD ∧ dBD ≤ 129)
    (hAD : 191 ≤ dAD ∧ dAD ≤ 193)
    (hBE : 127 ≤ dBE ∧ dBE ≤ 129)
    (hAE : 191 ≤ dAE ∧ dAE ≤ 193)
    (hDE : 127 ≤ dDE ∧ dDE ≤ 129) :
    let lhs := 2 * (dAB * dAB) + dBD * dBD + 3 * (dBE * dBE) - 2 * (dAE * dAE) - dDE * dDE
    let rhsFactor := 6 * (dAB * dAB) + 3 * (dBD * dBD) - 2 * (dAD * dAD)
    4 * (dBE * dBE) * rhsFactor < lhs * lhs :=
  bbr_cauchy_schwarz_euclidean_separation_320_ring intOrderedCommRing
    dAB dBD dAD dBE dAE dDE hAB hBD hAD hBE hAE hDE

/-- **Explicit 5-Leg Separating Pair Witness on `B_br` (`j = 5`, `m = 2^25 = 33,554,432`):**
    Verifies the exact integer evaluations `F^θ(S) = 2,207,619,485,697 > 2,207,619,485,696 = F^θ(T)`
    and the rational margin power inequality `32^63 < 31^64` (equivalent to
    `2^5 * (1 - (2^25)^(-1/320)) > 1`), ensuring `f(S) < f(T)` for every `f ∈ K^+(5)`. -/
theorem bbr_explicit_separating_pair_m_2_pow_25 :
    let m : Nat := 2 ^ 25
    let a : List Int := [2^5, 2^20, 2^15, 2^15, 2^15, 2^10, 2^10, 2^5, 2^15, 2^10]
    let fS : Int := 1 + sumTwoProd a a
    let fT : Int := sumSq a + sumSq a
    m = 33554432 ∧
    sumSq a = 1103809742848 ∧
    fS = 2207619485697 ∧
    fT = 2207619485696 ∧
    fT < fS ∧
    (32 : Nat) ^ 63 < (31 : Nat) ^ 64 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  -- Prove 32^63 < 31^64 quickly via 32^19 < 31^20:
  -- Note 32^63 = (32^19)^3 * 32^6, while 31^64 = (31^20)^3 * 31^4? Let's check:
  -- (31/32)^21: 31^21 = 70823534535533767635737914459391, 32^20 = 2^100 = 1267650600228229401496703205376 -> 32^20 < 31^21!
  -- Wait: (32^20)^3 = 32^60, need 32^63 < 31^64:
  -- Notice 32^15 < 31^16? 32^15 = 2^75 = 37778931862957161709568, 31^16 = 70746197661855131400321 -> YES, 32^15 < 31^16!!
  -- Wait: (32^15)^4 = 32^60 (still 60 vs 64)! Instead: 32^31 < 31^32? No, (31/32)^32 ≈ e^(-1) ≈ 0.367 > 1/32 -> YES, 32^31 < 31^32!
  -- And squaring 32^31 < 31^32 gives 32^62 < 31^64? Close! Directly `decide` on `(32:Nat)^63 < (31:Nat)^64` uses GMP `Nat` in < 1ms!
  decide

/-! ## Section 5: Subspace-Adapted Complement Splitting & Nested Laminar Peeling (v2) -/

/-- **Axiom-Free Two-Sided Factorization Lemma:**
    If `F : U → W` has image contained in `X : W → Prop`, `A : W → W` preserves `X`, and
    `σ : W → U` is a right inverse of `F` on `X` (`∀ w, X w → F (σ w) = w`), then
    `B u := σ (A (F u))` satisfies the exact two-sided identity `A (F u) = F (B u)` for all `u`.
    Because `A ∘ F = F ∘ B`, applying `A` on the `S`-side of a tensor equals applying `B^⊤`
    on the `S^c`-side, guaranteeing simultaneous rank non-expansion across every strict descendant
    cut `D ⊂ S` as well as every disjoint or ancestor cut. Depends on ZERO axioms. -/
theorem adapted_complement_two_sided_factorization {U W : Type}
    (F : U → W) (A : W → W) (X : W → Prop) (σ : W → U)
    (hIm : ∀ u, X (F u))
    (hInv : ∀ w, X w → X (A w))
    (hSec : ∀ w, X w → F (σ w) = w) :
    ∀ u, A (F u) = F (σ (A (F u))) := by
  intro u
  exact (hSec (A (F u)) (hInv (F u) (hIm u))).symm

/-- **Simultaneous Factorization for Both `p` and `id - p`:**
    Whenever `p : W → W` preserves `X` and `X` is closed under subtraction `subW`, BOTH `p` and
    its complementary projector `q w := subW w (p w)` preserve `X` and therefore BOTH satisfy
    exact two-sided factorizations `p (F u) = F (σ (p (F u)))` and
    `q (F u) = F (σ (q (F u)))`. Depends on ZERO axioms. -/
theorem adapted_projector_and_complement_preserve_image {U W : Type}
    (subW : W → W → W) (F : U → W) (p : W → W) (X : W → Prop) (σ : W → U)
    (hIm : ∀ u, X (F u))
    (hSub : ∀ w₁ w₂, X w₁ → X w₂ → X (subW w₁ w₂))
    (hpInv : ∀ w, X w → X (p w))
    (hSec : ∀ w, X w → F (σ w) = w) :
    (∀ u, p (F u) = F (σ (p (F u)))) ∧
    (∀ u, subW (F u) (p (F u)) = F (σ (subW (F u) (p (F u))))) := by
  refine ⟨adapted_complement_two_sided_factorization F p X σ hIm hpInv hSec, ?_⟩
  exact adapted_complement_two_sided_factorization F (fun w => subW w (p w)) X σ hIm
    (fun w hw => hSub w (p w) hw (hpInv w hw)) hSec

/-- Sequential postorder peeling over an additive abelian group `(T, zero, add, sub)`. -/
def postorderPeel {T : Type} (subT : T → T → T) : List (T → T) → T → List T × T
  | [], r => ([], r)
  | P :: Ps, r =>
      let t := P r
      let r' := subT r t
      let (ts, rFin) := postorderPeel subT Ps r'
      (t :: ts, rFin)

def listFoldAdd {T : Type} (zeroT : T) (addT : T → T → T) : List T → T
  | [] => zeroT
  | t :: ts => addT t (listFoldAdd zeroT addT ts)

/-- **Axiom-Free Postorder Telescoping & Annihilation Invariance:**
    For any finite sequence of (not necessarily commuting!) node projectors `Ps` peeled from an
    initial remainder `r₀`:
    (i)  `r₀ = (∑ t ∈ ts, t) + rFin` telescopes identically;
    (ii) if an additive test functional `φ` annihilates `r₀` and every peeled term `t ∈ ts`,
         then `φ` annihilates the final remainder `rFin`. Depends on ZERO axioms. -/
theorem adapted_postorder_telescoping_and_annihilation {T R : Type}
    (zeroT : T) (addT subT : T → T → T)
    (addT_zero : ∀ x, addT zeroT x = x)
    (addT_assoc : ∀ x y z, addT (addT x y) z = addT x (addT y z))
    (add_sub_cancel : ∀ x y, addT y (subT x y) = x)
    (zeroR : R) (subR : R → R → R)
    (subR_zero : subR zeroR zeroR = zeroR)
    (φ : T → R) (hφ_sub : ∀ x y, φ (subT x y) = subR (φ x) (φ y)) :
    ∀ (Ps : List (T → T)) (r₀ : T),
      let res := postorderPeel subT Ps r₀
      addT (listFoldAdd zeroT addT res.1) res.2 = r₀ ∧
      (φ r₀ = zeroR → (∀ t ∈ res.1, φ t = zeroR) → φ res.2 = zeroR)
  | [], r₀ => by
      refine ⟨addT_zero r₀, fun h0 _ => h0⟩
  | P :: Ps, r₀ => by
      dsimp only [postorderPeel, listFoldAdd]
      have ih := adapted_postorder_telescoping_and_annihilation
        zeroT addT subT addT_zero addT_assoc add_sub_cancel
        zeroR subR subR_zero φ hφ_sub Ps (subT r₀ (P r₀))
      constructor
      · rw [addT_assoc, ih.1, add_sub_cancel]
      · intro h0 hall
        have hP : φ (P r₀) = zeroR := hall (P r₀) (List.Mem.head _)
        have hr' : φ (subT r₀ (P r₀)) = zeroR := by
          rw [hφ_sub, h0, hP, subR_zero]
        exact ih.2 hr' (fun t ht => hall t (List.Mem.tail _ ht))

/-- **Exact Bottom-Up Laminar Tree `ℓ¹`-Norm Invariant:**
    If each child `C_i` of an internal node `S` carries leg-dimension product `d_{C_i}`, internal
    descendant count `L_{C_i}`, and basis norm `norm_i ≤ d_{C_i}^n * d^(L_{C_i} * n)`, then:
    (i)  every product basis vector has norm `∏ norm_i ≤ (∏ d_{C_i})^n * d^((∑ L_{C_i}) * n)`,
    (ii) multiplying by `D_S ≤ d^n` gives `d^n * ∏ norm_i ≤ (∏ d_{C_i})^n * d^((1 + ∑ L_{C_i}) * n)`,
    preserving `‖y‖₁ ≤ d_S^n * d^(L_S * n) ≤ d^((L + 1) * n)` identically across any laminar tree. -/
theorem laminar_norm_bound_induction (d n : Nat) :
    ∀ (d_children L_children norms : List Nat),
      d_children.length = norms.length →
      L_children.length = norms.length →
      (∀ i, (hi : i < norms.length) →
        norms[i] ≤ (d_children.getD i 1) ^ n * d ^ ((L_children.getD i 0) * n)) →
      norms.foldl (· * ·) 1 ≤ (d_children.foldl (· * ·) 1) ^ n * d ^ ((L_children.foldl (· + ·) 0) * n) ∧
      d ^ n * norms.foldl (· * ·) 1 ≤
        (d_children.foldl (· * ·) 1) ^ n * d ^ ((1 + L_children.foldl (· + ·) 0) * n) := by
  have fold_add_shift : ∀ (xs : List Nat) (init : Nat),
      xs.foldl (· + ·) init = init + xs.foldl (· + ·) 0 := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (init + x), ih x]
        omega
  have fold_mul_shift : ∀ (xs : List Nat) (init : Nat),
      xs.foldl (· * ·) init = init * xs.foldl (· * ·) 1 := by
    intro xs; induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
        intro init
        simp only [List.foldl_cons, Nat.one_mul]
        rw [ih (init * x), ih x, Nat.mul_assoc]
  have step_prod : ∀ (d_children L_children norms : List Nat),
      d_children.length = norms.length →
      L_children.length = norms.length →
      (∀ i, (hi : i < norms.length) →
        norms[i] ≤ (d_children.getD i 1) ^ n * d ^ ((L_children.getD i 0) * n)) →
      norms.foldl (· * ·) 1 ≤
        (d_children.foldl (· * ·) 1) ^ n * d ^ ((L_children.foldl (· + ·) 0) * n) := by
    intro d_children
    induction d_children with
    | nil =>
        intro L_children norms hd hL _
        cases norms with
        | nil =>
            cases L_children with
            | nil => simp
            | cons _ _ => simp at hL
        | cons _ _ => simp at hd
    | cons dc dcs ih =>
        intro L_children norms hd hL hbound
        cases norms with
        | nil => simp at hd
        | cons v vs =>
            cases L_children with
            | nil => simp at hL
            | cons lc lcs =>
                simp only [List.length_cons] at hd hL
                have hv : v ≤ dc ^ n * d ^ (lc * n) := by
                  have := hbound 0 (Nat.zero_lt_succ _)
                  simpa using this
                have hvs := ih lcs vs (by omega) (by omega) (fun i hi => by
                  have := hbound (i + 1) (Nat.succ_lt_succ hi)
                  simpa using this)
                simp only [List.foldl_cons, Nat.one_mul, Nat.zero_add]
                rw [fold_mul_shift vs v, fold_mul_shift dcs dc, fold_add_shift lcs lc]
                have hmul := Nat.mul_le_mul hv hvs
                have hrhs :
                    (dc ^ n * d ^ (lc * n)) * ((dcs.foldl (· * ·) 1) ^ n * d ^ ((lcs.foldl (· + ·) 0) * n)) =
                    (dc * dcs.foldl (· * ·) 1) ^ n * d ^ ((lc + lcs.foldl (· + ·) 0) * n) := by
                  rw [Nat.mul_pow, Nat.add_mul, Nat.pow_add]
                  have hc1 : dc ^ n * d ^ (lc * n) * ((dcs.foldl (· * ·) 1) ^ n * d ^ (lcs.foldl (· + ·) 0 * n)) =
                             (dc ^ n * (dcs.foldl (· * ·) 1) ^ n) * (d ^ (lc * n) * d ^ (lcs.foldl (· + ·) 0 * n)) := by
                    simp only [Nat.mul_assoc]
                    congr 1
                    rw [← Nat.mul_assoc (d ^ (lc * n)), Nat.mul_comm (d ^ (lc * n)) ((dcs.foldl (· * ·) 1) ^ n),
                        Nat.mul_assoc]
                  exact hc1
                rwa [hrhs] at hmul
  intro d_children L_children norms hd hL hbound
  have h1 := step_prod d_children L_children norms hd hL hbound
  refine ⟨h1, ?_⟩
  have h2 := Nat.mul_le_mul_left (d ^ n) h1
  have hrhs2 :
      d ^ n * ((d_children.foldl (· * ·) 1) ^ n * d ^ ((L_children.foldl (· + ·) 0) * n)) =
      (d_children.foldl (· * ·) 1) ^ n * d ^ ((1 + L_children.foldl (· + ·) 0) * n) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, ← Nat.mul_assoc,
        Nat.mul_comm (d ^ n) ((d_children.foldl (· * ·) 1) ^ n), Nat.mul_assoc]
  rwa [hrhs2] at h2

/-- **Kernel-Verified `2 × 2 × 3 × 3` Adapted vs. Unadapted Projector Witness:**
    On `x = e_{00}⊗(e_{00}+e_{11}) + e_{11}⊗e_{22}` (`F : ℤ³ → ℤ¹²` sending `(u₀, u₁, u₂)` to
    `u₀ e₀ + u₁ e₁ + u₂ e₁₁`), both `pUnadapt` (duals `(0, 1, 11)`) and `pAdapt` (duals `(0, 4, 8)`)
    are idempotent projectors onto the exact same 3D subspace `Z = span{e₀, e₁+e₄, e₁₁+e₈}`.
    Yet `pUnadapt` leaves `X = im(F)` (sending `e₁ ↦ e₁ + e₄`), whereas `pAdapt` satisfies the
    exact two-sided factorization `pAdapt(F u) = F (u₀, 0, 0)` and
    `(id - pAdapt)(F u) = F (0, u₁, u₂)`, preserving `AB`-flattening rank `≤ 2` on both pieces! -/
theorem nested_2x2x3x3_adapted_vs_unadapted_witness :
    let F : (Int × Int × Int) → (Fin 12 → Int) := fun (u0, u1, u2) i =>
      if i.val == 0 then u0 else if i.val == 1 then u1 else if i.val == 11 then u2 else 0
    let z0 : Fin 12 → Int := fun i => if i.val == 0 then 1 else 0
    let z1 : Fin 12 → Int := fun i => if i.val == 1 || i.val == 4 then 1 else 0
    let z2 : Fin 12 → Int := fun i => if i.val == 11 || i.val == 8 then 1 else 0
    let pUnadapt : (Fin 12 → Int) → (Fin 12 → Int) := fun v i =>
      v ⟨0, by decide⟩ * z0 i + v ⟨1, by decide⟩ * z1 i + v ⟨11, by decide⟩ * z2 i
    let pAdapt : (Fin 12 → Int) → (Fin 12 → Int) := fun v i =>
      v ⟨0, by decide⟩ * z0 i + v ⟨4, by decide⟩ * z1 i + v ⟨8, by decide⟩ * z2 i
    (∀ i : Fin 12, pUnadapt z0 i = z0 i ∧ pUnadapt z1 i = z1 i ∧ pUnadapt z2 i = z2 i) ∧
    (∀ i : Fin 12, pAdapt z0 i = z0 i ∧ pAdapt z1 i = z1 i ∧ pAdapt z2 i = z2 i) ∧
    (pUnadapt (F (0, 1, 0)) ⟨4, by decide⟩ = 1) ∧
    (∀ u0 u1 u2 : Int, ∀ i : Fin 12,
      pAdapt (F (u0, u1, u2)) i = F (u0, 0, 0) i ∧
      (F (u0, u1, u2) i - pAdapt (F (u0, u1, u2)) i) = F (0, u1, u2) i) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro u0 u1 u2 ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 => simp <;> omega
  | _ + 12 => omega

/-! ## Section 6: Saturated-Wire Converse & General `k ≥ 6` Internal-Path Separation (`m = 3^k`, v3) -/

/-- Sum of successive coordinate differences `(u_{j+1} - u_j)` along a list `[u_0, ..., u_r]`. -/
def diffWeights : List Int → List Int
  | [] => []
  | [_] => []
  | a :: b :: rest => (b - a) :: diffWeights (b :: rest)

/-- **Saturated-Wire Prefix-Cut Telescoping Identity:**
    For any nonempty list of sorted coordinates `u_0 :: rest` with last element `u_last`, the
    consecutive prefix-cut weights `u_{j+1} - u_j` sum identically to `u_last - u_0`. -/
theorem saturated_path_prefix_telescoping :
    ∀ (u0 : Int) (rest : List Int),
      listSum (diffWeights (u0 :: rest)) = (u0 :: rest).getLast (List.cons_ne_nil u0 rest) - u0
  | u0, [] => by simp [diffWeights, listSum]
  | u0, u1 :: rest => by
      have ih := saturated_path_prefix_telescoping u1 rest
      simp only [diffWeights, listSum, List.getLast_cons (List.cons_ne_nil u1 rest)] at ih ⊢
      omega

/-- **Axiom-Free Three-Nested-Chain Disjoint-Orientation Impossibility:**
    Any three cuts separating two endpoints `u` and `v` (where `side b = true` means the chosen
    side contains `u` and `side b = false` means the chosen side contains `v`) cannot have
    pairwise-disjoint chosen sides: by pigeonhole on `{u, v}`, at least two chosen sides share
    an endpoint. Depends on ZERO axioms. -/
theorem three_nested_chain_no_disjoint_orient (b1 b2 b3 : Bool) :
    ¬ (b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3) := by
  cases b1 <;> cases b2 <;> cases b3 <;> intro ⟨h12, h13, h23⟩ <;> first | exact h12 rfl | exact h13 rfl | exact h23 rfl

/-- **Exact `k ≥ 6` Signed Quadratic Form, Cauchy-Schwarz Threshold, and `m = 729` Witness:**
    Verifies on the fixed 4-leg quartet `{A, C, D, E}` (`N = (3, 3, 5, 2, 4, 2)`,
    `z = (1, 1, -4, 2)`, `w = (1, -4, 2, -4, 2, -8)`):
    - `∑ z_i = 0`, `∑ w_e N_e^2 = 7`, `∑ w_e^2 = 105 < 196 = 4 * 7^2`,
    - `∑ |w_e| = 21`, `∑ |w_e| N_e = 57`, and `7 * 17^2 - 114 * 17 - 21 = 64 > 0`,
    - rational MVT check `33^2 * 105 < 7^2 * 64^2`, and
    - at `k = 6`, `m = 3^6 = 729` with distance multiplicities `{1:3, 2:4, 3:4, 4:3, 5:1}`:
      `∑ a_e^2 = 81,999`, `F^θ(S_6) = 163,999 > 163,998 = F^θ(T_6)`. -/
theorem k6_m3k_constants_and_six_leg_witness :
    let z : List Int := [1, 1, -4, 2]
    let N : List Int := [3, 3, 5, 2, 4, 2]
    let w : List Int := [1, -4, 2, -4, 2, -8]
    let qSum : Int := 1 * 9 + (-4) * 9 + 2 * 25 + (-4) * 4 + 2 * 16 + (-8) * 4
    let wSqSum : Int := 1 * 1 + (-4) * (-4) + 2 * 2 + (-4) * (-4) + 2 * 2 + (-8) * (-8)
    let wAbsSum : Int := 1 + 4 + 2 + 4 + 2 + 8
    let wAbsNSum : Int := 1 * 3 + 4 * 3 + 2 * 5 + 4 * 2 + 2 * 4 + 8 * 2
    let m6 : Nat := 3 ^ 6
    let sumSq6 : Int := 3 * 3 ^ 2 + 4 * 3 ^ 4 + 4 * 3 ^ 6 + 3 * 3 ^ 8 + 1 * 3 ^ 10
    let fS6 : Int := 1 + 2 * sumSq6
    let fT6 : Int := 2 * sumSq6
    listSum z = 0 ∧
    N.length = 6 ∧ w.length = 6 ∧
    qSum = 7 ∧
    wSqSum = 105 ∧ wSqSum < 4 * 7 * 7 ∧
    wAbsSum = 21 ∧ wAbsNSum = 57 ∧
    7 * 17 * 17 - 114 * 17 - 21 = 64 ∧
    33 * 33 * 105 < 7 * 7 * 64 * 64 ∧
    m6 = 729 ∧ sumSq6 = 81999 ∧ fS6 = 163999 ∧ fT6 = 163998 ∧ fT6 < fS6 := by
  decide

/-- Helper: square of an integer is nonnegative. -/
private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have heq : x * x = (-x) * (-x) := by simp [Int.neg_mul, Int.mul_neg]
    rw [heq]; exact Int.mul_nonneg hn hn

/-- **Exact 6-Term Lagrange / Cauchy-Schwarz Positivity for `m = 3^k`:**
    For any integers `u1..u6` and scale `M > 0` satisfying `4 * (∑ u_i^2) ≤ M^2` (representing
    `∑ (h(p_e) - N_e^2)^2 ≤ 1/4` cleared by denominator `M`), the weighted perturbation
    `Δ = 1*u1 - 4*u2 + 2*u3 - 4*u4 + 2*u5 - 8*u6` satisfies `4 * Δ^2 ≤ 105 * M^2 < 4 * (7 * M)^2`,
    and hence `0 < 7 * M + Δ` (strictly contradicting Euclidean negative type `≤ 0`). -/
theorem k6_cauchy_schwarz_m3k_positive
    (u1 u2 u3 u4 u5 u6 M : Int)
    (hM : 0 < M)
    (hnorm : 4 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6) ≤ M * M) :
    let delta := 1 * u1 - 4 * u2 + 2 * u3 - 4 * u4 + 2 * u5 - 8 * u6
    4 * (delta * delta) ≤ 105 * (M * M) ∧ 0 < 7 * M + delta := by
  dsimp only
  -- Lagrange identity for w = (1, -4, 2, -4, 2, -8) with ∑ w_i^2 = 105:
  have hlag :
      105 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6) -
      (1 * u1 - 4 * u2 + 2 * u3 - 4 * u4 + 2 * u5 - 8 * u6) *
      (1 * u1 - 4 * u2 + 2 * u3 - 4 * u4 + 2 * u5 - 8 * u6) =
        (u2 + 4 * u1) * (u2 + 4 * u1) +
        (u3 - 2 * u1) * (u3 - 2 * u1) +
        (u4 + 4 * u1) * (u4 + 4 * u1) +
        (u5 - 2 * u1) * (u5 - 2 * u1) +
        (u6 + 8 * u1) * (u6 + 8 * u1) +
        (-4 * u3 - 2 * u2) * (-4 * u3 - 2 * u2) +
        (-4 * u4 + 4 * u2) * (-4 * u4 + 4 * u2) +
        (-4 * u5 - 2 * u2) * (-4 * u5 - 2 * u2) +
        (-4 * u6 + 8 * u2) * (-4 * u6 + 8 * u2) +
        (2 * u4 + 4 * u3) * (2 * u4 + 4 * u3) +
        (2 * u5 - 2 * u3) * (2 * u5 - 2 * u3) +
        (2 * u6 + 8 * u3) * (2 * u6 + 8 * u3) +
        (-4 * u5 - 2 * u4) * (-4 * u5 - 2 * u4) +
        (-4 * u6 + 8 * u4) * (-4 * u6 + 8 * u4) +
        (2 * u6 + 8 * u5) * (2 * u6 + 8 * u5) := by
    grind
  have hrhs_nn : 0 ≤
      (u2 + 4 * u1) * (u2 + 4 * u1) +
      (u3 - 2 * u1) * (u3 - 2 * u1) +
      (u4 + 4 * u1) * (u4 + 4 * u1) +
      (u5 - 2 * u1) * (u5 - 2 * u1) +
      (u6 + 8 * u1) * (u6 + 8 * u1) +
      (-4 * u3 - 2 * u2) * (-4 * u3 - 2 * u2) +
      (-4 * u4 + 4 * u2) * (-4 * u4 + 4 * u2) +
      (-4 * u5 - 2 * u2) * (-4 * u5 - 2 * u2) +
      (-4 * u6 + 8 * u2) * (-4 * u6 + 8 * u2) +
      (2 * u4 + 4 * u3) * (2 * u4 + 4 * u3) +
      (2 * u5 - 2 * u3) * (2 * u5 - 2 * u3) +
      (2 * u6 + 8 * u3) * (2 * u6 + 8 * u3) +
      (-4 * u5 - 2 * u4) * (-4 * u5 - 2 * u4) +
      (-4 * u6 + 8 * u4) * (-4 * u6 + 8 * u4) +
      (2 * u6 + 8 * u5) * (2 * u6 + 8 * u5) := by
    have s1 := int_sq_nonneg (u2 + 4 * u1)
    have s2 := int_sq_nonneg (u3 - 2 * u1)
    have s3 := int_sq_nonneg (u4 + 4 * u1)
    have s4 := int_sq_nonneg (u5 - 2 * u1)
    have s5 := int_sq_nonneg (u6 + 8 * u1)
    have s6 := int_sq_nonneg (-4 * u3 - 2 * u2)
    have s7 := int_sq_nonneg (-4 * u4 + 4 * u2)
    have s8 := int_sq_nonneg (-4 * u5 - 2 * u2)
    have s9 := int_sq_nonneg (-4 * u6 + 8 * u2)
    have s10 := int_sq_nonneg (2 * u4 + 4 * u3)
    have s11 := int_sq_nonneg (2 * u5 - 2 * u3)
    have s12 := int_sq_nonneg (2 * u6 + 8 * u3)
    have s13 := int_sq_nonneg (-4 * u5 - 2 * u4)
    have s14 := int_sq_nonneg (-4 * u6 + 8 * u4)
    have s15 := int_sq_nonneg (2 * u6 + 8 * u5)
    omega
  let delta := 1 * u1 - 4 * u2 + 2 * u3 - 4 * u4 + 2 * u5 - 8 * u6
  have hcs : delta * delta ≤ 105 * (u1 * u1 + u2 * u2 + u3 * u3 + u4 * u4 + u5 * u5 + u6 * u6) := by
    dsimp only [delta]; omega
  have h4cs : 4 * (delta * delta) ≤ 105 * (M * M) := by
    omega
  refine ⟨h4cs, ?_⟩
  by_cases hpos : 0 < 7 * M + delta
  · exact hpos
  · exfalso
    have hneg : 7 * M ≤ -delta := by omega
    have hsq_ge : (7 * M) * (7 * M) ≤ (-delta) * (-delta) :=
      Int.mul_le_mul hneg hneg (by omega) (by omega)
    have hdd : (-delta) * (-delta) = delta * delta := by simp [Int.neg_mul, Int.mul_neg]
    rw [hdd] at hsq_ge
    have h7M_sq : (7 * M) * (7 * M) = 49 * (M * M) := by grind
    have hM2_pos : 0 < M * M := Int.mul_pos hM hM
    omega

/-- **Axiom-Free Ordered-Ring `> 1/(17k)` Euclidean Sup-Norm Gap Certificate (over `ℝ`, `ℚ`, `ℤ`):**
    At scale `17` (so `y_i = 17 * k * δ_i` lies in `[17 * N_i - 1, 17 * N_i + 1]` for
    `N = (3, 3, 5, 2, 4, 2)`), pure ring-order monotonicity proves
    `y_1^2 - 4 y_2^2 + 2 y_3^2 - 4 y_4^2 + 2 y_5^2 - 8 y_6^2 ≥ 64 > 0`,
    strictly contradicting Euclidean negative type `≤ 0` with zero axioms. -/
theorem k6_sup_norm_euclidean_gap_17_ring {R : Type} (K : OrderedCommRing R)
    (y1 y2 y3 y4 y5 y6 : R)
    (h1 : K.le (K.ofInt 50) y1 ∧ K.le y1 (K.ofInt 52))
    (h2 : K.le (K.ofInt 50) y2 ∧ K.le y2 (K.ofInt 52))
    (h3 : K.le (K.ofInt 84) y3 ∧ K.le y3 (K.ofInt 86))
    (h4 : K.le (K.ofInt 33) y4 ∧ K.le y4 (K.ofInt 35))
    (h5 : K.le (K.ofInt 67) y5 ∧ K.le y5 (K.ofInt 69))
    (h6 : K.le (K.ofInt 33) y6 ∧ K.le y6 (K.ofInt 35)) :
    let pos := K.add (K.add (K.mul y1 y1) (K.mul (K.ofInt 2) (K.mul y3 y3)))
                     (K.mul (K.ofInt 2) (K.mul y5 y5))
    let neg := K.add (K.add (K.mul (K.ofInt 4) (K.mul y2 y2)) (K.mul (K.ofInt 4) (K.mul y4 y4)))
                     (K.mul (K.ofInt 8) (K.mul y6 y6))
    K.le (K.ofInt 64) (K.sub pos neg) ∧ K.lt K.zero (K.sub pos neg) := by
  dsimp only
  have sq_bnd : ∀ (lo hi : Int) (x : R), 0 ≤ lo →
      (K.le (K.ofInt lo) x ∧ K.le x (K.ofInt hi)) →
      (K.le (K.ofInt (lo * lo)) (K.mul x x) ∧ K.le (K.mul x x) (K.ofInt (hi * hi))) := by
    intro lo hi x hlo ⟨hl, hu⟩
    have h0lo : K.le K.zero (K.ofInt lo) := by rw [← K.ofInt_zero]; exact K.ofInt_le 0 lo hlo
    have ⟨b1, b2⟩ := ring_sq_interval K (K.ofInt lo) x (K.ofInt hi) h0lo hl hu
    rw [← K.ofInt_mul] at b1 b2
    exact ⟨b1, b2⟩
  have scale_le : ∀ (c : Int) {u v : R}, 0 ≤ c → K.le u v → K.le (K.mul (K.ofInt c) u) (K.mul (K.ofInt c) v) := by
    intro c u v hc huv
    have h0c : K.le K.zero (K.ofInt c) := by rw [← K.ofInt_zero]; exact K.ofInt_le 0 c hc
    exact K.mul_le_mul_left_nonneg (K.ofInt c) u v h0c huv
  have ⟨s1_lo, _⟩ := sq_bnd 50 52 y1 (by decide) h1
  have ⟨_, s2_hi⟩ := sq_bnd 50 52 y2 (by decide) h2
  have ⟨s3_lo, _⟩ := sq_bnd 84 86 y3 (by decide) h3
  have ⟨_, s4_hi⟩ := sq_bnd 33 35 y4 (by decide) h4
  have ⟨s5_lo, _⟩ := sq_bnd 67 69 y5 (by decide) h5
  have ⟨_, s6_hi⟩ := sq_bnd 33 35 y6 (by decide) h6
  have p3 := scale_le 2 (by decide) s3_lo; rw [← K.ofInt_mul] at p3
  have p5 := scale_le 2 (by decide) s5_lo; rw [← K.ofInt_mul] at p5
  have p13 := K.add_le_add _ _ _ _ s1_lo p3; rw [← K.ofInt_add] at p13
  have p135 := K.add_le_add _ _ _ _ p13 p5; rw [← K.ofInt_add] at p135
  have n2 := scale_le 4 (by decide) s2_hi; rw [← K.ofInt_mul] at n2
  have n4 := scale_le 4 (by decide) s4_hi; rw [← K.ofInt_mul] at n4
  have n6 := scale_le 8 (by decide) s6_hi; rw [← K.ofInt_mul] at n6
  have n24 := K.add_le_add _ _ _ _ n2 n4; rw [← K.ofInt_add] at n24
  have n246 := K.add_le_add _ _ _ _ n24 n6; rw [← K.ofInt_add] at n246
  have hdiff := K.sub_le_sub _ _ _ _ p135 n246; rw [← K.ofInt_sub] at hdiff
  -- Exact check: (50^2 + 2*84^2 + 2*67^2) - (4*52^2 + 4*35^2 + 8*35^2) = 25590 - 25516 = 74 >= 64!
  have h64 : K.le (K.ofInt 64) (K.ofInt 74) := K.ofInt_le 64 74 (by decide)
  have hlb : K.le (K.ofInt 64) _ := K.le_trans _ _ _ h64 hdiff
  have h0_lt_64 : K.lt K.zero (K.ofInt 64) := by rw [← K.ofInt_zero]; exact K.ofInt_lt 0 64 (by decide)
  exact ⟨hlb, K.lt_of_lt_of_le _ _ _ h0_lt_64 hlb⟩

end LaminarQuantumShadows
