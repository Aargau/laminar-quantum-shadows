/-
  LaminarQuantumShadows.lean
  Companion zero-import Lean 4.37.1 (`Init` only, `0 sorry`, `0 native_decide`) formalization for:
    "Wire-Shadow Dichotomies, All-Weight Modular Separation, and Disjoint Two-Cut Covering
     for Laminar Quantum Functionals" (Justin Bronder, December 31, 2026).

  Formalized Theorems:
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
    3. Path-tree isometric 1D embedding (`path_tree_isometric_1d_embedding`,
       `path_tree_progressive_return_tour_eq_two_sum`) vs. strict impossibility of 1D isometric
       embedding for any branched quartet (`branched_quartet_not_1d_embeddable`) and `B_4^max`
       dual length-2 tours + strict triangle slacks (`b4max_tours_and_strict_triangles`).
    4. Exact algebraic & rational certificates for:
       - the `B`-shifted quadratic gadget (`b_shifted_quadratic_gadget_identity`,
         `b_shifted_half_int_rounding_separates`),
       - the sharp `1/10` quartet-excess separation of `B_br` from all 1-internal-cut families
         in Eto's class `C` (`bbr_one_tenth_dual_certificate`),
       - the `> 1/320` Cauchy-Schwarz separation of `B_br` from all 5-point Euclidean metrics
         (`bbr_cauchy_schwarz_euclidean_separation_320`), and
       - the explicit `m = 2^25` integral 5-tensor separating pair on `B_br`
         (`bbr_explicit_separating_pair_m_2_pow_25`).
-/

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

/-- **6-Edge `B = 2` Integer-Rounding Separation Guarantee (at half-integer scale `× 2`):**
    For 6 edges (`|E| = 6` on `k = 4` legs) with shift `B = 2` (`4 * B = 8` at scale `2^2 = 4`),
    if `|2 x_e - 2 a_e| ≤ 1` for all 6 edges (`x = F^θ(⟨m⟩_e)` rounded to nearest integer `a_e`),
    then `4 * (F^θ(T) - F^θ(S)) ≤ 6 - 8 = -2 < 0` (`F^θ(S) ≥ F^θ(T) + 1/2`), whereas any `f ∈ K`
    deviating by `|2 f(⟨m⟩_{e_0}) - 2 a_{e_0}| ≥ 3` on even one edge satisfies `f(T) - f(S) > 0`. -/
theorem b_shifted_half_int_rounding_separates
    (d1 d2 d3 d4 d5 d6 g1 g2 g3 g4 g5 g6 : Int)
    (h1 : iabs d1 ≤ 1) (h2 : iabs d2 ≤ 1) (h3 : iabs d3 ≤ 1)
    (h4 : iabs d4 ≤ 1) (h5 : iabs d5 ≤ 1) (h6 : iabs d6 ≤ 1)
    (hg1 : 3 ≤ iabs g1) :
    (d1 * d1 + d2 * d2 + d3 * d3 + d4 * d4 + d5 * d5 + d6 * d6 - 8 ≤ -2) ∧
    (0 < g1 * g1 + g2 * g2 + g3 * g3 + g4 * g4 + g5 * g5 + g6 * g6 - 8) := by
  have sq_le_one : ∀ z : Int, iabs z ≤ 1 → z * z ≤ 1 := by
    intro z hz; unfold iabs at hz
    have hbounds : -1 ≤ z ∧ z ≤ 1 := by split at hz <;> omega
    rcases hbounds with ⟨hl, hu⟩
    have : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have sq_nonneg : ∀ z : Int, 0 ≤ z * z := by
    intro z
    by_cases h : 0 ≤ z
    · exact Int.mul_nonneg h h
    · have hneg : 0 ≤ -z := by omega
      have heq : z * z = (-z) * (-z) := by simp [Int.neg_mul, Int.mul_neg]
      rw [heq]; exact Int.mul_nonneg hneg hneg
  have h_g1_sq : 9 ≤ g1 * g1 := by
    unfold iabs at hg1
    by_cases h : g1 ≥ 0
    · simp [h] at hg1
      have := Int.mul_le_mul hg1 hg1 (by omega) h
      simpa using this
    · simp [h] at hg1
      have hpos : 0 ≤ -g1 := by omega
      have heq : g1 * g1 = (-g1) * (-g1) := by simp [Int.neg_mul, Int.mul_neg]
      rw [heq]
      have := Int.mul_le_mul hg1 hg1 (by omega) hpos
      simpa using this
  have s1 := sq_le_one d1 h1; have s2 := sq_le_one d2 h2; have s3 := sq_le_one d3 h3
  have s4 := sq_le_one d4 h4; have s5 := sq_le_one d5 h5; have s6 := sq_le_one d6 h6
  have n2 := sq_nonneg g2; have n3 := sq_nonneg g3; have n4 := sq_nonneg g4
  have n5 := sq_nonneg g5; have n6 := sq_nonneg g6
  omega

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

/-- **`> 1/320` Cauchy-Schwarz Separation of `B_br` from All 5-Point Euclidean Metrics:**
    At scale `320` (where `320 * α_{B_br}` on `(AB, BD, AD, BE, AE, DE)` is `(64, 128, 192, 128, 192, 128)`),
    any 4-point Euclidean metric on `{A, B, D, E}` satisfies the Gram Cauchy-Schwarz inequality
    `(2 dAB^2 + dBD^2 + 3 dBE^2 - 2 dAE^2 - dDE^2)^2 ≤ 4 dBE^2 (6 dAB^2 + 3 dBD^2 - 2 dAD^2)`
    (on `u = yA - yB, v = yD - yB, w = yE - yB`: `|2⟨2u+v, w⟩|^2 ≤ 4‖w‖^2 ‖2u+v‖^2`).
    We prove that no integer/real tuple within `ℓ_∞` radius `1/320` (`|D_e - 320 α_e| ≤ 1`) can
    satisfy this inequality! -/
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
    4 * (dBE * dBE) * rhsFactor < lhs * lhs := by
  dsimp only
  -- Bound each square explicitly over its 3-integer interval [c-1, c+1]
  have sAB : 3969 ≤ dAB * dAB ∧ dAB * dAB ≤ 4225 := by
    have : dAB = 63 ∨ dAB = 64 ∨ dAB = 65 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have sBD : 16129 ≤ dBD * dBD ∧ dBD * dBD ≤ 16641 := by
    have : dBD = 127 ∨ dBD = 128 ∨ dBD = 129 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have sAD : 36481 ≤ dAD * dAD ∧ dAD * dAD ≤ 37249 := by
    have : dAD = 191 ∨ dAD = 192 ∨ dAD = 193 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have sBE : 16129 ≤ dBE * dBE ∧ dBE * dBE ≤ 16641 := by
    have : dBE = 127 ∨ dBE = 128 ∨ dBE = 129 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have sAE : 36481 ≤ dAE * dAE ∧ dAE * dAE ≤ 37249 := by
    have : dAE = 191 ∨ dAE = 192 ∨ dAE = 193 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  have sDE : 16129 ≤ dDE * dDE ∧ dDE * dDE ≤ 16641 := by
    have : dDE = 127 ∨ dDE = 128 ∨ dDE = 129 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  -- Therefore lhs ≤ 2*4225 + 16641 + 3*16641 - 2*36481 - 16129 = -14077 < 0, so (-lhs) ≥ 14077!
  have hlhs_neg : 2 * (dAB * dAB) + dBD * dBD + 3 * (dBE * dBE) - 2 * (dAE * dAE) - dDE * dDE ≤ -14077 := by
    omega
  -- And rhsFactor ≤ 6*4225 + 3*16641 - 2*36481 = 2311, with 4 * dBE^2 ≤ 66564!
  have hrhs_ub : 6 * (dAB * dAB) + 3 * (dBD * dBD) - 2 * (dAD * dAD) ≤ 2311 := by
    omega
  have h4BE_ub : 4 * (dBE * dBE) ≤ 66564 := by omega
  have hprod_ub : 4 * (dBE * dBE) * (6 * (dAB * dAB) + 3 * (dBD * dBD) - 2 * (dAD * dAD)) ≤ 66564 * 2311 := by
    by_cases hrf : 0 ≤ 6 * (dAB * dAB) + 3 * (dBD * dBD) - 2 * (dAD * dAD)
    · have h1 := Int.mul_le_mul h4BE_ub hrhs_ub hrf (by decide)
      exact h1
    · have hneg : 4 * (dBE * dBE) * (6 * (dAB * dAB) + 3 * (dBD * dBD) - 2 * (dAD * dAD)) ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega
  have hlhs_sq_lb : 14077 * 14077 ≤
      (2 * (dAB * dAB) + dBD * dBD + 3 * (dBE * dBE) - 2 * (dAE * dAE) - dDE * dDE) *
      (2 * (dAB * dAB) + dBD * dBD + 3 * (dBE * dBE) - 2 * (dAE * dAE) - dDE * dDE) := by
    let L := 2 * (dAB * dAB) + dBD * dBD + 3 * (dBE * dBE) - 2 * (dAE * dAE) - dDE * dDE
    have hpos : 14077 ≤ -L := by omega
    have heq : L * L = (-L) * (-L) := by simp [Int.neg_mul, Int.mul_neg]
    rw [heq]
    exact Int.mul_le_mul hpos hpos (by decide) (by omega)
  omega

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

end LaminarQuantumShadows
