import LaminarQuantumShadows

/-!
# Axiom Audit (`Verify.lean`)

Prints `#print axioms` on every exported theorem in `LaminarQuantumShadows` to confirm
`0 sorry`, `0 native_decide` (`Lean.ofReduceBool` / `Lean.trustCompiler` absent), and standard
Lean 4 kernel axioms only (with `radon_two_crossing_diagonals_impossible` completely axiom-free).
-/

#print axioms LaminarQuantumShadows.closed_k_tour_ge_two_width
#print axioms LaminarQuantumShadows.pathLen_reverse
#print axioms LaminarQuantumShadows.two_tour_subtraction_cancellation
#print axioms LaminarQuantumShadows.two_tour_eq_reduces_to_boundary_quartet
#print axioms LaminarQuantumShadows.quartet_two_tour_exact_excess
#print axioms LaminarQuantumShadows.quartet_two_tour_separation_gap
#print axioms LaminarQuantumShadows.no_strict_separation_of_two_tour_eq
#print axioms LaminarQuantumShadows.affine_rank_one_radon_sign_obstruction
#print axioms LaminarQuantumShadows.intNormedSpace
#print axioms LaminarQuantumShadows.not_on_segment_of_strict_triangle
#print axioms LaminarQuantumShadows.radon_two_crossing_diagonals_impossible
#print axioms LaminarQuantumShadows.path_tree_isometric_1d_embedding
#print axioms LaminarQuantumShadows.branched_quartet_not_1d_embeddable
#print axioms LaminarQuantumShadows.b4max_tours_and_strict_triangles
#print axioms LaminarQuantumShadows.b_shifted_quadratic_gadget_identity
#print axioms LaminarQuantumShadows.b_shifted_half_int_rounding_separates
#print axioms LaminarQuantumShadows.bbr_one_tenth_dual_certificate
#print axioms LaminarQuantumShadows.bbr_cauchy_schwarz_euclidean_separation_320
#print axioms LaminarQuantumShadows.bbr_explicit_separating_pair_m_2_pow_25
