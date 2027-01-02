module

public import LaminarQuantumShadows

/-!
# Guarded Axiom Audit (`Verify.lean`)

All 33 exported theorems and structure instances in `LaminarQuantumShadows` are audited via
`#guard_msgs in #print axioms` to confirm `0 sorry`, `0 native_decide` (`Lean.ofReduceBool` /
`Lean.trustCompiler` absent), and standard Lean 4 kernel axioms only (with 10 core structural
theorems depending on ZERO axioms).
-/

/-- info: 'LaminarQuantumShadows.closed_k_tour_ge_two_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.closed_k_tour_ge_two_width

/-- info: 'LaminarQuantumShadows.pathLen_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.pathLen_reverse

/-- info: 'LaminarQuantumShadows.two_tour_subtraction_cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.two_tour_subtraction_cancellation

/--
info: 'LaminarQuantumShadows.two_tour_eq_reduces_to_boundary_quartet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms LaminarQuantumShadows.two_tour_eq_reduces_to_boundary_quartet

/-- info: 'LaminarQuantumShadows.quartet_two_tour_exact_excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.quartet_two_tour_exact_excess

/-- info: 'LaminarQuantumShadows.quartet_two_tour_separation_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.quartet_two_tour_separation_gap

/-- info: 'LaminarQuantumShadows.no_strict_separation_of_two_tour_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.no_strict_separation_of_two_tour_eq

/--
info: 'LaminarQuantumShadows.affine_rank_one_radon_sign_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms LaminarQuantumShadows.affine_rank_one_radon_sign_obstruction

/-- info: 'LaminarQuantumShadows.intNormedSpace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.intNormedSpace

/-- info: 'LaminarQuantumShadows.not_on_segment_of_strict_triangle' does not depend on any axioms -/
#guard_msgs in #print axioms LaminarQuantumShadows.not_on_segment_of_strict_triangle

/-- info: 'LaminarQuantumShadows.radon_two_crossing_diagonals_impossible' does not depend on any axioms -/
#guard_msgs in #print axioms LaminarQuantumShadows.radon_two_crossing_diagonals_impossible

/-- info: 'LaminarQuantumShadows.path_tree_isometric_1d_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.path_tree_isometric_1d_embedding

/-- info: 'LaminarQuantumShadows.branched_quartet_not_1d_embeddable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.branched_quartet_not_1d_embeddable

/-- info: 'LaminarQuantumShadows.b4max_tours_and_strict_triangles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.b4max_tours_and_strict_triangles

/-- info: 'LaminarQuantumShadows.b_shifted_quadratic_gadget_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.b_shifted_quadratic_gadget_identity

/-- info: 'LaminarQuantumShadows.b_shifted_zero_shadow_edge_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.b_shifted_zero_shadow_edge_invariant

/-- info: 'LaminarQuantumShadows.intOrderedCommRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.intOrderedCommRing

/-- info: 'LaminarQuantumShadows.b_shifted_half_int_rounding_separates_ring' does not depend on any axioms -/
#guard_msgs in #print axioms LaminarQuantumShadows.b_shifted_half_int_rounding_separates_ring

/-- info: 'LaminarQuantumShadows.b_shifted_half_int_rounding_separates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.b_shifted_half_int_rounding_separates

/-- info: 'LaminarQuantumShadows.bbr_one_tenth_dual_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.bbr_one_tenth_dual_certificate

/-- info: 'LaminarQuantumShadows.bbr_cauchy_schwarz_euclidean_separation_320_ring' does not depend on any axioms -/
#guard_msgs in #print axioms LaminarQuantumShadows.bbr_cauchy_schwarz_euclidean_separation_320_ring

/--
info: 'LaminarQuantumShadows.bbr_cauchy_schwarz_euclidean_separation_320' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms LaminarQuantumShadows.bbr_cauchy_schwarz_euclidean_separation_320

/-- info: 'LaminarQuantumShadows.bbr_explicit_separating_pair_m_2_pow_25' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in #print axioms LaminarQuantumShadows.bbr_explicit_separating_pair_m_2_pow_25

/-- info: 'LaminarQuantumShadows.adapted_complement_two_sided_factorization' does not depend on any axioms -/
#guard_msgs in #print axioms LaminarQuantumShadows.adapted_complement_two_sided_factorization

/-- info: 'LaminarQuantumShadows.adapted_projector_and_complement_preserve_image' does not depend on any axioms -/
#guard_msgs in #print axioms LaminarQuantumShadows.adapted_projector_and_complement_preserve_image

/-- info: 'LaminarQuantumShadows.adapted_postorder_telescoping_and_annihilation' does not depend on any axioms -/
#guard_msgs in #print axioms LaminarQuantumShadows.adapted_postorder_telescoping_and_annihilation

/-- info: 'LaminarQuantumShadows.laminar_norm_bound_induction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.laminar_norm_bound_induction

/--
info: 'LaminarQuantumShadows.nested_2x2x3x3_adapted_vs_unadapted_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms LaminarQuantumShadows.nested_2x2x3x3_adapted_vs_unadapted_witness

/-- info: 'LaminarQuantumShadows.saturated_path_prefix_telescoping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.saturated_path_prefix_telescoping

/-- info: 'LaminarQuantumShadows.three_nested_chain_no_disjoint_orient' does not depend on any axioms -/
#guard_msgs in #print axioms LaminarQuantumShadows.three_nested_chain_no_disjoint_orient

/-- info: 'LaminarQuantumShadows.k6_m3k_constants_and_six_leg_witness' does not depend on any axioms -/
#guard_msgs in #print axioms LaminarQuantumShadows.k6_m3k_constants_and_six_leg_witness

/-- info: 'LaminarQuantumShadows.k6_cauchy_schwarz_m3k_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms LaminarQuantumShadows.k6_cauchy_schwarz_m3k_positive

/-- info: 'LaminarQuantumShadows.k6_sup_norm_euclidean_gap_17_ring' does not depend on any axioms -/
#guard_msgs in #print axioms LaminarQuantumShadows.k6_sup_norm_euclidean_gap_17_ring
