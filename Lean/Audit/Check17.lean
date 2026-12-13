import Audit.Check16

open BallDensity
open scoped ContDiff

example (l : ℝ) (hl : densityParam l) (h : Realizes l) : CrossingOrder l :=
  crossing_of_realization l hl h

#print axioms BallDensity.contact_geometry
#print axioms BallDensity.circularSegment_area
#print axioms BallDensity.representativeB_iff
#print axioms BallDensity.representativeC_iff
#print axioms BallDensity.Finish.C099
#print axioms BallDensity.C_arcAngles
#print axioms BallDensity.Finish.circlePoint_chord_distance
#print axioms BallDensity.Finish.circlePoint_sphere_h1_exact
#print axioms BallDensity.Finish.closedSweep_h1_exact_le_pi
#print axioms BallDensity.Finish.C116
#print axioms BallDensity.Finish.C117
#print axioms BallDensity.beta_radius_antiEquiv
#print axioms BallDensity.angleC_inverse
#print axioms BallDensity.Finish.C125
#print axioms BallDensity.Finish.C126
#print axioms BallDensity.Finish.C128
#print axioms BallDensity.Finish.C130
#print axioms BallDensity.radius_derivatives
#print axioms BallDensity.perim_deriv_bounds
#print axioms BallDensity.radius_strictMono
#print axioms BallDensity.area_radius_equiv
#print axioms BallDensity.perimeter_radius_equiv
#print axioms BallDensity.profile_area_inverses
#print axioms BallDensity.area_inverse_smooth
#print axioms BallDensity.sameRadius_gap
#print axioms BallDensity.perim_inverse_eq
#print axioms BallDensity.perimeter_inverse_regular
#print axioms BallDensity.radius_order
#print axioms BallDensity.common_area_regular
#print axioms BallDensity.commonAreaDiff_deriv
#print axioms BallDensity.G_strictAnti
#print axioms BallDensity.sign_transport
#print axioms BallDensity.perimC_sq_gt
#print axioms BallDensity.G_lower_pos
#print axioms BallDensity.G_deriv_uniform
#print axioms BallDensity.G_affine_upper
#print axioms BallDensity.G_tendsto_atBot
#print axioms BallDensity.unique_perimeter_zero
#print axioms BallDensity.scalar_crossing
#print axioms BallDensity.scalar_order
#print axioms BallDensity.crossing_of_realization
#print axioms BallDensity.lemma_four_of_realization
#print axioms BallDensity.analytic_joint_smooth
#print axioms BallDensity.areaInverse_joint_smooth
#print axioms BallDensity.local_area_inverse_gluing
#print axioms BallDensity.perimeter_at_area_inverse_joint_smooth
#print axioms BallDensity.C159_implies_C216
#print axioms BallDensity.persistence_of_order
#print axioms BallDensity.minimizer_iff_compare
#print axioms BallDensity.functionals_ae_congr
#print axioms BallDensity.unit_disk_rigidity
#print axioms BallDensity.cmv_exhaust_orbits
