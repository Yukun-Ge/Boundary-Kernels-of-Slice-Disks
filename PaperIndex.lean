import BoundaryKernels

/-!
Index of the formal statements in paper order. This file is a client of the
checked library. It adds no mathematical declarations. Comments specify the
scope of each comparison and are not proofs of correspondence.
-/
set_option pp.universes false

-- 1.1 thm:alex
-- Marked group maps. See Section H onward for the half-space result. See M onwards for disk recognition in the ball. Floer identification remains external.
#eval IO.println "\n1.1 thm:alex | Marked group maps. See Section H onward for the half-space result. See M onwards for disk recognition in the ball. Floer identification remains external."
#check BK.Rational.theorem_1_1
#print axioms BK.Rational.theorem_1_1
#check BK.Rational.from_augmentation
#print axioms BK.Rational.from_augmentation
#check BK.Rational.choose
#print axioms BK.Rational.choose
#check BK.Rational.integral
#print axioms BK.Rational.integral
#check BK.Aff.no_onto
#print axioms BK.Aff.no_onto

-- 1.2 cor:61
-- Open application. No instantiation of the indicated ribbon disks or their Seifert data.
#eval IO.println "\n1.2 cor:61 | Open application. No instantiation of the indicated ribbon disks or their Seifert data."

-- 1.3 thm:prod
-- Group family. Unboundedness is explicit for the trefoil model. General knots need geometric input.
#eval IO.println "\n1.3 thm:prod | Group family. Unboundedness is explicit for the trefoil model. General knots need geometric input."
#check BK.Prescribe.theorem_1_3
#print axioms BK.Prescribe.theorem_1_3
#check BK.Square.Modular.infinite
#print axioms BK.Square.Modular.infinite
#check BK.Square.Modular.unbounded_T
#print axioms BK.Square.Modular.unbounded_T

-- 2.1 lem:geometry
-- Given compatible covers, collars and attaching homotopy. Does not assert that every movie supplies them.
#eval IO.println "\n2.1 lem:geometry | Given compatible covers, collars and attaching homotopy. Does not assert that every movie supplies them."
#check BK.Geo.Grid.general_cover
#print axioms BK.Geo.Grid.general_cover
#check BK.Geo.Grid.general_kernel
#print axioms BK.Geo.Grid.general_kernel
#check BK.Geo.Grid.Step.determines
#print axioms BK.Geo.Grid.Step.determines
#check BK.Geo.Grid.Joint.bijective
#print axioms BK.Geo.Grid.Joint.bijective
#check BK.Geo.Grid.ordered_word
#print axioms BK.Geo.Grid.ordered_word
#check BK.Geo.Grid.boundary_word
#print axioms BK.Geo.Grid.boundary_word

-- 2.2 lem:embed
-- Both word forms at the group level.
#eval IO.println "\n2.2 lem:embed | Both word forms at the group level."
#check BK.Attach.injective
#print axioms BK.Attach.injective
#check BK.Forward.injective
#print axioms BK.Forward.injective
#check BK.Attach.kernel
#print axioms BK.Attach.kernel
#check BK.Forward.kernel
#print axioms BK.Forward.kernel

-- 3.1 lem:lk
-- Invariance under group stabilization. Passage from arbitrary locally flat local knotting remains open.
#eval IO.println "\n3.1 lem:lk | Invariance under group stabilization. Passage from arbitrary locally flat local knotting remains open."
#check BK.StableIso.count
#print axioms BK.StableIso.count
#check BK.StableIso.least
#print axioms BK.StableIso.least
#check BK.Geo.Grid.Result.on_complements
#print axioms BK.Geo.Grid.Result.on_complements

-- 3.2 lem:solv
-- Word evaluation criterion with the displayed depth hypothesis.
#eval IO.println "\n3.2 lem:solv | Word evaluation criterion with the displayed depth hypothesis."
#check BK.Derived.band_bijective
#print axioms BK.Derived.band_bijective
#check BK.Attach.restriction_bijective
#print axioms BK.Attach.restriction_bijective

-- 3.3 prop:s4
-- Concrete commutator model. Does not include the smooth or Floer claims.
#eval IO.println "\n3.3 prop:s4 | Concrete commutator model. Does not include the smooth or Floer claims."
#check BK.Square.proposition_3_3
#print axioms BK.Square.proposition_3_3
#check BK.Square.defect4
#print axioms BK.Square.defect4

-- 4.1 lem:half
-- Conditional on the linear exactness, finite generation and duality data.
#eval IO.println "\n4.1 lem:half | Conditional on the linear exactness, finite generation and duality data."
#check BK.Rational.torsion
#print axioms BK.Rational.torsion
#check BK.Rational.half_input
#print axioms BK.Rational.half_input
#check BK.Aff.represents
#print axioms BK.Aff.represents
#check BK.Aff.kernel_universal
#print axioms BK.Aff.kernel_universal

-- 4.2 lem:inv
-- Algebraic split and semilinear invariance.
#eval IO.println "\n4.2 lem:inv | Algebraic split and semilinear invariance."
#check BK.Height.split
#print axioms BK.Height.split
#check BK.Height.separate
#print axioms BK.Height.separate
#check BK.Aff.stable_transfer
#print axioms BK.Aff.stable_transfer

-- 4.3 prop:height
-- Module presentation from the ordered group relation, and the exact levels.
#eval IO.println "\n4.3 prop:height | Module presentation from the ordered group relation, and the exact levels."
#check BK.Aff.attach
#print axioms BK.Aff.attach
#check BK.Aff.coefficients
#print axioms BK.Aff.coefficients
#check BK.Height.exact_max
#print axioms BK.Height.exact_max
#check BK.Height.levels
#print axioms BK.Height.levels

-- 4.4 ex:cyclic
-- Cyclic model and identification of the first word.
#eval IO.println "\n4.4 ex:cyclic | Cyclic model and identification of the first word."
#check BK.Rational.model
#print axioms BK.Rational.model
#check BK.Rational.cyclic
#print axioms BK.Rational.cyclic
#check BK.Rational.values
#print axioms BK.Rational.values
#check BK.Rational.marked_first
#print axioms BK.Rational.marked_first

-- 5.1 lem:interpolate
-- Simultaneous evaluation for simple targets.
#eval IO.println "\n5.1 lem:interpolate | Simultaneous evaluation for simple targets."
#check BK.Interp.simultaneous
#print axioms BK.Interp.simultaneous

-- 5.2 thm:prescribe
-- Algebraic prescription, plus transfer if the specified covers exist.
#eval IO.println "\n5.2 thm:prescribe | Algebraic prescription, plus transfer if the specified covers exist."
#check BK.Prescribe.theorem_5_2
#print axioms BK.Prescribe.theorem_5_2
#check BK.Geo.Grid.covered_prescription
#print axioms BK.Geo.Grid.covered_prescription

-- 5.3 lem:simple
-- Matrix groups and finite images. Requires the surgery representations in general.
#eval IO.println "\n5.3 lem:simple | Matrix groups and finite images. Requires the surgery representations in general."
#check BK.Filling.malcev
#print axioms BK.Filling.malcev
#check BK.Filling.linear_fillings
#print axioms BK.Filling.linear_fillings
#check BK.Filling.unbounded
#print axioms BK.Filling.unbounded

-- 6.1 prop:a5
-- Actual tree in the group model. The interpolation construction is checked separately.
#eval IO.println "\n6.1 prop:a5 | Actual tree in the group model. The interpolation construction is checked separately."
#check BK.Square.Tree.explicit_result
#print axioms BK.Square.Tree.explicit_result
#check BK.Square.Tree.orbit
#print axioms BK.Square.Tree.orbit
#check BK.Square.Tree.literal_count
#print axioms BK.Square.Tree.literal_count
#check BK.Small.literal_sixty
#print axioms BK.Small.literal_sixty
#check BK.Square.Triangle.sixty
#print axioms BK.Square.Triangle.sixty

-- 7 sec:scope
-- Least detecting orders and defects. No simultaneous assertion for all geometric and Floer columns.
#eval IO.println "\n7 sec:scope | Least detecting orders and defects. No simultaneous assertion for all geometric and Floer columns."
#check BK.Small.least6
#print axioms BK.Small.least6
#check BK.Square.defect3
#print axioms BK.Square.defect3
#check BK.Small.least24
#print axioms BK.Small.least24
#check BK.Square.defect4
#print axioms BK.Square.defect4
#check BK.Small.literal_sixty
#print axioms BK.Small.literal_sixty
#check BK.Small.table
#print axioms BK.Small.table


-- Release 5. The chart calculation and the additional marking equations are distinct.
set_option synthInstance.maxSize 512
#eval IO.println "\n2.1 | Embedded strip, literal product complements, reflected and capped space with chart meridians. Section F below discharges the two peripheral equations.\n"
#print BK.Geo.Fusion.Attached
#print BK.Geo.Fusion.Straight
#print BK.Geo.Split.Old
#print BK.Geo.Split.OnBand
#print BK.Geo.Split.Drawn
#print BK.Geo.Split.Pieces
#print BK.Geo.Split.Matches
#print BK.Geo.Split.actual
#print BK.Geo.Split.Computes
#print BK.Geo.Split.Same
#print BK.Geo.Cuff.Box
#print BK.Geo.Cut.body
#print BK.Geo.Split.finalMap
#check BK.Geo.Arc.prescribed
#print axioms BK.Geo.Arc.prescribed
#check BK.Geo.Fusion.realize
#print axioms BK.Geo.Fusion.realize
#check BK.Geo.Fusion.prescribed
#print axioms BK.Geo.Fusion.prescribed
#check BK.Geo.Tubular.install
#print axioms BK.Geo.Tubular.install
#check BK.Geo.Cut.join
#print axioms BK.Geo.Cut.join
#check BK.Geo.Cut.saddle
#print axioms BK.Geo.Cut.saddle
#check BK.Geo.Split.free_product
#print axioms BK.Geo.Split.free_product
#check BK.Geo.Split.unchanged
#print axioms BK.Geo.Split.unchanged
#check BK.Geo.Split.formula
#print axioms BK.Geo.Split.formula
#check BK.Geo.Split.event
#print axioms BK.Geo.Split.event
#check BK.Geo.Split.free_trace
#print axioms BK.Geo.Split.free_trace
#check BK.Geo.Cuff.cycles
#print axioms BK.Geo.Cuff.cycles
#check BK.Geo.Cuff.Box.handle
#print axioms BK.Geo.Cuff.Box.handle
#check BK.Geo.Cuff.Box.ends
#print axioms BK.Geo.Cuff.Box.ends
#check BK.Geo.Split.box_of_band
#print axioms BK.Geo.Split.box_of_band
#check BK.Geo.Split.crossing
#print axioms BK.Geo.Split.crossing
#check BK.Geo.Split.upper_onto
#print axioms BK.Geo.Split.upper_onto
#check BK.Geo.Split.mirrored
#print axioms BK.Geo.Split.mirrored
#check BK.Geo.Split.capped
#print axioms BK.Geo.Split.capped
#check BK.Geo.Split.geometric
#print axioms BK.Geo.Split.geometric
#check BK.Geo.Split.all_words
#print axioms BK.Geo.Split.all_words
#check BK.Geo.Split.axis_example
#print axioms BK.Geo.Split.axis_example
#eval IO.println "\nThe next auxiliary results require Matches. See both_ends and product_model below.\n"
#check BK.Geo.Split.fixed_ends
#print axioms BK.Geo.Split.fixed_ends
#check BK.Geo.Split.test_word
#print axioms BK.Geo.Split.test_word
#check BK.Geo.Split.test_family
#print axioms BK.Geo.Split.test_family
#eval IO.println "\nCell attachment comparison only. These statements do not identify a disk exterior.\n"
#check BK.Geo.Bridge.realize
#print axioms BK.Geo.Bridge.realize
#check BK.Geo.Split.realize
#print axioms BK.Geo.Split.realize
#check BK.Geo.Split.prescription
#print axioms BK.Geo.Split.prescription
#check BK.Geo.Split.family
#print axioms BK.Geo.Split.family
#check BK.Geo.Split.tower
#print axioms BK.Geo.Split.tower

-- 6.0.0, Sections F and G. Read definitions before using the conclusions.
#eval IO.println "\n2.1 | Same strip, based meridians, unslit boundary and quadratic events. The edges still have corners.\n"
#print BK.Geo.Fusion.Flat
#print BK.Geo.Fusion.FixedStrip
#print BK.Geo.Tubular.SmoothBox
#print BK.Geo.Split.Ends.Room
#print BK.Geo.Split.Ends.triangle
#print BK.Geo.Split.Ends.oldTriangle
#print BK.Geo.Split.meridian
#print BK.Geo.Split.peripheral
#print BK.Geo.Split.Marked
#print BK.Geo.Split.Realized
#print BK.Geo.Timing.tilted
#print BK.Geo.Timing.Shape
#print BK.Geo.Timing.NormalForm
#print BK.Geo.Timing.finalArrow
#print BK.Geo.Split.graphEnd
#print BK.Geo.Split.GraphModel
#print BK.Geo.Split.OrderedModel
#print BK.Geo.Split.Chosen
#check BK.Geo.Fusion.Flat.speed
#print axioms BK.Geo.Fusion.Flat.speed
#check BK.Geo.Fusion.window_cut
#print axioms BK.Geo.Fusion.window_cut
#check BK.Geo.Fusion.relative_flat
#print axioms BK.Geo.Fusion.relative_flat
#check BK.Geo.Fusion.realize_flat
#print axioms BK.Geo.Fusion.realize_flat
#check BK.Geo.Tubular.install_controlled
#print axioms BK.Geo.Tubular.install_controlled
#check BK.Geo.Tubular.smooth_tile
#print axioms BK.Geo.Tubular.smooth_tile
#check BK.Geo.Split.Ends.unique
#print axioms BK.Geo.Split.Ends.unique
#check BK.Geo.Split.Ends.wings
#print axioms BK.Geo.Split.Ends.wings
#check BK.Geo.Split.Ends.controlled_draw
#print axioms BK.Geo.Split.Ends.controlled_draw
#check BK.Geo.Split.Ends.smallLoop_eq
#print axioms BK.Geo.Split.Ends.smallLoop_eq
#check BK.Geo.Split.Ends.room
#print axioms BK.Geo.Split.Ends.room
#check BK.Geo.Split.Ends.new_map
#print axioms BK.Geo.Split.Ends.new_map
#check BK.Geo.Split.Ends.old_map
#print axioms BK.Geo.Split.Ends.old_map
#check BK.Geo.Split.Ends.compare_loops
#print axioms BK.Geo.Split.Ends.compare_loops
#check BK.Geo.Split.Ends.match_end
#print axioms BK.Geo.Split.Ends.match_end
#check BK.Geo.Split.both_ends
#print axioms BK.Geo.Split.both_ends
#check BK.Geo.Split.draw_marked
#print axioms BK.Geo.Split.draw_marked
#check BK.Geo.Split.marked_geometry
#print axioms BK.Geo.Split.marked_geometry
#check BK.Geo.Split.all_marked
#print axioms BK.Geo.Split.all_marked
#check BK.Geo.Split.axis_marked
#print axioms BK.Geo.Split.axis_marked
#check BK.Geo.Split.Ends.Axis.once
#print axioms BK.Geo.Split.Ends.Axis.once
#check BK.Geo.Split.Ends.unit_winding
#print axioms BK.Geo.Split.Ends.unit_winding
#check BK.Geo.Split.axis_generator
#print axioms BK.Geo.Split.axis_generator
#check BK.Geo.Split.axis_meridian
#print axioms BK.Geo.Split.axis_meridian
#check BK.Geo.Split.whisker
#print axioms BK.Geo.Split.whisker
#check BK.Geo.Split.conjugate
#print axioms BK.Geo.Split.conjugate
#check BK.Geo.Split.unslit_rel
#print axioms BK.Geo.Split.unslit_rel
#check BK.Geo.Split.every_cap
#print axioms BK.Geo.Split.every_cap
#check BK.Geo.Split.simultaneous
#print axioms BK.Geo.Split.simultaneous
#check BK.Geo.Timing.before
#print axioms BK.Geo.Timing.before
#check BK.Geo.Timing.after
#print axioms BK.Geo.Timing.after
#check BK.Geo.Timing.compare
#print axioms BK.Geo.Timing.compare
#check BK.Geo.Timing.bottom
#print axioms BK.Geo.Timing.bottom
#check BK.Geo.Timing.top
#print axioms BK.Geo.Timing.top
#check BK.Geo.Timing.critical
#print axioms BK.Geo.Timing.critical
#check BK.Geo.Timing.second
#print axioms BK.Geo.Timing.second
#check BK.Geo.Timing.nondegenerate
#print axioms BK.Geo.Timing.nondegenerate
#check BK.Geo.Timing.signature
#print axioms BK.Geo.Timing.signature
#check BK.Geo.Timing.born
#print axioms BK.Geo.Timing.born
#check BK.Geo.Timing.fusion
#print axioms BK.Geo.Timing.fusion
#check BK.Geo.Bridge.transport_L
#print axioms BK.Geo.Bridge.transport_L
#check BK.Geo.Bridge.transport_R
#print axioms BK.Geo.Bridge.transport_R
#check BK.Geo.Bridge.transport_seam
#print axioms BK.Geo.Bridge.transport_seam
#check BK.Geo.Timing.boundary_eq
#print axioms BK.Geo.Timing.boundary_eq
#check BK.Geo.Timing.compare_maps
#print axioms BK.Geo.Timing.compare_maps
#check BK.Geo.Timing.normal_form
#print axioms BK.Geo.Timing.normal_form
#check BK.Geo.Split.Realized.graph
#print axioms BK.Geo.Split.Realized.graph
#check BK.Geo.Split.quadratic
#print axioms BK.Geo.Split.quadratic
#check BK.Geo.Split.product_model
#print axioms BK.Geo.Split.product_model
#check BK.Geo.Split.specified
#print axioms BK.Geo.Split.specified
#check BK.Geo.Split.marked_ordered
#print axioms BK.Geo.Split.marked_ordered
#check BK.Geo.Split.marked_tower
#print axioms BK.Geo.Split.marked_tower
#check BK.Geo.Split.marked_word
#print axioms BK.Geo.Split.marked_word
#check BK.Geo.Split.marked_prescription
#print axioms BK.Geo.Split.marked_prescription
#check BK.Geo.Split.marked_family
#print axioms BK.Geo.Split.marked_family

-- Release 7. Compare the two ends first. The free face is at time zero.
#eval IO.println "\nFree face, smoothing, physical complement and applications (release 7)"
#check BK.Geo.Bridge.flat_route
#print axioms BK.Geo.Bridge.flat_route
#check BK.Geo.Bridge.opposite
#print axioms BK.Geo.Bridge.opposite
#check BK.Geo.Bridge.both_faces
#print axioms BK.Geo.Bridge.both_faces
#check BK.Geo.Split.boundary_path
#print axioms BK.Geo.Split.boundary_path
#check BK.Geo.Split.same_free
#print axioms BK.Geo.Split.same_free
#check BK.Geo.Round.continuous_shift
#print axioms BK.Geo.Round.continuous_shift
#check BK.Geo.Round.undo
#print axioms BK.Geo.Round.undo
#check BK.Geo.Round.zero_iff
#print axioms BK.Geo.Round.zero_iff
#check BK.Geo.Round.birth_between
#print axioms BK.Geo.Round.birth_between
#check BK.Geo.Round.fusion_between
#print axioms BK.Geo.Round.fusion_between
#check BK.Geo.Round.regular
#print axioms BK.Geo.Round.regular
#check BK.Geo.Round.level_critical
#print axioms BK.Geo.Round.level_critical
#check BK.Geo.Round.stationary
#print axioms BK.Geo.Round.stationary
#check BK.Geo.Round.central_graph
#print axioms BK.Geo.Round.central_graph
#check BK.Geo.Round.hessian
#print axioms BK.Geo.Round.hessian
#check BK.Geo.Round.signature
#print axioms BK.Geo.Round.signature
#check BK.Geo.Round.morse
#print axioms BK.Geo.Round.morse
#check BK.Geo.Round.lower_fixed
#print axioms BK.Geo.Round.lower_fixed
#check BK.Geo.Round.at_top
#print axioms BK.Geo.Round.at_top
#check BK.Geo.Round.based
#print axioms BK.Geo.Round.based
#check BK.Geo.Round.band_top
#print axioms BK.Geo.Round.band_top
#check BK.Geo.Round.birth_local
#print axioms BK.Geo.Round.birth_local
#check BK.Geo.Round.saddle_local
#print axioms BK.Geo.Round.saddle_local
#check BK.Geo.Round.avoid
#print axioms BK.Geo.Round.avoid
#check BK.Geo.Round.saddle_near
#print axioms BK.Geo.Round.saddle_near
#check BK.Geo.Round.unaltered
#print axioms BK.Geo.Round.unaltered
#check BK.Geo.Round.Stack.embedded
#print axioms BK.Geo.Round.Stack.embedded
#check BK.Geo.Round.mark₀
#print axioms BK.Geo.Round.mark₀
#check BK.Geo.Round.mark₃
#print axioms BK.Geo.Round.mark₃
#check BK.Geo.Round.zero_face
#print axioms BK.Geo.Round.zero_face
#check BK.Geo.Round.cap_face
#print axioms BK.Geo.Round.cap_face
#check BK.Geo.Round.whole_time
#print axioms BK.Geo.Round.whole_time
#check BK.Geo.Round.symmetry
#print axioms BK.Geo.Round.symmetry
#check BK.Geo.Round.slice₁
#print axioms BK.Geo.Round.slice₁
#check BK.Geo.Round.slice₂
#print axioms BK.Geo.Round.slice₂
#check BK.Geo.Round.slice₃
#print axioms BK.Geo.Round.slice₃
#check BK.Geo.Round.slice₄
#print axioms BK.Geo.Round.slice₄
#check BK.Geo.Round.collar₀
#print axioms BK.Geo.Round.collar₀
#check BK.Geo.Round.collar₁
#print axioms BK.Geo.Round.collar₁
#check BK.Geo.Round.collar₂
#print axioms BK.Geo.Round.collar₂
#check BK.Geo.Round.collar₃
#print axioms BK.Geo.Round.collar₃
#check BK.Geo.Round.birth_atlas
#print axioms BK.Geo.Round.birth_atlas
#check BK.Geo.Round.band_atlas
#print axioms BK.Geo.Round.band_atlas
#check BK.Geo.Round.frozen
#print axioms BK.Geo.Round.frozen
#check BK.Geo.Round.axisInput
#print axioms BK.Geo.Round.axisInput
#check BK.Geo.Round.cap_join
#print axioms BK.Geo.Round.cap_join
#check BK.Geo.Round.before_cap
#print axioms BK.Geo.Round.before_cap
#check BK.Geo.Round.after_cap
#print axioms BK.Geo.Round.after_cap
#check BK.Geo.Round.free_pointwise
#print axioms BK.Geo.Round.free_pointwise
#check BK.Geo.Round.exact_complement
#print axioms BK.Geo.Round.exact_complement
#check BK.Geo.Round.compact
#print axioms BK.Geo.Round.compact
#check BK.Geo.Round.attach_collared
#print axioms BK.Geo.Round.attach_collared
#check BK.Geo.Round.charts
#print axioms BK.Geo.Round.charts
#check BK.Geo.Round.choose_design
#print axioms BK.Geo.Round.choose_design
#check BK.Geo.Round.rounded_word
#print axioms BK.Geo.Round.rounded_word
#check BK.Geo.Round.all_words
#print axioms BK.Geo.Round.all_words
#check BK.Geo.Round.expanded
#print axioms BK.Geo.Round.expanded
#check BK.Geo.Round.axis_sample
#print axioms BK.Geo.Round.axis_sample
#check BK.Geo.Split.rounded_ordered
#print axioms BK.Geo.Split.rounded_ordered
#check BK.Geo.Split.rounded_tower
#print axioms BK.Geo.Split.rounded_tower
#check BK.Geo.Split.rounded_word
#print axioms BK.Geo.Split.rounded_word
#check BK.Geo.Split.rounded_prescription
#print axioms BK.Geo.Split.rounded_prescription
#check BK.Geo.Split.rounded_family
#print axioms BK.Geo.Split.rounded_family

-- Sections M through S. Geometry on the same designs as the group maps.
#check BK.Geo.Skin.descend
#print axioms BK.Geo.Skin.descend
#check BK.Geo.Skin.glue
#print axioms BK.Geo.Skin.glue
#check BK.Geo.Skin.Foot.attach
#print axioms BK.Geo.Skin.Foot.attach
#check BK.Geo.Skin.diskJoin
#print axioms BK.Geo.Skin.diskJoin
#check BK.Geo.Skin.markDisk
#print axioms BK.Geo.Skin.markDisk
#check BK.Geo.Skin.feet
#print axioms BK.Geo.Skin.feet
#check BK.Geo.Skin.Feet.relative
#print axioms BK.Geo.Skin.Feet.relative
#check BK.Geo.Skin.Feet.disk
#print axioms BK.Geo.Skin.Feet.disk
#check BK.Geo.Skin.Feet.pad
#print axioms BK.Geo.Skin.Feet.pad
#check BK.Geo.Skin.Feet.initial
#print axioms BK.Geo.Skin.Feet.initial
#check BK.Geo.Skin.cylindrical
#print axioms BK.Geo.Skin.cylindrical
#check BK.Geo.Skin.at_birth
#print axioms BK.Geo.Skin.at_birth
#check BK.Geo.Skin.at_surgery
#print axioms BK.Geo.Skin.at_surgery
#check BK.Geo.Skin.transport
#print axioms BK.Geo.Skin.transport
#check BK.Geo.Skin.annulus
#print axioms BK.Geo.Skin.annulus
#check BK.Geo.Skin.full
#print axioms BK.Geo.Skin.full
#check BK.Geo.Skin.union
#print axioms BK.Geo.Skin.union
#check BK.Geo.Skin.knot_homeo
#print axioms BK.Geo.Skin.knot_homeo
#check BK.Geo.Skin.annular_proof
#print axioms BK.Geo.Skin.annular_proof
#check BK.Geo.Skin.disk
#print axioms BK.Geo.Skin.disk
#check BK.Geo.Skin.paired
#print axioms BK.Geo.Skin.paired
#check BK.Geo.Skin.via_chart
#print axioms BK.Geo.Skin.via_chart
#check BK.Geo.Skin.regular_movie
#print axioms BK.Geo.Skin.regular_movie
#check BK.Geo.Skin.sealed_reg
#print axioms BK.Geo.Skin.sealed_reg
#check BK.Geo.Skin.front_reg
#print axioms BK.Geo.Skin.front_reg
#check BK.Geo.Skin.surface
#print axioms BK.Geo.Skin.surface
#check BK.Geo.Skin.half_space
#print axioms BK.Geo.Skin.half_space
#check BK.Geo.Skin.Ball.invol
#print axioms BK.Geo.Skin.Ball.invol
#check BK.Geo.Skin.Ball.bounds
#print axioms BK.Geo.Skin.Ball.bounds
#check BK.Geo.Skin.Ball.proper
#print axioms BK.Geo.Skin.Ball.proper
#check BK.Geo.Skin.Ball.ball_inside
#print axioms BK.Geo.Skin.Ball.ball_inside
#check BK.Geo.Skin.Ball.punctured
#print axioms BK.Geo.Skin.Ball.punctured
#check BK.Geo.Skin.Ball.add_point
#print axioms BK.Geo.Skin.Ball.add_point
#check BK.Geo.Skin.Ball.restore
#print axioms BK.Geo.Skin.Ball.restore
#check BK.Geo.Skin.Ball.trace_eq
#print axioms BK.Geo.Skin.Ball.trace_eq
#check BK.Geo.Skin.Ball.commutes
#print axioms BK.Geo.Skin.Ball.commutes
#check BK.Geo.Skin.Ball.rim_isom
#print axioms BK.Geo.Skin.Ball.rim_isom
#check BK.Geo.Skin.Ball.bulk_isom
#print axioms BK.Geo.Skin.Ball.bulk_isom
#check BK.Geo.Skin.Ball.body_pc
#print axioms BK.Geo.Skin.Ball.body_pc
#check BK.Geo.Skin.Ball.boundary_chart
#print axioms BK.Geo.Skin.Ball.boundary_chart
#check BK.Geo.Skin.Ball.neat
#print axioms BK.Geo.Skin.Ball.neat
#check BK.Geo.Skin.Ball.Seed.regular
#print axioms BK.Geo.Skin.Ball.Seed.regular
#check BK.Geo.Skin.Ball.Seed.built
#print axioms BK.Geo.Skin.Ball.Seed.built
#check BK.Geo.Skin.Ball.realization
#print axioms BK.Geo.Skin.Ball.realization
#check BK.Geo.Skin.Ball.Seed.kernels
#print axioms BK.Geo.Skin.Ball.Seed.kernels
#check BK.Geo.Skin.Ball.Seed.least
#print axioms BK.Geo.Skin.Ball.Seed.least
#check BK.Geo.Skin.Ball.Seed.separate
#print axioms BK.Geo.Skin.Ball.Seed.separate
#check BK.Geo.Skin.Ball.Seed.carries.stableIso
#print axioms BK.Geo.Skin.Ball.Seed.carries.stableIso
#check BK.Geo.Skin.Ball.prescription
#print axioms BK.Geo.Skin.Ball.prescription
#check BK.Geo.Skin.Ball.family
#print axioms BK.Geo.Skin.Ball.family
#check BK.Geo.Skin.Ball.tower
#print axioms BK.Geo.Skin.Ball.tower
#check BK.Geo.Skin.Example.old
#print axioms BK.Geo.Skin.Example.old
#check BK.Geo.Skin.Example.inside_core
#print axioms BK.Geo.Skin.Example.inside_core
#check BK.Geo.Skin.Example.continuous_choice
#print axioms BK.Geo.Skin.Example.continuous_choice
#check BK.Geo.Skin.Example.proper
#print axioms BK.Geo.Skin.Example.proper
#check BK.Geo.Skin.Example.pcO
#print axioms BK.Geo.Skin.Example.pcO
#check BK.Geo.Skin.Example.pcD
#print axioms BK.Geo.Skin.Example.pcD
#check BK.Geo.Skin.Example.straight
#print axioms BK.Geo.Skin.Example.straight
#check BK.Geo.Skin.Example.test
#print axioms BK.Geo.Skin.Example.test
#check BK.Geo.Skin.Ball.preserve
#print axioms BK.Geo.Skin.Ball.preserve
#check BK.Geo.Skin.Ball.disk_family
#print axioms BK.Geo.Skin.Ball.disk_family

#eval IO.println "\nProposition A | One marked seed, the fold and its meridian. Independent local changes use Grid.Replace."
#check BK.V9.propositionA_disk
#print axioms BK.V9.propositionA_disk
#check BK.V9.square_pair
#print axioms BK.V9.square_pair
#check BK.V9.propositionA
#print axioms BK.V9.propositionA
#check BK.V9.on_exteriors
#print axioms BK.V9.on_exteriors
#check BK.V9.identify_belt
#print axioms BK.V9.identify_belt

#eval IO.println "\nSection 7.1 | Normalized Alexander models. The splitting also uses finite generation and torsion."
#check BK.V9.metabelian_splitting
#print axioms BK.V9.metabelian_splitting
#check BK.V9.height_to_finite
#print axioms BK.V9.height_to_finite
#check BK.V9.metabelian_detection
#print axioms BK.V9.metabelian_detection
#check BK.V9.finite_order
#print axioms BK.V9.finite_order
#check BK.V9.equal_heights
#print axioms BK.V9.equal_heights
#check BK.V9.rational_purity
#print axioms BK.V9.rational_purity
#check BK.V9.finite_separation
#print axioms BK.V9.finite_separation
#check BK.V9.meta_affine
#print axioms BK.V9.meta_affine
#check BK.V9.extend
#print axioms BK.V9.extend
#check BK.V9.factor_test
#print axioms BK.V9.factor_test
#check BK.V9.integral_purity
#print axioms BK.V9.integral_purity
#check BK.V9.localization
#print axioms BK.V9.localization
#check BK.V9.compare_models
#print axioms BK.V9.compare_models
#check BK.V9.transfer
#print axioms BK.V9.transfer
#check BK.V9.lift_cyclic
#print axioms BK.V9.lift_cyclic
#check BK.V9.quotient_section
#print axioms BK.V9.quotient_section
#check BK.V9.direct_summand
#print axioms BK.V9.direct_summand
