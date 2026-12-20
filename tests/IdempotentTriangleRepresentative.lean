module

import HigherToposTheory

/-! The triangle, spine and retraction steps are available from the Book root. -/

open HigherToposTheory

example : List Lean.Name := [
  ``coherentNerveTriangleClass_eq_of_prism,
  ``exists_triangle_realizing_coherentRealization_class,
  ``exists_whiskering_comparison_sequence,
  ``exists_enriched_whiskering_comparison_sequence,
  ``exists_idempotent_comparison_tetrahedra,
  ``exists_retraction_of_coherent_idempotent_of_sequential_colimits,
  ``exists_idem_extension_of_retraction_triangles,
  ``exists_idem_extension_iff_hasCoherentIdempotentTriangle_of_sequential_colimits,
  ``hasCoherentIdempotentTriangle_iff_exists_tetrahedron,
  ``exists_idem_extension_iff_hasCoherentIdempotentTriangle_of_fullyFaithful_map,
  ``exists_natSpine_repeated_triangle_cone,
  ``exists_natSpine_comparison_of_cells,
  ``exists_retraction_triangle_of_colimit_comparison]
