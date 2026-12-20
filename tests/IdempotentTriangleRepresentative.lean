module

import HigherToposTheory

/-! The triangle, spine and retraction steps are available from the Book root. -/

open HigherToposTheory

example : List Lean.Name := [
  ``coherentNerveTriangleClass_eq_of_prism,
  ``exists_triangle_realizing_coherentRealization_class,
  ``exists_whiskering_comparison_sequence,
  ``exists_natSpine_repeated_triangle_cone,
  ``exists_natSpine_comparison_of_cells,
  ``exists_retraction_triangle_of_colimit_comparison]
