module

import HigherToposTheory

open HigherToposTheory

/-- The Book root exports HTT Lemma 5.5.6.17, its trivial-fibration forms and
the diagonal and evaluation maps they use. -/
example : List Lean.Name := [
  ``cotensorDiagonal,
  ``cotensorDiagonal_pre,
  ``cotensorEvaluation,
  ``cotensorDiagonal_cotensorEvaluation,
  ``isHomotopyTruncated_iff_rlp_monomorphisms_pre_boundary,
  ``isHomotopyTruncated_sub_two_iff_cotensorDiagonal,
  ``isHomotopyTruncated_iff_cotensorDiagonal,
  ``isHomotopyTruncated_sub_two_iff_rlp_monomorphisms_cotensorEvaluation
]
