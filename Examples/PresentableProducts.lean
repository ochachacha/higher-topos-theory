module

import HigherToposTheory.Chapter5.PresentableProducts

open CategoryTheory Limits HigherToposTheory

/-- The actual empty simplicial product is presentable, also in a larger
ambient universe than the one used for small shapes. -/
example (C : Empty → SSet.{2}) :
    IsPresentableQuasicategory.{0, 2} (∏ᶜ C) :=
  isPresentableQuasicategory_pi (fun i ↦ i.elim)
