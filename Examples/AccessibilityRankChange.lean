module

import HigherToposTheory.Chapter5.AccessibilityRankChange
import HigherToposTheory.Chapter5.SmallPosetNerve
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.PosetNerveCones

/-! The actual walking arrow retains its two distinct vertex values after
changing to a bounded indexing shape. -/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial Cardinal

namespace AccessibilityRankChangeExamples

noncomputable section

private abbrev I := nerve (Fin 2)
private abbrev L := SSet.uliftFunctor.{1, 0}
private abbrev J := L.obj I

private theorem smallJ : LeanFormalizations.Quasicategories.IsKappaSmall J (ℵ₁ : Cardinal.{0}) := by
  apply (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff I _).2
  exact (hasCardinalLT_nonDegenerate_posetNerve_iff Cardinal.isRegular_aleph_one.aleph0_le).2
    (hasCardinalLT_of_finite _ _ Cardinal.isRegular_aleph_one.aleph0_le)

private theorem filteredJ : IsKappaFiltered J Cardinal.aleph0.{0} := by
  apply (isKappaFiltered_iff_shared _ _).2
  exact (LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff I _).2
    (LeanFormalizations.Quasicategories.isKappaFiltered_nerve_of_orderTop (Fin 2) Cardinal.isRegular_aleph0)

example : ∃ (s : CompactStageDiagram J Cardinal.aleph0.{0} (ℵ₁ : Cardinal.{0}))
    (e : L.obj s.val.1.toSSet ≅ J),
    s.val.2 = e.hom ∧
    ∃ a b : (L.obj s.val.1.toSSet) _⦋0⦌,
      s.val.2.app (op ⦋0⦌) a ≠ s.val.2.app (op ⦋0⦌) b := by
  let : FunctorToTypes.Small.{0} J := fun d ↦ inferInstanceAs (Small.{0} (ULift.{1} (I.obj d)))
  obtain ⟨s, e, he⟩ := exists_compactStageDiagram Cardinal.isRegular_aleph_one smallJ filteredJ (𝟙 J)
  have h : s.val.2 = e.hom := he.trans (Category.comp_id _)
  let a : J _⦋0⦌ := ULift.up (ComposableArrows.mk₀ 0)
  let b : J _⦋0⦌ := ULift.up (ComposableArrows.mk₀ 1)
  refine ⟨s, e, h, e.inv.app (op ⦋0⦌) a, e.inv.app (op ⦋0⦌) b, ?_⟩
  rw [h]
  intro h'
  have hab : a = b := by simpa only [Iso.inv_hom_id_app_apply] using h'
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun z : J _⦋0⦌ ↦ CategoryTheory.nerveEquiv z.down) hab)

end

end AccessibilityRankChangeExamples
