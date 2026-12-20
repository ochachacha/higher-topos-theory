module

public import HigherToposTheory.Chapter5.SmallProductAccessibility
public import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
import HigherToposTheory.Chapter5.AccessibilityRankRecognition

/-!
# Small products of presentable quasicategories

[HTT Proposition 5.5.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=485).
The ranks of the factors and the size of the family determine a common
regular rank. At that rank the product has a small compact generator, and
colimits of the original small shapes are assembled from the projected cones.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u w

namespace HigherToposTheory

/-- Presentability of the literal product indexed by a type in the ambient
universe which is small in the original shape universe. -/
theorem isPresentableQuasicategory_pi_of_small
    {ι : Type (max (u + 1) w)} [Small.{u} ι]
    {C : ι → SSet.{max (u + 1) w}}
    (hC : ∀ i, IsPresentableQuasicategory.{u, w} (C i)) :
    IsPresentableQuasicategory.{u, w} (∏ᶜ C) := by
  have hQ (i : ι) : (C i).Quasicategory := (hC i).1
  let : ∀ i, (C i).Quasicategory := hQ
  choose κ hκ A hA e he using fun i ↦ (hC i).2.1
  let : ∀ i, (A i).Quasicategory := hA
  obtain ⟨τ, hτ, hι, hsharp⟩ := exists_commonSharpRank κ
  have hτC (i : ι) : IsKappaAccessibleQuasicategoryInAmbient.{u, u, w} (C i) τ := by
    obtain ⟨B, hB, q, _, hq⟩ := exists_indEquivalence_of_sharpRank_of_ulift
      (e i) (he i) (hκ i) hτ (hsharp i).1 (hsharp i).2
    exact ⟨B, hB, (SSet.uliftFunctor.{w, u + 1}).map q ≫ e i, hq⟩
  obtain ⟨B, hB, q, hq⟩ :=
    isKappaAccessibleQuasicategoryInAmbient_pi.{u, u, w} hτ hι hτC
  exact ⟨quasicategory_pi_of_factors hQ, ⟨τ, hτ, B, hB, q, hq⟩,
    fun J _ p ↦ exists_colimitDiagram_pi p (fun i ↦ (hC i).2.2 J (p ≫ Pi.π C i))⟩

/-- **HTT Proposition 5.5.3.5.** The literal product of an arbitrary small
family of presentable quasicategories is presentable with the same bound on
generators and colimit shapes, in any larger ambient universe. -/
theorem isPresentableQuasicategory_pi
    {ι : Type u} {C : ι → SSet.{max (u + 1) w}}
    (hC : ∀ i, IsPresentableQuasicategory.{u, w} (C i)) :
    IsPresentableQuasicategory.{u, w} (∏ᶜ C) := by
  let e : ULift.{max (u + 1) w} ι ≃ ι := Equiv.ulift
  let h := isPresentableQuasicategory_pi_of_small.{u, w} (fun i ↦ hC (e i))
  let p := Pi.reindex e C
  obtain ⟨hQ, ⟨τ, hτ, A, hA, f, hf⟩, _⟩ := h
  let : (∏ᶜ (C ∘ e)).Quasicategory := hQ
  let : InnerFibration p.inv := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  let hTarget := quasicategory_of_innerFibration p.inv
  let : (∏ᶜ C).Quasicategory := hTarget
  have hp := categoricalEquivalences.of_isIso p.hom
  refine ⟨hTarget, ⟨τ, hτ, A, hA, f ≫ p.hom, categoricalEquivalences.comp_mem _ _ hf hp⟩,
    fun J _ d ↦ ?_⟩
  let : ∀ i, (C i).Quasicategory := fun i ↦ (hC i).1
  choose c hc hcol using fun i ↦ (hC i).2.2 J (d ≫ Pi.π C i)
  refine ⟨Pi.lift c, ?_, (isColimitDiagram_pi_iff_of_small_index.{u, max (u + 1) w} (Pi.lift c)).2 ?_⟩
  · apply Pi.hom_ext
    intro i
    rw [Category.assoc, Pi.lift_comp_π, hc]
  · intro i
    exact (Pi.lift_comp_π c i).symm ▸ hcol i


end HigherToposTheory
