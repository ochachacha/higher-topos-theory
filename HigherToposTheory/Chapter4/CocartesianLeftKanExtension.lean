module

public import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
public import HigherToposTheory.Chapter4.RelativeColimitOverCone
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration

/-!
# Relative left Kan extensions along full inclusions for coCartesian fibrations

[HTT Corollary 4.3.2.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=301)
(April 2017, printed pp. 283–284, PDF pp. 301–302) follows by lifting the
canonical base cone on each comma simplicial set and assembling those lifts
over the prescribed base map.
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace HigherToposTheory.PointwiseKanExtension

/-- **HTT Corollary 4.3.2.14.** A coCartesian fibration whose fibers admit small
colimits and whose coCartesian transports preserve them admits pointwise
relative left Kan extensions along full inclusions. Small diagrams and the
ambient quasicategories are taken in the common simplicial universe `u`.
The extension restricts to `F₀` and lies strictly over the given `G`. -/
theorem exists_pointwiseRelativeLeftKanExtension_of_isCocartesianFibration
    {B D E : SSet.{u}} [B.Quasicategory] [E.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) (F₀ : (fullSubcategory B P : SSet.{u}) ⟶ D)
    {p : D ⟶ E} (G : B ⟶ E) (h : F₀ ≫ p = (fullSubcategory B P).ι ≫ G)
    (hp : IsCocartesianFibration p)
    (hfibers : ∀ (s : (Δ[0] : SSet.{u}) ⟶ E) (K : SSet.{u}) (a : K ⟶ pullback p s),
      ∃ c : simplicialJoin K Δ[0] ⟶ pullback p s,
        simplicialJoinInl K Δ[0] ≫ c = a ∧ IsColimitDiagram c)
    (hpreserves : ∀ e : (Δ[1] : SSet.{u}) ⟶ E,
      ∃ t : RelativeColimitEdgeTransport.Transport p e (𝟙 (RelativeColimitEdgeTransport.endpointFiber p e 1)),
        ∀ (K : SSet.{u}) (c : simplicialJoin K Δ[0] ⟶ RelativeColimitEdgeTransport.endpointFiber p e 1),
          IsColimitDiagram c → IsColimitDiagram (c ≫ t.diagram)) :
    ∃ F, IsPointwiseRelativeLeftKanExtension P F₀ p G F := by
  have hcat := SSet.categoricalFibrations_of_quasicategoryIsofibrations hp.quasicategoryIsofibrations
  apply (exists_pointwiseRelativeLeftKanExtension_iff P F₀ p G hcat h).2
  intro x
  let a := linkProjection (fullSubcategory B P).ι (SSet.yonedaEquiv.symm x) ≫ F₀
  have w : a ≫ p = simplicialJoinInl (commaLink P x) Δ[0] ≫ inducedCommaCone P G x := by
    dsimp only [a, inducedCommaCone]
    rw [Category.assoc, h, linkEvaluation_inl_assoc]
  obtain ⟨c, hprefix, hbase, hcolimit⟩ := exists_relativeColimitDiagram_over_cone hp
    (fun s ↦ hfibers s (commaLink P x)) (fun e ↦ by
      obtain ⟨t, ht⟩ := hpreserves e
      exact ⟨t, ht (commaLink P x)⟩) a (inducedCommaCone P G x) w
  exact ⟨c, hprefix, hbase, (isRelativeColimitDiagram_iff_rlp p c).2
    ((HigherToposTheory.isRelativeColimitDiagram_iff_shared p c).1 hcolimit)⟩

end HigherToposTheory.PointwiseKanExtension
