module

public import HigherToposTheory.Chapter5.CompactGeneratorDiagramTests
public import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u v shape

namespace HigherToposTheory.FunctorAccessibility

/-- The literal generator slice over an original small colimit of its
generators is filtered at their compactness rank and has its canonical
colimit cone. The compactness tests use the independent indexing universe. -/
theorem filteredCanonicalSlice_of_smallCompactPresentation {C J : SSet.{u}} [C.Quasicategory]
    [FunctorToTypes.Small.{shape} J] {τ : Cardinal.{v}}
    (P : ObjectProperty C.HomotopyCategory) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (d : J ⟶ (fullSubcategory C P : SSet.{u})) (c : simplicialRightCone J ⟶ C)
    (hbase : simplicialRightConeDiagram.app J ≫ c = d ≫ (fullSubcategory C P).ι)
    (htip : simplicialRightConePoint.app J ≫ c = x)
    (hC : HasSmallKappaFilteredColimits.{u, v, shape} C τ) (hJ : IsKappaFiltered J τ)
    (hc : IsColimitDiagram c)
    (hcompact : ∀ z : (Δ[0] : SSet.{u}) ⟶ (fullSubcategory C P : SSet.{u}),
      IsSmallKappaCompact.{u, v, shape} (z ≫ (fullSubcategory C P).ι) τ) :
    IsKappaFiltered (joinComma (fullSubcategory C P).ι x) τ ∧
      IsCofinal (joinCommaOfCone (fullSubcategory C P).ι x d c hbase htip) ∧
      IsColimitDiagram (joinCommaCone (fullSubcategory C P).ι x) := by
  let : J.Quasicategory := hJ.1
  refine ⟨?_, canonicalSlice_of_smallCompactPresentation P x d c hbase htip hJ hc hcompact⟩
  apply isKappaFiltered_joinComma_of_diagramComparisons P x d c hbase htip hJ.2.1
  intro L hL b
  apply geometric_diagramUndercategoryBaseInclusion (generatorArrowSource P x b) c hJ hc
  apply isSmallKappaCompact_diagramPoint_of_vertexwise hJ.2.1 hC hL
  intro z
  change IsSmallKappaCompact.{u, v, shape}
    (SSet.const z ≫ (b ≫ pullback.fst _ _) ≫ simplicialOvercategoryProjection x) τ
  rw [Category.assoc b, pullback.condition]
  rw [← Category.assoc, ← Category.assoc]
  exact hcompact _

end HigherToposTheory.FunctorAccessibility
