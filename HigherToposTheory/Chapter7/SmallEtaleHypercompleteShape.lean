module

public import HigherToposTheory.Chapter7.SmallEtaleLimitSiteSheaves
public import HigherToposTheory.Chapter7.BoundedHypercoverShapeEquivalence
public import HigherToposTheory.Chapter7.ToposShape.HypercompletionTruncatedTests

/-!
# The hypercomplete étale shape on the small finite-limit presentation

The source is the hypercompletion of `SmallEtaleLimitSite.spaceSheaves X`, the
chosen 1-localic topos whose internal zero-truncation gives the ordinary étale
sheaves of `X`. Global sections evaluate at the terminal representative, whose
image in the actual étale site is isomorphic to `X ⟶ X`. The canonical bounded
split-hypercover comparison applies to this induced topology for any scheme.
On truncated tests the bounded pro-space also computes the ordinary étale shape.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite

open DerivedHypercoverColimit HypercoverInitiality HoyoisFullDHI HoyoisTestSpaceNaturality
open PresheafToposProducts StrictHypercoverMapping ToposShape

universe u

variable (X : Scheme.{u})

/-- The original global sections of the hypercompletion, using the specified reflectors. -/
def hypercompleteSections :
    GeometricMorphism.{u, u + 1} (hypercompletion (spaceSheaves X)).toSSet spaces.{u} :=
  let A := fixedGlobalSectionsSiteData (topology X)
  namedGlobalSections (topology X) (terminalIsTerminal (C := Site X))
    A.a A.L A.ha A.hL A.haLex A.hLLex

/-- Global sections evaluate at the representative of the identity étale scheme. -/
theorem hypercompleteSections_pushforward :
    (hypercompleteSections X).pushforward =
      ((hypercompletion (spaceSheaves X)).ι ≫
        (SiteSheaves.sheavesOnSite (infinityTopology X)).ι) ≫
          evalAtFinal (nerve (Site X)) (nerveEquiv.symm (⊤_ (Site X))) spaces.{u} :=
  rfl

/-- The inverse image is the coherent constant presheaf followed by the named reflectors. -/
theorem hypercompleteSections_inverseImage :
    let A := fixedGlobalSectionsSiteData (topology X)
    (hypercompleteSections X).inverseImage = testPresheaf (Site X) ≫ A.a ≫ A.L :=
  inverseImage_eq_testPresheaf (topology X) (terminalIsTerminal (C := Site X)) _ _ _ _ _ _

/-- The directed comparison to the canonical bounded split-hypercover pro-space. -/
def hypercompleteShapeComparison :
    Edge (toposShape (hypercompleteSections X)) (boundedProVertex (topology X) (⊤_ (Site X))) :=
  let A := fixedGlobalSectionsSiteData (topology X)
  boundedActualProComparison (topology X) (terminalIsTerminal (C := Site X))
    A.a A.L A.ha A.hL A.haLex A.hLLex

/-- The directed comparison is an isomorphism in the homotopy category of pro-spaces. -/
theorem hypercompleteShapeComparison_isIso : IsIso (homMk (hypercompleteShapeComparison X)) :=
  boundedActualProComparison_isIso_of_site (topology X) (terminalIsTerminal (C := Site X))

/-- The hypercompletion of the chosen 1-localic étale presentation, using the same reflector. -/
def etaleHypercompletion :
    GeometricMorphism.{u, u + 1} (hypercompletion (spaceSheaves X)).toSSet (spaceSheaves X) := by
  let : (spaceSheaves X).Quasicategory := fullSubcategory_quasicategory _
  exact hypercompletionMorphism (isInfinityTopos_sheavesOnSite (infinityTopology X))
    (fixedGlobalSectionsSiteData (topology X)).hL

/-- The ordinary global sections use evaluation at the same terminal representative. -/
def ordinarySections : GeometricMorphism.{u, u + 1} (spaceSheaves X) spaces.{u} :=
  let A := fixedGlobalSectionsSiteData (topology X)
  let e := evalAtFinalGeometricMorphism (nerve (Site X))
    ((isFinal_nerve_iff_nonempty_isTerminal (⊤_ (Site X))).2 ⟨terminalIsTerminal⟩)
    isInfinityTopos_spaces.{u}
  let s : GeometricMorphism.{u, u + 1} (spaceSheaves X) (presheaves (nerve (Site X))) :=
    ⟨isInfinityTopos_sheavesOnSite (infinityTopology X), e.sourceTopos,
      (SiteSheaves.sheavesOnSite (infinityTopology X)).ι, A.a, A.ha, A.haLex⟩
  s.comp e

/-- The named hypercomplete sections factor through the ordinary sections by hypercompletion. -/
theorem hypercompleteSections_eq_comp :
    hypercompleteSections X = (etaleHypercompletion X).comp (ordinarySections X) := by
  unfold hypercompleteSections namedGlobalSections ordinarySections etaleHypercompletion
    hypercompletionMorphism
  simp only [GeometricMorphism.comp, Category.assoc]
  rfl

/-- The hypercompletion shape map, expressed with the bounded split-hypercover source. -/
def boundedShapeToOrdinaryShape :
    HomotopyCategory.mk (boundedProVertex (topology X) (⊤_ (Site X))) ⟶
      HomotopyCategory.mk (toposShape (ordinarySections X)) :=
  let := hypercompleteShapeComparison_isIso X
  inv (homMk (hypercompleteShapeComparison X)) ≫
    shapeMap (etaleHypercompletion X) (ordinarySections X) (hypercompleteSections X)

/-- The map with bounded split-hypercover source agrees with the actual hypercompletion map
after the directed comparison. -/
theorem comparison_comp_boundedShapeToOrdinaryShape :
    homMk (hypercompleteShapeComparison X) ≫ boundedShapeToOrdinaryShape X =
      shapeMap (etaleHypercompletion X) (ordinarySections X) (hypercompleteSections X) := by
  have := hypercompleteShapeComparison_isIso X
  exact IsIso.hom_inv_id_assoc _ _

/-- The actual bounded-to-ordinary comparison is invertible on diagrams of truncated tests. -/
theorem isIso_restrict_boundedShapeToOrdinaryShape {I : SSet.{u + 1}} (j : I ⟶ spaces.{u})
    (hj : ∀ t : I _⦋0⦌, ∃ n : ℤ, IsTruncatedObject n (j.app (op ⦋0⦌) t)) :
    IsIso ((mapHomotopyCategory (restrictProSpaceAlong j)).map (boundedShapeToOrdinaryShape X)) := by
  let : (spaceSheaves X).Quasicategory := fullSubcategory_quasicategory _
  have := hypercompleteShapeComparison_isIso X
  have h : IsIso ((mapHomotopyCategory (restrictProSpaceAlong j)).map
      (shapeMap (etaleHypercompletion X) (ordinarySections X) (hypercompleteSections X))) := by
    rw [hypercompleteSections_eq_comp]
    exact isIso_restrictProSpaceAlong_map_shapeMap (ordinarySections X)
      (isInfinityTopos_sheavesOnSite (infinityTopology X))
      (fixedGlobalSectionsSiteData (topology X)).hL j hj
  unfold boundedShapeToOrdinaryShape
  rw [Functor.map_comp]
  infer_instance

/-- The bounded-to-ordinary comparison on the full category of finitely truncated spaces. -/
theorem isIso_restrict_finitelyTruncated_boundedShapeToOrdinaryShape :
    IsIso ((mapHomotopyCategory (restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι)).map
      (boundedShapeToOrdinaryShape X)) :=
  isIso_restrict_boundedShapeToOrdinaryShape X _ fun t ↦
    (mem_fullSubcategory_obj_zero _ _).1 t.2

end HigherToposTheory.SmallEtaleLimitSite
