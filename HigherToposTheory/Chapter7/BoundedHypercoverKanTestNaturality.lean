module

public import HigherToposTheory.Chapter7.BoundedHypercoverFixedReadback
import all HigherToposTheory.Chapter7.BoundedHypercoverFixedReadback
import all HigherToposTheory.Chapter7.BoundedHypercoverShapeComparison
import all HigherToposTheory.Chapter7.HypercoverLocalizationCylinder
import all HigherToposTheory.Chapter6.AdjunctionCounits
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Naturality of the bounded comparison in Kan tests
-/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality LocalModelStructure StrictHypercoverMapping SliceClassification
open FilteredDiagonalBaseChange HoyoisLocalizedComparison

universe u

noncomputable section

attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {X : C}

public theorem constantCoefficient_bifibrant (hX : IsTerminal X) (K : KanCat.{u}) :
    BifibrantFor (projectiveKanQuillenModelCategory Cᵒᵖ) (constantCoefficient K.obj) := by
  let := projectiveKanQuillenModelCategory Cᵒᵖ
  let adj := constantPresheafAdj SSet.{u} hX
  let D : SSet.{u} ⥤ (Cᵒᵖ ⥤ SSet.{u}) := Functor.const Cᵒᵖ
  change IsCofibrant (D.obj K.obj) ∧ IsFibrant (D.obj K.obj)
  constructor
  · let : D.IsLeftAdjoint := ⟨_, ⟨adj⟩⟩
    have hi : IsInitial (D.obj (⊥_ SSet.{u})) := initialIsInitial.isInitialObj D
    apply (isCofibrant_iff_of_isInitial (D.map (initial.to K.obj)) hi).2
    rw [cofibration_iff, ← trivialFibrations_llp]
    intro P Q p hp
    apply (adj.hasLiftingProperty_iff (initial.to K.obj) p).2
    have hpX : trivialFibrations SSet.{u} (p.app (op X)) := by
      rw [trivialFibrations, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp,
        projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hp
      exact ⟨(fibration_iff _).1 ((SSet.modelCategoryQuillen.fibration_iff _).2 (hp.1 (op X))),
        hp.2 (op X)⟩
    have : Cofibration (initial.to K.obj) := (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance
    obtain ⟨hP, hW⟩ := (mem_trivialFibrations_iff _).1 hpX
    exact ModelCategory.cm4b (initial.to K.obj) (p.app (op X))
  · rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
    intro j
    exact (SSet.modelCategoryQuillen.fibration_iff _).1
      ((isFibrant_iff_of_isTerminal ((terminal.from (D.obj K.obj)).app j)
        (terminalIsTerminal.isTerminalObj ((evaluation Cᵒᵖ SSet.{u}).obj j))).1 K.property)

/-- The literal constant Kan test, as a functor into projectively bifibrant presheaves. -/
@[expose] public def projectiveKanTestCoefficient (hX : IsTerminal X) :
    KanCat.{u} ⥤
      ObjectProperty.FullSubcategory (BifibrantFor (projectiveKanQuillenModelCategory Cᵒᵖ) :
        ObjectProperty (Cᵒᵖ ⥤ SSet.{u})) where
  obj K := ⟨constantCoefficient K.obj, constantCoefficient_bifibrant hX K⟩
  map f := ⟨(Functor.const Cᵒᵖ).map f.hom⟩

/-- A map of tests acts on the original coefficient by that map at every site object. -/
public theorem projectiveKanTestCoefficient_map_app (hX : IsTerminal X) {K T : KanCat.{u}}
    (f : K ⟶ T) (j : Cᵒᵖ) :
    ((projectiveKanTestCoefficient hX).map f).hom.app j = f.hom :=
  rfl

variable (J : GrothendieckTopology C) (hX : IsTerminal X)
  (a : presheaves (nerve C) ⟶ Sheaves J) (L : Sheaves J ⟶ Hypersheaves J)
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)
  (haLex : IsLeftExact a) (hLLex : IsLeftExact L)

set_option backward.isDefEq.respectTransparency false in
/-- The comparison giving the directed pro-space edge is natural in a literal Kan map. -/
public theorem boundedActualComponent_naturality {K T : KanCat.{u}} (f : K ⟶ T) :
    let H := boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex
    let N := boundedNaturalComparison J hX a L ha hL haLex hLLex H
    let e := spacesEdgeOfHom f
    homMk (e.map (boundedMappingFunctor J X)) ≫ homMk (homEdge N (spaces.ofKan T)) =
      homMk (homEdge N (spaces.ofKan K)) ≫ homMk (e.map (namedShape J hX a L ha hL haLex hLLex)) :=
  homEdge_naturality _ _

end

end HigherToposTheory.HoyoisTestSpaceNaturality
