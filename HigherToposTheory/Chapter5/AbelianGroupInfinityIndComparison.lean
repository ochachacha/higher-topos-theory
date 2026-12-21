module

public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter2.TruncatedKanComplexes
import HigherToposTheory.Chapter2.LowKanTruncation
import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.NerveHomotopyTheorems
public import HigherToposTheory.Chapter4.OrdinaryNerveUniverse
public import HigherToposTheory.Chapter5.AbelianGroupIndCompletion
public import HigherToposTheory.Chapter5.FiniteLoopIndObstruction
public import HigherToposTheory.Chapter5.PrintedPresheafDensity
public import Mathlib.Algebra.Category.FGModuleCat.EssentiallySmall
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.CategoryTheory.Functor.Currying
import HigherToposTheory.Chapter4.NerveFunctorInvariance
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping

/-!
# Restricted Yoneda for the abelian-group example

The ordinary category of finitely generated modules has a small model. Using that
model *before* taking the nerve allows the printed presheaves and the ordinary
nerve of abelian groups to be compared in `SSet.{1}`, the universe of the native
finite-loop obstruction.
-/

public section

open CategoryTheory EnrichedCategory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (toKanHomotopyCategory)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.AbelianGroupInfinityIndComparison

noncomputable section

/-- The small category of quotients of finite free integer modules. -/
abbrev FG := FGModuleRepr ℤ

/-- The base of the printed Ind-construction, in `SSet.{0}`. -/
abbrev base : SSet.{0} := nerve FG

/-- The original generator vertex in the coherent realization of `base`. -/
abbrev realizedGenerator (G : FG) : coherentRealization.obj base :=
  LeanFormalizations.Quasicategories.RightMappingComparison.vertex coherentRealization
    coherentRealizationObjectsIso (nerveEquiv.symm G)

/-- On the original generators, the realization augmentation maps the coherent
Hom to the discrete enriched Hom of the ordinary generators. -/
def generatorHomAugmentation (G H : FG) :
    (realizedGenerator G ⟶[SSet.{0}] realizedGenerator H) ⟶
      ((show discreteSimplicialCategory (Cat.of FG) from G) ⟶[SSet.{0}]
        (show discreteSimplicialCategory (Cat.of FG) from H)) :=
  (coherentRealizationOrdinaryAugmentation FG).map (realizedGenerator G) (realizedGenerator H) ≫
    eqToHom (congrArg₂ (fun (x y : discreteSimplicialCategory (Cat.of FG)) ↦ x ⟶[SSet.{0}] y)
      (coherentRealizationOrdinaryAugmentation_vertex G)
      (coherentRealizationOrdinaryAugmentation_vertex H))

private def discreteGeneratorHomIso (x y : discreteSimplicialCategory (Cat.of FG)) :
    (x ⟶[SSet.{0}] y) ≅
      (SimplicialObject.const (Type 0)).obj ((show FG from x) ⟶ (show FG from y)) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro d e a
    apply ConcreteCategory.hom_ext
    intro f
    exact discreteSimplicialHom_restrict a f)

private theorem discreteGeneratorHom_kan (x y : discreteSimplicialCategory (Cat.of FG)) :
    (x ⟶[SSet.{0}] y).KanComplex := by
  let K : SSet.{0} :=
    (SimplicialObject.const (Type 0)).obj ((show FG from x) ⟶ (show FG from y))
  let e := discreteGeneratorHomIso x y
  have : K.KanComplex := by
    dsimp [K]
    infer_instance
  have : HomotopicalAlgebra.Fibration e.hom :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      ((HomotopicalAlgebra.fibrations SSet.{0}).of_isIso _)
  exact HomotopicalAlgebra.isFibrant_of_fibration e.hom

/-- The augmentation on the coherent Hom between two original generators is
a geometric weak homotopy equivalence. -/
theorem generatorHomAugmentation_weakEquivalence (G H : FG) :
    simplicialGeometricWeakEquivalences (generatorHomAugmentation G H) := by
  let : ∀ x y : discreteSimplicialCategory (Cat.of FG), (x ⟶[SSet.{0}] y).KanComplex :=
    discreteGeneratorHom_kan
  have he := SimplicialMap.IsCategoricalEquivalence.of_isIso (discreteSimplicialNerveIso FG).hom
  rw [discreteSimplicialNerveIso_hom] at he
  have ha : SimplicialFunctor.IsGeometricEquivalence (coherentRealizationOrdinaryAugmentation FG) :=
    (SimplicialMap.isCategoricalEquivalence_iff_coherentNerveAdjunct _).1 he
  have hff : SimplicialFunctor.IsFullyFaithful (coherentRealizationOrdinaryAugmentation FG) :=
    ((SimplicialFunctor.isGeometricEquivalence_iff _).1 ha).1
  unfold generatorHomAugmentation
  apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _).2
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  exact (SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory _).1 hff _ _

/-- The chosen model of the inclusion into integer modules. -/
abbrev inclusion : FG ⥤ ModuleCat.{0} ℤ :=
  FGModuleRepr.embed ℤ ⋙ AbelianGroupIndCompletion.inclusion ℤ

/-- Inclusion at the level of ordinary nerves in `SSet.{1}`. -/
def inclusionNerve : (SSet.uliftFunctor.{1, 0}).obj base ⟶ nerve FiniteLoopIndObstruction.Ab :=
  (nerveAsSmallIso.{0, 0, 1} FG).hom ≫ nerveMap (AsSmall.down ⋙ inclusion ⋙ AsSmall.up)

/-- The inclusion nerve sends an original generator to its included module. -/
theorem inclusionNerve_vertex (H : FG) :
    inclusionNerve.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm H)) =
      nerveEquiv.symm (AsSmall.up.obj (inclusion.obj H)) :=
  ComposableArrows.ext₀ rfl

/-- The inclusion nerve acts on the actual edge of a generator morphism. -/
theorem inclusionNerve_edge {H H' : FG} (g : H ⟶ H') :
    inclusionNerve.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ g)) =
      ComposableArrows.mk₁ (AsSmall.up.map (inclusion.map g) :
        AsSmall.up.obj (inclusion.obj H) ⟶ AsSmall.up.obj (inclusion.obj H')) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  rfl

/-- Evaluation of restricted Yoneda. On arrows it sends a map `h` to `g ∘ h ∘ f`. -/
def homEvaluation : AsSmall.{1} FGᵒᵖ × FiniteLoopIndObstruction.Ab ⥤ Type :=
  Functor.prod (AsSmall.down ⋙ inclusion.op)
      (AsSmall.down : FiniteLoopIndObstruction.Ab ⥤ ModuleCat.{0} ℤ) ⋙
    Functor.curryingFlipEquiv (Presheaf.restrictedYoneda (𝟭 (ModuleCat.{0} ℤ)))

/-- Apply ordinary Hom evaluation to a chain. The two nerves have the same
simplicial universe even though their categories have different Hom universes. -/
def homEvaluationNerve :
    nerve (AsSmall.{1} FGᵒᵖ × FiniteLoopIndObstruction.Ab) ⟶ nerve (Type 0) where
  app _ := ↾fun x ↦ (homEvaluation.mapComposableArrows _).obj x
  naturality _ _ _ := rfl

/-- The candidate infinity-categorical comparison before corestriction: the
ordinary restricted Yoneda presheaf, valued in discrete spaces. -/
def discreteRestrictedYoneda : nerve FiniteLoopIndObstruction.Ab ⟶ printedPresheaves base :=
  MonoidalClosed.curry
    (((SSet.uliftFunctor.{1, 0}).map (nerveOpIso FG).inv ▷ nerve FiniteLoopIndObstruction.Ab) ≫
      ((nerveAsSmallIso.{0, 0, 1} FGᵒᵖ).hom ▷ nerve FiniteLoopIndObstruction.Ab) ≫
      nerveProdComparison (AsSmall.{1} FGᵒᵖ) FiniteLoopIndObstruction.Ab ≫
      homEvaluationNerve ≫ discreteSpaces.{0})


/-- Read the lifted opposite indexing shape as lifted chains in `FGᵒᵖ`. -/
def oppositeBaseIso : (SSet.uliftFunctor.{1, 0}).obj base.op ≅ (SSet.uliftFunctor.{1, 0}).obj (nerve FGᵒᵖ) :=
  (SSet.uliftFunctor.{1, 0}).mapIso (nerveOpIso FG).symm

private theorem oppositeBaseIso_inv_hom_app (n : SimplexCategoryᵒᵖ)
    (x : ((SSet.uliftFunctor.{1, 0}).obj (nerve FGᵒᵖ)).obj n) :
    oppositeBaseIso.hom.app n (oppositeBaseIso.inv.app n x) = x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app oppositeBaseIso.inv_hom_id n) x

/-- On all simplices, the uncurried presheaf applies ordinary Hom evaluation
and then the actual discrete-spaces functor. -/
theorem uncurry_discreteRestrictedYoneda_app (n : SimplexCategoryᵒᵖ)
    (x : ((SSet.uliftFunctor.{1, 0}).obj (nerve FGᵒᵖ)).obj n)
    (y : (nerve FiniteLoopIndObstruction.Ab).obj n) :
    (uncurry discreteRestrictedYoneda).app n
      ⟨oppositeBaseIso.inv.app n x, y⟩ =
    discreteSpaces.{0}.app n
      (((x.down ⋙ (AsSmall.up : FGᵒᵖ ⥤ AsSmall.{1} FGᵒᵖ)).prod' y) ⋙ homEvaluation) := by
  rw [discreteRestrictedYoneda, uncurry_curry]
  change discreteSpaces.{0}.app n
      ((homEvaluationNerve.app n)
        ((nerveProdComparison _ _).app n
          ⟨(nerveAsSmallIso FGᵒᵖ).hom.app n
            (oppositeBaseIso.hom.app n (oppositeBaseIso.inv.app n x)), y⟩)) = _
  rw [oppositeBaseIso_inv_hom_app]
  let z : (nerve (AsSmall.{1} FGᵒᵖ) ⊗ nerve FiniteLoopIndObstruction.Ab).obj n :=
    ⟨(nerveAsSmallIso FGᵒᵖ).hom.app n x, y⟩
  have hp := nerveProdComparison_app (AsSmall.{1} FGᵒᵖ) FiniteLoopIndObstruction.Ab n z
  have ha := nerveAsSmallIso_hom_app n x
  calc
    _ = discreteSpaces.{0}.app n (homEvaluationNerve.app n (z.1.prod' z.2)) :=
      congrArg (fun t : (nerve (AsSmall.{1} FGᵒᵖ × FiniteLoopIndObstruction.Ab)).obj n ↦
        discreteSpaces.{0}.app n (homEvaluationNerve.app n t)) hp
    _ = _ := congrArg (fun t : (nerve (AsSmall.{1} FGᵒᵖ)).obj n ↦
        discreteSpaces.{0}.app n ((t.prod' y) ⋙ homEvaluation)) ha

/-- The value at the original vertices `G` and `A` is the vertex of the
constant Kan complex on the type of homomorphisms. -/
theorem discreteRestrictedYoneda_vertex (G : FG) (A : FiniteLoopIndObstruction.Ab) :
    (uncurry discreteRestrictedYoneda).app (op ⦋0⦌)
      ⟨printedYonedaEvaluationVertex (A := base) (nerveEquiv.symm G), nerveEquiv.symm A⟩ =
    spaces.ofKan (discreteKan (inclusion.obj G ⟶ AsSmall.down.obj A)) := by
  let x : ((SSet.uliftFunctor.{1, 0}).obj (nerve FGᵒᵖ)).obj (op ⦋0⦌) :=
    ULift.up (nerveEquiv.symm (op G))
  have hv : oppositeBaseIso.inv.app (op ⦋0⦌) x =
      printedYonedaEvaluationVertex (A := base) (nerveEquiv.symm G) := by
    apply ULift.ext
    apply (opObjEquiv (X := base) (n := op ⦋0⦌)).injective
    change opObjEquiv ((nerveOpIso FG).hom.app (op ⦋0⦌) (nerveEquiv.symm (op G))) =
      nerveEquiv.symm G
    apply nerveEquiv.injective
    change (opObjEquiv ((nerveOpIso FG).hom.app (op ⦋0⦌) (nerveEquiv.symm (op G)))).obj
      (0 : Fin 1) = G
    rw [nerveOpIso_hom_app_obj, Subsingleton.elim (0 : Fin 1).rev 0]
    rfl
  let y : (nerve FiniteLoopIndObstruction.Ab).obj (op ⦋0⦌) := nerveEquiv.symm A
  change (uncurry discreteRestrictedYoneda).app (op ⦋0⦌)
    ⟨printedYonedaEvaluationVertex (A := base) (nerveEquiv.symm G), y⟩ = _
  rw [← hv, uncurry_discreteRestrictedYoneda_app (op ⦋0⦌) x y]
  have he : ((x.down ⋙ (AsSmall.up : FGᵒᵖ ⥤ AsSmall.{1} FGᵒᵖ)).prod'
      y) ⋙ homEvaluation =
      nerveEquiv.symm (inclusion.obj G ⟶ AsSmall.down.obj A) :=
    ComposableArrows.ext₀ rfl
  rw [he]
  exact discreteSpaces_vertex _

/-- The underlying simplicial set of the printed Yoneda value of `H` at `G`. -/
abbrev printedGeneratorValue (G H : FG) : SSet.{0} :=
  (spaces.vertexEquiv ((printedYonedaPresheaf (A := base) (nerveEquiv.symm H)).app (op ⦋0⦌)
    (printedYonedaEvaluationVertex (nerveEquiv.symm G)))).obj

/-- The underlying simplicial set of the restricted Yoneda value at the same generator pair,
using the actual inclusion nerve in the second variable. -/
abbrev restrictedGeneratorValue (G H : FG) : SSet.{0} :=
  (spaces.vertexEquiv ((uncurry discreteRestrictedYoneda).app (op ⦋0⦌)
    ⟨printedYonedaEvaluationVertex (A := base) (nerveEquiv.symm G),
      inclusionNerve.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm H))⟩)).obj

/-- The identification of the printed evaluation with the singular complex of the
realized coherent Hom on the original vertices. -/
def printedGeneratorValueIso (G H : FG) : printedGeneratorValue G H ≅
    cgSingular.obj (cgGeometricRealization.obj (realizedGenerator G ⟶[SSet.{0}] realizedGenerator H)) :=
  eqToIso (printedYonedaPresheaf_vertex (A := base) (nerveEquiv.symm H) (nerveEquiv.symm G))

/-- The actual realization–singular unit on the coherent Hom, viewed as a map
into the printed Yoneda evaluation. -/
def generatorHomToPrinted (G H : FG) :
    (realizedGenerator G ⟶[SSet.{0}] realizedGenerator H) ⟶ printedGeneratorValue G H :=
  cgGeometricRealizationAdjunction.unit.app _ ≫ (printedGeneratorValueIso G H).inv

/-- The unit leg from the coherent Hom to the literal printed evaluation is a
geometric weak equivalence. -/
theorem generatorHomToPrinted_weakEquivalence (G H : FG) :
    simplicialGeometricWeakEquivalences (generatorHomToPrinted G H) :=
  (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _).2
    (cgGeometricRealization_unit_weakEquivalence _)

private theorem restrictedGeneratorValue_eq_const (G H : FG) :
    restrictedGeneratorValue G H =
      (SimplicialObject.const (Type 0)).obj (inclusion.obj G ⟶ inclusion.obj H) := by
  unfold restrictedGeneratorValue
  rw [inclusionNerve_vertex, discreteRestrictedYoneda_vertex, spaces.vertexEquiv_ofKan]
  rfl

/-- Identifies the discrete enriched Hom with the literal discrete restricted
Yoneda evaluation using the Hom map of `inclusion`. -/
def restrictedGeneratorValueIso (G H : FG) :
    ((show discreteSimplicialCategory (Cat.of FG) from G) ⟶[SSet.{0}]
      (show discreteSimplicialCategory (Cat.of FG) from H)) ≅ restrictedGeneratorValue G H :=
  discreteGeneratorHomIso G H ≪≫
    (SimplicialObject.const (Type 0)).mapIso
      (Functor.FullyFaithful.ofFullyFaithful inclusion).homEquiv.toIso ≪≫
    (eqToIso (restrictedGeneratorValue_eq_const G H)).symm

/-- The geometric weak equivalence from the original coherent Hom to the
literal restricted Yoneda value is the augmentation followed by inclusion on Homs. -/
def generatorHomToRestricted (G H : FG) :
    (realizedGenerator G ⟶[SSet.{0}] realizedGenerator H) ⟶ restrictedGeneratorValue G H :=
  generatorHomAugmentation G H ≫ (restrictedGeneratorValueIso G H).hom

theorem generatorHomToRestricted_weakEquivalence (G H : FG) :
    simplicialGeometricWeakEquivalences (generatorHomToRestricted G H) :=
  (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ _).2
    (generatorHomAugmentation_weakEquivalence G H)

/-- For a simplicial set identified with the singular complex of a discrete
space, the adjunct of that identification gives a strict retraction of the unit. -/
private def retractSingularUnit {K : SSet.{0}} {T : TopCat.{0}}
    (e : K ≅ TopCat.toSSet.obj T) : cgSingular.obj (cgGeometricRealization.obj K) ⟶ K :=
  cgSingularIso.hom.app _ ≫ TopCat.toSSet.map ((sSetTopAdj.homEquiv K T).symm e.hom) ≫ e.inv

private theorem unit_retractSingularUnit {K : SSet.{0}} {T : TopCat.{0}}
    (e : K ≅ TopCat.toSSet.obj T) :
    cgGeometricRealizationAdjunction.unit.app K ≫ retractSingularUnit e = 𝟙 K := by
  unfold retractSingularUnit
  have h := sSetTopAdj.homEquiv_unit K T ((sSetTopAdj.homEquiv K T).symm e.hom)
  rw [Equiv.apply_symm_apply] at h
  calc
    _ = (sSetTopAdj.unit.app K ≫ TopCat.toSSet.map ((sSetTopAdj.homEquiv K T).symm e.hom)) ≫
        e.inv := by
      rw [← Category.assoc, ← Category.assoc, cgGeometricRealization_unit_toSSet]
      rfl
    _ = 𝟙 K := by rw [← h, e.hom_inv_id]

def restrictedGeneratorSingularIso (G H : FG) :
    restrictedGeneratorValue G H ≅ TopCat.toSSet.obj
      (TopCat.discrete.obj (inclusion.obj G ⟶ inclusion.obj H)) :=
  eqToIso (restrictedGeneratorValue_eq_const G H) ≪≫
    (TopCat.toSSetIsoConst (TopCat.discrete.obj (inclusion.obj G ⟶ inclusion.obj H))).symm

/-- From the literal printed Yoneda value to the literal restricted Yoneda value:
apply singular realization to the augmentation followed by inclusion on Homs,
then retract the unit at the discrete value. -/
def printedToRestrictedGeneratorValue (G H : FG) :
    printedGeneratorValue G H ⟶ restrictedGeneratorValue G H :=
  (printedGeneratorValueIso G H).hom ≫
    (cgGeometricRealization ⋙ cgSingular).map (generatorHomToRestricted G H) ≫
    retractSingularUnit (restrictedGeneratorSingularIso G H)

private theorem map_retractSingularUnit {L K : SSet.{0}} {T : TopCat.{0}}
    (f : L ⟶ K) (e : K ≅ TopCat.toSSet.obj T) :
    (cgGeometricRealization ⋙ cgSingular).map f ≫ retractSingularUnit e ≫ e.hom =
      cgSingularIso.hom.app (cgGeometricRealization.obj L) ≫
        TopCat.toSSet.map ((sSetTopAdj.homEquiv L T).symm (f ≫ e.hom)) := by
  simp only [retractSingularUnit, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Functor.comp_map, cgSingularIso.hom.naturality_assoc]
  congr 1
  change TopCat.toSSet.map (toTop.map f) ≫
      TopCat.toSSet.map ((sSetTopAdj.homEquiv K T).symm e.hom) = _
  rw [sSetTopAdj.homEquiv_naturality_left_symm]
  exact (TopCat.toSSet.map_comp (toTop.map f) _).symm

/-- Under the two value identifications, the comparison is singular applied to the
ordinary topological adjunct of the coherent-Hom augmentation into the discrete value. -/
theorem printedToRestrictedGeneratorValue_toSSet (G H : FG) :
    printedToRestrictedGeneratorValue G H ≫ (restrictedGeneratorSingularIso G H).hom =
      (printedGeneratorValueIso G H).hom ≫ cgSingularIso.hom.app _ ≫
        TopCat.toSSet.map ((sSetTopAdj.homEquiv _ _).symm
          (generatorHomToRestricted G H ≫ (restrictedGeneratorSingularIso G H).hom)) := by
  unfold printedToRestrictedGeneratorValue
  simp only [Category.assoc, map_retractSingularUnit]

/-- The square on evaluated values follows from the square on coherent Homs once the
printed and restricted edge actions have been identified in singular coordinates. -/
theorem printedToRestrictedGeneratorValue_comp {G H G' H' : FG}
    (a : (realizedGenerator G ⟶[SSet.{0}] realizedGenerator H) ⟶
      (realizedGenerator G' ⟶[SSet.{0}] realizedGenerator H'))
    (b : TopCat.discrete.obj (inclusion.obj G ⟶ inclusion.obj H) ⟶
      TopCat.discrete.obj (inclusion.obj G' ⟶ inclusion.obj H'))
    (p : printedGeneratorValue G H ⟶ printedGeneratorValue G' H')
    (q : restrictedGeneratorValue G H ⟶ restrictedGeneratorValue G' H')
    (hp : p ≫ (printedGeneratorValueIso G' H').hom ≫ cgSingularIso.hom.app _ =
      (printedGeneratorValueIso G H).hom ≫ cgSingularIso.hom.app _ ≫
        TopCat.toSSet.map (toTop.map a))
    (hq : q ≫ (restrictedGeneratorSingularIso G' H').hom =
      (restrictedGeneratorSingularIso G H).hom ≫ TopCat.toSSet.map b)
    (ha : a ≫ generatorHomToRestricted G' H' ≫ (restrictedGeneratorSingularIso G' H').hom =
      (generatorHomToRestricted G H ≫ (restrictedGeneratorSingularIso G H).hom) ≫
        TopCat.toSSet.map b) :
    p ≫ printedToRestrictedGeneratorValue G' H' = printedToRestrictedGeneratorValue G H ≫ q := by
  have h := sSetTopAdj.homEquiv_naturality_right_square a
    (generatorHomToRestricted G' H' ≫ (restrictedGeneratorSingularIso G' H').hom)
    (generatorHomToRestricted G H ≫ (restrictedGeneratorSingularIso G H).hom) b ha
  apply (cancel_mono (restrictedGeneratorSingularIso G' H').hom).1
  simp only [Category.assoc, hq, printedToRestrictedGeneratorValue_toSSet,
    reassoc_of% printedToRestrictedGeneratorValue_toSSet, reassoc_of% hp]
  let t := (sSetTopAdj.homEquiv _ _).symm
    (generatorHomToRestricted G H ≫ (restrictedGeneratorSingularIso G H).hom)
  let t' := (sSetTopAdj.homEquiv _ _).symm
    (generatorHomToRestricted G' H' ≫ (restrictedGeneratorSingularIso G' H').hom)
  let v : printedGeneratorValue G H ⟶ TopCat.toSSet.obj (toTop.obj _) :=
    (printedGeneratorValueIso G H).hom ≫ cgSingularIso.hom.app _
  have hs : TopCat.toSSet.map (toTop.map a) ≫ TopCat.toSSet.map t' =
      TopCat.toSSet.map t ≫ TopCat.toSSet.map b :=
    (TopCat.toSSet.map_comp (toTop.map a) t').symm.trans
      ((congrArg TopCat.toSSet.map h).trans (TopCat.toSSet.map_comp t b))
  exact ((Category.assoc v (TopCat.toSSet.map (toTop.map a)) (TopCat.toSSet.map t')).trans
    ((Category.assoc _ _ _).trans ((congrArg (v ≫ ·) hs).trans
      (Category.assoc _ _ _).symm)))

/-- The comparison commutes strictly at each original generator pair: the
realization–singular unit followed by the comparison gives the original
augmentation followed by inclusion on Homs. -/
theorem generatorHom_comparison (G H : FG) :
    generatorHomToPrinted G H ≫ printedToRestrictedGeneratorValue G H =
      generatorHomToRestricted G H := by
  unfold generatorHomToPrinted printedToRestrictedGeneratorValue
  rw [Category.assoc, Iso.inv_hom_id_assoc, ← NatTrans.naturality_assoc
    cgGeometricRealizationAdjunction.unit, Functor.id_map, unit_retractSingularUnit]
  exact Category.comp_id _

/-- The comparison between the two actual evaluated values is a geometric weak equivalence. -/
theorem printedToRestrictedGeneratorValue_weakEquivalence (G H : FG) :
    simplicialGeometricWeakEquivalences (printedToRestrictedGeneratorValue G H) := by
  let : simplicialGeometricWeakEquivalences.{0}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  exact (simplicialGeometricWeakEquivalences.{0}.precomp_iff _ _
    (generatorHomToPrinted_weakEquivalence G H)
    ).1
    ((generatorHom_comparison G H).symm ▸ generatorHomToRestricted_weakEquivalence G H)

/-- On an original indexing edge and an edge of abelian groups, evaluation is
precomposition in the indexing variable and postcomposition in the group variable. -/
theorem discreteRestrictedYoneda_edge {G H : FG} {A B : FiniteLoopIndObstruction.Ab}
    (f : H ⟶ G) (g : A ⟶ B) :
    (uncurry discreteRestrictedYoneda).app (op ⦋1⦌)
      ⟨ULift.up (opObjEquiv.symm (ComposableArrows.mk₁ f)), ComposableArrows.mk₁ g⟩ =
    discreteSpaces.{0}.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (↾fun (h : inclusion.obj G ⟶ AsSmall.down.obj A) ↦
        inclusion.map f ≫ h ≫ AsSmall.down.map g)) := by
  let x : ((SSet.uliftFunctor.{1, 0}).obj (nerve FGᵒᵖ)).obj (op ⦋1⦌) :=
    ULift.up (ComposableArrows.mk₁ f.op)
  let z : ((SSet.uliftFunctor.{1, 0}).obj base.op).obj (op ⦋1⦌) :=
    ULift.up (opObjEquiv.symm (ComposableArrows.mk₁ f))
  have hz : oppositeBaseIso.inv.app (op ⦋1⦌) x = z := by
    apply ULift.ext
    apply (opObjEquiv (X := base) (n := op ⦋1⦌)).injective
    change opObjEquiv ((nerveOpIso FG).hom.app (op ⦋1⦌) (ComposableArrows.mk₁ f.op)) =
      ComposableArrows.mk₁ f
    have hl := nerveOpIso_hom_app_obj FG (ComposableArrows.mk₁ f.op) (0 : Fin 2)
    have hr := nerveOpIso_hom_app_obj FG (ComposableArrows.mk₁ f.op) (1 : Fin 2)
    refine ComposableArrows.ext₁ hl hr ?_
    exact nerveOpIso_hom_app_map FG (ComposableArrows.mk₁ f.op)
      (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  let y : (nerve FiniteLoopIndObstruction.Ab).obj (op ⦋1⦌) := ComposableArrows.mk₁ g
  change (uncurry discreteRestrictedYoneda).app (op ⦋1⦌) ⟨z, y⟩ = _
  rw [← hz, uncurry_discreteRestrictedYoneda_app (op ⦋1⦌) x y]
  apply congrArg (fun t : (nerve (Type 0)).obj (op ⦋1⦌) ↦ discreteSpaces.{0}.app (op ⦋1⦌) t)
  let t : ComposableArrows (Type 0) 1 :=
    ((x.down ⋙ (AsSmall.up : FGᵒᵖ ⥤ AsSmall.{1} FGᵒᵖ)).prod' y) ⋙ homEvaluation
  let k : (inclusion.obj G ⟶ AsSmall.down.obj A) ⟶ (inclusion.obj H ⟶ AsSmall.down.obj B) :=
    ↾fun h ↦ inclusion.map f ≫ h ≫ AsSmall.down.map g
  change t = ComposableArrows.mk₁ k
  refine ComposableArrows.ext₁ rfl rfl ?_
  change t.hom = 𝟙 _ ≫ k ≫ 𝟙 _
  exact ((Category.id_comp _).trans (Category.comp_id k)).symm

/-- The actual two-variable restricted evaluation edge on original generators is
the edge of pre- and postcomposition on the ordinary included Hom. -/
theorem restrictedGenerator_edge {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    (uncurry discreteRestrictedYoneda).app (op ⦋1⦌)
      ⟨ULift.up (opObjEquiv.symm (ComposableArrows.mk₁ f)),
        inclusionNerve.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ g))⟩ =
    discreteSpaces.{0}.app (op ⦋1⦌)
      (ComposableArrows.mk₁ (↾fun (h : inclusion.obj G ⟶ inclusion.obj H) ↦
        inclusion.map f ≫ h ≫ inclusion.map g)) := by
  rw [inclusionNerve_edge]
  exact discreteRestrictedYoneda_edge f (AsSmall.up.map (inclusion.map g))

/-- The map in the Kan-enriched Hom picked out by the endpoint path of an edge of spaces. -/
abbrev spaceEdgeEndpoint (s : spaces.{0}.obj (op ⦋1⦌)) :=
  SSet.const (X := 𝟙_ SSet.{0}) (nerveEquiv.symm
    (thickeningEndpointPath (ULift.up (0 : Fin 2) : ULift.{0} (Fin 2)) (ULift.up 1)
      (by decide))) ≫
    s.map (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 1))

/-- The actual printed Yoneda edge evaluated at a fixed original generator. -/
def printedGeneratorTargetEdge (G : FG) {H H' : FG} (g : H ⟶ H') :
    spaces.{0}.obj (op ⦋1⦌) :=
  (printedYonedaEmbedding base ≫
    evalAtVertex (printedYonedaEvaluationVertex (nerveEquiv.symm G)) spaces.{0}).app
      (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ g))

/-- The unit simplex of an original arrow in the realization–singular nerve. -/
def printedGeneratorUnitEdge {H H' : FG} (g : H ⟶ H') :
    (simplicialNerveFunctor.obj (realizationSingularCategory base)).obj (op ⦋1⦌) :=
  (topologicalCoherentRealizationAdjunction.unit.app base).app (op ⦋1⦌)
    (ComposableArrows.mk₁ g)

/-- An endpoint in the thickening of the standard edge. -/
abbrev generatorEndpoint (i : Fin 2) : SimplicialThickening (ULift.{0} (Fin 2)) :=
  ⟨⟨i⟩⟩

/-- The one-element path between the two endpoints of the thickened edge. -/
abbrev generatorEndpointPath :
    𝟙_ SSet.{0} ⟶ (generatorEndpoint 0 ⟶[SSet.{0}] generatorEndpoint 1) :=
  SSet.const (X := 𝟙_ SSet.{0}) (nerveEquiv.symm
    (thickeningEndpointPath (ULift.up (0 : Fin 2) : ULift.{0} (Fin 2)) (ULift.up 1)
      (by decide)))

set_option backward.isDefEq.respectTransparency false in
/-- At the literal endpoint path, evaluation of the actual printed target edge
is the fixed-source enriched Hom action on the unit simplex of the target arrow. -/
theorem printedGeneratorTargetEdge_endpoint_label (G : FG) {H H' : FG} (g : H ⟶ H') :
    HEq (spaceEdgeEndpoint (printedGeneratorTargetEdge G g))
      ((generatorEndpointPath ≫
        (printedGeneratorUnitEdge g).map (generatorEndpoint 0) (generatorEndpoint 1)) ≫
        (printedYonedaEvaluationLabel (nerveEquiv.symm G)).map
          ((printedGeneratorUnitEdge g).obj (generatorEndpoint 0))
          ((printedGeneratorUnitEdge g).obj (generatorEndpoint 1))) := by
  have h : printedGeneratorTargetEdge G g = (printedGeneratorUnitEdge g).comp SSet.{0}
      (printedYonedaEvaluationLabel (nerveEquiv.symm G)) := by
    unfold printedGeneratorTargetEdge
    let x : (SSet.uliftFunctor.{1, 0}.obj base).obj (op ⦋1⦌) :=
      ULift.up (ComposableArrows.mk₁ g)
    exact congrArg (fun m : SSet.uliftFunctor.{1, 0}.obj base ⟶ spaces.{0} ↦
      m.app (op ⦋1⦌) x) (printedYonedaEmbedding_evaluation (A := base) (nerveEquiv.symm G))
  exact (congr_arg_heq spaceEdgeEndpoint h).trans (heq_of_eq (Category.assoc _ _ _).symm)

set_option backward.isDefEq.respectTransparency false in
private theorem printedGeneratorUnitEdge_obj {H H' : FG} (g : H ⟶ H') (i : Fin 2) :
    (printedGeneratorUnitEdge g).obj (generatorEndpoint i) =
      printedYonedaObject (A := base) (nerveEquiv.symm ((ComposableArrows.mk₁ g).obj i)) := by
  let U := topologicalCoherentRealizationAdjunction.unit.app base
  let d := SimplexCategory.δ (n := 0) i.rev
  have hd : d.toOrderHom 0 = i := by fin_cases i <;> rfl
  have hv : base.map d.op (ComposableArrows.mk₁ g) =
      nerveEquiv.symm ((ComposableArrows.mk₁ g).obj i) := by
    apply ComposableArrows.ext₀
    exact congrArg (ComposableArrows.mk₁ g).obj hd
  let B := realizationSingularCategory base
  let z : (simplicialNerveFunctor.obj B).obj (op ⦋0⦌) :=
    (simplicialNerveFunctor.obj B).map d.op (printedGeneratorUnitEdge g)
  have hn : z = U.app (op ⦋0⦌) (base.map d.op (ComposableArrows.mk₁ g)) :=
    (ConcreteCategory.congr_hom (U.naturality d.op) (ComposableArrows.mk₁ g)).symm
  have he : coherentNerveVertexEquiv B z = (printedGeneratorUnitEdge g).obj (generatorEndpoint i) := by
    rw [coherentNerveVertexEquiv_eval]
    exact congrArg (printedGeneratorUnitEdge g).obj (congrArg generatorEndpoint hd)
  rw [← he, hn, hv, printedYonedaObject_unit]

/-- The edge of the uncurried printed evaluation, using the opposite original
arrow in the index and the forward original arrow in the presheaf parameter. -/
def printedGeneratorEdge {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    spaces.{0}.obj (op ⦋1⦌) :=
  (uncurry (printedYonedaEmbedding base)).app (op ⦋1⦌)
    ⟨ULift.up (opObjEquiv.symm (ComposableArrows.mk₁ f)), ULift.up (ComposableArrows.mk₁ g)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The two-variable evaluation edge uses the genuine reversed nerve in the
index variable and the forward unit simplex in the presheaf variable. -/
theorem printedGeneratorEdge_eq {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    printedGeneratorEdge f g =
      (SimplicialCategoryProduct.pair
        ((simplicialNerveOppositeIso
          (ForgetEnrichment SSet.{0} (realizationSingularCategory base))).hom.app (op ⦋1⦌)
          (opObjEquiv.symm (printedGeneratorUnitEdge f)))
        (printedGeneratorUnitEdge g)).comp SSet.{0}
        (coherentTwoVariableHom (realizationSingularCategory base)
          (fun x y ↦ singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj base) x y)) := by
  let x : base.op.obj (op ⦋1⦌) := opObjEquiv.symm (ComposableArrows.mk₁ f)
  let y : base.obj (op ⦋1⦌) := ComposableArrows.mk₁ g
  let L := SSet.uliftFunctor.{1, 0}
  have hxy : (Functor.LaxMonoidal.μ L base.op base).app (op ⦋1⦌) ⟨ULift.up x, ULift.up y⟩ =
      ULift.up (x, y) := by
    apply ULift.ext
    apply Prod.ext
    · exact congrArg ULift.down (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_fst L base.op base) (op ⦋1⦌)) ⟨ULift.up x, ULift.up y⟩)
    · exact congrArg ULift.down (ConcreteCategory.congr_hom
        (NatTrans.congr_app (Functor.Monoidal.μ_snd L base.op base) (op ⦋1⦌)) ⟨ULift.up x, ULift.up y⟩)
  unfold printedGeneratorEdge printedYonedaEmbedding
  rw [uncurry_curry]
  change (printedYonedaMap base).app (op ⦋1⦌)
    ((Functor.LaxMonoidal.μ L base.op base).app (op ⦋1⦌) ⟨ULift.up x, ULift.up y⟩) = _
  rw [hxy, printedYonedaMap_simplex]
  rfl

/-- The endpoint action of an edge of spaces as an ordinary simplicial map. -/
def spaceEdgeAction (s : spaces.{0}.obj (op ⦋1⦌)) :
    (s.obj (generatorEndpoint 0)).obj ⟶ (s.obj (generatorEndpoint 1)).obj :=
  lift (𝟙 _) (toUnit _ ≫ spaceEdgeEndpoint s) ≫ (ihom.ev _).app _

/-- Enriched pre- and postcomposition by two points of the original Hom objects. -/
def generatorHomAction {B : SmallSimplicialCategory.{0}} {x y x' y' : B}
    (f : 𝟙_ SSet.{0} ⟶ (x' ⟶[SSet.{0}] x)) (g : 𝟙_ SSet.{0} ⟶ (y ⟶[SSet.{0}] y')) :
    (x ⟶[SSet.{0}] y) ⟶ (x' ⟶[SSet.{0}] y') :=
  lift (toUnit _ ≫ f) (lift (𝟙 _) (toUnit _ ≫ g) ≫ eComp SSet.{0} x y y') ≫
    eComp SSet.{0} x' x y'

set_option backward.isDefEq.respectTransparency false in
private theorem spaceEdgeAction_pair {B : SmallSimplicialCategory.{0}}
    (k : ∀ x y : B, (x ⟶[SSet.{0}] y).KanComplex)
    (F : cosimplicialThickening.obj ⦋1⦌ ⟶ NativeCoherentOpposite.O B)
    (G : cosimplicialThickening.obj ⦋1⦌ ⟶ B) :
    spaceEdgeAction ((SimplicialCategoryProduct.pair F G).comp SSet.{0}
      (coherentTwoVariableHom B k)) =
      generatorHomAction (B := B)
        (generatorEndpointPath ≫ F.map (generatorEndpoint 0) (generatorEndpoint 1))
        (generatorEndpointPath ≫ G.map (generatorEndpoint 0) (generatorEndpoint 1)) := by
  let i := generatorEndpoint 0
  let j := generatorEndpoint 1
  let P := SimplicialCategoryProduct.pair F G
  let x := P.obj i
  let y := P.obj j
  let a := toUnit (homValue B x) ≫ generatorEndpointPath ≫ P.map i j
  change lift (𝟙 _) (a ≫ MonoidalClosed.curry (homAction x y)) ≫ (ihom.ev _).app _ = _
  have h : lift (𝟙 _) (a ≫ MonoidalClosed.curry (homAction x y)) =
      lift (𝟙 _) a ≫ _ ◁ MonoidalClosed.curry (homAction x y) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [h, Category.assoc, MonoidalClosed.whiskerLeft_curry_ihom_ev_app]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The endpoint action on the evaluated edge is enriched pre- and
postcomposition by the reversed index unit and the forward parameter unit. -/
theorem printedGeneratorEdge_action {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    HEq (spaceEdgeAction (printedGeneratorEdge f g))
      (generatorHomAction (B := realizationSingularCategory base)
        (generatorEndpointPath ≫ ((simplicialNerveOppositeIso
          (ForgetEnrichment SSet.{0} (realizationSingularCategory base))).hom.app (op ⦋1⦌)
          (opObjEquiv.symm (printedGeneratorUnitEdge f))).map (generatorEndpoint 0) (generatorEndpoint 1))
        (generatorEndpointPath ≫ (printedGeneratorUnitEdge g).map (generatorEndpoint 0)
          (generatorEndpoint 1))) := by
  exact (congr_arg_heq spaceEdgeAction (printedGeneratorEdge_eq f g)).trans
    (heq_of_eq (spaceEdgeAction_pair _ _ _))

set_option backward.isDefEq.respectTransparency false in
private theorem printedGeneratorEvaluation_vertex (G H : FG) :
    (uncurry (printedYonedaEmbedding base)).app (op ⦋0⦌)
      ⟨printedYonedaEvaluationVertex (nerveEquiv.symm G), ULift.up (nerveEquiv.symm H)⟩ =
    (printedYonedaPresheaf (A := base) (nerveEquiv.symm H)).app (op ⦋0⦌)
      (printedYonedaEvaluationVertex (nerveEquiv.symm G)) := by
  rw [printedYonedaPresheaf_eq_restriction, printedYonedaEmbedding, uncurry_curry]
  rfl

private theorem generatorNerve_face {H H' : FG} (g : H ⟶ H') (i : Fin 2) :
    base.map (SimplexCategory.δ (n := 0) i.rev).op (ComposableArrows.mk₁ g) =
      nerveEquiv.symm ((ComposableArrows.mk₁ g).obj i) := by
  apply ComposableArrows.ext₀
  exact congrArg (ComposableArrows.mk₁ g).obj (show
    (SimplexCategory.δ (n := 0) i.rev).toOrderHom 0 = i by fin_cases i <;> rfl)

private theorem generatorOppositeNerve_face {G G' : FG} (f : G' ⟶ G) (i : Fin 2) :
    base.op.map (SimplexCategory.δ (n := 0) i.rev).op
        (opObjEquiv.symm (ComposableArrows.mk₁ f)) =
      opObjEquiv.symm (nerveEquiv.symm ((ComposableArrows.mk₁ f).obj i.rev)) := by
  change base.op.δ i.rev (opObjEquiv.symm (ComposableArrows.mk₁ f)) = _
  refine (SSet.op_δ base i.rev (opObjEquiv.symm (ComposableArrows.mk₁ f))).trans ?_
  apply congrArg (opObjEquiv (X := base) (n := op ⦋0⦌)).symm
  change base.map (SimplexCategory.δ (n := 0) i.rev.rev).op (ComposableArrows.mk₁ f) = _
  exact generatorNerve_face f i.rev

private theorem spaceEdge_vertex (s : spaces.{0}.obj (op ⦋1⦌)) (i : Fin 2) :
    spaces.vertexEquiv (spaces.{0}.map (SimplexCategory.δ (n := 0) i.rev).op s) =
      s.obj (generatorEndpoint i) := by
  have hi : (SimplexCategory.δ (n := 0) i.rev).toOrderHom 0 = i := by
    fin_cases i <;> rfl
  change s.obj (generatorEndpoint ((SimplexCategory.δ (n := 0) i.rev).toOrderHom 0)) = _
  exact congrArg (fun j ↦ s.obj (generatorEndpoint j)) hi

private theorem evaluation_map_pair {X Y Z : SSet.{1}} (E : X ⊗ Y ⟶ Z)
    {n m : SimplexCategoryᵒᵖ} (d : n ⟶ m) (x : X.obj n) (y : Y.obj n)
    (x' : X.obj m) (y' : Y.obj m) (hx : X.map d x = x') (hy : Y.map d y = y') :
    Z.map d (E.app n (x, y)) = E.app m (x', y') := by
  let z : (X ⊗ Y).obj n := (x, y)
  have hn : Z.map d (E.app n (x, y)) = E.app m ((X ⊗ Y).map d (x, y)) :=
    congrArg (fun k : (X ⊗ Y).obj n ⟶ Z.obj m ↦ k z) (E.naturality d).symm
  have hp : (X ⊗ Y).map d (x, y) = (x', y') := Prod.ext hx hy
  exact hn.trans (congrArg (fun z : (X ⊗ Y).obj m ↦ E.app m z) hp)

private theorem printedGeneratorEdge_face {G H G' H' : FG}
    (f : G' ⟶ G) (g : H ⟶ H') (i : Fin 2) :
    spaces.{0}.map (SimplexCategory.δ (n := 0) i.rev).op (printedGeneratorEdge f g) =
      (uncurry (printedYonedaEmbedding base)).app (op ⦋0⦌)
        ⟨printedYonedaEvaluationVertex (nerveEquiv.symm ((ComposableArrows.mk₁ f).obj i.rev)),
          ULift.up (nerveEquiv.symm ((ComposableArrows.mk₁ g).obj i))⟩ := by
  exact evaluation_map_pair (uncurry (printedYonedaEmbedding base)) _ _ _ _ _
    (congrArg ULift.up (generatorOppositeNerve_face f i))
    (congrArg ULift.up (generatorNerve_face g i))

set_option backward.isDefEq.respectTransparency false in
/-- The objects underlying the two endpoints of the actual printed evaluation edge. -/
theorem printedGeneratorEdge_value {G H G' H' : FG}
    (f : G' ⟶ G) (g : H ⟶ H') (i : Fin 2) :
    ((printedGeneratorEdge f g).obj (generatorEndpoint i)).obj =
      printedGeneratorValue ((ComposableArrows.mk₁ f).obj i.rev) ((ComposableArrows.mk₁ g).obj i) := by
  have hface := printedGeneratorEdge_face f g i
  have heval := printedGeneratorEvaluation_vertex ((ComposableArrows.mk₁ f).obj i.rev)
    ((ComposableArrows.mk₁ g).obj i)
  exact (congrArg (fun K : KanCat.{0} ↦ K.obj) (spaceEdge_vertex (printedGeneratorEdge f g) i).symm).trans
    ((congrArg (fun v ↦ (spaces.vertexEquiv v).obj) hface).trans
      (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) heval))

/-- The actual endpoint action transported to the original printed generator values. -/
def printedGeneratorEdgeMap {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    printedGeneratorValue G H ⟶ printedGeneratorValue G' H' :=
  eqToHom (printedGeneratorEdge_value f g 0).symm ≫
    spaceEdgeAction (printedGeneratorEdge f g) ≫ eqToHom (printedGeneratorEdge_value f g 1)

private theorem transportArrow_heq {C : Type*} [Category C] {a b a' b' : C}
    (ha : a = a') (hb : b = b') (m : a ⟶ b) :
    HEq (eqToHom ha.symm ≫ m ≫ eqToHom hb) m := by
  subst a'
  subst b'
  exact heq_of_eq (by simp)

private theorem arrow_into_eqToIso_heq {C : Type*} [Category C] {a b a' b' : C}
    (ha : a = a') (hb : b = b') (m : a ⟶ b) :
    HEq ((eqToIso ha).inv ≫ m ≫ (eqToIso hb).hom) m := by
  subst a'
  subst b'
  exact heq_of_eq (by simp)

/-- The coherent opposite of the printed unit edge in the index variable. -/
abbrev reversedPrintedGeneratorUnitEdge {G G' : FG} (f : G' ⟶ G) :=
  (simplicialNerveOppositeIso (ForgetEnrichment SSet.{0} (realizationSingularCategory base))).hom.app
    (op ⦋1⦌) (opObjEquiv.symm (printedGeneratorUnitEdge f))

set_option backward.isDefEq.respectTransparency false in
/-- In realization–singular Hom coordinates, the transported endpoint map is the
actual enriched action by the reversed index and forward parameter points. -/
theorem printedGeneratorEdgeMap_singular {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    HEq ((printedGeneratorValueIso G H).inv ≫ printedGeneratorEdgeMap f g ≫
      (printedGeneratorValueIso G' H').hom)
      (generatorHomAction (B := realizationSingularCategory base)
        (generatorEndpointPath ≫ (reversedPrintedGeneratorUnitEdge f).map
          (generatorEndpoint 0) (generatorEndpoint 1))
        (generatorEndpointPath ≫ (printedGeneratorUnitEdge g).map
          (generatorEndpoint 0) (generatorEndpoint 1))) := by
  have hv := arrow_into_eqToIso_heq
    (printedYonedaPresheaf_vertex (A := base) (nerveEquiv.symm H) (nerveEquiv.symm G))
    (printedYonedaPresheaf_vertex (A := base) (nerveEquiv.symm H') (nerveEquiv.symm G'))
    (printedGeneratorEdgeMap f g)
  have he : HEq (printedGeneratorEdgeMap f g) (spaceEdgeAction (printedGeneratorEdge f g)) :=
    transportArrow_heq (printedGeneratorEdge_value f g 0) (printedGeneratorEdge_value f g 1) _
  have ha := printedGeneratorEdge_action f g
  exact HEq.trans hv (HEq.trans he ha)

private theorem generatorEndpointPath_unique
    (p q : 𝟙_ SSet.{0} ⟶ (generatorEndpoint 0 ⟶[SSet.{0}] generatorEndpoint 1)) : p = q := by
  let : Subsingleton (SimplicialThickening.Path (generatorEndpoint 0).as (generatorEndpoint 1).as) :=
    SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨i⟩ h₀ h₁ ↦
      (show ∀ i : Fin 2, 0 < i → ¬ i < 1 by decide) i h₀ h₁
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  exact nerve.ext_of_isThin
    (C := SimplicialThickening.Path (generatorEndpoint 0).as (generatorEndpoint 1).as)
    (funext fun _ ↦ Subsingleton.elim _ _)

private theorem reversedPrintedGeneratorUnitEdge_path {G G' : FG} (f : G' ⟶ G) :
    generatorEndpointPath ≫ (reversedPrintedGeneratorUnitEdge f).map
        (generatorEndpoint 0) (generatorEndpoint 1) =
      generatorEndpointPath ≫ (printedGeneratorUnitEdge f).map
        (generatorEndpoint 0) (generatorEndpoint 1) := by
  change generatorEndpointPath ≫
      (NativeCoherentOpposite.revForward ⦋1⦌).map (generatorEndpoint 0) (generatorEndpoint 1) ≫
      (printedGeneratorUnitEdge f).map (generatorEndpoint 0) (generatorEndpoint 1) = _
  let m := (NativeCoherentOpposite.revForward ⦋1⦌).map (generatorEndpoint 0) (generatorEndpoint 1)
  let k := (printedGeneratorUnitEdge f).map (generatorEndpoint 0) (generatorEndpoint 1)
  exact (Category.assoc generatorEndpointPath m k).symm.trans
    (congrArg (fun p ↦ p ≫ k) (generatorEndpointPath_unique (generatorEndpointPath ≫ m) _))

/-- The edge in the coherent realization nerve before singular enrichment. -/
def coherentGeneratorEdge {H H' : FG} (g : H ⟶ H') :
    (simplicialNerveFunctor.obj (coherentRealization.obj base)).obj (op ⦋1⦌) :=
  (coherentRealizationAdjunction.unit.app base).app (op ⦋1⦌) (ComposableArrows.mk₁ g)

private theorem printedGeneratorUnitEdge_eq {H H' : FG} (g : H ⟶ H') :
    printedGeneratorUnitEdge g = (coherentGeneratorEdge g).comp SSet.{0}
      (cgEnrichmentUnit (coherentRealization.obj base)) := by
  have h := Adjunction.comp_unit_app coherentRealizationAdjunction cgEnrichmentAdjunction base
  exact congrArg (fun U : base ⟶ simplicialNerveFunctor.obj (realizationSingularCategory base) ↦
    U.app (op ⦋1⦌) (ComposableArrows.mk₁ g)) h

set_option backward.isDefEq.respectTransparency false in
private theorem generatorHomAction_naturality {B D : SmallSimplicialCategory.{0}}
    (F : B ⟶ D) {x y x' y' : B}
    (f : 𝟙_ SSet.{0} ⟶ (x' ⟶[SSet.{0}] x)) (g : 𝟙_ SSet.{0} ⟶ (y ⟶[SSet.{0}] y')) :
    generatorHomAction (B := B) f g ≫ F.map x' y' =
      F.map x y ≫ generatorHomAction (B := D) (f ≫ F.map x' x) (g ≫ F.map y y') := by
  unfold generatorHomAction
  simp only [Category.assoc, F.map_comp, lift_map_assoc, Category.id_comp,
    comp_lift_assoc, Category.comp_id, comp_toUnit_assoc]

/-- The endpoint map of the actual restricted evaluation edge is the constant
Kan-complex map of pre- and postcomposition. The endpoint identifications are
encoded by heterogeneous equality, since they depend on the evaluated simplex. -/
theorem restrictedGenerator_edge_endpoint {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    HEq (SSet.const (X := 𝟙_ SSet.{0}) (nerveEquiv.symm
        (thickeningEndpointPath (ULift.up (0 : Fin 2) : ULift.{0} (Fin 2)) (ULift.up 1)
          (by decide))) ≫
        ((uncurry discreteRestrictedYoneda).app (op ⦋1⦌)
          ⟨ULift.up (opObjEquiv.symm (ComposableArrows.mk₁ f)),
            inclusionNerve.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ g))⟩).map
          (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 1)))
      (eHomEquiv SSet.{0} (discreteKanFunctor.map
        (↾fun (h : inclusion.obj G ⟶ inclusion.obj H) ↦ inclusion.map f ≫ h ≫ inclusion.map g))) := by
  exact (congr_arg_heq spaceEdgeEndpoint (restrictedGenerator_edge f g)).trans
    (heq_of_eq (discreteSpaces_edge_endpoint _))

private abbrev generatorPoint {B : SmallSimplicialCategory.{0}}
    (E : cosimplicialThickening.obj ⦋1⦌ ⟶ B) :=
  generatorEndpointPath ≫ E.map (generatorEndpoint 0) (generatorEndpoint 1)

private abbrev generatorPairAction {B : SmallSimplicialCategory.{0}}
    (F E : cosimplicialThickening.obj ⦋1⦌ ⟶ B) :=
  generatorHomAction (B := B) (generatorPoint F) (generatorPoint E)

private theorem coherentGeneratorEdge_augmentation {H H' : FG} (g : H ⟶ H') :
    (coherentGeneratorEdge g).comp SSet.{0} (coherentRealizationOrdinaryAugmentation FG) =
      discreteNerveChain (ComposableArrows.mk₁ g) := by
  let a := (SSet.yonedaEquiv (X := base) (n := ⦋1⦌)).symm (ComposableArrows.mk₁ g)
  have h := coherentRealizationAdjunction_generator (𝟙 (coherentRealization.obj base)) a
  rw [show SSet.yonedaEquiv a = ComposableArrows.mk₁ g from Equiv.apply_symm_apply _ _] at h
  have hu : coherentRealizationAdjunction.homEquiv base (coherentRealization.obj base)
      (𝟙 _) = coherentRealizationAdjunction.unit.app base := by
    rw [Adjunction.homEquiv_unit, simplicialNerveFunctor.map_id]
    exact Category.comp_id _
  rw [hu, Category.comp_id] at h
  change coherentGeneratorEdge g = _ at h
  change coherentGeneratorEdge g ≫ coherentRealizationOrdinaryAugmentation FG = _
  rw [h, Category.assoc]
  exact coherentRealizationOrdinaryAugmentation_onSimplex (ComposableArrows.mk₁ g)

private theorem coherentGeneratorEdge_obj {H H' : FG} (g : H ⟶ H') (i : Fin 2) :
    (coherentGeneratorEdge g).obj (generatorEndpoint i) =
      realizedGenerator ((ComposableArrows.mk₁ g).obj i) := by
  have h := congrArg (fun E : (simplicialNerveFunctor.obj (realizationSingularCategory base)).obj
    (op ⦋1⦌) ↦ E.obj (generatorEndpoint i)) (printedGeneratorUnitEdge_eq g)
  exact h.symm.trans (printedGeneratorUnitEdge_obj g i)

open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)

private theorem generatorHomAction_homMap {B D : SmallSimplicialCategory.{0}}
    (F : B ⟶ D) {x y x' y' : B} {u v u' v' : D}
    (hx : F.obj x = u) (hy : F.obj y = v) (hx' : F.obj x' = u') (hy' : F.obj y' = v')
    (f : 𝟙_ SSet.{0} ⟶ (x' ⟶[SSet.{0}] x)) (g : 𝟙_ SSet.{0} ⟶ (y ⟶[SSet.{0}] y')) :
    generatorHomAction (B := B) f g ≫ homMap F hx' hy' =
      homMap F hx hy ≫ generatorHomAction (B := D) (f ≫ homMap F hx' hx) (g ≫ homMap F hy hy') := by
  subst u v u' v'
  simpa only [homMap, eqToHom_refl, Category.comp_id] using generatorHomAction_naturality F f g

private theorem generatorPoint_homMap {B D : SmallSimplicialCategory.{0}}
    (F : B ⟶ D) (E : cosimplicialThickening.obj ⦋1⦌ ⟶ B)
    (E' : cosimplicialThickening.obj ⦋1⦌ ⟶ D) (h : E.comp SSet.{0} F = E') :
    generatorPoint E ≫ homMap F
      (congrArg (fun T ↦ T.obj (generatorEndpoint 0)) h)
      (congrArg (fun T ↦ T.obj (generatorEndpoint 1)) h) = generatorPoint E' := by
  subst E'
  change generatorPoint E ≫ F.map _ _ ≫ 𝟙 _ = generatorEndpointPath ≫ (E.map _ _ ≫ F.map _ _)
  rw [Category.comp_id]
  exact Category.assoc _ _ _

/-- The endpoint label of an original edge in the coherent realization. -/
def coherentGeneratorLabel {H H' : FG} (g : H ⟶ H') :
    𝟙_ SSet.{0} ⟶ (realizedGenerator H ⟶[SSet.{0}] realizedGenerator H') :=
  generatorPoint (coherentGeneratorEdge g) ≫ eqToHom
    (congrArg₂ (fun x y : coherentRealization.obj base ↦ x ⟶[SSet.{0}] y)
      (coherentGeneratorEdge_obj g 0) (coherentGeneratorEdge_obj g 1))

/-- The constant point of the discrete Hom labelled by the original morphism. -/
def ordinaryGeneratorLabel {H H' : FG} (g : H ⟶ H') :
    𝟙_ SSet.{0} ⟶ ((show discreteSimplicialCategory (Cat.of FG) from H) ⟶[SSet.{0}]
      (show discreteSimplicialCategory (Cat.of FG) from H')) where
  app _ := ↾fun _ ↦ g
  naturality _ _ d := by
    apply ConcreteCategory.hom_ext
    intro t
    exact (discreteSimplicialHom_restrict (C := Cat.of FG) (x := H) (y := H') d g).symm

private theorem discreteGeneratorPoint {H H' : FG} (g : H ⟶ H') :
    generatorPoint (discreteNerveChain (ComposableArrows.mk₁ g)) = ordinaryGeneratorLabel g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  change (ComposableArrows.mk₁ g).map (homOfLE (show (0 : Fin 2) ≤ 1 from pathDownLE (i := generatorEndpoint 0) (j := generatorEndpoint 1) ((generatorEndpointPath.app d t).obj 0))) = g
  rfl

private theorem generatorPoint_homMap_transport {B D : SmallSimplicialCategory.{0}}
    (F : B ⟶ D) (E : cosimplicialThickening.obj ⦋1⦌ ⟶ B)
    {x y : B} (hx : E.obj (generatorEndpoint 0) = x) (hy : E.obj (generatorEndpoint 1) = y)
    (E' : cosimplicialThickening.obj ⦋1⦌ ⟶ D) (h : E.comp SSet.{0} F = E')
    (hx' : F.obj x = E'.obj (generatorEndpoint 0)) (hy' : F.obj y = E'.obj (generatorEndpoint 1)) :
    generatorPoint E ≫ eqToHom (congrArg₂ (fun a b : B ↦ a ⟶[SSet.{0}] b) hx hy) ≫
      homMap F hx' hy' = generatorPoint E' := by
  subst x y
  simpa only [congrArg₂, eqToHom_refl, Category.id_comp] using generatorPoint_homMap F E E' h

/-- The coherent endpoint label augments to the original ordinary arrow. -/
theorem coherentGeneratorLabel_augmentation {H H' : FG} (g : H ⟶ H') :
    coherentGeneratorLabel g ≫ generatorHomAugmentation H H' = ordinaryGeneratorLabel g := by
  rw [coherentGeneratorLabel, Category.assoc]
  exact (generatorPoint_homMap_transport (coherentRealizationOrdinaryAugmentation FG)
    (coherentGeneratorEdge g) (coherentGeneratorEdge_obj g 0) (coherentGeneratorEdge_obj g 1)
    _ (coherentGeneratorEdge_augmentation g) (coherentRealizationOrdinaryAugmentation_vertex H)
    (coherentRealizationOrdinaryAugmentation_vertex H')).trans (discreteGeneratorPoint g)

/-- Pre- and postcompose by the endpoint labels of the original generator edges. -/
def coherentGeneratorEdgeMap {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    (realizedGenerator G ⟶[SSet.{0}] realizedGenerator H) ⟶
      (realizedGenerator G' ⟶[SSet.{0}] realizedGenerator H') :=
  generatorHomAction (B := coherentRealization.obj base) (coherentGeneratorLabel f) (coherentGeneratorLabel g)

private theorem coherentGeneratorEdgeMap_augmentation {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    coherentGeneratorEdgeMap f g ≫ generatorHomAugmentation G' H' =
      generatorHomAugmentation G H ≫ generatorHomAction (B := discreteSimplicialCategory (Cat.of FG))
        (ordinaryGeneratorLabel f) (ordinaryGeneratorLabel g) := by
  have h := generatorHomAction_homMap (coherentRealizationOrdinaryAugmentation FG)
    (coherentRealizationOrdinaryAugmentation_vertex G) (coherentRealizationOrdinaryAugmentation_vertex H)
    (coherentRealizationOrdinaryAugmentation_vertex G') (coherentRealizationOrdinaryAugmentation_vertex H')
    (coherentGeneratorLabel f) (coherentGeneratorLabel g)
  change coherentGeneratorEdgeMap f g ≫ generatorHomAugmentation G' H' =
      generatorHomAugmentation G H ≫ generatorHomAction (B := discreteSimplicialCategory (Cat.of FG))
        (coherentGeneratorLabel f ≫ generatorHomAugmentation G' G)
        (coherentGeneratorLabel g ≫ generatorHomAugmentation H H') at h
  simpa only [coherentGeneratorLabel_augmentation] using h

private theorem generatorPoint_homMap_heq {B D : SmallSimplicialCategory.{0}}
    (F : B ⟶ D) (E : cosimplicialThickening.obj ⦋1⦌ ⟶ B)
    {x y : B} (hx : E.obj (generatorEndpoint 0) = x) (hy : E.obj (generatorEndpoint 1) = y)
    (E' : cosimplicialThickening.obj ⦋1⦌ ⟶ D) (h : E.comp SSet.{0} F = E') :
    HEq (generatorPoint E ≫ eqToHom (congrArg₂ (fun a b : B ↦ a ⟶[SSet.{0}] b) hx hy) ≫
      F.map x y) (generatorPoint E') := by
  subst x y E'
  change HEq (generatorPoint E ≫ 𝟙 _ ≫ F.map _ _) (generatorEndpointPath ≫ (E.map _ _ ≫ F.map _ _))
  rw [Category.id_comp]
  exact heq_of_eq (Category.assoc _ _ _)

private theorem generatorHomAction_heq {B : SmallSimplicialCategory.{0}} {x y x' y' u v u' v' : B}
    (hx : x = u) (hy : y = v) (hx' : x' = u') (hy' : y' = v')
    {f : 𝟙_ SSet.{0} ⟶ (x' ⟶[SSet.{0}] x)} {g : 𝟙_ SSet.{0} ⟶ (y ⟶[SSet.{0}] y')}
    {f' : 𝟙_ SSet.{0} ⟶ (u' ⟶[SSet.{0}] u)} {g' : 𝟙_ SSet.{0} ⟶ (v ⟶[SSet.{0}] v')}
    (hf : HEq f f') (hg : HEq g g') :
    HEq (generatorHomAction (B := B) f g) (generatorHomAction (B := B) f' g') := by
  subst u v u' v'
  rw [eq_of_heq hf, eq_of_heq hg]

private abbrev generatorEnrichmentUnit : coherentRealization.obj base ⟶ realizationSingularCategory base :=
  cgEnrichmentUnit (coherentRealization.obj base)

private abbrev singularGenerator (G : FG) : realizationSingularCategory base :=
  generatorEnrichmentUnit.obj (realizedGenerator G)

private theorem printedGeneratorUnitEdge_obj_original {A B : FG} (k : A ⟶ B) (i : Fin 2) :
    (printedGeneratorUnitEdge k).obj (generatorEndpoint i) =
      singularGenerator ((ComposableArrows.mk₁ k).obj i) :=
  (congrArg (fun E : cosimplicialThickening.obj ⦋1⦌ ⟶ realizationSingularCategory base ↦
    E.obj (generatorEndpoint i)) (printedGeneratorUnitEdge_eq k)).trans
    (congrArg generatorEnrichmentUnit.obj (coherentGeneratorEdge_obj k i))

private def transportedPrintedGeneratorLabel {A B : FG} (k : A ⟶ B) :
    𝟙_ SSet.{0} ⟶ (singularGenerator A ⟶[SSet.{0}] singularGenerator B) :=
  generatorPoint (printedGeneratorUnitEdge k) ≫ eqToHom
    (congrArg₂ (fun x y : realizationSingularCategory base ↦ x ⟶[SSet.{0}] y)
      (printedGeneratorUnitEdge_obj_original k 0) (printedGeneratorUnitEdge_obj_original k 1))

private theorem point_transport_heq {C : Type*} [Category C] {s a b : C}
    (h : a = b) (m : s ⟶ a) : HEq (m ≫ eqToHom h) m := by
  subst b
  exact heq_of_eq (Category.comp_id m)

private theorem transportedPrintedGeneratorLabel_heq {A B : FG} (k : A ⟶ B) :
    HEq (transportedPrintedGeneratorLabel k) (generatorPoint (printedGeneratorUnitEdge k)) :=
  point_transport_heq _ _

private theorem transportedPrintedGeneratorLabel_unit {A B : FG} (k : A ⟶ B) :
    transportedPrintedGeneratorLabel k =
      coherentGeneratorLabel k ≫ generatorEnrichmentUnit.map (realizedGenerator A) (realizedGenerator B) := by
  have h := generatorPoint_homMap_heq generatorEnrichmentUnit (coherentGeneratorEdge k)
    (coherentGeneratorEdge_obj k 0) (coherentGeneratorEdge_obj k 1)
    (printedGeneratorUnitEdge k) (printedGeneratorUnitEdge_eq k).symm
  have hl : HEq
      (coherentGeneratorLabel k ≫ generatorEnrichmentUnit.map (realizedGenerator A) (realizedGenerator B))
      (generatorPoint (printedGeneratorUnitEdge k)) := by
    unfold coherentGeneratorLabel
    rw [Category.assoc]
    exact h
  exact eq_of_heq ((transportedPrintedGeneratorLabel_heq k).trans hl.symm)

set_option backward.isDefEq.respectTransparency false in
private theorem printedGeneratorEdgeMap_forward_action {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    HEq ((printedGeneratorValueIso G H).inv ≫ printedGeneratorEdgeMap f g ≫
      (printedGeneratorValueIso G' H').hom)
      (generatorPairAction (B := realizationSingularCategory base)
        (printedGeneratorUnitEdge f) (printedGeneratorUnitEdge g)) := by
  -- Keep the reversed edge in its native opposite category; only its Hom point
  -- is compared with the forward one, using uniqueness of the length-one path.
  have h : HEq ((printedGeneratorValueIso G H).inv ≫ printedGeneratorEdgeMap f g ≫
      (printedGeneratorValueIso G' H').hom)
      (generatorHomAction (B := realizationSingularCategory base)
        (generatorEndpointPath ≫ (reversedPrintedGeneratorUnitEdge f).map
          (generatorEndpoint 0) (generatorEndpoint 1))
        (generatorEndpointPath ≫ (printedGeneratorUnitEdge g).map
          (generatorEndpoint 0) (generatorEndpoint 1))) :=
    printedGeneratorEdgeMap_singular f g
  have hr := reversedPrintedGeneratorUnitEdge_path f
  exact h.trans (congr_arg_heq (fun p ↦ generatorHomAction (B := realizationSingularCategory base)
    p (generatorPoint (printedGeneratorUnitEdge g))) hr)

private theorem printedGeneratorPairAction_transport {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    HEq (generatorPairAction (B := realizationSingularCategory base)
        (printedGeneratorUnitEdge f) (printedGeneratorUnitEdge g))
      (generatorHomAction (B := realizationSingularCategory base)
        (transportedPrintedGeneratorLabel f) (transportedPrintedGeneratorLabel g)) :=
  generatorHomAction_heq (B := realizationSingularCategory base)
    (printedGeneratorUnitEdge_obj_original f 1) (printedGeneratorUnitEdge_obj_original g 0)
    (printedGeneratorUnitEdge_obj_original f 0) (printedGeneratorUnitEdge_obj_original g 1)
    (transportedPrintedGeneratorLabel_heq f).symm (transportedPrintedGeneratorLabel_heq g).symm

private theorem printedGeneratorEdgeMap_unit_action {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    (printedGeneratorValueIso G H).inv ≫ printedGeneratorEdgeMap f g ≫ (printedGeneratorValueIso G' H').hom =
      generatorHomAction (B := realizationSingularCategory base)
        (coherentGeneratorLabel f ≫ generatorEnrichmentUnit.map (realizedGenerator G') (realizedGenerator G))
        (coherentGeneratorLabel g ≫ generatorEnrichmentUnit.map (realizedGenerator H) (realizedGenerator H')) := by
  have h : (printedGeneratorValueIso G H).inv ≫ printedGeneratorEdgeMap f g ≫
      (printedGeneratorValueIso G' H').hom = generatorHomAction (B := realizationSingularCategory base)
        (transportedPrintedGeneratorLabel f) (transportedPrintedGeneratorLabel g) :=
    eq_of_heq ((printedGeneratorEdgeMap_forward_action f g).trans (printedGeneratorPairAction_transport f g))
  rw [h, transportedPrintedGeneratorLabel_unit, transportedPrintedGeneratorLabel_unit]

set_option backward.isDefEq.respectTransparency false in
private theorem generatorHomToPrinted_edge {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    generatorHomToPrinted G H ≫ printedGeneratorEdgeMap f g =
      coherentGeneratorEdgeMap f g ≫ generatorHomToPrinted G' H' := by
  apply (cancel_mono (printedGeneratorValueIso G' H').hom).1
  simp only [generatorHomToPrinted, Category.assoc, printedGeneratorEdgeMap_unit_action,
    Iso.inv_hom_id, Category.comp_id]
  exact (generatorHomAction_naturality generatorEnrichmentUnit
    (coherentGeneratorLabel f) (coherentGeneratorLabel g)).symm

private abbrev includedHomAction {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    (inclusion.obj G ⟶ inclusion.obj H) ⟶ (inclusion.obj G' ⟶ inclusion.obj H') :=
  ↾fun h ↦ inclusion.map f ≫ h ≫ inclusion.map g

/-- The literal evaluated restricted Yoneda edge on the two original arrows. -/
def restrictedGeneratorEdge {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    spaces.{0}.obj (op ⦋1⦌) :=
  (uncurry discreteRestrictedYoneda).app (op ⦋1⦌)
    ⟨ULift.up (opObjEquiv.symm (ComposableArrows.mk₁ f)),
      inclusionNerve.app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ g))⟩

private theorem restrictedGeneratorEdge_value {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') (i : Fin 2) :
    ((restrictedGeneratorEdge f g).obj (generatorEndpoint i)).obj =
      restrictedGeneratorValue ((ComposableArrows.mk₁ f).obj i.rev) ((ComposableArrows.mk₁ g).obj i) := by
  have h := congrArg (fun s : spaces.{0}.obj (op ⦋1⦌) ↦ (s.obj (generatorEndpoint i)).obj)
    (restrictedGenerator_edge f g)
  refine h.trans ?_
  fin_cases i
  · exact (restrictedGeneratorValue_eq_const G H).symm
  · exact (restrictedGeneratorValue_eq_const G' H').symm

/-- The actual endpoint action transported to the original restricted generator values. -/
def restrictedGeneratorEdgeMap {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    restrictedGeneratorValue G H ⟶ restrictedGeneratorValue G' H' :=
  eqToHom (restrictedGeneratorEdge_value f g 0).symm ≫
    spaceEdgeAction (restrictedGeneratorEdge f g) ≫ eqToHom (restrictedGeneratorEdge_value f g 1)

set_option backward.isDefEq.respectTransparency false in
private theorem spaceEdgeAction_discrete {A B : Type} (k : A ⟶ B) :
    spaceEdgeAction (discreteSpaces.{0}.app (op ⦋1⦌) (ComposableArrows.mk₁ k)) =
      (SimplicialObject.const (Type 0)).map k := by
  let s := discreteSpaces.{0}.app (op ⦋1⦌) (ComposableArrows.mk₁ k)
  change lift (𝟙 _) (toUnit _ ≫ spaceEdgeEndpoint s) ≫ (ihom.ev _).app _ = _
  have h : spaceEdgeEndpoint s = MonoidalClosed.curry' ((SimplicialObject.const (Type 0)).map k) :=
    discreteSpaces_edge_endpoint k
  rw [h]
  change MonoidalClosed.uncurry' (MonoidalClosed.curry' ((SimplicialObject.const (Type 0)).map k)) = _
  exact MonoidalClosed.uncurry'_curry' _

private theorem restrictedGeneratorEdgeMap_const {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    restrictedGeneratorEdgeMap f g =
      eqToHom (restrictedGeneratorValue_eq_const G H) ≫
        (SimplicialObject.const (Type 0)).map (includedHomAction f g) ≫
        eqToHom (restrictedGeneratorValue_eq_const G' H').symm := by
  have he := (congr_arg_heq spaceEdgeAction (restrictedGenerator_edge f g)).trans
    (heq_of_eq (spaceEdgeAction_discrete (includedHomAction f g)))
  exact eq_of_heq ((transportArrow_heq (restrictedGeneratorEdge_value f g 0)
    (restrictedGeneratorEdge_value f g 1) _).trans (he.trans
    (transportArrow_heq (restrictedGeneratorValue_eq_const G H).symm
      (restrictedGeneratorValue_eq_const G' H').symm _).symm))

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedGeneratorValueIso_edge {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    (restrictedGeneratorValueIso G H).hom ≫ restrictedGeneratorEdgeMap f g =
      generatorHomAction (B := discreteSimplicialCategory (Cat.of FG)) (ordinaryGeneratorLabel f)
        (ordinaryGeneratorLabel g) ≫ (restrictedGeneratorValueIso G' H').hom := by
  let e := eqToIso (restrictedGeneratorValue_eq_const G H)
  let e' := eqToIso (restrictedGeneratorValue_eq_const G' H')
  let F := SimplicialObject.const (Type 0)
  let k := includedHomAction f g
  let j (X Y : FG) := (discreteGeneratorHomIso X Y).hom ≫
    F.map (Functor.FullyFaithful.ofFullyFaithful inclusion).homEquiv.toIso.hom
  let a := generatorHomAction (B := discreteSimplicialCategory (Cat.of FG))
    (ordinaryGeneratorLabel f) (ordinaryGeneratorLabel g)
  have h : j G H ≫ F.map k = a ≫ j G' H' := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro t
    change inclusion.map f ≫ inclusion.map t ≫ inclusion.map g = inclusion.map (f ≫ t ≫ g)
    simp only [Functor.map_comp]
  rw [restrictedGeneratorEdgeMap_const]
  change (j G H ≫ e.inv) ≫ e.hom ≫ F.map k ≫ e'.inv = a ≫ j G' H' ≫ e'.inv
  simp only [Category.assoc, Iso.inv_hom_id_assoc, reassoc_of% h]

private theorem generatorHomToRestricted_edge {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    coherentGeneratorEdgeMap f g ≫ generatorHomToRestricted G' H' =
      generatorHomToRestricted G H ≫ restrictedGeneratorEdgeMap f g := by
  simp only [generatorHomToRestricted, Category.assoc, restrictedGeneratorValueIso_edge]
  exact (reassoc_of% (coherentGeneratorEdgeMap_augmentation f g))
    (restrictedGeneratorValueIso G' H').hom

private theorem const_map_cancel_of_components {X Y : SSet.{0}} {A : Type}
    (u : X ⟶ Y) (hu : Function.Surjective (mapπ₀ u))
    (p q : Y ⟶ (SimplicialObject.const (Type 0)).obj A) (h : u ≫ p = u ≫ q) : p = q := by
  let Z : SSet.{0} := (SimplicialObject.const (Type 0)).obj A
  let lab : π₀ Z → A := π₀.lift (fun a ↦ a) (by
    intro a b e
    exact e.src_eq.symm.trans e.tgt_eq)
  have hπ (c : π₀ Y) : mapπ₀ p c = mapπ₀ q c := by
    obtain ⟨x, rfl⟩ := hu c
    rw [← mapπ₀_comp_apply, ← mapπ₀_comp_apply, h]
  have hv (y : Y _⦋0⦌) : p.app (op ⦋0⦌) y = q.app (op ⦋0⦌) y :=
    congrArg lab (hπ (π₀.mk y))
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  let δ : d ⟶ op ⦋0⦌ := (⦋0⦌.const d.unop 0).op
  exact (ConcreteCategory.congr_hom (p.naturality δ) t).symm.trans
    ((hv (Y.map δ t)).trans (ConcreteCategory.congr_hom (q.naturality δ) t))

/-- The generator comparison commutes with the actual evaluated edge for an
original contravariant indexing morphism and covariant parameter morphism. -/
theorem printedToRestrictedGeneratorValue_edge {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    printedGeneratorEdgeMap f g ≫ printedToRestrictedGeneratorValue G' H' =
      printedToRestrictedGeneratorValue G H ≫ restrictedGeneratorEdgeMap f g := by
  -- In constant coordinates, the unit leg can be cancelled using surjectivity on π₀.
  let e := eqToIso (restrictedGeneratorValue_eq_const G' H')
  apply (cancel_mono e.hom).1
  apply const_map_cancel_of_components (generatorHomToPrinted G H)
  · exact (isIso_iff_bijective _).1 (simplicialGeometricWeakEquivalences_invertedBy_components _
      (generatorHomToPrinted_weakEquivalence G H)) |>.2
  · have h := calc
      generatorHomToPrinted G H ≫ printedGeneratorEdgeMap f g ≫ printedToRestrictedGeneratorValue G' H' =
          coherentGeneratorEdgeMap f g ≫ generatorHomToRestricted G' H' := by
        rw [← Category.assoc, generatorHomToPrinted_edge, Category.assoc, generatorHom_comparison]
      _ = generatorHomToRestricted G H ≫ restrictedGeneratorEdgeMap f g := generatorHomToRestricted_edge f g
      _ = generatorHomToPrinted G H ≫ printedToRestrictedGeneratorValue G H ≫ restrictedGeneratorEdgeMap f g := by
        rw [← generatorHom_comparison, Category.assoc]
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom) h).trans (Category.assoc _ _ _))

/-- Restricted Yoneda takes a generator pair to a discrete homotopy type. -/
theorem restrictedGeneratorValue_zeroTruncated (G H : FG) :
    IsHomotopyTruncated 0 (restrictedGeneratorValue G H) := by
  rw [restrictedGeneratorValue_eq_const]
  exact isHomotopyTruncated_zero_const _

/-- The actual printed Yoneda evaluation at a generator pair is zero-truncated. -/
theorem printedGeneratorValue_zeroTruncated (G H : FG) :
    IsHomotopyTruncated 0 (printedGeneratorValue G H) :=
  (isHomotopyTruncated_iff_of_geometricWeakEquivalence
    (printedToRestrictedGeneratorValue_weakEquivalence G H) 0).2
    (restrictedGeneratorValue_zeroTruncated G H)

private theorem exists_generatorPair
    (z : ((SSet.uliftFunctor.{1, 0}).obj base.op ⊗
      (SSet.uliftFunctor.{1, 0}).obj base).obj (op ⦋0⦌)) :
    ∃ G H : FG, z = (printedYonedaEvaluationVertex (nerveEquiv.symm G),
      ULift.up (nerveEquiv.symm H)) := by
  obtain ⟨⟨x⟩, ⟨y⟩⟩ := z
  refine ⟨nerveEquiv (opObjEquiv x), nerveEquiv y, ?_⟩
  have hx : nerveEquiv.symm (nerveEquiv (opObjEquiv x) : FG) = opObjEquiv x :=
    nerveEquiv.symm_apply_apply _
  have hy : nerveEquiv.symm (nerveEquiv y : FG) = y := nerveEquiv.symm_apply_apply _
  change (ULift.up x, ULift.up y) =
    (ULift.up (opObjEquiv.symm (nerveEquiv.symm (nerveEquiv (opObjEquiv x) : FG))),
      ULift.up (nerveEquiv.symm (nerveEquiv y : FG)))
  rw [hx, hy, Equiv.symm_apply_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every vertex of the whole uncurried printed generator diagram is
zero-truncated. -/
theorem printedGeneratorEvaluation_zeroTruncated
    (z : ((SSet.uliftFunctor.{1, 0}).obj base.op ⊗
      (SSet.uliftFunctor.{1, 0}).obj base).obj (op ⦋0⦌)) :
    IsHomotopyTruncated 0
      (spaces.vertexEquiv ((uncurry (printedYonedaEmbedding base)).app (op ⦋0⦌) z)).obj := by
  obtain ⟨G, H, rfl⟩ := exists_generatorPair z
  rw [printedGeneratorEvaluation_vertex]
  exact printedGeneratorValue_zeroTruncated G H

/-- The corresponding restricted generator diagram takes values in zero-truncated
spaces at every vertex of its domain. -/
theorem restrictedGeneratorEvaluation_zeroTruncated
    (z : ((SSet.uliftFunctor.{1, 0}).obj base.op ⊗
      (SSet.uliftFunctor.{1, 0}).obj base).obj (op ⦋0⦌)) :
    IsHomotopyTruncated 0 (spaces.vertexEquiv
      ((uncurry (inclusionNerve ≫ discreteRestrictedYoneda)).app (op ⦋0⦌) z)).obj := by
  obtain ⟨G, H, rfl⟩ := exists_generatorPair z
  rw [uncurry_natural_left]
  exact restrictedGeneratorValue_zeroTruncated G H

set_option backward.isDefEq.respectTransparency false in
/-- An equivalence of the whole evaluated generator diagrams gives the
comparison of the actual curried generator functors. -/
theorem generatorComparison_of_uncurry
    (h : AreHomotopic (uncurry (printedYonedaEmbedding base))
      (uncurry (inclusionNerve ≫ discreteRestrictedYoneda))) :
    AreHomotopic (printedYonedaEmbedding base) (inclusionNerve ≫ discreteRestrictedYoneda) := by
  have : (printedPresheaves base).Quasicategory := functorSimplicialSet_quasicategory _ _
  apply (areHomotopic_iff_areLeftHomotopic _ _).2
  change AreLeftHomotopic (C := functorSimplicialSet ((SSet.uliftFunctor.{1, 0}).obj base.op) spaces.{0})
    (printedYonedaEmbedding base) (inclusionNerve ≫ discreteRestrictedYoneda)
  simpa only [curry_uncurry] using
    (areLeftHomotopic_curry_iff _ _).2 ((areHomotopic_iff_areLeftHomotopic _ _).1 h)

end

end HigherToposTheory.AbelianGroupInfinityIndComparison
