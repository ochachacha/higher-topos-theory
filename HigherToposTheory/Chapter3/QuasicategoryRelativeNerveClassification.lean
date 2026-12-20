module

public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter3.CartesianEquivalences
public import HigherToposTheory.Chapter3.MarkedAnodyne
public import HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
public import HigherToposTheory.Chapter3.MarkedMappingOverPoint
public import HigherToposTheory.Chapter3.MarkedOppositeMappingSpaces
public import HigherToposTheory.Chapter3.MarkedRelativeNerve
public import HigherToposTheory.Chapter3.OrdinaryOppositeMarkedPresheaf
public import HigherToposTheory.Chapter3.RelativeNerveCocartesian
public import HigherToposTheory.Chapter3.RelativeNerveFiberEquivalence
public import HigherToposTheory.Chapter3.RelativeNerveJoinedEdge
public import HigherToposTheory.Chapter3.RelativeNerveUnstraightening
public import Mathlib.AlgebraicTopology.Quasicategory.StrictBicategory
import all HigherToposTheory.Chapter2.CoherentUnstraighteningRightFibration
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter3.AbsoluteMarkedEquivalences
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedDerivedUnit
import all HigherToposTheory.Chapter3.MarkedMappingOverPoint
import all HigherToposTheory.Chapter3.MarkedModelTransport
import HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction
import all HigherToposTheory.Chapter3.MarkedSliceAdjunctions
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
import all HigherToposTheory.Chapter3.RelativeNerveFiberEquivalence
import all HigherToposTheory.Chapter3.SharpCoherentUnstraightening
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.CategoricalLocalizationHoms
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import all LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.SimplicialLeftAdjointMonomorphisms

/-!
# Classification of relative nerves of quasicategory diagrams

HTT Proposition 3.2.5.21 identifies the original relative nerve with the
coCartesian fibration classified by the nerve of its strict diagram. The
actual comparison on the opposite base preserves markings. Marked
straightening's lifting theorem gives Cartesian fibrancy of its target.
The original strict-fiber map is the mate of the Q maximum projection,
which is a categorical equivalence on every quasicategory. The
fiberwise comparison gives the required equivalence over the base.

[April 9, 2017 source, PDF p. 222](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=222)
-/

universe u

section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen


namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

/-- The ordinary quasicategories with the simplicial enrichment in which
only the equivalences in each functor quasicategory are retained. -/
@[expose] public def QuasicategoriesWithEquivalenceHoms := SSet.QCat.{u}

namespace QuasicategoriesWithEquivalenceHoms

public abbrev base (X : QuasicategoriesWithEquivalenceHoms.{u}) : SSet.QCat.{u} := X

public instance : Category.{u} QuasicategoriesWithEquivalenceHoms.{u} :=
  inferInstanceAs (Category.{u} SSet.QCat.{u})

public abbrev HomCore (X Y : QuasicategoriesWithEquivalenceHoms.{u}) : SSet.{u} :=
  (equivalenceCore ((ihom (base X).obj).obj (base Y).obj) : SSet.{u})

private abbrev coreInclusion (X Y : QuasicategoriesWithEquivalenceHoms.{u}) :
    HomCore X Y ⟶ (ihom (base X).obj).obj (base Y).obj :=
  (equivalenceCore _).ι

private theorem homCore_kan (X Y : QuasicategoriesWithEquivalenceHoms.{u}) : (HomCore X Y).KanComplex := by
  have : (base Y).obj.Quasicategory := (base Y).property
  exact kanComplex_equivalenceCore _

private instance : (𝟙_ SSet.{u}).KanComplex :=
  (isFibrant_iff_of_isTerminal (𝟙 _) CartesianMonoidalCategory.isTerminalTensorUnit).2 inferInstance

private instance (X Y : SSet.{u}) [X.KanComplex] [Y.KanComplex] :
    (X ⊗ Y).KanComplex := kanComplex_tensor _ _

public def coreIdentity (X : QuasicategoriesWithEquivalenceHoms.{u}) :
    𝟙_ SSet.{u} ⟶ HomCore X X :=
  (equivalenceCoreLiftEquiv _ _).symm (MonoidalClosed.id (base X).obj)

public def coreComposition (X Y Z : QuasicategoriesWithEquivalenceHoms.{u}) :
    HomCore X Y ⊗ HomCore Y Z ⟶ HomCore X Z := by
  let : (HomCore X Y).KanComplex := homCore_kan X Y
  let : (HomCore Y Z).KanComplex := homCore_kan Y Z
  exact (equivalenceCoreLiftEquiv _ _).symm
    ((coreInclusion X Y ⊗ₘ coreInclusion Y Z) ≫ MonoidalClosed.comp _ _ _)

@[reassoc]
private theorem coreIdentity_inclusion (X : QuasicategoriesWithEquivalenceHoms.{u}) :
    coreIdentity X ≫ coreInclusion X X = MonoidalClosed.id (base X).obj := by
  unfold coreIdentity
  exact (equivalenceCoreLiftEquiv _ _).apply_symm_apply _

@[reassoc]
private theorem coreComposition_inclusion (X Y Z : QuasicategoriesWithEquivalenceHoms.{u}) :
    coreComposition X Y Z ≫ coreInclusion X Z =
      (coreInclusion X Y ⊗ₘ coreInclusion Y Z) ≫ MonoidalClosed.comp _ _ _ := by
  unfold coreComposition
  let : (HomCore X Y).KanComplex := homCore_kan X Y
  let : (HomCore Y Z).KanComplex := homCore_kan Y Z
  exact (equivalenceCoreLiftEquiv _ _).apply_symm_apply _

private def ordinaryHomEquiv (X Y : QuasicategoriesWithEquivalenceHoms.{u}) :
    (X ⟶ Y) ≃ ((base X).obj ⟶ (base Y).obj) where
  toFun f := f.hom
  invFun f := ObjectProperty.homMk f
  left_inv f := by apply ObjectProperty.hom_ext; rfl
  right_inv _ := rfl

public def coreHomEquiv {X Y : QuasicategoriesWithEquivalenceHoms.{u}} :
    (X ⟶ Y) ≃ (𝟙_ SSet.{u} ⟶ HomCore X Y) :=
  (ordinaryHomEquiv X Y).trans
    (curryHomEquiv'.trans (equivalenceCoreLiftEquiv _ _).symm)

private theorem coreHomEquiv_inclusion {X Y : QuasicategoriesWithEquivalenceHoms.{u}}
    (f : X ⟶ Y) :
    coreHomEquiv f ≫ coreInclusion X Y = curry' f.hom :=
  (equivalenceCoreLiftEquiv _ _).apply_symm_apply _

public instance : SimplicialCategory QuasicategoriesWithEquivalenceHoms.{u} where
  Hom := HomCore
  id := coreIdentity
  comp := coreComposition
  id_comp X Y := by
    apply (cancel_mono (coreInclusion X Y)).1
    have h : MonoidalClosed.id (base X).obj ⊗ₘ coreInclusion X Y =
        (𝟙 _ ⊗ₘ coreInclusion X Y) ≫ (MonoidalClosed.id (base X).obj ⊗ₘ 𝟙 _) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    rw [Category.assoc, Category.assoc, coreComposition_inclusion, Category.id_comp]
    rw [← Category.assoc (coreIdentity X ▷ HomCore X Y), ← tensorHom_id,
      tensorHom_comp_tensorHom, coreIdentity_inclusion, Category.id_comp, h,
      id_tensorHom, tensorHom_id]
    simp only [Category.assoc, ← leftUnitor_inv_naturality_assoc, MonoidalClosed.id_comp,
      Category.comp_id]
  comp_id X Y := by
    apply (cancel_mono (coreInclusion X Y)).1
    have h : coreInclusion X Y ⊗ₘ MonoidalClosed.id (base Y).obj =
        (coreInclusion X Y ⊗ₘ 𝟙 _) ≫ (𝟙 _ ⊗ₘ MonoidalClosed.id (base Y).obj) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
    rw [Category.assoc, Category.assoc, coreComposition_inclusion, Category.id_comp]
    rw [← Category.assoc (HomCore X Y ◁ coreIdentity Y), ← id_tensorHom,
      tensorHom_comp_tensorHom, coreIdentity_inclusion, Category.id_comp, h,
      id_tensorHom, tensorHom_id]
    simp only [Category.assoc, ← rightUnitor_inv_naturality_assoc, MonoidalClosed.comp_id,
      Category.comp_id]
  assoc W X Y Z := by
    apply (cancel_mono (coreInclusion W Z)).1
    simp only [Category.assoc, coreComposition_inclusion]
    rw [← Category.assoc (coreComposition W X Y ▷ _), ← tensorHom_id, tensorHom_comp_tensorHom,
      coreComposition_inclusion, Category.id_comp,
      ← Category.assoc (_ ◁ coreComposition X Y Z), ← id_tensorHom, tensorHom_comp_tensorHom,
      coreComposition_inclusion, Category.id_comp]
    have hl : (((coreInclusion W X ⊗ₘ coreInclusion X Y) ≫ MonoidalClosed.comp _ _ _) ⊗ₘ
        coreInclusion Y Z) = ((coreInclusion W X ⊗ₘ coreInclusion X Y) ⊗ₘ coreInclusion Y Z) ≫
          (MonoidalClosed.comp (base W).obj (base X).obj (base Y).obj ▷ _) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Category.comp_id]
    have hr : (coreInclusion W X ⊗ₘ ((coreInclusion X Y ⊗ₘ coreInclusion Y Z) ≫
        MonoidalClosed.comp _ _ _)) = (coreInclusion W X ⊗ₘ (coreInclusion X Y ⊗ₘ coreInclusion Y Z)) ≫
          (_ ◁ MonoidalClosed.comp (base X).obj (base Y).obj (base Z).obj) := by
      rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.comp_id]
    rw [hl, hr]
    simp only [Category.assoc, ← associator_inv_naturality_assoc, MonoidalClosed.assoc]

  homEquiv := coreHomEquiv
  homEquiv_id X := by
    apply (cancel_mono (coreInclusion X X)).1
    change coreHomEquiv (𝟙 X) ≫ coreInclusion X X = coreIdentity X ≫ coreInclusion X X
    rw [coreHomEquiv_inclusion, coreIdentity_inclusion]
    exact curry'_id _
  homEquiv_comp {X Y Z} f g := by
    apply (cancel_mono (coreInclusion X Z)).1
    change coreHomEquiv (f ≫ g) ≫ coreInclusion X Z =
      ((λ_ (𝟙_ SSet.{u})).inv ≫ (coreHomEquiv f ⊗ₘ coreHomEquiv g) ≫
        coreComposition X Y Z) ≫ coreInclusion X Z
    simp only [coreHomEquiv_inclusion, Category.assoc, coreComposition_inclusion]
    rw [tensorHom_comp_tensorHom_assoc, coreHomEquiv_inclusion, coreHomEquiv_inclusion]
    exact curry'_comp f.hom g.hom

public instance (X Y : QuasicategoriesWithEquivalenceHoms.{u}) :
    (X ⟶[SSet.{u}] Y).KanComplex :=
  homCore_kan X Y

end QuasicategoriesWithEquivalenceHoms

/-- The coherent nerve of the locally Kan category of quasicategories with
cores of their functor quasicategories as homs. -/
public abbrev quasicategoryOfQuasicategories : SSet.{u + 1} :=
  CategoryTheory.SimplicialNerve QuasicategoriesWithEquivalenceHoms.{u}

public instance : quasicategoryOfQuasicategories.{u}.Quasicategory :=
  SimplicialNerve.quasicategory QuasicategoriesWithEquivalenceHoms.{u}

namespace RelativeNerve

variable {C : Type u} [SmallCategory C]

/-- The original strict diagram regarded as a diagram in the simplicial
category whose nerve is the infinity-category of quasicategories. -/
@[expose] public def strictQuasicategoryDiagram (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).Quasicategory) :
    C ⥤ QuasicategoriesWithEquivalenceHoms.{u} where
  obj a := ⟨F.obj a, hF a⟩
  map f := ObjectProperty.homMk (F.map f)
  map_id a := by
    apply ObjectProperty.hom_ext
    exact F.map_id a
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact F.map_comp f g

/-- HTT's literal `N(f)` from the original indexing nerve. The universe
lift places the small nerve in the object universe of quasicategories. -/
@[expose] public def strictQuasicategoryDiagramNerve (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).Quasicategory) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⟶ quasicategoryOfQuasicategories.{u} :=
  (show (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⟶ nerve QuasicategoriesWithEquivalenceHoms.{u}
    from { app := fun _ ↦ ↾fun c ↦ c.down ⋙ strictQuasicategoryDiagram F hF
           naturality := fun _ _ _ ↦ rfl }) ≫
    ordinaryToSimplicialNerve QuasicategoriesWithEquivalenceHoms.{u}

/-- The literal classifying nerve has the original value at every vertex. -/
public theorem strictQuasicategoryDiagramNerve_vertex
    (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).Quasicategory) (a : C) :
    simplicialNerveVertexEquiv QuasicategoriesWithEquivalenceHoms.{u}
      ((strictQuasicategoryDiagramNerve F hF).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm a))) =
        (strictQuasicategoryDiagram F hF).obj a := rfl

/-- The literal classifying nerve sends an ordinary arrow to the given
diagram map, regarded as a vertex of the core of the functor quasicategory. -/
public theorem strictQuasicategoryDiagramNerve_edge
    (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).Quasicategory)
    {a b : C} (f : a ⟶ b) :
    ((strictQuasicategoryDiagramNerve F hF).app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f))).map
      (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 1)) =
        CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u}
          ((strictQuasicategoryDiagram F hF).map f) := by
  change (ordinaryChainSimplex (ComposableArrows.mk₁ f ⋙ strictQuasicategoryDiagram F hF)).map _ _ = _
  exact ordinaryChainSimplex_map _ _ _ (by decide)

end RelativeNerve

end

end HigherToposTheory

end

section

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories hiding rightMappingRealization
open CartesianMonoidalCategory (fst)


namespace HigherToposTheory.RelativeNerve

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option quotPrecheck false

local notation "Q" => HigherToposTheory.rightMappingRealization
local notation "U" => rightMappingSingular HigherToposTheory.coherentRealizationObjectsIso
local notation "adj" => coherentRightMappingAdjunction
local notation "πQ" => coherentRightMappingProjection
local notation "W" => SSet.categoricalEquivalences
local notation "L" => SSet.categoricalEquivalences.Q

private theorem categoricalEquivalences_rightMappingRealization_map
    {X Y : SSet.{u}} (f : X ⟶ Y) (hf : W f) :
    W ((Q).map f) := by
  refine (W).of_postcomp _ ((πQ).app Y) (coherentRightMappingProjection_categoricalEquivalence Y) ?_
  rw [(πQ).naturality f]
  exact (W).comp_mem _ _ (coherentRightMappingProjection_categoricalEquivalence X) hf

/-- Q-singular preserves quasicategories by transporting the monomorphic
categorical equivalence tests along the actual Q-realization adjunction. -/
theorem quasicategory_rightMappingSingular_obj (X : SSet.{u}) [X.Quasicategory] :
    ((U).obj X).Quasicategory := by
  let : HigherToposTheory.rightMappingRealization.{u}.PreservesMonomorphisms :=
    preservesMonomorphisms_of_projection (adj) πQ
  have hX := (quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance
  have hQ : categoricalFibrations ((U).map (terminal.from X)) := by
    intro A B i hi
    let : Mono i := hi.1
    exact ((adj).hasLiftingProperty_iff i (terminal.from X)).1
      (hX ((Q).map i) ⟨inferInstance, categoricalEquivalences_rightMappingRealization_map i hi.2⟩)
  let : (rightMappingSingular coherentRealizationObjectsIso.{u}).IsRightAdjoint := (adj).isRightAdjoint
  let e := (terminalIsTerminal.isTerminalObj (U)).uniqueUpToIso
    (terminalIsTerminal (C := SSet.{u}))
  have he : (U).map (terminal.from X) ≫ e.hom = terminal.from ((U).obj X) :=
    terminal.hom_ext _ _
  apply (quasicategory_iff_categoricalFibrations_terminal_from _).2
  rw [← he]
  exact (categoricalFibrations.cancel_right_of_respectsIso _ _).2 hQ

private theorem map_right_eq_of_map_eq {A X : SSet.{u}} [X.Quasicategory] {f g : A ⟶ X}
    (h : (L).map f = (L).map g) :
    (L).map ((U).map f) = (L).map ((U).map g) := by
  have hClass := (categoricalLocalization_map_eq_iff (L) f g).1 h
  change ((U) ⋙ (L)).map f = ((U) ⋙ (L)).map g
  apply map_eq_of_functionSpaceIsoClass_eq_of_isIso_cylinder _ ?_ hClass
  apply (W).Q_inverts
  apply categoricalEquivalence_of_rlp_monomorphisms
  let : HigherToposTheory.rightMappingRealization.{u}.PreservesMonomorphisms := preservesMonomorphisms_of_projection (adj) πQ
  intro B C i hi
  let : Mono i := hi
  exact ((adj).hasLiftingProperty_iff i (fst A coherentIso.{u})).1
    (coherentIso.rlp_cylinder_fst A ((Q).map i) inferInstance)

/-- The mate of the actual maximum projection is a categorical equivalence
for every quasicategory, without a Kan hypothesis. -/
theorem categoricalEquivalences_rightMappingProjectionMate (X : SSet.{u}) [X.Quasicategory] :
    W ((projectionMate (adj) πQ).app X) := by
  let s : X ⟶ (U).obj X := (projectionMate (adj) πQ).app X
  let ε : (Q).obj ((U).obj X) ⟶ X := (adj).counit.app X
  have hπ (T : SSet.{u}) : IsIso ((L).map ((πQ).app T)) :=
    (W).Q_inverts _ (coherentRightMappingProjection_categoricalEquivalence T)
  obtain ⟨r, hr⟩ := categoricalLocalization_map_surjective (L) ((U).obj X) X
    (inv ((L).map ((πQ).app ((U).obj X))) ≫ (L).map ε)
  have hpre : (L).map ((πQ).app ((U).obj X) ≫ r) = (L).map ε := by
    rw [Functor.map_comp, hr, IsIso.hom_inv_id_assoc]
  have heq : (L).map ((Q).map r ≫ (πQ).app X) = (L).map ε := by
    rw [(πQ).naturality r]
    exact hpre
  apply (isIso_map_iff_categoricalEquivalences (L) s).1
  refine ⟨⟨(L).map r, ?_, ?_⟩⟩
  · apply (cancel_epi ((L).map ((πQ).app X))).1
    calc
      _ = (L).map ((πQ).app X ≫ s ≫ r) := by rw [Functor.map_comp, Functor.map_comp]
      _ = (L).map ((Q).map s ≫ ((Q).map r ≫ (πQ).app X)) := by
        congr 1
        erw [← Category.assoc, ← (πQ).naturality s, Category.assoc, ← (πQ).naturality r]
      _ = (L).map ((Q).map s ≫ ε) := by
        erw [Functor.map_comp, heq, ← Functor.map_comp]
      _ = (L).map ((πQ).app X) := congrArg (L).map (projectionMate_counit (adj) πQ X)
      _ = _ := (Category.comp_id _).symm
  · have h := map_right_eq_of_map_eq (X := X) heq
    have hs : r ≫ s = ((adj).homEquiv ((U).obj X) X) ((Q).map r ≫ (πQ).app X) :=
      ((adj).homEquiv_naturality_left r ((πQ).app X)).symm
    rw [← Functor.map_comp, hs, (adj).homEquiv_apply, Functor.map_comp, h,
      ← Functor.map_comp, ← (adj).homEquiv_apply]
    dsimp only [ε]
    erw [← (adj).homEquiv_symm_id, Equiv.apply_symm_apply]
    exact (L).map_id ((U).obj X)

variable {C : Type u} [SmallCategory C]

/-- The original fiber map from the opposite diagram value to the strict
fiber of coherent unstraightening is a categorical equivalence. -/
public theorem categoricalEquivalences_relativeNerveCoherentFiberMap
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).Quasicategory) (a : C) :
    W (relativeNerveCoherentFiberMap F a) := by
  let : (F.obj a).Quasicategory := hF a
  let : (F.obj a).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let e := ordinaryOppositeUnstraighteningFiberSingularIso F a
  apply (W).of_postcomp _ e.hom ((W).of_isIso _)
  rw [relativeNerveCoherentFiberMap_eq_projectionMate]
  exact categoricalEquivalences_rightMappingProjectionMate (F.obj a).op

end

end HigherToposTheory.RelativeNerve

end

section

open CategoryTheory EnrichedCategory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet HigherToposTheory
open HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories (opEdgeMap)
open scoped Simplicial

/- The original joined-edge marking comparison follows windshower's checked
   consumer in Hub #2934. The proof uses the #2906 joined-edge calculation
   and the #2934 ordinary opposite marked presheaf. -/
namespace HigherToposTheory.RelativeNerve
noncomputable section
variable {C : Type u} [SmallCategory C]

private theorem cast_marked_iff {B : SmallSimplicialCategory.{u}} (G : MarkedSimplicialPresheafDiagram B)
    {i j : B} (h : i = j) (e : (Δ[1] : SSet.{u}) ⟶ G.diagram.presheaf.value i) :
    e ∈ G.marked i ↔ e ≫ eqToHom (congrArg G.diagram.presheaf.value h) ∈ G.marked j := by
  subst j
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem on_relative_simplex (F : C ⥤ MarkedSSet.{u})
    (x : Simplex (F ⋙ MarkedSSet.forget) 1) :
    relativeOppositeEdge x ∈ (markedRelativeNerve F).op.marked ↔
    relativeOppositeEdge x ≫ (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)).left ∈
      (coherentMarkedUnstraightening (ordinaryOppositeAugmentation C) (ordinaryOppositeMarkedPresheaf F)).left.marked := by
  rw [MarkedSSet.mem_op_marked_iff, mem_markedRelativeNerve_iff, mem_coherentMarkedUnstraightening_iff]
  have hx : SSet.yonedaEquiv (MarkedSSet.unopEdge (relativeOppositeEdge x)) = x := by
    rw [MarkedSSet.yonedaEquiv_unopEdge, relativeOppositeEdge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  unfold RelativeNerve.edgeTargetValue
  rw [hx]
  change x.value 1 ∈ (F.obj (x.base.obj 1)).marked ↔ _
  let M := ordinaryOppositeMarkedPresheaf F
  let φ := ordinaryOppositeAugmentation C
  let e := relativeOppositeEdge x ≫ (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)).left
  have hl : straighteningEdgeLabel ((coherentUnstraighteningFunctor φ).obj M.diagram).hom φ e =
      op (x.base.obj 1) := relativeNerveJoinedEdge_label x
  have he : coherentUnstraighteningJoinedEdge φ M.diagram e ≫
      eqToHom (congrArg M.diagram.presheaf.value hl) = opEdgeMap (x.value 1) := relativeNerveJoinedEdge_eq x
  change _ ↔ coherentUnstraighteningJoinedEdge φ M.diagram e ∈
    M.marked (straighteningEdgeLabel ((coherentUnstraighteningFunctor φ).obj M.diagram).hom φ e)
  refine Iff.trans ?_ (cast_marked_iff M hl (coherentUnstraighteningJoinedEdge φ M.diagram e)).symm
  rw [he]
  change x.value 1 ∈ (F.obj (x.base.obj 1)).marked ↔
    MarkedSSet.unopEdge (opEdgeMap (x.value 1)) ∈ (F.obj (x.base.obj 1)).marked
  rw [MarkedSSet.unopEdge_opEdgeMap]

set_option backward.isDefEq.respectTransparency false in
/-- Mark preservation and reflection for the actual comparison with the marked relative nerve. -/
theorem markedRelativeNerve_comparison_mem_iff (F : C ⥤ MarkedSSet.{u})
    (e : (Δ[1] : SSet.{u}) ⟶ (relativeNerve (F ⋙ MarkedSSet.forget)).op) :
    e ∈ (markedRelativeNerve F).op.marked ↔
    e ≫ (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)).left ∈
      (coherentMarkedUnstraightening (ordinaryOppositeAugmentation C) (ordinaryOppositeMarkedPresheaf F)).left.marked := by
  let G := F ⋙ MarkedSSet.forget
  let E := (SSet.yonedaEquiv (X := (relativeNerve G).op) (n := ⦋1⦌)).trans SSet.opObjEquiv
  let x : Simplex G 1 := E e
  have h : relativeOppositeEdge x = e := E.symm_apply_apply e
  rw [← h]
  exact on_relative_simplex F x

/-- The original relative-nerve comparison becomes a marked map whose image reflects marks. -/
def markedRelativeNerveToCoherentUnstraightening (F : C ⥤ MarkedSSet.{u}) :
    (markedRelativeNerve F).op ⟶
      (coherentMarkedUnstraightening (ordinaryOppositeAugmentation C) (ordinaryOppositeMarkedPresheaf F)).left where
  hom := (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)).left
  map_mem {e} he := (markedRelativeNerve_comparison_mem_iff F e).1 he

set_option backward.isDefEq.respectTransparency false in
/-- The marking-preserving comparison commutes with the original base projection. -/
public def markedRelativeNerveComparisonOver (F : C ⥤ MarkedSSet.{u}) :
    (MarkedSSet.oppositeOver (nerve C)).obj (markedRelativeNerveFunctor.obj F) ⟶
      coherentMarkedUnstraightening (ordinaryOppositeAugmentation C) (ordinaryOppositeMarkedPresheaf F) :=
  Over.homMk (markedRelativeNerveToCoherentUnstraightening F) (by
    apply MarkedSSet.hom_ext
    change (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)).left ≫
      (ordinaryOppositeUnstraightening (F ⋙ MarkedSSet.forget)).hom =
        SSet.opFunctor.map (markedRelativeNerveProjection F).hom ≫ 𝟙 _
    rw [Category.comp_id, markedRelativeNerveProjection_hom]
    exact Over.w (relativeNerveToCoherentUnstraightening (F ⋙ MarkedSSet.forget)))

end
end HigherToposTheory.RelativeNerve

end

section

open CategoryTheory Limits MorphismProperty SSet Opposite HomotopicalAlgebra
open scoped Simplicial


namespace HigherToposTheory.RelativeNerve

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {C : Type u} [SmallCategory C]

/-- The original diagram with only its categorical equivalences marked. -/
@[expose] public def relativeNerveEquivalenceMarkedDiagram (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) : C ⥤ MarkedSSet.{u} where
  obj c := letI := hF c; (naturalOverPoint (F.obj c)).left
  map {c d} a := ⟨F.map a, by
    let : (F.obj c).Quasicategory := hF c
    let : (F.obj d).Quasicategory := hF d
    intro e he
    exact comp_mem_naturalOverPoint (F.map a) he⟩
  map_id c := hom_ext (F.map_id c)
  map_comp a b := hom_ext (F.map_comp a b)

private theorem equivalenceMarkedDiagram_marks (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) (c : C) (e : (Δ[1] : SSet.{u}) ⟶ F.obj c) :
    e ∈ ((relativeNerveEquivalenceMarkedDiagram F hF).obj c).marked ↔
      Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct := by
  let : (F.obj c).Quasicategory := hF c
  exact mem_natural_iff_invStruct_terminal _
    (isCartesianFibration_toPoint _) stdSimplex.isTerminalObj₀ e

private theorem underlying_equivalenceMarkedDiagram (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    relativeNerveEquivalenceMarkedDiagram F hF ⋙ forget = F := by
  exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (by intros; rfl)

private theorem unstraightening_rlp_of_projectiveFibrantValues
    {S : SSet.{u}} {B : SmallSimplicialCategory.{u}} (φ : coherentRealization.obj S ⟶ B)
    (D : MarkedSimplicialPresheafDiagram B)
    (hD : ∀ d : B, (D.value d).obj.Quasicategory)
    (hm : ∀ d : B, ∀ e : (Δ[1] : SSet.{u}) ⟶ (D.value d).obj,
      e ∈ (D.value d).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    markedAnodyne.rlp (coherentMarkedUnstraightening φ D).hom := by
  let T := MarkedSimplicialPresheafDiagram.sharp.obj (SimplicialPresheafDiagram.terminalDiagram B)
  let p : D ⟶ T :=
    (MarkedSimplicialPresheafDiagram.sharpAdjunction.homEquiv D _)
      (SimplicialPresheafDiagram.toTerminalDiagram D.diagram)
  have hT : IsTerminal T := by
    let : MarkedSimplicialPresheafDiagram.sharp (B := B) |>.IsRightAdjoint :=
      MarkedSimplicialPresheafDiagram.sharpAdjunction.isRightAdjoint
    exact IsTerminal.isTerminalObj _ _ (SimplicialPresheafDiagram.terminalDiagramIsTerminal B)
  obtain ⟨M, _, _, hF, hA, _⟩ := exists_absoluteMarkedModelCategory.{u}
  let : ModelCategory MarkedSSet.{u} := M
  have hp : MarkedSimplicialPresheafDiagram.projectiveFibrations B p := by
    intro d
    have hf : IsFibrant (D.value d) := (hA _).2 ⟨hD d, hm d⟩
    have ht : IsTerminal (T.value d) := by
      change IsTerminal (sharp.obj (MonoidalCategoryStruct.tensorUnit SSet.{u}))
      exact IsTerminal.ofUniqueHom
        (fun Z ↦ (sharpHomEquiv Z _).symm (CartesianMonoidalCategory.isTerminalTensorUnit.from Z.obj))
        (fun Z f ↦ hom_ext (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _))
    let k := terminalIsTerminal.uniqueUpToIso ht
    have hcomp : MarkedSimplicialPresheafDiagram.component p d =
        terminal.from (D.value d) ≫ k.hom := ht.hom_ext _ _
    rw [hcomp, inf_comm]
    apply ((MarkedSSet.cofibrations ⊓ absoluteCartesianEquivalences).rlp.cancel_right_of_respectsIso
      _ _).2
    rwa [isFibrant_iff, fibration_iff, hF] at hf
  let N := coherentMarkedUnstraighteningFunctor φ
  let A := N.obj T
  let q := N.map p
  have ha : IsTerminal A := by
    let : N.IsRightAdjoint := (coherentMarkedStraighteningAdjunction φ).isRightAdjoint
    exact IsTerminal.isTerminalObj _ _ hT
  let e := ha.uniqueUpToIso (Over.mkIdTerminal (X := sharp.obj S))
  have hAeq : e.hom.left = A.hom := by
    have hw := Over.w e.hom
    change e.hom.left ≫ 𝟙 (sharp.obj S) = A.hom at hw
    exact (Category.comp_id _).symm.trans hw
  let : IsIso A.hom := hAeq ▸ (Over.forget _).map_isIso e.hom
  have hq : markedAnodyne.rlp q.left := by
    intro U V j hj
    apply lifts_left_of_sliceCells j q
    intro d
    exact ((coherentMarkedStraighteningAdjunction φ).hasLiftingProperty_iff _ p).1
      (coherentMarkedStraightening_map_projectiveTrivialCofibration φ
        (sliceCell j d) hj p hp)
  change markedAnodyne.rlp (N.obj D).hom
  rw [← Over.w q]
  exact (markedAnodyne.rlp.cancel_right_of_respectsIso _ _).2 hq

/-- The marked target of the source comparison is the coherent unstraightening
of the objectwise opposite of the same equivalence-marked diagram. -/
public abbrev classifiedOrdinaryDiagramOver (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).Quasicategory) :
    MarkedSSetOver (nerve C).op :=
  coherentMarkedUnstraightening (ordinaryOppositeAugmentation C)
    (ordinaryOppositeMarkedPresheaf (relativeNerveEquivalenceMarkedDiagram F hF))

public theorem classifiedOrdinaryDiagramOver_rlp (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    markedAnodyne.rlp (classifiedOrdinaryDiagramOver F hF).hom := by
  apply unstraightening_rlp_of_projectiveFibrantValues
  · intro d
    change ((F.obj d.unop).op).Quasicategory
    let : (F.obj d.unop).Quasicategory := hF d.unop
    exact LeanFormalizations.Quasicategories.quasicategory_op
  · intro d e
    change unopEdge e ∈ ((relativeNerveEquivalenceMarkedDiagram F hF).obj d.unop).marked ↔ _
    rw [equivalenceMarkedDiagram_marks, yonedaEquiv_unopEdge]
    exact invStruct_unop_iff _

private theorem original_comparison_fiber_equivalence (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory)
    (s : (Δ[0] : SSet.{u}) ⟶ (nerve C).op) :
    SSet.categoricalEquivalences (LeanFormalizations.Quasicategories.vertexFiberMap
      (opFunctor.map (relativeNerveProjection F)) (ordinaryOppositeUnstraightening F).hom
      (relativeNerveToCoherentUnstraightening F).left (Over.w _) s) := by
  let a : C := nerveEquiv (opObjEquiv (SSet.yonedaEquiv s))
  have hs : s = ordinaryOppositeNervePoint a := by
    apply SSet.yonedaEquiv.injective
    exact (congrArg opObjEquiv.symm
      ((nerveEquiv (C := C)).symm_apply_apply (opObjEquiv (SSet.yonedaEquiv s)))).symm.trans
      (SSet.yonedaEquiv_const _).symm
  rw [hs]
  let e := ordinaryOppositeRelativeNerveFiberIso F a
  apply SSet.categoricalEquivalences.of_precomp e.hom _ (SSet.categoricalEquivalences.of_isIso _)
  rw [actualFiberMap_comp_sourceIso]
  exact categoricalEquivalences_relativeNerveCoherentFiberMap F hF a

/-- The original marked comparison is a Cartesian equivalence over the
opposite indexing nerve, with both endpoints Cartesian fibrant. -/
public theorem isCartesianEquivalence_markedRelativeNerveComparisonOver
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).Quasicategory) :
    IsCartesianEquivalence (markedRelativeNerveComparisonOver
      (relativeNerveEquivalenceMarkedDiagram F hF)) := by
  let G := relativeNerveEquivalenceMarkedDiagram F hF
  have hX : markedAnodyne.rlp ((oppositeOver (nerve C)).obj
      (markedRelativeNerveFunctor.obj G)).hom :=
    (markedAnodyne.rlp.cancel_right_of_respectsIso _ _).2
      (rlp_op_markedRelativeNerveProjection G hF (equivalenceMarkedDiagram_marks F hF))
  refine (cartesianEquivalence_iff_underlying_vertexFibers hX
    (classifiedOrdinaryDiagramOver_rlp F hF) _).2 fun s ↦ ?_
  let J := G ⋙ forget
  have hj : ∀ c, (J.obj c).Quasicategory := hF
  exact original_comparison_fiber_equivalence J hj s

/-- The source of the marked comparison has precisely the original
opposite relative nerve as its underlying object. -/
public theorem forget_relativeNerveComparisonSource (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    (forgetOver (nerve C).op).obj ((oppositeOver (nerve C)).obj
      (markedRelativeNerveFunctor.obj (relativeNerveEquivalenceMarkedDiagram F hF))) =
    Over.mk (opFunctor.map (relativeNerveProjection F)) := by
  change Over.mk (opFunctor.map (relativeNerveProjection
    (relativeNerveEquivalenceMarkedDiagram F hF ⋙ forget)) ≫ 𝟙 _) = _
  rw [Category.comp_id, underlying_equivalenceMarkedDiagram]

/-- Forgetting the marking gives the original coherent unstraightening of
the objectwise opposite of the given ordinary diagram. -/
public theorem forget_classifiedOrdinaryDiagramOver (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    (forgetOver (nerve C).op).obj (classifiedOrdinaryDiagramOver F hF) =
      ordinaryOppositeUnstraightening F := by
  change (forgetOver (nerve C).op).obj (coherentMarkedUnstraightening _
    (ordinaryOppositeMarkedPresheaf (relativeNerveEquivalenceMarkedDiagram F hF))) = _
  rw [coherentMarkedUnstraightening_forget]
  change ordinaryOppositeUnstraightening (relativeNerveEquivalenceMarkedDiagram F hF ⋙ forget) = _
  rw [underlying_equivalenceMarkedDiagram]

/-- The original comparison with the classification of an ordinary diagram
is the literal coherent unstraightening map on underlying simplicial sets. -/
public theorem forget_markedRelativeNerveComparisonOver (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    HEq ((forgetOver (nerve C).op).map
        (markedRelativeNerveComparisonOver (relativeNerveEquivalenceMarkedDiagram F hF)))
      (relativeNerveToCoherentUnstraightening F) := by
  let G := relativeNerveEquivalenceMarkedDiagram F hF
  have h : HEq ((forgetOver (nerve C).op).map (markedRelativeNerveComparisonOver G))
      (relativeNerveToCoherentUnstraightening (G ⋙ forget)) := by
    have h₀ : (forgetOver (nerve C).op).obj ((oppositeOver (nerve C)).obj
        (markedRelativeNerveFunctor.obj G)) =
      Over.mk (opFunctor.map (relativeNerveProjection (G ⋙ forget))) := by
      change Over.mk (opFunctor.map (relativeNerveProjection (G ⋙ forget)) ≫ 𝟙 _) = _
      rw [Category.comp_id]
    let α := relativeNerveToCoherentUnstraightening (G ⋙ forget)
    have h₁ : (forgetOver (nerve C).op).map (markedRelativeNerveComparisonOver G) =
        eqToHom h₀ ≫ α := by
      apply Over.OverMorphism.ext
      have hleft : (eqToHom h₀ : _ ⟶ _).left = 𝟙 _ := by
        change (Over.forget _).map (eqToHom h₀) = 𝟙 _
        rw [eqToHom_map]
        rfl
      change α.left = (eqToHom h₀).left ≫ α.left
      rw [hleft, Category.id_comp]
    rw [h₁]
    cases h₀
    rw [eqToHom_refl, Category.id_comp]
  rw [underlying_equivalenceMarkedDiagram] at h
  exact h

/-- For the precise ordinary diagram presentation, association to its
literal nerve means equivalence with its coherent unstraightening over the
original opposite base. This is the association criterion used in the
proof of HTT Proposition 3.2.5.21 and Definition 3.3.2.2. -/
@[expose] public def IsClassifiedByStrictQuasicategoryDiagramNerve
    {X : SSet.{u}} (p : X ⟶ nerve C)
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).Quasicategory)
    (f : (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⟶ quasicategoryOfQuasicategories.{u}) : Prop :=
  f = strictQuasicategoryDiagramNerve F hF ∧
    ∃ P : MarkedSSetOver (nerve C).op,
      (forgetOver (nerve C).op).obj P = Over.mk (opFunctor.map p) ∧
      markedAnodyne.rlp P.hom ∧
      markedAnodyne.rlp (classifiedOrdinaryDiagramOver F hF).hom ∧
      ∃ f : P ⟶ classifiedOrdinaryDiagramOver F hF, IsCartesianEquivalence f

/-- HTT Proposition 3.2.5.21. The original relative nerve is a coCartesian
fibration with the target-value edge criterion, classified by the literal
nerve of the given quasicategory-valued diagram. -/
public theorem relativeNerve_quasicategoryDiagram (F : C ⥤ SSet.{u})
    (hF : ∀ c, (F.obj c).Quasicategory) :
    IsCocartesianFibration (relativeNerveProjection F) ∧
    (∀ e : (Δ[1] : SSet.{u}) ⟶ relativeNerve F,
      IsCocartesianEdge (relativeNerveProjection F) e ↔ IsEquivalenceInTarget e) ∧
    IsClassifiedByStrictQuasicategoryDiagramNerve (relativeNerveProjection F) F hF
      (strictQuasicategoryDiagramNerve F hF) := by
  let G := relativeNerveEquivalenceMarkedDiagram F hF
  let X := (oppositeOver (nerve C)).obj (markedRelativeNerveFunctor.obj G)
  have hX : markedAnodyne.rlp X.hom :=
    (markedAnodyne.rlp.cancel_right_of_respectsIso _ _).2
      (rlp_op_markedRelativeNerveProjection G hF (equivalenceMarkedDiagram_marks F hF))
  exact ⟨isCocartesianFibration_relativeNerveProjection hF,
    isCocartesianEdge_iff_isEquivalenceInTarget hF, rfl, X,
    forget_relativeNerveComparisonSource F hF, hX, classifiedOrdinaryDiagramOver_rlp F hF,
    markedRelativeNerveComparisonOver G, isCartesianEquivalence_markedRelativeNerveComparisonOver F hF⟩

end

end HigherToposTheory.RelativeNerve

end
