module

public import HigherToposTheory.Chapter5.AbelianGroupDiscretePresheafFaithfulness
public import HigherToposTheory.Chapter2.LowKanTruncation
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter4.CoherentNerveEdgeInvertibility
import HigherToposTheory.Chapter1.RealizedKanComparison
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.LastOuterHornFilling

/-!
# The discrete-space factor for the abelian-group Ind comparison

For [HTT Warning 5.3.5.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=428),
the ordinary type-valued diagrams are compared to space-valued diagrams using the
actual map from types to constant Kan complexes.
-/

public section

open CategoryTheory Opposite SSet
open EnrichedCategory CartesianMonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private def oppositeKanChainEdge {X Y : KanCat.{u}} (f : X.obj ⟶ Y.obj) :
    (SimplicialNerve (KanCat.{u}ᵒᵖ)) _⦋1⦌ :=
  ordinaryChainSimplex (ComposableArrows.mk₁ (Quiver.Hom.op (show X ⟶ Y from ⟨f⟩)))

private theorem oppositeKanNerve_vertex_inv (v : (SimplicialNerve (KanCat.{u}ᵒᵖ)) _⦋0⦌) :
    opObjEquiv ((simplicialNerveOppositeIso KanCat.{u}).inv.app (op ⦋0⦌) v) =
      spaces.ofKan (simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ) v).unop := by
  let e := ((simplicialNerveOppositeIso KanCat.{u}).app (op ⦋0⦌)).toEquiv
  apply opObjEquiv.symm.injective
  apply e.injective
  change e (e.symm v) = e (opObjEquiv.symm (spaces.ofKan _))
  rw [Equiv.apply_symm_apply]
  apply (simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ)).injective
  change _ = (simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ)
    ((simplicialNerveOppositeIso KanCat.{u}).hom.app (op ⦋0⦌)
      (opObjEquiv.symm (spaces.ofKan _))))
  with_unfolding_all rfl

/-- The edge in spaces obtained by reversing the ordinary opposite Kan-chain edge. -/
def spacesKanMapEdge {X Y : KanCat.{u}} (f : X.obj ⟶ Y.obj) :
    Edge (spaces.ofKan X) (spaces.ofKan Y) := by
  let e := simplicialNerveOppositeIso KanCat.{u}
  let z := e.inv.app (op ⦋1⦌) (oppositeKanChainEdge f)
  refine Edge.mk (opObjEquiv z) ?_ ?_
  · have h := (Edge.mk' (oppositeKanChainEdge f)).map e.inv |>.tgt_eq
    have hz := congrArg opObjEquiv h
    rw [Edge.map_edge, Edge.mk'_edge, SSet.op_δ, show (0 : Fin 2).rev = 1 from rfl,
      oppositeKanNerve_vertex_inv] at hz
    exact hz
  · have h := (Edge.mk' (oppositeKanChainEdge f)).map e.inv |>.src_eq
    have hz := congrArg opObjEquiv h
    rw [Edge.map_edge, Edge.mk'_edge, SSet.op_δ, show (1 : Fin 2).rev = 0 from rfl,
      oppositeKanNerve_vertex_inv] at hz
    exact hz

set_option backward.isDefEq.respectTransparency false in
/-- A geometric weak equivalence of Kan complexes gives an invertible edge in spaces. -/
theorem nonempty_invStruct_spacesKanMapEdge {X Y : KanCat.{u}} (f : X.obj ⟶ Y.obj)
    (hf : simplicialGeometricWeakEquivalences f) :
    Nonempty (spacesKanMapEdge f).InvStruct := by
  have h := invStruct_oppositeKanNerveEdge_of_geometricWeakEquivalence
    (oppositeKanChainEdge f) rfl rfl f hf (by
      dsimp only [oppositeKanChainEdge]
      rw [ordinaryChainSimplex_map _ _ _ (by decide)]
      change ((toUnit (coherentIntervalSource.{u} ⟶[SSet.{u}] coherentIntervalTarget.{u}) ≫
        curry' f) ≫ 𝟙 _).app _ (unitHomEquiv _ coherentIntervalPathIso.hom) = _
      rw [Category.comp_id]
      rfl)
  obtain ⟨i⟩ := h
  let z : spaces.{u}.op _⦋1⦌ :=
    (simplicialNerveOppositeIso KanCat.{u}).inv.app (op ⦋1⦌) (oppositeKanChainEdge f)
  obtain ⟨j⟩ := nonempty_invStruct_op (X := spaces.{u}.op) z
    ⟨(i.map (simplicialNerveOppositeIso KanCat.{u}).inv).ofEq rfl⟩
  -- The double opposite is definitionally the original simplicial set on
  -- objects, but we transport along its canonical isomorphism on simplices.
  let k := j.map (opFunctorCompOpFunctorIso.app spaces.{u}).hom
  refine ⟨k.ofEq (hom' := spacesKanMapEdge f) ?_⟩
  rfl

/-- The objects of the homotopy category of spaces represented by `0`-truncated
Kan complexes. -/
def zeroTruncatedSpace : ObjectProperty spaces.{u}.HomotopyCategory :=
  fun X ↦ IsHomotopyTruncated 0 (spaces.vertexEquiv (HomotopyCategory.objEquiv X)).obj

/-- The full subcategory of spaces on the `0`-truncated Kan complexes. -/
abbrev zeroTruncatedSpaces : spaces.{u}.Subcomplex :=
  fullSubcategory spaces.{u} zeroTruncatedSpace.{u}

/-- The actual discrete-space map with codomain restricted to `0`-truncated spaces. -/
def discreteSpacesToZeroTruncated : nerve (Type u) ⟶ (zeroTruncatedSpaces.{u} : SSet.{u + 1}) :=
  Subcomplex.lift discreteSpaces.{u} (range_le_fullSubcategory_of_vertices _ _ (by
    intro x
    obtain ⟨A, rfl⟩ := nerveEquiv.symm.surjective x
    rw [discreteSpaces_vertex]
    change IsHomotopyTruncated 0 (spaces.vertexEquiv (spaces.ofKan (discreteKan A))).obj
    rw [spaces.vertexEquiv_ofKan]
    exact isHomotopyTruncated_zero_const A))

/-- The factor recovers the original map strictly, not merely up to equivalence. -/
@[simp, reassoc]
theorem discreteSpacesToZeroTruncated_ι :
    discreteSpacesToZeroTruncated.{u} ≫ zeroTruncatedSpaces.{u}.ι = discreteSpaces.{u} :=
  Subcomplex.lift_ι _ _

/-- Every `0`-truncated space is isomorphic, in the homotopy category of the
full subcategory, to an object of the actual discrete-space factor. -/
theorem discreteSpacesToZeroTruncated_essSurj :
    (mapHomotopyCategory discreteSpacesToZeroTruncated.{u}).EssSurj := by
  let F : spaces.{u}.Subcomplex := zeroTruncatedSpaces.{u}
  let q : nerve (Type u) ⟶ (F : SSet.{u + 1}) := discreteSpacesToZeroTruncated.{u}
  let I : (F : SSet.{u + 1}).HomotopyCategory ⥤ spaces.{u}.HomotopyCategory :=
    mapHomotopyCategory F.ι
  have hFF : Nonempty I.FullyFaithful :=
    (isFullyFaithful_fullSubcategory_ι zeroTruncatedSpace.{u}).ordinary
  obtain ⟨ff⟩ := hFF
  refine ⟨fun y ↦ ?_⟩
  let v : (F : SSet.{u + 1}) _⦋0⦌ := HomotopyCategory.objEquiv y
  let X : KanCat.{u} := spaces.vertexEquiv v.val
  have hX : IsHomotopyTruncated 0 X.obj :=
    (mem_fullSubcategory_obj_zero zeroTruncatedSpace.{u} v.val).1 v.property
  let : X.obj.KanComplex := X.property
  obtain ⟨A, f, hf⟩ := (isHomotopyTruncated_zero_iff_equivalent_const (X := X.obj)).1 hX
  let x : (nerve (Type u)) _⦋0⦌ := nerveEquiv.symm A
  let e : Edge (spaces.ofKan X) (spaces.ofKan (discreteKan A)) :=
    spacesKanMapEdge (X := X) (Y := discreteKan A) f
  have he : IsIso (HomotopyCategory.homMk e) :=
    (isIso_homMk_iff_nonempty_invStruct e).2
      (nonempty_invStruct_spacesKanMapEdge (X := X) (Y := discreteKan A) f
        (simplicialGeometricWeakEquivalences_of_homotopyInverse hf))
  have hs : spaces.ofKan X = v.val := spaces.ofKan_vertexEquiv _
  have ht : spaces.ofKan (discreteKan A) = F.ι.app (op ⦋0⦌) (q.app (op ⦋0⦌) x) := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app discreteSpacesToZeroTruncated_ι.{u} (op ⦋0⦌)) x
    exact (discreteSpaces_vertex A).symm.trans h.symm
  let a : (F : SSet.{u + 1}).HomotopyCategory := HomotopyCategory.mk (q.app (op ⦋0⦌) x)
  have ha : I.obj a = HomotopyCategory.mk (spaces.ofKan (discreteKan A)) :=
    (mapHomotopyCategory_obj_mk F.ι (q.app (op ⦋0⦌) x)).trans
      (congrArg HomotopyCategory.mk ht.symm)
  have hy : HomotopyCategory.mk v = y := HomotopyCategory.objEquiv.symm_apply_apply y
  have hb : HomotopyCategory.mk (spaces.ofKan X) = I.obj y :=
    (congrArg HomotopyCategory.mk hs).trans
      ((mapHomotopyCategory_obj_mk F.ι v).symm.trans (congrArg I.obj hy))
  let i : I.obj a ≅ I.obj y :=
    eqToIso ha ≪≫ (asIso (HomotopyCategory.homMk e)).symm ≪≫ eqToIso hb
  exact ⟨HomotopyCategory.mk x, ⟨eqToIso (mapHomotopyCategory_obj_mk q x) ≪≫
    ff.preimageIso (X := a) (Y := y) i⟩⟩

/-- The actual map from types to the full subcategory of `0`-truncated spaces
is a categorical equivalence. -/
theorem discreteSpacesToZeroTruncated_isCategoricalEquivalence :
    SimplicialMap.IsCategoricalEquivalence discreteSpacesToZeroTruncated.{u} := by
  let F : spaces.{u}.Subcomplex := zeroTruncatedSpaces.{u}
  let q : nerve (Type u) ⟶ (F : SSet.{u + 1}) := discreteSpacesToZeroTruncated.{u}
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences,
    categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse]
  refine ⟨discreteSpacesToZeroTruncated_essSurj, fun x y ↦ ?_⟩
  have hDisc := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
    discreteSpaces.{u}).1 discreteSpaces_isFullyFaithful x y
  have hMap : LeanFormalizations.Quasicategories.rightMappingSpaceMap discreteSpaces.{u} x y =
      LeanFormalizations.Quasicategories.rightMappingSpaceMap q x y ≫
        LeanFormalizations.Quasicategories.rightMappingSpaceMap F.ι
          (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y) := by
    change LeanFormalizations.Quasicategories.rightMappingSpaceMap (q ≫ F.ι) x y = _
    exact LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp q F.ι x y
  let _ := isIso_rightMappingSpaceMap_fullSubcategory_ι zeroTruncatedSpace.{u}
    (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)
  let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y)
  let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex
    (discreteSpaces.app (op ⦋0⦌) x) (discreteSpaces.app (op ⦋0⦌) y)
  rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan, hMap] at hDisc
  rw [← categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan]
  exact (categoricalEquivalences.cancel_right_of_respectsIso
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap q x y)
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap F.ι
      (q.app (op ⦋0⦌) x) (q.app (op ⦋0⦌) y))).1 hDisc

end

end HigherToposTheory
