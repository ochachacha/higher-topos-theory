module

public import HigherToposTheory.Chapter5.DiagramSliceAdjunction
public import HigherToposTheory.Chapter5.AdjunctionOppositeInterval
public import HigherToposTheory.Chapter2.CartesianFiberwiseEquivalence
import all HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import all LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter5.CocartesianParametrizedOvercategories
import all HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Limiting cone comparisons for adjoints on diagram slices

The proof of [HTT Lemma 5.2.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=377)
compares the relative slice of a natural transformation with the relative slice
on the edge between its limiting apices. Restricting the common limiting cone
cylinder to the diagram and to the apex gives the two equivalences over the
original interval.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

open LeanFormalizations.Quasicategories (opEdgeMap opStdSimplexMap_bijective opEdgeMap_comp)

noncomputable section

/-- A map of coCartesian fibrations over the interval is a categorical
equivalence if it preserves coCartesian edges and is an equivalence on both strict fibers. -/
theorem categoricalEquivalences_of_cocartesianFibration_intervalFibers {X Y : SSet.{u}}
    {p : X ⟶ Δ[1]} {q : Y ⟶ Δ[1]} (hp : IsCocartesianFibration p) (hq : IsCocartesianFibration q)
    (s : X ⟶ Y) (w : s ≫ q = p)
    (hs : ∀ e, IsCocartesianEdge p e → IsCocartesianEdge q (e ≫ s))
    (hf : ∀ i : Fin 2, categoricalEquivalences
      (baseChangeMap w (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u}) ⟶ Δ[1]))) :
    categoricalEquivalences s := by
  apply (categoricalEquivalences_op_iff s).1
  apply SimplicialMap.IsCategoricalEquivalence.categoricalEquivalences
  let sp := SSet.opFunctor.map s
  let pp := oppositeIntervalProjection p
  let qp := oppositeIntervalProjection q
  have wp : sp ≫ qp = pp := by
    change SSet.opFunctor.map s ≫ SSet.opFunctor.map q ≫ (stdSimplex.opIso ⦋1⦌).hom =
      SSet.opFunctor.map p ≫ (stdSimplex.opIso ⦋1⦌).hom
    rw [← SSet.opFunctor.map_comp_assoc, w]
  have hp' : IsCartesianFibration pp :=
    isCartesianFibration_comp hp (isCartesianFibration_of_isIso (stdSimplex.opIso ⦋1⦌).hom)
  have hq' : IsCartesianFibration qp :=
    isCartesianFibration_comp hq (isCartesianFibration_of_isIso (stdSimplex.opIso ⦋1⦌).hom)
  apply categoricalEquivalence_of_cartesianFibration_vertexFibers sp qp (wp.symm ▸ hp') hq'
  · intro E he
    obtain ⟨e, rfl⟩ := (opStdSimplexMap_bijective ⦋1⦌ X).2 E
    rw [wp] at he
    change IsCartesianEdge pp (opEdgeMap e) at he
    change IsCartesianEdge qp (opEdgeMap e ≫ SSet.opFunctor.map s)
    rw [← opEdgeMap_comp]
    exact (isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection q _).1
      (hs e ((isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection p e).2 he))
  · intro z
    let j := (stdSimplex.obj₀Equiv z).rev
    have hz : stdSimplex.obj₀Equiv.symm j.rev = z := by rw [show j.rev = stdSimplex.obj₀Equiv z from Fin.rev_rev _]; exact Equiv.symm_apply_apply _ _
    rw [← hz]
    apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
    let v (i : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
    let r := baseChangeMap w (v j)
    let rp := baseChangeMap wp (v j.rev)
    have he : (oppositeCorrespondenceFiberIso p j).hom ≫ rp =
        SSet.opFunctor.map r ≫ (oppositeCorrespondenceFiberIso q j).hom := by
      apply pullback.hom_ext
      · change (_ ≫ rp) ≫ pullback.fst qp (v j.rev) = _
        rw [Category.assoc, baseChangeMap_fst, oppositeCorrespondenceFiberIso_hom_fst_assoc,
          Category.assoc, oppositeCorrespondenceFiberIso_hom_fst, ← Functor.map_comp, ← Functor.map_comp]
        exact congrArg (SSet.opFunctor.map ·) (baseChangeMap_fst w (v j)).symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have h' : categoricalEquivalences rp := by
      apply categoricalEquivalences.of_precomp _ _
        (categoricalEquivalences.of_isIso (oppositeCorrespondenceFiberIso p j).hom)
      rw [he]
      exact categoricalEquivalences.comp_mem _ _ ((categoricalEquivalences_op_iff r).2 (hf j))
        (categoricalEquivalences.of_isIso _)
    exact CartesianIntervalCorrespondence.categoricalEquivalence_of_baseChangeMap_eq wp _ h'

end
end HigherToposTheory

namespace HigherToposTheory.DiagramSliceAdjunction

noncomputable section

open AssociatedRelativeOvercategory (endpointIso endpointDiagram)
open ParametrizedFatOvercategory (restrictShape restrictShape_projection)

/-- Restriction is an equivalence of relative slices when its restrictions on
the two strict endpoint slices are equivalences. -/
theorem categoricalEquivalences_restrictShape_of_endpointFibers {K L M : SSet.{u}}
    {q : M ⟶ Δ[1]} (hq : IsCocartesianFibration q)
    (i : K ⟶ L) (p : L ⊗ Δ[1] ⟶ M) (hp : p ≫ q = snd L Δ[1])
    (hf : ∀ j : Fin 2,
      let p' := (i ▷ (Δ[1] : SSet.{u})) ≫ p
      let hp' : p' ≫ q = snd K Δ[1] := by rw [Category.assoc, hp, whiskerRight_snd]
      categoricalEquivalences (fatOvercategoryChange (r := endpointDiagram p' hp' j)
        (endpointDiagram p hp j) i (𝟙 _) ((Category.comp_id _).trans (endpointDiagram_restrictShape i p hp j)))) :
    categoricalEquivalences (restrictShape i q p) := by
  let p' := (i ▷ (Δ[1] : SSet.{u})) ≫ p
  have hp' : p' ≫ q = snd K Δ[1] := by rw [Category.assoc, hp, whiskerRight_snd]
  let π := AssociatedRelativeOvercategory.projection q p
  let π' := AssociatedRelativeOvercategory.projection q p'
  have hπ : IsCocartesianFibration π :=
    (CocartesianParametrizedOvercategories.isCocartesianFibration_projection hq p hp).1
  have hπ' : IsCocartesianFibration π' :=
    (CocartesianParametrizedOvercategories.isCocartesianFibration_projection hq p' hp').1
  let R := restrictShape i q p
  have w : R ≫ π' = π := by
    change R ≫ ParametrizedFatOvercategory.projection q p' ≫ q = _
    rw [← Category.assoc, restrictShape_projection]
  apply categoricalEquivalences_of_cocartesianFibration_intervalFibers hπ hπ' R w
  · intro e he
    exact (CocartesianParametrizedOvercategories.isCocartesianEdge_restrictShape_iff hq i p hp e).2 he
  · intro j
    let bf := baseChangeMap w (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    let s := fatOvercategoryChange (r := endpointDiagram p' hp' j) (endpointDiagram p hp j) i (𝟙 _)
      ((Category.comp_id _).trans (endpointDiagram_restrictShape i p hp j))
    have h : (endpointIso p hp j).inv ≫ bf = s ≫ (endpointIso p' hp' j).inv := by
      apply pullback.hom_ext
      · rw [Category.assoc, baseChangeMap_fst, ← Category.assoc]
        simpa only [Category.id_comp, Category.assoc] using restrictShape_endpoint i p hp j (𝟙 _)
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    apply categoricalEquivalences.of_precomp _ _ (categoricalEquivalences.of_isIso (endpointIso p hp j).inv)
    rw [show (endpointIso p hp j).inv ≫ _ = _ from h]
    exact categoricalEquivalences.comp_mem _ _ (hf j) (categoricalEquivalences.of_isIso _)


open CocartesianParametrizedOvercategories (productDiagram productFiberIso productEndpointDiagram
  isCocartesianFibration_productProjection)
open Chapter5.ArrowLimits (sJoin sJoinInr sJoinInl)
open IntervalCorrespondence (intervalFace)

private theorem categoricalEquivalences_restrictShape_productDiagram {K L C : SSet.{u}}
    [C.Quasicategory] (i : K ⟶ L) (b : L ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (hf : ∀ j : Fin 2, (MorphismProperty.monomorphisms SSet.{u}).rlp
      (simplicialOvercategoryRestrict i (p := endpointDiagram (productDiagram b) (lift_snd _ _) j) rfl)) :
    categoricalEquivalences (restrictShape i (snd C Δ[1]) (productDiagram b)) := by
  apply categoricalEquivalences_restrictShape_of_endpointFibers
    (isCocartesianFibration_productProjection C Δ[1]) i (productDiagram b) (lift_snd _ _)
  intro j
  let r : L ⟶ correspondenceFiber (snd C Δ[1]) j :=
    endpointDiagram (productDiagram b) (lift_snd _ _) j
  let r' := endpointDiagram ((i ▷ (Δ[1] : SSet.{u})) ≫ productDiagram b)
    (by rw [Category.assoc, lift_snd, whiskerRight_snd]) j
  have he : i ≫ r = r' := endpointDiagram_restrictShape i _ (lift_snd _ _) j
  let : (correspondenceFiber (snd C Δ[1]) j).Quasicategory := by
    let : InnerFibration (CocartesianParametrizedOvercategories.productFiberIso C j).hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
    exact quasicategory_of_innerFibration (CocartesianParametrizedOvercategories.productFiberIso C j).hom
  change categoricalEquivalences (fatOvercategoryChange (r := r') r i (𝟙 _)
    ((Category.comp_id _).trans he))
  generalize r' = y at he ⊢
  subst y
  exact (categoricalEquivalences_fatOvercategoryRestrict_iff i r).2
    (categoricalEquivalence_of_rlp_monomorphisms (hf j))

/-- The relative cone on the common limiting extension restricts by an
equivalence to the relative cone on the original diagram. -/
theorem LimitingCylinder.categoricalEquivalences_restrictShape_diagram {K C : SSet.{u}}
    [C.Quasicategory] {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    categoricalEquivalences (restrictShape (sJoinInr Δ[0] K) (snd C Δ[1]) (productDiagram l.cylinder)) := by
  apply categoricalEquivalences_restrictShape_productDiagram
  intro j
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  apply (Chapter5.ArrowLimits.isLimitDiagram_iff_trivialKanFibrations_restrict _).1
  apply (HigherToposTheory.isLimitDiagram_iff_of_iso_right (K := K)
    (X := correspondenceFiber (snd C Δ[1]) j) (Y := C) (CocartesianParametrizedOvercategories.productFiberIso C j)
    (endpointDiagram (productDiagram l.cylinder) (lift_snd _ _) j)).1
  rw [productEndpointDiagram]
  exact l.isLimit j

/-- The relative cone on the common limiting extension restricts by an
equivalence to the relative cone at the chosen limiting apex. -/
theorem LimitingCylinder.categoricalEquivalences_restrictShape_apex {K C : SSet.{u}}
    [C.Quasicategory] {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    categoricalEquivalences (restrictShape (sJoinInl Δ[0] K) (snd C Δ[1]) (productDiagram l.cylinder)) := by
  apply categoricalEquivalences_restrictShape_productDiagram
  intro j
  let : (correspondenceFiber (snd C Δ[1]) j).Quasicategory := by
    let : InnerFibration (CocartesianParametrizedOvercategories.productFiberIso C j).hom := (innerFibration_iff _).2 (innerFibrations.of_isIso _)
    exact quasicategory_of_innerFibration (CocartesianParametrizedOvercategories.productFiberIso C j).hom
  rw [← trivialKanFibrations_eq_rlp_monomorphisms]
  exact Chapter5.ArrowLimits.trivialKanFibrations_simplicialOvercategoryRestrict_of_leftAnodyne
    (sJoinInl Δ[0] K)
    (LeanFormalizations.Quasicategories.leftAnodyneExtensions_simplicialJoinInl_point K) rfl


private theorem restrictShape_productDiagram {K L C : SSet.{u}}
    (i : K ⟶ L) (b : L ⊗ (Δ[1] : SSet.{u}) ⟶ C) :
    (i ▷ Δ[1]) ≫ productDiagram b = productDiagram ((i ▷ Δ[1]) ≫ b) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [productDiagram, Category.assoc, lift_fst]
  · simp only [productDiagram, Category.assoc, lift_snd, whiskerRight_snd]

private theorem LimitingCylinder.apexParameter {K C : SSet.{u}}
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    (sJoinInl Δ[0] K ▷ Δ[1]) ≫ l.cylinder = snd Δ[0] Δ[1] ≫ l.apexEdge := by
  unfold LimitingCylinder.apexEdge
  rw [← Category.assoc, comp_lift, Category.comp_id]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [whiskerRight_fst, lift_fst, ← Category.assoc (snd (Δ[0] : SSet.{u}) Δ[1])]
    exact congrArg (· ≫ sJoinInl Δ[0] K) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [whiskerRight_snd, lift_snd]

/-- The first restriction sends the chosen extension to the actual mate parameter. -/
def LimitingCylinder.diagramSliceComparison {K C : SSet.{u}}
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram l.cylinder) ⟶
      ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram b) :=
  restrictShape (sJoinInr Δ[0] K) (snd C Δ[1]) (productDiagram l.cylinder) ≫
    eqToHom (congrArg (ParametrizedFatOvercategory.obj (snd C Δ[1]))
      ((restrictShape_productDiagram _ _).trans (congrArg productDiagram l.diagram)))

/-- The second restriction keeps the actual chosen apex edge. -/
def LimitingCylinder.apexSliceComparison {K C : SSet.{u}}
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram l.cylinder) ⟶
      ParametrizedFatOvercategory.obj (snd C Δ[1]) (productDiagram (snd Δ[0] Δ[1] ≫ l.apexEdge)) :=
  restrictShape (sJoinInl Δ[0] K) (snd C Δ[1]) (productDiagram l.cylinder) ≫
    eqToHom (congrArg (ParametrizedFatOvercategory.obj (snd C Δ[1]))
      ((restrictShape_productDiagram _ _).trans (congrArg productDiagram l.apexParameter)))

/-- The relative comparison to the original mate parameter is a categorical equivalence. -/
theorem LimitingCylinder.categoricalEquivalences_diagramSliceComparison {K C : SSet.{u}} [C.Quasicategory]
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    categoricalEquivalences l.diagramSliceComparison :=
  categoricalEquivalences.comp_mem _ _ l.categoricalEquivalences_restrictShape_diagram
    (categoricalEquivalences.of_isIso _)

/-- The relative comparison to the actual apex parameter is a categorical equivalence. -/
theorem LimitingCylinder.categoricalEquivalences_apexSliceComparison {K C : SSet.{u}} [C.Quasicategory]
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    categoricalEquivalences l.apexSliceComparison :=
  categoricalEquivalences.comp_mem _ _ l.categoricalEquivalences_restrictShape_apex
    (categoricalEquivalences.of_isIso _)


@[reassoc]
private theorem eqToHom_shapeProjection {K M S : SSet.{u}} (q : M ⟶ S) {p p' : K ⊗ S ⟶ M}
    (h : p = p') :
    eqToHom (congrArg (ParametrizedFatOvercategory.obj q) h) ≫
      ParametrizedFatOvercategory.projection q p' = ParametrizedFatOvercategory.projection q p := by
  subst p'
  rw [eqToHom_refl, Category.id_comp]

/-- The relative diagram comparison is over the actual interval. -/
theorem LimitingCylinder.diagramSliceComparison_over {K C : SSet.{u}}
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    l.diagramSliceComparison ≫
      AssociatedRelativeOvercategory.projection (snd C Δ[1]) (productDiagram b) =
    AssociatedRelativeOvercategory.projection (snd C Δ[1]) (productDiagram l.cylinder) := by
  have he := eqToHom_shapeProjection_assoc (snd C Δ[1])
    ((restrictShape_productDiagram (sJoinInr Δ[0] K) l.cylinder).trans
      (congrArg productDiagram l.diagram)) (snd C Δ[1])
  simp only [diagramSliceComparison, AssociatedRelativeOvercategory.projection, Category.assoc, he,
    ParametrizedFatOvercategory.restrictShape_projection_assoc]

/-- The relative apex comparison is over the actual interval. -/
theorem LimitingCylinder.apexSliceComparison_over {K C : SSet.{u}}
    {b : K ⊗ (Δ[1] : SSet.{u}) ⟶ C} (l : LimitingCylinder b) :
    l.apexSliceComparison ≫ AssociatedRelativeOvercategory.projection (snd C Δ[1])
      (productDiagram (snd Δ[0] Δ[1] ≫ l.apexEdge)) =
    AssociatedRelativeOvercategory.projection (snd C Δ[1]) (productDiagram l.cylinder) := by
  have he := eqToHom_shapeProjection_assoc (snd C Δ[1])
    ((restrictShape_productDiagram (sJoinInl Δ[0] K) l.cylinder).trans
      (congrArg productDiagram l.apexParameter)) (snd C Δ[1])
  simp only [apexSliceComparison, AssociatedRelativeOvercategory.projection, Category.assoc, he,
    ParametrizedFatOvercategory.restrictShape_projection_assoc]

end
end HigherToposTheory.DiagramSliceAdjunction
