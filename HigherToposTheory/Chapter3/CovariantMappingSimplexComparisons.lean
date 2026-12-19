module

public import HigherToposTheory.Chapter3.MarkedMappingSimplexGluing
public import HigherToposTheory.Chapter1.SimplicialGeometricEquivalenceCriterion
public import LeanFormalizations.Quasicategories.CoherentRealizationReverseHoms
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexFirstTransition
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexQuasiEquivalenceRestriction
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexInitialCylinder
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter5.CartesianCorrespondenceMapping
import all HigherToposTheory.Chapter2.LocallyCartesianCriterion
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.OppositeCoconeFibers

/-!
# Covariant mapping simplex comparisons

For the covariant form of [HTT Proposition 3.2.2.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=201), a pointwise categorical
equivalence of diagrams preserves the quasi-equivalence conditions on an actual
comparison map. This gives the reduction to a monomorphic first transition and
the initial cylinder attached to the tail.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private theorem zeroIso_inv_diagramMap {A B : Fin 1 ⥤ SSet.{u}} (η : A ⟶ B) :
    (covariantMappingSimplexZeroIso A).inv ≫ covariantMappingSimplexDiagramMap η =
      η.app 0 ≫ (covariantMappingSimplexZeroIso B).inv := by
  ext d x
  change (covariantMappingSimplexDiagramMap η).app d ((covariantMappingSimplexZeroIso A).inv.app d x) =
    (covariantMappingSimplexZeroIso B).inv.app d ((η.app 0).app d x)
  rw [covariantMappingSimplexZeroIso_inv_app, covariantMappingSimplexZeroIso_inv_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem vertexInclusion_diagramMap {n : ℕ} {A B : Fin (n + 1) ⥤ SSet.{u}}
    (η : A ⟶ B) (i : Fin (n + 1)) :
    (covariantMappingSimplexVertexFiberIso A i).inv ≫ pullback.fst (covariantMappingSimplexProjection A)
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) ≫ covariantMappingSimplexDiagramMap η =
    η.app i ≫ (covariantMappingSimplexVertexFiberIso B i).inv ≫ pullback.fst (covariantMappingSimplexProjection B)
      (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)) := by
  rw [← Category.assoc, covariantMappingSimplexVertexFiberIso_inv_fst,
    covariantMappingSimplexVertexFiberIso_inv_fst, Category.assoc, covariantMappingSimplexMap_diagramMap,
    ← Category.assoc, zeroIso_inv_diagramMap, Category.assoc]
  rfl

/-- Precomposing a comparison by a diagram transformation acts on its strict
vertex-fiber comparison by the original component of that transformation. -/
theorem covariantMappingSimplexFiberComparison_diagramMap {n : ℕ} {A B : Fin (n + 1) ⥤ SSet.{u}}
    {X : SSet.{u}} {p : X ⟶ Δ[n]} {q : covariantMappingSimplex B ⟶ X}
    (hp : q ≫ p = covariantMappingSimplexProjection B) (η : A ⟶ B)
    (hp' : (covariantMappingSimplexDiagramMap η ≫ q) ≫ p = covariantMappingSimplexProjection A)
    (i : Fin (n + 1)) :
    covariantMappingSimplexFiberComparison A p (covariantMappingSimplexDiagramMap η ≫ q) hp' i =
      η.app i ≫ covariantMappingSimplexFiberComparison B p q hp i := by
  apply pullback.hom_ext
  · rw [Category.assoc, covariantMappingSimplexFiberComparison_fst,
      covariantMappingSimplexFiberComparison_fst]
    simpa only [Category.assoc] using congrArg (· ≫ q) (vertexInclusion_diagramMap η i)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- An objectwise categorical equivalence of diagrams preserves the actual
marked-edge and vertex-fiber conditions when precomposed with a quasi-equivalence. -/
theorem covariantMappingSimplexQuasiEquivalence_diagramMap {n : ℕ} {A B : Fin (n + 1) ⥤ SSet.{u}}
    {X : SSet.{u}} {p : X ⟶ Δ[n]} {q : covariantMappingSimplex B ⟶ X}
    (h : IsCovariantMappingSimplexQuasiEquivalence B p q)
    (η : A ⟶ B) (hη : ∀ i, categoricalEquivalences (η.app i)) :
    IsCovariantMappingSimplexQuasiEquivalence A p (covariantMappingSimplexDiagramMap η ≫ q) := by
  have hp' : (covariantMappingSimplexDiagramMap η ≫ q) ≫ p =
      covariantMappingSimplexProjection A := by
    rw [Category.assoc, h.overBase, covariantMappingSimplexDiagramMap_projection]
  refine ⟨h.cocartesian, hp', ?_, ?_⟩
  · intro e he
    rw [← Category.assoc]
    exact h.carriesMarked _ (covariantMappingSimplexDiagramMap_mem_markedEdges η he)
  · intro i
    rw [covariantMappingSimplexFiberComparison_diagramMap h.overBase η hp' i]
    exact categoricalEquivalences.comp_mem _ _ (hη i) (h.fiberwise i)

/-- The total-space categorical-equivalence test can be made on the actual
initial-edge cylinder attached to the tail. -/
theorem categoricalEquivalences_covariantMappingSimplexInitialEdgeComparison_iff
    {n : ℕ} (A : Fin (n + 2) ⥤ SSet.{u}) {X : SSet.{u}} (q : covariantMappingSimplex A ⟶ X) :
    categoricalEquivalences (covariantMappingSimplexInitialEdgeComparison A ≫ q) ↔
      categoricalEquivalences q := by
  have h := (innerAnodyneExtensions_covariantMappingSimplexInitialEdgeComparison A).categoricalEquivalence
  exact ⟨categoricalEquivalences.of_precomp _ _ h, categoricalEquivalences.comp_mem _ _ h⟩

/-- To verify a quasi-equivalence over a positive-dimensional simplex, it suffices
to verify the initial-edge comparison after making the first transition monic.
The replacement preserves the original total map by precomposition and
preserves the full quasi-equivalence datum. -/
theorem categoricalEquivalence_of_mono_initialEdgeComparisons {n : ℕ}
    {A : Fin (n + 2) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n + 1]}
    {q : covariantMappingSimplex A ⟶ X} (h : IsCovariantMappingSimplexQuasiEquivalence A p q)
    (check : ∀ (B : Fin (n + 2) ⥤ SSet.{u}) (r : covariantMappingSimplex B ⟶ X),
      Mono (B.map (homOfLE (Fin.zero_le (1 : Fin (n + 2))))) →
      IsCovariantMappingSimplexQuasiEquivalence B p r →
      categoricalEquivalences (covariantMappingSimplexInitialEdgeComparison B ≫ r)) :
    categoricalEquivalences q := by
  obtain ⟨B, η, hMono, hLift, _, hEquiv⟩ := exists_mono_firstTransition_covariantMappingSimplex A
  let r := covariantMappingSimplexDiagramMap η ≫ q
  have hr : IsCovariantMappingSimplexQuasiEquivalence B p r :=
    covariantMappingSimplexQuasiEquivalence_diagramMap h η
      (fun i => categoricalEquivalence_of_rlp_monomorphisms (hLift i))
  exact categoricalEquivalences.of_precomp _ _ hEquiv
    ((categoricalEquivalences_covariantMappingSimplexInitialEdgeComparison_iff B r).1
      (check B r hMono hr))

/-- The marked edges of the initial cylinder remain coCartesian under the
literal initial-edge comparison of a quasi-equivalence. -/
theorem isCocartesianEdge_covariantMappingSimplexInitialCylinder {n : ℕ}
    {A : Fin (n + 2) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n + 1]}
    {q : covariantMappingSimplex A ⟶ X} (h : IsCovariantMappingSimplexQuasiEquivalence A p q)
    (e : (Δ[1] : SSet.{u}) ⟶ A.obj 0 ⊗ Δ[1])
    (he : e ∈ (MarkedSSet.flat.obj (A.obj 0) ⊗ MarkedSSet.sharp.obj Δ[1]).marked) :
    LeanFormalizations.Quasicategories.IsCocartesianEdge p
      (e ≫ covariantMappingSimplexInitialCylinderMap A ≫
        covariantMappingSimplexInitialEdgeComparison A ≫ q) := by
  let j : (Δ[1] : SSet.{u}) ⟶ Δ[n + 1] :=
    stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _))
  let F := MarkedSSet.flat.obj (A.obj 0) ◁ MarkedSSet.sharp.map j
  have hm : e ≫ (A.obj 0 ◁ j) ≫ covariantMappingSimplexInitialProductMap A ∈
      covariantMappingSimplexMarkedEdges A := by
    exact (F ≫ MarkedSSet.markedCovariantMappingSimplexInitialProductMap A).map_mem he
  rw [← Category.assoc (covariantMappingSimplexInitialCylinderMap A),
    covariantMappingSimplexInitialCylinderMap_comparison]
  simpa only [j, Category.assoc] using h.carriesMarked _ hm

/-- The strict vertex fibers detect essential surjectivity of a quasi-equivalence
on the original total spaces. -/
theorem isEssentiallySurjective_covariantMappingSimplexQuasiEquivalence {n : ℕ}
    {A : Fin (n + 1) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    {q : covariantMappingSimplex A ⟶ X} (h : IsCovariantMappingSimplexQuasiEquivalence A p q) :
    SimplicialMap.IsEssentiallySurjective q := by
  constructor
  intro y
  let z := HomotopyCategory.objEquiv y
  let i := stdSimplex.obj₀Equiv (p.app (op ⦋0⦌) z)
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n] := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
  have hz : (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X) ≫ p = v := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, show v = stdSimplex.map _ from rfl,
      SSet.yonedaEquiv_map]
    exact (stdSimplex.obj₀Equiv.symm_apply_apply _).symm
  let t : (Δ[0] : SSet.{u}) ⟶ pullback p v :=
    pullback.lift (SSet.const z) (𝟙 _) (by rw [hz, Category.id_comp])
  let f := covariantMappingSimplexFiberComparison A p q h.overBase i
  let _ : (mapHomotopyCategory f).IsEquivalence :=
    SimplicialMap.IsCategoricalEquivalence.isEquivalence_mapHomotopyCategory
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (h.fiberwise i))
  obtain ⟨x, ⟨e⟩⟩ := (Functor.EssSurj.mem_essImage (F := mapHomotopyCategory f))
    (HomotopyCategory.mk (SSet.yonedaEquiv t))
  let j := (covariantMappingSimplexVertexFiberIso A i).inv ≫
    pullback.fst (covariantMappingSimplexProjection A) v
  refine ⟨(mapHomotopyCategory j).obj x, ⟨?_⟩⟩
  have w : j ≫ q = f ≫ pullback.fst p v := by
    rw [covariantMappingSimplexFiberComparison_fst]
    exact Category.assoc _ _ _
  have w' : (mapHomotopyCategory q).obj ((mapHomotopyCategory j).obj x) =
      (mapHomotopyCategory (pullback.fst p v)).obj ((mapHomotopyCategory f).obj x) := by
    have hComp : mapHomotopyCategory j ⋙ mapHomotopyCategory q =
        mapHomotopyCategory f ⋙ mapHomotopyCategory (pullback.fst p v) := by
      change (hoFunctor.map j ≫ hoFunctor.map q).toFunctor =
        (hoFunctor.map f ≫ hoFunctor.map (pullback.fst p v)).toFunctor
      rw [← Functor.map_comp, ← Functor.map_comp, w]
    exact congrArg (fun F => F.obj x) hComp
  have ht : (mapHomotopyCategory (pullback.fst p v)).obj
      (HomotopyCategory.mk (SSet.yonedaEquiv t)) = y := by
    change HomotopyCategory.mk ((pullback.fst p v).app (op ⦋0⦌) (SSet.yonedaEquiv t)) = y
    rw [← SSet.yonedaEquiv_comp, show t ≫ pullback.fst p v = SSet.const z from pullback.lift_fst ..,
      SSet.yonedaEquiv_const]
    exact HomotopyCategory.objEquiv.symm_apply_apply y
  exact eqToIso w' ≪≫ (mapHomotopyCategory (pullback.fst p v)).mapIso e ≪≫ eqToIso ht

open RightMappingComparison in
set_option backward.isDefEq.respectTransparency false in
/-- Essential surjectivity and all backward realized Homs are automatic for a
covariant mapping simplex quasi-equivalence. Thus the remaining test is the
weak homotopy equivalence of the actual realized Homs in nondecreasing order. -/
theorem categoricalEquivalences_covariantMappingSimplexQuasiEquivalence_iff_forwardHoms {n : ℕ}
    {A : Fin (n + 1) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    {q : covariantMappingSimplex A ⟶ X} (h : IsCovariantMappingSimplexQuasiEquivalence A p q) :
    categoricalEquivalences q ↔ ∀ (x y : (covariantMappingSimplex A) _⦋0⦌),
      stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection A).app (op ⦋0⦌) x) ≤
        stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection A).app (op ⦋0⦌) y) →
      simplicialGeometricWeakEquivalences
        (realizedHomMap coherentRealization coherentRealizationObjectsIso q
          (x := x) (y := y) rfl rfl) := by
  refine (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences q).symm.trans
    ((SimplicialMap.isGeometricEquivalence_iff q).trans ?_)
  rw [SimplicialMap.isFullyFaithful_iff toKanHomotopyCategory]
  refine ⟨fun H x y _ => (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    (H.1 x y), fun H => ⟨?_, isEssentiallySurjective_covariantMappingSimplexQuasiEquivalence h⟩⟩
  intro x y
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
  by_cases hxy : stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection A).app (op ⦋0⦌) x) ≤
      stdSimplex.obj₀Equiv ((covariantMappingSimplexProjection A).app (op ⦋0⦌) y)
  · exact H x y hxy
  · have := CoherentWeight.isIso_realizedHom_map_of_projectedVertex_lt
      coherentRealizationStdSimplexIso coherentRealizationObjectsIso q h.overBase (x := x) (y := y)
      (lt_of_not_ge hxy)
    unfold realizedHomMap homMap
    exact MorphismProperty.of_isIso simplicialGeometricWeakEquivalences _

/-- The total comparison is a categorical equivalence when the target projection
is an isomorphism. The literal fiber comparisons make the diagram objectwise
equivalent to the constant point diagram, whose mapping simplex is the base. -/
theorem categoricalEquivalence_covariantMappingSimplexQuasiEquivalence_of_isIso {n : ℕ}
    {A : Fin (n + 1) ⥤ SSet.{u}} {X : SSet.{u}} {p : X ⟶ Δ[n]} [IsIso p]
    {q : covariantMappingSimplex A ⟶ X} (h : IsCovariantMappingSimplexQuasiEquivalence A p q) :
    categoricalEquivalences q := by
  let V : SSet.{u} := Δ[0]
  let B := (Functor.const (Fin (n + 1))).obj V
  let η : A ⟶ B :=
    { app := fun i => stdSimplex.isTerminalObj₀.from (A.obj i)
      naturality := fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hη (i : Fin (n + 1)) : categoricalEquivalences (η.app i) := by
    let f := covariantMappingSimplexFiberComparison A p q h.overBase i
    let v : V ⟶ (Δ[n] : SSet.{u}) := stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
    let _ : IsIso (pullback.snd p v) := (IsPullback.of_hasPullback p v).isIso_snd_of_isIso
    have hf : f ≫ pullback.snd p v = η.app i := stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [← hf]
    exact categoricalEquivalences.comp_mem _ _ (h.fiberwise i) (categoricalEquivalences.of_isIso _)
  have hBApp (d : SimplexCategoryᵒᵖ) : IsIso ((covariantMappingSimplexProjection B).app d) := by
    apply (isIso_iff_bijective _).2
    constructor
    · rintro ⟨f, x⟩ ⟨g, y⟩ h
      have hfg : f = g := stdSimplex.objEquiv.symm.injective h
      subst g
      exact congrArg (Sigma.mk f) (stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
    · intro z
      exact ⟨⟨stdSimplex.objEquiv z, stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)⟩,
        Equiv.symm_apply_apply _ _⟩
  have : IsIso (covariantMappingSimplexProjection B) := NatIso.isIso_of_isIso_app _
  apply categoricalEquivalences.of_postcomp q p (categoricalEquivalences.of_isIso _)
  rw [h.overBase, ← covariantMappingSimplexDiagramMap_projection η]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_covariantMappingSimplexDiagramMap η hη)
    (categoricalEquivalences.of_isIso _)

section TargetComposition

open EnrichedCategory

local notation "Geo" => SimplicialGeometricHomotopyCategory

/-- A Cartesian edge over an ordinal induces an isomorphism by postcomposition
on localized coherent Homs from any vertex over or below the edge's source. -/
theorem isIso_homotopyEnrichmentPostcompose_of_cartesianEdge_overSimplex {n : ℕ}
    {X : SSet.{u}} (p : X ⟶ Δ[n]) [InnerFibration p] (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hf : IsCartesianEdge p f) (x : X _⦋0⦌)
    (hx : SSet.yonedaEquiv ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ≫ p) 0 ≤ SSet.yonedaEquiv (f ≫ p) 0) :
    IsIso (eHomWhiskerLeft Geo
      (ForgetEnrichment.of Geo (SimplicialMap.homotopyEnrichmentVertex X x))
      (ForgetEnrichment.homOf Geo (SimplicialMap.homotopyEnrichmentEdge f))) := by
  let z : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  have ht : SSet.yonedaEquiv (z ≫ p) 0 ≤
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f ≫ p) 0 := by
    rw [yonedaEquiv_δ_zero_comp]
    exact hx.trans (stdSimplex.monotone_apply (SSet.yonedaEquiv (f ≫ p)) (by decide : (0 : Fin 2) ≤ 1))
  let _ : IsIso (cartesianEdgeFiberSquareBottom p f z) :=
    isIso_of_isTerminal (isTerminalSimplicialOvercategoryFiberStdSimplex (f ≫ p) (z ≫ p) hx)
      (isTerminalSimplicialOvercategoryFiberStdSimplex (stdSimplex.δ (0 : Fin 2) ≫ f ≫ p)
        (z ≫ p) ht) _
  have htop := (trivialKanFibrations_cartesianEdgeFiberSquareTop_iff p f z).2
    (trivialKanFibrations_cartesianEdgeFiberComparison hf z)
  let _ : X.Quasicategory := quasicategory_of_innerFibration p
  apply (isIso_postWhisker_iff_intervalTop f x).2
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  rwa [← trivialKanFibrations_eq_rlp_monomorphisms]

private theorem projectedOppositeVertex {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n])
    (a : X _⦋0⦌) :
    SSet.yonedaEquiv ((SSet.const (SSet.opObjEquiv.symm a) : (Δ[0] : SSet.{u}) ⟶ X.op) ≫
      SSet.opFunctor.map p ≫ (stdSimplex.opIso ⦋n⦌).hom) 0 =
      (p.app (op ⦋0⦌) a 0).rev := by
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, NatTrans.comp_app, ConcreteCategory.comp_apply]
  rfl

/-- On the target of a covariant mapping simplex comparison, a coCartesian edge
acts invertibly on the localized coherent Homs into vertices after its target.
This is expressed by postcomposition in the actual coherent realization of
the simplicial opposite. -/
theorem isIso_opHomotopyEnrichmentPostcompose_of_cocartesianEdge_overSimplex {n : ℕ}
    {X : SSet.{u}} (p : X ⟶ Δ[n]) [InnerFibration p] (f : (Δ[1] : SSet.{u}) ⟶ X)
    (hf : HigherToposTheory.IsCocartesianEdge p f) (x : X _⦋0⦌)
    (hx : p.app (op ⦋0⦌) (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) 0 ≤
      p.app (op ⦋0⦌) x 0) :
    IsIso (eHomWhiskerLeft Geo
      (ForgetEnrichment.of Geo (SimplicialMap.homotopyEnrichmentVertex X.op (SSet.opObjEquiv.symm x)))
      (ForgetEnrichment.homOf Geo (SimplicialMap.homotopyEnrichmentEdge (opEdgeMap f)))) := by
  let P := SSet.opFunctor.map p
  let e := (stdSimplex.opIso.{u} ⦋n⦌).hom
  have hP : InnerFibration P := (innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations p).1 (mem_innerFibrations p))
  let _ : InnerFibration (P ≫ e) := (innerFibration_iff _).2
    (innerFibrations.comp_mem _ _ (mem_innerFibrations P) (innerFibrations.of_isIso e))
  have hOp : HigherToposTheory.IsCartesianEdge P (opEdgeMap f) := hf
  have hComp : HigherToposTheory.IsCartesianEdge (P ≫ e) (opEdgeMap f) :=
    isCartesianEdge_comp P e _ hOp (isCartesianEdge_of_isIso e _)
  apply isIso_homotopyEnrichmentPostcompose_of_cartesianEdge_overSimplex (P ≫ e)
    (opEdgeMap f) hComp
  rw [projectedOppositeVertex, ← yonedaEquiv_δ_one_comp,
    ← Category.assoc (stdSimplex.δ (1 : Fin 2)) (opEdgeMap f), opEdgeMap_endpoint,
    show (1 : Fin 2).rev = 0 from rfl, stdSimplex.δ_zero_eq_const, SSet.const_comp,
    opVertexMap, opFunctor_map_const_vertex, Iso.inv_hom_id_assoc, projectedOppositeVertex]
  exact Fin.rev_le_rev.mpr hx

end TargetComposition

end

end HigherToposTheory
