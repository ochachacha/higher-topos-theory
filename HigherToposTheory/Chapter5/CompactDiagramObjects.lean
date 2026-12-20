module

public import HigherToposTheory.Chapter5.ArrowSquareGluing
public import HigherToposTheory.Chapter5.ArrowDiagonalFibration
public import HigherToposTheory.Chapter5.ArrowEndpointFamilies
public import HigherToposTheory.Chapter5.FilteredLeftFibrationSquares
public import HigherToposTheory.Chapter5.CompactDiagramSkeletal
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Compact objects in diagram categories

[HTT Proposition 5.3.4.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=417)
(April 9, 2017, printed pp. 399–401). The skeletal argument uses the actual
restrictions, the point and arrow cases, monomorphic attachments, small
coproducts and the countable fibrational tower. In the arrow case, the two
triangles of the original mapping square give a filtered homotopy pullback
comparison over the specified varying target.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open CorepresentingStages

private theorem leftFibrations_of_rlp_monos {A B : SSet.{u}} {p : A ⟶ B}
    (h : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : leftFibrations p := by
  intro X Y i hi
  obtain ⟨j, hj⟩ := hi
  exact h _ inferInstance

private theorem leftFibrations_of_isoOver {T : SSet.{u}} {X Y : Over T}
    (e : X ≅ Y) (hX : leftFibrations X.hom) : leftFibrations Y.hom := by
  have he : (e.inv).left ≫ X.hom = Y.hom := Over.w e.inv
  rw [← he]
  let : IsIso e.inv.left := inferInstanceAs (IsIso ((Over.forget T).map e.inv))
  exact leftFibrations.comp_mem _ _ (leftFibrations.of_isIso _) hX

variable {C : SSet.{u}} [C.Quasicategory]

private theorem endpointFamilyComparison_of_corepresentingComparison {J : Type u} [PartialOrder J]
    [CategoryTheory.IsFiltered J] [(simplicialRightCone (nerve J)).Quasicategory]
    (x : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (g : simplicialRightCone (nerve J) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (i j : Fin 2)
    (h : simplicialGeometricWeakEquivalences
      (corepresentingConeComparison ((SSet.const x : Δ[0] ⟶ _) ≫ arrowEndpoint C i)
        (g ≫ arrowEndpoint C j)).left) :
    let E := arrowEndpointFamily ((SSet.const x : simplicialRightCone (nerve J) ⟶ _) ≫
      arrowEndCotensor C i) (g ≫ arrowEndCotensor C j)
    leftFibrations E.hom ∧ simplicialGeometricWeakEquivalences (filteredFamilyComparison (coneBase J) E) := by
  let T := simplicialRightCone (nerve J)
  let r := coneBase J
  let x₀ := (arrowEndpoint C i).app (op ⦋0⦌) x
  let a := (SSet.const x : T ⟶ _) ≫ arrowEndCotensor C i
  let b := g ≫ arrowEndCotensor C j
  let c := g ≫ arrowEndpoint C j
  let p : (Δ[0] : SSet.{u}) ⟶ C := (SSet.const x : Δ[0] ⟶ _) ≫ arrowEndpoint C i
  have hp : p = SSet.const x₀ := SSet.const_comp _ _
  have ha : a ≫ pointCotensorNatIso.hom.app C = SSet.const x₀ :=
    (Category.assoc _ _ _).trans ((congrArg ((SSet.const x : T ⟶ _) ≫ ·)
      (arrowEndCotensor_comp_pointCotensor C i)).trans (SSet.const_comp _ _))
  have hb : b ≫ pointCotensorNatIso.hom.app C = c :=
    (Category.assoc _ _ _).trans (congrArg (g ≫ ·) (arrowEndCotensor_comp_pointCotensor C j))
  let e := arrowEndpointFamilyCylinderIso a b x₀ c ha hb
  let E := arrowEndpointFamily a b
  let E₀ := corepresentingLeftFibration p c
  let m : E₀ ⟶ E := corepresentingLeftFibrationToCylinder hp c ≫ e.hom
  let : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget T).map e.hom))
  have hE : leftFibrations E.hom := leftFibrations_of_isoOver e
    (leftFibrations_corepresentingCylinderFamily x₀ c)
  have hE₀ : leftFibrations E₀.hom :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_corepresentingLeftFibration p c)
  have hm : categoricalEquivalences m.left := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_corepresentingLeftFibrationToCylinder hp c)
    (categoricalEquivalences.of_isIso _)
  exact ⟨hE, (filteredFamilyComparison_iff_of_categoricalEquivalence m hE₀ hE hm).1 h⟩

private theorem geometric_corepresentingArrow_of_poset {J : Type u} [PartialOrder J]
    [CategoryTheory.IsFiltered J] (x : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (c : simplicialRightCone (nerve J) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : ∀ i j : Fin 2, simplicialGeometricWeakEquivalences
      (corepresentingConeComparison (x ≫ arrowEndpoint C i) (c ≫ arrowEndpoint C j)).left) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let T := simplicialRightCone (nerve J)
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ C
  let : T.Quasicategory := quasicategory_simplicialJoin (nerve J) Δ[0]
  let x₀ := SSet.yonedaEquiv x
  have hx : x = SSet.const x₀ := (SSet.yonedaEquiv.symm_apply_apply x).symm.trans
    (SSet.yonedaEquiv_symm_zero x₀)
  let f : T ⟶ (ihom (Δ[1] : SSet.{u})).obj C := SSet.const x₀
  let E := mappingSquareFamily f c
  let r := coneBase J
  let i := mappingSquareFamilyCylinderIsoOver x₀ c
  let m : corepresentingLeftFibration x c ⟶ E := corepresentingLeftFibrationToCylinder hx c ≫ i.hom
  let : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget T).map i.hom))
  have hm : categoricalEquivalences m.left := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_corepresentingLeftFibrationToCylinder hx c)
    (categoricalEquivalences.of_isIso _)
  have hE : leftFibrations E.hom := leftFibrations_of_isoOver i
    (leftFibrations_corepresentingCylinderFamily x₀ c)
  have hAt (i j : Fin 2) : simplicialGeometricWeakEquivalences
      (corepresentingConeComparison ((SSet.const x₀ : Δ[0] ⟶ _) ≫ arrowEndpoint C i)
        (c ≫ arrowEndpoint C j)).left :=
    (congrArg (fun q ↦ simplicialGeometricWeakEquivalences
      (corepresentingConeComparison (q ≫ arrowEndpoint C i) (c ≫ arrowEndpoint C j)).left) hx).mp
      (h i j)
  obtain ⟨hLeft, hcLeft⟩ := endpointFamilyComparison_of_corepresentingComparison x₀ c 0 0 (hAt 0 0)
  obtain ⟨hRight, hcRight⟩ := endpointFamilyComparison_of_corepresentingComparison x₀ c 1 1 (hAt 1 1)
  obtain ⟨hLong, hcLong⟩ := endpointFamilyComparison_of_corepresentingComparison x₀ c 0 1 (hAt 0 1)
  let eu : Over.mk (mappingSquareUpperBase f c) ⟶ mappingSquareLeft f c :=
    Over.homMk (mappingSquareUpper f c).hom rfl
  let el : Over.mk (mappingSquareLowerBase f c) ⟶ mappingSquareRight f c :=
    Over.homMk (mappingSquareLower f c).hom rfl
  have hu : (MorphismProperty.monomorphisms SSet.{u}).rlp eu.left :=
    rlp_monomorphisms_triangleFillers _ _ _
  have hl : (MorphismProperty.monomorphisms SSet.{u}).rlp el.left :=
    rlp_monomorphisms_triangleFillers _ _ _
  have hUpper : leftFibrations (Over.mk (mappingSquareUpperBase f c)).hom :=
    leftFibrations.comp_mem _ _ (leftFibrations_of_rlp_monos hu) hLeft
  have hLower : leftFibrations (Over.mk (mappingSquareLowerBase f c)).hom :=
    leftFibrations.comp_mem _ _ (leftFibrations_of_rlp_monos hl) hRight
  have hcUpper := (filteredFamilyComparison_iff_of_categoricalEquivalence eu hUpper hLeft
    (categoricalEquivalence_of_rlp_monomorphisms hu)).2 hcLeft
  have hcLower := (filteredFamilyComparison_iff_of_categoricalEquivalence el hLower hRight
    (categoricalEquivalence_of_rlp_monomorphisms hl)).2 hcRight
  have hp := filteredFamilyComparison_of_leftFibrationPullback (isPullback_mappingSquareToTrianglesOver f c)
    hE hUpper hLower hLong (categoricalFibrations_mappingSquareUpperToLong f c) hcUpper hcLower hcLong
  exact (filteredFamilyComparison_iff_of_categoricalEquivalence m
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_corepresentingLeftFibration x c)) hE hm).2 hp

/-- The original filtered cone comparison in the arrow category follows
from the three original point-mapping comparisons in its commuting square. -/
theorem geometric_corepresentingArrow {K : SSet.{u}} {κ : Cardinal.{u}}
    (hK : IsKappaFiltered K κ)
    (x : (Δ[0] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (c : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (h : ∀ i j : Fin 2, simplicialGeometricWeakEquivalences
      (corepresentingConeComparison (x ≫ arrowEndpoint C i) (c ≫ arrowEndpoint C j)).left) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ C
  obtain ⟨J, _, i, hJ, hi⟩ := exists_cofinal_filteredPoset hK
  let : CategoryTheory.IsFiltered J := by
    let : Fact κ.IsRegular := ⟨hK.2.1⟩
    let : IsCardinalFiltered J κ :=
      { nonempty_cocone := fun F hF ↦ by
          have hSize : HasCardinalLT (Set.range F.obj) κ :=
            (hasCardinalLT_of_hasCardinalLT_arrow hF).of_surjective
              (Set.rangeFactorization F.obj) Set.rangeFactorization_surjective
          obtain ⟨z, hz⟩ := hJ _ hSize
          exact ⟨{ pt := z, ι.app j := homOfLE (hz _ (Set.mem_range_self j)) }⟩ }
    exact isFiltered_of_isCardinalFiltered J κ
  let r := simplicialRightConeFunctor.map i
  apply (geometric_corepresentingConeComparison_iff_cofinal_restriction hi x c).2
  apply geometric_corepresentingArrow_of_poset x (r ≫ c)
  intro a b
  exact (congrArg (fun d ↦ simplicialGeometricWeakEquivalences
    (corepresentingConeComparison (x ≫ arrowEndpoint C a) d).left)
    (Category.assoc r c (arrowEndpoint C b))).mpr
    ((geometric_corepresentingConeComparison_iff_cofinal_restriction hi _ _).1 (h a b))

/-- A diagram on the walking arrow with compact source and target is a
compact object of the actual arrow category. -/
theorem HasKappaFilteredColimits.diagramCompactnessOn_arrow {κ : Cardinal.{u}}
    (hC : HasKappaFilteredColimits C κ) : DiagramCompactnessOn C κ (Δ[1] : SSet.{u}) := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom _ C
  intro f hf K hK c hc
  apply geometric_corepresentingArrow hK (diagramPoint f) c
  intro i j
  let a := stdSimplex.obj₀Equiv.symm i
  let b := stdSimplex.obj₀Equiv.symm j
  have he : stdSimplex.δ i.rev = (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    fin_cases i
    · exact stdSimplex.δ_one_eq_const
    · exact stdSimplex.δ_zero_eq_const
  have hx : diagramPoint f ≫ arrowEndpoint C i = (SSet.const a : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ≫ f :=
    (diagramPoint_arrowEndpoint f i).trans (congrArg (· ≫ f) he)
  have hCompact : IsKappaCompact (diagramPoint f ≫ arrowEndpoint C i) κ :=
    (congrArg (fun y ↦ IsKappaCompact y κ) hx).mpr (hf a)
  have hColim : IsColimitDiagram (c ≫ arrowEndpoint C j) :=
    (isColimitDiagram_functorSimplicialSet_iff c (fun _ ↦ hC.exists_colimit hK _)).1 hc b
  exact hCompact hK _ hColim

/-- **HTT Proposition 5.3.4.13.** A diagram on a small simplicial shape is
a compact object of the actual functor category if all of its vertices
are compact. The given filtered colimit and its pointwise comparison
maps are retained throughout. -/
theorem isKappaCompact_diagramPoint_of_vertexwise {D : SSet.{u}} {κ : Cardinal.{u}}
    (hD : HasKappaFilteredColimits D κ) {K : SSet.{u}}
    (hK : LeanFormalizations.Quasicategories.IsKappaSmall K κ)
    (p : K ⟶ D) (hp : ∀ x : K _⦋0⦌,
      IsKappaCompact ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) ≫ p) κ) :
    IsKappaCompact (diagramPoint p) κ := by
  let : D.Quasicategory := hD.quasicategory
  intro I hI c hc
  exact hD.diagramCompactnessOn_of_arrow hD.diagramCompactnessOn_arrow K hK p hp hI c hc

end

end HigherToposTheory
