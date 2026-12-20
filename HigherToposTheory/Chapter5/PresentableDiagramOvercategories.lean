module

public import HigherToposTheory.Chapter4.FatSliceEndpointPullbacks
import all HigherToposTheory.Chapter4.FatSliceEndpointPullbacks
public import HigherToposTheory.Chapter5.PresentableFunctorQuasicategories
public import HigherToposTheory.Chapter5.PresheafAmbient
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks
import all HigherToposTheory.Chapter5.CompactDiagramClosure
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter4.CofinalKanComplex

/-!
# Overcategories of small diagrams

[HTT Proposition 5.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=487)
(April 9, 2017, printed p. 469). The ordinary overcategory of the supplied
diagram has its colimits by Proposition 1.2.13.8. For accessibility, the fat
overcategory comparison uses the corrected endpoint square of Corollary
5.4.6.7, including the constant diagram at the varying cone apex.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open scoped Simplicial

universe u v w

namespace HigherToposTheory

open PresheafAmbient (PreservesSmallColimits)

noncomputable section

variable {K C : SSet.{w}}

/-- The original cone in the ordinary overcategory is a colimit exactly when its projection
from that overcategory is a colimit. The shape is small in the fixed universe. -/
theorem isColimitDiagram_smallOvercategory_iff [C.Quasicategory]
    (hC : HasSmallColimitsIn.{u, w} C) (p : K ⟶ C)
    {J : SSet.{w}} [FunctorToTypes.Small.{u} J]
    (c : simplicialRightCone J ⟶ simplicialOvercategory p) :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ simplicialOvercategoryProjection p) := by
  let d := (simplicialRightConeDiagram.app J ≫ c) ≫ simplicialOvercategoryProjection p
  obtain ⟨r, hr, hColim⟩ := hC J d
  let x := (simplicialUndercategoryVertexEquiv d).symm ⟨r, hr⟩
  exact isColimitDiagram_iff_isColimitDiagram_comp_projection p c
    ⟨x, (isInfinityColimit_iff_isColimitDiagram d x).2
      (by simpa only [x, Equiv.apply_symm_apply] using hColim)⟩

/-- The original ordinary overcategory projection preserves small colimit cones. -/
theorem preservesSmallColimits_simplicialOvercategoryProjection [C.Quasicategory]
    (hC : HasSmallColimitsIn.{u, w} C) (p : K ⟶ C) :
    PreservesSmallColimits.{u, w} (simplicialOvercategoryProjection p) := by
  intro J _ c hc
  exact (isColimitDiagram_smallOvercategory_iff hC p c).1 hc

/-- An actual diagram in the ordinary overcategory extends to a colimit cone. Its original
projection to the ambient category is a colimit cone. -/
theorem exists_smallColimitDiagram_overcategory
    (hC : HasSmallColimitsIn.{u, w} C) (p : K ⟶ C)
    {J : SSet.{w}} [FunctorToTypes.Small.{u} J] (d : J ⟶ simplicialOvercategory p) :
    ∃ c : simplicialRightCone J ⟶ simplicialOvercategory p,
      simplicialRightConeDiagram.app J ≫ c = d ∧ IsColimitDiagram c ∧
      IsColimitDiagram (c ≫ simplicialOvercategoryProjection p) := by
  let r := d ≫ simplicialOvercategoryProjection p
  obtain ⟨c, hc, hColim⟩ := hC J r
  let x := (simplicialUndercategoryVertexEquiv r).symm ⟨c, hc⟩
  exact exists_isColimitDiagram_of_exists_isInfinityColimit_postcomp p d
    ⟨x, (isInfinityColimit_iff_isColimitDiagram r x).2
      (by simpa only [x, Equiv.apply_symm_apply] using hColim)⟩

/-- The literal ordinary overcategory admits colimits of every shape at the same smallness
bound as its ambient category. -/
theorem HasSmallColimitsIn.overcategory (hC : HasSmallColimitsIn.{u, w} C) (p : K ⟶ C) :
    HasSmallColimitsIn.{u, w} (simplicialOvercategory p) := by
  intro J _ d
  obtain ⟨c, hc, hColim, _⟩ := exists_smallColimitDiagram_overcategory hC p d
  exact ⟨c, hc, hColim⟩

/-- Colimits of the original ordinary cone also give colimits after comparison with the
fat overcategory. The two resulting cones in `C` agree literally. -/
theorem smallColimitDiagram_overcategory_comparison [C.Quasicategory] (p : K ⟶ C)
    {J : SSet.{w}} (c : simplicialRightCone J ⟶ simplicialOvercategory p) :
    (IsColimitDiagram c ↔ IsColimitDiagram (c ≫ fatOvercategoryComparison p)) ∧
      (c ≫ fatOvercategoryComparison p) ≫ fatOvercategoryProjection p =
        c ≫ simplicialOvercategoryProjection p := by
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : (fatOvercategory p).Quasicategory := quasicategory_fatOvercategory p
  exact ⟨(isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (isCategoricalEquivalence_fatOvercategoryComparison p) c).symm,
    by rw [Category.assoc, fatOvercategoryComparison_projection]⟩


private def endpointPair (K C : SSet.{w}) :
    ((ihom (K ⨿ K)).obj C) ⟶ ((ihom K).obj C) ⊗ ((ihom K).obj C) :=
  lift ((pre coprod.inl).app C) ((pre coprod.inr).app C)

private def fromEndpoints (K C : SSet.{w}) :
    ((ihom K).obj C) ⊗ ((ihom K).obj C) ⟶ ((ihom (K ⨿ K)).obj C) :=
  let P := ((ihom K).obj C) ⊗ ((ihom K).obj C)
  curry (inv (coprodComparison (tensorRight P) K K) ≫
    coprod.desc (uncurry (fst (((ihom K).obj C)) (((ihom K).obj C))))
      (uncurry (snd (((ihom K).obj C)) (((ihom K).obj C)))))

private theorem fromEndpoints_fst (K C : SSet.{w}) :
    fromEndpoints K C ≫ (pre coprod.inl).app C = fst _ _ := by
  apply uncurry_injective
  rw [uncurry_pre_app, fromEndpoints, uncurry_curry]
  exact (map_inl_inv_coprodComparison_assoc (tensorRight _) _).trans (coprod.inl_desc _ _)

private theorem fromEndpoints_snd (K C : SSet.{w}) :
    fromEndpoints K C ≫ (pre coprod.inr).app C = snd _ _ := by
  apply uncurry_injective
  rw [uncurry_pre_app, fromEndpoints, uncurry_curry]
  exact (map_inr_inv_coprodComparison_assoc (tensorRight _) _).trans (coprod.inr_desc _ _)

/-- Diagrams on the two copies of the actual shape give exactly a pair of diagrams. -/
def smallOvercategoryEndpointIso (K C : SSet.{w}) :
    ((ihom (K ⨿ K)).obj C) ≅ ((ihom K).obj C) ⊗ ((ihom K).obj C) where
  hom := endpointPair K C
  inv := fromEndpoints K C
  hom_inv_id := by
    apply uncurry_injective
    apply (cancel_epi (coprodComparison (tensorRight _) K K)).1
    apply coprod.hom_ext
    · simp only [inl_coprodComparison_assoc]
      change (coprod.inl ▷ _) ≫ uncurry (endpointPair K C ≫ fromEndpoints K C) =
        (coprod.inl ▷ _) ≫ uncurry (𝟙 ((ihom (K ⨿ K)).obj C))
      rw [← uncurry_pre_app, ← uncurry_pre_app, Category.assoc, fromEndpoints_fst,
        Category.id_comp, endpointPair, lift_fst]
    · simp only [inr_coprodComparison_assoc]
      change (coprod.inr ▷ _) ≫ uncurry (endpointPair K C ≫ fromEndpoints K C) =
        (coprod.inr ▷ _) ≫ uncurry (𝟙 ((ihom (K ⨿ K)).obj C))
      rw [← uncurry_pre_app, ← uncurry_pre_app, Category.assoc, fromEndpoints_snd,
        Category.id_comp, endpointPair, lift_snd]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, endpointPair, lift_fst, Category.id_comp, fromEndpoints_fst]
    · rw [Category.assoc, endpointPair, lift_snd, Category.id_comp, fromEndpoints_snd]

/-- The two endpoint embeddings of the original cylinder on the supplied shape. -/
def smallOvercategoryEndpointInclusion (K : SSet.{w}) : K ⨿ K ⟶ K ⊗ Δ[1] :=
  coprod.desc SSet.ι₀ SSet.ι₁

instance (K : SSet.{w}) : Mono (smallOvercategoryEndpointInclusion K) := by
  apply mono_coprod_desc_const_endpoints
  exact fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective h)

/-- The coproduct restriction followed by the diagram-pair isomorphism gives the original
corrected endpoint restriction. -/
theorem smallOvercategoryEndpointRestriction_comparison (K C : SSet.{w}) :
    (pre (smallOvercategoryEndpointInclusion K)).app C ≫ (smallOvercategoryEndpointIso K C).hom =
      fatSliceEndpointRestrictions K C := by
  let T := (ihom (K ⊗ (Δ[1] : SSet.{w}))).obj C
  have h (j : K ⟶ K ⨿ K) :
      (pre (smallOvercategoryEndpointInclusion K)).app C ≫ (pre j).app C =
        (pre (j ≫ smallOvercategoryEndpointInclusion K)).app C := by
    apply uncurry_injective
    rw [uncurry_pre_app]
    have eval (A : SSet.{w}) (i : A ⟶ K ⊗ Δ[1]) :
        uncurry ((pre i).app C) = (i ▷ T) ≫ uncurry (𝟙 T) := by
      simpa only [Category.id_comp] using uncurry_pre_app C (𝟙 T) i
    rw [eval, eval, ← comp_whiskerRight_assoc]
  apply CartesianMonoidalCategory.hom_ext
  · change ((pre (smallOvercategoryEndpointInclusion K)).app C ≫ endpointPair K C) ≫ fst _ _ = _
    rw [Category.assoc, endpointPair, lift_fst, h, smallOvercategoryEndpointInclusion, coprod.inl_desc,
      fatSliceEndpointRestrictions, lift_fst]
  · change ((pre (smallOvercategoryEndpointInclusion K)).app C ≫ endpointPair K C) ≫ snd _ _ = _
    rw [Category.assoc, endpointPair, lift_snd, h, smallOvercategoryEndpointInclusion, coprod.inr_desc,
      fatSliceEndpointRestrictions, lift_snd]

/-- The bottom leg of the corrected square, with first component the constant diagram
at the varying apex and second component the supplied diagram. -/
def smallOvercategoryEndpointValues (p : K ⟶ C) : C ⟶ ((ihom (K ⨿ K)).obj C) :=
  fatOvercategoryEndpointValues p ≫ (smallOvercategoryEndpointIso K C).inv

/-- The corrected original fat-overcategory pullback, presented with the cotensor of the
coproduct shape as base. Its right leg is literal restriction to the two endpoints. -/
theorem isPullback_smallOvercategoryEndpoints (p : K ⟶ C) :
    IsPullback (fatOvercategoryCylinder p) (fatOvercategoryProjection p)
      ((pre (smallOvercategoryEndpointInclusion K)).app C) (smallOvercategoryEndpointValues p) := by
  refine (isPullback_fatOvercategoryEndpoints p).flip.of_iso (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (smallOvercategoryEndpointIso K C).symm ?_ ?_ ?_ ?_
  · simp
  · simp
  · rw [← smallOvercategoryEndpointRestriction_comparison K C, Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.refl_hom, Category.id_comp]
  · simp only [Iso.symm_hom, Iso.refl_hom, Category.id_comp, smallOvercategoryEndpointValues]

/-- The corrected square on the two actual endpoints is Joyal homotopy Cartesian. -/
theorem isJoyalHomotopyCartesian_smallOvercategoryEndpoints [C.Quasicategory] (p : K ⟶ C) :
    IsJoyalHomotopyCartesian (fatOvercategoryCylinder p) (fatOvercategoryProjection p)
      ((pre (smallOvercategoryEndpointInclusion K)).app C) (smallOvercategoryEndpointValues p) :=
  IsJoyalHomotopyCartesian.of_isPullback (isPullback_smallOvercategoryEndpoints p)
    (categoricalFibrations_diagramRestriction (smallOvercategoryEndpointInclusion K))

/-- The right map of the corrected square preserves the actual small colimit cones, by
restriction of the pointwise criterion on its cylinder and endpoint shapes. -/
theorem preservesSmallColimits_smallOvercategoryEndpointRestriction [C.Quasicategory]
    (hC : HasSmallColimitsIn.{u, w} C) :
    PreservesSmallColimits.{u, w} ((pre (smallOvercategoryEndpointInclusion K)).app C) := by
  intro J _ c hc
  exact isColimitDiagram_diagramRestriction _ c hc (hC J)


/-- At the first endpoint, the original lower leg makes the apex into a constant diagram. -/
theorem smallOvercategoryEndpointValues_inl (p : K ⟶ C) :
    smallOvercategoryEndpointValues p ≫ (pre coprod.inl).app C = curry (snd K C) := by
  rw [smallOvercategoryEndpointValues, Category.assoc]
  change fatOvercategoryEndpointValues p ≫ (fromEndpoints K C ≫ (pre coprod.inl).app C) = _
  rw [fromEndpoints_fst, fatOvercategoryEndpointValues, lift_fst]

/-- At the second endpoint, the original lower leg retains the entire supplied diagram. -/
theorem smallOvercategoryEndpointValues_inr (p : K ⟶ C) :
    smallOvercategoryEndpointValues p ≫ (pre coprod.inr).app C = curry (fst K C ≫ p) := by
  rw [smallOvercategoryEndpointValues, Category.assoc]
  change fatOvercategoryEndpointValues p ≫ (fromEndpoints K C ≫ (pre coprod.inr).app C) = _
  rw [fromEndpoints_snd, fatOvercategoryEndpointValues, lift_snd]

private theorem coprod_vertex (s : (K ⨿ K) _⦋0⦌) :
    (∃ t : K _⦋0⦌, s = (coprod.inl : K ⟶ K ⨿ K).app (op ⦋0⦌) t) ∨
    (∃ t : K _⦋0⦌, s = (coprod.inr : K ⟶ K ⨿ K).app (op ⦋0⦌) t) := by
  let E := (evaluation SimplexCategoryᵒᵖ (Type w)).obj (op ⦋0⦌)
  have h := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves E (colimit.isColimit (pair K K))) s
  rcases h with ⟨⟨i⟩, t, rfl⟩
  cases i
  · exact Or.inl ⟨t, rfl⟩
  · exact Or.inr ⟨t, rfl⟩

/-- The varying-apex and fixed-diagram map of the corrected square preserves the given
small filtered colimit cones. At the fixed endpoint the indexing shape is weakly contractible. -/
theorem preservesSmallKappaFilteredColimits_smallOvercategoryEndpointValues [C.Quasicategory]
    (hC : HasSmallColimitsIn.{u, w} C) (p : K ⟶ C) (κ : Cardinal.{v}) :
    PreservesSmallKappaFilteredColimits.{w, v, u} (smallOvercategoryEndpointValues p) κ := by
  intro J _ hJ c hc
  apply (isColimitDiagram_functorSimplicialSet_iff (c ≫ smallOvercategoryEndpointValues p)
    (fun _ ↦ hC J _)).2
  intro s
  rcases coprod_vertex s with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · have hEval : (c ≫ smallOvercategoryEndpointValues p) ≫
        evalAtVertex ((coprod.inl : K ⟶ K ⨿ K).app (op ⦋0⦌) t) C = c := by
      rw [Category.assoc, ← diagramRestriction_eval (coprod.inl : K ⟶ K ⨿ K) t,
        ← Category.assoc (smallOvercategoryEndpointValues p), smallOvercategoryEndpointValues_inl,
        comp_evalAtVertex, uncurry_curry, lift_snd, Category.comp_id]
    exact (congrArg (IsColimitDiagram (K := J)) hEval).mpr hc
  · have hEval : (c ≫ smallOvercategoryEndpointValues p) ≫
        evalAtVertex ((coprod.inr : K ⟶ K ⨿ K).app (op ⦋0⦌) t) C =
          SSet.const (p.app (op ⦋0⦌) t) := by
      rw [Category.assoc, ← diagramRestriction_eval (coprod.inr : K ⟶ K ⨿ K) t,
        ← Category.assoc (smallOvercategoryEndpointValues p), smallOvercategoryEndpointValues_inr,
        comp_evalAtVertex, uncurry_curry, lift_fst_assoc, SSet.const_comp, SSet.comp_const]
    exact (congrArg (IsColimitDiagram (K := J)) hEval).mpr
      (isColimitDiagram_const_of_isWeaklyContractible hJ.isWeaklyContractible _)

private theorem small_cylinder [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} (K ⊗ (Δ[1] : SSet.{w})) := by
  intro d
  let : Small.{u} (K.obj d) := hK d
  let : Small.{u} ((Δ[1] : SSet.{w}).obj d) := small_of_injective stdSimplex.objEquiv.injective
  change Small.{u} (K.obj d × (Δ[1] : SSet.{w}).obj d)
  infer_instance

private theorem small_coprod [hK : FunctorToTypes.Small.{u} K] :
    FunctorToTypes.Small.{u} (K ⨿ K) := by
  intro d
  let E := (evaluation SimplexCategoryᵒᵖ (Type w)).obj d
  let : Small.{u} (K.obj d) := hK d
  let e := (asIso (coprodComparison E K K)).symm ≪≫ Types.binaryCoproductIso (K.obj d) (K.obj d)
  exact small_of_injective e.toEquiv.injective


/-- Both cotensor objects in the corrected endpoint square are presentable for the original
bound, because the cylinder and the two copies of the original shape are small. -/
theorem isPresentableQuasicategory_smallOvercategoryEndpointCotensors
    {K C : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K]
    (hC : IsPresentableQuasicategory.{u, w} C) :
    IsPresentableQuasicategory.{u, w} ((ihom (K ⊗ Δ[1])).obj C) ∧
      IsPresentableQuasicategory.{u, w} ((ihom (K ⨿ K)).obj C) := by
  let : FunctorToTypes.Small.{u} (K ⊗ (Δ[1] : SSet.{max (u + 1) w})) := small_cylinder
  let : FunctorToTypes.Small.{u} (K ⨿ K) := small_coprod
  exact ⟨isPresentableQuasicategory_functor hC, isPresentableQuasicategory_functor hC⟩

private theorem isPresentableQuasicategory_overcategory_of_fatPresentation
    {K C : SSet.{max (u + 1) w}} [C.Quasicategory] (p : K ⟶ C)
    (hC : HasSmallColimitsIn.{u, max (u + 1) w} C) {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {A : SSet.{u}} [A.Quasicategory]
    (e : (SSet.uliftFunctor.{w, u + 1}).obj (indObjects A κ : SSet.{u + 1}) ⟶ fatOvercategory p)
    (he : categoricalEquivalences e) : IsPresentableQuasicategory.{u, w} (simplicialOvercategory p) := by
  let : (simplicialOvercategory p).Quasicategory := quasicategory_simplicialOvercategory p
  let : (fatOvercategory p).Quasicategory := quasicategory_fatOvercategory p
  obtain ⟨g, hf, hg⟩ := (categoricalEquivalences_iff_exists_inverse (fatOvercategoryComparison p)).1
    (categoricalEquivalences_fatOvercategoryComparison p)
  have hgEquiv : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨fatOvercategoryComparison p, hg, hf⟩
  exact ⟨inferInstance, ⟨κ, hκ, A, inferInstance, e ≫ g,
    categoricalEquivalences.comp_mem _ _ he hgEquiv⟩, hC.overcategory p⟩

/-- **HTT Proposition 5.5.3.10.** The ordinary overcategory of the supplied small diagram
in a presentable quasicategory is presentable at the same smallness bound. -/
theorem isPresentableQuasicategory_overcategory
    {K C : SSet.{max (u + 1) w}} [FunctorToTypes.Small.{u} K] (p : K ⟶ C)
    (hC : IsPresentableQuasicategory.{u, w} C) :
    IsPresentableQuasicategory.{u, w} (simplicialOvercategory p) := by
  let : C.Quasicategory := hC.1
  let : (fatOvercategory p).Quasicategory := quasicategory_fatOvercategory p
  obtain ⟨hCylinder, hEndpoints⟩ :=
    isPresentableQuasicategory_smallOvercategoryEndpointCotensors.{u, w} (K := K) hC
  let : ((ihom (K ⊗ Δ[1])).obj C).Quasicategory := hCylinder.1
  let : ((ihom (K ⨿ K)).obj C).Quasicategory := hEndpoints.1
  have accessible {D : SSet.{max (u + 1) w}} (hD : IsPresentableQuasicategory.{u, w} D) :
      IsAccessibleQuasicategoryInAmbient.{u, w} D := by
    obtain ⟨κ, hκ, A, hA, e, he⟩ := hD.2.1
    exact ⟨κ, hκ, A, hA, e, he⟩
  have hRestriction :
      IsAccessibleFunctorInAmbient.{u, w} ((pre (smallOvercategoryEndpointInclusion K)).app C) :=
    ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0.out, fun {_} [_] _ c hc ↦
      preservesSmallColimits_smallOvercategoryEndpointRestriction hC.2.2 c hc⟩
  have hValues : IsAccessibleFunctorInAmbient.{u, w} (smallOvercategoryEndpointValues p) :=
    ⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0.out,
      preservesSmallKappaFilteredColimits_smallOvercategoryEndpointValues hC.2.2 p Cardinal.aleph0⟩
  obtain ⟨κ, hκ, A, hA, e, he⟩ := (IsJoyalHomotopyCartesian.accessibility.{u, w}
    (isJoyalHomotopyCartesian_smallOvercategoryEndpoints p)
    (accessible hCylinder) (accessible hC) (accessible hEndpoints) hRestriction hValues).1
  let : A.Quasicategory := hA
  exact isPresentableQuasicategory_overcategory_of_fatPresentation.{u, w} p hC.2.2 hκ e he

end

end HigherToposTheory
