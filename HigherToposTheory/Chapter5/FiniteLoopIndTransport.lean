module

public import HigherToposTheory.Chapter2.HomotopicMorphisms
public import HigherToposTheory.Chapter4.FunctorSimplicialSetEquivalences
public import HigherToposTheory.Chapter5.AbelianGroupInfinityIndComparison
public import HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.KappaContinuity
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

/-!
# Transport of the finite-loop obstruction to the printed Ind-subcategory

This is the transport step for HTT Warning 5.3.5.16 (April 2017, printed p. 410).
It uses a comparison equivalence compatible with the actual generator maps;
it does not construct that equivalence or the filtered presentation in the warning.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.FiniteLoopIndTransport

open AbelianGroupInfinityIndComparison (base FG inclusion inclusionNerve inclusionNerve_vertex)
open FiniteLoopIndObstruction (loop loopVertex functionSpaceAb underlyingGroup rationalLoopVertex)

noncomputable section

/-- The literal printed Ind-subcategory of the small nerve of finitely generated groups. -/
abbrev printedInd : SSet.{1} := indObjects base Cardinal.aleph0.{1}

/-- The domain of the printed generator map, lifted into the presheaf universe. -/
abbrev liftedBase : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj base

/-- The actual printed Yoneda map into the Ind-subcategory. -/
abbrev generatorMap : liftedBase ⟶ printedInd := printedIndYoneda base Cardinal.isRegular_aleph0

/-- The actual functor simplicial set out of the finite loop. -/
abbrev functionSpaceInd : SSet.{1} := (ihom (loop : SSet.{1})).obj printedInd

private def nerveDecoder {K : SSet.{1}} {D : Type 1} [SmallCategory D]
    (f : K ⟶ nerve D) : K.HomotopyCategory ⥤ D :=
  Truncated.HomotopyCategory.descOfTruncation ((SSet.truncation 2).map f)

private theorem finite_included_loop (a : loop ⟶ liftedBase) :
    Module.Finite ℤ (underlyingGroup
      (functionSpaceVertexEquiv loop (nerve FiniteLoopIndObstruction.Ab) (a ≫ inclusionNerve))) := by
  rw [FiniteLoopIndObstruction.underlyingGroup_functionSpaceVertexEquiv]
  -- Identify the lifted vertex with the nerve vertex of its represented module.
  let v := a.app (op ⦋0⦌) loopVertex
  let G : FG := nerveEquiv v.down
  have hx : ULift.up (nerveEquiv.symm G) = a.app (op ⦋0⦌) loopVertex := by
    apply ULift.ext
    exact nerveEquiv.symm_apply_apply v.down
  have hi : inclusionNerve.app (op ⦋0⦌) (a.app (op ⦋0⦌) loopVertex) =
      nerveEquiv.symm (AsSmall.up.obj (inclusion.obj G)) :=
    (congrArg (fun x : liftedBase _⦋0⦌ ↦ inclusionNerve.app (op ⦋0⦌) x) hx).symm.trans
      (inclusionNerve_vertex G)
  have hm : Module.Finite ℤ ((AsSmall.down (C := ModuleCat.{0} ℤ)).obj
      (nerveEquiv (nerveEquiv.symm
        (AsSmall.up.obj (inclusion.obj G) : FiniteLoopIndObstruction.Ab)))) := by
    rw [Equiv.apply_symm_apply]
    exact ((FGModuleRepr.embed ℤ).obj G).property
  exact hi.symm ▸ hm

private theorem finite_of_homotopic_loop {f g : loop ⟶ nerve FiniteLoopIndObstruction.Ab} (h : AreHomotopic f g)
    (hg : Module.Finite ℤ (underlyingGroup (functionSpaceVertexEquiv loop (nerve FiniteLoopIndObstruction.Ab) g))) :
    Module.Finite ℤ (underlyingGroup (functionSpaceVertexEquiv loop (nerve FiniteLoopIndObstruction.Ab) f)) := by
  rw [FiniteLoopIndObstruction.underlyingGroup_functionSpaceVertexEquiv] at hg ⊢
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  obtain ⟨e⟩ := h
  let C := Cat.of FiniteLoopIndObstruction.Ab
  let D := (loop : SSet.{1}).HomotopyCategory ⥤ FiniteLoopIndObstruction.Ab
  let d := nerveDecoder (D := D) (FiniteLoopIndObstruction.functorNerveIso loop C).hom
  have hd (a : loop ⟶ nerve FiniteLoopIndObstruction.Ab) :
      (d.obj (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv loop (nerve FiniteLoopIndObstruction.Ab) a))).obj
        (SSet.HomotopyCategory.mk loopVertex) = nerveEquiv (a.app (op ⦋0⦌) loopVertex) := by
    change (nerveEquiv ((FiniteLoopIndObstruction.functorNerveIso loop C).hom.app (op ⦋0⦌)
      (functionSpaceVertexEquiv loop (nerve FiniteLoopIndObstruction.Ab) a))).obj _ = _
    exact congrArg (fun F : D ↦ F.obj (SSet.HomotopyCategory.mk loopVertex))
      (FiniteLoopIndObstruction.functorNerveIso_vertex loop C a)
  let ev : D ⥤ ModuleCat.{0} ℤ :=
    (CategoryTheory.evaluation _ _).obj (SSet.HomotopyCategory.mk loopVertex) ⋙ AsSmall.down
  let i := ev.mapIso (d.mapIso e)
  have hi : (AsSmall.down (C := ModuleCat.{0} ℤ)).obj
        (nerveEquiv (g.app (op ⦋0⦌) loopVertex)) ≅
      (AsSmall.down (C := ModuleCat.{0} ℤ)).obj
        (nerveEquiv (f.app (op ⦋0⦌) loopVertex)) :=
    eqToIso (congrArg AsSmall.down.obj (hd g).symm) ≪≫ i.symm ≪≫
      eqToIso (congrArg AsSmall.down.obj (hd f))
  let := hg
  exact Module.Finite.of_surjective hi.hom.hom (ConcreteCategory.bijective_of_isIso hi.hom).2

/-- A generator loop, transported by the literal map `E`, has finitely generated
underlying group. The square need only commute up to equivalence of functors. -/
theorem finite_transported_generator_loop (E : printedInd ⟶ nerve FiniteLoopIndObstruction.Ab)
    (hgen : AreHomotopic (generatorMap ≫ E) inclusionNerve)
    (a : loop ⟶ liftedBase) :
    Module.Finite ℤ (underlyingGroup (((ihom (loop : SSet.{1})).map E).app (op ⦋0⦌)
      (functionSpaceVertexEquiv loop printedInd (a ≫ generatorMap)))) := by
  rw [functionSpaceVertexEquiv_post, Category.assoc]
  exact finite_of_homotopic_loop (hgen.comp_left a) (finite_included_loop a)

-- Decode the actual cone over an ordinary nerve, not just a diagram with the same vertices.
private theorem exists_ordinaryCocone {I D : Type 1} [SmallCategory I] [SmallCategory D]
    (q : simplicialRightCone (nerve I) ⟶ nerve D) :
    ∃ (F : I ⥤ D) (c : Cocone F), nerveCoconeDiagram c = q := by
  let p : nerveFunctor.obj (Cat.of I) ⟶ nerveFunctor.obj (Cat.of D) :=
    simplicialRightConeDiagram.app (nerve I) ≫ q
  let F := (nerveFunctor.fullyfaithful.preimage p).toFunctor
  have hF : nerveMap F = p := nerveFunctor.fullyfaithful.map_preimage p
  let x := (simplicialUndercategoryVertexEquiv (nerveMap F)).symm ⟨q, hF.symm⟩
  obtain ⟨c, hc⟩ := (nerveEquiv.symm.trans
    (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
      ((nerveCoconeIso F).hom.app (op ⦋0⦌))))).surjective x
  refine ⟨F, c, ?_⟩
  rw [nerveCoconeDiagram_eq_vertexEquiv]
  change (simplicialUndercategoryVertexEquiv (nerveMap F)
    ((nerveCoconeIso F).hom.app (op ⦋0⦌) (nerveEquiv.symm c))).val = q
  rw [show (nerveCoconeIso F).hom.app (op ⦋0⦌) (nerveEquiv.symm c) = x from hc]
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

private theorem nerveCoconeDiagram_apex {I D : Type 1} [SmallCategory I] [SmallCategory D]
    {F : I ⥤ D} (c : Cocone F) :
    (nerveCoconeDiagram c).app (op ⦋0⦌) (simplicialRightConeVertex (nerve I)) =
      nerveEquiv.symm c.pt := by
  have h := congrArg (SSet.yonedaEquiv (X := nerve D) (n := ⦋0⦌)) (nerveCoconeDiagram_inr c)
  rw [SSet.yonedaEquiv_comp] at h
  exact h.trans ((SSet.yonedaEquiv (X := nerve D) (n := ⦋0⦌)).apply_symm_apply
    (show nerve D _⦋0⦌ from nerveEquiv.symm c.pt))

set_option backward.isDefEq.respectTransparency false in
private theorem no_filteredColimit_ab_of_apex_iso {J : SSet.{1}}
    (hJ : IsKappaFiltered J Cardinal.aleph0.{1}) {n : ℕ} (hn : 1 < n)
    (q : simplicialRightCone J ⟶ functionSpaceAb)
    (hapex : Nonempty (HomotopyCategory.mk (q.app (op ⦋0⦌) (simplicialRightConeVertex J)) ≅
      HomotopyCategory.mk (rationalLoopVertex n)))
    (hf : ∀ v : J _⦋0⦌, Module.Finite ℤ
      (underlyingGroup ((simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) v))) :
    ¬ IsColimitDiagram q := by
  intro hcol
  obtain ⟨I, hI, j, hIfilt, hj⟩ := exists_cofinal_filteredPoset hJ
  let : PartialOrder I := hI
  let D := (loop : SSet.{1}).HomotopyCategory ⥤ FiniteLoopIndObstruction.Ab
  let e : functionSpaceAb ≅ nerve D :=
    FiniteLoopIndObstruction.functorNerveIso loop (Cat.of FiniteLoopIndObstruction.Ab)
  have : functionSpaceAb.Quasicategory := functorSimplicialSet_quasicategory _ _
  let q' := simplicialRightConeFunctor.map j ≫ q
  have hq' : IsColimitDiagram q' := (hj.isColimitDiagram_reindex_iff q).2 hcol
  have hncol : IsColimitDiagram (q' ≫ e.hom) :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.hom) q').2 hq'
  obtain ⟨F, c, hc⟩ := exists_ordinaryCocone (D := D) (q' ≫ e.hom)
  obtain ⟨hcCol⟩ := (isColimitDiagram_nerveCoconeDiagram_iff c).1 (hc.symm ▸ hncol)
  let d := nerveDecoder (D := D) e.hom
  have hpt : c.pt = d.obj (HomotopyCategory.mk
      (q.app (op ⦋0⦌) (simplicialRightConeVertex J))) := by
    have hv := nerveCoconeDiagram_apex c
    rw [hc] at hv
    change e.hom.app (op ⦋0⦌) (q.app (op ⦋0⦌)
      ((simplicialRightConeFunctor.map j).app (op ⦋0⦌) (simplicialRightConeVertex (nerve I)))) =
      nerveEquiv.symm c.pt at hv
    rw [simplicialRightConeVertex_map] at hv
    exact nerveEquiv.symm.injective (hv.symm.trans (Equiv.symm_apply_apply _ _).symm)
  obtain ⟨i⟩ := hapex
  let u := eqToIso hpt ≪≫ d.mapIso i
  -- Postcompose the ordinary cocone legs with the apex iso, leaving `F` fixed.
  let r := nerveCoconeDiagram (c.extend u.hom) ≫ e.inv
  have hr : IsColimitDiagram r :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.inv) _).2
      ((isColimitDiagram_nerveCoconeDiagram_iff _).2 ⟨hcCol.extendIso u.hom⟩)
  have hrpt : r.app (op ⦋0⦌) (simplicialRightConeVertex (nerve I)) = rationalLoopVertex n := by
    change e.inv.app (op ⦋0⦌)
      ((nerveCoconeDiagram (c.extend u.hom)).app (op ⦋0⦌) (simplicialRightConeVertex (nerve I))) = _
    rw [nerveCoconeDiagram_apex]
    change e.inv.app (op ⦋0⦌) (nerveEquiv.symm
      (nerveEquiv (e.hom.app (op ⦋0⦌) (rationalLoopVertex n)))) = _
    rw [(nerveEquiv (C := D)).symm_apply_apply]
    change (e.hom ≫ e.inv).app (op ⦋0⦌) (rationalLoopVertex n) = _
    rw [e.hom_inv_id]
    rfl
  have hbase : simplicialRightConeDiagram.app (nerve I) ≫ r =
      j ≫ simplicialRightConeDiagram.app J ≫ q := by
    have h := nerveCoconeDiagram_inl c
    rw [hc] at h
    change simplicialRightConeDiagram.app (nerve I) ≫ q' ≫ e.hom = nerveMap F at h
    change simplicialRightConeDiagram.app (nerve I) ≫ nerveCoconeDiagram (c.extend u.hom) ≫ e.inv = _
    have hext : simplicialRightConeDiagram.app (nerve I) ≫
        nerveCoconeDiagram (c.extend u.hom) = nerveMap F := nerveCoconeDiagram_inl _
    rw [← Category.assoc, hext, ← h]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [q']
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
    rfl
  refine FiniteLoopIndObstruction.no_filteredColimit (isKappaFiltered_nerve_iff hJ.2.1 |>.2 hIfilt)
    hn r hrpt (fun v ↦ ?_) hr
  rw [hbase]
  exact hf (j.app (op ⦋0⦌) v)

/-- Transport the supplied cone through postcomposition by `E`. An equivalence of its
image apex with the rational-division loop suffices, even though the generator stages
are specified using the actual restriction of the cone. -/
theorem no_filteredColimit_of_apex_iso {J : SSet.{1}} (hJ : IsKappaFiltered J Cardinal.aleph0.{1})
    (E : printedInd ⟶ nerve FiniteLoopIndObstruction.Ab) (hE : SimplicialMap.IsCategoricalEquivalence E)
    (hgen : AreHomotopic (generatorMap ≫ E) inclusionNerve)
    {n : ℕ} (hn : 1 < n) (q : simplicialRightCone J ⟶ functionSpaceInd)
    (hapex : Nonempty (HomotopyCategory.mk (((ihom (loop : SSet.{1})).map E).app (op ⦋0⦌)
      (q.app (op ⦋0⦌) (simplicialRightConeVertex J))) ≅ HomotopyCategory.mk (rationalLoopVertex n)))
    (hstages : ∀ v : J _⦋0⦌, ∃ a : loop ⟶ liftedBase,
      (simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) v =
        functionSpaceVertexEquiv loop printedInd (a ≫ generatorMap)) :
    ¬ IsColimitDiagram q := by
  let F := (ihom (loop : SSet.{1})).map E
  have : (printedPresheaves base).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : printedInd.Quasicategory := fullSubcategory_quasicategory _
  have : functionSpaceInd.Quasicategory := functorSimplicialSet_quasicategory _ _
  have : functionSpaceAb.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hF : SimplicialMap.IsCategoricalEquivalence F := hE.functorSimplicialSet_postcomp loop
  intro hcol
  apply no_filteredColimit_ab_of_apex_iso hJ hn (q ≫ F) hapex _
    ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence hF q).2 hcol)
  intro v
  obtain ⟨a, ha⟩ := hstages v
  rw [← Category.assoc]
  change Module.Finite ℤ (underlyingGroup (F.app (op ⦋0⦌)
    ((simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) v)))
  rw [ha]
  exact finite_transported_generator_loop E hgen a

/-- The strict-apex case of `no_filteredColimit_of_apex_iso`. -/
theorem no_filteredColimit {J : SSet.{1}} (hJ : IsKappaFiltered J Cardinal.aleph0.{1})
    (E : printedInd ⟶ nerve FiniteLoopIndObstruction.Ab) (hE : SimplicialMap.IsCategoricalEquivalence E)
    (hgen : AreHomotopic (generatorMap ≫ E) inclusionNerve)
    {n : ℕ} (hn : 1 < n) (q : simplicialRightCone J ⟶ functionSpaceInd)
    (hapex : ((ihom (loop : SSet.{1})).map E).app (op ⦋0⦌)
      (q.app (op ⦋0⦌) (simplicialRightConeVertex J)) = rationalLoopVertex n)
    (hstages : ∀ v : J _⦋0⦌, ∃ a : loop ⟶ liftedBase,
      (simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) v =
        functionSpaceVertexEquiv loop printedInd (a ≫ generatorMap)) :
    ¬ IsColimitDiagram q :=
  no_filteredColimit_of_apex_iso hJ E hE hgen hn q ⟨eqToIso (congrArg HomotopyCategory.mk hapex)⟩ hstages

/-- Given the comparison `E` and its compatibility with the printed generators, the
printed Ind-subcategory has an actual loop whose image is equivalent to rational
division and which is not a filtered colimit of loops in those generators. -/
theorem exists_loop_no_filteredColimit
    (E : printedInd ⟶ nerve FiniteLoopIndObstruction.Ab) (hE : SimplicialMap.IsCategoricalEquivalence E)
    (hgen : AreHomotopic (generatorMap ≫ E) inclusionNerve) {n : ℕ} (hn : 1 < n) :
    ∃ b : loop ⟶ printedInd,
      Nonempty (HomotopyCategory.mk (functionSpaceVertexEquiv loop (nerve FiniteLoopIndObstruction.Ab)
        (b ≫ E)) ≅ HomotopyCategory.mk (rationalLoopVertex n)) ∧
      ∀ {J : SSet.{1}}, IsKappaFiltered J Cardinal.aleph0.{1} →
        ∀ q : simplicialRightCone J ⟶ functionSpaceInd,
          q.app (op ⦋0⦌) (simplicialRightConeVertex J) = functionSpaceVertexEquiv loop printedInd b →
          (∀ v : J _⦋0⦌, ∃ a : loop ⟶ liftedBase,
            (simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) v =
              functionSpaceVertexEquiv loop printedInd (a ≫ generatorMap)) →
          ¬ IsColimitDiagram q := by
  let F := (ihom (loop : SSet.{1})).map E
  have : (printedPresheaves base).Quasicategory := functorSimplicialSet_quasicategory _ _
  have : printedInd.Quasicategory := fullSubcategory_quasicategory _
  have : functionSpaceInd.Quasicategory := functorSimplicialSet_quasicategory _ _
  have : functionSpaceAb.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hF : SimplicialMap.IsCategoricalEquivalence F := hE.functorSimplicialSet_postcomp loop
  have hEss : (mapHomotopyCategory F).EssSurj :=
    ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse
      F).1 hF.categoricalEquivalences).1
  obtain ⟨x, ⟨i⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk (rationalLoopVertex n))
  let b := (functionSpaceVertexEquiv loop printedInd).symm (HomotopyCategory.objEquiv x)
  have hb : functionSpaceVertexEquiv loop printedInd b = HomotopyCategory.objEquiv x :=
    Equiv.apply_symm_apply _ _
  have hx : Nonempty (HomotopyCategory.mk (F.app (op ⦋0⦌)
      (functionSpaceVertexEquiv loop printedInd b)) ≅ HomotopyCategory.mk (rationalLoopVertex n)) := by
    rw [hb]
    exact ⟨eqToIso (congrArg (mapHomotopyCategory F).obj
      (HomotopyCategory.objEquiv.symm_apply_apply x)) ≪≫ i⟩
  refine ⟨b, ?_, ?_⟩
  · rwa [← functionSpaceVertexEquiv_post]
  · intro J hJ q hq hs
    apply no_filteredColimit_of_apex_iso hJ E hE hgen hn q _ hs
    rwa [hq]

end

end HigherToposTheory.FiniteLoopIndTransport
