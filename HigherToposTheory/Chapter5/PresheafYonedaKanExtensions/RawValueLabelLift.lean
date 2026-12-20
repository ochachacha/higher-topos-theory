module

import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.ValueLiftNormalization
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.SmallCoherentNerveUniverse
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.CoherentSimplexUniverseMaps
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse

open CategoryTheory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.PresheafValueUniverse

noncomputable section

open SimplicialCategoryUniverse (liftedCoherentSimplex)
open SimplicialThickening (uliftOrdinalHomIso)

/-- The actual change of values on a lifted enriched label. -/
def rawLiftedLabel {C : SmallSimplicialCategory.{u}} (F : EnrichedFunctor SSet.{u} C KanCat.{u}) :
    EnrichedFunctor SSet.{max (u+1) w} (SimplicialCategoryUniverse.lift.{u,max (u+1) w} C)
      KanCat.{max (u+1) w} :=
  (enrichedFunctorTransport L.{u,w}
    ((SimplicialCategoryUniverse.down.{u,max (u+1) w} C).comp SSet.{u}
      (F.comp SSet.{u} upKan.{u,w}))).comp _ rawKanLift.{u,w}

set_option backward.isDefEq.respectTransparency false in
/-- The degreewise raw value lift of the native simplex agrees with its
lifted enriched label on the actual common-universe ordinal. -/
theorem rawSpacesValueUniverseLift_liftedSimplicialNerveMap {C : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} C KanCat.{u}) (d : SimplexCategoryᵒᵖ)
    (s : (simplicialNerveFunctor.obj C).obj d) :
    (rawSpacesValueUniverseLift.{u,w}).app d
      (ULift.up ((liftedSimplicialNerveMap (A := C) F).app d (ULift.up s))) =
      (liftedCoherentSimplex.{u,max (u+1) w} (d := d.unop) s).comp _ (rawLiftedLabel F) := by
  let e := simplicialNerveEnrichmentULiftIso.{u,max (u+1) w} (Old.{u,max (u+1) w})
  let N := SimplicialNerve (Old.{u,max (u+1) w})
  let n : N.obj d := (s.comp SSet.{u} F).comp SSet.{u} upKan.{u,w}
  let a := e.inv.app d n
  let b := liftedCoherentSimplex.{u,max (u+1) w} (d := d.unop) s
  let oi := uliftOrdinalEnrichedFunctor.{u,max (u+1) w} d.unop.len
  change a.comp _ rawKanLift.{u,w} = b.comp _ (rawLiftedLabel F)
  let E := EnrichedFunctor.precompEquiv (C := KanCat.{max (u+1) w}) oi
    (ordinalObjectEquiv.{u,max (u+1) w} d.unop.len) (fun _ ↦ rfl) (fun x y ↦ by
      change IsIso (uliftOrdinalHomIso.{u,max (u+1) w} d.unop.len x.as.down y.as.down).hom
      infer_instance)
  apply E.injective
  dsimp only [E]
  rw [EnrichedFunctor.precompEquiv_apply, EnrichedFunctor.precompEquiv_apply]
  change oi.comp _ (a.comp _ rawKanLift.{u,w}) = oi.comp _ (b.comp _ (rawLiftedLabel F))
  have ha := nerveSimplexEquiv_transport (Old.{u,max (u+1) w}) d a
  change enrichedFunctorTransport L.{u,w} (e.hom.app d (e.inv.app d n)) = _ at ha
  rw [Iso.inv_hom_id_app_apply] at ha
  have hb := SimplicialCategoryUniverse.nerveLiftIso_simplex.{u,max (u+1) w} C d s
  change oi.comp _ b = _ at hb
  rw [← EnrichedFunctor.comp_assoc, ← EnrichedFunctor.comp_assoc, ← ha, hb, rawLiftedLabel,
    ← EnrichedFunctor.comp_assoc, ← enrichedFunctorTransport_comp]
  congr 2

end

end HigherToposTheory.PresheafValueUniverse
