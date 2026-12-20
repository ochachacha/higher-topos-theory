module

public import HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.CoherentNerveArrows
import all HigherToposTheory.Chapter5.PresheafYonedaKanExtensions.CoherentNerveArrows
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter4.NecklaceColimit
import all HigherToposTheory.Chapter4.GeneralLeftExtension
import all HigherToposTheory.Chapter1.OrdinalThickeningUniverseTransport
import HigherToposTheory.Chapter1.GeometricKanComparison

public section

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

abbrev liftedKanSimplicialCategory := simplicialEnrichmentULift.{u,u+1} KanCat.{u}

abbrev kPoint {X Y : KanCat.{u}} (f : X.obj ⟶ Y.obj) :=
  ULift.up.{u+1} (functionSpaceVertexEquiv X.obj Y.obj f)

private abbrev kClass {X Y : KanCat.{u}} (f : X.obj ⟶ Y.obj) :
    of (C := liftedKanSimplicialCategory.{u}) X ⟶ of (C := liftedKanSimplicialCategory.{u}) Y :=
  SimplicialComponents.homMk (kPoint (X := X) (Y := Y) f)

set_option backward.isDefEq.respectTransparency false in
private theorem kClass_id (X : KanCat.{u}) : kClass (X := X) (Y := X) (𝟙 X.obj) = 𝟙 _ := by
  rw [← SimplicialComponents.homMk_id]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem kClass_comp {X Y Z : KanCat.{u}} (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    kClass (X := X) (Y := Y) f ≫ kClass (X := Y) (Y := Z) g =
      kClass (X := X) (Y := Z) (f ≫ g) := by
  rw [SimplicialComponents.homMk_comp]
  congr 1
  apply ULift.ext
  have h (A B : SSet.{u}) (q : A ⟶ B) : functionSpaceVertexEquiv A B q =
      (curry' q).app (op ⦋0⦌) PUnit.unit := by
    simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, SSet.yonedaEquiv_comp]
    congr 1
  have hc : @eComp SSet.{u+1} _ _ liftedKanSimplicialCategory.{u} _ X Y Z =
      Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u+1,u}) _ _ ≫
        (SSet.uliftFunctor.{u+1,u}).map (MonoidalClosed.comp X.obj Y.obj Z.obj) := by
    with_unfolding_all rfl
  rw [hc]
  have hv : (MonoidalClosed.comp X.obj Y.obj Z.obj).app (op ⦋0⦌)
      (functionSpaceVertexEquiv X.obj Y.obj f, functionSpaceVertexEquiv Y.obj Z.obj g) =
        functionSpaceVertexEquiv X.obj Z.obj (f ≫ g) := by
    rw [h, h, h]
    exact congrArg (fun t : 𝟙_ SSet.{u} ⟶ (ihom X.obj).obj Z.obj ↦ t.app (op ⦋0⦌) PUnit.unit)
      (curry'_comp f g).symm
  have hμ := uliftTensor_app (op ⦋0⦌) (X := (ihom X.obj).obj Y.obj)
    (Y := (ihom Y.obj).obj Z.obj) (kPoint (X := X) (Y := Y) f) (kPoint (X := Y) (Y := Z) g)
  refine (congrArg (fun p : ((SSet.uliftFunctor.{u+1,u}).obj
      (((ihom X.obj).obj Y.obj) ⊗ ((ihom Y.obj).obj Z.obj))) _⦋0⦌ ↦
        ((SSet.uliftFunctor.{u+1,u}.map (MonoidalClosed.comp X.obj Y.obj Z.obj)).app
          (op ⦋0⦌) p).down) hμ).trans ?_
  exact hv

set_option backward.isDefEq.respectTransparency false in
private theorem kClass_homotopy {X Y : KanCat.{u}} {f g : X.obj ⟶ Y.obj}
    (H : SSet.Homotopy f g) : kClass (X := X) (Y := Y) f = kClass (X := X) (Y := Y) g := by
  let e : ((ihom X.obj).obj Y.obj).Edge (functionSpaceVertexEquiv X.obj Y.obj f)
      (functionSpaceVertexEquiv X.obj Y.obj g) := ⟨SSet.yonedaEquiv (curry H.h), by
        change ((ihom X.obj).obj Y.obj).δ 1 (SSet.yonedaEquiv (curry H.h)) = _
        rw [LeftExtension.curry_edge_face]
        exact congrArg (functionSpaceVertexEquiv X.obj Y.obj) H.h₀, by
        change ((ihom X.obj).obj Y.obj).δ 0 (SSet.yonedaEquiv (curry H.h)) = _
        rw [LeftExtension.curry_edge_face]
        exact congrArg (functionSpaceVertexEquiv X.obj Y.obj) H.h₁⟩
  exact π₀.sound (SSet.Edge.mk (ULift.up.{u+1} e.edge)
    (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq))

/-- A weak homotopy equivalence of the original Kan complexes represents an
invertible morphism in the component category of the actual lifted enrichment. -/
theorem isIso_kanComponent_of_geometricWeakEquivalence {X Y : KanCat.{u}}
    (f : X.obj ⟶ Y.obj) (hf : simplicialGeometricWeakEquivalences f) :
    IsIso (SimplicialComponents.homMk (C := liftedKanSimplicialCategory.{u})
      (x := X) (y := Y) (kPoint (X := X) (Y := Y) f)) := by
  let : X.obj.KanComplex := X.property
  let : Y.obj.KanComplex := Y.property
  obtain ⟨g, ⟨h₀⟩, ⟨h₁⟩⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan f).1
    ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf)
  refine ⟨⟨kClass (X := Y) (Y := X) g, ?_, ?_⟩⟩
  · change kClass (X := X) (Y := Y) f ≫ kClass (X := Y) (Y := X) g = 𝟙 _
    rw [kClass_comp, kClass_homotopy h₀, kClass_id]
  · change kClass (X := Y) (Y := X) g ≫ kClass (X := X) (Y := Y) f = 𝟙 _
    rw [kClass_comp, kClass_homotopy h₁, kClass_id]

set_option backward.isDefEq.respectTransparency false in
/-- The criterion applies directly to a native edge of the Book's spaces. -/
theorem isIso_spaces_homMk_of_geometricWeakEquivalence (s : spaces.{u} _⦋1⦌)
    (f : (s.obj coherentIntervalSource.{u}).obj ⟶ (s.obj coherentIntervalTarget.{u}).obj)
    (hs : coherentIntervalPathIso.{u}.hom ≫
      s.map coherentIntervalSource.{u} coherentIntervalTarget.{u} = curry' f)
    (hf : simplicialGeometricWeakEquivalences f) :
    IsIso (HomotopyCategory.homMk (SSet.Edge.mk' s)) := by
  let D := liftedKanSimplicialCategory.{u}
  let e := simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat.{u}
  let w := e.inv.app (op ⦋1⦌) s
  let U := uliftOrdinalEnrichedFunctor.{u,u+1} 1
  let L := SSet.uliftFunctor.{u+1,u}
  let T := enrichedFunctorTransport (C := SimplicialThickening (ULift.{u} (Fin 2)))
    (D := KanCat.{u}) L
  let q := coherentIntervalSource.{u}
  let r := coherentIntervalTarget.{u}
  let q' := coherentIntervalSource.{u+1}
  let r' := coherentIntervalTarget.{u+1}
  let X : D := s.obj q
  let Y : D := s.obj r
  have hw : U.comp SSet.{u+1} w = T s := by
    have h := nerveSimplexEquiv_transport KanCat.{u} (op ⦋1⦌) w
    change T (e.hom.app (op ⦋1⦌) (e.inv.app (op ⦋1⦌) s)) = _ at h
    rw [Iso.inv_hom_id_app_apply] at h
    exact h.symm
  have hx : w.obj q' = X := congrArg (fun j ↦ j.obj q) hw
  have hy : w.obj r' = Y := congrArg (fun j ↦ j.obj r) hw
  let g : CoherentNerveEdge (C := D) X Y := ⟨SSet.yonedaEquiv.symm w, by
    rw [coherentNerveEdge_source, coherentNerveEdge_target, Equiv.apply_symm_apply]
    exact ⟨hx, hy⟩⟩
  have hg : coherentNerveEdgeEquiv (C := D) X Y g = (show (X ⟶[SSet.{u+1}] Y) _⦋0⦌ from kPoint (X := X) (Y := Y) f) := by
    have transport {A : Type u} [EnrichedCategory SSet.{u+1} A]
        {F G : EnrichedFunctor SSet.{u+1} A D} (e : F = G)
        {a b : A} (ha : F.obj a = G.obj a) (hb : F.obj b = G.obj b) :
        F.map a b ≫ eqToHom (by rw [ha, hb]) = G.map a b := by
      subst G
      exact Category.comp_id _
    have ha := congrArg (fun j ↦ j.obj q) hw
    have hb := congrArg (fun j ↦ j.obj r) hw
    let M : (q' ⟶[SSet.{u+1}] r') ⟶ (X ⟶[SSet.{u+1}] Y) :=
      w.map q' r' ≫ eqToHom (by rw [hx, hy])
    have hmap : U.map q r ≫ M = L.map (s.map q r) :=
      (Category.assoc _ _ _).symm.trans (transport hw ha hb)
    let a := SSet.unitHomEquiv _ coherentIntervalPathIso.{u}.hom
    let a' := SSet.unitHomEquiv _ coherentIntervalPathIso.{u+1}.hom
    have ha : (U.map q r).app (op ⦋0⦌) (ULift.up a) = a' := by
      apply ((coherentIntervalPathIso.{u+1}.app (op ⦋0⦌)).toEquiv.symm).injective
      exact Subsingleton.elim (α := PUnit) _ _
    have hp := congrArg (fun m ↦ m.app (op ⦋0⦌) (ULift.up a)) hmap
    change M.app (op ⦋0⦌) ((U.map q r).app (op ⦋0⦌) (ULift.up a)) =
      ULift.up ((s.map q r).app (op ⦋0⦌) a) at hp
    rw [ha] at hp
    rw [coherentNerveEdgeEquiv_apply]
    simp only [g, Equiv.apply_symm_apply]
    refine hp.trans ?_
    apply congrArg ULift.up
    have htt := congrArg (SSet.unitHomEquiv _) hs
    exact htt
  have hi : IsIso (SimplicialComponents.homMk (coherentNerveEdgeEquiv (C := D) X Y g)) := by
    rw [hg]
    exact isIso_kanComponent_of_geometricWeakEquivalence f hf
  let hD (a b : D) : (a ⟶[SSet.{u+1}] b).KanComplex := by
    let a₀ : KanCat.{u} := a
    let b₀ : KanCat.{u} := b
    change ((SSet.uliftFunctor.{u+1,u}).obj ((ihom a₀.obj).obj b₀.obj)).KanComplex
    let : b₀.obj.KanComplex := b₀.property
    infer_instance
  have hc := @isIso_homMk_of_coherentComponent _ hD _ _ g hi
  let b := SSet.Edge.mk' (SSet.yonedaEquiv g.val)
  have hm : IsIso (HomotopyCategory.homMk (b.map e.hom)) := by
    rw [← mapHomotopyCategory_map_homMk]
    exact Functor.map_isIso (mapHomotopyCategory e.hom) _
  apply isIso_of_edge_simplex_eq (b.map e.hom) (SSet.Edge.mk' s) _ hm
  change e.hom.app (op ⦋1⦌) (SSet.yonedaEquiv (SSet.yonedaEquiv.symm w)) = s
  rw [Equiv.apply_symm_apply, Iso.inv_hom_id_app_apply]

end

end HigherToposTheory
