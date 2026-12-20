module

public import HigherToposTheory.Chapter2.CoherentNerveEdge
public import HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
import all HigherToposTheory.Chapter4.CoherentNerveCounitEquivalence
import HigherToposTheory.Chapter1.SimplicialOrdinaryAction
import HigherToposTheory.Chapter1.CoherentRealizationComponents
import HigherToposTheory.Chapter4.CategoricalIntervals
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev N := simplicialNerveFunctor.{u}
private abbrev R := coherentRealization.{u}
private abbrev e := coherentRealizationComponentsIso.{u}

/-- The actual component category of a locally Kan enriched category is
reached by the ordinary coherent counit on its homotopy category. -/
def nerveComponents (C : SmallSimplicialCategory.{u}) :
    (simplicialNerveFunctor.obj C).HomotopyCategory ⥤ ComponentCategory.{u} C := by
  let e₀ : (simplicialNerveFunctor.obj C).HomotopyCategory ⥤
      ComponentCategory.{u} (coherentRealization.obj (simplicialNerveFunctor.obj C)) :=
    (e.inv.app (N.obj C)).toFunctor
  exact e₀ ⋙ componentFunctor (coherentRealizationAdjunction.counit.app C)

theorem nerveComponents_fullyFaithful (C : SmallSimplicialCategory.{u})
    [∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex] : Nonempty (nerveComponents C).FullyFaithful := by
  let a := Cat.equivOfIso (e.app (N.obj C))
  let h : ComponentCategory.{u} (R.obj (N.obj C)) ⥤ ComponentCategory.{u} C :=
    componentFunctor (coherentRealizationAdjunction.counit.app C)
  have hh : Nonempty h.FullyFaithful := (SimplicialComponents.fullyFaithful_iff _).2
    (by
      intro x y
      obtain ⟨x, rfl⟩ := coherentRealization_vertex_surjective _ x
      obtain ⟨y, rfl⟩ := coherentRealization_vertex_surjective _ y
      exact bijective_mapπ₀_of_localized_isIso simplicialGeometricWeakEquivalences.Q _
        (Localization.inverts simplicialGeometricWeakEquivalences.Q simplicialGeometricWeakEquivalences _
          (coherentNerveCounit_geometricWeakEquivalence_vertex C x y)))
  obtain ⟨ff⟩ := hh
  exact ⟨a.fullyFaithfulInverse.comp ff⟩

private abbrev t := coherentRealizationStdSimplexIso.app ⦋1⦌

private def intervalPoint :
    (coherentIntervalSource.{u} ⟶[SSet.{u}] coherentIntervalTarget.{u}) _⦋0⦌ :=
  SSet.unitHomEquiv _ coherentIntervalPathIso.hom

set_option backward.isDefEq.respectTransparency false in
private theorem intervalObject (i : Fin 2) :
    (t.{u}.inv).obj (SimplicialThickening.mk (ULift.up i)) =
      coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{u}) (stdSimplex.obj₀Equiv.symm i) := by
  have h := coherentRealizationStdSimplexIso_obj_vertex.{u} i
  have h₀ : (t.{u}.hom).obj (coherentRealizationObjectsIso.inv.app (Δ[1] : SSet.{u})
      (stdSimplex.obj₀Equiv.symm i)) = SimplicialThickening.mk (ULift.up i) :=
    congrArg SimplicialThickening.mk h
  have h' := congrArg (fun x ↦ (t.{u}.inv).obj x) h₀
  change (t.{u}.hom ≫ t.{u}.inv).obj _ = _ at h'
  rw [t.{u}.hom_inv_id] at h'
  exact h'.symm

private theorem intervalHom_subsingleton {x y : (Δ[1] : SSet.{u}) _⦋0⦌} :
    Subsingleton (HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) := by
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  constructor
  intro f g
  obtain ⟨a, rfl⟩ := exists_edge_of_homotopyCategory_hom f
  obtain ⟨b, rfl⟩ := exists_edge_of_homotopyCategory_hom g
  congr 1
  apply SSet.Edge.ext
  apply stdSimplex.objEquiv.injective
  ext i
  fin_cases i
  · exact congrArg (fun s : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ (s 0).val) (a.src_eq.trans b.src_eq.symm)
  · exact congrArg (fun s : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ (s 0).val) (a.tgt_eq.trans b.tgt_eq.symm)

private theorem isIso_of_edge_simplex_eq {X : SSet.{u}} {x y x' y' : X _⦋0⦌}
    (f : X.Edge x y) (g : X.Edge x' y') (hfg : f.edge = g.edge) (hf : IsIso (HomotopyCategory.homMk f)) :
    IsIso (HomotopyCategory.homMk g) := by
  have hx : x = x' := f.src_eq.symm.trans ((congrArg (X.δ 1) hfg).trans g.src_eq)
  have hy : y = y' := f.tgt_eq.symm.trans ((congrArg (X.δ 0) hfg).trans g.tgt_eq)
  subst x' y'
  have hh : f = g := SSet.Edge.ext hfg
  exact hh ▸ hf

set_option backward.isDefEq.respectTransparency false in
/-- The edge in a coherent nerve is invertible when its actual enriched Hom
point represents an isomorphism in the component category. -/
theorem isIso_homMk_of_coherentComponent
    {C : SmallSimplicialCategory.{u}} [∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex]
    {x y : C} (g : CoherentNerveEdge x y)
    (h : IsIso (SimplicialComponents.homMk (coherentNerveEdgeEquiv x y g))) :
    IsIso (HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv g.val))) := by
  let Δ := (Δ[1] : SSet.{u})
  let c₀ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
  let c₁ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
  let k := componentFunctor t.{u}.inv ⋙ (e.hom.app Δ).toFunctor
  have k₀ : k.obj (of coherentIntervalSource) = HomotopyCategory.mk c₀ := by
    change (e.hom.app Δ).toFunctor.obj (of (t.{u}.inv.obj coherentIntervalSource)) = _
    rw [intervalObject 0, coherentRealizationComponentsIso_vertex]
  have k₁ : k.obj (of coherentIntervalTarget) = HomotopyCategory.mk c₁ := by
    change (e.hom.app Δ).toFunctor.obj (of (t.{u}.inv.obj coherentIntervalTarget)) = _
    rw [intervalObject 1, coherentRealizationComponentsIso_vertex]
  let b : Δ.Edge c₀ c₁ := ⟨SSet.yonedaEquiv (𝟙 Δ), by
    change Δ.δ 1 (SSet.yonedaEquiv (𝟙 Δ)) = c₀
    apply stdSimplex.obj₀Equiv.injective
    rfl, by
    change Δ.δ 0 (SSet.yonedaEquiv (𝟙 Δ)) = c₁
    apply stdSimplex.obj₀Equiv.injective
    rfl⟩
  have hb : HomotopyCategory.homMk b =
      eqToHom k₀.symm ≫ k.map (SimplicialComponents.homMk intervalPoint) ≫ eqToHom k₁ := by
    change (HomotopyCategory.homMk b : HomotopyCategory.mk c₀ ⟶ HomotopyCategory.mk c₁) = _
    exact @Subsingleton.elim _ intervalHom_subsingleton _ _
  let q := coherentRealizationAdjunction.counit.app C
  have hfun : k ⋙ mapHomotopyCategory g.val ⋙ nerveComponents C =
      componentFunctor (SSet.yonedaEquiv g.val) := by
    have hnat := coherentRealizationComponentsIso_naturality g.val
    have he : (e.hom.app (N.obj C)).toFunctor ⋙ (e.inv.app (N.obj C)).toFunctor = 𝟭 _ :=
      congrArg Cat.Hom.toFunctor (e.hom_inv_id_app (N.obj C))
    have hc : SSet.yonedaEquiv g.val = t.{u}.inv ≫ R.map g.val ≫ q := by
      have hcg := coherentRealizationAdjunction_generator (coherentRealizationAdjunction.counit.app C) g.val
      have hg := (coherentRealizationAdjunction.homEquiv (N.obj C) C).apply_symm_apply (𝟙 _)
      rw [Adjunction.homEquiv_symm_id] at hg
      change ((coherentRealizationAdjunction.homEquiv (N.obj C) C) q).app (op ⦋1⦌)
        (SSet.yonedaEquiv g.val) = t.{u}.inv ≫ R.map g.val ≫ q at hcg
      change (coherentRealizationAdjunction.homEquiv (N.obj C) C) q = _ at hg
      rw [hg] at hcg
      exact hcg
    unfold k nerveComponents
    simp only [CategoryTheory.Functor.assoc]
    rw [← CategoryTheory.Functor.assoc (e.hom.app Δ).toFunctor,
      ← hnat, CategoryTheory.Functor.assoc, ← CategoryTheory.Functor.assoc (e.hom.app (N.obj C)).toFunctor,
      he, CategoryTheory.Functor.id_comp, hc]
    exact ((componentFunctor_comp _ _).trans (congrArg (componentFunctor t.{u}.inv ⋙ ·)
      (componentFunctor_comp _ _))).symm
  have hiso_of_label {D E : SmallSimplicialCategory.{u}} {a b : D} {p : 𝟙_ SSet.{u} ⟶ (a ⟶[SSet.{u}] b)}
      (F : D ⟶ E) {A B : E} (ha : F.obj a = A) (hb : F.obj b = B)
      (hp : IsIso (SimplicialComponents.homMk (SSet.unitHomEquiv _
        (p ≫ RightMappingComparison.homMap F ha hb)))) :
      IsIso ((componentFunctor F).map (SimplicialComponents.homMk (SSet.unitHomEquiv _ p))) := by
    subst A B
    exact hp
  have hPoint : IsIso ((componentFunctor (SSet.yonedaEquiv g.val)).map
      (SimplicialComponents.homMk intervalPoint)) := by
    rw [coherentNerveEdgeEquiv_apply] at h
    exact hiso_of_label (SSet.yonedaEquiv g.val)
      ((coherentNerveEdge_source g.val).symm.trans g.property.1)
      ((coherentNerveEdge_target g.val).symm.trans g.property.2) h
  have hMid : IsIso ((mapHomotopyCategory g.val ⋙ nerveComponents C).map
      (k.map (SimplicialComponents.homMk intervalPoint))) := by
    change IsIso ((k ⋙ mapHomotopyCategory g.val ⋙ nerveComponents C).map
      (SimplicialComponents.homMk intervalPoint))
    rw [hfun]
    exact hPoint
  have hh : IsIso ((mapHomotopyCategory g.val ⋙ nerveComponents C).map (HomotopyCategory.homMk b)) := by
    rw [hb, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    let := hMid
    infer_instance
  obtain ⟨ff⟩ := nerveComponents_fullyFaithful C
  let : (nerveComponents C).ReflectsIsomorphisms := ff.reflectsIsomorphisms
  have hm : IsIso ((nerveComponents C).map ((mapHomotopyCategory g.val).map (HomotopyCategory.homMk b))) := hh
  have hs := isIso_of_reflects_iso ((mapHomotopyCategory g.val).map (HomotopyCategory.homMk b)) (nerveComponents C)
  rw [mapHomotopyCategory_map_homMk] at hs
  apply isIso_of_edge_simplex_eq _ _ _ hs
  · change (ConcreteCategory.hom (g.val.app (op ⦋1⦌))) (SSet.yonedaEquiv (𝟙 Δ)) = SSet.yonedaEquiv g.val
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]

end

end HigherToposTheory
