module

public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
public import HigherToposTheory.Chapter5.FilteredSpaceColimits
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.Order.Shrink

import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter4.InfinityColimitComparison
import HigherToposTheory.Chapter5.FilteredGeometricWeakEquivalences
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# Projective Kan colimit cones over a filtered poset

The ordinary colimit of a projectively cofibrant-fibrant diagram represents its
derived Kan–Quillen colimit. Its strict cocone induces a colimit cone in the Book's
spaces through the original indexing nerve and the original simplicial-set legs.
We compare it in the undercategory to the cone obtained from universal evaluation.

This is the colimit comparison used in the proof of
[HTT Proposition 5.3.3.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412)
and in the poset calculation underlying
[HTT Lemma 5.4.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=456).
The indices and Kan values lie in universe `u`, while the indexing nerve is
lifted to universe `u + 1` for the functor quasicategory of space-valued diagrams.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open CategoryTheory MonoidalCategory MonoidalClosed
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable (A : Type u) [PartialOrder A]

/-- The full subcategory of the actual projective diagram model on its
cofibrant-fibrant objects. -/
abbrev ProjectiveKanDiagram :=
  letI := projectiveKanQuillenModelCategory A
  ObjectProperty.FullSubcategory (fun F : A ⥤ SSet.{u} ↦ IsCofibrant F ∧ IsFibrant F)

namespace ProjectiveKanDiagram

variable {A}

/-- Evaluation of a projectively fibrant diagram is Kan, using the literal
componentwise projective fibration class. -/
theorem kanComplex_obj (F : ProjectiveKanDiagram A) (a : A) : (F.obj.obj a).KanComplex := by
  let := projectiveKanQuillenModelCategory A
  let T := (Functor.const A).obj (⊤_ SSet.{u})
  let t : F.obj ⟶ T := (Functor.isTerminalConst A terminalIsTerminal).from F.obj
  have ht : Fibration t :=
    (isFibrant_iff_of_isTerminal t (Functor.isTerminalConst A terminalIsTerminal)).1 F.property.2
  have h := (fibration_iff t).1 ht
  rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp] at h
  exact (SSet.modelCategoryQuillen.fibration_iff _).2 (h a)

variable [CategoryTheory.IsFiltered A]

/-- The unmodified ordinary colimit is Kan. -/
theorem kanComplex_colimit (F : ProjectiveKanDiagram A) : (colimit F.obj).KanComplex :=
  kanComplex_colimit_of_filtered _ F.kanComplex_obj

end ProjectiveKanDiagram

/-- The nerve of a poset small in the value universe can be mounted on that
universe by shrinking its objects. Both maps act on the entire indexing
chain through the actual order isomorphism. -/
def liftedShrinkPosetNerveIso (B : Type (u + 1)) [PartialOrder B] [Small.{u} B] :
    SSet.uliftFunctor.{u + 1, u}.obj (nerve (Shrink.{u} B)) ≅ nerve B := by
  let e := (orderIsoShrink.{u} B).symm.equivalence
  refine NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ x.down ⋙ e.functor
      invFun := fun x ↦ ULift.up (x ⋙ e.inverse)
      left_inv := ?_
      right_inv := ?_ }) (fun _ ↦ rfl)
  · intro x
    apply ULift.ext
    exact nerve.ext_of_isThin (funext fun j ↦ (orderIsoShrink.{u} B).apply_symm_apply (x.down.obj j))
  · intro x
    exact nerve.ext_of_isThin (funext fun j ↦ (orderIsoShrink.{u} B).symm_apply_apply (x.obj j))

/-- The map into the original large indexing nerve is postcomposition by the
inverse of the shrinking order isomorphism. -/
theorem liftedShrinkPosetNerveIso_hom_app (B : Type (u + 1)) [PartialOrder B] [Small.{u} B]
    (d : SimplexCategoryᵒᵖ) (x : (SSet.uliftFunctor.{u + 1, u}.obj (nerve (Shrink.{u} B))).obj d) :
    (liftedShrinkPosetNerveIso B).hom.app d x =
      x.down ⋙ (orderIsoShrink.{u} B).symm.equivalence.functor := by
  unfold liftedShrinkPosetNerveIso
  rfl

section Derived

variable [CategoryTheory.IsFiltered A]

/-- Ordinary filtered colimit followed by Kan localization inverts the weak
equivalences of the exact projective model structure. -/
theorem projectiveKanColimit_inverts :
    letI := projectiveKanQuillenModelCategory A
    (weakEquivalences (A ⥤ SSet.{u})).IsInvertedBy
      (colim ⋙ toKanHomotopyCategory.{u}) := by
  let := projectiveKanQuillenModelCategory A
  intro F G f hf
  rw [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at hf
  exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_colimMap_of_filtered f hf)

/-- A left derived functor of the actual colimit, obtained by descending
ordinary filtered colimit through the projective localization. -/
def projectiveKanDerivedColimit :
    letI := projectiveKanQuillenModelCategory A
    (weakEquivalences (A ⥤ SSet.{u})).Localization ⥤ KanHomotopyCategory.{u} :=
  letI := projectiveKanQuillenModelCategory A
  Localization.lift (colim ⋙ toKanHomotopyCategory.{u}) (projectiveKanColimit_inverts A)
    (weakEquivalences (A ⥤ SSet.{u})).Q

/-- The derived comparison is a natural isomorphism with ordinary colimit
followed by Kan localization. In particular it applies on the given
projectively cofibrant-fibrant diagrams with no change to their colimit legs. -/
def projectiveKanDerivedColimitComparison :
    letI := projectiveKanQuillenModelCategory A
    (weakEquivalences (A ⥤ SSet.{u})).Q ⋙ projectiveKanDerivedColimit A ≅
      colim ⋙ toKanHomotopyCategory.{u} :=
  letI := projectiveKanQuillenModelCategory A
  Localization.fac (colim ⋙ toKanHomotopyCategory.{u}) (projectiveKanColimit_inverts A)
    (weakEquivalences (A ⥤ SSet.{u})).Q

theorem isLeftDerivedFunctor_projectiveKanDerivedColimit :
    letI := projectiveKanQuillenModelCategory A
    (projectiveKanDerivedColimit A).IsLeftDerivedFunctor
      (projectiveKanDerivedColimitComparison A).hom (weakEquivalences (A ⥤ SSet.{u})) := by
  let := projectiveKanQuillenModelCategory A
  exact Functor.isLeftDerivedFunctor_of_inverts _ _ _

end Derived

section CoconeMaps

variable {C D : Type u} [SmallCategory C] [SmallCategory D] {F : C ⥤ SSet.{u}}

/-- The edge of the lifted right cone from the vertex of `a` to the cone point. -/
def strictKanCoconeLeg (a : C) :
    (simplicialRightCone (SSet.uliftFunctor.{u + 1, u}.obj (nerve C))) _⦋1⦌ :=
  (liftedOrdinaryRightConeIso C).hom.app (op ⦋1⦌)
    (ULift.up (ComposableArrows.mk₁ (Join.edge a (ULift.up (0 : Fin 1)))))

/-- The coherent cone carries the actual original cocone leg on this edge. -/
theorem strictKanCoconeNerve_leg (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex)
    (hc : c.pt.KanComplex) (a : C) :
    HEq (((strictKanCoconeNerve c hF hc).app (op ⦋1⦌) (strictKanCoconeLeg a)).map
      (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 1)))
    (CartesianMonoidalCategory.toUnit
      ((SimplicialThickening.mk (ULift.up (0 : Fin 2)) : SimplicialThickening (ULift.{u} (Fin 2)))
        ⟶[SSet.{u}] SimplicialThickening.mk (ULift.up 1)) ≫ eHomEquiv SSet.{u}
      (ObjectProperty.homMk (P := SSet.KanComplex)
        (X := ⟨F.obj a, hF a⟩) (Y := ⟨c.pt, hc⟩) (c.ι.app a))) := by
  let f : Join.left a ⟶ OrdinaryRightCone.apex C := Join.edge a (ULift.up 0)
  have h := congrArg (fun k ↦ k.app (op ⦋1⦌)
    (ULift.up (ComposableArrows.mk₁ f))) (Iso.hom_inv_id (liftedOrdinaryRightConeIso C))
  change (liftedOrdinaryRightConeIso C).inv.app (op ⦋1⦌)
    (strictKanCoconeLeg a) = ULift.up (ComposableArrows.mk₁ f) at h
  unfold strictKanCoconeNerve
  change HEq (((strictKanDiagramNerve _ _).app (op ⦋1⦌)
    ((liftedOrdinaryRightConeIso C).inv.app (op ⦋1⦌) (strictKanCoconeLeg a))).map _ _) _
  rw [h]
  exact heq_of_eq (strictKanDiagramNerve_edge (coconeExtendToRightCone c)
    (coconeExtendToRightCone_kanComplex c hF hc) f)

set_option backward.isDefEq.respectTransparency false in
private theorem liftedOrdinaryRightConeIso_apex (C : Type u) [SmallCategory C] :
    (SSet.const (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex C))) :
      Δ[0] ⟶ SSet.uliftFunctor.{u + 1, u}.obj (nerve (OrdinaryRightCone C))) ≫
        (liftedOrdinaryRightConeIso C).hom =
      simplicialRightConePoint.app (SSet.uliftFunctor.{u + 1, u}.obj (nerve C)) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let e := uliftStdIso.{u, u + 1} ⦋0⦌
  change (e.inv ≫ L.map (SSet.const (nerveEquiv.symm (OrdinaryRightCone.apex C)))) ≫
      (L.map (OrdinaryRightCone.nerveIso C).hom ≫ (uliftJoinStdIso (nerve C) ⦋0⦌).hom) = _
  rw [Category.assoc, ← Category.assoc (L.map _) (L.map _), ← Functor.map_comp,
    OrdinaryRightCone.nerveIso_hom_apex]
  change e.inv ≫ L.map (LeanFormalizations.Quasicategories.simplicialJoinInr (nerve C) Δ[0]) ≫ _ = _
  simp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← Category.assoc (L.map _), uliftJoinIso_inr,
    LeanFormalizations.Quasicategories.simplicialJoinInr_naturality, Iso.inv_hom_id_assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The apex of the coherent cone is the original Kan cocone point. -/
theorem strictKanCoconeNerve_apex (c : Cocone F) (hF : ∀ a, (F.obj a).KanComplex)
    (hc : c.pt.KanComplex) :
    colimitConeApex (strictKanCoconeNerve c hF hc) = spaces.ofKan ⟨c.pt, hc⟩ := by
  change SSet.yonedaEquiv (simplicialRightConePoint.app _ ≫
    (liftedOrdinaryRightConeIso C).inv ≫ strictKanDiagramNerve _ _) = _
  rw [← liftedOrdinaryRightConeIso_apex, Category.assoc, Iso.hom_inv_id_assoc,
    SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  exact strictKanDiagramNerve_vertex _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem liftedOrdinaryRightConeIso_naturality (Q : D ⥤ C) :
    SSet.uliftFunctor.{u + 1, u}.map (nerveMap (Join.mapPair Q (𝟭 (ULift.{u} (Fin 1))))) ≫
      (liftedOrdinaryRightConeIso C).hom =
    (liftedOrdinaryRightConeIso D).hom ≫
      simplicialRightConeFunctor.map (SSet.uliftFunctor.{u + 1, u}.map (nerveMap Q)) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  have h := nerveJoinIso_naturality Q (𝟭 (ULift.{u} (Fin 1)))
  rw [show nerveMap (𝟭 (ULift.{u} (Fin 1))) = 𝟙 _ from rfl] at h
  simp only [liftedOrdinaryRightConeIso, OrdinaryRightCone.nerveIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.prod_hom, Iso.refl_hom, Functor.map_comp, Category.assoc]
  rw [← Category.assoc (L.map _), ← Functor.map_comp, h, Functor.map_comp, Category.assoc]
  congr 1
  let J := LeanFormalizations.Quasicategories.simplicialJoinBifunctor
  let n := (stdSimplex.isoNerve.{u} 0).inv
  have h₁ : J.map (nerveMap Q ×ₘ 𝟙 _) ≫ J.map (𝟙 _ ×ₘ n) =
      J.map (𝟙 _ ×ₘ n) ≫ J.map (nerveMap Q ×ₘ 𝟙 _) := by
    simp only [← Functor.map_comp, prod_comp, Category.comp_id, Category.id_comp]
  change L.map (J.map (nerveMap Q ×ₘ 𝟙 _)) ≫ L.map (J.map (𝟙 _ ×ₘ n)) ≫ _ =
    L.map (J.map (𝟙 _ ×ₘ n)) ≫ _ ≫ _
  rw [← Functor.map_comp_assoc, h₁, Functor.map_comp, Category.assoc]
  congr 1
  simp only [uliftJoinStdIso, Iso.trans_hom, Functor.mapIso_hom, Iso.prod_hom, Iso.refl_hom]
  rw [← Category.assoc (L.map _), uliftJoinIso_naturality, Category.assoc, ← Functor.map_comp,
    Category.assoc]
  change _ = (uliftJoinIso (nerve D) (Δ[0] : SSet.{u})).hom ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (𝟙 _ ×ₘ (uliftStdIso ⦋0⦌).hom) ≫
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (L.map (nerveMap Q) ×ₘ 𝟙 _)
  rw [← Functor.map_comp]
  rw [show SSet.uliftFunctor.{u + 1, u}.map (𝟙 (Δ[0] : SSet.{u})) = 𝟙 _ from rfl]
  simp only [prod_comp, Category.id_comp, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem extend_whisker (Q : D ⥤ C) (c : Cocone F) :
    Join.mapPair Q (𝟭 (ULift.{u} (Fin 1))) ⋙ coconeExtendToRightCone c =
      coconeExtendToRightCone (c.whisker Q) := by
  refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) fun x y f ↦ ?_
  cases x <;> cases y
  case right.left => cases f
  all_goals simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

set_option backward.isDefEq.respectTransparency false in
/-- Reindexing the coherent cocone along the lifted nerve of the original
functor gives the coherent cocone of the whiskered ordinary cocone. -/
@[reassoc]
theorem strictKanCoconeNerve_reindex (Q : D ⥤ C) (c : Cocone F)
    (hF : ∀ a, (F.obj a).KanComplex) (hc : c.pt.KanComplex) :
    simplicialRightConeFunctor.map (SSet.uliftFunctor.{u + 1, u}.map (nerveMap Q)) ≫
      strictKanCoconeNerve c hF hc =
    strictKanCoconeNerve (c.whisker Q) (fun d ↦ hF (Q.obj d)) hc := by
  have h := liftedOrdinaryRightConeIso_naturality Q
  have h' := (Iso.eq_inv_comp (liftedOrdinaryRightConeIso D)).2 h.symm
  unfold strictKanCoconeNerve
  rw [h']
  simp only [Category.assoc, Iso.hom_inv_id_assoc, strictKanDiagramNerve_restrict]
  have eq {P R : OrdinaryRightCone D ⥤ SSet.{u}} (e : P = R)
      (hP : ∀ d, (P.obj d).KanComplex) (hR : ∀ d, (R.obj d).KanComplex) :
      strictKanDiagramNerve P hP = strictKanDiagramNerve R hR := by
    subst R
    rfl
  rw [eq (extend_whisker Q c)]

/-- The criterion for two weakly equivalent strict Kan cocones uses their
original colimit-to-apex maps. This transports the colimit test through a
pointwise weak equivalence of the strict diagrams and their cone points. -/
theorem isColimitDiagram_strictKanCoconeNerve_iff_of_weakEquivalence
    [CategoryTheory.IsFiltered C] {G : C ⥤ SSet.{u}} (c : Cocone F) (d : Cocone G)
    (hF : ∀ a, (F.obj a).KanComplex) (hG : ∀ a, (G.obj a).KanComplex)
    (hc : c.pt.KanComplex) (hd : d.pt.KanComplex) (τ : F ⟶ G) (g : c.pt ⟶ d.pt)
    (w : ∀ a, c.ι.app a ≫ g = τ.app a ≫ d.ι.app a)
    (hτ : ∀ a, simplicialGeometricWeakEquivalences (τ.app a))
    (hg : simplicialGeometricWeakEquivalences g) :
    IsColimitDiagram (strictKanCoconeNerve c hF hc) ↔
      IsColimitDiagram (strictKanCoconeNerve d hG hd) := by
  have hw : colimit.desc F c ≫ g = colimMap τ ≫ colimit.desc G d := by
    apply colimit.hom_ext
    intro a
    rw [colimit.ι_desc_assoc, ι_colimMap_assoc, colimit.ι_desc]
    exact w a
  let W := simplicialGeometricWeakEquivalences.{u}
  have : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  rw [isColimitDiagram_strictKanCoconeNerve_iff_geometric,
    isColimitDiagram_strictKanCoconeNerve_iff_geometric]
  exact ((W.postcomp_iff _ _ hg).symm.trans (show W (colimit.desc F c ≫ g) ↔ W (colimMap τ ≫ colimit.desc G d) by rw [hw])).trans
    (W.precomp_iff _ _ (simplicialGeometricWeakEquivalences_colimMap_of_filtered τ hτ))

end CoconeMaps

section Coherent

variable {A}

/-- The actual coherent cone obtained from an ordinary colimit of a diagram in
the projective cofibrant-fibrant region. -/
def projectiveKanColimitCone [CategoryTheory.IsFiltered A] (F : ProjectiveKanDiagram A) :
    simplicialRightCone (SSet.uliftFunctor.{u + 1, u}.obj (nerve A)) ⟶ spaces.{u} :=
  strictKanCoconeNerve (colimit.cocone F.obj) F.kanComplex_obj F.kanComplex_colimit

@[reassoc]
theorem projectiveKanColimitCone_base [CategoryTheory.IsFiltered A] (F : ProjectiveKanDiagram A) :
    simplicialRightConeDiagram.app _ ≫ projectiveKanColimitCone F =
      strictKanDiagramNerve F.obj F.kanComplex_obj :=
  strictKanCoconeNerve_base _ _ _

/-- Pulling the projective colimit cone back along the original indexing
functor keeps the same apex and uses the corresponding original legs. -/
theorem projectiveKanColimitCone_reindex [CategoryTheory.IsFiltered A] {D : Type u}
    [SmallCategory D] (Q : D ⥤ A) (F : ProjectiveKanDiagram A) :
    simplicialRightConeFunctor.map (SSet.uliftFunctor.{u + 1, u}.map (nerveMap Q)) ≫
      projectiveKanColimitCone F =
    strictKanCoconeNerve ((colimit.cocone F.obj).whisker Q) (fun d ↦ F.kanComplex_obj (Q.obj d))
      F.kanComplex_colimit :=
  strictKanCoconeNerve_reindex _ _ _ _

/-- The geometric criterion proves colimitingness of the original coherent
cone, including its given base and its strict colimit legs. -/
theorem isColimitDiagram_projectiveKanColimitCone [CategoryTheory.IsFiltered A] (F : ProjectiveKanDiagram A) :
    IsColimitDiagram (projectiveKanColimitCone F) :=
  isColimitDiagram_of_geometric_pointedBaseInclusion _
    (simplicialGeometricWeakEquivalences_strictKanCoconePointedBase_colimit _ _)

variable (A)

/-- The lifted ordinary indexing nerve is degreewise small in the Kan-value
universe. -/
instance small_liftedOrdinaryNerve :
    FunctorToTypes.Small.{u} (SSet.uliftFunctor.{u + 1, u}.obj (nerve A)) := fun d ↦ by
  change Small.{u} (ULift.{u + 1} ((nerve A).obj d))
  infer_instance

variable {A}

/-- Evaluate the Book's chosen universal cone at the actual coherent diagram
of the projective object. Its apex is the value of `spaceColimitFunctor`. -/
def projectiveKanUniversalColimitCone (F : ProjectiveKanDiagram A) :
    simplicialRightCone (SSet.uliftFunctor.{u + 1, u}.obj (nerve A)) ⟶ spaces.{u} :=
  spaceColimitCone (SSet.uliftFunctor.{u + 1, u}.obj (nerve A)) ≫ evalAtVertex
    (SSet.functionSpaceVertexEquiv _ _ (strictKanDiagramNerve F.obj F.kanComplex_obj)) spaces.{u}

theorem projectiveKanUniversalColimitCone_base (F : ProjectiveKanDiagram A) :
    simplicialRightConeDiagram.app _ ≫ projectiveKanUniversalColimitCone F =
      strictKanDiagramNerve F.obj F.kanComplex_obj :=
  (spaceColimitFunctor_vertex (strictKanDiagramNerve F.obj F.kanComplex_obj)).1

theorem isColimitDiagram_projectiveKanUniversalColimitCone (F : ProjectiveKanDiagram A) :
    IsColimitDiagram (projectiveKanUniversalColimitCone F) :=
  (spaceColimitFunctor_vertex (strictKanDiagramNerve F.obj F.kanComplex_obj)).2.1

theorem projectiveKanUniversalColimitCone_apex (F : ProjectiveKanDiagram A) :
    colimitConeApex (projectiveKanUniversalColimitCone F) =
      (spaceColimitFunctor (SSet.uliftFunctor.{u + 1, u}.obj (nerve A))).app (op ⦋0⦌)
        (SSet.functionSpaceVertexEquiv _ _ (strictKanDiagramNerve F.obj F.kanComplex_obj)) :=
  (spaceColimitFunctor_vertex (strictKanDiagramNerve F.obj F.kanComplex_obj)).2.2.symm

/-- The original derived cone and the evaluated universal cone agree up to an
isomorphism in the homotopy category of the undercategory of the original
diagram. This compares cones over the fixed base. -/
def projectiveKanColimitConeComparison [CategoryTheory.IsFiltered A] (F : ProjectiveKanDiagram A) :
    let b := strictKanDiagramNerve F.obj F.kanComplex_obj
    let e := simplicialUndercategoryVertexEquiv b
    SSet.HomotopyCategory.mk (e.symm ⟨projectiveKanColimitCone F, projectiveKanColimitCone_base F⟩) ≅
      SSet.HomotopyCategory.mk (e.symm ⟨projectiveKanUniversalColimitCone F,
        projectiveKanUniversalColimitCone_base F⟩) := by
  dsimp only
  let b := strictKanDiagramNerve F.obj F.kanComplex_obj
  let e := simplicialUndercategoryVertexEquiv b
  let x := e.symm ⟨projectiveKanColimitCone F, projectiveKanColimitCone_base F⟩
  let y := e.symm ⟨projectiveKanUniversalColimitCone F, projectiveKanUniversalColimitCone_base F⟩
  have hx : IsInfinityColimit b x := (isInfinityColimit_iff_isColimitDiagram b x).2
    (by simpa [x, e] using isColimitDiagram_projectiveKanColimitCone F)
  have hy : IsInfinityColimit b y := (isInfinityColimit_iff_isColimitDiagram b y).2
    (by simpa [y, e] using isColimitDiagram_projectiveKanUniversalColimitCone F)
  exact ((isInfinityColimit_iff_isHInitial b x).1 hx).isInitial_homotopyCategory.some.uniqueUpToIso
    ((isInfinityColimit_iff_isHInitial b y).1 hy).isInitial_homotopyCategory.some

section Family

variable (A) [CategoryTheory.IsFiltered A]

private def colimitConeDiagrams : ProjectiveKanDiagram A ⥤ (OrdinaryRightCone A ⥤ SSet.{u}) where
  obj F := coconeExtendToRightCone (colimit.cocone F.obj)
  map {F G} f :=
    { app := fun x ↦ match x with
        | .left a => f.hom.app a
        | .right _ => colimMap f.hom
      naturality := by
        intro x y g
        cases x with
        | left a =>
          cases y with
          | left b => exact f.hom.naturality g.down
          | right b =>
            have hg : g = Join.edge a b := Subsingleton.elim _ _
            subst g
            exact ι_colimMap f.hom a
        | right a =>
          cases y with
          | left b => cases g
          | right b =>
            change 𝟙 (colimit F.obj) ≫ colimMap f.hom = colimMap f.hom ≫ 𝟙 (colimit G.obj)
            simp }
  map_id F := by
    apply NatTrans.ext
    funext x
    cases x with
    | left a => rfl
    | right a => exact colim.map_id F.obj
  map_comp f g := by
    apply NatTrans.ext
    funext x
    cases x with
    | left a => rfl
    | right a => exact colim.map_comp f.hom g.hom

private def kanConeEvaluation : ProjectiveKanDiagram A × OrdinaryRightCone A ⥤ KanCat.{u} :=
  ObjectProperty.lift _ (Functor.uncurry.obj (colimitConeDiagrams A)) fun p ↦
    coconeExtendToRightCone_kanComplex _ p.1.kanComplex_obj p.1.kanComplex_colimit p.2

private def nerveEvaluation :
    nerve (ProjectiveKanDiagram A) ⊗ SSet.uliftFunctor.{u + 1, u}.obj (nerve (OrdinaryRightCone A)) ⟶
      nerve KanCat.{u} where
  app _ := ↾fun ⟨t, i⟩ ↦ t.prod' i.down ⋙ kanConeEvaluation A
  naturality _ _ _ := rfl

private def colimitConeEvaluation :
    nerve (ProjectiveKanDiagram A) ⊗ simplicialRightCone
      (SSet.uliftFunctor.{u + 1, u}.obj (nerve A)) ⟶ spaces.{u} :=
  nerve (ProjectiveKanDiagram A) ◁ (liftedOrdinaryRightConeIso A).inv ≫
    nerveEvaluation A ≫ ordinaryToSimplicialNerve KanCat.{u}

/-- The family of strict colimit cones on the ordinary nerve of the projective
cofibrant-fibrant diagrams. Its evaluation uses each original natural
transformation and its induced colimit map. -/
def projectiveKanColimitConeFamily :
    simplicialRightCone (SSet.uliftFunctor.{u + 1, u}.obj (nerve A)) ⟶
      functorSimplicialSet (nerve (ProjectiveKanDiagram A)) spaces.{u} :=
  curry (colimitConeEvaluation A)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the family gives the original strict cocone. -/
theorem projectiveKanColimitConeFamily_vertex (F : ProjectiveKanDiagram A) :
    projectiveKanColimitConeFamily A ≫ evalAtVertex (nerveEquiv.symm F) spaces.{u} =
      projectiveKanColimitCone F := by
  rw [comp_evalAtVertex, projectiveKanColimitConeFamily, uncurry_curry]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  let i : ComposableArrows (OrdinaryRightCone A) d.unop.len :=
    ((liftedOrdinaryRightConeIso A).inv.app d x).down
  change (ordinaryToSimplicialNerve KanCat.{u}).app d
      (((Functor.const _).obj F).prod' i ⋙ kanConeEvaluation A) =
    (ordinaryToSimplicialNerve KanCat.{u}).app d
      (i ⋙ strictKanDiagram (coconeExtendToRightCone (colimit.cocone F.obj)) _)
  apply congrArg (fun t : ComposableArrows KanCat.{u} d.unop.len ↦
    (ordinaryToSimplicialNerve KanCat.{u}).app d t)
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun j k f ↦ ?_
  apply ObjectProperty.hom_ext
  change ((colimitConeDiagrams A).map (𝟙 F)).app (i.obj j) ≫
    ((colimitConeDiagrams A).obj F).map (i.map f) = _
  have hid := NatTrans.congr_app ((colimitConeDiagrams A).map_id F) (i.obj j)
  rw [hid]
  simp only [NatTrans.id_app, Category.id_comp, eqToHom_refl, Category.comp_id]
  rfl

/-- The map into the actual space-valued functor quasicategory determined by
evaluation on the original indexing nerve. -/
def projectiveKanDiagramFamily :
    nerve (ProjectiveKanDiagram A) ⟶
      functorSimplicialSet (SSet.uliftFunctor.{u + 1, u}.obj (nerve A)) spaces.{u} :=
  transposeFamily (simplicialRightConeDiagram.app _ ≫ projectiveKanColimitConeFamily A)

/-- The apex map of the strict family. -/
def projectiveKanColimitFamily :
    nerve (ProjectiveKanDiagram A) ⟶ spaces.{u} :=
  (SSet.functionSpaceVertexEquiv _ _).symm (colimitConeApex (projectiveKanColimitConeFamily A))

set_option backward.isDefEq.respectTransparency false in
/-- The diagram map at an object of the projective source gives the same
coherent diagram, with the original indexing nerve. -/
theorem projectiveKanDiagramFamily_vertex (F : ProjectiveKanDiagram A) :
    (projectiveKanDiagramFamily A).app (op ⦋0⦌) (nerveEquiv.symm F) =
      SSet.functionSpaceVertexEquiv _ _ (strictKanDiagramNerve F.obj F.kanComplex_obj) := by
  let q := simplicialRightConeDiagram.app (SSet.uliftFunctor.{u + 1, u}.obj (nerve A)) ≫
    projectiveKanColimitConeFamily A
  have ht := transposeFamily_apply (transposeFamily q) (nerveEquiv.symm F)
  rw [transposeFamily_twice] at ht
  have he : q ≫ evalAtVertex (nerveEquiv.symm F) spaces.{u} =
      strictKanDiagramNerve F.obj F.kanComplex_obj := by
    dsimp only [q]
    rw [Category.assoc, projectiveKanColimitConeFamily_vertex, projectiveKanColimitCone_base]
  exact (SSet.functionSpaceVertexEquiv _ _).symm.injective
    (ht.symm.trans (he.trans (Equiv.symm_apply_apply _ _).symm))

/-- The actual ordinary filtered colimit functor on the projective source,
with Kan apex objects and the original `colimMap` on arrows. -/
def projectiveKanColimitToKan : ProjectiveKanDiagram A ⥤ KanCat.{u} :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ colim) ProjectiveKanDiagram.kanComplex_colimit

set_option backward.isDefEq.respectTransparency false in
/-- The apex map is the nerve of ordinary colimit on the given source.
In particular a natural transformation induces its actual colimit map. -/
theorem projectiveKanColimitFamily_eq :
    projectiveKanColimitFamily A =
      nerveMap (projectiveKanColimitToKan A) ≫ ordinaryToSimplicialNerve KanCat.{u} := by
  let K := SSet.uliftFunctor.{u + 1, u}.obj (nerve A)
  let p := SSet.yonedaEquiv (simplicialRightConePoint.app K)
  have hp : (SSet.const p : nerve (ProjectiveKanDiagram A) ⟶ simplicialRightCone K) ≫
      (liftedOrdinaryRightConeIso A).inv =
        SSet.const (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex A))) := by
    have hpoint : simplicialRightConePoint.app K ≫ (liftedOrdinaryRightConeIso A).inv =
        SSet.const (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex A))) := by
      rw [← liftedOrdinaryRightConeIso_apex, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [SSet.const_comp]
    apply congrArg SSet.const
    exact (SSet.yonedaEquiv_comp (simplicialRightConePoint.app K) _).symm.trans
      ((congrArg SSet.yonedaEquiv hpoint).trans (SSet.yonedaEquiv_const _))
  have hv : (SSet.functionSpaceVertexEquiv _ _).symm
      (colimitConeApex (projectiveKanColimitConeFamily A)) =
        transposeFamily (projectiveKanColimitConeFamily A) ≫ evalAtVertex p spaces.{u} := by
    rw [transposeFamily_apply, ← SSet.yonedaEquiv_comp]
    rfl
  rw [projectiveKanColimitFamily, hv, comp_evalAtVertex, transposeFamily, uncurry_curry,
    projectiveKanColimitConeFamily, uncurry_curry]
  unfold colimitConeEvaluation
  have h : CartesianMonoidalCategory.lift (SSet.const p) (𝟙 (nerve (ProjectiveKanDiagram A))) ≫
      (β_ (simplicialRightCone K) (nerve (ProjectiveKanDiagram A))).hom ≫
      nerve (ProjectiveKanDiagram A) ◁ (liftedOrdinaryRightConeIso A).inv =
      CartesianMonoidalCategory.lift (𝟙 (nerve (ProjectiveKanDiagram A)))
        (SSet.const (ULift.up (nerveEquiv.symm (OrdinaryRightCone.apex A)))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa using hp
  have hh := congrArg (fun f ↦ f ≫ nerveEvaluation A ≫ ordinaryToSimplicialNerve KanCat.{u}) h
  simp only [Category.assoc] at hh ⊢
  rw [hh]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  change (ordinaryToSimplicialNerve KanCat.{u}).app d
      (x.prod' ((Functor.const _).obj (OrdinaryRightCone.apex A)) ⋙ kanConeEvaluation A) =
    (ordinaryToSimplicialNerve KanCat.{u}).app d (x ⋙ projectiveKanColimitToKan A)
  apply congrArg (fun t : ComposableArrows KanCat.{u} d.unop.len ↦
    (ordinaryToSimplicialNerve KanCat.{u}).app d t)
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun j k f ↦ ?_
  apply ObjectProperty.hom_ext
  change colimMap ((x.map f).hom) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- All the original strict cones form a colimiting cone in the functor
quasicategory of families. -/
theorem isColimitDiagram_projectiveKanColimitConeFamily :
    IsColimitDiagram (projectiveKanColimitConeFamily A) := by
  apply (isColimitDiagram_functorSpaces_iff _).2
  intro v
  obtain ⟨F, rfl⟩ := nerveEquiv.symm.surjective v
  rw [projectiveKanColimitConeFamily_vertex]
  exact isColimitDiagram_projectiveKanColimitCone F

set_option backward.isDefEq.respectTransparency false in
/-- The original strict family and the universal family restricted by its
actual diagram map have the same base of coherent diagrams. -/
theorem projectiveKanColimitConeFamily_base :
    simplicialRightConeDiagram.app _ ≫ projectiveKanColimitConeFamily A =
      simplicialRightConeDiagram.app _ ≫
        (spaceColimitCone _ ≫ (pre (projectiveKanDiagramFamily A)).app spaces.{u}) := by
  rw [← Category.assoc (simplicialRightConeDiagram.app _) (spaceColimitCone _), spaceColimitCone_base]
  change _ = universalEvaluation _ _ ≫ (pre (projectiveKanDiagramFamily A)).app spaces.{u}
  rw [universalEvaluation, ← transposeFamily_pre, Category.comp_id, projectiveKanDiagramFamily,
    transposeFamily_twice]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A natural equivalence from the strict colimit map to the Book's actual
colimit functor on the diagram family. It is induced by a comparison of
colimiting cones with the same base. -/
theorem areHomotopic_projectiveKanColimitFamily :
    AreHomotopic (projectiveKanColimitFamily A)
      (projectiveKanDiagramFamily A ≫ spaceColimitFunctor _) := by
  let r := spaceColimitCone (SSet.uliftFunctor.{u + 1, u}.obj (nerve A)) ≫
    (pre (projectiveKanDiagramFamily A)).app spaces.{u}
  let : (functorSimplicialSet (nerve (ProjectiveKanDiagram A)) spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hr : IsColimitDiagram r :=
    isColimitDiagram_spaceFamily_pre _ (isColimitDiagram_spaceColimitCone _)
  have ha : colimitConeApex r = SSet.functionSpaceVertexEquiv _ _
      (projectiveKanDiagramFamily A ≫ spaceColimitFunctor _) := by
    unfold colimitConeApex
    change SSet.yonedaEquiv (_ ≫ spaceColimitCone _ ≫ (pre _).app _) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp, ← SSet.functionSpaceVertexEquiv_pre]
    rw [spaceColimitFunctor, Equiv.apply_symm_apply]
    rfl
  obtain ⟨i⟩ := isomorphic_colimitConeApex_of_same_base
    (isColimitDiagram_projectiveKanColimitConeFamily A) hr (projectiveKanColimitConeFamily_base A)
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    projectiveKanColimitFamily, Equiv.apply_symm_apply, ← ha]
  exact ⟨i⟩

end Family

end Coherent

end

end HigherToposTheory
