module

public import HigherToposTheory.Chapter5.AbelianGroupZeroTruncatedSpaces
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter5.AbelianGroupInfinityIndComparison
import all HigherToposTheory.Chapter5.AbelianGroupZeroTruncatedSpaces
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import all HigherToposTheory.Chapter3.PointedSpacesClassifier

/-!
# Coherence of the abelian-group generator comparison

The evaluated printed and discrete restricted Yoneda diagrams land in the full
subcategory of zero-truncated spaces. The comparison uses the actual maps between
their Kan values, including the contravariance of the first generator variable.
-/

public section

open CategoryTheory Opposite SSet CartesianMonoidalCategory MonoidalClosed
open EnrichedCategory EnrichedOrdinaryCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.AbelianGroupInfinityIndComparison

noncomputable section

abbrev GeneratorDiagramDomain : SSet.{1} :=
  (SSet.uliftFunctor.{1, 0}).obj base.op ⊗ (SSet.uliftFunctor.{1, 0}).obj base


/-- The full evaluated printed generator diagram, with codomain restricted to
zero-truncated spaces. -/
def printedGeneratorZeroTruncated : GeneratorDiagramDomain ⟶ (zeroTruncatedSpaces.{0} : SSet.{1}) :=
  Subcomplex.lift (uncurry (printedYonedaEmbedding base))
    (range_le_fullSubcategory_of_vertices zeroTruncatedSpace _
    printedGeneratorEvaluation_zeroTruncated)

/-- The full evaluated restricted Yoneda diagram with the same codomain restriction. -/
def restrictedGeneratorZeroTruncated : GeneratorDiagramDomain ⟶ (zeroTruncatedSpaces.{0} : SSet.{1}) :=
  Subcomplex.lift (uncurry (inclusionNerve ≫ discreteRestrictedYoneda))
    (range_le_fullSubcategory_of_vertices zeroTruncatedSpace _
    restrictedGeneratorEvaluation_zeroTruncated)

@[reassoc (attr := simp)]
theorem printedGeneratorZeroTruncated_ι :
    printedGeneratorZeroTruncated ≫ zeroTruncatedSpaces.ι =
      uncurry (printedYonedaEmbedding base) := by
  unfold printedGeneratorZeroTruncated
  exact Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem restrictedGeneratorZeroTruncated_ι :
    restrictedGeneratorZeroTruncated ≫ zeroTruncatedSpaces.ι =
      uncurry (inclusionNerve ≫ discreteRestrictedYoneda) := by
  unfold restrictedGeneratorZeroTruncated
  exact Subcomplex.lift_ι _ _

private theorem kanHom_transport {T : SSet.{0}} {X Y X' Y' : KanCat.{0}}
    (hx : X = X') (hy : Y = Y') (f : T ⟶ (X ⟶[SSet.{0}] Y))
    (g : T ⟶ (X' ⟶[SSet.{0}] Y')) (h : HEq f g) :
    f ≫ eqToHom (by rw [hx, hy]) = g := by
  subst X' Y'
  simpa only [eqToHom_refl, Category.comp_id] using eq_of_heq h

set_option backward.isDefEq.respectTransparency false in
-- The marked interval shape is small even though the target `KanCat` is large.
private theorem kanInterval_ext {F G : spaces.{0} _⦋1⦌}
    (h₀ : F.obj coherentIntervalSource = G.obj coherentIntervalSource)
    (h₁ : F.obj coherentIntervalTarget = G.obj coherentIntervalTarget)
    (h : HEq (F.map coherentIntervalSource coherentIntervalTarget)
      (G.map coherentIntervalSource coherentIntervalTarget)) : F = G := by
  let shape := intervalMarkedShape.{0}
  have ho (a : cosimplicialThickening.{0}.obj ⦋1⦌) : F.obj a = G.obj a := by
    rcases shape.cover a with rfl | rfl
    · exact h₀
    · exact h₁
  refine EnrichedFunctor.ext SSet.{0} ho fun a b ↦ ?_
  have diag (a : cosimplicialThickening.{0}.obj ⦋1⦌) :
      F.map a a ≫ eqToHom (by rw [ho a]) = G.map a a := by
    have e : IsIso (eId SSet.{0} a) := by
      let inv := toUnit (a ⟶[SSet.{0}] a)
      refine ⟨inv, toUnit_unique _ _, ?_⟩
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      exact fun _ ↦ (shape.endo a d.unop.len).elim _ _
    apply (cancel_epi (eId SSet.{0} a)).1
    rw [EnrichedFunctor.map_id_assoc, EnrichedFunctor.map_id]
    generalize ho a = ha
    generalize G.obj a = Z at *
    cases ha
    exact Category.comp_id _
  rcases shape.cover a with rfl | rfl <;> rcases shape.cover b with rfl | rfl
  · exact diag _
  · exact kanHom_transport h₀ h₁ _ _ h
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    exact fun f ↦ ((shape.back d.unop.len).false f).elim
  · exact diag _

private abbrev forwardKanSimplex {X Y : KanCat.{0}} (f : X.obj ⟶ Y.obj) : spaces.{0} _⦋1⦌ :=
  ordinaryChainSimplex (ComposableArrows.mk₁ (show X ⟶ Y from ⟨f⟩))

set_option backward.isDefEq.respectTransparency false in
private theorem forwardKanSimplex_map {X Y : KanCat.{0}} (f : X.obj ⟶ Y.obj) :
    (forwardKanSimplex (X := X) (Y := Y) f).map coherentIntervalSource coherentIntervalTarget =
      toUnit _ ≫ MonoidalClosed.curry' f := by
  exact ordinaryChainSimplex_map _ _ _ (by decide)

/-- The actual interval functor of an edge of spaces is determined by its extracted map. -/
private theorem spaceEdge_eq_forwardKanSimplex (s : spaces.{0} _⦋1⦌) :
    s = forwardKanSimplex (spaceEdgeAction s) := by
  refine kanInterval_ext (F := s) (G := forwardKanSimplex (spaceEdgeAction s)) rfl rfl ?_
  rw [forwardKanSimplex_map]
  apply heq_of_eq
  have h := generatorEndpointPath_unique generatorEndpointPath coherentIntervalPathIso.hom
  have hunit : coherentIntervalPathIso.inv = toUnit _ := toUnit_unique _ _
  have hc : spaceEdgeEndpoint s = MonoidalClosed.curry' (spaceEdgeAction s) :=
    (MonoidalClosed.curry'_uncurry' _).symm
  change generatorEndpointPath ≫ s.map _ _ = _ at hc
  rw [h] at hc
  have hl : s.map coherentIntervalSource coherentIntervalTarget =
      coherentIntervalPathIso.inv ≫ (coherentIntervalPathIso.hom ≫ s.map _ _) :=
    (Iso.inv_hom_id_assoc _ _).symm
  exact hl.trans (congrArg₂ (· ≫ ·) hunit hc)

set_option backward.isDefEq.respectTransparency false in
private theorem spacesKanMapEdge_edge {X Y : KanCat.{0}} (f : X.obj ⟶ Y.obj) :
    (spacesKanMapEdge (X := X) (Y := Y) f).edge = forwardKanSimplex (X := X) (Y := Y) f := by
  refine kanInterval_ext (F := (spacesKanMapEdge f).edge) (G := forwardKanSimplex f) rfl rfl ?_
  rw [forwardKanSimplex_map]
  apply heq_of_eq
  change (NativeCoherentOpposite.revBack ⦋1⦌).map
    (op coherentIntervalTarget) (op coherentIntervalSource) ≫
    (oppositeKanChainEdge f).map coherentIntervalSource coherentIntervalTarget = _
  rw [show (oppositeKanChainEdge (X := X) (Y := Y) f).map
    coherentIntervalSource coherentIntervalTarget = toUnit _ ≫ MonoidalClosed.curry' f from
      ordinaryChainSimplex_map _ _ _ (by decide)]
  exact comp_toUnit_assoc _ _

/-- The canonical Kan-map edge recovers any typed edge from its endpoint action. -/
theorem spacesKanMapEdge_spaceEdgeAction {x y : spaces.{0} _⦋0⦌} (e : Edge x y) :
    ((spacesKanMapEdge (spaceEdgeAction e.edge)).ofEq
      ((spaces.ofKan_vertexEquiv _).trans e.src_eq)
      ((spaces.ofKan_vertexEquiv _).trans e.tgt_eq)) = e := by
  apply Edge.ext
  exact (spacesKanMapEdge_edge (spaceEdgeAction e.edge)).trans
    (spaceEdge_eq_forwardKanSimplex e.edge).symm

open SSet.HomotopyCategory (homMk homMk_comp_homMk)

private theorem homMk_ofEq {T : SSet.{1}} {x y x' y' : T _⦋0⦌}
    (e : Edge x y) (hx : x = x') (hy : y = y') :
    homMk (e.ofEq hx hy) =
      eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ homMk e ≫
        eqToHom (congrArg HomotopyCategory.mk hy) := by
  subst x' y'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The homotopy class of a Kan-map edge preserves ordinary composition. -/
theorem homMk_spacesKanMapEdge_comp {X Y Z : KanCat.{0}}
    (f : X.obj ⟶ Y.obj) (g : Y.obj ⟶ Z.obj) :
    homMk (spacesKanMapEdge f) ≫ homMk (spacesKanMapEdge g) =
      homMk (spacesKanMapEdge (f ≫ g)) := by
  let q := ordinaryToSimplicialNerve KanCat.{0}
  have hv (A : KanCat.{0}) : spaces.ofKan A = q.app (op ⦋0⦌) (nerveEquiv.symm A) := by
    apply spaces.vertexEquiv.injective
    rfl
  have h {A B : KanCat.{0}} (k : A ⟶ B) :
      (nerve.edgeMk k).map q = (spacesKanMapEdge k.hom).ofEq (hv A) (hv B) := by
    apply Edge.ext
    exact (spacesKanMapEdge_edge k.hom).symm
  let a : X ⟶ Y := ⟨f⟩
  let b : Y ⟶ Z := ⟨g⟩
  obtain ⟨c⟩ := (nerve.nonempty_compStruct_iff a b (a ≫ b)).2 rfl
  have hc := congrArg (mapHomotopyCategory q).map (homMk_comp_homMk c)
  simp only [Functor.map_comp, mapHomotopyCategory_map_homMk, h, homMk_ofEq,
    Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hc
  apply (cancel_epi (eqToHom (congrArg HomotopyCategory.mk (hv X).symm))).1
  apply (cancel_mono (eqToHom (congrArg HomotopyCategory.mk (hv Z)))).1
  simp only [Category.assoc]
  exact hc

private abbrev printedEvaluation : GeneratorDiagramDomain ⟶ spaces.{0} :=
  uncurry (printedYonedaEmbedding base)

private abbrev restrictedEvaluation : GeneratorDiagramDomain ⟶ spaces.{0} :=
  uncurry (inclusionNerve ≫ discreteRestrictedYoneda)

private abbrev pairVertex (G H : FG) : GeneratorDiagramDomain _⦋0⦌ :=
  ⟨printedYonedaEvaluationVertex (nerveEquiv.symm G), ULift.up (nerveEquiv.symm H)⟩

private abbrev printedValueVertex (G H : FG) : spaces.{0} _⦋0⦌ :=
  (printedYonedaPresheaf (A := base) (nerveEquiv.symm H)).app (op ⦋0⦌)
    (printedYonedaEvaluationVertex (nerveEquiv.symm G))

private abbrev restrictedValueVertex (G H : FG) : spaces.{0} _⦋0⦌ :=
  (uncurry discreteRestrictedYoneda).app (op ⦋0⦌)
    ⟨printedYonedaEvaluationVertex (A := base) (nerveEquiv.symm G),
      inclusionNerve.app (op ⦋0⦌) (ULift.up (nerveEquiv.symm H))⟩

private theorem restrictedEvaluation_vertex (G H : FG) :
    restrictedEvaluation.app (op ⦋0⦌) (pairVertex G H) = restrictedValueVertex G H := by
  change (uncurry (inclusionNerve ≫ discreteRestrictedYoneda)).app _ _ = _
  rw [uncurry_natural_left]
  rfl

private def pairEdge {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    Edge (pairVertex G H) (pairVertex G' H') where
  edge := ⟨ULift.up (opObjEquiv.symm (ComposableArrows.mk₁ f)), ULift.up (ComposableArrows.mk₁ g)⟩
  src_eq := Prod.ext (congrArg ULift.up (generatorOppositeNerve_face f 0))
    (congrArg ULift.up (generatorNerve_face g 0))
  tgt_eq := Prod.ext (congrArg ULift.up (generatorOppositeNerve_face f 1))
    (congrArg ULift.up (generatorNerve_face g 1))

private theorem restrictedEvaluation_edge {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    ((pairEdge f g).map restrictedEvaluation).edge = restrictedGeneratorEdge f g := by
  change (uncurry (inclusionNerve ≫ discreteRestrictedYoneda)).app _ _ = _
  rw [uncurry_natural_left]
  rfl

set_option backward.isDefEq.respectTransparency false in
-- Identify the class of a typed edge with that of its transported Kan-map action.
private theorem homMk_of_spaceEdgeAction {x y x' y' : spaces.{0} _⦋0⦌} (e : Edge x y)
    (hx : x' = x) (hy : y' = y)
    (f : (spaces.vertexEquiv x').obj ⟶ (spaces.vertexEquiv y').obj)
    (h₀ : (e.edge.obj (generatorEndpoint 0)).obj = (spaces.vertexEquiv x').obj)
    (h₁ : (e.edge.obj (generatorEndpoint 1)).obj = (spaces.vertexEquiv y').obj)
    (hf : f = eqToHom h₀.symm ≫ spaceEdgeAction e.edge ≫ eqToHom h₁) :
    homMk e = eqToHom (congrArg HomotopyCategory.mk (hx.symm.trans
      (spaces.ofKan_vertexEquiv x').symm)) ≫ homMk (spacesKanMapEdge f) ≫
      eqToHom (congrArg HomotopyCategory.mk ((spaces.ofKan_vertexEquiv y').trans hy)) := by
  let X := e.edge.obj (generatorEndpoint 0)
  let Y := e.edge.obj (generatorEndpoint 1)
  suffices h : ∀ {A B : KanCat.{0}}, X = A → Y = B →
      ∀ (k : A.obj ⟶ B.obj), HEq k (spaceEdgeAction e.edge) →
      ∀ (hx' : spaces.ofKan A = x) (hy' : spaces.ofKan B = y),
      homMk e = eqToHom (congrArg HomotopyCategory.mk hx'.symm) ≫
        homMk (spacesKanMapEdge k) ≫ eqToHom (congrArg HomotopyCategory.mk hy') by
    exact h (ObjectProperty.FullSubcategory.ext h₀) (ObjectProperty.FullSubcategory.ext h₁)
      f (hf ▸ transportArrow_heq h₀ h₁ _) ((spaces.ofKan_vertexEquiv x').trans hx)
      ((spaces.ofKan_vertexEquiv y').trans hy)
  intro A B ha hb k hk hx' hy'
  subst A B
  obtain rfl := eq_of_heq hk
  rw [← homMk_ofEq (spacesKanMapEdge (spaceEdgeAction e.edge)) hx' hy']
  exact congrArg homMk (spacesKanMapEdge_spaceEdgeAction e).symm

private def valueHom {x y : spaces.{0} _⦋0⦌}
    (f : (spaces.vertexEquiv x).obj ⟶ (spaces.vertexEquiv y).obj) :
    HomotopyCategory.mk x ⟶ HomotopyCategory.mk y :=
  homMk ((spacesKanMapEdge f).ofEq (spaces.ofKan_vertexEquiv x) (spaces.ofKan_vertexEquiv y))

private theorem valueHom_comp {x y z : spaces.{0} _⦋0⦌}
    (f : (spaces.vertexEquiv x).obj ⟶ (spaces.vertexEquiv y).obj)
    (g : (spaces.vertexEquiv y).obj ⟶ (spaces.vertexEquiv z).obj) :
    valueHom f ≫ valueHom g = valueHom (f ≫ g) := by
  simp only [valueHom, homMk_ofEq, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, reassoc_of% homMk_spacesKanMapEdge_comp]

private theorem isIso_valueHom {x y : spaces.{0} _⦋0⦌}
    (f : (spaces.vertexEquiv x).obj ⟶ (spaces.vertexEquiv y).obj)
    (hf : simplicialGeometricWeakEquivalences f) : IsIso (valueHom f) := by
  have := (isIso_homMk_iff_nonempty_invStruct (spacesKanMapEdge f)).2
    (nonempty_invStruct_spacesKanMapEdge f hf)
  rw [valueHom, homMk_ofEq]
  infer_instance

private theorem homMk_of_spaceEdgeAction' {x y x' y' : spaces.{0} _⦋0⦌} (e : Edge x y)
    (hx : x' = x) (hy : y' = y)
    (f : (spaces.vertexEquiv x').obj ⟶ (spaces.vertexEquiv y').obj)
    (h₀ : (e.edge.obj (generatorEndpoint 0)).obj = (spaces.vertexEquiv x').obj)
    (h₁ : (e.edge.obj (generatorEndpoint 1)).obj = (spaces.vertexEquiv y').obj)
    (hf : f = eqToHom h₀.symm ≫ spaceEdgeAction e.edge ≫ eqToHom h₁) :
    homMk e = eqToHom (congrArg HomotopyCategory.mk hx.symm) ≫ valueHom f ≫
      eqToHom (congrArg HomotopyCategory.mk hy) := by
  rw [homMk_of_spaceEdgeAction e hx hy f h₀ h₁ hf, valueHom, homMk_ofEq]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]

private theorem homMk_printedEvaluation_edge {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    homMk ((pairEdge f g).map printedEvaluation) =
      eqToHom (congrArg HomotopyCategory.mk (printedGeneratorEvaluation_vertex G H)) ≫
        valueHom (x := printedValueVertex G H) (y := printedValueVertex G' H')
          (printedGeneratorEdgeMap f g) ≫
        eqToHom (congrArg HomotopyCategory.mk (printedGeneratorEvaluation_vertex G' H').symm) :=
  homMk_of_spaceEdgeAction' _ (printedGeneratorEvaluation_vertex G H).symm
    (printedGeneratorEvaluation_vertex G' H').symm _
    (printedGeneratorEdge_value f g 0) (printedGeneratorEdge_value f g 1) rfl

private theorem homMk_restrictedEvaluation_edge {G H G' H' : FG} (f : G' ⟶ G) (g : H ⟶ H') :
    homMk ((pairEdge f g).map restrictedEvaluation) =
      eqToHom (congrArg HomotopyCategory.mk (restrictedEvaluation_vertex G H)) ≫
        valueHom (x := restrictedValueVertex G H) (y := restrictedValueVertex G' H')
          (restrictedGeneratorEdgeMap f g) ≫
        eqToHom (congrArg HomotopyCategory.mk (restrictedEvaluation_vertex G' H').symm) := by
  let e := (pairEdge f g).map restrictedEvaluation
  have h₀ : (e.edge.obj (generatorEndpoint 0)).obj = restrictedGeneratorValue G H :=
    (congrArg (fun s : spaces.{0} _⦋1⦌ ↦ (s.obj (generatorEndpoint 0)).obj)
      (restrictedEvaluation_edge f g)).trans (restrictedGeneratorEdge_value f g 0)
  have h₁ : (e.edge.obj (generatorEndpoint 1)).obj = restrictedGeneratorValue G' H' :=
    (congrArg (fun s : spaces.{0} _⦋1⦌ ↦ (s.obj (generatorEndpoint 1)).obj)
      (restrictedEvaluation_edge f g)).trans (restrictedGeneratorEdge_value f g 1)
  apply homMk_of_spaceEdgeAction' e (restrictedEvaluation_vertex G H).symm
    (restrictedEvaluation_vertex G' H').symm _ h₀ h₁
  unfold restrictedGeneratorEdgeMap
  generalize restrictedEvaluation_edge f g = h
  cases h
  rfl

set_option backward.isDefEq.respectTransparency false in
private def pairVertexEquiv : FG × FG ≃ GeneratorDiagramDomain _⦋0⦌ where
  toFun z := pairVertex z.1 z.2
  invFun z := (nerveEquiv (opObjEquiv z.1.down), nerveEquiv z.2.down)
  left_inv := by
    rintro ⟨G, H⟩
    change (nerveEquiv (opObjEquiv (X := base) (n := op ⦋0⦌) (opObjEquiv.symm (nerveEquiv.symm G))),
      nerveEquiv (nerveEquiv.symm H)) = (G, H)
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  right_inv := by
    rintro ⟨⟨x⟩, ⟨y⟩⟩
    change (ULift.up (opObjEquiv.symm (nerveEquiv.symm (nerveEquiv (opObjEquiv x) : FG))),
      ULift.up (nerveEquiv.symm (nerveEquiv y : FG))) = (ULift.up x, ULift.up y)
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

private def pairValueIso (G H : FG) :
    (mapHomotopyCategory printedEvaluation).obj (HomotopyCategory.mk (pairVertex G H)) ≅
      (mapHomotopyCategory restrictedEvaluation).obj (HomotopyCategory.mk (pairVertex G H)) := by
  let m := valueHom (x := printedValueVertex G H) (y := restrictedValueVertex G H)
    (printedToRestrictedGeneratorValue G H)
  have : IsIso m := isIso_valueHom _ (printedToRestrictedGeneratorValue_weakEquivalence G H)
  exact eqToIso (congrArg HomotopyCategory.mk (printedGeneratorEvaluation_vertex G H)) ≪≫
    asIso m ≪≫ eqToIso (congrArg HomotopyCategory.mk (restrictedEvaluation_vertex G H).symm)

private def evaluationIsoAt (z : GeneratorDiagramDomain _⦋0⦌) :
    (mapHomotopyCategory printedEvaluation).obj (HomotopyCategory.mk z) ≅
      (mapHomotopyCategory restrictedEvaluation).obj (HomotopyCategory.mk z) :=
  let a := pairVertexEquiv.symm z
  let h : pairVertex a.1 a.2 = z := pairVertexEquiv.apply_symm_apply z
  eqToIso (congrArg (fun t ↦ (mapHomotopyCategory printedEvaluation).obj
    (HomotopyCategory.mk t)) h.symm) ≪≫ pairValueIso a.1 a.2 ≪≫
    eqToIso (congrArg (fun t ↦ (mapHomotopyCategory restrictedEvaluation).obj
      (HomotopyCategory.mk t)) h)

private theorem evaluationIsoAt_pairVertex (G H : FG) :
    evaluationIsoAt (pairVertex G H) = pairValueIso G H := by
  have aux (a : FG × FG) (ha : a = (G, H)) (h : pairVertex a.1 a.2 = pairVertex G H) :
      eqToIso (congrArg (fun t ↦ (mapHomotopyCategory printedEvaluation).obj
        (HomotopyCategory.mk t)) h.symm) ≪≫ pairValueIso a.1 a.2 ≪≫
        eqToIso (congrArg (fun t ↦ (mapHomotopyCategory restrictedEvaluation).obj
          (HomotopyCategory.mk t)) h) = pairValueIso G H := by
    subst a
    change Iso.refl _ ≪≫ pairValueIso G H ≪≫ Iso.refl _ = _
    exact (Iso.refl_trans _).trans (Iso.trans_refl _)
  exact aux (pairVertexEquiv.symm (pairVertex G H))
    (pairVertexEquiv.symm_apply_apply (G, H)) (pairVertexEquiv.apply_symm_apply (pairVertex G H))

set_option backward.isDefEq.respectTransparency false in
private theorem evaluationIsoAt_pairEdge_naturality {G H G' H' : FG}
    (f : G' ⟶ G) (g : H ⟶ H') :
    (mapHomotopyCategory printedEvaluation).map (homMk (pairEdge f g)) ≫
        (evaluationIsoAt (pairVertex G' H')).hom =
      (evaluationIsoAt (pairVertex G H)).hom ≫
        (mapHomotopyCategory restrictedEvaluation).map (homMk (pairEdge f g)) := by
  simp only [mapHomotopyCategory_map_homMk, evaluationIsoAt_pairVertex, pairValueIso,
    homMk_printedEvaluation_edge, homMk_restrictedEvaluation_edge, Iso.trans_hom, eqToIso.hom,
    asIso_hom, Category.assoc, eqToHom_refl, Category.id_comp,
    reassoc_of% valueHom_comp]
  rw [printedToRestrictedGeneratorValue_edge f g]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_pairEdge (s : GeneratorDiagramDomain _⦋1⦌) :
    ∃ (G H G' H' : FG) (f : G' ⟶ G) (g : H ⟶ H'), (pairEdge f g).edge = s := by
  obtain ⟨⟨x⟩, ⟨y⟩⟩ := s
  let a : ComposableArrows FG 1 := opObjEquiv x
  let b : ComposableArrows FG 1 := y
  refine ⟨a.right, b.left, a.left, b.right, a.hom, b.hom, ?_⟩
  change (ULift.up (opObjEquiv.symm (ComposableArrows.mk₁ a.hom)),
    ULift.up (ComposableArrows.mk₁ b.hom)) = (ULift.up x, ULift.up y)
  rw [ComposableArrows.mk₁_hom, ComposableArrows.mk₁_hom]
  exact Prod.ext (congrArg ULift.up (opObjEquiv.symm_apply_apply x)) rfl

private theorem evaluationIsoAt_edge_naturality {x y : GeneratorDiagramDomain _⦋0⦌}
    (e : Edge x y) :
    (mapHomotopyCategory printedEvaluation).map (homMk e) ≫ (evaluationIsoAt y).hom =
      (evaluationIsoAt x).hom ≫ (mapHomotopyCategory restrictedEvaluation).map (homMk e) := by
  obtain ⟨G, H, G', H', f, g, h⟩ := exists_pairEdge e.edge
  have hx : x = pairVertex G H := e.src_eq.symm.trans
    ((congrArg (GeneratorDiagramDomain.δ 1) h).symm.trans (pairEdge f g).src_eq)
  have hy : y = pairVertex G' H' := e.tgt_eq.symm.trans
    ((congrArg (GeneratorDiagramDomain.δ 0) h).symm.trans (pairEdge f g).tgt_eq)
  subst x y
  have he : e = pairEdge f g := Edge.ext h.symm
  rw [he]
  exact evaluationIsoAt_pairEdge_naturality f g

/-- The actual evaluated generator diagrams become naturally isomorphic in the
homotopy category of spaces. -/
def generatorEvaluationHomotopyCategoryIso :
    mapHomotopyCategory (uncurry (printedYonedaEmbedding base)) ≅
      mapHomotopyCategory (uncurry (inclusionNerve ≫ discreteRestrictedYoneda)) := by
  let i (x : GeneratorDiagramDomain.HomotopyCategory) := evaluationIsoAt (HomotopyCategory.objEquiv x)
  refine NatIso.ofComponents i (fun {x y} f ↦ ?_)
  induction f using HomotopyCategory.hom_rec with
  | homMk e => exact evaluationIsoAt_edge_naturality e
  | comp f g hf hg =>
    simp only [Functor.map_comp, Category.assoc, hg, reassoc_of% hf]

end

end HigherToposTheory.AbelianGroupInfinityIndComparison
