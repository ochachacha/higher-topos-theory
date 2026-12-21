module

public import HigherToposTheory.Chapter2.LowKanTruncation
public import HigherToposTheory.Chapter5.AbelianGroupDiscretePresheafFaithfulness
import HigherToposTheory.Chapter5.CoherentCollageCylinder
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import all HigherToposTheory.Chapter1.SimplicialGeometricComponents
import all HigherToposTheory.Chapter5.AbelianGroupDiscretePresheafFaithfulness

/-!
# Coherent discrete components for the abelian-group Ind comparison

The map on a Kan mapping object is the function on components of any vertex
of a family. This uses the actual simplicial enrichment of the category of spaces.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory CartesianMonoidalCategory
  MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section


private abbrev vertexPoint {K : SSet.{u}} (v : K _⦋0⦌) : (𝟙_ SSet.{u}) ⟶ K :=
  SSet.const v

private theorem point_app {K : SSet.{u}} (v : K _⦋0⦌) :
    (vertexPoint v).app (op ⦋0⦌) PUnit.unit = v := by
  change K.map (⦋0⦌.const ⦋0⦌ 0).op v = v
  rw [Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _)]
  simp

private theorem point_surjective (K : SSet.{u}) :
    Function.Surjective (vertexPoint (K := K)) := by
  intro q
  use q.app (op ⦋0⦌) PUnit.unit
  ext n x
  obtain ⟨n⟩ := n
  obtain ⟨⟩ := x
  exact (ConcreteCategory.congr_hom (q.naturality (n.const ⦋0⦌ 0).op) PUnit.unit).symm

private theorem disc_hom_ext {K : SSet.{u}} {A : Type u} {f g : K ⟶ ((SimplicialObject.const (Type u)).obj A)}
    (h : ∀ q : (𝟙_ SSet.{u}) ⟶ K, q ≫ f = q ≫ g) : f = g := by
  ext n x
  let δ := (⦋0⦌.const n.unop 0).op
  have hf := ConcreteCategory.congr_hom (f.naturality δ) x
  have hg := ConcreteCategory.congr_hom (g.naturality δ) x
  exact hf.symm.trans ((by
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app
      (h (vertexPoint (K.map δ x))) (op ⦋0⦌)) PUnit.unit
    simpa only [NatTrans.comp_app, types_comp_apply, point_app] using e :
      f.app (op ⦋0⦌) (K.map δ x) = g.app (op ⦋0⦌) (K.map δ x)).trans hg)


/-- The Kan map classified by a vertex of the enriched Hom. -/
def kanHomVertex {X Y : KanCat.{u}} (v : ((X ⟶[SSet.{u}] Y)) _⦋0⦌) : X ⟶ Y :=
  (eHomEquiv SSet.{u}).symm (vertexPoint v)

private def evalAt {X Y : KanCat.{u}} (x : X.obj _⦋0⦌) : (X ⟶[SSet.{u}] Y) ⟶ Y.obj :=
  lift (SSet.const x) (𝟙 _) ≫ uncurry (𝟙 ((ihom X.obj).obj Y.obj))

private theorem evalAt_vertex {X Y : KanCat.{u}} (x : X.obj _⦋0⦌)
    (v : ((X ⟶[SSet.{u}] Y)) _⦋0⦌) :
    (evalAt x).app (op ⦋0⦌) v = (kanHomVertex v).hom.app (op ⦋0⦌) x := by
  change (uncurry (𝟙 ((ihom X.obj).obj Y.obj))).app (op ⦋0⦌)
      ((vertexPoint x).app (op ⦋0⦌) PUnit.unit, v) =
    (uncurry' (vertexPoint v)).app (op ⦋0⦌) x
  have h := uncurry_natural_left (vertexPoint v) (𝟙 ((ihom X.obj).obj Y.obj))
  have e : vertexPoint v ≫ 𝟙 ((ihom X.obj).obj Y.obj) = vertexPoint v := Category.comp_id _
  rw [e] at h
  rw [uncurry']
  erw [h]
  rw [point_app]
  change _ = (uncurry (𝟙 ((ihom X.obj).obj Y.obj))).app (op ⦋0⦌)
    (x, (vertexPoint v).app (op ⦋0⦌) PUnit.unit)
  rw [point_app]

private theorem vertexHom_components_eq {X Y : KanCat.{u}} {v w : ((X ⟶[SSet.{u}] Y)) _⦋0⦌}
    (e : ((X ⟶[SSet.{u}] Y)).Edge v w) : mapπ₀ (kanHomVertex v).hom = mapπ₀ (kanHomVertex w).hom := by
  funext a
  induction a using π₀.rec with
  | mk x =>
    rw [mapπ₀_mk, mapπ₀_mk, ← evalAt_vertex, ← evalAt_vertex]
    exact π₀.sound (e.map (evalAt x))

private def componentFunction (X Y : KanCat.{u}) : π₀ ((X ⟶[SSet.{u}] Y)) → (π₀ X.obj → π₀ Y.obj) :=
  π₀.lift (fun v ↦ mapπ₀ (kanHomVertex v).hom) (fun _ _ e ↦ vertexHom_components_eq e)

/-- The function on components of a family of Kan maps, as a map to a constant simplicial set. -/
def kanComponentFunctions (X Y : KanCat.{u}) : (X ⟶[SSet.{u}] Y) ⟶ ((SimplicialObject.const (Type u)).obj (π₀ X.obj → π₀ Y.obj)) :=
  componentLabel _ ≫ (SimplicialObject.const (Type u)).map (↾componentFunction X Y)

/-- The value of the family comparison is the ordinary component map at any chosen vertex. -/
theorem kanComponentFunctions_app_vertex (X Y : KanCat.{u}) {n : SimplexCategoryᵒᵖ}
    (s : ((X ⟶[SSet.{u}] Y)).obj n) (i : ⦋0⦌ ⟶ n.unop) :
    (kanComponentFunctions X Y).app n s = mapπ₀ (kanHomVertex (((X ⟶[SSet.{u}] Y)).map i.op s)).hom := by
  have h := ConcreteCategory.congr_hom ((kanComponentFunctions X Y).naturality i.op) s
  change (kanComponentFunctions X Y).app (op ⦋0⦌) (((X ⟶[SSet.{u}] Y)).map i.op s) = _ at h
  refine h.symm.trans ?_
  let v := (X ⟶[SSet.{u}] Y).map i.op s
  unfold kanComponentFunctions
  change componentFunction X Y (π₀.mk ((X ⟶[SSet.{u}] Y).map (⦋0⦌.const ⦋0⦌ 0).op v)) =
    mapπ₀ (kanHomVertex v).hom
  rw [Subsingleton.elim (⦋0⦌.const ⦋0⦌ 0) (𝟙 _)]
  simp [componentFunction]

/-- The actual enriched Hom map to the constant Kan complexes of components. -/
def kanComponentHom (X Y : KanCat.{u}) :
    (X ⟶[SSet.{u}] Y) ⟶ (discreteKan (π₀ X.obj) ⟶[SSet.{u}] discreteKan (π₀ Y.obj)) :=
  kanComponentFunctions X Y ≫ (discreteKanHomIso _ _).hom

private abbrev componentKan (X : KanCat.{u}) : KanCat.{u} := discreteKan (π₀ X.obj)

private abbrev discreteKanMap {A B : Type u} (f : A → B) : discreteKan A ⟶ discreteKan B :=
  discreteKanFunctor.map (↾f)

private theorem discreteKanMap_point {A B : Type u} (f : A → B) :
    eHomEquiv SSet.{u} (discreteKanMap f) =
      vertexPoint (K := (SimplicialObject.const (Type u)).obj (A → B)) f ≫
        (discreteKanHomIso A B).hom := by
  apply (eHomEquiv SSet.{u}).symm.injective
  rw [Equiv.symm_apply_apply]
  apply ObjectProperty.hom_ext
  change _ = uncurry' (vertexPoint f ≫ curry (discreteEvaluation A B))
  rw [uncurry', uncurry_natural_left, uncurry_curry]
  ext n a
  rfl

private theorem kanComponentHom_point {X Y : KanCat.{u}} (f : X ⟶ Y) :
    eHomEquiv SSet.{u} f ≫ kanComponentHom X Y =
      eHomEquiv SSet.{u} (discreteKanMap (mapπ₀ f.hom)) := by
  obtain ⟨v, hv⟩ := point_surjective _ (eHomEquiv SSet.{u} f)
  have hf : kanHomVertex v = f := by
    rw [kanHomVertex, hv, Equiv.symm_apply_apply]
  rw [← hv, kanComponentHom, discreteKanMap_point, ← Category.assoc]
  congr 1
  ext n x
  obtain ⟨⟩ := x
  change (kanComponentFunctions X Y).app n ((vertexPoint v).app n PUnit.unit) = mapπ₀ f.hom
  have h := ConcreteCategory.congr_hom
    ((vertexPoint v).naturality (⦋0⦌.const n.unop 0).op) PUnit.unit
  change (vertexPoint v).app (op ⦋0⦌) PUnit.unit =
    ((X ⟶[SSet.{u}] Y)).map (⦋0⦌.const n.unop 0).op ((vertexPoint v).app n PUnit.unit) at h
  rw [kanComponentFunctions_app_vertex X Y _ (⦋0⦌.const n.unop 0), ← h, point_app, hf]

private theorem kan_unit_lift_comp {X Y Z : KanCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    lift (eHomEquiv SSet.{u} f) (eHomEquiv SSet.{u} g) ≫ eComp SSet.{u} X Y Z =
      eHomEquiv SSet.{u} (f ≫ g) := by
  rw [eHomEquiv_comp]
  rw [← Category.assoc]
  refine congrArg (fun k ↦ k ≫ eComp SSet.{u} X Y Z) ?_
  apply CartesianMonoidalCategory.hom_ext
  · simp only [lift_fst, Category.assoc, tensorHom_fst]
    have h : (λ_ (𝟙_ SSet.{u})).inv ≫ fst _ _ = 𝟙 _ :=
      Subsingleton.elim (α := (𝟙_ SSet.{u}) ⟶ 𝟙_ SSet.{u}) _ _
    rw [← Category.assoc, h, Category.id_comp]
  · simp only [lift_snd, Category.assoc, tensorHom_snd]
    have h : (λ_ (𝟙_ SSet.{u})).inv ≫ snd _ _ = 𝟙 _ :=
      Subsingleton.elim (α := (𝟙_ SSet.{u}) ⟶ 𝟙_ SSet.{u}) _ _
    rw [← Category.assoc, h, Category.id_comp]

private theorem discreteKanMap_components_comp {X Y Z : KanCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    discreteKanMap (mapπ₀ (f ≫ g).hom) =
      discreteKanMap (mapπ₀ f.hom) ≫ discreteKanMap (mapπ₀ g.hom) := by
  apply ObjectProperty.hom_ext
  ext n x
  exact mapπ₀_comp_apply f.hom g.hom x

/-- The actual simplicially enriched endofunctor sending a Kan complex to the discrete
Kan complex on its connected components. -/
def kanDiscreteComponents : EnrichedFunctor SSet.{u} KanCat.{u} KanCat.{u} where
  obj := componentKan
  map := kanComponentHom
  map_id X := by
    rw [← eHomEquiv_id, kanComponentHom_point, ← eHomEquiv_id]
    congr 1
    apply ObjectProperty.hom_ext
    ext n x
    exact mapπ₀_id_apply x
  map_comp X Y Z := by
    apply (cancel_mono (discreteKanHomIso (π₀ X.obj) (π₀ Z.obj)).inv).mp
    apply disc_hom_ext
    intro q
    let f := (eHomEquiv SSet.{u}).symm (q ≫ fst _ _)
    let g := (eHomEquiv SSet.{u}).symm (q ≫ snd _ _)
    have hq : q = lift (eHomEquiv SSet.{u} f) (eHomEquiv SSet.{u} g) := by
      simp only [f, g, Equiv.apply_symm_apply, lift_comp_fst_snd]
    rw [hq]
    simp only [← Category.assoc, lift_map, kan_unit_lift_comp, kanComponentHom_point,
      discreteKanMap_components_comp]

/-- The component of the discrete-components reflection is the literal simplicial label map. -/
def kanComponentLabel (X : KanCat.{u}) : X ⟶ kanDiscreteComponents.obj X :=
  ObjectProperty.homMk (componentLabel X.obj)

private abbrev kanEval (X Y : KanCat.{u}) : X.obj ⊗ (X ⟶[SSet.{u}] Y) ⟶ Y.obj :=
  uncurry (𝟙 ((ihom X.obj).obj Y.obj))

/-- Evaluating a family and then labelling agrees in every degree with applying
its function on components to the label of the input. -/
theorem kanComponentFunctions_eval (X Y : KanCat.{u}) (n : SimplexCategoryᵒᵖ)
    (x : X.obj.obj n) (s : ((X ⟶[SSet.{u}] Y)).obj n) :
    (componentLabel Y.obj).app n ((uncurry (𝟙 ((ihom X.obj).obj Y.obj))).app n (x, s)) =
      ((kanComponentFunctions X Y).app n s) ((componentLabel X.obj).app n x) := by
  let i := ⦋0⦌.const n.unop 0
  let x₀ := X.obj.map i.op x
  let s₀ := ((X ⟶[SSet.{u}] Y)).map i.op s
  have h := ConcreteCategory.congr_hom ((kanEval X Y).naturality i.op)
    (show (X.obj ⊗ (X ⟶[SSet.{u}] Y)).obj n from (x, s))
  change (kanEval X Y).app (op ⦋0⦌) (x₀, s₀) = Y.obj.map i.op ((kanEval X Y).app n (x, s)) at h
  change π₀.mk (Y.obj.map i.op ((kanEval X Y).app n (x, s))) =
    ((kanComponentFunctions X Y).app n s) (π₀.mk x₀)
  rw [← h, kanComponentFunctions_app_vertex X Y s i, mapπ₀_mk]
  apply congrArg π₀.mk
  have h₀ := evalAt_vertex x₀ s₀
  change (kanEval X Y).app (op ⦋0⦌) ((vertexPoint x₀).app (op ⦋0⦌) PUnit.unit, s₀) = _ at h₀
  rw [point_app] at h₀
  exact h₀

private theorem kanComponentLabel_post (X Y : KanCat.{u}) :
    (show (ihom X.obj).obj Y.obj ⟶ (ihom X.obj).obj (componentKan Y).obj from
      eHomWhiskerLeft SSet.{u} X (kanComponentLabel Y)) =
      (ihom X.obj).map (componentLabel Y.obj) := by
  apply uncurry_injective
  rw [uncurry_ihom_map]
  ext n p
  obtain ⟨x, s⟩ := p
  rfl

private theorem kanComponentLabel_pre (X Y : KanCat.{u}) :
    (show (ihom (componentKan X).obj).obj (componentKan Y).obj ⟶
        (ihom X.obj).obj (componentKan Y).obj from
      eHomWhiskerRight SSet.{u} (kanComponentLabel X) (componentKan Y)) =
      (pre (componentLabel X.obj)).app (componentKan Y).obj := by
  apply uncurry_injective
  rw [uncurry_pre]
  ext n p
  obtain ⟨x, s⟩ := p
  rfl

/-- The literal component labels are natural on the entire enriched mapping object. -/
theorem kanComponentLabel_naturality (X Y : KanCat.{u}) :
    eHomWhiskerLeft SSet.{u} X (kanComponentLabel Y) =
      kanDiscreteComponents.map X Y ≫ eHomWhiskerRight SSet.{u} (kanComponentLabel X)
        (kanDiscreteComponents.obj Y) := by
  have h : (ihom X.obj).map (componentLabel Y.obj) =
      (kanComponentHom X Y : (ihom X.obj).obj Y.obj ⟶
        (ihom (componentKan X).obj).obj (componentKan Y).obj) ≫
        (pre (componentLabel X.obj)).app (componentKan Y).obj := by
    let F : (ihom X.obj).obj Y.obj ⟶ (SimplicialObject.const (Type u)).obj
        (π₀ X.obj → π₀ Y.obj) := kanComponentFunctions X Y
    change _ = (F ≫ curry (discreteEvaluation (π₀ X.obj) (π₀ Y.obj))) ≫
      (pre (componentLabel X.obj)).app (componentKan Y).obj
    apply uncurry_injective
    rw [← Category.id_comp ((ihom X.obj).map (componentLabel Y.obj)),
      uncurry_natural_right, uncurry_pre_app]
    change kanEval X Y ≫ componentLabel Y.obj = (componentLabel X.obj ▷ _) ≫
      uncurry (F ≫ curry (discreteEvaluation _ _))
    rw [uncurry_natural_left, uncurry_curry]
    ext n p
    obtain ⟨x, s⟩ := p
    exact kanComponentFunctions_eval X Y n x s
  exact (kanComponentLabel_post X Y).trans (h.trans
    (congrArg (fun k ↦ kanComponentHom X Y ≫ k) (kanComponentLabel_pre X Y).symm))

open LeanFormalizations.Quasicategories

private abbrev kanIdentity := EnrichedFunctor.id SSet.{u} KanCat.{u}

private def kanComponentTransformation :
    GradedNatTrans (𝟙_ (Center SSet.{u})) kanIdentity
      (kanIdentity.comp SSet.{u} kanDiscreteComponents) where
  app X := eHomEquiv SSet.{u} (kanComponentLabel X)
  naturality X Y := by
    have h := kanComponentLabel_naturality X Y
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨⟩, f⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h n) f

private abbrev kanComponentCollage :=
  SimplicialEnrichedCollage.desc kanIdentity kanIdentity kanDiscreteComponents
    kanComponentTransformation

private abbrev KanInterval := SimplicialThickening (ULift.{u} (Fin 2))
private abbrev KanCollage := SimplicialEnrichedCollage kanIdentity.{u}
private abbrev kanCollageFst := SimplicialEnrichedCollage.identityCollageFst KanCat.{u}
private abbrev kanCollageSnd := SimplicialEnrichedCollage.identityCollageSnd KanCat.{u}

-- The small-category product isomorphism used by `diagramLabelCylinder` does not
-- apply to KanCat. Use its same enriched product property on each thickened simplex.
private theorem kanCollageLift_exists {A : Type*} [EnrichedCategory SSet.{u} A]
    (a : EnrichedFunctor SSet.{u} A KanCat.{u}) (b : EnrichedFunctor SSet.{u} A KanInterval.{u}) :
    ∃! g : EnrichedFunctor SSet.{u} A KanCollage.{u},
      g.comp SSet.{u} kanCollageFst = a ∧ g.comp SSet.{u} kanCollageSnd = b :=
  SimplicialEnrichedCollage.existsUnique_identityCollageProduct KanCat.{u} a b

private noncomputable def kanCollageLift {A : Type*} [EnrichedCategory SSet.{u} A]
    (a : EnrichedFunctor SSet.{u} A KanCat.{u}) (b : EnrichedFunctor SSet.{u} A KanInterval.{u}) :
    EnrichedFunctor SSet.{u} A KanCollage.{u} := (kanCollageLift_exists a b).exists.choose

private theorem kanCollageLift_spec {A : Type*} [EnrichedCategory SSet.{u} A]
    (a : EnrichedFunctor SSet.{u} A KanCat.{u}) (b : EnrichedFunctor SSet.{u} A KanInterval.{u}) :
    (kanCollageLift a b).comp SSet.{u} kanCollageFst = a ∧
      (kanCollageLift a b).comp SSet.{u} kanCollageSnd = b :=
  (kanCollageLift_exists a b).exists.choose_spec

private theorem kanCollageLift_eq {A : Type*} [EnrichedCategory SSet.{u} A]
    (a : EnrichedFunctor SSet.{u} A KanCat.{u}) (b : EnrichedFunctor SSet.{u} A KanInterval.{u})
    (g : EnrichedFunctor SSet.{u} A KanCollage.{u})
    (h₀ : g.comp SSet.{u} kanCollageFst = a) (h₁ : g.comp SSet.{u} kanCollageSnd = b) :
    kanCollageLift a b = g :=
  (kanCollageLift_exists a b).unique (kanCollageLift_spec a b) ⟨h₀, h₁⟩

private abbrev componentIntervalSimplex {n : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u + 1}).obj n) :=
  SimplicialThickening.functor (stdSimplex.objEquiv t).toOrderHom.uliftMap

/-- The covariant coherent-nerve cylinder of the literal Kan component labels. -/
def kanComponentLabelCylinder :
    CategoryTheory.SimplicialNerve KanCat.{u} ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      CategoryTheory.SimplicialNerve KanCat.{u} where
  app _ := ↾fun (a, t) ↦ (kanCollageLift a (componentIntervalSimplex t)).comp SSet.{u} kanComponentCollage
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, t⟩
    symm
    let k := SimplicialThickening.functor f.unop.toOrderHom.uliftMap
    change (k.comp SSet.{u} (kanCollageLift a (componentIntervalSimplex t))).comp SSet.{u}
        kanComponentCollage =
      (kanCollageLift (k.comp SSet.{u} a)
        (componentIntervalSimplex ((Δ[1] : SSet.{u + 1}).map f t))).comp SSet.{u} kanComponentCollage
    have ht : componentIntervalSimplex ((Δ[1] : SSet.{u + 1}).map f t) =
        k.comp SSet.{u} (componentIntervalSimplex t) := by
      rw [stdSimplex.map_apply, componentIntervalSimplex, Equiv.apply_symm_apply]
      exact SimplicialThickening.functor_comp f.unop.toOrderHom.uliftMap
        (stdSimplex.objEquiv t).toOrderHom.uliftMap
    rw [ht, kanCollageLift_eq _ _ (k.comp SSet.{u} (kanCollageLift a (componentIntervalSimplex t)))]
    · exact congrArg (k.comp SSet.{u}) (kanCollageLift_spec a (componentIntervalSimplex t)).1
    · exact congrArg (k.comp SSet.{u}) (kanCollageLift_spec a (componentIntervalSimplex t)).2

/-- The actual nerve map of `kanDiscreteComponents`, given by postcomposition in
Mathlib's large simplicial nerve. -/
def kanDiscreteComponentsNerve : CategoryTheory.SimplicialNerve KanCat.{u} ⟶
    CategoryTheory.SimplicialNerve KanCat.{u} where
  app _ := ↾fun a ↦ a.comp SSet.{u} kanDiscreteComponents
  naturality _ _ _ := rfl

/-- At the source endpoint the cylinder is the identity on the nerve of Kan complexes. -/
theorem kanComponentLabelCylinder_zero : ι₀ ≫ kanComponentLabelCylinder.{u} = 𝟙 _ := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  let t := (SSet.const (stdSimplex.obj₀Equiv.{u+1}.symm (0 : Fin 2))).app n a
  let i := SimplicialEnrichedCollage.sourceInclusion kanIdentity.{u}
  change (kanCollageLift a (componentIntervalSimplex t)).comp SSet.{u} kanComponentCollage = a
  rw [kanCollageLift_eq a (componentIntervalSimplex t) (a.comp SSet.{u} i)]
  · change a.comp SSet.{u} (i.comp SSet.{u} kanComponentCollage) = a
    rw [SimplicialEnrichedCollage.sourceInclusion_comp_desc]
    rfl
  · refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
    change (a.map x y ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = a.map x y
    simp
  · refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun _ _ ↦ ?_
    exact SimplicialEnrichedCollage.interval_hom_ext _ _

/-- At the target endpoint the cylinder is the full coherent nerve of the
discrete-components functor, not just its map on vertices. -/
theorem kanComponentLabelCylinder_one :
    ι₁ ≫ kanComponentLabelCylinder.{u} = kanDiscreteComponentsNerve := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro a
  let t := (SSet.const (stdSimplex.obj₀Equiv.{u+1}.symm (1 : Fin 2))).app n a
  let i := SimplicialEnrichedCollage.targetInclusion kanIdentity.{u}
  change (kanCollageLift a (componentIntervalSimplex t)).comp SSet.{u} kanComponentCollage =
    a.comp SSet.{u} kanDiscreteComponents
  rw [kanCollageLift_eq a (componentIntervalSimplex t) (a.comp SSet.{u} i)]
  · change a.comp SSet.{u} (i.comp SSet.{u} kanComponentCollage) = _
    rw [SimplicialEnrichedCollage.targetInclusion_comp_desc]
  · refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
    change (a.map x y ≫ 𝟙 _) ≫ 𝟙 _ ≫ 𝟙 _ = a.map x y
    simp
  · refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun _ _ ↦ ?_
    exact SimplicialEnrichedCollage.interval_hom_ext _ _

end

end HigherToposTheory
