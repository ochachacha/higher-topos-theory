module

public import HigherToposTheory.Chapter5.CompactDiagramShapes
public import HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
public import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter4.Necklaces

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private theorem diagramRestriction_eval {A B C : SSet.{u}} (i : A ⟶ B) (x : A _⦋0⦌) :
    (pre i).app C ≫ evalAtVertex x C = evalAtVertex (i.app _ x) C := by
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
    SSet.const_comp]
  rfl

/-- For targets with `κ`-filtered colimits, every diagram category in the
same universe admits them, computed at the actual vertices of the shape. -/
theorem HasKappaFilteredColimits.diagramCategory {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasKappaFilteredColimits C κ) (K : SSet.{u}) :
    HasKappaFilteredColimits ((ihom K).obj C) κ where
  quasicategory := by
    let : C.Quasicategory := hC.quasicategory
    exact quasicategory_ihom K C
  isRegular := hC.isRegular
  exists_colimit hI p := by
    let : C.Quasicategory := hC.quasicategory
    exact exists_colimitDiagram_functorSimplicialSet p (fun x ↦ hC.exists_colimit hI _)

/-- For a single indexing shape, colimits of its diagrams in the target suffice
to show that restriction preserves the supplied cone. -/
theorem isColimitDiagram_diagramRestriction {I A B C : SSet.{u}} [C.Quasicategory]
    (i : A ⟶ B) (c : simplicialRightCone I ⟶ (ihom B).obj C)
    (hc : IsColimitDiagram c) (hC : ∀ f : I ⟶ C,
      ∃ d : simplicialRightCone I ⟶ C, simplicialRightConeDiagram.app I ≫ d = f ∧
        IsColimitDiagram d) :
    IsColimitDiagram (c ≫ (pre i).app C) := by
  apply (isColimitDiagram_functorSimplicialSet_iff (c ≫ (pre i).app C) (fun x ↦ hC _)).2
  intro x
  let a : (ihom B).obj C ⟶ (ihom A).obj C := (pre i).app C
  let b : (ihom A).obj C ⟶ C := evalAtVertex x C
  let d : (ihom B).obj C ⟶ C := evalAtVertex (i.app _ x) C
  have h : (c ≫ a) ≫ b = c ≫ d :=
    (Category.assoc c a b).trans (congrArg (c ≫ ·) (diagramRestriction_eval i x))
  exact (congrArg (IsColimitDiagram (K := I)) h).mpr
    ((isColimitDiagram_functorSimplicialSet_iff c (fun x ↦ hC _)).1 hc (i.app _ x))

/-- Restricting along any map of diagram shapes preserves filtered colimit
cones, on the same original restriction functor. -/
theorem HasKappaFilteredColimits.isKappaContinuous_diagramRestriction {A B C : SSet.{u}}
    {κ : Cardinal.{v}} (hC : HasKappaFilteredColimits C κ) (i : A ⟶ B) :
    IsKappaContinuous ((pre i).app C) κ where
  domain := hC.diagramCategory B
  codomain := (hC.diagramCategory A).quasicategory
  preserves_colimit hI c hc := by
    let : C.Quasicategory := hC.quasicategory
    exact isColimitDiagram_diagramRestriction i c hc (hC.exists_colimit hI)

/-- The original vertexwise compactness statement on one simplicial shape. -/
abbrev DiagramCompactnessOn (C : SSet.{u}) (κ : Cardinal.{v}) (K : SSet.{u}) : Prop :=
  ∀ p : K ⟶ C, (∀ x : K _⦋0⦌, IsKappaCompact ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) ≫ p) κ) →
    IsKappaCompact (diagramPoint p) κ

/-- Compactness of diagrams is stable under the actual monomorphic
attachments used in the skeletal filtration. The three compactness
hypotheses apply to the three original restrictions. -/
theorem HasKappaFilteredColimits.diagramCompactnessOn_pushout {C A B E X : SSet.{u}}
    {κ : Cardinal.{v}} (hC : HasKappaFilteredColimits C κ)
    {f : A ⟶ B} {g : A ⟶ E} {i : B ⟶ X} {j : E ⟶ X}
    (sq : IsPushout f g i j) (hg : Mono g)
    (hA : DiagramCompactnessOn C κ A) (hB : DiagramCompactnessOn C κ B)
    (hE : DiagramCompactnessOn C κ E) : DiagramCompactnessOn C κ X := by
  let : C.Quasicategory := hC.quasicategory
  let : ((ihom X).obj C).Quasicategory := quasicategory_ihom X C
  let : ((ihom B).obj C).Quasicategory := quasicategory_ihom B C
  let : ((ihom E).obj C).Quasicategory := quasicategory_ihom E C
  let : ((ihom A).obj C).Quasicategory := quasicategory_ihom A C
  intro p hp
  let pb := (LeanFormalizations.Quasicategories.isPullback_pre_of_isPushout sq C).flip
  have hpb := IsJoyalHomotopyCartesian.of_isPullback pb (categoricalFibrations_diagramRestriction g)
  have hsq := (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback pb.toCommSq).1 hpb
  apply IsJoyalHomotopyPullback.isKappaCompact pb.toCommSq hsq
    (hC.isKappaContinuous_diagramRestriction g) (hC.isKappaContinuous_diagramRestriction f) (diagramPoint p)
  · rw [diagramPoint_pre]
    apply hE (j ≫ p)
    intro x
    rw [← Category.assoc]
    exact (congrArg (fun q ↦ IsKappaCompact (q ≫ p) κ) (SSet.const_comp x j)).mpr
      (hp (j.app _ x))
  · rw [diagramPoint_pre]
    apply hB (i ≫ p)
    intro x
    rw [← Category.assoc]
    exact (congrArg (fun q ↦ IsKappaCompact (q ≫ p) κ) (SSet.const_comp x i)).mpr
      (hp (i.app _ x))
  · rw [diagramPoint_pre, diagramPoint_pre]
    apply hA (f ≫ i ≫ p)
    intro x
    rw [← Category.assoc, ← Category.assoc]
    exact (congrArg (fun q ↦ IsKappaCompact (q ≫ p) κ) (SSet.const_comp x (f ≫ i))).mpr
      (hp ((f ≫ i).app _ x))


/-- An equivalence into a quasicategory with filtered colimits detects
compactness of the image of the original specified point. This is the
special case of the original homotopy-pullback test over two identities. -/
theorem isKappaCompact_of_equivalence {C D : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hD : HasKappaFilteredColimits D κ) (e : C ⟶ D)
    (he : categoricalEquivalences e) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (hx : IsKappaCompact (x ≫ e) κ) : IsKappaCompact x κ := by
  let : D.Quasicategory := hD.quasicategory
  let sq : CommSq e e (𝟙 D) (𝟙 D) := ⟨rfl⟩
  let gap := joyalPullbackGap sq (𝟙 D) (𝟙 D) (Category.id_comp _) (Category.id_comp _)
  let d : D ⟶ pullback (𝟙 D) (𝟙 D) := pullback.lift (𝟙 D) (𝟙 D) rfl
  let : IsIso (pullback.fst (𝟙 D) (𝟙 D)) := inferInstance
  have hd : d ≫ pullback.fst (𝟙 D) (𝟙 D) = 𝟙 D := pullback.lift_fst ..
  let : IsIso (d ≫ pullback.fst (𝟙 D) (𝟙 D)) := by rw [hd]; infer_instance
  let : IsIso d := IsIso.of_isIso_comp_right d (pullback.fst (𝟙 D) (𝟙 D))
  have hgap : gap = e ≫ d := by
    apply pullback.hom_ext
    · rw [show gap ≫ pullback.fst _ _ = e ≫ 𝟙 D from joyalPullbackGap_fst _ _ _ _ _,
        Category.assoc, hd]
    · rw [show gap ≫ pullback.snd _ _ = e ≫ 𝟙 D from joyalPullbackGap_snd _ _ _ _ _,
        Category.assoc, show d ≫ pullback.snd _ _ = 𝟙 D from pullback.lift_snd ..]
  have hgapWeak : categoricalEquivalences gap := by
    rw [hgap]
    exact categoricalEquivalences.comp_mem _ _ he (categoricalEquivalences.of_isIso _)
  have hcat : IsJoyalHomotopyCartesian e e (𝟙 D) (𝟙 D) :=
    ⟨sq, D, D, inferInstance, 𝟙 D, 𝟙 D, 𝟙 D, 𝟙 D,
      Category.id_comp _, Category.id_comp _, categoricalFibrations.of_isIso _,
      categoricalEquivalences.id_mem _, categoricalEquivalences.id_mem _,
      hgapWeak⟩
  have hpb := (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq).1 hcat
  apply IsJoyalHomotopyPullback.isKappaCompact sq hpb (IsKappaContinuous.id hD)
    (IsKappaContinuous.id hD) x hx hx
  rw [Category.comp_id]
  exact @hx

/-- A categorical equivalence of indexing shapes detects the compactness
of the original diagram via the actual restriction functor. -/
theorem HasKappaFilteredColimits.diagramCompactnessOn_of_categoricalEquivalence
    {A B C : SSet.{u}} {κ : Cardinal.{v}} (hC : HasKappaFilteredColimits C κ)
    {i : A ⟶ B} (hi : categoricalEquivalences i)
    (hA : DiagramCompactnessOn C κ A) : DiagramCompactnessOn C κ B := by
  let : C.Quasicategory := hC.quasicategory
  let : ((ihom B).obj C).Quasicategory := quasicategory_ihom B C
  intro p hp
  have h : categoricalEquivalences ((pre i).app C) :=
    (SSet.categoricalEquivalences_iff_pre i).1 hi C
  apply isKappaCompact_of_equivalence (hC.diagramCategory A) ((pre i).app C) h (diagramPoint p)
  rw [diagramPoint_pre]
  apply hA (i ≫ p)
  intro x
  rw [← Category.assoc, SSet.const_comp]
  exact hp (i.app _ x)

/-- The zero-dimensional singleton case compares with the original vertex
via the point cotensor isomorphism. -/
theorem HasKappaFilteredColimits.diagramCompactnessOn_point {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasKappaFilteredColimits C κ) : DiagramCompactnessOn C κ (Δ[0] : SSet.{u}) := by
  let : C.Quasicategory := hC.quasicategory
  let : ((ihom (Δ[0] : SSet.{u})).obj C).Quasicategory := quasicategory_ihom Δ[0] C
  intro p hp
  let e := LeanFormalizations.Quasicategories.pointCotensorNatIso.app C
  let x := stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  apply isKappaCompact_of_equivalence hC e.hom (categoricalEquivalences.of_isIso _) (diagramPoint p)
  have h := diagramPoint_eval p (𝟙 (Δ[0] : SSet.{u}))
  rw [pre_id, NatTrans.id_app, Category.id_comp, Category.id_comp] at h
  change IsKappaCompact (diagramPoint p ≫ LeanFormalizations.Quasicategories.pointCotensorNatIso.hom.app C) κ
  rw [h]
  have hx : (SSet.const x : (Δ[0] : SSet.{u}) ⟶ Δ[0]) = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hPoint : IsKappaCompact ((SSet.const x : Δ[0] ⟶ Δ[0]) ≫ p) κ := hp x
  rw [hx, Category.id_comp] at hPoint
  exact @hPoint


/-- A shape property holding for the point and the arrow holds for every simplex
if it is stable under monomorphic pushouts and categorical equivalences of shapes. -/
theorem diagramShape_induction_of_spine (P : SSet.{u} → Prop)
    (hEquiv : ∀ {A B : SSet.{u}} {i : A ⟶ B}, categoricalEquivalences i → P A → P B)
    (hPushout : ∀ {A B E X : SSet.{u}} {f : A ⟶ B} {g : A ⟶ E} {i : B ⟶ X} {j : E ⟶ X},
      IsPushout f g i j → Mono g → P A → P B → P E → P X)
    (hPoint : P (Δ[0] : SSet.{u})) (hArrow : P (Δ[1] : SSet.{u})) (n : ℕ) :
    P (Δ[n] : SSet.{u}) := by
  induction n with
  | zero => exact hPoint
  | succ n ih =>
    let e : (necklaceSubcomplex.{u} [1] : SSet.{u}) ≅ (Δ[1] : SSet.{u}) :=
      Subcomplex.eqToIso (necklaceSubcomplex_singleton 1) ≪≫ Subcomplex.topIso Δ[1]
    have hEdge := hEquiv (categoricalEquivalences.of_isIso e.inv) hArrow
    have hm : Mono (SSet.const (necklaceSubcomplexSrc [1]) : (Δ[0] : SSet.{u}) ⟶ _) :=
      ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact hEquiv (innerAnodyneExtensions_necklaceSubcomplex_ι (n :: [1])).categoricalEquivalence
      (hPushout (isPushout_necklaceSubcomplex_cons n [1]) hm hPoint ih hEdge)

/-- A proof for the walking arrow implies the simplex cases. -/
theorem HasKappaFilteredColimits.diagramCompactnessOn_simplex {C : SSet.{u}} {κ : Cardinal.{v}}
    (hC : HasKappaFilteredColimits C κ)
    (hArrow : DiagramCompactnessOn C κ (Δ[1] : SSet.{u})) (n : ℕ) :
    DiagramCompactnessOn C κ (Δ[n] : SSet.{u}) :=
  diagramShape_induction_of_spine (DiagramCompactnessOn C κ)
    hC.diagramCompactnessOn_of_categoricalEquivalence hC.diagramCompactnessOn_pushout
    hC.diagramCompactnessOn_point hArrow n

end
end HigherToposTheory
