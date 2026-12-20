module

public import HigherToposTheory.Chapter5.PrintedYoneda
public import HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter5.CorepresentableColimits
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
public import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import LeanFormalizations.Quasicategories.EnrichedEquivalence
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import all HigherToposTheory.Chapter4.PointedMappingFiberComparison
import all HigherToposTheory.Chapter1.EnrichedExponentialComparison
import HigherToposTheory.Chapter4.PointedColimitGeometricConverse
public import HigherToposTheory.Chapter5.IndAmbientCones

/-!
# Enlarging the universe of the values of a spaces-valued diagram
-/

/-! The pointed classifier proof generalizes the adjacent-universe construction
in `HigherToposTheory.Chapter5.YonedaValueUniverse`. The intermediate
enrichment has lifted object labels as well as lifted Hom simplicial sets, so
the bound on the original test shapes is independent of the new value universe.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open Functor.LaxMonoidal (ε μ)
open LeanFormalizations.Quasicategories hiding IsWeaklyContractible
open LeanFormalizations.Quasicategories.EnrichedEquivalence (congr_id congr_comp)
open scoped Simplicial

universe u w v

set_option linter.checkUnivs false

namespace HigherToposTheory.PresheafValueUniverse

noncomputable section

private abbrev L := SSet.uliftFunctor.{max (u + 1) w, u}
local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}
local instance (priority := 2000) : EnrichedCategory SSet.{v} SSet.{v} :=
  MonoidalClosed.enrichedCategorySelf SSet.{v}

private abbrev Comparison := simplicialULiftExpComparison.{u, max (u + 1) w}

private theorem comparison_comp (X Y Z : SSet.{u}) :
    (μ L ((ihom X).obj Y) ((ihom Y).obj Z) ≫ L.map (MonoidalClosed.comp X Y Z)) ≫ Comparison X Z =
      (Comparison X Y ⊗ₘ Comparison Y Z) ≫
        MonoidalClosed.comp (L.obj X) (L.obj Y) (L.obj Z) := by
  apply uncurry_injective
  rw [Category.assoc, uncurry_natural_left, uncurry_map_simplicialULiftExpComparison,
    uncurry_tensorHom_closedComp]
  conv_lhs => rw [comp_eq, uncurry_curry, compTranspose_eq]
  simp only [Functor.map_comp]
  rw [Functor.LaxMonoidal.associativity_inv_assoc, ← Functor.LaxMonoidal.μ_natural_left_assoc,
    ← comp_whiskerRight_assoc]
  simp only [simplicialULiftExpComparison, uncurry_curry]
  rfl

private theorem comparison_id (X : SSet.{u}) :
    (ε L ≫ L.map (MonoidalClosed.id X)) ≫ Comparison X X = MonoidalClosed.id (L.obj X) := by
  rw [← curry'_id, ← curry'_id]
  apply uncurry'_injective
  rw [uncurry'_curry', Category.assoc]
  change (ρ_ (L.obj X)).inv ≫ uncurry (ε L ≫ L.map (curry' (𝟙 X)) ≫ Comparison X X) = _
  rw [uncurry_natural_left, uncurry_map_simplicialULiftExpComparison,
    Functor.LaxMonoidal.right_unitality_inv_assoc, ← L.map_comp]
  change L.map (uncurry' (curry' (𝟙 X))) = _
  rw [uncurry'_curry', L.map_id]

private abbrev LiftedKanObjects := ULift.{w} KanCat.{u}

set_option maxHeartbeats 800000 in
private instance : EnrichedCategory SSet.{u} LiftedKanObjects.{u,w} where
  Hom X Y := X.down ⟶[SSet.{u}] Y.down
  id X := eId SSet.{u} X.down
  comp X Y Z := eComp SSet.{u} X.down Y.down Z.down
  id_comp X Y := e_id_comp SSet.{u} X.down Y.down
  comp_id X Y := e_comp_id SSet.{u} X.down Y.down
  assoc X Y Z T := e_assoc SSet.{u} X.down Y.down Z.down T.down

private abbrev Old := ForgetEnrichment SSet.{u} LiftedKanObjects.{u,w}
private abbrev U := SSet.uliftFunctor.{max (u + 1) w + 1, u + 1}
private abbrev M := SSet.uliftFunctor.{v+1,v}
private abbrev smallKan := simplicialEnrichmentULift.{u, max (u + 1) w} Old.{u,max (u+1) w}

set_option backward.isDefEq.respectTransparency false in
private def upKan : EnrichedFunctor SSet.{u} KanCat.{u} (Old.{u,max (u+1) w}) where
  obj x := ULift.up x
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} x y z ≫ (𝟙 _) = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} x y z
    simp

set_option backward.isDefEq.respectTransparency false in
private def downKan : EnrichedFunctor SSet.{u} (Old.{u,max (u+1) w}) KanCat.{u} where
  obj x := x.down
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{u} x.down y.down z.down ≫ (𝟙 _) =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} x.down y.down z.down
    simp

private theorem upDownKan : (upKan.{u,w}).comp SSet.{u} downKan = EnrichedFunctor.id SSet.{u} KanCat.{u} := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) ?_
  intro x y
  rfl

private theorem downUpKan : (downKan.{u,w}).comp SSet.{u} upKan =
    EnrichedFunctor.id SSet.{u} (Old.{u,max (u+1) w}) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) ?_
  intro x y
  rfl

set_option backward.isDefEq.respectTransparency false in
private def oldNerveIso : U.{u,w}.obj spaces.{u} ≅
    M.{max (u+1) w}.obj (@CategoryTheory.SimplicialNerve.{u,max (u+1) w} (Old.{u,max (u+1) w}) _ _) :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun a ↦ ULift.up (a.down.comp SSet.{u} upKan)
      invFun := fun a ↦ ULift.up (a.down.comp SSet.{u} downKan)
      left_inv := fun a ↦ by
        change ULift.up ((a.down.comp _ upKan).comp _ downKan) = a
        rw [EnrichedFunctor.comp_assoc, upDownKan]
        rfl
      right_inv := fun a ↦ by
        change ULift.up ((a.down.comp _ downKan).comp _ upKan) = a
        rw [EnrichedFunctor.comp_assoc, downUpKan]
        rfl }) (by
    intros
    apply ConcreteCategory.hom_ext
    intro x
    apply congrArg ULift.up
    exact EnrichedFunctor.comp_assoc _ _ _)

private abbrev originalKan (X : smallKan.{u,w}) : KanCat.{u} :=
  (show LiftedKanObjects.{u,max (u+1) w} from X).down

set_option backward.isDefEq.respectTransparency false in
private def rawKanLift :
    EnrichedFunctor SSet.{max (u + 1) w} ((smallKan.{u,w})) KanCat.{max (u + 1) w} where
  obj X := ⟨L.obj (originalKan X).obj, (kanComplex_ulift_iff (originalKan X).obj).2 (originalKan X).property⟩
  map X Y := Comparison (originalKan X).obj (originalKan Y).obj
  map_id X := comparison_id (originalKan X).obj
  map_comp X Y Z := comparison_comp (originalKan X).obj (originalKan Y).obj (originalKan Z).obj

private def liftedPointIso :
    rawKanLift.obj (ULift.up onePointSpace.{u} : smallKan.{u,w}) ≅ onePointSpace.{max (u + 1) w} := by
  refine ObjectProperty.isoMk (P := SSet.KanComplex.{max (u + 1) w}) (X := rawKanLift.obj (ULift.up onePointSpace.{u} : smallKan.{u,w}))
    (Y := onePointSpace.{max (u + 1) w}) ?_
  change L.obj onePointSpace.{u}.obj ≅ onePointSpace.{max (u + 1) w}.obj
  let e : ULift.{max (u + 1) w} PUnit.{u + 1} ≃ PUnit.{max (u + 1) w + 1} :=
    ⟨fun _ ↦ PUnit.unit, fun _ ↦ ULift.up PUnit.unit, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact NatIso.ofComponents (fun _ ↦ e.toIso) (fun _ ↦ rfl)

private def liftKanObj (X : (smallKan.{u,w})) : KanCat.{max (u+1) w} := by
  classical
  exact if X = (ULift.up onePointSpace.{u} : smallKan.{u,w}) then onePointSpace.{max (u + 1) w} else rawKanLift.obj X

private def liftKanObjIso (X : (smallKan.{u,w})) : rawKanLift.obj X ≅ liftKanObj X := by
  classical
  by_cases h : X = (ULift.up onePointSpace.{u} : smallKan.{u,w})
  · subst X
    refine liftedPointIso ≪≫ eqToIso ?_
    unfold liftKanObj
    split
    · rfl
    · rename_i h
      exact (h rfl).elim
  · exact eqToIso (by simp [liftKanObj, h])

set_option backward.isDefEq.respectTransparency false in
/-- Simplicial universe lift on Kan values, with the one-point space sent
to the chosen one-point space of the receiving classifier. -/
private def kanValueUniverseLift :
    EnrichedFunctor SSet.{max (u + 1) w} ((smallKan.{u,w})) KanCat.{max (u + 1) w} where
  obj := liftKanObj
  map X Y := rawKanLift.map X Y ≫ (Iso.eHomCongr _ (liftKanObjIso X) (liftKanObjIso Y)).hom
  map_id X := by
    rw [← Category.assoc, rawKanLift.map_id, congr_id]
  map_comp X Y Z := by
    rw [← Category.assoc, rawKanLift.map_comp, Category.assoc, congr_comp,
      tensorHom_comp_tensorHom_assoc]

/-- The Kan enrichment map is an isomorphism on every Hom. -/
private theorem kanValueUniverseLift_isIso_map
    (X Y : (smallKan.{u,w})) :
    IsIso (kanValueUniverseLift.map X Y) := by
  let : IsIso (rawKanLift.map X Y) := isIso_simplicialULiftExpComparison (originalKan X).obj (originalKan Y).obj
  change IsIso (rawKanLift.map X Y ≫ (Iso.eHomCongr _ (liftKanObjIso X) (liftKanObjIso Y)).hom)
  infer_instance

/-- Enlarge the universe of the Kan values of a diagram in the space classifier. -/
def spacesValueUniverseLift :
    (SSet.uliftFunctor.{max (u + 1) w + 1, u + 1}).obj spaces.{u} ⟶ spaces.{max (u + 1) w} :=
  oldNerveIso.{u,w}.hom ≫
    M.{max (u+1) w}.map
      (simplicialNerveEnrichmentULiftIso.{u, max (u + 1) w} (Old.{u,max (u+1) w})).inv ≫
      liftedSimplicialNerveMap kanValueUniverseLift

section PrescribedObjects

variable {V A B D : Type*} [Category V] [MonoidalCategory V]
  [EnrichedCategory V A] [EnrichedCategory V B] [EnrichedCategory V D]

/-- A fully faithful enriched functor detects and lifts enriched functors
once the source object labels are specified. -/
private theorem existsUnique_enrichedLift
    (J : EnrichedFunctor V A B) (hJ : ∀ x y, IsIso (J.map x y))
    (T : EnrichedFunctor V D B) (g : D → A) (hg : ∀ x, J.obj (g x) = T.obj x) :
    ∃! F : EnrichedFunctor V D A, F.obj = g ∧ F.comp V J = T := by
  obtain ⟨obj, map, mapId, mapComp⟩ := T
  have he : obj = J.obj ∘ g := (funext hg).symm
  subst obj
  let m (x y : D) := map x y ≫ inv (J.map (g x) (g y))
  have hm (x y : D) : m x y ≫ J.map (g x) (g y) = map x y := by
    simp [m]
  have mi (x : D) : eId V x ≫ m x x = eId V (g x) := by
    apply (cancel_mono (J.map (g x) (g x))).1
    rw [Category.assoc, hm, mapId, J.map_id]
    rfl
  have mc (x y z : D) : eComp V x y z ≫ m x z = (m x y ⊗ₘ m y z) ≫ eComp V (g x) (g y) (g z) := by
    apply (cancel_mono (J.map (g x) (g z))).1
    rw [Category.assoc, hm, mapComp, Category.assoc, J.map_comp, tensorHom_comp_tensorHom_assoc, hm, hm]
    rfl
  refine ⟨⟨g, m, mi, mc⟩, ⟨rfl, ?_⟩, ?_⟩
  · refine EnrichedFunctor.ext V (fun _ ↦ rfl) (fun x y ↦ ?_)
    exact (Category.comp_id _).trans (hm x y)
  · rintro ⟨obj, m', mi', mc'⟩ ⟨hobj, h⟩
    change obj = g at hobj
    subst obj
    have he := eq_of_heq (EnrichedFunctor.mk.inj h).2
    refine EnrichedFunctor.ext V (fun _ ↦ rfl) (fun x y ↦ ?_)
    rw [eqToHom_refl, Category.comp_id]
    exact (cancel_mono (J.map (g x) (g y))).1
      ((congrFun (congrFun he x) y).trans (hm x y).symm)

end PrescribedObjects

private abbrev liftedKanNerve := M.{max (u+1) w}.obj (simplicialNerveFunctor.obj (smallKan.{u,w}))
private abbrev j := liftedSimplicialNerveMap kanValueUniverseLift.{u,w}

private theorem enrichedLift_ext
    {D : SmallSimplicialCategory.{max (u + 1) w}} {F G : D ⟶ (smallKan.{u,w})}
    (ho : F.obj = G.obj) (hm : F.comp _ kanValueUniverseLift = G.comp _ kanValueUniverseLift) :
    F = G :=
  (existsUnique_enrichedLift kanValueUniverseLift kanValueUniverseLift_isIso_map
    (G.comp _ kanValueUniverseLift) G.obj (fun _ ↦ rfl)).unique ⟨ho, hm⟩ ⟨rfl, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem liftPointJoinSimplex {n : ℕ}
    (a : (Δ[0] : SSet.{max (u + 1) w + 1}) ⟶ liftedKanNerve.{u,w})
    (b : (Δ[n] : SSet.{max (u + 1) w + 1}) ⟶ liftedKanNerve.{u,w})
    (t : simplicialJoin (Δ[0] : SSet.{max (u + 1) w + 1}) Δ[n] ⟶ spaces.{max (u + 1) w})
    (ht₀ : simplicialJoinInl _ _ ≫ t = a ≫ j) (ht₁ : simplicialJoinInr _ _ ≫ t = b ≫ j) :
    ∃! s : simplicialJoin (Δ[0] : SSet.{max (u + 1) w + 1}) Δ[n] ⟶ liftedKanNerve.{u,w},
      simplicialJoinInl _ _ ≫ s = a ∧ simplicialJoinInr _ _ ≫ s = b ∧ s ≫ j = t := by
  let I := cosimplicialThickening.{max (u + 1) w}
  let e := simplicialJoinStdIso.{max (u + 1) w + 1} 0 n
  let l := AugmentedSimplexCategory.inl' ⦋0⦌ ⦋n⦌
  let r := AugmentedSimplexCategory.inr' ⦋0⦌ ⦋n⦌
  let T : EnrichedFunctor SSet.{max (u + 1) w} (I.obj ⦋0 + n + 1⦌) KanCat.{max (u+1) w} :=
    SSet.yonedaEquiv (e.inv ≫ t)
  let a₀ : I.obj ⦋0⦌ ⟶ (smallKan.{u,w}) := (SSet.yonedaEquiv a).down
  let b₀ : I.obj ⦋n⦌ ⟶ (smallKan.{u,w}) := (SSet.yonedaEquiv b).down
  have he₀ : SSet.stdSimplex.map l ≫ e.inv = simplicialJoinInl _ _ := by
    rw [← simplicialJoinStdIso_inl, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have he₁ : SSet.stdSimplex.map r ≫ e.inv = simplicialJoinInr _ _ := by
    rw [← simplicialJoinStdIso_inr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₀ : (I.map l).comp SSet.{max (u + 1) w} T = a₀.comp _ kanValueUniverseLift := by
    change (spaces.{max (u + 1) w}.map l.op) (SSet.yonedaEquiv (e.inv ≫ t)) = _
    refine (SSet.yonedaEquiv_naturality l _).trans ?_
    rw [← Category.assoc, he₀, ht₀, SSet.yonedaEquiv_comp]
    rfl
  have h₁ : (I.map r).comp SSet.{max (u + 1) w} T = b₀.comp _ kanValueUniverseLift := by
    change (spaces.{max (u + 1) w}.map r.op) (SSet.yonedaEquiv (e.inv ≫ t)) = _
    refine (SSet.yonedaEquiv_naturality r _).trans ?_
    rw [← Category.assoc, he₁, ht₁, SSet.yonedaEquiv_comp]
    rfl
  have hl (i : I.obj ⦋0⦌) : (I.map l).obj i = ⟨⟨0⟩⟩ := by
    obtain ⟨⟨i⟩⟩ := i
    change SimplicialThickening.mk (ULift.up (l.toOrderHom i)) = _
    congr 2
    have hi : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    subst i
    apply Fin.ext
    rw [AugmentedSimplexCategory.inl'_eval]
    rfl
  have hr (i : I.obj ⦋n⦌) : (I.map r).obj i = ⟨⟨i.as.down.succ.cast (by change n + 1 + 1 = 0 + n + 1 + 1; omega)⟩⟩ := by
    obtain ⟨⟨i⟩⟩ := i
    change SimplicialThickening.mk (ULift.up (r.toOrderHom i)) = _
    congr 2
    apply Fin.ext
    rw [AugmentedSimplexCategory.inr'_eval]
    change 1 + i.val = i.val + 1
    omega
  let g (i : I.obj ⦋0 + n + 1⦌) : (smallKan.{u,w}) :=
    Fin.cases (a₀.obj ⟨⟨0⟩⟩) (fun k ↦ b₀.obj ⟨⟨k.cast (by change 0 + n + 1 = n + 1; omega)⟩⟩) i.as.down
  have hg₀ (i : I.obj ⦋0⦌) : g ((I.map l).obj i) = a₀.obj i := by
    rw [hl]
    obtain ⟨⟨i⟩⟩ := i
    rw [Subsingleton.elim (α := Fin 1) i 0]
    rfl
  have hg₁ (i : I.obj ⦋n⦌) : g ((I.map r).obj i) = b₀.obj i := by
    rw [hr]
    rfl
  have cover (i : I.obj ⦋0 + n + 1⦌) :
      (∃ k, (I.map l).obj k = i) ∨ (∃ k, (I.map r).obj k = i) := by
    obtain ⟨⟨i⟩⟩ := i
    refine Fin.cases (Or.inl ⟨⟨⟨0⟩⟩, hl _⟩) (fun k ↦ Or.inr ⟨⟨⟨k.cast (by change 0 + n + 1 = n + 1; omega)⟩⟩, ?_⟩) i
    rw [hr]
    rfl
  have hg (i : I.obj ⦋0 + n + 1⦌) : kanValueUniverseLift.obj (g i) = T.obj i := by
    rcases cover i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [hg₀]
      exact (congrArg (fun F ↦ F.obj k) h₀).symm
    · rw [hg₁]
      exact (congrArg (fun F ↦ F.obj k) h₁).symm
  obtain ⟨F, ⟨hFobj, hF⟩, huniq⟩ :=
    existsUnique_enrichedLift kanValueUniverseLift kanValueUniverseLift_isIso_map T g hg
  let s : (Δ[0 + n + 1] : SSet.{max (u + 1) w + 1}) ⟶ liftedKanNerve.{u,w} :=
    SSet.yonedaEquiv.symm (ULift.up F)
  have hs : SSet.yonedaEquiv s = ULift.up F := Equiv.apply_symm_apply _ _
  have hleft : (I.map l) ≫ F = a₀ := by
    apply enrichedLift_ext
    · exact funext (fun i ↦ (congrFun hFobj _).trans (hg₀ i))
    · change ((I.map l).comp _ F).comp _ kanValueUniverseLift = _
      rw [EnrichedFunctor.comp_assoc, hF, h₀]
  have hright : (I.map r) ≫ F = b₀ := by
    apply enrichedLift_ext
    · exact funext (fun i ↦ (congrFun hFobj _).trans (hg₁ i))
    · change ((I.map r).comp _ F).comp _ kanValueUniverseLift = _
      rw [EnrichedFunctor.comp_assoc, hF, h₁]
  refine ⟨e.hom ≫ s, ⟨?_, ?_, ?_⟩, ?_⟩
  · apply SSet.yonedaEquiv.injective
    have w : simplicialJoinInl (Δ[0] : SSet.{max (u + 1) w + 1}) Δ[n] ≫ e.hom = SSet.stdSimplex.map l :=
      simplicialJoinStdIso_inl 0 n
    rw [← Category.assoc, w, ← SSet.yonedaEquiv_naturality, hs]
    exact congrArg ULift.up hleft
  · apply SSet.yonedaEquiv.injective
    have w : simplicialJoinInr (Δ[0] : SSet.{max (u + 1) w + 1}) Δ[n] ≫ e.hom = SSet.stdSimplex.map r :=
      simplicialJoinStdIso_inr 0 n
    rw [← Category.assoc, w, ← SSet.yonedaEquiv_naturality, hs]
    exact congrArg ULift.up hright
  · apply (cancel_epi e.inv).mp
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, hs]
    exact hF
  · rintro s' ⟨hs₀, hs₁, hs'⟩
    apply (cancel_epi e.inv).mp
    rw [Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective
    rw [hs]
    let F' : I.obj ⦋0 + n + 1⦌ ⟶ (smallKan.{u,w}) := (SSet.yonedaEquiv (e.inv ≫ s')).down
    have h'₀ : I.map l ≫ F' = a₀ := by
      change (liftedKanNerve.{u,w}.map l.op (SSet.yonedaEquiv (e.inv ≫ s'))).down = _
      have w := SSet.yonedaEquiv_naturality l (e.inv ≫ s')
      rw [← Category.assoc, he₀, hs₀] at w
      exact congrArg ULift.down w
    have h'₁ : I.map r ≫ F' = b₀ := by
      change (liftedKanNerve.{u,w}.map r.op (SSet.yonedaEquiv (e.inv ≫ s'))).down = _
      have w := SSet.yonedaEquiv_naturality r (e.inv ≫ s')
      rw [← Category.assoc, he₁, hs₁] at w
      exact congrArg ULift.down w
    have h' : F'.comp _ kanValueUniverseLift = T := by
      change j.app _ (SSet.yonedaEquiv (e.inv ≫ s')) = _
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hs']
    have ho : F'.obj = g := by
      funext i
      rcases cover i with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact (congrArg (fun F : _ ⟶ (smallKan.{u,w}) ↦ F.obj k) h'₀).trans (hg₀ k).symm
      · exact (congrArg (fun F : _ ⟶ (smallKan.{u,w}) ↦ F.obj k) h'₁).trans (hg₁ k).symm
    exact congrArg ULift.up (huniq F' ⟨ho, h'⟩)

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_joinExtensions_j (a : (Δ[0] : SSet.{max (u + 1) w + 1}) ⟶ liftedKanNerve.{u,w}) :
    IsPullback (joinExtensionsPostcomp a j) (joinExtensionsProjection a)
      (joinExtensionsProjection (a ≫ j)) j := by
  apply IsPullback.of_forall_isPullback_app
  rintro ⟨⟨n⟩⟩
  apply (Types.isPullback_iff _ _ _ _).2
  refine ⟨congrArg (fun f : joinExtensions a ⟶ spaces.{max (u + 1) w} ↦ f.app (op ⦋n⦌))
    (joinExtensionsPostcomp_projection a j), ?_, ?_⟩
  · rintro x y ⟨h₀, h₁⟩
    let b := simplicialJoinInr (Δ[0] : SSet.{max (u + 1) w + 1}) Δ[n] ≫ x.right
    have h : y.right ≫ j = x.right ≫ j := congrArg (fun f : (joinExtensions (a ≫ j)).obj (op ⦋n⦌) ↦ f.right) h₀.symm
    have hb : simplicialJoinInr (Δ[0] : SSet.{max (u + 1) w + 1}) Δ[n] ≫ y.right = b :=
      SSet.yonedaEquiv.injective h₁.symm
    obtain ⟨_, _, huniq⟩ := liftPointJoinSimplex a b (x.right ≫ j)
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ j) (Under.w x))) (Category.assoc _ _ _).symm
    exact Under.UnderMorphism.ext
      ((huniq x.right ⟨Under.w x, rfl, rfl⟩).trans (huniq y.right ⟨Under.w y, hb, h⟩).symm)
  · intro t b hb
    let b' : (Δ[n] : SSet.{max (u + 1) w + 1}) ⟶ liftedKanNerve.{u,w} := SSet.yonedaEquiv.symm b
    have ht : simplicialJoinInr (Δ[0] : SSet.{max (u + 1) w + 1}) Δ[n] ≫ t.right = b' ≫ j := by
      apply SSet.yonedaEquiv.injective
      change (joinExtensionsProjection (a ≫ j)).app (op ⦋n⦌) t = SSet.yonedaEquiv (b' ≫ j)
      rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv b' = b from Equiv.apply_symm_apply _ _]
      exact hb
    obtain ⟨s, ⟨hs₀, hs₁, hs₂⟩, _⟩ := liftPointJoinSimplex a b' t.right (Under.w t) ht
    refine ⟨Under.homMk s hs₀, Under.UnderMorphism.ext hs₂, ?_⟩
    change SSet.yonedaEquiv (simplicialJoinInr (Δ[0] : SSet.{max (u + 1) w + 1}) Δ[n] ≫ s) = b
    exact (congrArg SSet.yonedaEquiv hs₁).trans (Equiv.apply_symm_apply _ _)

open scoped CategoryTheory.Prod

private abbrev liftPoint := uliftStdIso.{u + 1, max (u + 1) w + 1} ⦋0⦌
private abbrev liftNerveIso :=
  oldNerveIso.{u,w} ≪≫ M.{max (u+1) w}.mapIso
    (simplicialNerveEnrichmentULiftIso.{u, max (u + 1) w} (Old.{u,max (u+1) w})).symm

private abbrev classifierPoint : (Δ[0] : SSet.{max (u + 1) w + 1}) ⟶ liftedKanNerve.{u,w} :=
  (liftPoint.inv ≫ U.map onePointSpaceVertex.{u}) ≫ liftNerveIso.hom

set_option backward.isDefEq.respectTransparency false in
private theorem classifierPoint_j : classifierPoint.{u,w} ≫ j = onePointSpaceVertex.{max (u + 1) w} := by
  apply SSet.yonedaEquiv.injective
  apply (simplicialNerveVertexEquiv KanCat.{max (u+1) w}).injective
  simp only [Category.assoc, SSet.yonedaEquiv_comp, EnrichedOver.yonedaEquiv_nervePoint]
  let e := simplicialNerveEnrichmentULiftIso.{u,max (u+1) w} (Old.{u,max (u+1) w})
  let x := e.inv.app (op ⦋0⦌) ((oldNerveIso.{u,w}.hom.app (op ⦋0⦌) (ULift.up (spaces.ofKan onePointSpace.{u}))).down)
  have hx : coherentNerveVertexEquiv (smallKan.{u,w}) x = (ULift.up onePointSpace.{u} : smallKan.{u,w}) := by
    rw [← simplicialNerveEnrichmentULiftIso_vertex (Old.{u,max (u+1) w}) x]
    change simplicialNerveVertexEquiv (Old.{u,max (u+1) w}) (e.hom.app (op ⦋0⦌) (e.inv.app (op ⦋0⦌) _)) = _
    rw [Iso.inv_hom_id_app_apply]
    rfl
  change kanValueUniverseLift.obj (x.obj ⟨⟨0⟩⟩) = onePointSpace.{max (u + 1) w}
  rw [← coherentNerveVertexEquiv_eval x, hx]
  exact ite_eq_left (Eq.refl (ULift.up onePointSpace.{u} : smallKan.{u,w}))

/-- The classifier enlargement sends the specified point to the specified
point, after identifying the lifted standard simplex with the standard one. -/
theorem spacesValueUniverseLift_point :
    (uliftStdIso.{u + 1, max (u + 1) w + 1} ⦋0⦌).inv ≫
      (SSet.uliftFunctor.{max (u + 1) w + 1, u + 1}).map onePointSpaceVertex.{u} ≫
        spacesValueUniverseLift = onePointSpaceVertex.{max (u + 1) w} :=
  by
    change liftPoint.inv ≫ U.map onePointSpaceVertex.{u} ≫ liftNerveIso.hom ≫ j = _
    simpa only [classifierPoint, Category.assoc] using classifierPoint_j.{u,w}

set_option backward.isDefEq.respectTransparency false in
private theorem uliftJoinExtensionsIso_projection {K X : SSet.{u + 1}} (p : K ⟶ X) :
    (uliftJoinExtensionsIso.{u + 1, max (u + 1) w + 1} p).hom ≫ joinExtensionsProjection (U.map p) =
      U.map (joinExtensionsProjection p) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  let e := uliftJoinStdIso.{u + 1, max (u + 1) w + 1} K d.unop
  let T := SSet.stdSimplex.{u + 1}.obj d.unop
  let δ := uliftStdIso.{u + 1, max (u + 1) w + 1} d.unop
  have h : U.map (simplicialJoinInr K T) ≫ e.hom =
      δ.hom ≫ simplicialJoinInr (U.obj K) (SSet.stdSimplex.obj d.unop) := by
    change U.map (simplicialJoinInr K T) ≫
      ((uliftJoinIso.{u + 1, max (u + 1) w + 1} K T).hom ≫ simplicialJoinBifunctor.map ((𝟙 _) ×ₘ δ.hom)) = _
    rw [← Category.assoc]
    exact (congrArg (fun f ↦ f ≫ simplicialJoinBifunctor.map (𝟙 _ ×ₘ δ.hom))
      (uliftJoinIso_inr.{u + 1, max (u + 1) w + 1} K T)).trans
      (simplicialJoinInr_naturality (𝟙 _) δ.hom)
  change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ e.inv ≫ U.map s.down.right) = _
  have h' : simplicialJoinInr _ _ ≫ e.inv = δ.inv ≫ U.map (simplicialJoinInr K T) := by
    rw [← cancel_mono e.hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Category.assoc, h, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, h', Category.assoc, ← U.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def reindexJoinIso {A B X : SSet.{v}} (e : A ≅ B) (p : B ⟶ X) :
    joinExtensions p ≅ joinExtensions (e.hom ≫ p) := by
  let f := joinExtensionsRestrict e.hom p
  have : IsIso f := by
    apply (NatTrans.isIso_iff_isIso_app _).2
    intro d
    apply (CategoryTheory.isIso_iff_bijective _).2
    let T := SSet.stdSimplex.{v}.obj d.unop
    let k := simplicialJoinBifunctor.mapIso (e.prod (Iso.refl T))
    refine ⟨?_, ?_⟩
    · intro x y h
      have h' : k.hom ≫ x.right = k.hom ≫ y.right :=
        congrArg (fun z : (joinExtensions (e.hom ≫ p)).obj d ↦ z.right) h
      exact Under.UnderMorphism.ext ((cancel_epi k.hom).mp h')
    · intro y
      have hy : simplicialJoinInl B T ≫ k.inv ≫ y.right = p := by
        rw [← Category.assoc, show simplicialJoinInl B T ≫ k.inv =
          e.inv ≫ simplicialJoinInl A T from simplicialJoinInl_naturality _ _,
          Category.assoc, show simplicialJoinInl A T ≫ y.right = e.hom ≫ p from Under.w y,
          Iso.inv_hom_id_assoc]
      refine ⟨Under.homMk (k.inv ≫ y.right) hy, Under.UnderMorphism.ext ?_⟩
      exact k.hom_inv_id_assoc y.right
  exact asIso f

private def postcompJoinIso {A X Y : SSet.{v}} (p : A ⟶ X) (e : X ≅ Y) :
    joinExtensions p ≅ joinExtensions (p ≫ e.hom) :=
  (joinExtensionsArrow A ⋙ Arrow.leftFunc).mapIso
    (Under.isoMk (f := Under.mk p) (g := Under.mk (p ≫ e.hom)) e rfl)

private abbrev liftedSmallPoint := U.map onePointSpaceVertex.{u}

set_option backward.isDefEq.respectTransparency false in
private def pointedSliceLiftIso :
    U.{u,w}.obj (simplicialUndercategory onePointSpaceVertex.{u}) ≅ joinExtensions classifierPoint.{u,w} :=
  U.{u,w}.mapIso (simplicialUndercategoryIsoShared onePointSpaceVertex.{u}) ≪≫
    uliftJoinExtensionsIso.{u+1,max (u+1) w+1} onePointSpaceVertex.{u} ≪≫
    reindexJoinIso liftPoint.{u,w}.symm liftedSmallPoint.{u,w} ≪≫
    postcompJoinIso (liftPoint.{u,w}.inv ≫ liftedSmallPoint.{u,w}) liftNerveIso.{u,w}

set_option backward.isDefEq.respectTransparency false in
private theorem pointedSliceLiftIso_projection :
    pointedSliceLiftIso.{u,w}.hom ≫ joinExtensionsProjection classifierPoint.{u,w} =
      U.{u,w}.map pointedSpacesProjection.{u} ≫ liftNerveIso.{u,w}.hom := by
  simp only [pointedSliceLiftIso, Iso.trans_hom, Category.assoc, Functor.mapIso_hom]
  change U.map (simplicialUndercategoryIsoShared onePointSpaceVertex.{u}).hom ≫
    (uliftJoinExtensionsIso.{u + 1, max (u + 1) w + 1} onePointSpaceVertex.{u}).hom ≫
      joinExtensionsRestrict liftPoint.{u,w}.inv liftedSmallPoint.{u,w} ≫
        joinExtensionsPostcomp (liftPoint.{u,w}.inv ≫ liftedSmallPoint.{u,w}) liftNerveIso.{u,w}.hom ≫
          joinExtensionsProjection classifierPoint.{u,w} = _
  have w := joinExtensionsPostcomp_projection (liftPoint.{u,w}.inv ≫ liftedSmallPoint.{u,w}) liftNerveIso.{u,w}.hom
  change _ ≫ joinExtensionsProjection classifierPoint.{u,w} = _ at w
  rw [w, ← Category.assoc
    (joinExtensionsRestrict liftPoint.{u,w}.inv liftedSmallPoint.{u,w}), joinExtensionsRestrict_projection,
    ← Category.assoc (uliftJoinExtensionsIso onePointSpaceVertex.{u}).hom,
    uliftJoinExtensionsIso_projection, ← U.map_comp_assoc, simplicialUndercategoryIsoShared_projection]
  rfl

private def largerPointedSliceIso :
    joinExtensions (classifierPoint.{u,w} ≫ j) ≅ simplicialUndercategory onePointSpaceVertex.{max (u + 1) w} :=
  eqToIso (congrArg joinExtensions classifierPoint_j) ≪≫ (simplicialUndercategoryIsoShared _).symm

private theorem eqToIso_joinExtensions_projection {A X : SSet.{v}}
    {p q : A ⟶ X} (h : p = q) :
    (eqToIso (congrArg joinExtensions h)).hom ≫ joinExtensionsProjection q =
      joinExtensionsProjection p := by
  subst q
  simp

private theorem largerPointedSliceIso_projection :
    largerPointedSliceIso.{u,w}.hom ≫ pointedSpacesProjection.{max (u + 1) w} =
      joinExtensionsProjection (classifierPoint.{u,w} ≫ j) := by
  simp only [largerPointedSliceIso, Iso.trans_hom, Category.assoc, Iso.symm_hom]
  have h : (simplicialUndercategoryIsoShared onePointSpaceVertex.{max (u + 1) w}).inv ≫
      pointedSpacesProjection.{max (u + 1) w} = joinExtensionsProjection onePointSpaceVertex.{max (u + 1) w} := by
    change _ ≫ simplicialUndercategoryProjection onePointSpaceVertex.{max (u + 1) w} = _
    rw [← simplicialUndercategoryIsoShared_projection, Iso.inv_hom_id_assoc]
  rw [h]
  exact eqToIso_joinExtensions_projection classifierPoint_j

private theorem isPullback_pointedSpacesValueUniverseLift :
    IsPullback
      (pointedSliceLiftIso.{u,w}.hom ≫ joinExtensionsPostcomp classifierPoint.{u,w} j ≫
        largerPointedSliceIso.{u,w}.hom)
      ((SSet.uliftFunctor.{max (u + 1) w + 1, u + 1}).map pointedSpacesProjection.{u})
      pointedSpacesProjection.{max (u + 1) w} spacesValueUniverseLift.{u,w} := by
  apply (isPullback_joinExtensions_j classifierPoint.{u,w}).of_iso
    pointedSliceLiftIso.symm largerPointedSliceIso liftNerveIso.symm (Iso.refl _)
  · simp
  · have h := congrArg (fun f ↦ pointedSliceLiftIso.inv ≫ f ≫ liftNerveIso.inv)
      pointedSliceLiftIso_projection.{u,w}
    simpa [Category.assoc] using h
  · rw [largerPointedSliceIso_projection, Iso.refl_hom, Category.comp_id]
  · simp [spacesValueUniverseLift]

/-- Pulling back the larger pointed classifier along the enlarged diagram
gives the simplicial universe lift of the original literal pointed pullback,
over the lifted index. -/
def pointedSpacesValueUniverseLiftPullbackIso {K : SSet.{u + 1}} (b : K ⟶ spaces.{u}) :
    Over.mk ((SSet.uliftFunctor.{max (u + 1) w + 1, u + 1}).map (pullback.snd pointedSpacesProjection b)) ≅
      Over.mk (pullback.snd pointedSpacesProjection
        ((SSet.uliftFunctor.{max (u + 1) w + 1, u + 1}).map b ≫ spacesValueUniverseLift)) := by
  let : PreservesLimitsOfShape WalkingCospan U.{u,w} := by
    unfold U SSet.uliftFunctor
    infer_instance
  let sq := ((IsPullback.of_hasPullback pointedSpacesProjection b).map U).paste_horiz
    isPullback_pointedSpacesValueUniverseLift
  exact Over.isoMk sq.isoPullback sq.isoPullback_hom_snd


set_option backward.isDefEq.respectTransparency false in
/-- Enlargement preserves a given small colimit cone, with its original
lifted indexing inclusion and the given apex. -/
theorem isColimitDiagram_liftCone_valueUniverseLift
    {K : SSet.{u+1}} [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ spaces.{u})
    (hq : IsColimitDiagram q) :
    IsColimitDiagram
      (IndAmbient.liftCone.{u+1,max (u+1) w+1} q ≫ spacesValueUniverseLift.{u,w}) := by
  let F := U.{u,w}
  let j := simplicialRightConeDiagram.app K
  let j' := simplicialRightConeDiagram.app (F.obj K)
  let a := uliftJoinStdIso.{u+1,max (u+1) w+1} K ⦋0⦌
  let q' := IndAmbient.liftCone.{u+1,max (u+1) w+1} q ≫ spacesValueUniverseLift.{u,w}
  let : PreservesLimitsOfShape WalkingCospan F := by
    unfold F U SSet.uliftFunctor
    infer_instance
  have hq' : F.map q ≫ spacesValueUniverseLift.{u,w} = a.hom ≫ q' := by
    change F.map q ≫ spacesValueUniverseLift.{u,w} =
      a.hom ≫ ((a.inv ≫ F.map q) ≫ spacesValueUniverseLift.{u,w})
    rw [Category.assoc, a.hom_inv_id_assoc]
  let p := pointedSliceLiftIso.{u,w}.hom ≫ joinExtensionsPostcomp classifierPoint.{u,w} PresheafValueUniverse.j ≫
    largerPointedSliceIso.{u,w}.hom
  let h₀ : IsPullback (F.map (pullback.fst pointedSpacesProjection.{u} q) ≫ p)
      (F.map (pullback.snd pointedSpacesProjection.{u} q) ≫ a.hom)
      pointedSpacesProjection.{max (u+1) w} q' :=
    (((IsPullback.of_hasPullback pointedSpacesProjection.{u} q).map F).paste_horiz
      isPullback_pointedSpacesValueUniverseLift.{u,w}).of_iso
      (Iso.refl _) (Iso.refl _) a (Iso.refl (spaces.{max (u+1) w}))
      (Category.comp_id _)
      (Category.id_comp _).symm
      (by simp)
      (by simpa only [Iso.refl_hom, Category.comp_id] using hq')
  have hs : F.map (pullback.snd pointedSpacesProjection.{u} q) ≫ a.hom =
      h₀.isoPullback.hom ≫ pullback.snd pointedSpacesProjection.{max (u+1) w} q' :=
    h₀.isoPullback_hom_snd.symm
  have hj : F.map j ≫ a.hom = (Iso.refl (F.obj K)).hom ≫ j' :=
    (uliftJoinStdIso_inl K ⦋0⦌).trans (Category.id_comp j').symm
  let h₁ := ((IsPullback.of_hasPullback (pullback.snd pointedSpacesProjection.{u} q) j).map F).of_iso
    (Iso.refl _) h₀.isoPullback (Iso.refl (F.obj K)) a (Category.id_comp _).symm
    (Category.id_comp _).symm hs hj
  have he : simplicialGeometricWeakEquivalences
      (h₁.isoPullback.hom ≫ pullback.fst (pullback.snd pointedSpacesProjection.{max (u+1) w} q') j') := by
    rw [h₁.isoPullback_hom_fst]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
        (geometric_pointedBaseInclusion_of_isColimitDiagram q hq))
      (simplicialGeometricWeakEquivalences.of_isIso _)
  exact isColimitDiagram_of_geometric_pointedBaseInclusion q'
    ((simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso _ _).1 he)

end

end HigherToposTheory.PresheafValueUniverse
