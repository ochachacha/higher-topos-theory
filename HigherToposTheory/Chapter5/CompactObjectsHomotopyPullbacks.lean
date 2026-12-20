module

public import HigherToposTheory.Chapter5.ColimitsHomotopyPullbacks
public import HigherToposTheory.Chapter5.FilteredHomotopyPullbackColimits
public import HigherToposTheory.Chapter5.JoyalHomotopyPullbacks
public import HigherToposTheory.Chapter5.KappaContinuity
public import HigherToposTheory.Chapter2.UndercategoryLeftFibration
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter4.CofinalPointedColimits
import HigherToposTheory.Chapter4.SmoothMaps
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter2.SliceEquivalences
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers

/-!
# Filtered colimits and compact objects in Joyal homotopy pullbacks

[HTT Lemma 5.4.5.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=455)
(April 9, 2017, printed pp. 437–438). Colimit existence and preservation follow
from the corresponding assertions on the original undercategories.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial
set_option autoImplicit false

universe u v w

namespace HigherToposTheory

variable {P A B S : SSet.{u}} {a : P ⟶ A} {b : P ⟶ B}
  {p : A ⟶ S} {q : B ⟶ S} {κ : Cardinal.{v}}

/-- The original apex admits small `κ`-filtered colimits and the two original
projections preserve them. The cardinal has an independent universe. -/
theorem IsJoyalHomotopyPullback.kappaContinuous_projections [P.Quasicategory]
    (sq : CommSq a b p q) (h : IsJoyalHomotopyPullback sq)
    (hp : IsKappaContinuous p κ) (hq : IsKappaContinuous q κ) :
    IsKappaContinuous a κ ∧ IsKappaContinuous b κ := by
  let : A.Quasicategory := hp.domain.quasicategory
  let : B.Quasicategory := hq.domain.quasicategory
  let : S.Quasicategory := hp.codomain
  have hcart := (isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq).2 h
  have colimits {K : SSet.{u}} (hK : IsKappaFiltered K κ) (f : K ⟶ P) :=
    hcart.colimitDiagrams (hp.domain.exists_colimit hK) (hq.domain.exists_colimit hK)
      (hp.preserves_colimit hK) (hq.preserves_colimit hK) f
  let apex : HasKappaFilteredColimits P κ :=
    ⟨inferInstance, hp.domain.isRegular, fun hK f ↦ (colimits hK f).2⟩
  have projects {K : SSet.{u}} (hK : IsKappaFiltered K κ)
      (c : simplicialRightCone K ⟶ P) (hc : IsColimitDiagram c) :
      IsColimitDiagram (c ≫ a) ∧ IsColimitDiagram (c ≫ b) :=
    ((colimits hK (simplicialRightConeDiagram.app K ≫ c)).1 c rfl).1 hc
  exact ⟨⟨apex, inferInstance, fun hK c hc ↦ (projects hK c hc).1⟩,
    ⟨apex, inferInstance, fun hK c hc ↦ (projects hK c hc).2⟩⟩

/-- Clause (1) of HTT Lemma 5.4.5.7 for the actual Joyal homotopy pullback. -/
theorem IsJoyalHomotopyPullback.hasKappaFilteredColimits [P.Quasicategory]
    (sq : CommSq a b p q) (h : IsJoyalHomotopyPullback sq)
    (hp : IsKappaContinuous p κ) (hq : IsKappaContinuous q κ) :
    HasKappaFilteredColimits P κ :=
  (h.kappaContinuous_projections sq hp hq).1.domain

/-- The colimit argument for a diagram whose simplices are in a smaller
universe than the ambient square. The input shape is filtered before lifting,
and the original ambient categories and projections are used without lifting
or replacing them. -/
theorem IsJoyalHomotopyPullback.colimitDiagrams_ulift
    {X Y Z W : SSet.{max u w}} [X.Quasicategory] [Y.Quasicategory] [Z.Quasicategory]
    [W.Quasicategory] {l : X ⟶ Y} {r : X ⟶ Z} {s : Y ⟶ W} {t : Z ⟶ W}
    (sq : CommSq l r s t) (h : IsJoyalHomotopyPullback sq)
    {K : SSet.{w}} {κ₀ : Cardinal.{v}} (hK : IsKappaFiltered K κ₀)
    (hY : ∀ {J : SSet.{w}}, IsKappaFiltered J κ₀ →
      ∀ f : SSet.uliftFunctor.{u, w}.obj J ⟶ Y,
        ∃ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj J) ⟶ Y,
          simplicialRightConeDiagram.app _ ≫ c = f ∧ IsColimitDiagram c)
    (hZ : ∀ {J : SSet.{w}}, IsKappaFiltered J κ₀ →
      ∀ f : SSet.uliftFunctor.{u, w}.obj J ⟶ Z,
        ∃ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj J) ⟶ Z,
          simplicialRightConeDiagram.app _ ≫ c = f ∧ IsColimitDiagram c)
    (hs : ∀ {J : SSet.{w}}, IsKappaFiltered J κ₀ →
      ∀ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj J) ⟶ Y,
        IsColimitDiagram c → IsColimitDiagram (c ≫ s))
    (ht : ∀ {J : SSet.{w}}, IsKappaFiltered J κ₀ →
      ∀ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj J) ⟶ Z,
        IsColimitDiagram c → IsColimitDiagram (c ≫ t))
    (f : SSet.uliftFunctor.{u, w}.obj K ⟶ X) :
    (∀ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj K) ⟶ X,
      simplicialRightConeDiagram.app _ ≫ c = f →
        (IsColimitDiagram c ↔ IsColimitDiagram (c ≫ l) ∧ IsColimitDiagram (c ≫ r))) ∧
    ∃ c : simplicialRightCone (SSet.uliftFunctor.{u, w}.obj K) ⟶ X,
      simplicialRightConeDiagram.app _ ≫ c = f ∧ IsColimitDiagram c :=
  ((isJoyalHomotopyCartesian_iff_isJoyalHomotopyPullback sq).2 h).colimitDiagrams
    (hY hK) (hZ hK) (hs hK) (ht hK) f

section MappingDiagrams

variable {C D T : SSet.{u}}

/-- The pullback of the point undercategory along a diagram. Taking the base
to be a right cone gives the left fibration in the proof of HTT 5.4.5.7. -/
abbrev corepresentingLeftFibration (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) : Over T :=
  Over.mk (pullback.snd (simplicialUndercategoryProjection x) c)

theorem isLeftFibration_corepresentingLeftFibration [C.Quasicategory]
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) :
    IsLeftFibration (corepresentingLeftFibration x c).hom :=
  (isLeftFibration_iff_leftFibrations _).2
    (LeanFormalizations.Quasicategories.leftFibrations.pullback_snd _ _
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection x)))

/-- Postcomposition of the point undercategory induces a map of the actual
left fibrations over the same diagram shape. -/
def corepresentingLeftFibrationMap (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    corepresentingLeftFibration x c ⟶ corepresentingLeftFibration y d :=
  Over.homMk
    (pullback.map _ _ _ _ (simplicialUndercategoryPostcompTo x f hx) (𝟙 T) f
      (simplicialUndercategoryPostcompTo_projection x f hx).symm
      (by simpa only [Category.id_comp] using hc))
    (by simp [corepresentingLeftFibration])

@[reassoc (attr := simp)]
theorem corepresentingLeftFibrationMap_fst (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    (corepresentingLeftFibrationMap f hx hc).left ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ simplicialUndercategoryPostcompTo x f hx := by
  change pullback.map _ _ _ _ _ (𝟙 T) f
    (simplicialUndercategoryPostcompTo_projection x f hx).symm
    (by simpa only [Category.id_comp] using hc) ≫ pullback.fst _ _ = _
  exact pullback.lift_fst _ _ _

/-- The map of mapping diagrams still lies over the identity on the given base. -/
@[reassoc (attr := simp)]
theorem corepresentingLeftFibrationMap_snd (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    (corepresentingLeftFibrationMap f hx hc).left ≫
      (corepresentingLeftFibration y d).hom = (corepresentingLeftFibration x c).hom :=
  Over.w _

/-- Comparing two ambient quasicategories by a categorical equivalence induces
a categorical equivalence of the original pullbacks of the point slices. -/
theorem categoricalEquivalences_corepresentingLeftFibrationMap
    [C.Quasicategory] [D.Quasicategory] [T.Quasicategory] {f : C ⟶ D}
    (hf : categoricalEquivalences f)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    categoricalEquivalences (corepresentingLeftFibrationMap f hx hc).left := by
  have isofibration {U V : SSet.{u}} {r : U ⟶ V} (hr : IsLeftFibration r) :
      quasicategoryIsofibrations r := by
    let h := (isLeftFibration_iff_leftFibrations r).1 hr
    exact (quasicategoryIsofibrations_iff r).2
      ⟨⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _ h⟩,
        LeanFormalizations.Quasicategories.leftAnodyneExtensions_coherentSource r h⟩
  have hs : categoricalEquivalences (simplicialUndercategoryPostcompTo x f hx) := by
    subst y
    exact categoricalEquivalences_simplicialUndercategoryChange x f hf
  exact categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback (simplicialUndercategoryProjection x) c).flip
    (IsPullback.of_hasPullback (simplicialUndercategoryProjection y) d).flip
    (isofibration (isLeftFibration_simplicialUndercategoryProjection x))
    (isofibration (isLeftFibration_simplicialUndercategoryProjection y))
    (hc.trans (Category.id_comp d).symm)
    (simplicialUndercategoryPostcompTo_projection x f hx).symm
    (categoricalEquivalences.id_mem T) hf hs (by
      rw [Category.comp_id]
      exact corepresentingLeftFibrationMap_snd f hx hc)
    (corepresentingLeftFibrationMap_fst f hx hc)

/-- An inner fibration induces a left fibration on the corepresenting
diagrams over a fixed base. The relative slice comparison is taken with
respect to the inclusion of the empty diagram into the given point. -/
theorem isLeftFibration_corepresentingLeftFibrationMap
    (f : C ⟶ D) [InnerFibration f] (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) :
    IsLeftFibration (corepresentingLeftFibrationMap f (x := x) (c := c) rfl rfl).left := by
  let k := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  let : Mono k := inferInstanceAs (Mono (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι)
  let U := simplicialUndercategoryProjection (k ≫ x)
  let V := simplicialUndercategoryProjection (k ≫ x ≫ f)
  let : IsIso U := isIso_simplicialUndercategoryProjection_of_isInitial
    Subcomplex.isInitialBot (k ≫ x)
  let : IsIso V := isIso_simplicialUndercategoryProjection_of_isInitial
    Subcomplex.isInitialBot (k ≫ x ≫ f)
  let r := simplicialUndercategoryChange (r := k ≫ x ≫ f) (k ≫ x) (𝟙 _) f (by simp)
  let s := simplicialUndercategoryChange (r := k ≫ x ≫ f) (x ≫ f) k (𝟙 _) (by simp)
  let m := simplicialUndercategoryRelativeComparison k x f
  let E := corepresentingLeftFibration x c
  let F := corepresentingLeftFibration (x ≫ f) (c ≫ f)
  let g := (corepresentingLeftFibrationMap f (x := x) (c := c) rfl rfl).left
  have hr : r ≫ V = U ≫ f := simplicialUndercategoryChange_projection _ _ _ _
  have hs : s ≫ V = simplicialUndercategoryProjection (x ≫ f) := by
    simpa only [Category.comp_id] using
      simplicialUndercategoryChange_projection (r := k ≫ x ≫ f) (x ≫ f) k (𝟙 _) (by simp)
  let j : F.left ⟶ pullback r s :=
    pullback.lift (F.hom ≫ c ≫ inv U) (pullback.fst _ _) (by
      apply (cancel_mono V).1
      simp only [Category.assoc, hr, hs, IsIso.inv_hom_id_assoc]
      exact pullback.condition.symm)
  have hu : m ≫ pullback.fst r s ≫ U = simplicialUndercategoryProjection x := by
    change simplicialUndercategoryRelativeComparison k x f ≫ pullback.fst _ _ ≫ U = _
    rw [← Category.assoc, simplicialUndercategoryRelativeComparison_fst]
    simpa only [Category.comp_id] using
      simplicialUndercategoryChange_projection (r := k ≫ x) x k (𝟙 _) (by simp)
  have hv : m ≫ pullback.snd r s = simplicialUndercategoryPostcompTo x f rfl :=
    simplicialUndercategoryRelativeComparison_snd k x f
  have hw : CommSq g (pullback.fst _ _) j m := by
    constructor
    apply pullback.hom_ext
    · apply (cancel_mono U).1
      simp only [Category.assoc, j, pullback.lift_fst_assoc, IsIso.inv_hom_id,
        Category.comp_id, hu]
      rw [← Category.assoc, show g ≫ F.hom = E.hom from Over.w _, pullback.condition]
      rfl
    · simp only [Category.assoc, j, pullback.lift_snd, g, corepresentingLeftFibrationMap_fst,
        hv]
  let lift (t : PullbackCone j m) : t.pt ⟶ E.left := pullback.lift t.snd (t.fst ≫ F.hom) (by
    have h := congrArg (· ≫ pullback.fst r s ≫ U) t.condition
    simpa only [Category.assoc, j, pullback.lift_fst_assoc, IsIso.inv_hom_id, Category.comp_id,
      hu] using h.symm)
  have hpb : IsPullback g (pullback.fst _ _) j m := by
    refine IsPullback.of_isLimit' hw (PullbackCone.IsLimit.mk _ lift ?_ ?_ ?_)
    · intro t
      apply pullback.hom_ext
      · have h := congrArg (· ≫ pullback.snd r s) t.condition
        simpa only [Category.assoc, j, pullback.lift_snd, hv,
          lift, g, corepresentingLeftFibrationMap_fst, pullback.lift_fst_assoc] using h.symm
      · change lift t ≫ g ≫ F.hom = t.fst ≫ F.hom
        rw [show g ≫ F.hom = E.hom from Over.w _]
        exact pullback.lift_snd _ _ _
    · exact fun t ↦ pullback.lift_fst _ _ _
    · intro t l h₁ h₂
      apply pullback.hom_ext
      · exact h₂.trans (pullback.lift_fst _ _ _).symm
      · change l ≫ E.hom = lift t ≫ E.hom
        rw [show lift t ≫ E.hom = t.fst ≫ F.hom from pullback.lift_snd _ _ _, ← h₁,
          Category.assoc, show g ≫ F.hom = E.hom from Over.w _]
  apply (isLeftFibration_iff_leftFibrations _).2
  exact LeanFormalizations.Quasicategories.leftFibrations.of_isPullback hpb.flip
    ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryRelativeComparison k x f))

private theorem corepresentingLeftFibrationMap_comp {H : SSet.{u}}
    {f : C ⟶ D} {g : D ⟶ H} {j : C ⟶ H} (hj : f ≫ g = j)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {z : (Δ[0] : SSet.{u}) ⟶ H} {c : T ⟶ C} {d : T ⟶ D} {e : T ⟶ H}
    (hx : x ≫ f = y) (hy : y ≫ g = z) (hz : x ≫ j = z)
    (hc : c ≫ f = d) (hd : d ≫ g = e) (he : c ≫ j = e) :
    corepresentingLeftFibrationMap f hx hc ≫ corepresentingLeftFibrationMap g hy hd =
      corepresentingLeftFibrationMap j hz he := by
  have h : simplicialUndercategoryPostcompTo x f hx ≫ simplicialUndercategoryPostcompTo y g hy =
      simplicialUndercategoryPostcompTo x j hz := by
    apply (simplicialUndercategoryHomEquiv z _).injective
    apply Subtype.ext
    let l := simplicialUndercategoryPostcompTo x f hx
    let m := simplicialUndercategoryPostcompTo y g hy
    let n := simplicialUndercategoryPostcompTo x j hz
    let e := (simplicialUndercategoryHomEquiv x _ (𝟙 (simplicialUndercategory x))).val
    calc
      _ = (simplicialUndercategoryHomEquiv z _ ((𝟙 _ ≫ l) ≫ m)).val := by
        rw [Category.id_comp]
      _ = (simplicialUndercategoryHomEquiv y _ (𝟙 _ ≫ l)).val ≫ g :=
        simplicialUndercategoryHomEquiv_postcompTo y g hy (𝟙 _ ≫ l)
      _ = (e ≫ f) ≫ g := congrArg (· ≫ g)
        (simplicialUndercategoryHomEquiv_postcompTo x f hx (𝟙 _))
      _ = e ≫ j := by rw [Category.assoc, hj]
      _ = (simplicialUndercategoryHomEquiv z _ (𝟙 _ ≫ n)).val :=
        (simplicialUndercategoryHomEquiv_postcompTo x j hz (𝟙 _)).symm
      _ = _ := by rw [Category.id_comp]
  apply Over.OverMorphism.ext
  simp only [Over.comp_left]
  apply pullback.hom_ext
  · rw [Category.assoc, corepresentingLeftFibrationMap_fst,
      corepresentingLeftFibrationMap_fst, corepresentingLeftFibrationMap_fst_assoc, h]
  · change (_ ≫ _) ≫ (corepresentingLeftFibration z e).hom =
      _ ≫ (corepresentingLeftFibration z e).hom
    simp only [Category.assoc, corepresentingLeftFibrationMap_snd]

private theorem quasicategory_corepresentingLeftFibration
    [C.Quasicategory] [T.Quasicategory] (x : (Δ[0] : SSet.{u}) ⟶ C) (c : T ⟶ C) :
    (corepresentingLeftFibration x c).left.Quasicategory := by
  let h := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_corepresentingLeftFibration x c)
  let : InnerFibration (corepresentingLeftFibration x c).hom :=
    ⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _ h⟩
  exact quasicategory_of_innerFibration (corepresentingLeftFibration x c).hom

private theorem categoricalFibrations_corepresentingLeftFibrationMap
    [D.Quasicategory] [T.Quasicategory] {f : C ⟶ D} (hf : categoricalFibrations f)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : T ⟶ C} {d : T ⟶ D} (hx : x ≫ f = y) (hc : c ≫ f = d) :
    categoricalFibrations (corepresentingLeftFibrationMap f hx hc).left := by
  subst y d
  let : InnerFibration f := ((quasicategoryIsofibrations_iff f).1
    (categoricalFibrations_le_quasicategoryIsofibrations f hf)).1
  let h := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_corepresentingLeftFibrationMap f x c)
  let : (corepresentingLeftFibration (x ≫ f) (c ≫ f)).left.Quasicategory :=
    quasicategory_corepresentingLeftFibration _ _
  apply (categoricalFibrations_iff_quasicategoryIsofibrations _).2
  exact (quasicategoryIsofibrations_iff _).2
    ⟨⟨LeanFormalizations.Quasicategories.leftFibrations_le_innerFibrations _ h⟩,
      LeanFormalizations.Quasicategories.leftAnodyneExtensions_coherentSource _ h⟩

end MappingDiagrams

section MappingSquare

variable {T : SSet.{u}}
  {x : (Δ[0] : SSet.{u}) ⟶ P} {xA : (Δ[0] : SSet.{u}) ⟶ A}
  {xB : (Δ[0] : SSet.{u}) ⟶ B} {xS : (Δ[0] : SSet.{u}) ⟶ S}
  {c : T ⟶ P} {cA : T ⟶ A} {cB : T ⟶ B} {cS : T ⟶ S}
  (ha : x ≫ a = xA) (hb : x ≫ b = xB) (hp : xA ≫ p = xS) (hq : xB ≫ q = xS)
  (ca : c ≫ a = cA) (cb : c ≫ b = cB) (cp : cA ≫ p = cS) (cq : cB ≫ q = cS)

include ha hb hp hq ca cb cp cq in
/-- The mapping diagrams on the four images of the given vertex and diagram
form a square, with the maps induced by the given ambient square. -/
theorem corepresentingLeftFibration_commSq (sq : CommSq a b p q) :
    CommSq (corepresentingLeftFibrationMap a ha ca) (corepresentingLeftFibrationMap b hb cb)
      (corepresentingLeftFibrationMap p hp cp) (corepresentingLeftFibrationMap q hq cq) := by
  refine ⟨Over.OverMorphism.ext ?_⟩
  simp only [Over.comp_left]
  apply pullback.hom_ext
  · simpa only [Category.assoc, corepresentingLeftFibrationMap_fst,
      corepresentingLeftFibrationMap_fst_assoc] using
      congrArg (pullback.fst (simplicialUndercategoryProjection x) c ≫ ·)
        (simplicialUndercategoryPostcompTo_commSq sq ha hb hp hq).w
  · change (_ ≫ _) ≫ (corepresentingLeftFibration xS cS).hom =
      (_ ≫ _) ≫ (corepresentingLeftFibration xS cS).hom
    simp only [Category.assoc, corepresentingLeftFibrationMap_snd]

include ha hb hp hq ca cb cp cq in
/-- On a strict pullback, the actual corepresenting left fibrations form a
strict pullback. This applies to the cone itself and to each of its restrictions. -/
theorem corepresentingLeftFibration_isPullback (sq : IsPullback a b p q) :
    IsPullback (corepresentingLeftFibrationMap a ha ca).left
      (corepresentingLeftFibrationMap b hb cb).left (corepresentingLeftFibrationMap p hp cp).left
      (corepresentingLeftFibrationMap q hq cq).left := by
  let U := simplicialUndercategoryPostcompTo_isPullback sq ha hb hp hq
  let A' := corepresentingLeftFibration xA cA
  let B' := corepresentingLeftFibration xB cB
  let p' := (corepresentingLeftFibrationMap p hp cp).left
  let q' := (corepresentingLeftFibrationMap q hq cq).left
  let s := corepresentingLeftFibration_commSq ha hb hp hq ca cb cp cq sq.toCommSq
  let w := CommSq.mk (congrArg Over.Hom.left s.w)
  have fstEq (t : PullbackCone p' q') :
      (t.fst ≫ pullback.fst (simplicialUndercategoryProjection xA) cA) ≫
          simplicialUndercategoryPostcompTo xA p hp =
        (t.snd ≫ pullback.fst (simplicialUndercategoryProjection xB) cB) ≫
          simplicialUndercategoryPostcompTo xB q hq := by
    simpa only [p', q', Category.assoc, corepresentingLeftFibrationMap_fst] using
      congrArg (· ≫ pullback.fst (simplicialUndercategoryProjection xS) cS) t.condition
  have sndEq (t : PullbackCone p' q') : t.fst ≫ A'.hom = t.snd ≫ B'.hom := by
    simpa only [p', q', A', B', Category.assoc, corepresentingLeftFibrationMap_snd] using
      congrArg (· ≫ (corepresentingLeftFibration xS cS).hom) t.condition
  let sliceLift (t : PullbackCone p' q') :=
    U.lift (t.fst ≫ pullback.fst _ _) (t.snd ≫ pullback.fst _ _) (fstEq t)
  have liftBase (t : PullbackCone p' q') :
      sliceLift t ≫ simplicialUndercategoryProjection x = t.fst ≫ (A'.hom ≫ c) := by
    apply sq.hom_ext
    · rw [Category.assoc, ← simplicialUndercategoryPostcompTo_projection x a ha,
        ← Category.assoc, show sliceLift t ≫ simplicialUndercategoryPostcompTo x a ha =
          t.fst ≫ pullback.fst _ _ from U.lift_fst _ _ _]
      simp only [Category.assoc, ca, pullback.condition]
      rfl
    · rw [Category.assoc, ← simplicialUndercategoryPostcompTo_projection x b hb,
        ← Category.assoc, show sliceLift t ≫ simplicialUndercategoryPostcompTo x b hb =
          t.snd ≫ pullback.fst _ _ from U.lift_snd _ _ _]
      simp only [Category.assoc, cb, pullback.condition]
      exact congrArg (· ≫ cB) (sndEq t).symm
  let lift (t : PullbackCone p' q') :=
    pullback.lift (sliceLift t) (t.fst ≫ A'.hom) ((liftBase t).trans (Category.assoc _ _ _).symm)
  refine IsPullback.of_isLimit' w (PullbackCone.IsLimit.mk _ lift ?_ ?_ ?_)
  · intro t
    apply pullback.hom_ext
    · simp [lift, sliceLift]
    · change lift t ≫ _ ≫ (corepresentingLeftFibration xA cA).hom = _
      rw [corepresentingLeftFibrationMap_snd]
      exact pullback.lift_snd _ _ _
  · intro t
    apply pullback.hom_ext
    · simp [lift, sliceLift]
    · change lift t ≫ _ ≫ (corepresentingLeftFibration xB cB).hom = _
      rw [corepresentingLeftFibrationMap_snd, show lift t ≫ (corepresentingLeftFibration x c).hom =
        t.fst ≫ A'.hom from pullback.lift_snd _ _ _]
      exact sndEq t
  · intro t m hma hmb
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      apply U.hom_ext
      · rw [Category.assoc, ← corepresentingLeftFibrationMap_fst a ha ca, ← Category.assoc, hma]
        exact (U.lift_fst _ _ _).symm
      · rw [Category.assoc, ← corepresentingLeftFibrationMap_fst b hb cb, ← Category.assoc, hmb]
        exact (U.lift_snd _ _ _).symm
    · change m ≫ (corepresentingLeftFibration x c).hom = lift t ≫ _
      calc
        _ = (m ≫ (corepresentingLeftFibrationMap a ha ca).left) ≫ A'.hom := by
          rw [Category.assoc, corepresentingLeftFibrationMap_snd]
        _ = t.fst ≫ A'.hom := congrArg (· ≫ A'.hom) hma
        _ = _ := (pullback.lift_snd _ _ _).symm

include ha hb hp hq ca cb cp cq in
/-- For the original Joyal homotopy pullback, the square of mapping diagrams
on a quasicategory is Joyal homotopy Cartesian. In particular this compares
the four original maps after restricting to any vertex of a right cone. -/
theorem IsJoyalHomotopyCartesian.corepresentingLeftFibration
    [A.Quasicategory] [B.Quasicategory] [P.Quasicategory] [S.Quasicategory] [T.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q) :
    IsJoyalHomotopyCartesian (corepresentingLeftFibrationMap a ha ca).left
      (corepresentingLeftFibrationMap b hb cb).left (corepresentingLeftFibrationMap p hp cp).left
      (corepresentingLeftFibrationMap q hq cq).left := by
  obtain ⟨A', B', hB', p', q', i, j, hi, hj, hp', ei, ej, egap⟩ := h.exists_replacement
  let : B'.Quasicategory := hB'
  let : InnerFibration p' := ((quasicategoryIsofibrations_iff p').1
    (categoricalFibrations_le_quasicategoryIsofibrations p' hp')).1
  let : A'.Quasicategory := quasicategory_of_innerFibration p'
  let changeA := corepresentingLeftFibrationMap i (x := xA) (c := cA) rfl rfl
  let changeB := corepresentingLeftFibrationMap j (x := xB) (c := cB) rfl rfl
  let k := joyalPullbackGap h.toCommSq i j hi hj
  let changeP := corepresentingLeftFibrationMap k (x := x) (c := c) rfl rfl
  let t := corepresentingLeftFibration_commSq ha hb hp hq ca cb cp cq h.toCommSq
  let sq := CommSq.mk (congrArg Over.Hom.left t.w)
  have fA : (xA ≫ i) ≫ p' = xS := by rw [Category.assoc, hi, hp]
  have fB : (xB ≫ j) ≫ q' = xS := by rw [Category.assoc, hj, hq]
  have dA : (cA ≫ i) ≫ p' = cS := by rw [Category.assoc, hi, cp]
  have dB : (cB ≫ j) ≫ q' = cS := by rw [Category.assoc, hj, cq]
  let left := corepresentingLeftFibrationMap p' fA dA
  let right := corepresentingLeftFibrationMap q' fB dB
  have eA : changeA.left ≫ left.left = (corepresentingLeftFibrationMap p hp cp).left :=
    congrArg Over.Hom.left (corepresentingLeftFibrationMap_comp hi rfl fA hp rfl dA cp)
  have eB : changeB.left ≫ right.left = (corepresentingLeftFibrationMap q hq cq).left :=
    congrArg Over.Hom.left (corepresentingLeftFibrationMap_comp hj rfl fB hq rfl dB cq)
  let : (HigherToposTheory.corepresentingLeftFibration (xB ≫ j) (cB ≫ j)).left.Quasicategory :=
    quasicategory_corepresentingLeftFibration _ _
  refine ⟨sq, _, _, inferInstance, left.left, right.left, changeA.left, changeB.left, eA, eB,
    categoricalFibrations_corepresentingLeftFibrationMap hp' fA dA,
    categoricalEquivalences_corepresentingLeftFibrationMap ei rfl rfl,
    categoricalEquivalences_corepresentingLeftFibrationMap ej rfl rfl, ?_⟩
  have hx1 : (x ≫ k) ≫ pullback.fst p' q' = xA ≫ i := by
    rw [Category.assoc, joyalPullbackGap_fst, ← Category.assoc, ha]
  have hx2 : (x ≫ k) ≫ pullback.snd p' q' = xB ≫ j := by
    rw [Category.assoc, joyalPullbackGap_snd, ← Category.assoc, hb]
  have hc1 : (c ≫ k) ≫ pullback.fst p' q' = cA ≫ i := by
    rw [Category.assoc, joyalPullbackGap_fst, ← Category.assoc, ca]
  have hc2 : (c ≫ k) ≫ pullback.snd p' q' = cB ≫ j := by
    rw [Category.assoc, joyalPullbackGap_snd, ← Category.assoc, cb]
  let strict := corepresentingLeftFibration_isPullback hx1 hx2 fA fB hc1 hc2 dA dB
    (IsPullback.of_hasPullback p' q')
  let : InnerFibration (pullback.snd p' q') := ((quasicategoryIsofibrations_iff _).1
    (categoricalFibrations_le_quasicategoryIsofibrations _
      (categoricalFibrations.pullback_snd _ _ hp'))).1
  let : (pullback p' q').Quasicategory := quasicategory_of_innerFibration (pullback.snd p' q')
  have hk : joyalPullbackGap sq changeA.left changeB.left eA eB =
      changeP.left ≫ strict.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [joyalPullbackGap_fst, Category.assoc, strict.isoPullback_hom_fst]
      exact (congrArg Over.Hom.left
        ((corepresentingLeftFibrationMap_comp (joyalPullbackGap_fst h.toCommSq i j hi hj)
          rfl hx1 (by rw [← Category.assoc, ha]) rfl hc1 (by rw [← Category.assoc, ca])).trans
          (corepresentingLeftFibrationMap_comp rfl ha rfl (by rw [← Category.assoc, ha])
            ca rfl (by rw [← Category.assoc, ca])).symm)).symm
    · rw [joyalPullbackGap_snd, Category.assoc, strict.isoPullback_hom_snd]
      exact (congrArg Over.Hom.left
        ((corepresentingLeftFibrationMap_comp (joyalPullbackGap_snd h.toCommSq i j hi hj)
          rfl hx2 (by rw [← Category.assoc, hb]) rfl hc2 (by rw [← Category.assoc, cb])).trans
          (corepresentingLeftFibrationMap_comp rfl hb rfl (by rw [← Category.assoc, hb])
            cb rfl (by rw [← Category.assoc, cb])).symm)).symm
  rw [hk]
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_corepresentingLeftFibrationMap egap rfl rfl)
    (categoricalEquivalences.of_isIso _)

end MappingSquare

section CorepresentingConeComparison

variable {K C D : SSet.{u}}

/-- The inclusion of the total space over the diagram into the total space
over the original cone of the corepresenting left fibration. -/
def corepresentingConeComparison (x : (Δ[0] : SSet.{u}) ⟶ C)
    (c : simplicialRightCone K ⟶ C) :
    (Over.map (simplicialRightConeDiagram.app K)).obj
      ((Over.pullback (simplicialRightConeDiagram.app K)).obj (corepresentingLeftFibration x c))
        ⟶ corepresentingLeftFibration x c :=
  (Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.app
    (corepresentingLeftFibration x c)

/-- The colimit comparison retains the actual map induced by postcomposition
of the point and of the cone. -/
theorem corepresentingConeComparison_naturality (f : C ⟶ D)
    {x : (Δ[0] : SSet.{u}) ⟶ C} {y : (Δ[0] : SSet.{u}) ⟶ D}
    {c : simplicialRightCone K ⟶ C} {d : simplicialRightCone K ⟶ D}
    (hx : x ≫ f = y) (hc : c ≫ f = d) :
    ((Over.pullback (simplicialRightConeDiagram.app K)).map
        (corepresentingLeftFibrationMap f hx hc)).left ≫ (corepresentingConeComparison y d).left =
      (corepresentingConeComparison x c).left ≫ (corepresentingLeftFibrationMap f hx hc).left :=
  congrArg Over.Hom.left ((Over.mapPullbackAdj (simplicialRightConeDiagram.app K)).counit.naturality _)

/-- Cofinal reindexing preserves and detects the geometric test on the same
corepresenting cone. Both maps in the reindexing square are induced by
restriction of the actual point undercategory. -/
theorem geometric_corepresentingConeComparison_iff_cofinal_restriction
    {L : SSet.{u}} [C.Quasicategory] {i : L ⟶ K} (hi : IsCofinal i)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (c : simplicialRightCone K ⟶ C) :
    simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left ↔
      simplicialGeometricWeakEquivalences
        (corepresentingConeComparison x (simplicialRightConeFunctor.map i ≫ c)).left := by
  let p := simplicialUndercategoryProjection x
  let r := simplicialRightConeFunctor.map i
  let a₀ := simplicialRightConeDiagram.app L
  let b₀ := simplicialRightConeDiagram.app K
  let F := Over.pullback p
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have mapWeak {U V : Over C} (f : U ⟶ V) (hf : IsCofinal f.left) : W (F.map f).left := by
    have hproj := LeanFormalizations.Quasicategories.leftFibrations.pullback_fst V.hom p
      ((isLeftFibration_iff_leftFibrations p).1 (isLeftFibration_simplicialUndercategoryProjection x))
    exact simplicialGeometricWeakEquivalences_of_isCofinal
      (hf.of_isPullback_isSmooth (isPullback_overPullbackMap p f).flip
        (isSmooth_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hproj)))
  have h : i ≫ b₀ = a₀ ≫ r := simplicialRightConeDiagram.naturality i
  let top : Over.mk (a₀ ≫ r ≫ c) ⟶ Over.mk (r ≫ c) := Over.homMk a₀ rfl
  let bottom : Over.mk (b₀ ≫ c) ⟶ Over.mk c := Over.homMk b₀ rfl
  let left : Over.mk (a₀ ≫ r ≫ c) ⟶ Over.mk (b₀ ≫ c) :=
    Over.homMk i ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ c) h).trans (Category.assoc _ _ _)))
  let right : Over.mk (r ≫ c) ⟶ Over.mk c := Over.homMk r rfl
  have hs : left ≫ bottom = top ≫ right := Over.OverMorphism.ext h
  have hF := congrArg (fun (f : Over.mk (a₀ ≫ r ≫ c) ⟶ Over.mk c) ↦ (F.map f).left) hs
  simp only [F.map_comp, Over.comp_left] at hF
  change simplicialGeometricWeakEquivalences (pullback.fst (pullback.snd p c)
    (simplicialRightConeDiagram.app K)) ↔ simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd p (r ≫ c)) (simplicialRightConeDiagram.app L))
  rw [geometric_rightConePullbackBaseInclusion_iff p c,
    geometric_rightConePullbackBaseInclusion_iff p (r ≫ c)]
  change W (F.map bottom).left ↔ W (F.map top).left
  calc
    _ ↔ W ((F.map left).left ≫ (F.map bottom).left) :=
      (W.precomp_iff _ _ (mapWeak left hi)).symm
    _ ↔ W ((F.map top).left ≫ (F.map right).left) := by rw [hF]
    _ ↔ _ := W.postcomp_iff _ _ (mapWeak right (isCofinal_simplicialRightCone_map i))

end CorepresentingConeComparison

/-- The geometric test on the actual corepresenting left fibration agrees
with the colimit test for a space-valued cone classifying that fibration. -/
theorem isColimitDiagram_iff_geometric_corepresentingConeComparison
    {K C : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [C.Quasicategory]
    (x : (Δ[0] : SSet.{u + 1}) ⟶ C) (c : simplicialRightCone K ⟶ C)
    (d : simplicialRightCone K ⟶ spaces.{u})
    (hd : LeftFibrationCovariantZigzag (corepresentingLeftFibration x c)
      (Over.mk (pullback.snd pointedSpacesProjection d))) :
    IsColimitDiagram d ↔ simplicialGeometricWeakEquivalences (corepresentingConeComparison x c).left := by
  let E := corepresentingLeftFibration x c
  have hE := (isLeftFibration_iff_leftFibrations E.hom).1
    (isLeftFibration_corepresentingLeftFibration x c)
  exact (classifiedLeftFibrationColimitConditions_tfae d E.hom hE hd).out 1 3

section ProjectiveComparison

open HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen
attribute [local instance] simplicialGeometricModelCategory

private theorem kanWeakEquivalence_of_categoricalEquivalences {U V : SSet.{u}}
    {f : U ⟶ V} (h : categoricalEquivalences f) : WeakEquivalence f :=
  (weakEquivalence_iff _).2
    (simplicialGeometricWeakEquivalences_of_isIso_toKanHomotopyCategory_map _
      (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences h))

private theorem categoricalEquivalences_of_kanWeakEquivalence {U V : SSet.{u}}
    [U.KanComplex] [V.KanComplex] {f : U ⟶ V} [WeakEquivalence f] : categoricalEquivalences f :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2
    ((LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
        ((weakEquivalence_iff f).1 inferInstance)))

private theorem categoricalFibrations_of_kanFibration {U V : SSet.{u}}
    (f : U ⟶ V) [Fibration f] : categoricalFibrations f := by
  intro W Z i hi
  let : Mono i := hi.1
  let : WeakEquivalence i := kanWeakEquivalence_of_categoricalEquivalences hi.2
  let : Cofibration i := (cofibration_iff _).2 hi.1
  infer_instance

/-- On Kan complexes the original Joyal homotopy pullback square is a
Kan–Quillen homotopy pullback, with the same legs and common base. -/
theorem IsJoyalHomotopyCartesian.isKanHomotopyPullback
    [A.KanComplex] [B.KanComplex] [S.KanComplex] (h : IsJoyalHomotopyCartesian a b p q) :
    IsHomotopyPullback h.toCommSq := by
  let L := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) p
  let R := factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) q
  let : Fibration L.p := (fibration_iff _).2 L.hp
  let : Fibration R.p := (fibration_iff _).2 R.hp
  let : L.Z.KanComplex := isFibrant_of_fibration L.p
  let : R.Z.KanComplex := isFibrant_of_fibration R.p
  let : WeakEquivalence L.i := ((mem_trivialCofibrations_iff _).1 L.hi).2
  let : WeakEquivalence R.i := ((mem_trivialCofibrations_iff _).1 R.hi).2
  let E : FibrantCospanResolution p q :=
    { base := S
      left := L.Z
      right := R.Z
      f := L.p
      g := R.p
      k := 𝟙 S
      i := L.i
      j := R.i
      i_f := L.fac.trans (Category.comp_id _).symm
      j_g := R.fac.trans (Category.comp_id _).symm
      fibrant_base := inferInstance
      fibration_f := inferInstance
      fibration_g := inferInstance
      weakEquivalence_k := inferInstance
      weakEquivalence_i := inferInstance
      weakEquivalence_j := inferInstance }
  have hgap : E.comparison h.toCommSq = joyalPullbackGap h.toCommSq L.i R.i L.fac R.fac := by
    apply pullback.hom_ext
    · exact (E.comparison_fst _).trans (joyalPullbackGap_fst _ _ _ _ _).symm
    · exact (E.comparison_snd _).trans (joyalPullbackGap_snd _ _ _ _ _).symm
  refine (isHomotopyPullback_iff h.toCommSq E).2 ?_
  rw [hgap]
  apply kanWeakEquivalence_of_categoricalEquivalences
  exact (isJoyalHomotopyCartesian_iff_of_fibrantCospan h.toCommSq L.i R.i L.fac R.fac
    (categoricalFibrations_of_kanFibration L.p)
    categoricalEquivalences_of_kanWeakEquivalence categoricalEquivalences_of_kanWeakEquivalence).1 h

/-- At each vertex of the given diagram, the four literal mapping-space
maps form a Kan–Quillen homotopy pullback. Restricting the cone here means
precomposition with its vertex map. -/
theorem IsJoyalHomotopyCartesian.corepresentingLeftFibrationAtVertex
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [S.Quasicategory]
    (h : IsJoyalHomotopyCartesian a b p q)
    (x : (Δ[0] : SSet.{u}) ⟶ P) {T : SSet.{u}} (c : T ⟶ P) (t : Δ[0] ⟶ T) :
    IsHomotopyPullback (CommSq.mk (congrArg Over.Hom.left
      (corepresentingLeftFibration_commSq (x := x) (c := t ≫ c) rfl rfl
        (by simp only [Category.assoc, h.w]) rfl rfl rfl
        (by simp only [Category.assoc, h.w]) rfl h.toCommSq).w)) := by
  let : (Δ[0] : SSet.{u}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have kan {D : SSet.{u}} [D.Quasicategory] (a₀ b₀ : (Δ[0] : SSet.{u}) ⟶ D) :
      (HigherToposTheory.corepresentingLeftFibration a₀ b₀).left.KanComplex :=
    LeanFormalizations.Quasicategories.kanComplex_pullback_of_leftFibrations _
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection a₀)) b₀
  let : (HigherToposTheory.corepresentingLeftFibration (x ≫ a) ((t ≫ c) ≫ a)).left.KanComplex := kan _ _
  let : (HigherToposTheory.corepresentingLeftFibration (x ≫ b) ((t ≫ c) ≫ b)).left.KanComplex := kan _ _
  let : (HigherToposTheory.corepresentingLeftFibration ((x ≫ b) ≫ q) (((t ≫ c) ≫ b) ≫ q)).left.KanComplex :=
    kan _ _
  exact (h.corepresentingLeftFibration (x := x) (c := t ≫ c) rfl rfl
    (by simp only [Category.assoc, h.w]) rfl rfl rfl (by simp only [Category.assoc, h.w])
    rfl).isKanHomotopyPullback

variable {I : Type u} [SmallCategory I]
  {F G H L : I ⥤ SSet.{u}} {f : F ⟶ G} {g : F ⟶ H} {p₀ : G ⟶ L} {q₀ : H ⟶ L}

/-- Objectwise Kan–Quillen tests on the given legs give the projective
Kan–Quillen test on the same square of strict diagrams. -/
theorem isProjectiveKanQuillenHomotopyPullback_of_objectwise
    (sq : CommSq f g p₀ q₀)
    (h : ∀ i : I, IsHomotopyPullback (sq.map ((evaluation I SSet.{u}).obj i))) :
    IsProjectiveKanQuillenHomotopyPullback sq := by
  obtain ⟨D, _⟩ := KanDiagramCospanReplacement.exists_anodyne p₀ q₀
  apply (isProjectiveKanQuillenHomotopyPullback_iff sq).2
  apply (isProjectiveKanHomotopyPullback_iff_gap sq D).2
  intro i
  let R : FibrantCospanResolution (p₀.app i) (q₀.app i) :=
    { base := D.base.obj i
      left := D.left.obj i
      right := D.right.obj i
      f := D.leftLeg.app i
      g := D.rightLeg.app i
      k := D.baseUnit.app i
      i := D.leftUnit.app i
      j := D.rightUnit.app i
      i_f := NatTrans.congr_app D.left_comm i
      j_g := NatTrans.congr_app D.right_comm i
      fibrant_base := D.kan_base i
      fibration_f := D.fibration_left i
      fibration_g := D.fibration_right i
      weakEquivalence_k := (weakEquivalence_iff _).2 (D.weak_base i)
      weakEquivalence_i := (weakEquivalence_iff _).2 (D.weak_left i)
      weakEquivalence_j := (weakEquivalence_iff _).2 (D.weak_right i) }
  let ev := (evaluation I SSet.{u}).obj i
  let e := (IsPullback.of_hasPullback D.leftLeg D.rightLeg).map ev
  have eq : (D.gap sq).app i ≫ e.isoPullback.hom = R.comparison (sq.map ev) := by
    apply pullback.hom_ext
    · rw [Category.assoc, e.isoPullback_hom_fst]
      exact (NatTrans.congr_app (pullback.lift_fst _ _ _) i).trans
        (R.comparison_fst (sq.map ev)).symm
    · rw [Category.assoc, e.isoPullback_hom_snd]
      exact (NatTrans.congr_app (pullback.lift_snd _ _ _) i).trans
        (R.comparison_snd (sq.map ev)).symm
  have hw := (isHomotopyPullback_iff (sq.map ev) R).1 (h i)
  have hcomp : WeakEquivalence ((D.gap sq).app i ≫ e.isoPullback.hom) := eq ▸ hw
  have hgap : WeakEquivalence ((D.gap sq).app i) :=
    weakEquivalence_of_postcomp ((D.gap sq).app i) e.isoPullback.hom
  exact (weakEquivalence_iff _).1 hgap

end ProjectiveComparison

end HigherToposTheory
