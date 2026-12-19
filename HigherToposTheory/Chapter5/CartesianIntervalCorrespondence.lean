module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import LeanFormalizations.Quasicategories.BoundaryFactorization
import all LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import LeanFormalizations.Quasicategories.SimplicialSubcomplexPullbacks
import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic

/-!
# The Cartesian correspondence of a functor

The total space is constructed by a dependent product along the final
endpoint of the interval. A probe is a diagram in the source category
together with a lift to the target category on its final-color subcomplex.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories (boundaryEndpointSimplex boundaryOneFamily
  boundaryOneFamily_app_endpoint boundaryOne_is_endpoint simplicialSlicePullback_isLeftAdjoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.CartesianIntervalCorrespondence

noncomputable section

local notation "I" => (Δ[1] : SSet)
abbrev final : (I : SSet.{u}).Subcomplex := stdSimplex.face {1}
private abbrev Final := (final : SSet.{u})

private def finalTerminal : IsTerminal (Final : SSet.{u}) :=
  stdSimplex.isTerminalObj₀.ofIso (stdSimplex.faceSingletonIso (1 : Fin 2))

private abbrev localObject (X : SSet.{u}) : Over Final := Over.mk (finalTerminal.from X)

private def localMap {X Y : SSet.{u}} (g : X ⟶ Y) : localObject X ⟶ localObject Y :=
  Over.homMk g (finalTerminal.hom_ext _ _)

abbrev colored (A : Over (I : SSet.{u})) : A.left.Subcomplex := final.preimage A.hom

private abbrev finalPullback : Over (I : SSet.{u}) ⥤ Over (Final : SSet.{u}) :=
  Over.pullback final.ι
private instance : (finalPullback.{u}).IsLeftAdjoint :=
  simplicialSlicePullback_isLeftAdjoint final.ι
private abbrev finalPushforward := (finalPullback.{u}).rightAdjoint
private abbrev finalAdj : finalPullback.{u} ⊣ finalPushforward.{u} :=
  Adjunction.ofIsLeftAdjoint _

private def finalHom (A : Over (I : SSet.{u})) (X : SSet.{u}) :
    (A ⟶ finalPushforward.obj (localObject X)) ≃ ((colored A : SSet.{u}) ⟶ X) :=
  (finalAdj.homEquiv A (localObject X)).symm.trans
    { toFun := fun a ↦ (final.preimageIsoPullback A.hom).hom ≫ a.left
      invFun := fun a ↦ Over.homMk ((final.preimageIsoPullback A.hom).inv ≫ a)
        (finalTerminal.hom_ext _ _)
      left_inv := by intro a; apply Over.OverMorphism.ext; simp
      right_inv := by intro a; simp }

def coloredMap {A B : Over (I : SSet.{u})} (a : A ⟶ B) :
    (colored A : SSet.{u}) ⟶ (colored B : SSet.{u}) :=
  SSet.Subcomplex.lift ((colored A).ι ≫ a.left) (by
    rw [← SSet.Subcomplex.image_eq_range, SSet.Subcomplex.image_le_iff,
      ← SSet.Subcomplex.preimage_comp, Over.w])

@[reassoc]
theorem coloredMap_ι {A B : Over (I : SSet.{u})} (a : A ⟶ B) :
    coloredMap a ≫ (colored B).ι = (colored A).ι ≫ a.left :=
  SSet.Subcomplex.lift_ι _ _

private theorem coloredMap_comparison {A B : Over (I : SSet.{u})} (a : A ⟶ B) :
    coloredMap a ≫ (final.preimageIsoPullback B.hom).hom =
      (final.preimageIsoPullback A.hom).hom ≫ (finalPullback.map a).left := by
  apply pullback.hom_ext
  · rw [Category.assoc, SSet.Subcomplex.preimageIsoPullback_hom_fst, coloredMap_ι,
      Category.assoc]
    change _ = _ ≫ pullback.lift (pullback.fst A.hom final.ι ≫ a.left)
      (pullback.snd A.hom final.ι) _ ≫ pullback.fst B.hom final.ι
    rw [pullback.lift_fst,
      SSet.Subcomplex.preimageIsoPullback_hom_fst_assoc]
  · apply finalTerminal.hom_ext

private theorem finalHom_precomp {A B : Over (I : SSet.{u})} (a : A ⟶ B)
    {X : SSet.{u}} (b : B ⟶ finalPushforward.obj (localObject X)) :
    finalHom A X (a ≫ b) = coloredMap a ≫ finalHom B X b := by
  dsimp only [finalHom, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [finalAdj.homEquiv_naturality_left_symm, Over.comp_left, ← Category.assoc,
    ← coloredMap_comparison, Category.assoc]

private theorem finalHom_postcomp (A : Over (I : SSet.{u})) {X Y : SSet.{u}} (g : X ⟶ Y)
    (b : A ⟶ finalPushforward.obj (localObject X)) :
    finalHom A Y (b ≫ finalPushforward.map (localMap g)) = finalHom A X b ≫ g := by
  dsimp only [finalHom, Equiv.trans_apply, Equiv.coe_fn_mk]
  rw [finalAdj.homEquiv_naturality_right_symm, Over.comp_left, Category.assoc]
  rfl

private abbrev constantOver (X : SSet.{u}) : Over (I : SSet.{u}) := Over.mk (snd X I)

private def firstHom (A : Over (I : SSet.{u})) (X : SSet.{u}) :
    (A ⟶ constantOver X) ≃ (A.left ⟶ X) where
  toFun a := a.left ≫ fst X I
  invFun a := Over.homMk (lift a A.hom) (lift_snd _ _)
  left_inv a := by
    apply Over.OverMorphism.ext
    apply CartesianMonoidalCategory.hom_ext
    · exact lift_fst _ _
    · exact (lift_snd _ _).trans (Over.w a).symm
  right_inv a := lift_fst _ _

private def constantToFinal (X : SSet.{u}) :
    constantOver X ⟶ finalPushforward.obj (localObject X) :=
  (finalHom _ X).symm ((colored (constantOver X)).ι ≫ fst X I)

private theorem finalHom_constantToFinal {A : Over (I : SSet.{u})} {X : SSet.{u}}
    (a : A ⟶ constantOver X) :
    finalHom A X (a ≫ constantToFinal X) = (colored A).ι ≫ firstHom A X a := by
  rw [finalHom_precomp, constantToFinal, Equiv.apply_symm_apply, ← Category.assoc,
    coloredMap_ι, Category.assoc]
  rfl

private abbrev totalOverImpl {C D : SSet.{u}} (g : D ⟶ C) : Over (I : SSet.{u}) :=
  pullback (constantToFinal C) (finalPushforward.map (localMap g))

/-- The interval diagram formed by a fixed source diagram and the dependent
target label on the final-color subcomplex. -/
def totalOver {C D : SSet.{u}} (g : D ⟶ C) : Over (I : SSet.{u}) := totalOverImpl g

/-- The data represented by a probe of the interval diagram. -/
@[ext]
structure Probe {C D : SSet.{u}} (g : D ⟶ C) (A : Over (I : SSet.{u})) where
  base : A.left ⟶ C
  label : (colored A : SSet.{u}) ⟶ D
  comm : (colored A).ι ≫ base = label ≫ g

private def probeEquivImpl {C D : SSet.{u}} (g : D ⟶ C) (A : Over (I : SSet.{u})) :
    (A ⟶ totalOverImpl g) ≃ Probe g A where
  toFun f :=
    { base := firstHom A C (f ≫ pullback.fst _ _)
      label := finalHom A D (f ≫ pullback.snd _ _)
      comm := by
        rw [← finalHom_constantToFinal, ← finalHom_postcomp, Category.assoc, Category.assoc,
          pullback.condition] }
  invFun a :=
    pullback.lift ((firstHom A C).symm a.base) ((finalHom A D).symm a.label) (by
      apply (finalHom A C).injective
      rw [finalHom_constantToFinal, finalHom_postcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        a.comm])
  left_inv f := by
    apply pullback.hom_ext <;>
      simp only [pullback.lift_fst, pullback.lift_snd, Equiv.symm_apply_apply]
  right_inv a := by
    cases a
    simp only [pullback.lift_fst, pullback.lift_snd, Equiv.apply_symm_apply]

/-- Probes are diagrams and compatible labels on the actual final-color
subcomplex of the probe. -/
def probeEquiv {C D : SSet.{u}} (g : D ⟶ C) (A : Over (I : SSet.{u})) :
    (A ⟶ totalOver g) ≃ Probe g A := probeEquivImpl g A

theorem probeEquiv_ext {C D : SSet.{u}} (g : D ⟶ C) {A : Over (I : SSet.{u})}
    {a b : A ⟶ totalOver g}
    (hb : (probeEquiv g A a).base = (probeEquiv g A b).base)
    (hl : (probeEquiv g A a).label = (probeEquiv g A b).label) : a = b := by
  apply (probeEquiv g A).injective
  cases ha : probeEquiv g A a
  cases hc : probeEquiv g A b
  simp only [ha, hc] at hb hl
  congr 1

theorem probeEquiv_precomp_base {C D : SSet.{u}} (g : D ⟶ C) {A B : Over (I : SSet.{u})}
    (a : A ⟶ B) (b : B ⟶ totalOver g) :
    (probeEquiv g A (a ≫ b)).base = a.left ≫ (probeEquiv g B b).base := by
  let z : totalOverImpl g ⟶ constantOver C := pullback.fst _ _
  let b' : B ⟶ totalOverImpl g := b
  change ((a ≫ b') ≫ z).left ≫ fst C I = a.left ≫ (b' ≫ z).left ≫ fst C I
  rw [Category.assoc, Over.comp_left, Category.assoc]

theorem probeEquiv_precomp_label {C D : SSet.{u}} (g : D ⟶ C) {A B : Over (I : SSet.{u})}
    (a : A ⟶ B) (b : B ⟶ totalOver g) :
    (probeEquiv g A (a ≫ b)).label = coloredMap a ≫ (probeEquiv g B b).label := by
  let b' : B ⟶ totalOverImpl g := b
  change (probeEquivImpl g A (a ≫ b')).label = coloredMap a ≫ (probeEquivImpl g B b').label
  dsimp only [probeEquivImpl, Equiv.coe_fn_mk]
  rw [Category.assoc, finalHom_precomp]

private abbrev color (K : SSet.{u}) (i : Fin 2) : K ⟶ (I : SSet.{u}) :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

abbrev diagramOver {X Y : SSet.{u}} (a : X ⟶ Y) (b : Y ⟶ (I : SSet.{u})) :
    Over.mk (a ≫ b) ⟶ Over.mk b := Over.homMk a rfl

private theorem color_apply {K : SSet.{u}} (i : Fin 2) {n : ℕ} (z : K _⦋n⦌)
    (j : Fin (n + 1)) : ((color K i).app (op ⦋n⦌) z) j = i := by
  rfl

private theorem colored_zero (K : SSet.{u}) : colored (Over.mk (color K 0)) = ⊥ := by
  ext ⟨⟨n⟩⟩ z
  change (color K 0).app (op ⦋n⦌) z ∈ final.obj (op ⦋n⦌) ↔ False
  rw [stdSimplex.mem_face_iff]
  simp only [Finset.mem_singleton, color_apply]
  constructor
  · intro h
    cases h 0
  · exact False.elim

private theorem colored_one (K : SSet.{u}) : colored (Over.mk (color K 1)) = ⊤ := by
  ext ⟨⟨n⟩⟩ z
  change (color K 1).app (op ⦋n⦌) z ∈ final.obj (op ⦋n⦌) ↔ True
  rw [stdSimplex.mem_face_iff]
  simp only [Finset.mem_singleton, color_apply, implies_true]

private def coloredTop {A : Over (I : SSet.{u})} (h : colored A = ⊤) :
    (colored A : SSet.{u}) ≅ A.left :=
  Subcomplex.eqToIso h ≪≫ Subcomplex.topIso A.left

@[simp]
private theorem coloredTop_hom {A : Over (I : SSet.{u})} (h : colored A = ⊤) :
    (coloredTop h).hom = (colored A).ι := rfl

private theorem colored_ι_isIso {A : Over (I : SSet.{u})} (h : colored A = ⊤) :
    IsIso (colored A).ι := by
  rw [← coloredTop_hom h]
  infer_instance

private theorem coloredMap_isIso_of_le {X : SSet.{u}} (H : X.Subcomplex) (b : X ⟶ (I : SSet.{u}))
    (h : colored (Over.mk b) ≤ H) : IsIso (coloredMap (diagramOver H.ι b)) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ ?_
  intro d
  apply (isIso_iff_bijective _).2
  constructor
  · intro x y eq
    apply Subtype.ext
    apply Subtype.ext
    have hxy := congrArg Subtype.val eq
    change x.val.val = y.val.val at hxy
    exact hxy
  · intro y
    exact ⟨⟨⟨y.val, h d y.property⟩, y.property⟩, rfl⟩

private theorem simplex_app_apply {m n : ℕ} (b : (Δ[n] : SSet.{u}) ⟶ I)
    (x : (Δ[n] : SSet.{u}) _⦋m⦌) (j : Fin (m + 1)) :
    (b.app (op ⦋m⦌) x) j = (SSet.yonedaEquiv b) (x j) := by
  have h := stdSimplex.map_objEquiv_op_apply (SSet.yonedaEquiv b) x
  rw [Equiv.symm_apply_apply] at h
  rw [← h]
  rfl

private theorem colored_simplex_le_horn {n : ℕ} (b : (Δ[n] : SSet.{u}) ⟶ I)
    (i : Fin (n + 1)) (hi : i ≠ 0) (hb : (SSet.yonedaEquiv b) 0 = 0) :
    colored (Over.mk b) ≤ horn n i := by
  rintro ⟨⟨m⟩⟩ (x : (Δ[n] : SSet.{u}) _⦋m⦌) hx
  rw [mem_horn_iff_notMem_range]
  refine ⟨0, hi.symm, ?_⟩
  rintro ⟨k, hk⟩
  change b.app (op ⦋m⦌) x ∈ final.obj (op ⦋m⦌) at hx
  have h1 := (stdSimplex.mem_face_iff _ _).1 hx k
  rw [simplex_app_apply] at h1
  change x k = 0 at hk
  rw [hk, hb] at h1
  exact (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2))) h1

private theorem simplex_zero_or_one {n : ℕ} (b : (Δ[n] : SSet.{u}) ⟶ I) :
    (SSet.yonedaEquiv b) 0 = 0 ∨ b = color (Δ[n] : SSet.{u}) 1 := by
  by_cases hb : (SSet.yonedaEquiv b) 0 = 0
  · exact Or.inl hb
  · right
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro i
    have h1 : (SSet.yonedaEquiv b) 0 = 1 := Fin.eq_one_of_ne_zero _ hb
    have hi := stdSimplex.monotone_apply (SSet.yonedaEquiv b) (Fin.zero_le i)
    have hc : (SSet.yonedaEquiv (color (Δ[n] : SSet.{u}) 1)) i = 1 := by
      rw [← Category.id_comp (color (Δ[n] : SSet.{u}) 1), SSet.yonedaEquiv_comp]
      exact color_apply 1 _ i
    rw [hc]
    change (SSet.yonedaEquiv b) 0 ≤ (SSet.yonedaEquiv b) i at hi
    rw [h1] at hi
    exact (Fin.le_last _).antisymm hi

private theorem extendProbe_of_coloredMap_isIso {C D : SSet.{u}} (g : D ⟶ C)
    {A B : Over (I : SSet.{u})} (a : A ⟶ B) (s : A ⟶ totalOver g)
    [IsIso (coloredMap a)] (b : B.left ⟶ C) (hb : a.left ≫ b = (probeEquiv g A s).base) :
    ∃ t : B ⟶ totalOver g, a ≫ t = s := by
  let l := inv (coloredMap a) ≫ (probeEquiv g A s).label
  have hc : (colored B).ι ≫ b = l ≫ g := by
    apply (cancel_epi (coloredMap a)).1
    calc
      coloredMap a ≫ (colored B).ι ≫ b = (colored A).ι ≫ a.left ≫ b := coloredMap_ι_assoc _ _
      _ = (probeEquiv g A s).label ≫ g := by rw [hb, (probeEquiv g A s).comm]
      _ = coloredMap a ≫ l ≫ g := by simp [l]
  let t := (probeEquiv g B).symm ⟨b, l, hc⟩
  have ht : probeEquiv g B t = ⟨b, l, hc⟩ := Equiv.apply_symm_apply _ _
  refine ⟨t, probeEquiv_ext g ?_ ?_⟩
  · rw [probeEquiv_precomp_base, ht]
    exact hb
  · rw [probeEquiv_precomp_label, ht]
    exact IsIso.hom_inv_id_assoc _ _

private theorem extendProbe_of_colored_eq_top {C D : SSet.{u}} (g : D ⟶ C)
    {A B : Over (I : SSet.{u})} (a : A ⟶ B) (s : A ⟶ totalOver g)
    (hA : colored A = ⊤) (l : B.left ⟶ D)
    (hl : (colored A).ι ≫ a.left ≫ l = (probeEquiv g A s).label) :
    ∃ t : B ⟶ totalOver g, a ≫ t = s := by
  let t := (probeEquiv g B).symm ⟨l ≫ g, (colored B).ι ≫ l, (Category.assoc _ _ _).symm⟩
  have ht : probeEquiv g B t = ⟨l ≫ g, (colored B).ι ≫ l, (Category.assoc _ _ _).symm⟩ :=
    Equiv.apply_symm_apply _ _
  refine ⟨t, probeEquiv_ext g ?_ ?_⟩
  · rw [probeEquiv_precomp_base, ht]
    let : IsIso (colored A).ι := colored_ι_isIso hA
    apply (cancel_epi (colored A).ι).1
    calc
      (colored A).ι ≫ a.left ≫ l ≫ g = ((colored A).ι ≫ a.left ≫ l) ≫ g := by
        simp only [Category.assoc]
      _ = (colored A).ι ≫ (probeEquiv g A s).base := by rw [hl, (probeEquiv g A s).comm]
  · rw [probeEquiv_precomp_label, ht]
    exact (coloredMap_ι_assoc a l).trans hl

/-- A square against the interval projection is the lifting problem for
the corresponding probe in the slice. -/
theorem hasLift_of_extendProbe {C D X Y : SSet.{u}} (g : D ⟶ C) {i : X ⟶ Y}
    {f : X ⟶ (totalOver g).left} {b : Y ⟶ (I : SSet.{u})}
    (sq : CommSq f i (totalOver g).hom b)
    (h : ∃ t : Over.mk b ⟶ totalOver g,
      diagramOver i b ≫ t = Over.homMk f sq.w) : sq.HasLift := by
  obtain ⟨t, ht⟩ := h
  exact CommSq.HasLift.mk' ⟨t.left, congrArg Over.Hom.left ht, Over.w t⟩

private theorem exists_fill_innerHorn {C : SSet.{u}} [C.Quasicategory] (n : ℕ)
    (k : Fin (n + 3)) (hk : 0 < k) (hn : k < Fin.last (n + 2))
    (c : (Λ[n + 2, k] : SSet.{u}) ⟶ C) :
    ∃ l : (Δ[n + 2] : SSet.{u}) ⟶ C, (horn (n + 2) k).ι ≫ l = c := by
  let sq : CommSq c (horn (n + 2) k).ι (terminal.from C) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  let : InnerFibration (terminal.from C) := (quasicategory_iff_innerFibration C).1 inferInstance
  have h := mem_innerFibrations (terminal.from C) _ (innerHornInclusions.intro k hk hn)
  obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
  exact ⟨l.l, l.fac_left⟩

/-- The projection of the correspondence of a functor is an inner fibration.
The final-color face of a mixed simplex is already contained in its inner
horn. A simplex of constant final color lifts entirely in the target. -/
theorem innerFibration_totalOver {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C) : InnerFibration (totalOver g).hom := by
  constructor
  intro X Y a ha
  obtain @⟨n, k, hk, hn⟩ := ha
  constructor
  intro f b sq
  apply hasLift_of_extendProbe g sq
  let j := (horn (n + 2) k : (Δ[n + 2] : SSet.{u}).Subcomplex).ι
  let s : Over.mk (j ≫ b) ⟶ totalOver g := Over.homMk f sq.w
  let a := diagramOver j b
  rcases simplex_zero_or_one b with h | h
  · let : IsIso (coloredMap a) :=
      coloredMap_isIso_of_le _ b (colored_simplex_le_horn b k (ne_of_gt hk) h)
    let c := (probeEquiv g (Over.mk (j ≫ b)) s).base
    obtain ⟨l, hl⟩ := exists_fill_innerHorn n k hk hn c
    exact extendProbe_of_coloredMap_isIso g a s l hl
  · subst b
    let A := Over.mk (j ≫ color (Δ[n + 2] : SSet.{u}) 1)
    have hA : colored A = ⊤ := colored_one (Λ[n + 2, k] : SSet.{u})
    let L := (probeEquiv g A s).label
    let q := (coloredTop hA).inv ≫ L
    obtain ⟨l, hl⟩ := exists_fill_innerHorn n k hk hn q
    have hl : (colored A).ι ≫ j ≫ l = L := by
      change (colored A).ι ≫ (horn (n + 2) k).ι ≫ l = L
      rw [hl]
      change (colored A).ι ≫ (coloredTop hA).inv ≫ L = L
      rw [← coloredTop_hom hA, Iso.hom_inv_id_assoc]
    exact extendProbe_of_colored_eq_top g a s hA l hl

private abbrev constantProbe (K : SSet.{u}) (i : Fin 2) : Over (I : SSet.{u}) :=
  Over.mk (color K i)

private abbrev constantProbeMap {X Y : SSet.{u}} (a : X ⟶ Y) (i : Fin 2) :
    constantProbe X i ⟶ constantProbe Y i :=
  Over.homMk a (SSet.comp_const _ _)

private def endProbeEquiv {C D : SSet.{u}} (g : D ⟶ C) (K : SSet.{u}) (i : Fin 2) :
    (K ⟶ correspondenceFiber (totalOver g).hom i) ≃ (constantProbe K i ⟶ totalOver g) where
  toFun f := Over.homMk (f ≫ pullback.fst _ _) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]; rfl)
  invFun f := pullback.lift f.left (stdSimplex.isTerminalObj₀.from K)
    (by rw [Over.w f, SSet.comp_const]; rfl)
  left_inv f := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv f := by
    apply Over.OverMorphism.ext
    exact pullback.lift_fst _ _ _

private theorem endProbeEquiv_precomp {C D X Y : SSet.{u}} (g : D ⟶ C) (i : Fin 2)
    (a : X ⟶ Y) (f : Y ⟶ correspondenceFiber (totalOver g).hom i) :
    endProbeEquiv g X i (a ≫ f) = constantProbeMap a i ≫ endProbeEquiv g Y i f := by
  apply Over.OverMorphism.ext
  exact Category.assoc _ _ _

private def zeroProbe {C D : SSet.{u}} (g : D ⟶ C) (K : SSet.{u}) :
    Probe g (constantProbe K 0) ≃ (K ⟶ C) where
  toFun a := a.base
  invFun a :=
    let h := colored_zero K
    let init := h ▸ SSet.Subcomplex.isInitialBot (X := K)
    ⟨a, init.to D, init.hom_ext _ _⟩
  left_inv a := by
    apply Probe.ext
    · rfl
    · exact ((colored_zero K).symm ▸ SSet.Subcomplex.isInitialBot (X := K)).hom_ext _ _
  right_inv _ := rfl

private def oneProbe {C D : SSet.{u}} (g : D ⟶ C) (K : SSet.{u}) :
    Probe g (constantProbe K 1) ≃ (K ⟶ D) where
  toFun a := (coloredTop (colored_one K)).inv ≫ a.label
  invFun a := ⟨a ≫ g, (colored (constantProbe K 1)).ι ≫ a, (Category.assoc _ _ _).symm⟩
  left_inv a := by
    apply Probe.ext
    · change ((coloredTop (colored_one K)).inv ≫ a.label) ≫ g = a.base
      rw [Category.assoc, ← a.comm, ← coloredTop_hom (colored_one K), Iso.inv_hom_id_assoc]
    · change (colored (constantProbe K 1)).ι ≫ (coloredTop (colored_one K)).inv ≫ a.label = a.label
      rw [← coloredTop_hom (colored_one K), Iso.hom_inv_id_assoc]
  right_inv a := by
    change (coloredTop (colored_one K)).inv ≫ (colored (constantProbe K 1)).ι ≫ a = a
    rw [← coloredTop_hom (colored_one K), Iso.inv_hom_id_assoc]

private theorem oneProbe_precomp {C D X Y : SSet.{u}} (g : D ⟶ C)
    (a : X ⟶ Y) (f : constantProbe Y 1 ⟶ totalOver g) :
    oneProbe g X (probeEquiv g _ (constantProbeMap a 1 ≫ f)) =
      a ≫ oneProbe g Y (probeEquiv g _ f) := by
  change (coloredTop (colored_one X)).inv ≫
      (probeEquiv g _ (constantProbeMap a 1 ≫ f)).label = _
  rw [probeEquiv_precomp_label]
  have hc : (coloredTop (colored_one X)).inv ≫ coloredMap (constantProbeMap a 1) =
      a ≫ (coloredTop (colored_one Y)).inv := by
    apply (cancel_mono (coloredTop (colored_one Y)).hom).1
    rw [Category.assoc, coloredTop_hom, coloredMap_ι,
      ← coloredTop_hom (colored_one X), Iso.inv_hom_id_assoc, Category.assoc,
      ← coloredTop_hom (colored_one Y), Iso.inv_hom_id, Category.comp_id]
    rfl
  rw [← Category.assoc, hc, Category.assoc]
  rfl

private def representedIso {X Y : SSet.{u}} (H : ∀ K : SSet.{u}, (K ⟶ Y) ≃ (K ⟶ X))
    (hnat : ∀ {K L : SSet.{u}} (a : K ⟶ L) (b : L ⟶ Y), H K (a ≫ b) = a ≫ H L b) :
    X ≅ Y where
  hom := (H X).symm (𝟙 X)
  inv := H Y (𝟙 Y)
  hom_inv_id := by rw [← hnat, Category.comp_id, Equiv.apply_symm_apply]
  inv_hom_id := by
    apply (H Y).injective
    rw [hnat, Equiv.apply_symm_apply, Category.comp_id]

/-- The source vertex fiber of the constructed correspondence is
isomorphic to the original source. -/
def sourceFiberIso {C D : SSet.{u}} (g : D ⟶ C) :
    C ≅ correspondenceFiber (totalOver g).hom 0 :=
  representedIso (fun K ↦ (endProbeEquiv g K 0).trans ((probeEquiv g _).trans (zeroProbe g K)))
    (by intro K L a b
        exact (congrArg (fun t ↦ (probeEquiv g _ t).base) (endProbeEquiv_precomp g 0 a b)).trans
          (probeEquiv_precomp_base _ _ _))

/-- The target vertex fiber of the constructed correspondence is
isomorphic to the original target. -/
def targetFiberIso {C D : SSet.{u}} (g : D ⟶ C) :
    D ≅ correspondenceFiber (totalOver g).hom 1 :=
  representedIso (fun K ↦ (endProbeEquiv g K 1).trans ((probeEquiv g _).trans (oneProbe g K)))
    (by intro K L a b
        exact (congrArg (fun t ↦ oneProbe g K (probeEquiv g _ t)) (endProbeEquiv_precomp g 1 a b)).trans
          (oneProbe_precomp _ _ _))

/-- The product of a simplicial set with the interval, over the interval. -/
abbrev prism (K : SSet.{u}) : Over (I : SSet.{u}) := Over.mk (snd K I)

/-- The universal cylinder selects the original target diagram as its
final-color label. Its source coordinate is the composite with the functor. -/
def cylinderOver {C D : SSet.{u}} (g : D ⟶ C) : prism D ⟶ totalOver g :=
  (probeEquiv g (prism D)).symm ⟨fst D I ≫ g, (colored (prism D)).ι ≫ fst D I,
    (Category.assoc _ _ _).symm⟩

theorem cylinderOver_base {C D : SSet.{u}} (g : D ⟶ C) :
    (probeEquiv g (prism D) (cylinderOver g)).base = fst D I ≫ g :=
  congrArg Probe.base (Equiv.apply_symm_apply _ _)

theorem cylinderOver_label {C D : SSet.{u}} (g : D ⟶ C) :
    (probeEquiv g (prism D) (cylinderOver g)).label = (colored (prism D)).ι ≫ fst D I :=
  congrArg Probe.label (Equiv.apply_symm_apply _ _)

open IntervalCorrespondence in
/-- The edge of the universal cylinder at a target vertex, over the
forward edge of the interval. -/
def crossEdgeOver {C D : SSet.{u}} (g : D ⟶ C) (y : D _⦋0⦌) :
    Over.mk (𝟙 (I : SSet.{u})) ⟶ totalOver g :=
  (Over.homMk (intervalEdge y) (lift_snd _ _) : Over.mk (𝟙 _) ⟶ prism D) ≫ cylinderOver g

open IntervalCorrespondence in
theorem crossEdgeOver_base {C D : SSet.{u}} (g : D ⟶ C) (y : D _⦋0⦌) :
    (probeEquiv g _ (crossEdgeOver g y)).base = SSet.const (g.app (op ⦋0⦌) y) := by
  rw [crossEdgeOver, probeEquiv_precomp_base, cylinderOver_base]
  change intervalEdge y ≫ fst D I ≫ g = _
  rw [lift_fst_assoc, SSet.const_comp]

open IntervalCorrespondence in
theorem crossEdgeOver_label {C D : SSet.{u}} (g : D ⟶ C) (y : D _⦋0⦌) :
    (probeEquiv g _ (crossEdgeOver g y)).label =
      (colored (Over.mk (𝟙 (I : SSet.{u})))).ι ≫ SSet.const y := by
  rw [crossEdgeOver, probeEquiv_precomp_label, cylinderOver_label, coloredMap_ι_assoc]
  change (colored (Over.mk (𝟙 (I : SSet.{u})))).ι ≫ intervalEdge y ≫ fst D I = _
  rw [lift_fst]

private theorem initialColor_zero_of_finalEdge {n : ℕ} (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ I)
    (h : LeanFormalizations.Quasicategories.lastOuterHornFinalEdge n ≫
      (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι ≫ b = 𝟙 I) :
    (SSet.yonedaEquiv b) 0 = 0 := by
  rw [← Category.assoc, LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion] at h
  have hx := congrArg (fun a : (I : SSet.{u}) ⟶ I ↦ SSet.yonedaEquiv a 0) h
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map, simplex_app_apply] at hx
  change (SSet.yonedaEquiv b) (Fin.last (0 + n + 1)).castSucc = 0 at hx
  have hm := stdSimplex.monotone_apply (SSet.yonedaEquiv b)
    (Fin.zero_le (Fin.last (0 + n + 1)).castSucc)
  change (SSet.yonedaEquiv b) 0 ≤ (SSet.yonedaEquiv b) (Fin.last (0 + n + 1)).castSucc at hm
  rw [hx] at hm
  exact le_antisymm hm (Fin.zero_le _)

/-- Each cross edge of the universal cylinder is Cartesian. Its final-color
label is already specified in a last horn. The base diagram extends across
that horn because the image of its final edge in the source is degenerate. -/
theorem crossEdgeOver_isCartesian {C D : SSet.{u}} [C.Quasicategory] (g : D ⟶ C)
    (y : D _⦋0⦌) : IsCartesianEdge (totalOver g).hom (crossEdgeOver g y).left := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n f b sq hEdge
  let j := (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let s : Over.mk (j ≫ b) ⟶ totalOver g := Over.homMk f sq.w
  let a := diagramOver j b
  let e := LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} n
  have he : e ≫ j ≫ b = 𝟙 I := by
    rw [← sq.w, ← Category.assoc, hEdge]
    exact Over.w (crossEdgeOver g y)
  let edgeIn : Over.mk (𝟙 (I : SSet.{u})) ⟶ Over.mk (j ≫ b) := Over.homMk e he
  have hs : edgeIn ≫ s = crossEdgeOver g y := by
    apply Over.OverMorphism.ext
    exact hEdge
  have hb : e ≫ (probeEquiv g _ s).base = SSet.const (g.app (op ⦋0⦌) y) := by
    rw [← crossEdgeOver_base g y, ← hs, probeEquiv_precomp_base]
    rfl
  have hinv : Nonempty (Edge.mk' (SSet.yonedaEquiv
      (e ≫ (probeEquiv g _ s).base))).InvStruct := by
    rw [hb]
    refine ⟨(Edge.InvStruct.invStructId (g.app (op ⦋0⦌) y)).ofEq ?_⟩
    rw [Edge.mk'_edge, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  obtain ⟨l, hl⟩ := LeanFormalizations.Quasicategories.exists_lastOuterHornExtension_of_invStruct
    n (probeEquiv g _ s).base hinv
  have hLast : Fin.last (0 + n + 2) ≠ 0 := by
    intro hz
    have hc := congrArg Fin.val hz
    simp at hc
  let : IsIso (coloredMap a) := coloredMap_isIso_of_le _ b
    (colored_simplex_le_horn b _ hLast
      (initialColor_zero_of_finalEdge b he))
  exact hasLift_of_extendProbe g sq (extendProbe_of_coloredMap_isIso g a s l hl)

private def sourceOver {C D : SSet.{u}} (g : D ⟶ C) : constantProbe C 0 ⟶ totalOver g :=
  endProbeEquiv g C 0 (sourceFiberIso g).hom

private def targetOver {C D : SSet.{u}} (g : D ⟶ C) : constantProbe D 1 ⟶ totalOver g :=
  endProbeEquiv g D 1 (targetFiberIso g).hom

private theorem probeEquiv_sourceOver {C D : SSet.{u}} (g : D ⟶ C) :
    probeEquiv g _ (sourceOver g) = (zeroProbe g C).symm (𝟙 C) := by
  change probeEquiv g _ (endProbeEquiv g C 0
    ((endProbeEquiv g C 0).symm ((probeEquiv g _).symm ((zeroProbe g C).symm (𝟙 C))))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private theorem probeEquiv_targetOver {C D : SSet.{u}} (g : D ⟶ C) :
    probeEquiv g _ (targetOver g) = (oneProbe g D).symm (𝟙 D) := by
  change probeEquiv g _ (endProbeEquiv g D 1
    ((endProbeEquiv g D 1).symm ((probeEquiv g _).symm ((oneProbe g D).symm (𝟙 D))))) = _
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

open IntervalCorrespondence in
private def cylinderFace (K : SSet.{u}) (i : Fin 2) : constantProbe K i ⟶ prism K :=
  Over.homMk (intervalFace K i) (lift_snd _ _)

open IntervalCorrespondence in
private theorem cylinderOver_atSource {C D : SSet.{u}} (g : D ⟶ C) :
    cylinderFace D 0 ≫ cylinderOver g = constantProbeMap g 0 ≫ sourceOver g := by
  apply probeEquiv_ext g
  · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, cylinderOver_base, probeEquiv_sourceOver]
    change intervalFace D 0 ≫ fst D I ≫ g = g ≫ 𝟙 C
    rw [lift_fst_assoc, Category.id_comp, Category.comp_id]
  · exact ((colored_zero D).symm ▸ SSet.Subcomplex.isInitialBot (X := D)).hom_ext _ _

open IntervalCorrespondence in
private theorem cylinderOver_atTarget {C D : SSet.{u}} (g : D ⟶ C) :
    cylinderFace D 1 ≫ cylinderOver g = targetOver g := by
  apply probeEquiv_ext g
  · rw [probeEquiv_precomp_base, cylinderOver_base, probeEquiv_targetOver]
    change intervalFace D 1 ≫ fst D I ≫ g = 𝟙 D ≫ g
    rw [lift_fst_assoc]
  · rw [probeEquiv_precomp_label, cylinderOver_label, probeEquiv_targetOver, coloredMap_ι_assoc]
    change (colored (constantProbe D 1)).ι ≫ intervalFace D 1 ≫ fst D I = _ ≫ 𝟙 D
    rw [lift_fst]

/-- The interval correspondence uses the actual endpoint fiber
isomorphisms of the dependent-product model. -/
@[expose]
def correspondence {C D : SSet.{u}} (g : D ⟶ C) : IntervalCorrespondence C D where
  total := (totalOver g).left
  projection := (totalOver g).hom
  source := (sourceFiberIso g).hom
  target := (targetFiberIso g).hom
  sourceEquivalence := SSet.categoricalEquivalences.of_isIso _
  targetEquivalence := SSet.categoricalEquivalences.of_isIso _

/-- The specified comparison to the source fiber is an isomorphism. -/
instance correspondence_source_isIso {C D : SSet.{u}} (g : D ⟶ C) :
    IsIso (correspondence g).source := inferInstanceAs (IsIso (sourceFiberIso g).hom)

/-- The specified comparison to the target fiber is an isomorphism. -/
instance correspondence_target_isIso {C D : SSet.{u}} (g : D ⟶ C) :
    IsIso (correspondence g).target := inferInstanceAs (IsIso (targetFiberIso g).hom)

/-- The universal cylinder with its prescribed endpoint maps in the
constructed correspondence. -/
def associatedRightCylinder {C D : SSet.{u}} (g : D ⟶ C) :
    (correspondence g).Cylinder (g ≫ (correspondence g).sourceInclusion)
      (correspondence g).targetInclusion where
  hom := (cylinderOver g).left
  over := Over.w _
  atSource := congrArg Over.Hom.left (cylinderOver_atSource g)
  atTarget := congrArg Over.Hom.left (cylinderOver_atTarget g)

/-- The actual component of the universal cylinder is its specified cross edge. -/
theorem associatedRightCylinder_edge {C D : SSet.{u}} (g : D ⟶ C) (y : D _⦋0⦌) :
    IntervalCorrespondence.intervalEdge y ≫ (associatedRightCylinder g).hom =
      (crossEdgeOver g y).left := by
  rfl

/-- The actual components of the universal cylinder are Cartesian. -/
theorem associatedRightCylinder_edge_isCartesian {C D : SSet.{u}} [C.Quasicategory]
    (g : D ⟶ C) (y : D _⦋0⦌) :
    IsCartesianEdge (correspondence g).projection
      (IntervalCorrespondence.intervalEdge y ≫ (associatedRightCylinder g).hom) := by
  rw [associatedRightCylinder_edge]
  exact crossEdgeOver_isCartesian g y

/-- The right functor is associated to the interval correspondence by
its raised cylinder and the actual Cartesian edges. -/
theorem isAssociatedRight {C D : SSet.{u}} [C.Quasicategory] (g : D ⟶ C) :
    (correspondence g).IsAssociatedRight g :=
  ⟨associatedRightCylinder g, associatedRightCylinder_edge_isCartesian g⟩

private theorem color_yoneda (i : Fin 2) (j : Fin 2) :
    SSet.yonedaEquiv (color (I : SSet.{u}) i) j = i := by
  rw [← Category.id_comp (color (I : SSet.{u}) i), SSet.yonedaEquiv_comp]
  exact color_apply _ _ _

private theorem intervalEdge_cases (f : (I : SSet.{u}) ⟶ I) :
    f = color I 0 ∨ f = 𝟙 I ∨ f = color I 1 := by
  rcases simplex_zero_or_one f with h0 | h1
  · by_cases ht : SSet.yonedaEquiv f 1 = 0
    · left
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro j
      rw [color_yoneda]
      fin_cases j
      · exact h0
      · exact ht
    · right
      left
      have h1 := Fin.eq_one_of_ne_zero _ ht
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro j
      fin_cases j
      · exact h0
      · exact h1
  · exact Or.inr (Or.inr h1)

open IntervalCorrespondence in
/-- The target of a universal cross edge is the vertex in the strict
one fiber specified by its label. -/
theorem crossEdgeOver_atTarget {C D : SSet.{u}} (g : D ⟶ C) (y : D _⦋0⦌) :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ (crossEdgeOver g y).left =
      SSet.const y ≫ (targetFiberIso g).hom ≫ pullback.fst _ _ := by
  have h : SSet.stdSimplex.δ (0 : Fin 2) ≫ intervalEdge y =
      (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D) ≫ intervalFace D 1 := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, SSet.comp_const, Category.assoc, lift_fst, Category.comp_id]
    · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, lift_snd,
        SSet.comp_const, SSet.stdSimplex.δ_zero_eq_const]
  change SSet.stdSimplex.δ (0 : Fin 2) ≫ intervalEdge y ≫ (cylinderOver g).left = _
  rw [← Category.assoc, h, Category.assoc]
  exact congrArg (SSet.const y ≫ ·) (congrArg Over.Hom.left (cylinderOver_atTarget g))

/-- The dependent-product interval correspondence is Cartesian over the
walking arrow. Nondegenerate base edges lift by the universal cylinder,
and degenerate base edges lift by degenerate edges. -/
theorem isCartesianFibration_totalOver {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C) : IsCartesianFibration (totalOver g).hom := by
  let : InnerFibration (totalOver g).hom := innerFibration_totalOver g
  refine ⟨inferInstance, ?_⟩
  intro f y hy
  have degenerateLift (i : Fin 2) (hf : f = color I i) :
      ∃ f' : (I : SSet.{u}) ⟶ (totalOver g).left,
        SSet.stdSimplex.δ (0 : Fin 2) ≫ f' = y ∧ f' ≫ (totalOver g).hom = f ∧
          IsCartesianEdge (totalOver g).hom f' := by
    let z := SSet.yonedaEquiv y
    refine ⟨SSet.const z, ?_, ?_, isPCartesianEdge_const _ _⟩
    · rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    · rw [SSet.const_comp, ← SSet.yonedaEquiv_comp]
      rw [hy, hf, SSet.comp_const, SSet.yonedaEquiv_const]
  rcases intervalEdge_cases f with h0 | h | h1
  · exact degenerateLift 0 h0
  · subst f
    rw [Category.comp_id, SSet.stdSimplex.δ_zero_eq_const] at hy
    let z : (Δ[0] : SSet.{u}) ⟶ correspondenceFiber (totalOver g).hom 1 :=
      pullback.lift y (𝟙 _) (hy.trans (Category.id_comp _).symm)
    let w := SSet.yonedaEquiv (z ≫ (targetFiberIso g).inv)
    refine ⟨(crossEdgeOver g w).left, ?_, Over.w _, crossEdgeOver_isCartesian g w⟩
    rw [crossEdgeOver_atTarget, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    rw [Category.assoc, Iso.inv_hom_id_assoc, pullback.lift_fst]
  · exact degenerateLift 1 h1

/-- The model correspondence has a Cartesian projection. -/
theorem isCartesianFibration_correspondence {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C) : IsCartesianFibration (correspondence g).projection :=
  isCartesianFibration_totalOver g

/-- **HTT Proposition 5.2.1.3(1).** Every functor of quasicategories is
associated to a Cartesian interval correspondence whose specified
endpoint comparisons are isomorphisms. -/
theorem exists_cartesianIntervalCorrespondence {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (g : D ⟶ C) : ∃ M : IntervalCorrespondence C D,
      IsCartesianFibration M.projection ∧ IsIso M.source ∧ IsIso M.target ∧ M.IsAssociatedRight g :=
  ⟨correspondence g, isCartesianFibration_correspondence g, inferInstance, inferInstance,
    isAssociatedRight g⟩

/-- An equivalence over a categorical fibration can be factored through a
trivial Kan fibration with a retraction over the original base. -/
private theorem exists_retractedFactorization {X Y S : SSet.{u}} (s : X ⟶ Y) (p : Y ⟶ S)
    (hp : categoricalFibrations (s ≫ p)) (hs : categoricalEquivalences s) :
    ∃ (W : SSet.{u}) (i : X ⟶ W) (r : W ⟶ Y) (v : W ⟶ X),
      i ≫ r = s ∧ categoricalEquivalences i ∧ (monomorphisms SSet.{u}).rlp r ∧
      i ≫ v = 𝟙 X ∧ v ≫ s ≫ p = r ≫ p := by
  let F := factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp s
  have hi : categoricalEquivalences F.i := categoricalEquivalences.of_postcomp F.i F.p
    (categoricalEquivalence_of_rlp_monomorphisms F.hp) (F.fac.symm ▸ hs)
  have sq : CommSq (𝟙 X) F.i (s ≫ p) (F.p ≫ p) := ⟨by
    rw [Category.id_comp, ← Category.assoc, F.fac]⟩
  obtain ⟨v⟩ := ((hp F.i ⟨F.hi, hi⟩).sq_hasLift sq).exists_lift
  exact ⟨F.Z, F.i, F.p, v.l, F.fac, hi, F.hp, v.fac_left, v.fac_right⟩

/-- Extend prescribed data in the source when the image of the data already
extends over the target, preserving the original map to the base. -/
private theorem exists_extension_over_of_image_extension {X Y S A B : SSet.{u}}
    (s : X ⟶ Y) (p : Y ⟶ S) (hp : categoricalFibrations (s ≫ p)) (hs : categoricalEquivalences s)
    (j : A ⟶ B) [Mono j] (a : A ⟶ X) (b : B ⟶ Y) (w : a ≫ s = j ≫ b) :
    ∃ l : B ⟶ X, j ≫ l = a ∧ l ≫ s ≫ p = b ≫ p := by
  obtain ⟨W, i, r, v, hi, _, hr, hiv, hv⟩ := exists_retractedFactorization s p hp hs
  have sq : CommSq (a ≫ i) j r b := ⟨by rw [Category.assoc, hi, w]⟩
  obtain ⟨l⟩ := ((hr j inferInstance).sq_hasLift sq).exists_lift
  refine ⟨l.l ≫ v, ?_, ?_⟩
  · rw [← Category.assoc, l.fac_left, Category.assoc, hiv, Category.comp_id]
  · rw [Category.assoc, hv, ← Category.assoc, l.fac_right]

private theorem isCartesianEdge_of_image_of_equivalence {X Y S : SSet.{u}}
    (s : X ⟶ Y) (p : Y ⟶ S) (hp : categoricalFibrations (s ≫ p)) (hs : categoricalEquivalences s)
    (e : (I : SSet.{u}) ⟶ X) (he : IsCartesianEdge p (e ≫ s)) : IsCartesianEdge (s ≫ p) e := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn] at he ⊢
  intro n a b sq hedge
  have sq' : CommSq (a ≫ s) (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι p b :=
    ⟨(Category.assoc _ _ _).trans sq.w⟩
  obtain ⟨fill⟩ := (he n sq' (by rw [← Category.assoc, hedge])).exists_lift
  obtain ⟨l, h₁, h₂⟩ := exists_extension_over_of_image_extension s p hp hs _ a fill.l fill.fac_left.symm
  exact CommSq.HasLift.mk' ⟨l, h₁, h₂.trans fill.fac_right⟩

private theorem mono_lastOuterHornFinalEdge (n : ℕ) :
    Mono (LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} n) := by
  let e := LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} n
  let j := (horn (0 + n + 2) (Fin.last (0 + n + 2)) :
    (Δ[0 + n + 2] : SSet.{u}).Subcomplex).ι
  suffices Mono (e ≫ j) from mono_of_mono e j
  rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_comp_inclusion]
  have hlt : (Fin.last (0 + n + 1)).castSucc < Fin.last (0 + n + 2) := Fin.castSucc_lt_last _
  let q := SimplexCategory.mkOfLe (Fin.last (0 + n + 1)).castSucc
    (Fin.last (0 + n + 2)) hlt.le
  let : Mono q := by
    apply SimplexCategory.mono_iff_injective.2
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hlt.ne hab).elim
    · exact (hlt.ne hab.symm).elim
    · rfl
  change Mono (SSet.stdSimplex.map q)
  have hApp (d : SimplexCategoryᵒᵖ) : Mono ((SSet.stdSimplex.map q).app d) := by
    apply (mono_iff_injective _).2
    intro x y h
    apply stdSimplex.objEquiv.injective
    apply (cancel_mono q).1
    exact congrArg stdSimplex.objEquiv h
  exact NatTrans.mono_of_mono_app _

private theorem isCartesianEdge_image_of_rlp_monomorphisms {X Y S : SSet.{u}}
    (r : X ⟶ Y) (p : Y ⟶ S) (hr : (monomorphisms SSet.{u}).rlp r)
    (e : (I : SSet.{u}) ⟶ X) (he : IsCartesianEdge (r ≫ p) e) :
    IsCartesianEdge p (e ≫ r) := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn] at he ⊢
  intro n a b sq h
  let k := LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} n
  let : Mono k := mono_lastOuterHornFinalEdge n
  have edgeSq : CommSq e k r a := ⟨h.symm⟩
  obtain ⟨liftHorn⟩ := ((hr k inferInstance).sq_hasLift edgeSq).exists_lift
  have sq' : CommSq liftHorn.l (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι (r ≫ p) b := ⟨by
    rw [← Category.assoc, liftHorn.fac_right, sq.w]⟩
  obtain ⟨l⟩ := (he n sq' liftHorn.fac_left).exists_lift
  exact CommSq.HasLift.mk' ⟨l.l ≫ r, by rw [← Category.assoc, l.fac_left, liftHorn.fac_right],
    by rw [Category.assoc, l.fac_right]⟩

/-- A categorical equivalence over the base between categorical fibrations
preserves and reflects Cartesian edges. -/
theorem isCartesianEdge_iff_of_equivalence_over {X Y S : SSet.{u}}
    (s : X ⟶ Y) (p : Y ⟶ S) (hp : categoricalFibrations p)
    (hsp : categoricalFibrations (s ≫ p)) (hs : categoricalEquivalences s)
    (e : (I : SSet.{u}) ⟶ X) :
    IsCartesianEdge (s ≫ p) e ↔ IsCartesianEdge p (e ≫ s) := by
  refine ⟨?_, isCartesianEdge_of_image_of_equivalence s p hsp hs e⟩
  intro he
  obtain ⟨W, i, r, v, hi, hCatI, hr, hiv, hv⟩ := exists_retractedFactorization s p hsp hs
  have hvEquiv : categoricalEquivalences v := categoricalEquivalences.of_precomp i v hCatI
    (hiv.symm ▸ categoricalEquivalences.id_mem _)
  have hvFib : categoricalFibrations (v ≫ s ≫ p) := by
    rw [hv]
    exact categoricalFibrations.comp_mem _ _ (fun _ _ k hk ↦ hr k hk.1) hp
  have hImage : IsCartesianEdge (s ≫ p) ((e ≫ i) ≫ v) := by
    rw [Category.assoc, hiv, Category.comp_id]
    exact he
  have hLift := isCartesianEdge_of_image_of_equivalence v (s ≫ p) hvFib hvEquiv (e ≫ i) hImage
  rw [hv] at hLift
  have hCart := isCartesianEdge_image_of_rlp_monomorphisms r p hr (e ≫ i) hLift
  rwa [Category.assoc, hi] at hCart

/-- **HTT Proposition 5.2.1.3(2).** The associated right functor is carried
in either direction by a categorical equivalence of Cartesian correspondences
which commutes with the specified source and target diagrams. -/
theorem isAssociatedRight_iff_of_equivalence {C D : SSet.{u}}
    (M₀ M : IntervalCorrespondence C D) (s : M₀.total ⟶ M.total) (g : D ⟶ C)
    (w : s ≫ M.projection = M₀.projection)
    (hs₀ : M₀.sourceInclusion ≫ s = M.sourceInclusion)
    (hs₁ : M₀.targetInclusion ≫ s = M.targetInclusion) (hs : categoricalEquivalences s)
    (h₀ : IsCartesianFibration M₀.projection) (h : IsCartesianFibration M.projection) :
    M₀.IsAssociatedRight g ↔ M.IsAssociatedRight g := by
  have hFib := h.categoricalFibrations
  have h₀Fib : categoricalFibrations (s ≫ M.projection) := w.symm ▸ h₀.categoricalFibrations
  constructor
  · rintro ⟨F, hF⟩
    refine ⟨⟨F.hom ≫ s, ?_, ?_, ?_⟩, ?_⟩
    · rw [Category.assoc, w, F.over]
    · rw [← Category.assoc, F.atSource, Category.assoc, hs₀]
    · rw [← Category.assoc, F.atTarget, hs₁]
    · intro y
      rw [← Category.assoc]
      exact (isCartesianEdge_iff_of_equivalence_over s M.projection hFib h₀Fib hs _).1
        (w.symm ▸ hF y)
  · rintro ⟨F, hF⟩
    obtain ⟨W, i, r, v, hi, hiEquiv, hr, hiv, hv⟩ := exists_retractedFactorization s M.projection h₀Fib hs
    have hrEquiv : categoricalEquivalences r := categoricalEquivalence_of_rlp_monomorphisms hr
    have hvEquiv : categoricalEquivalences v := categoricalEquivalences.of_precomp i v hiEquiv
      (hiv.symm ▸ categoricalEquivalences.id_mem _)
    have hrFib : categoricalFibrations (r ≫ M.projection) :=
      categoricalFibrations.comp_mem _ _ (fun _ _ q hq ↦ hr q hq.1) hFib
    have hvOver : v ≫ M₀.projection = r ≫ M.projection := by rw [← w, hv]
    let j := D ◁ (boundary 1).ι
    have hMonoApp (d : SimplexCategoryᵒᵖ) : Mono (j.app d) := by
      apply (mono_iff_injective _).2
      rintro ⟨a, x⟩ ⟨b, y⟩ e
      change (a, x.1) = (b, y.1) at e
      exact Prod.ext (congrArg (fun z : D.obj d × (I : SSet.{u}).obj d ↦ z.1) e)
        (Subtype.ext (congrArg (fun z : D.obj d × (I : SSet.{u}).obj d ↦ z.2) e))
    let : Mono j := NatTrans.mono_of_mono_app j
    let a := boundaryOneFamily (g ≫ M₀.sourceInclusion) M₀.targetInclusion
    have sq : CommSq (a ≫ i) j r F.hom := ⟨by
      rw [Category.assoc, hi]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨z, x⟩
      let k := stdSimplex.asOrderHom x.1 0
      have hx : x = boundaryEndpointSimplex k := boundaryOne_is_endpoint x
      change s.app d (a.app d (z, x)) = F.hom.app d (z, x.1)
      rw [hx, boundaryOneFamily_app_endpoint]
      by_cases hk : k = 0
      · rw [hk, ite_eq_left rfl]
        have hLeft := ConcreteCategory.congr_hom (NatTrans.congr_app F.atSource d) z
        have hComp := ConcreteCategory.congr_hom
          (NatTrans.congr_app (Category.assoc g _ _ |>.trans (congrArg (g ≫ ·) hs₀)) d) z
        exact hComp.trans hLeft.symm
      · have hk' : k = 1 := (show ∀ j : Fin 2, j ≠ 0 → j = 1 by decide) k hk
        rw [hk', ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
        have hRight := ConcreteCategory.congr_hom (NatTrans.congr_app F.atTarget d) z
        have hComp := ConcreteCategory.congr_hom (NatTrans.congr_app hs₁ d) z
        exact hComp.trans hRight.symm⟩
    obtain ⟨l⟩ := ((hr j inferInstance).sq_hasLift sq).exists_lift
    have hBoundary : j ≫ l.l ≫ v = a := by
      rw [← Category.assoc, l.fac_left, Category.assoc, hiv, Category.comp_id]
    have hEnd (k : Fin 2) : IntervalCorrespondence.intervalFace D k ≫ (l.l ≫ v) =
        if k = 0 then g ≫ M₀.sourceInclusion else M₀.targetInclusion := by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro z
      let x : (∂Δ[1] : SSet.{u}).obj d := boundaryEndpointSimplex k
      let pair : (D ⊗ (∂Δ[1] : SSet.{u})).obj d := (z, x)
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hBoundary d) pair).trans
        (boundaryOneFamily_app_endpoint _ _ k z)
    refine ⟨⟨l.l ≫ v, ?_, hEnd 0, hEnd 1⟩, ?_⟩
    · rw [Category.assoc, hvOver, ← Category.assoc, l.fac_right, F.over]
    · intro y
      let e := IntervalCorrespondence.intervalEdge y ≫ l.l
      have he : IsCartesianEdge M.projection (e ≫ r) := by
        dsimp only [e]
        rw [Category.assoc, l.fac_right]
        exact hF y
      have hrCart := (isCartesianEdge_iff_of_equivalence_over r M.projection
        hFib hrFib hrEquiv e).2 he
      have hvCart := (isCartesianEdge_iff_of_equivalence_over v M₀.projection
        h₀.categoricalFibrations (hvOver.symm ▸ hrFib) hvEquiv e).1 (hvOver.symm ▸ hrCart)
      simpa only [e, Category.assoc] using hvCart

end

end HigherToposTheory.CartesianIntervalCorrespondence
