module

public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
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

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (simplicialSlicePullback_isLeftAdjoint)
open scoped Simplicial

universe u

namespace HigherToposTheory.CartesianIntervalCorrespondence

noncomputable section

private abbrev I := (Δ[1] : SSet.{u})
private abbrev final : I.Subcomplex := stdSimplex.face {1}
private abbrev Final := (final : SSet.{u})

private def finalTerminal : IsTerminal (Final : SSet.{u}) :=
  stdSimplex.isTerminalObj₀.ofIso (stdSimplex.faceSingletonIso (1 : Fin 2))

private abbrev localObject (X : SSet.{u}) : Over Final := Over.mk (finalTerminal.from X)

private def localMap {X Y : SSet.{u}} (g : X ⟶ Y) : localObject X ⟶ localObject Y :=
  Over.homMk g (finalTerminal.hom_ext _ _)

private abbrev colored (A : Over (I : SSet.{u})) : A.left.Subcomplex := final.preimage A.hom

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

private def coloredMap {A B : Over (I : SSet.{u})} (a : A ⟶ B) :
    (colored A : SSet.{u}) ⟶ (colored B : SSet.{u}) :=
  SSet.Subcomplex.lift ((colored A).ι ≫ a.left) (by
    rw [← SSet.Subcomplex.image_eq_range, SSet.Subcomplex.image_le_iff,
      ← SSet.Subcomplex.preimage_comp, Over.w])

@[reassoc]
private theorem coloredMap_ι {A B : Over (I : SSet.{u})} (a : A ⟶ B) :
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

private abbrev totalOver {C D : SSet.{u}} (g : D ⟶ C) : Over (I : SSet.{u}) :=
  pullback (constantToFinal C) (finalPushforward.map (localMap g))

private structure Probe {C D : SSet.{u}} (g : D ⟶ C) (A : Over (I : SSet.{u})) where
  base : A.left ⟶ C
  label : (colored A : SSet.{u}) ⟶ D
  comm : (colored A).ι ≫ base = label ≫ g

private def probeEquiv {C D : SSet.{u}} (g : D ⟶ C) (A : Over (I : SSet.{u})) :
    (A ⟶ totalOver g) ≃ Probe g A where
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

private theorem probeEquiv_ext {C D : SSet.{u}} (g : D ⟶ C) {A : Over (I : SSet.{u})}
    {a b : A ⟶ totalOver g}
    (hb : (probeEquiv g A a).base = (probeEquiv g A b).base)
    (hl : (probeEquiv g A a).label = (probeEquiv g A b).label) : a = b := by
  apply (probeEquiv g A).injective
  cases ha : probeEquiv g A a
  cases hc : probeEquiv g A b
  simp only [ha, hc] at hb hl
  congr 1

private theorem probeEquiv_precomp_base {C D : SSet.{u}} (g : D ⟶ C) {A B : Over (I : SSet.{u})}
    (a : A ⟶ B) (b : B ⟶ totalOver g) :
    (probeEquiv g A (a ≫ b)).base = a.left ≫ (probeEquiv g B b).base := by
  let z : totalOver g ⟶ constantOver C := pullback.fst _ _
  change ((a ≫ b) ≫ z).left ≫ fst C I = a.left ≫ (b ≫ z).left ≫ fst C I
  rw [Category.assoc, Over.comp_left, Category.assoc]

private theorem probeEquiv_precomp_label {C D : SSet.{u}} (g : D ⟶ C) {A B : Over (I : SSet.{u})}
    (a : A ⟶ B) (b : B ⟶ totalOver g) :
    (probeEquiv g A (a ≫ b)).label = coloredMap a ≫ (probeEquiv g B b).label := by
  dsimp only [probeEquiv, Equiv.coe_fn_mk]
  rw [Category.assoc, finalHom_precomp]

end

end HigherToposTheory.CartesianIntervalCorrespondence
