module

import HigherToposTheory.Chapter1.EuclideanSpherePowerHomology
import HigherToposTheory.Chapter1.SphereClassExtension
import HigherToposTheory.Chapter1.SphereExtendsToBall
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Rat.Init
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Discriminating singular homology consumers for `SpherePower.powerMap`

We verify that `SpherePower.singularHomology_map_powerMap` and
`SpherePower.singularHomology_map_powerMap_zero_deg` produce nontrivial topological
and coefficient-sensitive consequences for the literal Euclidean two-sphere power maps:

1. Distinct natural exponents `k₁ ≠ k₂` induce distinct endomorphisms of integral `H₂(S²; ℤ)`
   and therefore are not freely homotopic (in particular `powerMap o 2` is neither nullhomotopic
   nor homotopic to the identity).
2. For `k = 2`:
   - on `H₂(S²; ℤ) ≅ ℤ`, the induced map is nonzero, non-identity, and not an isomorphism;
   - on `H₂(S²; ZMod 2) ≅ ZMod 2`, the homology group is nontrivial while the induced map is `0`;
   - on `H₂(S²; ZMod 3)`, `H₂(S²; ℤ[1/2])`, and `H₂(S²; ℚ)`, the homology group is nontrivial
     and the induced map is an isomorphism.
3. For every `k ≥ 1`, `powerMap o k` does not extend to the closed unit 3-ball (proved from
   contractibility of the ball and `H₂(S²; ℤ) ≅ ℤ`), whereas `powerMap o 0` does extend.
4. On degree-0 integral homology `H₀(S²; ℤ) ≅ ℤ`, `powerMap o 2` acts as `𝟙` and not `2 • 𝟙`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicTopology Metric
open HigherToposTheory HigherToposTheory.SpherePower

namespace HigherToposTheoryExamples.EuclideanSpherePowerHomology

noncomputable section

private abbrev H (R : AddCommGrpCat.{0}) (n : ℕ) : TopCat.{0} ⥤ AddCommGrpCat.{0} :=
  (singularHomologyFunctor AddCommGrpCat.{0} n).obj R

private theorem nontrivial_of_iso {A B : AddCommGrpCat.{0}} (e : A ≅ B) [Nontrivial B] :
    Nontrivial A :=
  let ⟨x, y, hxy⟩ := exists_pair_ne B
  ⟨⟨e.inv x, e.inv y, fun h => hxy <| by
    have := congrArg e.hom h
    simpa only [Iso.inv_hom_id_apply] using this⟩⟩

private theorem nsmul_id_ne_of_ne {A : AddCommGrpCat.{0}} (e : A ≅ AddCommGrpCat.of ℤ)
    {k₁ k₂ : ℕ} (h : k₁ ≠ k₂) :
    k₁ • 𝟙 A ≠ k₂ • 𝟙 A := by
  intro heq
  have hconj : e.inv ≫ (k₁ • 𝟙 A) ≫ e.hom = e.inv ≫ (k₂ • 𝟙 A) ≫ e.hom := by
    rw [heq]
  simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp,
    Iso.inv_hom_id] at hconj
  have h1 := ConcreteCategory.congr_hom hconj (1 : ℤ)
  change k₁ • (1 : ℤ) = k₂ • (1 : ℤ) at h1
  simp only [nsmul_eq_mul, mul_one] at h1
  exact h (Int.ofNat.inj h1)

private theorem isIso_nsmul_id_of_iso {A B : AddCommGrpCat.{0}} (e : A ≅ B) (k : ℕ)
    (hB : IsIso (k • 𝟙 B)) : IsIso (k • 𝟙 A) := by
  have h : k • 𝟙 A = e.hom ≫ (k • 𝟙 B) ≫ e.inv := by
    rw [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp, Iso.hom_inv_id]
  rw [h]
  infer_instance

/-- Distinct natural exponents induce distinct maps on integral `H₂(S²; ℤ)` and are not freely
homotopic. -/
theorem powerMap_not_homotopic_of_ne (o : EuclideanSphere 2) {k₁ k₂ : ℕ} (h : k₁ ≠ k₂) :
    (H (AddCommGrpCat.of ℤ) 2).map (TopCat.ofHom (powerMap o k₁)) ≠
      (H (AddCommGrpCat.of ℤ) 2).map (TopCat.ofHom (powerMap o k₂)) ∧
    ¬ (powerMap o k₁).Homotopic (powerMap o k₂) := by
  obtain ⟨e⟩ := nonempty_singularHomologySphereTwoIso (AddCommGrpCat.of ℤ)
  have hne : (H (AddCommGrpCat.of ℤ) 2).map (TopCat.ofHom (powerMap o k₁)) ≠
      (H (AddCommGrpCat.of ℤ) 2).map (TopCat.ofHom (powerMap o k₂)) := by
    rw [singularHomology_map_powerMap o k₁ _ (by decide),
      singularHomology_map_powerMap o k₂ _ (by decide)]
    exact nsmul_id_ne_of_ne e h
  refine ⟨hne, fun hhom => hne ?_⟩
  exact singularHomology_map_eq_of_homotopic
    (f := TopCat.ofHom (powerMap o k₁)) (g := TopCat.ofHom (powerMap o k₂))
    hhom (AddCommGrpCat.of ℤ) 2

/-- Coefficient-sensitive behavior of `powerMap o 2` on `H₂(S²; R)` across `ℤ`, `ZMod 2`,
`ZMod 3`, `ℤ[1/2]`, and `ℚ`. -/
theorem powerMap_two_coefficients (o : EuclideanSphere 2) :
    let p2 : TopCat.of (EuclideanSphere 2) ⟶ TopCat.of (EuclideanSphere 2) :=
      TopCat.ofHom (powerMap o 2)
    (Nontrivial ((H (AddCommGrpCat.of ℤ) 2).obj (TopCat.of (EuclideanSphere 2))) ∧
      (H (AddCommGrpCat.of ℤ) 2).map p2 ≠ 0 ∧
      (H (AddCommGrpCat.of ℤ) 2).map p2 ≠ 𝟙 _ ∧
      ¬ IsIso ((H (AddCommGrpCat.of ℤ) 2).map p2)) ∧
    (Nontrivial ((H (AddCommGrpCat.of (ZMod 2)) 2).obj (TopCat.of (EuclideanSphere 2))) ∧
      (H (AddCommGrpCat.of (ZMod 2)) 2).map p2 = 0) ∧
    (Nontrivial ((H (AddCommGrpCat.of (ZMod 3)) 2).obj (TopCat.of (EuclideanSphere 2))) ∧
      IsIso ((H (AddCommGrpCat.of (ZMod 3)) 2).map p2)) ∧
    (Nontrivial ((H (AddCommGrpCat.of (Localization.Away (2 : ℤ))) 2).obj
        (TopCat.of (EuclideanSphere 2))) ∧
      IsIso ((H (AddCommGrpCat.of (Localization.Away (2 : ℤ))) 2).map p2)) ∧
    (Nontrivial ((H (AddCommGrpCat.of ℚ) 2).obj (TopCat.of (EuclideanSphere 2))) ∧
      IsIso ((H (AddCommGrpCat.of ℚ) 2).map p2)) := by
  intro p2
  obtain ⟨eℤ⟩ := nonempty_singularHomologySphereTwoIso (AddCommGrpCat.of ℤ)
  obtain ⟨e2⟩ := nonempty_singularHomologySphereTwoIso (AddCommGrpCat.of (ZMod 2))
  obtain ⟨e3⟩ := nonempty_singularHomologySphereTwoIso (AddCommGrpCat.of (ZMod 3))
  obtain ⟨eLoc⟩ :=
    nonempty_singularHomologySphereTwoIso (AddCommGrpCat.of (Localization.Away (2 : ℤ)))
  obtain ⟨eℚ⟩ := nonempty_singularHomologySphereTwoIso (AddCommGrpCat.of ℚ)
  have hLocNt : Nontrivial (Localization.Away (2 : ℤ)) := ⟨⟨0, 1, fun h => by
    have h1 : algebraMap ℤ (Localization.Away (2 : ℤ)) 1 = 0 := by
      rw [map_one]; exact h.symm
    obtain ⟨⟨c, k, hk⟩, hc⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers (2 : ℤ))
      (Localization.Away (2 : ℤ)) 1).1 h1
    rw [mul_one] at hc
    exact pow_ne_zero k (by decide : (2 : ℤ) ≠ 0) (hk.trans hc)⟩⟩
  refine ⟨⟨nontrivial_of_iso eℤ, ?_, ?_, ?_⟩, ⟨nontrivial_of_iso e2, ?_⟩,
    ⟨nontrivial_of_iso e3, ?_⟩, ⟨nontrivial_of_iso eLoc, ?_⟩, ⟨nontrivial_of_iso eℚ, ?_⟩⟩
  · rw [singularHomology_map_powerMap o 2 _ (by decide)]
    simpa only [zero_nsmul] using nsmul_id_ne_of_ne eℤ (k₁ := 2) (k₂ := 0) (by decide)
  · rw [singularHomology_map_powerMap o 2 _ (by decide)]
    simpa only [one_nsmul] using nsmul_id_ne_of_ne eℤ (k₁ := 2) (k₂ := 1) (by decide)
  · intro hIso
    rw [singularHomology_map_powerMap o 2 _ (by decide)] at hIso
    have hZ : IsIso (2 • 𝟙 (AddCommGrpCat.of ℤ)) := isIso_nsmul_id_of_iso eℤ.symm 2 hIso
    let g : AddCommGrpCat.of ℤ ⟶ AddCommGrpCat.of ℤ := inv (2 • 𝟙 (AddCommGrpCat.of ℤ))
    have h1 := ConcreteCategory.congr_hom (IsIso.inv_hom_id (2 • 𝟙 (AddCommGrpCat.of ℤ))) (1 : ℤ)
    change 2 • g (1 : ℤ) = (1 : ℤ) at h1
    rw [nsmul_eq_mul] at h1
    omega
  · rw [singularHomology_map_powerMap o 2 _ (by decide)]
    apply (cancel_mono e2.hom).1
    rw [zero_comp, Preadditive.nsmul_comp, Category.id_comp]
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change 2 • e2.hom x = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · rw [singularHomology_map_powerMap o 2 _ (by decide)]
    apply isIso_nsmul_id_of_iso e3 2
    let u : (ZMod 3)ˣ := ZMod.unitOfCoprime 2 (by decide)
    have hu : (u : ZMod 3) = (2 : ZMod 3) := ZMod.coe_unitOfCoprime 2 (by decide)
    let invR : AddCommGrpCat.of (ZMod 3) ⟶ AddCommGrpCat.of (ZMod 3) :=
      AddCommGrpCat.ofHom (AddMonoidHom.mulLeft ((u⁻¹ : (ZMod 3)ˣ) : ZMod 3))
    refine ⟨⟨invR, ?_, ?_⟩⟩
    · apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
      change ((u⁻¹ : (ZMod 3)ˣ) : ZMod 3) * (2 • x) = x
      rw [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, ← hu, Units.inv_mul, one_mul]
    · apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
      change 2 • (((u⁻¹ : (ZMod 3)ˣ) : ZMod 3) * x) = x
      rw [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, ← hu, Units.mul_inv, one_mul]
  · rw [singularHomology_map_powerMap o 2 _ (by decide)]
    apply isIso_nsmul_id_of_iso eLoc 2
    let S := Localization.Away (2 : ℤ)
    let u : Sˣ := (IsLocalization.Away.algebraMap_isUnit (S := S) (2 : ℤ)).unit
    have hu : (u : S) = (2 : S) := by
      change algebraMap ℤ S (2 : ℤ) = (2 : S); simp
    let invR : AddCommGrpCat.of S ⟶ AddCommGrpCat.of S :=
      AddCommGrpCat.ofHom (AddMonoidHom.mulLeft ((u⁻¹ : Sˣ) : S))
    refine ⟨⟨invR, ?_, ?_⟩⟩
    · apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
      change ((u⁻¹ : Sˣ) : S) * (2 • x) = x
      rw [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, ← hu, Units.inv_mul, one_mul]
    · apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
      change 2 • (((u⁻¹ : Sˣ) : S) * x) = x
      rw [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, ← hu, Units.mul_inv, one_mul]
  · rw [singularHomology_map_powerMap o 2 _ (by decide)]
    apply isIso_nsmul_id_of_iso eℚ 2
    let invR : AddCommGrpCat.of ℚ ⟶ AddCommGrpCat.of ℚ :=
      AddCommGrpCat.ofHom (AddMonoidHom.mulLeft (2 : ℚ)⁻¹)
    refine ⟨⟨invR, ?_, ?_⟩⟩
    · apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
      change (2 : ℚ)⁻¹ * (2 • x) = x
      rw [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, inv_mul_cancel₀ (by norm_num), one_mul]
    · apply AddCommGrpCat.hom_ext; apply AddMonoidHom.ext; intro x
      change 2 • ((2 : ℚ)⁻¹ * x) = x
      rw [nsmul_eq_mul, Nat.cast_ofNat, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]

/-- Every positive power map `powerMap o k` (`k ≥ 1`) fails to extend to the closed unit 3-ball,
whereas `powerMap o 0` does extend. -/
theorem powerMap_extension_contrast (o : EuclideanSphere 2) :
    (∀ k : ℕ, 1 ≤ k →
      ¬ ∃ g : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSphere 2),
        g.comp (SphereExtendsToBall.sphereInclusion 2) = powerMap o k) ∧
    (∃ g : C(closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, EuclideanSphere 2),
      g.comp (SphereExtendsToBall.sphereInclusion 2) = powerMap o 0) := by
  constructor
  · intro k hk ⟨g, hg⟩
    obtain ⟨eℤ⟩ := nonempty_singularHomologySphereTwoIso (AddCommGrpCat.of ℤ)
    have : ContractibleSpace (TopCat.of (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
    have hBall0 : IsZero ((H (AddCommGrpCat.of ℤ) 2).obj
        (TopCat.of (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1))) :=
      isZero_singularHomology_of_contractible _ (AddCommGrpCat.of ℤ) (n := 2) (by decide)
    have hfac : TopCat.ofHom (powerMap o k) =
        TopCat.ofHom (SphereExtendsToBall.sphereInclusion 2) ≫ TopCat.ofHom g := by
      rw [← hg]; rfl
    have hmap0 : (H (AddCommGrpCat.of ℤ) 2).map (TopCat.ofHom (powerMap o k)) = 0 := by
      rw [hfac, (H (AddCommGrpCat.of ℤ) 2).map_comp,
        hBall0.eq_of_src ((H (AddCommGrpCat.of ℤ) 2).map (TopCat.ofHom g)) 0, comp_zero]
    rw [singularHomology_map_powerMap o k _ (by decide)] at hmap0
    have hne := nsmul_id_ne_of_ne eℤ (k₁ := k) (k₂ := 0) (by omega)
    rw [zero_nsmul] at hne
    exact hne hmap0
  · apply (classAt_eq_one_iff_extends o (powerMap o 0) (powerMap_pole o 0)).1
    have h := classAt_comp_powerMap o 0 (ContinuousMap.id (EuclideanSphere 2)) rfl
    rw [pow_zero] at h
    exact h

/-- Degree-0 sharpness: `powerMap o 2` acts as the identity on `H₀(S²; ℤ) ≅ ℤ`, not as `2 • 𝟙`. -/
theorem powerMap_two_zero_deg_sharpness (o : EuclideanSphere 2) :
    (H (AddCommGrpCat.of ℤ) 0).map (TopCat.ofHom (powerMap o 2)) = 𝟙 _ ∧
      (H (AddCommGrpCat.of ℤ) 0).map (TopCat.ofHom (powerMap o 2)) ≠
        2 • 𝟙 ((H (AddCommGrpCat.of ℤ) 0).obj (TopCat.of (EuclideanSphere 2))) := by
  refine ⟨singularHomology_map_powerMap_zero_deg o 2 (AddCommGrpCat.of ℤ), ?_⟩
  rw [singularHomology_map_powerMap_zero_deg o 2 (AddCommGrpCat.of ℤ)]
  have hne := nsmul_id_ne_of_ne (singularHomologyZeroSphereTwoIso (AddCommGrpCat.of ℤ))
    (k₁ := 1) (k₂ := 2) (by decide)
  simpa only [one_nsmul] using hne

end

end HigherToposTheoryExamples.EuclideanSpherePowerHomology
