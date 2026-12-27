import HigherToposTheory

open HigherToposTheory.EtaleSchemeComponents

example : List Lean.Name :=
  [``restrictedEtaleYoneda, ``restrictedEtaleYoneda_isSheaf, ``coproductRestriction,
    ``coproductRestriction_imageSieve, ``sheafifyCoproductRestriction,
    ``toSheafify_coproductRestriction]
