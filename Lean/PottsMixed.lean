import JetTruncation
import JetSpecialize
import ExtremalCost
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# An algebraic independence criterion for families of formal power series

The two hypotheses in ProfileSeparation are the vanishing of coefficients
of clipped expressions and noncancellation of the leading profiles. In the
paper the power series variable counts exchange costs. A coefficient can
be a polynomial in the field fugacity.
-/
namespace PottsMixed

variable {ι A R B J : Type*} [CommRing A] [IsDomain A] [CharZero A]
  [CommRing R] [Algebra A (PowerSeries R)] [AddCommGroup B]

/-- Every finite list is independent if it passes the two profile tests. -/
theorem finiteCriterion [Fintype ι] [DecidableEq ι]
    (x : ι → PowerSeries R) (hf : Function.Injective (algebraMap A (PowerSeries R)))
    (hs : ProfileSeparation B J (algebraMap A (PowerSeries R)) x) :
    AlgebraicIndependent A x := by
  apply algebraicIndependent_iff.mpr
  intro P hP
  exact noRelation _ hf x hs P hP

/-- The family of jets itself can be infinite. The hypothesis only asks
for profile separation on finite restrictions. -/
theorem criterion [DecidableEq ι] (x : ι → PowerSeries R)
    (hf : Function.Injective (algebraMap A (PowerSeries R)))
    (hs : ∀ t : Set ι, t.Finite →
      ProfileSeparation B J (algebraMap A (PowerSeries R)) (fun i : t => x i)) :
    AlgebraicIndependent A x := by
  apply algebraicIndependent_of_finite_type
  intro t ht
  letI : Fintype t := ht.fintype
  exact finiteCriterion _ hf (hs t ht)

end PottsMixed

