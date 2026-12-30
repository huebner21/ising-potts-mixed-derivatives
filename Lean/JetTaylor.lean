import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-!
# Linearization at a chosen cost

The jet variables are indexed by a finite type. Only indices belonging to
the finite set I are changed. Coefficients of P may themselves depend on the
cost and fugacity through the ring homomorphism f.
-/

namespace PottsMixed
noncomputable section

open MvPolynomial

variable {ι A R : Type*} [CommRing A] [CommRing R]

section Taylor
variable [Fintype ι] (f : A →+* R) (x v : ι → R)

/-- The first variation at the full tuple x. -/
def linear (P : MvPolynomial ι A) : R :=
  ∑ i, eval₂Hom f x (pderiv i P) * v i

theorem linear_mul_X (P : MvPolynomial ι A) (j : ι) :
    linear f x v (P * X j) = linear f x v P * x j + eval₂Hom f x P * v j := by
  classical
  unfold linear
  simp only [pderiv_mul, map_add, map_mul, eval₂Hom_X', add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ h
      rw [pderiv_X_of_ne h.symm]
      simp
    · simp

/-- An exact first-order expansion. The remainder is a multiple of z².
No division by a factorial and no assumption on the characteristic are used. -/
theorem taylor (z : R) (P : MvPolynomial ι A) :
    ∃ r : R, eval₂Hom f (fun i => x i - z * v i) P =
      eval₂Hom f x P - z * linear f x v P + z^2 * r := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp [linear]⟩
  | add P Q hp hq =>
    obtain ⟨r, hr⟩ := hp
    obtain ⟨s, hs⟩ := hq
    refine ⟨r + s, ?_⟩
    rw [map_add, hr, hs, map_add]
    simp only [linear, map_add, add_mul, Finset.sum_add_distrib]
    ring
  | mul_X P i hp =>
    obtain ⟨r, hr⟩ := hp
    refine ⟨r * (x i - z * v i) + linear f x v P * v i, ?_⟩
    rw [map_mul, hr, eval₂Hom_X', map_mul, eval₂Hom_X', linear_mul_X]
    ring
end Taylor

section Minimality

/-- The coefficient multiplier for one Euler derivative. -/
theorem euler (i : ι) (P : MvPolynomial ι A) (d : ι →₀ ℕ) :
    coeff d (X i * pderiv i P) = (d i : A) * coeff d P := by
  classical
  conv_lhs => rw [P.as_sum, map_sum, Finset.mul_sum, coeff_sum]
  simp only [X_mul_pderiv_monomial, coeff_smul, coeff_monomial, smul_ite,
    smul_zero, Finset.sum_ite_eq']
  simp only [nsmul_eq_mul]
  split
  · rfl
  · rename_i h
    rw [notMem_support_iff.mp h, mul_zero]

/-- Every variable actually occurring in P contributes a nonzero derivative. -/
theorem occurs [IsDomain A] [CharZero A] {i : ι} {P : MvPolynomial ι A}
    (hi : i ∈ P.vars) : pderiv i P ≠ 0 := by
  obtain ⟨d, hd, he⟩ := (mem_vars i).mp hi
  have hn : (d i : A) ≠ 0 := Nat.cast_ne_zero.mpr (Finsupp.mem_support_iff.mp he)
  intro h
  have hc := euler i P d
  rw [h, mul_zero, coeff_zero] at hc
  exact mul_ne_zero hn (mem_support_iff.mp hd) hc.symm

/-- A partial derivative in an occurring variable strictly lowers total degree. -/
theorem lower_degree {i : ι} {P : MvPolynomial ι A} (hi : i ∈ P.vars) :
    (pderiv i P).totalDegree < P.totalDegree := by
  classical
  have hp : 0 < P.totalDegree := by
    by_contra! h
    have hc := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    rw [hc] at hi
    simp at hi
  conv_lhs => rw [P.as_sum, map_sum]
  refine lt_of_le_of_lt (totalDegree_finsetSum_le (d := P.totalDegree - 1) ?_) (by omega)
  intro d hd
  rw [pderiv_monomial]
  by_cases h : d i = 0
  · simp [h]
  refine le_trans (totalDegree_monomial_le _ _) ?_
  have h₁ : Finsupp.single i 1 ≤ d := Finsupp.single_le_iff.mpr (by omega)
  have he := le_totalDegree hd
  conv_lhs at he => rw [← tsub_add_cancel_of_le h₁,
    Finsupp.sum_add_index' (by simp) (by simp), Finsupp.sum_single_index (by simp)]
  simp only [Function.id_def]
  exact Nat.le_sub_one_of_lt (by omega)

/-- Minimality is among nonzero relations with the very same coefficient map. -/
def Minimal (f : A →+* R) (x : ι → R) (P : MvPolynomial ι A) : Prop :=
  P ≠ 0 ∧ eval₂Hom f x P = 0 ∧
  ∀ Q : MvPolynomial ι A, Q ≠ 0 → eval₂Hom f x Q = 0 → P.totalDegree ≤ Q.totalDegree

theorem minimal_exists (f : A →+* R) (x : ι → R)
    (h : ∃ P : MvPolynomial ι A, P ≠ 0 ∧ eval₂Hom f x P = 0) :
    ∃ P, Minimal f x P := by
  classical
  have h' : ∃ n, ∃ P : MvPolynomial ι A,
      P ≠ 0 ∧ eval₂Hom f x P = 0 ∧ P.totalDegree = n := by
    obtain ⟨P,hP,hE⟩ := h
    exact ⟨_,P,hP,hE,rfl⟩
  obtain ⟨P,hP,hE,hD⟩ := Nat.find_spec h'
  exact ⟨P,hP,hE,fun Q hQ hF => hD.le.trans (Nat.find_min' h' ⟨Q,hQ,hF,rfl⟩)⟩

theorem evaluated_partial [IsDomain A] [CharZero A] {f : A →+* R}
    {x : ι → R} {P : MvPolynomial ι A} (hm : Minimal f x P)
    {i : ι} (hi : i ∈ P.vars) : eval₂Hom f x (pderiv i P) ≠ 0 :=
  fun h => (lower_degree hi).not_ge (hm.2.2 _ (occurs hi) h)
end Minimality

end
end PottsMixed
