import JetTaylor

/-!
# Cost-by-cost elimination of the Taylor remainder

The ring R can be a polynomial ring in the fugacity. A is the coefficient
ring of the cleared relation in the jet variables.
-/
namespace PottsMixed
noncomputable section

open MvPolynomial

variable {ι A R : Type*} [CommRing A] [CommRing R]

/-- Tail of a power series after removing its common factor X^S. -/
def shift (S : ℕ) (u : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk (fun n => PowerSeries.coeff (n+S) u)

/-- Keep all coefficients strictly below the prescribed cost. -/
def cut (S : ℕ) (u : PowerSeries R) : PowerSeries R :=
  u - PowerSeries.X ^ S * shift S u

theorem coeff_cut (S n : ℕ) (u : PowerSeries R) :
    PowerSeries.coeff n (cut S u) = if n < S then PowerSeries.coeff n u else 0 := by
  unfold cut
  rw [map_sub]
  split
  · rename_i h
    rw [PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) n h, sub_zero]
  · rename_i h
    obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [hk, Nat.add_comm S k, PowerSeries.coeff_X_pow_mul]
    simp [shift]

theorem leading_mul (h : ℕ) (u v : PowerSeries R)
    (hu : ∀ n < h, PowerSeries.coeff n u = 0) :
    PowerSeries.coeff h (u * v) =
    PowerSeries.coeff h u * PowerSeries.coeff 0 v := by
  obtain ⟨q,hq⟩ := PowerSeries.X_pow_dvd_iff.mpr hu
  rw [hq, mul_assoc]
  have aux (w : PowerSeries R) :
      PowerSeries.coeff h (PowerSeries.X ^ h * w) = PowerSeries.coeff 0 w := by
    simpa using PowerSeries.coeff_X_pow_mul w h 0
  rw [aux, aux]
  simp [PowerSeries.coeff_zero_eq_constantCoeff]

variable [DecidableEq ι]

/-- The selected indices are truncated and all other jets are left intact. -/
def clip (I : Finset ι) (S : ℕ) (x : ι → PowerSeries R) (i : ι) :=
  if i ∈ I then cut S (x i) else x i

/-- Equation (R). Costs below h vanish in each evaluated selected partial.
This statement also applies if some partials have higher order or vanish. -/
theorem linearization [Fintype ι] (f : A →+* PowerSeries R) (x : ι → PowerSeries R)
    (P : MvPolynomial ι A) (I : Finset ι) (h S : ℕ)
    (hrel : eval₂Hom f x P = 0) (hlt : h < S)
    (hfirst : ∀ i ∈ I, ∀ n < h,
      PowerSeries.coeff n (eval₂Hom f x (pderiv i P)) = 0) :
    (∑ i ∈ I, PowerSeries.coeff h (eval₂Hom f x (pderiv i P)) *
      PowerSeries.coeff S (x i)) =
    -PowerSeries.coeff (S+h) (eval₂Hom f (clip I S x) P) := by
  let v : ι → PowerSeries R := fun i => if i ∈ I then shift S (x i) else 0
  have hc : clip I S x = fun i => x i - PowerSeries.X ^ S * v i := by
    funext i
    by_cases hi : i ∈ I <;> simp [clip, v, hi, cut]
  obtain ⟨r, hr⟩ := taylor f x v (PowerSeries.X ^ S) P
  have hzero : PowerSeries.coeff (S+h) ((PowerSeries.X ^ S)^2 * r) = 0 := by
    rw [← pow_mul]
    exact PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) _ (by omega)
  rw [hc, hr, hrel, map_add, hzero, add_zero, zero_sub, map_neg, neg_neg,
    Nat.add_comm S h, PowerSeries.coeff_X_pow_mul]
  unfold linear
  rw [map_sum]
  refine Eq.trans ?_ (Finset.sum_subset (Finset.subset_univ I) ?_)
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [leading_mul h _ _ (hfirst i hi)]
    simp [v, hi, shift]
  · intro i _ hi
    simp [v, hi]

omit [DecidableEq ι] in
/-- The selected partials have a common first cost, attained by some index. -/
theorem firstCost [IsDomain A] [CharZero A] {f : A →+* PowerSeries R}
    {x : ι → PowerSeries R} {P : MvPolynomial ι A} (hm : Minimal f x P)
    {I : Finset ι} (hI : I.Nonempty) (hsub : I ⊆ P.vars) :
    ∃ h : ℕ, (∃ i ∈ I, PowerSeries.coeff h (eval₂Hom f x (pderiv i P)) ≠ 0) ∧
      ∀ i ∈ I, ∀ n < h, PowerSeries.coeff n (eval₂Hom f x (pderiv i P)) = 0 := by
  classical
  have hex : ∃ n : ℕ, ∃ i ∈ I, PowerSeries.coeff n (eval₂Hom f x (pderiv i P)) ≠ 0 := by
    obtain ⟨i,hi⟩ := hI
    by_contra! h
    exact evaluated_partial hm (hsub hi) (PowerSeries.ext fun n => by rw [h n i hi, map_zero])
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  intro i hi n hn
  by_contra he
  exact hn.not_ge (Nat.find_min' hex ⟨i,hi,he⟩)

/-- Any nonzero relation must contain a variable when the coefficient
specialization is injective. -/
theorem nonconstant {f : A →+* R} (hf : Function.Injective f)
    {x : ι → R} {P : MvPolynomial ι A} (hm : Minimal f x P) : P.vars.Nonempty := by
  classical
  by_contra hn
  have h0 : ∀ d ∈ P.support, d = (0 : ι →₀ ℕ) := by
    intro d hd
    ext i
    by_contra h
    exact hn ⟨i,(mem_vars i).mpr ⟨d,hd,Finsupp.mem_support_iff.mpr h⟩⟩
  have hc : P = C (MvPolynomial.coeff 0 P) := by
    ext d
    by_cases h : d = 0
    · simp [h]
    · rw [notMem_support_iff.mp (fun hd => h (h0 d hd)), coeff_C, if_neg (Ne.symm h)]
  have he := hm.2.1
  conv_lhs at he => rw [hc, eval₂Hom_C]
  have hz : MvPolynomial.coeff 0 P = 0 := hf (he.trans (map_zero f).symm)
  exact hm.1 (hc.trans (by rw [hz, map_zero]))

/-- An abstract criterion separating the analytic and combinatorial inputs.

For each nonempty list of occurring variables choose a leading group and a
family of additive coefficient tests L(S,j). On a sequence of costs, every
fixed test eventually kills the clipped polynomial. For any nonzero vector
of weights there is one fixed test giving nonzero values at arbitrarily
large costs of that same sequence. In the application, the tests extract
fugacity coefficients at fixed offsets from the extremal volume. -/
def ProfileSeparation (B J : Type*) [AddCommGroup B] (f : A →+* PowerSeries R)
    (x : ι → PowerSeries R) : Prop :=
  ∀ V : Finset ι, V.Nonempty →
      ∃ (I : Finset ι) (costs : Set ℕ) (L : ℕ → J → (R →+ B)),
        I.Nonempty ∧ I ⊆ V ∧
        (∀ P : MvPolynomial ι A, P.vars = V → ∀ h j, ∃ N : ℕ,
          ∀ S ∈ costs, N ≤ S →
            L S j (PowerSeries.coeff (S+h) (eval₂Hom f (clip I S x) P)) = 0) ∧
        (∀ a : ι → R, (∃ i ∈ I, a i ≠ 0) →
          ∃ j, ∀ N : ℕ, ∃ S ∈ costs, N ≤ S ∧
            L S j (∑ i ∈ I, a i * PowerSeries.coeff S (x i)) ≠ 0)

/-- With both profile conditions the polynomial has to vanish formally. -/
theorem noRelation [Fintype ι] [IsDomain A] [CharZero A] {B J : Type*} [AddCommGroup B]
    (f : A →+* PowerSeries R) (hf : Function.Injective f)
    (x : ι → PowerSeries R)
    (separate : ProfileSeparation B J f x) :
    ∀ P : MvPolynomial ι A, eval₂Hom f x P = 0 → P = 0 := by
  intro P hP
  by_contra hn
  obtain ⟨Q,hQ⟩ := minimal_exists f x ⟨P,hn,hP⟩
  obtain ⟨I,costs,L,hI,hV,low,high⟩ := separate Q.vars (nonconstant hf hQ)
  obtain ⟨h,hh,hl⟩ := firstCost hQ hI hV
  obtain ⟨j,hj⟩ := high (fun i => PowerSeries.coeff h (eval₂Hom f x (pderiv i Q))) hh
  obtain ⟨N,hN⟩ := low Q rfl h j
  obtain ⟨S,hs,hle,hne⟩ := hj (max N (h+1))
  apply hne
  rw [linearization f x Q I h S hQ.2.1 (by omega) hl, map_neg, hN S hs (by omega), neg_zero]

end
end PottsMixed
