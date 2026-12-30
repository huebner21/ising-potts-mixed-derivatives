import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Finite coefficient minors and specialization

The columns are a finite list of monomials in the mixed derivatives, possibly
multiplied by powers of the remaining variable. The row set of coefficients
need not be finite. The ring of entries is smaller than the formal coefficient
field. Only elements of this smaller ring will be specialized.
-/

namespace PottsMixed.JetSpecialize

variable {J I R K L : Type*} [Fintype J] [DecidableEq J]

/-- Restrict the coefficient columns to a square matrix of selected rows. -/
def minor (A : J → I → R) (r : J → I) : Matrix J J R :=
  Matrix.of (fun i j => A j (r i))

/-- A finite family of independent columns, including columns of infinite length,
admits a square invertible restriction to distinct coefficient indices. -/
theorem exists_minor [Field K] {A : J → I → K} (h : LinearIndependent K A) :
    ∃ r : J → I, Function.Injective r ∧ (minor A r).det ≠ 0 := by
  obtain ⟨κ, a, ha, hs, hi⟩ := exists_linearIndependent' K (flip A)
  rw [span_flip_eq_top_iff_linearIndependent.mpr h] at hs
  let B : Module.Basis κ K (J → K) := Module.Basis.mk hi hs.ge
  let e : J ≃ κ := (Pi.basisFun K J).indexEquiv B
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hh : LinearIndependent K (minor A (a ∘ e)).row := hi.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_rows_iff_isUnit.mp hh)).ne_zero

/-- Independence on the selected rows implies independence on the entire row set. -/
theorem independent_of_minor [Field K] {A : J → I → K} (r : J → I)
    (h : (minor A r).det ≠ 0) : LinearIndependent K A := by
  let restrict : (I → K) →ₗ[K] (J → K) :=
    { toFun := fun v => v ∘ r
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact LinearIndependent.of_comp restrict (Matrix.linearIndependent_cols_of_det_ne_zero h)

/-- The determinant in the small ring is nonzero whenever the original columns
are independent over the formal coefficient field. -/
theorem small_ring_minor [CommRing R] [Field K] (A : J → I → R) (φ : R →+* K)
    (h : LinearIndependent K (fun j i => φ (A j i))) :
    ∃ r : J → I, Function.Injective r ∧ (minor A r).det ≠ 0 := by
  obtain ⟨r, hr, hdet⟩ := exists_minor h
  refine ⟨r, hr, fun hz => hdet ?_⟩
  change (φ.mapMatrix (minor A r)).det = 0
  rw [← φ.map_det, hz, map_zero]

/-- An injective specialization of the ring of entries suffices, even if the
formal scalar field contains arbitrary complex coefficients and has no evaluation.
The conclusion allows all scalars of the target field in a proposed relation. -/
theorem specialize [CommRing R] [Field K] [Field L]
    (A : J → I → R) (φ : R →+* K) (ψ : R →+* L)
    (hψ : Function.Injective ψ) (h : LinearIndependent K (fun j i => φ (A j i))) :
    LinearIndependent L (fun j i => ψ (A j i)) := by
  obtain ⟨r, _, hdet⟩ := small_ring_minor A φ h
  apply independent_of_minor r
  change (ψ.mapMatrix (minor A r)).det ≠ 0
  rw [← ψ.map_det]
  exact fun hz => hdet (hψ (hz.trans (map_zero ψ).symm))


/-- Specialization of all monomial columns follows by finite subsets. -/
theorem specialize_all {C : Type*} [CommRing R] [Field K] [Field L]
    (A : C → I → R) (φ : R →+* K) (ψ : R →+* L)
    (hψ : Function.Injective ψ) (h : LinearIndependent K (fun j i => φ (A j i))) :
    LinearIndependent L (fun j i => ψ (A j i)) := by
  classical
  refine linearIndependent_iff_finset_linearIndependent.mpr (fun s => ?_)
  exact specialize (fun (j : s) => A j.val) φ ψ hψ
    (linearIndependent_iff_finset_linearIndependent.mp h s)

/-- Countably many columns remain independent except at most countably many parameters
if each nonzero element of the coefficient ring has at most countably many zeroes.
This version needs no injectivity assertion for any individual specialization. -/
theorem specialize_generic {C T : Type*} [Countable C] [CommRing R] [Field K] [Field L]
    (A : C → I → R) (φ : R →+* K) (ev : T → R →+* L)
    (hz : ∀ a : R, a ≠ 0 → {u | ev u a = 0}.Countable)
    (h : LinearIndependent K (fun j i => φ (A j i))) :
    {u | ¬ LinearIndependent L (fun j i => ev u (A j i))}.Countable := by
  classical
  have hh (s : Finset C) : ∃ r : s → I, Function.Injective r ∧
      (minor (fun j : s => A j.val) r).det ≠ 0 :=
    small_ring_minor (fun j : s => A j.val) φ
      (linearIndependent_iff_finset_linearIndependent.mp h s)
  choose r hr hd using hh
  let d : Finset C → R := fun s => (minor (fun j : s => A j.val) (r s)).det
  have hu : (⋃ s : Finset C, {u | ev u (d s) = 0}).Countable :=
    Set.countable_iUnion (fun s => hz (d s) (hd s))
  refine hu.mono ?_
  intro u hbad
  by_contra hgood
  apply hbad
  refine linearIndependent_iff_finset_linearIndependent.mpr (fun s => ?_)
  apply independent_of_minor (r s)
  change ((ev u).mapMatrix (minor (fun j : s => A j.val) (r s))).det ≠ 0
  rw [← (ev u).map_det]
  exact fun h0 => hgood (Set.mem_iUnion.mpr ⟨s, h0⟩)

end PottsMixed.JetSpecialize

