import Mathlib.Tactic.Ring

/-!
# Discrete extremal coefficients

Write d = k + 2, c = 2(k+1), A = 2d L^(d-1), and core = L^d.
The paper supplies the lower-dimensional isoperimetric power bound and
the boundary recurrence on a face. These are explicit inputs here.
-/
namespace PottsMixed

/-- Under the power bound of the face, bounding the perimeter by c m^k
makes the volume at most m/c times its actual perimeter. -/
theorem faceEstimate {k c m n b : ℕ} (hk : k ≠ 0) (hc : 0 < c)
    (power : c^(k+1) * n^k ≤ b^(k+1)) (budget : b ≤ c * m^k) :
    c * n ≤ b * m := by
  apply (Nat.pow_le_pow_iff_left hk).mp
  apply Nat.le_of_mul_le_mul_left _ hc
  calc c * (c * n)^k = c^(k+1) * n^k := by ring
       _ ≤ b^(k+1) := power
       _ = b^k * b := pow_succ _ _
       _ ≤ b^k * (c * m^k) := Nat.mul_le_mul_left _ budget
       _ = c * (b * m)^k := by ring

/-- A face volume within the core budget plus c m^k has at most m^(k+1)
sites. Each unit of cost saved forces at least m/c missing sites. -/
theorem faceGap {k c m n b δ : ℕ} (hk : k ≠ 0) (hc : 0 < c)
    (power : c^(k+1) * n^k ≤ b^(k+1)) (budget : b + δ ≤ c * m^k) :
    c * n + δ * m ≤ c * m^(k+1) := by
  have he := faceEstimate hk hc power (show b ≤ c * m^k by omega)
  calc c*n + δ*m ≤ b*m + δ*m := Nat.add_le_add_right he _
       _ = (b+δ)*m := by ring
       _ ≤ c*m^k*m := Nat.mul_le_mul_right _ budget
       _ = c*m^(k+1) := by ring

/-- The selected discrete peak is attained, including the boundary of
the new layer. Equality in the face power law is only needed at a cube. -/
theorem peakCost {k c m L core A : ℕ} {B b : ℕ → ℕ} (hm : m ≤ L)
    (recurrence : ∀ r ≤ L^(k+1), B (core+r) = A + b r)
    (faceCube : b (m^(k+1)) = c*m^k) :
    B (core+m^(k+1)) = A+c*m^k := by
  rw [recurrence _ (Nat.pow_le_pow_left hm _), faceCube]

/-- At the chosen cost no larger volume can occur, even if it would
extend beyond the range of the face recurrence. -/
theorem peakMax {k c m L core A : ℕ} {B b : ℕ → ℕ}
    (hk : k ≠ 0) (hc : 0 < c) (hm : m < L) (mono : Monotone B)
    (recurrence : ∀ r ≤ L^(k+1), B (core+r) = A + b r)
    (power : ∀ r, c^(k+1)*r^k ≤ (b r)^(k+1))
    {n : ℕ} (budget : B n ≤ A+c*m^k) :
    n ≤ core + m^(k+1) := by
  by_contra! h
  have hfit : m^(k+1)+1 ≤ L^(k+1) := Nat.pow_lt_pow_left hm (by omega)
  have he : B (core + (m^(k+1)+1)) ≤ A+c*m^k :=
    le_trans (mono (by omega)) budget
  rw [recurrence _ hfit] at he
  have hc' := faceGap (m:=m) (δ:=0) hk hc (power (m^(k+1)+1)) (by omega)
  simp only [zero_mul, add_zero, Nat.mul_add, mul_one] at hc'
  omega

/-- Quantitative degree deficit for every cost in the final layer,
including costs whose largest admissible volume is smaller than the core. -/
theorem peakGap {k c m L core A : ℕ} {B b : ℕ → ℕ}
    (hk : k ≠ 0) (hc : 0 < c) (hm : m < L) (mono : Monotone B)
    (recurrence : ∀ r ≤ L^(k+1), B (core+r) = A + b r)
    (power : ∀ r, c^(k+1)*r^k ≤ (b r)^(k+1))
    {n δ : ℕ} (budget : B n + δ ≤ A+c*m^k) (layer : δ ≤ c*m^k) :
    c*n + δ*m ≤ c*(core + m^(k+1)) := by
  have hmax := peakMax hk hc hm mono recurrence power
    (n:=n) (show B n ≤ A+c*m^k by omega)
  by_cases hn : n ≤ core
  · have hδ : δ*m ≤ c*m^(k+1) := by
      rw [pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ layer
    rw [Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hn) hδ
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge hn)
    have hfit : r ≤ L^(k+1) := le_trans (by omega : r ≤ m^(k+1))
      (Nat.pow_le_pow_left hm.le _)
    rw [recurrence _ hfit] at budget
    have hg := faceGap (δ:=δ) (m:=m) hk hc (power r) (by omega)
    rw [Nat.mul_add, Nat.mul_add, add_assoc]
    exact Nat.add_le_add_left hg _

/-- A remaining degree error w can consume at most half the deficit if
2 c w ≤ δ m. No asymptotics are hidden in this estimate. -/
theorem gapAfterRemainder {c n w δ m N : ℕ}
    (gap : c*n + δ*m ≤ c*N) (small : 2*c*w ≤ δ*m) :
    2*c*(n+w) + δ*m ≤ 2*c*N := by
  rw [Nat.mul_add, mul_assoc 2 c w, mul_assoc 2 c n, mul_assoc 2 c N]
  rw [mul_assoc 2 c w] at small
  omega

/-- Costs and volumes of a product add even when its supports overlap.
The hypothesis is the two-piece boundary saving obtained in the paper
by translating the second set until it touches the first. -/
theorem joinCost (B : ℕ → ℕ)
    (join : ∀ a b, 0 < a → 0 < b → B (a+b)+2 ≤ B a+B b)
    (v : ℕ) (hv : 0 < v) (pieces : List ℕ)
    (pos : ∀ a ∈ pieces, 0 < a) :
    B (v + pieces.sum) + 2 * pieces.length ≤ B v + (pieces.map B).sum := by
  induction pieces generalizing v with
  | nil => simp
  | cons w rest ih =>
    have hw := pos w (by simp)
    have h := ih (v+w) (by omega) fun a ha => pos a (by simp [ha])
    have hj := join v w hv hw
    simp only [List.sum_cons, List.length_cons, List.map_cons]
    rw [← add_assoc v w]
    omega

/-- At the least cost no multi-factor product contributes to the
formal logarithm, regardless of the number of pieces. -/
theorem excludesProducts (B : ℕ → ℕ)
    (join : ∀ a b, 0 < a → 0 < b → B (a+b)+2 ≤ B a+B b)
    (v : ℕ) (hv : 0 < v) (pieces : List ℕ)
    (pos : ∀ a ∈ pieces, 0 < a)
    (budget : B v + (pieces.map B).sum ≤ B (v + pieces.sum)) :
    pieces = [] := by
  have h := joinCost B join v hv pieces pos
  exact List.length_eq_zero_iff.mp (by omega)

/-- For a planar peak, any selected factor strictly below S and at least
S/2 is dominated by the worse endpoint. This version uses integer costs
and the surplus h. -/
theorem planarEndpoint {S w h : ℕ} (hlo : S ≤ 2*w) (hhi : w < S)
    (hs : 2*h+3 ≤ S) :
    w^2 + (S + h - w)^2 + S ≤ S^2 + (h+1)^2 := by
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le (show w+1 ≤ S by omega)
  have he : S+h-w = 1+d+h := by omega
  rw [he,hd]
  have heq : w^2 + (1+d+h)^2 + (w+1+d) ≤ (w+1+d)^2 + (h+1)^2 ↔
      2*h*d + d ≤ w + 2*w*d := by
    constructor <;> intro H <;> ring_nf at H ⊢ <;> omega
  exact heq.mpr (by
    have hh := Nat.mul_le_mul_right d (show 2*h + 2 ≤ 2*w by omega)
    rw [Nat.add_mul, mul_assoc 2 h d, mul_assoc 2 w d] at hh
    rw [mul_assoc 2 h d, mul_assoc 2 w d]
    omega)



/-- The extra factor a is the discrete reason why a coarser scale loses
at the face. The full-volume envelopes alone allow a tie. -/
theorem tiedIdentity (a k c y : ℕ) :
    a * c^(k+1) * (a^(k+2)*y)^k = (a^(k+1))^(k+1) * (c^(k+1)*y^k) := by
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul,
    show (k+1)*(k+1) = (k+2)*k+1 by ring, pow_succ]
  ring

/-- Competing layer under a rational scale change a/b. The budget allows
multiplicative slack U/D to include a fixed additive cost. -/
theorem tiedPower {a b k c m n edge U D : ℕ} (hc : 0 < c)
    (power : c^(k+1)*n^k ≤ edge^(k+1))
    (budget : D * (a^(k+1)*edge) ≤ U * (b^(k+1)*(c*m^k))) :
    D^(k+1)*a * (a^(k+2)*n)^k ≤ U^(k+1)*b * (b^(k+2)*m^(k+1))^k := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=k+1) hc)
  have he (r s v : ℕ) : c^(k+1)*(s^(k+1)*r * (r^(k+2)*v)^k) =
      s^(k+1)*((r^(k+1))^(k+1) * (c^(k+1)*v^k)) := by
    rw [← tiedIdentity]
    ring
  rw [he, he]
  have hi := Nat.pow_le_pow_left budget (k+1)
  simp only [Nat.mul_pow] at hi
  rw [← Nat.pow_mul m, Nat.mul_comm (k+1) k, Nat.pow_mul m]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ power)) hi

/-- Explicit proportional loss in the competing weighted volume. Choose
P > Q and U > D sufficiently close in ratio to 1, using a > b, so that
the displayed margin holds. -/
theorem tiedGap {a b k c m n edge U D P Q : ℕ}
    (hk : k ≠ 0) (hc : 0 < c) (ha : 0 < a) (hD : 0 < D)
    (power : c^(k+1)*n^k ≤ edge^(k+1))
    (budget : D * (a^(k+1)*edge) ≤ U * (b^(k+1)*(c*m^k)))
    (margin : P^k * (U^(k+1)*b) ≤ Q^k * (D^(k+1)*a)) :
    P * (a^(k+2)*n) ≤ Q * (b^(k+2)*m^(k+1)) := by
  have ht := tiedPower hc power budget
  apply (Nat.pow_le_pow_iff_left hk).mp
  rw [Nat.mul_pow P, Nat.mul_pow Q]
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (n:=k+1) hD) ha)
  rw [mul_left_comm _ (P^k), mul_left_comm _ (Q^k)]
  exact le_trans (Nat.mul_le_mul_left _ ht) (by
    rw [← mul_assoc (P^k), ← mul_assoc (Q^k)]
    exact Nat.mul_le_mul_right _ margin)

end PottsMixed

