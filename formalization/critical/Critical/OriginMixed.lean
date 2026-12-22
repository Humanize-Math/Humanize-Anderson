import Critical.OriginEnvelope

/-! Only three diagonals survive the mixed first and third
Gaussian moment. Their weighted sums are controlled by one spectrum. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 290000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {i j : Cutoff}
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

variable {Q : KineticMatrix} {τ g q : ℝ}
open Ward
open Wick


namespace Wick
local notation "Freq" => (Fin 4 → ℤ)
variable {Y : Type*} {s : Finset Y} {h L M D : ℝ} {w : Freq → ℝ}


def mixedTerm (a : Freq → ℝ) (v : Freq × Freq) :=
  (if v.1=0 then a v.2 else 0) + (if v.1=v.2 then a v.1 else 0) +
    (if v.2=0 then a v.1 else 0)

def mixed (Q : KineticMatrix) (τ : ℝ) (r : Finset Freq) (a : Freq → ℝ) :=
  ∑ v ∈ r ×ˢ r, cubicWeight Q τ v * mixedTerm a v

theorem mixed_eq (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (i : Cutoff) (Q : KineticMatrix) (τ : ℝ) (r : Finset Freq) :
    crossSum φ W i Q τ r = mixed Q τ r (covariance φ i.ε) := by
  simp only [mixed,mixedTerm,crossSum,three_contractions]

theorem mixed_sub (a b : Freq → ℝ) (Q : KineticMatrix) (τ : ℝ) (r : Finset Freq) :
    mixed Q τ r a - mixed Q τ r b = mixed Q τ r (fun k => a k-b k) := by
  rw [mixed,mixed,mixed,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_sub]
  congr 1
  unfold mixedTerm
  split_ifs <;> ring

theorem mixed_sum (hp : ∀ k, 0 ≤ w k) (r : Finset Freq) :
    (∑ v ∈ r ×ˢ r, mixedTerm w v) ≤ 3*(∑ k ∈ r, w k) := by
  have hz (x : Freq) (hx : x ∈ r) :
      (∑ y ∈ r, if x=y then w x else 0) = w x := by simp [hx]
  have h₀ (x : Freq) : (∑ y ∈ r, if y=0 then w x else 0) ≤ w x := by
    by_cases h : (0 : Freq) ∈ r <;> simp [h,hp x]
  have he := Finset.sum_le_sum (s := r) (fun x _ => h₀ x)
  have he' := Finset.sum_congr (s₁ := r) (s₂ := r) rfl hz
  simp only [mixedTerm,Finset.sum_product,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun x y => if x=0 then w y else 0),he']
  linarith only [he]

theorem mixed_bound (ht : 0 < τ) (hQ : matrixCube Q (1/8))
    (hs : Summable w) (hp : ∀ k, 0 ≤ w k)
    {a : Freq → ℝ} (hd : 0 ≤ D) (ha : ∀ k, |a k| ≤ D*w k) (r : Finset Freq) :
    |mixed Q τ r a| ≤ 3*τ^2*D*(∑' k,w k) := by
  have he (k : Freq) : |greenAt Q τ k| ≤ τ := by
    have hh : 0 < matrixSymbol Q k := (matrixHeat Q hQ).pos k
    rw [greenAt,abs_of_pos (cutoffGreenSymbol_pos ht hh)]
    exact cutoffGreenSymbol_le_time hh
  have hh (P : Prop) [Decidable P] (k : Freq) :
      |if P then a k else 0| ≤ D * (if P then w k else 0) := by
    split
    · exact ha k
    simp
  have hi (v : Freq × Freq) :
      |cubicWeight Q τ v * mixedTerm a v| ≤ τ^2*D*mixedTerm w v := by
    rw [abs_mul,cubicWeight,abs_mul,mul_assoc (τ^2),sq]
    refine mul_le_mul (mul_le_mul (he _) (he _) (abs_nonneg _) ht.le) ?_
      (abs_nonneg _) (mul_self_nonneg _)
    rw [mixedTerm,mixedTerm,mul_add,mul_add]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add (hh _ _) (hh _ _))) (hh _ _))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun v _ => hi v)).trans ?_)
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left ((mixed_sum hp r).trans
    (mul_le_mul_of_nonneg_left (hs.sum_le_tsum _ (fun k _ => hp k)) (by norm_num)))
    (by positivity : 0 ≤ τ^2*D)).trans_eq (by ring)

end Wick

end Critical.Trajectory.FirstContact.Outer
