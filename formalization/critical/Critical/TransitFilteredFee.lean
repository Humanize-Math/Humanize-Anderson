import Critical.TransitFilteredDifference
import Critical.TransitSparseLocal

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredFeeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


namespace Sparse
variable {n : ℕ} (E : Fin n → Set UnitTorus) (hE : ∀ i, MeasurableSet (E i))
variable (Φ : UnitTorusOperator) (Q : C(UnitTorus,ℝ))

def pairedFee (M t : ℝ) (T L R : UnitTorusOperator) (i : Fin n) :=
    turn a b E hE Φ Q M t (a.G z) (T * R) i +
    turn a b E hE Φ Q M t (T.adjoint * L) (a.G z) i

theorem paired_size {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t) (hc : ∀ x, ∃! i, x ∈ E i)
    (T L R : UnitTorusOperator) :
    sizeKernel a (pairCost a b z T L R (Screen.correction M t Φ (Screen.multiplication Q))) ≤
      ∑ i, pairedFee a b z E hE Φ Q M t T L R i := by
  unfold pairCost pairedFee
  rw [Finset.sum_add_distrib]
  exact (sizeKernel_add _ _ _).trans (add_le_add (turn_size a b E hE Φ Q hm ht hc _ _)
    (turn_size a b E hE Φ Q hm ht hc _ _))

local notation "μ" => (volume : Measure UnitTorus)

theorem paired_local (Q' : C(UnitTorus,ℝ)) {M t : ℝ} (hm : 0 ≤ M) (ht : 0 < t)
    (T L R : UnitTorusOperator) (i : Fin n) (hq : ∀ u ∈ E i, |Q u| ≤ 1) {d f g e : ℝ}
    (hd : 0 ≤ d) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hQ' : ∀ u ∈ E i, |Q' u| ≤ d)
    (h₁ : forward a z E hE Φ i ≤ (a.base * Real.sqrt e)*f)
    (h₂ : b.base^2*((∫ x, side a E hE Φ (T * R) i x ∂μ) +
      (∫ x, side a E hE Φ (T.adjoint * L) i x ∂μ)) ≤ (a.base * Real.sqrt e)*g) :
    pairedFee a b z E hE Φ Q M t T L R i + toll a z E hE Φ Q' M t i ≤
      (M/t*e)*(f*g + d*(f*f)) := by
  let c := b.base^2*((∫ x, side a E hE Φ (T * R) i x ∂μ) +
      (∫ x, side a E hE Φ (T.adjoint * L) i x ∂μ))
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg _)
    (add_nonneg (integral_nonneg (fun _ => norm_nonneg _))
      (integral_nonneg (fun _ => norm_nonneg _)))
  have hp := a.base_pos
  have hn := forward_nn a z E hE Φ i
  have h₀ : pairedFee a b z E hE Φ Q M t T L R i =
      (a.base^2)⁻¹*(M/t)*‖restricted E hE Q i‖*(forward a z E hE Φ i*c) := by
    unfold pairedFee turn c forward leg side
    ring
  rw [h₀]
  change _ + (a.base^2)⁻¹*(M/t)*‖restricted E hE Q' i‖*(forward a z E hE Φ i)^2 ≤ _
  refine (add_le_add (mul_le_mul
    (mul_le_mul_of_nonneg_left (restricted_norm E hE Q i zero_le_one hq) (by positivity))
    (mul_le_mul h₁ h₂ hc (by positivity)) (mul_nonneg hn hc) (by positivity))
    (mul_le_mul (mul_le_mul_of_nonneg_left (restricted_norm E hE Q' i hd hQ') (by positivity))
      (pow_le_pow_left₀ hn h₁ 2) (sq_nonneg _) (by positivity))).trans_eq ?_
  have hh : Real.sqrt e * Real.sqrt e = e := Real.mul_self_sqrt he
  calc
    _ = (M/t*(Real.sqrt e * Real.sqrt e))*(f*g + d*(f*f)) := by
      generalize Real.sqrt e = u
      field_simp
      ring
    _ = _ := by rw [hh]

end Sparse


end Gauge.Shot
end Critical.Shield.Method.Vary
