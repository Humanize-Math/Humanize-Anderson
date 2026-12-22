import Critical.AlarmMassSpectrum
import Critical.TangentThirdNorm


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextTraceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
variable {s t C M r : ℝ}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)
variable {F : I → ℂ}

theorem connector_point (a : RealAxis.HeatSymbol) (x : ℝ) (k : I) :
    ‖(multiplier a x k:ℂ)‖ * weight (radiusTime x) k ≤
      8*(radiusTime x)^2 * Real.exp (-(radiusTime x/4)*matrixSymbol 1 k) := by
  have hs := pos x
  refine (warm_connector a x k).trans (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr ?_))
  rw [matrixSymbol_one]
  exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (massiveFrequency_pos zero_lt_one k).le

theorem connector_trace (a : RealAxis.HeatSymbol) (x : ℝ) :
    Summable (fun k => ‖(multiplier a x k:ℂ)‖ * weight (radiusTime x) k) ∧
    (∑' k, ‖(multiplier a x k:ℂ)‖ * weight (radiusTime x) k) ≤ 128*Stay.traceMass := by
  let f (k : I) := ‖(multiplier a x k:ℂ)‖ * weight (radiusTime x) k
  have ht := pos x
  have hQ : matrixCube 1 (1/8) := by intro i j;norm_num
  have h (u : Finset I) : ∑ k ∈ u, f k ≤ 128*Stay.traceMass := by
    have hh := Stay.massive_trace hQ (show 0 < radiusTime x / 4 by positivity) u
    refine (Finset.sum_le_sum (s:=u) (fun k _ => connector_point a x k)).trans ?_
    rw [← Finset.mul_sum]
    exact le_trans (le_of_eq (by ring))
      (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 128))
  have hs : Summable f := summable_of_sum_le
    (fun k => mul_nonneg (norm_nonneg _) (weight_pos ht k).le) h
  exact ⟨hs,le_of_tendsto' hs.hasSum h⟩

theorem Price.flow (h : Price (radiusTime r) C F) (hrt : r ≤ t)
    (a : RealAxis.HeatSymbol) :
    ‖∑' k, (multiplier a t k:ℂ)*F k‖ ≤ 128*Stay.traceMass*
      (radiusTime r / radiusTime t*charge (radiusTime r) F) := by
  have hr : radiusTime r ≤ radiusTime t := pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr hrt) _
  have hx := h.sharp.free hr
  obtain ⟨hm,hb⟩ := connector_trace a t
  exact (hx.connector _ hm).trans (mul_le_mul_of_nonneg_right hb hx.nonnegative)

end Critical.Tangent.Cubic
