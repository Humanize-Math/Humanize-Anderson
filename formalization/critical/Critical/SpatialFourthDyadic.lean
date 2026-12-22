import Critical.SpatialFourthHeat

noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance spatialFourthDyadicFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance spatialFourthDyadicProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {m : ℕ} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {κ t : ℝ} {G : KineticMatrix} (hG : matrixCube G (1/8))


open Method
open scoped ENNReal
namespace Fourth
local notation "V" => UnitTorusL2
local notation "α" => matrixHeat G hG

variable {v : V}

/-- One shell has a uniform point bound and geometrically small L²
mass. Both bounds concern the same physical time. -/
theorem shell (m : Smooth s κ C) (ht : 0 < t) (hu : t ≤ s^2)
    (hv : ∀ x, W x s κ v ≤ M) :
    Cost (heat α (t/4) (green α (3*(t/4)) v)) ((6*C*M)^2 * (t*‖v‖)^2) := by
  let d := t/4
  have hd : 0 < d := by unfold d; positivity
  have hD : 0 < 3*d := by positivity
  have hs : 3*d ≤ t := by unfold d; linarith
  let F := green α (3*d) v
  have hc := m.nn
  have he : ∀ᵐ x ∂ν, ‖heat α d F x‖ ≤ 6*C*M := by
    filter_upwards [value_ae hG hd F] with x hx
    rw [← hx]
    refine (m.observe hG hd (by unfold d; linarith) x F).trans ?_
    have hf := (m.free hG hD (hs.trans hu) x v).trans
      (mul_le_mul_of_nonneg_left (hv x) (by positivity))
    exact (mul_le_mul_of_nonneg_left hf (show 0 ≤ C/d by positivity)).trans_eq (by
      field_simp; ring)
  have hl := (heat_size α d F).trans ((green_size α hD v).trans
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _)))
  exact (Cost.of_size he).mono (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hl 2) (sq_nonneg _))

private theorem zero_cost : Cost (0:V) 0 := by
  have hh : ∀ᵐ x ∂ν, ‖(0:V) x‖ ≤ 0 := by
    filter_upwards [Lp.coeFn_zero ℂ 2 ν] with x hx
    rw [hx,Pi.zero_apply,norm_zero]
  exact (Cost.of_size hh).mono (by simp)

theorem tail (m : Smooth s κ C) (hv : ∀ x, W x s κ v ≤ M)
    (n : ℕ) (ht : 0 < t) (hu : t ≤ s^2) :
    Cost (green α t v - green α (t/4^n) v) (16*(6*C*M)^2 * (t*‖v‖)^2) := by
  induction n generalizing t with
  | zero =>
    rw [pow_zero,div_one,sub_self]
    exact zero_cost.mono (by positivity)
  | succ n ih =>
    rw [split α ht,pow_succ',← div_div,add_sub_assoc]
    have he := (shell hG m ht hu hv).add (ih (by positivity : 0 < t/4) (by linarith))
    exact he.mono (by apply le_of_eq; ring)

theorem green_fourth (m : Smooth s κ C) (ht : 0 < t) (hu : t ≤ s^2)
    (hv : ∀ x, W x s κ v ≤ M) :
    Cost (green α t v) (16*(6*C*M)^2 * (t*‖v‖)^2) := by
  refine Cost.limit (by positivity) (fun n => tail hG m hv n ht hu) ?_
  have h : Tendsto (fun n : ℕ => green α (t/4^n) v) atTop (𝓝 0) := by
    have hh := (tendsto_const_nhds (x:=t)).div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 4))
    have hi := hh.mul_const ‖v‖
    rw [zero_mul] at hi
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (.of_forall fun _ => norm_nonneg _) (.of_forall fun n =>
        green_size α (by positivity : 0 < t/4^n) v) hi)
  simpa only [sub_zero] using h.const_sub (green α t v)

end Fourth
end Critical.Shield.Spatial
