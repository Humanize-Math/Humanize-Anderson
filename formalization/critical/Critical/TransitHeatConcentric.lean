import Critical.TransitHeatCascade

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatConcentricInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Shot.Backheat

private theorem cutoff_enlarge {x y : UnitTorus} {R : ℝ} (hr : 0 < R)
    (hy : dist y x ≤ R) (u : UnitTorus) :
    (LocalAverage.cutoff y (2*R) u)^2 ≤ (LocalAverage.cutoff x (2*(3*R)) u)^2 := by
  by_cases h : 2*(2*R) < dist u y
  · rw [LocalAverage.cutoff_off y (by positivity) u h,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact sq_nonneg _
  have hx : dist u x < 2*(3*R) := by linarith only [dist_triangle u y x,hy,h,hr]
  rw [LocalAverage.cutoff_on x (by positivity) u hx,one_pow]
  exact pow_le_one₀ (LocalAverage.cutoff_range _ _ _).1 (LocalAverage.cutoff_range _ _ _).2

theorem Shot.Backheat.enlarge {t R : ℝ} (ht : 0 < t) (T : UnitTorusOperator)
    {x y : UnitTorus} (hr : 0 < R) (hy : dist y x ≤ R) :
    localEnergy ht T y R ≤ localEnergy ht T x (3*R) := by
  let μ := (volume : Measure UnitTorus)
  let K := physicalHeatSmoothedKernel ht T
  have he (a : C(UnitTorus,ℝ)) :
      Integrable (fun p => (a p.1)^2 * ((a p.2)^2 * ‖K p‖^2)) (μ.prod μ) :=
    (((a.continuous.comp continuous_fst).pow 2).mul
      (((a.continuous.comp continuous_snd).pow 2).mul
        ((continuous_physicalHeatSmoothedKernel ht T).norm.pow 2))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  apply integral_mono (he _) (he _)
  intro p
  exact mul_le_mul (cutoff_enlarge hr hy p.1)
    (mul_le_mul_of_nonneg_right (cutoff_enlarge hr hy p.2) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)

namespace Room
variable (h : s.Room w) {i : ℕ} (hj : j < s.grid.k) (hi : i < j)
    (z : ℕ → Ω) (v : Input) (V : ℕ → UnitTorusOperator)
local notation "d₀" => h.faceContact (hi.trans hj)
local notation "t₀" => s.grid.t (j+1)

def nearCost (x : UnitTorus) (η Z : ℝ) :=
  let T := Shot.sandwich (d₀) z v.2.1 (V i)
  let H := Real.sqrt (localEnergy (warm_pos (s.grid.pos (i+1))) T x (72*(A^2*Real.sqrt t₀)))
  ‖kinetic v.2.1‖ + t₀*H + Real.exp (-η*A)*(‖T‖+2*Z)

theorem fixed_le_near {x y : UnitTorus} (η Z : ℝ) (hy : dist y x ≤ Real.sqrt t₀) :
    h.fixedCost hj hi z v V y η Z ≤ h.nearCost hj hi z v V x η Z := by
  have hp := s.grid.pos (j+1)
  have ha := s.pos
  have hh : dist y x ≤ 24*(A^2*Real.sqrt t₀) := by
    have hu : 1 ≤ 24*A^2 := by nlinarith only [s.large]
    rw [← mul_assoc]
    exact hy.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) hu)
  unfold fixedCost nearCost
  refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) hp.le)) le_rfl
  rw [show (72:ℝ)*(A^2*Real.sqrt t₀) = 3*(24*(A^2*Real.sqrt t₀)) by ring]
  exact enlarge _ _ (by positivity) hh

end Room


end Gauge
end Critical.Shield.Method.Vary
