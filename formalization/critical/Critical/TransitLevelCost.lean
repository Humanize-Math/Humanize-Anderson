import Critical.TransitLevelRead
import Critical.TransitLevelIntegrate
import Critical.TransitLevelLip

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace Interval
local instance transitLevelCostInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 470000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
local notation "State" => Trajectory.Body

open Trajectory (Rules Chart)

namespace Batch
variable {α B J : ℝ} {d : LocalPlan (α/2)} {s : Seed.Plan d.s.β} {m : Method s.setup}
  {r : Rules} {k : ℕ} {b : MassBox φ}
  (p : Batch W φ m B r k) (f : ∀ i, Option (Launch W i b)) (A : ℝ)
  (z : Transit) {i : Cutoff} {j : ℕ} {x : ℝ}

open Trajectory.Chart MeanPath
variable {u : ℝ}
open Trajectory.Body.Link


variable {rates : Contact.Rates} {e : TailRange}


theorem level_cost (hs : SeedRange φ (Seed.copy W 0) d.s.β 2 B)
    (hj : 1 ≤ J) (hJ : Half.threshold φ 2 B ((3/2)*b.B) < J-1)
    (data : Tilt.Data W φ m 2 B J (4*(2*b.B)) rates e (|m.badRate|+12))
    (hσ : 8*(2*z.σ) < d.s.β/120) (D T : ℝ) :
    let v := p.installed f A z J
    ∀ᶠ j in atTop, ∀ {w y : Record.Box},
      let w' := v.point (j+1) w
      let y' := v.point (j+1) y
      v.ShortClock w' → v.ShortClock y' →
      Ends (d.s.β/2) D (j+1) w y →
      ∀ {g : Gauge W φ m.half B (scale (j+1))} {a J' : ℝ} {c : ℝ → ℝ},
        g.LevelPath J' b.B T w y w'.c a c →
        LiftPoint W φ m B b.B j w' w'.c → LiftPoint W φ m B b.B j y' (c 1) →
        (∀ n, j ≤ n → n ≤ j+1 → ∀ᵐ t : ℝ, t ∈ Ioo (0:ℝ) 1 →
          |deriv (g.levelMeter w y c n) t| ≤ Real.exp (-(d.s.β*scale j)/30)/2) →
          p.LevelCost f A z J j w y (c 1) := by
  intro v
  have hh : Tendsto (fun j => scale (j+1)) atTop atTop :=
    scale_tendsto.comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun j => 1/Real.sqrt (scale (j+1))) atTop (𝓝 0) := by
    simpa only [one_div,Pi.inv_apply,Function.comp_def,Real.sqrt_inv,Real.sqrt_zero] using
      hh.inv_tendsto_atTop.sqrt
  filter_upwards [p.lift_readings f A z hs hj hJ data,hh.eventually (Link.sufficient D T),
    he.eventually (ge_mem_nhds (show 0 < (d.s.β/2)/1024 by have := s.beta; positivity))]
    with j hprice hwin hsmall
  intro w y w' y' hw hy hends g a J' c hpath h₀ h₁ hrate
  have hb : d.s.β/2 ≤ 1 := by linarith only [s.short]
  have hn := scale_pos (j+1)
  have hl : 0 < Record.Box.clock (j+1) w :=
    lt_of_lt_of_le (by positivity) (clock_range hb hn hends.left).1
  have hu : 0 < Record.Box.clock (j+1) y :=
    lt_of_lt_of_le (by positivity) (clock_range hb hn hends.right).1
  have he₀ : curve (j+1) w y (0,c 0) = massFibre (j+1) w w'.c := by
    rw [hpath.initial]
    exact curve_left hl
  have he₁ : curve (j+1) w y (1,c 1) = massFibre (j+1) y (c 1) := curve_right hu
  have hs₀ := hpath.safe 0 (left_mem_Icc.mpr zero_le_one)
  have hs₁ := hpath.safe 1 (right_mem_Icc.mpr zero_le_one)
  rw [he₀] at hs₀
  rw [he₁] at hs₁
  have hd (n : ℕ) (hn : j ≤ n) (hn' : n ≤ j+1) :
      let F := v.physicalMean φ W d B s m (v.radialChoice d B s) n
      |F y'.i y'.G (c 1) - F w'.i w'.G w'.c| ≤
        Real.exp (-(8*(2*z.σ))*scale j)^2 := by
    have hdiff := Secant.measured_interval (hpath.meter_lip hends hwin hsmall hn hn')
      (hrate n hn hn')
    rw [Gauge.levelMeter,Gauge.levelMeter,he₀,he₁] at hdiff
    have h₀' := hprice n hn hn' w w'.c hw h₀ g J' hs₀
    have h₁' := hprice n hn hn' y (c 1) hy h₁ g J' hs₁
    have hpow : Real.exp (-(d.s.β*scale (j+1))/60)/16 =
        Real.exp (-(d.s.β*(scale j*2))/60)/16 := by rw [scale_succ]
    rw [hpow] at h₀' h₁'
    exact Secant.two_meter_errors (scale_pos j) hσ s.beta h₀' h₁' hdiff
  refine ⟨hd (j+1) (Nat.le_succ _) le_rfl,?_⟩
  rw [abs_sub_comm]
  exact hd j le_rfl (Nat.le_succ _)

end Batch
end Critical.Shield.Method.Vary
