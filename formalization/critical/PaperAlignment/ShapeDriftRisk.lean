import Critical.SpatialRestartGreenLive
import Critical.TransitPulseResult
import PaperAlignment.ShapeSolveSupply

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance instShapeDriftRiskOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

namespace Board
open VaryMatrix
local notation "PT" => UnitTorus × UnitTorus
variable {C : ℝ}

theorem shape_green_survey (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ)
    (g : Green.Scheme β heatCost) (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier}, Room.PlateEntries W φ m B J R C N →
      ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        ∀ x : UnitTorus, (Seed.product P : Measure (ℕ → Ω)).real (d.excessive hj g.κ x) ≤
          Real.exp (-(2*N^(1/8:ℝ))) := by
  filter_upwards [g.pressure_tail (μ:=(Seed.product P : Measure (ℕ → Ω))) hC,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (100*Real.log 2)),
    eventually_ge_atTop (800:ℝ)] with N h hN hn
  intro φ hc A θ M w s d hp hv j hj hl hu x
  let a := d.site (j:=j+1) hj
  let b := d.site (j:=j) hj.le
  have hl' : b.S ≤ a.S := by
    dsimp only [a,b]
    rw [d.site_time,d.site_time]
    exact pow_le_pow_left₀ (d.fit.pos hj.le).le hl 2
  have hu' : a.S/b.S ≤ N^(1/10000:ℝ) := by
    dsimp only [a,b]
    rwa [d.site_time,d.site_time]
  have he := h (d.fit.low.trans hp.1) (d.fit.pos hj.le) (a:=a) (b:=b) (d.site_time hj.le)
    (d.green_slender hn hj).1 hl' hu'
    (d.green_entries hc hp hv hj.le hN _ (Nat.mul_pos (by decide : 0 < 2) (Green.orderAt_pos (s.pos.trans_le hp.1)))) x
  dsimp only [a] at he
  rw [d.screen_radius] at he
  exact he

variable [StandardBorelSpace Ω] [Nonempty Ω]
theorem shape_green_statistics (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (m : Method q.setup) (B : ℝ)
    (g : Green.Scheme β heatCost) (hC : 0 ≤ C) :
    ∀ᶠ N in atTop, ∀ {φ : UnitTorusMollifier}, Room.PlateEntries W φ m B J R C N →
      ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      w ∈ Plate β J A → Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        d.Pulses →
        Tangent.Radii.radius N A θ j ≤ Tangent.Radii.radius N A θ (j+1) →
        (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
        ∀ p : PT, (Seed.product P : Measure (ℕ → Ω)).real (d.greenFailure hj g.κ p) ≤
          greenRisk N A := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (Room.rare_window q 1 (by norm_num : (0:ℝ) < 1/50))
  filter_upwards [shape_green_survey (J:=J) (R:=R) W m B g hC,eventually_ge_atTop A₀]
    with N he hN
  intro φ hc A θ M w s d hp hv j hj ht hl hu p
  let h := d.room.self_of_nhds
  let i := level s N θ (j+1)
  have hh : i ≤ s.grid.k := (d.restart_level_open (k:=j+1) hj).le
  have ha : h.Activation i (Real.exp (-(1/50)*A)) := ht hj
  have hf := h.few hh ha (Real.exp_pos _).le 1
    (h₀' A (hN.trans d.fit.low) ((Nat.cast_le.mpr hh).trans s.grid.count))
  exact d.green_event hj hu hf (he hc d hp hv hj hl hu) p

end Board
end Gauge
end Critical.Shield.Method.Vary
end
