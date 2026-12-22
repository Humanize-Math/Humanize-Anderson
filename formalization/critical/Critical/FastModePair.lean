import Critical.FastClampSlope

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastModePairInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}

variable {b : ℝ → State} {a L : Coordinates.Kinetic} {Hs σ : ℝ}
  {pulse₀ : (ℕ → Ω) → UnitTorusOperator}

local notation "law₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "η₀" => constantMode (Seed.copy W 0)

structure PhysicalModes (v : Gauge W φ m B (scale j)) (v' : Gauge W φ m.half B (scale (j+1)))
    (R T : ℝ) (p z p' z' : Record.Box) (K δ κ D ξ : ℝ) : Prop where
  lower : v.ModeCosts R T p z K (scale j) δ D ξ
  upper : v'.ModeCosts R T p' z' K (scale j) δ D ξ
  first : Carried v v' R T p p' (project (scale j) (v.readings (scale j)))
    (project (scale j) (v'.readings (scale j))) K κ
  second : Carried v v' R T z z' (project (scale j) (v.readings (scale j)))
    (project (scale j) (v'.readings (scale j))) K κ


theorem PhysicalModes.facets (h : PhysicalModes v v' R T p z p' z' K δ κ D₀ ξ)
    {A' A₀ : ℝ} (g : v.Transverse J R A M₀ T) (g' : v'.Transverse J R A' M₀ T)
    (e : Ends β M₀ j p z) (e' : Ends (β/2) M₀ (j+1) p' z')
    (hs : 1/Real.sqrt (scale j) ≤ (β/2)/1024)
    (hA : Meter.Trace.Near A₀) (hf : ReadyMesh β M₀ (K/2) A₀ (scale j) δ)
    (hf' : ReadyMesh (β/2) M₀ (K/2) A₀ (scale j) δ)
    (hk : Ample (K/2)) (hδ : 0 ≤ δ) (hD' : D₀ ≤ (K/2)/4)
    (hc : Meter.Control D₀ C) (hb : Meter.Budget C D₀ K (scale j) δ ξ) :
    Facets v v' R T p z p' z'
      (project (scale j) (v.readings (scale j))) (project (scale j) (v'.readings (scale j)))
      K δ κ := by
  have hm := one_div_le_one_div_of_le (Real.sqrt_pos.mpr (scale_pos j))
    (Real.sqrt_le_sqrt (scale_mono (Nat.le_succ j)))
  exact ⟨h.lower.zero e g le_rfl (by linarith only [scale_pos j])
      (hs.trans (by linarith only [q.beta])) hA hf hk hδ hD' hc hb,
    h.upper.zero e' g' (scale_mono (Nat.le_succ j)) (by rw [scale_succ,mul_comm]) (hm.trans hs)
      hA hf' hk hδ hD' hc hb,h.first,h.second⟩

end Gauge
end Critical.Shield.Method.Vary
