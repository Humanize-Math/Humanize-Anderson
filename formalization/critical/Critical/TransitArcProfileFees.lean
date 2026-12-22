import Critical.TransitArcClockAngular
import Critical.TransitArcCellPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcProfileFeesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 270000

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

variable {y : ℝ}
local notation "τ" => RealAxis.HeatSymbol.time

open Meter.Trace.Growth


def profileError (δ N : ℝ) := N^(-(2*δ))

structure ProfileWindow (δ K C N : ℝ) : Prop where
  large : 1 ≤ N
  first : arcFee N ≤ profileError δ N
  last : C*(1+clockHeight K)*profileError δ N ≤ (K/2)*(N^(-δ))

theorem profile_windows (hd : 0 < δ) (hu : δ < 1/200) (hk : 1 ≤ K/2) (C : ℝ) :
    ∀ᶠ j in atTop, ∀ N : ℝ, scale j ≤ 2*N → ProfileWindow δ K C N := by
  have hp : (0:ℝ) < 1/100-2*δ := by linarith only [hu]
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((eventually_ge_atTop (1:ℝ)).and
    (((tendsto_rpow_atTop hp).eventually (eventually_ge_atTop (4803:ℝ))).and
      ((tendsto_rpow_atTop hd).eventually (eventually_ge_atTop (C*(1+clockHeight K))))))
  filter_upwards [scale_tendsto.eventually (eventually_ge_atTop (2*n))] with j hj N hm
  obtain ⟨h₁,h₂,h₃⟩ := hn N (by linarith only [hj,hm])
  have hN := zero_lt_one.trans_le h₁
  refine ⟨h₁,(arcFee_bound h₁).trans ?_,?_⟩
  · rw [div_le_iff₀ (by positivity),profileError,← Real.rpow_add hN,
      show -(2*δ)+1/100 = 1/100-2*δ by ring]
    exact h₂
  apply (mul_le_mul_of_nonneg_right h₃ (by unfold profileError; positivity)).trans
  rw [profileError,← Real.rpow_add hN,show δ+ -(2*δ) = -δ by ring]
  exact le_mul_of_one_le_left (by positivity) hk

structure ProfileConstants (β D K C : ℝ) : Prop where
  space : 65 ≤ D
  size : 512/β ≤ D
  cost : Meter.shellConstant ≤ D
  control : Meter.Control D C
  ample : Ample (K/2)
  cap : 1280001 ≤ K/2
  range : D ≤ (K/2)/4

theorem profile_constants (β : ℝ) : ∃ D K C : ℝ, ProfileConstants β D K C := by
  obtain ⟨D,h₁,h₂,h₃⟩ := ((eventually_ge_atTop (65:ℝ)).and
    ((eventually_ge_atTop (512/β)).and (eventually_ge_atTop Meter.shellConstant))).exists
  obtain ⟨C,hC⟩ := Meter.control_exists (show 0 < D by linarith only [h₁])
  obtain ⟨K,h₄,h₅,h₆⟩ := (ample_large.and ((eventually_ge_atTop (8*D)).and
    (eventually_ge_atTop (2560002:ℝ)))).exists
  exact ⟨D,K,C,h₁,h₂,h₃,hC,h₄,by linarith only [h₆],by linarith only [h₅]⟩

end Gauge
end Critical.Shield.Method.Vary
