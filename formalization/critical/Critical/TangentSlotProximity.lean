import Critical.TangentSlotProxy
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotProximityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap


open Tangent.Cylindrical


open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}


open Trajectory (direction)
namespace Board
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotProximitySpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotProximityBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)

theorem survey_proximity (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hd : DecisionJets W φ m B) (θ : ℝ) :
    ∀ᶠ N in atTop, ∀ {A M J C : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 → Regime C N θ →
      ∀ {k : ℕ} (hk : k ≤ Tangent.Radii.count N A θ) (X : TangentV) {ρ : ℝ},
      A^11*Real.sqrt (s.grid.t (level s N θ k+1)) ≤ ρ →
      d.PulseProximity hk X ρ (Real.exp (-40*A)) := by
  obtain ⟨γ,hγ,hy⟩ := Room.scheduled_slot q Ω
  have hc := slot_exponent m K
  have ht := proxy_decay hc hγ
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(3:ℕ):ℝ) (1/100) (by norm_num)
  obtain ⟨D₁,h₀'⟩ := eventually_atTop.1
    (((hy.and ht).and (switch_ready W φ m B)).and (hlim.eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/(9*256)))))
  filter_upwards [paused_high W φ m B zero_lt_one hL,count_length θ,
      eventually_ge_atTop D₁,eventually_ge_atTop (32770:ℝ),
      eventually_ge_atTop (Real.exp 2*(8*(2+1+B+1))),
      eventually_ge_atTop (2*φ.radius),eventually_ge_atTop m.d.φ.radius,
      eventually_ge_atTop m.dependency] with N h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      A M J C w s d hs hw hv g k hk X ρ hr
  obtain ⟨⟨⟨hg,hh⟩,hd'⟩,hl⟩ := h₀' A (h₃.trans d.fit.low)
  have hA := h₄.trans d.fit.low
  have hA' := h₅.trans (d.fit.low.trans (show A ≤ A^2 by nlinarith only [hA]))
  have nh := (Nat.cast_le.mpr hk).trans (h₂ d.fit)
  refine d.proxy_price g hd hs hk hw nh hA' (h₆.trans d.fit.low)
    (h₇.trans d.fit.low) (h₈.trans d.fit.low) hr hA ?_
    (by linarith only [hc] : 0 ≤ frozenExponent q m.H K)
    (h₁ d ((show A/2 ≤ A by linarith only [hA]).trans hw.1) hv X) hh
  let p := s.scheduled d.fit d.small hk
  have hu : 9*(256*(A^3*Real.exp (Real.log (Tangent.Radii.radius N A θ k)))) ≤ 1 := by
    rw [Real.rpow_natCast] at hl
    have hz := mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (show Real.log (Tangent.Radii.radius N A θ k) ≤ -(1/100)*A by linarith only [d.radius_upper hk]))
      (by positivity : 0 ≤ A^3)
    linarith only [hz,hl]
  have hi := hg d.room.self_of_nhds p.bound p.arc (hd' s) hu
  rw [Real.exp_log (d.fit.pos hk)] at hi
  exact hi

end Board
end Gauge
end Critical.Shield.Method.Vary
