import Critical.TangentSlotStrict
import Critical.SpatialRestartPrior
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotStoppedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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

open scoped ENNReal

local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus

variable {k : ℕ}

local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)

open Shot.Backheat Room

open Alarm.OffBall


/-- The measured earlier rows are tested only on the stopped safe event.
The geometric localization and its cost follow from the independent copy. -/
def StoppedSlices (hj : j < endIndex) (X : TangentV) (r f n : ℕ) (u H χ : ℝ)
    (E : Set (ℕ → Ω)) :=
  forward (r₀) w.2.1.2.1 X ≠ 0 →
    ∀ l ∈ between s N θ j, A^(f+2+2*(4*n))*s.grid.t 0 < s.grid.t (l+1) →
    let a₁ := A^(r+13)*H/scaling w A (r₀) X
    d.OldWindows j l (j-r) u a₁ X ∧
    d.StoppedMoment hj X l f n (strip χ A*a₁) χ E

theorem stopped_prior (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hL : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K)
    (hd : DecisionJets W φ m B) (θ : ℝ) :
    ∀ᶠ N in atTop, ∀ {A M J : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      d.DecisionSignals → w ∈ Plate β J A → ‖w.2.1.2.1‖ ≤ 1 →
      ∀ {r D f n : ℕ} {u H χ : ℝ} {E : Set (ℕ → Ω)} {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
        60 ≤ f → frozenExponent q m.H K+234 ≤ u → 0 < χ → MeasurableSet E →
        (ν₀).real (d.slotSafe (j+1) E)ᶜ ≤ Real.exp (-256*(4*(frozenExponent q m.H K+64)*A)) →
        ∀ {X : TangentV}, d.StoppedSlices hj X r f n u H χ E → d.PriorSlices hj X r D f n u H χ E := by
  obtain ⟨γ,hγ,hy⟩ := Room.frozen_slot q Ω
  have hc := slot_exponent m K
  have ht := Shot.slot_charge hc hγ
  obtain ⟨D₀,h₀'⟩ := eventually_atTop.1
    ((hy.and ht).and (switch_ready W φ m B))
  filter_upwards [paused_high W φ m B zero_lt_one hL,count_length θ,
      eventually_ge_atTop D₀,eventually_ge_atTop (32770:ℝ),
      eventually_ge_atTop (Real.exp 2*(8*(2+1+B+1))),
      eventually_ge_atTop (2*φ.radius),eventually_ge_atTop m.d.φ.radius,
      eventually_ge_atTop m.dependency] with N h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
      A M J w s d hs hw hv r D f n u H χ E j hj hf hu hχ he hr X hx hne l hl hgap
  obtain ⟨ha,hb⟩ := hx hne l hl hgap
  obtain ⟨⟨hg,hh⟩,hd'⟩ := h₀' A (h₃.trans d.fit.low)
  have hA := h₄.trans d.fit.low
  have hA' := h₅.trans (d.fit.low.trans (show A ≤ A^2 by nlinarith only [hA]))
  have nh : ((j+1 : ℕ) : ℝ) ≤ A :=
    (Nat.cast_le.mpr (show j+1 ≤ Tangent.Radii.count N A θ from hj)).trans (h₂ d.fit)
  refine ⟨ha,d.stopped_rows hd hs hj (Finset.mem_Ico.mp hl).2 hw nh hA'
    (h₆.trans d.fit.low) (h₇.trans d.fit.low) (h₈.trans d.fit.low) hf hA
    (fun hi => hg d.room.self_of_nhds hi hd (hd' s))
    (by linarith only [hc] : 0 ≤ frozenExponent q m.H K)
    (h₁ d ((show A/2 ≤ A by linarith only [hA]).trans hw.1) hv X) hh he hr ?_ hχ hb⟩
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hu]) s.pos.le)

end Board
end Gauge
end Critical.Shield.Method.Vary
