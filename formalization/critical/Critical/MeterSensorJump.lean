import Critical.AnnulusFrozenWide
import Critical.AnnulusPointActive
import Critical.MeterSensorSurvey

/-! The two actual jump observables on each physical mesh interval.
The equalities between the parameter derivatives and the chosen linear
versions hold on the corresponding restricted laws. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance meterSensorJumpFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 690000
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

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frozenSite_eq (hj : j ≤ endIndex) :
    d.frozenSite hj = d.site hj :=
  let p := s.scheduled d.fit d.small hj
  ((h₀).contact_sensor p.bound p.arc).symm

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem frozenPointLaw_eq (hj : j ≤ endIndex) :
    d.frozenPointLaw j = d.pointLaw j := by
  have hh : level s N θ j ≤ s.grid.k := (s.scheduled d.fit d.small hj).bound
  rw [frozenPointLaw,pointLaw,(h₀).frozenSafe_eq hh]

theorem frozenState_eq (hk : k ≤ endIndex) (X : TangentV) (z : ℕ → Ω)
    {l : ℕ} (hl : l ≤ s.grid.k) :
    d.frozenState hk X z l = d.state hk X z l := by
  rw [frozenState,(h₀).frozenJet_eq hl,d.frozenMotion_eq]
  rfl

theorem frozenForce_ae (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) :
    d.force hj hk X =ᵐ[d.pointLaw j] d.frozenForce hk X (level s N θ j) := by
  have hh : level s N θ j ≤ s.grid.k := (s.scheduled d.fit d.small hj).bound
  filter_upwards [d.force_eq hj hk X] with z hz
  rw [hz,frozenForce,d.frozenState_eq hk X z hh]

theorem frozenJump_ae (hj : j < endIndex) (hr : Regime C N θ)
    (X : TangentV) (x : PT) :
    d.transferJump hj X x =ᵐ[d.pointLaw (j+1)] d.frozenJump hj X x := by
  have ht : d.pointLaw (j+1) ≤ d.pointLaw j :=
    Measure.restrict_mono (Shot.later_safe (h₀) (d.level_le hj (Nat.le_succ j) hr)) le_rfl
  filter_upwards [d.frozenForce_ae (j:=j+1) (k:=j+1) hj hj X,
    ae_mono ht (d.frozenForce_ae (k:=j+1) hj.le hj X)] with z h₁ h₂
  rw [transferJump,frozenJump,d.frozenSite_eq,h₁,h₂]

theorem transferJump_eq (hj : j < endIndex) (hr : Regime C N θ)
    (X : TangentV) (x : PT) (p : ℝ≥0∞) :
    eLpNorm (d.transferJump hj X x) p (d.pointLaw (j+1)) =
      eLpNorm (d.frozenJump hj X x) p (d.frozenPointLaw (j+1)) := by
  rw [d.frozenPointLaw_eq (j:=j+1) hj]
  exact eLpNorm_congr_ae (d.frozenJump_ae hj hr X x)

variable {b : ℝ}

/-- The chosen cutoff and spatial multiplier are independent of the velocity. -/
theorem physical_stage_wide (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (q : Plan β) (hB : 0 < B) (h : ℝ) (hb : 0 < b) (K : ℝ) :
    ∃ L : ℝ, ∀ {m : Method q.setup}, m.H = h → L ≤ m.C →
    (∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r b K) → Alarm.Family m →
    ∀ {χ : ℝ}, 0 < χ →
    ∀ a f n : ℕ, 1 ≤ f → ∀ᶠ N in atTop,
    ∀ {A θ M J : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), w ∈ Plate β J A →
      ∀ {C r b u : ℝ} (g : Regime C N θ) (hg : 0 < w.2.1.2.1)
        (hq : w.2.1.2.1^2*N ≤ 64), |r| ≤ N → |b| ≤ (2+C)*(w.2.1.2.1^2)^2 →
      let z := g.geometry d.fit hg hq
      let p := z.budget g.ready
      ∀ x : TangentV, let X := Tangent.Match.trial r b p.g x
      ∀ {j} (hj : j < p.J), let H := d.request p z.size x X j
        ∀ {E : Set (ℕ → Ω)}, d.FrozenSurvey (j+1) f n u χ (frozenExponent q h K) E →
        d.FrozenStages hj X a f n u H E →
        ∀ y : PT, eLpNorm (d.transferJump hj X y) 128 (d.pointLaw (j+1)) ≤
          ENNReal.ofReal (jumpLimit N H) := by
  obtain ⟨L,hL⟩ := frozen_stage_wide W φ q hB h hb K
  refine ⟨L,?_⟩
  intro m hm hw hloc hfam χ hχ a f n hf
  filter_upwards [hL hm hw hloc hfam hχ a f n hf] with N hN
  intro A θ M J s w d hP C' r b' u g hg hq hr hb' z p x X j hj H E hs hst y
  rw [d.transferJump_eq hj g]
  exact hN d hP g hg hq hr hb' x hj hs hst y

end Board
end Gauge
end Critical.Shield.Method.Vary
