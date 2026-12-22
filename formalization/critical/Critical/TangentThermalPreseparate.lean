import Critical.TangentThermalPredistance
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSeparateFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


variable {d}

omit [StandardBorelSpace Ω] [Nonempty Ω] [IsFiniteMeasure μ] in
private theorem choose_column {R κ L e s : ℝ} {hs : 0 < s} {x : UnitTorus}
    {F : (ℕ → Ω) → H₀} (hr : 0 < R) (hu : R ≤ 1) (hk : 0 < κ)
    (h : ∀ᵐ z ∂μ, ∃ f, LocalLeg hs f x R κ L ∧ ‖F z - f‖ ≤ L*e) :
    ∃ G : (ℕ → Ω) → H₀, (∀ᵐ z ∂μ, LocalLeg hs (G z) x R κ L) ∧
      ∀ᵐ z ∂μ, ‖G z‖ ≤ L ∧ ‖F z - G z‖ ≤ L*e := by
  classical
  let p := fun z f => LocalLeg hs f x R κ L ∧ ‖F z - f‖ ≤ L*e
  let G := fun z => if h : ∃ f, p z f then h.choose else 0
  have hh : ∀ᵐ z ∂μ, p z (G z) := by
    filter_upwards [h] with z hz
    dsimp only [G];rw [dif_pos hz]
    exact hz.choose_spec
  exact ⟨G,hh.mono fun _ h => h.1,hh.mono fun _ h => ⟨h.1.bound hr hu hk.le,h.2⟩⟩

theorem Scalable.transported (h : d.Scalable X H c)
    (hi : i ≤ endIndex) (hr : ReadySwitch s) (hβ : 1/β ≤ Real.exp A)
    {D κ γ t : ℝ} (hd : 0 < D) (hk : 0 < κ) (hg : 0 < γ)
    (hμ : μ ≤ ((ν₀).restrict ((h₀).safe (indices i))))
    (hu : A^2*Real.exp t ≤ 1)
    {F G : (ℕ → Ω) → H₀} {x y : UnitTorus}
    (hF : ∀ᵐ z ∂μ, ∃ g, LocalLeg (Shot.warm_pos (d.site hi).positive) g x (A^2*Real.exp t)
      κ (D*A/(d.site hi).S^2) ∧ ‖F z-g‖ ≤ D*A/(d.site hi).S^2*Real.exp (-(γ*A^2)))
    (hG : ∀ᵐ z ∂μ, ∃ g, LocalLeg (Shot.warm_pos (d.site hi).positive) g y (A^2*Real.exp t)
      κ (D*A/(d.site hi).S^2) ∧ ‖G z-g‖ ≤ D*A/(d.site hi).S^2*Real.exp (-(γ*A^2))) :
    Capped μ 128 (d.cross hi X F G)
      ((D^2*radialCost hk)*A^10*(radiusTime t/(d.site hi).S)^5*d.charge hi X/radiusTime t^3 +
        crossFee A c D γ (d.site hi).S*H) := by
  have ha := s.pos
  have he : 0 < A^2*Real.exp t := by positivity
  obtain ⟨F',hf,hh⟩ := choose_column he hu hk hF
  obtain ⟨G',hg',hh'⟩ := choose_column he hu hk hG
  have hb := d.cross_price hi X hμ hk hu hd.le hf hg'
  have hc := h.cross_dist hi hr hβ hg (hμ.trans Measure.restrict_le_self) hh hh'
  refine hb.split hc (by decide) ?_
  filter_upwards with z
  have hv := norm_add_le (d.cross hi X F' G' z) (d.cross hi X F G z - d.cross hi X F' G' z)
  rwa [add_sub_cancel] at hv

end Board
end Gauge
end Critical.Shield.Method.Vary
