import Critical.AnnulusBallBuffer
import Critical.AnnulusBallRadius

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallSensorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
variable {l : ℕ} {κ c c' : ℝ} {D : ℕ}

def SensorPieces (d : Board s w N θ M) (X : TangentV) (k l : ℕ) (H c c' : ℝ) (D : ℕ) :=
  ∃ E : Set (ℕ → Ω), MeasurableSet E ∧
    (ν₀).real E ≤ Real.exp (-256*((c+11)*A)) ∧
    ∃ F : (ℕ → Ω) → UnitTorus → ℝ, Measurable (Function.uncurry F) ∧
      (∀ z x,0 ≤ F z x) ∧ (∀ z,∃ b : ℝ, ∀ x,F z x ≤ b) ∧
      (∀ x, Even.Pieces W (Real.sqrt (s.grid.t (l+1))/A^20) 128 (fun z => F z x)
        (A^D*H) (Real.exp (c'*A)*H) ((A^36)⁻¹*H)) ∧
      ∀ᵐ z ∂d.pointLaw k, z ∉ E → ∀ (hk : k ≤ endIndex) (y : UnitTorus),
        d.sensor (X:=X) hk l z y ≤ F z y

theorem sensor_pieces (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hκ : 0 < κ) (D : ℕ) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M) {j : ℕ} {c c' H : ℝ} {X : TangentV},
      j < Tangent.Radii.count N A θ → 0 ≤ H →
      d.room.self_of_nhds.RawCells (level s N θ (j+1)) κ (256*(c'+2)) →
      (∀ l ∈ between s N θ j, d.SensorPieces X (j+1) l H c c' D) →
      d.Sensors X j H c := by
  obtain ⟨L,hL⟩ := eventually_atTop.1 <| (Even.fee_factor hκ D).and (ball_power hκ)
  filter_upwards [eventually_ge_atTop L,buffer_inside (W:=W) (B:=B) m φ hκ]
    with N hn hb A θ M s w d j c c' H X hj hH hu hs l hl
  obtain ⟨he,hp⟩ := hL _ (hn.trans d.fit.low)
  obtain ⟨E,hE,hp',F,hF,h₁,h₂,h₃,h₄⟩ := hs l hl
  let a := d.room.self_of_nhds
  let G (z : ℕ → Ω) (y : UnitTorus) := (a.touch l y).indicator (fun u => F u y) z
  refine ⟨E,hE,hp',G,?_,?_,?_,?_,?_⟩
  · have hh : Function.uncurry G = {z : (ℕ → Ω) × UnitTorus | z.1 ∈ a.touch l z.2}.indicator
        (Function.uncurry F) := by
      funext z
      by_cases hz : z.1 ∈ a.touch l z.2 <;> simp [G,Function.uncurry,hz]
    rw [hh]
    exact hF.indicator (a.touch_measurable l)
  · exact fun z y => indicator_nonneg (fun _ _ => h₁ _ y) _
  · intro z
    obtain ⟨b,hb⟩ := h₂ z
    refine ⟨b,fun y => ?_⟩
    by_cases hz : z ∈ a.touch l y
    · exact (indicator_of_mem hz _).trans_le (hb y)
    exact (indicator_of_not_mem hz _).trans_le ((h₁ z y).trans (hb y))
  · intro y
    have hm : Measurable (fun z => F z y) :=
      hF.comp (measurable_id.prodMk measurable_const)
    have hc := hu.touch_fee (Finset.mem_Ico.mp hl).2 (s.scheduled d.fit d.small hj).bound
      (hb d hj hl) hm y hH (pieces_mono (h₃ y) (hp _)) (he hH)
    exact hc.mono_measure Measure.restrict_le_self
  filter_upwards [h₄] with z hz
  intro hx hk x y h₅ h₆
  exact (hz hx hk y).trans_eq (indicator_of_mem (a.touched l z x y h₅ h₆) (fun u => F u y)).symm

end Board
end Gauge
end Critical.Shield.Method.Vary

