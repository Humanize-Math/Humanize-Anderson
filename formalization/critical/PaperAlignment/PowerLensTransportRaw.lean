import PaperAlignment.PowerLensFirstScale
import PaperAlignment.PowerLensResult
import PaperAlignment.EarlierJointBoard
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensTransportRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 880000
set_option maxRecDepth 3500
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open scoped ProbabilityTheory
variable {δ : ℝ} (hδ : 0 < δ)

/-- The two incoming estimates in §T:motion stated before localization
onto a finite prefix. Spatial restriction may use every level. -/
def PrefixRawIncoming (hj : j < endIndex) (X : TangentV) (C c K₁ H E : ℝ) :=
  ∀ p : PT,
    let V := d.shortEntry hδ hj X p
    Bound ν₀ 128 V (N^C*H) ∧ ∀ u : ℝ, 0 < u →
      let S := C*N^C*Real.exp (-c*u)*H + Real.exp (-K₁*N)*E
      (u*rad j < dist p.1 p.2 → Bound ν₀ 128 V S) ∧
      (dist p.1 p.2 ≤ (u/8)*rad j →
        Bound ν₀ 128 (fun z => V z - (ν₀)[V | (rawInfo W (testing (u*rad j) p.1)).space] z) S)

theorem transport_raw_data {C₀ K₁ E : ℝ} (hj : j < endIndex) (X : TangentV)
    (hr : Regime C₀ N θ) (hC : 0 ≤ C) (hH : 0 ≤ H) (hE : 0 ≤ E)
    (h : d.PrefixRawIncoming hδ hj X C c K₁ H E) :
    d.ShortIncoming hδ hj X C c K₁ (A^6*H) (A^6*E) := by
  have hn := zero_lt_one.trans d.fit.positive
  have ha : 1 ≤ A := d.fit.positive.le.trans d.fit.low
  have he : 1 ≤ A^6 := one_le_pow₀ ha
  have hh : H ≤ A^6*H := le_mul_of_one_le_left hH he
  refine d.short_incoming_transfer hδ hj X hr ?_
  intro p V
  obtain ⟨hb,hf⟩ := h p
  refine ⟨hb.mono (mul_le_mul_of_nonneg_left hh (by positivity)),?_⟩
  intro u hu S
  have hp : C*N^C*Real.exp (-c*u)*H + Real.exp (-K₁*N)*E ≤ S :=
    add_le_add (mul_le_mul_of_nonneg_left hh (by positivity))
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hE he) (Real.exp_pos _).le)
  exact ⟨fun hd => ((hf u hu).1 hd).mono hp,fun hd => ((hf u hu).2 hd).mono hp⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem transport_lower {E : ℝ} (A : ℝ) (he : Real.exp (-N)*E ≤ H) :
    Real.exp (-N)*(A^6*E) ≤ A^6*H := by
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (by positivity)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem transport_error (hn : 2 ≤ N) (ha : 0 ≤ A) (hu : A ≤ 2*N) (hh : 0 ≤ H) (L : ℝ) :
    N^(-(L+12)) * (A^6*H) ≤ N^(-L)*H := by
  have hN : 0 < N := by linarith
  have hA₁ : A ≤ N^2 := by nlinarith only [hu,hn]
  rw [←mul_assoc]
  refine mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ha hA₁ 6) (by positivity : 0 ≤ N^(-(L+12)))).trans_eq ?_) hh
  rw [←pow_mul,← Real.rpow_natCast,← Real.rpow_add hN]
  norm_num

end Board
end Gauge
end Critical.Shield.Method.Vary
end
