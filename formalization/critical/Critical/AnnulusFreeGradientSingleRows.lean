import Critical.AnnulusFreeGradientSingles
import Critical.AnnulusConstantUse

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance singleGradientEventFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "h₀" => d.room.self_of_nhds
local notation "rad" => Tangent.Radii.radius N A θ
local notation "i₀" => level s N θ j
local notation "D₄" => Real.exp (-256*((historyExponent m+65)*A))

def UnweightedData (hj : j ≤ endIndex) (n : ℕ) : Prop :=
  ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ D₄ ∧
    ∀ᵐ z ∂ν₀, z ∉ E → z ∈ (h₀).safe (i₀) →
      (h₀).UnweightedRows (d.site hj) (i₀) (rad j) (N^(Room.inputPower θ n)) z

def SingleData (hj : j ≤ endIndex) (n : ℕ) (κ : ℝ) : Prop :=
  ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ D₄ ∧
    ∀ᵐ z ∂ν₀, z ∉ E → z ∈ (h₀).safe (i₀) →
      (h₀).SingleRows (d.site hj) (i₀) n κ (rad j) N θ z

theorem single_data (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ)
    (hp : ∀ᶠ r in 𝓝[>] (0:ℝ), m.Localized r 1 K) :
    ∃ b : ℝ, 0 < b ∧ ∀ {θ : ℝ}, 0 < θ → θ ≤ 1 → ∀ n : ℕ,
    ∀ᶠ N in atTop, ∀ {M A : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M)
      {j : ℕ} (hj : j ≤ Tangent.Radii.count N A θ) {κ : ℝ}, 0 < κ → κ ≤ b →
        d.UnweightedData hj n → d.SingleData hj n κ := by
  obtain ⟨b,hb,h⟩ := Room.single_columns W φ m B hp
  refine ⟨b,hb,?_⟩
  intro θ hθ hu n
  filter_upwards [h hθ hu n,eventually_ge_atTop (100*(2*Real.pi))] with
    N hn hm M A w s d j hj κ hk hb' hd
  let a := s.scheduled d.fit d.small hj
  have hr := d.fit.pos hj
  have hA := hm.trans d.fit.low
  have hπ := Real.pi_pos
  have hle : Real.exp (Real.log (Tangent.Radii.radius N A θ j)) ≤ 1 :=
    Real.exp_le_one_iff.mpr ((d.radius_upper hj).trans (by linarith only [hπ,hA] : -A/100 ≤ 0))
  have hl : 2*Real.pi*Real.exp (Real.log (Tangent.Radii.radius N A θ j)) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (d.radius_upper hj))
      (by positivity)) ?_
    rw [neg_div,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    linarith only [hA,Real.add_one_le_exp (A/100)]
  obtain ⟨E,hE,hμ,he⟩ := hd
  refine ⟨E,hE,hμ,?_⟩
  filter_upwards [he] with z hz hne hs
  have hh := hn d.fit.low d.room.self_of_nhds a.bound a.arc hle hl hk hb' (z:=z)
  rw [Real.exp_log hr] at hh
  exact hh (hz hne hs)

end Board
end Gauge
end Critical.Shield.Method.Vary
