import Critical.TangentDuoStart
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance uniformSeedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1050000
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



variable {h : s.Room w} {D₀ : ℝ}





open Trajectory (direction)

open Match Origin
local notation "StateColumn" => Match.Velocity MatrixData
variable {x : State} {u₀ σ : ℝ} {hb : β ≤ 1/100000000}

variable {b : ℝ → State} {r l : ℝ} {L₀ : Coordinates.Kinetic}

variable [StandardBorelSpace Ω] [Nonempty Ω]

theorem Board.uniform_start
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B J : ℝ)
    (hb : β ≤ 1/100000000) (hJ : 0 ≤ J) :
    ∃ V ≥ (1:ℝ),
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {s : Gauge W φ m B A} {x : State}
      (d : Board s (-A,x,0) N θ M) {D₀ : ℝ} (q₀ : FlatBoard d.room.self_of_nhds θ D₀)
      {R u₀ : ℝ}, MeanPath.Interior (s.sample x) P R u₀ → Trajectory.Body.Safe β J A x →
      s.FreeLevel x → ∀ {σ l r : ℝ} {L : Coordinates.Kinetic} {b : ℝ → State},
      0 < σ → cellMassSpeed A N J σ b r → ‖L‖ ≤ 1 → |σ⁻¹*l| ≤ 800/Real.sqrt N →
      let e := arcDirection b r l (σ • L)
      let Y := readingVelocity (Tangent.Radii.radius A A θ 0) x.2.1 e
      q₀.terminalRows.D 0 Y ≤ V*σ ∧ q₀.terminalRows.F 0 Y ≤ V*σ := by
  obtain ⟨K,hK,hs₀⟩ := first_stationary W φ m B (J/2) hb
  obtain ⟨T,hT⟩ := eventually_atTop.1 hs₀
  let U := 2*J+1601
  have hU : 0 ≤ U := by unfold U; positivity
  refine ⟨K*U,by unfold U; nlinarith only [hK,hJ,mul_nonneg (zero_le_one.trans hK) hJ],?_⟩
  filter_upwards [eventually_ge_atTop T,
    ((tendsto_id : Tendsto (fun z : ℝ => z) atTop atTop).const_mul_atTop q.beta).eventually
      (eventually_ge_atTop (20*(1+Real.log (8*(2+1+B+1))/2)))] with N h₁ h₄
  intro A θ M s x d D₀ q₀ R u₀ hi hx fr σ l r L b hs hm hL hl e Y
  have ht : 1 + Real.log (8*(2+1+B+1))/2 ≤ β*A/20 := by
    change 20*(1+Real.log (8*(2+1+B+1))/2) ≤ β*N at h₄
    linarith only [h₄,mul_le_mul_of_nonneg_left d.fit.low q.beta.le]
  have hg : 0 < x.2.1 := d.room.self_of_nhds.data.g_positive.trans_eq
    (values d.room.self_of_nhds.pos x d.room.self_of_nhds.inside).2.1
  obtain ⟨hd,_,hf⟩ := q₀.start_stationary (hT A (h₁.trans d.fit.low)) hi hx fr ht Y rfl
  have he := first_expense d.fit.positive.le hs hL hl hg
    (origin_mass q₀.grid.fit (macro_mass d.fit hm hJ) hs)
  dsimp only at he
  refine ⟨hd.trans ?_,hf.trans ?_⟩
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left he (zero_le_one.trans hK)
  have hc := mul_le_mul_of_nonneg_right hK (mul_nonneg hU hs.le)
  unfold U at hc ⊢
  linarith only [he,hc,mul_nonneg (show (0:ℝ) ≤ 2*J+1601 by positivity) hs.le]

end Gauge
end Critical.Shield.Method.Vary
