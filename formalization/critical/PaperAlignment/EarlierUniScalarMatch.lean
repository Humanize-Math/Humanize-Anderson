import PaperAlignment.EarlierUniInit
import PaperAlignment.EarlierUniScalarData
import PaperAlignment.EarlierUniScalarPlate
import PaperAlignment.AmplitudeBoard
import PaperAlignment.EarlierUniErrors

/-! The deterministic scalar pair and its five initial estimates on the actual physical readings. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance iEarlierUniScalarMatchUnit : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 5600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 3000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M : ℝ} {w : Input} {s : Gauge W φ m B A}
open Tangent
namespace Gauge
open VaryMatrix
open scoped ContinuousMap
open Tangent.Cylindrical Channel Tangent.Cylindrical.Local Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)
namespace Board
variable {θ C : ℝ} {i j k l n f p : ℕ} (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData
local notation "rad" => Tangent.Radii.radius N A θ
local notation "ind" => level s N θ
open Shot.Backheat Room Shot.Thermal

variable [StandardBorelSpace Ω] [Nonempty Ω]
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
open Even Even.Pieces


open Tangent.Match
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {y : ℝ} (e : s.Shot y)


open Shot
local notation "μ₀" => (volume : Measure UnitTorus)
local notation "ν₂" => (Measure.prod μ₀ μ₀)

open TwoLoop.Return.Difference
open Amplitude (startScalars startTrial startSize ScalarData Working)
variable {c Q d₀ a b Λ ε H : ℝ}

def ScalarStart (d : Board s w N θ M) (C Λ ε c Q d₀ a b : ℝ) : Prop :=
  let r := Tangent.Radii.radius N A θ 0
  let ℓ := r/Real.exp (-A)
  let g := Real.sqrt Q
  let T := d.physicalReadings
  |r^2*(d₀*a)| ≤ A ∧ |d₀^2*b| ≤ A ∧
  r^2*|a| ≤ 4*C*(g*ℓ^2)^2 ∧
  |b+(2*Real.pi^2)⁻¹*Q^2| ≤ 4*C*Q^2*N^(-1/50:ℝ) ∧
  T.m 0 (1,r^2*(d₀*a),d₀^2*b,0) = 0 ∧ T.b 0 (1,r^2*(d₀*a),d₀^2*b,0) = 0 ∧
  ScalarData T r c g d₀ a b C Λ ε (N^(-1/50:ℝ)) ∧
  ∀ l μ t u : ℝ,
    let X := startTrial r c g d₀ a b l μ t u
    trialInput (d₀*g) N (startScalars r c g d₀ l μ t u) ≤
      6*startSize g (N^(-1/50:ℝ)) l μ t u ∧
    HasDerivAt (fun v : ℝ => (-(A+v*l),
      Amplitude.state (c+v*(l*a+μ/r^2)) (Q+v*(l*b+g*t)) (d₀+v*u),(0:State)))
        (forward r (d₀*g) X) 0 ∧
    Amplitude.axisRead (T.z 0 X) =
      (d.meanField 0 X 0 - d.meanField 0 X (axis 0)) / unit

theorem scalar_start_match (h : Working β H N A c Q d₀) (hH : 0 < H)
    (hw : 65536 ≤ N ∧ (N^4)⁻¹ ≤ ε ∧ (1+256*H)*N^(-49/50:ℝ) ≤ ε)
    (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hε : ε ≤ 1) (hq : (d₀*Real.sqrt Q)^2*N ≤ 64)
    (d : Board s (-A,Amplitude.state c Q d₀,0) N θ M)
    (hi : d.UniInit C Λ ε) :
    ∃ a b, d.ScalarStart C Λ ε c Q d₀ a b := by
  obtain ⟨hd,hu,he,hc,hg⟩ := Amplitude.scalar_first_costs h hH hw d.fit hq
  obtain ⟨a₁,b₁,ha₀,hb₀,ha,_,hb,hm,hv,ht,_⟩ := hi
  let a := a₁/d₀
  let b := b₁/d₀^2
  have ha₁ : d₀*a = a₁ := mul_div_cancel₀ _ hd.ne'
  have hb₁ : d₀^2*b = b₁ := mul_div_cancel₀ _ (sq_pos_of_pos hd).ne'
  rw [← ha₁] at ha₀ ha hm hv ht
  rw [← hb₁] at hb₀ hb hm hv ht
  have hn := zero_lt_one.trans d.fit.positive
  have hn' := Real.rpow_nonneg hn.le (-1/50:ℝ)
  obtain ⟨ha',hb'⟩ := Amplitude.scalar_first_slopes (c:=c)
    (ℓ:=r₀/Real.exp (-A)) hd hu h.positive hC hn' ha hb
  refine ⟨a,b,ha₀,hb₀,ha',hb',hm,hv,
    Amplitude.scalar_data hd hu he hc hε (Real.sqrt_nonneg _) hg hC hΛ hn' ht,?_⟩
  intro l μ t u X
  refine ⟨?_,Amplitude.start_trial_derivative (d.fit.pos (Nat.zero_le _)) hd h.positive _ _ _ _ _,
    d.axis_scalar_reading X 0 (Nat.zero_le _)⟩
  rw [uni_input_formula]
  simpa only [startScalars,Amplitude.scalar_norm] using
    Amplitude.start_size_change hd hu he hc hε (Real.sqrt_nonneg _) hg hn' l μ t u


end Board
end Gauge
end Critical.Shield.Method.Vary
end