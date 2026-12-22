import Critical.TangentDuoTrace
import Critical.SpatialRestartMacroCalm

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoApproxFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance duoApproxSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoApproxBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)



open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}


def terminalCalm (h : s.Room w) (i l : ℕ) (x : UnitTorus) (t : ℝ) :=
  h.safe l ∩ {z | Rest h i l x (A^3*Real.exp t) z}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminalCalm_measurable (h : s.Room w) (i : ℕ) (hl : l ≤ s.grid.k) (x : UnitTorus)
    (t : ℝ) : MeasurableSet (terminalCalm h i l x t) :=
  (h.safe_meas hl).inter (rest_event _ _ _ _ _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem terminalCalm_shift {x y : UnitTorus} {t : ℝ}
    (hxy : dist y x ≤ A^3*Real.exp t/2) {z : Z₀}
    (hz : z ∈ terminalCalm h i l x t) :
    Rest h i l y (A^2*Real.exp t) z := by
  refine Rest.shift hz.2 ?_
  have hq : 2*(A^2*Real.exp t) ≤ A^3*Real.exp t := by
    rw [←mul_assoc,pow_succ' A 2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [s.large] : 2 ≤ A) (sq_nonneg _))
      (Real.exp_pos _).le
  linarith only [hxy,hq]

variable {b}

theorem EarlierSize.change (hd : DecisionJets W φ m B)
    (hs : ∀ j < s.grid.k, ∀ z, h.mask j z = h.frozenMask j z)
    (hv : b.EarlierSize k X v a H c)
    (hil : i ≤ l)
    (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l) (p : Ends)
    {T γ : ℝ}
    (hp : ∀ z x, InBall (h.contact hl ht) z x A T γ)
    (hμ : μ ≤ ν₀)
    (hr : ∀ᵐ z ∂μ, z ∈ h.safe l ∧
      Rest h i l p.2 (A^2*Real.exp t) z) :
    let q := h.contact hl ht
    Capped μ 128 (changeJet q (b.earlierJet k X v a i) (b.earlierJet k X v a l) p)
      ((T/q.S)^2*Real.exp (-(γ*A^2))*(4*Real.exp (c*A)*H)) := by
  intro o
  obtain ⟨Y,hY,hy⟩ := (hv.2 l hl).sub (hv.2 i (hil.trans hl)) (by decide)
  have hc : 0 ≤ (T/o.S)^2*Real.exp (-(γ*A^2)) := by positivity
  have hb : 4*Real.exp (c*A)*H = 2*(Real.exp (c*A)*H) + 2*(Real.exp (c*A)*H) := by ring
  rw [hb]
  refine ((hY.capped.mono_measure hμ).weighted hc ?_)
  filter_upwards [hr,ae_mono hμ hy,ae_mono hμ
      (b.terminal_calm hd hs hil hl k X v a p.2 (A^2*Real.exp t))] with z hz hyz hf
  let D := b.earlierJet k X v a l z - b.earlierJet k X v a i z
  obtain ⟨f,hv',he⟩ := (hp z p.2).2
  rw [show -(h.contact hl ht).s = t from neg_neg _] at hv'
  have he₁ : D (f:H₀) = 0 := by
    unfold D earlierJet
    rw [ContinuousLinearMap.sub_apply,(hf hz.1 hz.2 f hv').2,sub_self]
  have hD : ‖D‖ ≤ ‖Y z‖ :=
    hyz.trans (by rw [Real.norm_eq_abs]; exact le_abs_self _)
  have he₂ := D.le_opNorm (o.G z (markedSource o p.2)-(f:H₀))
  rw [map_sub,he₁,sub_zero] at he₂
  unfold changeJet
  have h₁ := (hp z p.1).1
  refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ((mul_le_mul h₁
    (he₂.trans (mul_le_mul hD he (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans h₁)).trans_eq ?_)
  unfold o
  ring

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
