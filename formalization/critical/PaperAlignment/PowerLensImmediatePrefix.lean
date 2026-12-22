import PaperAlignment.PowerLensImmediateBill
import PaperAlignment.PowerLensContactDepth
import Critical.AnnulusFrozenItem

/-! Conditional payment at the transport order for the actual uncentered
    Gaussian motion, including the Ornstein–Uhlenbeck primitive. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance ulLensImmediatePrefix : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2100000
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
open Tangent.Match Even
local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus
variable {k p : ℕ} {t H c : ℝ} {X : TangentV}


open Shot Even.Pieces
local notation "rad" => Tangent.Radii.radius N A θ



set_option Elab.async false
variable {σ : ℝ} (hσ : 0 < σ)

open Shot.Backheat Room Shot.Thermal Tangent.FreeSum Alarm.OffBall

variable {ρ a b r N₁ Q : ℝ} {S : Set (ℕ → Ω)} {Y : (ℕ → Ω) → ℝ}

variable {i l lo D v e : ℕ} {a₁ : ℝ}
local notation "σ₀" => scaling w A (r₀) X


theorem immediate_paid_prefix (h : d.Register J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (b : d.Restarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hk : k ≤ j+1) (hm : Margin A θ D v)
    (hh : 0 ≤ H) (hs : (σ₀) ≤ Real.exp (13*A)*H)
    (ha : (σ₀)*a₁ ≤ A^e * H)
    {Y Z : (ℕ → Ω) → ℝ}
    (hz : d.NextCost (hk.trans h.last) X l lo D a₁ (Real.exp (L*A)) 15 Z)
    (hy : ∀ᵐ z ∂ν₀, ‖Y z‖ ≤ (σ₀)*‖Z z‖) :
    PiecesAt s l (overhead θ D + e) v (L+14) H Y := by
  have hp := (Shot.factor_pos A (r₀) w.2.1.2.1 X).le
  have he := d.next_price h hk hz (d.recurrent_price h b hk)
  have hA := d.fit.positive.le.trans d.fit.low
  refine (Bill.mono he h.one ((Real.exp_pos _).le.trans h.two) (Real.exp_pos _).le ?_).paid
    hp s.pos.le ha (hm hh hp hs) hy
  unfold amount overhead
  rw [←pow_succ',pow_mul]
  exact pow_le_pow_right₀ (one_le_pow₀ hA) (by omega)

theorem immediate_hit_prefix (h : d.Register J j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hrest : d.Restarts j l lo D 15 a₁ (Real.exp (L*A)) X)
    (hk : k ≤ j+1) (hm : Margin A θ D v) (hh : 0 ≤ H) (hσ₀ : (σ₀) ≤ Real.exp (13*A)*H)
    (ha : (σ₀)*a₁ ≤ A^e * H)
    (hi : lo ≤ i) (x : UnitTorus) (hs : MeasurableSet S)
    (he : ∀ u, Cloud.SmallConclusion ν₀
      (rawInfo W (Metric.closedBall u (sensorRadius s l))).space S A N₁ Q) :
    Capped ((ν₀).restrict S) 128
      (fun z => (σ₀)*d.hitSum (hk.trans h.last) X i D x z)
      (A^(-N₁/128)*(A^(overhead θ D + e)*H)+
        Real.exp (-Q*A/256)*(Real.exp ((L+14)*A)*H)+(A^(36+v))⁻¹*H) := by
  have ht := d.hit_price (l:=l) (D:=D) (hk.trans h.last) X hi h.one (Real.exp_pos (L*A)).le 15 x
  have hp : 0 < (σ₀) := Shot.factor_pos A (r₀) w.2.1.2.1 X
  refine immediate_pieces s.pos (d.immediate_paid_prefix h hrest hk hm hh hσ₀ ha ht ?_) hs he
  filter_upwards with z
  have hA := s.pos
  simp only [norm_mul,Real.norm_of_nonneg hp.le,Real.norm_of_nonneg (pow_nonneg hA.le D)]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (d.fit.positive.le.trans d.fit.low))) hp.le


end Board
end Gauge
end Critical.Shield.Method.Vary
end
