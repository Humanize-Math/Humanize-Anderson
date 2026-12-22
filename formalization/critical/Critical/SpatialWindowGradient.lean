import Critical.AnnulusFrozenCompact
import Critical.SpatialWindowPaid
import Critical.SpatialWindowRelay
import Critical.SpatialTotalGiven

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialWindowGradientFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)



local instance spatialWindowGradientSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialWindowGradientBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

variable {D : ℕ}
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
local notation "range₀" => m.dependency*(⌊A⌋₊:ℝ)*Real.sqrt (t₀)


def strip (χ A : ℝ) := Real.exp (offsetGain χ/2*A)

theorem strip_nn (χ A : ℝ) : 0 ≤ strip χ A := (Real.exp_pos _).le

def UniformGradient (k : ℕ) (hp : RateProbes s K) (χ : ℝ) (E : Set (ℕ → Ω)) :=
  ∀ᵐ z ∂(Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))), z ∉ E → (h₀).SensorBound (π₀) (level s N θ k) (strip χ A) z hp

variable {χ : ℝ}

theorem scaled_ticket (hk : k ≤ endIndex) (X : TangentV)
    (hl : l < s.grid.k) (hp : RateProbes s K) (hL : l < level s N θ k)
    (hg : d.GuardRadii hk (pause s N θ k i) l D)
    (hh : d.UniformGradient k hp χ E) (x : UnitTorus) :
    ∀ᵐ z ∂μ₀, z ∉ E → ‖d.frozenRecent hk X i l z x‖ ≤
      ((scaling w A (r₀) X)*strip χ A) * ‖A^D*d.hitSum hk X (pause s N θ k i) D x z‖ := by
  let S := d.batch hk (pause s N θ k i)
  have ht := (ae_ball_iff S.countable_toSet).mpr
    (fun p hat => d.missed_rate hk X hl hp hL hg x hat)
  filter_upwards [hh,ht,ae_restrict_of_ae (d.recent_exact hk X i hl hp),
    ae_restrict_of_ae (d.hits_integrable hk X D x)] with z hz hu hr hi
  intro he
  have hs : 0 < scaling w A (r₀) X := Shot.factor_pos _ _ _ _
  rw [hr x,norm_mul,Real.norm_of_nonneg hs.le,norm_norm,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hs.le
  have hA : 1 ≤ A^D := one_le_pow₀ (by linarith only [s.large])
  have hg := strip_nn χ A
  refine le_trans (b:=(strip χ A*A^D)*d.hitSum hk X (pause s N θ k i) D x z) ?_ ?_
  · rw [hitSum,← integral_const_mul]
    refine norm_integral_le_of_norm_le ((hi _).const_mul _) ?_
    filter_upwards [(ae_ball_iff S.countable_toSet).mpr hu] with t hs
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p h₁ => ?_)
    by_cases hb : dist x (place p.1 t) < A^D/lattice N A θ k p.1.1.1
    · rw [hits,if_pos hb,one_mul]
      exact ((d.sensorLine hl hp z x).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ((hz he l hL hl x).trans
          (le_mul_of_one_le_right hg hA)) (norm_nonneg _))
    · have hm : hits D x t p = 0 := if_neg hb
      rw [hs p h₁ hm,hm,norm_zero,zero_mul,mul_zero]
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (Real.le_norm_self _) hg

end Board
end Gauge
end Critical.Shield.Method.Vary
