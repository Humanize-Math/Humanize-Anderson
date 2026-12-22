import Critical.SpatialRestartGreenField
import Critical.SpatialRestartGreenSurvey
import Critical.TangentThermalPrestride
import Critical.AnnulusFrozenSpan
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialRestartGreenCoarseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




local instance spatialRestartGreenCoarseSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance spatialRestartGreenCoarseBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





variable {lo D : ℕ}
local notation "R₀" => sensorRadius s l
local notation "loss" => Real.exp (-H*A)

local notation "zone" => Room.safe (h₀) (level s N θ k)
local notation "raw" => Real.exp ((historyExponent m+41)*A)
local notation "sample" => (ℕ → Ω)


local instance spatialRestartGreenCoarseVolume : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local notation "torus" => (volume : Measure UnitTorus)
local notation "pairVol" => (Measure.prod (torus) (torus))


open Shot.Thermal
local notation "UV" => UnitTorusL2

local notation "ind" => level s N θ
variable {r : ℕ}
local notation "lag" => slotLag θ n r

private theorem scalar_ceiling {U G σ : ℝ} (hA : 1 ≤ A) (hH : 0 ≤ H)
    (hu : 0 ≤ U) (hv : U+Real.exp (10*A) ≤ Real.exp ((10+1)*A))
    (hσ : 0 ≤ σ) (hσ' : σ ≤ Real.exp A)
    (hG : G ≤ Real.exp (c*A)*H) :
    σ*(U*G + (Real.exp (c*A)*H + Real.exp (c*A)*H)) ≤ Real.exp ((c+12)*A)*H := by
  let D := Real.exp (c*A)*H
  have ht : 2 ≤ Real.exp (10*A) := by linarith only [hA,Real.add_one_le_exp (10*A)]
  have he : U*G+(D+D) ≤ Real.exp ((10+1)*A)*D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (by unfold D;positivity))
    rw [add_mul,←two_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hG hu)
      (mul_le_mul_of_nonneg_right ht (by unfold D;positivity))
  refine ((mul_le_mul_of_nonneg_left he hσ).trans
    (mul_le_mul_of_nonneg_right hσ' (by unfold D;positivity))).trans_eq ?_
  unfold D
  rw [←mul_assoc, ←mul_assoc, ←Real.exp_add,←Real.exp_add]
  ring_nf

theorem green_coarse (hj : j < endIndex) (hr : Regime C N θ)
    (ha : s.Account (Real.exp (2*A))) (hf : 4/β^2 ≤ Real.exp A)
    (hH : 0 ≤ H) (h : d.Scalable X H c) :
    Bound (d.pointLaw (j+1)) 128
      (fun z => (d.site hj.le).S*‖d.current (j:=j) (k:=j+1) hj.le hj X z‖)
      (Real.exp ((c+12)*A)*H) := by
  let a := d.site hj.le
  let p := s.scheduled d.fit d.small hj.le
  have hβ := q.beta
  have hs := a.positive
  obtain ⟨Y,hY,hy⟩ := d.current_reserve (by decide : 128 ≠ 0) hj.le hj X
    (h.2.1 _ p.bound) (h.2.2 hj _ p.bound)
  have he := scalar_ceiling (by linarith only [s.large] : 1 ≤ A) hH
    (kineticCost_nn s) (bill_price ha (le_refl (10:ℝ))) (by positivity) hf h.1
  have hy₀ : Bound (ν₀) 128 (fun z => a.S • Y z) (Real.exp ((c+12)*A)*H) := by
    refine (hY.scale a.S).mono ?_
    rw [Real.norm_of_nonneg hs.le]
    refine le_trans (le_of_eq ?_) he
    change a.S*(4/β^2/a.S*_) = _
    rw [←mul_assoc,mul_div_cancel₀ _ hs.ne']
  have hμ : d.pointLaw (j+1) ≤ ν₀ := Measure.restrict_le_self
  refine (hy₀.mono_measure hμ).major
    (aestronglyMeasurable_const.mul (d.carried_meas hj hr X).norm) ?_
  filter_upwards [ae_mono hμ hy] with z hz
  change ‖a.S * ‖_‖‖ ≤ ‖a.S • Y z‖
  rw [smul_eq_mul,norm_mul, norm_mul,Real.norm_of_nonneg (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hz.trans (le_abs_self _)) (norm_nonneg _)

end Board
end Gauge
end Critical.Shield.Method.Vary
