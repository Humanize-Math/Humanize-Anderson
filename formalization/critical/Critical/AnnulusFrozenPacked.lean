import Critical.AnnulusBallPacked
import Critical.AnnulusFrozenPrefix
import Critical.TransitFrozenMotion
import Critical.AnnulusBallScale

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenPackedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Shot.Backheat Room
variable {l p : ℕ} {D : ℝ} 

local notation "σ₀" => scaling w A (r₀) X

theorem frozen_packed_motion (hw : w ∈ Plate β J A) (hφ : 2*φ.radius ≤ A)
    (hm : m.d.φ.radius ≤ A) (hk : k ≤ endIndex) (hc : (k:ℝ) ≤ A)
    (hb : ∀ i < k, ∀ hi : i ≤ endIndex, d.Calibrated hi)
    (hl : l ≤ s.grid.k) (hs : ‖push (endLevel) ((h₀).channels l)‖ ≤ A/s.startTime)
    (hp : p ≠ 0) (hD : 0 ≤ D)
    (hq : ∀ i < k, ∀ t, Even.Bound ν₀ (2*p) ((d.walk X k i).read t) (D/σ₀)) :
    Even.Capped ν₀ (2*p) (d.frozenScaled hk X l)
      (prefixRate m l * ((A^17 * (A/s.startTime)) *
        (Real.exp (8*A/(2*p)) * (4*A*((D+D)+Even.pairCost p*(D+D)))))) := by
  let V := d.motion hk X
  have ha := s.pos
  have hu : 0 < σ₀ := Shot.factor_pos A (r₀) w.2.1.2.1 X
  have hr : 0 ≤ Even.pairCost p := zero_le_one.trans (Even.pairCost_one p)
  obtain ⟨ht,hv⟩ := d.template hk hc
  let den (i : Fin k) := (s.scheduled d.fit d.small (i.isLt.le.trans hk)).denominator (h₀)
  let b := scan (d.walk X k) N θ k
  let a := (h₀).channels (endLevel)
  let c := (h₀).channels l
  have h₁ : ∀ i : Fin k, Real.exp (-(4*A)) ≤ |den i| :=
    fun i => (s.scheduled d.fit d.small (i.isLt.le.trans hk)).denominator_lower (h₀)
  have he := packed_average W (ρ:=(V.offset:Measure UnitTorus)) (n:=endLevel)
    (level:=fun i => level s N θ i) (den:=den) (hd:=h₁) (c:=c)
    (d.grids hk) b a (sq_pos_of_pos ha) ht (d.spread_channel hk hw hφ hm hl) hp
    (div_nonneg hD hu.le) (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) ha.le)
    (fun i t => hq i.1.1 i.1.1.isLt (place i t)) (d.pricing hw hk hb)
    (by linarith only [s.large])
  have hg := prefixRate_nn m l
  refine (he.capped.weighted (mul_nonneg hu.le hg) ?_).mono ?_
  · filter_upwards [(h₀).frozen_prefix_cost (coord ((endLevel)+1)) hl] with z hz
    change ‖σ₀ • V.frozen l z‖ ≤ _
    refine (_root_.norm_smul_le (σ₀) (V.frozen l z)).trans ?_
    rw [Real.norm_of_nonneg hu.le,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hz _) hu.le
  let f := Real.exp (8*A/(2*p)) * (4*A*((D+D)+Even.pairCost p*(D+D)))
  have hf : 0 ≤ f := by unfold f; positivity
  have hd := s.startTime_pos
  refine le_trans (b:=prefixRate m l * ((volumePrice k (annulus N θ) (A^2) *
    ‖push (endLevel) c‖)*f)) (le_of_eq ?_) ?_
  · change σ₀ * prefixRate m l * ((volumePrice k (annulus N θ) (A^2) * ‖push (endLevel) c‖) *
      (Real.exp (8*A/(2*p)) * (4*A * ((D/σ₀+D/σ₀)+Even.pairCost p*(D/σ₀+D/σ₀))))) = _
    unfold f
    field_simp
    ring
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul hv hs (norm_nonneg (push (endLevel) c)) (by positivity)) hf) hg

end Board
end Gauge
end Critical.Shield.Method.Vary
