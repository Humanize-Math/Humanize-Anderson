import Critical.TransitArcGreenDiscount
import Critical.TransitArcGreenRows
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenReadyFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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

theorem green_piece_price {N A H : ℝ} (hn : 2 ≤ N) (ha : N ≤ A) (hh : 0 ≤ H) :
    (A^32)⁻¹*H ≤ N^(-1/5:ℝ)*H/2 := by
  have hn' : 1 ≤ N := by linarith only [hn]
  have hp := zero_lt_one.trans_le hn'
  have hu : N⁻¹ ≤ N^(-1/5:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  rw [← div_mul_eq_mul_div]
  refine mul_le_mul_of_nonneg_right (le_trans ?_
    (div_le_div_of_nonneg_right hu (by norm_num : (0:ℝ) ≤ 2))) hh
  have hA := hp.trans_le ha
  rw [div_eq_mul_inv,← mul_inv,inv_le_inv₀ (by positivity) (by positivity)]
  exact (mul_le_mul ha (hn.trans ha) (by norm_num) (hp.le.trans ha)).trans
    ((sq A).ge.trans (pow_le_pow_right₀ (hn'.trans ha) (by decide)))

def LocalRows (hj : j < endIndex) (X : TangentV) (ρ H c : ℝ) (D : ℕ) : Prop :=
  let μ := d.pointLaw (j+1)
  let a := A^D*H
  let b := Real.exp (c*A)*H
  let r := (A^36)⁻¹*H
  ∀ p : PT,
    GreenPieces W μ ρ
      (fun z => Reading.report (d.site hj.le).positive (d.current (k:=j+1) hj.le hj X z) p) a b r ∧
    GreenPieces W μ ρ (d.sampleEntry (j:=j+1) hj X p) a b r

theorem green_localized (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) (hχ : 0 < χ) (D : ℕ) :
    ∀ᶠ N in atTop, ∀ {A θ M C : ℝ} {w : Input} {s : Gauge W φ m B A}
      (d : Board s w N θ M) {j : ℕ} (hj : j < Tangent.Radii.count N A θ)
      {κ ρ u H c : ℝ} {X : TangentV}, Regime C N θ → d.DecisionSignals →
      (Tangent.Radii.radius N A θ (j+1))^2/(Tangent.Radii.radius N A θ j)^2 ≤ N^(1/10000:ℝ) →
      d.room.self_of_nhds.FrozenCells (level s N θ (j+1)) χ u → 256*(c+2)+1 ≤ u →
      (∀ l < level s N θ (j+1), s.grid.t (level s N θ (j+1)) ≤ A^1*s.grid.t (l+1) →
        max s.buffer ρ ≤ χ*Real.sqrt (s.grid.t (l+1))) →
      d.LocalPressure hj κ ρ c D → 0 ≤ H → d.LocalRows hj X ρ H c D →
      (∀ p : PT, Bound (d.pointLaw (j+1)) 128
        (fun z => Reading.report (d.site hj.le).positive (d.current (k:=j+1) hj.le hj X z) p)
        (N^(1/100:ℝ)*H)) →
      (∀ p : PT, eLpNorm (d.transferJump hj X p) 128 (d.pointLaw (j+1)) ≤
        ENNReal.ofReal (N^(-1/5:ℝ)*H/2)) →
      d.GreenReadings X j H κ := by
  obtain ⟨A₀,h₀'⟩ := eventually_atTop.1 (green_discount W φ m B hχ D)
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop (2:ℝ)] with N hN hn
  intro A θ M C w s d j hj κ ρ u H c X h hs ht hc hu hr hP hH hY hprev hJ
  have hp := green_piece_price hn d.fit.low hH
  have hq := h₀' A (hN.trans d.fit.low) d hj hs ht hc hu hr hP hH
  refine d.green_from_rows h (fun _ => hprev) ?_
  intro _ p ν
  refine ⟨?_,(hq p _ (hY p).2).mono hp,?_⟩
  · intro x
    have hh := (hq p _ (hY x).1).bound ((hprev x).measured.mono_measure Measure.restrict_le_self)
    exact hh.mono (by linarith only [hp,hh.pos])
  have hn' := zero_lt_one.trans d.fit.positive
  have hj' : Bound (d.pointLaw (j+1)) 128 (d.transferJump hj X p) (N^(-1/5:ℝ)*H/2) :=
    ⟨by positivity,d.jump_meas hj h X p,by simpa only [Nat.cast_ofNat] using hJ p⟩
  exact hj'.capped.mono_measure Measure.restrict_le_self

end Board
end Gauge
end Critical.Shield.Method.Vary
