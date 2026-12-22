import Critical.TangentThermalGateStep
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalGateMaskFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


open Alarm.OffBall.Collar Outer.Residual
open scoped ENNReal
variable {E : Set (ℕ → Ω)} {k : ℕ} {x : UnitTorus}


/-- At one insertion we only test vector derivatives next to a nonzero mask.
There is no maximum over a continuum in the moment assumption. -/
def GateVector (X : TangentV) (hi : i ≤ endIndex) (E : Set Z₀) (k : ℕ) (x : UnitTorus)
    (R L : ℝ) : Prop :=
  0 ≤ L ∧ ∃ Y : Z₀ → UnitTorus → ℝ, Measurable (Function.uncurry Y) ∧
    (∀ z a, 0 ≤ Y z a) ∧ (∀ z, ∃ d : ℝ, ∀ a, Y z a ≤ d) ∧
    (∀ a, eLpNorm (fun z => Y z a) 16 ((ν₀).restrict E) ≤ ENNReal.ofReal L) ∧
    ∀ᵐ z ∂(ν₀).restrict E, ∀ a, dist a x ≤ R*(Real.sqrt (s.grid.t (k+1))) → (h₀).mask k z a ≠ 0 →
      ∀ u, dist u a ≤ (Real.sqrt (s.grid.t (k+1))) →
        ‖(h₀).vectorRate k z (forward (r₀) w.2.1.2.1 X) (d.supplied X hi k z) u‖ ≤ Y z u

def sensorBudget (m : Method q.setup) (R : ℝ) :=
  responseGain m * m.d.squareConstant * (2*(R+2))^4

theorem sensorBudget_nonneg (m : Method q.setup) (R : ℝ) : 0 ≤ sensorBudget m R :=
  mul_nonneg (mul_nonneg (responseGain_nonneg _) m.d.squareConstant_nonneg)
    (by positivity)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem applied_update (k : ℕ) (Q : C(UnitTorus,ℝ)) {H : ℝ} (hh : 0 ≤ H)
    (f : UnitTorusDomain) (hf : Screen.Supported f (testing R x))
    (hq : ∀ a, dist a x ≤ R+(Real.sqrt (s.grid.t (k+1))) → |Q a| ≤ H) :
    ‖s.update k Q (f:H₀)‖ ≤ Shot.priceAt s k * H * ‖(f:H₀)‖ := by
  let V : C(UnitTorus,ℝ) :=
    ⟨fun y => max (-H) (min H (Q y)),continuous_const.max (continuous_const.min Q.continuous)⟩
  have he : s.update k (Q-V) (f:H₀) = 0 := by
    refine (insert_support s k _ (f:=(f:H₀)) (R:=R) (x:=x) hf).2 ?_
    intro y hy
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hq y hy)
    change Q y - max _ (min _ (Q y)) = 0
    rw [min_eq_right h₂,max_eq_right h₁,sub_self]
  rw [map_sub,ContinuousLinearMap.sub_apply,sub_eq_zero] at he
  rw [he]
  refine ((s.update k V).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    (Shot.update_norm s k V hh (fun y => ?_)) (norm_nonneg _))
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [hh]) (min_le_left _ _)⟩

variable {d}
theorem GateVector.apply {hi : i ≤ endIndex} (h : d.GateVector X hi E k x R L)
    (hk : k < s.grid.k) (hr : 0 ≤ R) {ρ : ℝ} (hr' : ρ+(Real.sqrt (s.grid.t (k+1))) ≤ R*(Real.sqrt (s.grid.t (k+1)))) :
    ∃ Y : Z₀ → ℝ, (∀ z, 0 ≤ Y z) ∧ Bound ((ν₀).restrict E) 16 Y (sensorBudget m R * L) ∧
      ∀ z, ∀ f : UnitTorusDomain, Screen.Supported f (testing ρ x) →
        ‖s.update k (d.pastRate hi X k z) (f:H₀)‖ ≤ Shot.priceAt s k * Y z * ‖(f:H₀)‖ := by
  obtain ⟨hL,U,hU,hu,hb,hp,hG⟩ := h
  have he (a) : eLpNorm (fun z => U z a) ((16:ℕ):ℝ≥0∞) ((ν₀).restrict E) ≤ ENNReal.ofReal L := by
    simpa using hp a
  obtain ⟨Y,hY,hy,hy',hq⟩ := (h₀).mask_local_moment hk
    (forward (r₀) w.2.1.2.1 X) (d.supplied X hi k) (show 0 < (16:ℕ) by decide) hL hr
    U hU hu hb he x hG
  exact ⟨Y,hY,⟨mul_nonneg (sensorBudget_nonneg _ _) hL,hy,hy'⟩,fun z f hf =>
    applied_update k _ (hY z) f hf fun a ha => hq z a (ha.trans hr')⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
