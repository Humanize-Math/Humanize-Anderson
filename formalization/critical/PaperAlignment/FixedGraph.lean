import PaperAlignment.FixedJet
import PaperAlignment.FixedInverse
import Critical.MeterBaseSlope
import Critical.ClockThermalField

/-! Continuity in the graph norm when both matrices can vary independently. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 650000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
open Trajectory (StripChain Rules)
variable {L M R A c y t : ℝ} {a : Course (Space Ω) m}
  {p : StripChain State (-L) (-N)} {x z : State} {i j : ℕ}
  {s : Gauge W φ m B L} {v : Gauge W φ m B M}
  {r : Rules} {rates : Contact.Rates}

open Trajectory (NearLip LocalRay direction)
open Trajectory.Chart (fieldCost sensitivity)
local notation "Input" => ℝ × State × State
variable {F : ℕ → ℝ × State × State → ℝ}
local notation "kept" => Kept W φ m B J R (-β*L) p x


namespace Gauge

open TwoLoop.Physical TwoLoop.Return
variable {tail : TailRange}


variable {g : Gauge W φ m B A} {w u : Input} {x₀ : State}
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))


open LinearFlow
open Trajectory.Chart (moveCost)
open Trajectory (stateBox)


namespace Shot
variable (p : g.Shot y) (h : g.Room w)


open LinearFlow.Meter
local notation "c₀" => h.contact p.bound p.arc
local notation "t₀" => radiusTime y

variable {X : ℝ} (b : g.Large X N) (hx₀ : Allows β w x₀)
  {v : Input} {k : Grid 4} {F : (ℕ → Ω) → ℝ} {θ : ℝ}

local notation "Pair" => Input × State
local notation "j₀" => g.grid.firstFace y
open Tangent
variable {x₁ : State}

def graphOp (x₀ : State) (z : ℕ → Ω) := addBounded ((c₀).b.A z) (screen t₀ (kinetic x₀))

theorem graph_apply (x₀ : State) (z : ℕ → Ω) (f : UnitTorusDomain) :
    p.graphOp h x₀ z f =
      (h.stage j₀).ref.D f + g.potentialAt j₀ w z (f:UnitTorusL2) +
        screen t₀ (kinetic x₀) (f:UnitTorusL2) := by
  rw [h.potential]
  change ((c₀).b.A z f + _) = _
  rw [Sample.apply]
  rfl

theorem graph_eval (z : ℕ → Ω) (k : Grid 4) :
    p.graphOp h x₀ z (p.testVector h hx₀ k z) = torusOperatorMode 1 k :=
  ((p.secure_read h hx₀).solve z).1.apply_inverse _

theorem graph_diff (d : g.Room u) (z : ℕ → Ω) (f : UnitTorusDomain) (x₀ x₁ : State) :
    ‖p.graphOp d x₁ z f - p.graphOp h x₀ z f‖ ≤
      4*dist u w*‖torusFreeGenerator 1 f‖ +
      ‖g.potentialAt j₀ u z-g.potentialAt j₀ w z‖ * ‖(f:UnitTorusL2)‖ +
      ‖screen t₀ (kinetic x₁)-screen t₀ (kinetic x₀)‖ * ‖(f:UnitTorusL2)‖ := by
  rw [p.graph_apply d,p.graph_apply h,d.kinetic_stage,h.kinetic_stage,
    add_sub_add_comm,add_sub_add_comm,←ContinuousLinearMap.sub_apply,
    ←ContinuousLinearMap.sub_apply]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      (matrixKinetic_change d.cube h.cube dist_nonneg (d.matrix_dist h) _) (ContinuousLinearMap.le_opNorm _ _)))
    (ContinuousLinearMap.le_opNorm _ _))

include hx₀ in
theorem graph_invert (z : ℕ → Ω) (f : UnitTorusDomain) :
    ‖(f:UnitTorusL2)‖ ≤ 2*(t₀/β)*‖p.graphOp h x₀ z f‖ := by
  obtain ⟨hi,hl⟩ := (p.secure_read h hx₀).solve z
  conv_lhs => rw [← hi.inverse_apply f]
  exact ContinuousLinearMap.le_of_opNorm_le _ hl _

include hx₀ in
theorem graph_estimate (z : ℕ → Ω) (f : UnitTorusDomain) (v : State) :
    ‖kineticJet v f‖ ≤ 4*‖kinetic v‖ *
      (2*(‖p.graphOp h x₀ z f‖ +
        (q.setup.potential/g.startTime+t₀⁻¹)*‖(f:UnitTorusL2)‖)) := by
  let d := h.stage j₀
  have hh : ‖torusFreeGenerator 1 f‖ ≤ 2*‖d.ref.D f‖ := by
    have hu := norm_sub_norm_le (torusFreeGenerator 1 f) (d.ref.D f)
    rw [norm_sub_rev] at hu
    linarith only [hu,d.ref.near f]
  refine (kineticJet_bound v f).trans (mul_le_mul_of_nonneg_left (hh.trans
    (mul_le_mul_of_nonneg_left ?_ (by norm_num))) (by positivity))
  let V := g.potentialAt j₀ w z
  let L := screen t₀ (kinetic x₀)
  have he : d.ref.D f = p.graphOp h x₀ z f - (V (f:UnitTorusL2) + L (f:UnitTorusL2)) := by
    rw [p.graph_apply,add_assoc,add_sub_cancel_right]
  have hb : ‖V‖ ≤ q.setup.potential/g.startTime := by
    rw [show V = _ from h.potential j₀ z]
    exact h.bounded p.bound _
  have hl : ‖L‖ ≤ t₀⁻¹ := by
    unfold L
    rw [screen_as_corr hx₀.1,← p.scan_time h, (c₀).corr_eq]
    exact torusFourierMultiplier_norm_le _ _ _
  rw [he,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl ((norm_add_le _ _).trans
    (add_le_add ((V.le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
      ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))))))


end Shot
end Gauge
end Critical.Shield.Method.Vary
