import PaperAlignment.EarlierReturn

/-! Simultaneous constants for the actual heat legs over all observation radii. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 3200000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Room
open Shot Shot.Thermal Shot.Backheat Board RealAxis.HeatSymbol



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}




structure TrueRule (q : Plan β) where
  L : ℝ
  κ : ℝ
  γ : ℝ
  α : ℝ
  hL : 0 < L
  hκ : 0 < κ
  hγ : 0 < γ
  hα : 0 < α
  solve : ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {i j : ℕ} (hi : i ≤ j) (hj : j ≤ s.grid.k)
      {u t : ℝ} (hu : u ∈ s.grid.arc i) (ht : t ∈ s.grid.arc j),
      2 ≤ A → Alarm.Thermal.Slender t →
      let b := h.contact (hi.trans hj) hu
      let a := h.contact hj ht
      4*b.S ≤ a.S →
      let cost := L*A^3/b.S^2
      let free := fun (y : UnitTorus) (z : ℕ → Ω) => returned a b z (normalPulse a y)
      ∀ (y : UnitTorus) (z : ℕ → Ω),
      h.Vacant z y (A^2*Real.exp t) (2*(b.S/16)) i j →
      ShellBill (warm_pos b.positive) y (Real.exp t) κ cost
        (cost*Real.exp (-(γ*A^2))) (free y z) ∧
      ∀ {x : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ z' : ℕ → Ω, h.Vacant z' y (A^2*Real.exp t) (2*(b.S/16)) i j →
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt j w z (v:H) = s.potentialAt j w z' (v:H)) →
      (∀ v : UnitTorusDomain, Screen.Supported v (testing (R/5) x) →
        s.potentialAt i w z (v:H) = s.potentialAt i w z' (v:H)) →
      ShellBill (warm_pos b.positive) y (Real.exp t) κ (cost*Real.exp (-(α*(R/Real.exp t))))
        (cost*Real.exp (-(γ*A^2))) (free y z - free y z')

theorem true_rule (q : Plan β) : Nonempty (TrueRule q) := by
  obtain ⟨L,κ,γ,α,hL,hκ,hγ,hα,h⟩ := true_return q
  exact ⟨⟨L,κ,γ,α,hL,hκ,hγ,hα,h⟩⟩

#print axioms true_rule
end Gauge.Room
end Critical.Shield.Method.Vary