import Critical.TangentSlotWarmBound
import Critical.TangentSweepShell
import Critical.TangentSlotPulseLeg


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepWarmBound : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
namespace Room
open Shot Shot.Backheat



open RealAxis.HeatSymbol
local notation "H" => UnitTorusL2


def SweepLeg (a : Contact (ℕ → Ω) β) (u c₀ : ℝ) (z : ℕ → Ω) (x : UnitTorus) (A D γ : ℝ) :=
  let v := a.G z (Alarm.Thermal.warmPulse u c₀ x)
  ‖v‖ ≤ D/a.S ∧ ∃ u : UnitTorusDomain, Screen.Supported u (testing (A^2*Real.sqrt a.S) x) ∧
    ‖v - (u:H)‖ ≤ D/a.S * Real.exp (-(γ*A^2))

theorem sweep_warm (q : Plan β) :
    ∃ D γ : ℝ, 0 < D ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t → ∀ {u c₀ : ℝ}, 0 < c₀ → radiusTime u ≤ radiusTime t →
        radiusTime t ^ 2 ≤ 2*radiusTime u*c₀ → ∀ (z : ℕ → Ω) (x : UnitTorus),
        SweepLeg (h.contact hj ht) u c₀ z x A D γ := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,δ,hC,hδ,hf⟩ := Alarm.sweep_shell q.beta hc
  refine ⟨C,δ,hC,hδ,?_⟩
  intro Ω _ P W φ B A m s w h j hj t ht hs u c₀ hc₀ hu hc' z x
  let a := h.contact hj ht
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have hw : Real.exp u ≤ r := le_of_sq_le_sq hu hr.le
  have hc'' : r^4 ≤ 2*(Real.exp u)^2*c₀ := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul]
    exact hc'
  let p := a.medium h.cube z rfl hy
  have h₂ : Decay.Prepared p.U r heatCost := h.prior_prepared hj ht hr hy z
  have hz : ‖a.G z (Alarm.Thermal.warmPulse u c₀ x)‖ ≤ C*r⁻¹^2 ∧
      ∃ v : UnitTorusDomain, Screen.Supported v (testing (A^2*r) x) ∧
      ‖a.G z (Alarm.Thermal.warmPulse u c₀ x) - (v:H)‖ ≤ C*r⁻¹^2*Real.exp (-(δ*A^2)) := by
    have hz' := (hf hr hs.1 hs.2 (Real.exp_pos _) hw
      (show 0 < radiusTime u/16 by unfold radiusTime; positivity) rfl h.cube p h₂ hc₀ hc'' x).2
    exact ⟨hz'.1,hz'.2 (A^2) (sq_nonneg _)⟩
  have he : C*r⁻¹^2 = C/a.S := by rw [hy,div_eq_mul_inv,inv_pow]
  rw [he,← Real.sqrt_sq hr.le,← hy] at hz
  exact hz

end Room
end Gauge
end Critical.Shield.Method.Vary
