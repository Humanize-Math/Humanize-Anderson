import Critical.TangentSlotPulseFree

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotWarmBound : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


def WarmLeg (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (x : UnitTorus) (A D γ : ℝ) :=
  let v := a.G z (normalPulse a x)
  ‖v‖ ≤ D/a.S ∧ ∃ u : UnitTorusDomain, Screen.Supported u (testing (A^2*Real.sqrt a.S) x) ∧
    ‖v - (u:H)‖ ≤ D/a.S * Real.exp (-(γ*A^2))

theorem warm_legs (q : Plan β) :
    ∃ D γ : ℝ, 0 < D ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t → ∀ (z : ℕ → Ω) (x : UnitTorus),
        WarmLeg (h.contact hj ht) z x A D γ := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,δ,hC,hδ,hf⟩ := Alarm.warm_shell q.beta hc
  refine ⟨C,δ,hC,hδ,?_⟩
  intro Ω _ P W φ B A m s w h j hj t ht hs z x
  let a := h.contact hj ht
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have hb₀ : a.S ≤ 1 := hy.trans_le (pow_le_one₀ hr.le hs.1)
  have hb' := Tangent.Reading.base_lower a hb₀
  let p := a.medium h.cube z rfl hy
  have h₂ : Decay.Prepared p.U r heatCost := h.prior_prepared hj ht hr hy z
  have hz : ‖a.G z (normalPulse a x)‖ ≤ C*r⁻¹^2 ∧
      ∃ v : UnitTorusDomain, Screen.Supported v (testing (A^2*r) x) ∧
      ‖a.G z (normalPulse a x) - (v:H)‖ ≤ C*r⁻¹^2*Real.exp (-(δ*A^2)) := by
    have hz' := (hf hr hs.1 hs.2 (warm_pos a.positive) (by rw [hy]) h.cube p h₂ a.base_pos
      (hy.symm.trans_le hb') x).2
    exact ⟨hz'.1,hz'.2 (A^2) (sq_nonneg _)⟩
  have he : C*r⁻¹^2 = C/a.S := by rw [hy,div_eq_mul_inv,inv_pow]
  rw [he,← Real.sqrt_sq hr.le,← hy] at hz
  exact hz

end Room
end Gauge
end Critical.Shield.Method.Vary
