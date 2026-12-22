import PaperAlignment.PowerLensFar
import PaperAlignment.EarlierDirectRaw

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance lensCompactInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1800000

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


theorem lens_compact_pulse (q : Plan β) {τ : ℝ} (hτ : 0 < τ) (huτ : τ ≤ 1/100) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t → ∀ {S : ℝ}, 0 < S → S ≤ (h.contact hj ht).S →
      let a := h.contact hj ht
      ∀ (z : ℕ → Ω) (x : UnitTorus),
      ‖shortNormal a hτ x‖ ≤ C/S^2 ∧
      CompactInput (a.G z (shortNormal a hτ x)) x (Real.exp t) (C/S) δ := by
  obtain ⟨C,δ,hC,hδ,hf⟩ := Alarm.short_warm_shell q.beta (by unfold heatCost; positivity : 0 ≤ heatCost) hτ huτ
  refine ⟨C,δ,hC,hδ,?_⟩
  intro Ω _ P W φ B A m s w h j hj t ht hs S hS hS' a z x
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have hb₀ : a.S ≤ 1 := hy.trans_le (pow_le_one₀ hr.le hs.1)
  have hb' := Tangent.Reading.base_lower a hb₀
  let p := a.medium h.cube z rfl hy
  have h₂ : Decay.Prepared p.U r heatCost := h.prior_prepared hj ht hr hy z
  have hz := (hf hr hs.1 hs.2 (mul_pos hτ a.positive) (by rw [hy]) h.cube p h₂ a.base_pos
    (hy.symm.trans_le hb') x)
  have hx : C*r⁻¹^4 ≤ C/S^2 := by
    rw [inv_pow,←div_eq_mul_inv,show r^4=(r^2)^2 by ring]
    exact div_le_div_of_nonneg_left hC.le (by positivity)
      (pow_le_pow_left₀ hS.le (hS'.trans_eq hy) _)
  have hc : C*r⁻¹^2 ≤ C/S := by
    rw [inv_pow,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hC.le hS (hS'.trans_eq hy)
  refine ⟨hz.1.trans hx,hz.2.1.trans hc,?_⟩
  intro l hl
  obtain ⟨v,hv,hv'⟩ := hz.2.2 l hl
  exact ⟨v,hv,hv'.trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)⟩


end Gauge.Room
end Critical.Shield.Method.Vary
end

