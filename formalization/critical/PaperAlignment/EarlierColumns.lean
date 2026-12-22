import PaperAlignment.EarlierInput

/-! Compact approximation of the physical normalized response columns at every shell radius. -/


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


theorem compact_pulse (q : Plan β) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {j : ℕ} (hj : j ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc j),
      Alarm.Thermal.Slender t → ∀ {S : ℝ}, 0 < S → S ≤ (h.contact hj ht).S →
      let a := h.contact hj ht
      ∀ (z : ℕ → Ω) (x : UnitTorus),
      CompactInput (a.G z (normalPulse a x)) x (Real.exp t) (C/S) δ := by
  obtain ⟨C,δ,hC,hδ,hf⟩ := Alarm.warm_shell q.beta (by unfold heatCost; positivity : 0 ≤ heatCost)
  refine ⟨C,δ,hC,hδ,?_⟩
  intro Ω _ P W φ B A m s w h j hj t ht hs S hS hS' a z x
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have hb₀ : a.S ≤ 1 := hy.trans_le (pow_le_one₀ hr.le hs.1)
  have hb' := Tangent.Reading.base_lower a hb₀
  let p := a.medium h.cube z rfl hy
  have h₂ : Decay.Prepared p.U r heatCost := h.prior_prepared hj ht hr hy z
  have hz := (hf hr hs.1 hs.2 (warm_pos a.positive) (by rw [hy]) h.cube p h₂ a.base_pos
    (hy.symm.trans_le hb') x).2
  have hc : C*r⁻¹^2 ≤ C/S := by
    rw [inv_pow,←div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hC.le hS (hS'.trans_eq hy)
  refine ⟨hz.1.trans hc,?_⟩
  intro l hl
  obtain ⟨v,hv,hv'⟩ := hz.2 l hl
  exact ⟨v,hv,hv'.trans (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le)⟩

theorem testing_shift {x y : UnitTorus} {R r : ℝ} (hr : 0 < r)
    (hR : 0 ≤ R) (hx : dist x y ≤ R/240)
    {u : UnitTorusDomain} (hu : Screen.Supported u (testing (R/r/10*r) y)) :
    Screen.Supported u (testing (R/5) x) := by
  rw [show R/r/10*r = R/10 by field_simp; ring] at hu
  filter_upwards [hu] with z hz
  intro hn
  apply hz
  intro hh
  apply hn
  have ht := dist_triangle z y x
  rw [dist_comm y x] at ht
  change dist z y ≤ R/10 at hh
  change dist z x ≤ R/5
  linarith only [ht,hx,hh,hR]

#print axioms compact_pulse
end Gauge.Room
end Critical.Shield.Method.Vary