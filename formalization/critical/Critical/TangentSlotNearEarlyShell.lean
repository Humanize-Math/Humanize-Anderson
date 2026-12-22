import Critical.TangentSlotNearGreen
import Critical.TangentSlotNearEarly

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearEarlyShellInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 2400000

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

/-- A common set of constants for the resolved input and the free graph norm,
at all intermediate radii and arbitrary tail distance. -/
theorem early_shell (q : Plan β) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t → ∀ z x,
      let a := h.contact hl ht
      ∀ {r L E : ℝ}, 0 < r → 1 ≤ L → C ≤ L → ‖a.b.V z‖ ≤ L/a.S →
      C*Real.exp (-(γ*(r/Real.exp t))) ≤ E →
      EarlyLeg a z (markedSource a x) x r (12*L^2) E := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,γ,hC,hγ,hf⟩ := Alarm.marked_shell q.beta hc
  refine ⟨C,γ,hC,hγ,?_⟩
  intro Ω _ P W φ B A m s w h l hl t ht hs z x
  let a := h.contact hl ht
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have ht' : 0 < r^2/32 := by positivity
  let p := a.medium h.cube z rfl hy
  have h₁ : Decay.Prepared p.U r heatCost := h.prior_prepared hl ht hr hy z
  have ht₀ := hf hr hs.1 hs.2 ht' rfl h.cube p h₁ x
  dsimp only at ht₀
  intro b R L E hR hL hC' hV hE
  have ha := a.positive
  have hF : ‖markedSource a x‖ ≤ L/a.S^2 := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hC' (sq_nonneg _))
    rw [Shot.markedSource_eq a (hQ := h.cube) rfl hy (ht:=ht') (by rw [hy]) x,
      hy,←pow_mul,div_eq_mul_inv C,←inv_pow]
    exact ht₀.1
  have hG : ‖a.G z (markedSource a x)‖ ≤ L/a.S := by
    refine le_trans ?_ (div_le_div_of_nonneg_right hC' ha.le)
    rw [Shot.markedSource_eq a (hQ := h.cube) rfl hy (ht:=ht') (by rw [hy]) x,
      hy,div_eq_mul_inv C,←inv_pow]
    exact ht₀.2.1
  refine ⟨hG.trans (div_le_div_of_nonneg_right (by nlinarith only [hL]) ha.le),
    early_graph a hL hV hF hG,?_⟩
  obtain ⟨v,hv,he⟩ := ht₀.2.2 (R/r) (by positivity)
  rw [div_mul_cancel₀ _ hr.ne'] at hv
  refine ⟨v,hv,?_⟩
  change ‖a.G z (markedSource a x) - (v:H)‖ ≤ E/a.S
  rw [Shot.markedSource_eq a (hQ := h.cube) rfl hy (ht:=ht') (by rw [hy]) x]
  refine he.trans (le_trans ?_ (div_le_div_of_nonneg_right hE ha.le))
  rw [hy,div_eq_mul_inv (C*_),←inv_pow]
  unfold r
  exact le_of_eq (by ring)

end Room
end Gauge
end Critical.Shield.Method.Vary
