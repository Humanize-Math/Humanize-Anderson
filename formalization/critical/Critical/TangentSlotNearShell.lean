import Critical.TangentSlotNearGreen
import Critical.TangentSlotNearBudget

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearShellInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




def InBall (a : Contact (ℕ → Ω) β) (z : ℕ → Ω) (x : UnitTorus) (A D γ : ℝ) :=
  ‖a.G z (markedSource a x)‖ ≤ D/a.S ∧
  ∃ v : UnitTorusDomain, Screen.Supported v (testing (A^2*Real.exp (-a.s)) x) ∧
    ‖a.G z (markedSource a x) - (v:H)‖ ≤ D/a.S*Real.exp (-(γ*A^2))

theorem live_shell (q : Plan β) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t → ∀ z x, InBall (h.contact hl ht) z x A C γ := by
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
  have ht₀ := (hf hr hs.1 hs.2 ht' rfl h.cube p h₁ x).2
  change InBall a z x A C γ
  rw [InBall,Shot.markedSource_eq a (hQ := h.cube) rfl hy (ht:=ht') (by rw [hy]) x,
    hy,show -a.s = t from neg_neg _,div_eq_mul_inv C,←inv_pow]
  exact ⟨ht₀.1,ht₀.2 (A^2) (sq_nonneg _)⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
