import Critical.TangentThermalDiscovery
import Critical.AnnulusFreeRareField
import Critical.AnnulusFreeRareWindow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance rareBackSlotInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Board
theorem window_columns (q : Plan β) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {x y : UnitTorus} {R : ℝ}, 0 ≤ R → dist x y ≤ R/240 →
      ∀ {z z' : ℕ → Ω},
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
        s.potentialAt l w z (u:H) = s.potentialAt l w z' (u:H)) →
      let a := h.contact hl ht
      ‖a.G z (windowSource a y) - a.G z' (windowSource a y)‖ ≤
        C*(Real.exp t)⁻¹^2*Real.exp (-(γ*(R/Real.exp t))) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,γ,hC,hγ,hf⟩ := Alarm.twin_window_shell q.beta hc
  refine ⟨C,γ/5,hC,by positivity,?_⟩
  intro Ω _ P W φ B A m s w h l hl t ht hs x y R hR hx z z' he a
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have ht' : 0 < r^2/16 := by positivity
  let p := a.medium h.cube z rfl hy
  let p' := a.medium h.cube z' rfl hy
  have h₁ : Decay.Prepared p.U r heatCost := h.prior_prepared hl ht hr hy z
  have h₂ : Decay.Prepared p'.U r heatCost := h.prior_prepared hl ht hr hy z'
  let ρ := R/5/r
  have hρ : 0 ≤ ρ := by unfold ρ; positivity
  have hxy : dist x y ≤ ρ/48*r := by
    refine hx.trans_eq ?_
    unfold ρ
    field_simp
    ring
  have hh (u : UnitTorusDomain) (hu : Screen.Supported u (testing (ρ*r) x)) :
      p.U (u:H) = p'.U (u:H) := by
    rw [show ρ*r = R/5 by unfold ρ;field_simp;ring] at hu
    have hu' := he u hu
    rw [h.potential,h.potential] at hu'
    exact hu'
  rw [window_source_eq a (hQ := h.cube) rfl hy (ht:=ht') (by rw [hy]) y,
    show γ/5*(R/Real.exp t) = γ*ρ by unfold ρ r;ring]
  exact hf hr hs.1 hs.2 ht' rfl h.cube p p' h₁ h₂ hρ hxy hh

theorem window_compare (q : Plan β) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {B A : ℝ} {m : Method q.setup}
      {s : Gauge W φ m B A} {w : Input} (h : s.Room w)
      {l : ℕ} (hl : l ≤ s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l),
      Alarm.Thermal.Slender t →
      ∀ {x : UnitTorus} {R : ℝ}, 0 ≤ R →
      ∀ {z z' : ℕ → Ω},
      (∀ u : UnitTorusDomain, Screen.Supported u (testing (R/5) x) →
        s.potentialAt l w z (u:H) = s.potentialAt l w z' (u:H)) →
      ∀ p : UnitTorus × UnitTorus, dist p.1 x ≤ R/240 →
      let a := h.contact hl ht
      ‖physicalHeatSmoothedKernel (warm_pos a.positive) (a.field z) p -
        physicalHeatSmoothedKernel (warm_pos a.positive) (a.field z') p‖ ≤
        C/(Real.exp t)^6*Real.exp (-(γ*(R/Real.exp t))) := by
  obtain ⟨C,γ,hC,hγ,hf⟩ := window_columns q
  obtain ⟨D,δ,hD,hδ,hp⟩ := Thermal.blade_price
  refine ⟨C*D,γ,by positivity,hγ,?_⟩
  intro Ω _ P W φ B A m s w h l hl t ht hs x R hR z z' he p hx a
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
  have ht' : 0 < r^2/16 := by positivity
  have h₁ : ‖windowSource a p.2‖ ≤ D/(r^2)^2 := by
    have hh : radiusTime t = r^2 := rfl
    have h₂ := (hp hs h.cube ht' (by rw [hh];linarith) (by rw [hh];linarith) p.2).size
    rw [window_source_eq a (hQ := h.cube) rfl hy (ht:=ht') (by rw [hy]) p.2,
      Alarm.principal,Alarm.diagonal,matrixKinetic_eq_heat]
    exact h₂
  have h₂ := hf h hl ht hs hR ((dist_comm x p.1).trans_le hx) he
  rw [window_value,window_value]
  simp only [ContinuousLinearMap.sub_apply,inner_sub_right,sub_sub_sub_cancel_right,
    ←a.a.sym_screen a.s a.b a.G a.inverse,←inner_sub_left]
  refine (norm_inner_le_norm _ _).trans ((mul_le_mul h₂ h₁ (norm_nonneg _) (by positivity)).trans_eq ?_)
  unfold r
  field_simp
  ring

end Room
end Gauge
end Critical.Shield.Method.Vary
