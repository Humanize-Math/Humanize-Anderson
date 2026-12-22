import Critical.TangentSlotPulseColumns
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance freeWarmColumnInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


/-- Exponential comparison for the actual heat-weighted columns at scale t.
The prefactor tracks the local L² size of the column and is independent of
the microscopic potentials. -/
theorem bare_twin_columns (q : Plan β) :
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
      ∀ {τ : ℝ} (hτ : 0 < τ), τ = a.S/16 →
        ‖a.G z (physicalHeatVector hτ y) - a.G z' (physicalHeatVector hτ y)‖ ≤
          C*Real.exp (-(γ*(R/Real.exp t))) := by
  have hc : 0 ≤ heatCost := by unfold heatCost; positivity
  obtain ⟨C,γ,hC,hγ,hf⟩ := Alarm.pulse_twin_shell q.beta hc
  refine ⟨C,γ/5,hC,by positivity,?_⟩
  intro Ω _ P W φ B A m s w h l hl t ht hs x y R hR hx z z' he a τ hτ hτ'
  let r := Real.exp t
  have hr : 0 < r := Real.exp_pos _
  have hy : a.S = r^2 := by change time (-t) = r^2;rw [time,neg_neg]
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
  rw [show γ/5*(R/Real.exp t) = γ*ρ by unfold ρ r;ring]
  have hb := hf hr hs.1 hs.2 hτ (by rw [hτ',hy]) h.cube p p' h₁ h₂
    (show 0 < r^2 by positivity) (by linarith only [sq_nonneg r]) hρ hxy hh
  let f := physicalHeatVector hτ y
  change ‖a.G z ((((r^2)⁻¹:ℝ):ℂ) • f) - a.G z' ((((r^2)⁻¹:ℝ):ℂ) • f)‖ ≤ _ at hb
  rw [map_smul,map_smul,← smul_sub,norm_smul,
    Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_pow,mul_comm C,mul_assoc] at hb
  exact le_of_mul_le_mul_left hb (by positivity : 0 < (r^2)⁻¹)

end Room
end Gauge
end Critical.Shield.Method.Vary
