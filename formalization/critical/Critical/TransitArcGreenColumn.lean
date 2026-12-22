import Critical.TransitArcGreenRms
noncomputable section
namespace Critical.Shield.Spatial
open PAM4D FixedMass MeasureTheory Modes Readout Filter Seed Alarm
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance ArcGreenColumnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ArcGreenColumnProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 720000

local notation "ν" => (volume : Measure UnitTorus)
variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z}
  {u : UnitTorusL2} {s τ β M A d H ε C : ℝ}

open Trajectory.FirstContact RealAxis RealAxis.HeatSymbol Alarm.Mass Decay
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W₀ : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {B L n w N t : ℝ} {q : Plan β} {m : Method q.setup}
  {a : Course (Space Ω) m} {i j : ℕ}


open Reset Method.MeanPath
variable {κ η K ρ T : ℝ} {x : UnitTorus} {z : Space Ω} {l : ℕ}
variable {r b v ξ : ℝ} {G : KineticMatrix}
  {o : Optic (Space Ω) β}
  {hG : matrixCube G (1/8)}



open Classical in
theorem Channel.local_column (h : Channel a W₀ j (Real.exp t) M hG)
    (p : Threshold o q ξ) (hm : Real.exp (-3*M) ≤ a.τ)
    (ht : Modest o q ξ H (ticks a)) (hi : 0 ≤ ξ) (hA : 0 ≤ A)
    (he : ∀ (k : ℕ) (x : UnitTorus),
      (((Finset.range k).filter (exception a W₀ j t (o.κ/6) o.γ p.d p.K z x)).card:ℝ) ≤ H)
    {F : ℝ} (hF : 1 ≤ F) (hb : β ≤ 1) (ha : a.τ ≤ (Real.exp t/F^8)^2)
    (top : Top (a.pre j) z (((Real.exp t^4:ℝ):ℂ) • u) (Real.exp t) ξ A)
    {y : UnitTorus} {R : ℝ} {Q : UnitTorusOperator} {ρ : Critical.Collar.Radius}
    (hp : Critical.Collar.Plateau Q ρ (Metric.ball y R)) (hr : R ≤ Real.exp t/F^8) :
    ‖Q u‖ ≤ 64*pulsePrice o q ξ A H 0*(F⁻¹)^12/(Real.exp t)^2 := by
  have hf := zero_lt_one.trans_le hF
  have hh : (Real.exp t/F^8)^2 ≤ Real.exp t ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      (div_le_self (Real.exp_pos _).le (one_le_pow₀ hF)) 2
  have hu : Real.exp t^2 ≤ (Real.exp t/F^8)^2*F^20 := by
    refine le_trans (b := (Real.exp t/F^8)^2*F^16) ?_
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF (by decide)) (sq_nonneg _))
    exact le_of_eq (by field_simp; ring)
  obtain ⟨d,h₁,h₂,hh⟩ := h.window_balls p hm ht hi hA he top ha hh hF hu
  rw [Real.sqrt_sq (by positivity : 0 ≤ Real.exp t/F^8)] at h₁ h₂
  exact hh.local_column hp hF (hr.trans h₁) ((by positivity : 0 ≤ Real.exp t/F^8).trans h₁)
    h₂ (Real.exp_pos _) (pulsePrice_nonneg o q ξ _ _ hA) (pulsePrice_window o q ξ H hb hA hF)

end Critical.Shield.Spatial
