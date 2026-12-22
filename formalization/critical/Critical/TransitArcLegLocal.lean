import Critical.TransitArcLegBound

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegLocalSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2

open Shield.Alarm Shield.Alarm.Mass Shield.Alarm.OffBall Seed ProbabilityTheory
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {F G : (ℕ → Ω) → E₀} {t w A B K D κ R : ℝ} {b : Seed.Cover w}
local notation "ν₀" => Seed.product P

open Tangent.Even Trajectory.FirstContact.Outer.Modulation
local notation "μ₀" => (Seed.product P : Measure (ℕ → Ω))
variable {f : Fin b.n → (ℕ → Ω) → E₀}

variable {i j : Fin b.n}

def rowPrice (b : Seed.Cover w) (i j : Fin b.n) (κ A : ℝ) :=
  A*Real.exp (-(2*κ)*(dist (b.center i) (b.center j)/w))

structure LocalVector (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (b : Seed.Cover w) (i j : Fin b.n) (F : (ℕ → Ω) → E₀) (A D κ : ℝ) : Prop where
  measured : Measurable F
  size : Bound μ₀ 4 F (rowPrice b i j κ A)
  near : ∀ R : ℝ, D*w ≤ R → dist (b.center i) (b.center j) ≤ R/8 →
    ∃ U : (ℕ → Ω) → E₀,
      Measurable[(rawInfo W (Metric.closedBall (b.center i) (R/4))).space] U ∧
      Bound μ₀ 4 U (rowPrice b i j κ A) ∧
      Bound μ₀ 4 (F-U) (A*(Real.exp (-κ*(R/w))+w^8))

theorem LocalVector.close (h : LocalVector W b i j F A D κ)
    (hw : 0 < w) (hk : 0 < κ) (ha : 0 ≤ A) (hr : 0 ≤ R) (he : D*w ≤ R) :
    ∃ U : (ℕ → Ω) → E₀,
      Measurable[(rawInfo W (Metric.closedBall (b.center i) (R/4))).space] U ∧
      Bound μ₀ 4 U (2*A*Real.exp (-κ*(dist (b.center i) (b.center j)/w))) ∧
      Bound μ₀ 4 (F-U)
        (2*A*clusterTail w (κ/8) R*Real.exp (-κ*(dist (b.center i) (b.center j)/w))) := by
  let d := dist (b.center i) (b.center j)
  have he' : Real.exp (-(2*κ)*(d/w)) = Real.exp (-κ*(d/w))*Real.exp (-κ*(d/w)) := by
    rw [← Real.exp_add];congr 1;ring
  have ha' : A ≤ 2*A := by linarith
  by_cases hu : d ≤ R/8
  · obtain ⟨U,hm,hU,hF⟩ := h.near R he hu
    refine ⟨U,hm,hU.mono (mul_le_mul ha' ?_ (Real.exp_pos _).le (by positivity)),?_⟩
    · apply Real.exp_le_exp.mpr
      have hd : 0 ≤ d := dist_nonneg
      change -(2*κ)*(d/w) ≤ -κ*(d/w)
      linarith only [mul_nonneg hk.le (div_nonneg hd hw.le)]
    have h₀ : Bound μ₀ 4 (F-U) (2*rowPrice b i j κ A) := by
      rw [two_mul]
      exact h.size.sub hU (by decide)
    have h₁ := min_le_left (2*rowPrice b i j κ A) (A*(Real.exp (-κ*(R/w))+w^8))
    have h₂ := min_le_right (2*rowPrice b i j κ A) (A*(Real.exp (-κ*(R/w))+w^8))
    refine Bound.mono (B:=min _ _) ⟨le_min h₀.pos hF.pos,hF.measured,?_⟩
      (leg_interpolate hw hk ha hr (le_min h₀.pos hF.pos) h₁ h₂)
    rw [min_def]
    split
    · exact h₀.upper
    exact hF.upper
  refine ⟨fun _ => 0,measurable_const,Bound.zero.mono (by positivity),?_⟩
  rw [show (fun _ : ℕ → Ω => (0:E₀)) = 0 from rfl,sub_zero]
  refine h.size.mono ?_
  unfold rowPrice
  change A * Real.exp (-(2*κ)*(d/w)) ≤ _
  rw [he',← mul_assoc]
  refine mul_le_mul_of_nonneg_right (mul_le_mul ha' ?_ (Real.exp_pos _).le
    (by positivity)) (Real.exp_pos _).le
  refine le_trans (Real.exp_le_exp.mpr ?_) (le_add_of_nonneg_right (by positivity : 0 ≤ w^4))
  change -κ*(d/w) ≤ -(κ/8)*(R/w)
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hw.le
  linarith only [mul_le_mul_of_nonneg_left (not_le.mp hu).le hk.le]

end Critical.LinearFlow.Meter
