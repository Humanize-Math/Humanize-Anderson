import Critical.TransitArcLegNoise
import Critical.AnnulusEvenSums

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 240000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegBoundSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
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

theorem fourth_of_bound (hf : Measurable F) (h : Bound μ₀ 4 F A) : FourthLeg ν₀ F A := by
  refine ⟨h.pos,hf,sq_nonneg _,fun _ => sq_nonneg _,hf.norm.pow_const 2,?_,?_⟩
  · simpa only [← pow_mul] using h.mem.integrable_norm_pow (by decide)
  · simpa only [← pow_mul] using h.moment (by decide)

theorem sum_of_bounds (hw : 0 < w) (hu : w ≤ 1) (hk : 0 < κ)
    (ha : 0 ≤ A) (i : Fin b.n)
    (hf : ∀ j, Measurable (f j))
    (h : ∀ j, Bound μ₀ 4 (f j) (A*Real.exp (-κ*(dist (b.center i) (b.center j)/w)))) :
    FourthLeg ν₀ (fun z => ∑ j, f j z) (packing κ*A) := by
  refine fourth_of_bound (Finset.measurable_sum _ fun j _ => hf j) ?_
  refine (Bound.sum (C:=fun j => A*Real.exp (-κ*(dist (b.center i) (b.center j)/w)))
    (T:=f) (by decide : (4:ℕ) ≠ 0) Finset.univ (fun j _ => h j)).mono ?_
  rw [← Finset.mul_sum,mul_comm (packing κ)]
  exact mul_le_mul_of_nonneg_left (decay_sum b hw hu hk _) ha

theorem leg_interpolate {u r : ℝ} (hw : 0 < w) (hk : 0 < κ)
    (ha : 0 ≤ A) (hr : 0 ≤ r) (_hh : 0 ≤ B)
    (h₁ : B ≤ 2*(A*Real.exp (-(2*κ)*(u/w)))) (h₂ : B ≤ A*(Real.exp (-κ*(r/w))+w^8)) :
    B ≤ 2*A*clusterTail w (κ/8) r*Real.exp (-κ*(u/w)) := by
  let c := Real.exp (-κ*(u/w))
  have hc : 0 ≤ c := (Real.exp_pos _).le
  let v := Real.exp (-(κ/8)*(r/w))
  have hv : 0 ≤ v := (Real.exp_pos _).le
  have he : Real.exp (-(2*κ)*(u/w)) = c^2 := by
    unfold c
    rw [sq,← Real.exp_add]
    congr 1
    ring
  rw [he] at h₁
  have he' : Real.exp (-κ*(r/w)) ≤ v^2 := by
    unfold v
    rw [sq,← Real.exp_add,Real.exp_le_exp]
    linarith only [mul_nonneg hk.le (div_nonneg hr hw.le)]
  unfold clusterTail
  change B ≤ 2*A*(v+w^4)*c
  by_cases hu' : c ≤ v+w^4
  · exact h₁.trans (by linarith only [mul_le_mul_of_nonneg_left hu' (mul_nonneg ha hc)])
  have h₃ : B ≤ A*(v^2+w^8) := h₂.trans
    (mul_le_mul_of_nonneg_left (add_le_add he' le_rfl) ha)
  have he'' : v^2+w^8 ≤ (v+w^4)^2 := by nlinarith only [mul_nonneg hv (by positivity : 0 ≤ w^4)]
  refine h₃.trans ((mul_le_mul_of_nonneg_left he'' ha).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_left (not_le.mp hu').le
    (mul_nonneg ha (by positivity : 0 ≤ v+w^4)),mul_nonneg ha (sq_nonneg (v+w^4))]

end Critical.LinearFlow.Meter
