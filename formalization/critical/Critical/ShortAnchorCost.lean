import Critical.ShortAnchorTensor

/-! Exact conversion from the cost used in the physical hierarchy to
the unweighted endpoint integrals for the short test. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 240000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w) (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "e₀" => y.heated hw h₁ z
local notation "μ₀" => (normalProduct P : Measure (Ω × ℝ))
local notation "ν₀" => (volume : Measure UnitTorus)
local notation "r₀" => y.rawDensity hw h₁ z (μ₀)
local notation "f₀" => preProfile hw h₁ z


namespace Ordered
open Alarm.Mass

variable {X : Type} [MeasurableSpace X] {x : ℝ} {V : Ω × ℝ → UnitTorusOperator}

def main (x : ℝ) (z : Record.Box) (p : Nodes 3) : ℂ :=
  ((Real.exp x ^ 2 * leadingDensity (Real.exp_pos x) z (perm₃ p):ℝ):ℂ)

def remainder (μ : Measure X) (V : X → UnitTorusOperator) (x : ℝ) (z : Record.Box) (c : ℝ)
    (p : Nodes 3) : ℂ :=
  Force.tensor μ V x p - (c:ℂ)^2 * main x z p

theorem third_id (hr : y.RealField) (he : w = Real.exp x)
    (hV : ∀ u, (d₀).V u = ((w^2:ℝ):ℂ) • V u) (c : ℝ) (p : Nodes 3) :
    (residual₃ hw z (r₀) c (perm₃ p) : ℂ) =
      ((w^6:ℝ):ℂ) * remainder (μ₀) V x z c p := by
  have hc := (centered y hw h₁ z).three (atEnd p 0) (atEnd p 1) (atEnd p 2)
  have heq : ![sample (r₀) (atEnd p 0),sample (r₀) (atEnd p 1),sample (r₀) (atEnd p 2)] =
      (fun i => sample (r₀) (atEnd p i)) := by
    funext i
    fin_cases i <;> rfl
  rw [heq,identify y hw h₁ z hr he hV (by decide : 2 ≤ 3) p] at hc
  change ((w^6:ℝ):ℂ) * Force.tensor (μ₀) V x p = ((r₀).moment₃ (perm₃ p):ℂ) at hc
  rw [residual₃,Complex.ofReal_sub,← hc,remainder,main]
  subst w
  push_cast
  ring

theorem fourth_id (hr : y.RealField) (he : w = Real.exp x)
    (hV : ∀ u, (d₀).V u = ((w^2:ℝ):ℂ) • V u) (p : Nodes 4) :
    ((r₀).connected (perm₄ p) : ℂ) = ((w^8:ℝ):ℂ) * Force.tensor (μ₀) V x p := by
  have hc := (centered y hw h₁ z).four (atEnd p 0) (atEnd p 1) (atEnd p 2) (atEnd p 3)
  have heq : ![sample (r₀) (atEnd p 0),sample (r₀) (atEnd p 1),
      sample (r₀) (atEnd p 2),sample (r₀) (atEnd p 3)] =
      (fun i => sample (r₀) (atEnd p i)) := by
    funext i
    fin_cases i <;> rfl
  rw [heq,identify y hw h₁ z hr he hV (by decide : 2 ≤ 4) p] at hc
  exact hc.symm

private theorem cost {n d : ℕ} (hd : d+4 = 2*n+2*n) (he : w = Real.exp x)
    {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {e : Nodes n ≃ᵐ Y}
    (hp : MeasurePreserving e volume ν) (F : Y → ℝ) (G : Nodes n → ℂ)
    (hid : ∀ p, (F (e p) : ℂ) = ((w^(2*n):ℝ):ℂ) * G p) :
    (∫ p, |F p| ∂ν) = w^d * Force.cost 0 x G := by
  have hw : 0 < w := he.symm ▸ Real.exp_pos x
  have h (p) : |F (e p)| = w^(2*n) * Force.weighed 0 w G p := by
    rw [← Real.norm_eq_abs,← Complex.norm_real,hid,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ w^(2*n))]
    simp [Force.weighed]
  rw [← hp.integral_comp' (fun y => |F y|)]
  simp_rw [h]
  rw [integral_const_mul,Force.cost,← he,← mul_div_assoc,eq_div_iff (by positivity : w^(2*n) ≠ 0)]
  rw [show w^d*((∫ z, Force.weighed 0 w G z)*w^4) =
    (w^d*w^4)*(∫ z, Force.weighed 0 w G z) by ring,← pow_add,hd,pow_add]
  ring

theorem third_cost (hr : y.RealField) (he : w = Real.exp x)
    (hV : ∀ u, (d₀).V u = ((w^2:ℝ):ℂ) • V u) (c : ℝ) :
    (∫ p, |residual₃ hw z (r₀) c p| ∂tripleLaw) =
      w^8 * Force.cost 0 x (remainder (μ₀) V x z c) :=
  cost (by decide : 8+4 = 2*3+2*3) he triple _ _ (third_id y hw h₁ z hr he hV c)

theorem fourth_cost (hr : y.RealField) (he : w = Real.exp x)
    (hV : ∀ u, (d₀).V u = ((w^2:ℝ):ℂ) • V u) :
    (∫ p, |(r₀).connected p| ∂fourthLaw) = w^12 *
      Force.cost 0 x (Force.tensor (I := Fin 4) (μ₀) V x) :=
  cost (by decide : 12+4 = 2*4+2*4) he fourth _ _ (fourth_id y hw h₁ z hr he hV)

end Ordered
end Critical.ShortTest.ShortAt
