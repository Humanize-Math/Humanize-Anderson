import Critical.OriginTouchTransport

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovBeamTouchMassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovBeamTouchMassTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}

open TwoLoop.Return
local notation "I" => PAM4D.Grid 4


variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

open Ward Modulation
local notation "ν" => (volume : Measure UnitTorus)
variable {U : Ω → H} {T : Ω → Op}

namespace Residual
open Born Shield.Alarm ProbabilityTheory

open Trajectory (centeredRead)
variable {F G Z : Ω → ℂ}

open Mass
variable {w M₀ E κ L : ℝ} {p₀ : Seed.Cover w}

open Shield.Method
variable {j : ℕ} {R V J : ℝ} {x x' : UnitTorus} {T₀ : Ω → Tape j}



variable {S₁ S₂ : Tape j → Op}


open Shield.Method.Vary.Gauge.Shot

namespace Touch
open scoped ENNReal
variable (ψ : UnitTorusMollifier) {l s K : ℝ} {Λ : Ω → ℝ} 

def massPair (γ : ℝ) (f g : H) (z : Ω) : ℂ :=
  (y.S:ℂ)⁻¹ * (⟪state y z f,state y z g⟫_ℂ -
    (⟪f,g⟫_ℂ + ⟪wave φ W i y γ f z,g⟫_ℂ + ⟪f,wave φ W i y γ g z⟫_ℂ))

theorem mass_sum (γ : ℝ) (b : Seed.Cover w) z :
    massPair φ W i y γ unitVector unitVector z =
      ∑ i₁, ∑ j, massPair φ W i y γ
        (slice b i₁ unitVector) (slice b j unitVector) z := by
  simp only [massPair,state,wave,← Finset.mul_sum,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← inner_sum,← sum_inner,← map_sum,slice_sum]

theorem mass_eq (γ : ℝ) (f g : H) (z : Ω) :
    (y.S:ℂ) * massPair φ W i y γ f g z =
      ⟪liftOp y z f,liftOp y z g⟫_ℂ +
      ⟪rest φ W i y γ f z,g⟫_ℂ + ⟪f,rest φ W i y γ g z⟫_ℂ := by
  have he (f : H) : state y z f = f+liftOp y z f := by rw [state,lift_eq,sub_eq_add_neg]
  rw [massPair,mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr y.positive.ne')]
  simp only [rest,he,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  abel

def massRate (δ V J : ℝ) := 1+256*(liftPrice V J δ +2*(restCost δ V J+1))

theorem mass_one (hv : 0 ≤ V) : 1 ≤ massRate δ V J := by
  unfold massRate
  apply le_add_of_nonneg_right
  unfold liftPrice restCost gapPrice
  positivity

theorem point_fourth (P : ProbabilityMeasure Ω) (f : H) :
    Fourth P (fun _ => f) (‖f‖^2) := by
  exact ⟨sq_nonneg _,fun _ => sq_nonneg _,measurable_const,integrable_const _,by simp⟩

variable {φ W i y}

theorem mass_rms (h : Controlled φ W i y γ c E V J)
    (ht : y.S=w^2) (he : 0 < E) (hf : Probe w x f) (hg : Probe w x' g) :
    RMS P (massPair φ W i y γ f g) (w^2*(massRate δ V J*E)) := by
  have hm : Measurable (massPair φ W i y γ f g) := by
    have mv (f : H) : Measurable (fun z => state y z f) := by
      simp_rw [state_eq φ W i y γ]
      exact (lifted_meas φ W i y γ f).add (rest_meas φ W i y γ f)
    exact ((measurable_inner (mv f) (mv g)).sub
      (((measurable_inner (wave_meas φ W i y γ f) (measurable_const (a:=g))).const_add _).add
        (measurable_inner (measurable_const (a:=f)) (wave_meas φ W i y γ g)))).const_mul _
  have hv := h.cost
  have hL : 0 ≤ liftPrice V J δ := by unfold liftPrice gapPrice;positivity
  have h₀ : 0 ≤ restCost δ V J := by unfold restCost gapPrice;positivity
  have hh := energy_pair (h.lift f) (h.lift g)
    (by positivity : 0 ≤ liftPrice V J δ*E*‖f‖*‖g‖) (by exact le_of_eq (by ring))
  obtain ⟨U,hu,h₁⟩ := pair_majorant (h.rest f) (point_fourth P g) he
  obtain ⟨T,ht',h₂⟩ := pair_majorant (point_fourth P f) (h.rest g) (inv_pos.mpr he)
  have heq (u : H) : E⁻¹*(δ⁻¹^2*(gapPrice V J*E^2*‖u‖^2)) = restCost δ V J*E*‖u‖^2 :=
    by
      have hh := inv_mul_cancel₀ he.ne'
      calc
        _ = (E⁻¹*E)*(restCost δ V J*E*‖u‖^2) := by unfold restCost;ring
        _ = _ := by rw [hh,one_mul]
  rw [heq] at hu
  rw [inv_inv,heq] at ht'
  refine second_of ((hh.add hu).add ht') hm ?_ y.positive ?_
  · intro z
    rw [← Real.norm_of_nonneg y.positive.le,← Complex.norm_real,← norm_mul,mass_eq]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (norm_inner_le_norm _ _) (h₁ z))) (h₂ z))
  rw [ht]
  have h₃ := mul_le_mul hf.size hg.size (norm_nonneg _) (by positivity)
  have h₄ := add_le_add (pow_le_pow_left₀ (norm_nonneg _) hf.size 2)
    (pow_le_pow_left₀ (norm_nonneg _) hg.size 2)
  unfold massRate
  linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ liftPrice V J δ*E),
    mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (restCost δ V J+1)*E),
    show 0 ≤ w^4*E by positivity]
end Touch

end Residual
end Critical.Trajectory.FirstContact.Outer

