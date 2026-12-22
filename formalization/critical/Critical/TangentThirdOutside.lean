import Critical.TangentThirdDebit

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance r3OutsideFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance r3OutsideTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → ℂ}


open Modulation ProbabilityTheory
namespace Residual
open Tangent.Cubic (avg)
local notation "τ₃" => Tangent.Cubic.triple
variable {Z F G J : Ω → ℂ} {L E t w : ℝ}

open Shield.Method Shield.Method.Paths
open Tangent.Cubic (triple_swap triple_tail)
variable {j : ℕ} {S : Ω → Tape j} {x y z u v k : UnitTorus} {R ρ κ : ℝ}

open Shield.Alarm.Mass Start
local notation "I" => PAM4D.Grid 4
local notation "e" => torusOperatorMode 1
variable {p : Seed.Cover w} {U V Q T : Ω → Op}

open Tangent.Cubic (Price weight)
variable {χ : I → I → Ω → ℂ} {K : Op}


open Shield.Method.Vary.Gauge.Shot (Paid)
variable {Q₀ : Set Ω}

theorem ClipFee.envelope (ha : 1 ≤ A)
    (hq : MeasurableSet Q₀) (hQ : (μ).real Q₀ᶜ ≤ Real.exp (-100*A))
    {R : Ω → ℝ} (hr : Paid P R (Real.exp (-100*A)))
    (hx : ∀ᵐ z ∂μ, ‖X z‖^2 ≤ (Real.exp (8*A)*B)^2+(Real.exp (8*A)*B)^2*R z) :
    ClipFee P Q₀ X (Real.exp (-20*A)*B) := by
  let c := (Real.exp (8*A)*B)^2
  have hc : 0 ≤ c := sq_nonneg _
  have h₀ : Paid P (Q₀ᶜ.indicator (fun _ => (1:ℝ))) (Real.exp (-100*A)) := by
    refine ⟨_,(integrable_const (1:ℝ)).indicator hq.compl,?_,?_⟩
    · simpa only [integral_indicator hq.compl,setIntegral_const,smul_eq_mul,mul_one] using hQ
    filter_upwards with z
    exact (abs_of_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) z)).le
  have h₁ : c*Real.exp (-100*A)+c*Real.exp (-100*A) ≤ (Real.exp (-20*A)*B)^2 := by
    have hh : 2 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
    rw [← two_mul,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hc)
      (Real.exp_pos _).le).trans ?_
    unfold c
    rw [mul_pow,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul,← mul_assoc,
      mul_right_comm _ (B^2),← Real.exp_add,← Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (by push_cast;linarith only [ha])) (sq_nonneg _)
  refine Paid.raise (Paid.combine (h₀.mul hc) (hr.mul hc) ?_) h₁
  filter_upwards [hx] with z hz
  by_cases he : z ∈ Q₀
  · rw [Set.indicator_of_mem he,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),abs_zero]
    positivity
  rw [Set.indicator_of_not_mem he,zero_sub,norm_neg,abs_of_nonneg (sq_nonneg _),
    Set.indicator_of_mem (show z ∈ Q₀ᶜ from he),mul_one]
  exact hz.trans (add_le_add (le_abs_self _) (le_abs_self _))

theorem ClipFee.fixed (ha : 1 ≤ A)
    (hq : MeasurableSet Q₀) (hQ : (μ).real Q₀ᶜ ≤ Real.exp (-100*A))
    (hx : ∀ z, ‖X z‖ ≤ Real.exp (8*A)*B) :
    ClipFee P Q₀ X (Real.exp (-20*A)*B) := by
  apply ClipFee.envelope ha hq hQ (R:=fun _ => 0)
  · exact ⟨fun _ => 0,integrable_const _,by rw [integral_zero];positivity,
      .of_forall fun _ => abs_zero.le⟩
  filter_upwards with z
  rw [mul_zero,add_zero]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx z) _

theorem clip_numerical (ha : 18 ≤ A) (hs : 0 < r)
    (hr : Real.exp (-3*A) ≤ r) :
    18*Real.exp (-18*A)*Real.exp (4*A)*Real.exp (4*A)/r ≤ Real.exp (-A) := by
  have hh : 18 ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  rw [div_le_iff₀ hs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le)
  refine le_trans (b:=Real.exp A*Real.exp (-18*A)*Real.exp (4*A)*Real.exp (4*A))
    (by gcongr) ?_
  simp only [← Real.exp_add,Real.exp_le_exp]
  linarith only [ha]

end Residual
end Critical.Trajectory.FirstContact.Outer
