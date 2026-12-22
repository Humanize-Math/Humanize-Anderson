import Critical.TangentThirdGauss

noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Start
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovStartCubicLimitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance ovStartCubicLimitTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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
  (i : Cutoff)
  {v a b d t p c γ : ℝ}

open Ward Shield.RollingNoise.Six
open scoped NNReal ENNReal
local notation "ν" => (volume : Measure UnitTorus)


open Tangent.Cubic (avg)
local notation "e" => torusOperatorMode 1
variable {W} {Z U V : Ω → ℂ}

variable {s : ℝ} {a₁ a₂ : I → ℝ} {F G : Ω → Op} {j k : I}
local notation "τ₃" => Tangent.Cubic.triple

private theorem fourth_integral (hx : LinearTest W X) :
    Integrable (fun z => ‖X z‖^4) μ := by
  simpa only [← pow_mul] using hx.four.2.1

theorem fourth_dominate {M N : Ω → ℝ} (hM : Integrable (fun z => M z^4) μ)
    (hN : Integrable (fun z => N z^4) μ) (hs : 0 ≤ s)
    (hx : LinearTest W X) (hy : LinearTest W Y) :
    ∃ B : Ω → ℝ, Integrable B μ ∧ ∀ z, s*(M z*N z) ≤ B z ∧
      ‖X z *Y z‖ * (s*(M z*N z)) ≤ B z := by
  refine ⟨fun z => s*(1+M z^4+N z^4+‖X z‖^4+‖Y z‖^4),
    (((((integrable_const (1:ℝ)).add hM).add hN).add (fourth_integral hx)).add
       (fourth_integral hy)).const_mul s,fun z => ?_⟩
  have hu : ∀ a b : ℝ, 2*a*b ≤ a^2+b^2 := by
    intro a b
    nlinarith only [sq_nonneg (a-b)]
  refine ⟨mul_le_mul_of_nonneg_left ?_ hs,?_⟩
  · nlinarith only [hu (M z) (N z),hu (M z^2) 1,hu (N z^2) 1,
      sq_nonneg (M z^2),sq_nonneg (N z^2),sq_nonneg (‖X z‖^2),sq_nonneg (‖Y z‖^2)]
  rw [norm_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hs
  nlinarith only [hu (‖X z‖*‖Y z‖) (M z*N z),hu (‖X z‖^2) (‖Y z‖^2),
    hu (M z^2) (N z^2),sq_nonneg (M z^2),sq_nonneg (N z^2),
    sq_nonneg (‖X z‖^2),sq_nonneg (‖Y z‖^2)]

theorem contraction_limit (hx : LinearTest W X) (hy : LinearTest W Y)
    (m : I → ℂ) (A B : I → Ω → ℂ)
    (hA : ∀ l, LinearTest W (A l)) (hB : ∀ l, LinearTest W (B l))
    (ht : ∀ z, HasSum (fun l => m l * (A l z * B l z)) (Z z))
    {M N : Ω → ℝ} (hM : Integrable (fun z => M z^4) μ)
    (hN : Integrable (fun z => N z^4) μ) (hs : 0 ≤ s)
    (hb : ∀ (u : Finset I) z, ‖∑ l ∈ u, m l * (A l z * B l z)‖ ≤ s*(M z*N z)) :
    HasSum (fun l => m l * τ₃ μ X Y (A l*B l)) (τ₃ μ X Y Z) := by
  obtain ⟨D,hD,hd⟩ := fourth_dominate hM hN hs hx hy
  let V (u : Finset I) (z : Ω) := ∑ l ∈ u, m l * (A l z*B l z)
  have h₁ (u : Finset I) : Integrable (V u) μ :=
    integrable_finset_sum _ (fun l _ => (linear_two_int (hA l) (hB l)).const_mul _)
  have he (u : Finset I) (z : Ω) : X z*Y z*V u z =
      ∑ l ∈ u, m l * (X z*Y z*(A l z*B l z)) := by
    dsimp only [V]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have h₂ (u : Finset I) : Integrable (fun z => X z*Y z*V u z) μ := by
    simp_rw [he]
    exact integrable_finset_sum _ (fun l _ =>
      (linear_four_int hx hy (hA l) (hB l)).const_mul _)
  have hl : Tendsto (fun u => ∫ z, V u z ∂μ) atTop (𝓝 (avg μ Z)) :=
    tendsto_integral_filter_of_dominated_convergence D
      (.of_forall fun u => (h₁ u).aestronglyMeasurable)
      (.of_forall fun u => .of_forall fun z => (hb u z).trans (hd z).1)
      hD (.of_forall ht)
  have hr : Tendsto (fun u => ∫ z, X z*Y z*V u z ∂μ) atTop (𝓝 (avg μ (X*Y*Z))) := by
    refine tendsto_integral_filter_of_dominated_convergence D
      (.of_forall fun u => (h₂ u).aestronglyMeasurable)
      (.of_forall fun u => .of_forall fun z => ?_) hD
      (.of_forall fun z => (show Tendsto (fun u => V u z) atTop (𝓝 (Z z)) from ht z).const_mul (X z*Y z))
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (hb u z) (norm_nonneg _)).trans (hd z).2
  have h₃ (l) : Integrable (fun z => m l * (X z*Y z*(A l z*B l z))) μ :=
    (linear_four_int hx hy (hA l) (hB l)).const_mul _
  have h₄ (l) : Integrable (fun z => m l * (A l z*B l z)) μ :=
    (linear_two_int (hA l) (hB l)).const_mul _
  simp only [Tangent.Cubic.triple,one_linear hx,one_linear hy,mul_zero,zero_mul,sub_zero,add_zero]
  refine (hr.sub (hl.const_mul (avg μ (X*Y)))).congr' (.of_forall fun u => ?_)
  dsimp only
  simp_rw [he]
  dsimp only [V]
  rw [integral_finset_sum _ (fun l _ => h₃ l),integral_finset_sum _ (fun l _ => h₄ l),
      Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [avg,Pi.mul_apply,integral_const_mul]
  ring

end Critical.Trajectory.FirstContact.Outer.Start
