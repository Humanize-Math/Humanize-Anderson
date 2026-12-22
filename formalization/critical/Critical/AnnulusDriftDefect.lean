import Critical.AnnulusDriftRelease


noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance annularDriftDefectFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 180000

local notation "I" => Grid 4
variable {G : KineticMatrix} {t R : ℝ} {f : I → ℝ}


local notation "Op" => UnitTorusOperator
variable {T : Op}


open Trajectory.FirstContact RealAxis
variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (a b : Contact Y β)
local notation "H" => UnitTorusL2



open Shield.Method.Vary.Gauge.Shot
local notation "State" => Trajectory.Body
variable (z : Y)
local notation "X" => UnitTorus × UnitTorus

variable {τ : ℝ} (hτ : 0 < τ)
local notation "heat₀" => torusFourierHeat (L := 1) τ hτ.le
local notation "Vec" => UnitTorusL2
local notation "K₁" => a.a.shortGreen a.s
local notation "K₀" => b.a.shortGreen b.s
local notation "F₀" => b.field z

/-- No norm of the differentiated field enters this estimate. -/
theorem filtered_defect (he : a.b.ref.D = b.b.ref.D) (h : a.a = b.a)
    (ha : 2*τ ≤ a.S/8) (hb : 2*τ ≤ b.S/8) (hl : b.S ≤ a.S) (x : UnitTorus)
    {u v : Vec} (hu : heat₀ u = earlierColumn a b z x)
    (hv : heat₀ v = bridge a b (pulse a x)) :
    ‖u - v‖ ≤ (4*a.S/b.S) * ((1+b.S*‖F₀‖)*‖inserted a b z x‖ +
      ‖warmed hτ F₀ (K₀ u)‖) := by
  let E := inserted a b z x
  have hc : ‖heat₀ (E + F₀ (K₀ E))‖ ≤ (1+b.S*‖F₀‖)*‖E‖ := by
    refine ((heat₀).le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (torusFourierHeat_norm_le _ _)).trans ((norm_add_le _ _).trans ?_))
    have hb' : ‖K₀‖ ≤ b.S := (b.data z).short
    have hk := ((K₀).le_opNorm E).trans (mul_le_mul_of_nonneg_right hb' (norm_nonneg _))
    exact (add_le_add (le_refl _) (((F₀).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hk (norm_nonneg _)))).trans_eq (by ring)
  have hc' (f : Vec) : ‖stripDiff a b ha hb (K₁ f)‖ ≤ 4*a.S/b.S * ‖f‖ := by
    have ha' : ‖K₁‖ ≤ a.S := (a.data z).short
    rw [←ContinuousLinearMap.mul_apply]
    have hn := (norm_mul_le (stripDiff a b ha hb) (K₁)).trans (mul_le_mul
      (stripDiff_norm a b hl) ha' (norm_nonneg _) (by have := b.positive; positivity))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_mul_of_nonneg_right hn (norm_nonneg _)).trans_eq (by ring))
  rw [filtered_identity a b z hτ he h ha hb x hu hv]
  exact (hc' _).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
    (add_le_add hc le_rfl)) (by have := a.positive; have := b.positive; positivity))

end Critical.Tangent.Reading

