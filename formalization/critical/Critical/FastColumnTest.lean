import Critical.FastFluxStep

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fastColumnTestSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance fastColumnTestOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}

/-- Bounds here are only needed at fixed cutoffs, for Fubini. -/
structure FiniteColumn (F : Ω → E₀) where
  bound : ℝ
  pos : 0 ≤ bound
  size : ∀ z, ‖F z‖ ≤ bound
  measurable : Measurable F

namespace FiniteColumn
variable (f : FiniteColumn F) (g : FiniteColumn G)

def freeze {Y : ℝ → Ω → E₀} (v : VectorMoment 0 1 Y) (hs : s ∈ Icc (0:ℝ) 1) :
    FiniteColumn (Y s) := ⟨v.bound,v.nonneg,v.size s hs,v.meas s hs⟩

theorem q_add (A B : Op) (u v : E₀) :
    quadratic (A+B) u v = quadratic A u v + quadratic B u v := by
  rw [quadratic,ContinuousLinearMap.add_apply,inner_add_right,Complex.add_re]
  rfl

theorem q_smul (c : ℝ) (A : Op) (u v : E₀) :
    quadratic (c • A) u v = c*quadratic A u v := by
  rw [quadratic,ContinuousLinearMap.smul_apply,← Complex.coe_smul,inner_smul_right,
    Complex.re_ofReal_mul]
  rfl

theorem size_product (A : Op) (z : Ω) :
    |quadratic A (F z) (G z)| ≤ f.bound*g.bound*‖A‖ := by
  rw [quadratic,mul_assoc,mul_comm g.bound]
  exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
    (mul_le_mul (f.size _) ((A.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (g.size _) (norm_nonneg A))) (norm_nonneg _) f.pos))

include f g in
theorem product_meas (A : Op) : Measurable (fun z => quadratic A (F z) (G z)) :=
  Complex.continuous_re.measurable.comp
    ((continuous_fst.inner (𝕜 := ℂ) continuous_snd).measurable.comp
      (f.measurable.prodMk (A.measurable.comp g.measurable)))

include f g in
theorem product_lp (A : Op) : MemLp (fun z => quadratic A (F z) (G z)) 2 μ :=
  MemLp.of_bound (f.product_meas g A).aestronglyMeasurable (f.bound*g.bound*‖A‖)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact f.size_product g A z)

def inspect (hx : MemLp X 2 μ) : Op →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := fun A => ∫ z, X z * quadratic A (F z) (G z) ∂μ
       map_add' := by
         intro A B
         simp only [q_add,mul_add]
         exact integral_add (hx.integrable_mul (f.product_lp g A))
           (hx.integrable_mul (f.product_lp g B))
       map_smul' := by
         intro c A
         simp only [RingHom.id_apply,smul_eq_mul,q_smul,mul_left_comm (X _) c,
           integral_const_mul] } : Op →ₗ[ℝ] ℝ)
    ((∫ z, ‖X z‖ ∂μ) * (f.bound*g.bound))
    (fun A => by
      change ‖∫ z, X z * quadratic A (F z) (G z) ∂μ‖ ≤ _
      rw [mul_assoc,← integral_mul_const]
      refine (norm_integral_le_integral_norm _).trans (integral_mono
        (hx.integrable_mul (f.product_lp g A)).norm
        ((hx.integrable one_le_two).norm.mul_const _) ?_)
      intro z
      change ‖X z * quadratic A (F z) (G z)‖ ≤ ‖X z‖ * (f.bound*g.bound*‖A‖)
      rw [norm_mul,Real.norm_eq_abs (quadratic _ _ _)]
      exact mul_le_mul_of_nonneg_left (f.size_product g A z) (norm_nonneg _))

include f g in
theorem inspect_sum (hw : Summable w) (hx : MemLp X 2 μ) :
    HasSum (fun k => w k * ∫ z, X z * quadratic (tone k) (F z) (G z) ∂μ)
      (∫ z, X z * quadratic (harmonics w) (F z) (G z) ∂μ) := by
  refine ((harmonics_sum hw).hasSum.mapL (f.inspect g hx)).congr_fun fun k => ?_
  rw [map_smul]
  rfl

end FiniteColumn

end Critical.LinearFlow.Meter

