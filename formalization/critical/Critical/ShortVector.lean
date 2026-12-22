import Critical.ShortPoint

/-! The inverse polynomial weight is applied only once. The same
weighted vector controls the two scalar terms and enters the local
operator norm estimate. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open FixedMass PAM4D MeasureTheory Modes Readout
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
set_option synthInstance.maxHeartbeats 160000
variable {Ω : Type*} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {φ : UnitTorusMollifier}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {N D ξ a w : ℝ} {b : Record.Band φ W N D ξ a}
  (y : ShortAt b w)
  (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

local notation "d₀" => y.random hw h₁ z
local notation "δ₀" => Real.exp (-(b.β*N))


theorem spatial_sq (u : UnitTorusL2) :
    (∫ x, ‖u x‖^2 ∂(volume : Measure UnitTorus)) = ‖u‖^2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ),L2.inner_def,
    ← integral_re (L2.integrable_inner u u)]
  exact integral_congr_ae (.of_forall fun _ => norm_sq_eq_re_inner (𝕜 := ℂ) _)

structure Vector (ω : Ω × ℝ) (s : ℝ) where
  u : UnitTorusL2
  χ : UnitTorus → ℝ
  chi : MemLp χ 2 (volume : Measure UnitTorus)
  unit : Real.sqrt (∫ x, ‖χ x‖^2) ≤ w^2
  split : ∀ᵐ x ∂(volume : Measure UnitTorus),
    ‖HeatVectors.quarter w z ((d₀).V ω (d₀).ψ) x‖ = ‖χ x‖ * ‖u x‖
  size : ‖u‖^2 ≤ b.p.g^2*s

variable {y hw h₁ z} {ω : Ω × ℝ} {ν : Measure UnitTorus}
  {K : ℝ} {μ : Measure (Ω × ℝ)} (p : PointInput μ ν N K)
  (v : y.Vector hw h₁ z ω (p.size ω))

include v in
theorem Vector.scalar : y.Weighted hw h₁ z ω (p.F ω) := by
  have hc := zero_le_one.trans one_multiplier
  have hp := p.size_nonneg ω
  let A := Real.sqrt (p.size ω)
  have he : A^2 = p.size ω := Real.sq_sqrt hp
  have ha : A ≤ max 1 (p.size ω) := by
    rcases le_total A 1 with h | h
    · exact le_max_of_le_left h
    · exact le_max_of_le_right ((le_self_pow₀ h (by decide : 2 ≠ 0)).trans_eq he)
  refine ⟨A,Real.sqrt_nonneg _,mul_le_mul
    (le_max_of_le_right (le_max_left _ _)) ha (Real.sqrt_nonneg _) hc,?_,?_⟩
  · rw [he]
    exact mul_le_mul (le_max_of_le_right (le_max_right _ _)) (le_max_right _ _) hp hc
  · refine HeatVectors.weighted_L1 v.chi (Lp.memLp v.u).norm ?_ v.unit ?_
    · simp only [Real.norm_of_nonneg (norm_nonneg _)]; exact v.split
    · simp only [Real.norm_of_nonneg (norm_nonneg _),spatial_sq]
      exact Real.sqrt_le_iff.mpr ⟨mul_nonneg b.p.g_positive.le (Real.sqrt_nonneg _),
        by rw [mul_pow,he]; exact v.size⟩

theorem Vector.norm : ‖v.u‖^2 ≤ b.p.g^2*p.F ω :=
  v.size.trans (mul_le_mul_of_nonneg_left
    ((le_max_right _ _).trans (p.size_le ω)) (sq_nonneg _))

end Critical.ShortTest.ShortAt
