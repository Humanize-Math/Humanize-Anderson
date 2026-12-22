import Critical.BornTested

/-! Summing successive errors against the same random vector, with
no independence assumptions between times. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornSumFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Shield.Alarm ProbabilityTheory Born
variable {δ C : ℝ} (y : Contact Ω δ)
local instance sumBornTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

theorem second_sum {k : ℕ} {X : ℕ → Ω → UnitTorusL2}
    (hm : ∀ j < k, Measurable (X j))
    (hx : ∀ j < k, Stay.Second μ (X j) C) :
    Stay.Second μ (fun z => ∑ j ∈ Finset.range k, X j z) ((k:ℝ)^2*C) := by
  let s := Finset.range k
  let Y (j : ℕ) (z : Ω) := ‖X j z‖^2
  have hi (j) (hj : j ∈ s) : Integrable (Y j) μ :=
    (hx j (Finset.mem_range.mp hj)).integrable
  have hu : Integrable (fun z => (k:ℝ)*∑ j ∈ s, Y j z) μ :=
    (integrable_finset_sum s hi).const_mul _
  have hs (z) : ‖∑ j ∈ s, X j z‖^2 ≤ (k:ℝ)*∑ j ∈ s, Y j z := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa [s,Y] using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1:ℝ)) (fun j => ‖X j z‖)
  have he : Measurable (fun z => ∑ j ∈ s, X j z) :=
    Finset.measurable_sum s (fun j hj => hm j (Finset.mem_range.mp hj))
  have hv : Integrable (fun z => ‖∑ j ∈ s, X j z‖^2) μ := by
    refine hu.mono' (he.norm.pow_const _).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hs z
  refine ⟨hv,(integral_mono hv hu hs).trans ?_⟩
  rw [integral_const_mul,integral_finset_sum _ hi,sq,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum (s := s)
    (fun j hj => (hx j (Finset.mem_range.mp hj)).bound)).trans_eq ?_) (by positivity)
  simp [s]

theorem priced_test {T : Ω → UnitTorusOperator} (g : ℝ)
    (h : matrixCube Q (1/8)) (hy : y.a = matrixHeat Q h)
    (hi : i.ε * φ.radius < 1 / 2) (ha : amplitudeSq i y.S g ≤ 1)
    (hd : ∃ D, Density.Small P D a ∧ Density.Bounds D T) :
    Measurable (fun z => T z (trial (y.a.shortGreen y.s) (freeNoise φ W i g z) oneMode)) ∧
    Stay.Second μ (fun z => T z (trial (y.a.shortGreen y.s) (freeNoise φ W i g z) oneMode))
      ((2+6*energyPrice φ)*a) := by
  obtain ⟨D,hD,ht⟩ := hd
  have he := density_test φ W i y g h hy hi hD ht
  refine ⟨?_,he.integrable,he.bound.trans ?_⟩
  · refine measurable_operator_apply_random T ht.meas ?_
    have hp : Shield.Alarm.Mass.green (matrixHeat Q h) y.S = y.a.shortGreen y.s := by
      rw [← hy,Shield.Alarm.Mass.green,Contact.S,RealAxis.HeatSymbol.time,
        Real.sqrt_sq (Real.exp_pos _).le,Real.log_exp,neg_neg]
    rw [← hp]
    exact (continuous_const.add continuous_id).measurable.comp (wave_measure φ W i h y.S g)
  · have hh := mul_le_of_le_one_right
      (mul_nonneg hD.positive (show 0 ≤ energyPrice φ from sq_nonneg _)) ha
    linarith only [hh]

end Critical.Trajectory.FirstContact.Outer
