import Critical.ClockFrozenRead

/-! The variance derivative is fully connected. The low frequency boundary costs only first order. -/
noncomputable section
namespace Critical.TwoLoop.Physical.Frozen
open Shield Shield.Alarm Shield.Alarm.Mass FixedMass PAM4D MeasureTheory Modes Readout Seed Filter Set
open Shield.Alarm.Mass.Force ShortTest Function
open scoped FixedMass InnerProductSpace Topology ComplexConjugate Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 350000

variable {Z I : Type} [MeasurableSpace Z] [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V D : Z → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}

open Character Quadrature Return.Difference
variable {G J : KineticMatrix} {η : ℝ}

open Shield.Alarm.Mass.Force.Mean PairPath
variable {d C : ℝ}

theorem variance_bound (hi : Inputs V D a x) (hs : Stationary μ V x)
    (r : Rule G (radiusTime x) d) (hg : 1/2 ≤ Real.sqrt G.det) (hJ : ∀ i j, |J i j| ≤ η) :
    |varianceDot μ V G J x| ≤ 2176 * η * fullCost μ V x tripleOrder := by
  have hh := cost_raw tripleOrder (hi.tensor_cont μ) (station hs) x
  rw [Tree.cost_three] at hh
  have hl : loadAt μ V 3 x ≤ fullCost μ V x tripleOrder * radiusTime x :=
    (div_le_iff₀ (Mass.pos _)).mp hh
  have hc (k : Grid 4) : gauss G (radiusTime x) (1/2) k * |Mass.component μ V k| ≤
      fullCost μ V x tripleOrder * radiusTime x := by
    have hz : FourPoint.shade G x (0,0) = 1 := by
      rw [FourPoint.shade_same]
      simp [gauss,arg,matrixForm,periodicFrequency,gridPoint]
    have ht := FourPoint.third_estimate r.wide hi μ (0,0) (k,0) (0,k)
    rw [hz,one_mul,show FourPoint.shade G x (k,0) * FourPoint.shade G x (0,k) =
        gauss G (radiusTime x) (1/2) k by rw [mul_comm,FourPoint.shade_join,hz,mul_one],
        (third_moment hi hs k).1,Complex.norm_real,Real.norm_eq_abs] at ht
    exact ht.trans hl
  have ht := r.time
  have hv := weighted r hg hJ (var_series hi r hJ μ) hc
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),← mul_assoc,mul_div_cancel_right₀ _ ht.ne'] at hv
  linarith only [hv]

theorem low_mean (hi : Inputs V D a x) (hs : Stationary μ V x)
    (hG : matrixCube G (1/8)) (ht : radiusTime x ≤ 1/256)
    (hc : fullCost μ V x physicalMeanEndpointOrder ≤ C) {k : Grid 4}
    (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    radiusTime x*|Projection.mode μ V k| ≤ 2*C := by
  have hh := (cost_raw physicalMeanEndpointOrder (hi.tensor_cont μ) (station hs) _).trans hc
  have hl : radiusTime x*loadAt μ V 1 x ≤ C := by
    refine le_trans (le_of_eq ?_) hh
    simp only [Force.cost,weighed,mul_zero,zero_mul,Real.exp_zero,one_mul,radiusTime,loadAt]
    change _ = _ / (Real.exp x)^2
    field_simp; ring
  have hu := FourPoint.first_estimate hG hi μ k
  rw [FourPoint.shade_same] at hu
  have hp := Mass.pos x
  have h₀ : 1/2 ≤ gauss G (radiusTime x) (1/2) k := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    change 1/2 ≤ -(1/2)*(radiusTime x*axisValue G k) + 1
    linarith only [ht,mul_le_mul_of_nonneg_left (axisMatrix_bounds hG hk).2.1 hp.le]
  linarith only [hl,mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right h₀ (abs_nonneg _)).trans hu) hp.le]

theorem boundary_bound (hi : Inputs V D a x) (hs : Stationary μ V x)
    (hG : matrixCube G (1/8)) (ht : radiusTime x ≤ 1/256) (hJ : ∀ i j, |J i j| ≤ η)
    (hc : fullCost μ V x physicalMeanEndpointOrder ≤ C) {k : Grid 4}
    (hk : squareSum (periodicFrequency 1 k) ≤ 128) :
    |boundary μ V G J x k| ≤ 2048*η*(C+C^2) := by
  have he := (abs_nonneg _).trans (hJ 0 0)
  have hp := Mass.pos x
  have hm := low_mean hi hs hG ht hc hk
  have hn := mul_nonneg hp.le (abs_nonneg (Projection.mode μ V k))
  have hk' : |axisValue J k| ≤ 512*η := by
    have hh := matrixForm_change (G:=J) (H:=0) he (fun i j => by simpa using hJ i j)
      (periodicFrequency 1 k)
    rw [show matrixForm 0 (periodicFrequency 1 k) = 0 by simp [matrixForm],sub_zero] at hh
    exact hh.trans (by linarith only [mul_le_mul_of_nonneg_left hk he])
  have hw := Return.Kinetic.symbol_pos hG k
  have hu : |linear G J x k| ≤ 2*radiusTime x*|axisValue J k| := by
    rw [linear,abs_mul,abs_of_pos (mul_pos zero_lt_two (cutoffGreenSymbol_pos hp hw))]
    gcongr
    exact cutoffGreenSymbol_le_time hw
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_pow]
  refine (add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (low_bound hG J x k) (sq_nonneg _))).trans ?_
  have h₁ := mul_le_mul hk' hm hn (show 0 ≤ 512*η by positivity)
  have h₂ := mul_le_mul hk' (pow_le_pow_left₀ hn hm 2) (sq_nonneg _)
    (show 0 ≤ 512*η by positivity)
  linarith only [h₁,h₂]

end Critical.TwoLoop.Physical.Frozen
