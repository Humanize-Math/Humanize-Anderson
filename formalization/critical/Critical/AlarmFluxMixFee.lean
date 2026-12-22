import Critical.AlarmFluxMixTape

/-! A scalar upper bound shared by all sites of a fixed path.
The unprojected relative pair difference also bounds the jump of
its spatially constant coefficient. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Mark
open PAM4D FixedMass MeasureTheory Modes Seed Filter ProbabilityTheory Method Set Mass
open scoped ENNReal FixedMass Topology InnerProductSpace NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 3400


def SmallFee (M n T : ℝ) : Prop :=
  ∀ k : ℕ, (k:ℝ) ≤ M*n → (k:ℝ)*T ≤ 1/n^3

theorem scalar_fee {M C d : ℝ} (hd : 0 < d) (hc : 0 ≤ C) :
    ∀ᶠ n : ℝ in atTop, SmallFee M n (C*Real.exp (-(d*n))) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℕ) d hd).const_mul (M*C)
  simp only [mul_zero,Real.rpow_natCast] at ht
  filter_upwards [ht.eventually (ge_mem_nhds zero_lt_one),eventually_gt_atTop (0:ℝ)] with n he hn
  intro k hk
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk
    (by positivity : 0 ≤ C*Real.exp (-(d*n)))) (by positivity : 0 ≤ n^3)).trans
      ((show M*n*(C*Real.exp (-(d*n)))*n^3 = M*C*(n^4*Real.exp (-d*n)) by ring_nf).le.trans he)

theorem column_fee {K E D α γ M : ℝ} (hk : 1 ≤ K) (he : 0 ≤ E) (hd : 0 < D)
    (ha : 0 < α) (hg : α*D ≤ γ) (hm : 0 ≤ M) (A : ℝ) :
    ∃ T : ℝ → ℝ, ∀ᶠ n : ℝ in atTop, SmallFee M n (T n) ∧
    ∀ {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
      {V U : Z → UnitTorusOperator} {x η : ℝ}, 0 ≤ η → η ≤ A*Real.exp (-(γ*n)) →
      ColumnStep ν V U x K E (D*n) α η → Observable V → Observable U →
      volumeCost (covariant ν V x - covariant ν U x) ≤ T n := by
  obtain ⟨C,d⟩ := spatial_cost (show 0 < α/8 by positivity)
  let H := max K A
  have hk' : K ≤ H := le_max_left _ _
  have hK := zero_le_one.trans hk
  let T (n : ℝ) := C*columnCost H α (D*n) (H*Real.exp (-(γ*n))) E
  refine ⟨T,?_⟩
  filter_upwards [column_budget d.bound (hk.trans hk') he hd ha hg hm] with n hh
  have hH := hK.trans hk'
  have hc := columnCost_nonneg (K := H) (α := α) (D := D*n)
    (by positivity : 0 ≤ H*Real.exp (-(γ*n))) he
  constructor
  · intro k hl
    have hu : C ≤ C^2+12*C := by linarith only [sq_nonneg C,d.bound]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hc)
      (Nat.cast_nonneg k)).trans (hh k hl)
  intro Z _ ν _ V U x η ht hu hstep h g
  refine ((hstep.change hk ha ht he).bounds ν d h g).1.size.trans
    (mul_le_mul_of_nonneg_left ?_ d.bound)
  have he' : η ≤ H*Real.exp (-(γ*n)) :=
    hu.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  unfold columnCost
  gcongr

theorem scalar_change {Z : Type} [MeasurableSpace Z] {ν : Measure Z} [IsProbabilityMeasure ν]
    {V U : Z → UnitTorusOperator} {x : ℝ} (h : Observable V) (g : Observable U) :
    |ProbabilityTheory.variance (Kernel.constant V) ν - ProbabilityTheory.variance (Kernel.constant U) ν| ≤
      volumeCost (covariant ν V x - covariant ν U x) := by
  obtain ⟨_,hv⟩ := h.bound
  obtain ⟨_,hu⟩ := g.bound
  have h₁ := two_zero ν h.meas hv h.sym x
  have h₂ := two_zero ν g.meas hu g.sym x
  have ht : coeff (Mass.diagonal x) 0 = 1 := by
    have he : coeff (Mass.diagonal x) 0 = (fog x 0:ℂ) := coeff_diagonal _ _
    simpa [fog,frequency,squareSum,periodicFrequency,gridPoint] using he
  rw [twoAt,diagonalError,coeff,inner_sub_right,inner_smul_right,← coeff,← coeff,ht,
    mul_one,sub_eq_zero] at h₁ h₂
  have he := coeff_le (covariant ν V x - covariant ν U x) 0
  rw [coeff,inner_sub_right,← coeff,← coeff,h₁,h₂,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at he
  exact he

end Critical.Shield.Alarm.OffBall.Source.Mark

