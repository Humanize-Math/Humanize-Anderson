import Critical.AlarmEndSmear

/-! No independent hypothesis on the scalar heat-profile coefficient
is needed. Its size follows by testing the two mass bounds against one. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest Filter
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology
local instance endCoarseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance endCoarseProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 630000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
  {a : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ]
  {κ x J A L b N τ : ℝ} {M : ℕ → ℝ}
local notation "w" => Real.exp x

theorem BareCosts.coefficient (d : BareCosts μ V x b N τ) (h : Inputs V D a x)
    (hn : 1 ≤ N) : |b| ≤ 1 := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  let C := tensor (I := Fin 2) μ V x
  have hc : Continuous C := h.tensor_cont μ
  have he : (∫ z, residualPair μ V x b z) = (∫ z, C z) - (b:ℂ) := by
    unfold residualPair
    rw [integral_sub (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (((smear_cont x).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).const_mul _),
      integral_const_mul,smear_mass,mul_one]
  have h₀ : (b:ℂ) = (∫ z, C z) - ∫ z, residualPair μ V x b z := by rw [he,sub_sub_cancel]
  have h₁ := d.second
  have h₂ := d.error
  rw [pair_cost_zero] at h₁ h₂
  have hp : 0 ≤ budget N := by
    have := margin_pos N
    unfold budget allowance
    positivity
  have ha : allowance N ≤ 1 := Real.sqrt_le_one.mpr (small_le hn)
  have hM : margin N ≤ 1 := Real.sqrt_le_one.mpr ha
  have hB : budget N ≤ 1 := by
    have he' := mul_le_one₀ hM (show 0 ≤ allowance N from Real.sqrt_nonneg _) ha
    unfold budget
    linarith
  have hl := pow_le_one₀ (small_pos N).le (small_le hn) (n := 7)
  rw [← Real.norm_eq_abs,← Complex.norm_real,h₀]
  refine (norm_sub_le _ _).trans ((add_le_add
    ((norm_integral_le_integral_norm C).trans h₁)
    ((norm_integral_le_integral_norm _).trans
      (h₂.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hp)))).trans ?_)
  linarith only [mul_le_one₀ hB (pow_nonneg (small_pos N).le 7) hl]

omit [IsProbabilityMeasure μ] in
theorem spread_error (hb : |b| ≤ 1)
    (hs : Spread κ w A (tensor (I := Fin 2) μ V x))
    (ht : Spread (n := 2) κ w L (smear x)) :
    Spread κ w (A+L) (residualPair μ V x b) := by
  intro z i j
  rw [residualPair,add_div,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (hs z i j) ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans (ht z i j)

def coarse (M : ℕ → ℝ) (A L J : ℝ) := (M 1 + M 2 + A^4*L + M 3 + M 4)*(1+J)^7

theorem BareCosts.rough (d : BareCosts μ V x b N τ) (h : Inputs V D a x)
    (hn : 1 ≤ N) (hs : Stationary μ V x)
    (hh : HeatBound x κ A) (hl : SpatialCost κ L) (hj : SpatialCost (κ/16) J)
    (hm : ∀ n, 0 ≤ M n) (hu : ∀ n ≤ 4, Spread κ w (M n) (tensor (I := Fin n) μ V x)) :
    Rough μ V x b (coarse M A L J) (κ/1024) := by
  have hk := hl.positive
  have hL := hl.bound
  have hJ := hj.bound
  have he := spread_error (d.coefficient h hn) (hu 2 (by decide)) (hh.spread_smear hl)
  have ht (i) (hi : i ≤ 4) (hp : 0 < i) :=
    (hu i hi).cost_bound hk (hm i) hi hp hj (h.tensor_cont μ) (hs i)
  have h₀ : ∀ p z, residualPair μ V x b (fun i => z i + p) = residualPair μ V x b z := by
    intro p z
    rw [residualPair,residualPair,hs,smear_shift]
  have hw := he.cost_bound hk (add_nonneg (hm 2) (by positivity)) (by decide)
    (by decide) hj ((h.tensor_cont μ).sub (continuous_const.mul (smear_cont x))) h₀
  refine ⟨(ht 1 (by decide) (by decide)).trans ?_,
    (ht 2 (by decide) (by decide)).trans ?_,hw.trans ?_,
    (ht 3 (by decide) (by decide)).trans ?_,(ht 4 (by decide) (by decide)).trans ?_⟩
  all_goals
    unfold coarse
    exact mul_le_mul_of_nonneg_right (by
      linarith only [hm 1,hm 2,hm 3,hm 4,show 0 ≤ A^4*L by positivity])
      (by positivity)

end Critical.Shield.Alarm.Mass.Force
