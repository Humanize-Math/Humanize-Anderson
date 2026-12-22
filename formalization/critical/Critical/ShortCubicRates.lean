import Critical.ShortCubicPinned

/-! Scale gain in the two scalar estimates needed for the third-order
tree: charge drift, and the part of its generator not supported on a
pair of diagonals. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 550000

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ}


variable {n : ℕ} {κ : ℝ} {N τ : ℝ}



theorem raw_exp_rate (hi : Inputs V D a x) (hs : Stationary μ V x)
    (hk : 0 < κ) (hp : polyFee (1024*κ)*allowance N ≤ 1) (e : Order n)
    {A : ℝ} (hA : 0 ≤ A) (h : cost κ x (tensor (I := Fin n) μ V x) ≤ allowance N * A) :
    fullCost μ V x e ≤ A := by
  have hf : 0 ≤ polyFee (1024*κ) := by unfold polyFee; positivity
  refine (raw_exp e (hi.tensor_cont μ) (station hs) x hk).trans ?_
  exact (mul_le_mul_of_nonneg_left h hf).trans
    ((mul_assoc _ _ _).symm.le.trans (mul_le_of_le_one_left hA hp))

theorem defect_rate (hi : Inputs V D a x) (hs : Stationary μ V x)
    (hk : 0 < κ) (hp : polyFee (1024*κ)*allowance N ≤ 1)
    (h : Costs μ V x (PairHeat.charge μ V) N κ τ) :
    defect μ V x ≤ min (small N^11+small N^7*Real.exp (-τ)) (small N^7/2) := by
  have hN := small_pos N
  have hf : 0 ≤ polyFee (1024*κ) := by unfold polyFee; positivity
  refine (defect_exp hi hs hk).trans ((mul_le_mul_of_nonneg_left h.error hf).trans ?_)
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hp

theorem cube_rates (hk : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N in atTop,
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x τ : ℝ}
      {G : KineticMatrix} (hG : matrixCube G (1/8)), a = matrixHeat G hG →
      Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
      Inputs V D a x → Preserves V → Stationary μ V x →
      Costs μ V x (PairHeat.charge μ V) N κ τ →
      rawCost (n := 2) x (relativeSource μ V D x coarseCovarianceOrder) ≤ C*small N^14 ∧
      cost 0 x (residual μ V a x) ≤ C*(small N^18 + small N^14 * Real.exp (-τ)) := by
  obtain ⟨A,hA,h₂⟩ := pair_source
  obtain ⟨B,hB,h₃⟩ := cube_source
  have he : Tendsto (fun N => polyFee (1024*κ)*allowance N) atTop (𝓝 0) := by
    simpa using allowance_zero.const_mul (polyFee (1024*κ))
  refine ⟨4*(A+B),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),he.eventually (gt_mem_nhds zero_lt_one)]
    with N hn hp
  intro Ω _ μ _ V D a x τ G hG ha hx hπ hi hr hs h
  have hu := small_pos N
  have hl := small_le hn
  have hc {n : ℕ} (e : Order n) : 0 ≤ fullCost μ V x e :=
    raw_nonneg (n := n) x (curve μ V e x)
  have hc₁ := raw_exp_rate hi hs hk hp.le physicalMeanEndpointOrder (A := small N^7) (by positivity) h.first
  have hc₂ := raw_exp_rate hi hs hk hp.le coarseCovarianceOrder (A := small N^7/2) (by positivity) h.second
  have hc₃ := raw_exp_rate hi hs hk hp.le tripleOrder (A := small N^15) (by positivity) h.third
  have hc₄ := raw_exp_rate hi hs hk hp.le fourOrder (A := small N^19) (by positivity) h.fourth
  have h₀ := defect_rate hi hs hk hp.le h
  have hd : 0 ≤ defect μ V x := observe_nonneg (n := 2) _ _
  constructor
  · have hb : small N^15 ≤ small N^14 := pow_le_pow_of_le_one hu.le hl (by decide)
    refine (h₂ hG ha hx hπ hi hr hs).trans ((mul_le_mul_of_nonneg_left
      (add_le_add (hc₃.trans hb) (mul_le_mul_of_nonneg_left
        (mul_le_mul hc₁ hc₂ (hc _) (by positivity)) (by norm_num))) hA).trans ?_)
    nlinarith only [mul_nonneg hB (pow_nonneg hu.le 14),mul_nonneg hA (pow_nonneg hu.le 14)]
  · obtain ⟨U,hU⟩ := hi.field.bound
    obtain ⟨hR,hRS⟩ := physicalThirdGeneratorRemainder_regular μ (peeling x)
      (abs_nonneg U) V hi.measurable (fun z => (hU z).trans (le_abs_self U))
      (joiner _ _) (joiner_cont a x) (station hs)
    refine (cost_raw tripleOrder hR hRS x).trans ((h₃ hG ha hx hπ hi hs tripleOrder).trans ?_)
    have hd' : 2*fullCost μ V x coarseCovarianceOrder + defect μ V x ≤ 2*small N^7 := by
      linarith only [hc₂,h₀.trans (min_le_right _ _),hd]
    have hb : small N^19 ≤ small N^18 := pow_le_pow_of_le_one hu.le hl (by decide)
    have hb' : small N^7*small N^15 ≤ small N^18 := by
      rw [← pow_add]; exact pow_le_pow_of_le_one hu.le hl (by decide)
    have hd'' := mul_le_mul (h₀.trans (min_le_left _ _)) hd'
      (add_nonneg (mul_nonneg (by norm_num) (hc _)) hd) (by positivity)
    refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hc₄.trans hb)
      ((mul_le_mul hc₁ hc₃ (hc _) (by positivity)).trans hb')) hd'') hB).trans ?_
    nlinarith only [mul_nonneg hA (pow_nonneg hu.le 18),
      mul_nonneg hA (mul_nonneg (pow_nonneg hu.le 14) (Real.exp_pos (-τ)).le),
      mul_nonneg hB (mul_nonneg (pow_nonneg hu.le 14) (Real.exp_pos (-τ)).le)]

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
