import Critical.AlarmEndEntries

/-! The projections of the smeared diagonal are the ideal covariances.
The same testing formula applies to the residual after diagonal removal. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest
open scoped FixedMass ComplexConjugate InnerProductSpace Classical
local instance endArityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance endArityProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance endArityNeg : (volume : Measure UnitTorus).IsNegInvariant := by
  constructor
  rw [volume_pi]
  exact (measurePreserving_pi (fun _ : Fin 4 => (volume : Measure (AddCircle (1:ℝ))))
    (fun _ => volume) (fun _ => Measure.measurePreserving_neg
      (volume : Measure (AddCircle (1:ℝ))))).map_eq
set_option maxHeartbeats 570000

variable {Z : Type} [MeasurableSpace Z] {V D : Z → UnitTorusOperator}
  {a : RealAxis.HeatSymbol} {x : ℝ} {μ : Measure Z}

def residualPair (μ : Measure Z) (V : Z → UnitTorusOperator) (x b : ℝ) (z : Ends (Fin 2)) :=
  tensor μ V x z - (b:ℂ)*smear x z

theorem Inputs.pair_difference (h : Inputs V D a x) (μ : Measure Z) [IsProbabilityMeasure μ]
    {i j : Node} {X Y : Z → ℂ} {c d : ℂ} (hx : Rep V x i X c) (hy : Rep V x j Y d) (b : ℝ) :
    uvOrderedCumulant μ ![X,Y] - (b:ℂ) * glued x ![i,j] =
      ∫ z, testing x ![i,j] z * residualPair μ V x b z := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hc := (testing_cont x ![i,j]).mul (h.tensor_cont μ)
  have he := (testing_cont x ![i,j]).mul (smear_cont x)
  rw [h.second_ends μ hx hy,← tested_smear,← integral_const_mul,
    ← integral_sub (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul _)]
  apply integral_congr_ae
  filter_upwards with z
  rw [residualPair,mul_sub,mul_left_comm]

theorem leg_free (t : ℝ) (z : UnitTorus) : leg t none z = 1 := rfl

theorem glued_pair (x : ℝ) (i j k l : Foot) :
    glued x ![(i,j),(k,l)] = ∫ y,
      leg (radiusTime x/8) i y * leg (radiusTime x/8) j y *
      (leg (radiusTime x/8) k y * leg (radiusTime x/8) l y) := by
  simp only [glued,Fin.prod_univ_two]
  rfl

theorem pin_mass (x : ℝ) (p : UnitTorus) :
    (∫ y, leg (radiusTime x/8) (some p) y) = 1 := by
  simp only [leg,Option.elim_some,torusHeatKernel]
  rw [integral_complex_ofReal,integral_sub_left_eq_self,compactTorusHeat4_mass _ (eighth x),
    Complex.ofReal_one]

theorem pin_pair (x : ℝ) (p q : UnitTorus) :
    (∫ y, leg (radiusTime x/8) (some p) y * leg (radiusTime x/8) (some q) y) =
      bare x p q := by
  rw [bare,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [wave_ae (eighth x) (some p),wave_ae (eighth x) (some q)] with y hp hq
  change _ = ⟪wave (eighth x) (some p) y,wave (eighth x) (some q) y⟫_ℂ
  rw [hp,hq,RCLike.inner_apply,mul_comm]
  exact congrArg (_ * ·) (leg_real _ _ _).symm

theorem pin_joint (x : ℝ) (p q r : UnitTorus) :
    (∫ y, leg (radiusTime x/8) (some p) y * leg (radiusTime x/8) (some r) y *
      leg (radiusTime x/8) (some q) y) = ⟪product x p q,H x r⟫_ℂ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) (volume : Measure UnitTorus)
    (((physicalHeatKernelContinuous _ (eighth x)).curry p) *
      ((physicalHeatKernelContinuous _ (eighth x)).curry q)),
      eventuallyEq_physicalHeatVector (eighth x) r] with y he hr
  rw [product,H,he,hr,RCLike.inner_apply]
  change _ = torusHeatKernel 1 _ (r,y) * conj
    (torusHeatKernel 1 _ (p,y) * torusHeatKernel 1 _ (q,y))
  simp only [leg,Option.elim_some,torusHeatKernel,map_mul,Complex.conj_ofReal]
  ring

end Critical.Shield.Alarm.Mass.Force
