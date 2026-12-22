import Critical.ShortFeatureProfile

/-! Lebesgue densities of the two, four and six external heat legs.
The argument treats the case of repeated centers as well. -/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)


private theorem prod_weight {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : X → ℝ} {g : Y → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hp : ∀ x, 0 ≤ f x) :
    (μ.withDensity fun x => ENNReal.ofReal (f x)).prod
      (ν.withDensity fun y => ENNReal.ofReal (g y)) =
    (μ.prod ν).withDensity (fun p => ENNReal.ofReal (slotProd f g p)) := by
  rw [prod_withDensity hf.ennreal_ofReal hg.ennreal_ofReal]
  simp only [slotProd,ENNReal.ofReal_mul (hp _)]

def endWeight (w : ℝ) (x y : UnitTorus) :=
  compactTorusHeat4 1 (smoothingTime w) (x-y)

def pairWeight (w : ℝ) (p : Ends) := slotProd (endWeight w p.1) (endWeight w p.2)

def assignment (w : ℝ) (a b c : Ends) :=
  slotProd (slotProd (pairWeight w a) (pairWeight w b)) (pairWeight w c)

include hw in
theorem endWeight_continuous : Continuous (Function.uncurry (endWeight w)) :=
  (uvCompactTorusHeat4_continuous (smoothing_pos hw)).comp (continuous_fst.sub continuous_snd)

theorem endWeight_meas {X : Type*} [MeasurableSpace X] {u v : X → UnitTorus}
    (hu : Measurable u) (hv : Measurable v) (w : ℝ) :
    Measurable (fun x => endWeight w (u x) (v x)) :=
  (compactTorusHeat4_measurable 1 _).comp (hu.sub hv)

theorem pairWeight_meas {X : Type*} [MeasurableSpace X] {u v : X → Ends}
    (hu : Measurable u) (hv : Measurable v) (w : ℝ) :
    Measurable (fun x => pairWeight w (u x) (v x)) :=
  (endWeight_meas hu.fst hv.fst w).mul (endWeight_meas hu.snd hv.snd w)

theorem pairWeight_nonneg (w : ℝ) (p e : Ends) : 0 ≤ pairWeight w p e :=
  mul_nonneg (periodHeat4Real_nonneg _ _ _) (periodHeat4Real_nonneg _ _ _)

theorem heatPair_density (p : Ends) :
    (heatPair hw).atPair p =
      endpointLaw.withDensity fun e => ENNReal.ofReal (pairWeight w p e) := by
  have hc (x : UnitTorus) : Measurable (endWeight w x) :=
    endWeight_meas (measurable_const (a := x)) measurable_id w
  exact prod_weight (hc p.1) (hc p.2) (fun _ => periodHeat4Real_nonneg _ _ _)

abbrev tripleLaw : Measure (Triple Ends) := (endpointLaw.prod endpointLaw).prod endpointLaw

theorem assignment_join (F : Triple Ends → ℝ) (a b c : Ends) :
    (heatPair hw).join F a b c =
      ∫ p, F p * assignment w a b c p ∂tripleLaw := by
  have hm (x : Ends) : Measurable (pairWeight w x) :=
    pairWeight_meas (measurable_const (a := x)) measurable_id w
  have hh : Measurable (slotProd (pairWeight w a) (pairWeight w b)) :=
    ((hm a).comp measurable_fst).mul ((hm b).comp measurable_snd)
  have ha : Measurable (assignment w a b c) :=
    (hh.comp measurable_fst).mul ((hm c).comp measurable_snd)
  have hp (p : Ends × Ends) : 0 ≤ slotProd (pairWeight w a) (pairWeight w b) p :=
    mul_nonneg (pairWeight_nonneg _ _ _) (pairWeight_nonneg _ _ _)
  have he (p : Triple Ends) : 0 ≤ assignment w a b c p :=
    mul_nonneg (hp _) (pairWeight_nonneg _ _ _)
  rw [Legs.join,heatPair_density,heatPair_density,heatPair_density,
    prod_weight (hm a) (hm b) (pairWeight_nonneg _ _),prod_weight hh (hm c) hp]
  change (∫ p, F p ∂tripleLaw.withDensity (fun p => ENNReal.ofReal (assignment w a b c p))) = _
  rw [integral_withDensity_eq_integral_toReal_smul ha.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  change (ENNReal.ofReal (assignment w a b c p)).toReal • F p = _
  rw [ENNReal.toReal_ofReal (he p),smul_eq_mul,mul_comm]

end Critical.ShortTest.HeatVectors
