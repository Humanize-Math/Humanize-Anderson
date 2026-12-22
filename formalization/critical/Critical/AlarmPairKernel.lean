import Critical.AlarmPairCollapse

/-! Exact propagation of the residual covariance, using the same
time increment on all four endpoints and the diagonal measure. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.PairHeat
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairKernelProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {Z : Type} [MeasurableSpace Z] {V : Z → UnitTorusOperator}
  {I : Type} [Fintype I] {μ : Measure Z} [IsProbabilityMeasure μ] {x y t b : ℝ}

theorem smear_sent (ht : 0 < t) (he : t+radiusTime x/16 = radiusTime y/16) :
    sent t (smear (I := I) x) = smear y := by
  letI : BorelSpace (Ends I) := ends_borel
  funext z
  have hc : Continuous (channel t z) :=
    channel_second ht z
  have hi := ((hc.comp continuous_fst).mul (common_cont (I := I) x)).integrable_of_hasCompactSupport
    (μ := (volume : Measure (Ends I)).prod volume) (HasCompactSupport.of_compactSpace _)
  have ha (p q : UnitTorus) : (∫ u, torusHeatKernel 1 t (p,u) *
      torusHeatKernel 1 (radiusTime x/16) (u,q)) = torusHeatKernel 1 (radiusTime y/16) (p,q) := by
    have hh := congrArg Complex.ofReal (compactTorusHeat4_semigroup 1 ht (peeling x) p q)
    rw [← integral_complex_ofReal,he] at hh
    simpa only [torusHeatKernel,Complex.ofReal_mul] using hh
  simp only [sent,smear,← integral_const_mul]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with u
  let f (i : I × Bool) (v : UnitTorus) :=
    torusHeatKernel 1 t (z i,v) * torusHeatKernel 1 (radiusTime x/16) (v,u)
  simp only [channel,common,← Finset.prod_mul_distrib]
  rw [integral_fintype_prod_eq_prod _ f]
  simp only [f,ha]

theorem tensor_sent (μ : Measure Z) [IsProbabilityMeasure μ] (h : Limited (fun _ : I => V))
    (ht : 0 < t) (he : t+radiusTime x/16 = radiusTime y/16) :
    sent t (tensor (I := I) μ V x) = tensor μ V y := by
  let e := heatEndpointPairEquiv I UnitTorus
  have hm : MeasurePreserving e volume volume := by
    rw [volume_pi,volume_pi]
    exact measurePreserving_heatEndpointPairEquiv volume
  obtain ⟨M,hM,hb⟩ := h.size
  have hu {s : ℝ} (hs : 0 < s) (hsy : s = radiusTime y/16) :
      physicalHeatCumulant μ hs (fun _ : I => V) = tensor μ V y := by subst s; rfl
  funext z
  rw [sent,← hm.integral_comp',← hu (add_pos ht (peeling x)) he,physicalHeatCumulant_resmooth μ ht (peeling x)
    hM _ h.meas hb]
  apply integral_congr_ae
  filter_upwards with p
  refine congrArg (· * tensor μ V x (e p)) ?_
  unfold channel
  rw [Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.prod_bool,mul_comm]
  rfl

theorem residual_sent (μ : Measure Z) [IsProbabilityMeasure μ]
    (h : Limited (fun _ : Fin 2 => V)) (b : ℝ)
    (ht : 0 < t) (he : t+radiusTime x/16 = radiusTime y/16) :
    sent t (residualPair μ V x b) = residualPair μ V y b := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  funext z
  have hc : Continuous (channel t z) :=
    channel_second ht z
  have hi : Integrable (fun y => channel t z y * tensor μ V x y) volume :=
    (hc.mul (h.cont μ (peeling x))).integrable_of_hasCompactSupport
      (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hj := (hc.mul (smear_cont x)).integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  change _ = tensor μ V y z - (b:ℂ)*smear y z
  rw [← tensor_sent μ h ht he,← smear_sent ht he]
  simp only [sent,residualPair,mul_sub,mul_left_comm _ (b:ℂ)]
  rw [integral_sub hi (hj.const_mul _),integral_const_mul]

theorem smear_budget (x : ℝ) : (∫ z, ‖smear (I := Fin 2) x z‖) ≤ 1 := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hi := (common_cont (I := Fin 2) x).norm.integrable_of_hasCompactSupport
    (μ := (volume : Measure (Ends (Fin 2))).prod volume)
    (HasCompactSupport.of_compactSpace _)
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    hi.integral_prod_left (.of_forall fun z => norm_integral_le_integral_norm
      (common x z))).trans ?_
  rw [integral_integral_swap hi]
  have hu (u) : (∫ z : Ends (Fin 2), ‖common x z u‖) = 1 := by
    let f (_ : Fin 2 × Bool) (v : UnitTorus) := ‖torusHeatKernel 1 (radiusTime x/16) (v,u)‖
    simp only [common,norm_prod]
    rw [integral_fintype_prod_eq_prod _ f]
    simp only [f,leg_mass (peeling x),Finset.prod_const_one]
  simp only [hu,integral_const,measureReal_univ_eq_one,one_smul,le_refl]

end Critical.Shield.Alarm.Mass.Force.PairHeat
