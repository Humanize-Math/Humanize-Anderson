import Critical.AlarmPairHeat
import Critical.AlarmPairKernel

/-! The diagonal coefficient stays fixed under additional heat.
Moving the operator while keeping the heat time fixed costs twice
the unprojected displacement in the endpoint integral. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.PairHeat
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Set
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance pairOriginalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance pairOriginalProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 670000

variable {Z : Type} [MeasurableSpace Z] {V U D E : Z → UnitTorusOperator}
  {a b : RealAxis.HeatSymbol} {μ : Measure Z} [IsProbabilityMeasure μ] {x y t : ℝ}
local notation "Y" => Ends (Fin 2)

theorem sent_mass (ht : 0 < t) {F : Y → ℂ} (h : Continuous F) :
    (∫ x, sent t F x) = ∫ y, F y := by
  letI : BorelSpace Y := ends_borel
  have hc : Continuous (fun z : Y × Y => channel t z.1 z.2 * F z.2) :=
    (channel_cont ht).mul (h.comp continuous_snd)
  have he (y : Y) : (∫ x, channel t x y) = 1 := by
    let f (i : Fin 2 × Bool) (x : UnitTorus) := torusHeatKernel 1 t (x,y i)
    unfold channel
    rw [integral_fintype_prod_eq_prod _ f]
    have hf (i) : (∫ x, f i x) = 1 := by
      simp only [f,torusHeatKernel]
      rw [integral_complex_ofReal,integral_sub_right_eq_self,compactTorusHeat4_mass _ ht,
        Complex.ofReal_one]
    simp only [hf,Finset.prod_const_one]
  unfold sent
  rw [integral_integral_swap (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simp only [integral_mul_const,he,one_mul]

theorem fresh_mass (μ : Measure Z) [IsProbabilityMeasure μ] (h : Inputs V D a x) (hxy : x ≤ y) :
    (∫ z, pair μ V y z) = (charge μ V:ℂ) := by
  rw [← pair_mass μ h]
  obtain hl | rfl := hxy.lt_or_eq
  · have hs := sub_pos.mpr (peeled_mono hl)
    have he : pair μ V y = sent (radiusTime y/16-radiusTime x/16) (pair μ V x) :=
      (tensor_sent μ (limited h) hs (sub_add_cancel _ _)).symm
    rw [he,sent_mass hs (pair_cont μ (limited h) x)]
  · rfl

theorem pair_int (μ : Measure Z) [IsProbabilityMeasure μ]
    (h : Limited (fun _ : Fin 2 => V)) (x : ℝ) : Integrable (pair μ V x) volume := by
  letI : BorelSpace Y := ends_borel
  exact (pair_cont μ h x).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem advance (μ : Measure Z) [IsProbabilityMeasure μ]
    (h : Inputs V D a y) (g : Inputs U E b x) (hxy : x ≤ y) :
    (∫ z, ‖cleared μ V y z‖) ≤ (∫ z, ‖cleared μ U y z‖) + 2*rangeAt μ V U 2 y := by
  letI : BorelSpace Y := ends_borel
  let d : ℂ := (charge μ V:ℂ) - (charge μ U:ℂ)
  have hi := (pair_int μ (limited h) y).sub (pair_int μ (limited g) y)
  have hj := (cleared_cont μ (limited g) y).norm.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hk := ((smear_cont (I := Fin 2) y).norm.integrable_of_hasCompactSupport
    (μ := volume) (HasCompactSupport.of_compactSpace _)).const_mul ‖d‖
  have hd : ‖d‖ ≤ rangeAt μ V U 2 y := by
    have he : d = ∫ z, pair μ V y z - pair μ U y z := by
      rw [integral_sub (pair_int μ (limited h) y) (pair_int μ (limited g) y),pair_mass μ h,
        fresh_mass μ g hxy]
    rw [he]
    exact norm_integral_le_integral_norm _
  have hx (z) : ‖cleared μ V y z‖ ≤ ‖cleared μ U y z‖ +
      (‖pair μ V y z - pair μ U y z‖ + ‖d‖*‖smear y z‖) := by
    have he : cleared μ V y z = cleared μ U y z +
        (pair μ V y z - pair μ U y z - d*smear y z) := by
      unfold cleared residualPair pair d
      ring
    rw [he,← norm_mul]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
  refine (integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _)
    (hj.add (hi.norm.add hk)) (.of_forall hx)).trans ?_
  rw [integral_add' hj (hi.norm.add hk),integral_add' hi.norm hk,integral_const_mul,
    two_mul]
  exact add_le_add le_rfl (add_le_add le_rfl
    ((mul_le_of_le_one_right (norm_nonneg _) (smear_budget y)).trans hd))

end Critical.Shield.Alarm.Mass.Force.PairHeat
