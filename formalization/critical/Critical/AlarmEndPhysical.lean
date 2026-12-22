import Critical.AlarmEndPin
import Critical.AlarmForcePath

/-! The half-time Gaussian bound and the translation law come from
the physical heat kernel and from the original tape distribution. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set Function Seed Method Modes
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance endPhysicalFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance endPhysicalProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 850000

theorem heat_bound (κ : ℝ) : ∃ A, ∀ {x : ℝ}, Real.exp x ≤ 1 → HeatBound x κ A := by
  obtain ⟨B,hB,hb⟩ := exists_unitTorusHeat_gaussian_bound
  refine ⟨1+256*B*Real.exp ((9*κ)^2),?_⟩
  intro x hx
  let w := Real.exp x
  have hw : 0 < w := Real.exp_pos _
  have ht : w^2/16 ≤ 1 := by
    have hu := pow_le_one₀ hw.le hx (n := 2)
    linarith
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  intro p y
  rw [torusHeatKernel,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ compactTorusHeat4 1 (radiusTime x/16) (p-y) from
    periodHeat4Real_nonneg _ _ _)]
  refine (hb (peeling x) ht (p-y)).trans ?_
  rw [dist_zero_right,← dist_eq_norm]
  have he : Real.exp (-(dist p y^2) / (8*(w^2/16))) ≤
      Real.exp ((9*κ)^2)*Real.exp (-(9*κ)*(dist p y/w)) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    rw [show -(dist p y^2) / (8*(w^2/16)) = -2*(dist p y/w)^2 by field_simp; ring]
    linarith only [sq_nonneg (dist p y/w),sq_nonneg (9*κ-dist p y/w),sq_nonneg (9*κ)]
  refine (mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ B * (w^2/16)⁻¹ ^ 2)).trans (le_trans (le_of_eq ?_)
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (le_add_of_nonneg_left zero_le_one) (by positivity)) (Real.exp_pos _).le))
  change B * (w^2 / 16)⁻¹ ^ 2 * _ =
    256*B*Real.exp ((9*κ)^2)/w^4 * _
  field_simp
  ring

theorem smear_shift {I : Type} [Fintype I] (x : ℝ) (z : Ends I) (a : UnitTorus) :
    smear x (fun i => z i+a) = smear x z := by
  rw [smear,← integral_add_right_eq_self (common x (fun i => z i+a)) a]
  apply integral_congr_ae
  filter_upwards with y
  simp only [common,torusHeatKernel,add_sub_add_right_eq_sub]

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (φ : UnitTorusMollifier) (i : Cutoff)
  {β N τ : ℝ} {s : Setup β}
  (m : Method s) (r : Mesh s N τ) (j : ℕ)

def Stationary {Z : Type} [MeasurableSpace Z] (μ : Measure Z) (V : Z → UnitTorusOperator)
    (x : ℝ) : Prop :=
  ∀ (n : ℕ) (a : UnitTorus) (z : Ends (Fin n)),
    tensor μ V x (fun i => z i+a) = tensor μ V x z

theorem tape_stationary {V : Space Ω → UnitTorusOperator}
    (T : Tape j → UnitTorusOperator) (hm : ∀ f, Measurable (fun u => T u f))
    (hv : ∀ z, V z = T (m.data W φ i r j z))
    (hc : ∀ a u f, T (move a u) (torusTranslationIsometry a f) =
      torusTranslationIsometry a (T u f)) (x : ℝ) :
    Stationary (supply P) V x := by
  intro n a z
  let D := m.data W φ i r j
  let ν := (supply P).map D
  let f (z : Ends (Fin n)) (u : Tape j) (l : Fin n) :=
    physicalHeatSmoothedKernel (peeling x) (T u) (z (l,false),z (l,true))
  have hf (z : Ends (Fin n)) : Measurable (f z) :=
    measurable_pi_lambda _ fun l => (innerSL ℂ (physicalHeatVector (peeling x) (z (l,false)))).measurable.comp
      (hm (physicalHeatVector (peeling x) (z (l,true))))
  have pl : MeasurePreserving D (supply P) ν := ⟨m.data_measurable W φ i r j,rfl⟩
  have pr : MeasurePreserving (move a ∘ D) (supply P) ν := (tape_preserving W φ i m r j a).comp pl
  let y (l) := z l+a
  have he : f y ∘ (move a ∘ D) = f z ∘ D := by
    funext u l
    simp only [comp_apply,f,y,physicalHeatSmoothedKernel]
    rw [add_comm _ a,add_comm _ a,← physicalHeatVector_translate,← physicalHeatVector_translate,
      hc,(torusTranslationIsometry a).inner_map_map]
  have ht (w : Ends (Fin n)) : tensor (supply P) V x w =
      uvOrderedCumulant (supply P) (fun l u => f w (D u) l) := by
    simp only [tensor,physicalHeatCumulant,hv,f,D]
  rw [ht,ht]
  apply uvOrderedCumulant_eq_of_joint_law
  · intro l
    exact (measurable_pi_apply l).comp ((hf y).comp pl.measurable)
  · intro l
    exact (measurable_pi_apply l).comp ((hf z).comp pl.measurable)
  · change (supply P).map (f y ∘ D) = (supply P).map (f z ∘ D)
    rw [← he,← Measure.map_map (hf y) pl.measurable,← Measure.map_map (hf y) pr.measurable,
      pr.map_eq,pl.map_eq]

end Critical.Shield.Alarm.Mass.Force
