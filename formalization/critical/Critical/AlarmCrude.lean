import Critical.AlarmPhysicalHistory
import FixedMass.CumulantCrudeGeometry
import FixedMass.CumulantLogCutoff

/-! From pointwise second moments and exponential mixing to the
anchored covariance estimate. The integration uses a logarithmic
diameter split in the three relative coordinates. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Modes Seed Filter
open scoped ENNReal FixedMass InnerProductSpace Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000

variable {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
  {V : Z → UnitTorusOperator} {t r L D γ : ℝ} {ht : 0 < t}

def slot {t : ℝ} (ht : 0 < t) (r : ℝ) (V : Z → UnitTorusOperator)
    (x y : UnitTorus) (z : Z) := (r:ℂ)^6 * physicalHeatSmoothedKernel ht (V z) (x,y)

def Rough (μ : Measure Z) (V : Z → UnitTorusOperator) {t : ℝ} (ht : 0 < t) (r A : ℝ) : Prop :=
  ∀ x y, eLpNorm (slot ht r V x y) 2 μ ≤ ENNReal.ofReal A

def Mixing (μ : Measure Z) (V : Z → UnitTorusOperator) {t : ℝ} (ht : 0 < t)
    (r D γ : ℝ) : Prop :=
  ∀ z : Fin 3 → UnitTorus, let y := Fin.cons 0 z ∘ coarseCovarianceOrder
    ‖uvOrderedCumulant μ (fun i : Fin 2 => slot ht r V (y (i,false)) (y (i,true)))‖ ≤
      D * Real.exp (-(γ * (uvVertexDiameter (Fin.cons 0 z) / r)))

omit [IsProbabilityMeasure μ] in
theorem slot_measurable (k : Kernel μ V ht) (r : ℝ) (x y : UnitTorus) :
    Measurable (slot ht r V x y) :=
  measurable_const.mul ((innerSL ℂ (physicalHeatVector ht x)).measurable.comp
    (k.meas (physicalHeatVector ht y)))


omit [IsProbabilityMeasure μ] in
theorem slot_cumulant (k : Kernel μ V ht) (r : ℝ) (z : Fin 3 → UnitTorus) :
    let y := Fin.cons 0 z ∘ coarseCovarianceOrder
    uvOrderedCumulant μ (fun i : Fin 2 => slot ht r V (y (i,false)) (y (i,true))) =
      ((r^(4*3):ℝ):ℂ)*k.relative z := by
  let y := Fin.cons 0 z ∘ coarseCovarianceOrder
  let X (i : Fin 2) (u : Z) := physicalHeatSmoothedKernel ht (V u) (y (i,false), y (i,true))
  change uvOrderedCumulant μ (fun i u => (r:ℂ)^6 * X i u) =
    ((r^(4*3):ℝ):ℂ)*uvOrderedCumulant μ X
  rw [uvOrderedCumulant_mul_slots,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ← pow_mul,Complex.ofReal_pow]

theorem crude {γ D A : ℝ} (hγ : 0 < γ) (hD : 0 ≤ D) (hA : 0 < A) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Z : Type} [MeasurableSpace Z] {μ : Measure Z} [IsProbabilityMeasure μ]
      {V : Z → UnitTorusOperator} {t r L : ℝ} {ht : 0 < t} (_ : Kernel μ V ht),
      0 < r → 1 ≤ L → Rough μ V ht r (2*roughThreshold A L p) → Mixing μ V ht r D γ →
      weighted_integral μ V ht r ≤ C * (1+Real.log L)^(2*p + 4*3+8) * L ^ (-1:ℝ) := by
  obtain ⟨B,hB,hIntegral⟩ := exists_weighted_cumulant_crude_integral_le hγ 3
  obtain ⟨C,hC,hCut⟩ := exists_cumulant_log_split_bound hγ hA
    (cumulantWeightSum_nonneg (Fin 2)) (mul_nonneg hB hD) 3 2 p
  refine ⟨C*A^2, by positivity, ?_⟩
  intro Z _ μ _ V t r L ht k hr hL hNear hFar
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  let d := r^(4*3)
  let c := 2*roughThreshold A L p
  have hd : 0 < d := pow_pos hr _
  have hc : 0 ≤ c := by
    have := Real.log_nonneg hL
    unfold c roughThreshold
    positivity
  obtain ⟨T,hT,hCutT⟩ := hCut hL
  have hi := hIntegral hr hT (mul_nonneg (cumulantWeightSum_nonneg (Fin 2)) (sq_nonneg c))
    hD (fun z => (d:ℂ)*k.relative z) (measurable_const.mul k.measurable)
    (by
      intro z
      dsimp only [d]
      rw [← slot_cumulant k r z]
      let y := Fin.cons 0 z ∘ coarseCovarianceOrder
      let Y (j : Fin 2) := slot ht r V (y (j,false)) (y (j,true))
      have hY (j : Fin 2) : Measurable (Y j) := slot_measurable k r _ _
      have hY₂ (j : Fin 2) : eLpNorm (Y j) 2 μ ≤ ENNReal.ofReal c := hNear _ _
      have h := norm_uvOrderedCumulant_le_of_slotLpBounds Y hY (fun _ => c) (fun _ => hc)
        (by simpa using hY₂)
      simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h)
    (by
      intro z
      dsimp only [d]
      rw [← slot_cumulant k r z]
      exact hFar z)
  simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg hd.le] at hi
  have he : (∫ z, uvScaledExteriorWeight r 8 z * (d * ‖k.relative z‖)) =
      d * (∫ z, uvScaledExteriorWeight r 8 z * ‖k.relative z‖) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun z ↦ mul_left_comm (uvScaledExteriorWeight r 8 z) d ‖k.relative z‖)
  rw [he] at hi
  refine ((le_of_mul_le_mul_left hi hd).trans hCutT).trans_eq ?_
  rw [mul_pow,← Real.rpow_mul_natCast hL₀.le, show (-1/2:ℝ)*(↑(2:ℕ):ℝ) = -1 by norm_num]
  ring

end Critical.Shield.Alarm

