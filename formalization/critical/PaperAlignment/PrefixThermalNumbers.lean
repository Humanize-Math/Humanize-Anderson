import PaperAlignment.PrefixThermalExact
import Critical.PairSourceNumbers

/-! Control of the two-slot source by the first three ordinary anchored profiles at equal heat times. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force.Mean.PairPath
open Function MeasureTheory PAM4D FixedMass ShortTest Filter Method Seed Set OffBall Modes
open scoped FixedMass ComplexConjugate InnerProductSpace Classical Topology ENNReal
local instance widthNumbersFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance widthNumbersProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 1600000

variable [ζ₀ : PrefixWidth]
local notation "σₕ" => ζ₀.σ

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x y : ℝ} {n : ℕ}


def fullCost_σ (μ : Measure Ω) (V : Ω → UnitTorusOperator) (x : ℝ) (e : Order n) :=
  rawCost (n := n) x (curve_σ μ V e x)

theorem profile_eq_σ (hs : Stationary_σ μ V x)
    (hl : Limited (fun _ : Fin n => V)) (e : Order n) :
    physicalArityProfile μ (short_time x) V (Real.exp x) 8 n =
      ENNReal.ofReal (fullCost_σ μ V x e) := by
  have hc : Continuous (curve_σ μ V e x) :=
    (hl.cont μ (short_time x)).comp (Segment.site_cont e)
  exact physicalHeatCumulant_aritySpatialScale_mul_anchoredNorm_eq μ (short_time x)
    (Real.exp_pos _) n _ e hl.meas (station_σ hs)
    (((uvScaledExteriorWeight_continuous (Real.exp x) 8 1).mul hc.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

theorem pair_source_σ :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {V D : Ω → UnitTorusOperator} {a : RealAxis.HeatSymbol} {x : ℝ}
      {G : KineticMatrix} (hG : matrixCube G (1/8)), a = matrixHeat G hG →
      Real.exp x ≤ 1 → 2*Real.pi*Real.exp x ≤ 1 →
      Inputs V D a x → Preserves V → Stationary_σ μ V x →
      rawCost (n := 2) x (relativeSource_σ μ V D x coarseCovarianceOrder) ≤
        C*(fullCost_σ μ V x tripleOrder + 2*(fullCost_σ μ V x physicalMeanEndpointOrder *
          fullCost_σ μ V x coarseCovarianceOrder)) := by
  obtain ⟨C,hC,h⟩ := source_hierarchy_σ
  refine ⟨C*2,by positivity,?_⟩
  intro Ω _ μ _ V D a x G hG ha hx hπ hi hr hs
  have hh := h hG ha hx hπ hi hr hs coarseCovarianceOrder
  have hp {n : ℕ} (e : Order n) : 0 ≤ fullCost_σ μ V x e :=
    raw_nonneg (n := n) x (curve_σ μ V e x)
  rw [slots_two,profile_eq_σ hs (input_limited hi 3) tripleOrder,
    profile_eq_σ hs (input_limited hi 2) coarseCovarianceOrder,
    profile_eq_σ hs (input_limited hi 1) physicalMeanEndpointOrder] at hh
  have h₁ := hp physicalMeanEndpointOrder
  have h₂ := hp coarseCovarianceOrder
  have h₃ := hp tripleOrder
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C*2),
    ENNReal.ofReal_add h₃ (by positivity),ENNReal.ofReal_mul hC,
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul h₁]
  simpa only [ENNReal.ofReal_ofNat,mul_assoc] using hh

end Critical.Shield.Alarm.Mass.Force.Mean.PairPath
