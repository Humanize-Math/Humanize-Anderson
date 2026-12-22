import Critical.MeanTrack
import Critical.PairPrefixMove

/-! Recover the variance at a later observation from a charge on the
same trajectory. The integral of the two-slot tensor is unchanged by
the extra heat on the earlier field. -/
noncomputable section
namespace Critical.Shield.Alarm.OffBall.Source.Scan.Track
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Seed Modes Method Readout Mass Set
open scoped FixedMass InnerProductSpace Topology
local instance paperChargeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 850000

variable {β : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier} {q : Seed.Plan β} {m : Method q.setup} {L B : ℝ}
  {scope : Course (Space Ω) m → Prop} {v : Visit (law P : Measure (Space Ω)) scope}
  {n i j : ℕ} {a b c d x y u e K H z₁ γ : ℝ}
local notation "μ₀" => (law P : Measure (Space Ω))
local notation "N" => v.p.i.length

variable {r : Track v}

open Force
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2

theorem charge_inputs_at {V D : Space Ω → UnitTorusOperator}
    {a : RealAxis.HeatSymbol} (h : Inputs V D a x) (t : ℝ) :
    Inputs V (fun z => V z * connector a t * V z) a t := by
  obtain ⟨C,hC⟩ := h.field.bound
  have hs := h.symm
  refine ⟨h.field,⟨?_,⟨|C| * ‖connector a t‖ * |C|,?_⟩,?_⟩,h.measurable,hs,fun _ => rfl⟩
  · exact measurable_operator_apply_random V h.measurable
      ((connector a t).measurable.comp (h.measurable _))
  · intro z
    have hc := (hC z).trans (le_abs_self C)
    exact (norm_mul_le _ _).trans (mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _)))
      hc (norm_nonneg _) (by positivity))
  · intro z
    simp only [ContinuousLinearMap.mul_apply,hs,connector_symm]

theorem charge_range_bound {V D U E : Space Ω → UnitTorusOperator}
    {a : RealAxis.HeatSymbol} (h : Inputs V D a x) (g : Inputs U E a y) (t : ℝ) :
    |PairHeat.charge μ₀ V - PairHeat.charge μ₀ U| ≤ rangeAt μ₀ V U 2 t := by
  letI : BorelSpace (Ends (Fin 2)) := ends_borel
  have hc := PairHeat.pair_cont μ₀ (PairHeat.limited h) t
  have hd := PairHeat.pair_cont μ₀ (PairHeat.limited g) t
  have hi := hc.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  have hj := hd.integrable_of_hasCompactSupport (μ := volume) (HasCompactSupport.of_compactSpace _)
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,
    ← PairHeat.pair_mass μ₀ (charge_inputs_at h t),
    ← PairHeat.pair_mass μ₀ (charge_inputs_at g t),← integral_sub hi hj]
  exact norm_integral_le_integral_norm _

end Critical.Shield.Alarm.OffBall.Source.Scan.Track
