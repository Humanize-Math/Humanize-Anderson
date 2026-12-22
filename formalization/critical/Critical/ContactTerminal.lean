import Critical.ContactUniform
import Critical.OuterBounds

/-! Put the original physical operator in the very same clock corridor
as the upper vertices. This comparison holds on the original sample
space and is independent of every insertion decision. -/
noncomputable section
namespace Critical.Trajectory.Chart
open PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (u : ℝ) (q : Chart) {β B K : ℝ} (s : Seed.Plan β) (m : Method s.setup)

def terminal (i : Cutoff) (c : ℝ) (hi : Record.Corridor i.length i)
    (hc : |c| ≤ 2*Real.exp (2*i.length)) : Record.Point i.length 2 where
  i := i
  c := c
  G := 1
  symm j k := by simp [Matrix.one_apply,eq_comm]
  cube _ _ _ := by norm_num
  size := hi
  mass := hc

theorem terminal_inverse (i : Cutoff) (c : ℝ) (hi : Record.Corridor i.length i)
    (hc : |c| ≤ 2*Real.exp (2*i.length)) :
    inverse φ W i c =ᵐ[(P : Measure Ω)] RecordContour.original (terminal i c hi hc) φ W := by
  let p := terminal i c hi hc
  have hd : p.kinetic.D = torusFreeGenerator 1 := Outer.scalarD φ W i
  have he (f : FieldSample) :
      p.operator f = fixedMassOperator 1 i.strength i.ε (c-1) f := by
    refine LinearMap.ext fun v => ?_
    rw [p.operator_apply,hd,fixedMassOperator_apply,Complex.ofReal_one,sub_self,zero_smul,add_zero]
    rfl
  filter_upwards [inverse_valid φ W i c,p.original_inverse φ W] with ω ho hp
  rw [he] at hp
  exact ho.unique hp

theorem physical_box :
    ∀ᶠ i in Cutoff.approach u, ∀ c : ℝ,
      |c-1| < (Outer.threshold φ + 1)*(coupling i.strength i.ε)^2/i.ε^2 →
      |c| ≤ 2*Real.exp (2*i.length) := by
  have h : ∀ᶠ g : ℝ in 𝓝[>] 0, (Outer.threshold φ+1)*g^2 ≤ 1 := by
    have hc : Continuous (fun g : ℝ => (Outer.threshold φ+1)*g^2) := by fun_prop
    exact (hc.continuousWithinAt.eventually (ge_mem_nhds (by norm_num)))
  filter_upwards [terminal_small_coupling (u := u) h] with i hi
  intro c hc
  have he := div_le_div_of_nonneg_right hi (sq_nonneg i.ε)
  rw [Seed.inv_sq] at he
  have ht := abs_add_le (c-1) 1
  rw [sub_add_cancel,abs_one] at ht
  linarith only [he,hc,ht,Real.add_one_le_exp (2*i.length),i.length_pos]

end Critical.Trajectory.Chart
