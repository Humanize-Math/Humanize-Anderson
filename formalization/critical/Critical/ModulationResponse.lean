import Critical.ModulationAtom

/-! The three differentiated wave vectors use the same noise.
No independence between the two Gaussian factors is used. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modResponseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modResponseTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 320000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
local notation "μ" => (P : Measure Ω)
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
variable {M N : Op} {f g : H} {A B C D r : ℝ} {X Y : Ω → Op}

open TwoLoop.Return
local notation "I" => Grid 4
variable (k : I)

variable (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) {δ : ℝ} (y : Contact Ω δ)
  {v a b d t p c γ : ℝ}

variable {Q : KineticMatrix} {U : Ω → H}
open Shield.Alarm ProbabilityTheory

theorem repeated (h : matrixCube Q (1/8)) (hi : i.ε * φ.radius < 1 / 2)
    (ht : 0 < t) (ha : A = amplitudeSq i t γ)
    (hv : LinearWave W U v) :
    Tested P (fun z => freeNoise φ W i γ z (U z))
      (Real.sqrt (noiseCost φ)*Real.sqrt A/t*v) := by
  have hn := noiseCost_nonneg φ
  have hp := hv.test.pos
  have ha₀ : 0 ≤ A := by rw [ha,amplitudeSq]; positivity
  have hx := hv.chaos.multiply (a := physical φ W i Q h) (φ := φ) rfl hi
    (hv.test.second hv.meas)
  have hm : Measurable (fun z => freeNoise φ W i γ z (U z)) :=
    measurable_operator_apply_random _ (free_meas φ W i γ) hv.meas
  refine tested_of_second (second_scale hx γ) hm (by positivity) ?_
  change γ^2*(noiseCost φ*v^2/i.ε^4) ≤ _
  rw [mul_pow,div_pow,mul_pow,Real.sq_sqrt hn,Real.sq_sqrt ha₀,ha,amplitudeSq]
  have hi' := i.positive
  apply le_of_eq
  field_simp
  ring

structure Waves (M : Op) (f : H) (T : Ω → Op) (r v : ℝ) : Prop where
  base : LinearWave W (fun z => T z f) v
  first : LinearWave W (fun z => bracket M (T z) f) (r*v)
  second : LinearWave W (fun z => double M (T z) f) (r^2*v)

variable {W φ i k}

theorem Waves.test (h : Waves W M f X r v) : TestedShifts P M f X r v :=
  ⟨h.base.test,h.first.test,h.second.test⟩

theorem Waves.multiply (h : Waves W (shift k) f X r v) (hq : matrixCube Q (1/8))
    (hi : i.ε * φ.radius < 1 / 2) (ht : 0 < t) (ha : A = amplitudeSq i t γ) :
    TestedShifts P (shift k) f (fun z => freeNoise φ W i γ z * X z)
      r (Real.sqrt (noiseCost φ)*Real.sqrt A/t*v) := by
  have he (z) (Y : Op) : bracket (shift k) (freeNoise φ W i γ z * Y) =
      freeNoise φ W i γ z * bracket (shift k) Y := by
    rw [bracket_mul,free_commutes,zero_mul,zero_add]
  constructor
  · exact repeated φ W i hq hi ht ha h.base
  · simp only [he]
    rw [mul_left_comm]
    exact repeated φ W i hq hi ht ha h.first
  · simp only [double,he]
    rw [mul_left_comm]
    exact repeated φ W i hq hi ht ha h.second

end Critical.Trajectory.FirstContact.Outer.Modulation
