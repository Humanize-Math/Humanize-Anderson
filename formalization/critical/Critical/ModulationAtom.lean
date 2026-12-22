import Critical.ModulationNoise
import Critical.ModulationGreen

/-! A translated multiplier of the original sample is simultaneously
a first-chaos vector and a family of complex linear white-noise tests. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modAtomFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modAtomTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {l : I} {w : I → ℝ} {U : Ω → H}

structure LinearWave (V : Ω → H) (A : ℝ) : Prop where
  meas : Measurable V
  test : Tested P V A
  chaos : ClosedChaos W V
  linear : ∀ j, LinearTest W (fun z => (torusOperatorFourierBasis 1).repr (V z) j)
  coeff : ∀ j, Measurable (fun z => (torusOperatorFourierBasis 1).repr (V z) j)

theorem atom (h : Translated M l w) (hm : ‖M‖ ≤ A)
    (hi : i.ε * φ.radius < 1 / 2) (γ : ℝ) :
    LinearWave W (fun z => M (freeNoise φ W i γ z (torusOperatorMode 1 k)))
      (A*Real.sqrt (γ^2*(energyPrice φ/i.ε^4))) := by
  have he (j) (z : Ω) : (torusOperatorFourierBasis 1).repr
      (M (freeNoise φ W i γ z (torusOperatorMode 1 k))) (l+j) =
      (w j:ℂ)*((γ:ℂ)*ξ φ W i (j-k) z) := by
    rw [h _ _,freeNoise,ContinuousLinearMap.smul_apply,map_smul,lp.coeFn_smul,Pi.smul_apply,
      smul_eq_mul,HilbertBasis.repr_apply_apply,torusOperatorFourierBasis_apply,ξ_entry]
  have hs (j : I) : ∃ n, j=l+n := ⟨j-l,by abel⟩
  refine ⟨M.continuous.measurable.comp (free_meas φ W i γ _),
    (free_test k φ W i hi γ).image ((norm_nonneg _).trans hm)
      (fun z => M.le_of_opNorm_le hm _),?_,?_,?_⟩
  · intro j
    obtain ⟨n,rfl⟩ := hs j
    simp_rw [he n]
    exact ((mode_closed φ W i (n-k)).smul _).smul _
  · intro j
    obtain ⟨n,rfl⟩ := hs j
    simp_rw [he n]
    exact ((mode_test φ W i (n-k)).mul _).mul _
  intro j
  obtain ⟨n,rfl⟩ := hs j
  simp_rw [he n]
  exact measurable_const.mul (measurable_const.mul (ξ_measurable φ W i (n-k)))

theorem LinearWave.reprice {W : WhiteNoiseLaw (volume : Measure UnitTorus) μ}
    (h : LinearWave W U A) (ha : A ≤ B) : LinearWave W U B :=
  ⟨h.meas,h.test.mono ha,h.chaos,h.linear,h.coeff⟩

end Critical.Trajectory.FirstContact.Outer.Modulation
