import Critical.ModulationContact
import Critical.ModulationTranslate

/-! A Fourier test at any external frequency has the same energy
bound as the constant test, before taking its Green response. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer.Modulation
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance modNoiseFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance modNoiseTop : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

variable {V : Ω → H}

theorem Tested.second (h : Tested P V A) (hm : Measurable V) :
    Stay.Second μ V (A^2) := by
  obtain ⟨a,ha,hu⟩ := h
  have hv (z : Ω) : ‖V z‖^2 ≤ a z^2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hu z) _
  have hi : Integrable (fun z => ‖V z‖^2) μ := by
    refine ha.int.mono' (hm.norm.pow_const _).aestronglyMeasurable (.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hv z
  exact ⟨hi,(integral_mono hi ha.int hv).trans ha.bound⟩

theorem free_meas (γ : ℝ) (u : H) :
    Measurable (fun z => freeNoise φ W i γ z u) := by
  have hh : Continuous (fun f : FieldSample => torusMultiplication f) :=
    torusMultiplicationCLM.continuous
  exact ((continuous_const (y := (γ:ℂ))).smul (hh.clm_apply (continuous_const (y := u)))).measurable.comp
    (φ.measurable_sample W i.ε)

theorem free_commutes (γ : ℝ) (z : Ω) :
    bracket (shift k) (freeNoise φ W i γ z) = 0 := by
  rw [freeNoise,bracket,smul_mul_assoc,mul_smul_comm,← smul_sub,
    ← bracket,shift_commutes,smul_zero]

theorem free_mode (γ : ℝ) (z : Ω) :
    freeNoise φ W i γ z (torusOperatorMode 1 k) =
      shift k ((γ:ℂ) • noise φ W i z) := by
  have he := sub_eq_zero.mp (show freeNoise φ W i γ z * shift k -
    shift k * freeNoise φ W i γ z = 0 from free_commutes k φ W i γ z)
  have hh := DFunLike.congr_fun he (torusOperatorMode 1 0)
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,shift_apply,add_zero] at hh
  exact hh

theorem free_test (hi : i.ε * φ.radius < 1 / 2) (γ : ℝ) :
    Tested P (fun z => freeNoise φ W i γ z (torusOperatorMode 1 k))
      (Real.sqrt (γ^2*(energyPrice φ/i.ε^4))) := by
  let V := fun z => (γ:ℂ) • noise φ W i z
  have hm : Measurable V := free_meas φ W i γ oneMode
  have hb : 0 ≤ γ^2*(energyPrice φ/i.ε^4) := by unfold energyPrice; positivity
  have hx := tested_of_second (second_scale (noise_second φ W i hi) γ) hm (Real.sqrt_nonneg _)
    (Real.sq_sqrt hb).symm.le
  simp_rw [free_mode k φ W i]
  simpa only [one_mul] using hx.image (v := fun z => shift k (V z)) zero_le_one
    (fun z => (shift k).le_of_opNorm_le (shift_norm k) (V z))

end Critical.Trajectory.FirstContact.Outer.Modulation
