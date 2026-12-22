import Critical.TransitArcOutput

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set
open scoped FixedMass NNReal InnerProductSpace
local instance arcOutputWaveInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
namespace Gauge.Strip
open Alarm.OffBall
open scoped MeasureTheory ProbabilityTheory

local notation "μ" => (volume : Measure UnitTorus)


variable {n : ℕ} {w : ℝ} (u : Cubes n)
local notation "E₀" => UnitTorusL2
local notation "S₀" => unitCoarseGridSource n u


def componentSizes (n : ℕ) (f : E₀) : EuclideanSpace ℝ (Cubes n) :=
  (WithLp.equiv 2 _).symm fun i => ‖output i f‖

theorem component_norm (hn : 0 < n) (f : E₀) : ‖componentSizes n f‖ = ‖f‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2,← output_energy hn f]
  apply Finset.sum_congr rfl
  intro i _
  change ‖‖output i f‖‖^2 = _
  rw [Real.norm_of_nonneg (norm_nonneg _)]

theorem output_assemble (hn : 0 < n) {f g : E₀} {D : ℝ} (hd : 0 ≤ D)
    (h : ∀ i : Cubes n, ∃ a : ℂ, ‖a‖ = 1 ∧ ‖output i (a • f - g)‖ ≤ D) :
    |‖f‖-‖g‖| ≤ (n:ℝ)^2*D := by
  rw [← component_norm hn f,← component_norm hn g]
  refine (abs_norm_sub_norm_le ..).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [PiLp.norm_sq_eq_of_L2]
  have hi (i : Cubes n) : ‖(componentSizes n f - componentSizes n g) i‖ ≤ D := by
    obtain ⟨a,ha,hh⟩ := h i
    rw [output_sub,output_smul] at hh
    change ‖‖output i f‖ - ‖output i g‖‖ ≤ D
    rw [Real.norm_eq_abs]
    have he := (abs_norm_sub_norm_le ..).trans hh
    rwa [norm_smul,ha,one_mul] at he
  refine (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hi i) 2)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cubesize]
  ring

end Gauge.Strip
end Critical.Shield.Method.Vary
