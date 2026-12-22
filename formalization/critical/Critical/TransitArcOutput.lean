import Critical.TransitArcIsoOrder

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set
open scoped FixedMass NNReal InnerProductSpace
local instance arcProjectedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def output (u : Cubes n) : E₀ → E₀ :=
  restrictedTorusL2 _ (measurableSet_unitCoarseGridSource n u)

theorem output_ae (f : E₀) : ⇑(output u f) =ᵐ[μ] (S₀).indicator f :=
  by unfold output; exact MemLp.coeFn_toLp _

theorem output_inner (f g : E₀) :
    ⟪output u f,output u g⟫_ℂ = ⟪output u f,g⟫_ℂ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [output_ae u f,output_ae u g] with x hf hg
  by_cases hh : x ∈ S₀ <;> simp [hf,hg,hh]

theorem output_sub (f g : E₀) : output u (f-g) = output u f-output u g := by
  apply Lp.ext
  filter_upwards [output_ae u (f-g),output_ae u f,output_ae u g,Lp.coeFn_sub f g,
    Lp.coeFn_sub (output u f) (output u g)] with z hz hf hg he hi
  rw [hz,hi,Pi.sub_apply,hf,hg]
  by_cases hh : z ∈ S₀
  · rw [indicator_of_mem hh,indicator_of_mem hh,indicator_of_mem hh]
    exact he
  rw [indicator_of_not_mem hh,indicator_of_not_mem hh,indicator_of_not_mem hh,sub_zero]

theorem output_smul (a : ℂ) (f : E₀) : output u (a • f) = a • output u f := by
  apply Lp.ext
  filter_upwards [output_ae u (a • f),output_ae u f,Lp.coeFn_smul a f,
    Lp.coeFn_smul a (output u f)] with z hz hf he hi
  rw [hz,hi,Pi.smul_apply,hf]
  by_cases hh : z ∈ S₀
  · rw [indicator_of_mem hh,indicator_of_mem hh]
    exact he
  rw [indicator_of_not_mem hh,indicator_of_not_mem hh,smul_zero]

theorem output_cont : Continuous (output u) := by
  refine LipschitzWith.continuous (K := 1) (LipschitzWith.of_dist_le_mul fun f g => ?_)
  rw [dist_eq_norm,dist_eq_norm,← output_sub,NNReal.coe_one,one_mul]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [output_ae u (f-g)] with x he
  by_cases hx : x ∈ S₀ <;> simp [he,hx]

theorem output_energy (hn : 0 < n) (f : E₀) :
    ∑ i : Cubes n, ‖output i f‖^2 = ‖f‖^2 := by
  classical
  have he (i : Cubes n) : ‖output i f‖^2 =
      ∫ x, (unitCoarseGridSource n i).indicator (fun z => ‖f z‖^2) x ∂μ := by
    rw [integral_indicator (measurableSet_unitCoarseGridSource _ _)]
    exact restrictedTorusL2_norm_sq _ f
  simp_rw [he]
  have hi := (Lp.memLp f).norm.integrable_sq
  rw [← integral_finset_sum _ (fun i _ => hi.indicator (measurableSet_unitCoarseGridSource n i)),
    ← complexL2_integral_norm_sq]
  apply integral_congr_ae
  filter_upwards with x
  obtain ⟨i,hi⟩ := (unitCoarseGrid_partition hn).2 x
  rw [Finset.sum_eq_single i]
  · rw [indicator_of_mem hi]
  · intro j _ hj
    rw [indicator_of_not_mem (Set.disjoint_left.mp ((unitCoarseGrid_partition hn).1 hj.symm) hi)]
  · simp

end Gauge.Strip
end Critical.Shield.Method.Vary
