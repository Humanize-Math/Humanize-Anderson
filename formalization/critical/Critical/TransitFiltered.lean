import Critical.TransitUnblur

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitFilteredInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
variable {Y : Type} [MeasurableSpace Y] {δ : ℝ}
  (a b : Contact Y δ) (z : Y)


variable {τ σ t n M E : ℝ} {hτ : 0 < τ} {u : UnitTorusL2}

theorem Prefilter.norm_input (h : Prefilter hτ M E u) : ‖u‖ ≤ M+E := by
  obtain ⟨v,hv,he⟩ := h
  refine (norm_le_norm_add_norm_sub' _ _).trans (add_le_add ?_ he)
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (torusFourierHeat_norm_le _ _))).trans hv

namespace Sparse

theorem heat_preimage (hs : 0 < σ) (h : τ < σ)
    (x : UnitTorus) (hC : ‖physicalHeatVector (L := 1) (sub_pos.mpr h) x‖ ≤ M) :
    Prefilter hτ M 0 (physicalHeatVector hs x) := by
  refine ⟨_,hC,?_⟩
  rw [physicalHeatVector_add hτ (sub_pos.mpr h)]
  have he : physicalHeatVector hs x =
      physicalHeatVector (add_pos hτ (sub_pos.mpr h)) x := by congr 1; ring
  rw [← he, sub_self,norm_zero]

theorem filtered_pair {T S : UnitTorusOperator}
    (hs : S = T ∨ S = T.adjoint) (hu : Prefilter hτ M E u)
    {f : UnitTorusL2} (hf : Prefilter hτ M E f) :
    ‖⟪f,S u⟫_ℂ‖ ≤ Real.sqrt (energy hτ T) * M^2 + ‖T‖ * (E*(2*M+E)) := by
  rcases hs with rfl | rfl
  · exact hf.bound hu _
  rw [ContinuousLinearMap.adjoint_inner_right,← inner_conj_symm, RCLike.norm_conj]
  exact hu.bound hf _

def readingCost (hτ : 0 < τ) (n M E : ℝ) (T : UnitTorusOperator) :=
  Real.sqrt (energy hτ T) * M^2 +
    ‖T‖ * (E*(2*M+E) + 4*Real.exp (-(n^2)/3200)*M*(M+E))

theorem filtered_blur {T S : UnitTorusOperator} (ht : 0 < t) (hn : 0 < n)
    (hs : S = T ∨ S = T.adjoint) (hu : Prefilter hτ M E u)
    (hd : τ < t/n^2)
    (hM : ∀ x : UnitTorus,
      ‖physicalHeatVector (sub_pos.mpr hd) x‖ ≤ M ∧
      ‖physicalHeatVector (mul_pos (by norm_num : (0:ℝ) < 2)
        (div_pos ht (sq_pos_of_pos hn))) x‖ ≤ M) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), ‖Sync.heat ht hn (S u) x‖ ≤
      readingCost hτ n M E T := by
  have hu' := hu
  obtain ⟨_,_,he⟩ := hu'
  have he₀ := (norm_nonneg _).trans he
  have hs₀ : ‖S‖ = ‖T‖ := by rcases hs with rfl | rfl <;> simp
  filter_upwards [remove_cut ht hn (S u)] with x hx
  have hf := heat_preimage (hτ := hτ) (div_pos ht (sq_pos_of_pos hn)) hd x (hM x).1
  have hc := filtered_pair hs hu (hf.mono le_rfl he₀)
  have hv := (S.le_opNorm u).trans (mul_le_mul_of_nonneg_left hu.norm_input (norm_nonneg _))
  rw [hs₀] at hv
  have hm := (norm_nonneg _).trans (hM x).2
  refine (hx.trans (add_le_add hc (mul_le_mul
    (mul_le_mul_of_nonneg_left (hM x).2 (by positivity)) hv (norm_nonneg _)
      (by positivity)))).trans_eq ?_
  unfold readingCost
  ring

end Sparse

end Gauge.Shot
end Critical.Shield.Method.Vary
