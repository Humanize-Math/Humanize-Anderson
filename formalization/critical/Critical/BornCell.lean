import Critical.BornDensity
import Critical.AlarmMassSlices
import Critical.AlarmMassSparse

/-! A random insertion costs the mass of its input on the union of
the affected cells. The operator need not be diagonal on these cells. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Outer
open PAM4D FixedMass MeasureTheory Modes Stay Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance bornCellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 230000
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
  (i : Cutoff) (k : Grid 4)
local notation "μ" => (P : Measure Ω)
open TwoLoop.Return

local notation "I" => Grid 4
variable {Q : KineticMatrix} {τ N K a c : ℝ} {p : TwoLoop.Endpoint}
open Ward
namespace Density
local notation "ν" => (volume : Measure UnitTorus)
variable {W} {D : UnitTorus → Ω → ℝ} {T : Ω → UnitTorusOperator} {B : ℝ}

open Shield.Alarm Shield.Alarm.Mass Set
variable {w R : ℝ} (b : Seed.Cover w) (F : Fin b.n → Set Ω)

def cellWeight (C : ℝ) (x : UnitTorus) (z : Ω) : ℝ :=
  (F (b.label x)).indicator (fun _ => C^2) z

theorem cell_bounds (hm : ∀ u, Measurable (fun z => T z u)) (hn : ∀ z, ‖T z‖ ≤ B)
    (hz : ∀ z j, z ∉ F j → ∀ u, T z (slice b j u) = 0) :
    Bounds (cellWeight b F B) T := by
  refine ⟨hm,fun z f => ?_⟩
  let S := b.label ⁻¹' {j | z ∈ F j}
  have hs : MeasurableSet S := b.meas (Set.to_countable _).measurableSet
  let v := restrictedTorusL2 S hs f
  have he : ⇑v =ᵐ[ν] S.indicator f := by unfold v; exact MemLp.coeFn_toLp _
  have hx : T z f = T z v := by
    conv_lhs => rw [← slice_sum b f,map_sum]
    conv_rhs => rw [← slice_sum b v,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : z ∈ F j
    · congr 1
      apply Lp.ext
      filter_upwards [he,slice_ae b j f,slice_ae b j v] with y hy hf hv
      rw [hf,hv]
      by_cases h : y ∈ b.label ⁻¹' ({j} : Set (Fin b.n))
      · have ht : y ∈ S := by
          change z ∈ F (b.label y)
          rw [show b.label y = j from h]
          exact hj
        rw [indicator_of_mem h,indicator_of_mem h,hy,indicator_of_mem ht]
      · rw [indicator_of_not_mem h,indicator_of_not_mem h]
    · rw [hz z j hj,hz z j hj]
  rw [hx]
  refine (pow_le_pow_left₀ (norm_nonneg _) (((T z).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (hn z) (norm_nonneg v))) 2).trans_eq ?_
  rw [mul_pow,show ‖v‖^2 = ∫ y in S, ‖f y‖^2 from restrictedTorusL2_norm_sq hs f,
    ← integral_indicator hs,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : z ∈ F (b.label y)
  · rw [indicator_of_mem (show y ∈ S from h),cellWeight,indicator_of_mem h]
  · rw [indicator_of_not_mem (show y ∉ S from h),cellWeight,indicator_of_not_mem h,zero_mul,mul_zero]

end Density
end Critical.Trajectory.FirstContact.Outer
