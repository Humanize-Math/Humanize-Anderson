import Critical.TransitAlign

noncomputable section
namespace Critical.Trajectory.Chart
open Set PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal Interval
local instance transitBracketInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 460000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (q : Chart) (d : LocalPlan (q.rate/2)) (B : ℝ)
  (s : Seed.Plan d.s.β) (m : Method s.setup)

namespace Match
variable {F : ℝ → ℝ} {D y c u x : ℝ}

theorem forward_mem (hne : F c ≠ y) (hu : 0 ≤ (F c-y)*(u-c))
    (hx : 0 ≤ (F c-y)*(x-c)) (h : |x-c| ≤ |u-c|) : x ∈ uIcc c u := by
  rcases lt_or_gt_of_ne hne with hh | hh
  · have he := sub_neg.mpr hh
    have hu' : u-c ≤ 0 := nonpos_of_mul_nonneg_right hu he
    have hx' : x-c ≤ 0 := nonpos_of_mul_nonneg_right hx he
    rw [abs_of_nonpos hx',abs_of_nonpos hu'] at h
    exact mem_uIcc_of_ge (by linarith only [h]) (sub_nonpos.mp hx')
  have he := sub_pos.mpr hh
  have hu' : 0 ≤ u-c := nonneg_of_mul_nonneg_right hu he
  have hx' : 0 ≤ x-c := nonneg_of_mul_nonneg_right hx he
  rw [abs_of_nonneg hx',abs_of_nonneg hu'] at h
  exact mem_uIcc_of_le (sub_nonneg.mp hx') (by linarith only [h])

theorem bracket (hc : |c| ≤ D) (hu : |u| ≤ D)
    (h : ContinuousOn F (uIcc c u)) (hf : 0 ≤ (F c-y)*(u-c)) (hy : y ∈ uIcc (F c) (F u)) :
    shoot F D y c ∈ uIcc c u ∧ F (shoot F D y c) = y := by
  by_cases he : F c = y
  · have hp : First F D y c c :=
      ⟨⟨⟨hc,he⟩,by simp⟩,fun z _ => by simpa only [sub_self,abs_zero] using abs_nonneg (z-c)⟩
    have hh := first (show ∃ x, First F D y c x from ⟨c,hp⟩)
    have hl := hh.2 c hp.1
    rw [sub_self,abs_zero,abs_nonpos_iff,sub_eq_zero] at hl
    exact ⟨by rw [hl]; exact left_mem_uIcc,hh.1.1.2⟩
  let S := uIcc c u ∩ F ⁻¹' {y}
  have hs : IsCompact S := isCompact_uIcc.of_isClosed_subset
    (h.preimage_isClosed_of_isClosed isCompact_uIcc.isClosed isClosed_singleton) inter_subset_left
  obtain ⟨x,hx,hx'⟩ := intermediate_value_uIcc h hy
  obtain ⟨z,hz,hz'⟩ := hs.exists_isMinOn (show S.Nonempty from ⟨x,hx,hx'⟩)
    (by fun_prop : ContinuousOn (fun a : ℝ => |a-c|) S)
  have hc' : |z| ≤ D := abs_le.mpr (uIcc_subset_Icc (abs_le.mp hc) (abs_le.mp hu) hz.1)
  have hg : 0 ≤ (F c-y)*(z-c) := by
    rcases le_total c u with hh | hh
    · have h₀ := hz.1
      rw [uIcc_of_le hh] at h₀
      rcases hh.eq_or_lt with rfl | hv
      · rw [show z = c from le_antisymm h₀.2 h₀.1,sub_self,mul_zero]
      exact mul_nonneg (nonneg_of_mul_nonneg_left hf (sub_pos.mpr hv)) (sub_nonneg.mpr h₀.1)
    have h₀ := hz.1
    rw [uIcc_of_ge hh] at h₀
    rcases hh.eq_or_lt with rfl | hv
    · rw [show z = u from le_antisymm h₀.2 h₀.1,sub_self,mul_zero]
    exact mul_nonneg_of_nonpos_of_nonpos (nonpos_of_mul_nonneg_left hf (sub_neg.mpr hv))
      (sub_nonpos.mpr h₀.2)
  have hr : First F D y c z := by
    refine ⟨⟨⟨hc',hz.2⟩,hg⟩,fun v hv => ?_⟩
    by_cases hw : |v-c| ≤ |z-c|
    · exact hz' (show v ∈ S from ⟨uIcc_subset_uIcc_left hz.1 (forward_mem he hg hv.2 hw),hv.1.2⟩)
    exact le_of_not_ge hw
  have hh := first (show ∃ x, First F D y c x from ⟨z,hr⟩)
  exact ⟨uIcc_subset_uIcc_left hz.1 (forward_mem he hg hh.1.2 (hh.2 z hr.1)),hh.1.1.2⟩

end Match
end Critical.Trajectory.Chart
