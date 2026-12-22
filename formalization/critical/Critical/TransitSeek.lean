import Critical.TransitBracket

noncomputable section
namespace Critical.Trajectory.Chart
open Set PAM4D FixedMass MeasureTheory Modes Readout Filter Topology FirstContact Shield
open scoped FixedMass NNReal Interval
local instance transitSeekInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 460000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  (φ : UnitTorusMollifier)
  (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))

  (q : Chart) (d : LocalPlan (q.rate/2)) (B : ℝ)
  (s : Seed.Plan d.s.β) (m : Method s.setup)

namespace MassSlope
variable {F : ℝ → ℝ} {r N α c u : ℝ}

/-- Integrating the relative error in the measured mass derivative. -/
theorem secant (h : MassSlope F r N α c u) (hr : 0 < r) (hN : 0 < N) :
    |F c - F u - (N/r)^(1/4:ℝ)*(u-c)| ≤ α * ((N/r)^(1/4:ℝ)*|u-c|) := by
  have he := (h.reading (X := signedMean r F c) (Y := signedMean r F u) (e := 0)
    hr hN (by simp) (by simp)).endmass
  let R := r^(1/4:ℝ)
  let J := (N/r)^(1/4:ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos hr _
  have hJ : 0 < J := Real.rpow_pos_of_pos (div_pos hN hr) _
  have hj : N^(1/4:ℝ) = R*J := by
    dsimp [R,J]
    rw [← Real.mul_rpow hr.le (div_nonneg hN.le hr.le),mul_div_cancel₀ _ hr.ne']
  change |(-R)*F u - -R*F c - N^(1/4:ℝ)*(u-c)| ≤ _ at he
  rw [hj,show -R*F u - -R*F c - R*J*(u-c) = R * (F c-F u-J*(u-c)) by ring,
    abs_mul R,abs_mul (R*J),abs_of_pos (mul_pos hR hJ),abs_of_pos hR,add_zero] at he
  apply le_of_mul_le_mul_left _ hR
  exact he.trans_eq (by change α * (R*J*|u-c|) = R*(α*(J*|u-c|));ring)

theorem exchange (h : MassSlope F r N α u c) : MassSlope F r N α c u := by
  obtain ⟨D,h₀,h₁⟩ := h.marked
  exact ⟨h.lip,D,h₀,by rwa [uIcc_comm c u]⟩

end MassSlope

namespace Match

variable {F : ℝ → ℝ} {r N α D y c t : ℝ}

theorem seek (hr : 0 < r) (hN : 0 < N) (ha : α ≤ 1/2) (ht : 0 ≤ t)
    (hb : |c|+t ≤ D) (hy : |F c-y| ≤ (N/r)^(1/4:ℝ)*t/2)
    (hl : MassSlope F r N α (c-t) c) (hu : MassSlope F r N α (c+t) c) :
    |shoot F D y c-c| ≤ t ∧ F (shoot F D y c) = y := by
  have hc : |c| ≤ D := by linarith only [hb,ht]
  have h₀ : 0 ≤ (N/r)^(1/4:ℝ)*t :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg hN.le hr.le) _) ht
  have h₁ := mul_le_mul_of_nonneg_right ha h₀
  obtain ⟨L,hL⟩ := hl.lip
  rcases le_total (F c) y with h | h
  · have hs := hl.secant hr hN
    rw [sub_sub_cancel,abs_of_nonneg ht] at hs
    have hu' : |c-t| ≤ D := (abs_sub c t).trans (by rwa [abs_of_nonneg ht])
    have hd := bracket hc hu' hL.continuous.continuousOn
      (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (by linarith only [ht]))
      (mem_uIcc_of_le h (by linarith only [h₁,(abs_le.mp hy).1,(abs_le.mp hs).1]))
    have hm := hd.1
    rw [uIcc_of_ge (sub_le_self c ht)] at hm
    exact ⟨abs_le.mpr ⟨by linarith only [hm.1],by linarith only [hm.2,ht]⟩,hd.2⟩
  have hs := hu.exchange.secant hr hN
  rw [add_sub_cancel_left,abs_of_nonneg ht] at hs
  have hu' : |c+t| ≤ D := (abs_add_le c t).trans (by rwa [abs_of_nonneg ht])
  have hd := bracket hc hu' hL.continuous.continuousOn
    (mul_nonneg (sub_nonneg.mpr h) (by linarith only [ht]))
    (mem_uIcc_of_ge (by linarith only [h₁,(abs_le.mp hy).2,(abs_le.mp hs).1]) h)
  have hm := hd.1
  rw [uIcc_of_le (le_add_of_nonneg_right ht)] at hm
  exact ⟨abs_le.mpr ⟨by linarith only [hm.1,ht],by linarith only [hm.2]⟩,hd.2⟩

end Match
end Critical.Trajectory.Chart
