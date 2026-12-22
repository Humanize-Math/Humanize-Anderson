import Critical.TangentThermalPreupdate

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance thermalPrelegInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Board
open Shot.Thermal Shot.Backheat



local notation "H" => UnitTorusL2
variable {r R κ D M E t : ℝ} {x : UnitTorus} {ht : 0 < t} {f g : H}

theorem LocalLeg.sub (hf : LocalLeg ht f x r κ D) (hg : LocalLeg ht g x r κ M) :
    LocalLeg ht (f-g) x r κ (D+M) := by
  obtain ⟨u,hu,hu'⟩ := hf
  obtain ⟨v,hv,hv'⟩ := hg
  exact ⟨u-v,by rw [map_sub];exact (norm_sub_le _ _).trans (add_le_add hu hv),
    by rw [map_sub,hu',hv']⟩

theorem LocalLeg.increase (hf : LocalLeg ht f x r κ D) (hd : D ≤ M) :
    LocalLeg ht f x r κ M := by
  obtain ⟨u,hu,hu'⟩ := hf
  exact ⟨u,hu.trans hd,hu'⟩

theorem LocalLeg.bound (hf : LocalLeg ht f x r κ D) (hr : 0 < r)
    (hu : r ≤ 1) (hk : 0 ≤ κ) : ‖f‖ ≤ D := by
  obtain ⟨u,hu',rfl⟩ := hf
  refine ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_of_le_one_left
    (norm_nonneg _) (torusFourierHeat_norm_le _ _))).trans (le_trans ?_ hu')
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [weight_eval (screeningDistanceWeight x r κ) u] with y hy
  rw [hy]
  refine le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr ?_)
  refine le_trans ?_ (screeningDistanceWeight_bounds x y hr hu hk).1
  positivity

theorem LocalLeg.enlarge (hf : LocalLeg ht f x r κ D)
    (hr : 0 < r) (hR : r ≤ R) (hu : R ≤ 1) (hk : 0 ≤ κ) :
    LocalLeg ht f x R (κ/12) (Real.exp (κ/12)*D) := by
  obtain ⟨u,hu',rfl⟩ := hf
  refine ⟨u,le_trans ?_ (mul_le_mul_of_nonneg_left hu' (Real.exp_pos _).le),rfl⟩
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [weight_eval (screeningDistanceWeight x R (κ/12)) u,
    weight_eval (screeningDistanceWeight x r κ) u] with y hy hz
  rw [hy,hz,←mul_assoc,←Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have h₀ := hr.trans_le hR
  refine (screeningDistanceWeight_bounds x y h₀ hu (show 0 ≤ κ/12 by positivity)).2.trans
    (le_trans ?_ (add_le_add le_rfl (screeningDistanceWeight_bounds x y hr (hR.trans hu) hk).1))
  have hl : 0 ≤ dist y x := dist_nonneg
  have hv := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right Real.pi_le_four hr.le).trans (mul_le_mul_of_nonneg_left
      hR (by norm_num))) (mul_nonneg hk hl)
  field_simp
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [hv]

theorem tight_local (hf : Tight ht x (2*R) M E f)
    (hr : 0 < R) (hu : R ≤ 1) (hk : 0 ≤ κ) :
    ∃ g, LocalLeg ht g x R κ (Real.exp (17*κ)*M) ∧ ‖f-g‖ ≤ E := by
  obtain ⟨u,hu',h₀,h₁⟩ := hf
  refine ⟨_,⟨u,?_,rfl⟩,h₁⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (Real.exp_pos _).le)
  refine norm_exponentialWeight_source_le _ (E:=testing (2*R) x) ?_ u ?_
  · intro y hy
    have hh : dist y x ≤ 2*R := hy
    refine (screeningDistanceWeight_bounds x y hr hu hk).2.trans ?_
    have he : 2*Real.pi*dist y x ≤ 2*4*(2*R) := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Real.pi_le_four
      (by norm_num : (0:ℝ) ≤ 2)) dist_nonneg).trans
      (mul_le_mul_of_nonneg_left hh (by norm_num))
    exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl he)
      (div_nonneg hk hr.le)).trans_eq (by field_simp; ring)
  · filter_upwards [hu'] with y hy
    exact fun hh => hy (not_le.mp hh)

end Gauge.Board
end Critical.Shield.Method.Vary
