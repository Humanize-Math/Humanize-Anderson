import Critical.TransitHeatQuietEdge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatFarSupportInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot Shot.Backheat

private theorem perturb_bound {u v f g : UnitTorusL2} {T : UnitTorusOperator} {D E : ℝ}
    (hu : ‖u‖ ≤ D) (hv : ‖v‖ ≤ D)
    (hf : ‖u-f‖ ≤ E) (hg : ‖v-g‖ ≤ E) (he : ⟪f,T g⟫_ℂ = 0) :
    ‖⟪u,T v⟫_ℂ‖ ≤ ‖T‖*(E*(2*D+E)) := by
  have heq : ⟪u,T v⟫_ℂ = ⟪u-f,T v⟫_ℂ + ⟪f,T (v-g)⟫_ℂ := by
    rw [inner_sub_left,map_sub,inner_sub_right,he]
    abel
  have hu' : ‖f‖ ≤ D+E := by
    have hh := (norm_sub_le u (u-f)).trans (add_le_add hu hf)
    rwa [sub_sub_cancel] at hh
  have hh : ∀ {w h : UnitTorusL2} {X Y : ℝ}, ‖w‖ ≤ X → ‖h‖ ≤ Y →
      ‖⟪w,T h⟫_ℂ‖ ≤ X*(‖T‖*Y) := fun hw hh =>
    (norm_inner_le_norm _ _).trans (mul_le_mul hw ((T.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hh (norm_nonneg _))) (norm_nonneg _)
      ((norm_nonneg _).trans hw))
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add (hh hf hv) (hh hu' hg)).trans_eq (by ring))

namespace Room

theorem away_action (h : s.Room w) {i : ℕ} (hj : j ≤ s.grid.k) (hi : i ≤ j) (z : ℕ → Ω)
    (v : Input) (V : ℕ → UnitTorusOperator) (ha : h.Follows z v V i j)
    {x y : UnitTorus} {R : ℝ} (hd : R+(R+Real.sqrt (s.grid.t j)/5) < dist x y)
    {u w : UnitTorusDomain} (hu : Screen.Supported u (testing R x))
    (hw : Screen.Supported w (testing R y)) :
    ⟪(u:UnitTorusL2),(V j-V i) (w:UnitTorusL2)⟫_ℂ = 0 := by
    have hv : Confined y R (w:UnitTorusL2) := by
      filter_upwards [hw] with r hr
      exact fun he => hr (fun h => not_le.mpr he h)
    rw [h.charges z v V ha hi le_rfl,ContinuousLinearMap.sum_apply,inner_sum]
    refine Finset.sum_eq_zero fun l hl => ?_
    have ht := Real.sqrt_le_sqrt (s.grid.increasing (Finset.mem_Ico.mp hl).2 hj)
    rw [L2.inner_def]
    apply integral_eq_zero_of_ae
    filter_upwards [hu,update_support s l (h.maskRate l z v (V l)) hv] with r hur hwr
    rw [Pi.zero_apply]
    by_cases hr : r ∈ testing R x
    · have h₀ : dist r x ≤ R := hr
      rw [hwr (by linarith only [ht,h₀,hd,dist_triangle x r y,dist_comm x r]),inner_zero_right]
    rw [hur hr,inner_zero_left]

theorem away_estimate (h : s.Room w) {i : ℕ} (hj : j ≤ s.grid.k) (hi : i ≤ j) (z : ℕ → Ω)
    (v : Input) (V : ℕ → UnitTorusOperator) (ha : h.Follows z v V i j)
    {x y : UnitTorus} {R D E : ℝ} (hd : R+(R+Real.sqrt (s.grid.t j)/5) < dist x y)
    {f g : UnitTorusL2} (hf : ‖f‖ ≤ D) (hg : ‖g‖ ≤ D)
    {u w : UnitTorusDomain} (hu : Screen.Supported u (testing R x))
    (hw : Screen.Supported w (testing R y)) (h₁ : ‖f-(u:UnitTorusL2)‖ ≤ E)
    (h₂ : ‖g-(w:UnitTorusL2)‖ ≤ E) :
    ‖⟪f,(V j-V i) g⟫_ℂ‖ ≤ ‖V j-V i‖*(E*(2*D+E)) :=
  perturb_bound hf hg h₁ h₂ ((h.away_action hj hi z v V ha hd hu hw))
end Room

end Gauge
end Critical.Shield.Method.Vary
