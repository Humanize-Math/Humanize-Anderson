import Critical.SpatialTotalSupport
import Critical.TangentFlowPulseMove
import Critical.AnnulusFrozenLimit

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialTotalSelectedInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


namespace Room
open Shot VaryMatrix
open Frozen.Reference (insertion slope)
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "hd₀" => (mul_pos (by norm_num : (0:ℝ) < 10) q.setup.pos)
local notation "decisionMatrix" => Frozen.fixed (hd₀) q.setup.small
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2


open Shot.Backheat
open scoped ContinuousMap
variable {x : UnitTorus} {R : ℝ} {f : UnitTorusDomain}


open Spatial.Gate
variable {i : ℕ} {u : UnitTorusL2} {C T D₀ M : ℝ} {z : ℕ → Ω}
local notation "μ" => (volume : Measure UnitTorus)
local notation "σ₀" => s.grid.t (i+1)
local notation "r₀" => Real.sqrt (σ₀)
local notation "r₁" => Real.sqrt τ
local notation "range₀" => m.C*(⌊A⌋₊:ℝ)*(r₁)

set_option Elab.async false
variable {θ : ℝ}


open Shot Alarm.OffBall
variable {Y : ℝ} (a : s.Account Y) {b : ℕ → Input} (g : ∀ i, s.Room (b i))
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

private theorem selected_inverse (hj : j < s.grid.k) (z : ℕ → Ω) :
    IsDomainInverse ((decisionMatrix).screened (-Real.log (r₁)) (h.frozenLayer j z))
       (h.selected hj z) := by
  have he := Frozen.Reference.inverse h hj z h.frozen_above
  have hx : Screen.corr (decisionMatrix) τ = (decisionMatrix).L (-Real.log (r₁)) := by
    simpa only [Real.sq_sqrt (s.grid.pos _).le] using
      (Screen.corr_radius (decisionMatrix) (Real.sqrt_pos.mpr (s.grid.pos (j+1))))
  rw [Local.op,hx] at he
  exact he

include a in
theorem moving_selected (hj : j < s.grid.k)
    (he : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0)) :
    Tendsto (fun n => (g n).selected hj z) atTop (𝓝 (h.selected hj z)) := by
  let T := τ/(δ₀)
  let M := q.setup.potential/s.startTime
  let C := T*(8*(1+M*T)+T)
  have hc := (h.frozenV_limit g a hj.le he).sub (tendsto_const_nhds (x:=h.frozenV j z))
  rw [sub_self] at hc
  have ht := (he.add hc.norm).const_mul C
  rw [norm_zero,add_zero,mul_zero] at ht
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
    (fun n => ?_) ht)
  rw [dist_eq_norm]
  have hd := (covers_dist a (g n) h z).trans (le_abs_self _)
  have hn := norm_nonneg ((g n).frozenV j z - h.frozenV j z)
  exact VaryMatrix.inverse_compare (d:=(g n).frozenStage j) (e:=h.frozenStage j)
    (z:=restore W z) (M:=M) (C:=T) (g n).cube h.cube
    ((g n).frozen_stage_principal j) (h.frozen_stage_principal j) (add_nonneg (abs_nonneg _) hn)
    (fun l k => ((g n).matrix_dist h l k).trans (hd.trans (le_add_of_nonneg_right hn)))
    (le_add_of_nonneg_left (abs_nonneg _)) (h.frozen_bounded hj.le _)
    (.inl rfl) ((g n).selected_inverse hj z) (h.selected_inverse hj z)
    (Frozen.Reference.bound _ hj z (g n).frozen_above) (Frozen.Reference.bound _ hj z h.frozen_above)

end Room
end Gauge
end Critical.Shield.Method.Vary
