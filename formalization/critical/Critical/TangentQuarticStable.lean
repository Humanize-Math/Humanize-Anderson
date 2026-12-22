import Critical.SpatialTotalStable
import Critical.SpatialTotalMerge
import Critical.TangentQuarticColumn

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance quarticDualStableInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {k n : ℕ} {F ρ q₀ U : ℝ}


structure JointPrefix (h : s.Room w) {k : ℕ} (hk : k ≤ s.grid.k) (z : ℕ → Ω)
    (n : ℕ) (q₀ ρ C D₀ F : ℝ) : Prop where
  active : h.ActivePrefix z k n q₀ ρ
  panels : ∀ j, ∀ hj : j < k, h.DualPanel (hj.trans_le hk) z A C D₀ F

include a in
theorem joint_prefix_pass (hk : k ≤ s.grid.k)
    (hp : ∀ j, ∀ hj : j < k, h.ProbePanel (hj.trans_le hk) U F)
    (hc : 0 ≤ D₀) (hq : 0 ≤ q₀)
    (he : Tendsto (fun i => |charge Y (g i) h z|) atTop (𝓝 0))
    (hf : ∀ i, (g i).JointPrefix hk z n q₀ ρ C D₀ F) :
    h.JointPrefix hk z n q₀ ρ C D₀ F := by
  have hh : h.PrefixControlAt hk z n q₀ ρ D₀ F :=
    h.prefix_pass a g hk hp hc hq he
      (fun i => ⟨(hf i).active,fun j hj => ((hf i).panels j hj).full⟩)
  refine ⟨hh.active,?_⟩
  intro j hj
  have hm := ((hf 0).panels j hj).lower
  refine ⟨hh.panels j hj,?_,hm⟩
  intro x l
  let f := (m.probes (Real.sqrt (s.grid.t (j+1)))).p l x
  have hc' : Continuous (fun T : Op => T f) := continuous_id.clm_apply continuous_const
  have ht := h.moving_selected a g (hj.trans_le hk) he
  refine Spatial.Fourth.Cost.limit (mul_nonneg (zero_le_one.trans hm) (sq_nonneg _)) ?_
    ((hc'.tendsto _).comp ht)
  exact fun i => ((hf i).panels j hj).short x l

include a in
theorem joint_prefix_reach (hk : k ≤ s.grid.k)
    (hp : ∀ j, ∀ hj : j < k, h.ProbePanel (hj.trans_le hk) U F)
    (hc : 0 ≤ D₀) (hq : 0 ≤ q₀) (hT : 0 ≤ T)
    (hf : ∃ᶠ u in 𝓝 w, ∃ d : s.Room u, ∃ E : Set (ℕ → Ω),
      (ν₀).real E ≤ T ∧ ∀ z ∉ E, d.JointPrefix hk z n q₀ ρ C D₀ F) :
    ∃ E, MeasurableSet E ∧ (ν₀).real E ≤ T ∧
      ∀ z ∉ E, h.JointPrefix hk z n q₀ ρ C D₀ F := by
  obtain ⟨b,hb,hg⟩ := exists_seq_forall_of_frequently hf
  choose v E he hh using hg
  let G := {z | ¬ h.JointPrefix hk z n q₀ ρ C D₀ F}
  have hx : (ν₀).real G ≤ T := by
    refine bounded_limit hT ?_ he
    filter_upwards [h.sample_move (Y:=Y) v hb] with z hz h'
    by_contra hn
    obtain ⟨p,hp',hu⟩ := exists_seq_forall_of_frequently (show ∃ᶠ i in atTop, z ∉ E i
      from not_eventually.mp hn)
    exact h' (h.joint_prefix_pass a (fun i => v (p i)) hk hp hc hq (hz.comp hp')
      (fun i => hh (p i) z (hu i)))
  refine ⟨toMeasurable (ν₀) G,measurableSet_toMeasurable _ _,?_,?_⟩
  · rw [Measure.real_def,measure_toMeasurable]
    exact hx
  intro z hz
  exact Classical.byContradiction fun hn => hz (subset_toMeasurable (ν₀) G hn)

end Room
end Gauge
end Critical.Shield.Method.Vary


