import Critical.SpatialFourthTransfer
import Critical.SpatialFourthSlack
import Critical.SpatialFourthRolling

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthGeometryInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))

private theorem aligned_mesh {τ' τ'' : ℝ} (a : Mesh q.setup A τ') (b : Mesh q.setup M τ'')
    (he : τ' = τ'') (hj : j ≤ a.k)
    (ht : a.logPoint j < a.logPoint a.k) (hu : a.logPoint j < b.logPoint b.k) :
    j < b.k ∧ ∀ l ≤ j, a.t l = b.t l := by
  subst τ''
  have ha := hj.lt_of_ne (by rintro rfl; exact lt_irrefl _ ht)
  have hb : j < b.k := lt_of_not_ge fun h =>
    (not_le.mpr hu) ((b.log_before a le_rfl (h.trans_lt ha)).trans (a.logPoint_mono h))
  exact ⟨hb,fun l hl => le_antisymm (a.clock_before b (hl.trans hj) (hl.trans_lt hb))
    (b.clock_before a (hl.trans hb.le) (hl.trans_lt ha))⟩


variable {k n : ℕ} {γ κ : ℝ}

theorem early_times (v : Gauge W φ m B (-w.1))
    (hl : A ≤ -w.1) (he : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hk : k ≤ s.grid.k) (ht : s.grid.logPoint k < -β*(-w.1)) :
    let a := v.lockedSample w.2.1
    k ≤ a.r.k ∧ ∀ l ≤ k, a.r.t l = s.grid.t l := by
  intro a
  let b := s.lockedRolling (-w.1) w.2.1
  have hh : Sync b a := s.locked_rolling_sync v _ hl he
  have hb : b.r.logPoint k < b.r.logPoint b.r.k := by
    rw [final_radius]
    exact ht.trans_le (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.setup.beta.le))
  have ha : b.r.logPoint k < a.r.logPoint a.r.k := by
    rw [final_radius]
    exact ht
  obtain ⟨h₁,h₂⟩ := aligned_mesh b.r a.r hh.start (show k ≤ b.r.k from hk) hb ha
  exact ⟨h₁.le,fun l h => (h₂ l h).symm⟩

theorem aligned_support (v : Gauge W φ m B (-w.1))
    (hl : A ≤ -w.1) (he : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hk : k ≤ s.grid.k) (ht : s.grid.logPoint k < -β*(-w.1))
    (hh : Arranged v (h.aligned v he) k n (Real.exp (γ*(-w.1))) C z)
    (hc : 0 ≤ C)
    (hp : let D := Real.exp (γ*(-w.1))
      16*Real.sqrt C*(m.C*(⌊A⌋₊:ℝ)+5)^2 ≤ D^2*Real.exp (-γ*A) ∧
      (∀ j < s.grid.k, D*Real.sqrt (s.grid.t (j+1)) ≤ 1/2) ∧
      (↑(n+1+1:ℕ):ℝ)*rangeFactor s ≤ D^2+1) :
    h.ActivePrefix z k (n+1) (Real.exp (γ*(-w.1))^2) (Real.exp (-γ*A)) := by
  obtain ⟨F,hF,hF'⟩ := hh
  obtain ⟨hk',hv⟩ := early_times v hl he hk ht
  refine h.covered_prefix (v.mesh w.2.1) hk' hF hv ?_ hk (Real.exp_pos _) hc
    (Real.exp_pos _).le hp.1 (fun i hi => hp.2.1 i (hi.trans_le hk)) hp.2.2
  intro l hi
  refine (hF' _ hi).trans (h.frozen_aligned_mask _ he ?_ z).symm
  intro i hi'
  exact (hv i (hi'.trans hi)).symm.trans (congrFun (v.mesh_eq w.2.1).2 i)

end Room
end Gauge
end Critical.Shield.Method.Vary
