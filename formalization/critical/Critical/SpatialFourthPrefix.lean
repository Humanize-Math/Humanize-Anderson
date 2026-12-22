import Critical.SpatialFourthRecord

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance spatialFourthPrefixInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

private theorem aligned_prefix {τ' τ'' : ℝ} (a : Mesh q.setup A τ') (b : Mesh q.setup M τ'')
    (he : τ' = τ'') (hj : j ≤ a.k)
    (ht : a.logPoint j < a.logPoint a.k) (hu : a.logPoint j < b.logPoint b.k) :
    j < b.k ∧ ∀ l ≤ j, a.t l = b.t l := by
  subst τ''
  have ha := hj.lt_of_ne (by rintro rfl; exact lt_irrefl _ ht)
  have hb : j < b.k := lt_of_not_ge fun h =>
    (not_le.mpr hu) ((b.log_before a le_rfl (h.trans_lt ha)).trans (a.logPoint_mono h))
  exact ⟨hb,fun l hl => le_antisymm (a.clock_before b (hl.trans hj) (hl.trans_lt hb))
    (b.clock_before a (hl.trans hb.le) (hl.trans_lt ha))⟩

theorem prefix_link (v : Gauge W φ m B (-w.1))
    (hl : A ≤ -w.1) (he : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hj : j < s.grid.k) (ht : s.grid.logPoint (j+1) < -β*(-w.1)) :
    let a := v.lockedSample w.2.1
    j < a.r.k ∧ a.pre j = h.frozenStage j ∧ a.τ = s.startTime ∧
      Real.exp (a.r.logPoint (j+1))^2 = τ := by
  intro a
  let b := s.lockedRolling (-w.1) w.2.1
  have hh : Sync b a := s.locked_rolling_sync v _ hl he
  have hb : b.r.logPoint (j+1) < b.r.logPoint b.r.k := by
    rw [final_radius]
    exact ht.trans_le (mul_le_mul_of_nonpos_left hl (neg_nonpos.mpr q.setup.beta.le))
  have ha : b.r.logPoint (j+1) < a.r.logPoint a.r.k := by
    rw [final_radius]
    exact ht
  obtain ⟨h₁,h₂⟩ := aligned_prefix b.r a.r hh.start (show j+1 ≤ b.r.k from hj) hb ha
  refine ⟨Nat.lt_of_succ_lt h₁,?_,hh.start.symm,?_⟩
  · have hv := hh.phase j fun l hl => h₂ l (hl.trans (Nat.le_succ j))
    exact hv.symm.trans (h.locked_rolling hl _)
  · rw [Seed.Mesh.logPoint,min_eq_left h₁.le,Real.exp_log (Real.sqrt_pos.mpr (a.r.pos _)),
      Real.sq_sqrt (a.r.pos _).le]
    exact (h₂ _ le_rfl).symm

theorem prefix_of_observed (v : Gauge W φ m B (-w.1))
    (hl : A ≤ -w.1) (he : ⌊-w.1⌋₊ = ⌊A⌋₊)
    (hj : j < s.grid.k) (ht : s.grid.logPoint (j+1) < -β*(-w.1))
    {rates : Contact.Rates} (ho : ObservedRecord W φ q m 2 B J rates (v.lockedSample w.2.1) j) :
    h.PrefixAt j 2 J (rates.height φ β J) (-w.1) := by
  let a := v.lockedSample w.2.1
  obtain ⟨ha,hb,hc,hd⟩ := h.prefix_link v hl he hj ht
  have hy : a.r.logPoint (j+1) ∈ a.r.arc j := a.r.arc_right j
  refine ⟨a, a.r.logPoint (j+1),record_length _ _, hb, hc, hd, ho.1,
    ⟨ha.le,hy⟩,ho.2.1,?_⟩
  have hf := ho.2.2
  exact ⟨fun i hi => hf i (by omega),fun y hy _ => hf j (by omega) y hy,
    (hf j (by omega) _ hy).le.trans (le_add_of_nonneg_right (sq_nonneg _))⟩

end Room
end Gauge
end Critical.Shield.Method.Vary
