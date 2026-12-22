import Critical.RollingPrefix

/-! The new microscopic time is later than the old one. An actual
face can be found for every new observation before the old cutoff,
and both meshes contain the target radius. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 135000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath

variable {L M R A u c y t : ℝ} {a : Course (Space Ω) m}

variable {x : State} {j : ℕ}

namespace Gauge
variable (g : Gauge W φ m B A) (v : Gauge W φ m B M)

theorem start_order (hl : A ≤ M) :
    (v.sample x).r.logPoint 0 ≤ g.grid.logPoint 0 := by
  change (v.mesh x).logPoint 0 ≤ _
  simp only [Mesh.logPoint,min_eq_left (Nat.zero_le _),(v.mesh x).start,g.grid.start]
  apply Real.log_le_log (Real.sqrt_pos.mpr (micro_pos (v.start x).hl (v.start x).hb _))
  apply Real.sqrt_le_sqrt
  rw [micro,micro,record_length,record_length]
  have hb := (v.start x).hb
  have hh : (⌊A⌋₊:ℝ) ≤ ⌊M⌋₊ := by exact_mod_cast Nat.floor_mono hl
  exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hh])) (by positivity)

theorem earlier_face (hl : A ≤ M) (ht : t ∈ g.grid.arc j) (hy : t ≤ -β*M) :
    ∃ i, Face (v.sample x) t i := by
  have h₀ := (g.start_order (x := x) v hl).trans
    ((g.grid.logPoint_mono (Nat.zero_le _)).trans ht.1)
  have he : t ≤ (v.sample x).r.logPoint (v.sample x).r.k := by rw [final_radius]; exact hy
  rcases locate_closed h₀ he with h|⟨i,hi,hu,hw⟩
  · exact ⟨_,le_rfl,by rw [(v.sample x).r.last_arc,mem_singleton_iff]; exact h⟩
  exact ⟨i,hi.le,hu,hw.le⟩

theorem grid_start (hb : 2*β ≤ 1) (hl : L ≤ 2*A) :
    g.grid.logPoint 0 ≤ -β*L := by
  have hh := g.start 0
  have hm := Seed.micro_top hh.hl hh.hb hb g.pos.le (record_length g.pos 0).ge
  rw [Mesh.logPoint,min_eq_left (Nat.zero_le _),g.grid.start]
  rw [Real.log_le_iff_le_exp (Real.sqrt_pos.mpr (micro_pos hh.hl hh.hb _)),Real.sqrt_le_iff]
  refine ⟨(Real.exp_pos _).le,hm.trans ?_⟩
  rw [sq,← Real.exp_add,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hl q.beta.le]

theorem same_input (hl : A ≤ M) : (g.rolling M x).i = (v.sample x).i := by
  have hh {D : ℝ} (hd : 0 < D) (he : D = M) :
      (record hd x).i = (record v.pos x).i := by subst D; rfl
  exact hh _ (max_eq_right hl)

private theorem slice (f : ℝ → ℝ)
    (h : ContinuousOn (fun p : ℝ × ℝ => f p.2) (univ ×ˢ D)) : ContinuousOn f D :=
  h.comp (show ContinuousOn (fun t : ℝ => ((0:ℝ),t)) D from
    (continuous_const.prodMk continuous_id).continuousOn)
    (fun _ ht => ⟨mem_univ _,ht⟩)

theorem radial_cont (hx : Trajectory.Body.Safe β J M x)
    (hl : A ≤ M) (hu : M ≤ (⌊A⌋₊:ℝ)+1) (hj : j ≤ g.grid.k) :
    ContinuousOn (fun t => heightAt (g.rolling M x) P j t) (g.grid.arc j) := by
  refine slice (fun t => heightAt (g.rolling M x) P j t) ?_
  exact g.rolling_joint (D := univ) (fun _ : ℝ => M) (fun _ => x) continuousOn_const
    continuousOn_const (fun _ _ => hl) (fun _ _ => hu) (fun _ _ => hx) hj

end Gauge
end Critical.Shield.Method.Vary
