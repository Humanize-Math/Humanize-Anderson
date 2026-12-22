import Critical.SpatialRecord
import Critical.MeterBasis

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitSparseStagesInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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
namespace Gauge.Room
open Spatial RealAxis.HeatSymbol
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} (h : s.Room w) {i j : ℕ} {u r t : ℝ}

/-- Only the length marker is used to recover the number of grid subdivisions.
The source and every subsequent sample are those at the actual varying cutoff. -/
def indexed : Course (Space Ω) m :=
  { s.fixedCourse h.pos w.2.1 with i := (record s.pos w.2.1).i }

theorem indexed_ticks : ticks h.indexed = (⌊A⌋₊:ℝ) := by
  change (⌊(record s.pos w.2.1).i.length⌋₊:ℝ) = _
  rw [record_length]

theorem indexed_plan : Reset.Schedule W h.indexed (ticks h.indexed) A := by
  rw [h.indexed_ticks]
  have hn := s.rolling_good.2.1.1
  have hs := s.start 0
  refine ⟨micro_bottom hs.hl hs.hb hs.bottom hs.high,le_rfl,?_,hn,?_,
    Nat.floor_le s.pos.le,?_⟩
  · exact le_add_of_nonneg_right s.pos.le |>.trans_eq (two_mul A).symm
  · have hh : 0 < ⌊A⌋₊ := by exact_mod_cast hn
    exact_mod_cast (show 1 ≤ ⌊A⌋₊ from hh)
  · intro j z
    exact Sync.update hn (Readout.reference h.data) h.source W m s.grid j z

theorem indexed_base (i : ℕ) : (h.indexed.pre i).ref.D = h.indexed.a.D :=
  (h.kinetic_stage i).trans (matrixKinetic_eq_heat h.cube)

theorem indexed_ready (z : Space Ω) (hi : i ≤ h.indexed.r.k) (hr : 0 < r)
    (hl : h.indexed.r.t i/(ticks h.indexed)^2 ≤ r^2) :
    Decay.Prepared ((h.indexed.pre i).V z) r Method.heatCost := by
  rw [h.indexed_ticks] at hl
  let hn := s.rolling_good.2.1.1
  let p := (m.rule W s.grid (Readout.reference h.data) ⌊A⌋₊).paint s.grid hn h.source
  intro ψ k g h₁
  exact Spatial.prepare (q := q) p s.grid hn h.source z hi s.width.loss hr hl
    (Decay.initial φ (Seed.copy W 0) B h.data.i h.data.c _ z r) g h₁

theorem indexed_lower (hj : j ≤ h.indexed.r.k) (ht : h.indexed.τ ≤ t)
    (hu : t ≤ (1+10*q.setup.δ/2)*h.indexed.r.t j)
    (hl : lastAt h.indexed.r j t ≤ i) (hi : i ≤ j) (z : Space Ω) :
    Screen.Lower h.indexed.a (Screen.form ((h.indexed.pre i).A z)) t (10*q.setup.δ) := by
  let hn := s.rolling_good.2.1.1
  let f := (m.rule W s.grid (Readout.reference h.data) ⌊A⌋₊).flow s.grid hn h.source
  let run := f.run h.source z h.standard (h.clipped z) s.rolling_good
    (m.geometry W s.grid h.cube hn h.source s.width rfl
      (seed_commutes φ (Seed.copy W 0) B h.data.i h.data.c _) z)
  have he : run.t (lastAt s.grid j t) = s.grid.t (lastAt s.grid j t) := f.time h.source _
  have hb := run.evolution.at_radius ((last_le s.grid j t).trans hj)
    (he.le.trans (at_last j ht)) (by rw [he]; exact close_last hj hu)
  intro v
  exact (hb v).trans (add_le_add (run.evolution.increase hl (hi.trans hj) v) le_rfl)

theorem indexed_freeze (hj : j ≤ h.indexed.r.k)
    (hu : u^2 ≤ (1+10*q.setup.δ/2)*h.indexed.r.t j)
    (hr : 0 < r) (ht : h.indexed.τ ≤ r^2) (hb : r^2 ≤ u^2)
    (hl : r^2 ≤ t) (he : t ≤ r^2*(ticks h.indexed)^2) :
    ∃ a : Contact (Space Ω) β, Frozen h.indexed (lastAt h.indexed.r j t) r a := by
  let i := lastAt h.indexed.r j t
  have hi : i ≤ j := last_le _ _ _
  have hx : time (-Real.log r) = r^2 := by rw [time,neg_neg,Real.exp_log hr]
  refine ⟨{ s := -Real.log r, b := h.indexed.pre i, a := h.indexed.a, principal := h.indexed_base i, pos := q.beta, gap := ?_ },rfl,rfl,hx,?_⟩
  · intro z v
    have hh := h.indexed_lower hj ht (hb.trans hu) (last_mono h.indexed.r j ht hl) hi z v
    have hv : Screen.corr h.indexed.a (r^2) = h.indexed.a.L (-Real.log r) :=
      Screen.corr_radius h.indexed.a hr
    rw [Screen.level,hv,Screen.form,Screen.mass] at hh
    rw [hx,screened_apply,inner_add_left,Complex.add_re]
    refine (mul_le_mul_of_nonneg_right s.step (sq_nonneg _)).trans ?_
    rw [← div_le_iff₀' (sq_pos_of_pos hr),mul_div_right_comm]
    exact hh
  · intro z
    exact h.indexed_ready z (hi.trans hj) hr
      ((div_le_iff₀ (sq_pos_of_pos h.indexed_plan.pos)).mpr
        ((at_last j (ht.trans hl)).trans he))

end Gauge.Room
end Critical.Shield.Method.Vary
