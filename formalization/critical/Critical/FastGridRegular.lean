import Critical.FastBead
import Critical.FastCurveGauge

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance fastGridRegularInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 670000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body

open MeanPath
namespace Gauge
variable (s : Gauge W φ m B N) {M : ℝ} {x : State} {j : ℕ} {u : ℝ}


open Trajectory.Body.Link LinearFlow LinearFlow.GridLine Secant Coordinates
variable {A R l r κ C T D₀ δ θ ξ M₀ : ℝ} {p z p' z' : Record.Box}
  {v : Gauge W φ m B (scale j)} {v' : Gauge W φ m.half B (scale (j+1))}
  {c : ℝ → ℝ} {k i : ℕ}
def samplesAt (v : Gauge W φ m B (scale j)) (b : ℕ) (p z : Record.Box)
    (c : ℝ → ℝ) (k i : ℕ) (u : ℝ) : Sample (ℕ → Ω) :=
  v.gridPhase b (curve j p z (segmentAt k i u,c (segmentAt k i u)))

theorem grid_regular (v : Gauge W φ m B (scale j)) {b : ℕ} (hB : b ≤ v.grid.k)
    (e : Ends β D₀ j p z) (w : Window D₀ T (scale j))
    (hT : 0 < T) (hs : 1/Real.sqrt (scale j) ≤ β/1024)
    (hc : ∃ L : ℝ≥0, LipschitzWith L c)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, c t ∈ Ioo (low (scale j) T) (high (scale j) T)) (hi : i < k) :
    ∃ M J C : ℝ, Meter.Regular (v.samplesAt b p z c k i) (v.grid.t b) (anchor p z k i) M J C := by
  let f (u : ℝ) := curve j p z (segmentAt k i u,c (segmentAt k i u))
  have hb : β ≤ 1 := by linarith only [q.short]
  have hm := w.small.trans hs
  have admissible (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
      Inside (scale j) (f u) ∧ ‖kinetic (f u)‖ ≤ β/1024 := by
    have hu' := segment_mem hi hu
    exact ⟨(e.safe w hb hT (lt_add_one T) (_,_) ⟨hu',Ioo_subset_Icc_self (hd _ hu')⟩).toInside,
      (e.matrix_close hu').trans hm⟩
  have room (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) : v.Room (-scale j,f u,0) :=
    v.room_end (admissible u hu).1 (admissible u hu).2
  obtain ⟨L,hL⟩ := hc
  obtain ⟨C,hC,hc'⟩ := v.gridPhase_change hB
  obtain ⟨A,hA,h⟩ := e.joint_lip w hb
  let H := max (L:ℝ) A
  have hH := hA.trans (le_max_right (L:ℝ) A)
  refine ⟨(v.grid.t b)/(β/2),q.setup.potential/v.startTime,C*H,?_,
    div_nonneg q.setup.bound v.startTime_pos.le,
    mul_nonneg (zero_le_one.trans hC) hH,
    fun u hu y => (room u hu).gridPhase_bound hB y,?_⟩
  · intro u hu
    exact v.gap_gridPhase hB (admissible u hu).1 (admissible u hu).2 ((at_node e hi).trans hm)
  intro r hr u hu
  have hm' : |segmentAt k i r - segmentAt k i u| ≤ dist r u := by
    rw [Real.dist_eq]
    exact segment_lip (Nat.zero_lt_of_lt hi) _ _ _
  have hx : |(f r).1 - (f u).1| ≤ H*dist r u := by
    have hl := hL.dist_le_mul (segmentAt k i r) (segmentAt k i u)
    rw [Real.dist_eq,Real.dist_eq] at hl
    exact hl.trans (mul_le_mul (le_max_left _ _) hm' (abs_nonneg _) hH)
  obtain ⟨hg,_,hG⟩ := h _ (segment_mem hi hr) _ (segment_mem hi hu) 0
  have hp := mul_le_mul (le_max_right (L:ℝ) A) hm' (abs_nonneg _) hH
  have hy : ∀ l m, |G (f r) l m - G (f u) l m| ≤ H*dist r u :=
    fun l m => (hG l m).trans hp
  have he := mul_nonneg hH (dist_nonneg (x := r) (y := u))
  refine ⟨?_,_,_,_,_,(room r hr).principal_gridPhase b,(room u hu).principal_gridPhase b,?_⟩
  · rw [mul_assoc]
    exact hc' (room r hr) (room u hu) he hx (hg.trans hp) hy
  intro l m
  rw [(room r hr).point_eq.2.2,(room u hu).point_eq.2.2,mul_assoc]
  exact (hy l m).trans (le_mul_of_one_le_left he hC)

end Gauge
end Critical.Shield.Method.Vary

